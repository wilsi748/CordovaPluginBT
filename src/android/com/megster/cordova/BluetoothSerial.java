package com.megster.cordova;

import android.Manifest;
import android.app.PendingIntent;
import android.content.pm.PackageManager;
import android.os.Build;
import android.nfc.NdefMessage;
import android.nfc.NdefRecord;
import android.nfc.NfcAdapter;
import android.nfc.Tag;
import android.nfc.tech.Ndef;
import java.nio.charset.StandardCharsets;
import androidx.core.content.ContextCompat;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import android.app.Activity;
import android.bluetooth.BluetoothAdapter;
import android.bluetooth.BluetoothDevice;
import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.Intent;
import android.content.IntentFilter;
import android.os.Handler;
import android.os.Looper;
import android.os.Message;
import android.provider.Settings;
import android.util.Log;
import org.apache.cordova.CordovaArgs;
import org.apache.cordova.CordovaPlugin;
import org.apache.cordova.CallbackContext;
import org.apache.cordova.PluginResult;
import org.apache.cordova.LOG;
import org.json.JSONArray;
import org.json.JSONException;
import org.json.JSONObject;

import java.util.Set;

/**
 * PhoneGap Plugin for Serial Communication over Bluetooth
 */
public class BluetoothSerial extends CordovaPlugin {

    // actions
    private static final String LIST = "list";
    private static final String CONNECT = "connect";
    private static final String CONNECT_INSECURE = "connectInsecure";
    private static final String DISCONNECT = "disconnect";
    private static final String WRITE = "write";
    private static final String AVAILABLE = "available";
    private static final String READ = "read";
    private static final String READ_UNTIL = "readUntil";
    private static final String SUBSCRIBE = "subscribe";
    private static final String UNSUBSCRIBE = "unsubscribe";
    private static final String SUBSCRIBE_RAW = "subscribeRaw";
    private static final String UNSUBSCRIBE_RAW = "unsubscribeRaw";
    private static final String IS_ENABLED = "isEnabled";
    private static final String IS_CONNECTED = "isConnected";
    private static final String GET_CONNECTED_DEVICE = "getConnectedDevice";
    private static final String CLEAR = "clear";
    private static final String SETTINGS = "showBluetoothSettings";
    private static final String ENABLE = "enable";
    private static final String DISCOVER_UNPAIRED = "discoverUnpaired";
    private static final String SET_DEVICE_DISCOVERED_LISTENER = "setDeviceDiscoveredListener";
    private static final String CLEAR_DEVICE_DISCOVERED_LISTENER = "clearDeviceDiscoveredListener";
    private static final String SET_NAME = "setName";
    private static final String SET_DISCOVERABLE = "setDiscoverable";
    private static final String TAP_TO_CONNECT = "tapToConnect";
    private static final String CANCEL_TAP_TO_CONNECT = "cancelTapToConnect";
    private static final String GET_NFC_STATUS = "getNfcStatus";
    private static final String SET_NFC_CONNECT_ALLOWED = "setNfcConnectAllowed";

    // callbacks
    private CallbackContext connectCallback;
    private CallbackContext dataAvailableCallback;
    private CallbackContext rawDataAvailableCallback;
    private CallbackContext enableBluetoothCallback;
    private CallbackContext deviceDiscoveredCallback;

    private BluetoothAdapter bluetoothAdapter;
    private BluetoothSerialService bluetoothSerialService;
    private NfcAdapter nfcAdapter;
    private volatile CallbackContext nfcCallbackContext;
    private volatile CallbackContext pendingBondCallback;
    private volatile boolean nfcTagProcessing;
    private volatile boolean nfcConnectAllowed;
    private volatile boolean nfcConnectionAttemptPending;
    private boolean connectCallbackIsNfcListener;
    private BroadcastReceiver bondStateReceiver;
    private Handler bondHandler;
    private Runnable bondTimeoutRunnable;
    private volatile boolean nfcForegroundDispatchEnabled;
    private volatile long lastNfcTagDetectedAt;
    private volatile String lastNfcBluetoothAddress;
    private PendingIntent nfcDispatchPendingIntent;

    private static final Pattern ZEBRA_MAC_PATTERN =
        Pattern.compile("(?i)mB=([0-9a-f]{12})(?![0-9a-f])");
    private static final Pattern MAC_PATTERN = Pattern.compile(
        "(?i)(?<![0-9a-f])([0-9a-f]{2}(?::[0-9a-f]{2}){5}|[0-9a-f]{12})(?![0-9a-f])"
    );

    // Debugging
    private static final String TAG = "BluetoothSerial";
    private static final boolean D = true;

    // Message types sent from the BluetoothSerialService Handler
    public static final int MESSAGE_STATE_CHANGE = 1;
    public static final int MESSAGE_READ = 2;
    public static final int MESSAGE_WRITE = 3;
    public static final int MESSAGE_DEVICE_NAME = 4;
    public static final int MESSAGE_TOAST = 5;
    public static final int MESSAGE_READ_RAW = 6;

    // Key names received from the BluetoothChatService Handler
    public static final String DEVICE_NAME = "device_name";
    public static final String TOAST = "toast";

    StringBuffer buffer = new StringBuffer();
    private String delimiter;
    private static final int REQUEST_ENABLE_BLUETOOTH = 1;
    private static final int REQUEST_BLUETOOTH_PERMISSIONS = 2;
    private static final int REQUEST_STARTUP_BLUETOOTH_PERMISSIONS = 3;

    private CallbackContext pendingCallbackContext;
    private String pendingAction;
    private CordovaArgs pendingArgs;

    @Override
    protected void pluginInitialize() {
        super.pluginInitialize();

        // Prepare the adapter here. Foreground dispatch itself is enabled from
        // onResume, when Android guarantees that this Activity is resumed. This
        // best-effort call also covers plugins initialized after onResume; if
        // the Activity is not resumed yet, onResume will retry it.
        nfcAdapter = NfcAdapter.getDefaultAdapter(cordova.getActivity());
        startNfcForegroundDispatch();

        String[] permissions = getRequiredPermissions(DISCOVER_UNPAIRED);
        boolean allGranted = true;
        for (String permission : permissions) {
            if (!cordova.hasPermission(permission)) {
                allGranted = false;
                break;
            }
        }
        if (!allGranted) {
            cordova.requestPermissions(this, REQUEST_STARTUP_BLUETOOTH_PERMISSIONS, permissions);
        }
    }



    @Override
    public boolean execute(String action, CordovaArgs args, CallbackContext callbackContext) throws JSONException {

        LOG.d(TAG, "action = " + action);

        if (bluetoothAdapter == null) {
            bluetoothAdapter = BluetoothAdapter.getDefaultAdapter();
        }

        if (bluetoothSerialService == null) {
            bluetoothSerialService = new BluetoothSerialService(mHandler);
        }

        boolean validAction = true;

        if (requiresBluetoothPermission(action)) {
            if (!hasBluetoothPermissions(action)) {
                pendingAction = action;
                pendingArgs = args;
                pendingCallbackContext = callbackContext;
                requestBluetoothPermissions(action);
                return true;
            }
        }

        if (action.equals(LIST)) {

            listBondedDevices(callbackContext);

        } else if (action.equals(CONNECT)) {

            boolean secure = true;
            connect(args, secure, callbackContext);

        } else if (action.equals(CONNECT_INSECURE)) {

            // see Android docs about Insecure RFCOMM http://goo.gl/1mFjZY
            boolean secure = false;
            connect(args, secure, callbackContext);

        } else if (action.equals(TAP_TO_CONNECT)) {

            tapToConnect(callbackContext);

        } else if (action.equals(CANCEL_TAP_TO_CONNECT)) {

            cancelTapToConnect(callbackContext);

        } else if (action.equals(GET_NFC_STATUS)) {

            callbackContext.success(getNfcStatus());

        } else if (action.equals(SET_NFC_CONNECT_ALLOWED)) {

            nfcConnectAllowed = args.getBoolean(0);
            callbackContext.success();

        } else if (action.equals(DISCONNECT)) {
            synchronized (this) {
                connectCallback = null;
                connectCallbackIsNfcListener = false;
                nfcConnectionAttemptPending = false;
                bluetoothSerialService.stop();
            }
            callbackContext.success();

        } else if (action.equals(WRITE)) {

            byte[] data = args.getArrayBuffer(0);
            bluetoothSerialService.write(data);
            callbackContext.success();

        } else if (action.equals(AVAILABLE)) {

            callbackContext.success(available());

        } else if (action.equals(READ)) {

            callbackContext.success(read());

        } else if (action.equals(READ_UNTIL)) {

            String interesting = args.getString(0);
            callbackContext.success(readUntil(interesting));

        } else if (action.equals(SUBSCRIBE)) {

            delimiter = args.getString(0);
            dataAvailableCallback = callbackContext;

            PluginResult result = new PluginResult(PluginResult.Status.NO_RESULT);
            result.setKeepCallback(true);
            callbackContext.sendPluginResult(result);

        } else if (action.equals(UNSUBSCRIBE)) {

            delimiter = null;

            // send no result, so Cordova won't hold onto the data available callback anymore
            PluginResult result = new PluginResult(PluginResult.Status.NO_RESULT);
            dataAvailableCallback.sendPluginResult(result);
            dataAvailableCallback = null;

            callbackContext.success();

        } else if (action.equals(SUBSCRIBE_RAW)) {

            rawDataAvailableCallback = callbackContext;

            PluginResult result = new PluginResult(PluginResult.Status.NO_RESULT);
            result.setKeepCallback(true);
            callbackContext.sendPluginResult(result);

        } else if (action.equals(UNSUBSCRIBE_RAW)) {

            rawDataAvailableCallback = null;

            callbackContext.success();

        } else if (action.equals(IS_ENABLED)) {

            if (bluetoothAdapter.isEnabled()) {
                callbackContext.success();
            } else {
                callbackContext.error("Bluetooth is disabled.");
            }

        } else if (action.equals(IS_CONNECTED)) {

            if (bluetoothSerialService.getState() == BluetoothSerialService.STATE_CONNECTED) {
                callbackContext.success();
            } else {
                callbackContext.error("Not connected.");
            }

        } else if (action.equals(GET_CONNECTED_DEVICE)) {

            BluetoothDevice connectedDevice = bluetoothSerialService.getConnectedDevice();
            if (connectedDevice != null) {
                callbackContext.success(deviceToJSON(connectedDevice));
            } else {
                callbackContext.error("Not connected.");
            }

        } else if (action.equals(CLEAR)) {

            buffer.setLength(0);
            callbackContext.success();

        } else if (action.equals(SETTINGS)) {

            Intent intent = new Intent(Settings.ACTION_BLUETOOTH_SETTINGS);
            cordova.getActivity().startActivity(intent);
            callbackContext.success();

        } else if (action.equals(ENABLE)) {

            enableBluetoothCallback = callbackContext;
            Intent intent = new Intent(BluetoothAdapter.ACTION_REQUEST_ENABLE);
            cordova.startActivityForResult(this, intent, REQUEST_ENABLE_BLUETOOTH);

        } else if (action.equals(DISCOVER_UNPAIRED)) {
            discoverUnpairedDevices(callbackContext);

        } else if (action.equals(SET_DEVICE_DISCOVERED_LISTENER)) {

            this.deviceDiscoveredCallback = callbackContext;

        } else if (action.equals(CLEAR_DEVICE_DISCOVERED_LISTENER)) {

            this.deviceDiscoveredCallback = null;

        } else if (action.equals(SET_NAME)) {

            String newName = args.getString(0);
            bluetoothAdapter.setName(newName);
            callbackContext.success();

        } else if (action.equals(SET_DISCOVERABLE)) {
            callbackContext.error("Making this device discoverable is not supported.");

        } else {
            validAction = false;

        }

        return validAction;
    }

    @Override
    public void onActivityResult(int requestCode, int resultCode, Intent data) {

        if (requestCode == REQUEST_ENABLE_BLUETOOTH) {

            if (resultCode == Activity.RESULT_OK) {
                Log.d(TAG, "User enabled Bluetooth");
                if (enableBluetoothCallback != null) {
                    enableBluetoothCallback.success();
                }
            } else {
                Log.d(TAG, "User did *NOT* enable Bluetooth");
                if (enableBluetoothCallback != null) {
                    enableBluetoothCallback.error("User did not enable Bluetooth");
                }
            }

            enableBluetoothCallback = null;
        }
    }

    @Override
    public void onPause(boolean multitasking) {
        stopNfcForegroundDispatch();
        super.onPause(multitasking);
    }

    @Override
    public void onResume(boolean multitasking) {
        super.onResume(multitasking);
        startNfcForegroundDispatch();
    }

    private void tapToConnect(final CallbackContext callbackContext) {
        final Activity activity = cordova.getActivity();
        nfcAdapter = NfcAdapter.getDefaultAdapter(activity);

        if (nfcAdapter == null) {
            callbackContext.error("This device does not support NFC.");
            return;
        }
        if (!nfcAdapter.isEnabled()) {
            callbackContext.error("NFC is turned off on this device.");
            return;
        }
        if (nfcCallbackContext != null || pendingBondCallback != null) {
            callbackContext.error("An NFC tap-to-connect scan is already active.");
            return;
        }

        nfcCallbackContext = callbackContext;
        PluginResult result = new PluginResult(PluginResult.Status.NO_RESULT);
        result.setKeepCallback(true);
        callbackContext.sendPluginResult(result);
        startNfcForegroundDispatch();
    }

    private void cancelTapToConnect(final CallbackContext callbackContext) {
        final Activity activity = cordova.getActivity();
        final CallbackContext scanCallback;
        synchronized (this) {
            scanCallback = nfcCallbackContext;
            nfcCallbackContext = null;
            nfcTagProcessing = false;
            if (connectCallbackIsNfcListener && connectCallback == scanCallback) {
                connectCallback = null;
                connectCallbackIsNfcListener = false;
                nfcConnectionAttemptPending = false;
            }
        }

        activity.runOnUiThread(new Runnable() {
            @Override
            public void run() {
                if (scanCallback != null) {
                    scanCallback.error("NFC tap-to-connect scan canceled because Bluetooth is connected.");
                }
                callbackContext.success();
            }
        });
    }

    private void startNfcForegroundDispatch() {
        final Activity activity = cordova.getActivity();
        activity.runOnUiThread(new Runnable() {
            @Override
            public void run() {
                if (nfcForegroundDispatchEnabled || nfcAdapter == null || !nfcAdapter.isEnabled()) {
                    return;
                }
                try {
                    Intent dispatchIntent = new Intent(activity, activity.getClass());
                    dispatchIntent.addFlags(Intent.FLAG_ACTIVITY_SINGLE_TOP);
                    int pendingIntentFlags = PendingIntent.FLAG_UPDATE_CURRENT;
                    if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.S) {
                        pendingIntentFlags |= PendingIntent.FLAG_MUTABLE;
                    }
                    nfcDispatchPendingIntent = PendingIntent.getActivity(
                        activity, 0, dispatchIntent, pendingIntentFlags);

                    IntentFilter ndefFilter = new IntentFilter(NfcAdapter.ACTION_NDEF_DISCOVERED);
                    ndefFilter.addDataScheme("http");
                    ndefFilter.addDataScheme("https");
                    IntentFilter tagFilter = new IntentFilter(NfcAdapter.ACTION_TAG_DISCOVERED);
                    nfcAdapter.enableForegroundDispatch(activity, nfcDispatchPendingIntent,
                        new IntentFilter[] { ndefFilter, tagFilter }, null);
                    nfcForegroundDispatchEnabled = true;
                } catch (RuntimeException e) {
                    Log.e(TAG, "Unable to start NFC foreground dispatch", e);
                    CallbackContext callback = nfcCallbackContext;
                    nfcCallbackContext = null;
                    if (callback != null) {
                        callback.error("Unable to start NFC scanning: " + e.getMessage());
                    }
                }
            }
        });
    }

    private void stopNfcForegroundDispatch() {
        final Activity activity = cordova.getActivity();
        if (activity == null || !nfcForegroundDispatchEnabled || nfcAdapter == null) {
            return;
        }
        activity.runOnUiThread(new Runnable() {
            @Override
            public void run() {
                if (nfcForegroundDispatchEnabled && nfcAdapter != null) {
                    try {
                        nfcAdapter.disableForegroundDispatch(activity);
                    } catch (RuntimeException e) {
                        Log.w(TAG, "Unable to stop NFC foreground dispatch", e);
                    }
                    nfcForegroundDispatchEnabled = false;
                    nfcDispatchPendingIntent = null;
                }
            }
        });
    }

    @Override
    public void onNewIntent(Intent intent) {
        super.onNewIntent(intent);
        String action = intent.getAction();
        if (NfcAdapter.ACTION_NDEF_DISCOVERED.equals(action)
                || NfcAdapter.ACTION_TAG_DISCOVERED.equals(action)
                || NfcAdapter.ACTION_TECH_DISCOVERED.equals(action)) {
            Tag tag = intent.getParcelableExtra(NfcAdapter.EXTRA_TAG);
            if (tag != null) {
                handleNfcTag(tag);
            }
        }
    }

    private void handleNfcTag(Tag tag) {
        lastNfcTagDetectedAt = System.currentTimeMillis();
        final CallbackContext callback;
        synchronized (this) {
            callback = nfcCallbackContext;
            if (callback == null || nfcTagProcessing) {
                return;
            }
            nfcTagProcessing = true;
        }

        try {
            String macAddress = null;
            Ndef ndef = Ndef.get(tag);
            if (ndef != null) {
                macAddress = extractMacFromNdef(ndef.getCachedNdefMessage());
            }
            if (macAddress == null) {
                sendNfcListenerError("The NFC tag does not contain a supported Bluetooth address.");
                return;
            }

            lastNfcBluetoothAddress = macAddress;
            BluetoothDevice device = bluetoothAdapter.getRemoteDevice(macAddress);
            handleNfcDevice(device, callback);
        } catch (RuntimeException e) {
            Log.e(TAG, "Error reading NFC tag", e);
            sendNfcListenerError("Could not read the NFC tag: " + e.getMessage());
        } finally {
            nfcTagProcessing = false;
        }
    }

    private void handleNfcDevice(BluetoothDevice device, CallbackContext callback) {
        boolean connectWhenReady = bluetoothSerialService.isIdle();
        try {
            boolean bonded = device.getBondState() == BluetoothDevice.BOND_BONDED;
            boolean connected = bluetoothSerialService.getState()
                == BluetoothSerialService.STATE_CONNECTED;

            // Keep intercepting tags globally, but only pair/connect while the
            // printer app has explicitly enabled NFC connection behavior.
            if (!nfcConnectAllowed) {
                sendNfcTapEvent(device, bonded, connected, false);
                return;
            }

            if (pendingBondCallback != null) {
                sendNfcTapEvent(device, bonded, connected, false);
                return;
            }
            if (bonded) {
                if (connectWhenReady) {
                    if (!connectToDeviceIfIdle(device, true, callback)) {
                        sendNfcTapEvent(device, true,
                            bluetoothSerialService.getState() == BluetoothSerialService.STATE_CONNECTED,
                            false);
                    }
                } else {
                    sendNfcTapEvent(device, true, bluetoothSerialService.getState()
                        == BluetoothSerialService.STATE_CONNECTED, false);
                }
            } else {
                beginBonding(device, true, callback, connectWhenReady, true);
            }
        } catch (SecurityException e) {
            sendNfcListenerError("Bluetooth connect permission is not granted.");
        }
    }

    private void sendNfcConnectionProgress(BluetoothDevice device, String phase) {
        JSONObject event = new JSONObject();
        try {
            event.put("event", "connecting");
            event.put("phase", phase);
            event.put("device", deviceToJSON(device));
            sendNfcListenerEvent(event);
        } catch (JSONException e) {
            sendNfcListenerError("Could not describe the NFC connection attempt.");
        }
    }

    private void sendNfcTapEvent(BluetoothDevice device, boolean bonded,
                                 boolean connected, boolean connectionStarted) {
        JSONObject event = new JSONObject();
        try {
            event.put("event", "tap");
            event.put("device", deviceToJSON(device));
            event.put("bonded", bonded);
            event.put("connected", connected);
            event.put("connecting", isNfcConnectionAttemptPending());
            event.put("connectionStarted", connectionStarted);
            sendNfcListenerEvent(event);
        } catch (JSONException e) {
            sendNfcListenerError("Could not describe the NFC device.");
        }
    }

    private void sendNfcListenerEvent(JSONObject event) {
        CallbackContext callback = nfcCallbackContext;
        if (callback == null) {
            return;
        }
        PluginResult result = new PluginResult(PluginResult.Status.OK, event);
        result.setKeepCallback(true);
        callback.sendPluginResult(result);
    }

    private void sendNfcListenerError(String message) {
        JSONObject event = new JSONObject();
        try {
            event.put("event", "error");
            event.put("message", message);
        } catch (JSONException e) {
            Log.e(TAG, "Could not create NFC error event", e);
        }
        sendNfcListenerEvent(event);
    }

    private JSONObject getNfcStatus() throws JSONException {
        Activity activity = cordova.getActivity();
        nfcAdapter = NfcAdapter.getDefaultAdapter(activity);

        JSONObject status = new JSONObject();
        status.put("supported", nfcAdapter != null);
        status.put("enabled", nfcAdapter != null && nfcAdapter.isEnabled());
        status.put("foregroundDispatchActive", nfcForegroundDispatchEnabled);
        status.put("tapToConnectPending", nfcCallbackContext != null || pendingBondCallback != null);
        status.put("nfcConnectAllowed", nfcConnectAllowed);
        status.put("nfcConnectionAttemptPending", isNfcConnectionAttemptPending());
        status.put("bluetoothConnected", bluetoothSerialService.getState()
            == BluetoothSerialService.STATE_CONNECTED);
        status.put("lastTagDetectedAt", lastNfcTagDetectedAt);
        status.put("lastTagBluetoothAddress", lastNfcBluetoothAddress);
        return status;
    }

    private boolean isNfcConnectionAttemptPending() {
        // Keep this true across the short transition from Android bonding to
        // BluetoothSerialService.connectIfIdle(). During that transition the
        // bond callback has cleared, but the connection callback/state may not
        // yet be set. A concurrent tap must still know the original attempt is
        // in progress.
        return nfcConnectionAttemptPending;
    }

    private String extractMacFromNdef(NdefMessage message) {
        if (message == null) {
            return null;
        }

        for (NdefRecord record : message.getRecords()) {
            android.net.Uri recordUri = record.toUri();
            String content = recordUri == null
                ? new String(record.getPayload(), StandardCharsets.UTF_8)
                : recordUri.toString();

            Matcher matcher = ZEBRA_MAC_PATTERN.matcher(content);
            if (!matcher.find()) {
                matcher = MAC_PATTERN.matcher(content);
                if (!matcher.find()) {
                    continue;
                }
            }

            String rawAddress = matcher.group(1).replaceAll("[^0-9A-Fa-f]", "")
                .toUpperCase(Locale.ROOT);
            if (rawAddress.length() != 12) {
                continue;
            }
            StringBuilder address = new StringBuilder(17);
            for (int i = 0; i < rawAddress.length(); i += 2) {
                if (i > 0) {
                    address.append(':');
                }
                address.append(rawAddress, i, i + 2);
            }
            return address.toString();
        }
        return null;
    }

    private void beginBonding(final BluetoothDevice device, final boolean secure,
                              final CallbackContext callbackContext,
                              final boolean connectWhenReady,
                              final boolean nfcListenerCallback) {
        final Activity activity = cordova.getActivity();
        synchronized (this) {
            if (pendingBondCallback != null) {
                if (nfcListenerCallback) {
                    sendNfcListenerError("Bluetooth pairing is already in progress.");
                } else {
                    callbackContext.error("Bluetooth pairing is already in progress.");
                }
                return;
            }
            pendingBondCallback = callbackContext;
        }
        if (bondHandler == null) {
            bondHandler = new Handler(Looper.getMainLooper());
        }

        bondStateReceiver = new BroadcastReceiver() {
            @Override
            public void onReceive(Context context, Intent intent) {
                String action = intent.getAction();
                if (BluetoothDevice.ACTION_PAIRING_REQUEST.equals(action)) {
                    Log.i(TAG, "Android pairing confirmation requested for " + device.getAddress());
                    return;
                }
                if (!BluetoothDevice.ACTION_BOND_STATE_CHANGED.equals(action)) {
                    return;
                }

                BluetoothDevice changedDevice = intent.getParcelableExtra(BluetoothDevice.EXTRA_DEVICE);
                if (changedDevice == null || !device.getAddress().equals(changedDevice.getAddress())) {
                    return;
                }
                int state = intent.getIntExtra(BluetoothDevice.EXTRA_BOND_STATE, BluetoothDevice.ERROR);
                int previousState = intent.getIntExtra(
                    BluetoothDevice.EXTRA_PREVIOUS_BOND_STATE, BluetoothDevice.ERROR);
                if (state == BluetoothDevice.BOND_BONDED) {
                    finishBonding();
                    boolean listenerStillActive = callbackContext == nfcCallbackContext;
                    if (connectWhenReady && nfcConnectAllowed) {
                        CallbackContext activeListener = listenerStillActive ? callbackContext : null;
                        if (!connectToDeviceIfIdle(device, secure, activeListener)) {
                            nfcConnectionAttemptPending = false;
                            if (listenerStillActive) {
                                sendNfcListenerError("Bluetooth connection could not be started.");
                            }
                        }
                    } else {
                        nfcConnectionAttemptPending = false;
                        if (nfcListenerCallback && listenerStillActive) {
                            sendNfcTapEvent(device, true,
                                bluetoothSerialService.getState() == BluetoothSerialService.STATE_CONNECTED,
                                false);
                        }
                    }
                } else if (state == BluetoothDevice.BOND_NONE
                        && previousState == BluetoothDevice.BOND_BONDING) {
                    finishBonding();
                    if (nfcListenerCallback) {
                        nfcConnectionAttemptPending = false;
                        sendNfcListenerError("Bluetooth pairing was canceled or failed.");
                    } else {
                        callbackContext.error("Bluetooth pairing was canceled or failed.");
                    }
                }
            }
        };

        IntentFilter filter = new IntentFilter();
        filter.addAction(BluetoothDevice.ACTION_BOND_STATE_CHANGED);
        filter.addAction(BluetoothDevice.ACTION_PAIRING_REQUEST);

        ContextCompat.registerReceiver(
            activity,
            bondStateReceiver,
            filter,
            ContextCompat.RECEIVER_EXPORTED
        );

        bondTimeoutRunnable = new Runnable() {
            @Override
            public void run() {
                if (pendingBondCallback == callbackContext) {
                    finishBonding();
                    if (nfcListenerCallback) {
                        nfcConnectionAttemptPending = false;
                        sendNfcListenerError("Bluetooth pairing timed out.");
                    } else {
                        callbackContext.error("Bluetooth pairing timed out.");
                    }
                }
            }
        };
        bondHandler.postDelayed(bondTimeoutRunnable, 60000);

        if (nfcListenerCallback && connectWhenReady) {
            nfcConnectionAttemptPending = true;
            // Report the pairing phase before Android can deliver the bond
            // state broadcast on another thread.
            sendNfcConnectionProgress(device, "pairing");
        }

        try {
            if (!device.createBond()) {
                finishBonding();
                if (nfcListenerCallback) {
                    nfcConnectionAttemptPending = false;
                    sendNfcListenerError("Android could not start Bluetooth pairing.");
                } else {
                    callbackContext.error("Android could not start Bluetooth pairing.");
                }
            } else {
                if (device.getBondState() == BluetoothDevice.BOND_BONDED) {
                    // Handle a device that completed bonding before the broadcast arrived.
                    finishBonding();
                    boolean listenerStillActive = callbackContext == nfcCallbackContext;
                    if (connectWhenReady && nfcConnectAllowed) {
                        CallbackContext activeListener = listenerStillActive ? callbackContext : null;
                        if (!connectToDeviceIfIdle(device, secure, activeListener)) {
                            nfcConnectionAttemptPending = false;
                            if (listenerStillActive) {
                                sendNfcListenerError("Bluetooth connection could not be started.");
                            }
                        }
                    } else {
                        nfcConnectionAttemptPending = false;
                        if (nfcListenerCallback && listenerStillActive) {
                            sendNfcTapEvent(device, true,
                                bluetoothSerialService.getState() == BluetoothSerialService.STATE_CONNECTED,
                                false);
                        }
                    }
                }
            }
        } catch (SecurityException e) {
            finishBonding();
            if (nfcListenerCallback) {
                nfcConnectionAttemptPending = false;
                sendNfcListenerError("Bluetooth connect permission is not granted.");
            } else {
                callbackContext.error("Bluetooth connect permission is not granted.");
            }
        }
    }

    private void finishBonding() {
        BroadcastReceiver receiver;
        synchronized (this) {
            receiver = bondStateReceiver;
            bondStateReceiver = null;
            pendingBondCallback = null;
        }
        if (bondHandler != null && bondTimeoutRunnable != null) {
            bondHandler.removeCallbacks(bondTimeoutRunnable);
            bondTimeoutRunnable = null;
        }
        if (receiver != null) {
            try {
                cordova.getActivity().unregisterReceiver(receiver);
            } catch (IllegalArgumentException e) {
                Log.w(TAG, "Bluetooth bond receiver was already unregistered", e);
            }
        }
    }

    private boolean requiresBluetoothPermission(String action) {
        return action.equals(LIST)
            || action.equals(CONNECT)
            || action.equals(CONNECT_INSECURE)
            || action.equals(GET_CONNECTED_DEVICE)
            || action.equals(DISCOVER_UNPAIRED)
            || action.equals(TAP_TO_CONNECT)
            || action.equals(ENABLE)
            || action.equals(SET_NAME);
    }

    private String[] getRequiredPermissions(String action) {
        List<String> permissions = new ArrayList<>();

        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.S) { // Android 12+ (API 31-35+)
            permissions.add(Manifest.permission.BLUETOOTH_CONNECT);
            if (action.equals(DISCOVER_UNPAIRED)) {
                permissions.add(Manifest.permission.BLUETOOTH_SCAN);
            }
        } else {
            if (action.equals(DISCOVER_UNPAIRED)) {
                permissions.add(Manifest.permission.ACCESS_FINE_LOCATION);
            }
        }
        return permissions.toArray(new String[0]);
    }

    private boolean hasBluetoothPermissions(String action) {
        for (String permission : getRequiredPermissions(action)) {
            if (!cordova.hasPermission(permission)) {
                return false;
            }
        }
        return true;
    }

    private void requestBluetoothPermissions(String action) {
        cordova.requestPermissions(this, REQUEST_BLUETOOTH_PERMISSIONS, getRequiredPermissions(action));
    }

    @Override
    public void onRequestPermissionResult(int requestCode, String[] permissions, int[] grantResults) throws JSONException {
        if (requestCode == REQUEST_STARTUP_BLUETOOTH_PERMISSIONS) {
            // Startup request has no pending JavaScript action to resume.
            return;
        }

        if (requestCode == REQUEST_BLUETOOTH_PERMISSIONS) {
            for (int result : grantResults) {
                if (result == PackageManager.PERMISSION_DENIED) {
                    if (pendingCallbackContext != null) {
                        pendingCallbackContext.error("Bluetooth permission denied by user.");
                        clearPendingAction();
                    }
                    return;
                }
            }
            // Behörighet godkänd -> kör det ursprungliga anropet igen
            if (pendingAction != null && pendingCallbackContext != null) {
                String action = pendingAction;
                CordovaArgs args = pendingArgs;
                CallbackContext callback = pendingCallbackContext;
                clearPendingAction();
                execute(action, args, callback);
            }
        }
    }

    private void clearPendingAction() {
        pendingAction = null;
        pendingArgs = null;
        pendingCallbackContext = null;
    }

    @Override
    public void onDestroy() {
        nfcCallbackContext = null;
        nfcConnectionAttemptPending = false;
        finishBonding();
        stopNfcForegroundDispatch();
        super.onDestroy();
        if (bluetoothSerialService != null) {
            bluetoothSerialService.stop();
        }
    }

    private void listBondedDevices(CallbackContext callbackContext) throws JSONException {
        JSONArray deviceList = new JSONArray();
        Set<BluetoothDevice> bondedDevices = bluetoothAdapter.getBondedDevices();

        for (BluetoothDevice device : bondedDevices) {
            deviceList.put(deviceToJSON(device));
        }
        callbackContext.success(deviceList);
    }

    private void discoverUnpairedDevices(final CallbackContext callbackContext) throws JSONException {

        final CallbackContext ddc = deviceDiscoveredCallback;

        final BroadcastReceiver discoverReceiver = new BroadcastReceiver() {

            private JSONArray unpairedDevices = new JSONArray();

            public void onReceive(Context context, Intent intent) {
                String action = intent.getAction();
                if (BluetoothDevice.ACTION_FOUND.equals(action)) {
                    BluetoothDevice device = intent.getParcelableExtra(BluetoothDevice.EXTRA_DEVICE);
                    try {
                    	JSONObject o = deviceToJSON(device);
                        unpairedDevices.put(o);
                        if (ddc != null) {
                            PluginResult res = new PluginResult(PluginResult.Status.OK, o);
                            res.setKeepCallback(true);
                            ddc.sendPluginResult(res);
                        }
                    } catch (JSONException e) {
                        // This shouldn't happen, log and ignore
                        Log.e(TAG, "Problem converting device to JSON", e);
                    }
                } else if (BluetoothAdapter.ACTION_DISCOVERY_FINISHED.equals(action)) {
                    callbackContext.success(unpairedDevices);
                    cordova.getActivity().unregisterReceiver(this);
                }
            }
        };

        Activity activity = cordova.getActivity();
        // activity.registerReceiver(discoverReceiver, new IntentFilter(BluetoothDevice.ACTION_FOUND));
        // activity.registerReceiver(discoverReceiver, new IntentFilter(BluetoothAdapter.ACTION_DISCOVERY_FINISHED));
        ContextCompat.registerReceiver(
            activity,
            discoverReceiver,
            new IntentFilter(BluetoothDevice.ACTION_FOUND),
            ContextCompat.RECEIVER_EXPORTED
        );
        ContextCompat.registerReceiver(
            activity,
            discoverReceiver,
            new IntentFilter(BluetoothAdapter.ACTION_DISCOVERY_FINISHED),
            ContextCompat.RECEIVER_EXPORTED
        );
        bluetoothAdapter.startDiscovery();
    }

    private JSONObject deviceToJSON(BluetoothDevice device) throws JSONException {
        JSONObject json = new JSONObject();
        json.put("name", device.getName());
        json.put("address", device.getAddress());
        json.put("id", device.getAddress());
        if (device.getBluetoothClass() != null) {
            json.put("class", device.getBluetoothClass().getDeviceClass());
        }
        return json;
    }

    private void connect(CordovaArgs args, boolean secure, CallbackContext callbackContext) throws JSONException {
        String macAddress = args.getString(0);
        BluetoothDevice device = bluetoothAdapter.getRemoteDevice(macAddress);
        connectToDevice(device, secure, callbackContext);
    }

    private void connectToDevice(BluetoothDevice device, boolean secure, CallbackContext callbackContext) {
        connectToDevice(device, secure, callbackContext, false);
    }

    private void connectToDevice(BluetoothDevice device, boolean secure,
                                CallbackContext callbackContext, boolean nfcListenerCallback) {
        if (device != null) {
            synchronized (this) {
                connectCallback = callbackContext;
                connectCallbackIsNfcListener = nfcListenerCallback;
                nfcConnectionAttemptPending = false;
                bluetoothSerialService.connect(device, secure);
                buffer.setLength(0);
            }

            if (callbackContext != null) {
                PluginResult result = new PluginResult(PluginResult.Status.NO_RESULT);
                result.setKeepCallback(true);
                callbackContext.sendPluginResult(result);
            }

        } else {
            callbackContext.error("Could not connect to Bluetooth device.");
        }
    }

    private boolean connectToDeviceIfIdle(BluetoothDevice device, boolean secure,
                                          CallbackContext listenerCallback) {
        synchronized (this) {
            CallbackContext previousCallback = connectCallback;
            boolean previousCallbackWasNfcListener = connectCallbackIsNfcListener;
            boolean previousNfcAttemptPending = nfcConnectionAttemptPending;

            connectCallback = listenerCallback;
            connectCallbackIsNfcListener = listenerCallback != null;
            nfcConnectionAttemptPending = listenerCallback != null || previousNfcAttemptPending;
            if (!bluetoothSerialService.connectIfIdle(device, secure)) {
                // A concurrent connection may have started since the caller
                // checked isIdle(). Preserve its callback when this attempt
                // cannot claim the Bluetooth service.
                if (connectCallback == listenerCallback) {
                    connectCallback = previousCallback;
                    connectCallbackIsNfcListener = previousCallbackWasNfcListener;
                }
                nfcConnectionAttemptPending = previousNfcAttemptPending;
                return false;
            }

            buffer.setLength(0);
            if (listenerCallback != null) {
                PluginResult result = new PluginResult(PluginResult.Status.NO_RESULT);
                result.setKeepCallback(true);
                listenerCallback.sendPluginResult(result);
                sendNfcConnectionProgress(device, "connecting");
            }
            return true;
        }
    }

    // The Handler that gets information back from the BluetoothSerialService
    // Original code used handler for the because it was talking to the UI.
    // Consider replacing with normal callbacks
    private final Handler mHandler = new Handler() {

         public void handleMessage(Message msg) {
             switch (msg.what) {
                 case MESSAGE_READ:
                    buffer.append((String)msg.obj);

                    if (dataAvailableCallback != null) {
                        sendDataToSubscriber();
                    }

                    break;
                 case MESSAGE_READ_RAW:
                    if (rawDataAvailableCallback != null) {
                        byte[] bytes = (byte[]) msg.obj;
                        sendRawDataToSubscriber(bytes);
                    }
                    break;
                 case MESSAGE_STATE_CHANGE:

                    if(D) Log.i(TAG, "MESSAGE_STATE_CHANGE: " + msg.arg1);
                    switch (msg.arg1) {
                        case BluetoothSerialService.STATE_CONNECTED:
                            Log.i(TAG, "BluetoothSerialService.STATE_CONNECTED");
                            notifyConnectionSuccess();
                            break;
                        case BluetoothSerialService.STATE_CONNECTING:
                            Log.i(TAG, "BluetoothSerialService.STATE_CONNECTING");
                            break;
                        case BluetoothSerialService.STATE_LISTEN:
                            Log.i(TAG, "BluetoothSerialService.STATE_LISTEN");
                            break;
                        case BluetoothSerialService.STATE_NONE:
                            Log.i(TAG, "BluetoothSerialService.STATE_NONE");
                            break;
                    }
                    break;
                case MESSAGE_WRITE:
                    //  byte[] writeBuf = (byte[]) msg.obj;
                    //  String writeMessage = new String(writeBuf);
                    //  Log.i(TAG, "Wrote: " + writeMessage);
                    break;
                case MESSAGE_DEVICE_NAME:
                    Log.i(TAG, msg.getData().getString(DEVICE_NAME));
                    break;
                case MESSAGE_TOAST:
                    String message = msg.getData().getString(TOAST);
                    notifyConnectionLost(message);
                    break;
             }
         }
    };

    private synchronized void notifyConnectionLost(String error) {
        nfcConnectionAttemptPending = false;
        if (connectCallback != null) {
            if (connectCallbackIsNfcListener) {
                sendNfcListenerError(error);
            } else {
                connectCallback.error(error);
            }
            connectCallback = null;
            connectCallbackIsNfcListener = false;
        }
    }

    private synchronized void notifyConnectionSuccess() {
        nfcConnectionAttemptPending = false;
        if (connectCallback != null) {
            PluginResult result;
            if (connectCallbackIsNfcListener) {
                JSONObject event = new JSONObject();
                try {
                    event.put("event", "connected");
                    BluetoothDevice device = bluetoothSerialService.getConnectedDevice();
                    if (device != null) {
                        event.put("device", deviceToJSON(device));
                    }
                } catch (JSONException e) {
                    Log.e(TAG, "Could not create NFC connection event", e);
                }
                result = new PluginResult(PluginResult.Status.OK, event);
            } else {
                result = new PluginResult(PluginResult.Status.OK);
            }
            result.setKeepCallback(true);
            connectCallback.sendPluginResult(result);
        }
    }

    private void sendRawDataToSubscriber(byte[] data) {
        if (data != null && data.length > 0) {
            PluginResult result = new PluginResult(PluginResult.Status.OK, data);
            result.setKeepCallback(true);
            rawDataAvailableCallback.sendPluginResult(result);
        }
    }

    private void sendDataToSubscriber() {
        String data = readUntil(delimiter);
        if (data != null && data.length() > 0) {
            PluginResult result = new PluginResult(PluginResult.Status.OK, data);
            result.setKeepCallback(true);
            dataAvailableCallback.sendPluginResult(result);

            sendDataToSubscriber();
        }
    }

    private int available() {
        return buffer.length();
    }

    private String read() {
        int length = buffer.length();
        String data = buffer.substring(0, length);
        buffer.delete(0, length);
        return data;
    }

    private String readUntil(String c) {
        String data = "";
        int index = buffer.indexOf(c, 0);
        if (index > -1) {
            data = buffer.substring(0, index + c.length());
            buffer.delete(0, index + c.length());
        }
        return data;
    }
}
