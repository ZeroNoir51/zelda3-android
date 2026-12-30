package com.dishii.zelda3;

import android.app.Activity;
import android.app.AlertDialog;
import android.app.PendingIntent;
import android.app.ProgressDialog;
import android.content.BroadcastReceiver;
import android.content.Context;
import android.content.DialogInterface;
import android.content.Intent;
import android.content.IntentFilter;
import android.content.SharedPreferences;
import android.content.pm.PackageInstaller;
import android.net.Uri;
import android.os.Build;
import android.os.SystemClock;
import android.util.Log;
import android.widget.Toast;

import org.json.JSONArray;
import org.json.JSONException;
import org.json.JSONObject;

import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.security.MessageDigest;
import java.text.ParseException;
import java.text.SimpleDateFormat;
import java.util.Locale;
import java.util.TimeZone;

/**
 * Looks on GitHub for a newer release, test or official, when the game starts,
 * and offers to install it. Without a connection nothing happens. Android asks
 * for confirmation itself, and refuses an APK signed with another key.
 */
final class UpdateChecker {

    private static final String TAG = "Zelda3Update";
    private static final String REPO = "ZeroNoir51/zelda3-android";
    private static final String API = "https://api.github.com/repos/" + REPO + "/releases?per_page=30";
    private static final String FILES = "https://github.com/" + REPO + "/releases/download/";
    private static final String PREFS = "updates", SKIPPED = "skipped";
    private static final long MAX_SIZE = 200L << 20;
    // An answer that takes longer is not shown, the player is already playing.
    private static final long PATIENCE_MS = 12000;

    /** A release that can be installed. */
    static final class Release {
        String tag, url, sha256;
        boolean test;
        long published, size;
    }

    private final Activity activity;
    private final boolean spanish = "es".equals(Locale.getDefault().getLanguage());
    private BroadcastReceiver receiver;
    private ProgressDialog progress;
    private volatile boolean cancelled;
    private Release waiting;   // for the permission to install

    UpdateChecker(Activity activity) {
        this.activity = activity;
    }

    void start() {
        final long started = SystemClock.elapsedRealtime();
        new Thread("update check") {
            @Override
            public void run() {
                try {
                    final Release r = findNewer(new JSONArray(new String(read(API), "UTF-8")),
                            BuildConfig.RELEASE_TAG, BuildConfig.BUILD_TIME);
                    if (r == null || r.tag.equals(prefs().getString(SKIPPED, null))
                            || SystemClock.elapsedRealtime() - started > PATIENCE_MS) return;
                    post(new Runnable() {
                        @Override
                        public void run() {
                            ask(r);
                        }
                    });
                } catch (Exception e) {
                    Log.i(TAG, "No answer about updates: " + e);
                }
            }
        }.start();
    }

    /** The latest release published after the one with the tag |own|; |built| is
     *  used if that one is not among them. Null if there is none. */
    static Release findNewer(JSONArray list, String own, long built) throws JSONException {
        long since = built;
        for (int i = 0; i < list.length(); i++) {
            JSONObject o = list.getJSONObject(i);
            if (own.equals(o.optString("tag_name"))) since = time(o.optString("published_at"));
        }
        Release best = null;
        for (int i = 0; i < list.length(); i++) {
            JSONObject o = list.getJSONObject(i);
            long published = time(o.optString("published_at"));
            if (o.optBoolean("draft") || own.equals(o.optString("tag_name")) || published <= since
                    || (best != null && published <= best.published)) continue;
            JSONArray assets = o.optJSONArray("assets");
            for (int k = 0; assets != null && k < assets.length(); k++) {
                JSONObject a = assets.getJSONObject(k);
                String url = a.optString("browser_download_url"), digest = a.optString("digest");
                // without its checksum it cannot be verified
                if (!url.startsWith(FILES) || !url.endsWith(".apk") || !digest.startsWith("sha256:")) continue;
                Release r = new Release();
                r.tag = o.optString("tag_name");
                r.test = o.optBoolean("prerelease");
                r.published = published;
                r.url = url;
                r.size = a.optLong("size");
                r.sha256 = digest.substring(7);
                best = r;
                break;
            }
        }
        return best;
    }

    private static long time(String iso) {
        SimpleDateFormat f = new SimpleDateFormat("yyyy-MM-dd'T'HH:mm:ss'Z'", Locale.US);
        f.setTimeZone(TimeZone.getTimeZone("UTC"));
        try {
            return f.parse(iso).getTime();
        } catch (ParseException e) {
            return 0;
        }
    }

    private void ask(final Release r) {
        String kind = r.test ? text("test version", "versión de prueba") : text("official version", "versión oficial");
        new AlertDialog.Builder(activity)
                .setTitle(text("New version available", "Hay una versión nueva"))
                .setMessage(r.tag + " (" + kind + ", " + (r.size + (1 << 19) >> 20) + " MB)\n"
                        + text("You have ", "Tienes ") + BuildConfig.RELEASE_TAG + ".\n\n"
                        + text("Your saves are kept. Update now?", "Tus partidas se conservan. ¿Actualizar ahora?"))
                .setPositiveButton(text("Update", "Actualizar"), new DialogInterface.OnClickListener() {
                    @Override
                    public void onClick(DialogInterface d, int which) {
                        install(r);
                    }
                })
                .setNegativeButton(text("Later", "Más tarde"), null)
                .setNeutralButton(text("Skip this version", "Omitir esta versión"), new DialogInterface.OnClickListener() {
                    @Override
                    public void onClick(DialogInterface d, int which) {
                        prefs().edit().putString(SKIPPED, r.tag).apply();
                    }
                })
                .show();
    }

    private void install(Release r) {
        if (Build.VERSION.SDK_INT < 21) {
            open(new Intent(Intent.ACTION_VIEW, Uri.parse(r.url)));
            return;
        }
        if (Build.VERSION.SDK_INT >= 26 && !activity.getPackageManager().canRequestPackageInstalls()) {
            waiting = r;
            say(text("Allow this app to install updates, then come back",
                    "Permite que esta app instale actualizaciones y vuelve"));
            open(new Intent("android.settings.MANAGE_UNKNOWN_APP_SOURCES",
                    Uri.parse("package:" + activity.getPackageName())));
            return;
        }
        download(r);
    }

    /** To be called when the activity is in front again. */
    void onResume() {
        Release r = waiting;
        if (r == null) return;
        waiting = null;
        if (Build.VERSION.SDK_INT >= 26 && activity.getPackageManager().canRequestPackageInstalls()) download(r);
    }

    private void download(final Release r) {
        cancelled = false;
        progress = new ProgressDialog(activity);
        progress.setProgressStyle(ProgressDialog.STYLE_HORIZONTAL);
        progress.setTitle(text("Downloading ", "Descargando ") + r.tag);
        progress.setMax(100);
        progress.setCanceledOnTouchOutside(false);
        progress.setOnCancelListener(new DialogInterface.OnCancelListener() {
            @Override
            public void onCancel(DialogInterface d) {
                cancelled = true;
            }
        });
        progress.show();
        new Thread("update download") {
            @Override
            public void run() {
                File file = new File(activity.getCacheDir(), "update.apk");
                try {
                    fetch(r, file);
                    if (!cancelled) commit(file);
                } catch (final Exception e) {
                    Log.w(TAG, "Update failed", e);
                    if (!cancelled) say(text("The update failed: ", "Falló la actualización: ") + e.getMessage());
                } finally {
                    file.delete();
                    post(new Runnable() {
                        @Override
                        public void run() {
                            closeProgress();
                        }
                    });
                }
            }
        }.start();
    }

    private void fetch(Release r, File file) throws Exception {
        if (r.size <= 0 || r.size > MAX_SIZE) throw new IOException("size " + r.size);
        MessageDigest sha = MessageDigest.getInstance("SHA-256");
        HttpURLConnection c = connect(r.url);
        try (InputStream in = c.getInputStream(); OutputStream out = new FileOutputStream(file)) {
            byte[] buffer = new byte[1 << 16];
            long done = 0;
            int n, shown = -1;
            while ((n = in.read(buffer)) > 0 && !cancelled) {
                done += n;
                if (done > r.size) throw new IOException("size");
                out.write(buffer, 0, n);
                sha.update(buffer, 0, n);
                final int percent = (int) (done * 100 / r.size);
                if (percent == shown) continue;
                shown = percent;
                post(new Runnable() {
                    @Override
                    public void run() {
                        if (progress != null) progress.setProgress(percent);
                    }
                });
            }
        } finally {
            c.disconnect();
        }
        if (cancelled) return;
        StringBuilder hex = new StringBuilder();
        for (byte b : sha.digest()) hex.append(String.format("%02x", b));
        if (!hex.toString().equalsIgnoreCase(r.sha256)) throw new IOException("checksum");
    }

    private void commit(File file) throws IOException {
        PackageInstaller installer = activity.getPackageManager().getPackageInstaller();
        PackageInstaller.SessionParams params =
                new PackageInstaller.SessionParams(PackageInstaller.SessionParams.MODE_FULL_INSTALL);
        params.setAppPackageName(activity.getPackageName());
        int id = installer.createSession(params);
        try (PackageInstaller.Session session = installer.openSession(id)) {
            try (InputStream in = new FileInputStream(file);
                 OutputStream out = session.openWrite("update", 0, file.length())) {
                byte[] buffer = new byte[1 << 16];
                int n;
                while ((n = in.read(buffer)) > 0) out.write(buffer, 0, n);
                session.fsync(out);
            }
            String action = activity.getPackageName() + ".UPDATE_STATUS";
            listen(action);
            int flags = PendingIntent.FLAG_UPDATE_CURRENT | (Build.VERSION.SDK_INT >= 31 ? PendingIntent.FLAG_MUTABLE : 0);
            session.commit(PendingIntent.getBroadcast(activity, id,
                    new Intent(action).setPackage(activity.getPackageName()), flags).getIntentSender());
        } catch (IOException | RuntimeException e) {
            try {
                installer.abandonSession(id);
            } catch (RuntimeException ignored) {}
            throw e;
        }
    }

    /** The system answers with the confirmation to show, or with why it failed. */
    private synchronized void listen(String action) {
        if (receiver != null) return;
        receiver = new BroadcastReceiver() {
            @Override
            public void onReceive(Context context, Intent intent) {
                int status = intent.getIntExtra(PackageInstaller.EXTRA_STATUS, PackageInstaller.STATUS_FAILURE);
                if (status == PackageInstaller.STATUS_PENDING_USER_ACTION) {
                    Intent confirm = intent.getParcelableExtra(Intent.EXTRA_INTENT);
                    if (confirm != null) open(confirm);
                } else if (status != PackageInstaller.STATUS_SUCCESS && status != PackageInstaller.STATUS_FAILURE_ABORTED) {
                    say(text("The update failed: ", "Falló la actualización: ")
                            + intent.getStringExtra(PackageInstaller.EXTRA_STATUS_MESSAGE));
                }
            }
        };
        IntentFilter filter = new IntentFilter(action);
        if (Build.VERSION.SDK_INT >= 33) activity.registerReceiver(receiver, filter, 4 /* RECEIVER_NOT_EXPORTED */);
        else activity.registerReceiver(receiver, filter);
    }

    synchronized void stop() {
        cancelled = true;
        closeProgress();
        if (receiver != null) activity.unregisterReceiver(receiver);
        receiver = null;
    }

    private void closeProgress() {
        if (progress != null) progress.dismiss();
        progress = null;
    }

    private static HttpURLConnection connect(String url) throws IOException {
        HttpURLConnection c = (HttpURLConnection) new URL(url).openConnection();
        c.setConnectTimeout(6000);
        c.setReadTimeout(15000);
        c.setRequestProperty("User-Agent", "zelda3-android");
        int code = c.getResponseCode();
        if (code != 200) {
            c.disconnect();
            throw new IOException("HTTP " + code);
        }
        return c;
    }

    private static byte[] read(String url) throws IOException {
        HttpURLConnection c = connect(url);
        try (InputStream in = c.getInputStream()) {
            ByteArrayOutputStream out = new ByteArrayOutputStream();
            byte[] buffer = new byte[8192];
            int n;
            while ((n = in.read(buffer)) > 0) {
                out.write(buffer, 0, n);
                if (out.size() > 4 << 20) throw new IOException("too long");
            }
            return out.toByteArray();
        } finally {
            c.disconnect();
        }
    }

    private SharedPreferences prefs() {
        return activity.getSharedPreferences(PREFS, Context.MODE_PRIVATE);
    }

    private void open(Intent intent) {
        try {
            activity.startActivity(intent);
        } catch (RuntimeException e) {
            Log.w(TAG, "Cannot open " + intent, e);
            say(text("The update could not be opened", "No se pudo abrir la actualización"));
        }
    }

    private void say(final String message) {
        post(new Runnable() {
            @Override
            public void run() {
                Toast.makeText(activity, message, Toast.LENGTH_LONG).show();
            }
        });
    }

    private void post(final Runnable what) {
        activity.runOnUiThread(new Runnable() {
            @Override
            public void run() {
                if (!activity.isFinishing()) what.run();
            }
        });
    }

    private String text(String en, String es) {
        return spanish ? es : en;
    }
}
