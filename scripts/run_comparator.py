#!/usr/bin/env python3
"""Run the registry's Comparator locally, as the model entry's BUILD.txt records it
(`lake comparator --inadvisably-no-sandbox`, toolchain bin of v4.35.0-rc2 first on PATH), under a watchdog
that samples the resident memory of every process of the run and stops the run at a time or memory limit.

Usage (from the repository root):  python3 scripts/run_comparator.py [time_limit_s] [rss_limit_GiB]
Writes logs/comparator.<UTC time>.log (the Comparator's output) and logs/comparator.<UTC time>.mem.tsv
(elapsed seconds, command, resident bytes: one line per process per sample), and appends one line to
RUNLOG.txt.
"""
import os, subprocess, sys, time, signal, datetime

TO = int(sys.argv[1]) if len(sys.argv) > 1 else 2700
RSS_LIMIT = float(sys.argv[2]) * 2**30 if len(sys.argv) > 2 else 20 * 2**30
TC = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin")
env = dict(os.environ, PATH=TC + ":" + os.environ["PATH"])
stamp = datetime.datetime.utcnow().strftime("%H%M%S")
os.makedirs("logs", exist_ok=True)
out = open("logs/comparator.%s.log" % stamp, "w")
mem = open("logs/comparator.%s.mem.tsv" % stamp, "w")
start = datetime.datetime.utcnow()
p = subprocess.Popen(["lake", "comparator", "--inadvisably-no-sandbox"], stdout=out, stderr=subprocess.STDOUT,
                     env=env, start_new_session=True)
peak, why = {}, ""
t0 = time.time()
while p.poll() is None:
    time.sleep(3)
    ps = subprocess.run(["ps", "-axo", "pid=,ppid=,rss=,comm="], capture_output=True, text=True).stdout
    rows = []
    for line in ps.splitlines():
        f = line.split(None, 3)
        if len(f) == 4:
            rows.append((int(f[0]), int(f[1]), int(f[2]) * 1024, os.path.basename(f[3])))
    kids, grew = {p.pid}, True
    while grew:
        grew = False
        for pid, ppid, _, _ in rows:
            if ppid in kids and pid not in kids:
                kids.add(pid); grew = True
    el = time.time() - t0
    total = 0
    for pid, ppid, rss, comm in rows:
        if pid in kids:
            total += rss
            peak[comm] = max(peak.get(comm, 0), rss)
            if rss > 50 * 2**20:
                mem.write("%d\t%s\t%d\n" % (el, comm, rss)); mem.flush()
    peak["(sum of the run's processes)"] = max(peak.get("(sum of the run's processes)", 0), total)
    if el > TO:
        why = "WATCHDOG: time limit %d s" % TO
    elif total > RSS_LIMIT:
        why = "WATCHDOG: resident memory %.1f GiB over the limit %.1f GiB" % (total / 2**30, RSS_LIMIT / 2**30)
    if why:
        os.killpg(p.pid, signal.SIGTERM); time.sleep(5)
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        break
ec = p.wait()
wall = time.time() - t0
out.close(); mem.close()
pk = "; ".join("%s %.2f GiB" % (k, v / 2**30) for k, v in sorted(peak.items(), key=lambda kv: -kv[1]))
line = "lake comparator --inadvisably-no-sandbox | start %sZ | exit %s | wall_s %.0f | peak resident: %s | %s | log logs/comparator.%s.log\n" % (
    start.strftime("%FT%T"), ec, wall, pk, why or "no watchdog stop", stamp)
open("RUNLOG.txt", "a").write(line)
print(line)
print(open("logs/comparator.%s.log" % stamp).read()[-3000:])
