import sys, collections

rust = {}
for line in open(sys.argv[1], errors="replace"):
    if not line.startswith("TABLE "):
        continue
    _, network, wallet, amount, kind, answer, *rest = line.split()
    if kind != "fee_included":
        continue
    values = dict(field.split("=", 1) for field in rest if "=" in field)
    rust[(network, wallet, int(amount))] = int(values["payment"]) if answer == "funded" else 0

model = {}
for path in sys.argv[2].split(","):
    for line in open(path):
        network, wallet, amount, kind, *rest = line.split()
        if kind == "candidates":
            model[(network, wallet, int(amount))] = int(rest[0])

counts = collections.Counter()
examples = collections.defaultdict(list)
for key, payment in rust.items():
    network, wallet, amount = key
    pools = "ironwood" if "O" not in wallet else "orchard" if "I" not in wallet else "mixed"
    expected = model[key]
    verdict = "same" if payment == expected else "rust pays more" if payment > expected else "rust pays less"
    counts[(network, pools, verdict)] += 1
    if verdict != "same" and len(examples[(network, pools, verdict)]) < 8:
        examples[(network, pools, verdict)].append((wallet, amount, payment, expected))
for group in sorted(counts):
    print(counts[group], *group)
for group, items in examples.items():
    print("==", group)
    for item in items:
        print("  wallet %s amount %d rust %d model %d" % item)
