import re, sys, collections

def normalize_rust(fields):
    kind = fields[0]
    values = dict(field.split("=", 1) for field in fields[1:] if "=" in field)
    if kind == "funded":
        change = sum(int(part.split(":")[1]) for part in values["change"].split(",") if part)
        return ("funded", int(values["payment"]), int(values["orchard_inputs"]),
                int(values["ironwood_inputs"]), int(values["fee"]), change)
    if kind == "insufficient":
        return ("insufficient", int(values["required"]), int(values["available"]))
    if kind == "nopayment":
        return ("nopayment", int(values["smallest_debit"]))
    return ("other", " ".join(fields))

rust = {}
for path in sys.argv[1].split(","):
    for line in open(path, errors="replace"):
        if not line.startswith("TABLE "):
            continue
        _, network, wallet, amount, kind, *rest = line.split()
        rust[(network, wallet, int(amount), kind)] = normalize_rust(rest)

model = {}
for path in sys.argv[2].split(","):
    for line in open(path):
        network, wallet, amount, kind, *rest = line.split()
        model[(network, wallet, int(amount), kind)] = tuple([rest[0]] + [int(x) for x in rest[1:]])

counts = collections.Counter()
examples = collections.defaultdict(list)
for key, answer in rust.items():
    network, wallet, amount, kind = key
    group = (network, "ironwood" if "O" not in wallet else "orchard" if "I" not in wallet else "mixed", kind)
    if key not in model:
        counts[group + ("missing",)] += 1
        continue
    expected = model[key]
    if kind == "ordinary":
        same = answer == expected
    elif answer[0] == "funded":
        same = expected == ("funded", answer[1], answer[4])
    elif answer[0] == "insufficient":
        same = expected == ("insufficient", answer[2]) and answer[1] == amount
    else:
        same = expected == answer
    counts[group + ("same" if same else "different",)] += 1
    if not same and len(examples[group]) < 6:
        examples[group].append((key, answer, expected))
    if kind == "fee_included":
        found = answer[1] if answer[0] == "funded" else 0
        candidate = model[(network, wallet, amount, "candidates")][0]
        candidate = int(candidate)
        counts[group[:2] + ("candidates", "more" if candidate > found else "same" if candidate == found else "less")] += 1
        if candidate > 0:
            ordinary = rust.get((network, wallet, candidate, "ordinary")) if candidate % 1000 == 0 else None
            if ordinary is not None:
                funds = ordinary[0] == "funded" and ordinary[1] + ordinary[4] <= amount
                counts[group[:2] + ("selector funds candidate", str(funds))] += 1
for group in sorted(counts):
    print(counts[group], *group)
for group, items in examples.items():
    print("==", group)
    for item in items:
        print("  ", item)
