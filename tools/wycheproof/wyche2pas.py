# Reads a Wycheproof testvectors_v1 JSON file on stdin and prints Pascal
# const arrays: <PREFIX>_KEYS and <PREFIX>_CASES.
#   keys:  hex public key (RSA: modulus:exponent; EC: uncompressed; Ed25519: pk)
#   cases: 'group:tcId:result:msg:sig' with result v (valid), i (invalid), a (acceptable)
import json, sys
prefix = sys.argv[1]
d = json.load(sys.stdin)
keys = []
cases = []
for gi, g in enumerate(d["testGroups"]):
    pk = g["publicKey"]
    if "modulus" in pk:
        keys.append(pk["modulus"] + ":" + pk["publicExponent"])
    elif "uncompressed" in pk:
        keys.append(pk["uncompressed"])
    else:
        keys.append(pk["pk"])
    for t in g["tests"]:
        r = {"valid": "v", "invalid": "i", "acceptable": "a"}[t["result"]]
        cases.append("%d:%d:%s:%s:%s" % (gi, t["tcId"], r, t["msg"], t["sig"]))
def arr(name, items):
    out = ["  %s: array[0..%d] of string = (" % (name, len(items) - 1)]
    for i, s in enumerate(items):
        out.append("    '%s'%s" % (s, "," if i < len(items) - 1 else ");"))
    return "\n".join(out)
print("  { %s, %s: %d groups, %d tests }" % (d.get("algorithm", ""), sys.argv[2], len(keys), len(cases)))
print(arr(prefix + "_KEYS", keys))
print(arr(prefix + "_CASES", cases))
