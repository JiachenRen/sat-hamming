"""Finite controls for the two reductions. Use Python 3.9+."""
from itertools import product


def words(n):
    return list(product((0, 1), repeat=n))


def accepted(clauses, bits):
    return all(tuple(bits[i] for i in ix) != banned for ix, banned in clauses)


def padding():
    count = 0
    for i, j, l in product(range(3), repeat=3):
        ix = (i, 3 if j == i else j, 4 if l in (i, j) else l)
        assert len(set(ix)) == 3
        for ban in words(3):
            clauses = []
            for a, b, c in words(3):
                reconstructed = (a, a if j == i else b, a if l == i else b if l == j else c)
                if reconstructed == ban:
                    clauses.append((ix, (a, b, c)))
            for x in words(5):
                assert accepted(clauses, x) == ((x[i], x[j], x[l]) != ban)
                count += 1
    return count


def chains():
    count = 0
    for size in (2, 4):
        for flags in words(size):
            possible = False
            for h in words(size + 1):
                ok = h[0] == 1 and h[-1] == 0 and all(
                    h[i] <= h[i+1] or flags[i] for i in range(size))
                possible |= ok
                count += 1
            assert possible == any(flags)
    return count


def labels():
    # k=1. Encoding 4*a + 2*b + c for a in [0,4), with the sign in bit 1 of a.
    return list(product(range(4), range(2), range(2)))


def parity():
    rows = labels()
    masks = words(3)
    index = {v: i for i, v in enumerate(masks)}
    codes = []
    for a, b, c in rows:
        expected = tuple((a//2 + (a%2)*r + b*s + c*t) % 2 for r,s,t in masks)
        feasible = []
        for v in words(8):
            if (all(v[index[r,0,0]] == (a//2 ^ (a%2)*r) for r in range(2))
                and all(v[index[r,s,0]] == (v[index[r,0,0]] ^ b*s) for r,s in words(2))
                and all(v[index[r,s,t]] == (v[index[r,s,0]] ^ c*t) for r,s,t in masks)):
                feasible.append(v)
        assert feasible == [expected]
        codes.append(expected)
    worst = 8
    for reply in words(8):
        d = [sum(i != j for i,j in zip(reply, v)) for v in codes]
        assert sum((8 - 2*x)**2 for x in d[:8]) == 64
        assert all(d[i] + d[i+8] == 8 for i in range(8))
        worst = min(worst, max(d))
    return len(rows)*256, worst


def lookup():
    # For each possible table on the two-element last axis, test every
    # possible scratch table and input, including unused trailing bits.
    count = 0
    for t in words(4):
        for c, d in product(range(2), range(3)):
            for x in words(2):
                extensions = [s for s in words(4)
                              if all(s[i] == t[i] for i in range(4))
                              and all(x[i] == s[2*c+i] for i in range(d))]
                assert bool(extensions) == (x[:d] == t[2*c:2*c+d])
                count += 16
    return count


def pruning():
    # Exhaust every truth set on four variables. When possible deliberately
    # delete a live row while retaining a different live row.
    cuts = live_cuts = 0
    for mask in range(1 << 16):
        current = [0]
        for depth in range(1, 5):
            current = [2*i+b for i in current for b in range(2)]
            def live(i):
                length = 1 << (4-depth)
                return bool((mask >> (i*length)) & ((1 << length)-1))
            while len(current) >= 4:
                flags = list(map(live, current[:4]))
                if sum(flags) >= 2:
                    j = flags.index(True)
                    live_cuts += 1
                else:
                    j = flags.index(False)
                del current[j]
                cuts += 1
                assert any(map(live, current)) == bool(mask)
        assert any(mask & (1 << i) for i in current) == bool(mask)
    return cuts, live_cuts


def parameters():
    count = 0
    for n, p in product(range(256), (1, 2, 3, 11, 100, 100000)):
        scale = p*(2*n+13)
        s = 1 << scale.bit_length()
        e = n + (n+8)*s*s + 3
        N = s**6 + e + 2
        assert p*(e+3) < s**3
        assert (p-1)**2*N < (p*(s**3-e-2))**2
        assert N <= 2*(2*scale)**6+2
        count += 1
    return count


def phase_gate():
    """Charge all selected-group wires, including both values of D."""
    checked = 0
    for bits in words(4):
        for a, b, h in words(3):
            # Four prefix bits may all be unrelated across phases.
            rows = []
            for z, wanted in enumerate(bits):
                mu = z >> 1
                for x in (0, 1):
                    free, flags = [], []
                    for l, v in words(2):
                        c, t = int(l == h), int(x == v)
                        signal = int((c ^ mu) + (t ^ mu) + mu >= 2)
                        assert signal == ((c & t) ^ mu)
                        if not c:
                            free.append(signal)
                    for p in range(4):
                        def flag(group, val):
                            return val if z == p else int((z ^ p) != group)
                        left = [flag(1, int(i == a)) for i in range(2)]
                        right = [flag(2, int(j == b)) for j in range(2)]
                        data = {(l, v): flag(3, int(h == l and x == v)) for l, v in words(2)}
                        free.extend([left[1-a], right[1-b], data[1-h, 0], data[1-h, 1]])
                        for i, j, l in words(3):
                            # Choose the specified prefix at the active address.
                            t = bits[p] if (i, j, l) == (a, b, h) else i ^ j ^ l
                            flags.append(left[i] and right[j] and data[l, 1-t])
                    assert (not any(flags)) == (x == wanted)
                    if x == wanted:
                        rows.append(free)
                    checked += 1
            assert all(sum(column) == 2 for column in zip(*rows))
    return checked


def fourier():
    def field(x, y, q, modulus):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & q:
                x ^= modulus
            y >>= 1
        return z
    checked = 0
    for q, modulus in [(4, 7), (16, 19)]:
        m = q - 1
        t3 = [field(t, field(t, t, q, modulus), q, modulus) for t in range(1, q)]
        chi = [[(-1)**bin(a & t).count("1") for t in range(q)] for a in range(q)]
        for j in range(1 << min(m, 7)):
            x = [1-2*((j >> (i % 7)) & 1) for i in range(m)]
            y = x[::-1]
            s2 = s4 = mixed2 = gain = 0
            for a in range(q):
                p = sum(i*t for i, t in zip(x, chi[a][1:]))
                vals = [sum(y[i]*chi[a][i+1]*chi[d][t3[i]] for i in range(m)) for d in range(q)]
                assert sum(vals) == 0
                s2 += sum(v*v for v in vals)
                s4 += sum(v**4 for v in vals)
                mixed2 += sum((p+v)**2 for v in vals)
                gain += sum(abs(p+v) for v in vals)
            assert (s2, s4, mixed2) == (q*q*m, q*q*(3*m*m-2*m), 2*q*q*m)
            assert 4*gain >= q*q*int(q**0.5)
            checked += 1
    return checked


def enlarged():
    count = 0
    for d in [2, 4, 8, 16]:
        # beta = 1/d and gamma = 2/d. Use the first even k of the proof.
        D = 14
        for e in [512, 768, 1024]:
            n = (1 << (d*e)) - 2
            k = (n+2).bit_length()*D-D
            assert k % 2 == 0 and (1 << k) == (n+2)**D
            q, r, b = 1 << k, 1 << (k//2), k//d
            lengths = [(2*k+b+i)//3 for i in range(3)]
            a, c, h = [1 << g for g in lengths]
            masked = 2*k+b+sum((g-1)*(1 << g) for g in lengths)
            for length in (0, n//2, n):
                layout = n+b+8+masked+length+10*h*length+4*a+4*c
                N = 2*(b+1)*(q-1)+layout
                assert 32*(n+b+16+11*length) <= b*r
                assert 4096*N*(N-1).bit_length() < 10000*d*b*b*q
                assert (2*(b+1)*(q-1))**2 >= (2048 << b)**d
                count += 1
    return count


def voting():
    # All nonempty mark sets on three rows. Only row 0 is live.
    batches = losses = 0
    for batch in product(range(1, 8), repeat=5):
        hits = [sum((m >> i) & 1 for m in batch) for i in range(3)]
        assert 3*max(hits) >= len(batch)
        if hits[0] == max(hits):
            assert hits[0] >= 2
            losses += 1
        batches += 1
    return batches, losses


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Padding cases", padding())
    print("Selector settings", chains())
    print("Block assignments and minimum farthest distance", parity())
    print("Scratch and prefix cases", lookup())
    print("Deletions and deliberate live deletions", pruning())
    print("Parameter pairs", parameters())

    print("Phase and prefix tests", phase_gate())
    print("Signed moment tables", fourier())
    print("Larger-radius budgets", enlarged())
    print("Batches and possible losses under ties", voting())
