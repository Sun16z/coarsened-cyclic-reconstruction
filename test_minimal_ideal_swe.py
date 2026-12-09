#!/usr/bin/env python3
"""
Exact Full-SWE Collision Explorer on Minimal Ideals I of F_2[X]/(X^p - 1).

Key Identity:
Let I = <e> be a minimal ideal of dim m = ord_p(2) in R = F_2[X]/(X^p - 1),
with kernel K = ker(. x_A) = Ann(I) and dual K^perp = I^* (reciprocal ideal).
Then for any x_A in I \ {0}, the FULL split weight enumerator of C_A = {(r, x_A * r)}
is uniquely determined by the joint weight distribution of the pairing
   (y, d) |-> (wt(y), wt(d), <x_A^{-1} * y, d^rev>)  over (y, d) in I x I
via MacWilliams duality on cosets of K!

Wait: even simpler!
Let phi_A(u, v) = #{ (y, d) in I x I : wt(y) = v, wt(d) = u, [X^0](x_A^{-1} y d) = 0 }
                  - #{ ... = 1 }
                 = sum_{y in I: wt(y)=v} sum_{d in I: wt(d)=u} (-1)^{[X^0](x_A^{-1} y d)}.
Then W_{C_A}(x, y, z, w) = (1/2^m) sum_{u, v} phi_A(u, v) z^{p-v} w^v (x+y)^{p-u} (x-y)^u!
Since {(x+y)^{p-u}(x-y)^u}_{u=0..p} is a BASIS of homogeneous deg-p polynomials in (x,y),
TWO ELEMENTS x_{A1}, x_{A2} in I \ {0} HAVE THE EXACT SAME FULL SPLIT WEIGHT ENUMERATOR
IF AND ONLY IF phi_{A1}(u, v) == phi_{A2}(u, v) FOR ALL 0 <= u, v <= p !!

Let's verify this theorem at p=23 and test it at p=89 (where 2^11 - 1 = 23 * 89)!
"""

from collections import Counter


def poly_mul(a: int, b: int, p: int) -> int:
    res = 0
    while b:
        lsb = b & -b
        j = lsb.bit_length() - 1
        # cyclic shift of a by j mod p
        shifted = ((a << j) | (a >> (p - j))) & ((1 << p) - 1)
        res ^= shifted
        b ^= lsb
    return res


def poly_pow(a: int, e: int, p: int) -> int:
    res = 1
    base = a
    while e:
        if e & 1:
            res = poly_mul(res, base, p)
        base = poly_mul(base, base, p)
        e >>= 1
    return res


def poly_rev(a: int, p: int) -> int:
    res = 0
    for i in range(p):
        if (a >> i) & 1:
            res |= 1 << ((-i) % p)
    return res


def parity(x: int) -> int:
    return bin(x).count("1") & 1


def find_minimal_ideal(p: int, m: int):
    """Find a primitive idempotent e of a minimal ideal I of dim m = ord_p(2) in F_2[X]/(X^p-1)."""
    # Find a primitive p-th root of unity in F_{2^m} via trace!
    # Actually, the primitive idempotents are sums of 2-cyclotomic cosets!
    # Wait: for p=23, m=11, QR_23 is a single 2-cyclotomic coset of size 11!
    # In general, find irreducible factor f(X) of X^p - 1 of degree m, or use cyclotomic cosets.
    # For any a in 1..p-1, coset C_a = {a * 2^j mod p}.
    cosets = []
    seen = {0}
    for a in range(1, p):
        if a in seen:
            continue
        c = []
        x = a
        while x not in seen:
            seen.add(x)
            c.append(x)
            x = (2 * x) % p
        cosets.append(sorted(c))
    print(f"p={p}, m={m}: {len(cosets)} nontrivial 2-cyclotomic cosets (size {len(cosets[0])} each)")

    # Find an idempotent e (e^2 = e) of rank m by checking sums of cosets (for p=23: 2 cosets; for p=89: 8 cosets -> 256 subsets!)
    full = (1 << p) - 1
    coset_masks = [sum(1 << x for x in c) for c in cosets]
    for mask_bits in range(1, 1 << (len(cosets) + 1)):
        e = 1 if (mask_bits & 1) else 0
        for j in range(len(cosets)):
            if (mask_bits >> (j + 1)) & 1:
                e ^= coset_masks[j]
        if e == 0 or e == full:
            continue
        if poly_mul(e, e, p) == e:
            # Check rank of e (dim of ideal <e>)
            rows = [((e << s) | (e >> (p - s))) & full for s in range(p)]
            basis = []
            for r in rows:
                x = r
                for b in basis:
                    piv = b.bit_length() - 1
                    if (x >> piv) & 1:
                        x ^= b
                if x:
                    basis.append(x)
                    basis.sort(reverse=True)
            if len(basis) == m:
                print(f"  Found minimal idempotent e of dim {m}, wt(e)={bin(e).count('1')}")
                return e, basis
    raise RuntimeError("No minimal idempotent found")


def analyze_minimal_ideal(p: int, m: int, include_all_ones: bool = False):
    e, basis = find_minimal_ideal(p, m)
    full = (1 << p) - 1
    if include_all_ones:
        basis = basis + [full]
    dim = len(basis)

    # Generate all 2^dim elements of I
    elems = [0]
    for b in basis:
        elems += [x ^ b for x in elems]
    assert len(elems) == (1 << dim)

    wts = [bin(x).count("1") for x in elems]
    print(f"  Ideal dim={dim}, weight dist: {dict(sorted(Counter(wts).items()))}")

    # Find all AGL(1, Z/pZ) orbits in I \ {0} (actually elements in I whose support has size <= p//2)
    # Wait: an element a in Z/pZ* preserves I iff a is in the stabilizer of I; we canonicalize under FULL AGL(1, Z/pZ)!
    # Fast canonicalization: just check if two elements in I are AGL-equivalent
    seen = set()
    orbits = []
    # Precompute stabilizer of I in (Z/pZ)* (multipliers a such that a*e == e)
    stab = []
    for a in range(1, p):
        ae = 0
        for i in range(p):
            if (e >> i) & 1:
                ae |= 1 << ((a * i) % p)
        if ae == e:
            stab.append(a)
    print(f"  Stabilizer of I in (Z/{p}Z)* has size {len(stab)} (expected {m})")

    for x in elems:
        if x == 0 or x == full or x in seen:
            continue
        # Only elements of full rank inside the ideal (if include_all_ones, require odd weight so it has full dim m+1)
        if include_all_ones and (bin(x).count("1") % 2 == 0):
            continue
        # Generate orbit under stab * Z/pZ
        bits = [i for i in range(p) if (x >> i) & 1]
        canon = 1 << p
        for a in stab:
            for b in range(p):
                y = 0
                for t in bits:
                    y |= 1 << ((a * t + b) % p)
                seen.add(y)
                if y < canon:
                    canon = y
        orbits.append(canon)

    print(f"  Total orbits in ideal (full-rank elements): {len(orbits)}")

    # Compute exact phi_A(u, v) for each orbit representative!
    # Wait: for x_A in I^\times, y -> x_A * y is a bijection on I!
    # By our exact formula:
    #   phi_A(u, v) = sum_{y in I: wt(y)=v} sum_{d in I: wt(d)=u} (-1)^{[X^0](x_A^{-1} * y * d)}
    # Notice: [X^0](z * d) = <z, d^rev> = popcount(z & d^rev) mod 2!
    # Even faster: substitute y' = x_A^{-1} * y (so y = x_A * y')!
    # Wait: for a fixed y' in I, let c_u(y') = sum_{d in I: wt(d)=u} (-1)^{<y', d^rev>}!
    # THIS DEPENDS ONLY ON y', NOT ON A!!
    # So we precompute c_u(y') ONCE for all y' in I (in O(2^{2*dim})? Wait: 2^11 = 2048 -> 2048^2 = 4M, fast in C, or 2s in Python!)
    # Even better: c_u(y') is the Krawtchouk transform of the weight-u slice of I^* evaluated at y' — wait,
    # for each y' in I, c_u(y') is just sum_{d in I, wt(d)=u} (-1)^{popcount(y' & d^rev)}!
    # Wait: y' -> c_u(y') is invariant under cyclic shifts of y'!!
    # So we ONLY need to compute c_u(y') for ONE representative per cyclic shift orbit (2047 / p <= 89 reps!!)!
    # THAT TAKES < 0.05 SECONDS IN PYTHON!!

    # Group elems by cyclic shift orbit!
    cyc_rep = {}
    reps = []
    for x in elems:
        if x in cyc_rep:
            continue
        cur = x
        for _ in range(p):
            cyc_rep[cur] = len(reps)
            cur = ((cur << 1) | (cur >> (p - 1))) & full
        reps.append(x)
    print(f"  Cyclic orbits in I: {len(reps)}")

    # Precompute I_rev by weight u
    by_wt_rev = {}
    for x in elems:
        u = bin(x).count("1")
        by_wt_rev.setdefault(u, []).append(poly_rev(x, p))

    # For each cyclic rep r, compute c_u(r) for all u in by_wt_rev
    u_list = sorted(by_wt_rev.keys())
    c_table = []
    for r in reps:
        row = []
        for u in u_list:
            s = 0
            for dr in by_wt_rev[u]:
                s += -1 if (bin(r & dr).count("1") & 1) else 1
            row.append(s)
        c_table.append(tuple(row))

    # Now for each orbit representative x_A, compute phi_A(u, v) = sum_{y' in I: wt(x_A * y') = v} c_u(y')!
    # Wait: x_A * y' depends only on cyclic orbit of y' (each orbit has size p if y' != 0, else 1)!
    # SO phi_A TAKES LITERALLY O(#reps) = O(89) OPERATIONS PER x_A!!
    by_phi = {}
    for x_A in orbits:
        phi = {}
        for idx, r in enumerate(reps):
            orb_sz = 1 if (r == 0 or r == full) else p
            v = bin(poly_mul(x_A, r, p)).count("1")
            if v not in phi:
                phi[v] = [0] * len(u_list)
            row = c_table[idx]
            pv = phi[v]
            for j in range(len(u_list)):
                pv[j] += orb_sz * row[j]
        key = tuple((v, tuple(phi[v])) for v in sorted(phi.keys()))
        by_phi.setdefault(key, []).append(x_A)

    cols = [grp for grp in by_phi.values() if len(grp) > 1]
    print(f"  >>> FULL SWE COLLISION CLASSES inside this ideal: {len(cols)}")
    for grp in cols:
        print(f"      class size {len(grp)}, weights={[bin(x).count('1') for x in grp]}")
        for x in grp:
            # Check if x is AGL-equivalent to another in grp (e.g. via non-stabilizer multiplier? No, non-stab leaves I!)
            print(f"        w={bin(x).count('1')}: {[i for i in range(p) if (x >> i) & 1]}")


if __name__ == "__main__":
    print("=== Testing p=23 (m=11), dim 11 (even Golay) ===")
    analyze_minimal_ideal(23, 11, include_all_ones=False)
    print("\n=== Testing p=23 (m=11), dim 12 (full Golay) ===")
    analyze_minimal_ideal(23, 11, include_all_ones=True)
    print("\n=== Testing p=89 (m=11), dim 11 (minimal ideal of Z/89Z!) ===")
    analyze_minimal_ideal(89, 11, include_all_ones=False)
    print("\n=== Testing p=89 (m=11), dim 12 (minimal ideal + <1> of Z/89Z!) ===")
    analyze_minimal_ideal(89, 11, include_all_ones=True)
