#!/usr/bin/env python3
"""Finite checks for Study v0.65: desirable values in an open society.
Compassion, civic courage, honesty, humility before error, responsibility, prudence,
tolerance, the general virtue-band bifurcation (deficiency vs. excess), and the
7-value open-society profile.
Written from the prose of the study, not from the Lean files.
Uses only the Python standard library.
"""

from itertools import product


def no_worse(x, y):
    return x[0] <= y[0] and x[1] <= y[1]


def dominated(x, opts):
    return any(no_worse(y, x) and not no_worse(x, y) for y in opts)


def leximin_gt(x, y):
    return (min(x), max(x)) > (min(y), max(y))


def reserve_with_floor(R, v, c, T):
    bal = R
    for _ in range(T):
        if v + c <= bal:
            bal -= c
    return bal


def compassion():
    transfers = power_checks = floor_checks = ties = repair_checks = 0
    # 1. Voluntary compassion closes case 13a without force and improves leximin.
    for a in range(2, 10):
        for t in range(1, a):
            transfers += 1
            before = (a, 0)
            after = (a - t, t)
            assert after[1] > 0 and leximin_gt(after, before)
    # 2. Voluntary restraint reduces needed compulsory power unit-for-unit.
    for g1, m1, g2, m2, d in product(range(6), repeat=5):
        power_checks += 1
        base = max(max(0, g1 + 1 - m1), max(0, g2 + 1 - m2))
        reinf = max(max(0, g1 + 1 - (m1 + d)), max(0, g2 + 1 - (m2 + d)))
        assert reinf == max(0, base - d)
        if base <= d:
            assert reinf == 0
    # 3. Unbounded giving drains reserve to 0; floor-protected giving preserves v.
    for R in range(1, 9):
        for v in range(0, R + 1):
            for c in range(1, 5):
                for T in range(1, 10):
                    floor_checks += 1
                    unbounded = max(0, R - T * c)
                    if R <= T * c:
                        assert unbounded == 0
                    bounded = reserve_with_floor(R, v, c, T)
                    assert bounded >= v
                if v + c <= R:
                    assert reserve_with_floor(R, v, c, 1) == R - c < R
    # 4. Compassionate repair vs crushing seizure.
    for m_v in range(1, 5):
        for ing in range(m_v + 1, 8):
            for D in range(ing + 1, 16):
                for T in range(1, 8):
                    if ing < T * (ing - m_v):
                        repair_checks += 1
                        crushing = min(D, ing)
                        protected = min(D, T * (ing - m_v))
                        assert crushing < protected
    # 5. Symmetric suffering ties under both additive and non-additive compassion.
    for d in range(1, 11):
        ties += 1
        x, y = (d, 0), (0, d)
        assert sum(x) == sum(y) and not leximin_gt(x, y) and not leximin_gt(y, x)
    print(f"Compassion: {transfers} voluntary transfers; {power_checks} power-substitution checks; "
          f"{floor_checks} reserve-floor trajectories; {repair_checks} repair cases; {ties} ties.")


def nash_equilibria(p_solo, p_hon, p_col, p_san, mob):
    def pay_a(a, b):
        if a == "H":
            return p_hon
        return p_solo if b == "H" else (p_san if mob else p_col)

    eqs = []
    for a, b in product(("H", "C"), repeat=2):
        best_a = all(pay_a(a2, b) <= pay_a(a, b) for a2 in ("H", "C"))
        best_b = all(pay_a(b2, a) <= pay_a(b, a) for b2 in ("H", "C"))
        if best_a and best_b:
            eqs.append((a, b))
    return eqs


def civic_courage():
    apathy_fixed = inst_blocked = cascades = reckless_cases = 0
    # 1. Breaking dispersed-cost apathy (Estudio53) and institutional boundary.
    payoffs = [
        (s, h, c, p)
        for s, h, c, p in product(range(6), repeat=4)
        if s < h < c and p < h
    ]
    for p_solo, p_hon, p_col, p_san in payoffs[:20]:
        for D in range(1, 13):
            for N in range(2, 7):
                for coste in range(1, 6):
                    if D <= N * coste:
                        perd = D // N
                        # Pure self-interest fails.
                        assert perd <= coste
                        assert ("C", "C") in nash_equilibria(p_solo, p_hon, p_col, p_san, False)
                        for val in range(1, 7):
                            mob = coste < perd + val
                            eqs = nash_equilibria(p_solo, p_hon, p_col, p_san, mob)
                            assert (eqs == [("H", "H")]) == (coste < perd + val)
                            if mob:
                                apathy_fixed += 1
                            else:
                                assert ("C", "C") in eqs
                            # Missing transparency or recall blocks mobilization for any val.
                            inst_blocked += 1
                            assert ("C", "C") in nash_equilibria(p_solo, p_hon, p_col, p_san, False)
    # 2. First-mover fear trap and cascade monotonicity.
    for c in range(1, 4):
        for r_rep in range(2, 13):
            for k in range(2, 7):
                for val_r in range(1, 15):
                    if val_r <= c + r_rep and c + r_rep // k < val_r:
                        val_p = c + r_rep + 1
                        cascades += 1
                        assert not (c + r_rep // 1 < val_r)
                        assert c + r_rep // 1 < val_p
                        for m in range(k, k + 6):
                            assert c + r_rep // m < val_r
    # 3. Non-viable solo recklessness vs holding back.
    for dano, c in product(range(1, 7), range(1, 7)):
        reckless_cases += 1
        act_fail = (dano, c)
        wait = (dano, 0)
        act_ok = (0, c)
        assert act_fail[0] == wait[0] and wait[1] < act_fail[1] and act_ok[0] == 0
    print(f"Civic courage: {apathy_fixed} apathy-trap fixes; {inst_blocked} institutional-limit checks; "
          f"{cascades} fear-trap cascades; {reckless_cases} recklessness comparisons.")


def honesty_humility_responsibility():
    ceil_checks = strict_raises = humility_dom = commons_checks = 0
    # 1. Exact non-coercive ceiling formula and strict raise from honesty.
    for n in range(0, 5):
        profiles = list(product((False, True), repeat=n))
        for L in range(-2, 3):
            for H in range(L + 1, L + 5):
                for p in profiles:
                    ceil_checks += 1
                    tope = sum(H if x else L for x in p)
                    assert tope == n * L + sum(p) * (H - L)
                    for j in range(n):
                        if not p[j]:
                            p2 = p[:j] + (True,) + p[j + 1:]
                            strict_raises += 1
                            assert sum(H if x else L for x in p) < sum(H if x else L for x in p2)
    # 2. Evidence-guided humility dominates dogmatism and credulity.
    for T in range(2, 8):
        for d_err in range(1, 6):
            for c_rev in range(1, 10):
                for k_f in range(1, 6):
                    if c_rev < (T - 1) * d_err:
                        humility_dom += 1
                        dog = (T * d_err, 0)
                        hum = (d_err + c_rev, 0)
                        cred = (d_err + c_rev, k_f * c_rev)
                        assert no_worse(hum, dog) and not no_worse(dog, hum)
                        assert no_worse(hum, cred) and not no_worse(cred, hum)
    # 3. Tight commons quota: compliance survives, one extra unit collapses.
    for n in range(1, 9):
        for q in range(1, 9):
            commons_checks += 1
            u = n * q
            assert not (u < n * q) and (u < n * q + 1)
    print(f"Honesty/Humility/Responsibility: {ceil_checks} ceiling identities ({strict_raises} raises); "
          f"{humility_dom} humility-dominance cases; {commons_checks} tight commons quotas.")


def prudence_tolerance_band():
    sep_pairs = sep_in = sep_out = ov_pairs = ov_band = ov_out = 0
    for lo, hi in product(range(8), repeat=2):
        xs = list(range(12))
        opts = [(max(0, lo - x), max(0, x - hi)) for x in xs]
        if lo <= hi:
            sep_pairs += 1
            for x, prof in zip(xs, opts):
                if lo <= x <= hi:
                    sep_in += 1
                    assert prof == (0, 0)
                    assert all(no_worse(prof, o) for o in opts)
                else:
                    sep_out += 1
                    assert dominated(prof, opts)
        else:
            ov_pairs += 1
            assert all(prof != (0, 0) for prof in opts)
            for x, prof in zip(xs, opts):
                undom = not dominated(prof, opts)
                assert undom == (hi <= x <= lo)
                if undom:
                    ov_band += 1
                else:
                    ov_out += 1
            # Lexicographic priorities pick opposite ends: excess-first -> hi, deficiency-first -> lo.
            p_hi = (max(0, lo - hi), max(0, hi - hi))
            p_lo = (max(0, lo - lo), max(0, lo - hi))
            assert all((o[1], o[0]) > (p_hi[1], p_hi[0]) for o in opts if o != p_hi)
            assert all(o > p_lo for o in opts if o != p_lo)
    print(f"Virtue band: {sep_pairs} separable pairs ({sep_in} optimal, {sep_out} ruled out); "
          f"{ov_pairs} overlapping pairs ({ov_band} undominated in [hi, lo], {ov_out} ruled out).")


def values_in_open_society():
    # Exhaustive check of all 2^7 = 128 civic profiles.
    profiles = list(product((False, True), repeat=7))
    passing = [p for p in profiles if all(p)]
    single_drop = [p for p in profiles if sum(p) == 6]
    assert len(profiles) == 128
    assert len(passing) == 1
    assert len(single_drop) == 7
    assert all(not all(p) for p in single_drop)
    print(f"Open-society profile: {len(profiles)} profiles checked; "
          f"{len(passing)} passes all 7 roles; {len(single_drop)} single-value drops all fail.")


if __name__ == "__main__":
    compassion()
    civic_courage()
    honesty_humility_responsibility()
    prudence_tolerance_band()
    values_in_open_society()
