#!/usr/bin/env python3
"""Finite checks for Study v0.64: who has to prove their case?
Defaults under two-sided risk, starting point and reversal costs, reversible withdrawal
pilots against both extremes, and applying the burden of proof to the State.
Written from the prose of the study, not from the Lean files.
Uses only the Python standard library.
"""

from itertools import product


def no_worse(x, y):
    return x[0] <= y[0] and x[1] <= y[1]


def dominated(x, opts):
    return any(no_worse(y, x) and not no_worse(x, y) for y in opts)


def max_regret(x, y):
    return max(max(0, x[0] - y[0]), max(0, x[1] - y[1]))


def two_sided():
    pairs = two_sided_n = disagree = 0
    for a0, a1, b0, b1 in product(range(7), repeat=4):
        pairs += 1
        a, b = (a0, a1), (b0, b1)
        dom = no_worse(a, b)
        # Dominance iff a beats or ties b under all positive weights up to 7 (exact for values in 0..6).
        assert dom == all(
            p0 * a0 + p1 * a1 <= p0 * b0 + p1 * b1 for p0, p1 in product(range(1, 8), repeat=2)
        )
        if b0 < a0 and a1 < b1:
            two_sided_n += 1
            opts = (a, b)
            assert not dominated(a, opts) and not dominated(b, opts)
            # Lexicographic priorities choose opposite defaults.
            assert b < a and (a[1], a[0]) < (b[1], b[0])
            for p0, p1 in product(range(1, 7), repeat=2):
                assert (p0 * a0 + p1 * a1 <= p0 * b0 + p1 * b1) == (p0 * (a0 - b0) <= p1 * (b1 - a1))
            # Minimax regret compares avoidable mistakes only.
            ra, rb = max_regret(a, b), max_regret(b, a)
            assert (ra <= rb) == (a0 - b0 <= b1 - a1)
            # Count strict disagreements between minimax loss and minimax regret.
            if (max(a) < max(b) and rb < ra) or (max(b) < max(a) and ra < rb):
                disagree += 1
    # Witness from the study: A = (3, 6), B = (0, 7).
    assert max(3, 6) < max(0, 7) and max_regret((0, 7), (3, 6)) < max_regret((3, 6), (0, 7))
    # Link to v0.18: zero-cost caution dominates; any positive cost breaks dominance.
    for d in range(1, 7):
        assert no_worse((0, 0), (0, d)) and not no_worse((0, d), (0, 0))
        for c in range(1, 7):
            assert not no_worse((c, 0), (0, d)) and not no_worse((0, d), (c, 0))
    print(f"Two-sided: {pairs} pairs checked, {two_sided_n} strictly two-sided; "
          f"minimax loss and minimax regret strictly disagree in {disagree}.")


def seq_cost(T, d_con, d_sin, c_up, c_down, start_on, act_on):
    if not start_on and not act_on:
        return (0, min(T * d_sin, d_sin + c_up))
    if not start_on and act_on:
        return (c_up + min(T * d_con, d_con + c_down), c_up)
    if start_on and act_on:
        return (min(T * d_con, d_con + c_down), 0)
    return (c_down, c_down + min(T * d_sin, d_sin + c_up))


def starting_point():
    checked = zero_sym = equal_opp = pred_flips = window_flips = 0
    for T in range(1, 6):
        for d_con, d_sin, c_up, c_down in product(range(6), repeat=4):
            checked += 1
            if c_up == 0 and c_down == 0:
                zero_sym += 1
                for act in (False, True):
                    assert seq_cost(T, d_con, d_sin, 0, 0, True, act) == seq_cost(
                        T, d_con, d_sin, 0, 0, False, act
                    )
            off_wait = seq_cost(T, d_con, d_sin, c_up, c_down, False, False)
            off_leap = seq_cost(T, d_con, d_sin, c_up, c_down, False, True)
            on_wait = seq_cost(T, d_con, d_sin, c_up, c_down, True, True)
            on_leap = seq_cost(T, d_con, d_sin, c_up, c_down, True, False)
            if T * d_sin <= c_up:
                assert no_worse(off_wait, off_leap)
            if T * d_con <= c_down:
                assert no_worse(on_wait, on_leap)
            if d_con == d_sin and c_up > 0 and c_down > 0:
                equal_opp += 1
                assert max_regret(off_wait, off_leap) < max_regret(off_leap, off_wait)
                assert max_regret(on_wait, on_leap) < max_regret(on_leap, on_wait)
            if d_con + c_down <= T * d_con:
                flip = max_regret(on_leap, on_wait) < max_regret(on_wait, on_leap)
                assert flip == (c_down + min(T * d_sin, d_sin + c_up) < d_con)
                pred_flips += flip
    # Closing window (ratchet) with equal per-period harms.
    for T in range(2, 7):
        for d in range(1, 5):
            for c_up, c_down in product(range(1, 4), repeat=2):
                for c_late in range(c_down + 1, 12):
                    wait_c = (min(T * d, d + c_late), 0)
                    leap = seq_cost(T, d, d, c_up, c_down, True, False)
                    if max_regret(leap, wait_c) < max_regret(wait_c, leap):
                        window_flips += 1
    assert window_flips > 0
    # Concrete closing-window witness from the study.
    w_wait = (min(5 * 2, 2 + 8), 0)
    w_leap = seq_cost(5, 2, 2, 1, 1, True, False)
    assert max_regret(w_leap, w_wait) == 4 < 9 == max_regret(w_wait, w_leap)
    print(f"Starting point: {checked} environments; {zero_sym} zero-cost symmetric; "
          f"{equal_opp} equal-harm opposite defaults; {pred_flips} predatory-status-quo flips; "
          f"{window_flips} equal-harm closing-window flips.")


def pilot():
    reg1 = boundary = reg2 = reg3 = 0
    for n in range(2, 6):
        for T in range(2, 6):
            for d in range(1, 5):
                lim_lin = n * (T - 1) * d
                lim_max = (n * T - 1) * d
                for c_rev in range(0, n * T * d + 2):
                    M = (n * T * d, 0)
                    E = (0, n * T * d)
                    P = ((n - 1) * d, d + c_rev)
                    opts = (M, E, P)
                    # Delay cost matches Estudio51: gananciaPiloto + P[0] == gananciaTotal.
                    assert (d + n * (T - 1) * d) + P[0] == n * T * d
                    # Lexicographic extremes always pick E and M respectively.
                    assert E < P and E < M
                    assert (M[1], M[0]) < (P[1], P[0]) and (M[1], M[0]) < (E[1], E[0])
                    if c_rev < lim_lin:
                        reg1 += 1
                        assert max(P) < max(M) and max(P) < max(E)
                        assert sum(P) < sum(M) and sum(P) < sum(E)
                    elif c_rev == lim_lin:
                        boundary += 1
                        assert max(P) < max(M) and max(P) < max(E)
                        assert sum(P) == sum(M) == sum(E)
                    elif c_rev < lim_max:
                        reg2 += 1
                        assert not dominated(P, opts)
                        assert max(P) < max(M) and max(P) < max(E)
                        # Verify no positive weighted sum makes P best (checked over a dense grid
                        # and by the exact convexity criterion P0 + P1 > n*T*d).
                        assert P[0] + P[1] > n * T * d
                        for w0, w1 in product(range(25), repeat=2):
                            if w0 == 0 and w1 == 0:
                                continue
                            sP = w0 * P[0] + w1 * P[1]
                            assert sP > min(w0 * M[0] + w1 * M[1], w0 * E[0] + w1 * E[1])
                    else:
                        reg3 += 1
                        assert dominated(P, opts) and no_worse(E, P) and not no_worse(P, E)
    # Unequal harms minimax equivalence.
    unequal = 0
    for n, T, d_con, d_sin, c_rev in product(range(2, 5), range(2, 5), range(1, 5), range(1, 5), range(12)):
        unequal += 1
        M = (n * T * d_con, 0)
        E = (0, n * T * d_sin)
        P = ((n - 1) * d_con, d_sin + c_rev)
        assert (max(P) < max(M) and max(P) < max(E)) == (
            max((n - 1) * d_con, d_sin + c_rev) < min(n * T * d_con, n * T * d_sin)
        )
    # Interdependence limit (Estudio60.soloJuntas): k = 1 ruled out, 0 and 2 not.
    juntas = {e: (0 if e[0] and e[1] else 5, sum(e)) for e in product((0, 1), repeat=2)}
    vals = list(juntas.values())
    assert not dominated(juntas[(0, 0)], vals)
    assert dominated(juntas[(1, 0)], vals) and dominated(juntas[(0, 1)], vals)
    assert not dominated(juntas[(1, 1)], vals)
    print(f"Pilot: regimes ({reg1} cheap, {boundary} boundary, {reg2} minimax-only, {reg3} dominated); "
          f"{unequal} unequal-harm cases verified; soloJuntas limit confirmed.")


def state_default():
    below = above = switches = 0
    for g in range(1, 7):
        # Below the v0.59 non-coercive ceiling: f = 0.
        below += 1
        vol_h0, pro_h0 = (0, 0), (0, 0)
        vol_h1, pro_h1 = (g, 0), (0, 0)
        vol_u, pro_u = (g, 0), (0, 0)
        assert vol_h0 == pro_h0
        assert no_worse(pro_h1, vol_h1) and not no_worse(vol_h1, pro_h1)
        assert no_worse(pro_u, vol_u) and not no_worse(vol_u, pro_u)
        # Above the ceiling: f > 0.
        for f in range(1, 7):
            above += 1
            vol_h0, pro_h0 = (0, 0), (0, f)
            vol_h1, pro_h1 = (g, 0), (0, f)
            vol_u, pro_u = (g, 0), (0, f)
            assert not dominated(vol_u, (vol_u, pro_u)) and not dominated(pro_u, (vol_u, pro_u))
            # Not forcing first [1, 0] picks voluntary in h0, under doubt, AND in h1.
            for v, p in ((vol_h0, pro_h0), (vol_u, pro_u), (vol_h1, pro_h1)):
                assert (v[1], v[0]) < (p[1], p[0])
            # Protection first [0, 1] picks protector under doubt and in h1, voluntary only in h0.
            assert pro_u < vol_u and pro_h1 < vol_h1 and vol_h0 < pro_h0
            for wV, wF in product(range(1, 7), repeat=2):
                # Weighted value always strictly prefers voluntary in h0.
                assert wV * vol_h0[0] + wF * vol_h0[1] < wV * pro_h0[0] + wF * pro_h0[1]
                # Switches to protector in h1 iff wF * f <= wV * g.
                sw = (wV * pro_h1[0] + wF * pro_h1[1] <= wV * vol_h1[0] + wF * vol_h1[1])
                assert sw == (wF * f <= wV * g)
                switches += sw
    # Concrete Estudio58 societies: (gain, moral, exclusion, defense).
    gap = lambda c: max(0, c[0] + 1 - (c[1] + c[2] + c[3]))
    assert gap((3, 2, 2, 0)) == 0 and gap((5, 1, 1, 1)) == 3
    print(f"State default: {below} below-ceiling cases (protector always best); "
          f"{above} above-ceiling cases (priorities invariant to proof); "
          f"{switches} weighted trade-off switches.")


if __name__ == "__main__":
    two_sided()
    starting_point()
    pilot()
    state_default()
