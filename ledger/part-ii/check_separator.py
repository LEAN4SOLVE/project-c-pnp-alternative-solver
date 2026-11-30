"""Exact replay of the signed-cut separator in Part II, items II-001 and II-002.

A row is a nonempty bit mask of variables. A moment is an integer numerator
over a shared positive denominator. The output is a list of (row index, sign)
or None. Only a strict deficit below two counts as separation.
"""
from itertools import combinations, product
from random import Random


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def separate(rows, scores, denominator):
    if (len(rows) != len(scores) or denominator <= 0 or
            any(row <= 0 for row in rows) or len(rows) != len(set(rows)) or
            any(abs(score) > denominator for score in scores)):
        raise ValueError("expected distinct nonempty masks and moments in the unit interval")
    occurrences = {}
    for i, row in enumerate(rows):
        for bit in indices(row):
            occurrences.setdefault(bit, []).append(i)
    neighbors = [[] for _ in rows]
    pinned = set()
    for incident in occurrences.values():
        if len(incident) == 1:
            pinned.add(incident[0])
        elif len(incident) == 2:
            i, j = incident
            neighbors[i].append(j)
            neighbors[j].append(i)

    groups = []
    seen = set()
    for i in range(len(rows)):
        if i in seen:
            continue
        stack = [i]
        seen.add(i)
        group = []
        while stack:
            j = stack.pop()
            group.append(j)
            for k in neighbors[j]:
                if k not in seen:
                    seen.add(k)
                    stack.append(k)
        if pinned.isdisjoint(group):
            groups.append(group)

    # A stage stores the cost for each surviving syndrome/sign pair and a
    # predecessor for reconstruction. Nonnegative costs permit strict pruning.
    start = (0, False)
    costs = {start: 0}
    stages = []
    for group in groups:
        signature = 0
        odd = False
        base = 0
        for i in group:
            signature ^= rows[i]
            odd ^= scores[i] < 0
            base += denominator - abs(scores[i])
        cheapest = min(group, key=lambda i: abs(scores[i]))
        next_cost = dict(costs)
        parents = {state: (state, None, None) for state in costs}
        for (state, negative), cost in costs.items():
            for flip in (False, True):
                target = (state ^ signature, negative ^ odd ^ flip)
                value = cost + base + (2 * abs(scores[cheapest]) if flip else 0)
                if value < next_cost.get(target, 2 * denominator):
                    next_cost[target] = value
                    parents[target] = ((state, negative), group, cheapest if flip else None)
        stages.append(parents)
        costs = next_cost
    target = (0, True)
    if target not in costs:
        return None
    chosen = []
    for stage in reversed(stages):
        target, group, flip = stage[target]
        if group is not None:
            chosen.extend((i, -1 if (scores[i] < 0) ^ (i == flip) else 1) for i in group)
    return chosen


def brute(rows, scores, den):
    # Independent ternary enumeration. Duplicate terms in a violating list
    # cancel in pairs, as proved in the report.
    for signs in product((-1, 0, 1), repeat=len(rows)):
        if signs.count(-1) % 2 == 0:
            continue
        total = 0
        mask = 0
        for i, sign in enumerate(signs):
            if sign:
                mask ^= rows[i]
                total += den - sign * scores[i]
        if not mask and total < 2 * den:
            return True
    return False


def replay(rows, scores, den, counts):
    witness = separate(rows, scores, den)
    assert (witness is not None) == brute(rows, scores, den), (rows, scores, den, witness)
    if witness is not None:
        assert len(witness) == len({i for i, _ in witness})
        mask = 0
        cost = 0
        sign = 1
        for i, s in witness:
            mask ^= rows[i]
            sign *= s
            cost += den - s * scores[i]
        assert mask == 0 and sign == -1 and cost < 2 * den
    counts[witness is not None] += 1


if __name__ == "__main__":
    counts = [0, 0]
    for size in range(5):
        for rows in combinations(range(1, 8), size):
            for scores in product((-2, 0, 2), repeat=size):
                replay(rows, scores, 2, counts)
    rng = Random(178)
    for _ in range(400):
        rows = rng.sample(range(1, 32), rng.randrange(2, 8))
        replay(rows, [rng.randrange(-7, 8) for _ in rows], 7, counts)
    # Genuine triple supports on K4, including equality at the strict cutoff.
    k4 = [7, 25, 42, 52]
    for scores in product((-2, -1, 0, 1, 2), repeat=4):
        replay(k4, scores, 2, counts)
    print(f"{sum(counts)} exact comparisons, {counts[1]} separating witnesses, "
          f"{counts[0]} points with no strict violation")
