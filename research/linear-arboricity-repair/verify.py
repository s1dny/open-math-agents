"""Finite verification of the constructions in README.md. Run without Python -O."""
from collections import deque
from itertools import permutations, product


def adjacency(n, edges):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and v not in graph[u]
        graph[u].add(v)
        graph[v].add(u)
    return graph


def distances(graph, starts, removed=None):
    dist = {v: 0 for v in starts}
    queue = deque(dist)
    while queue:
        v = queue.popleft()
        for w in graph[v]:
            if w != removed and w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


def linear(n, coloring):
    for color in (0, 1):
        graph = adjacency(n, [e for e in coloring if coloring[e] == color])
        if max(map(len, graph)) > 2:
            return False
        # A max-degree-two graph peels down to its cycle components.
        leaves = deque(v for v in range(n) if len(graph[v]) == 1)
        while leaves:
            v = leaves.popleft()
            for w in graph[v]:
                graph[w].remove(v)
                if len(graph[w]) == 1:
                    leaves.append(w)
            graph[v].clear()
        if any(graph):
            return False
    return True


def check_graph(n, edges):
    graph = adjacency(n, edges)
    assert max(map(len, graph)) == 4
    for removed in range(n):
        assert len(distances(graph, [(removed + 1) % n], removed)) == n - 1
    remaining = set(range(n))
    while remaining:
        low = {v for v in remaining if len(graph[v] & remaining) <= 2}
        assert low
        remaining -= low
    return graph


def radius_example(depth):
    children = {}
    layer = [0, 1]
    next_id = 2
    for level in range(depth):
        next_layer = []
        for v in layer:
            count = 2 if level == 0 else 3
            children[v] = tuple(range(next_id, next_id + count))
            next_id += count
            next_layer.extend(children[v])
        layer = next_layer
    leaves = set(layer)

    def tree_colors(mixed):
        colors = {}
        incoming = {}
        for v, group in children.items():
            reds = (1 if mixed else 2) if v < 2 else 2 - (incoming[v] == 0)
            for i, w in enumerate(group):
                incoming[w] = int(i >= reds)
                colors[v, w] = incoming[w]
        return colors

    old = tree_colors(False)
    new = tree_colors(True)
    for i, v in enumerate(layer):
        w = layer[(i + 1) % len(layer)]
        a, b = next_id, next_id + 1
        next_id += 2
        link = {(v, a): i % 2, (a, b): 1 - i % 2, (w, b): i % 2}
        old.update(link)
        new.update(link)
    check_graph(next_id, old)
    assert linear(next_id, old)
    x, y = next_id, next_id + 1
    new.update({(0, x): 0, (1, x): 1, (0, y): 1, (1, y): 0})
    graph = check_graph(next_id + 2, new)
    assert linear(next_id + 2, new)
    dist = distances(graph, [0, 1, x, y])
    boundary = [(v, w) for v, group in children.items() for w in group if w in leaves]
    assert all(min(dist[v], dist[w]) == depth - 1 for v, w in boundary)

    # Independently propagate possible colors from frozen leaf edges inwards.
    # Impose only the two-red quota at internal nonroots, relaxing acyclicity.
    possible = {(v, w): {old[v, w]} for v, w in boundary}
    for v, group in reversed(children.items()):
        choices = product(*(possible[v, w] for w in group))
        red_counts = {assignment.count(0) for assignment in choices}
        if v in (0, 1):
            assert red_counts == {2}
        else:
            parent_colors = {p for p in (0, 1) if 2 - (p == 0) in red_counts}
            for child in group:
                assert child > v
            parent = graph[v] & set(range(v))
            assert len(parent) == 1
            possible[parent.pop(), v] = parent_colors
    print(f"depth {depth}: {len(graph)} vertices, frozen boundary forces two red roots")


def order_example():
    paths = ((4, 3, 0, 1, 2, 5, 6), (4, 2, 0, 7, 5, 1, 3, 6))
    witness = {tuple(sorted(edge)): c for c, path in enumerate(paths)
               for edge in zip(path, path[1:])}
    assert len(witness) == 13 and linear(8, witness)
    check_orders(list(witness), 192)
    other = "01 02 03 07 12 14 15 23 26 34 35 46 47"
    check_orders([tuple(map(int, pair)) for pair in other.split()], 96)


def check_orders(edges, expected):
    graph = adjacency(8, edges)
    # Eliminate global color exchange by fixing the first edge.
    colorings = []
    for tail in product((0, 1), repeat=len(edges) - 1):
        coloring = dict(zip(edges, (0,) + tail))
        if linear(8, coloring):
            colorings.append(coloring)
    orders = 0
    for order in permutations(range(8)):
        later = [graph[v].intersection(order[i+1:]) for i, v in enumerate(order)]
        if any(len(ns) > 2 for ns in later):
            continue
        orders += 1
        pairs = [[tuple(sorted((v, w))) for w in ns]
                 for v, ns in zip(order, later) if len(ns) == 2]
        assert all(any(c[e] == c[f] for e, f in pairs) for c in colorings)
    assert orders == expected and len(colorings) == 12
    print(f"eight vertices: {orders} orders, {len(colorings)} colorings up to swap, zero compatible pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks")
    for depth in range(2, 6):
        radius_example(depth)
    order_example()
