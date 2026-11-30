// Seeded growth sample. Compile with C++17. Each query concerns one vertex.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;

struct ColorClass {
    std::vector<int> degree, parent;

    explicit ColorClass(int n) : degree(n), parent(n) {
        std::iota(parent.begin(), parent.end(), 0);
    }

    int root(int u) const {
        while (parent[u] != u)
            u = parent[u];
        return u;
    }
};

bool search(const std::vector<Edge>& edges, std::size_t index, bool mono,
            std::array<ColorClass, 2>& colors) {
    if (index == edges.size())
        return true;
    auto [u, v] = edges[index];
    for (int color = 0; color <= 1; ++color) {
        // The marked vertex has degree two. Its two edges are first.
        if (index == 0 && color != 0)
            continue;
        if (index == 1 && (color == 0) != mono)
            continue;
        auto& state = colors[color];
        if (state.degree[u] == 2 || state.degree[v] == 2)
            continue;
        int a = state.root(u), b = state.root(v);
        if (a == b)
            continue;
        ++state.degree[u];
        ++state.degree[v];
        state.parent[a] = b;
        if (search(edges, index + 1, mono, colors))
            return true;
        state.parent[a] = a;
        --state.degree[u];
        --state.degree[v];
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && std::string(argv[1]) != "mono")) {
        std::cerr << "Usage: sample [mono]\n";
        return 2;
    }
    const bool mono = argc == 2;
    std::mt19937 rng(931);
    int marks = 0;
    for (int n = 5; n <= 22; ++n) {
        for (int draw = 0; draw < 5000; ++draw) {
            std::vector<int> degree(n);
            std::vector<Edge> edges;
            for (int u = 1; u < n; ++u) {
                std::vector<int> eligible;
                for (int v = 0; v < u; ++v)
                    if (degree[v] < 4)
                        eligible.push_back(v);
                std::shuffle(eligible.begin(), eligible.end(), rng);
                int limit = rng() % 10 == 0 ? 1 : 2;
                for (int i = 0; i < std::min(limit, int(eligible.size())); ++i) {
                    int v = eligible[i];
                    edges.emplace_back(v, u);
                    ++degree[v];
                    ++degree[u];
                }
            }
            for (int mark = 0; mark < n; ++mark) {
                if (degree[mark] != 2)
                    continue;
                ++marks;
                auto ordered = edges;
                std::stable_partition(ordered.begin(), ordered.end(), [mark](Edge e) {
                    return e.first == mark || e.second == mark;
                });
                std::array<ColorClass, 2> colors{ColorClass(n), ColorClass(n)};
                if (!search(ordered, 0, mono, colors)) {
                    std::cerr << "Infeasible: n=" << n << ", draw=" << draw
                              << ", mark=" << mark << '\n';
                    return 1;
                }
            }
        }
    }
    std::cout << "90000 draws, " << marks << " feasible marked queries ("
              << (mono ? "monochromatic" : "mixed") << ")\n";
}
