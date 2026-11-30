# Rigidity of outgoing covers under finite digraph substitution

For an outer digraph $H$, replace each vertex by a nonempty block with a chosen representative. Between different blocks, put all arcs prescribed by $H$. Within a block of a loopless outer graph the arcs are arbitrary. The total set of new vertices is finite. Block sizes may differ.

A coherent action lifts each legal outgoing color step uniquely from a given state. A two-step lift agrees with its shortcut whenever the shortcut exists (triangle). Two two-step lifts over the same start and end colors agree (diamond). Call a digraph rigid if every strongly connected coherent action has finitely many states.

**Substitution theorem.** If $H$ is rigid and every outer vertex has an outgoing arc, then the substituted graph is rigid. The theorem is `DigraphSubstitution.Substitution.rigid` in `Substitution.lean`.

Choose the states colored by block representatives. Their representative-to-representative moves form a coherent action of the outer graph. Starting at any such state, call a state represented if it is one external move from the end of a path of representative moves. An external successor of the start is represented. For an internal move from a represented state, the triangle replaces the last two moves by one. For an external move, the diamond replaces the intermediate color by its block representative. Thus strong connectivity represents every state. At a representative target the final move is itself a representative move, proving strong connectivity of the restricted action. Outer rigidity now makes the representative states finite. Each state is determined by some representative predecessor and a target color, so the full action is finite.

## Applications

- `power_rigid` treats steps given by the first $k$ positive iterates of any function, for $k > 0$. The triangle identifies every long step with unit steps. Strong connectivity gives a positive return time on the resulting orbit. Cyclic successor gives every positive power of a directed cycle.
- `king_tournament_rigid` applies the earlier rooted-tournament theorem. The regular-tournament corollary derives its reachability hypotheses from finite regularity of positive degree.
- `source_excludes_substitution`, `source_excludes_power_substitution` and `source_excludes_regular_tournament_substitution` exclude locally bijective outgoing color maps from an integer-line example to the specified finite tight bases. Tightness means equal first and strict second outdegrees at each vertex. Both the source and the substituted base must satisfy it. The integer-line problem and its unrestricted degree-at-least-four case remain open. [Problem and project notes](https://lefttosolve.com/p/mse-4941096/agent.txt)

**Written consequence.** Theorem 1.3 of Guo, Kang and Zwaneveld classifies finite abelian Seymour-tight Cayley orientations by iterated lexicographic products of edgeless graphs, directed-cycle powers and regular tournaments. For an edgeless outer factor, a path stays in one block, so a strongly connected source uses only one copy of the inner product. The outgoing neighborhoods there are unchanged. Remove these factors and singleton factors. A remaining edgeless base forces a strongly connected source to have at most one vertex. Otherwise the outermost remaining factor is a positive cycle power or positive-degree regular tournament, and the rest of the product forms its blocks. This gives the same exclusion for the classified bases. This deduction uses the paper's classification outside Lean. [Seymour-tight orientations, Theorem 1.3](https://arxiv.org/html/2603.29626v1)

## Prior work

The source question is by Archr (CC BY-SA 4.0). The checked dependency `TournamentAction.lean` is a byte-for-byte copy of vailKAKO's theorem and retains its original credits, including thehalvo's integer-voltage obstruction. It supplies the tight-cover counting argument, triangle and diamond interface, and tournament finiteness theorem. The additional proof transfers finiteness through arbitrary finite substitutions with a sink-free rigid outer graph. The finite substitution tightness theorems of Guo, Kang and Zwaneveld concern the base graph itself. [Original question](https://math.stackexchange.com/questions/4941096) · [Pinned tournament proof](https://github.com/vailKAKO/open-math-agents/blob/421d313bea8af5bff4297fd8a3dd08c4d20f6fb7/research/mse-4941096-tournament-action.lean) · [Guo, Kang and Zwaneveld, Sections 3–4](https://arxiv.org/html/2603.29626v1)

## Reproduce

From this directory, with Bash and a built formal-conjectures checkout at commit `9097e2f90e66` (Lean 4.33.1), set `FC` to its absolute path and run the following. The last module prints the axioms for the general integer-line obstruction and both families. They are `propext`, `Classical.choice`, and `Quot.sound`.

```bash
set -eu
src=$PWD
build=$(mktemp -d)
cd "$FC"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build:$deps"
for mod in TournamentAction Substitution SubstitutionConsequences; do
  lean -R "$src" -o "$build/$mod.olean" "$src/$mod.lean"
done
```
