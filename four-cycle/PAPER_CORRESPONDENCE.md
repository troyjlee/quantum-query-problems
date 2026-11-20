# Four-cycle detection: correspondence with the paper

This document maps the `FourCycle` library target to *A superlinear quantum query lower bound for
four-cycle detection* (draft of 19 November 2026, abbreviated [4C]). The target is Theorem 1, an
`Ω(N^{19/18})` decision lower bound for adjacency queries. The formalization is in progress; the
plan is [`FORMALIZATION_PLAN.md`](FORMALIZATION_PLAN.md). So far it covers milestone 1, the
rectangle combinatorics of §2 and of Lemma `lem:sums` (Rectangle multiplicities). Unqualified
Lean names are in the namespace `QuantumQueryProblems.FourCycle`.

## The model

- A **four-cycle** of a simple graph `G` is four pairwise distinct vertices `a, b, c, d` with the
  edges `ab, bc, cd, da` (`IsFourCycle G a b c d`); the chords `ac`, `bd` may or may not be edges,
  as in Theorem 1. `fourCycles G` is the finset of the edge sets `{ab, bc, cd, da}`, so a cycle is
  counted once, not once per traversal.
- The hard inputs live on `K_{n,n}` with public parts `L`, `U`. In Lean the parts are any finite
  types `α`, `β` (the paper's square case is `α = β = Fin n`; odd `N` will need parts of sizes
  `N/2` and `N/2 + 1`). An input is `x : α × β → Bool`, the bits of the possible edges
  `I = L × U`, and `bipGraph x` is the graph it describes on `α ⊕ β`.
- A **rectangle** is a pair of rows and a pair of columns (`Rect α β = Pair α × Pair β`, with
  `Pair α` the two-element finsets), identified with its four edges `Rect.edges C = rows × cols`.
  `Rect.Present C x`: all four edges are present.

## The correspondence

| [4C] | Lean | Class |
| --- | --- | --- |
| Theorem 1, "contains a four-cycle" | `IsFourCycle`, `HasFourCycle`, `fourCycles`, `hasFourCycle_iff_nonempty` | As in the paper |
| §1–2, a four-cycle of a bipartite adjacency matrix is an all-ones `2 × 2` rectangle | `fourCycles_bipGraph`, `card_fourCycles_bipGraph`, `hasFourCycle_bipGraph_iff` | As in the paper (each four-cycle comes from exactly one present rectangle) |
| `C_4 = K_{2,2}`: one four-cycle on the smallest host | `card_fourCycles_K22` | As in the paper |
| §2, the family `𝒞` of rectangles, "each identified with its four edges" | `Rect`, `Rect.edges`, `Rect.card_edges`, `Rect.edges_injective` | As in the paper |
| §2, `M = C(n,2)^2` | `card_rect` (`C(a,2) C(b,2)`), `card_rect_fin` | Generalization (any part sizes) |
| Lemma `lem:plant`, candidates sharing exactly one edge with `C` | `card_share_one` (`4(a-2)(b-2)`), `card_share_one_fin` (`4(n-2)^2`) | Exact count; the paper uses the bound `4(n-1)^2` |
| Lemma `lem:plant`, candidates sharing two edges | `card_share_two` (`2(a-2) + 2(b-2)`), `card_share_two_fin` (`4(n-2)`) | Exact count; the paper uses the bound `4(n-1)` |
| Lemma `lem:plant`, "opposite edges determine the rectangle"; three shared edges | `Rect.eq_of_opposite`, `Rect.eq_of_three_le_card_inter` | As in the paper |
| §3, rectangles through a query `e` (the family `𝒜`) | `card_mem_edges` (`(a-1)(b-1)`), `card_mem_edges_fin` (`(n-1)^2`) | As in the paper |
| §3, `𝓑_u`, `𝓑_v`; "a rectangle containing both endpoints contains `e`" | `oneEndRow`, `oneEndCol`, `oneEndCol_eq_map_swap`, `card_oneEndRow`, `card_oneEndCol`, `mem_edges_of_mem_of_mem` | As in the paper |
| Lemma `lem:sums`, table: `𝒜`, adjacent edge, `n-1` copies | `card_mem_edges_adj_row`, `card_mem_edges_adj_col` (`a-1`, `b-1`); `card_mem_edges_adj_row_fin`, `card_mem_edges_adj_col_fin` | As in the paper |
| Lemma `lem:sums`, table: `𝒜`, opposite edge, `1` copy | `card_mem_edges_opp` | As in the paper |
| Lemma `lem:sums`, table: `𝓑_u`, edge in row `u`, `(n-1)(n-2)` copies | `card_oneEndRow_mem_row` (`(a-1)(b-2)`), `card_oneEndRow_mem_row_fin`; for `𝓑_v`: `card_oneEndCol_mem_col` | As in the paper |
| Lemma `lem:sums`, table: `𝓑_u`, edge in row `a ≠ u`, `n-2` copies | `card_oneEndRow_mem_other` (`b-2`), `card_oneEndRow_mem_other_fin`; for `𝓑_v`: `card_oneEndCol_mem_other` | As in the paper |

The "number of stars" column of the table (`2`, `n-1`, `1`, `n-1`) is not stated separately: it
is the number of choices of the shared endpoint or of the other row, and enters only when the
sums of milestone 4 are assembled.

This correspondence was prepared with AI assistance and checked against the [4C] draft and the
Lean statements; that review was AI-assisted, not independent.
