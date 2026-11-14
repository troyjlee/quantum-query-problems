import QuantumQueryProblems.WeldedTrees.WordOracle

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Welded trees: colors, words and labels

Carolan, Childs, Coudron, Gilani, Miloschewsky and Podder, *Algorithmic Wave-Particle Duality:
Pathfinding in Welded Trees is Hard*, arXiv:2611.05912v1 [WT26], Section 3.1.

The height of each binary tree is `n`, `N = 2^n` is the number of leaves of one tree, and labels
are the integers `[0, M]` with `M = 2^{2n}` (`Label n = Fin (M + 1)`). Queries and answers are
words of `2n + 1` bits (`Word n`), with bitwise XOR; a word whose value is at most `M` addresses
the label of that value (`wordLabel?`), and a label is answered by its binary expansion
(`labelWord`). The entrance has label `0`.

## Main definitions

* `Color`: the three edge colors, `Fin 3`.
* `Word n`: words of `2n + 1` bits, `Hot (Fin (2n + 1))`, with the library's XOR `hotXor`.
* `labelMax n = 2^{2n}` (the paper's `M`), `Label n = Fin (M + 1)`.
* `wordVal`, `labelWord`, `wordLabel?`: the binary encoding of labels.
* `Query n = Word n × Color`: a query address and a color.
-/

namespace QuantumQueryProblems.WeldedTrees

open QuantumQueryComplexity

/-- **The three edge colors** `C = {α, β, γ}` [WT26, Section 3.1]. -/
abbrev Color : Type := Fin 3

/-- **Words** of `2n + 1` bits, the query addresses and answers of [WT26, (26)]; XOR is the
library's `hotXor`. -/
abbrev Word (n : ℕ) : Type := Hot (Fin (2 * n + 1))

/-- **The largest label** `M = 2^{2n}`: labels are `[0, M]` [WT26, Section 3.1]. -/
def labelMax (n : ℕ) : ℕ := 2 ^ (2 * n)

/-- **Labels** `[0, M]`. -/
abbrev Label (n : ℕ) : Type := Fin (labelMax n + 1)

/-- **A query**: an address word and a color. -/
abbrev Query (n : ℕ) : Type := Word n × Color

/-- The value of a word, least significant bit first: `∑ᵢ aᵢ 2^i`. -/
def wordVal {n : ℕ} (w : Word n) : ℕ := ∑ i, if w i then 2 ^ (i : ℕ) else 0

/-- **The word of a label**: its binary expansion. Since `M < 2^{2n+1}`, every label is the value
of exactly one word. -/
def labelWord {n : ℕ} (l : Label n) : Word n := fun i => (l : ℕ).testBit i

/-- **The label addressed by a word**: the label of value `wordVal w` if it is at most `M`, and
`none` for the addresses `l > M`, at which the oracle is the identity [WT26, after (26)]. -/
def wordLabel? {n : ℕ} (w : Word n) : Option (Label n) :=
  if h : wordVal w < labelMax n + 1 then some ⟨wordVal w, h⟩ else none

/-- A label is addressed by its own word. -/
theorem wordLabel?_labelWord {n : ℕ} (l : Label n) : wordLabel? (labelWord l) = some l := by
  sorry

end QuantumQueryProblems.WeldedTrees
