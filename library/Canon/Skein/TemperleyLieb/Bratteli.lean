import Canon.Skein.TemperleyLieb.CellModule
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Relation

noncomputable section

namespace TemperleyLieb

/-- A vertex `(n, p)` of the Bratteli diagram of the tower `TL_1 ⊂ TL_2 ⊂ ⋯`: `1 ≤ n`,
`0 ≤ p ≤ ⌊n/2⌋`, the label of the standard module `V_{n,p}`.
See more: ridout-saint-aubin-temperley-lieb, §5, unnumbered, prose around Figure 1.
Catalogue: qt-con-bratteli-diagram. -/
@[ext]
structure BratteliVertex where
  /-- The row `n`: the level of the tower. -/
  n : ℕ
  /-- The number of links `p`. -/
  p : ℕ
  /-- The tower starts at `TL_1`. -/
  one_le : 1 ≤ n
  /-- `V_{n,p}` exists only for `2p ≤ n`. -/
  two_mul_le : 2 * p ≤ n

namespace BratteliVertex

/-- The column `n − 2p + 1` of `(n, p)`, constant along vertical lines, increasing left to right.
See more: ridout-saint-aubin-temperley-lieb, §5, unnumbered, prose around Figure 1.
Catalogue: qt-con-bratteli-diagram. -/
def column (v : BratteliVertex) : ℕ := v.n + 1 - 2 * v.p

end BratteliVertex

/-- The Bratteli diagram of the Temperley–Lieb tower: an edge `(n, p) → (n + 1, p')` for
`p' ∈ {p, p + 1}`, recording that `V_{n+1,p'}↓` involves `V_{n,p}`
(`V_{n,p}↓ ⊇ V_{n−1,p}, V_{n−1,p−1}`).
See more: ridout-saint-aubin-temperley-lieb, §5, unnumbered, prose around Figure 1.
Catalogue: qt-con-bratteli-diagram. -/
def bratteliDiagram : Digraph BratteliVertex where
  Adj v w := w.n = v.n + 1 ∧ (w.p = v.p ∨ w.p = v.p + 1)

variable {R : Type*} [CommRing R]

/-- `ℓ`, the least positive integer with `q^{2ℓ} = 1`: Mathlib's `orderOf (q ^ 2)`; `ℓ = 0` when
`q` is not a root of unity.
See more: ridout-saint-aubin-temperley-lieb, §5, unnumbered, opening paragraph.
Catalogue: qt-def-order-of-a-root-of-unity-temperley-lieb-parametrisation. -/
def rootOrder (q : Rˣ) : ℕ := orderOf (q ^ 2)

namespace BratteliVertex

/-- `(n, p)` is critical for `q`: `q^{2(n−2p+1)} = 1`.
See more: ridout-saint-aubin-temperley-lieb, §4, unnumbered (paragraph after Corollary 4.2).
Catalogue: qt-def-critical-pair-n-p. -/
def IsCritical (q : Rˣ) (v : BratteliVertex) : Prop := q ^ (2 * v.column) = 1

/-- `k(n, p)`: the quotient in `n − 2p + 1 = k ℓ + r`, `r ∈ {1, …, ℓ}`, i.e. `(n − 2p) / ℓ`
(`0` for `ℓ = 0`, when `r = n − 2p + 1`).
See more: ridout-saint-aubin-temperley-lieb, §5, unnumbered, Equation (5.2).
Catalogue: qt-def-division-of-n-2p-1-by-k-n-p-and-r-n-p. -/
def columnDiv (ℓ : ℕ) (v : BratteliVertex) : ℕ := (v.n - 2 * v.p) / ℓ

/-- `r(n, p) ∈ {1, …, ℓ}`: the remainder in `n − 2p + 1 = k ℓ + r`, i.e. `(n − 2p) % ℓ + 1`.
See more: ridout-saint-aubin-temperley-lieb, §5, unnumbered, Equation (5.2).
Catalogue: qt-def-division-of-n-2p-1-by-k-n-p-and-r-n-p. -/
def columnMod (ℓ : ℕ) (v : BratteliVertex) : ℕ := (v.n - 2 * v.p) % ℓ + 1

end BratteliVertex

open BratteliVertex

/-- The vertical line at column `c` is a critical line: it carries a critical pair.
See more: ridout-saint-aubin-temperley-lieb, §5, unnumbered, prose around Figure 1.
Catalogue: qt-def-critical-line-and-critical-strip-in-the-bratteli-diagram. -/
def IsCriticalLine (q : Rˣ) (c : ℕ) : Prop := ∃ v : BratteliVertex, v.column = c ∧ v.IsCritical q

/-- The critical strip between the critical lines at columns `c < c'`: the vertices strictly
between them, empty unless `c`, `c'` are consecutive critical lines.
See more: ridout-saint-aubin-temperley-lieb, §5, unnumbered, prose around Figure 1.
Catalogue: qt-def-critical-line-and-critical-strip-in-the-bratteli-diagram. -/
def criticalStrip (q : Rˣ) (c c' : ℕ) : Set BratteliVertex :=
  {v | IsCriticalLine q c ∧ IsCriticalLine q c' ∧ (∀ d, c < d → d < c' → ¬IsCriticalLine q d) ∧
    c < v.column ∧ v.column < c'}

/-- `w` is the mirror image of `v` (same row) across a critical line.
See more: ridout-saint-aubin-temperley-lieb, §7, unnumbered, p. 33 (footnote 7).
Catalogue: qt-def-orbit-of-p-under-reflection-across-critical-lines. -/
def IsCriticalReflection (q : Rˣ) (v w : BratteliVertex) : Prop :=
  v.n = w.n ∧ ∃ c, IsCriticalLine q c ∧ v.column + w.column = 2 * c

/-- The orbit of `(n, p)` under reflection across the critical lines: `{(n, p)}` if `(n, p)` is
critical, else the vertices reached from it by successive reflections.
See more: ridout-saint-aubin-temperley-lieb, §7, unnumbered, p. 33 (footnote 7).
Catalogue: qt-def-orbit-of-p-under-reflection-across-critical-lines. -/
def linkageOrbit (q : Rˣ) (v : BratteliVertex) : Set BratteliVertex :=
  {w | v.IsCritical q ∧ w = v ∨
    ¬v.IsCritical q ∧ Relation.ReflTransGen (IsCriticalReflection q) v w}

/-- `(n, p')`, `(n, p)` form a symmetric pair: `0 < |p' − p| < ℓ`, both non-critical, placed
symmetrically about the critical line between them.
See more: ridout-saint-aubin-temperley-lieb, §7, unnumbered, opening paragraph.
Catalogue: qt-def-symmetric-pair-n-p-n-p-across-a-critical-line. -/
def IsSymmetricPair (q : Rˣ) (v w : BratteliVertex) : Prop :=
  v.n = w.n ∧ v.p ≠ w.p ∧ v.p < w.p + rootOrder q ∧ w.p < v.p + rootOrder q ∧
    ¬v.IsCritical q ∧ ¬w.IsCritical q ∧ ∃ c, IsCriticalLine q c ∧ v.column + w.column = 2 * c

/-- The rescaled crossing `h_i = q^{1/2} (q^{1/2} · 1 − q^{−1/2} u_{i+1}) = q · 1 − u_{i+1}` of
strands `i`, `i + 1` (Equation (A.1)'s crossing times `q^{1/2}`, so that no square root is needed).
An auxiliary of `centralElementF`, not the rendering of (A.1): the crossing rescaled here is the
one whose identity smoothing carries `q^{1/2}` and whose cup-cap smoothing `u_{i+1}` carries
`−q^{−1/2}`; the factor `q^{1/2}` is ours. Against the source's `t_{i+1} = 1 − q u_{i+1}` (of
`C_n`, p. 44), `h_i = q t_{i+1}⁻¹`. Not claimed: which pictured crossing of (A.1) this weighting is.
See more: ridout-saint-aubin-temperley-lieb, Equations (A.1)-(A.2) (auxiliary; the printed notion is
`F_n`).
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
def crossingElement (q : Rˣ) (n : ℕ) (i : Fin (n - 1)) : TemperleyLieb R (loopWeight q) n :=
  algebraMap R _ q - e R (loopWeight q) n i

/-- `H_{j+1} = h_{j−1} ⋯ h_0 h_0 ⋯ h_{j−1}`: strand `j` (from `0`) winding once around strands
`0, …, j − 1` (the loop's path, over them on one side and under on the other); `H_1 = 1`.
See more: ridout-saint-aubin-temperley-lieb, Equations (A.1)-(A.2).
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
def windingElement (q : Rˣ) {n : ℕ} (j : Fin n) : TemperleyLieb R (loopWeight q) n :=
  (List.ofFn fun i : Fin j => crossingElement q n ⟨i, by have := i.isLt; have := j.isLt; omega⟩
    ).reverse.prod *
  (List.ofFn fun i : Fin j => crossingElement q n ⟨i, by have := i.isLt; have := j.isLt; omega⟩
    ).prod

/-- The element `F_n ∈ TL_n(q + q⁻¹)` of Equation (A.2) (a loop crossing every strand twice, the
crossings of (A.1) expanded): `F_n = q^{−n} (β · 1 + (q³ − q) Σ_{j<n} H_{j+1})`; `F_0 = β`.
See more: ridout-saint-aubin-temperley-lieb, Equations (A.1)-(A.2).
Catalogue: qt-con-central-element-fn-of-the-temperley-lieb-algebra. -/
def centralElementF (q : Rˣ) (n : ℕ) : TemperleyLieb R (loopWeight q) n :=
  ((q⁻¹ : Rˣ) : R) ^ n • (algebraMap R _ (loopWeight q) +
    ((q : R) ^ 3 - q) • ∑ j : Fin n, windingElement q j)

end TemperleyLieb
