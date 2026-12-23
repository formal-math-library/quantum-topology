import Canon.Skein.Planar.Algebra
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

open ComplexConjugate

noncomputable section

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- A generalized Hadamard matrix: a unitary `Q × Q` complex matrix, `Q = |ι|`, with every entry
of modulus `1/√Q` (equation 2.11.11). Every square matrix of size `0` is one, as we formalise it: the condition on
the entries is empty there (it does not hold through the convention `0⁻¹ = 0`), and the print's
`1/√Q`, as we read it, has no value at `Q = 0`.
See more: jones-planar-algebras-i, p. 62, unnumbered (eq. 2.11.11).
Catalogue: qt-def-generalized-hadamard-matrix. -/
def IsGeneralizedHadamard [DecidableEq ι] (u : Matrix ι ι ℂ) : Prop :=
  u ∈ unitaryGroup ι ℂ ∧ ∀ a b, ‖u a b‖ = (√(Fintype.card ι : ℝ))⁻¹

/-- Hadamard equivalence: `v` is obtained from `u` by permuting rows and columns and multiplying
rows and columns by scalars of norm one, `v_{a,b} = r_a u_{σ a, τ b} c_b` (over `ℂ` the circle,
over `ℝ` the signs `±1`). This is a relation on all square matrices over any normed field; the
source defines it only on generalized Hadamard matrices (p. 63).
See more: Jones, Planar algebras I, p. 63, unnumbered.
Catalogue: qt-def-hadamard-equivalence. -/
def HadamardEquivalent {𝕜 : Type*} [NormedField 𝕜] (u v : Matrix ι ι 𝕜) : Prop :=
  ∃ (σ τ : Equiv.Perm ι) (r c : ι → 𝕜), (∀ a, ‖r a‖ = 1) ∧ (∀ b, ‖c b‖ = 1) ∧
    ∀ a b, v a b = r a * u (σ a) (τ b) * c b

/-- The profile matrix `Prof(u)`, the `Q² × Q²` matrix with rows `(a, b)` and columns `(c, d)`:
`Prof(u)^{c,d}_{a,b} = Σ_x u_{xa} \bar u_{xb} \bar u_{xc} u_{xd}`, the inner product of
`v_{(a,b)}` and `v_{(c,d)}` where `v_{(a,b)}(x) = u_{xa} \bar u_{xb}`.
See more: jones-planar-algebras-i, Definition 2.11.13.
Catalogue: qt-def-profile-matrix-of-a-generalized-hadamard-matrix. -/
def profile (u : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q => ∑ x, u x p.1 * conj (u x p.2) * conj (u x q.1) * u x q.2

/-- The directed graph `Γ_u` on the `Q²` pairs of spins: `(a, b) → (c, d)` iff
`Prof(u)^{c,d}_{a,b} ≠ 0` (self-loops included).
See more: jones-planar-algebras-i, Definition 2.11.14.
Catalogue: qt-def-directed-graph-u-of-a-generalized-hadamard-matrix. -/
def profileDigraph (u : Matrix ι ι ℂ) : Digraph (ι × ι) where
  Adj p q := u.profile p q ≠ 0

/-- The standard generalized Hadamard matrix of a finite abelian group `G` with an isomorphism
`χ : h ↦ ĥ` onto its dual `Ĝ = Hom(G, ℂ*)`: `u_{h,g} = ĥ(g)/√Q`, `Q = |G|`.
See more: jones-planar-algebras-i, p. 65, unnumbered.
Catalogue: qt-def-standard-generalized-hadamard-matrix-from-a-finite-abelian-g. -/
def standardHadamard {G : Type*} [AddCommGroup G] [Fintype G] (χ : G ≃+ AddChar G ℂ) :
    Matrix G G ℂ :=
  fun h g => (√(Fintype.card G : ℝ))⁻¹ * χ h g

end Matrix

namespace PlanarAlgebra

/-- The tangle of `σ_u` on `P_k`: `D₁` is the `k`-box of `x`; `D_{j+2}` (`j < 2k`) is the `2`-box
`B_j` on the new strand, which leaves mark `0` of `∂D₀` and ends at mark `2k + 1` of `∂D₀`
(directly, when `k = 0`). For even `j` the strand enters `B_j` at mark `0` and leaves at mark `2`,
mark `1` is joined to mark `j + 1` of `∂D₀` and mark `3` to mark `j` of `D₁`; for odd `j` the star
is one click on: mark `0` goes to mark `j` of `D₁`, the strand enters at mark `1`, mark `2` goes
to mark `j + 1` of `∂D₀` and the strand leaves at mark `3`. So every star lies in a white region
on `x`'s side of the new strand (for `k ≥ 2` the stars of `B_{2i-1}`, `B_{2i}` face the white
pocket between `x`'s strings `2i - 1` and `2i`), and `B_j`, `B_{j+1}` (`j` even) stand in
standard position one above the other, `B_j`'s marks `3, 2` joined through `x` and directly to
`B_{j+1}`'s marks `0, 1`.
No closed strings; outer colour `k + 1`.
See more: jones-planar-algebras-i, Definition 2.11.5.
Catalogue: qt-def-the-shift-endomorphism-sigma-u. -/
def PlanarTangle.IsSigmaTangle (k : ℕ) (T : PlanarTangle) : Prop :=
  T.diagram.n = 2 * k + 1 ∧ T.diagram.curves.l = 0 ∧ T.discColour 0 = Colour.ofNat (k + 1) ∧
    (k = 0 → T.Joins 0 0 0 1) ∧ ∀ i j : Fin (T.diagram.n + 1), (j : ℕ) = 1 →
      T.discColour j = Colour.ofNat k ∧ ((i : ℕ) = 2 → T.Joins 0 0 i 0) ∧
      ((i : ℕ) = 2 * k + 1 → 0 < k → T.Joins i 3 0 (2 * k + 1)) ∧
      (2 ≤ (i : ℕ) → T.diagram.colour i = 2 ∧
        (Even (i : ℕ) → T.Joins i 1 0 ((i : ℕ) - 1) ∧ T.Joins i 3 j ((i : ℕ) - 2) ∧
          ∀ i' : Fin (T.diagram.n + 1), (i' : ℕ) = (i : ℕ) + 1 → T.Joins i 2 i' 1) ∧
        (¬Even (i : ℕ) → T.Joins i 2 0 ((i : ℕ) - 1) ∧ T.Joins i 0 j ((i : ℕ) - 2) ∧
          ∀ i' : Fin (T.diagram.n + 1), (i' : ℕ) = (i : ℕ) + 1 → T.Joins i 3 i' 0))

variable {K : Type*} [Field K] {V : Colour → Type*} [∀ c, AddCommGroup (V c)]
  [∀ c, Module K (V c)]

/-- Auxiliary: `y = σ_u(x)` with a free second label `u'`: `y` is `Z(T)` of a `σ`-tangle `T` with
`x` in `D₁` and the boxes `B₀, B₁, …` labelled `u, u', u, …` alternately along the new strand
(`u'` plays `u⁻¹`; nothing here ties it to `u`). The label `u'` of the
odd boxes, whose star is one click on, follows the crossing conventions of §2.11 (ii): `u` and
`u⁻¹` alternate along a distinguished curve, and with `x` the identity of `P₁` the boxes
`B₀, B₁` form the product `u u'` of `P₂`, so `u' = u⁻¹` gives the shift by one on Temperley–Lieb.
That `u` comes first is our convention, as in the picture of Theorem 2.11.3.
See more: jones-planar-algebras-i, Definition 2.11.5 (auxiliary; the printed notion is σ_u).
Catalogue: qt-def-the-shift-endomorphism-sigma-u. -/
def IsSigmaShift (P : PlanarAlgebra K V) (u u' : V (.pos 1)) (k : ℕ) (x : V (Colour.ofNat k))
    (y : V (Colour.ofNat (k + 1))) : Prop :=
  ∃ (T : PlanarTangle) (z : ∀ i : Fin T.diagram.n, V (T.discColour i.succ)),
    T.IsSigmaTangle k ∧ (∀ i : Fin T.diagram.n, ((i : ℕ) = 0 → z i ≍ x) ∧
      ((i : ℕ) ≠ 0 → z i ≍ if Even (i : ℕ) then u' else u)) ∧ P.Z T z ≍ y

/-- Auxiliary: the shift with a free second label `u'`: a chosen `y` with `y = σ_u(x)` (an
arbitrary value if there is none), the
`σ`-tangle having `u` on the even boxes `B_{2i}` and `u'` (`u⁻¹`) on the odd boxes `B_{2i+1}`,
whose star is one click on. Not claimed: that `y` is unique.
See more: jones-planar-algebras-i, Definition 2.11.5 (auxiliary; the printed notion is σ_u).
Catalogue: qt-def-the-shift-endomorphism-sigma-u. -/
def sigmaShift (P : PlanarAlgebra K V) (u u' : V (.pos 1)) (k : ℕ) (x : V (Colour.ofNat k)) :
    V (Colour.ofNat (k + 1)) :=
  @Classical.epsilon _ ⟨0⟩ (P.IsSigmaShift u u' k x)

end PlanarAlgebra
