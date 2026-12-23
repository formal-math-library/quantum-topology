import Canon.RepresentationTheory.Smooth.ParabolicLevi.Chamber
import Mathlib.Analysis.Convex.Hull
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Set MeasureTheory

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

section Ordered

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] [CharZero R] [Module R M]
  [Module R N] (P : RootPairing ι R M N)

/-- `P(M)` on roots: the sets `Ψ` of roots of the parabolics `P ⊇ A` (`Ψ` closed and containing
the positive roots of some base) with Levi component `M` (`R_M = Ψ ∩ -Ψ = L`).
See more: clay-harmonic-analysis-trace-formula, §12.4, unnumbered.
Catalogue: nt-def-g-m-orthogonal-set-2. -/
def parabolicRootSetsWithLevi (L : Set ι) : Set (Set ι) :=
  {Ψ | (∃ b : P.Base, b.IsParabolicRootSet Ψ) ∧ P.leviRootSet Ψ = L}

/-- `(x_B)_{B ∈ B(A)}` is a `(G,A)`-orthogonal set with coefficients in `S`: for adjacent `B, B'`
with `α` the root positive for `B` and negative for `B'`, `x_B - x_{B'} = r α^∨` with `r ∈ S`
(`S = univ`: orthogonal; `Ici 0`: positive; `Iic 0`: negative). `R = ℤ`: in `X_*(A)`; `ℝ`: in `a`.
See more: clay-harmonic-analysis-trace-formula, §12.2.
Catalogue: nt-def-g-a-orthogonal-set. -/
def IsOrthogonalSet (S : Set R) (x : P.Base → N) : Prop :=
  ∀ b b' : P.Base, ∀ i, {j | b.IsPos j ∧ ¬ b'.IsPos j} = {i} →
    ∃ r ∈ S, x b - x b' = r • P.coroot i

/-- `(x_P)_{P ∈ P(M)}` in `Λ_M` (`R = ℤ`) or `a_M` (`R = ℝ`) is a `(G,M)`-orthogonal set with
coefficients in `S`: `x_P - x_{P'} = r β_{P,P'}`, `r ∈ S`, for adjacent `P, P' ∈ P(M)`.
See more: clay-harmonic-analysis-trace-formula, §12.4, unnumbered.
Catalogue: nt-def-g-m-orthogonal-set-2. -/
def IsLeviOrthogonalSet (S : Set R) (L : Set ι)
    (x : Set ι → N ⧸ Submodule.span R (P.coroot '' L)) : Prop :=
  ∀ Ψ (hΨ : Ψ ∈ P.parabolicRootSetsWithLevi L), ∀ Ψ' ∈ P.parabolicRootSetsWithLevi L,
    (∃ β ∈ P.separatingCorootImages Ψ Ψ', ∀ γ ∈ P.separatingCorootImages Ψ Ψ',
      ∃ n : ℕ, 0 < n ∧ γ = n • β) →
    ∃ r ∈ S, x Ψ - x Ψ' = r • Submodule.quotEquivOfEq (P.leviCorootSpan Ψ) _
      (congrArg (fun L => Submodule.span R (P.coroot '' L)) hΨ.2) (P.adjacentParabolicCoroot Ψ Ψ')

/-- A special `(G,A)`-orthogonal set: orthogonal, and `x_B` is `B`-dominant for every `B`.
See more: clay-harmonic-analysis-trace-formula, §12.9.
Catalogue: nt-def-special-g-a-and-g-m-orthogonal-set. -/
def IsSpecialOrthogonalSet (x : P.Base → N) : Prop :=
  P.IsOrthogonalSet univ x ∧ ∀ b : P.Base, b.IsChamberDominant (x b)

/-- A special `(G,M)`-orthogonal set: orthogonal, and for every `P ∈ P(M)` the image of `x_P` in
`a_M` lies in `closure a_P^+`: some `n • x_P` (`n > 0`) lifts to `z ∈ a_M` with `⟨α, z⟩ ≥ 0` for
every root `α` of `U`.
See more: clay-harmonic-analysis-trace-formula, §12.9.
Catalogue: nt-def-special-g-a-and-g-m-orthogonal-set. -/
def IsSpecialLeviOrthogonalSet (L : Set ι)
    (x : Set ι → N ⧸ Submodule.span R (P.coroot '' L)) : Prop :=
  P.IsLeviOrthogonalSet univ L x ∧ ∀ Ψ ∈ P.parabolicRootSetsWithLevi L, ∃ n : ℕ, 0 < n ∧
    ∃ z ∈ P.rootVanishingSubspace L, Submodule.Quotient.mk z = n • x Ψ ∧
      ∀ i ∈ P.unipotentRadicalRootSet Ψ, 0 ≤ P.toLinearMap (P.root i) z

open Classical in
/-- `x_P ∈ Λ_M` (`R = ℤ`) or `a_M` (`R = ℝ`) from a `(G,A)`-orthogonal set `(x_B)`: the image of
`x_B` for a chosen Borel `B ⊆ P` (`Ψ` contains the positive roots of `B`); `0` if there is none.
See more: clay-harmonic-analysis-trace-formula, §12.5.
Catalogue: nt-con-the-point-x-p-attached-to-a-parabolic-subgroup-from-a-g-a-or. -/
def orthogonalSetPoint (x : P.Base → N) (L Ψ : Set ι) : N ⧸ Submodule.span R (P.coroot '' L) :=
  if h : ∃ b : P.Base, {i | b.IsPos i} ⊆ Ψ then Submodule.Quotient.mk (x h.choose) else 0

end Ordered

section Volume

variable (P : RootPairing ι ℤ M N)

/-- `Λ_M^0 = X^*(Z(M̂)/Z(Ĝ)) = ker (Λ_M → Λ_G)`, the image in `Λ_M` of the coroot lattice.
See more: clay-harmonic-analysis-trace-formula, §24.7.
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
def leviCorootKernel (L : Set ι) : Submodule ℤ (N ⧸ Submodule.span ℤ (P.coroot '' L)) :=
  LinearMap.ker (Submodule.factor (Submodule.span_mono (image_subset_range P.coroot L)))

/-- The volume of the convex hull of points `y_P ∈ Λ_M` with a common image in `Λ_G`: translate
by a chosen point `y` into `Λ_M^0`, and take the Lebesgue volume of the hull of the `y_P - y` in
the coordinates of the `ℤ`-basis `e` of `Λ_M^0` (a fundamental domain has measure `1`).
See more: clay-harmonic-analysis-trace-formula, §24.7.
Catalogue: nt-def-volume-of-the-convex-hull-of-a-positive-orthogonal-set. -/
def convexHullVolume (L : Set ι) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℤ (P.leviCorootKernel L))
    (s : Set (N ⧸ Submodule.span ℤ (P.coroot '' L))) : ENNReal :=
  volume (convexHull ℝ {v : κ → ℝ | ∃ z : P.leviCorootKernel L,
    (z : N ⧸ Submodule.span ℤ (P.coroot '' L)) + Classical.epsilon (· ∈ s) ∈ s ∧
      v = fun k => (e.repr z k : ℝ)})

variable {G : Type*} [Group G]

/-- Arthur's `v_A(g)`: the volume of the hull of the `H_B(g) ∈ X_*(A)`, `B ∈ B(A)`
(`H_B = harishChandraMap A U_B K H_A`), normalised by the coroot lattice `Λ_A^0` of `G`.
See more: clay-harmonic-analysis-trace-formula, §12.3.
Catalogue: nt-def-arthur-s-weight-factor. -/
def weightFactor (A K : Subgroup G) (U : P.Base → Subgroup G) (H : A →* Multiplicative N)
    {κ : Type*} [Fintype κ] (e : Module.Basis κ ℤ (P.leviCorootKernel ∅)) (g : G) : ENNReal :=
  P.convexHullVolume ∅ e
    (range fun b => Submodule.Quotient.mk (Subgroup.harishChandraMap A (U b) K H g))

/-- Arthur's `v_M(g)`: the volume (§24.7) of the hull of the `H_P(g) ∈ Λ_M`, `P ∈ P(M)`
(`H_P = harishChandraMap M U_P K H_M`).
See more: clay-harmonic-analysis-trace-formula, §12.6.
Catalogue: nt-def-arthur-s-weight-factor-2. -/
def leviWeightFactor (L : Set ι) (Mₗ K : Subgroup G) (U : Set ι → Subgroup G)
    (H : Mₗ →* Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) {κ : Type*} [Fintype κ]
    (e : Module.Basis κ ℤ (P.leviCorootKernel L)) (g : G) : ENNReal :=
  P.convexHullVolume L e
    ((fun Ψ => Subgroup.harishChandraMap Mₗ (U Ψ) K H g) '' P.parabolicRootSetsWithLevi L)

end Volume

end RootPairing
