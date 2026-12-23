/-
The element of the extended pre-Bloch group of a tuple of cosets.
-/
import Canon.Lemmas.Links2.Ptolemy.Minor
import Canon.Ptolemy.Regulator
import Canon.Ptolemy.Variety

/-!
# The element and the regulator of four cosets

Logarithms of the Ptolemy coordinates of four cosets of the upper unitriangular subgroup of
`SL(n, ℂ)` give a flattening in each subsimplex, by the Ptolemy relation. The sum of the flattenings
is an element of the extended pre-Bloch group; the sum of their regulators computes the complex
volume.

## Main definitions

* `Published2.Ptolemy.flattening ℓ α hα e`: the flattening of a subsimplex.
* `Published2.Ptolemy.element h`: the sum of the flattenings of all subsimplices.
* `Published2.Ptolemy.regulator h`: the sum of their regulators.
-/

open Complex Matrix
open scoped Real

namespace Published2.Ptolemy

/-- The flattening of a subsimplex, for numbers `ℓ` at the integral points of a simplex that are not
vertices: with `ℓᵢⱼ` the number at `α + eᵢ + eⱼ` it is the pair
`(ℓ₀₃ + ℓ₁₂ - ℓ₀₂ - ℓ₁₃, ℓ₀₁ + ℓ₂₃ - ℓ₀₂ - ℓ₁₃)`.

See more: gtz-complex-volume-sl p.24
See more: gtz-complex-volume-sl p.6
Convention: the subsimplex of `α` may have any dimension, and `e` numbers four of its vertices, all of them in the source's case; the numbers lie in any abelian group, in the source they are logarithms. -/
def flattening {k n : ℕ} {A : Type*} [AddCommGroup A] (ℓ : Index k n → A) (α : Fin (k + 1) → ℕ)
    (hα : ∑ i, α i + 2 = n) (e : Fin 4 ↪ Fin (k + 1)) : A × A :=
  let x (i j : Fin 4) (h : i ≠ j) := ℓ (edgePoint α hα (e i) (e j) (e.injective.ne h))
  (x 0 3 (by decide) + x 1 2 (by decide) - x 0 2 (by decide) - x 1 3 (by decide),
    x 0 1 (by decide) + x 2 3 (by decide) - x 0 2 (by decide) - x 1 3 (by decide))

variable {n : ℕ} {c : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n}
  {ℓ : Index 3 n → ℂ}

/-- By the Ptolemy relation the flattening of a subsimplex that comes from logarithms of Ptolemy
coordinates is a flattening in the sense of the extended Bloch group. -/
theorem IsLift.exp_flattening (h : IsLift (k := 3) c ℓ) (α : Fin 4 → ℕ) (hα : ∑ i, α i + 2 = n) :
    exp (flattening ℓ α hα (.refl _)).1 + exp (flattening ℓ α hα (.refl _)).2 = 1 := by
  have hr := coordinate_relation c α hα
  simp only [← h _] at hr
  simp only [flattening, Function.Embedding.refl_apply, exp_sub, exp_add]
  field_simp
  linear_combination hr

/-- The element of the extended pre-Bloch group of four cosets of the upper unitriangular subgroup
of `SL(n, ℂ)`, for logarithms of their Ptolemy coordinates: the sum of the flattenings of all
subsimplices.

See more: gtz-complex-volume-sl p.6
Convention: any logarithms are allowed, in the source they are the values of a fixed branch. -/
noncomputable def element (h : IsLift (k := 3) c ℓ) : ExtendedBloch.PreBlochGroup :=
  ∑ α : _root_.Ptolemy.SubsimplexIndex n, ExtendedBloch.PreBlochGroup.symbol
    ⟨flattening ℓ (fun i => α.1 i) α.2 (.refl _), h.exp_flattening _ α.2⟩

/-- The regulator of four cosets of the upper unitriangular subgroup of `SL(n, ℂ)`, for logarithms
of their Ptolemy coordinates: the sum over the subsimplices of the regulators of their flattenings,
modulo `4π²`.

See more: gtz-complex-volume-sl p.14 ; gtz-complex-volume-sl p.6
Convention: any logarithms are allowed, in the source they are the values of a fixed branch. -/
noncomputable def regulator (h : IsLift (k := 3) c ℓ) :
    ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) :=
  ∑ α : _root_.Ptolemy.SubsimplexIndex n, ExtendedBloch.regulator
    ⟨flattening ℓ (fun i => α.1 i) α.2 (.refl _), h.exp_flattening _ α.2⟩

end Published2.Ptolemy
