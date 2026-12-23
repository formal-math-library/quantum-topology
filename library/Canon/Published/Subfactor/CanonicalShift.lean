import Canon.Lemmas.Links.Subfactor.CanonicalShift
import Canon.Lemmas.Subfactor.JonesTowerStructure

/-!
# The canonical shift of a Jones tower

Let `N ⊆ M` be factors of type II₁ of finite index with Jones tower `T 0 ⊆ T 1 ⊆ T 2 ⊆ ⋯` and
Jones projections `e 1, e 2, …`. The canonical shift, or 2-shift, is the isomorphism of the
relative commutant `(T i)' ∩ T j` onto `(T (i + 2))' ∩ T (j + 2)`, for `i ≤ j`, that sends `x` to
the element `y` with `e (i + 1) * ⋯ * e (j + 1) * x = y * e (i + 1) * ⋯ * e (j + 1)`. In the
picture of planar algebras it puts two strings to the left of `x`.

## Main definitions

* `Published.Subfactor.IsCanonicalShift T e i j x y`: `y` is the canonical shift of `x`.
* `Published.Subfactor.canonicalShift h hij`: the canonical shift of the Jones tower `h`, as an
  isomorphism of star-algebras.
* `Published.Subfactor.canonicalShiftIterate h hij n`: its iterate, the `2 * n`-shift.
-/

namespace Published.Subfactor

open _root_.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The element `y` is the canonical shift of the element `x` of `(T i)' ∩ T j`, for the levels `T`
and the Jones projections `e` of a tower: `y` lies in `(T (i + 2))' ∩ T (j + 2)`, and
`w * x = y * w` for the product `w = e (i + 1) * e (i + 2) * ⋯ * e (j + 1)`.

See more: chen-standard-lambda-lattices p.11
See more: chen-standard-lambda-lattices p.12
Convention: for the relative commutants of a tower, the source's `A_{i,j}` of Example 1.2.9; the shift is given by the relation (5) of Proposition 1.3.3, which determines it, and not by a formula with a conditional expectation; `i ≤ j` in the source, and for `j < i` the product `w` is empty. -/
def IsCanonicalShift (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (i j : ℕ) (x y : B) : Prop :=
  x ∈ relativeCommutant (T i) (T j) ∧ y ∈ relativeCommutant (T (i + 2)) (T (j + 2)) ∧
    ((List.Ico (i + 1) (j + 2)).map e).prod * x = y * ((List.Ico (i + 1) (j + 2)).map e).prod

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The canonical shift of the Jones tower `T`, `e`, `tr` of `N ⊆ M`: for `i ≤ j`, the isomorphism
`φ` of the star-algebra `(T i)' ∩ T j` onto `(T (i + 2))' ∩ T (j + 2)` that sends each `x` to its
canonical shift: `w * x = φ x * w` for the product `w = e (i + 1) * e (i + 2) * ⋯ * e (j + 1)`.

See more: chen-standard-lambda-lattices p.11
See more: chen-standard-lambda-lattices p.12
Convention: for the relative commutants of a Jones tower, the source's `A_{i,j}` of Example 1.2.9; given by the relation (5) of Proposition 1.3.3, for which exactly one such isomorphism exists. -/
noncomputable def canonicalShift (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j) :
    relativeCommutant (T i) (T j) ≃⋆ₐ[ℂ] relativeCommutant (T (i + 2)) (T (j + 2)) :=
  Classical.choose (show ∃ φ : relativeCommutant (T i) (T j) ≃⋆ₐ[ℂ]
      relativeCommutant (T (i + 2)) (T (j + 2)),
      ∀ x : relativeCommutant (T i) (T j), IsCanonicalShift T e i j x (φ x) from
    let ⟨φ, hφ⟩ := CanonicalShift.exists_starAlgEquiv_shift h.isAlgebraic hij
    ⟨φ, fun x => ⟨x.2, (φ x).2, hφ x⟩⟩)

/-- The `2 * n`-shift of a Jones tower: the composite of `n` canonical shifts, an isomorphism of the
star-algebra `(T i)' ∩ T j` onto `(T (i + 2 * n))' ∩ T (j + 2 * n)`.

See more: chen-standard-lambda-lattices p.14 -/
noncomputable def canonicalShiftIterate (h : IsJonesTower N M T e tr) {i j : ℕ} (hij : i ≤ j) :
    (n : ℕ) →
      relativeCommutant (T i) (T j) ≃⋆ₐ[ℂ] relativeCommutant (T (i + 2 * n)) (T (j + 2 * n))
  | 0 => StarAlgEquiv.refl ℂ _
  | n + 1 => (canonicalShiftIterate h hij n).trans (canonicalShift h (Nat.add_le_add_right hij _))

end Published.Subfactor
