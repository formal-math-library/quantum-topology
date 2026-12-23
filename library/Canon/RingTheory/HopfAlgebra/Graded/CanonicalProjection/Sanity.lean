/-
Tests for the canonical projection onto the primitive elements of degree other than one.
-/
import Canon.Lemmas.RingTheory.WeightedPrimitivePolynomial
import Canon.RingTheory.HopfAlgebra.Graded.CanonicalProjection
import Mathlib.Tactic.FinCases

/-!
# Tests for the canonical projection

* Values: a primitive element of degree one goes to zero, one of another degree to itself.
* Properties: the projection fixes `W` pointwise, is onto, and is the only algebra map with
  these values; `W` is the symmetric algebra on the primitive elements of degree other than one.
* Example: the polynomial algebra in a variable `x` of degree one and a variable `y` of degree
  two.  There `W = ℚ[y]`, and the projection substitutes zero for `x`.
* Non-example: `x` lies outside `W`, and the projection is not the identity.
-/

noncomputable section

open scoped TensorProduct

namespace GradedBialgebra.CanonicalProjectionSanity

variable {R A : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedBialgebra 𝒜]
  (h : IsSymmetricAlgebra (Bialgebra.primitiveSubmodule R A).subtype)

/-- The primitive elements of degree other than one. -/
abbrev awayPrimitives : Submodule R A :=
  ⨆ (n : ℕ) (_ : n ≠ 1), 𝒜 n ⊓ Bialgebra.primitiveSubmodule R A

theorem canonicalProjection_of_primitive {x : A} (hx : x ∈ Bialgebra.primitiveSubmodule R A) :
    (canonicalProjection 𝒜 h x : A) = x - GradedAlgebra.proj 𝒜 1 x :=
  congrArg Subtype.val (h.lift_eq _ ⟨x, hx⟩)

/-- A primitive element of degree other than one is fixed. -/
theorem canonicalProjection_of_ne_one {n : ℕ} (hn : n ≠ 1) {x : A} (hxn : x ∈ 𝒜 n)
    (hx : x ∈ Bialgebra.primitiveSubmodule R A) : (canonicalProjection 𝒜 h x : A) = x := by
  rw [canonicalProjection_of_primitive 𝒜 h hx, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_ne 𝒜 hxn hn, sub_zero]

/-- A primitive element of degree one is killed. -/
theorem canonicalProjection_of_one {x : A} (hxn : x ∈ 𝒜 1)
    (hx : x ∈ Bialgebra.primitiveSubmodule R A) : canonicalProjection 𝒜 h x = 0 := by
  refine Subtype.ext ?_
  rw [canonicalProjection_of_primitive 𝒜 h hx, GradedAlgebra.proj_apply,
    DirectSum.decompose_of_mem_same 𝒜 hxn, sub_self]
  rfl

/-- The projection is the only algebra map with these values. -/
theorem canonicalProjection_unique (f : A →ₐ[R] primitiveSubalgebraAwayFromOne 𝒜)
    (h1 : ∀ x ∈ 𝒜 1, x ∈ Bialgebra.primitiveSubmodule R A → f x = 0)
    (h2 : ∀ n, n ≠ 1 → ∀ x ∈ 𝒜 n, x ∈ Bialgebra.primitiveSubmodule R A → (f x : A) = x) :
    f = canonicalProjection 𝒜 h := by
  classical
  refine h.algHom_ext (LinearMap.ext fun x => ?_)
  show f x.1 = canonicalProjection 𝒜 h x.1
  rw [← DirectSum.sum_support_decompose 𝒜 x.1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn : ((DirectSum.decompose 𝒜 x.1 n : A)) ∈ Bialgebra.primitiveSubmodule R A := by
    rw [← GradedAlgebra.proj_apply]
    exact proj_mem_primitiveSubmodule 𝒜 x.2 n
  by_cases h0 : n = 1
  · subst h0
    rw [h1 _ (Subtype.coe_prop _) hn, canonicalProjection_of_one 𝒜 h (Subtype.coe_prop _) hn]
  · exact Subtype.ext (by
      rw [h2 n h0 _ (Subtype.coe_prop _) hn,
        canonicalProjection_of_ne_one 𝒜 h h0 (Subtype.coe_prop _) hn])

/-- The projection fixes `W` pointwise. -/
theorem canonicalProjection_of_mem {a : A} (ha : a ∈ primitiveSubalgebraAwayFromOne 𝒜) :
    (canonicalProjection 𝒜 h a : A) = a := by
  suffices hle : primitiveSubalgebraAwayFromOne 𝒜 ≤ AlgHom.equalizer
      ((primitiveSubalgebraAwayFromOne 𝒜).val.comp (canonicalProjection 𝒜 h)) (AlgHom.id R A) from
    hle ha
  have hsub : (⨆ (n : ℕ) (_ : n ≠ 1), 𝒜 n ⊓ Bialgebra.primitiveSubmodule R A : Submodule R A) ≤
      Subalgebra.toSubmodule (AlgHom.equalizer
        ((primitiveSubalgebraAwayFromOne 𝒜).val.comp (canonicalProjection 𝒜 h))
        (AlgHom.id R A)) :=
    iSup₂_le fun n hn x hx => canonicalProjection_of_ne_one 𝒜 h hn hx.1 hx.2
  exact Algebra.adjoin_le fun x hx => hsub hx

/-- The projection is onto `W`. -/
theorem canonicalProjection_surjective : Function.Surjective (canonicalProjection 𝒜 h) :=
  fun a => ⟨a.1, Subtype.ext (canonicalProjection_of_mem 𝒜 h a.2)⟩

/-- The inclusion of the primitive elements of degree other than one into `W`. -/
def awayInclusion : awayPrimitives 𝒜 →ₗ[R] primitiveSubalgebraAwayFromOne 𝒜 :=
  LinearMap.codRestrict (Subalgebra.toSubmodule (primitiveSubalgebraAwayFromOne 𝒜))
    (awayPrimitives 𝒜).subtype fun x => Algebra.subset_adjoin x.2

omit [GradedBialgebra 𝒜] in
private theorem awayPrimitives_le :
    awayPrimitives 𝒜 ≤ Bialgebra.primitiveSubmodule R A :=
  iSup₂_le fun _ _ => inf_le_right

/-- `W` is the symmetric algebra on the primitive elements of degree other than one: the
inclusion of these elements into `W` induces a bijection from their symmetric algebra. -/
theorem isSymmetricAlgebra_away
    (h : IsSymmetricAlgebra (Bialgebra.primitiveSubmodule R A).subtype) :
    IsSymmetricAlgebra (awayInclusion 𝒜) := by
  classical
  have hπ : ∀ x ∈ Bialgebra.primitiveSubmodule R A,
      x - GradedAlgebra.proj 𝒜 1 x ∈ awayPrimitives 𝒜 :=
    fun x hx => sub_proj_one_mem_iSup 𝒜 hx
  let r : A →ₐ[R] SymmetricAlgebra R (awayPrimitives 𝒜) :=
    h.lift (SymmetricAlgebra.ι R _ ∘ₗ LinearMap.codRestrict (awayPrimitives 𝒜)
      ((LinearMap.id - GradedAlgebra.proj 𝒜 1) ∘ₗ (Bialgebra.primitiveSubmodule R A).subtype)
      fun x => hπ x.1 x.2)
  have hfix : ∀ x ∈ awayPrimitives 𝒜, GradedAlgebra.proj 𝒜 1 x = 0 := by
    intro x hx
    have hle : awayPrimitives 𝒜 ≤ LinearMap.ker (GradedAlgebra.proj 𝒜 1) :=
      iSup₂_le fun n hn y hy => by
        rw [LinearMap.mem_ker, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hy.1 hn]
    exact hle hx
  let ι' := awayInclusion 𝒜
  show Function.Bijective (SymmetricAlgebra.lift ι')
  constructor
  · refine Function.LeftInverse.injective (g := fun w => r w.1) fun s => ?_
    have hcomp : r.comp ((primitiveSubalgebraAwayFromOne 𝒜).val.comp
        (SymmetricAlgebra.lift ι')) = AlgHom.id R _ := by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => ?_)
      have hr := h.lift_eq (SymmetricAlgebra.ι R _ ∘ₗ LinearMap.codRestrict (awayPrimitives 𝒜)
        ((LinearMap.id - GradedAlgebra.proj 𝒜 1) ∘ₗ (Bialgebra.primitiveSubmodule R A).subtype)
        fun x => hπ x.1 x.2) ⟨x.1, awayPrimitives_le 𝒜 x.2⟩
      show r ((SymmetricAlgebra.lift ι' (SymmetricAlgebra.ι R _ x) :
        primitiveSubalgebraAwayFromOne 𝒜) : A) = SymmetricAlgebra.ι R _ x
      rw [SymmetricAlgebra.lift_ι_apply]
      exact hr.trans (congrArg (SymmetricAlgebra.ι R _)
        (Subtype.ext ((congrArg (x.1 - ·) (hfix x.1 x.2)).trans (sub_zero _))))
    exact DFunLike.congr_fun hcomp s
  · intro w
    have hle : primitiveSubalgebraAwayFromOne 𝒜 ≤
        ((primitiveSubalgebraAwayFromOne 𝒜).val.comp (SymmetricAlgebra.lift ι')).range := by
      refine Algebra.adjoin_le fun x hx => ⟨SymmetricAlgebra.ι R _ ⟨x, hx⟩, ?_⟩
      show ((SymmetricAlgebra.lift ι' (SymmetricAlgebra.ι R _ ⟨x, hx⟩) :
        primitiveSubalgebraAwayFromOne 𝒜) : A) = x
      rw [SymmetricAlgebra.lift_ι_apply]
      rfl
    obtain ⟨s, hs⟩ := hle w.2
    exact ⟨s, Subtype.ext hs⟩

/-! ### A variable of degree one and a variable of degree two -/

section Example

open MvPolynomial

attribute [local instance] MvPolynomial.PrimitiveVariables.bialgebra
  MvPolynomial.PrimitiveVariables.gradedBialgebra

/-- The variable of degree one is killed. -/
theorem proj_X_zero :
    (canonicalProjection (weightedHomogeneousSubmodule ℚ ![1, 2])
        PrimitiveVariables.isSymmetricAlgebra) (X 0) = 0 :=
  canonicalProjection_of_one _ _ (isWeightedHomogeneous_X ℚ ![1, 2] 0)
    (PrimitiveVariables.X_mem_primitiveSubmodule 0)

/-- The variable of degree two is fixed. -/
theorem proj_X_one :
    ((canonicalProjection (weightedHomogeneousSubmodule ℚ ![1, 2])
        PrimitiveVariables.isSymmetricAlgebra (X 1)) :
      MvPolynomial (Fin 2) ℚ) = X 1 :=
  canonicalProjection_of_ne_one _ _ (n := 2) (by norm_num)
    (isWeightedHomogeneous_X ℚ ![1, 2] 1) (PrimitiveVariables.X_mem_primitiveSubmodule 1)

/-- On the whole of `ℚ[x, y]` the projection substitutes `0` for `x`. -/
theorem proj_eq_substitution (p : MvPolynomial (Fin 2) ℚ) :
    ((canonicalProjection (weightedHomogeneousSubmodule ℚ ![1, 2])
        PrimitiveVariables.isSymmetricAlgebra p) :
      MvPolynomial (Fin 2) ℚ) = aeval ![0, X 1] p := by
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := (primitiveSubalgebraAwayFromOne _).val.comp
      (canonicalProjection (weightedHomogeneousSubmodule ℚ ![1, 2])
        PrimitiveVariables.isSymmetricAlgebra)) fun i => ?_) p
  fin_cases i
  · simpa using congrArg Subtype.val proj_X_zero
  · simpa using proj_X_one

/-- A value: `x y + y²` goes to `y²`. -/
theorem proj_value :
    ((canonicalProjection (weightedHomogeneousSubmodule ℚ ![1, 2])
        PrimitiveVariables.isSymmetricAlgebra (X 0 * X 1 + X 1 ^ 2)) :
      MvPolynomial (Fin 2) ℚ) = X 1 ^ 2 := by
  rw [proj_eq_substitution]
  simp

/-- `y` lies in `W`. -/
theorem X_one_mem :
    (X 1 : MvPolynomial (Fin 2) ℚ) ∈
      primitiveSubalgebraAwayFromOne (weightedHomogeneousSubmodule ℚ ![1, 2]) :=
  proj_X_one ▸ ((canonicalProjection (weightedHomogeneousSubmodule ℚ ![1, 2])
        PrimitiveVariables.isSymmetricAlgebra (X 1))).2

/-- `x` lies outside `W`. -/
theorem X_zero_notMem :
    (X 0 : MvPolynomial (Fin 2) ℚ) ∉
      primitiveSubalgebraAwayFromOne (weightedHomogeneousSubmodule ℚ ![1, 2]) := by
  intro hx
  have h1 := canonicalProjection_of_mem (weightedHomogeneousSubmodule ℚ ![1, 2])
    PrimitiveVariables.isSymmetricAlgebra hx
  rw [proj_X_zero] at h1
  exact X_ne_zero 0 h1.symm

/-- The projection is not the identity. -/
theorem proj_ne_id :
    ((canonicalProjection (weightedHomogeneousSubmodule ℚ ![1, 2])
        PrimitiveVariables.isSymmetricAlgebra (X 0)) :
      MvPolynomial (Fin 2) ℚ) ≠ X 0 := by
  rw [proj_X_zero]
  exact (X_ne_zero 0).symm

end Example

end GradedBialgebra.CanonicalProjectionSanity

end
