import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The Hilbert space of a bounded tracial state on a ⋆-algebra

For a tracial state `φ` on a ⋆-algebra `A` all of whose elements act boundedly on the left we
build the completion of `A` for `⟪a, b⟫ = φ (a⋆ b)`, with the two commuting actions of `A` and
the vector of `1`.

## Main definitions

* `Canon.BoundedTracialState`: the data.
* `Canon.BoundedTracialState.Space`, `lmul`, `rmul`, `vec`: the representation.
-/

open scoped ComplexOrder InnerProductSpace
open UniformSpace

namespace Canon

/-- A tracial state on a ⋆-algebra in which left multiplications are bounded. -/
structure BoundedTracialState (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] where
  /-- The functional. -/
  toLinearMap : A →ₗ[ℂ] ℂ
  map_one' : toLinearMap 1 = 1
  tracial : ∀ a b, toLinearMap (a * b) = toLinearMap (b * a)
  map_star : ∀ a, toLinearMap (star a) = starRingEnd ℂ (toLinearMap a)
  nonneg : ∀ a, 0 ≤ toLinearMap (star a * a)
  bounded : ∀ a, ∃ C : ℝ, ∀ b,
    (toLinearMap (star (a * b) * (a * b))).re ≤ C * (toLinearMap (star b * b)).re

namespace BoundedTracialState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (φ : BoundedTracialState A)

/-- The algebra with the inner product of the state. -/
def Pre (_φ : BoundedTracialState A) : Type _ := A

instance : AddCommGroup φ.Pre := inferInstanceAs (AddCommGroup A)
noncomputable instance : Module ℂ φ.Pre := inferInstanceAs (Module ℂ A)

/-- An element of the algebra, as a vector. -/
noncomputable def toPre : A ≃ₗ[ℂ] φ.Pre := LinearEquiv.refl ℂ A

/-- A vector of the pre-Hilbert space, as an element of the algebra. -/
noncomputable def ofPre : φ.Pre ≃ₗ[ℂ] A := φ.toPre.symm

omit [StarModule ℂ A] in
@[simp] theorem ofPre_toPre (a : A) : φ.ofPre (φ.toPre a) = a := rfl

omit [StarModule ℂ A] in
@[simp] theorem toPre_ofPre (a : φ.Pre) : φ.toPre (φ.ofPre a) = a := rfl

/-- The inner product `⟪a, b⟫ = φ (a⋆ b)`. -/
noncomputable abbrev preCore : PreInnerProductSpace.Core ℂ φ.Pre where
  inner a b := φ.toLinearMap (star (φ.ofPre a) * φ.ofPre b)
  conj_inner_symm a b := by rw [← φ.map_star, star_mul, star_star]
  re_inner_nonneg a := (Complex.nonneg_iff.1 (φ.nonneg _)).1
  add_left a b c := by rw [map_add, star_add, add_mul, map_add]
  smul_left a b c := by simp [star_smul]

noncomputable instance : SeminormedAddCommGroup φ.Pre :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := φ.preCore)

noncomputable instance : InnerProductSpace ℂ φ.Pre := InnerProductSpace.ofCore φ.preCore

theorem inner_pre (a b : φ.Pre) :
    ⟪a, b⟫_ℂ = φ.toLinearMap (star (φ.ofPre a) * φ.ofPre b) := rfl

theorem norm_pre_sq (a : φ.Pre) :
    ‖a‖ ^ 2 = (φ.toLinearMap (star (φ.ofPre a) * φ.ofPre a)).re := by
  rw [← φ.inner_pre, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

omit [StarModule ℂ A] in
theorem tracial_star (a : A) :
    φ.toLinearMap (star (star a) * star a) = φ.toLinearMap (star a * a) := by
  rw [star_star, φ.tracial]

/-- The Hilbert space of the state. -/
abbrev Space := Completion φ.Pre

/-- The vector of an element. -/
noncomputable def vec : A →ₗ[ℂ] φ.Space where
  toFun a := (φ.toPre a : φ.Space)
  map_add' a b := by rw [map_add, Completion.coe_add]
  map_smul' c a := by rw [map_smul, Completion.coe_smul]; rfl

theorem inner_vec (a b : A) : ⟪φ.vec a, φ.vec b⟫_ℂ = φ.toLinearMap (star a * b) :=
  Completion.inner_coe _ _

theorem denseRange_vec : DenseRange φ.vec :=
  Completion.denseRange_coe.comp φ.toPre.surjective.denseRange (Completion.continuous_coe _)

theorem inner_vec_one (a : A) : ⟪φ.vec 1, φ.vec a⟫_ℂ = φ.toLinearMap a := by
  rw [inner_vec, star_one, one_mul]

theorem exists_preLmul (a : A) : ∃ C : ℝ, ∀ x : φ.Pre,
    ‖φ.toPre (a * φ.ofPre x)‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := φ.bounded a
  refine ⟨Real.sqrt (max C 0), fun x => ?_⟩
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt (le_max_right _ _), φ.norm_pre_sq, φ.norm_pre_sq, φ.ofPre_toPre]
  exact (hC _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Complex.nonneg_iff.1 (φ.nonneg _)).1)

theorem exists_preRmul (a : A) : ∃ C : ℝ, ∀ x : φ.Pre,
    ‖φ.toPre (φ.ofPre x * a)‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := φ.exists_preLmul (star a)
  refine ⟨C, fun x => ?_⟩
  have hn : ∀ y : A, ‖φ.toPre (star y)‖ = ‖φ.toPre y‖ := fun y => by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, φ.norm_pre_sq,
      φ.norm_pre_sq, φ.ofPre_toPre, φ.ofPre_toPre, φ.tracial_star]
  have := hC (φ.toPre (star (φ.ofPre x)))
  rwa [φ.ofPre_toPre, ← star_mul, hn, hn, φ.toPre_ofPre] at this

/-- Left multiplication, as a linear map on the pre-Hilbert space. -/
noncomputable def preLmul (a : A) : φ.Pre →L[ℂ] φ.Pre :=
  (φ.toPre.toLinearMap ∘ₗ LinearMap.mulLeft ℂ a ∘ₗ φ.ofPre.toLinearMap).mkContinuous
    (φ.exists_preLmul a).choose (φ.exists_preLmul a).choose_spec

/-- Right multiplication, as a linear map on the pre-Hilbert space. -/
noncomputable def preRmul (a : A) : φ.Pre →L[ℂ] φ.Pre :=
  (φ.toPre.toLinearMap ∘ₗ LinearMap.mulRight ℂ a ∘ₗ φ.ofPre.toLinearMap).mkContinuous
    (φ.exists_preRmul a).choose (φ.exists_preRmul a).choose_spec

/-- Right multiplication on the Hilbert space. -/
noncomputable def rmul (a : A) : φ.Space →L[ℂ] φ.Space := (φ.preRmul a).completion

theorem rmul_vec (a b : A) : φ.rmul a (φ.vec b) = φ.vec (b * a) :=
  (φ.preRmul a).completion_apply_coe _

theorem ext_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : φ.Space →L[ℂ] E}
    (h : ∀ a, S (φ.vec a) = T (φ.vec a)) : S = T :=
  ContinuousLinearMap.ext fun ξ =>
    congrFun (φ.denseRange_vec.equalizer S.continuous T.continuous (funext h)) ξ

theorem completion_preLmul_vec (a b : A) : (φ.preLmul a).completion (φ.vec b) = φ.vec (a * b) :=
  (φ.preLmul a).completion_apply_coe _

/-- Left multiplication, as a representation on the Hilbert space. -/
noncomputable def lmul : A →⋆ₐ[ℂ] (φ.Space →L[ℂ] φ.Space) where
  toFun a := (φ.preLmul a).completion
  map_one' := φ.ext_vec fun b => by
    rw [φ.completion_preLmul_vec, one_mul]; rfl
  map_mul' a a' := φ.ext_vec fun b => by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, φ.completion_preLmul_vec,
      φ.completion_preLmul_vec, φ.completion_preLmul_vec, mul_assoc]
  map_zero' := φ.ext_vec fun b => by
    rw [φ.completion_preLmul_vec, zero_mul, map_zero]; rfl
  map_add' a a' := φ.ext_vec fun b => by
    rw [add_apply, φ.completion_preLmul_vec, φ.completion_preLmul_vec,
      φ.completion_preLmul_vec, add_mul, map_add]
  commutes' c := φ.ext_vec fun b => by
    rw [φ.completion_preLmul_vec, ← Algebra.smul_def, map_smul, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' a := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ξ η => ?_
    refine φ.denseRange_vec.induction_on₂ (p := fun ξ η =>
      ⟪(φ.preLmul (star a)).completion ξ, η⟫_ℂ =
      ⟪ξ, (φ.preLmul a).completion η⟫_ℂ) ?_ (fun b c => ?_) ξ η
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [φ.completion_preLmul_vec, φ.completion_preLmul_vec, inner_vec, inner_vec, star_mul,
        star_star, mul_assoc]

theorem lmul_vec (a b : A) : φ.lmul a (φ.vec b) = φ.vec (a * b) := φ.completion_preLmul_vec a b

theorem commute_lmul_rmul (a b : A) : Commute (φ.lmul a) (φ.rmul b) :=
  φ.ext_vec fun c => by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, lmul_vec, rmul_vec,
      mul_assoc]

theorem star_rmul (a : A) : star (φ.rmul a) = φ.rmul (star a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ξ η => ?_).symm
  refine φ.denseRange_vec.induction_on₂ (p := fun ξ η => ⟪φ.rmul (star a) ξ, η⟫_ℂ =
    ⟪ξ, φ.rmul a η⟫_ℂ) ?_ (fun b c => ?_) ξ η
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [rmul_vec, rmul_vec, inner_vec, inner_vec, star_mul, star_star, mul_assoc, φ.tracial,
      mul_assoc]

end BoundedTracialState

end Canon
