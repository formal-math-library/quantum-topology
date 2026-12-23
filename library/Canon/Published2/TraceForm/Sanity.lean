import Canon.Lemmas.Checks.UnitaryRibbonForm
import Canon.Lemmas.FusionMat.FibonacciGalois
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.VecTrace
import Canon.Lemmas.YangLee.Dagger
import Canon.Published2.TraceForm
import Canon.TensorCat.Witnesses.SignTwist
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Tests for the trace form of a ribbon category with a dagger

* In a Hermitian ribbon category the form is Hermitian, and the category is unitary exactly when all
  the forms are positive definite.
* The form of an identity with itself is the dimension of the object, for the object `τ` of the
  Fibonacci category the golden ratio. The adjoint of the composition with `k` is the composition
  with `k†`.
* For finite-dimensional Hilbert spaces the form is the Hilbert–Schmidt inner product, which is
  positive definite. For the dagger twisted by signs it is not.
-/

namespace Published2.TraceForm.Sanity

universe v u

open CategoryTheory TensorCat MonoidalCategory DaggerCategory
open scoped ComplexOrder

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [DaggerCategory C] (hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C)))) (θ : 𝟭 C ≅ 𝟭 C)
  {W X Y Z : C}

/-- The form of the identity of `X` with itself is the dimension of `X`. -/
theorem traceForm_id (X : C) {d : ℂ} (hd : ribbonDim θ X = d • 𝟙 (𝟙_ C)) :
    traceForm hu θ X X (𝟙 X) (𝟙 X) = d := by
  rw [traceForm_eq_iff, Checks.UnitaryRibbon.dagger_one, Category.comp_id]
  exact hd

/-- The adjoint of the composition with `k` is the composition with `k†`. -/
theorem traceForm_comp_left (f : X ⟶ Y) (k : Y ⟶ Z) (g : X ⟶ Z) :
    traceForm hu θ X Z (f ≫ k) g = traceForm hu θ X Y f (g ≫ dagger k) := by
  rw [traceForm_eq_iff, ← Category.assoc, ribbonTrace_comm, ← Category.assoc,
    ← (traceForm_eq_iff hu θ).1 rfl, dagger_comp, dagger_dagger, Category.assoc]

/-- The adjoint of the composition with `k` on the other side is the composition with `k†`. -/
theorem traceForm_comp_right (k : W ⟶ X) (f : X ⟶ Y) (g : W ⟶ Y) :
    traceForm hu θ W Y (k ≫ f) g = traceForm hu θ X Y f (dagger k ≫ g) := by
  rw [traceForm_eq_iff, ← (traceForm_eq_iff hu θ).1 rfl, dagger_comp, dagger_dagger, Category.assoc]

variable {θ} (h : Checks.UnitaryRibbon.IsHermitian θ)

/-- In a Hermitian ribbon category the form is Hermitian. -/
theorem traceForm_swap (f g : X ⟶ Y) :
    traceForm h.unit θ X Y g f = starRingEnd ℂ (traceForm h.unit θ X Y f g) := by
  rw [traceForm_eq_iff, ← Checks.UnitaryRibbon.dagger_one, ← map_smulₛₗ,
    ← (traceForm_eq_iff h.unit θ).1 rfl, ← Checks.UnitaryRibbon.ribbonTrace_dagger h, dagger_comp,
    dagger_dagger]

/-- **The definition of the source**: a Hermitian ribbon category is unitary exactly when the forms
on all the morphism spaces are positive definite. -/
theorem isUnitaryRibbon_iff : IsUnitaryRibbon θ ↔
    ∀ (X Y : C) (f : X ⟶ Y), f ≠ 0 → 0 < traceForm h.unit θ X Y f f := by
  rw [Checks.UnitaryRibbon.isUnitaryRibbon_iff_isHermitian, and_iff_right h]
  refine ⟨fun hp X Y f hf => ?_, fun hp X Y f hf => ⟨_, hp X Y f hf, ?_⟩⟩
  · obtain ⟨c, hc, e⟩ := hp f hf
    rw [ribbonTrace_comm] at e
    rwa [(traceForm_eq_iff h.unit θ).2 e]
  · rw [ribbonTrace_comm]
    exact (traceForm_eq_iff h.unit θ).1 rfl

end General

open YangLee.FibonacciConjugate FSymbol.Fibonacci in
/-- **The Fibonacci category**: the form of the identity of `τ` with itself is the golden ratio. -/
theorem traceForm_fibonacci
    [r : RightRigidCategory (YangLee.FibonacciConjugate (RingHom.id ℂ)).Obj] :
    traceForm (isFusion (RingHom.id ℂ)).unit_end (twist (RingHom.id ℂ)) (label (RingHom.id ℂ) 1)
      (label (RingHom.id ℂ) 1) (𝟙 _) (𝟙 _) = Real.goldenRatio := by
  refine traceForm_id _ _ _ ((@Fib.ribbonDim_obj ℂ _ (YangLee.conjugateParameters (RingHom.id ℂ))
    zeta zeta_cyclotomic rfl r 1).trans ?_)
  congr 1
  change (zeta - zeta ^ 4 - 1)⁻¹ = _
  have h : zeta - zeta ^ 4 - 1 = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    rw [Real.inv_goldenRatio, Real.goldenConj]
    push_cast
    linear_combination -sqrt_five_eq / 2
  rw [h, Complex.ofReal_inv, inv_inv]

section Hilbert

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Finite-dimensional Hilbert spaces have duals, because finite-dimensional vector spaces do. -/
noncomputable local instance : RightRigidCategory FdHilb :=
  rightRigidCategoryOfEquivalence (F := FdHilb.forget) FdHilb.forget.asEquivalence.toAdjunction

local instance : MonoidalPreadditive FdHilb := IsMultitensor.monoidalPreadditiveB (k := ℂ)

local instance : MonoidalLinear ℂ FdHilb := IsMultitensor.monoidalLinear (k := ℂ)

/-- The endomorphisms of the unit object are numbers. -/
theorem unit_fdHilb : Function.Bijective (algebraMap ℂ (End (𝟙_ FdHilb))) :=
  (inferInstance : IsFusion ℂ FdHilb).unit_end

/-- For the trivial twist the trace of an endomorphism is the trace of the linear map. -/
theorem ribbonTrace_fdHilb {X : FdHilb} (f : X ⟶ X) :
    ribbonTrace (Iso.refl (𝟭 FdHilb)) f = LinearMap.trace ℂ X f • 𝟙 (𝟙_ FdHilb) := by
  have h := ribbonTrace_map FdHilb.forget (θ := Iso.refl _) (θ' := Iso.refl _) (fun _ => rfl) f
  rw [ribbonTrace_eq_braiding_comp_evaluation, Iso.refl_hom, NatTrans.id_app] at h
  dsimp only [Functor.id_obj] at h
  rw [Category.comp_id, fgModuleCat_loop_braiding] at h
  refine FdHilb.forget.map_injective ?_
  have h1 : η FdHilb.forget ≫ (LinearMap.trace ℂ X f • 𝟙 (𝟙_ (FGModuleCat ℂ))) ≫
      ε FdHilb.forget = FdHilb.forget.map (ribbonTrace (Iso.refl (𝟭 FdHilb)) f) := by
    refine (congrArg (fun g => η FdHilb.forget ≫ g ≫ ε FdHilb.forget) h).trans ?_
    simp
  rw [← h1, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.η_ε]
  exact (FdHilb.forget.map_smul (LinearMap.trace ℂ X f) (𝟙 (𝟙_ FdHilb))).symm

section Adjoint

attribute [local instance] FdHilb.adjointDagger

/-- **Hilbert spaces**: the trace form is the Hilbert–Schmidt inner product. -/
theorem traceForm_fdHilb {X Y : FdHilb} {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ X)
    (f g : X ⟶ Y) : traceForm unit_fdHilb (Iso.refl _) X Y f g =
      ∑ i, inner ℂ (g (b i)) (f (b i)) := by
  rw [traceForm_eq_iff, ribbonTrace_fdHilb]
  congr 1
  refine (LinearMap.trace_comp_comm' (FdHilb.adjoint g : Y →ₗ[ℂ] X) (f : X →ₗ[ℂ] Y)).trans ?_
  rw [LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ => FdHilb.adjoint_inner_right g (b i) (f (b i))

/-- **Unitarity**: the trace forms of finite-dimensional Hilbert spaces are positive definite. -/
theorem traceForm_self_pos {X Y : FdHilb} {f : X ⟶ Y} (hf : f ≠ 0) :
    0 < (traceForm unit_fdHilb (Iso.refl _) X Y f f).re := by
  let b := stdOrthonormalBasis ℂ X
  have h : ∃ i, f (b i) ≠ 0 := by
    by_contra! h0
    exact hf (b.toBasis.ext fun i => by simpa using h0 i)
  obtain ⟨i, hi⟩ := h
  rw [traceForm_fdHilb b, Complex.re_sum]
  refine Finset.sum_pos' (fun j _ => inner_self_nonneg (𝕜 := ℂ)) ⟨i, Finset.mem_univ i, ?_⟩
  exact (inner_self_nonneg (𝕜 := ℂ)).lt_of_ne fun h0 =>
    hi (inner_self_eq_zero.1 (Complex.ext h0.symm (inner_self_im (𝕜 := ℂ) (f (b i)))))

end Adjoint

/-- **A category that is not unitary**: for the dagger twisted by signs a trace form takes a
negative value. -/
theorem exists_traceForm_self_neg :
    ∃ (X Y : FdHilb) (f : X ⟶ Y),
      (@traceForm FdHilb _ _ _ _ _ _ _ _ FdHilb.signTwistedDagger unit_fdHilb (Iso.refl _)
        X Y f f).re < 0 := by
  let X : FdHilb := ⟨ℂ⟩
  let Y : FdHilb := ⟨EuclideanSpace ℂ (Fin 2)⟩
  let f : X ⟶ Y := LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ (Fin 2)) (WithLp.toLp 2 fun _ => 1)
  have hf : f ≠ 0 := fun h => by
    have h1 : (1 : ℂ) • (1 : ℂ) = 0 :=
      congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) (LinearMap.congr_fun h (1 : ℂ))
    simp at h1
  have hs : FdHilb.sgn X * FdHilb.sgn Y = -1 := by
    simp [FdHilb.sgn, X, Y]
  have h : @traceForm FdHilb _ _ _ _ _ _ _ _ FdHilb.signTwistedDagger unit_fdHilb (Iso.refl _)
      X Y f f = -@traceForm FdHilb _ _ _ _ _ _ _ _ FdHilb.adjointDagger unit_fdHilb (Iso.refl _)
        X Y f f := by
    refine (@traceForm_eq_iff FdHilb _ _ _ _ _ _ _ _ FdHilb.signTwistedDagger unit_fdHilb _ X Y f f
      _).2 ?_
    have e := (@traceForm_eq_iff FdHilb _ _ _ _ _ _ _ _ FdHilb.adjointDagger unit_fdHilb
      (Iso.refl _) X Y f f _).1 rfl
    refine Eq.trans ?_ ((congrArg Neg.neg e).trans (neg_smul _ _).symm)
    change ribbonTrace _ (((FdHilb.sgn X * FdHilb.sgn Y) • FdHilb.adjoint f) ≫ f) =
      -ribbonTrace _ (FdHilb.adjoint f ≫ f)
    rw [hs, Linear.smul_comp, ribbonTrace_smul, neg_one_smul]
  refine ⟨X, Y, f, ?_⟩
  rw [h, Complex.neg_re]
  exact neg_neg_of_pos (traceForm_self_pos hf)

end Hilbert

end Published2.TraceForm.Sanity
