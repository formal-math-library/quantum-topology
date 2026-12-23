/-
Tests of the inner product space of morphisms.
-/
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Published3.TensorCat.HomCore
import Canon.TensorCat.OrthonormalFamily
import Canon.TensorCat.Unitary.CStarTensor.Sanity
import Canon.TensorCat.Witnesses.SignTwist
import Canon.TensorCat.Witnesses.UnitaryRepSqrt

/-!
# Tests of the inner product space of morphisms

The finite-dimensional Hilbert spaces form a C*-category, where the morphisms from `ℂ` to `H` have
the inner product of `H`.  In every C*-category the inner product gives the norm of the morphisms,
so that the space is complete, and the orthonormal families are those of
`TensorCat.IsOrthonormalFamily`.
-/

namespace Published3.HomCoreSanity

open CategoryTheory TensorCat DaggerCategory MonoidalCategory Filter Topology

attribute [local instance] FdHilb.adjointDagger

/-- The inner product of two operators from `ℂ` to a Hilbert space is that of the values at `1`. -/
theorem exists_homCore_inner_eq : ∃ (_ : IsCStarCategory FdHilb)
    (hS : Function.Bijective (algebraMap ℂ (End (𝟙_ FdHilb)))),
    ∀ (H : FdHilb) (f g : 𝟙_ FdHilb ⟶ H),
      (homCore hS H).inner f g = inner ℂ (f (1 : ℂ)) (g (1 : ℂ)) := by
  have := simple_unit (C := FdHilb) ℂ
  have : IsCStarCat FdHilb := ⟨FdHilb.eq_zero_of_adjoint_comp_self, fun X Y f => by
    obtain ⟨g, hg, h, -⟩ := FdHilb.exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute f
    exact ⟨g, h.trans (congrArg (g ≫ ·) hg.symm)⟩⟩
  refine ⟨(IsSemisimpleCStarCategory.of_isCStarCat FdHilb).toIsCStarCategory,
    IsLocallyFinite.bijective_algebraMap_end ℂ _, fun H f g => homInner_eq_iff.2 ?_⟩
  have h1 (z : ℂ) : inner ℂ (1 : ℂ) z = z := by simp
  refine LinearMap.ext_ring ((h1 _).symm.trans ?_)
  exact (FdHilb.adjoint_inner_right f (1 : ℂ) _).trans (mul_one _).symm

/-- For complex numbers as morphisms the inner product of `z` and `w` is `z̄ w`. -/
theorem exists_homCore_inner_eq_star_mul : ∃ (_ : IsCStarCategory (OneObject ℂ))
    (hS : Function.Bijective (algebraMap ℂ (End (⟨⟩ : OneObject ℂ)))), ∀ z w : ℂ,
      (homCore hS ⟨⟩).inner (OneObject.ofElem ⟨⟩ ⟨⟩ z) (OneObject.ofElem ⟨⟩ ⟨⟩ w) = star z * w := by
  refine ⟨CStarTensorSanity.isCStarCategory_oneObject ℂ, ⟨fun a b h => ?_, fun f =>
    ⟨OneObject.toElem f, mul_one (OneObject.toElem f)⟩⟩,
    fun z w => homInner_eq_iff.2 (mul_one (star z * w)).symm⟩
  exact (mul_one a).symm.trans ((congrArg OneObject.toElem h).trans (mul_one b))

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [IsCStarCategory C] {S X : C} (hS : Function.Bijective (algebraMap ℂ (End S)))

/-- The norm of the inner product space is the norm of the C*-category. -/
theorem norm_eq (N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y))
    (hN : ∀ (X Y : C) (f : X ⟶ Y), N X Y f = 0 → f = 0)
    (hsq : ∀ (X Y : C) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2) (f : S ⟶ X) :
    letI := @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ X) _ _ _ (homCore hS X)
    ‖f‖ = N S X f := by
  have h0 : 𝟙 S ≠ 0 := fun h => one_ne_zero (hS.1 (a₁ := 1) (a₂ := 0) (by
    rw [map_one, map_zero]
    exact h))
  have h1 : N S S (𝟙 S) = 1 := by
    have h := hsq S S (𝟙 S)
    rw [dagger_id, Category.comp_id, sq] at h
    exact (mul_eq_left₀ fun h => h0 (hN S S _ h)).1 h.symm
  have hre : 0 ≤ (homInner hS f f).re := (homCore hS X).re_inner_nonneg f
  obtain ⟨r, hr : homInner hS f f = r⟩ :=
    Complex.conj_eq_iff_real.1 ((homCore hS X).conj_inner_symm f f)
  have h2 := hsq S X f
  rw [hr, Complex.ofReal_re] at hre
  rw [comp_dagger_eq (hS := hS), map_smul_eq_mul, h1, mul_one, hr, Complex.norm_of_nonneg hre] at h2
  refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (apply_nonneg (N S X) f))
  exact (congrArg Complex.re hr).trans h2

/-- The inner product space is complete: it is a Hilbert space. -/
theorem completeSpace :
    letI := @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ X) _ _ _ (homCore hS X)
    CompleteSpace (S ⟶ X) := by
  obtain ⟨N, hN, hcomplete, -, hsq⟩ := IsCStarCategory.exists_cstarNorm (C := C)
  let := @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ X) _ _ _ (homCore hS X)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨f, hf⟩ := hcomplete S X u fun ε hε => by
    obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨n, fun p hp q hq => ?_⟩
    rw [← norm_eq hS N hN hsq, ← dist_eq_norm]
    exact hn p hp q hq
  refine ⟨f, tendsto_iff_norm_sub_tendsto_zero.2 (hf.congr fun n => ?_)⟩
  exact (norm_eq hS N hN hsq _).symm

/-- The orthonormal families are those of `TensorCat.IsOrthonormalFamily`. -/
theorem orthonormal_iff {ι : Type*} [DecidableEq ι] (v : ι → (S ⟶ X)) :
    letI := @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ X) _ _ _ (homCore hS X)
    letI := InnerProductSpace.ofCore (homCore hS X).toCore
    Orthonormal ℂ v ↔ IsOrthonormalFamily v := by
  let := @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ X) _ _ _ (homCore hS X)
  let := InnerProductSpace.ofCore (homCore hS X).toCore
  rw [orthonormal_iff_ite, forall_comm]
  refine forall_congr' fun i => forall_congr' fun j => homInner_eq_iff.trans ?_
  rw [ite_smul, one_smul, zero_smul, if_congr eq_comm rfl rfl]

end Published3.HomCoreSanity
