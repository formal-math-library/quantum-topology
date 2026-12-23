/-
The SO(3) quantum representation by the operators of mapping cylinders.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.CurveOperator
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.CylinderRepresentation
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransfer
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransparency
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.WRT.SO3Torus
import Canon.Lemmas.WRT.SplittingTransport
import Canon.WRT.SO3Representation

/-!
# The `SO(3)` representation at order `2r` is that of mapping cylinders

Let `r ≥ 3` be odd and `A` a primitive `2r`-th root of unity.  The colours `1` and `r - 3` of a
simple closed curve then have one operator on the space of a Heegaard splitting.  So an automorphism
which carries the operators of curves with even colours as a diffeomorphism does also carries those
of all framed links of the thickened surface.  These span the endomorphisms, and a mapping class
therefore acts in the `SO(3)` quantum representation by the operator of its mapping cylinder.

## Main results

* `RefinedNotions.SO3Representation.carriesColouredCurves_iff`: coloured curves and framed links.
* `RefinedNotions.SO3Representation.isSO3Representation_iff_isBHMVRepresentation`: the representation
  by coloured curves is the one by mapping cylinders.
-/

open scoped Manifold ContDiff
open Polynomial Set Skein WRT

noncomputable section

namespace RefinedNotions.SO3Representation

/-- Where `S_n` and `T_(n+1) + 2` vanish, the colours `1` and `n - 2` agree. -/
private theorem aeval_chebyshevS_sub_two {B : Type*} [Ring B] [Algebra ℂ B] {x : B} {n : ℤ}
    (hS : aeval x (Chebyshev.S ℂ n) = 0) (hC : aeval x (Chebyshev.C ℂ (n + 1) + 2) = 0) :
    aeval x (Chebyshev.S ℂ (n - 2)) = x := by
  have h := congrArg (aeval x) (Chebyshev.S_eq_X_mul_S_add_C ℂ n)
  rw [map_add, map_ofNat, add_eq_zero_iff_eq_neg] at hC
  rw [map_mul, map_add, map_mul, hS, mul_zero, zero_add, hC, map_ofNat] at h
  have h₁ : aeval x (Chebyshev.S ℂ (n + 1)) = -1 :=
    smul_right_injective B (two_ne_zero (α := ℂ)) (by
      simp only [two_smul, ← two_mul]
      rw [h, mul_neg_one])
  rw [Chebyshev.S_sub_two, map_sub, map_mul, aeval_X, hS, Chebyshev.S_sub_one, map_sub, map_mul,
    hS, h₁]
  simp

section Immersion

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {G₁ : Type*} [TopologicalSpace G₁] {J' : ModelWithCorners ℝ E₁ G₁}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace G₁ F']

/-- A diffeomorphism carries immersed curves to immersed curves. -/
private theorem mfderiv_comp_ne_zero (e : F ≃ₘ^∞⟮J, J'⟯ F') {c : ℝ → F}
    (hc : ContMDiff 𝓘(ℝ, ℝ) J ∞ c) {t : ℝ} (h : mfderiv 𝓘(ℝ, ℝ) J c t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) J' (fun u => e (c u)) t ≠ 0 := fun h0 =>
  h (ContinuousLinearMap.ext fun v =>
    ((e.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
      (((mfderiv_comp_apply t (e.mdifferentiable (by simp) _)
        (hc.mdifferentiableAt (by simp)) v).symm.trans (DFunLike.congr_fun h0 v)).trans
          (map_zero _).symm))

end Immersion

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {A : ℂˣ}

/-- At order `2r` with `r = 2m + 1`, the colours `1` and `r - 3` of a curve have one operator. -/
private theorem aeval_chebyshevS_skeinOperator {m : ℕ} (hm : 1 ≤ m)
    (hA : IsPrimitiveRoot A (2 * (2 * m + 1))) {γ : C(Circle, F)} (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) J ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    aeval (skeinOperator s ℂ A (curveClass oF ℂ A (range γ))) (Chebyshev.S ℂ (2 * (m - 1) : ℕ)) =
      skeinOperator s ℂ A (curveClass oF ℂ A (range γ)) := by
  have := s.finrank_and_boundaryless.2
  -- the splitting along a copy of the surface over the plane
  obtain ⟨S, e, he⟩ := s.exists_closedOrientedManifold
  obtain ⟨t, hl, ho, hb⟩ := s.exists_splitting_of_diffeomorph e.symm he.diffeomorph_symm
  obtain ⟨Θ, -, hΘ⟩ := HeegaardSplitting.exists_linearEquiv_of_bicollar (s := s) (s' := t)
    (Φ := Diffeomorph.refl _ _ _) (φ := e.toEquiv)
    (ho ▸ Manifold.Orientation.preserves_diffeomorph_refl _) (fun x => by rw [hl]; exact Iff.rfl)
    (fun q => by
      rw [hb]
      exact congrArg s.bicollar (Prod.ext (e.symm_apply_apply q.1).symm rfl)) ℂ A
  obtain ⟨L, hL⟩ := KCF.exists_framedLink_range γ hinj hsm himm
    fun _ => BoundarylessManifold.isInteriorPoint
  have hL' := FramedLink.coe_map_prodMap_id e.contMDiff e.injective he L
  have hΘ' : Θ.conjAlgEquiv ℂ (skeinOperator s ℂ A (curveClass oF ℂ A (range γ))) =
      skeinOperator t ℂ A (curveClass S.orientation ℂ A (e '' range γ)) := by
    rw [curveClass_eq_mk_of_coe_eq oF ℂ A hL, curveClass_eq_mk_of_coe_eq S.orientation ℂ A
      (hL'.trans (by rw [hL, prodMap_image_prod, image_id]))]
    exact LinearMap.ext fun v => (hΘ L _ hL' _).trans (congrArg _ (Θ.apply_symm_apply v))
  -- the image of the curve in the copy
  obtain ⟨hγ, hr⟩ := KCF.isLoop_comp_exp ((⟨e, e.continuous⟩ : C(F, S.carrier)).comp γ)
    (e.injective.comp hinj) (e.contMDiff.comp hsm) (fun u => mfderiv_comp_ne_zero e hsm (himm u))
    fun _ => BoundarylessManifold.isInteriorPoint
  let c : Canon.SimpleClosedCurve (𝓡 2) S.carrier :=
    ⟨_, hγ.contMDiff, hγ.periodic, hγ.eq_add_int,
      fun u h0 => hγ.mfderiv_ne_zero u (ContinuousLinearMap.ext_ring h0)⟩
  obtain ⟨ρ, hρ⟩ := t.exists_algHom_skeinOperator ℂ A
  obtain ⟨h, h'⟩ := t.aeval_skeinOperator_curveClass_eq_zero hm (IsPrimitiveRoot.coe_units_iff.2 hA)
    ρ hρ c
  rw [hρ, show c.range = e '' range γ from hr.trans (range_comp e γ), ← hΘ'] at h h'
  rw [show ((2 * (m - 1) : ℕ) : ℤ) = (2 * m : ℕ) - 2 by omega]
  refine aeval_chebyshevS_sub_two ((Θ.conjAlgEquiv ℂ).injective ?_)
    ((Θ.conjAlgEquiv ℂ).injective ?_)
  · rw [map_zero, ← h]
    exact (aeval_algHom_apply (Θ.conjAlgEquiv ℂ) _ _).symm
  · rw [map_zero, ← h']
    exact_mod_cast (aeval_algHom_apply (Θ.conjAlgEquiv ℂ) _ _).symm

/-- **Coloured curves and framed links.**  At order `2r` an automorphism carries the operators of
curves with even colours as `f` does exactly when it carries the operator of every framed link of
`F × ℝ` to that of its image. -/
theorem carriesColouredCurves_iff {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r)
    (hA : IsPrimitiveRoot A (2 * r)) {f : Surface.diffeoGroup oF (∅ : Set F)}
    {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} :
    CarriesColouredCurves s A f T ↔ ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
        T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
          skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ
            T.toLinearMap := by
  obtain ⟨hE, _⟩ := s.finrank_and_boundaryless
  have hf := Surface.contMDiff_of_mem_diffeoGroup f.2
  refine ⟨fun h L L' hL => ?_, fun h γ _ n _ => ?_⟩
  · obtain ⟨m, rfl⟩ := hr
    have hm : 1 ≤ m := by omega
    let Φ : F ≃ₘ^∞⟮J, J⟯ F :=
      ⟨(f : F ≃ₜ F).toEquiv, hf, Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩
    obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
    let κ : SkeinAlgebra oF ℂ A →ₐ[ℂ] SkeinAlgebra oF ℂ A :=
      SkeinAlgebra.mapAlgHom hf (f : F ≃ₜ F).injective f.2.1.1.2.2
    have key : (T.conjAlgEquiv ℂ).toAlgHom.comp ρ = ρ.comp κ := by
      refine AlgHom.ext_of_adjoin_eq_top (KCF.adjoin_curveClass_eq_top hE oF ℂ A) ?_
      rintro _ ⟨γ, hinj, hsm, himm, rfl⟩
      have h1 := h (range γ) ⟨γ, (γ.continuous.isClosedEmbedding hinj).isEmbedding, rfl⟩
        (2 * (m - 1)) (even_two_mul _)
      have h2 := aeval_chebyshevS_skeinOperator s hm hA
        (γ := ((f : F ≃ₜ F) : C(F, F)).comp γ) ((f : F ≃ₜ F).injective.comp hinj) (hf.comp hsm)
        fun t => mfderiv_comp_ne_zero Φ hsm (himm t)
      rw [show range (((f : F ≃ₜ F) : C(F, F)).comp γ) = (f : F ≃ₜ F) '' range γ from
        range_comp _ γ] at h2
      rw [aeval_chebyshevS_skeinOperator s hm hA hinj hsm himm, h2, ← hρ, ← hρ,
        ← SO3Torus.map_curveClass] at h1
      exact h1
    have h1 := AlgHom.congr_fun key (SkeinModule.mk (thickenedOrientation oF) ℂ A L)
    have h2 : κ (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
        SkeinModule.mk (thickenedOrientation oF) ℂ A L' :=
      SkeinModule.map_mk_of_coe_eq (hf.prodMap contMDiff_id)
        ((f : F ≃ₜ F).injective.prodMap Function.injective_id)
        (preserves_prodMap_id_of_contMDiff hf f.2.1.1.2.2) hL
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h2, hρ, hρ] at h1
    exact (LinearEquiv.comp_toLinearMap_symm_eq _ _).1 h1
  · rw [SO3Torus.conj_aeval]
    congr 1
    rw [curveClass_of_boundaryless, curveClass_of_boundaryless, LinearEquiv.conj_apply,
      h _ _ (SO3Torus.coe_ofSet_image f γ), LinearMap.comp_assoc, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self]
    rfl

/-- **The representation by mapping cylinders.**  At a primitive `2r`-th root of unity, for every
odd `r ≥ 3` and every Heegaard splitting, the `SO(3)` quantum representation sends the class of a
diffeomorphism to the class of the operator which the theory `V_r` of Blanchet, Habegger, Masbaum
and Vogel assigns to its mapping cylinder. -/
theorem isSO3Representation_iff_isBHMVRepresentation {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r)
    (hA : IsPrimitiveRoot A (2 * r))
    {ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)} :
    IsSO3Representation s r A ρ ↔ FurtherNotions.IsBHMVRepresentation s r A ρ := by
  rw [FurtherNotions.QuantumAction.isBHMVRepresentation_iff s h3 hr, and_iff_right hA]
  refine ⟨fun h f T hT => (carriesColouredCurves_iff s hr h3 hA).1 ((h.2.2.2 f T).1 hT),
    fun h => ⟨hr, h3, hA.pow (by omega) rfl, fun f T =>
      ⟨fun hT => (carriesColouredCurves_iff s hr h3 hA).2 (h f T hT), fun hT => ?_⟩⟩⟩
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  rw [← hU]
  refine FurtherNotions.QuantumAction.mk_eq_mk_of_comp_skeinOperator s
    (FurtherNotions.QuantumAction.span_range_skeinOperator_eq_top s h3 hA.eq_orderOf.symm) f ?_
  rintro _ (rfl | rfl)
  exacts [(carriesColouredCurves_iff s hr h3 hA).1 hT, h f _ hU]

end RefinedNotions.SO3Representation

end
