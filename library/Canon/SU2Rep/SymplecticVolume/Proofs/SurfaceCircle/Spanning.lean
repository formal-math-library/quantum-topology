import Canon.CyclicExpansion.Proofs.Existence.LiftSpan
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pullback
import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Existence
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Framed links of a surface times a circle as combinations of lifts of curve systems

A framed link of `X × S¹` is moved until its shadow on the surface has finitely many double
points. A function on the shadow with values in the circle which avoids the heights of the link
extends to a smooth section over an open set `F`; off this section the link lies in the thickened
surface over `F`, whose skein module is spanned by flat diagrams, that is, in `X × S¹`, by lifts
of curve systems.

## Main results

* `ConjectureProofs.SymplecticVolume.exists_section_avoiding`: the section.
* `ConjectureProofs.SymplecticVolume.exists_lift_combination_mk`: the combination, uniform in
  the parameter.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology Real LaurentPolynomial

namespace ConjectureProofs.SymplecticVolume

open Canon

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

omit [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] in
/-- A point of `X × S¹` whose height differs from the value of a section is beyond it by a turn
strictly between `0` and `1`. -/
theorem mem_range_sectionMap {F : TopologicalSpace.Opens X} (φ : F → Circle) {z : X × Circle}
    (hF : z.1 ∈ F) (hne : φ ⟨z.1, hF⟩ ≠ z.2) : z ∈ range (sectionMap φ) := by
  obtain ⟨u, hu⟩ := Circle.exp_surjective ((φ ⟨z.1, hF⟩)⁻¹ * z.2)
  have he : Circle.exp (2 * π * Int.fract (u / (2 * π))) = (φ ⟨z.1, hF⟩)⁻¹ * z.2 := by
    rw [← hu]
    refine Circle.exp_eq_exp.2 ⟨-⌊u / (2 * π)⌋, ?_⟩
    rw [Int.fract]
    push_cast
    field_simp
    ring
  have h0 : 0 < Int.fract (u / (2 * π)) := by
    refine (Int.fract_nonneg _).lt_of_ne fun h => hne ?_
    rw [← h, mul_zero, Circle.exp_zero] at he
    exact inv_mul_eq_one.1 he.symm
  refine ⟨(⟨z.1, hF⟩, ⟨_, h0, Int.fract_lt_one _⟩), Prod.ext rfl ?_⟩
  change φ ⟨z.1, hF⟩ * Circle.exp (2 * π * Int.fract (u / (2 * π))) = z.2
  rw [he, mul_inv_cancel_left]

/-- **A section avoiding a compact set.** Let `Z` be a compact subset of `X × S¹` whose points
over `C`, a finite set, are finite in number and are the only ones to share their projection.
There are an open set of the surface containing the projection of `Z` and a smooth map on it to
the circle which differs from the height of `Z` at every point. -/
theorem exists_section_avoiding [CompactSpace X] {Z : Set (X × Circle)} (hZ : IsCompact Z)
    {C : Set X} (hC : C.Finite) (hfib : ∀ x ∈ C, {z ∈ Z | z.1 = x}.Finite)
    (huni : ∀ y ∈ Z, ∀ z ∈ Z, y.1 = z.1 → y ≠ z → y.1 ∈ C) :
    ∃ (F : TopologicalSpace.Opens X) (φ : F → Circle), ContMDiff (𝓡 2) (𝓡 1) ∞ φ ∧
      ∀ z ∈ Z, ∃ h : z.1 ∈ F, φ ⟨z.1, h⟩ ≠ z.2 := by
  classical
  set D : Set (X × Circle) := {z ∈ Z | z.1 ∈ C} with hDdef
  have hD : D.Finite := (hC.biUnion hfib).subset fun z hz =>
    mem_biUnion (x := z.1) hz.2 ⟨hz.1, rfl⟩
  -- a value at every double point, different from the heights there
  obtain ⟨c, hc⟩ : ∃ c : Circle, c ∉ Prod.snd '' D := by
    have : Infinite Circle := by
      have hinj : InjOn (fun t : ℝ => Circle.exp t) (Ioo 0 1) := by
        intro a ha b hb h
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
        rcases lt_trichotomy k 0 with hk0 | rfl | hk0
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          nlinarith [Real.pi_gt_three, ha.1, ha.2, hb.1, hb.2]
        · simpa using hk
        · have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          nlinarith [Real.pi_gt_three, ha.1, ha.2, hb.1, hb.2]
      have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
      exact Infinite.of_injective _ hinj.injective
    exact (hD.image _).exists_notMem
  -- turns from the heights to that value
  have hval : ∀ z : D, ∃ v ∈ Ioo (0 : ℝ) 1, (z : X × Circle).2 * Circle.exp (2 * π * v) = c := by
    intro z
    obtain ⟨u, hu⟩ := Circle.exp_surjective ((z : X × Circle).2⁻¹ * c)
    have he : Circle.exp (2 * π * Int.fract (u / (2 * π))) = (z : X × Circle).2⁻¹ * c := by
      rw [← hu]
      refine Circle.exp_eq_exp.2 ⟨-⌊u / (2 * π)⌋, ?_⟩
      rw [Int.fract]
      push_cast
      field_simp
      ring
    refine ⟨_, ⟨(Int.fract_nonneg _).lt_of_ne fun h => hc ⟨z, z.2, ?_⟩, Int.fract_lt_one _⟩,
      by rw [he, mul_inv_cancel_left]⟩
    rw [← h, mul_zero, Circle.exp_zero] at he
    exact inv_mul_eq_one.1 he.symm
  choose v hv hvc using hval
  have : Finite D := hD.to_subtype
  obtain ⟨g, hg, hgD⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    (⟨v, continuous_of_discreteTopology⟩ : C(D, ℝ)) hv ⟨1 / 2, by norm_num⟩ hD.isClosed
  set f : X × Circle → Circle := fun z => z.2 * Circle.exp (2 * π * g z) with hfdef
  have hfc : Continuous f :=
    continuous_snd.mul (Circle.exp.continuous.comp (continuous_const.mul g.continuous))
  have hfD : ∀ z ∈ D, f z = c := fun z hz => by
    have h := DFunLike.congr_fun hgD ⟨z, hz⟩
    change g z = v ⟨z, hz⟩ at h
    rw [hfdef]
    simp only [h]
    exact hvc ⟨z, hz⟩
  have hfne : ∀ z, f z ≠ z.2 := fun z h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
      ((mul_eq_left.1 h).trans (Circle.exp_zero).symm)
    have hgk : g z = k := by
      have : 2 * π * (g z - k) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne']
    have h1 := hg z
    rw [hgk] at h1
    have h0 : 0 < k := by exact_mod_cast h1.1
    have h2 : k < 1 := by exact_mod_cast h1.2
    omega
  -- it descends to the shadow
  set S : Set X := Prod.fst '' Z with hSdef
  have hS : IsCompact S := hZ.image continuous_fst
  let π₁ : Z → S := fun z => ⟨(z : X × Circle).1, mem_image_of_mem _ z.2⟩
  have hπc : Continuous π₁ := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hπs : Surjective π₁ := by
    rintro ⟨x, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ
  have hπq : Topology.IsQuotientMap π₁ := hπc.isClosedMap.isQuotientMap hπc hπs
  choose sel hsel using hπs
  let φ₀ : S → ℂ := fun x => (f (sel x) : ℂ)
  have hφ₀ : ∀ z : Z, φ₀ (π₁ z) = (f z : ℂ) := by
    intro z
    by_cases h : (sel (π₁ z) : X × Circle) = z
    · simp only [φ₀, h]
    · have hfst : (sel (π₁ z) : X × Circle).1 = (z : X × Circle).1 :=
        congrArg Subtype.val (hsel (π₁ z))
      have hC' := huni _ (sel (π₁ z)).2 _ z.2 hfst h
      simp only [φ₀, hfD _ ⟨(sel (π₁ z)).2, hC'⟩, hfD _ ⟨z.2, hfst ▸ hC'⟩]
  have hφ₀c : Continuous φ₀ := hπq.continuous_iff.2 (by
    rw [show φ₀ ∘ π₁ = fun z : Z => (f z : ℂ) from funext hφ₀]
    exact continuous_subtype_val.comp (hfc.comp continuous_subtype_val))
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq hS.isClosed ⟨φ₀, hφ₀c⟩
  -- a smooth approximation
  have hΦZ : ∀ z ∈ Z, Φ z.1 = (f z : ℂ) := fun z hz => by
    rw [← hφ₀ ⟨z, hz⟩]
    exact DFunLike.congr_fun hΦ (π₁ ⟨z, hz⟩)
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Z, δ ≤ ‖(f z : ℂ) - (z.2 : ℂ)‖ := by
    rcases Z.eq_empty_or_nonempty with rfl | hne'
    · exact ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hZ.exists_isMinOn hne'
        (f := fun z => ‖(f z : ℂ) - (z.2 : ℂ)‖)
        (continuous_norm.comp ((continuous_subtype_val.comp hfc).sub
          (continuous_subtype_val.comp continuous_snd))).continuousOn
      refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun h => hfne z₀ (Subtype.ext h)), fun z hz => ?_⟩
      exact hmin hz
  have hδ2 : δ / 2 ≤ 1 ∨ Z = ∅ := by
    rcases Z.eq_empty_or_nonempty with h | ⟨z, hz⟩
    · exact Or.inr h
    · refine Or.inl ?_
      have := (hδle z hz).trans (norm_sub_le _ _)
      rw [Circle.norm_coe, Circle.norm_coe] at this
      linarith
  obtain ⟨ψ, hψ, -⟩ := Φ.continuous.exists_contMDiff_approx (I := 𝓡 2) (⊤ : ℕ∞)
    (ε := fun _ => δ / 2) continuous_const fun _ => half_pos hδ
  have hψc : Continuous ψ := ψ.contMDiff.continuous
  let F : TopologicalSpace.Opens X :=
    ⟨{x | ψ x ≠ 0}, isOpen_ne_fun hψc continuous_const⟩
  have hunit : ∀ x : F, ψ x / (‖ψ x‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun x => by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 x.2)]
  let φ : F → Circle := fun x => ⟨ψ x / (‖ψ x‖ : ℂ), hunit x⟩
  refine ⟨F, φ, ?_, fun z hz => ?_⟩
  · have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : F => ψ x / (‖ψ x‖ : ℂ) := by
      intro x
      have hψx : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x : F => ψ x) x :=
        (ψ.contMDiff.comp contMDiff_subtype_val).contMDiffAt
      have hd : ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) (ψ x) := by
        have hn : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ : ℂ)) (ψ x) :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_norm ℝ x.2)
        have hx0 : ((‖ψ x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)
        exact contDiffAt_id.mul (hn.inv hx0)
      exact hd.contMDiffAt.comp x hψx
    have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    exact h1.codRestrict_sphere (n := 1) hunit
  · have hclose : ‖ψ z.1 - (f z : ℂ)‖ < δ / 2 := by
      rw [← hΦZ z hz, ← dist_eq_norm]
      exact hψ z.1
    have hne0 : ψ z.1 ≠ 0 := fun h => by
      rw [h, zero_sub, norm_neg, Circle.norm_coe] at hclose
      rcases hδ2 with h' | rfl
      · linarith
      · exact hz
    refine ⟨hne0, fun h => ?_⟩
    -- the normalised value is as near to the approximation as the value approximated
    have hh : ψ z.1 / (‖ψ z.1‖ : ℂ) = (z.2 : ℂ) := congrArg Subtype.val h
    have hn : ‖ψ z.1 - (z.2 : ℂ)‖ ≤ ‖ψ z.1 - (f z : ℂ)‖ := by
      have he : ψ z.1 - (z.2 : ℂ) = ((‖ψ z.1‖ - 1 : ℝ) : ℂ) * (z.2 : ℂ) := by
        have hn0 : (‖ψ z.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hne0
        rw [div_eq_iff hn0] at hh
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, mul_comm]
        rw [← hh]
      rw [he, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have := abs_norm_sub_norm_le (ψ z.1) (f z : ℂ)
      rwa [Circle.norm_coe] at this
    have h3 : ‖(f z : ℂ) - (z.2 : ℂ)‖ ≤ ‖ψ z.1 - (f z : ℂ)‖ + ‖ψ z.1 - (z.2 : ℂ)‖ := by
      calc ‖(f z : ℂ) - (z.2 : ℂ)‖
          = ‖(ψ z.1 - (z.2 : ℂ)) - (ψ z.1 - (f z : ℂ))‖ := by ring_nf
        _ ≤ _ := (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith [hδle z hz]

/-- **The span.** A framed link in the product of a closed surface and the circle is a
combination, with Laurent polynomials for coefficients which do not depend on the parameter, of
lifts of curve systems. -/
theorem exists_lift_combination_mk [CompactSpace X] (o : ManifoldOrientation (𝓡 2) X)
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)) :
    ∃ (m : ℕ) (a : Fin m → ℤ[T;T⁻¹]) (C : Fin m → CurveSystem X)
      (b : ∀ k, Fin (C k).numCurves → ℤ)
      (L' : Fin m → FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)),
      (∀ k, (C k).IsLift (b k) (L' k)) ∧ ∀ A : ℂˣ,
        SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A L =
          ∑ k, LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A (a k) •
            SkeinModule.mk (o.prod TQFT.circleOrientation) ℂ A (L' k) := by
  -- an isotopic link with a regular shadow
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨L₁, hiso, hr, -⟩ := FramedLink.exists_isIsotopic_isRegularShadow_of_submersion
    (I := 𝓡 2) hE (p := (Prod.fst : X × Circle → X)) contMDiff_fst
    (fun x _ => by
      rw [mfderiv_fst]
      exact fun v => ⟨(v, 0), rfl⟩)
    (fun x _ => BoundarylessManifold.isInteriorPoint) L
  -- the section and the link beyond it
  have hfib : ∀ x ∈ L₁.shadowCrossings (Prod.fst : X × Circle → X),
      {z ∈ L₁.image | z.1 = x}.Finite := by
    intro x hx
    obtain ⟨y, hy, z, hz, hyz, hyx, hzx⟩ := hx
    refine ((finite_singleton z).insert y).subset fun w hw => ?_
    rcases hr.noTriple y hy z hz w hw.1 (hyx.trans hzx.symm) (hyx.trans hw.2.symm) with h | h | h
    · exact absurd h hyz
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  obtain ⟨F, φ, hφ, hav⟩ := exists_section_avoiding L₁.isCompact_image
    (FramedLink.finite_shadowCrossings contMDiff_fst hE hr) hfib
    fun y hy z hz e hne => ⟨y, hy, z, hz, hne, rfl, e.symm⟩
  set oX := o.prod TQFT.circleOrientation
  have hΨs := contMDiff_sectionMap (φ := φ) hφ
  set oF := oX.comap (sectionMap φ) (hΨs.of_le (by simp)) (bijective_differential_sectionMap hφ)
  have hΨo : IsOrientationPreserving oF oX (sectionMap φ) :=
    oX.isOrientationPreserving_comap _ _ _
  obtain ⟨K, hK⟩ := FramedLink.exists_map_eq hΨs (injective_sectionMap φ)
    (fun p => bijective_differential_sectionMap hφ p) L₁ fun z hz => by
      obtain ⟨hF, hne⟩ := hav z hz
      exact mem_range_sectionMap φ hF hne
  -- the expansion in the thickened surface over the Laurent polynomials
  choose D hD using fun q : Multicurve (𝓡 2) F => Quot.exists_rep q
  let c : Multicurve (𝓡 2) F → FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun q => (D q).flatLift
  set T₀ : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit with hT₀
  have hspan := SkeinModule.span_framedLifts_eq_top (o := oF) (R := ℤ[T;T⁻¹]) (A := T₀) (c := c)
    hE (isIntervalBundleWithZeroSection_prod (𝓡 2) F) fun q =>
      ⟨_, hD q, ⟨_, isIntervalBundleWithZeroSection_prod (𝓡 2) F⟩,
        Equiv.refl _, fun _ _ => rfl⟩
  obtain ⟨m, a, q, hq⟩ := Submodule.mem_span_set'.1
    (hspan ▸ Submodule.mem_top (x := SkeinModule.mk oF ℤ[T;T⁻¹] T₀ K))
  choose d hd using fun k => (q k).2
  choose b hb using fun k => exists_isLift_flatLift hφ (D (d k)) hΨo.injective_mfderiv
  refine ⟨m, a, _, b, _, hb, fun A => ?_⟩
  -- change of coefficients
  set ev := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A
  let _ : Algebra ℤ[T;T⁻¹] ℂ := ev.toAlgebra
  have hA : algebraMap ℤ[T;T⁻¹] ℂ (T₀ : ℤ[T;T⁻¹]) = (A : ℂ) := by
    change ev (T₀ : ℤ[T;T⁻¹]) = (A : ℂ)
    simp [ev, hT₀]
  obtain ⟨e, he⟩ := SkeinModule.exists_baseChange_equiv oF (A := T₀) (A' := A) hA
  have hsmul : ∀ (r : ℤ[T;T⁻¹]) (y : SkeinModule oF ℤ[T;T⁻¹] T₀),
      e (1 ⊗ₜ (r • y)) = ev r • e (1 ⊗ₜ y) := fun r y => by
    rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ r, map_smul]
    rfl
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso, ← hK]
  have hmap : SkeinModule.mk oX ℂ A (K.map hΨs (injective_sectionMap φ) hΨo.injective_mfderiv) =
      SkeinModule.map ℂ A hΨs (injective_sectionMap φ) hΨo (SkeinModule.mk oF ℂ A K) :=
    (SkeinModule.map_mk (R := ℂ) (A := A) hΨs (injective_sectionMap φ) hΨo K).symm
  refine hmap.trans ?_
  rw [← he, ← hq, TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsmul, ← hd k, he, map_smul, SkeinModule.map_mk]

end ConjectureProofs.SymplecticVolume

end
