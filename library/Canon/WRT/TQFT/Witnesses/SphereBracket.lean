/-
The invariant of Reshetikhin and Turaev of a framed link in the 3-sphere is its Kauffman bracket.
-/
import Canon.Lemmas.FurtherTheory.PointStateSpace.SphereBandValue
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.SphereBandFraming
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Framed links in the 3-sphere

The pair of the 3-sphere and a framed link has the value `η ⟨L⟩` of the invariant of Reshetikhin
and Turaev, where `⟨L⟩` is the Kauffman bracket.

## Main results

* `WRT.isPairValue_bracket`: a framed link of space, put into the 3-sphere.
* `WRT.exists_isPairValue_skein`: every framed link in the 3-sphere, by its class in the skein
  module.
-/

open scoped Manifold ContDiff
open Set Metric Skein WRT Skein.KauffmanSphere Diagram

noncomputable section

namespace WRT

/-- A tube along every band of a family in the 3-sphere, whose real segments are those of the bands
made thin. -/
theorem exists_tube_along {m : ℕ} {b : Fin m → ℝ × ℝ → ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hb : IsBandFamily (𝓡 3) b) :
    ∃ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L)
      (a : Fin m → ℝ), (∀ i, 0 < a i ∧ a i ≤ 1) ∧
      (∀ i (s t : ℝ), T i (s, (t : ℂ)) = b i (s / (2 * Real.pi), a i * Real.arctan t)) ∧
      bandSet (fun i (q : ℝ × ℝ) => T i (q.1, (q.2 : ℂ))) =
        bandSet fun i (q : ℝ × ℝ) => b i (q.1, a i * (Real.pi / 4) * q.2) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  obtain ⟨V, hVo, hCV, hVd⟩ := exists_disjoint_isOpen (C := fun i => range fun s => b i (s, 0))
    (fun i => Function.Periodic.compact_of_continuous (c := (1 : ℝ)) (fun s => hb.2.1 i s 0)
      one_ne_zero
      ((hb.1 i).continuous.comp (continuous_id.prodMk continuous_const)))
    fun i j hij => by
      rw [Set.disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact hij (hb.2.2.2.1 j i t 0 s 0 h0 h0 ht).1.symm
  choose a τ ha ha1 hs hp hd hV hi hreal using fun i => FurtherTheory.exists_thinTube (b := b i)
    ⟨fun _ => hb.1 i, fun _ => hb.2.1 i, fun _ => hb.2.2.1 i,
      fun k l s t s' t' ht ht' h => ⟨Subsingleton.elim k l, (hb.2.2.2.1 i i s t s' t' ht ht' h).2⟩,
      fun _ => hb.2.2.2.2 i⟩ (hVo i) fun s => hCV i ⟨s, rfl⟩
  have hsep : ∀ i j s t w w', τ i (s, w) = τ j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i j s t w w' h => by
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hVd i j hij) (hV i _) (h ▸ hV j _)
    exact ⟨rfl, hi i s t w w' h⟩
  let L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m :=
    { toFun := fun i t => τ i (t, 0)
      contMDiff' := fun i => Knot.Tube.contMDiff_comp_curve (hs i) contDiff_id contDiff_const
      periodic' := fun i t => hp i t 0
      mfderiv_ne_zero' := fun i t => Knot.Tube.mfderiv_comp_ne_zero (hs i) (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd i _)
      injective' := fun i j s t h => ⟨(hsep i j s t 0 0 h).1, (hsep i j s t 0 0 h).2.2⟩ }
  let T : Knot.Tube L :=
    { toFun := τ
      contMDiff' := hs
      periodic' := hp
      mfderiv_injective' := hd
      injective' := hsep
      core' := fun i t => rfl }
  refine ⟨L, T, a, fun i => ⟨ha i, ha1 i⟩, hreal, ?_⟩
  refine Set.ext fun x => exists_congr fun i => ⟨?_, ?_⟩
  · rintro ⟨s, t, ht, rfl⟩
    refine ⟨s / (2 * Real.pi), Real.arctan t / (Real.pi / 4), ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 ht
      have l1 := Real.arctan_strictMono.monotone h1
      have l2 := Real.arctan_strictMono.monotone h2
      rw [Real.arctan_neg, Real.arctan_one] at l1
      rw [Real.arctan_one] at l2
      rw [abs_div, abs_of_pos (by positivity : 0 < Real.pi / 4), div_le_one (by positivity)]
      exact abs_le.2 ⟨l1, l2⟩
    · show b i (_, a i * (Real.pi / 4) * _) = τ i (s, (t : ℂ))
      rw [hreal, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  · rintro ⟨s, t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    have hmem : Real.pi / 4 * t ∈ Icc (Real.arctan (-1)) (Real.arctan 1) := by
      rw [Real.arctan_neg, Real.arctan_one]
      constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      Real.continuous_arctan.continuousOn hmem
    refine ⟨2 * Real.pi * s, u, abs_le.2 hu, ?_⟩
    show τ i (2 * Real.pi * s, (u : ℂ)) = b i (_, a i * (Real.pi / 4) * _)
    rw [hreal, hue, mul_div_cancel_left₀ _ (by positivity), ← mul_assoc]


/-- The tube of a band carried from space to the sphere links its core with its parallel as often
as the two edges of the band are linked. -/
theorem gaussLinking_edgeCurve_eq_sphereLinkingNumber {m : ℕ} {b : Fin m → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hT : ∀ i (s t : ℝ), T i (s, (t : ℂ)) =
      Knot.stereoInv (b i (s / (2 * Real.pi), a i * Real.arctan t))) (i : Fin m) :
    GaussLinking.gaussLinking 1 (edgeCurve b i 1) (edgeCurve b i (-1)) =
      4 * Real.pi * ((T.corePair i).sphereLinkingNumber 0 1 : ℤ) := by
  have hval : ∀ (j : Fin 2) (t : ℝ), T.corePair i j t =
      Knot.stereoInv (b i (t / (2 * Real.pi), a i * Real.arctan ((j : ℕ) : ℝ))) := fun j t => by
    rw [← hT]
    show T i (t, ((j : ℕ) : ℂ)) = _
    rw [Complex.ofReal_natCast]
  obtain ⟨k, hk, -⟩ := (T.corePair i).exists_toSphere_eq fun j t h => by
    rw [hval] at h
    exact Knot.stereoInv_ne_spherePole _ h
  have hkb : ∀ (j : Fin 2) (t : ℝ), k j t =
      b i (t / (2 * Real.pi), a i * Real.arctan ((j : ℕ) : ℝ)) := fun j t =>
    Knot.stereoInv_injective (by rw [← hval, ← hk, Knot.Link.toSphere_apply])
  have hpi := Real.pi_pos
  have hedge : |a i * (Real.pi / 4)| ≤ 1 := by
    rw [abs_of_pos (mul_pos (ha i).1 (by positivity))]
    exact mul_le_one₀ (ha i).2 (by positivity) (by linarith [Real.pi_lt_four])
  have h1 := hb.gaussLinking_edgeCurve_of_ne i (t := 0) (t' := a i * (Real.pi / 4)) (by simp) hedge
    (mul_pos (ha i).1 (by positivity)).ne
  obtain ⟨z, hz⟩ := hb.exists_int_gaussLinking_edgeCurve i i
  have h2 : Knot.linkingIntegral (k 0) (k 1) = 4 * Real.pi * z := by
    rw [← hz, ← h1, Knot.linkingIntegral, ← GaussLinking.gaussLinking_comp_mul_left
      (Real.two_pi_pos.ne') (2 * Real.pi), div_self Real.two_pi_pos.ne']
    simp only [hkb]
    congr 1 <;> funext t <;> simp [mul_div_cancel_left₀, edgeCurve]
  rw [hz, ← hk, Knot.Link.sphereLinkingNumber_toSphere,
    k.linkingNumber_eq_of_linkingIntegral_eq (by decide) h2]

/-- The writhes of the components of a diagram add up to the sum of the signs of the crossings of a
component with itself. -/
theorem sum_linking_self (P : PD) (o : P.Orientation) :
    ∑ a, P.linking o a a = LinkPoly.KauffmanDescent.selfWrithe P := by
  rw [LinkPoly.KauffmanDescent.selfWrithe_eq P o]
  simp only [PD.linking, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : (∑ a, if P.overComponent c = a ∧ P.underComponent c = a then P.sign o c else 0) =
      if P.overComponent c = P.underComponent c then P.sign o c else 0 := by
    rw [Fintype.sum_eq_single (P.overComponent c) fun a ha => if_neg fun h => ha h.1.symm]
    exact if_congr ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩ rfl rfl
  rw [h]
  refine if_congr ?_ rfl rfl
  unfold PD.overComponent PD.underComponent
  split_ifs
  · exact eq_comm
  · exact Iff.rfl

/-- **The pair of the 3-sphere and a framed link.**  A framed link of space, put into the 3-sphere,
has the value `η` times its Kauffman bracket. -/
theorem isPairValue_bracket (p : ℕ) (A : ℂˣ) (K : FramedLink 𝓘(ℝ, E3) E3)
    {Λ : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hΛ : (Λ : Set ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Knot.stereoInv '' K) :
    IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) Λ
      (eta p A * K.bracket A) := by
  obtain ⟨n, b₀, hb₀, hK₀⟩ := K.exists_bands
  -- number the bands as `Fin (0 + n)`
  obtain ⟨m, hm, b, hb, hK⟩ : ∃ m, m = 0 + n ∧ ∃ b : Fin m → ℝ × ℝ → E3,
      IsBandFamily 𝓘(ℝ, E3) b ∧ (K : Set E3) = bandSet b :=
    ⟨0 + n, rfl, (Nat.zero_add n).symm ▸ ⟨b₀, hb₀, hK₀⟩⟩
  subst hm
  have hσ : IsBandFamily (𝓡 3) fun i q => Knot.stereoInv (b i q) :=
    hb.comp_of_preserves Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.preserves_stereoInv
  obtain ⟨L, T, a, ha, hT, hTb⟩ := exists_tube_along hσ
  let F : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (0 + n) :=
    ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩
  obtain ⟨D, o, f, K', P, comp, par, e, h1, h2, h3, h4, h5⟩ := exists_isFramedDiagramOfSphere F
  have hcore : (coreLink b hb).toSphere = L := Knot.Link.ext fun i t => by
    rw [← T.core, ← Complex.ofReal_zero, hT, Real.arctan_zero, mul_zero]
    rfl
  have hcode : IsCode K D :=
    ⟨0 + n, b, hb, o, hK, P, ⟨comp, par, h3⟩, K',
      Knot.Link.isotopic_of_isotopic_toSphere (hcore ▸ h1), h2⟩
  obtain ⟨B, B', hB, hB', hiso⟩ := exists_bandIsotopic_thin hσ (δ := fun i => a i * (Real.pi / 4))
    fun i => ⟨mul_pos (ha i).1 (by positivity),
      mul_le_one₀ (ha i).2 (by positivity) (by linarith [Real.pi_lt_four])⟩
  obtain ⟨ψ, hψ, hψ0, -, hψ1⟩ :=
    (hiso.ambientIsotopic finrank_euclideanSpace_fin).exists_diffeomorph_family
  have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
  have hall : (T.band (Fin.natAddEmb 0 (m := n)) : Set ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      bandSet fun i (q : ℝ × ℝ) => T i (q.1, (q.2 : ℂ)) := by
    show bandSet (fun (j : Fin n) (q : ℝ × ℝ) => T (Fin.natAdd 0 j) (q.1, (q.2 : ℂ))) = _
    refine Set.ext fun x => ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩,
      fun ⟨i, hi⟩ => ⟨Fin.cast (Nat.zero_add n) i, ?_⟩⟩
    show ∃ s t, |t| ≤ 1 ∧ T (Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i)) (s, ((t : ℝ) : ℂ)) = x
    rwa [show Fin.natAdd 0 (Fin.cast (Nat.zero_add n) i) = i from Fin.ext (by simp)]
  have hval := IsPairValue.of_homeomorph (TorusCores.isPairValue_band p A T D o e fun fr =>
    ⟨e.bijective, K', P, comp, par, h1, h2, h3, h4, fun s => rfl⟩)
    (ψ 1).toHomeomorph (ψ 1).contMDiff hψo (Λ' := Λ) (by
      rw [hall, hTb, ← hB', hΛ, hK]
      exact (hψ1.trans (hB.trans (bandSet_comp _ _))).symm)
  convert hval using 2
  rw [LinkPoly.multiBracketAt_C_mul_X, FramedLink.bracket_eq_of_isCode A hcode]
  congr 1
  have hf : K.framing = ∑ a, (T.corePair (e a)).sphereLinkingNumber 0 1 := by
    refine K.framing_eq_of_framingIntegral_eq hb hK ?_
    rw [Equiv.sum_comp e fun i => (T.corePair i).sphereLinkingNumber 0 1, framingIntegral,
      Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => gaussLinking_edgeCurve_eq_sphereLinkingNumber hb T ha hT i
  have h3 : twistFactor A 1 = -A ^ 3 := by simp [twistFactor]
  rw [hf, ← sum_linking_self D o, ← Finset.sum_sub_distrib, h3, ← Units.coe_prod]
  exact congrArg _ (map_prod (zpowersHom ℂˣ (-A ^ 3)) (fun a => Multiplicative.ofAdd
    ((T.corePair (e a)).sphereLinkingNumber 0 1 - D.linking o a a)) _)

/-- **The invariant of the 3-sphere is the Kauffman bracket.**  The skein module of the 3-sphere is
identified with `ℂ` by a linear map with the value `1` on the empty link, and every framed link of
the 3-sphere has `η` times the value of this map as a value. -/
theorem exists_isPairValue_skein (p : ℕ) (A : ℂˣ) :
    ∃ e : SkeinModule (Manifold.sphereOrientation 3) ℂ A ≃ₗ[ℂ] ℂ,
      e (SkeinModule.mk _ ℂ A ∅) = 1 ∧
      ∀ Λ, IsPairValue p A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) Λ (eta p A * e (SkeinModule.mk _ ℂ A Λ)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h1 : signedStereoInv 1 = Knot.stereoInv := funext fun x => by simp [signedStereoInv]
  have ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
      (signedStereoInv 1) := h1 ▸ Knot.preserves_stereoInv
  let m := LinearEquiv.ofBijective _ (SkeinModule.bijective_map_signedStereoInv ℂ A (one_mul 1) ho)
  have hm : ∀ K : FramedLink 𝓘(ℝ, E3) E3,
      m.symm (SkeinModule.mk _ ℂ A (K.map (signedStereoInv 1))) = SkeinModule.mk _ ℂ A K :=
    fun K => by
    rw [LinearEquiv.symm_apply_eq]
    exact (SkeinModule.map_mk (contMDiff_signedStereoInv 1) (signedStereoInv_injective (one_mul 1))
      ho K).symm
  refine ⟨m.symm.trans (SkeinModule.bracketEquiv A), ?_, fun Λ => ?_⟩
  · have h := hm ∅
    rw [FramedLink.map_empty] at h
    rw [LinearEquiv.trans_apply, h, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty]
  · obtain ⟨K, hK⟩ := (hasProjections_sphere (one_mul 1) ho).exists_isotopic_map
      finrank_euclideanSpace_fin Λ
    obtain ⟨ψ, hψ, hψ0, -, hψ1⟩ :=
      (FramedLink.IsotopicB.ambientIsotopic finrank_euclideanSpace_fin
        (Relation.EqvGen.symm _ _ hK)).exists_diffeomorph_family
    have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
      Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
    rw [SkeinModule.mk_eq_of_isotopic _ _ _ hK, LinearEquiv.trans_apply, hm,
      SkeinModule.bracketEquiv_mk]
    refine (isPairValue_bracket p A K (Λ := K.map (signedStereoInv 1)) ?_).of_homeomorph
      (ψ 1).toHomeomorph (ψ 1).contMDiff hψo hψ1.symm
    rw [FramedLink.coe_map (contMDiff_signedStereoInv 1) (signedStereoInv_injective (one_mul 1)) ho,
      h1]

end WRT
