import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.WindowEmbedding
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Isotopy
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.PushOff

/-!
# A trivial circle doubles the sum over directions

A circle that bounds a disc in a ball missing a link has linking number zero with the link and
with its shift along the normal of the disc, so the two directions of it contribute alike.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.WritheForm

open FrameParity Closure

/-- Isotopic links have the same sum over directions. -/
lemma writheSum_eq_of_isIsotopic {R : Type*} [CommRing R] (ι : Rˣ) {L L' : FramedLink (𝓡 3) E3}
    (h : L.IsIsotopic L') : writheSum L ι = writheSum L' ι :=
  writheSum_eq_of_isotopyStep ι (FramedLink.isIsotopic_iff_isotopyStep.1 h)

/-- The entries of linking matrices depend on the components in question alone. -/
lemma linkingMatrix_congr {A B : FramedLink (𝓡 3) E3} {i j : Fin A.numComponents}
    {i' j' : Fin B.numComponents} (hi : A.band i = B.band i') (hj : A.band j = B.band j')
    (h : i = j ↔ i' = j') :
    (toSpatial A).linkingMatrix i j = (toSpatial B).linkingMatrix i' j' := by
  have hc : A.curve i = B.curve i' := by simp only [funext_iff, FramedLink.curve, hi, implies_true]
  have hc' : A.curve j = B.curve j' := by
    simp only [funext_iff, FramedLink.curve, hj, implies_true]
  have hv : framing A i = framing B i' :=
    funext fun t => congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (congrFun hi t)
  rcases eq_or_ne i j with rfl | hij
  · obtain rfl := h.1 rfl
    rw [show (toSpatial A).linkingMatrix i i = (toSpatial A).framingNumber i from dif_pos rfl,
      show (toSpatial B).linkingMatrix i' i' = (toSpatial B).framingNumber i' from dif_pos rfl]
    refine ((toSpatial B).framingNumber_eq_of_hasPushOffLinking i' ?_).symm
    show HasPushOffLinking (B.curve i') (framing B i') _
    rw [← hc, ← hv]
    exact (toSpatial A).hasPushOffLinking_framingNumber i
  · rw [show (toSpatial A).linkingMatrix i j = (toSpatial A).toLink.linkingNumber hij from
      dif_neg hij, show (toSpatial B).linkingMatrix i' j' =
      (toSpatial B).toLink.linkingNumber (mt h.2 hij) from dif_neg (mt h.2 hij)]
    refine linkingNumber_eq_of_eq_intCast _ (Eq.trans ?_
      (linkingNumber_cast ((toSpatial B).toLink.areDisjointLoops (mt h.2 hij))).symm)
    show gaussLinkingIntegral (A.curve i) (A.curve j) =
      gaussLinkingIntegral (B.curve i') (B.curve j')
    rw [hc, hc']

/-- The sum over directions of two links that do not link is the product of theirs. -/
lemma writheSum_union {R : Type*} [CommRing R] (ι : Rˣ) {A B : FramedLink (𝓡 3) E3}
    (h : Disjoint A.image B.image)
    (h₀ : ∀ i j, (toSpatial (A.union B h)).linkingMatrix (Fin.castAdd _ i) (Fin.natAdd _ j) = 0)
    (h₀' : ∀ i j, (toSpatial (A.union B h)).linkingMatrix (Fin.natAdd _ j) (Fin.castAdd _ i) = 0) :
    writheSum (A.union B h) ι = writheSum A ι * writheSum B ι := by
  have key : ∀ a b, orientedWrithe (A.union B h) (Fin.append a b) =
      orientedWrithe A a + orientedWrithe B b := fun a b => by
    show (∑ i : Fin (A.numComponents + B.numComponents),
      ∑ j : Fin (A.numComponents + B.numComponents), _) = _
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, h₀, h₀', mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, orientedWrithe]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    · rw [linkingMatrix_congr (A := A.union B h) (B := A) (i := Fin.castAdd _ i)
        (j := Fin.castAdd _ j) (Fin.append_left _ _ i) (Fin.append_left _ _ j)
        (Fin.castAdd_injective _ _).eq_iff]
    · rw [linkingMatrix_congr (A := A.union B h) (B := B) (i := Fin.natAdd _ i)
        (j := Fin.natAdd _ j) (Fin.append_right _ _ i) (Fin.append_right _ _ j)
        (Fin.natAdd_injective _ _).eq_iff]
  rw [writheSum, writheSum, writheSum, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.appendEquiv A.numComponents B.numComponents) _ _ fun p => ?_).symm
  rw [← Units.val_mul, ← zpow_add, ← key]
  rfl

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3}

/-- A trivial circle doubles the sum over directions. -/
theorem writheSum_trivialCircle {R : Type*} [CommRing R] (ι : Rˣ) {L L' : FramedLink (𝓡 3) E3}
    (h : IsTrivialCircleExtension o L L') : writheSum L' ι = 2 * writheSum L ι := by
  obtain ⟨φ, hφ, hd, hsupp⟩ := h
  have hφs := contDiff_of_isPositiveEmbedding hφ
  let W : E3 →L[ℝ] E3 := windowLinear.symm
  have hWv : W vertical = vertical :=
    (ContinuousLinearEquiv.symm_apply_eq windowLinear).2 windowLinear_single.symm
  have hWi : Injective W := windowLinear.symm.injective
  have hfd : ∀ p, fderiv ℝ (φ ∘ W) p = (fderiv ℝ φ (W p)).comp W := fun p =>
    ((hφs.differentiable (by simp) _).hasFDerivAt.comp p W.hasFDerivAt).fderiv
  have himm : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3) (φ ∘ W) p) := fun p => by
    rw [mfderiv_eq_fderiv, hfd]
    exact (injective_fderiv hφ _).comp hWi
  set O := (circle 0 0).map (f := φ ∘ W) (hφs.comp W.contDiff).contMDiff
    (hφ.1.injective.comp hWi) himm
  have hW : (circle 0 0).image = windowLinear '' (unknotModel ∩ modelBox) := by
    rw [← image_window_unknot 0 0]
    refine image_congr fun p _ => ?_
    show pt 0 0 0 + windowLinear p = _
    rw [show pt 0 0 0 = (0 : E3) by ext i; fin_cases i <;> simp, zero_add]
  have hq : ∀ j t, W ((circle 0 0).curve j t) ∈ unknotModel ∩ modelBox := fun j t => by
    obtain ⟨p, hp, e⟩ : (circle 0 0).curve j t ∈ windowLinear '' (unknotModel ∩ modelBox) :=
      hW ▸ (circle 0 0).proj_band_mem_image j t
    rw [← e]
    exact (windowLinear.symm_apply_apply p).symm ▸ hp
  have hOs : O.support = localPiece φ unknotModel := by
    rw [FramedLink.support_map, IsVertical.support (L := circle 0 0) fun _ _ => rfl, hW,
      localPiece, image_image, image_image]
    refine image_congr fun p _ => Bundle.TotalSpace.ext
      (congrArg φ (windowLinear.symm_apply_apply p)) (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (φ ∘ W) (windowLinear p) vertical = _
    rw [mfderiv_eq_fderiv, hfd]
    show fderiv ℝ φ (windowLinear.symm (windowLinear p)) (W vertical) = _
    rw [windowLinear.symm_apply_apply, hWv]
    exact (DFunLike.congr_fun (mfderiv_eq_fderiv (f := φ) (x := p)) vertical).symm
  have hdis : Disjoint L.image O.image := by
    refine hd.mono_right ?_
    rw [FramedLink.image, hOs, localPiece, image_image]
    exact image_mono inter_subset_right
  have hcurve : ∀ j t, O.curve j t = φ (W ((circle 0 0).curve j t)) := fun _ _ => rfl
  have hframe : ∀ j t, framing O j t = fderiv ℝ φ (W ((circle 0 0).curve j t)) vertical :=
    fun j t => by
      show mfderiv (𝓡 3) (𝓡 3) (φ ∘ W) ((circle 0 0).curve j t) vertical = _
      rw [mfderiv_eq_fderiv, hfd]
      exact congrArg _ hWv
  have hsmall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ modelBox, u • q ∈ modelBox := fun u hu q hq i => by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (hq i)
  -- the circle has framing number zero
  have hO : ∀ j, (toSpatial O).framingNumber j = 0 := fun j => by
    refine (toSpatial O).framingNumber_eq_of_hasPushOffLinking j ?_
    set q := fun t => W ((circle 0 0).curve j t) with hq'
    have hqs : ContDiff ℝ ∞ q := W.contDiff.comp (contDiff_curve (circle 0 0) j)
    have hqp : Periodic q 1 := ((circle 0 0).periodic_curve j).comp W
    have hqi : ∀ s t, φ (q s) = φ (q t) → ∃ k : ℤ, t = s + k := fun s t e =>
      ((circle 0 0).isFramedLinkBand.injective j j s t (hWi (hφ.1.injective e))).2
    have hqz : ∀ t, q t 2 = 0 := fun t => (hq j t).1.2
    -- its shifts are null homotopic beside it
    have hzero : ∀ ε : ℝ, ε ≠ 0 →
        gaussLinkingIntegral (O.curve j) (fun t => φ (q t + ε • vertical)) = 0 := fun ε hε => by
      have hΓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ (p.1 • q p.2) :=
        hφs.comp (contDiff_fst.smul (hqs.comp contDiff_snd))
      have hΔ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ (p.1 • q p.2 + ε • vertical) :=
        hφs.comp ((contDiff_fst.smul (hqs.comp contDiff_snd)).add contDiff_const)
      have h := gaussLinkingIntegral_eq_of_homotopy (Γ := fun u t => φ (u • q t))
        (Δ := fun u t => φ (u • q t + ε • vertical)) hΓ.continuous
        (contDiff_deriv_snd (f := fun u t => φ (u • q t)) hΓ).continuous hΔ.continuous
        (contDiff_deriv_snd (f := fun u t => φ (u • q t + ε • vertical)) hΔ).continuous
        (fun u => ⟨(hΓ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
          (hΔ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
          fun t => by simp [hqp t], fun t => by simp [hqp t], fun s t e => hε ?_⟩) 1 0
      · simp only [one_smul, zero_smul] at h
        refine h.trans ?_
        simp [gaussLinkingIntegral, Matrix.det_fin_three]
      · simpa [vertical, hqz] using (congrArg (fun p : E3 => p 2) (hφ.1.injective e)).symm
    let P : ℝ × ℝ × ℝ → E3 := fun z => φ (q z.2.2) +
      ((1 - z.1) * z.2.1) • fderiv ℝ φ (q z.2.2) vertical +
        z.1 • (φ (q z.2.2 + z.2.1 • vertical) - φ (q z.2.2))
    have hP : ContDiff ℝ ∞ P := by
      have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => q z.2.2 :=
        hqs.comp (contDiff_snd.comp contDiff_snd)
      have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => z.2.1 := contDiff_fst.comp contDiff_snd
      exact ((hφs.comp h2).add (((contDiff_const.sub contDiff_fst).mul h1).smul
        (((hφs.fderiv_right (by norm_num)).comp h2).clm_apply contDiff_const))).add
          (contDiff_fst.smul ((hφs.comp (h2.add (h1.smul contDiff_const))).sub (hφs.comp h2)))
    have hper : ∀ u a, Periodic (fun t => P (u, a, t)) 1 := fun u a t => by simp [P, hqp t]
    have hPa : ∀ u t, fderiv ℝ P (u, 0, t) (0, 1, 0) = fderiv ℝ φ (q t) vertical := fun u t => by
      have h1 := (hP.differentiable (by simp) (u, 0, t)).hasFDerivAt.comp_hasDerivAt
        (f := fun a => (u, a, t)) (0 : ℝ)
        ((hasDerivAt_const 0 u).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)))
      have h3 : HasDerivAt (fun a : ℝ => q t + a • vertical) vertical 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (q t)
      refine h1.unique (((((hasDerivAt_id (0 : ℝ)).const_mul (1 - u)).smul_const
        (fderiv ℝ φ (q t) vertical)).const_add (φ (q t))).add ((((hφs.differentiable (by simp)
          (q t)).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) h3 (by simp)).sub_const
          (φ (q t))).const_smul u) |>.congr_deriv ?_)
      module
    have hne := eventually_forall_ne (c := fun t => φ (q t)) (P := P) (hqp.comp φ) hqi
      (hφs.comp hqs) hP (fun u t => by simp [P]) hper fun u t => by
        rw [hPa, ← hframe j t]
        exact LinearIndependent.pair_symm_iff.1 (independent_framing O j t)
    filter_upwards [nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) hne, self_mem_nhdsWithin]
      with ε hε hε0
    have h := gaussLinkingIntegral_eq_of_family (γ := fun t => φ (q t))
      (Q := fun p => P (p.1, ε, p.2)) (hφs.comp hqs) (hqp.comp φ)
      (hP.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))) (fun u => hper u ε)
      zero_le_one (hε (ne_of_gt hε0))
    simp only [P, sub_zero, one_mul, zero_smul, add_zero, sub_self, zero_mul, one_smul,
      add_sub_cancel] at h
    have hO' : (toSpatial O).framing j = fun t => fderiv ℝ φ (q t) vertical := funext (hframe j)
    rw [hO', Int.cast_zero]
    exact h.trans (hzero ε (ne_of_gt hε0))
  -- the circle and the link do not link
  have hcross : ∀ i j, gaussLinkingIntegral (L.curve i) (O.curve j) = 0 := fun i j => by
    have hΔ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ (p.1 • W ((circle 0 0).curve j p.2)) :=
      hφs.comp (contDiff_fst.smul
        ((W.contDiff.comp (contDiff_curve (circle 0 0) j)).comp contDiff_snd))
    have h := gaussLinkingIntegral_eq_of_family (contDiff_curve L i) (L.periodic_curve i) hΔ
      (fun u t => by simp [(circle 0 0).periodic_curve j t]) zero_le_one fun u hu s t e =>
        hd.notMem_of_mem_left (L.proj_band_mem_image i s)
          ⟨_, hsmall u hu _ (hq j t).2, e.symm⟩
    simp only [zero_smul, one_smul] at h
    refine h.symm.trans ?_
    simp [gaussLinkingIntegral, Matrix.det_fin_three]
  -- so the sums multiply
  have hsup : L'.support = (L.union O hdis).support := by
    rw [FramedLink.support_union, hOs, hsupp]
  rw [writheSum_eq_of_isIsotopic ι (FramedLink.isIsotopic_of_support_eq hsup),
    writheSum_union ι hdis (fun i j => ?_) fun i j => ?_]
  · have h1 : writheSum O ι = 2 := by
      have h0 : ∀ σ, orientedWrithe O σ = 0 := fun σ => by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have : Subsingleton (Fin O.numComponents) := inferInstanceAs (Subsingleton (Fin 1))
        obtain rfl := Subsingleton.elim i j
        rw [show (toSpatial O).linkingMatrix i i = (toSpatial O).framingNumber i from dif_pos rfl]
        exact mul_eq_zero_of_right _ (hO i)
      simp only [writheSum, h0, zpow_zero, Units.val_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      show ((Fintype.card (Fin 1 → ℤˣ) : ℕ) : R) = 2
      simp
    rw [h1, mul_comm]
  all_goals
    have hcd : (Fin.castAdd O.numComponents i : Fin (L.numComponents + O.numComponents)) ≠
        Fin.natAdd L.numComponents j := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have eL : (L.union O hdis).curve (Fin.castAdd O.numComponents i) = L.curve i :=
      funext fun t => congrArg (fun f : ℝ → TangentBundle (𝓡 3) E3 => (f t).proj)
        (Fin.append_left L.band O.band i)
    have eO : (L.union O hdis).curve (Fin.natAdd L.numComponents j) = O.curve j :=
      funext fun t => congrArg (fun f : ℝ → TangentBundle (𝓡 3) E3 => (f t).proj)
        (Fin.append_right L.band O.band j)
  · rw [show (toSpatial (L.union O hdis)).linkingMatrix _ _ = Link.linkingNumber _ hcd from
      dif_neg hcd]
    refine linkingNumber_eq_of_eq_intCast _ ?_
    rw [Int.cast_zero]
    exact (congrArg₂ gaussLinkingIntegral eL eO).trans (hcross i j)
  · rw [show (toSpatial (L.union O hdis)).linkingMatrix _ _ = Link.linkingNumber _ hcd.symm from
      dif_neg hcd.symm]
    refine linkingNumber_eq_of_eq_intCast _ ?_
    rw [Int.cast_zero, ← hcross i j, ← gaussLinkingIntegral_comm
      ⟨(contDiff_curve L i).of_le (by simp), (contDiff_curve O j).of_le (by simp),
        L.periodic_curve i, O.periodic_curve j, fun s t e =>
          hdis.notMem_of_mem_left (L.proj_band_mem_image i s)
            ((show (L.band i s).proj = (O.band j t).proj from e) ▸ O.proj_band_mem_image j t)⟩]
    exact congrArg₂ gaussLinkingIntegral eO eL

end Canon.Skein.WritheForm
