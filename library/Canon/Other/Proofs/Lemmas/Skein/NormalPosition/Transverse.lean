import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.Transversality

/-!
# Moving curves to be transverse to the edges

Finitely many smooth curves in the punctured surface, which may end on the boundary, are made
transverse to all interior edges by a motion of the surface that is the identity near the boundary:
along one edge after another the band is shifted to a regular level.

## Main results

* `Canon.IdealTriangulation.exists_family_transverse`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- One more edge is made transverse by a motion supported in its band. -/
lemma exists_family_transverse_edge {ι : Type*} [Finite ι] {p : Fin T.numFaces × Fin 3}
    (B : T.SideBand p) {γ : ι → ℝ → S.punctured} {K W : ι → Set ℝ}
    (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, ContinuousOn (γ i) (K i)) (hW : ∀ i, IsOpen (W i))
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (γ i) (W i))
    (hKW : ∀ i, ∀ t ∈ K i, (γ i t : S.carrier) ∈ S.interior → t ∈ W i) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      (∀ i, ∀ t ∈ K i, (Φ 1 (γ i t) : S.carrier) ∈ (T.edge (T.side p.1 p.2)).inner →
        T.CrossesTransversally (fun u => (Φ 1 (γ i u) : S.carrier)) t (T.side p.1 p.2)) ∧
      ∀ e ≠ T.side p.1 p.2, (T.edge e).IsInterior → ∀ i, ∀ t ∈ K i,
        (Φ 1 (γ i t) : S.carrier) ∈ (T.edge e).inner →
        (γ i t : S.carrier) ∈ (T.edge e).inner ∧
        (T.CrossesTransversally (fun u => (γ i u : S.carrier)) t e →
          T.CrossesTransversally (fun u => (Φ 1 (γ i u) : S.carrier)) t e) := by
  classical
  set sc : ι → ℝ → S.carrier := fun i u => (γ i u : S.carrier) with hsc_def
  have hscs : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (sc i) (W i) := fun i =>
    contMDiff_subtype_val.comp_contMDiffOn (hs i)
  have hrange : ∀ i t, t ∈ K i → sc i t ∈ range B.toFun → t ∈ W i := fun i t ht h => by
    obtain ⟨z, hz⟩ := h
    exact hKW i t ht (show sc i t ∈ S.interior from hz ▸ B.mem_interior z)
  -- the places of the curves in the closed strip
  set P : Set (ℝ × ℝ) := {z | z.2 ∈ Icc (-1 : ℝ) 1 ∧ B.toPunctured z ∈ ⋃ i, γ i '' K i}
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ z ∈ P, |z.1| < N := by
    have hS : IsClosed (Subtype.val ⁻¹' (B.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1)) : Set S.punctured) :=
      B.isClosed_image (isClosed_univ.prod isClosed_Icc) (fun z hz => hz.2)
    have hcpt : IsCompact (Subtype.val '' ((⋃ i, γ i '' K i) ∩
        Subtype.val ⁻¹' (B.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1))) : Set S.carrier) :=
      ((isCompact_iUnion fun i => (hK i).image_of_continuousOn (hc i)).inter_right hS).image
        continuous_subtype_val
    have hc2 := hcpt.image_of_continuousOn (f := fun x => |(B.coord x).1|) fun x ⟨y, hy, hyx⟩ => by
      obtain ⟨z, -, hz⟩ := hy.2
      exact ((continuous_abs.comp continuous_fst).continuousAt.comp
        (B.contMDiffAt_coord (hyx ▸ ⟨z, hz⟩)).continuousAt).continuousWithinAt
    obtain ⟨N, hN⟩ := hc2.bddAbove
    refine ⟨max N 0 + 1, by positivity, fun z ⟨hz, hzK⟩ => ?_⟩
    have h := hN ⟨B.toFun z, ⟨B.toPunctured z, ⟨hzK, z, ⟨mem_univ _, hz⟩, rfl⟩, rfl⟩, rfl⟩
    simp only [B.coord_toFun] at h
    linarith [le_max_left N 0]
  set χ := plateau N (N + 1)
  set β := plateau (1 / 2) 1
  have hχ : ContDiff ℝ ∞ χ := contDiff_plateau _ _
  have hβ : ContDiff ℝ ∞ β := contDiff_plateau _ _
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, |deriv β x| ≤ M := by
    obtain ⟨M, hM⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support
      (f := deriv β) (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ))
        (b := 2)) fun x hx => abs_le.1 (not_lt.1 fun h2 => hx (by
          have : β =ᶠ[𝓝 x] fun _ => 0 :=
            (continuous_abs.continuousAt.eventually_const_lt
              (show (1 : ℝ) < |x| by linarith)).mono
                fun y hy => plateau_eq_zero (by norm_num) hy.le
          simp [this.deriv_eq])))
    exact ⟨M, fun x => (Real.norm_eq_abs _).symm.trans_le (hM x)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- the level
  set U : ι → Set ℝ := fun i => W i ∩ sc i ⁻¹' range B.toFun
  set f : ι → ℝ → ℝ := fun i u => (B.coord (sc i u)).2
  obtain ⟨c, hc0, hc1, hcreg⟩ := exists_level_forall_deriv_ne_zero
    (U := U) (fun i => (hscs i).continuousOn.isOpen_inter_preimage (hW i)
      B.isOpenEmbedding.isOpen_range)
    (f := f)
    (fun i u hu => (contDiff_snd.contDiffAt.comp u
      (((B.contMDiffAt_coord hu.2).of_le (by simp)).comp u
        (((hscs i).contMDiffAt ((hW i).mem_nhds hu.1)).of_le
          (by simp))).contDiffAt).contDiffWithinAt)
    (δ := min (1 / 4) (1 / (M + 1))) (lt_min (by norm_num) (by positivity))
  have hcM : c * M < 1 := by
    have := hc1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith
  have hc4 : c < 1 / 4 := hc1.trans_le (min_le_left _ _)
  set σ : ℝ → ℝ := Real.smoothTransition
  set g : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => (q.1, q.2 + σ s * c * χ q.1 * β q.2) with hg_def
  have hbound : ∀ s x r, |r| ≤ M → |σ s * c * χ x * r| ≤ c * M := fun s x r hr => by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s),
      abs_of_nonneg hc0.le, abs_of_nonneg (plateau_mem_Icc _ _ x).1]
    calc σ s * c * χ x * |r| ≤ 1 * c * 1 * M := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
            (Real.smoothTransition.le_one s) hc0.le) (plateau_mem_Icc _ _ x).2
            (plateau_mem_Icc _ _ x).1 (by linarith)) hr (abs_nonneg _) (by linarith)
      _ = c * M := by ring
  have hderiv : ∀ s x y, HasDerivAt (fun y => y + σ s * c * χ x * β y)
      (1 + σ s * c * χ x * deriv β y) y := fun s x y =>
    (hasDerivAt_id y).add ((hβ.differentiable (by simp) y).hasDerivAt.const_mul _)
  have hpos : ∀ s x y, 0 < 1 + σ s * c * χ x * deriv β y := fun s x y => by
    linarith [neg_abs_le (σ s * c * χ x * deriv β y), hbound s x _ (hM y)]
  have hgs : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g q.1 q.2 := by
    refine (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add ?_)
    exact (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
      (hχ.comp (contDiff_fst.comp contDiff_snd))).mul (hβ.comp (contDiff_snd.comp contDiff_snd))
  set C : Set (ℝ × ℝ) := Icc (-(N + 1)) (N + 1) ×ˢ Icc (-1 : ℝ) 1
  have hgC : ∀ s q, q ∉ C → g s q = q := by
    intro s q hq
    refine Prod.ext rfl ?_
    show q.2 + σ s * c * χ q.1 * β q.2 = q.2
    rw [mem_prod, not_and_or] at hq
    rcases hq with h | h <;> simp only [mem_Icc, not_and_or, not_le] at h
    · rw [show χ q.1 = 0 from plateau_eq_zero (by linarith) (le_abs.2 (h.elim
        (fun h => .inr (by linarith)) fun h => .inl h.le))]
      ring
    · rw [show β q.2 = 0 from plateau_eq_zero (by norm_num) (le_abs.2 (h.elim
        (fun h => .inr (by linarith)) fun h => .inl h.le))]
      ring
  have hginj : ∀ s, Injective (g s) := fun s q q' h => by
    have h1 : q.1 = q'.1 := (congrArg Prod.fst h :)
    have h2 := congrArg Prod.snd h
    simp only [hg_def, h1] at h2
    exact Prod.ext h1
      ((strictMono_of_hasDerivAt_pos (hderiv s q'.1) (hpos s q'.1)).injective h2)
  have hgsurj : ∀ s, Surjective (g s) := fun s q => by
    have hcont : Continuous fun y => y + σ s * c * χ q.1 * β y :=
      continuous_id.add (continuous_const.mul hβ.continuous)
    have hb : ∀ y, |σ s * c * χ q.1 * β y| ≤ 1 := fun y => by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s),
        abs_of_nonneg hc0.le, abs_of_nonneg (plateau_mem_Icc _ _ q.1).1,
        abs_of_nonneg (plateau_mem_Icc _ _ y).1]
      calc σ s * c * χ q.1 * β y ≤ 1 * 1 * 1 * 1 := by
            refine mul_le_mul (mul_le_mul (mul_le_mul (Real.smoothTransition.le_one s)
              (by linarith) hc0.le zero_le_one) (plateau_mem_Icc _ _ q.1).2
              (plateau_mem_Icc _ _ q.1).1 (by norm_num)) (plateau_mem_Icc _ _ y).2
              (plateau_mem_Icc _ _ y).1 (by norm_num)
        _ = 1 := by norm_num
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show q.2 - 1 ≤ q.2 + 1 by linarith)
      hcont.continuousOn (show q.2 ∈ Icc _ _ from
        ⟨by linarith [abs_le.1 (hb (q.2 - 1))], by linarith [abs_le.1 (hb (q.2 + 1))]⟩)
    exact ⟨(q.1, y), Prod.ext rfl hy⟩
  have hgd : ∀ s q, Bijective (fderiv ℝ (g s) q) := fun s q => by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.2 + σ s * c * χ z.1 * β z.2) _ q :=
      hasFDerivAt_snd.add (((((hχ.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).const_mul (σ s * c))).mul
        ((hβ.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
    rw [(hasFDerivAt_fst.prodMk h1 : HasFDerivAt (g s) _ q).fderiv]
    have hbij : ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, (∀ v, L v = 0 → v = 0) → Bijective L := fun L h =>
      have hinj := (injective_iff_map_eq_zero L).2 h
      ⟨hinj, LinearMap.surjective_of_injective (f := L.toLinearMap) hinj⟩
    refine hbij _ fun v hv => ?_
    have e1 : v.1 = 0 := congrArg Prod.fst hv
    have e2 := congrArg Prod.snd hv
    simp only [ContinuousLinearMap.prod_apply, _root_.add_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      _root_.smul_apply, Function.comp_apply, smul_eq_mul, e1, Prod.snd_zero] at e2
    refine Prod.ext e1 ((mul_eq_zero.1 (?_ : (1 + σ s * c * χ q.1 * deriv β q.2) * v.2 = 0)
      ).resolve_left (hpos s q.1 q.2).ne')
    linear_combination e2
  have hCc : IsCompact C := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Φ, hΦs, hΦin, hΦid, hΦout⟩ := exists_diffeomorph_extend (I := 𝓡∂ 2)
    (J := 𝓘(ℝ, ℝ × ℝ)) B.isOpenEmbedding_toPunctured B.contMDiff_toPunctured
    B.bijective_mfderiv_toPunctured (g := g)
    (hgs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun s => ⟨hginj s, hgsurj s⟩) (fun s q => by rw [mfderiv_eq_fderiv]; exact hgd s q) hCc hgC
  have hKcl : IsClosed (B.toPunctured '' C) :=
    (hCc.image B.isOpenEmbedding_toPunctured.continuous).isClosed
  have hfix : ∀ x : S.punctured, x ∉ B.toPunctured '' C → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y :=
    fun x hx => Eventually.mono (hKcl.isOpen_compl.mem_nhds hx) fun y hy s => hΦout s y hy
  refine ⟨Φ, hΦs, hΦid 0 (funext fun q => Prod.ext rfl (by
      simp [g, σ, Real.smoothTransition.zero])), fun x hx => hfix x ?_, fun i t ht hte => ?_,
    fun e he hei i t ht hte => ?_⟩
  · rintro ⟨z, -, rfl⟩
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (B.mem_interior z) hx
  · -- at the shifted edge
    have hx : γ i t ∈ range B.toPunctured := by
      by_contra hx
      rw [hΦout 1 _ fun h => hx (image_subset_range _ _ h), ← B.range_line] at hte
      obtain ⟨z, hz⟩ := hte
      exact hx ⟨_, Subtype.ext hz⟩
    obtain ⟨z, hz⟩ := hx
    have hzB : sc i t = B.toFun z := congrArg Subtype.val hz.symm
    rw [← hz, hΦin, show ((B.toPunctured (g 1 z) : S.punctured) : S.carrier) = B.toFun (g 1 z)
      from rfl, B.mem_inner_iff] at hte
    change z.2 + σ 1 * c * χ z.1 * β z.2 = 0 at hte
    have hσ1 : σ 1 = 1 := Real.smoothTransition.one
    have hβ1 := plateau_mem_Icc (1 / 2) 1 z.2
    have hχ1 := plateau_mem_Icc N (N + 1) z.1
    have hsmall : |z.2| < 1 / 2 := by
      have : |σ 1 * c * χ z.1 * β z.2| ≤ c := by
        rw [hσ1, one_mul, abs_mul, abs_mul, abs_of_nonneg hc0.le, abs_of_nonneg hχ1.1,
          abs_of_nonneg hβ1.1]
        calc c * χ z.1 * β z.2 ≤ c * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hχ1.2 hc0.le) hβ1.2 hβ1.1 (by linarith)
          _ = c := by ring
      rw [show z.2 = -(σ 1 * c * χ z.1 * β z.2) by linarith, abs_neg]
      linarith
    have hzN : |z.1| < N := hN z ⟨abs_le.1 (by linarith), mem_iUnion.2 ⟨i, t, ht, hz.symm⟩⟩
    have htW : t ∈ W i := hrange i t ht ⟨z, hzB.symm⟩
    have hlev : f i t = -c := by
      show (B.coord (sc i t)).2 = -c
      rw [hzB, B.coord_toFun]
      rw [show χ z.1 = 1 from plateau_eq_one (by linarith) hzN.le,
        show β z.2 = 1 from plateau_eq_one (by norm_num) hsmall.le, hσ1] at hte
      linarith
    have hreg := hcreg i t ⟨htW, z, hzB.symm⟩ hlev
    have hval : ((Φ 1 (γ i t) : S.punctured) : S.carrier) = B.toFun (g 1 z) := by
      rw [← hz, hΦin]
      rfl
    have hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 (fun u => (Φ 1 (γ i u) : S.carrier)) t :=
      (((contMDiff_subtype_val.comp (Φ 1).contMDiff).contMDiffAt.comp t
        ((hs i).contMDiffAt ((hW i).mem_nhds htW)))).of_le (by simp)
    have hin : ((Φ 1 (γ i t) : S.punctured) : S.carrier) ∈ range B.toFun :=
      hval ▸ mem_range_self _
    refine (B.crossesTransversally_iff hγ hin).2 ⟨?_, ?_⟩
    · rw [hval, B.coord_toFun]
      exact hte
    · have hd : DifferentiableAt ℝ (B.coord ∘ fun u => (Φ 1 (γ i u) : S.carrier)) t :=
        ((((B.contMDiffAt_coord hin).of_le (by simp)).comp t hγ).contDiffAt).differentiableAt
          (by simp)
      have hscc : ContinuousAt (sc i) t :=
        (hscs i).continuousOn.continuousAt ((hW i).mem_nhds htW)
      have hcz : ContinuousAt (fun u => B.coord (sc i u)) t :=
        ContinuousAt.comp (g := B.coord) (B.contMDiffAt_coord ⟨z, hzB.symm⟩).continuousAt hscc
      have hcoord : B.coord (sc i t) = z := by rw [hzB, B.coord_toFun]
      have hev : (fun u => (B.coord (Φ 1 (γ i u) : S.carrier)).2) =ᶠ[𝓝 t]
          fun u => f i u + c := by
        filter_upwards [B.eventually_toFun_coord hscc ⟨z, hzB.symm⟩,
          (continuous_abs.continuousAt.comp
            (continuous_fst.continuousAt.comp hcz)).eventually_lt_const
            (show |(B.coord (sc i t)).1| < N by rwa [hcoord]),
          (continuous_abs.continuousAt.comp
            (continuous_snd.continuousAt.comp hcz)).eventually_lt_const
            (show |(B.coord (sc i t)).2| < 1 / 2 by rwa [hcoord])]
          with u hu h1 h2
        rw [show γ i u = B.toPunctured (B.coord (sc i u)) from Subtype.ext hu.symm, hΦin]
        show (B.coord (B.toFun _)).2 = _
        rw [B.coord_toFun]
        show _ + σ 1 * c * χ _ * β _ = f i u + c
        rw [show χ (B.coord (sc i u)).1 = 1 from plateau_eq_one (by linarith) (le_of_lt h1),
          show β (B.coord (sc i u)).2 = 1 from plateau_eq_one (by norm_num) (le_of_lt h2), hσ1]
        simp [f]
      have h1 : HasDerivAt (fun u => (B.coord (Φ 1 (γ i u) : S.carrier)).2)
          (deriv (B.coord ∘ fun u => (Φ 1 (γ i u) : S.carrier)) t).2 t :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      rw [← h1.deriv, hev.deriv_eq, deriv_add_const]
      exact hreg
  · -- at another edge
    have hx : γ i t ∉ B.toPunctured '' C := by
      rintro ⟨z, -, hz⟩
      rw [← hz, hΦin] at hte
      exact he (B.eq_of_mem_inner hte)
    rw [hΦout 1 _ hx] at hte
    refine ⟨hte, fun ⟨s, hs', hse, hli⟩ => ?_⟩
    refine ⟨s, hs', hse.trans (congrArg Subtype.val (hΦout 1 _ hx)).symm, ?_⟩
    have htW : t ∈ W i := hKW i t ht (hei hte)
    have hev : (fun u => (Φ 1 (γ i u) : S.carrier)) =ᶠ[𝓝 t] fun u => (γ i u : S.carrier) := by
      filter_upwards [((hs i).continuousOn.continuousAt ((hW i).mem_nhds htW)).eventually
        (hfix _ hx)] with u hu using congrArg Subtype.val (hu 1)
    have hv : (curveVelocity (𝓡∂ 2) (fun u => (Φ 1 (γ i u) : S.carrier)) t :
          EuclideanSpace ℝ (Fin 2)) =
        curveVelocity (𝓡∂ 2) (fun u => (γ i u : S.carrier)) t := by
      rw [curveVelocity, curveVelocity, hev.mfderiv_eq]
      rfl
    rw [hv]
    exact hli

variable (T)

/-- Finitely many curves in the punctured surface, smooth wherever they are in the interior, are
made transverse to every interior edge by a motion that is the identity near the boundary. -/
theorem exists_family_transverse {ι : Type*} [Finite ι] {γ : ι → ℝ → S.punctured}
    {K W : ι → Set ℝ} (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, ContinuousOn (γ i) (K i))
    (hW : ∀ i, IsOpen (W i)) (hs : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (γ i) (W i))
    (hKW : ∀ i, ∀ t ∈ K i, (γ i t : S.carrier) ∈ S.interior → t ∈ W i) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      ∀ i, ∀ t ∈ K i, ∀ e, (T.edge e).IsInterior →
        (Φ 1 (γ i t) : S.carrier) ∈ (T.edge e).inner →
        T.CrossesTransversally (fun u => (Φ 1 (γ i u) : S.carrier)) t e := by
  classical
  have key : ∀ s : Finset (Fin T.numEdges),
      ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      ∀ e ∈ s, (T.edge e).IsInterior → ∀ i, ∀ t ∈ K i,
        (Φ 1 (γ i t) : S.carrier) ∈ (T.edge e).inner →
        T.CrossesTransversally (fun u => (Φ 1 (γ i u) : S.carrier)) t e := by
    intro s
    induction s using Finset.induction with
    | empty =>
      exact ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun _ => rfl,
        fun x _ => .of_forall fun y _ => rfl, fun e he => absurd he (Finset.notMem_empty e)⟩
    | insert e s hes ih =>
      obtain ⟨Φ, hΦs, hΦ0, hΦb, hΦt⟩ := ih
      by_cases hi : (T.edge e).IsInterior
      swap
      · refine ⟨Φ, hΦs, hΦ0, hΦb, fun e' he' hi' => hΦt e' ?_ hi'⟩
        exact (Finset.mem_insert.1 he').resolve_left fun h => hi (h ▸ hi')
      obtain ⟨p, rfl⟩ := T.exists_side_eq e
      obtain ⟨B, -⟩ := T.exists_sideBand hi isOpen_univ (subset_univ _)
      have hint : ∀ i, ∀ t ∈ K i, (Φ 1 (γ i t) : S.carrier) ∈ S.interior →
          (γ i t : S.carrier) ∈ S.interior := fun i t _ h => by
        by_contra hb
        rw [MarkedSurface.interior, ← ModelWithCorners.compl_boundary, mem_compl_iff,
          not_not] at hb
        rw [(hΦb _ hb).self_of_nhds 1] at h
        exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left h hb
      obtain ⟨Ψ, hΨs, hΨ0, hΨb, hΨt, hΨk⟩ := exists_family_transverse_edge B
        (γ := fun i u => Φ 1 (γ i u)) hK (fun i => (Φ 1).continuous.comp_continuousOn (hc i)) hW
        (fun i => (Φ 1).contMDiff.comp_contMDiffOn (hs i))
        (fun i t ht h => hKW i t ht (hint i t ht h))
      refine ⟨fun s => (Φ s).trans (Ψ s), ?_, fun x => ?_, fun x hx => ?_,
        fun e' he' hi' i t ht hte => ?_⟩
      · exact hΨs.comp (contMDiff_fst.prodMk hΦs)
      · simp [hΦ0, hΨ0]
      · filter_upwards [hΦb x hx, hΨb x hx] with y h1 h2 s
        simp [h1 s, h2 s]
      · rcases eq_or_ne e' (T.side p.1 p.2) with rfl | hne
        · exact hΨt i t ht hte
        · obtain ⟨h1, h2⟩ := hΨk e' hne hi' i t ht hte
          exact h2 (hΦt e' ((Finset.mem_insert.1 he').resolve_left hne) hi' i t ht h1)
  obtain ⟨Φ, hΦs, hΦ0, hΦb, hΦt⟩ := key Finset.univ
  exact ⟨Φ, hΦs, hΦ0, hΦb, fun i t ht e hi => hΦt e (Finset.mem_univ e) hi i t ht⟩

end Canon.IdealTriangulation

end
