import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.BandPush
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Making an embedded projection transverse to the edges

Along one edge after another the band is shifted to a level at which the projection is
transverse, by Sard's theorem. So every link with embedded projection has, up to a power of
`-A³`, the class of one transverse to all edges.

## Main results

* `Canon.IdealTriangulation.exists_isTransverseToEdges`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

/-- Some small level is critical for no member of a finite family of functions on open sets of
the line. -/
lemma exists_level_forall_deriv_ne_zero {ι : Type*} [Finite ι] {U : ι → Set ℝ}
    (hU : ∀ i, IsOpen (U i)) {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiffOn ℝ 1 (f i) (U i)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ c, 0 < c ∧ c < δ ∧ ∀ i, ∀ t ∈ U i, f i t = -c → deriv (f i) t ≠ 0 := by
  classical
  have hz : ∀ i, MeasureTheory.volume (f i '' {t ∈ U i | deriv (f i) t = 0}) = 0 := fun i => by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun t ht => ?_) fun t _ => by simp
    have h1 := ((hf i).differentiableOn (by simp)).differentiableAt ((hU i).mem_nhds ht.1)
    have h2 := h1.hasDerivAt.hasFDerivAt
    rw [ht.2] at h2
    simpa using h2.hasFDerivWithinAt
  have h0 : MeasureTheory.volume (⋃ i, f i '' {t ∈ U i | deriv (f i) t = 0}) = 0 :=
    MeasureTheory.measure_iUnion_null hz
  obtain ⟨x, hx, hxn⟩ : ∃ x ∈ Ioo (-δ) 0, x ∉ ⋃ i, f i '' {t ∈ U i | deriv (f i) t = 0} := by
    by_contra! hsub
    have := MeasureTheory.measure_mono_null (μ := MeasureTheory.volume)
      (fun x hx => hsub x hx : Ioo (-δ) 0 ⊆ _) h0
    rw [Real.volume_Ioo] at this
    simp at this
    linarith
  refine ⟨-x, by linarith [hx.2], by linarith [hx.1], fun i t ht he hd => hxn ?_⟩
  exact mem_iUnion.2 ⟨i, t, ⟨ht, hd⟩, by simpa using he⟩

/-- A smooth plateau: one on `|x| ≤ a`, zero from `|x| = b` on. -/
def plateau (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((b - x) / (b - a)) * Real.smoothTransition ((b + x) / (b - a))

/-- The plateau is smooth. -/
lemma contDiff_plateau (a b : ℝ) : ContDiff ℝ ∞ (plateau a b) :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))

/-- The plateau is one on its top. -/
lemma plateau_eq_one {a b x : ℝ} (hab : a < b) (hx : |x| ≤ a) : plateau a b x = 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  rw [plateau, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  all_goals rw [le_div_iff₀ (sub_pos.2 hab)]; linarith

/-- The plateau vanishes outside. -/
lemma plateau_eq_zero {a b x : ℝ} (hab : a < b) (hx : b ≤ |x|) : plateau a b x = 0 := by
  rcases le_abs.1 hx with h | h
  · rw [plateau, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [plateau, mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The plateau lies between zero and one. -/
lemma plateau_mem_Icc (a b x : ℝ) : plateau a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

variable {S : MarkedSurface} {T : IdealTriangulation S}
  (R : Type*) [CommRing R] (A : Rˣ)

/-- One more edge may be made transverse. -/
lemma exists_transverse_insert {p : Fin T.numFaces × Fin 3} (B : T.SideBand p)
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}
    (hL : HasEmbeddedProjection L) :
    ∃ L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval),
      IsFramingMultiple (thickeningOrientation S.puncturedOrientation) R A
        (SkeinAlgebra.mk S.puncturedOrientation R A L)
        (SkeinAlgebra.mk S.puncturedOrientation R A L') ∧
      HasEmbeddedProjection L' ∧
      (∀ i t, surfaceCurve L' i t ∈ (T.edge (T.side p.1 p.2)).inner →
        T.CrossesTransversally (surfaceCurve L' i) t (T.side p.1 p.2)) ∧
      ∀ e ≠ T.side p.1 p.2,
        (∀ i t, surfaceCurve L i t ∈ (T.edge e).inner →
          T.CrossesTransversally (surfaceCurve L i) t e) →
        ∀ i t, surfaceCurve L' i t ∈ (T.edge e).inner →
          T.CrossesTransversally (surfaceCurve L' i) t e := by
  classical
  have hmf : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun u => (L.curve i u).1 := fun i =>
    contMDiff_fst.comp (FramedLink.contMDiff_curve L i)
  have hsc : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ (surfaceCurve L i) := fun i =>
    contMDiff_surfaceCurve i
  -- the places of the link in the closed strip
  set P : Set (ℝ × ℝ) :=
    {z | z.2 ∈ Icc (-1 : ℝ) 1 ∧ B.toFun z ∈ ⋃ i, range (surfaceCurve L i)}
  obtain ⟨N, hN⟩ : ∃ N, ∀ z ∈ P, |z.1| < N := by
    have hK : IsCompact (⋃ i, range fun u => (L.curve i u).1) := isCompact_iUnion fun i => by
      have hp : Periodic (fun u => (L.curve i u).1) 1 := fun u =>
        congrArg Prod.fst (FramedLink.periodic_curve L i u)
      exact hp.compact_of_continuous one_ne_zero (hmf i).continuous
    have hS : IsClosed (Subtype.val ⁻¹' (B.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1)) : Set S.punctured) :=
      B.isClosed_image (isClosed_univ.prod isClosed_Icc) (fun z hz => hz.2)
    have hcoord : ContinuousOn B.coord (range B.toFun) := fun x hx =>
      (B.contMDiffAt_coord hx).continuousAt.continuousWithinAt
    have hc2 : IsCompact (B.coord '' (Subtype.val '' ((⋃ i, range fun u => (L.curve i u).1) ∩
        Subtype.val ⁻¹' (B.toFun '' (univ ×ˢ Icc (-1 : ℝ) 1))))) :=
      ((hK.inter_right hS).image continuous_subtype_val).image_of_continuousOn
        (hcoord.mono fun x ⟨y, hy, hyx⟩ => by
          obtain ⟨z, -, hz⟩ := hy.2
          exact hyx ▸ ⟨z, hz⟩)
    obtain ⟨N, hN⟩ := (hc2.image (continuous_abs.comp continuous_fst)).bddAbove
    refine ⟨N + 1, fun z ⟨hz, hzL⟩ => ?_⟩
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hzL
    refine lt_of_le_of_lt (hN ⟨z, ⟨B.toFun z, ⟨(L.curve i u).1, ⟨mem_iUnion.2 ⟨i, u, rfl⟩,
      z, ⟨mem_univ _, hz⟩, hu.symm⟩, hu⟩, B.coord_toFun z⟩, rfl⟩) (lt_add_one N)
  set χ := plateau N (N + 1)
  set β := plateau (1 / 2) 1
  have hχ : ContDiff ℝ ∞ χ := contDiff_plateau _ _
  have hβ : ContDiff ℝ ∞ β := contDiff_plateau _ _
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, |deriv β x| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (hβ.continuous_deriv (by simp)).continuousOn
    refine ⟨max M 0, fun x => ?_⟩
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · exact ((Real.norm_eq_abs _).symm.trans_le (hM x hx)).trans (le_max_left _ _)
    · have h2 : (1 : ℝ) < |x| := by
        rw [lt_abs]
        simp only [mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · exact .inr (by linarith)
        · exact .inl (by linarith)
      have : β =ᶠ[𝓝 x] fun _ => 0 :=
        (continuous_abs.continuousAt.eventually_const_lt h2).mono fun y hy =>
          plateau_eq_zero (by norm_num) hy.le
      simp [this.deriv_eq]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- the level
  set U : Fin L.numComponents → Set ℝ := fun i => surfaceCurve L i ⁻¹' range B.toFun
  set f : Fin L.numComponents → ℝ → ℝ := fun i u => (B.coord (surfaceCurve L i u)).2
  obtain ⟨c, hc0, hc1, hcreg⟩ := exists_level_forall_deriv_ne_zero
    (U := U) (fun i => B.isOpenEmbedding.isOpen_range.preimage (hsc i).continuous)
    (f := f)
    (fun i u hu => (contDiff_snd.contDiffAt.comp u
      (((B.contMDiffAt_coord hu).of_le (by simp)).comp u
        ((hsc i u).of_le (by simp))).contDiffAt).contDiffWithinAt)
    (δ := min (1 / 4) (1 / (M + 1))) (lt_min (by norm_num) (by positivity))
  have hcM : c * M < 1 := by
    have := hc1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith
  set σ : ℝ → ℝ := Real.smoothTransition
  set g : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => (q.1, q.2 + σ s * c * χ q.1 * β q.2)
  have hderiv : ∀ s x y, HasDerivAt (fun y => y + σ s * c * χ x * β y)
      (1 + σ s * c * χ x * deriv β y) y := fun s x y =>
    (hasDerivAt_id y).add ((hβ.differentiable (by simp) y).hasDerivAt.const_mul _)
  have hpos : ∀ s x y, 0 < 1 + σ s * c * χ x * deriv β y := fun s x y => by
    have h1 : |σ s * c * χ x * deriv β y| ≤ c * M := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s),
        abs_of_nonneg hc0.le, abs_of_nonneg (plateau_mem_Icc _ _ x).1]
      calc σ s * c * χ x * |deriv β y| ≤ 1 * c * 1 * M := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
              (Real.smoothTransition.le_one s) hc0.le) (plateau_mem_Icc _ _ x).2
              (plateau_mem_Icc _ _ x).1 (by linarith)) (hM y) (abs_nonneg _) (by linarith)
        _ = c * M := by ring
    linarith [neg_abs_le (σ s * c * χ x * deriv β y)]
  have hg : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => g q.1 q.2 := by
    refine (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add ?_)
    exact (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
      (hχ.comp (contDiff_fst.comp contDiff_snd))).mul (hβ.comp (contDiff_snd.comp contDiff_snd))
  have hgC : ∀ s q, q ∉ Icc (-(N + 1)) (N + 1) ×ˢ Icc (-1 : ℝ) 1 → g s q = q := by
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
  obtain ⟨L', e, hmul, hemb, hcur⟩ := B.exists_pushed hL hg (isCompact_Icc.prod isCompact_Icc) hgC
    (fun q => Prod.ext rfl (by simp [g, σ, Real.smoothTransition.zero]))
    (fun s q q' h => by
      have h1 : q.1 = q'.1 := (congrArg Prod.fst h :)
      have h2 := congrArg Prod.snd h
      simp only [g, h1] at h2
      refine Prod.ext h1 
        ((strictMono_of_hasDerivAt_pos (hderiv s q'.1) (hpos s q'.1)).injective h2))
    (fun s q v w h => by
      have hd : ∀ v : ℝ × ℝ, (fderiv ℝ (g s) q v).1 = v.1 ∧
          ∃ a, (fderiv ℝ (g s) q v).2 = v.1 * a + v.2 * (1 + σ s * c * χ q.1 * deriv β q.2) := by
        intro v
        have hdiff : DifferentiableAt ℝ (g s) q :=
          ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) q
        have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.2 + σ s * c * χ z.1 * β z.2) _ q :=
          hasFDerivAt_snd.add (((((hχ.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
            (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).const_mul (σ s * c))).mul
            ((hβ.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q
              (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
        rw [(hasFDerivAt_fst.prodMk h1 : HasFDerivAt (g s) _ q).fderiv]
        refine ⟨rfl, σ s * c * deriv χ q.1 * β q.2, ?_⟩
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.smul_apply, Function.comp_apply, smul_eq_mul]
        ring
      obtain ⟨hv1, a, hv2⟩ := hd v
      obtain ⟨hw1, a', hw2⟩ := hd w
      have e1 : v.1 = w.1 := by rw [← hv1, ← hw1, h]
      have e2 : fderiv ℝ (g s) q (v - w) = 0 := by rw [map_sub, h, sub_self]
      obtain ⟨-, a'', h3⟩ := hd (v - w)
      rw [e2] at h3
      simp only [Prod.snd_zero, Prod.fst_sub, e1, sub_self, zero_mul, zero_add, Prod.snd_sub] at h3
      refine Prod.ext e1 (sub_eq_zero.1 ?_)
      exact (mul_eq_zero.1 h3.symm).resolve_right (hpos s q.1 q.2).ne') R A
  refine ⟨L', hmul, hemb, fun i t ht => ?_, fun e' he' htr i t ht => ?_⟩
  · -- at the shifted edge
    rw [hcur] at ht
    by_cases hx : surfaceCurve L (e i) t ∈ range B.toFun
    swap
    · rw [extendById, extend_apply' _ _ _ hx] at ht
      rw [← B.range_line] at ht
      obtain ⟨z, hz⟩ := ht
      exact absurd ⟨_, hz⟩ hx
    obtain ⟨z, hz⟩ := hx
    rw [← hz, extendById_apply B.isOpenEmbedding.injective, B.mem_inner_iff] at ht
    change z.2 + σ 1 * c * χ z.1 * β z.2 = 0 at ht
    have hσ1 : σ 1 = 1 := Real.smoothTransition.one
    have hβ1 := plateau_mem_Icc (1 / 2) 1 z.2
    have hχ1 := plateau_mem_Icc N (N + 1) z.1
    have hc4 : c < 1 / 4 := hc1.trans_le (min_le_left _ _)
    have hsmall : |z.2| < 1 / 2 := by
      have : |σ 1 * c * χ z.1 * β z.2| ≤ c := by
        rw [hσ1, one_mul, abs_mul, abs_mul, abs_of_nonneg hc0.le, abs_of_nonneg hχ1.1,
          abs_of_nonneg hβ1.1]
        calc c * χ z.1 * β z.2 ≤ c * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hχ1.2 hc0.le) hβ1.2 hβ1.1 (by linarith)
          _ = c := by ring
      rw [show z.2 = -(σ 1 * c * χ z.1 * β z.2) by linarith, abs_neg]
      linarith
    have hzN : |z.1| < N := hN z ⟨abs_le.1 (by linarith), mem_iUnion.2 ⟨e i, t, hz.symm⟩⟩
    have hlev : f (e i) t = -c := by
      show (B.coord (surfaceCurve L (e i) t)).2 = -c
      rw [← hz, B.coord_toFun]
      rw [show χ z.1 = 1 from plateau_eq_one (by linarith) hzN.le,
        show β z.2 = 1 from plateau_eq_one (by norm_num) hsmall.le, hσ1] at ht
      linarith
    have hreg := hcreg (e i) t ⟨z, hz⟩ hlev
    have hin : surfaceCurve L' i t ∈ range B.toFun := by
      rw [hcur, ← hz, extendById_apply B.isOpenEmbedding.injective]
      exact mem_range_self _
    have hγ : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) 1 (surfaceCurve L' i) t :=
      ((contMDiff_surfaceCurve i) t).of_le (by simp)
    refine (B.crossesTransversally_iff hγ hin).2 ⟨?_, ?_⟩
    · rw [hcur, ← hz, extendById_apply B.isOpenEmbedding.injective, B.coord_toFun]
      exact ht
    · have hd : DifferentiableAt ℝ (B.coord ∘ surfaceCurve L' i) t :=
        ((((B.contMDiffAt_coord hin).of_le (by simp)).comp t hγ).contDiffAt).differentiableAt
          (by simp)
      have hev : (fun u => (B.coord (surfaceCurve L' i u)).2) =ᶠ[𝓝 t] fun u => f (e i) u + c := by
        have hcz : ContinuousAt (fun u => B.coord (surfaceCurve L (e i) u)) t :=
          ContinuousAt.comp (g := B.coord)
            (B.contMDiffAt_coord ⟨z, hz⟩).continuousAt (hsc (e i)).continuous.continuousAt
        have hval : B.coord (surfaceCurve L (e i) t) = z := by rw [← hz, B.coord_toFun]
        filter_upwards [B.eventually_toFun_coord (hsc (e i)).continuous.continuousAt ⟨z, hz⟩,
          (continuous_abs.continuousAt.comp
            (continuous_fst.continuousAt.comp hcz)).eventually_lt_const
            (show |(B.coord (surfaceCurve L (e i) t)).1| < N by rwa [hval]),
          (continuous_abs.continuousAt.comp
            (continuous_snd.continuousAt.comp hcz)).eventually_lt_const
            (show |(B.coord (surfaceCurve L (e i) t)).2| < 1 / 2 by rwa [hval])]
          with u hu h1 h2
        show (B.coord (surfaceCurve L' i u)).2 = _
        rw [hcur, ← hu, extendById_apply B.isOpenEmbedding.injective, B.coord_toFun]
        show _ + σ 1 * c * χ _ * β _ = f (e i) u + c
        rw [show χ (B.coord (surfaceCurve L (e i) u)).1 = 1 from
            plateau_eq_one (by linarith) (le_of_lt h1),
          show β (B.coord (surfaceCurve L (e i) u)).2 = 1 from
            plateau_eq_one (by norm_num) (le_of_lt h2), hσ1]
        simp [f]
      have h1 : HasDerivAt (fun u => (B.coord (surfaceCurve L' i u)).2)
          (deriv (B.coord ∘ surfaceCurve L' i) t).2 t :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      rw [← h1.deriv, hev.deriv_eq, deriv_add_const]
      exact hreg
  · -- at another edge
    rw [hcur] at ht
    have hx : surfaceCurve L (e i) t ∉ range B.toFun := by
      rintro ⟨z, hz⟩
      rw [← hz, extendById_apply B.isOpenEmbedding.injective] at ht
      exact he' (B.eq_of_mem_inner ht)
    rw [extendById, extend_apply' _ _ _ hx] at ht
    obtain ⟨s, hs, hse, hli⟩ := htr (e i) t ht
    have hev : surfaceCurve L' i =ᶠ[𝓝 t] surfaceCurve L (e i) := by
      have hcl : IsClosed (Subtype.val ⁻¹'
          (B.toFun '' (Icc (-(N + 1)) (N + 1) ×ˢ Icc (-1 : ℝ) 1)) : Set S.punctured) :=
        B.isClosed_image (isClosed_Icc.prod isClosed_Icc) fun z hz => hz.2
      filter_upwards [(hmf (e i)).continuous.continuousAt.eventually_mem
        (hcl.isOpen_compl.mem_nhds fun ⟨z, _, hz⟩ => hx ⟨z, hz⟩)] with u hu
      rw [hcur]
      exact extendById_of_notMem (g := g) B.isOpenEmbedding hgC fun ⟨z, hz, hzu⟩ => hu ⟨z, hz, hzu⟩
    refine ⟨s, hs, hse.trans hev.self_of_nhds.symm, ?_⟩
    have hv : (curveVelocity (𝓡∂ 2) (surfaceCurve L' i) t : EuclideanSpace ℝ (Fin 2)) =
        curveVelocity (𝓡∂ 2) (surfaceCurve L (e i)) t := by
      rw [curveVelocity, curveVelocity, hev.mfderiv_eq]
      rfl
    rw [hv]
    exact hli

variable (T)

/-- Every link with embedded projection has, up to a power of `-A³`, the class of one transverse
to the edges. -/
theorem exists_isTransverseToEdges
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}
    (hL : HasEmbeddedProjection L) :
    ∃ L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval),
      T.IsTransverseToEdges L' ∧
      IsFramingMultiple (thickeningOrientation S.puncturedOrientation) R A
        (SkeinAlgebra.mk S.puncturedOrientation R A L)
        (SkeinAlgebra.mk S.puncturedOrientation R A L') := by
  classical
  have key : ∀ s : Finset (Fin T.numEdges),
      ∃ L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval),
        IsFramingMultiple (thickeningOrientation S.puncturedOrientation) R A
          (SkeinAlgebra.mk S.puncturedOrientation R A L)
          (SkeinAlgebra.mk S.puncturedOrientation R A L') ∧ HasEmbeddedProjection L' ∧
        ∀ e ∈ s, ∀ i t, surfaceCurve L' i t ∈ (T.edge e).inner →
          T.CrossesTransversally (surfaceCurve L' i) t e := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨L, .of_eq rfl, hL, fun e he => absurd he (Finset.notMem_empty e)⟩
    | insert e s hes ih =>
      obtain ⟨L₁, hm, h1, h2⟩ := ih
      rcases (T.edge e).isInterior_or_isBoundary with hi | hb
      swap
      · refine ⟨L₁, hm, h1, fun e' he' i t ht => ?_⟩
        rcases Finset.mem_insert.1 he' with rfl | he'
        · exact absurd (hb ht) fun hbd =>
            (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (h1.mem_interior i t) hbd
        · exact h2 e' he' i t ht
      obtain ⟨p, rfl⟩ := T.exists_side_eq e
      obtain ⟨B, -⟩ := T.exists_sideBand hi isOpen_univ (subset_univ _)
      obtain ⟨L₂, hm', h1', h3, h4⟩ := exists_transverse_insert R A B h1
      refine ⟨L₂, hm.trans hm', h1', fun e' he' => ?_⟩
      rcases eq_or_ne e' (T.side p.1 p.2) with rfl | hne
      · exact h3
      · exact h4 e' hne (h2 e' ((Finset.mem_insert.1 he').resolve_left hne))
  obtain ⟨L', hm, h1, h2⟩ := key Finset.univ
  exact ⟨L', ⟨h1, fun i t e => h2 e (Finset.mem_univ e) i t⟩, hm⟩

end Canon.IdealTriangulation

end
