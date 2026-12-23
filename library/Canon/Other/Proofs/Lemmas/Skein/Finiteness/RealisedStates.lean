import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PieceVariation
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The variation along the standard links of chord diagrams

The links of the standard layouts of chord diagrams in a band graph lie in one compact set, and
along them each smooth function varies by at most a multiple of the number of chords: on their
pieces the curves in the charts have a bounded speed, however short the turns are.
-/

noncomputable section

open Set Real Filter Canon.ChordCalculus
open scoped ContDiff Manifold Topology
open Function (comp_apply)

namespace Canon.Skein.BandModel

/-- The rounded chords run at a bounded speed over times reaching at most twice the turns beyond
the segment. -/
lemma exists_bound_deriv_chordPath : ∃ C, 0 ≤ C ∧ ∀ (a b n m : Plane) (δ ε s : ℝ),
    IsChordData a b n m → 0 < δ → 0 < ε → -(2 * δ) ≤ s → s ≤ 1 + 2 * ε →
      ‖deriv (chordPath a b n m δ ε) s‖ ≤ C := by
  set φ : ℝ → ℝ := fun u => u * (1 - turnCutoff u)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_id.mul (contDiff_const.sub (smoothTransition.contDiff.comp (by fun_prop)))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (hφ.continuous_deriv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (right_mem_Icc.2 (by norm_num)))
  have hbd : ∀ u, -2 ≤ u → |deriv φ u| ≤ C := by
    intro u hu
    rcases le_or_gt u 0 with h | h
    · exact hC u ⟨hu, h⟩
    · have e : φ =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [lt_mem_nhds h] with v hv
        simp [φ, turnCutoff_of_ge (show -(1 / 3) ≤ v by linarith)]
      rw [e.deriv_eq, deriv_const, abs_zero]
      exact hC0
  refine ⟨3 / 2 + 6 * C, by positivity, fun a b n m δ ε s h hδ hε h₁ h₂ => ?_⟩
  set V₁ := -(‖b - a‖ • n) - (b - a)
  set V₂ := ‖b - a‖ • m - (b - a)
  have e : chordPath a b n m δ ε = fun u => a + u • (b - a) + (δ * φ (u / δ)) • V₁ +
      (-ε * φ ((1 - u) / ε)) • V₂ := by
    funext u
    have e₁ : δ * φ (u / δ) = u * (1 - turnCutoff (u / δ)) := by simp only [φ]; field_simp
    have e₂ : -ε * φ ((1 - u) / ε) = (u - 1) * (1 - turnCutoff ((1 - u) / ε)) := by
      simp only [φ]; field_simp; ring
    rw [e₁, e₂]
    rfl
  have hd₁ : HasDerivAt (fun u => δ * φ (u / δ)) (deriv φ (s / δ)) s := by
    refine (((hφ.differentiable (by simp) _).hasDerivAt.comp s
      ((hasDerivAt_id' s).div_const δ)).const_mul δ).congr_deriv ?_
    field_simp
  have hd₂ : HasDerivAt (fun u => -ε * φ ((1 - u) / ε)) (deriv φ ((1 - s) / ε)) s := by
    refine (((hφ.differentiable (by simp) _).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_sub 1).div_const ε)).const_mul (-ε)).congr_deriv ?_
    field_simp
  have hd : HasDerivAt (fun u => a + u • (b - a) + (δ * φ (u / δ)) • V₁ +
      (-ε * φ ((1 - u) / ε)) • V₂)
      ((1 : ℝ) • (b - a) + deriv φ (s / δ) • V₁ + deriv φ ((1 - s) / ε) • V₂) s :=
    ((((hasDerivAt_id' s).smul_const (b - a)).const_add a).add (hd₁.smul_const V₁)).add
      (hd₂.smul_const V₂)
  rw [e, hd.deriv, one_smul]
  have hD : ‖b - a‖ ≤ 3 / 2 := by
    have := norm_sub_le b a
    rw [h.norm_finish, h.norm_start] at this
    linarith
  have hV₁ : ‖V₁‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [h.norm_turn]
    linarith
  have hV₂ : ‖V₂‖ ≤ 3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, h.norm_dir_finish, norm_norm, mul_one]
    linarith
  have k₁ : |deriv φ (s / δ)| ≤ C := hbd _ (by rw [le_div_iff₀ hδ]; linarith)
  have k₂ : |deriv φ ((1 - s) / ε)| ≤ C := hbd _ (by rw [le_div_iff₀ hε]; linarith)
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs]
  have := mul_le_mul k₁ hV₁ (norm_nonneg _) hC0
  have := mul_le_mul k₂ hV₂ (norm_nonneg _) hC0
  linarith

/-- The changes of time with bounded ends and speeds have bounded rates on the unit interval. -/
lemma exists_bound_deriv_pieceTime (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ A B σ ρ τ : ℝ,
    |A| ≤ R → |B| ≤ R → |σ| ≤ R → |ρ| ≤ R → τ ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ (pieceTime A B σ ρ) τ ∧ |deriv (pieceTime A B σ ρ) τ| ≤ C := by
  set f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p => pieceTime p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  set d : ℝ × ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 0, 1)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))).exists_bound_of_continuousOn
    (s := Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (0 : ℝ) 1)
    ((contDiff_pieceTime.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := d))).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun A B σ ρ τ hA hB hσ hρ hτ => ?_⟩
  have hd : HasDerivAt (fun t => ((A, B, σ, ρ, t) : ℝ × ℝ × ℝ × ℝ × ℝ)) d τ :=
    (hasDerivAt_const τ A).prodMk ((hasDerivAt_const τ B).prodMk
      ((hasDerivAt_const τ σ).prodMk ((hasDerivAt_const τ ρ).prodMk (hasDerivAt_id τ))))
  have h : HasDerivAt (pieceTime A B σ ρ) (fderiv ℝ f (A, B, σ, ρ, τ) d) τ :=
    ((contDiff_pieceTime.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt τ hd
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.deriv]
  exact (hC (A, B, σ, ρ, τ)
    ⟨abs_le.1 hA, abs_le.1 hB, abs_le.1 hσ, abs_le.1 hρ, hτ⟩).trans (le_max_left _ _)

/-- Along curves in a compact part of the domain of a smooth function, its rate is bounded by a
multiple of their speed. -/
lemma exists_bound_deriv_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U K : Set P}
    {h : P → ℝ} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ (γ : ℝ → P) (t : ℝ), DifferentiableAt ℝ γ t → γ t ∈ K →
      |deriv (fun u => h (γ u)) t| ≤ C * ‖deriv γ t‖ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hh.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  refine ⟨max C 0, le_max_right _ _, fun γ t hγ ht => ?_⟩
  have hd : DifferentiableAt ℝ h (γ t) :=
    (hh.contDiffAt (hU.mem_nhds (hKU ht))).differentiableAt (by simp)
  rw [show (fun u => h (γ u)) = h ∘ γ from rfl,
    (hd.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv]
  exact ((fderiv ℝ h (γ t)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC _ ht).trans (le_max_left _ _)) (norm_nonneg _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A smooth function read in a chart of the surface, at a smooth height in the thickening, is
smooth. -/
lemma contDiffOn_chart_height {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}
    {g : F × openUnitInterval → ℝ} (hg : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g)
    {c : P → F} (hc : ContMDiffOn 𝓘(ℝ, P) I ∞ c U) {z : P → ℝ} (hz : ContDiff ℝ ∞ z)
    (hz' : ∀ a ∈ U, z a ∈ Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun a => g (verticalPoint I (c a) (z a) 0).proj) U := by
  refine contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn
    (f := fun a => (verticalPoint I (c a) (z a) 0).proj)
    (hc.prodMk fun a ha => (ContMDiffWithinAt.subtypeVal_comp_iff openUnitInterval
      (fun a => (verticalPoint I (c a) (z a) 0).proj.2) U a).1 ?_))
  exact (hz.contMDiff.contMDiffOn a ha).congr (fun b hb => verticalPoint_snd _ (hz' b hb) _)
    (verticalPoint_snd _ (hz' a ha) _)

namespace IsBandGraph

variable (hG : IsBandGraph o G)
include hG

open BandData

/-- Through the standard layout of a diagram runs a link whose variation is at most four times the
number of chords times a bound on the rate along the chords and the strands. -/
lemma exists_link_variation_le {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    (hl : IsState G.sideDisc l) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.support = G.supportSet I (G.rankLayout l) l ∧
      ∀ (g : F × openUnitInterval → ℝ) (B : ℝ), 0 ≤ B →
        (∀ p ∈ ends l, ∀ τ ∈ Icc (0 : ℝ) 1,
          |deriv (fun u => g (G.chordPoint I (G.rankLayout l) l p u).proj) τ| ≤ B ∧
          |deriv (fun u => g (G.strandPoint I (G.rankLayout l) l p.1 u).proj) τ| ≤ B) →
        L.variation g ≤ 4 * l.length * B := by
  have hΛ := hG.isAdmissible_rankLayout hl
  obtain ⟨A, hA, hAm, hAp⟩ := IsState.exists_starts hl
  have hAfin : Finite A := ((List.finite_toSet (ends l)).subset hA).to_subtype
  obtain ⟨L, hL, hLv⟩ := (isPieceFamily (Λs := fun _ => G.rankLayout l)
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const,
      fun _ => contDiff_const, contDiff_const⟩ (fun _ => hΛ) hl hG hA hAm hAp
    (Equiv.ofBijective _ (bijective_pieceSucc hl hA hAp))
    fun _ => rfl).exists_framedLink_variation_le 0
  refine ⟨L, hL.trans (hΛ.iUnion_piece hl hA hAm hAp), fun g B hB0 hB =>
    (hLv g B ?_ hB0).trans (mul_le_mul_of_nonneg_right ?_ hB0)⟩
  · rintro ⟨⟨p, hp⟩, b⟩ τ hτ
    have hpe := hA p hp
    obtain ⟨hqe, -⟩ := hl.mate_spec hpe
    cases b
    · simpa [piece] using (hB p hpe τ (Ico_subset_Icc_self hτ)).1
    · simp only [piece, if_true]
      cases (mate l p).2
      · simpa using (hB _ hqe τ (Ico_subset_Icc_self hτ)).2
      · simp only [if_true]
        rw [deriv_comp_const_sub
          (f := fun u => g (G.strandPoint I (G.rankLayout l) l (mate l p).1 u).proj) 1, abs_neg]
        exact (hB _ hqe _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).2
  · have hlen : ∀ m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)),
        (ends m).length = 2 * m.length := fun m => by
      induction m with
      | nil => rfl
      | cons c m ih => simp [ends_cons, ih]; omega
    have hcard : Nat.card A ≤ 2 * l.length := by
      rw [Nat.card_coe_set_eq, ← hlen]
      exact (Set.ncard_le_ncard (t := ((ends l).toFinset : Set _))
        (fun p hp => by simpa using hA p hp) (Finset.finite_toSet _)).trans
        (by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le _)
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    exact_mod_cast (by omega : Nat.card A * 2 ≤ 4 * l.length)

omit hG [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] in
/-- The chord of a standard layout has a level of at most one quarter. -/
lemma level_rankLayout_mem (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)))
    (p : Port (Fin G.numEdges)) : (G.rankLayout l).level p ∈ Icc (0 : ℝ) (1 / 4) :=
  ⟨by simp only [rankLayout]; positivity, one_div_le_one_div_of_le (by norm_num)
    (by linarith [(Nat.cast_nonneg (G.chordIndex l p) : (0 : ℝ) ≤ _)])⟩

/-- The charts hold compact sets in which all standard chords and strands run. -/
lemma exists_compact_standard : ∃ (J : Fin G.numEdges → Set Plane),
    (∀ e, IsCompact (J e) ∧ J e ⊆ bandBox (G.length e)) ∧
    ∀ l, IsState G.sideDisc l → ∀ p ∈ ends l, ∀ τ ∈ Icc (0 : ℝ) 1,
      G.strandCurve (G.rankLayout l) l p.1 τ ∈ J p.1.1 := by
  refine ⟨fun e => (fun a : ℝ × ℝ => (!₂[a.1, a.2] : Plane)) ''
      (Icc (-(3 / 10)) (G.length e + 3 / 10) ×ˢ Icc (-(1 / 2)) (1 / 2)),
    fun e => ⟨(isCompact_Icc.prod isCompact_Icc).image (by fun_prop), ?_⟩, ?_⟩
  · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine ⟨?_, ?_, abs_lt.2 ⟨?_, ?_⟩⟩ <;> simp <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · intro l hl p hp τ hτ
    have hΛ := hG.isAdmissible_rankLayout hl
    obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hp
    have := hG.one_le_length p.1.1
    obtain ⟨t₁, t₂⟩ := pieceTime_mem
      (A := circleWidth (G.width * (G.rankLayout l).pos p.1) - 1 +
        G.speed (G.rankLayout l) l (p.1, false))
      (B := G.length p.1.1 + 1 - circleWidth (G.width * (G.rankLayout l).pos p.1) -
        G.speed (G.rankLayout l) l (p.1, true)) a₁ b₁ (by linarith)
      (τ := τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact ⟨(pieceTime _ _ _ _ τ, (G.rankLayout l).pos p.1),
      ⟨⟨le_trans (by linarith) t₁.le, t₂.le.trans (by linarith)⟩,
        abs_le.1 (hΛ.pos_le p hp)⟩, rfl⟩

/-- A smooth function has bounded rates along all standard chords. -/
lemma exists_bound_deriv_chordPoint {g : F × openUnitInterval → ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g) : ∃ C, 0 ≤ C ∧
    ∀ l, IsState G.sideDisc l → ∀ p ∈ ends l, ∀ τ ∈ Icc (0 : ℝ) 1,
      |deriv (fun u => g (G.chordPoint I (G.rankLayout l) l p u).proj) τ| ≤ C := by
  obtain ⟨C₁, hC₁, hchord⟩ := exists_bound_deriv_chordPath
  obtain ⟨C₂, hC₂, htime⟩ := exists_bound_deriv_pieceTime 2
  have hball : Metric.closedBall (0 : Plane) 1 ⊆ vertexBox := fun x hx i =>
    ((PiLp.norm_apply_le (p := 2) x i).trans (mem_closedBall_zero_iff.1 hx)).trans_lt (by norm_num)
  have hv : ∀ v, ∃ C, 0 ≤ C ∧ ∀ (γ : ℝ → Plane × ℝ) (t : ℝ), DifferentiableAt ℝ γ t →
      γ t ∈ Metric.closedBall (0 : Plane) 1 ×ˢ Icc (0 : ℝ) (1 / 4) →
      |deriv (fun u => g (verticalPoint I (G.disc v (γ u).1)
        (1 / 2 + levelShare (γ u).1 * (γ u).2) 0).proj) t| ≤ C * ‖deriv γ t‖ := by
    intro v
    refine exists_bound_deriv_comp (U := vertexBox ×ˢ Ioo (-(1 / 2)) (1 / 2))
      (BandModel.isOpen_vertexBox.prod isOpen_Ioo) (contDiffOn_chart_height
        hg
        ((hG.disc_patch v).smooth.comp contDiff_fst.contMDiff.contMDiffOn fun a ha => ha.1)
        (contDiff_const.add ((smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_fst.norm_sq ℝ))).mul contDiff_snd))
        fun a ha => ?_) ((isCompact_closedBall _ _).prod isCompact_Icc)
      (prod_mono hball fun x hx => ?_)
    · have h₁ := smoothTransition.nonneg (9 / 16 - ‖a.1‖ ^ 2)
      have h₂ := smoothTransition.le_one (9 / 16 - ‖a.1‖ ^ 2)
      obtain ⟨h₃, h₄⟩ := ha.2
      simp only [comp_apply, mem_Ioo]
      constructor <;> nlinarith
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  choose Cv hCv hCv' using hv
  refine ⟨(∑ v, Cv v) * (C₁ * C₂), mul_nonneg (Finset.sum_nonneg fun v _ => hCv v)
    (mul_nonneg hC₁ hC₂), fun l hl p hp τ hτ => ?_⟩
  have hΛ := hG.isAdmissible_rankLayout hl
  obtain ⟨hqe, -⟩ := hl.mate_spec hp
  set Λ := G.rankLayout l with hΛdef
  have hδ := hΛ.radius_pos p hp
  have hε := hΛ.radius_pos _ hqe
  have hr := hΛ.radius_le p hp
  have hr' := hΛ.radius_le _ hqe
  have hd := hΛ.chordData hl hG hp
  obtain ⟨hdt, hbt⟩ := htime (-Λ.radius p) (1 + Λ.radius (mate l p)) (Λ.radius p)
    (Λ.radius (mate l p)) τ (by rw [abs_neg, abs_of_pos hδ]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith) (by rw [abs_of_pos hδ]; linarith)
    (by rw [abs_of_pos hε]; linarith) hτ
  have hτ' : τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨t₁, t₂⟩ := pieceTime_mem (A := -Λ.radius p) (B := 1 + Λ.radius (mate l p)) hδ hε
    (by linarith) hτ'
  set s := pieceTime (-Λ.radius p) (1 + Λ.radius (mate l p)) (Λ.radius p)
    (Λ.radius (mate l p)) τ
  set γ : ℝ → Plane × ℝ := fun u => (G.chordCurve Λ p (mate l p) u, Λ.level p)
  have hdc : HasDerivAt (G.chordCurve Λ p (mate l p))
      (deriv (pieceTime (-Λ.radius p) (1 + Λ.radius (mate l p)) (Λ.radius p)
        (Λ.radius (mate l p))) τ • deriv (chordPath (G.foot Λ p) (G.foot Λ (mate l p))
        (G.outward p) (G.outward (mate l p)) (Λ.radius p) (Λ.radius (mate l p))) s) τ :=
    (differentiableAt_of_deriv_ne_zero (hd.deriv_ne_zero hδ hε s)).hasDerivAt.scomp τ
      hdt.hasDerivAt
  have hdγ := hdc.prodMk (hasDerivAt_const τ (Λ.level p))
  have h := hCv' (G.sideSquare (side p)) γ τ hdγ.differentiableAt
    ⟨mem_closedBall_zero_iff.2 (hΛ.norm_chordCurve_lt hl hG hp hτ').le, level_rankLayout_mem l p⟩
  refine le_trans (le_of_eq_of_le rfl h) ?_
  rw [hdγ.deriv]
  refine mul_le_mul (Finset.single_le_sum (fun v _ => hCv v) (Finset.mem_univ _)) ?_
    (norm_nonneg _) (Finset.sum_nonneg fun v _ => hCv v)
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, norm_eq_abs, mul_comm]
  exact mul_le_mul (hchord _ _ _ _ _ _ s hd hδ hε (by linarith) (by linarith)) hbt
    (abs_nonneg _) hC₁

/-- A smooth function has bounded rates along all standard strands. -/
lemma exists_bound_deriv_strandPoint {g : F × openUnitInterval → ℝ}
    (hg : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g) : ∃ C, 0 ≤ C ∧
    ∀ l, IsState G.sideDisc l → ∀ p ∈ ends l, ∀ τ ∈ Icc (0 : ℝ) 1,
      |deriv (fun u => g (G.strandPoint I (G.rankLayout l) l p.1 u).proj) τ| ≤ C := by
  obtain ⟨J, hJ, hJmem⟩ := hG.exists_compact_standard
  obtain ⟨C₂, hC₂, htime⟩ := exists_bound_deriv_pieceTime (∑ e, G.length e + 2)
  have he : ∀ e, ∃ C, 0 ≤ C ∧ ∀ (γ : ℝ → Plane) (t : ℝ), DifferentiableAt ℝ γ t → γ t ∈ J e →
      |deriv (fun u => g (verticalPoint I (G.band e (γ u)) (1 / 2) 0).proj) t| ≤
        C * ‖deriv γ t‖ := fun e =>
    exists_bound_deriv_comp (BandModel.isOpen_bandBox _) (contDiffOn_chart_height hg
      (hG.band_patch e).smooth contDiff_const fun _ _ => by norm_num) (hJ e).1 (hJ e).2
  choose Ce hCe hCe' using he
  refine ⟨(∑ e, Ce e) * C₂, mul_nonneg (Finset.sum_nonneg fun e _ => hCe e) hC₂,
    fun l hl p hp τ hτ => ?_⟩
  have hΛ := hG.isAdmissible_rankLayout hl
  set Λ := G.rankLayout l
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hp
  have hL1 := hG.one_le_length p.1.1
  have hle := Finset.single_le_sum (f := G.length)
    (fun i _ => zero_le_one.trans (hG.one_le_length i)) (Finset.mem_univ p.1.1)
  obtain ⟨hdt, hbt⟩ := htime (circleWidth (G.width * Λ.pos p.1) - 1 + G.speed Λ l (p.1, false))
    (G.length p.1.1 + 1 - circleWidth (G.width * Λ.pos p.1) - G.speed Λ l (p.1, true))
    (G.speed Λ l (p.1, false)) (G.speed Λ l (p.1, true)) τ
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) hτ
  have hcurve : G.strandCurve Λ l p.1 = fun u =>
      pieceTime (circleWidth (G.width * Λ.pos p.1) - 1 + G.speed Λ l (p.1, false))
        (G.length p.1.1 + 1 - circleWidth (G.width * Λ.pos p.1) - G.speed Λ l (p.1, true))
        (G.speed Λ l (p.1, false)) (G.speed Λ l (p.1, true)) u • (axisVec : Plane) +
        !₂[0, Λ.pos p.1] := by
    funext u; ext i; fin_cases i <;> simp [strandCurve, axisVec]
  have hdγ : HasDerivAt (G.strandCurve Λ l p.1)
      (deriv (pieceTime (circleWidth (G.width * Λ.pos p.1) - 1 + G.speed Λ l (p.1, false))
        (G.length p.1.1 + 1 - circleWidth (G.width * Λ.pos p.1) - G.speed Λ l (p.1, true))
        (G.speed Λ l (p.1, false)) (G.speed Λ l (p.1, true))) τ • (axisVec : Plane)) τ := by
    rw [hcurve]
    exact (hdt.hasDerivAt.smul_const _).add_const _
  have h := hCe' p.1.1 (G.strandCurve Λ l p.1) τ hdγ.differentiableAt (hJmem l hl p hp τ hτ)
  refine le_trans (le_of_eq_of_le rfl h) ?_
  rw [hdγ.deriv]
  refine mul_le_mul (Finset.single_le_sum (fun e _ => hCe e) (Finset.mem_univ _)) ?_
    (norm_nonneg _) (Finset.sum_nonneg fun e _ => hCe e)
  rwa [norm_smul, norm_eq_abs, show ‖(axisVec : Plane)‖ = 1 by
    simp [axisVec], mul_one]

/-- The standard links of the chord diagrams lie in one compact set, and each smooth function
varies along them by at most a multiple of the numbers of chords. -/
theorem exists_realisedLinks : ∃ (Q : Set (F × openUnitInterval))
    (L : List (Port (Fin G.numEdges) × Port (Fin G.numEdges)) →
      FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)),
    IsCompact Q ∧
    (∀ l, IsState G.sideDisc l →
      (L l).support = G.supportSet I (G.rankLayout l) l ∧ (L l).image ⊆ Q) ∧
    ∀ g : F × openUnitInterval → ℝ, ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ g →
      ∃ C : ℕ, ∀ l, IsState G.sideDisc l → (L l).variation g ≤ C * l.length := by
  classical
  obtain ⟨J, hJ, hJmem⟩ := hG.exists_compact_standard
  have hball : Metric.closedBall (0 : Plane) 1 ⊆ vertexBox := fun x hx i =>
    ((PiLp.norm_apply_le (p := 2) x i).trans (mem_closedBall_zero_iff.1 hx)).trans_lt (by norm_num)
  set clamp : ℝ → openUnitInterval := fun z =>
    if h : z ∈ Ioo (0 : ℝ) 1 then ⟨z, h⟩ else middleHeight
  have hclamp : IsCompact (clamp '' Icc (1 / 2) (3 / 4)) := by
    refine Subtype.isCompact_iff.2 ?_
    rw [image_image, image_congr (g := id) fun z hz => ?_, image_id]
    · exact isCompact_Icc
    · simp only [clamp, id]
      rw [dif_pos ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  have hex : ∀ l, ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), IsState G.sideDisc l →
      L.support = G.supportSet I (G.rankLayout l) l ∧
      ∀ (g : F × openUnitInterval → ℝ) (B : ℝ), 0 ≤ B →
        (∀ p ∈ ends l, ∀ τ ∈ Icc (0 : ℝ) 1,
          |deriv (fun u => g (G.chordPoint I (G.rankLayout l) l p u).proj) τ| ≤ B ∧
          |deriv (fun u => g (G.strandPoint I (G.rankLayout l) l p.1 u).proj) τ| ≤ B) →
        L.variation g ≤ 4 * l.length * B := fun l => by
    by_cases hl : IsState G.sideDisc l
    · exact (hG.exists_link_variation_le hl).imp fun L h _ => h
    · exact ⟨FramedLink.emptyLink _ _, fun h => absurd h hl⟩
  choose L hL using hex
  refine ⟨((⋃ v, G.disc v '' Metric.closedBall 0 1) ∪ ⋃ e, G.band e '' J e) ×ˢ
      (clamp '' Icc (1 / 2) (3 / 4)), L,
    ((isCompact_iUnion fun v => (isCompact_closedBall _ _).image_of_continuousOn
        ((hG.disc_patch v).smooth.continuousOn.mono hball)).union
      (isCompact_iUnion fun e => (hJ e).1.image_of_continuousOn
        ((hG.band_patch e).smooth.continuousOn.mono (hJ e).2))).prod hclamp,
    fun l hl => ⟨(hL l hl).1, ?_⟩, fun g hg => ?_⟩
  · have hΛ := hG.isAdmissible_rankLayout hl
    rw [FramedLink.image, (hL l hl).1]
    rintro _ ⟨x, hx, rfl⟩
    simp only [supportSet, mem_iUnion] at hx
    obtain ⟨p, hp, ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩⟩ := hx
    · refine ⟨.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (mem_closedBall_zero_iff.2
        (hΛ.norm_chordCurve_lt hl hG hp ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).le)⟩),
        mem_image_of_mem clamp ?_⟩
      obtain ⟨h₁, h₂⟩ := level_rankLayout_mem l p
      have hs := mul_le_mul (smoothTransition.le_one
        (9 / 16 - ‖G.chordCurve (G.rankLayout l) p (mate l p) τ‖ ^ 2)) h₂ h₁ zero_le_one
      have hs' := mul_nonneg (smoothTransition.nonneg
        (9 / 16 - ‖G.chordCurve (G.rankLayout l) p (mate l p) τ‖ ^ 2)) h₁
      simp only [chordHeight, levelShare, rankLayout, mem_Icc] at hs hs' ⊢
      exact ⟨by linarith, by linarith⟩
    · exact ⟨.inr (mem_iUnion.2 ⟨p.1.1, mem_image_of_mem _ (hJmem l hl p hp τ hτ)⟩),
        mem_image_of_mem clamp (left_mem_Icc.2 (by norm_num) : (1 / 2 : ℝ) ∈ Icc (1 / 2) (3 / 4))⟩
  · obtain ⟨B₁, h₁, hB₁⟩ := hG.exists_bound_deriv_chordPoint hg
    obtain ⟨B₂, h₂, hB₂⟩ := hG.exists_bound_deriv_strandPoint hg
    obtain ⟨N, hN⟩ := exists_nat_ge (4 * (B₁ + B₂))
    refine ⟨N, fun l hl => ((hL l hl).2 g (B₁ + B₂) (add_nonneg h₁ h₂) fun p hp τ hτ =>
      ⟨(hB₁ l hl p hp τ hτ).trans (le_add_of_nonneg_right h₂),
        (hB₂ l hl p hp τ hτ).trans (le_add_of_nonneg_left h₁)⟩).trans ?_⟩
    rw [show 4 * (l.length : ℝ) * (B₁ + B₂) = 4 * (B₁ + B₂) * l.length by ring]
    exact mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)

end IsBandGraph

end Canon.Skein.BandModel
