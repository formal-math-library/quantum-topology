import Canon.Topology.Knot.KnottedTrivalentGraph


open Set Metric Real

noncomputable section

namespace KTGUnknotInRThree

open RibbonTrivalentGraph

def dir (t : ℝ) : ℝ × ℝ := (cos (2 * π * t), sin (2 * π * t))

theorem dir_ne_zero (t : ℝ) : dir t ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [dir, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [h1, h2] at this
  norm_num at this

theorem dir_add_one (t : ℝ) : dir (t + 1) = dir t := by
  have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  simp only [dir, h, cos_add_two_pi, sin_add_two_pi]

theorem continuous_dir : Continuous dir := by
  unfold dir
  fun_prop

theorem dir_injOn : InjOn dir (Ico 0 1) := by
  intro t ht t' ht' h
  simp only [mem_Ico] at ht ht'
  simp only [dir, Prod.mk.injEq] at h
  have hc : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * t' : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, h.1]
    · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, h.2]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
  have him := congrArg Complex.im hn
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.mul_im, Complex.mul_re,
    Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
    zero_mul, add_zero, Complex.I_im, mul_one, Complex.I_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, sub_self] at him
  have h0 : (2 * π) * (t - t' - n) = 0 := by linear_combination him
  have htt : t - t' - n = 0 := (mul_eq_zero.1 h0).resolve_left (by positivity)
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have hn2 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have : n = 0 := by omega
  subst this
  simpa only [Int.cast_zero, sub_zero, sub_eq_zero] using htt

def squarePt (t : ℝ) : ℝ × ℝ := ‖dir t‖⁻¹ • dir t

theorem norm_squarePt (t : ℝ) : ‖squarePt t‖ = 1 := by
  rw [squarePt, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (dir_ne_zero t))]

theorem dir_eq_smul (t : ℝ) : dir t = ‖dir t‖ • squarePt t := by
  rw [squarePt, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (dir_ne_zero t)), one_smul]

theorem squarePt_add_one (t : ℝ) : squarePt (t + 1) = squarePt t := by
  rw [squarePt, squarePt, dir_add_one]

theorem continuous_squarePt : Continuous squarePt :=
  (continuous_dir.norm.inv₀ fun t ↦ norm_ne_zero_iff.2 (dir_ne_zero t)).smul continuous_dir

theorem squarePt_injOn : InjOn squarePt (Ico 0 1) := by
  intro t ht t' ht' h
  apply dir_injOn ht ht'
  have ha := dir_eq_smul t
  have hb := dir_eq_smul t'
  have hpa : 0 < ‖dir t‖ := norm_pos_iff.2 (dir_ne_zero t)
  have hpb : 0 < ‖dir t'‖ := norm_pos_iff.2 (dir_ne_zero t')
  have e1 : (dir t).1 ^ 2 + (dir t).2 ^ 2 = 1 := by
    simp only [dir]
    exact cos_sq_add_sin_sq _
  have e2 : (dir t').1 ^ 2 + (dir t').2 ^ 2 = 1 := by
    simp only [dir]
    exact cos_sq_add_sin_sq _
  rw [ha] at e1
  rw [hb, ← h] at e2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have hab : ‖dir t‖ = ‖dir t'‖ := by
    have e3 : ‖dir t‖ ^ 2 * ((squarePt t).1 ^ 2 + (squarePt t).2 ^ 2) = 1 := by
      linear_combination e1
    have hw : 0 < (squarePt t).1 ^ 2 + (squarePt t).2 ^ 2 := by
      by_contra hw
      nlinarith [sq_nonneg ‖dir t‖, not_lt.1 hw]
    have hsq : ‖dir t‖ ^ 2 = ‖dir t'‖ ^ 2 := by
      have : (‖dir t‖ ^ 2 - ‖dir t'‖ ^ 2) * ((squarePt t).1 ^ 2 + (squarePt t).2 ^ 2) = 0 := by
        linear_combination e1 - e2
      have := (mul_eq_zero.1 this).resolve_right hw.ne'
      linarith
    exact le_antisymm (by nlinarith) (by nlinarith)
  rw [ha, hb, hab, h]

def annulusMap (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (((1 / 2 : ℝ), (1 / 2 : ℝ)) + (5 / 16 + q.1.2 / 16) • squarePt q.1.1, q.2)

theorem continuous_annulusMap : Continuous annulusMap := by
  unfold annulusMap
  exact (continuous_const.add (((continuous_const.add
    ((continuous_snd.comp continuous_fst).div_const _))).smul
    (continuous_squarePt.comp (continuous_fst.comp continuous_fst)))).prodMk continuous_snd

theorem annulusMap_periodic (t s u : ℝ) : annulusMap ((t + 1, s), u) = annulusMap ((t, s), u) := by
  simp only [annulusMap, squarePt_add_one]

theorem annulusMap_injOn : InjOn annulusMap ((Ico 0 1 ×ˢ Icc (-1) 1) ×ˢ Icc (-1) 1) := by
  rintro ⟨⟨t, s⟩, u⟩ ⟨⟨ht, hs⟩, hu⟩ ⟨⟨t', s'⟩, u'⟩ ⟨⟨ht', hs'⟩, hu'⟩ h
  simp only [mem_Icc] at hs hs'
  simp only [annulusMap, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have h1 := add_left_cancel h1
  have hn := congrArg norm h1
  rw [norm_smul, norm_smul, norm_squarePt, norm_squarePt, mul_one, mul_one,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
  have hss : s = s' := by linarith
  subst hss
  have hρ : (5 / 16 + s / 16 : ℝ) ≠ 0 := by linarith
  have := smul_right_injective (ℝ × ℝ) hρ h1
  have htt : t = t' := squarePt_injOn ht ht' this
  rw [htt]

def squareAnnulus : Set (ℝ × ℝ) :=
  Icc (1 / 8) (7 / 8) ×ˢ Icc (1 / 8) (7 / 8) \ Ioo (1 / 4) (3 / 4) ×ˢ Ioo (1 / 4) (3 / 4)

theorem normalize_smul {r : ℝ} (hr : 0 < r) (w : ℝ × ℝ) :
    ‖r • w‖⁻¹ • (r • w) = ‖w‖⁻¹ • w := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_comm r⁻¹ ‖w‖⁻¹, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

theorem mem_squareAnnulus_iff (p : ℝ × ℝ) : p ∈ squareAnnulus ↔
    ∃ t s : ℝ, s ∈ Icc (-1) 1 ∧
      ((1 / 2 : ℝ), (1 / 2 : ℝ)) + (5 / 16 + s / 16) • squarePt t = p := by
  constructor
  · intro hp
    simp only [squareAnnulus, mem_sdiff, mem_prod, mem_Icc, mem_Ioo, not_and_or, not_lt] at hp
    obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, hq⟩ := hp
    set w : ℝ × ℝ := (p.1 - 1 / 2, p.2 - 1 / 2) with hw
    have hnw : ‖w‖ = max |p.1 - 1 / 2| |p.2 - 1 / 2| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlo : 1 / 4 ≤ ‖w‖ := by
      rw [hnw]
      rcases hq with (h | h) | h | h
      · exact le_max_of_le_left (by rw [abs_of_nonpos (by linarith)]; linarith)
      · exact le_max_of_le_left (by rw [abs_of_nonneg (by linarith)]; linarith)
      · exact le_max_of_le_right (by rw [abs_of_nonpos (by linarith)]; linarith)
      · exact le_max_of_le_right (by rw [abs_of_nonneg (by linarith)]; linarith)
    have hhi : ‖w‖ ≤ 3 / 8 := by
      rw [hnw]
      exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    set z : ℂ := ⟨w.1, w.2⟩ with hz
    have hz0 : z ≠ 0 := by
      intro h0
      have h1 : w.1 = 0 := congrArg Complex.re h0
      have h2 : w.2 = 0 := congrArg Complex.im h0
      have : w = 0 := Prod.ext h1 h2
      rw [this, norm_zero] at hlo
      norm_num at hlo
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hdir : dir (Complex.arg z / (2 * π)) = ‖z‖⁻¹ • w := by
      have hθ : 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z := by
        field_simp
      simp only [dir, hθ, Complex.cos_arg hz0, Complex.sin_arg]
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, hz]
        ring
      · simp only [Prod.smul_snd, smul_eq_mul, hz]
        ring
    refine ⟨Complex.arg z / (2 * π), 16 * ‖w‖ - 5, ⟨by linarith, by linarith⟩, ?_⟩
    rw [squarePt, hdir, normalize_smul (inv_pos.2 hzpos), smul_smul]
    have hwn : ‖w‖ ≠ 0 := by linarith
    have : (5 / 16 + (16 * ‖w‖ - 5) / 16) * ‖w‖⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul, hw]
    ext <;> simp
  · rintro ⟨t, s, hs, rfl⟩
    simp only [mem_Icc] at hs
    have hm := norm_squarePt t
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hm
    have ha : |(squarePt t).1| ≤ 1 := hm ▸ le_max_left _ _
    have hb : |(squarePt t).2| ≤ 1 := hm ▸ le_max_right _ _
    obtain ⟨ha1, ha2⟩ := abs_le.1 ha
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb
    have hρ0 : 0 ≤ 5 / 16 + s / 16 - 1 / 4 := by linarith
    have hρ1 : 0 ≤ 3 / 8 - (5 / 16 + s / 16) := by linarith
    simp only [squareAnnulus, mem_sdiff, mem_prod, mem_Icc, mem_Ioo, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩, ?_⟩
    rintro ⟨⟨c1, c2⟩, d1, d2⟩
    rcases max_choice |(squarePt t).1| |(squarePt t).2| with hc | hc <;> rw [hc] at hm
    · rcases abs_eq (zero_le_one' ℝ) |>.1 hm with h | h <;> rw [h] at c1 c2 <;> linarith
    · rcases abs_eq (zero_le_one' ℝ) |>.1 hm with h | h <;> rw [h] at d1 d2 <;> linarith

def empty : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ) where
  nV := 0
  nE := 0
  nC := 0
  ends := fun p ↦ Fin.elim0 p.1
  card_ends := fun v ↦ Fin.elim0 v
  disc := Fin.elim0
  band := Fin.elim0
  ring := Fin.elim0
  twist := Fin.elim0
  continuousOn_disc := fun v ↦ Fin.elim0 v
  continuousOn_band := fun i ↦ Fin.elim0 i
  continuous_ring := fun j ↦ Fin.elim0 j
  ring_periodic := fun j ↦ Fin.elim0 j
  band_end := fun i ↦ Fin.elim0 i
  injOn_end := by rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i
  injOn := by rintro ⟨v | i | j, _⟩ <;> first | exact v.elim0 | exact i.elim0 | exact j.elim0
  tame := ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun j ↦ Fin.elim0 j, by
      rintro ⟨v | i | j, _⟩ <;> first | exact v.elim0 | exact i.elim0 | exact j.elim0⟩

def unknot : RibbonTrivalentGraph ((ℝ × ℝ) × ℝ) where
  nV := 0
  nE := 0
  nC := 1
  ends := fun p ↦ Fin.elim0 p.1
  card_ends := fun v ↦ Fin.elim0 v
  disc := Fin.elim0
  band := Fin.elim0
  ring := fun _ q ↦ annulusMap (q, 0)
  twist := fun _ ↦ 1
  continuousOn_disc := fun v ↦ Fin.elim0 v
  continuousOn_band := fun i ↦ Fin.elim0 i
  continuous_ring := fun _ ↦ continuous_annulusMap.comp (by fun_prop)
  ring_periodic := fun _ t s ↦ by
    rw [annulusMap_periodic, Units.val_one, Int.cast_one, one_mul]
  band_end := fun i ↦ Fin.elim0 i
  injOn_end := by rintro ⟨⟨i, _⟩, _⟩; exact Fin.elim0 i
  injOn := by
    rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
    rcases c with v | i | j
    · exact v.elim0
    · exact i.elim0
    rcases c' with v | i | j'
    · exact v.elim0
    · exact i.elim0
    obtain rfl := Subsingleton.elim j j'
    simp only [mem_ofPred_eq, Sum.elim_inr] at hq hq' h
    have := annulusMap_injOn (x₁ := (q, 0)) (x₂ := (q', 0)) ⟨hq, by norm_num⟩ ⟨hq', by norm_num⟩ h
    rw [(Prod.mk.inj this).1]
  tame := ⟨Fin.elim0, Fin.elim0, fun _ ↦ annulusMap, fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i,
    fun _ ↦ continuous_annulusMap, fun _ t s u ↦ by
      simp only [annulusMap_periodic, Units.val_one, Int.cast_one, one_mul],
    fun v ↦ Fin.elim0 v, fun i ↦ Fin.elim0 i, fun _ _ ↦ rfl, by
      rintro ⟨c, q⟩ hq ⟨c', q'⟩ hq' h
      rcases c with v | i | j
      · exact v.elim0
      · exact i.elim0
      rcases c' with v | i | j'
      · exact v.elim0
      · exact i.elim0
      obtain rfl := Subsingleton.elim j j'
      simp only [mem_ofPred_eq, Sum.elim_inr] at hq hq' h
      rw [annulusMap_injOn hq hq' h]⟩

theorem ribbon_empty : empty.ribbon = ∅ := by
  simp [ribbon, discs, empty]

theorem discs_empty : empty.discs = ∅ := by
  simp [discs, empty]

theorem discs_unknot : unknot.discs = ∅ := by
  simp [discs, unknot]

theorem ribbon_unknot : unknot.ribbon = flat squareAnnulus := by
  ext x
  simp only [ribbon, discs_unknot, empty_union, flat, mem_prod, mem_singleton_iff]
  constructor
  · intro hx
    simp only [unknot, mem_union, mem_iUnion, mem_image] at hx
    rcases hx with ⟨i, -⟩ | ⟨_, ⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    · exact i.elim0
    refine ⟨(mem_squareAnnulus_iff _).2 ⟨t, s, hs, rfl⟩, rfl⟩
  · rintro ⟨hx, h0⟩
    obtain ⟨t, s, hs, hp⟩ := (mem_squareAnnulus_iff _).1 hx
    refine Or.inr (mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, ⟨(t, s), ⟨mem_univ _, hs⟩, ?_⟩⟩)
    show annulusMap ((t, s), 0) = x
    rw [annulusMap, hp, ← h0]

theorem flat_squareAnnulus_subset_box : flat squareAnnulus ⊆ LocalMove.box := by
  rintro ⟨p, h⟩ ⟨hp, rfl⟩
  simp only [squareAnnulus, mem_sdiff, mem_prod, mem_Icc] at hp
  simp only [LocalMove.box, mem_prod, mem_Icc]
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by norm_num, by norm_num⟩

theorem replacesIn_empty_unknot :
    ReplacesIn id ∅ ∅ squareAnnulus ∅ empty unknot := by
  have hf : flat (∅ : Set (ℝ × ℝ)) = ∅ := by simp [flat]
  refine ⟨Topology.IsOpenEmbedding.id, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ribbon_empty, empty_inter, hf, image_empty]
  · rw [discs_empty, empty_inter, hf, image_empty]
  · rw [image_id, image_id, ribbon_unknot, inter_eq_left.2 flat_squareAnnulus_subset_box]
  · rw [discs_unknot, empty_inter, hf, image_empty]
  · rw [image_id, ribbon_empty, ribbon_unknot, empty_sdiff,
      sdiff_eq_empty.2 flat_squareAnnulus_subset_box]
  · rw [discs_empty, discs_unknot]

theorem isUnknotMove_empty_unknot : IsUnknotMove empty unknot :=
  ⟨ribbon_empty, id, replacesIn_empty_unknot⟩

theorem unknot_nondegenerate : unknot.nC = 1 ∧ ((1 / 8, 1 / 2), (0 : ℝ)) ∈ unknot.ribbon ∧
    unknot.ribbon ≠ empty.ribbon := by
  have hm : ((1 / 8, 1 / 2), (0 : ℝ)) ∈ unknot.ribbon := by
    rw [ribbon_unknot]
    simp only [flat, squareAnnulus, mem_prod, mem_sdiff, mem_Icc, mem_Ioo, mem_singleton_iff]
    norm_num
  refine ⟨rfl, hm, fun h ↦ ?_⟩
  rw [h, ribbon_empty] at hm
  exact hm

theorem not_homeomorph_sphere :
    ¬ Nonempty (((ℝ × ℝ) × ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rintro ⟨h⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace ((ℝ × ℝ) × ℝ) := h.symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

theorem not_exists_onto_chart_sphere :
    ¬ ∃ e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Topology.IsOpenEmbedding e ∧ Function.Surjective e := by
  rintro ⟨e, he, hs⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hc : IsCompact (univ : Set ((ℝ × ℝ) × ℝ)) := by
    rw [he.isEmbedding.isCompact_iff, image_univ, hs.range_eq]
    exact isCompact_univ
  have : CompactSpace ((ℝ × ℝ) × ℝ) := isCompact_univ_iff.1 hc
  exact not_compactSpace_iff.2 inferInstance this

theorem widening :
    IsUnknotMove empty unknot ∧ ReplacesIn id ∅ ∅ squareAnnulus ∅ empty unknot ∧
      unknot.nC = 1 ∧ unknot.ribbon.Nonempty ∧
      Function.Surjective (id : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) ∧
      ¬ Nonempty (((ℝ × ℝ) × ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ¬ ∃ e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Topology.IsOpenEmbedding e ∧ Function.Surjective e :=
  ⟨isUnknotMove_empty_unknot, replacesIn_empty_unknot, unknot_nondegenerate.1,
    ⟨_, unknot_nondegenerate.2.1⟩, Function.surjective_id, not_homeomorph_sphere,
    not_exists_onto_chart_sphere⟩

theorem isUnknotMove_sphere (Γ Γ' : RibbonTrivalentGraph.Sphere) :
    IsUnknotMove Γ Γ' ↔ Γ.ribbon = ∅ ∧ ∃ e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ReplacesIn e ∅ ∅ (Icc (1 / 8) (7 / 8) ×ˢ Icc (1 / 8) (7 / 8) \
        Ioo (1 / 4) (3 / 4) ×ˢ Ioo (1 / 4) (3 / 4)) ∅ Γ Γ' :=
  Iff.rfl

end KTGUnknotInRThree
