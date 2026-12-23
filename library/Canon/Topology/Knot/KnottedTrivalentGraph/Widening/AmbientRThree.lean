import Canon.Topology.Knot.KnottedTrivalentGraph


open Set Metric Real

noncomputable section

namespace KTGAmbientRThree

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

theorem squarePt_zero : squarePt 0 = (1, 0) := by
  have hd : dir 0 = (1, 0) := by simp [dir]
  rw [squarePt, hd, Prod.norm_def]
  simp

theorem unknot_nondegenerate :
    unknot.nC = 1 ∧ ((13 / 16, 1 / 2), (0 : ℝ)) ∈ unknot.ribbon := by
  refine ⟨rfl, Or.inr (mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, ⟨(0, 0), ⟨mem_univ _, by norm_num⟩, ?_⟩⟩)⟩
  show annulusMap ((0, 0), 0) = _
  rw [annulusMap, squarePt_zero]
  ext <;> norm_num

def pushforward {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X] (f : X → Y)
    (hf : Continuous f) (hi : Function.Injective f) (Γ : RibbonTrivalentGraph X) :
    RibbonTrivalentGraph Y where
  nV := Γ.nV
  nE := Γ.nE
  nC := Γ.nC
  ends := Γ.ends
  card_ends := Γ.card_ends
  disc v := f ∘ Γ.disc v
  band i := f ∘ Γ.band i
  ring j := f ∘ Γ.ring j
  twist := Γ.twist
  continuousOn_disc v := hf.comp_continuousOn (Γ.continuousOn_disc v)
  continuousOn_band i := hf.comp_continuousOn (Γ.continuousOn_band i)
  continuous_ring j := hf.comp (Γ.continuous_ring j)
  ring_periodic j t s := by simp only [Function.comp_apply, Γ.ring_periodic]
  band_end i b s hs := by
    obtain ⟨p, hp, h⟩ := Γ.band_end i b s hs
    exact ⟨p, hp, by simp only [Function.comp_apply, h]⟩
  injOn_end := fun _ hq _ hq' h ↦ Γ.injOn_end hq hq' (hi h)
  injOn := by
    intro q hq q' hq' h
    have key : ∀ q : (Fin Γ.nV ⊕ Fin Γ.nE ⊕ Fin Γ.nC) × (ℝ × ℝ),
        Sum.elim (fun v ↦ f ∘ Γ.disc v) (Sum.elim (fun i ↦ f ∘ Γ.band i) (fun j ↦ f ∘ Γ.ring j))
          q.1 q.2 = f (Sum.elim Γ.disc (Sum.elim Γ.band Γ.ring) q.1 q.2) := by
      rintro ⟨v | i | j, p⟩ <;> rfl
    exact Γ.injOn hq hq' (hi ((key q).symm.trans (h.trans (key q'))))
  tame := by
    obtain ⟨D, B, R, hD, hB, hR, hper, hD0, hB0, hR0, hinj⟩ := Γ.tame
    refine ⟨fun v ↦ f ∘ D v, fun i ↦ f ∘ B i, fun j ↦ f ∘ R j,
      fun v ↦ hf.comp_continuousOn (hD v), fun i ↦ hf.comp_continuousOn (hB i),
      fun j ↦ hf.comp (hR j), fun j t s u ↦ by simp only [Function.comp_apply, hper],
      fun v p ↦ by simp only [Function.comp_apply, hD0], fun i p ↦ by
        simp only [Function.comp_apply, hB0], fun j p ↦ by simp only [Function.comp_apply, hR0],
      ?_⟩
    intro q hq q' hq' h
    have key : ∀ q : (Fin Γ.nV ⊕ Fin Γ.nE ⊕ Fin Γ.nC) × ((ℝ × ℝ) × ℝ),
        Sum.elim (fun v ↦ f ∘ D v) (Sum.elim (fun i ↦ f ∘ B i) (fun j ↦ f ∘ R j)) q.1 q.2 =
          f (Sum.elim D (Sum.elim B R) q.1 q.2) := by
      rintro ⟨v | i | j, p⟩ <;> rfl
    exact hinj hq hq' (hi ((key q).symm.trans (h.trans (key q'))))

def incl (x : (ℝ × ℝ) × ℝ) : ((ℝ × ℝ) × ℝ) × ℝ := (x, 0)

def unknot4 : RibbonTrivalentGraph (((ℝ × ℝ) × ℝ) × ℝ) :=
  pushforward incl (continuous_id.prodMk continuous_const)
    (fun _ _ h ↦ (Prod.mk.inj h).1) unknot

theorem unknot4_nondegenerate :
    unknot4.nC = 1 ∧ (((13 / 16, 1 / 2), (0 : ℝ)), (0 : ℝ)) ∈ unknot4.ribbon := by
  refine ⟨rfl, Or.inr (mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, ⟨(0, 0), ⟨mem_univ _, by norm_num⟩, ?_⟩⟩)⟩
  show incl (annulusMap ((0, 0), 0)) = _
  rw [annulusMap, squarePt_zero, incl]
  ext <;> norm_num

theorem not_homeomorph_sphere4 :
    ¬ Nonempty ((((ℝ × ℝ) × ℝ) × ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rintro ⟨h⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace (((ℝ × ℝ) × ℝ) × ℝ) := h.symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

theorem not_homeomorph_sphere :
    ¬ Nonempty (((ℝ × ℝ) × ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  rintro ⟨h⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace ((ℝ × ℝ) × ℝ) := h.symm.compactSpace
  exact not_compactSpace_iff.2 inferInstance this

theorem widening :
    unknot.nC = 1 ∧ ((13 / 16, 1 / 2), (0 : ℝ)) ∈ unknot.ribbon ∧
      ¬ Nonempty (((ℝ × ℝ) × ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨unknot_nondegenerate.1, unknot_nondegenerate.2, not_homeomorph_sphere⟩

theorem widening4 :
    unknot4.nC = 1 ∧ (((13 / 16, 1 / 2), (0 : ℝ)), (0 : ℝ)) ∈ unknot4.ribbon ∧
      ¬ Nonempty ((((ℝ × ℝ) × ℝ) × ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨unknot4_nondegenerate.1, unknot4_nondegenerate.2, not_homeomorph_sphere4⟩

theorem sphere_eq :
    RibbonTrivalentGraph.Sphere =
      RibbonTrivalentGraph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  rfl

end KTGAmbientRThree
