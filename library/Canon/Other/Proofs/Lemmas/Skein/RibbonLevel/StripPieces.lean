import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.CouponStrips
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.PolygonPieces

/-!
# Pieces of inscribed polygons in strips at coupons

A piece of an inscribed polygon whose curve stays in the band of a strip runs steadily up or down
along one strand of the strip. It is given the name of this strand; pieces of one name share no
heights, consecutive pieces have one name, and a piece at the coupon has the name of its leg.

## Main definitions

* `Canon.Skein.RibbonLevel.Strands.Family.IsPieceInBand`: the piece stays in the band.
* `Canon.Skein.RibbonLevel.Strands.Family.pieceName`: the strand of a piece.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace CouponStrip

variable {l : CouponLabel κ Coupon} {Z : CouponStrip l}

lemma side_eq (p : l.Port) : (centredPlace l p).2 = if p.isRight then 1 / 2 else -1 / 2 := rfl

lemma onStrand_inr_bounds {p : l.Port} {σ : ℝ} {z : Point} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hz : z = Z.centre + !₂[Z.legOffset p σ, Z.legRise p σ, 0])
    (hband : |z 1 - Z.centre 1| ≤ Z.radius) :
    σ ≤ 2 * Z.radius / Z.boxHeight ∧ |z 0 - Z.centre 0| < Z.halfWidth := by
  have h1 : z 1 - Z.centre 1 = Z.legRise p σ := by simp [hz]
  have hle : σ ≤ 2 * Z.radius / Z.boxHeight := by
    rw [le_div_iff₀ Z.boxHeight_pos]
    rw [h1, legRise, abs_mul, abs_mul, abs_of_pos Z.boxHeight_pos, abs_of_nonneg hσ.1,
      side_eq] at hband
    split_ifs at hband <;> norm_num at hband <;> linarith
  refine ⟨hle, ?_⟩
  have h0 : z 0 - Z.centre 0 = Z.legOffset p σ := by simp [hz]
  rw [h0, legOffset, abs_mul, abs_mul, abs_of_pos Z.boxWidth_pos,
    abs_of_nonneg (mul_nonneg hσ.1 (by linarith [hσ.2]) : 0 ≤ σ * (2 - σ))]
  exact Z.abs_leg_lt p σ ⟨hσ.1, hle⟩

/-- A point of the band other than the middle is on one strand only. -/
theorem onStrand_unique {z : Point} (hband : |z 1 - Z.centre 1| ≤ Z.radius) (hne : z ≠ Z.centre)
    {ℓ ℓ' : Z.Strand} (h : Z.OnStrand z ℓ) (h' : Z.OnStrand z ℓ') : ℓ = ℓ' := by
  have hm : z 1 ∈ Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) := by
    obtain ⟨h1, h2⟩ := abs_le.1 hband
    exact ⟨by linarith, by linarith⟩
  have mixed : ∀ {i p}, Z.OnStrand z (.inl i) → Z.OnStrand z (.inr p) → False := by
    rintro i p hi ⟨σ, hσ, hp⟩
    have h1 := Z.lt_abs_other i _ hm
    have h2 := (onStrand_inr_bounds hσ hp hband).2
    rw [← show z = Z.other i (z 1) from hi] at h1
    linarith
  rcases ℓ with i | p <;> rcases ℓ' with i' | p'
  · refine congrArg Sum.inl ((Z.strictMono_other _ hm).injective ?_)
    show Z.other i (z 1) 0 = Z.other i' (z 1) 0
    rw [← show z = Z.other i (z 1) from h, ← show z = Z.other i' (z 1) from h']
  · exact (mixed h h').elim
  · exact (mixed h' h).elim
  obtain ⟨σ, hσ, hp⟩ := h
  obtain ⟨σ', hσ', hp'⟩ := h'
  have hr : σ * (centredPlace l p).2 = σ' * (centredPlace l p').2 := by
    have := congrArg (fun v : Point => v 1) (hp.symm.trans hp')
    simpa [legRise, Z.boxHeight_pos.ne'] using this
  have hpos : 0 < σ := hσ.1.lt_of_ne fun h0 => hne (by
    rw [hp, ← h0]
    ext k; fin_cases k <;> simp [legOffset, legRise])
  have hσσ : σ = σ' ∧ (centredPlace l p).2 = (centredPlace l p').2 := by
    simp only [side_eq] at hr ⊢
    split_ifs at hr ⊢ <;> constructor <;> linarith [hσ'.1]
  obtain ⟨rfl, hside⟩ := hσσ
  have hx : Z.legOffset p σ = Z.legOffset p' σ := by
    have := congrArg (fun v : Point => v 0) (hp.symm.trans hp')
    simpa using this
  refine congrArg Sum.inr (centredPlace_injective l (Prod.ext ?_ hside))
  exact mul_left_cancel₀ Z.boxWidth_pos.ne'
    (mul_right_cancel₀ (mul_ne_zero hpos.ne' (by linarith [hσ.2])) hx)

lemma side_ne_zero (p : l.Port) : (centredPlace l p).2 ≠ 0 := by
  rw [side_eq]; split_ifs <;> norm_num

/-- Two points on one strand at one height are equal. -/
theorem eq_of_onStrand {z z' : Point} {ℓ : Z.Strand} (h : Z.OnStrand z ℓ) (h' : Z.OnStrand z' ℓ)
    (hy : z 1 = z' 1) : z = z' := by
  rcases ℓ with i | p
  · exact h.trans ((congrArg (Z.other i) hy).trans h'.symm)
  · obtain ⟨σ, -, hσ⟩ := h
    obtain ⟨σ', -, hσ'⟩ := h'
    rw [hσ, hσ'] at hy ⊢
    obtain rfl : σ = σ' := by
      simpa [legRise, Z.boxHeight_pos.ne', side_ne_zero] using hy
    rfl

/-- The points of the band on one strand form a closed set. -/
theorem isClosed_onStrand (ℓ : Z.Strand) :
    IsClosed {z : Point | |z 1 - Z.centre 1| ≤ Z.radius ∧ Z.OnStrand z ℓ} := by
  have hb : IsClosed {z : Point | |z 1 - Z.centre 1| ≤ Z.radius} :=
    isClosed_le (by fun_prop) continuous_const
  rcases ℓ with i | p
  · have e : {z : Point | |z 1 - Z.centre 1| ≤ Z.radius ∧ Z.OnStrand z (.inl i)} =
        Z.other i '' Icc (Z.centre 1 - Z.radius) (Z.centre 1 + Z.radius) := by
      ext z
      simp only [OnStrand, mem_ofPred_eq, mem_image, mem_Icc, abs_le]
      refine ⟨fun h => ⟨z 1, ⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2.symm⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      rw [Z.other_one i y hy]
      exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
    rw [e]
    exact (isCompact_Icc.image_of_continuousOn (Z.continuousOn_other i)).isClosed
  · have e : {z : Point | |z 1 - Z.centre 1| ≤ Z.radius ∧ Z.OnStrand z (.inr p)} =
        {z : Point | |z 1 - Z.centre 1| ≤ Z.radius} ∩
          (fun σ => Z.centre + !₂[Z.legOffset p σ, Z.legRise p σ, 0]) '' Icc (0 : ℝ) 1 := by
      ext z
      simp only [OnStrand, mem_ofPred_eq, mem_inter_iff, mem_image, eq_comm]
    rw [e]
    exact hb.inter (isCompact_Icc.image (by unfold legOffset legRise; fun_prop)).isClosed

end CouponStrip

namespace Strands.Family

variable {K : Strands κ Coupon} (F : K.Family) (s : ℝ) {c : Fin K.numCoupons}
  (Z : CouponStrip (K.label c)) (N : ℕ)

/-- The curve stays inside the band over the piece. -/
def IsPieceInBand (e : K.Curve) (j : Fin (N + 1)) : Prop :=
  ∀ t ∈ Icc (pieceParam N j false) (pieceParam N j true),
    |(F.curve e s t).1 1 - Z.centre 1| < Z.radius

open Classical in
/-- The name of a strand through the middle of a piece, if there is one. -/
def pieceName (e : K.Curve) (j : Fin (N + 1)) : Option Z.Strand :=
  if h : ∃ ℓ, Z.OnStrand (F.curve e s ((pieceParam N j false + pieceParam N j true) / 2)).1 ℓ then
    some h.choose else none

variable {F s Z N} (hs : F.IsRibbon s) (hZ : F.IsStrip s c Z) {e : K.Curve} {j : Fin (N + 1)}
include hs hZ

lemma ne_centre_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (F.curve e s t).1 ≠ Z.centre := by
  rw [← hZ.centre_eq]
  rcases e with i | i
  exacts [hs.loop_ne_coupon i t c, hs.edge_ne_coupon i t ht c]

lemma piece_interior {t : ℝ} (ht : t ∈ Ioo (pieceParam N j false) (pieceParam N j true)) :
    (F.curve e s t).1 ≠ Z.centre :=
  ne_centre_of_mem_Ioo hs hZ
    ⟨(pieceParam_mem N j false).1.trans_lt ht.1, ht.2.trans_le (pieceParam_mem N j true).2⟩

omit hs in
/-- Between points other than the middle on a piece in the band the strand does not change. -/
lemma onStrand_of_mem {u v : ℝ} (hsub : Icc u v ⊆ Icc (0 : ℝ) 1)
    (hband : ∀ t ∈ Icc u v, |(F.curve e s t).1 1 - Z.centre 1| ≤ Z.radius)
    (hne : ∀ t ∈ Icc u v, (F.curve e s t).1 ≠ Z.centre) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc u v)
    {ℓ : Z.Strand} (h : Z.OnStrand (F.curve e s t₀).1 ℓ) :
    ∀ t ∈ Icc u v, Z.OnStrand (F.curve e s t).1 ℓ := by
  intro t ht
  by_contra hcon
  set A : Z.Strand → Set ℝ := fun m => Icc u v ∩ (fun w => (F.curve e s w).1) ⁻¹'
    {z : Point | |z 1 - Z.centre 1| ≤ Z.radius ∧ Z.OnStrand z m} with hA
  have hc : ContinuousOn (fun w => (F.curve e s w).1) (Icc u v) :=
    continuous_fst.comp_continuousOn
      ((continuous_fst.comp_continuousOn (continuousOn_data F s e)).mono hsub)
  have hcl : ∀ m, IsClosed (A m) := fun m =>
    hc.preimage_isClosed_of_isClosed isClosed_Icc (CouponStrip.isClosed_onStrand m)
  have hex : ∀ w ∈ Icc u v, ∃ m, w ∈ A m := fun w hw => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hband w hw)
    obtain ⟨m, hm, -⟩ := hZ.exists_strand e w (hsub hw) ⟨by linarith, by linarith⟩
    exact ⟨m, hw, hband w hw, hm⟩
  obtain ⟨m, hm⟩ := hex t ht
  obtain ⟨w, hw, hw₁, hw₂⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := u) (b := v))
    (A ℓ) (⋃ m ∈ {m | m ≠ ℓ}, A m) (hcl ℓ)
    ((toFinite _).isClosed_biUnion fun m _ => hcl m)
    (fun w hw => (hex w hw).elim fun m hm => by
      rcases eq_or_ne m ℓ with rfl | hne
      exacts [Or.inl hm, Or.inr (mem_biUnion hne hm)])
    ⟨t₀, ht₀, ht₀, hband _ ht₀, h⟩
    ⟨t, ht, mem_biUnion (x := m) (fun e => hcon (e ▸ hm.2.2)) hm⟩
  obtain ⟨m', hm', hw₂⟩ := mem_iUnion₂.1 hw₂
  exact hm' (CouponStrip.onStrand_unique (hband w hw) (hne w hw) hw₂.2.2 hw₁.2.2)

/-- A piece in the band has the name of every strand through its points other than the middle. -/
lemma exists_pieceName (hj : F.IsPieceInBand s Z N e j) :
    ∃ ℓ, F.pieceName s Z N e j = some ℓ ∧
      ∀ t ∈ Icc (pieceParam N j false) (pieceParam N j true), (F.curve e s t).1 ≠ Z.centre →
        Z.OnStrand (F.curve e s t).1 ℓ := by
  have hlt := pieceParam_lt N j
  set m := (pieceParam N j false + pieceParam N j true) / 2 with hm
  have hm' : m ∈ Ioo (pieceParam N j false) (pieceParam N j true) := ⟨by linarith, by linarith⟩
  have hex : ∃ ℓ, Z.OnStrand (F.curve e s m).1 ℓ := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hj m (Ioo_subset_Icc_self hm'))
    obtain ⟨ℓ, hℓ, -⟩ := hZ.exists_strand e m (piece_subset N j (Ioo_subset_Icc_self hm'))
      ⟨by linarith, by linarith⟩
    exact ⟨ℓ, hℓ⟩
  refine ⟨hex.choose, dif_pos hex, fun t ht hne => ?_⟩
  have hsub : Icc (min m t) (max m t) ⊆ Icc (pieceParam N j false) (pieceParam N j true) :=
    Icc_subset_Icc (le_min hm'.1.le ht.1) (max_le hm'.2.le ht.2)
  refine onStrand_of_mem hZ (hsub.trans (piece_subset N j))
    (fun w hw => (hj w (hsub hw)).le) (fun w hw => ?_) ⟨min_le_left _ _, le_max_left _ _⟩
    hex.choose_spec t ⟨min_le_right _ _, le_max_right _ _⟩
  rcases eq_or_ne w t with rfl | hwt
  · exact hne
  refine piece_interior (N := N) (j := j) hs hZ ?_
  rcases le_total m t with h | h
  · rw [min_eq_left h, max_eq_right h] at hw
    exact ⟨hm'.1.trans_le hw.1, (hw.2.lt_of_ne hwt).trans_le ht.2⟩
  · rw [min_eq_right h, max_eq_left h] at hw
    exact ⟨ht.1.trans_lt (hw.1.lt_of_ne hwt.symm), hw.2.trans_lt hm'.2⟩

omit hs in
lemma velocity_ne (hj : F.IsPieceInBand s Z N e j) {t : ℝ}
    (ht : t ∈ Icc (pieceParam N j false) (pieceParam N j true)) : F.velocity e s t 1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (hj t ht)
  exact hZ.velocity_ne_zero e t (piece_subset N j ht) ⟨by linarith, by linarith⟩

omit hs in
/-- Over a piece in the band the height increases strictly or decreases strictly, as the velocity
says. -/
lemma height_mono (hj : F.IsPieceInBand s Z N e j) :
    (∀ t ∈ Icc (pieceParam N j false) (pieceParam N j true), 0 < F.velocity e s t 1) ∧
        StrictMonoOn (fun t => (F.curve e s t).1 1)
          (Icc (pieceParam N j false) (pieceParam N j true)) ∨
      (∀ t ∈ Icc (pieceParam N j false) (pieceParam N j true), F.velocity e s t 1 < 0) ∧
        StrictAntiOn (fun t => (F.curve e s t).1 1)
          (Icc (pieceParam N j false) (pieceParam N j true)) := by
  set a := pieceParam N j false
  set b := pieceParam N j true
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := piece_subset N j
  have hv : ContinuousOn (fun t => F.velocity e s t 1) (Icc a b) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp_continuousOn
      ((continuous_snd.comp_continuousOn (continuousOn_data F s e)).mono hsub)
  have ha : a ∈ Icc a b := left_mem_Icc.2 (pieceParam_lt N j).le
  rcases lt_or_gt_of_ne (velocity_ne hZ hj ha) with h0 | h0
  · refine Or.inr ⟨fun t ht => lt_of_not_ge fun hle => ?_, fun u hu v hv' huv => ?_⟩
    · obtain ⟨w, hw, h⟩ := intermediate_value_Icc ht.1 (hv.mono (Icc_subset_Icc le_rfl ht.2))
        ⟨h0.le, hle⟩
      exact velocity_ne hZ hj ⟨hw.1, hw.2.trans ht.2⟩ h
    · have := combination_lt (F := F) (s := s) e (a := 0) (b := -1) huv
        ((Icc_subset_Icc hu.1 hv'.2).trans hsub) fun t ht => by
          have hneg : F.velocity e s t 1 < 0 := lt_of_not_ge fun hle => by
            obtain ⟨w, hw, h⟩ := intermediate_value_Icc (hu.1.trans ht.1)
              (hv.mono (Icc_subset_Icc le_rfl (ht.2.trans hv'.2))) ⟨h0.le, hle⟩
            exact velocity_ne hZ hj ⟨hw.1, hw.2.trans (ht.2.trans hv'.2)⟩ h
          linarith
      simp only [zero_mul, zero_add, neg_one_mul] at this
      exact neg_lt_neg_iff.1 this
  · refine Or.inl ⟨fun t ht => lt_of_not_ge fun hle => ?_, fun u hu v hv' huv => ?_⟩
    · obtain ⟨w, hw, h⟩ := intermediate_value_Icc' ht.1 (hv.mono (Icc_subset_Icc le_rfl ht.2))
        ⟨hle, h0.le⟩
      exact velocity_ne hZ hj ⟨hw.1, hw.2.trans ht.2⟩ h
    · have := combination_lt (F := F) (s := s) e (a := 0) (b := 1) huv
        ((Icc_subset_Icc hu.1 hv'.2).trans hsub) fun t ht => by
          have hpos : 0 < F.velocity e s t 1 := lt_of_not_ge fun hle => by
            obtain ⟨w, hw, h⟩ := intermediate_value_Icc' (hu.1.trans ht.1)
              (hv.mono (Icc_subset_Icc le_rfl (ht.2.trans hv'.2))) ⟨hle, h0.le⟩
            exact velocity_ne hZ hj ⟨hw.1, hw.2.trans (ht.2.trans hv'.2)⟩ h
          linarith
      simpa using this

/-- Two pieces of one name that reach one height in their insides are equal. -/
lemma piece_eq_of_height {e' : K.Curve} {j' : Fin (N + 1)} (hj : F.IsPieceInBand s Z N e j)
    (hj' : F.IsPieceInBand s Z N e' j') (hn : F.pieceName s Z N e j = F.pieceName s Z N e' j')
    {t t' : ℝ} (ht : t ∈ Ioo (pieceParam N j false) (pieceParam N j true))
    (ht' : t' ∈ Ioo (pieceParam N j' false) (pieceParam N j' true))
    (hy : (F.curve e s t).1 1 = (F.curve e' s t').1 1) : e = e' ∧ j = j' := by
  obtain ⟨ℓ, hl, hon⟩ := exists_pieceName hs hZ hj
  obtain ⟨ℓ', hl', hon'⟩ := exists_pieceName hs hZ hj'
  rw [hl, hl', Option.some.injEq] at hn
  subst hn
  have h := hon t (Ioo_subset_Icc_self ht) (piece_interior hs hZ ht)
  have h' := hon' t' (Ioo_subset_Icc_self ht') (piece_interior hs hZ ht')
  have hpt : (F.curve e s t).1 = (F.curve e' s t').1 := CouponStrip.eq_of_onStrand h h' hy
  have mem : ∀ {j : Fin (N + 1)} {t : ℝ},
      t ∈ Ioo (pieceParam N j false) (pieceParam N j true) → t ∈ Ioo (0 : ℝ) 1 := fun {j t} h =>
    ⟨(pieceParam_mem N j false).1.trans_lt h.1, h.2.trans_le (pieceParam_mem N j true).2⟩
  have mem' : ∀ {e : K.Curve} {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ∈ paramSet e := fun {e t} h => by
    rcases e with i | i
    exacts [Ioo_subset_Ico_self h, Ioo_subset_Icc_self h]
  rcases hs.embedded e e' t (mem' (mem ht)) t' (mem' (mem ht')) hpt with
    ⟨rfl, rfl⟩ | ⟨h0, -, -⟩
  · exact ⟨rfl, pieceParam_unique ht ht'⟩
  · have := mem ht
    rcases h0 with rfl | rfl <;> simp at this

end Strands.Family

end Canon.Skein.RibbonLevel

end
