import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawingLevel

/-!
# Clusters in the position of a drawing

A cluster is drawn when its points are apart in `x`, the legs nearer in `x` to the point of the
event than the others are, and all framings point to the side of a drawing. If its legs run from
left to right in their order, drawing in the legs, flattening `z` and straightening the framings
leads to a standard cluster without any change of order: its word is the padded slice.

## Main definitions

* `Canon.Skein.RibbonLevel.Cluster.IsDrawn`: clusters in the position of a drawing.

## Main statements

* `Canon.Skein.RibbonLevel.Cluster.IsDrawn.exists_isWord`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}

/-- Scaling `z` by a factor and moving the first component of a framing towards that of a
drawing by a proportion. -/
def straighten (a : TangleEnd κ) (μ ν : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - ν) * v.1 + ν * (drawnFrame a).1, μ * v.2)

/-- A straightened framing still points to the side of a drawing. -/
theorem straighten_left {a : TangleEnd κ} {μ ν : ℝ} {v : ℝ × ℝ} (hν : ν ∈ Icc (0 : ℝ) 1)
    (h : bif a.2 then v.1 < 0 else 0 < v.1) :
    bif a.2 then (straighten a μ ν v).1 < 0 else 0 < (straighten a μ ν v).1 := by
  rcases hν.1.eq_or_lt with rfl | h0
  · simpa [straighten] using h
  cases ha : a.2 <;> rw [ha] at h <;> simp only [cond_true, cond_false] at h ⊢ <;>
    simp only [straighten, drawnFrame, ha, if_true, Bool.false_eq_true, if_false]
  · nlinarith [hν.2]
  · nlinarith [hν.2]

namespace Cluster

variable {g : Event κ Coupon} (e : ι → TangleEnd κ) (C : Cluster g ι)

/-- The points are apart in `x`, the legs nearer to the centre, the framings as in a drawing. -/
structure IsDrawn : Prop extends IsValid C where
  others_left : IsLeft e C.others
  others_x : Function.Injective fun i => (C.others i).1.1
  below_x : ∀ i j, |(C.below j).1.1| < |(C.others i).1.1 - C.centre.1|
  above_x : ∀ i j, |(C.above j).1.1| < |(C.others i).1.1 - C.centre.1|
  centre_x : ∀ i, (C.others i).1.1 ≠ C.centre.1
  below_left : IsLeft g.src.get C.below
  above_left : IsLeft g.tgt.get C.above

/-- The cluster with `z` scaled by `μ`, the offsets of the legs by `l` more, and the framings
moved towards those of a drawing by `ν`. -/
def straightened (l μ ν : ℝ) : Cluster g ι :=
  (fun i => (((C.others i).1.1, μ * (C.others i).1.2), straighten (e i) μ ν (C.others i).2),
    (C.centre.1, μ * C.centre.2),
    fun j => ((l * (C.below j).1.1, l * μ * (C.below j).1.2),
      straighten (g.src.get j) μ ν (C.below j).2),
    fun j => ((l * (C.above j).1.1, l * μ * (C.above j).1.2),
      straighten (g.tgt.get j) μ ν (C.above j).2))

variable {e C}

/-- The legs of a turning stay a turning. -/
theorem isTurn_straighten {a : TangleEnd κ} {p q : (ℝ × ℝ) × (ℝ × ℝ)} (h : IsTurn p q)
    (hp : bif a.2 then p.2.1 < 0 else 0 < p.2.1)
    (hq : bif a.flip.2 then q.2.1 < 0 else 0 < q.2.1) (hx : p.1.1 ≠ q.1.1) {l μ ν : ℝ}
    (hl : 0 < l) (hμ : μ ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (0 : ℝ) 1) (hμν : ν = 0 ∨ μ = 0) :
    IsTurn ((l * p.1.1, l * μ * p.1.2), straighten a μ ν p.2)
      ((l * q.1.1, l * μ * q.1.2), straighten a.flip μ ν q.2) := by
  have hp' := straighten_left (μ := μ) hν hp
  have hq' := straighten_left (μ := μ) hν hq
  have hxx : (straighten a μ ν p.2).1 * (straighten a.flip μ ν q.2).1 < 0 := by
    cases ha : a.2 <;> simp only [TangleEnd.flip, ha, Bool.not_true, Bool.not_false, cond_true,
      cond_false] at hp' hq' ⊢ <;> nlinarith
  obtain ⟨-, hdet, hor⟩ := h
  refine ⟨fun e' => hx (mul_left_cancel₀ hl.ne' (congrArg Prod.fst e')), ?_, ?_⟩
  · rcases hμν with rfl | rfl
    · simp only [planeDet, straighten, Prod.fst_sub, Prod.snd_sub, sub_zero, one_mul, zero_mul,
        add_zero] at hdet ⊢
      linear_combination (l * μ) * hdet
    · simp [planeDet, straighten]
  · by_cases hμ0 : μ = 0
    · subst hμ0
      right
      simpa [straighten] using hxx
    obtain rfl : ν = 0 := hμν.resolve_right hμ0
    rcases hor with hd | hd
    · left
      have : l * μ * planeDet (q.1 - p.1) p.2 ≠ 0 := mul_ne_zero (mul_ne_zero hl.ne' hμ0) hd
      convert this using 1
      simp only [planeDet, straighten, Prod.fst_sub, Prod.snd_sub, sub_zero, one_mul, zero_mul,
        add_zero]
      ring
    · right
      simp only [straighten, sub_zero, one_mul, zero_mul, add_zero] at hxx ⊢
      rcases le_total (p.2.2 * q.2.2) 0 with hz | hz
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg μ) hz]
      · nlinarith [mul_le_mul_of_nonneg_right (mul_le_one₀ hμ.2 hμ.1 hμ.2) hz]

/-- A straightened drawn cluster is valid. -/
theorem IsDrawn.isValid_straightened (hC : C.IsDrawn e)
    (hmono : StrictMono (fun j => (C.below j).1.1) ∧ StrictMono fun j => (C.above j).1.1)
    {l μ ν : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) (hμ : μ ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (0 : ℝ) 1)
    (hμν : ν = 0 ∨ μ = 0)
    (hnear : μ = 1 ∨ ∀ i, (∀ j, 4 * (l * ‖(C.below j).1‖) < |(C.others i).1.1 - C.centre.1|) ∧
      ∀ j, 4 * (l * ‖(C.above j).1‖) < |(C.others i).1.1 - C.centre.1|) :
    (C.straightened e l μ ν).IsValid := by
  have hscale : ∀ p : ℝ × ℝ, ‖(l * p.1, l * μ * p.2)‖ ≤ l * ‖p‖ := fun p => by
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_of_pos hl.1, abs_of_nonneg hμ.1]
    rw [mul_max_of_nonneg _ _ hl.1.le]
    refine max_le_max le_rfl ?_
    have := mul_nonneg hl.1.le (abs_nonneg p.2)
    nlinarith [hμ.2]
  have near : ∀ i (p : ℝ × ℝ), 4 * ‖p‖ < ‖(C.others i).1 - C.centre‖ →
      (μ = 1 ∨ 4 * (l * ‖p‖) < |(C.others i).1.1 - C.centre.1|) →
      4 * ‖(l * p.1, l * μ * p.2)‖ <
        ‖((C.others i).1.1, μ * (C.others i).1.2) - (C.centre.1, μ * C.centre.2)‖ := by
    intro i p h₁ h₂
    rcases h₂ with rfl | h₂
    · simp only [one_mul]
      have := hscale p
      have hle : l * ‖p‖ ≤ ‖p‖ := mul_le_of_le_one_left (norm_nonneg _) hl.2
      change _ < ‖(C.others i).1 - C.centre‖
      linarith
    · refine (mul_le_mul_of_nonneg_left (hscale p) (by norm_num)).trans_lt (h₂.trans_le ?_)
      simp [Prod.norm_def]
  refine ⟨⟨fun i j he => ?_, fun i h0 => ?_⟩,
    fun i he => ?_, fun i j => ?_, fun i j => ?_, ?_⟩
  · exact hC.others_x (by simpa [straightened, others] using congrArg Prod.fst he)
  · have := straighten_left (μ := μ) hν (hC.others_left i)
    change straighten (e i) μ ν (C.others i).2 = 0 at h0
    rw [h0] at this
    cases (e i).2 <;> simp at this
  · exact hC.centre_x i (by simpa [straightened, others, centre] using congrArg Prod.fst he)
  · exact near i _ (hC.near_below i j) (hnear.imp_right fun h => (h i).1 j)
  · exact near i _ (hC.near_above i j) (hnear.imp_right fun h => (h i).2 j)
  have hs := hC.shaped
  rcases g with a | a | a | x
  · have h₁ := straighten_left (μ := μ) hν (hC.below_left ⟨0, Nat.one_pos⟩)
    have h₂ := straighten_left (μ := μ) hν (hC.above_left ⟨0, Nat.one_pos⟩)
    simp only [Event.IsShaped, segment_eq_image, mem_image, not_exists, not_and]
    intro θ hθ h0
    have := congrArg Prod.fst h0
    simp only [straightened, below, above, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      Prod.fst_zero] at this
    change (1 - θ) * (straighten a μ ν _).1 + θ * (straighten a μ ν _).1 = 0 at this
    change bif a.2 then (straighten a μ ν _).1 < 0 else 0 < (straighten a μ ν _).1 at h₁ h₂
    simp only [below, above] at h₁ h₂
    cases ha : a.2 <;> rw [ha] at h₁ h₂ <;> simp only [cond_true, cond_false] at h₁ h₂ <;>
      rcases hθ.1.eq_or_lt with rfl | hθ0
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at this; exact h₁.ne' this
    · linarith [mul_pos hθ0 h₂, mul_nonneg (sub_nonneg.2 hθ.2) h₁.le]
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at this; exact h₁.ne this
    · linarith [mul_neg_of_pos_of_neg hθ0 h₂,
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hθ.2) h₁.le]
  · exact isTurn_straighten hs (hC.above_left ⟨0, Nat.two_pos⟩)
      (hC.above_left ⟨1, Nat.one_lt_two⟩) (hmono.2 (show (⟨0, Nat.two_pos⟩ : Fin
        (Event.minimum (Coupon := Coupon) a).tgt.length) < ⟨1, Nat.one_lt_two⟩ from
          Nat.one_pos)).ne hl.1 hμ hν hμν
  · exact isTurn_straighten hs (hC.below_left ⟨0, Nat.two_pos⟩)
      (hC.below_left ⟨1, Nat.one_lt_two⟩) (hmono.1 (show (⟨0, Nat.two_pos⟩ : Fin
        (Event.maximum (Coupon := Coupon) a).src.length) < ⟨1, Nat.one_lt_two⟩ from
          Nat.one_pos)).ne hl.1 hμ hν hμν
  · obtain ⟨hb, hc, hb', hc'⟩ := hs
    refine ⟨hb.const_mul hl.1, hc.const_mul hl.1, fun j => ?_, fun j => ?_⟩
    · change straighten (x.bottom.get j) μ ν (C.below j).2 = _
      rw [show (C.below j).2 = drawnFrame (x.bottom.get j) from hb' j]
      ext <;> simp [straighten, drawnFrame]; split_ifs <;> ring
    · change straighten (x.top.get j) μ ν (C.above j).2 = _
      rw [show (C.above j).2 = drawnFrame (x.top.get j) from hc' j]
      ext <;> simp [straighten, drawnFrame]; split_ifs <;> ring

variable [Fintype ι]

/-- Levels in one order in `x` and framed as in a drawing give no word. -/
theorem wordIsotopic_nil_of_x {γ : ℝ → Level ι} {p q r : ℝ} (hpq : p ≤ q)
    (hγ : ContinuousOn γ (Icc p q)) (hl : ∀ s ∈ Icc p q, IsLevel (γ s))
    (hleft : ∀ s ∈ Icc p q, IsLeft e (γ s))
    (hx : ∀ s ∈ Icc p q, ∀ i j, (γ r i).1.1 < (γ r j).1.1 → (γ s i).1.1 < (γ s j).1.1)
    (hinj : Function.Injective fun i => (γ r i).1.1) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ q)) (levelWord e γ p q)
      [] := by
  have key : ∀ s ∈ Icc p q, listing (γ s) = listing (γ r) := fun s hs => by
    refine listing_congr fun i j => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [leftOf]
    rcases (hinj.ne hij).lt_or_gt with h | h
    · simp [leftOf, h, hx s hs i j h]
    · simp [leftOf, h.not_gt, h.ne', (hx s hs j i h).not_gt, (hx s hs j i h).ne']
  exact (isLevelWord_levelWord hpq hγ hl).wordIsotopic_nil hγ
    (fun s hs => (key s hs).trans (key p (left_mem_Icc.2 hpq)).symm)
    fun i s hs => frameArg_ne_pi (hleft s hs i)

omit [Fintype ι] in
/-- The levels at a drawn cluster, one leg set `b` drawn in. -/
theorem IsDrawn.x_order (hC : C.IsDrawn e) {n : ℕ} (b : Level (Fin n))
    (hb : ∀ i j, |(b j).1.1| < |(C.others i).1.1 - C.centre.1|)
    (hm : StrictMono fun j => (b j).1.1) {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1) :
    let f : ℝ → ι ⊕ Fin n → ℝ := fun r =>
      Sum.elim (fun i => (C.others i).1.1) fun j => C.centre.1 + r * (b j).1.1
    Function.Injective (f 1) ∧ ∀ p q, f 1 p < f 1 q → f l p < f l q := by
  intro f
  have hlo : ∀ i j, l * |(b j).1.1| < |(C.others i).1.1 - C.centre.1| := fun i j =>
    (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans_lt (hb i j)
  refine ⟨?_, ?_⟩
  · rintro (i | j) (i' | j') h <;> simp only [f, Sum.elim_inl, Sum.elim_inr, one_mul] at h
    · exact congrArg Sum.inl (hC.others_x h)
    · have := hb i j'
      rw [h, add_sub_cancel_left] at this
      exact absurd this (lt_irrefl _)
    · have := hb i' j
      rw [← h, add_sub_cancel_left] at this
      exact absurd this (lt_irrefl _)
    · exact congrArg Sum.inr (hm.injective (add_left_cancel h))
  · rintro (i | j) (i' | j') h <;> simp only [f, Sum.elim_inl, Sum.elim_inr, one_mul] at h ⊢
    · exact h
    · have h₁ := hb i j'
      have h₂ := hlo i j'
      have h₃ := mul_le_mul_of_nonneg_left (neg_abs_le (b j').1.1) hl.1.le
      rcases (hC.centre_x i).lt_or_gt with h₀ | h₀
      · rw [abs_of_neg (sub_neg.2 h₀)] at h₂; linarith
      · rw [abs_of_pos (sub_pos.2 h₀)] at h₁; linarith [le_abs_self (b j').1.1]
    · have h₁ := hb i' j
      have h₂ := hlo i' j
      have h₃ := mul_le_mul_of_nonneg_left (le_abs_self (b j).1.1) hl.1.le
      rcases (hC.centre_x i').lt_or_gt with h₀ | h₀
      · rw [abs_of_neg (sub_neg.2 h₀)] at h₁; linarith [neg_abs_le (b j).1.1]
      · rw [abs_of_pos (sub_pos.2 h₀)] at h₂; linarith
    · linarith [mul_lt_mul_of_pos_left (lt_of_add_lt_add_left h) hl.1]

/-- A drawn cluster whose legs run from left to right has the padded slice as a word. -/
theorem IsDrawn.exists_isWord (hC : C.IsDrawn e) (hb : StrictMono fun j => (C.below j).1.1)
    (ha : StrictMono fun j => (C.above j).1.1) :
    ∃ w, C.IsWord e w ∧ WordIsotopic (levelEnds (belowEnd e g) C.belowLevel)
      (levelEnds (aboveEnd e g) C.aboveLevel) w (C.paddedWord e) := by
  classical
  obtain ⟨l₀, hl₀, hnear⟩ : ∃ l₀ ∈ Ioc (0 : ℝ) 1, ∀ i,
      (∀ j, 4 * (l₀ * ‖(C.below j).1‖) < |(C.others i).1.1 - C.centre.1|) ∧
      ∀ j, 4 * (l₀ * ‖(C.above j).1‖) < |(C.others i).1.1 - C.centre.1| := by
    have key : ∀ i (p : ℝ × ℝ), ∀ᶠ l in nhdsWithin (0 : ℝ) (Ioi 0),
        4 * (l * ‖p‖) < |(C.others i).1.1 - C.centre.1| := fun i p =>
      ((Continuous.tendsto' (by fun_prop) (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds).eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 (hC.centre_x i))))
    exact ((Filter.eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun _ h => h :
      ∀ᶠ l in nhdsWithin (0 : ℝ) (Ioi 0), l ∈ Ioc (0 : ℝ) 1).and
      (Filter.eventually_all.2 fun i => (Filter.eventually_all.2 fun j => key i (C.below j).1).and
        (Filter.eventually_all.2 fun j => key i (C.above j).1))).exists
  let fl : ℝ → ℝ := fun s => 1 - (1 - l₀) * min 1 (3 * s)
  let fμ : ℝ → ℝ := fun s => 1 - max 0 (min 1 (3 * s - 1))
  let fν : ℝ → ℝ := fun s => max 0 (min 1 (3 * s - 2))
  set γ : ℝ → Cluster g ι := fun s => C.straightened e (fl s) (fμ s) (fν s) with hγdef
  have hpar : ∀ s ∈ Icc (0 : ℝ) 1, fl s ∈ Ioc (0 : ℝ) 1 ∧ fμ s ∈ Icc (0 : ℝ) 1 ∧
      fν s ∈ Icc (0 : ℝ) 1 ∧ (fν s = 0 ∨ fμ s = 0) ∧ (fμ s = 1 ∨ fl s = l₀) := by
    intro s hs
    simp only [fl, fμ, fν, mem_Icc, mem_Ioc]
    rcases le_or_gt (3 * s) 1 with h | h
    · rw [min_eq_right h, min_eq_right (by linarith : 3 * s - 1 ≤ 1),
        min_eq_right (by linarith : 3 * s - 2 ≤ 1), max_eq_left (by linarith : 3 * s - 1 ≤ 0),
        max_eq_left (by linarith : 3 * s - 2 ≤ 0)]
      refine ⟨⟨by nlinarith [hl₀.1, hl₀.2, hs.1], by nlinarith [hl₀.1, hl₀.2, hs.1]⟩,
        by norm_num, by norm_num,
        .inl rfl, .inl (by norm_num)⟩
    · rw [min_eq_left h.le]
      refine ⟨⟨by linarith [hl₀.1], by linarith [hl₀.2]⟩, ?_, ?_, ?_, .inr (by ring)⟩
      · exact ⟨by linarith [max_le (zero_le_one (α := ℝ)) (min_le_left 1 (3 * s - 1))],
          by linarith [le_max_left (0 : ℝ) (min 1 (3 * s - 1))]⟩
      · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      · rcases le_or_gt (3 * s) 2 with h' | h'
        · exact .inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
        · exact .inr (by rw [min_eq_left (by linarith), max_eq_right zero_le_one, sub_self])
  have hγ : Continuous γ := by
    simp only [hγdef, straightened, straighten, others, centre, below, above, fl, fμ, fν]
    fun_prop
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid := fun s hs => by
    obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := hpar s hs
    refine hC.isValid_straightened ⟨hb, ha⟩ p₁ p₂ p₃ p₄ (p₅.imp_right fun h => ?_)
    rw [h]; exact hnear
  have h₀ : γ 0 = C := by
    simp [hγdef, fl, fμ, fν, straightened, straighten, others, centre, below, above]
  have p0 : fl 1 = l₀ ∧ fμ 1 = 0 ∧ fν 1 = 1 := by norm_num [fl, fμ, fν]
  have hstd : (γ 1).IsStandard e := by
    have hl := hv 1 (right_mem_Icc.2 zero_le_one)
    simp only [hγdef, p0.1, p0.2.1, p0.2.2] at hl ⊢
    refine ⟨hl, fun i => ?_, ?_, fun j => ?_, fun j => ?_, ?_, ?_⟩
    · simp [straightened, straighten, others, drawnFrame]
    · simp [straightened, centre]
    · simp [straightened, straighten, below, drawnFrame]
    · simp [straightened, straighten, above, drawnFrame]
    · exact hb.const_mul hl₀.1
    · exact ha.const_mul hl₀.1
  have hrev : MapsTo (fun s => (1 : ℝ) - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨_, ⟨γ, hγ.continuousOn, hv, h₀, hstd, rfl⟩, ?_⟩
  have hleft : ∀ {n : ℕ} (f : Fin n → TangleEnd κ) (b : Level (Fin n)), IsLeft f b →
      ∀ s ∈ Icc (0 : ℝ) 1, IsLeft (Sum.elim e f) (Sum.elim (γ s).others fun j =>
        ((γ s).centre + (fl s * (b j).1.1, fl s * fμ s * (b j).1.2),
          straighten (f j) (fμ s) (fν s) (b j).2)) := by
    rintro n f b hf s hs (i | j)
    · exact straighten_left (hpar s hs).2.2.1 (hC.others_left i)
    · exact straighten_left (hpar s hs).2.2.1 (hf j)
  have hB := wordIsotopic_nil_of_x (Coupon := Coupon) (e := belowEnd e g)
    (γ := fun s => (γ s).belowLevel) zero_le_one (r := 0)
    (continuous_belowLevel.comp hγ).continuousOn
    (fun s hs => (hv s hs).isLevel_belowLevel)
    (fun s hs => hleft g.src.get C.below hC.below_left s hs)
    (fun s hs p q hpq => by
      rw [h₀] at hpq
      have h' := (hC.x_order C.below hC.below_x hb (hpar s hs).1).2 p q (by
        rcases p with p | p <;> rcases q with q | q <;>
          simpa [belowLevel] using hpq)
      rcases p with p | p <;> rcases q with q | q <;>
        simpa [belowLevel, hγdef, straightened, others, centre, below] using h')
    (by
      rw [h₀]
      have := (hC.x_order C.below hC.below_x hb ⟨one_pos, le_rfl⟩).1
      intro p q hpq
      refine this ?_
      rcases p with p | p <;> rcases q with q | q <;>
        simpa [belowLevel] using hpq)
  have hA := wordIsotopic_nil_of_x (Coupon := Coupon) (e := aboveEnd e g)
    (γ := fun s => (γ (1 - s)).aboveLevel) zero_le_one (r := 0)
    ((continuous_aboveLevel.comp hγ).comp (continuous_const.sub continuous_id)).continuousOn
    (fun s hs => (hv _ (hrev hs)).isLevel_aboveLevel)
    (fun s hs => hleft g.tgt.get C.above hC.above_left _ (hrev hs))
    (fun s hs p q hpq => by
      have e1 : ∀ r t, ((γ r).aboveLevel t).1.1 = Sum.elim (fun i => (C.others i).1.1)
          (fun j => C.centre.1 + fl r * (C.above j).1.1) t := fun r t => by
        rcases t with t | t <;> simp [aboveLevel, hγdef, straightened, others, centre, above]
      simp only [e1, sub_zero] at hpq ⊢
      have h1 := hC.x_order C.above hC.above_x ha (hpar 1 (right_mem_Icc.2 zero_le_one)).1
      refine (hC.x_order C.above hC.above_x ha (hpar _ (hrev hs)).1).2 p q ?_
      rcases lt_trichotomy (Sum.elim (fun i => (C.others i).1.1)
          (fun j => C.centre.1 + 1 * (C.above j).1.1) p)
          (Sum.elim (fun i => (C.others i).1.1) (fun j => C.centre.1 + 1 * (C.above j).1.1) q)
        with h | h | h
      · exact h
      · exact absurd (h1.1 h ▸ hpq) (lt_irrefl _)
      · exact absurd hpq (h1.2 q p h).not_gt)
    (by
      intro p q hpq
      have h1 := hC.x_order C.above hC.above_x ha (hpar 1 (right_mem_Icc.2 zero_le_one)).1
      have e1 : ∀ r, ((γ (1 - 0)).aboveLevel r).1.1 = Sum.elim (fun i => (C.others i).1.1)
          (fun j => C.centre.1 + fl 1 * (C.above j).1.1) r := fun r => by
        rcases r with r | r <;> simp [aboveLevel, hγdef, straightened, others, centre, above]
      simp only [e1] at hpq
      by_contra hne
      rcases (h1.1.ne hne).lt_or_gt with h | h
      · exact (h1.2 _ _ h).ne hpq
      · exact (h1.2 _ _ h).ne hpq.symm)
  have hpad : (γ 1).paddedWord e = C.paddedWord e := by
    have hl : listing (γ 1).others = listing C.others := listing_congr fun i j => by
      rcases eq_or_ne i j with rfl | hij
      · simp [leftOf]
      · have h' := hC.others_x.ne hij
        simp only [others] at h'
        simp [leftOf, hγdef, straightened, others, h']
    simp only [paddedWord, leftEnds, rightEnds, hl]
    rfl
  simp only [sub_zero, sub_self, h₀] at hA hB
  have key := ((hB.append (.refl hstd.isPath_paddedWord)).append hA)
  simp only [List.nil_append, List.append_nil, hpad] at key ⊢
  exact key

end Cluster

end Canon.Skein.RibbonLevel

end
