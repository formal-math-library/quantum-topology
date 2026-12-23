import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.RootSign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PlanarHalfTurn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The two values of a path on its sides

For a point off a path, the product at the two ends of a square root of the path seen from the
point does not depend on the root; its square is the product of the two ends seen from the point.
At a point of an arc it has a limit from each side, given by the square roots of the secants, and
the limit from the left is carried continuously along the arc.

## Main definitions

* `Canon.StringNet.PlanarWords.rootProduct`: the product at the ends of a square root.
* `Canon.StringNet.PlanarWords.sideValue`: its value on the left side of an arc.

## Main results

* `Canon.StringNet.PlanarWords.IsArc.tendsto_rootProduct_left`: the limit from the left.
-/

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section

namespace Canon.StringNet.PlanarWords

open RootSign

variable {γ γ' : ℝ → ℂ} {a b c : ℝ} {z : ℂ}

open Classical in
/-- The product at the ends of a square root of the path seen from `z`. -/
def rootProduct (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  if h : ∃ ρ, IsRoot (fun t => γ t - z) a b ρ then h.choose a * h.choose b else 0

theorem rootProduct_eq {ρ : ℝ → ℂ} (hρ : IsRoot (fun t => γ t - z) a b ρ) (hab : a ≤ b)
    (hz : ∀ t ∈ Icc a b, γ t ≠ z) : rootProduct γ a b z = ρ a * ρ b := by
  have h : ∃ ρ, IsRoot (fun t => γ t - z) a b ρ := ⟨ρ, hρ⟩
  rw [rootProduct, dif_pos h]
  have h0 : ∀ t ∈ Icc a b, γ t - z ≠ 0 := fun t ht => sub_ne_zero.2 (hz t ht)
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((h.choose_spec.2 a ha).trans (hρ.2 a ha).symm) with e | e
  · rw [h.choose_spec.eqOn hρ hab h0 e ha, h.choose_spec.eqOn hρ hab h0 e hb]
  · have hn : IsRoot (fun t => γ t - z) a b fun t => -ρ t :=
      ⟨hρ.1.neg, fun t ht => by rw [neg_sq, hρ.2 t ht]⟩
    rw [h.choose_spec.eqOn hn hab h0 e ha, h.choose_spec.eqOn hn hab h0 e hb, neg_mul_neg]

theorem exists_root (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hz : ∀ t ∈ Icc a b, γ t ≠ z) : ∃ ρ, IsRoot (fun t => γ t - z) a b ρ := by
  obtain ⟨ρ, hρ, -⟩ := exists_isRoot (γ := fun t => γ t - z) hab (hγ.sub continuousOn_const)
    (fun t ht => sub_ne_zero.2 (hz t ht))
    (w := (γ a - z) ^ (1 / 2 : ℂ))
    (by rw [one_div]; exact Complex.cpow_ofNat_inv_pow _ 2)
  exact ⟨ρ, hρ⟩

theorem rootProduct_sq (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hz : ∀ t ∈ Icc a b, γ t ≠ z) :
    rootProduct γ a b z ^ 2 = (γ a - z) * (γ b - z) := by
  obtain ⟨ρ, hρ⟩ := exists_root hab hγ hz
  rw [rootProduct_eq hρ hab hz, mul_pow, hρ.2 a (left_mem_Icc.2 hab),
    hρ.2 b (right_mem_Icc.2 hab)]

/-- The product is multiplicative under cutting, up to the point of the cut. -/
theorem rootProduct_mul (hab : a ≤ b) (hbc : b ≤ c) (hγ : ContinuousOn γ (Icc a c))
    (hz : ∀ t ∈ Icc a c, γ t ≠ z) :
    rootProduct γ a c z * (γ b - z) = rootProduct γ a b z * rootProduct γ b c z := by
  obtain ⟨ρ, hρ⟩ := exists_root (hab.trans hbc) hγ hz
  have s₁ : Icc a b ⊆ Icc a c := Icc_subset_Icc le_rfl hbc
  have s₂ : Icc b c ⊆ Icc a c := Icc_subset_Icc hab le_rfl
  have h₁ : IsRoot (fun t => γ t - z) a b ρ := ⟨hρ.1.mono s₁, fun t ht => hρ.2 t (s₁ ht)⟩
  have h₂ : IsRoot (fun t => γ t - z) b c ρ := ⟨hρ.1.mono s₂, fun t ht => hρ.2 t (s₂ ht)⟩
  rw [rootProduct_eq hρ (hab.trans hbc) hz, rootProduct_eq h₁ hab fun t ht => hz t (s₁ ht),
    rootProduct_eq h₂ hbc fun t ht => hz t (s₂ ht), show γ b - z = ρ b ^ 2 from
        (hρ.2 b ⟨hab, hbc⟩).symm]
  ring

/-- The product only depends on the path up to an increasing change of parameter. -/
theorem rootProduct_comp {φ : ℝ → ℝ} (hab : a ≤ b) (hφ : ContinuousOn φ (Icc a b))
    (hm : MapsTo φ (Icc a b) (Icc (φ a) (φ b))) (hγ : ContinuousOn γ (Icc (φ a) (φ b)))
    (he : ∀ t ∈ Icc a b, γ' t = γ (φ t)) (hz : ∀ t ∈ Icc (φ a) (φ b), γ t ≠ z) :
    rootProduct γ' a b z = rootProduct γ (φ a) (φ b) z := by
  have hle : φ a ≤ φ b := (hm (left_mem_Icc.2 hab)).2
  obtain ⟨ρ, hρ⟩ := exists_root hle hγ hz
  rw [rootProduct_eq hρ hle hz, rootProduct_eq (ρ := fun t => ρ (φ t))
    ⟨hρ.1.comp hφ hm, fun t ht => by simp only [hρ.2 _ (hm ht), he t ht]⟩ hab
    fun t ht => by rw [he t ht]; exact hz _ (hm ht)]

/-- Reversing the path keeps the product. -/
theorem rootProduct_reverse (hγ : ContinuousOn γ (Icc 0 1)) (hz : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ z) :
    rootProduct (fun t => γ (1 - t)) 0 1 z = rootProduct γ 0 1 z := by
  obtain ⟨ρ, hρ⟩ := exists_root zero_le_one hγ hz
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [rootProduct_eq hρ zero_le_one hz, rootProduct_eq (ρ := fun t => ρ (1 - t))
    ⟨hρ.1.comp (by fun_prop) hm, fun t ht => hρ.2 _ (hm ht)⟩ zero_le_one fun t ht => hz _ (hm ht)]
  simp [mul_comm]

/-- The product is continuous in the point off the path. -/
theorem continuousAt_rootProduct (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hz : ∀ t ∈ Icc a b, γ t ≠ z) : ContinuousAt (rootProduct γ a b) z := by
  obtain ⟨ρ, hρ⟩ := exists_root hab hγ hz
  have hev : ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc a b, (γ t - w) / (γ t - z) ∈ slitPlane := by
    have : ∀ᶠ w in 𝓝 z, ∀ t : Icc a b, (γ t - w) / (γ t - z) ∈ slitPlane := by
      refine (isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_).mono
        fun w hw t => hw t (mem_univ t)
      have hc : ContinuousAt (fun p : ℂ × Icc a b => (γ p.2 - p.1) / (γ p.2 - z)) (z, t) :=
        ((hγ.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p => p.2.2
          ).continuousAt.sub continuous_fst.continuousAt).div
        ((hγ.comp_continuous (continuous_subtype_val.comp continuous_snd) fun p => p.2.2
          ).continuousAt.sub continuousAt_const) (sub_ne_zero.2 (hz t t.2))
      refine hc.preimage_mem_nhds (isOpen_slitPlane.mem_nhds ?_)
      rw [div_self (sub_ne_zero.2 (hz t t.2))]
      exact one_mem_slitPlane
    exact this.mono fun w hw t ht => hw ⟨t, ht⟩
  let q : ℂ → ℂ := fun u => u ^ (1 / 2 : ℂ)
  have hq : ∀ u, q u ^ 2 = u := fun u => by
    simp only [q, one_div]; exact Complex.cpow_ofNat_inv_pow _ 2
  have hqc : ∀ u ∈ slitPlane, ContinuousAt q u := fun u hu => continuousAt_cpow_const hu
  have heq : (fun w => ρ a * q ((γ a - w) / (γ a - z)) * (ρ b * q ((γ b - w) / (γ b - z))))
      =ᶠ[𝓝 z] rootProduct γ a b := by
    filter_upwards [hev] with w hw
    have hne : ∀ t ∈ Icc a b, γ t ≠ w := fun t ht e => by
      have := hw t ht
      rw [e, sub_self, zero_div] at this
      exact slitPlane_ne_zero this rfl
    refine (rootProduct_eq (ρ := fun t => ρ t * q ((γ t - w) / (γ t - z))) ⟨?_, fun t ht => ?_⟩
      hab hne).symm
    · refine hρ.1.mul fun t ht => ?_
      exact ContinuousAt.comp_continuousWithinAt (f := fun t => (γ t - w) / (γ t - z))
        (hqc _ (hw t ht))
        (((hγ t ht).sub continuousWithinAt_const).div ((hγ t ht).sub continuousWithinAt_const)
          (sub_ne_zero.2 (hz t ht)))
    · rw [mul_pow, hρ.2 t ht, hq, mul_div_cancel₀ _ (sub_ne_zero.2 (hz t ht))]
  have h1 : ∀ t ∈ Icc a b, ContinuousAt (fun w => ρ t * q ((γ t - w) / (γ t - z))) z :=
    fun t ht => continuousAt_const.mul <| ContinuousAt.comp (hqc _ (by
      rw [div_self (sub_ne_zero.2 (hz t ht))]; exact one_mem_slitPlane))
      ((continuousAt_const.sub continuousAt_id).div_const _)
  exact ((h1 a (left_mem_Icc.2 hab)).mul (h1 b (right_mem_Icc.2 hab))).congr heq

/-- A path in `[0, 1]` that meets itself at most at its two ends. -/
structure IsArc (γ : ℝ → ℂ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn γ (Icc 0 1)
  /-- Only the two ends may agree. -/
  ne : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → 0 < s ∨ t < 1 → γ s ≠ γ t

theorem IsArc.reverse (h : IsArc γ) : IsArc fun t => γ (1 - t) where
  continuousOn := h.continuousOn.comp (by fun_prop) fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  ne s t hs hst ht hor := (h.ne (1 - t) (1 - s) (by linarith) (by linarith) (by linarith)
    (hor.elim (fun h => .inr (by linarith)) fun h => .inl (by linarith))).symm

/-- The pairs of parameters with a secant. -/
def secantPairs (γ : ℝ → ℂ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ γ p.1 ≠ γ p.2}

theorem IsArc.mem_secantPairs (h : IsArc γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hor : 0 < s ∨ t < 1) : (s, t) ∈ secantPairs γ :=
  ⟨hs, hst, ht, h.ne s t hs hst ht hor⟩

/-- The secants of an arc have a continuous square root. -/
theorem IsArc.exists_secantRoot (h : IsArc γ) :
    ∃ R : ℝ × ℝ → ℂ, ContinuousOn R (secantPairs γ) ∧
      ∀ p ∈ secantPairs γ, R p ^ 2 = γ p.2 - γ p.1 := by
  set M : ℝ := if γ 0 = γ 1 then 1 else 2
  -- the length clamped, and the middle clamped to fit
  let d : ℝ × ℝ → ℝ := fun x => min x.2 1
  let m : ℝ × ℝ → ℝ := fun x => max (d x / 2) (min x.1 (1 - d x / 2))
  let g : ℝ × ℝ → ℂ := fun x => γ (m x + d x / 2) - γ (m x - d x / 2)
  have hd : ∀ x : ℝ × ℝ, x.2 ∈ Ioo 0 M → 0 < d x ∧ d x ≤ 1 ∧ d x / 2 ≤ m x ∧ m x ≤ 1 - d x / 2 :=
    fun x hx => ⟨lt_min hx.1 one_pos, min_le_right _ _, le_max_left _ _,
      max_le (by linarith [min_le_right x.2 1]) (min_le_right _ _)⟩
  have hU : IsOpen ((univ : Set ℝ) ×ˢ Ioo 0 M) := isOpen_univ.prod isOpen_Ioo
  have hg : ContinuousOn g ((univ : Set ℝ) ×ˢ Ioo 0 M) := by
    refine (h.continuousOn.comp (by fun_prop) fun x hx => ?_).sub
      (h.continuousOn.comp (by fun_prop) fun x hx => ?_) <;>
      obtain ⟨h1, h2, h3, h4⟩ := hd x hx.2 <;> constructor <;> linarith
  have hM : 0 < M := by simp only [M]; split_ifs <;> norm_num
  obtain ⟨L, hL, hL'⟩ := exists_log hU (convex_univ.prod (convex_Ioo _ _))
    ⟨(0, M / 2), trivial, by linarith, by linarith⟩ hg fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hd x hx.2
    refine sub_ne_zero.2 fun e => ?_
    by_cases h5 : 0 < m x - d x / 2 ∨ m x + d x / 2 < 1
    · exact h.ne _ _ (by linarith) (by linarith) (by linarith) h5 e.symm
    · push Not at h5
      have e0 : m x - d x / 2 = 0 := le_antisymm h5.1 (by linarith)
      have e1 : m x + d x / 2 = 1 := le_antisymm (by linarith) h5.2
      rw [e0, e1] at e
      have hd1 : d x = 1 := by linarith
      have : M = 1 := by simp only [M, if_pos e.symm]
      have h6 := hx.2.2
      rw [this] at h6
      simp only [d, min_eq_left h6.le] at hd1
      linarith
  refine ⟨fun p => Complex.exp (L ((p.1 + p.2) / 2, p.2 - p.1) / 2), ?_, ?_⟩
  · refine (hL.comp (by fun_prop) fun p hp => ⟨trivial, sub_pos.2 hp.2.1, ?_⟩).div_const _ |>.cexp
    simp only [M]
    split_ifs with e
    · by_contra hlt
      have h1 : p.1 = 0 := by linarith [hp.1, hp.2.2.1]
      have h2 : p.2 = 1 := by linarith [hp.2.2.1]
      exact hp.2.2.2 (by rw [h1, h2, e])
    · linarith [hp.1, hp.2.2.1]
  · intro p hp
    have hmem : ((p.1 + p.2) / 2, p.2 - p.1) ∈ (univ : Set ℝ) ×ˢ Ioo 0 M := by
      refine ⟨trivial, sub_pos.2 hp.2.1, ?_⟩
      simp only [M]
      split_ifs with e
      · by_contra hlt
        have h1 : p.1 = 0 := by linarith [hp.1, hp.2.2.1]
        have h2 : p.2 = 1 := by linarith [hp.2.2.1]
        exact hp.2.2.2 (by rw [h1, h2, e])
      · linarith [hp.1, hp.2.2.1]
    rw [← Complex.exp_nat_mul]
    norm_num
    rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), hL' _ hmem]
    obtain ⟨h1, h2, h3, -⟩ := hp
    have hdx : d ((p.1 + p.2) / 2, p.2 - p.1) = p.2 - p.1 := min_eq_left (by linarith)
    have hmx : m ((p.1 + p.2) / 2, p.2 - p.1) = (p.1 + p.2) / 2 := by
      simp only [m, hdx]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    simp only [g, hdx, hmx]
    ring_nf

open Classical in
/-- A square root of the secants. -/
def secantRoot (γ : ℝ → ℂ) : ℝ × ℝ → ℂ :=
  if h : ∃ R : ℝ × ℝ → ℂ, ContinuousOn R (secantPairs γ) ∧
      ∀ p ∈ secantPairs γ, R p ^ 2 = γ p.2 - γ p.1 then h.choose else 0

theorem IsArc.secantRoot_spec (h : IsArc γ) :
    ContinuousOn (secantRoot γ) (secantPairs γ) ∧
      ∀ p ∈ secantPairs γ, secantRoot γ p ^ 2 = γ p.2 - γ p.1 := by
  rw [secantRoot, dif_pos h.exists_secantRoot]
  exact h.exists_secantRoot.choose_spec

theorem IsArc.secantRoot_ne_zero (h : IsArc γ) {p : ℝ × ℝ} (hp : p ∈ secantPairs γ) :
    secantRoot γ p ≠ 0 := fun e => hp.2.2.2 (by
  have := h.secantRoot_spec.2 p hp
  rw [e, zero_pow two_ne_zero] at this
  exact (sub_eq_zero.1 this.symm).symm)

/-- The value of the product on the left side of an arc, at the parameter `s`. -/
def sideValue (γ : ℝ → ℂ) (s : ℝ) : ℂ :=
  -I * (secantRoot γ (0, s) * secantRoot γ (s, 1))

theorem IsArc.sideValue_sq (h : IsArc γ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    sideValue γ s ^ 2 = (γ 0 - γ s) * (γ 1 - γ s) := by
  have h0 := h.secantRoot_spec.2 _ (h.mem_secantPairs le_rfl hs.1 hs.2.le (.inr hs.2))
  have h1 := h.secantRoot_spec.2 _ (h.mem_secantPairs hs.1.le hs.2 le_rfl (.inl hs.1))
  rw [sideValue, mul_pow, mul_pow, h0, h1, neg_sq, I_sq]
  ring

theorem IsArc.continuousOn_sideValue (h : IsArc γ) : ContinuousOn (sideValue γ) (Ioo 0 1) := by
  unfold sideValue
  refine continuousOn_const.mul ((h.secantRoot_spec.1.comp (by fun_prop) fun s hs => ?_).mul
    (h.secantRoot_spec.1.comp (by fun_prop) fun s hs => ?_))
  · exact h.mem_secantPairs le_rfl hs.1 hs.2.le (.inr hs.2)
  · exact h.mem_secantPairs hs.1.le hs.2 le_rfl (.inl hs.1)

/-- The left side of the reversed arc is the right side. -/
theorem IsArc.sideValue_reverse (h : IsArc γ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    sideValue (fun t => γ (1 - t)) (1 - s) = -sideValue γ s := by
  set T : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ (0 < p.1 ∨ p.2 < 1)}
  have hsub : T ⊆ secantPairs (fun t => γ (1 - t)) := fun p hp =>
    h.reverse.mem_secantPairs hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hflip : MapsTo (fun p : ℝ × ℝ => (1 - p.2, 1 - p.1)) T (secantPairs γ) := fun p hp =>
    h.mem_secantPairs (by linarith [hp.2.2.1]) (by linarith [hp.2.1]) (by linarith [hp.1])
      (hp.2.2.2.elim (fun h => .inr (by linarith)) fun h => .inl (by linarith))
  have hconv : IsPreconnected T := by
    refine (show Convex ℝ T from ?_).isPreconnected
    rintro p ⟨p0, p1, p2, p3⟩ q ⟨q0, q1, q2, q3⟩ α β hα hβ hαβ
    simp only [T, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · rcases hα.lt_or_eq with ha | rfl
      · nlinarith
      · obtain rfl : β = 1 := by linarith
        simpa using q1
    · nlinarith
    · by_contra hc
      push Not at hc
      rcases hα.lt_or_eq with ha | rfl
      · rcases p3 with p3 | p3
        · nlinarith [hc.1]
        · nlinarith [hc.2]
      · obtain rfl : β = 1 := by linarith
        rcases q3 with q3 | q3
        · linarith [hc.1]
        · linarith [hc.2]
  have hrel := hconv.eq_or_eq_neg_of_sq_eq
    (f := secantRoot fun t => γ (1 - t)) (g := fun p => I * secantRoot γ (1 - p.2, 1 - p.1))
    (h.reverse.secantRoot_spec.1.mono hsub)
    (continuousOn_const.mul (h.secantRoot_spec.1.comp (by fun_prop) hflip))
    (fun p hp => by
      simp only [Pi.pow_apply]
      rw [h.reverse.secantRoot_spec.2 p (hsub hp), mul_pow, I_sq,
        h.secantRoot_spec.2 _ (hflip hp)]
      ring)
    (fun {p} hp => mul_ne_zero I_ne_zero (h.secantRoot_ne_zero (hflip hp)))
  have m0 : ((0 : ℝ), 1 - s) ∈ T :=
      ⟨le_rfl, by linarith [hs.2], by linarith [hs.1], .inr (by linarith [hs.1])⟩
  have m1 : ((1 - s : ℝ), (1 : ℝ)) ∈ T :=
    ⟨by linarith [hs.2], by linarith [hs.1], le_rfl, .inl (by linarith [hs.2])⟩
  unfold sideValue
  rcases hrel with e | e <;>
    rw [e m0, e m1] <;> simp only [Pi.neg_apply, sub_sub_cancel, sub_zero, sub_self] <;>
      linear_combination (norm := ring_nf) (-I * (secantRoot γ (0, s) * secantRoot γ (s, 1))) * I_sq

/-- Beside an arc which an orientation-preserving embedding carries straight, the product tends
to the value on the left. -/
theorem IsArc.tendsto_rootProduct_left (h : IsArc γ) {g : ℂ → ℂ} {φ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn g (closedBall 0 R)) (hi : InjOn g (closedBall 0 R))
    (ho : IsPlaneOrientationPreservingAt g 0) (hφc : ContinuousOn φ (Icc (-R) R))
    (hφm : StrictMonoOn φ (Icc (-R) R)) (hφ : MapsTo φ (Icc (-R) R) (Icc 0 1))
    (he : ∀ x ∈ Icc (-R) R, γ (φ x) = g x)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ η : ℝ, 0 < η → η ≤ R → γ t ≠ g (η * I)) :
    Tendsto (fun η : ℝ => rootProduct γ 0 1 (g (η * I))) (𝓝[>] 0) (𝓝 (sideValue γ (φ 0))) := by
  obtain ⟨r, hr, hrR, L, hL, hexp, hhalf⟩ := exists_secantLog hR hc hi ho
  set a := φ (-r) with ha
  set b := φ r with hb
  set s := φ 0 with hs
  have mN : -r ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have m₀ : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have mP : r ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have has : a < s := hφm mN m₀ (by linarith)
  have hsb : s < b := hφm m₀ mP hr
  have ha0 : 0 ≤ a := (hφ mN).1
  have hb1 : b ≤ 1 := (hφ mP).2
  have hg0 : γ s = g 0 := by simpa [hs] using he 0 m₀
  obtain ⟨hRc, hR2⟩ := h.secantRoot_spec
  -- the outer pieces
  have hleft : ∀ t ∈ Icc (0 : ℝ) a, (t, s) ∈ secantPairs γ := fun t ht =>
    h.mem_secantPairs ht.1 (ht.2.trans_lt has) (hsb.le.trans hb1)
      (.inr (hsb.trans_le hb1))
  have hright : ∀ t ∈ Icc b 1, (s, t) ∈ secantPairs γ := fun t ht =>
    h.mem_secantPairs (ha0.trans has.le) (hsb.trans_le ht.1) ht.2
      (.inl (lt_of_le_of_lt ha0 has))
  have hne : ∀ t ∈ Icc (0 : ℝ) a ∪ Icc b 1, γ t ≠ g 0 := fun t ht e => by
    rcases ht with ht | ht
    · exact (hleft t ht).2.2.2 (e.trans hg0.symm)
    · exact (hright t ht).2.2.2 (hg0.trans e.symm)
  have hcl : ContinuousOn γ (Icc 0 a) := h.continuousOn.mono (Icc_subset_Icc le_rfl (by linarith))
  have hcr : ContinuousOn γ (Icc b 1) := h.continuousOn.mono (Icc_subset_Icc (by linarith) le_rfl)
  have el : rootProduct γ 0 a (g 0) = I * secantRoot γ (0, s) * (I * secantRoot γ (a, s)) :=
    rootProduct_eq (ρ := fun t => I * secantRoot γ (t, s))
      ⟨continuousOn_const.mul (hRc.comp (by fun_prop) hleft), fun t ht => by
        rw [mul_pow, I_sq, hR2 _ (hleft t ht), hg0]; ring⟩ ha0 fun t ht => hne t (.inl ht)
  have er : rootProduct γ b 1 (g 0) = secantRoot γ (s, b) * secantRoot γ (s, 1) :=
    rootProduct_eq (ρ := fun t => secantRoot γ (s, t))
      ⟨hRc.comp (by fun_prop) hright, fun t ht => by
        rw [hR2 _ (hright t ht), hg0]⟩ hb1 fun t ht => hne t (.inr ht)
  have hgz : Tendsto (fun η : ℝ => g (η * I)) (𝓝[>] 0) (𝓝 (g 0)) := by
    have h1 : Tendsto (fun η : ℝ => (η : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => (η : ℂ) * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hc.continuousAt (closedBall_mem_nhds _ hR)).tendsto.comp h1
  have tl := ((continuousAt_rootProduct ha0 hcl fun t ht => hne t (.inl ht)).tendsto.comp hgz)
  have tr := ((continuousAt_rootProduct hb1 hcr fun t ht => hne t (.inr ht)).tendsto.comp hgz)
  rw [el] at tl
  rw [er] at tr
  -- the middle piece
  let pt : ℝ → ℝ → ℝ × ℝ × ℂ := fun η x =>
    (√(x ^ 2 + η ^ 2), 3 * π / 2 + Real.arctan (x / η), η * I)
  have hpt : ∀ η ∈ Ioo 0 r, ∀ x ∈ Icc (-r) r,
      pt η x ∈ secantDomain r ∧ polarPoint (pt η x) = x := fun η hη x hx => by
    have h2 : x ^ 2 + η ^ 2 < (3 * r) ^ 2 := by nlinarith [hη.1, hη.2, hx.1, hx.2]
    refine ⟨⟨⟨Real.sqrt_pos.2 (by nlinarith [hη.1]),
      (Real.sqrt_lt' (by linarith)).2 h2⟩, trivial, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff]
      simp [pt, abs_of_pos hη.1]
      linarith [hη.2]
    · simp only [pt, polarPoint]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hsq : √(x ^ 2 + η ^ 2) = η * √(1 + (x / η) ^ 2) := by
        rw [show x ^ 2 + η ^ 2 = η ^ 2 * (1 + (x / η) ^ 2) by field_simp [hη.1.ne']; ring,
          Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη.1.le]
      have hne' : √(1 + (x / η) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hcos : Real.cos (3 * π / 2 + Real.arctan (x / η)) = Real.sin (Real.arctan (x / η)) := by
        rw [show 3 * π / 2 + Real.arctan (x / η) =
          Real.arctan (x / η) - π / 2 + 2 * π by ring, Real.cos_add_two_pi, Real.cos_sub_pi_div_two]
      have hsin : Real.sin (3 * π / 2 + Real.arctan (x / η)) = -Real.cos (Real.arctan (x / η)) := by
        rw [show 3 * π / 2 + Real.arctan (x / η) =
          Real.arctan (x / η) - π / 2 + 2 * π by ring, Real.sin_add_two_pi, Real.sin_sub_pi_div_two]
      rw [hcos, hsin, Real.sin_arctan, Real.cos_arctan, hsq]
      generalize √(1 + (x / η) ^ 2) = S at hne' ⊢
      apply Complex.ext
      · simp
        field_simp [hη.1.ne', hne']
      · simp
        field_simp [hη.1.ne', hne']
        ring
  have hmid : ∀ η ∈ Ioo 0 r, rootProduct γ a b (g (η * I)) =
      Complex.exp (L (pt η (-r)) / 2) * Complex.exp (L (pt η r) / 2) := fun η hη => by
    have hsub : Icc (-r) r ⊆ Icc (-R) R := Icc_subset_Icc (by linarith) (by linarith)
    have hmaps : MapsTo φ (Icc (-r) r) (Icc a b) := fun x hx =>
      ⟨hφm.monotoneOn mN (hsub hx) hx.1, hφm.monotoneOn (hsub hx) mP hx.2⟩
    have hcab : ContinuousOn γ (Icc a b) := h.continuousOn.mono (Icc_subset_Icc ha0 hb1)
    have hoff' : ∀ t ∈ Icc a b, γ t ≠ g (η * I) := fun t ht =>
      hoff t ⟨ha0.trans ht.1, ht.2.trans hb1⟩ η hη.1 (by linarith [hη.2])
    rw [← rootProduct_comp (γ' := fun x => g x) (by linarith : -r ≤ r) (hφc.mono hsub) hmaps hcab
      (fun x hx => (he x (hsub hx)).symm) hoff']
    refine rootProduct_eq (ρ := fun x => Complex.exp (L (pt η x) / 2)) ⟨?_, fun x hx => ?_⟩
      (by linarith) fun x hx => by
        show g x ≠ _
        rw [← he x (hsub hx)]; exact hoff' _ (hmaps hx)
    · refine (((hL.comp ?_ fun x hx => (hpt η hη x hx).1)).div_const _).cexp
      simp only [pt]
      fun_prop
    · rw [← Complex.exp_nat_mul]
      norm_num
      rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), hexp _ (hpt η hη x hx).1]
      simp only [secant, (hpt η hη x hx).2]
      rfl
  have hlim : ∀ x θ : ℝ, |x| = r → Tendsto (fun η : ℝ => 3 * π / 2 + Real.arctan (x / η))
      (𝓝[>] 0) (𝓝 θ) →
      Tendsto (fun η : ℝ => Complex.exp (L (pt η x) / 2)) (𝓝[>] 0)
        (𝓝 (Complex.exp (L (r, θ, 0) / 2))) := fun x θ hx hθ => by
    have hmem : (r, θ, (0 : ℂ)) ∈ secantDomain r :=
      ⟨⟨hr, by linarith⟩, trivial, mem_ball_self (by linarith)⟩
    have hLc : ContinuousAt (fun p => Complex.exp (L p / 2)) (r, θ, (0 : ℂ)) :=
      ((hL.continuousAt ((isOpen_Ioo.prod (isOpen_univ.prod isOpen_ball)).mem_nhds hmem)
        ).div_const _).cexp
    refine hLc.tendsto.comp (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds hθ ?_))
    · have : Continuous fun η : ℝ => √(x ^ 2 + η ^ 2) := by fun_prop
      have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, hx] at h
    · have : Continuous fun η : ℝ => (η : ℂ) * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun η : ℝ => r / η) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hr
  have tP := hlim r (2 * π) (abs_of_pos hr) (by
    have := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv).const_add
      (3 * π / 2)
    rwa [show 3 * π / 2 + π / 2 = 2 * π by ring] at this)
  have tN := hlim (-r) π (by simp [abs_of_pos hr]) (by
    have := ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_neg_atTop_atBot.comp hdiv)).const_add (3 * π / 2)
    rw [show 3 * π / 2 + -(π / 2) = π by ring] at this
    simpa [Function.comp_def, neg_div] using this)
  -- the logarithm at the two ends in terms of secants ahead
  have hLπ : L (r, π, 0) = L (r, 0, -(r : ℂ)) + π * I := by
    have := hhalf 0 (-(r : ℂ)) (by simp [abs_of_pos hr]; linarith)
    simpa [polarPoint] using this
  have hL2π : L (r, 2 * π, 0) = L (r, 0, 0) + 2 * (π * I) := by
    have h1 := hhalf π (r : ℂ) (by simp [abs_of_pos hr]; linarith)
    have h2 := hhalf 0 0 (mem_ball_self (by linarith))
    simp [polarPoint, Complex.exp_pi_mul_I] at h1 h2
    rw [show π + π = 2 * π by ring] at h1
    linear_combination h1 + h2
  -- which agree with the square roots of the secants
  have hsec : Complex.exp (L (r, 0, -(r : ℂ)) / 2) * Complex.exp (L (r, 0, 0) / 2) =
      secantRoot γ (a, s) * secantRoot γ (s, b) := by
    have hsub : ∀ w ∈ Icc (-r) 0, (w ∈ Icc (-R) R) ∧ (w + r ∈ Icc (-R) R) := fun w hw =>
      ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
    have hpair : MapsTo (fun w => (φ w, φ (w + r))) (Icc (-r) 0) (secantPairs γ) := fun w hw => by
      refine h.mem_secantPairs (hφ (hsub w hw).1).1 (hφm (hsub w hw).1 (hsub w hw).2 (by linarith))
        (hφ (hsub w hw).2).2 ?_
      rcases eq_or_lt_of_le hw.1 with e | e
      · refine .inr (lt_of_lt_of_le (hφm (hsub w hw).2 mP (by linarith)) hb1)
      · exact .inl (lt_of_le_of_lt ha0 (hφm mN (hsub w hw).1 e))
    have hdom : MapsTo (fun w : ℝ => (r, (0 : ℝ), (w : ℂ))) (Icc (-r) 0) (secantDomain r) :=
      fun w hw => ⟨⟨hr, by linarith⟩, trivial, by
        simp only [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonpos hw.2]; linarith [hw.1]⟩
    have hcφ : ContinuousOn (fun w => (φ w, φ (w + r))) (Icc (-r) 0) :=
      (hφc.mono fun w hw => (hsub w hw).1).prodMk
        (hφc.comp (by fun_prop) fun w hw => (hsub w hw).2)
    have hrel := isPreconnected_Icc.eq_or_eq_neg_of_sq_eq
      (f := fun w : ℝ => Complex.exp (L (r, 0, (w : ℂ)) / 2))
      (g := fun w : ℝ => secantRoot γ (φ w, φ (w + r)))
      ((hL.comp (by fun_prop) hdom).div_const _).cexp (hRc.comp hcφ hpair)
      (fun w hw => by
        simp only [Pi.pow_apply]
        rw [← Complex.exp_nat_mul, hR2 _ (hpair hw), he _ (hsub w hw).2, he _ (hsub w hw).1]
        norm_num
        rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), hexp _ (hdom hw)]
        simp [secant, polarPoint])
      (fun {w} hw => h.secantRoot_ne_zero (hpair hw))
    have m1 : (-r) ∈ Icc (-r) 0 := ⟨le_rfl, by linarith⟩
    have m2 : (0 : ℝ) ∈ Icc (-r) 0 := ⟨by linarith, le_rfl⟩
    rcases hrel with e | e <;>
    · have e1 := e m1
      have e2 := e m2
      simp at e1 e2
      rw [e1, e2]
      all_goals simp [← hs, ← hb, ← ha]
  have hden : Tendsto (fun η : ℝ => (γ a - g (η * I)) * (γ b - g (η * I))) (𝓝[>] 0)
      (𝓝 ((γ a - γ s) * (γ b - γ s))) := by
    rw [hg0]; exact (tendsto_const_nhds.sub hgz).mul (tendsto_const_nhds.sub hgz)
  have hSa := hR2 _ (hleft a ⟨ha0, le_rfl⟩)
  have hSb := hR2 _ (hright b ⟨le_rfl, hb1⟩)
  have hnz : (γ a - γ s) * (γ b - γ s) ≠ 0 := by
    rw [hg0]
    exact mul_ne_zero (sub_ne_zero.2 (hne a (.inl ⟨ha0, le_rfl⟩)))
      (sub_ne_zero.2 (hne b (.inr ⟨le_rfl, hb1⟩)))
  have hall := ((tl.mul (tN.mul tP)).mul tr).div hden hnz
  have hval : I * secantRoot γ (0, s) * (I * secantRoot γ (a, s)) *
      (Complex.exp (L (r, π, 0) / 2) * Complex.exp (L (r, 2 * π, 0) / 2)) *
      (secantRoot γ (s, b) * secantRoot γ (s, 1)) / ((γ a - γ s) * (γ b - γ s)) =
      sideValue γ s := by
    rw [hLπ, hL2π, add_div, add_div, Complex.exp_add, Complex.exp_add,
      mul_div_cancel_left₀ _ (two_ne_zero' ℂ), Complex.exp_pi_mul_I,
      show (π : ℂ) * I / 2 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I, sideValue,
      div_eq_iff hnz]
    linear_combination (-I ^ 3 * secantRoot γ (0, s) * secantRoot γ (a, s) * secantRoot γ (s, b) *
      secantRoot γ (s, 1)) * hsec +
      (I * secantRoot γ (0, s) * secantRoot γ (s, 1) * secantRoot γ (a, s) ^ 2) * hSb +
      (I * secantRoot γ (0, s) * secantRoot γ (s, 1) * (γ b - γ s)) * hSa +
      (-I * secantRoot γ (0, s) * secantRoot γ (s, 1) * secantRoot γ (a, s) ^ 2 *
        secantRoot γ (s, b) ^ 2) * I_sq
  rw [hval] at hall
  refine hall.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ g (η * I) := fun t ht =>
    hoff t ht η hη.1 (by linarith [hη.2])
  have hab' : a ≤ b := (has.trans hsb).le
  have e1 := rootProduct_mul ha0 (hab'.trans hb1) h.continuousOn hz
  have e2 := rootProduct_mul hab' hb1 (h.continuousOn.mono (Icc_subset_Icc ha0 le_rfl))
    fun t ht => hz t ⟨ha0.trans ht.1, ht.2⟩
  simp only [Pi.div_apply, Function.comp_apply]
  rw [← hmid η hη, div_eq_iff (mul_ne_zero (sub_ne_zero.2 (hz a ⟨ha0, hab'.trans hb1⟩))
    (sub_ne_zero.2 (hz b ⟨ha0.trans hab', hb1⟩)))]
  linear_combination -(γ b - g (η * I)) * e1 - rootProduct γ 0 a (g (η * I)) * e2

end Canon.StringNet.PlanarWords
