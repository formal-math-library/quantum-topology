import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.UniformSpace.Uniformizable

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Cut

/-- If `(v * ·).re ≤ t` on `J`, then `(v * ·).re < t` on `ins J`. -/
theorem re_lt_of_mem_ins {J : Set ℂ} {v : ℂ} {t : ℝ} (hv : ‖v‖ = 1)
    (hJ : ∀ w ∈ J, (v * w).re ≤ t) {z : ℂ} (hz : z ∈ ins J) : (v * z).re < t := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨hzJ, hb⟩ := hz
  have hvv : v * (starRingEnd ℂ) v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]; simp
  let g : ℝ → ℂ := fun x => z + (x : ℂ) * (starRingEnd ℂ) v
  have hg : Continuous g := by fun_prop
  have hre : ∀ x : ℝ, (v * g x).re = (v * z).re + x := by
    intro x
    have : v * g x = v * z + (x : ℂ) * (v * (starRingEnd ℂ) v) := by simp only [g]; ring
    rw [this, hvv]; simp
  have hR : g '' Ici 0 ⊆ Jᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxJ
    rcases (mem_Ici.1 hx).eq_or_lt with h0 | hpos
    · subst h0; exact hzJ (by simpa [g] using hxJ)
    · have := hJ _ hxJ; rw [hre] at this; linarith
  have hconn : IsPreconnected (g '' Ici 0) :=
    (isPreconnected_Ici).image _ hg.continuousOn
  have hsub : g '' Ici 0 ⊆ connectedComponentIn Jᶜ z :=
    hconn.subset_connectedComponentIn ⟨0, mem_Ici.2 le_rfl, by simp [g]⟩ hR
  obtain ⟨r, hr⟩ := (hb.subset hsub).subset_closedBall z
  have hmem : g (|r| + 1) ∈ closedBall z r := hr ⟨_, mem_Ici.2 (by positivity), rfl⟩
  rw [mem_closedBall, dist_eq_norm] at hmem
  have : ‖g (|r| + 1) - z‖ = |r| + 1 := by
    simp only [g, add_sub_cancel_left, norm_mul, Complex.norm_conj, hv, mul_one]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [this] at hmem
  linarith [le_abs_self r]

/-- A curve contained in the strip `|f| ≤ δ` has its inside in the open strip. -/
theorem abs_lt_of_mem_ins {J : Set ℂ} {u : ℂ} {c δ : ℝ} (hu : ‖u‖ = 1)
    (hJ : ∀ w ∈ J, |(u * w).re + c| ≤ δ) {z : ℂ} (hz : z ∈ ins J) :
    |(u * z).re + c| < δ := by
  have h1 := re_lt_of_mem_ins (t := δ - c) hu
    (fun w hw => by have := (abs_le.1 (hJ w hw)).2; linarith) hz
  have h2 := re_lt_of_mem_ins (v := -u) (t := δ + c) (by rw [norm_neg, hu])
    (fun w hw => by
      have := (abs_le.1 (hJ w hw)).1; simp only [neg_mul, Complex.neg_re]; linarith) hz
  simp only [neg_mul, Complex.neg_re] at h2
  rw [abs_lt]; constructor <;> linarith

/-- Two disjoint subsets of a finite set minus one of its elements have smaller total size. -/
theorem ncard_add_lt {S S₁ S₂ : Set (Set ℂ)} {P : Set ℂ} (hS : S.Finite) (hP : P ∈ S)
    (h₁ : S₁ ⊆ S \ {P}) (h₂ : S₂ ⊆ S \ {P}) (hd : Disjoint S₁ S₂) :
    S₁.ncard + S₂.ncard < S.ncard := by
  have hf : (S \ {P}).Finite := hS.sdiff
  rw [← ncard_union_eq hd (hf.subset h₁) (hf.subset h₂)]
  calc (S₁ ∪ S₂).ncard ≤ (S \ {P}).ncard := ncard_le_ncard (union_subset h₁ h₂) hf
    _ < S.ncard := ncard_sdiff_singleton_lt_of_mem hP hS

theorem isArc_segment {a b : ℂ} (h : a ≠ b) : IsArc (segment ℝ a b) a b := by
  have hd : b - a ≠ 0 := sub_ne_zero.2 h.symm
  refine ⟨fun t => a + (t : ℝ) • (b - a), by fun_prop, ?_, ?_, by simp, by simp⟩
  · intro s t hst
    exact Subtype.ext (smul_left_injective ℝ hd (add_left_cancel hst))
  · rw [segment_eq_image']
    ext z; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩

theorem ins_subset_ball {J : Set ℂ} {R : ℝ} (hJ : ∀ w ∈ J, ‖w‖ ≤ R) : ins J ⊆ ball 0 R := by
  intro z hz
  rw [mem_ball_zero_iff]
  by_cases h0 : z = 0
  · subst h0
    have := re_lt_of_mem_ins (v := 1) (t := R) (by simp)
      (fun w hw => by simpa using (Complex.re_le_norm w).trans (hJ w hw)) hz
    simpa using this
  · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set v : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ) with hvdef
    have hv : ‖v‖ = 1 := by
      rw [hvdef, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_norm, div_self hzn]
    have hvz : v * z = (‖z‖ : ℂ) := by
      rw [hvdef, div_mul_eq_mul_div, Complex.conj_mul']
      have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hzn
      field_simp
    have := re_lt_of_mem_ins hv (t := R)
      (fun w hw => (Complex.re_le_norm _).trans (by rw [norm_mul, hv, one_mul]; exact hJ w hw))
      hz
    rwa [hvz, Complex.ofReal_re] at this

/-- Every point of `ℓ ∩ ins J` lies on the open part of a chord. -/
theorem exists_chord (hjct : JCT) {J : Set ℂ} (hJ : IsJordan J) {u : ℂ} {c : ℝ}
    (hu : ‖u‖ = 1) {x : ℂ} (hx : x ∈ ins J) (hfx : (u * x).re + c = 0) :
    ∃ a b, IsCrosscut J (segment ℝ a b) a b ∧ (u * a).re + c = 0 ∧ (u * b).re + c = 0 ∧
      x ∈ openSegment ℝ a b := by
  obtain ⟨hopen, -, -, hfr, -⟩ := hjct J hJ
  obtain ⟨γ, hγc, -, hγr⟩ := hJ
  have hJc : IsCompact J := hγr ▸ isCompact_range hγc
  obtain ⟨R, hR⟩ := hJc.isBounded.exists_norm_le
  have hins := ins_subset_ball hR
  set d : ℂ := Complex.I * (starRingEnd ℂ) u with hddef
  have hd : ‖d‖ = 1 := by rw [hddef, norm_mul, Complex.norm_conj, hu]; simp
  have hud : u * d = Complex.I := by
    rw [hddef, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  set g : ℝ → ℂ := fun s => x + (s : ℂ) * d with hgdef
  have hg : Continuous g := by fun_prop
  have hfg : ∀ s, (u * g s).re + c = 0 := by
    intro s
    have : u * g s = u * x + (s : ℂ) * (u * d) := by rw [hgdef]; ring
    rw [this, hud]; simpa using hfx
  have hnorm : ∀ s t, ‖g s - g t‖ = |s - t| := by
    intro s t
    have : g s - g t = ((s - t : ℝ) : ℂ) * d := by rw [hgdef]; push_cast; ring
    rw [this, norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hg0 : g 0 = x := by simp [hgdef]
  set U := g ⁻¹' ins J with hUdef
  have hU : IsOpen U := hopen.preimage hg
  set C := connectedComponentIn U 0 with hCdef
  have h0C : (0 : ℝ) ∈ C := mem_connectedComponentIn (by rw [hUdef, mem_preimage, hg0]; exact hx)
  have hCo : IsOpen C := hU.connectedComponentIn
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hCb : ∀ s ∈ C, |s| < 2 * R := by
    intro s hs
    have h1 := mem_ball_zero_iff.1 (hins (hCU hs))
    have h2 := mem_ball_zero_iff.1 (hins (hCU h0C))
    have := hnorm s 0
    rw [sub_zero] at this
    rw [← this]
    calc ‖g s - g 0‖ ≤ ‖g s‖ + ‖g 0‖ := norm_sub_le _ _
      _ < R + R := add_lt_add h1 h2
      _ = 2 * R := by ring
  have hbdd : BddAbove C := ⟨2 * R, fun s hs => (le_abs_self s).trans (hCb s hs).le⟩
  have hbdd' : BddBelow C :=
    ⟨-(2 * R), fun s hs => by have := neg_abs_le s; linarith [hCb s hs]⟩
  have key : ∀ s ∈ closure C, s ∉ C → g s ∈ J := by
    intro s hs hsC
    have h1 : g s ∈ closure (ins J) :=
      closure_mono (image_subset_iff.2 hCU) (image_closure_subset_closure_image hg ⟨s, hs, rfl⟩)
    have h2 : g s ∉ ins J := by
      intro hsU
      have hp : IsPreconnected (insert s C) :=
        hCp.subset_closure (subset_insert _ _) (insert_subset_iff.2 ⟨hs, subset_closure⟩)
      exact hsC (hp.subset_connectedComponentIn (mem_insert_of_mem _ h0C)
        (insert_subset_iff.2 ⟨hsU, hCU⟩) (mem_insert _ _))
    rw [← hfr]
    exact ⟨h1, by rw [hopen.interior_eq]; exact h2⟩
  set s₁ := sSup C with hs₁def
  set s₀ := sInf C with hs₀def
  have hs₁ : s₁ ∈ closure C := csSup_mem_closure ⟨0, h0C⟩ hbdd
  have hs₀ : s₀ ∈ closure C := csInf_mem_closure ⟨0, h0C⟩ hbdd'
  have hs₁n : s₁ ∉ C := by
    intro h
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hCo s₁ h
    have : s₁ + ε / 2 ∈ C := hb (by rw [mem_ball, Real.dist_eq]; rw [abs_of_pos] <;> linarith)
    linarith [le_csSup hbdd this]
  have hs₀n : s₀ ∉ C := by
    intro h
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hCo s₀ h
    have : s₀ - ε / 2 ∈ C := by
      apply hb; rw [mem_ball, Real.dist_eq, abs_of_neg] <;> linarith
    linarith [csInf_le hbdd' this]
  have hlt₀ : s₀ < 0 := lt_of_le_of_ne (csInf_le hbdd' h0C) (fun h => hs₀n (h ▸ h0C))
  have hlt₁ : 0 < s₁ := lt_of_le_of_ne (le_csSup hbdd h0C) (fun h => hs₁n (h ▸ h0C))
  have hIoo : Ioo s₀ s₁ ⊆ C := IsConnected.Ioo_csInf_csSup_subset ⟨⟨0, h0C⟩, hCp⟩ hbdd' hbdd
  have hlin : ∀ p q : ℝ, p + q = 1 → p • g s₀ + q • g s₁ = g (p * s₀ + q * s₁) := by
    intro p q hpq
    rw [hgdef]; simp only [Complex.real_smul]
    have : (p : ℂ) + q = 1 := by exact_mod_cast hpq
    push_cast
    linear_combination x * this
  have hsd : s₁ - s₀ ≠ 0 := (sub_pos.2 (hlt₀.trans hlt₁)).ne'
  have hsp : 0 < s₁ - s₀ := sub_pos.2 (hlt₀.trans hlt₁)
  have hne : g s₀ ≠ g s₁ := by
    intro h
    have := hnorm s₀ s₁
    rw [h, sub_self, norm_zero] at this
    exact hsd (by linarith [abs_eq_zero.1 this.symm])
  refine ⟨g s₀, g s₁, ⟨isArc_segment hne, key _ hs₀ hs₀n, key _ hs₁ hs₁n, ?_⟩, hfg _, hfg _, ?_⟩
  · rintro z ⟨hz, hz'⟩
    have hzo := mem_openSegment_of_ne_left_right (fun h => hz' (by simp [← h]))
      (fun h => hz' (by simp [← h])) hz
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hzo
    rw [hlin p q hpq]
    apply hCU; apply hIoo
    constructor <;> nlinarith [mul_pos hq hsp, mul_pos hp hsp]
  · have h1 : s₁ / (s₁ - s₀) + -s₀ / (s₁ - s₀) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hsd]; ring
    refine ⟨s₁ / (s₁ - s₀), -s₀ / (s₁ - s₀), div_pos hlt₁ hsp, div_pos (by linarith) hsp,
      h1, ?_⟩
    rw [hlin _ _ h1, ← hg0]
    congr 1
    have : s₁ * s₀ + -s₀ * s₁ = 0 := by ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, zero_div]

/-- `P` is a chord of `J` on the line `(u * ·).re + c = 0`. -/
def Chord (u : ℂ) (c : ℝ) (J P : Set ℂ) : Prop :=
  ∃ a b, P = segment ℝ a b ∧ IsCrosscut J P a b ∧ (u * a).re + c = 0 ∧ (u * b).re + c = 0

/-- `P` is an essential chord of `J`: two points of `ins J \ P` with `|f| > δ` are not
joined by a preconnected subset of `ins J \ P`. -/
def Ess (u : ℂ) (c δ : ℝ) (J P : Set ℂ) : Prop :=
  Chord u c J P ∧ ∃ p ∈ ins J \ P, ∃ q ∈ ins J \ P, δ < |(u * p).re + c| ∧
    δ < |(u * q).re + c| ∧ ∀ S ⊆ ins J \ P, IsPreconnected S → p ∈ S → q ∈ S → False

theorem IsArc.ne {P : Set ℂ} {a b : ℂ} (h : IsArc P a b) : a ≠ b := by
  obtain ⟨γ, -, hinj, -, h0, h1⟩ := h
  intro hab
  have := congrArg Subtype.val (hinj (h0.trans (hab.trans h1.symm)))
  norm_num at this

theorem segment_infinite {a b : ℂ} (h : a ≠ b) : (segment ℝ a b).Infinite := by
  rw [segment_eq_image_lineMap]
  exact (Set.infinite_image_iff (AffineMap.lineMap_injective ℝ h).injOn).2
    (Set.Icc_infinite (zero_lt_one' ℝ))

/-- A crosscut segment of `K` meets `ins K` outside any finite set. -/
theorem exists_mem_ins_of_crosscut {K : Set ℂ} {a b : ℂ} (h : IsCrosscut K (segment ℝ a b) a b)
    (F : Set ℂ) (hF : F.Finite) : ∃ z ∈ segment ℝ a b, z ∈ ins K ∧ z ∉ F := by
  obtain ⟨z, hz⟩ := ((segment_infinite (IsArc.ne h.1)).sdiff (hF.union (toFinite {a, b}))).nonempty
  refine ⟨z, hz.1, h.2.2.2 ⟨hz.1, fun h' => hz.2 (Or.inr h')⟩, fun h' => hz.2 (Or.inl h')⟩

theorem not_mem_ins_self {K : Set ℂ} {z : ℂ} (hz : z ∈ ins K) : z ∉ K := hz.1

/-- A chord of a curve is not a subset of the curve. -/
theorem chord_not_subset {u : ℂ} {c : ℝ} {K Q : Set ℂ} (h : Chord u c K Q) : ¬ Q ⊆ K := by
  obtain ⟨a, b, rfl, hc, -, -⟩ := h
  intro hsub
  obtain ⟨z, hzQ, hz, -⟩ := exists_mem_ins_of_crosscut hc ∅ finite_empty
  exact hz.1 (hsub hzQ)

/-- The chords of the two halves of a theta split are different. -/
theorem chord_disjoint {u : ℂ} {c : ℝ} {K₁ K₂ Q : Set ℂ} (hd : Disjoint (ins K₁) (ins K₂))
    (h₁ : Chord u c K₁ Q) (h₂ : Chord u c K₂ Q) : False := by
  obtain ⟨a, b, rfl, hc, -, -⟩ := h₁
  obtain ⟨a', b', he, hc', -, -⟩ := h₂
  obtain ⟨z, hzQ, hz, hzF⟩ := exists_mem_ins_of_crosscut hc {a', b'} (toFinite _)
  have : z ∈ ins K₂ := hc'.2.2.2 ⟨he ▸ hzQ, hzF⟩
  exact disjoint_left.1 hd hz this

theorem line_param {u a b w : ℂ} {c : ℝ} (hu : u ≠ 0) (hab : a ≠ b) (ha : (u * a).re + c = 0)
    (hb : (u * b).re + c = 0) (hw : (u * w).re + c = 0) :
    ∃ s : ℝ, w = a + (s : ℂ) * (b - a) := by
  have h1 : (u * (b - a)).re = 0 := by rw [mul_sub, Complex.sub_re]; linarith
  have h2 : (u * (w - a)).re = 0 := by rw [mul_sub, Complex.sub_re]; linarith
  have hz : u * (b - a) ≠ 0 := mul_ne_zero hu (sub_ne_zero.2 hab.symm)
  have him : (u * (b - a)).im ≠ 0 := fun h => hz (Complex.ext (by simp [h1]) (by simp [h]))
  set s : ℝ := (u * (w - a)).im / (u * (b - a)).im with hs
  have key : u * (w - a) = (s : ℂ) * (u * (b - a)) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, h2]
      ring
    · rw [Complex.im_ofReal_mul, hs, div_mul_cancel₀ _ him]
  refine ⟨s, ?_⟩
  have : w - a = (s : ℂ) * (b - a) := mul_left_cancel₀ hu (by rw [key]; ring)
  linear_combination this

theorem mem_segment_iff' {x y z : ℂ} :
    z ∈ segment ℝ x y ↔ ∃ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧ z = x + (θ : ℂ) * (y - x) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by simp [Complex.real_smul]⟩
  · rintro ⟨θ, hθ, rfl⟩; exact ⟨θ, hθ, by simp [Complex.real_smul]⟩

/-- A segment on the line through `a, b` that starts at an inner point of `[a, b]` meets
`[a, b]` at another inner point. -/
theorem endpoint_eq {u a b a' b' : ℂ} {c : ℝ} (hu : u ≠ 0) (hab : a ≠ b) (hne : a' ≠ b')
    (ha : (u * a).re + c = 0) (hb : (u * b).re + c = 0) (hb' : (u * b').re + c = 0)
    (hQ : ∀ z ∈ segment ℝ a' b', z ≠ a' → z ≠ b' → z ∉ segment ℝ a b)
    (ha' : a' ∈ segment ℝ a b) : a' = a ∨ a' = b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_segment_iff'.1 ha'
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have ht0' : 0 < t := lt_of_le_of_ne ht0 (fun h => hcon.1 (by rw [← h]; simp))
  have ht1' : t < 1 := lt_of_le_of_ne ht1 (fun h => hcon.2 (by rw [h]; push_cast; ring))
  obtain ⟨s, rfl⟩ := line_param hu hab ha hb hb'
  have hst : s ≠ t := fun h => hne (by rw [h])
  set ε := min t (1 - t) with hε
  have hε0 : 0 < ε := lt_min ht0' (by linarith)
  have hε1 : ε ≤ t := min_le_left _ _
  have hε2 : ε ≤ 1 - t := min_le_right _ _
  set D := |s - t| + 1 with hD
  have hD0 : 0 < D := by positivity
  set r := ε / (2 * D) with hr
  have hr0 : 0 < r := by positivity
  have hrD : r * D = ε / 2 := by rw [hr]; field_simp
  have hr1 : r < 1 := by
    have : ε / 2 < D := by have := abs_nonneg (s - t); linarith
    nlinarith
  have habs : |r * (s - t)| < ε / 2 := by
    rw [abs_mul, abs_of_pos hr0, ← hrD]
    exact mul_lt_mul_of_pos_left (by linarith) hr0
  have hlo := (abs_lt.1 habs).1
  have hhi := (abs_lt.1 habs).2
  set a' := a + (t : ℂ) * (b - a) with ha'def
  set z := a' + (r : ℂ) * (a + (s : ℂ) * (b - a) - a') with hz
  have hz2 : z = a + ((t + r * (s - t) : ℝ) : ℂ) * (b - a) := by
    rw [hz, ha'def]; push_cast; ring
  apply hQ z (mem_segment_iff'.2 ⟨r, ⟨hr0.le, hr1.le⟩, rfl⟩)
  · intro h
    have : (r : ℂ) * ((s - t : ℝ) : ℂ) * (b - a) = 0 := by
      have h' : z - a' = 0 := sub_eq_zero.2 h
      rw [hz] at h'; push_cast; linear_combination h'
    rcases mul_eq_zero.1 this with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact hr0.ne' (by exact_mod_cast h4)
      · exact hst (sub_eq_zero.1 (by exact_mod_cast h4))
    · exact hba h3
  · intro h
    have : ((1 - r : ℝ) : ℂ) * ((s - t : ℝ) : ℂ) * (b - a) = 0 := by
      have h' : z - (a + (s : ℂ) * (b - a)) = 0 := sub_eq_zero.2 h
      rw [hz, ha'def] at h'; push_cast; linear_combination (-1 : ℂ) * h'
    rcases mul_eq_zero.1 this with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact (sub_pos.2 hr1).ne' (by exact_mod_cast h4)
      · exact hst (sub_eq_zero.1 (by exact_mod_cast h4))
    · exact hba h3
  · rw [hz2]
    exact mem_segment_iff'.2 ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

/-- A chord of one half `A ∪ P` of a theta split is a chord of `J`. -/
theorem chord_of_half (hth : Theta) {u : ℂ} {c : ℝ} (hu : u ≠ 0) {J A B : Set ℂ} {a b : ℂ}
    (hJ : IsJordan J) (hcc : IsCrosscut J (segment ℝ a b) a b) (ha : (u * a).re + c = 0)
    (hb : (u * b).re + c = 0) (hs : IsSplit J A B a b) {Q : Set ℂ}
    (hQ : Chord u c (A ∪ segment ℝ a b) Q) : Chord u c J Q := by
  obtain ⟨-, -, -, hins, -⟩ := hth.2 J _ A B a b hJ hcc hs
  obtain ⟨a', b', rfl, ⟨harc, ha'K, hb'K, hsub⟩, ha', hb'⟩ := hQ
  have hab := IsArc.ne hcc.1
  have hne := IsArc.ne harc
  have hA : A ⊆ J := hs.2.2.1 ▸ subset_union_left
  have hQP : ∀ z ∈ segment ℝ a' b', z ≠ a' → z ≠ b' → z ∉ segment ℝ a b := by
    intro z hz h1 h2 hzP
    have := hsub ⟨hz, by simp [h1, h2]⟩
    exact this.1 (Or.inr hzP)
  have hend : ∀ {x y : ℂ}, x ≠ y → (u * y).re + c = 0 →
      (∀ z ∈ segment ℝ x y, z ≠ x → z ≠ y → z ∉ segment ℝ a b) → x ∈ A ∪ segment ℝ a b →
      x ∈ J := by
    intro x y hxy hy hQ' hx
    rcases hx with hx | hx
    · exact hA hx
    · rcases endpoint_eq hu hab hxy ha hb hy hQ' hx with rfl | rfl
      · exact hcc.2.1
      · exact hcc.2.2.1
  refine ⟨a', b', rfl, ⟨harc, hend hne hb' hQP ha'K, ?_, ?_⟩, ha', hb'⟩
  · refine hend hne.symm ha' (fun z hz h1 h2 => hQP z (segment_symm ℝ a' b' ▸ hz) h2 h1) hb'K
  · intro z hz
    rw [hins]
    exact Or.inl (Or.inl (hsub hz))

/-- Separation transfer: points of `ins (A ∪ P)` separated by a chord `Q` of `A ∪ P` stay
separated by `Q` in `ins J`. -/
def SepMono (u : ℂ) (c : ℝ) : Prop :=
  ∀ (J A B Q : Set ℂ) (a b p q : ℂ), IsJordan J → IsCrosscut J (segment ℝ a b) a b →
    (u * a).re + c = 0 → (u * b).re + c = 0 → IsSplit J A B a b →
    Chord u c (A ∪ segment ℝ a b) Q → p ∈ ins (A ∪ segment ℝ a b) \ Q →
    q ∈ ins (A ∪ segment ℝ a b) \ Q →
    (∀ S ⊆ ins (A ∪ segment ℝ a b) \ Q, IsPreconnected S → p ∈ S → q ∈ S → False) →
    ∀ S ⊆ ins J \ Q, IsPreconnected S → p ∈ S → q ∈ S → False

theorem ess_of_half (hth : Theta) {u : ℂ} {c δ : ℝ} (hu : u ≠ 0) (hsep : SepMono u c)
    {J A B : Set ℂ} {a b : ℂ} (hJ : IsJordan J) (hcc : IsCrosscut J (segment ℝ a b) a b)
    (ha : (u * a).re + c = 0) (hb : (u * b).re + c = 0) (hs : IsSplit J A B a b) {Q : Set ℂ}
    (hQ : Ess u c δ (A ∪ segment ℝ a b) Q) : Ess u c δ J Q := by
  obtain ⟨-, -, -, hins, -⟩ := hth.2 J _ A B a b hJ hcc hs
  obtain ⟨hch, p, hp, q, hq, hfp, hfq, hS⟩ := hQ
  have hsub : ins (A ∪ segment ℝ a b) ⊆ ins J := by
    rw [hins]; exact subset_union_left.trans subset_union_left
  exact ⟨chord_of_half hth hu hJ hcc ha hb hs hch, p, ⟨hsub hp.1, hp.2⟩, q, ⟨hsub hq.1, hq.2⟩,
    hfp, hfq, hsep J A B Q a b p q hJ hcc ha hb hs hch hp hq hS⟩

theorem IsSplit.symm {J A B : Set ℂ} {a b : ℂ} (hs : IsSplit J A B a b) : IsSplit J B A a b := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  exact ⟨h2, h1, by rw [union_comm]; exact h3, by rw [inter_comm]; exact h4⟩

/-- `CutInd` from finiteness and existence of essential chords and separation transfer. -/
theorem cutInd_of_parts (hth : Theta)
    (hfin : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J, IsJordan J →
      {P | Ess u c δ J P}.Finite)
    (hex : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J, IsJordan J →
      ¬ OneSided J (fun z => (u * z).re + c) δ → ∃ P, Ess u c δ J P)
    (hsep : ∀ (u : ℂ) (c : ℝ), ‖u‖ = 1 → SepMono u c) : CutInd := by
  intro u c δ hu hδ
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨fun J => {P | Ess u c δ J P}.ncard, fun J hJ hns => ?_⟩
  obtain ⟨P, hP⟩ := hex u c δ hu hδ J hJ hns
  obtain ⟨a, b, rfl, hcc, ha, hb⟩ := hP.1
  refine ⟨a, b, hcc, ha, hb, fun A B hs => ?_⟩
  obtain ⟨-, -, hdis, -, -⟩ := hth.2 J _ A B a b hJ hcc hs
  apply ncard_add_lt (hfin u c δ hu hδ J hJ) hP
  · intro Q hQ
    refine ⟨ess_of_half hth hu0 (hsep u c hu) hJ hcc ha hb hs hQ, fun hQP => ?_⟩
    rw [mem_singleton_iff] at hQP; subst hQP
    exact chord_not_subset hQ.1 subset_union_right
  · intro Q hQ
    refine ⟨ess_of_half hth hu0 (hsep u c hu) hJ hcc ha hb (IsSplit.symm hs) hQ, fun hQP => ?_⟩
    rw [mem_singleton_iff] at hQP; subst hQP
    exact chord_not_subset hQ.1 subset_union_right
  · rw [Set.disjoint_left]
    intro Q h₁ h₂
    exact chord_disjoint hdis h₁.1 h₂.1

theorem f_zero_of_mem_segment {u a b z : ℂ} {c : ℝ} (ha : (u * a).re + c = 0)
    (hb : (u * b).re + c = 0) (hz : z ∈ segment ℝ a b) : (u * z).re + c = 0 := by
  obtain ⟨θ, -, rfl⟩ := mem_segment_iff'.1 hz
  have h : u * (a + θ * (b - a)) = u * a + (θ : ℂ) * (u * b - u * a) := by ring
  have h' : (u * b).re = (u * a).re := by linarith
  rw [h, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, h', sub_self, mul_zero]
  linarith

/-- Each arc of the split at an essential chord reaches `|f| > δ`. -/
theorem exists_far_of_ess (hjct : JCT) (hth : Theta) {u : ℂ} {c δ : ℝ} (hu : ‖u‖ = 1)
    (hδ : 0 ≤ δ) {J A B : Set ℂ} {a b : ℂ} (hJ : IsJordan J)
    (hcc : IsCrosscut J (segment ℝ a b) a b) (ha : (u * a).re + c = 0)
    (hb : (u * b).re + c = 0) (hs : IsSplit J A B a b) (hP : Ess u c δ J (segment ℝ a b)) :
    ∃ z ∈ A, δ < |(u * z).re + c| := by
  obtain ⟨-, hjB, -, hins, -⟩ := hth.2 J _ A B a b hJ hcc hs
  obtain ⟨-, p, hp, q, hq, hfp, hfq, hS⟩ := hP
  have hconn : IsPreconnected (ins (B ∪ segment ℝ a b)) := (hjct _ hjB).2.1.isPreconnected
  by_contra hcon
  push Not at hcon
  have hK : ∀ w ∈ A ∪ segment ℝ a b, |(u * w).re + c| ≤ δ := by
    rintro w (hw | hw)
    · exact hcon w hw
    · rw [f_zero_of_mem_segment ha hb hw, abs_zero]; exact hδ
  have hB : ∀ x ∈ ins J \ segment ℝ a b, δ < |(u * x).re + c| →
      x ∈ ins (B ∪ segment ℝ a b) := by
    intro x hx hfx
    have h1 := hx.1
    rw [hins] at h1
    rcases h1 with (h1 | h1) | h1
    · exact absurd (abs_lt_of_mem_ins hu hK h1) (not_lt.2 hfx.le)
    · exact h1
    · exact absurd h1.1 hx.2
  refine hS _ (fun x hx => ⟨?_, fun hxP => hx.1 (Or.inr hxP)⟩) hconn (hB p hp hfp) (hB q hq hfq)
  rw [hins]; exact Or.inl (Or.inr hx)

theorem real_cases {s1 s2 θ φ : ℝ} (hs12 : s1 ≠ s2) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hθ : θ = s1 + φ * (s2 - s1)) (h1 : ¬ (0 < s1 ∧ s1 < 1))
    (h2 : ¬ (0 < s2 ∧ s2 < 1))
    (h0 : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → s1 + ψ * (s2 - s1) ≠ 0)
    (h1' : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → s1 + ψ * (s2 - s1) ≠ 1) :
    (s1 = 0 ∧ s2 = 1) ∨ (s1 = 1 ∧ s2 = 0) := by
  rcases lt_or_gt_of_ne hs12 with hlt | hlt
  · have hd : 0 < s2 - s1 := sub_pos.2 hlt
    have hθa : s1 < θ := by rw [hθ]; nlinarith
    have hθb : θ < s2 := by rw [hθ]; nlinarith
    have hs1 : s1 ≤ 0 := by by_contra h; exact h1 ⟨by linarith, by linarith⟩
    have hs2 : 1 ≤ s2 := by by_contra h; exact h2 ⟨by linarith, by linarith⟩
    left; constructor
    · by_contra hne
      have hneg : s1 < 0 := lt_of_le_of_ne hs1 hne
      refine h0 (-s1 / (s2 - s1)) (div_pos (by linarith) hd)
        ((div_lt_one hd).2 (by linarith)) ?_
      field_simp; ring
    · by_contra hne
      have hgt : 1 < s2 := lt_of_le_of_ne hs2 (Ne.symm hne)
      refine h1' ((1 - s1) / (s2 - s1)) (div_pos (by linarith) hd)
        ((div_lt_one hd).2 (by linarith)) ?_
      field_simp; ring
  · have hd : 0 < s1 - s2 := sub_pos.2 hlt
    have hθa : s2 < θ := by rw [hθ]; nlinarith
    have hθb : θ < s1 := by rw [hθ]; nlinarith
    have hs2 : s2 ≤ 0 := by by_contra h; exact h2 ⟨by linarith, by linarith⟩
    have hs1 : 1 ≤ s1 := by by_contra h; exact h1 ⟨by linarith, by linarith⟩
    right; constructor
    · by_contra hne
      have hgt : 1 < s1 := lt_of_le_of_ne hs1 (Ne.symm hne)
      refine h1' ((s1 - 1) / (s1 - s2)) (div_pos (by linarith) hd)
        ((div_lt_one hd).2 (by linarith)) ?_
      field_simp; ring
    · by_contra hne
      have hneg : s2 < 0 := lt_of_le_of_ne hs2 hne
      refine h0 (s1 / (s1 - s2)) (div_pos (by linarith) hd)
        ((div_lt_one hd).2 (by linarith)) ?_
      field_simp; ring

/-- Two chords sharing a point of `ins J` coincide. -/
theorem chord_eq {u : ℂ} {c : ℝ} (hu : u ≠ 0) {J P Q : Set ℂ} (hP : Chord u c J P)
    (hQ : Chord u c J Q) {z : ℂ} (hzP : z ∈ P) (hzQ : z ∈ Q) (hz : z ∈ ins J) : P = Q := by
  obtain ⟨a, b, rfl, ⟨harc, haJ, hbJ, hsub⟩, ha, hb⟩ := hP
  obtain ⟨a', b', rfl, ⟨harc', ha'J, hb'J, hsub'⟩, ha', hb'⟩ := hQ
  have hab := IsArc.ne harc
  have hab' := IsArc.ne harc'
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hinj : ∀ s t : ℝ, a + (s : ℂ) * (b - a) = a + (t : ℂ) * (b - a) → s = t := by
    intro s t h
    have : ((s : ℂ) - t) * (b - a) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact_mod_cast sub_eq_zero.1 h1
    · exact absurd h1 hba
  have hinP : ∀ s : ℝ, 0 < s → s < 1 → a + (s : ℂ) * (b - a) ∈ ins J := by
    intro s h0 h1
    apply hsub
    refine ⟨mem_segment_iff'.2 ⟨s, ⟨h0.le, h1.le⟩, rfl⟩, ?_⟩
    rintro (h | h)
    · have := hinj s 0 (by rw [h]; simp); linarith
    · have := hinj s 1 (by rw [h]; push_cast; ring); linarith
  obtain ⟨s1, rfl⟩ := line_param hu hab ha hb ha'
  obtain ⟨s2, rfl⟩ := line_param hu hab ha hb hb'
  have hs12 : s1 ≠ s2 := fun h => hab' (by rw [h])
  have hrw : ∀ ψ : ℝ, a + ((s1 + ψ * (s2 - s1) : ℝ) : ℂ) * (b - a) =
      (a + (s1 : ℂ) * (b - a)) + (ψ : ℂ) * ((a + (s2 : ℂ) * (b - a)) - (a + (s1 : ℂ) * (b - a)))
      := by intro ψ; push_cast; ring
  have hinQ : ∀ ψ : ℝ, 0 < ψ → ψ < 1 → a + ((s1 + ψ * (s2 - s1) : ℝ) : ℂ) * (b - a) ∈ ins J := by
    intro ψ h0 h1
    rw [hrw]
    apply hsub'
    refine ⟨mem_segment_iff'.2 ⟨ψ, ⟨h0.le, h1.le⟩, rfl⟩, ?_⟩
    rw [← hrw]
    rintro (h | h)
    · have h' := hinj _ _ h
      have : ψ * (s2 - s1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · linarith
      · exact hs12 (by linarith)
    · have h' := hinj _ _ h
      have : (ψ - 1) * (s2 - s1) = 0 := by linear_combination h'
      rcases mul_eq_zero.1 this with h3 | h3
      · linarith
      · exact hs12 (by linarith)
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := mem_segment_iff'.1 hzP
  obtain ⟨φ, ⟨hφ0, hφ1⟩, hφ⟩ := mem_segment_iff'.1 hzQ
  have hθ : θ = s1 + φ * (s2 - s1) := hinj _ _ (by rw [hφ, hrw])
  have hθ0' : 0 < θ := lt_of_le_of_ne hθ0 (fun h => hz.1 (by rw [← h]; simpa using haJ))
  have hθ1' : θ < 1 :=
    lt_of_le_of_ne hθ1 (fun h => hz.1 (by rw [h]; convert hbJ using 1; push_cast; ring))
  have hφ0' : 0 < φ := lt_of_le_of_ne hφ0 (fun h => hz.1 (by rw [hφ, ← h]; simpa using ha'J))
  have hφ1' : φ < 1 := lt_of_le_of_ne hφ1
    (fun h => hz.1 (by rw [hφ, h]; convert hb'J using 1; push_cast; ring))
  have hc := real_cases hs12 hθ0' hθ1' hφ0' hφ1' hθ
    (fun h => (hinP s1 h.1 h.2).1 ha'J) (fun h => (hinP s2 h.1 h.2).1 hb'J)
    (fun ψ h0 h1 he => (hinQ ψ h0 h1).1 (by rw [he]; simpa using haJ))
    (fun ψ h0 h1 he => (hinQ ψ h0 h1).1 (by rw [he]; convert hbJ using 1; push_cast; ring))
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · congr 1 <;> push_cast <;> ring
  · rw [segment_symm]; congr 1 <;> push_cast <;> ring

/-- A curve that is not one-sided has far points of both signs and a chord. -/
theorem exists_chord_of_not_oneSided (hjct : JCT) {J : Set ℂ} (hJ : IsJordan J) {u : ℂ}
    {c δ : ℝ} (hu : ‖u‖ = 1) (hδ : 0 ≤ δ)
    (hns : ¬ OneSided J (fun z => (u * z).re + c) δ) :
    (∃ p ∈ ins J, δ < (u * p).re + c) ∧ (∃ q ∈ ins J, (u * q).re + c < -δ) ∧
      ∃ a b, IsCrosscut J (segment ℝ a b) a b ∧ (u * a).re + c = 0 ∧ (u * b).re + c = 0 := by
  simp only [OneSided, not_or, not_forall, not_le] at hns
  obtain ⟨⟨p, hp, hfp⟩, ⟨q, hq, hfq⟩⟩ := hns
  refine ⟨⟨p, hp, hfp⟩, ⟨q, hq, hfq⟩, ?_⟩
  have hconn := (hjct J hJ).2.1.isPreconnected
  have hcont : ContinuousOn (fun z : ℂ => (u * z).re + c) (ins J) := by fun_prop
  obtain ⟨x, hx, hfx⟩ := hconn.intermediate_value hq hp hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨a, b, hcc, ha, hb, -⟩ := exists_chord hjct hJ hu hx hfx
  exact ⟨a, b, hcc, ha, hb⟩

theorem rep_of_f_zero {u : ℂ} {c : ℝ} (hu : ‖u‖ = 1) {w : ℂ} (hw : (u * w).re + c = 0) :
    w = (starRingEnd ℂ) u * (-(c : ℂ) + Complex.I * ((u * w).im : ℂ)) := by
  have h1 : (starRingEnd ℂ) u * u = 1 := by rw [Complex.conj_mul', hu]; simp
  have h2 : u * w = -(c : ℂ) + Complex.I * ((u * w).im : ℂ) := by
    generalize u * w = v at hw ⊢
    apply Complex.ext <;> simp <;> linarith
  calc w = ((starRingEnd ℂ) u * u) * w := by rw [h1, one_mul]
    _ = _ := by rw [mul_assoc, ← h2]

theorem im_of_rep {u : ℂ} (hu : ‖u‖ = 1) (c t : ℝ) :
    (u * ((starRingEnd ℂ) u * (-(c : ℂ) + Complex.I * (t : ℂ)))).im = t := by
  have h1 : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  rw [← mul_assoc, h1, one_mul]; simp

/-- Chords of length at least `η > 0` of a curve with bounded inside are finitely many. -/
theorem chords_finite {u : ℂ} {c η R : ℝ} (hu : ‖u‖ = 1) (hη : 0 < η) {J : Set ℂ}
    (hR : ins J ⊆ ball 0 R) (S : Set (Set ℂ)) (hS : ∀ P ∈ S, Chord u c J P)
    (hlen : ∀ P ∈ S, ∀ a b, P = segment ℝ a b → η ≤ dist a b) : S.Finite := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  set p : ℝ → ℂ := fun t => (starRingEnd ℂ) u * (-(c : ℂ) + Complex.I * (t : ℂ)) with hp
  set N : ℕ := ⌈2 * R / η⌉₊ with hN
  have hsub : S ⊆ ⋃ k ∈ (Finset.Icc (-(N : ℤ)) N : Set ℤ),
      {P | Chord u c J P ∧ p ((k : ℝ) * (η / 2)) ∈ P ∧ p ((k : ℝ) * (η / 2)) ∈ ins J} := by
    intro P hP
    obtain ⟨a, b, rfl, hcc, ha, hb⟩ := hS P hP
    have hl := hlen _ hP a b rfl
    have hra : a = p (u * a).im := rep_of_f_zero hu ha
    have hrb : b = p (u * b).im := rep_of_f_zero hu hb
    generalize (u * a).im = ta at hra
    generalize (u * b).im = tb at hrb
    subst hra hrb
    have hpd : ∀ s t : ℝ, p s - p t = (starRingEnd ℂ) u * Complex.I * ((s - t : ℝ) : ℂ) := by
      intro s t; rw [hp]; push_cast; ring
    have hdist : dist (p ta) (p tb) = |ta - tb| := by
      rw [dist_eq_norm, hpd, norm_mul, norm_mul, Complex.norm_conj, hu, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs]; ring
    have hpinj : ∀ s t : ℝ, p s = p t → s = t := by
      intro s t h
      have h1 : (u * p s).im = s := im_of_rep hu c s
      have h2 : (u * p t).im = t := im_of_rep hu c t
      rw [h] at h1
      rw [← h1, h2]
    have hmid : ∀ t : ℝ, min ta tb < t → t < max ta tb →
        p t ∈ segment ℝ (p ta) (p tb) ∧ p t ∈ ins J := by
      intro t h1 h2
      have hne : tb - ta ≠ 0 := by
        intro h
        have h' : tb = ta := by linarith
        rw [h', min_self] at h1; rw [h', max_self] at h2; linarith
      set θ := (t - ta) / (tb - ta) with hθ
      have hθt : ta + θ * (tb - ta) = t := by rw [hθ]; field_simp; ring
      have hθ01 : 0 < θ ∧ θ < 1 := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at *
          constructor
          · exact div_pos_of_neg_of_neg (by linarith) h
          · rw [div_lt_one_of_neg h]; linarith
        · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at *
          exact ⟨div_pos (by linarith) h, (div_lt_one h).2 (by linarith)⟩
      have hseg : p t ∈ segment ℝ (p ta) (p tb) :=
        mem_segment_iff'.2 ⟨θ, ⟨hθ01.1.le, hθ01.2.le⟩, by rw [← hθt, hp]; push_cast; ring⟩
      refine ⟨hseg, hcc.2.2.2 ⟨hseg, ?_⟩⟩
      · rintro (h | h)
        · have := hpinj _ _ h
          have : θ * (tb - ta) = 0 := by linarith
          rcases mul_eq_zero.1 this with h' | h'
          · linarith [hθ01.1]
          · exact hne h'
        · have := hpinj _ _ h
          have : (θ - 1) * (tb - ta) = 0 := by linear_combination hθt + this
          rcases mul_eq_zero.1 this with h' | h'
          · linarith [hθ01.2]
          · exact hne h'
    set m := min ta tb with hm
    have hmM : m + η ≤ max ta tb := by
      rw [hdist] at hl
      rcases le_total ta tb with h | h
      · rw [hm, min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith)] at *
        linarith
      · rw [hm, min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)] at *
        linarith
    set k : ℤ := ⌊m / (η / 2)⌋ + 1 with hk
    have hη2 : 0 < η / 2 := by linarith
    have hk1 : m < (k : ℝ) * (η / 2) := by
      have := Int.lt_floor_add_one (m / (η / 2))
      rw [hk]; push_cast
      rw [div_lt_iff₀ hη2] at this; linarith
    have hk2 : (k : ℝ) * (η / 2) ≤ m + η / 2 := by
      have := Int.floor_le (m / (η / 2))
      rw [hk]; push_cast
      rw [le_div_iff₀ hη2] at this; nlinarith
    have hin := hmid _ hk1 (by linarith)
    have hball := mem_ball_zero_iff.1 (hR hin.2)
    have hkR : |(k : ℝ) * (η / 2)| < R := by
      have := im_of_rep hu c ((k : ℝ) * (η / 2))
      rw [← this]
      calc |(u * p _).im| ≤ ‖u * p _‖ := Complex.abs_im_le_norm _
        _ = ‖p _‖ := by rw [norm_mul, hu, one_mul]
        _ < R := hball
    have hkN : |(k : ℝ)| ≤ N := by
      rw [abs_mul, abs_of_pos hη2] at hkR
      have : |(k : ℝ)| < 2 * R / η := by rw [lt_div_iff₀ hη]; linarith
      exact this.le.trans (Nat.le_ceil _)
    have hkN' : |k| ≤ (N : ℤ) := by exact_mod_cast hkN
    refine mem_iUnion₂.2 ⟨k, ?_, hS _ hP, hin.1, hin.2⟩
    simp only [Finset.coe_Icc, mem_Icc]; exact abs_le.1 hkN'
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => ?_) hsub
  apply Set.Subsingleton.finite
  rintro P ⟨hP, hkP, hk⟩ Q ⟨hQ, hkQ, -⟩
  exact chord_eq hu0 hP hQ hkP hkQ hk

theorem ess_finite_of_len {u : ℂ} {c δ : ℝ} (hu : ‖u‖ = 1) {J : Set ℂ} (hJ : IsJordan J)
    (hlen : ∃ η > 0, ∀ P, Ess u c δ J P → ∀ a b, P = segment ℝ a b → η ≤ dist a b) :
    {P | Ess u c δ J P}.Finite := by
  obtain ⟨η, hη, hl⟩ := hlen
  obtain ⟨γ, hγc, -, hγr⟩ := hJ
  have hJc : IsCompact J := hγr ▸ isCompact_range hγc
  obtain ⟨R, hR⟩ := hJc.isBounded.exists_norm_le
  exact chords_finite hu hη (ins_subset_ball hR) _ (fun P hP => hP.1) (fun P hP => hl P hP)

/-- `CutInd` from a length bound for essential chords, existence of an essential chord, and
separation transfer. -/
theorem cutInd_of_len (hth : Theta)
    (hlen : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J, IsJordan J →
      ∃ η > 0, ∀ P, Ess u c δ J P → ∀ a b, P = segment ℝ a b → η ≤ dist a b)
    (hex : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J, IsJordan J →
      ¬ OneSided J (fun z => (u * z).re + c) δ → ∃ P, Ess u c δ J P)
    (hsep : ∀ (u : ℂ) (c : ℝ), ‖u‖ = 1 → SepMono u c) : CutInd :=
  cutInd_of_parts hth
    (fun u c δ hu hδ J hJ => ess_finite_of_len hu hJ (hlen u c δ hu hδ J hJ)) hex hsep

/-- A point with `|f| > δ` has distance `> δ` from every point of the line `f = 0`. -/
theorem lt_dist_of_far {u : ℂ} {c δ : ℝ} (hu : ‖u‖ = 1) {z w : ℂ}
    (hw : (u * w).re + c = 0) (hz : δ < |(u * z).re + c|) : δ < dist z w := by
  have h1 : (u * z).re + c = (u * (z - w)).re := by rw [mul_sub, Complex.sub_re]; linarith
  have h2 : |(u * (z - w)).re| ≤ dist z w := by
    rw [dist_eq_norm]
    calc |(u * (z - w)).re| ≤ ‖u * (z - w)‖ := Complex.abs_re_le_norm _
      _ = ‖z - w‖ := by rw [norm_mul, hu, one_mul]
  rw [h1] at hz
  linarith

/-- Both arcs of the split at an essential chord have a point farther than `δ` from `ℓ`. -/
theorem ess_arcs_far (hjct : JCT) (hth : Theta) {u : ℂ} {c δ : ℝ} (hu : ‖u‖ = 1)
    (hδ : 0 ≤ δ) {J A B : Set ℂ} {a b : ℂ} (hJ : IsJordan J)
    (hcc : IsCrosscut J (segment ℝ a b) a b) (ha : (u * a).re + c = 0)
    (hb : (u * b).re + c = 0) (hs : IsSplit J A B a b) (hP : Ess u c δ J (segment ℝ a b)) :
    (∃ z ∈ A, ∀ w, (u * w).re + c = 0 → δ < dist z w) ∧
      ∃ z ∈ B, ∀ w, (u * w).re + c = 0 → δ < dist z w := by
  obtain ⟨z, hz, hf⟩ := exists_far_of_ess hjct hth hu hδ hJ hcc ha hb hs hP
  obtain ⟨z', hz', hf'⟩ := exists_far_of_ess hjct hth hu hδ hJ hcc ha hb (IsSplit.symm hs) hP
  exact ⟨⟨z, hz, fun w hw => lt_dist_of_far hu hw hf⟩,
    ⟨z', hz', fun w hw => lt_dist_of_far hu hw hf'⟩⟩

/-- Each side of a theta split is a connected open subset of `ins J` missing the crosscut. -/
theorem ins_half_sub (hjct : JCT) (hth : Theta) {J A B P : Set ℂ} {a b : ℂ} (hJ : IsJordan J)
    (hcc : IsCrosscut J P a b) (hs : IsSplit J A B a b) :
    ins (A ∪ P) ⊆ ins J \ P ∧ IsOpen (ins (A ∪ P)) ∧ IsConnected (ins (A ∪ P)) := by
  obtain ⟨hjA, -, -, hins, -⟩ := hth.2 J P A B a b hJ hcc hs
  obtain ⟨ho, hc, -⟩ := hjct _ hjA
  refine ⟨fun z hz => ⟨?_, fun hzP => hz.1 (Or.inr hzP)⟩, ho, hc⟩
  rw [hins]; exact Or.inl (Or.inl hz)

theorem sep_shift {u : ℂ} (hu : ‖u‖ = 1) (y : ℂ) (t : ℝ) :
    (u * (y + (t : ℂ) * (starRingEnd ℂ) u)).re = (u * y).re + t := by
  have hvv : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have : u * (y + (t : ℂ) * (starRingEnd ℂ) u) = u * y + (t : ℂ) * (u * (starRingEnd ℂ) u) := by
    ring
  rw [this, hvv]; simp

theorem sep_convex {u : ℂ} {c : ℝ} (x : ℂ) (r : ℝ) (s : ℝ) :
    Convex ℝ (ball x r ∩ {z : ℂ | 0 < s * ((u * z).re + c)}) := by
  refine (convex_ball x r).inter ?_
  have hlin : IsLinearMap ℝ (fun z : ℂ => s * (u * z).re) :=
    ⟨fun y z => by simp [mul_add], fun t z => by
      simp only [Complex.real_smul, smul_eq_mul]
      rw [mul_left_comm u, Complex.re_ofReal_mul]; ring⟩
  have key : {z : ℂ | 0 < s * ((u * z).re + c)} = {w | -(s * c) < s * (u * w).re} := by
    ext z
    exact ⟨fun h => show -(s * c) < s * (u * z).re by
      have h' : 0 < s * ((u * z).re + c) := h; linarith,
      fun h => show 0 < s * ((u * z).re + c) by
      have h' : -(s * c) < s * (u * z).re := h; linarith⟩
  rw [key]; exact convex_halfSpace_gt hlin _

/-- An open set with `x` in its closure meets `ball x r` off the line `f = 0`. -/
theorem sep_off {u : ℂ} {c : ℝ} (hu : ‖u‖ = 1) {U : Set ℂ} (hU : IsOpen U) {x : ℂ} {r : ℝ}
    (hx : x ∈ closure U) (hr : 0 < r) : ∃ z ∈ U, z ∈ ball x r ∧ (u * z).re + c ≠ 0 := by
  obtain ⟨y, hyU, hy⟩ := Metric.mem_closure_iff.1 hx r hr
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hU.inter isOpen_ball) y ⟨hyU, by
    rw [mem_ball, dist_comm]; exact hy⟩
  by_cases hfy : (u * y).re + c = 0
  · have hm : y + ((ε / 2 : ℝ) : ℂ) * (starRingEnd ℂ) u ∈ ball y ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_conj, hu,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    refine ⟨_, (hb hm).1, (hb hm).2, ?_⟩
    rw [sep_shift hu]; linarith
  · exact ⟨y, hyU, by rw [mem_ball, dist_comm]; exact hy, hfy⟩

/-- Two disjoint open sets accumulating at the centre of a disc and covering the disc off the
line `f = 0` contain the two half-discs, one each. -/
theorem sep_local {u : ℂ} {c : ℝ} (hu : ‖u‖ = 1) {X Y : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y)
    (hd : Disjoint X Y) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : ∀ z ∈ ball x r, (u * z).re + c ≠ 0 → z ∈ X ∪ Y) (hxX : x ∈ closure X)
    (hxY : x ∈ closure Y) {bp bm : ℂ} (hbp : bp ∈ ball x r) (hfp : 0 < (u * bp).re + c)
    (hbm : bm ∈ ball x r) (hfm : (u * bm).re + c < 0) :
    (bp ∈ X ∧ bm ∈ Y) ∨ (bp ∈ Y ∧ bm ∈ X) := by
  have half : ∀ s : ℝ, ball x r ∩ {z : ℂ | 0 < s * ((u * z).re + c)} ⊆ X ∨
      ball x r ∩ {z : ℂ | 0 < s * ((u * z).re + c)} ⊆ Y := by
    intro s
    refine ((sep_convex (u := u) (c := c) x r s).isPreconnected).subset_or_subset hX hY hd ?_
    rintro z ⟨hz, hfz⟩
    refine hsub z hz fun h => ?_
    have hfz' : (0 : ℝ) < s * ((u * z).re + c) := hfz
    rw [h, mul_zero] at hfz'
    exact lt_irrefl _ hfz'
  have mp : ∀ z ∈ ball x r, 0 < (u * z).re + c →
      z ∈ ball x r ∩ {z : ℂ | 0 < (1 : ℝ) * ((u * z).re + c)} :=
    fun z hz h => ⟨hz, by simpa using h⟩
  have mm : ∀ z ∈ ball x r, (u * z).re + c < 0 →
      z ∈ ball x r ∩ {z : ℂ | 0 < (-1 : ℝ) * ((u * z).re + c)} :=
    fun z hz h => ⟨hz, show (0 : ℝ) < _ by linarith⟩
  obtain ⟨zX, hzX, hzXb, hfX⟩ := sep_off (c := c) hu hX hxX hr
  obtain ⟨zY, hzY, hzYb, hfY⟩ := sep_off (c := c) hu hY hxY hr
  have hdz : ∀ z, z ∈ X → z ∈ Y → False := fun z h1 h2 => disjoint_left.1 hd h1 h2
  rcases half 1 with h1 | h1 <;> rcases half (-1) with h2 | h2
  · rcases hfY.lt_or_gt with h | h
    · exact (hdz _ (h2 (mm _ hzYb h)) hzY).elim
    · exact (hdz _ (h1 (mp _ hzYb h)) hzY).elim
  · exact Or.inl ⟨h1 (mp _ hbp hfp), h2 (mm _ hbm hfm)⟩
  · exact Or.inr ⟨h1 (mp _ hbp hfp), h2 (mm _ hbm hfm)⟩
  · rcases hfX.lt_or_gt with h | h
    · exact (hdz _ hzX (h2 (mm _ hzXb h))).elim
    · exact (hdz _ hzX (h1 (mp _ hzXb h))).elim

theorem sep_pick {X Y X' : Set ℂ} (hd : Disjoint X Y) {z : ℂ} (h : X' ⊆ X ∨ X' ⊆ Y)
    (hz' : z ∈ X') (hz : z ∈ X) : X' ⊆ X :=
  h.resolve_right fun h' => disjoint_left.1 hd hz (h' hz')

theorem sep_trans {X Y X' Y' : Set ℂ} (hd : Disjoint X Y) {bp bm p q : ℂ}
    (h1 : (bp ∈ X' ∧ bm ∈ Y') ∨ (bp ∈ Y' ∧ bm ∈ X'))
    (h2 : (bp ∈ X ∧ bm ∈ Y) ∨ (bp ∈ Y ∧ bm ∈ X)) (h3 : X' ⊆ X ∨ X' ⊆ Y)
    (h4 : Y' ⊆ X ∨ Y' ⊆ Y) (h5 : (p ∈ X' ∧ q ∈ Y') ∨ (p ∈ Y' ∧ q ∈ X')) :
    (p ∈ X ∧ q ∈ Y) ∨ (p ∈ Y ∧ q ∈ X) := by
  have fin : ∀ S T : Set ℂ, (S = X ∧ T = Y) ∨ (S = Y ∧ T = X) → X' ⊆ S → Y' ⊆ T →
      (p ∈ X ∧ q ∈ Y) ∨ (p ∈ Y ∧ q ∈ X) := by
    rintro S T (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hx hy <;> rcases h5 with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact Or.inl ⟨hx c1, hy c2⟩
    · exact Or.inr ⟨hy c1, hx c2⟩
    · exact Or.inr ⟨hx c1, hy c2⟩
    · exact Or.inl ⟨hy c1, hx c2⟩
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact fin X Y (Or.inl ⟨rfl, rfl⟩) (sep_pick hd h3 a1 b1) (sep_pick hd.symm h4.symm a2 b2)
  · exact fin Y X (Or.inr ⟨rfl, rfl⟩) (sep_pick hd.symm h3.symm a1 b1) (sep_pick hd h4 a2 b2)
  · exact fin Y X (Or.inr ⟨rfl, rfl⟩) (sep_pick hd.symm h3.symm a2 b2) (sep_pick hd h4 a1 b1)
  · exact fin X Y (Or.inl ⟨rfl, rfl⟩) (sep_pick hd h3 a2 b2) (sep_pick hd.symm h4.symm a1 b1)

/-- A crosscut segment of one half `A ∪ P` of a theta split, on the line of `P`, is a crosscut
of `J` with the same endpoints. -/
theorem sep_crosscut_of_half (hth : Theta) {u : ℂ} {c : ℝ} (hu : u ≠ 0) {J A B : Set ℂ}
    {a b : ℂ} (hJ : IsJordan J) (hcc : IsCrosscut J (segment ℝ a b) a b)
    (ha : (u * a).re + c = 0) (hb : (u * b).re + c = 0) (hs : IsSplit J A B a b) {a' b' : ℂ}
    (hQ : IsCrosscut (A ∪ segment ℝ a b) (segment ℝ a' b') a' b') (ha' : (u * a').re + c = 0)
    (hb' : (u * b').re + c = 0) : IsCrosscut J (segment ℝ a' b') a' b' := by
  obtain ⟨-, -, -, hins, -⟩ := hth.2 J _ A B a b hJ hcc hs
  obtain ⟨harc, ha'K, hb'K, hsub⟩ := hQ
  have hab := IsArc.ne hcc.1
  have hne := IsArc.ne harc
  have hA : A ⊆ J := hs.2.2.1 ▸ subset_union_left
  have hQP : ∀ z ∈ segment ℝ a' b', z ≠ a' → z ≠ b' → z ∉ segment ℝ a b := by
    intro z hz h1 h2 hzP
    have := hsub ⟨hz, by simp [h1, h2]⟩
    exact this.1 (Or.inr hzP)
  have hend : ∀ {x y : ℂ}, x ≠ y → (u * y).re + c = 0 →
      (∀ z ∈ segment ℝ x y, z ≠ x → z ≠ y → z ∉ segment ℝ a b) → x ∈ A ∪ segment ℝ a b →
      x ∈ J := by
    intro x y hxy hy hQ' hx
    rcases hx with hx | hx
    · exact hA hx
    · rcases endpoint_eq hu hab hxy ha hb hy hQ' hx with rfl | rfl
      · exact hcc.2.1
      · exact hcc.2.2.1
  refine ⟨harc, hend hne hb' hQP ha'K, ?_, ?_⟩
  · exact hend hne.symm ha' (fun z hz h1 h2 => hQP z (segment_symm ℝ a' b' ▸ hz) h2 h1) hb'K
  · intro z hz
    rw [hins]
    exact Or.inl (Or.inl (hsub hz))

/-- Separation transfer (`SepMono`) from the Jordan curve theorem and the theta lemma. -/
theorem sepMono (hjct : JCT) (hth : Theta) : ∀ u c, ‖u‖ = 1 → SepMono u c := by
  intro u c hu J A B Q a b p q hJ hcc ha hb hs hQ hp hq hS S hSsub hSc hpS hqS
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨hK, -, -, hinsJK, -⟩ := hth.2 J _ A B a b hJ hcc hs
  have hKJ : ins (A ∪ segment ℝ a b) ⊆ ins J := by
    rw [hinsJK]; exact subset_union_left.trans subset_union_left
  obtain ⟨a', b', rfl, hccK, ha', hb'⟩ := hQ
  have hccJ := sep_crosscut_of_half hth hu0 hJ hcc ha hb hs hccK ha' hb'
  have hne := IsArc.ne hccK.1
  obtain ⟨A₁, B₁, hs₁⟩ := hth.1 _ a' b' hK hccK.2.1 hccK.2.2.1 hne
  obtain ⟨A₂, B₂, hs₂⟩ := hth.1 J a' b' hJ hccJ.2.1 hccJ.2.2.1 hne
  obtain ⟨hKA, hKB, hdK, hinsK, -⟩ := hth.2 _ _ A₁ B₁ a' b' hK hccK hs₁
  obtain ⟨hJA, hJB, hdJ, hinsJ, -⟩ := hth.2 J _ A₂ B₂ a' b' hJ hccJ hs₂
  obtain ⟨oX', cX', -, fX', -⟩ := hjct _ hKA
  obtain ⟨oY', cY', -, fY', -⟩ := hjct _ hKB
  obtain ⟨oX, -, -, fX, -⟩ := hjct _ hJA
  obtain ⟨oY, -, -, fY, -⟩ := hjct _ hJB
  have miss : ∀ (C : Set ℂ) z, z ∈ ins (C ∪ segment ℝ a' b') → z ∉ segment ℝ a' b' :=
    fun C z hz hzQ => hz.1 (Or.inr hzQ)
  have cover : ∀ {L X Y : Set ℂ}, ins L = X ∪ Y ∪ (segment ℝ a' b' \ {a', b'}) →
      ∀ z ∈ ins L, z ∉ segment ℝ a' b' → z ∈ X ∪ Y := by
    intro L X Y h z hz hzQ
    rw [h] at hz
    rcases hz with hz | hz
    · exact hz
    · exact absurd hz.1 hzQ
  have fQ : ∀ z ∈ segment ℝ a' b', (u * z).re + c = 0 :=
    fun z hz => f_zero_of_mem_segment ha' hb' hz
  have hX'K : ins (A₁ ∪ segment ℝ a' b') ⊆ ins (A ∪ segment ℝ a b) := by
    rw [hinsK]; exact subset_union_left.trans subset_union_left
  have hY'K : ins (B₁ ∪ segment ℝ a' b') ⊆ ins (A ∪ segment ℝ a b) := by
    rw [hinsK]; exact subset_union_right.trans subset_union_left
  have nX' : ¬ (p ∈ ins (A₁ ∪ segment ℝ a' b') ∧ q ∈ ins (A₁ ∪ segment ℝ a' b')) :=
    fun h => hS _ (fun z hz => ⟨hX'K hz, miss _ _ hz⟩) cX'.isPreconnected h.1 h.2
  have nY' : ¬ (p ∈ ins (B₁ ∪ segment ℝ a' b') ∧ q ∈ ins (B₁ ∪ segment ℝ a' b')) :=
    fun h => hS _ (fun z hz => ⟨hY'K hz, miss _ _ hz⟩) cY'.isPreconnected h.1 h.2
  have h5 : (p ∈ ins (A₁ ∪ segment ℝ a' b') ∧ q ∈ ins (B₁ ∪ segment ℝ a' b')) ∨
      (p ∈ ins (B₁ ∪ segment ℝ a' b') ∧ q ∈ ins (A₁ ∪ segment ℝ a' b')) := by
    rcases cover hinsK p hp.1 hp.2 with h | h <;> rcases cover hinsK q hq.1 hq.2 with h' | h'
    · exact (nX' ⟨h, h'⟩).elim
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact (nY' ⟨h, h'⟩).elim
  have side : ∀ C : Set ℂ, IsPreconnected (ins (C ∪ segment ℝ a' b')) →
      ins (C ∪ segment ℝ a' b') ⊆ ins (A ∪ segment ℝ a b) →
      ins (C ∪ segment ℝ a' b') ⊆ ins (A₂ ∪ segment ℝ a' b') ∨
        ins (C ∪ segment ℝ a' b') ⊆ ins (B₂ ∪ segment ℝ a' b') :=
    fun C hc hsub => hc.subset_or_subset oX oY hdJ
      (fun z hz => cover hinsJ z (hKJ (hsub hz)) (miss _ _ hz))
  obtain ⟨x, hxQ, hxK, -⟩ := exists_mem_ins_of_crosscut hccK {a', b'} (toFinite _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hjct _ hK).1 x hxK
  have hfx := fQ x hxQ
  have hbp : x + ((r / 2 : ℝ) : ℂ) * (starRingEnd ℂ) u ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_conj, hu,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hbm : x + ((-(r / 2) : ℝ) : ℂ) * (starRingEnd ℂ) u ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_conj, hu,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hfp : 0 < (u * (x + ((r / 2 : ℝ) : ℂ) * (starRingEnd ℂ) u)).re + c := by
    rw [sep_shift hu]; linarith
  have hfm : (u * (x + ((-(r / 2) : ℝ) : ℂ) * (starRingEnd ℂ) u)).re + c < 0 := by
    rw [sep_shift hu]; linarith
  have hsubK : ∀ z ∈ ball x r, (u * z).re + c ≠ 0 →
      z ∈ ins (A₁ ∪ segment ℝ a' b') ∪ ins (B₁ ∪ segment ℝ a' b') :=
    fun z hz hf => cover hinsK z (hball hz) (fun hzQ => hf (fQ z hzQ))
  have hsubJ : ∀ z ∈ ball x r, (u * z).re + c ≠ 0 →
      z ∈ ins (A₂ ∪ segment ℝ a' b') ∪ ins (B₂ ∪ segment ℝ a' b') :=
    fun z hz hf => cover hinsJ z (hKJ (hball hz)) (fun hzQ => hf (fQ z hzQ))
  have cl : ∀ C : Set ℂ, frontier (ins (C ∪ segment ℝ a' b')) = C ∪ segment ℝ a' b' →
      x ∈ closure (ins (C ∪ segment ℝ a' b')) :=
    fun C h => frontier_subset_closure (by rw [h]; exact Or.inr hxQ)
  have h1 := sep_local hu oX' oY' hdK hr hsubK (cl _ fX') (cl _ fY') hbp hfp hbm hfm
  have h2 := sep_local hu oX oY hdJ hr hsubJ (cl _ fX) (cl _ fY) hbp hfp hbm hfm
  have h := sep_trans hdJ h1 h2 (side _ cX'.isPreconnected hX'K)
    (side _ cY'.isPreconnected hY'K) h5
  have hS' : S ⊆ ins (A₂ ∪ segment ℝ a' b') ∪ ins (B₂ ∪ segment ℝ a' b') :=
    fun z hz => cover hinsJ z (hSsub hz).1 (hSsub hz).2
  rcases hSc.subset_or_subset oX oY hdJ hS' with h' | h' <;> rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact disjoint_left.1 hdJ (h' hqS) e2
  · exact disjoint_left.1 hdJ (h' hpS) e1
  · exact disjoint_left.1 hdJ e1 (h' hpS)
  · exact disjoint_left.1 hdJ e2 (h' hqS)

/-- `CutInd` from finiteness and existence of essential chords, given JCT and Theta. -/
theorem sep_cutInd (hjct : JCT) (hth : Theta)
    (hfin : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J, IsJordan J →
      {P | Ess u c δ J P}.Finite)
    (hex : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J, IsJordan J →
      ¬ OneSided J (fun z => (u * z).re + c) δ → ∃ P, Ess u c δ J P) : CutInd :=
  cutInd_of_parts hth hfin hex (sepMono hjct hth)

/-- `γ ∘ exp` is an arc on a parameter segment of length `< 2π`. -/
theorem fin_isArc {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) (hlt : |x₁ - x₀| < 2 * Real.pi) :
    IsArc ((fun x => γ (Circle.exp x)) '' segment ℝ x₀ x₁) (γ (Circle.exp x₀))
      (γ (Circle.exp x₁)) := by
  refine ⟨fun t => γ (Circle.exp (x₀ + (t : ℝ) • (x₁ - x₀))), by fun_prop, ?_, ?_, by simp,
    by simp⟩
  · intro s t hst
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj hst)
    simp only [smul_eq_mul] at hm
    have hd : ((s : ℝ) - t) * (x₁ - x₀) = m * (2 * Real.pi) := by linarith
    have hs := s.2
    have ht := t.2
    simp only [unitInterval, mem_Icc] at hs ht
    have hb : |((s : ℝ) - t) * (x₁ - x₀)| < 2 * Real.pi := by
      rw [abs_mul]
      have : |(s : ℝ) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ 1 * |x₁ - x₀| := by gcongr
        _ < _ := by linarith
    rw [hd, abs_mul, abs_of_pos Real.two_pi_pos] at hb
    have hm1 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    have hm0 : m = 0 := by
      have : |m| < 1 := by exact_mod_cast hm1
      exact Int.abs_lt_one_iff.mp this
    subst hm0
    simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hd
    rcases hd with h | h
    · exact Subtype.ext (by linarith)
    · exact absurd (by linarith : x₁ = x₀) (Ne.symm hne)
  · rw [segment_eq_image']
    ext z; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, t.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩

/-- The split of `range γ` at two parameters `σ < τ < σ + 2π`. -/
theorem fin_split {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    {σ τ : ℝ} (h1 : σ < τ) (h2 : τ < σ + 2 * Real.pi) :
    IsSplit (range γ) ((fun x => γ (Circle.exp x)) '' Icc σ τ)
      ((fun x => γ (Circle.exp x)) '' Icc τ (σ + 2 * Real.pi)) (γ (Circle.exp σ))
      (γ (Circle.exp τ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := fin_isArc hγ hinj h1.ne (by rw [abs_of_pos (by linarith)]; linarith [Real.pi_pos])
    rwa [segment_eq_Icc h1.le] at this
  · have := fin_isArc hγ hinj (x₀ := σ + 2 * Real.pi) (x₁ := τ) (by linarith)
      (by rw [abs_of_neg (by linarith)]; linarith)
    rwa [segment_symm, segment_eq_Icc h2.le, Circle.exp_add_two_pi] at this
  · ext z; constructor
    · rintro (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) <;> exact mem_range_self _
    · rintro ⟨w, rfl⟩
      obtain ⟨x, rfl⟩ := Circle.exp_surjective w
      obtain ⟨y, hy, hyx⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos x σ
      rw [hyx]
      rcases le_total y τ with h | h
      · exact Or.inl ⟨y, ⟨hy.1, h⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨h, hy.2.le⟩, rfl⟩
  · ext z; constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj hxy)
      have hm0 : (-1 : ℝ) < m := by
        by_contra h; push Not at h
        nlinarith [hx.2, hy.1, Real.two_pi_pos]
      have hm1 : (m : ℝ) < 2 := by
        by_contra h; push Not at h
        nlinarith [hx.1, hy.2, Real.two_pi_pos]
      have hm0' : -1 < m := by exact_mod_cast hm0
      have hm1' : m < 2 := by exact_mod_cast hm1
      have hm2 : m = 0 ∨ m = 1 := by omega
      rcases hm2 with rfl | rfl
      · right; simp only [Int.cast_zero, zero_mul, add_zero] at hm
        rw [mem_singleton_iff, (le_antisymm hx.2 (hm ▸ hy.1) : x = τ)]
      · left; simp only [Int.cast_one, one_mul] at hm
        rw [(le_antisymm (by linarith [hy.2]) hx.1 : x = σ)]
    · rintro (rfl | rfl)
      · exact ⟨⟨σ, left_mem_Icc.2 h1.le, rfl⟩,
          ⟨σ + 2 * Real.pi, right_mem_Icc.2 h2.le, by simp⟩⟩
      · exact ⟨⟨τ, right_mem_Icc.2 h1.le, rfl⟩, ⟨τ, left_mem_Icc.2 h2.le, rfl⟩⟩

theorem fin_abs_le {u a z : ℂ} {c : ℝ} (hu : ‖u‖ = 1) (ha : (u * a).re + c = 0) :
    |(u * z).re + c| ≤ dist z a := by
  have : (u * z).re + c = (u * (z - a)).re := by rw [mul_sub, Complex.sub_re]; linarith
  rw [this, dist_eq_norm]
  calc |(u * (z - a)).re| ≤ ‖u * (z - a)‖ := Complex.abs_re_le_norm _
    _ = ‖z - a‖ := by rw [norm_mul, hu, one_mul]

theorem fin_dist_le {a b a' b' : ℂ} (h : segment ℝ a b ⊆ segment ℝ a' b') :
    dist a b ≤ dist a' b' := by
  have ha : a ∈ segment ℝ a' b' := h (left_mem_segment ℝ a b)
  have hb : b ∈ segment ℝ a' b' := h (right_mem_segment ℝ a b)
  have h1 : a' ∈ closedBall a (dist a' b') := by
    rw [mem_closedBall, dist_comm]; exact segment_subset_closedBall_left a' b' ha
  have h2 : b' ∈ closedBall a (dist a' b') := by
    rw [mem_closedBall, dist_comm]; exact segment_subset_closedBall_right a' b' ha
  have := (convex_closedBall a (dist a' b')).segment_subset h1 h2 hb
  rw [mem_closedBall, dist_comm] at this
  exact this

/-- Essential chords have length bounded below. -/
theorem fin_len (hjct : JCT) (hth : Theta) {u : ℂ} {c δ : ℝ} (hu : ‖u‖ = 1) (hδ : 0 < δ)
    {J : Set ℂ} (hJ : IsJordan J) : ∃ η > 0, ∀ a b, IsCrosscut J (segment ℝ a b) a b →
      (u * a).re + c = 0 → (u * b).re + c = 0 → Ess u c δ J (segment ℝ a b) →
      η ≤ dist a b := by
  have hJ' := hJ
  obtain ⟨γ, hγc, hγi, rfl⟩ := hJ
  set g : ℝ → ℂ := fun x => γ (Circle.exp x) with hg
  have hgc : Continuous g := by fun_prop
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hgc.continuousOn (s := Icc 0 (4 * Real.pi)))
  obtain ⟨ε, hε, hεg⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  set D : Set (ℝ × ℝ) := {p | 0 ≤ p.1} ∩ {p | p.1 ≤ 2 * Real.pi} ∩ {p | p.1 + ε ≤ p.2} ∩
    {p | p.2 ≤ p.1 + 2 * Real.pi - ε} with hD
  have hDc : IsCompact D := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 4 * Real.pi))).of_isClosed_subset ?_ ?_
    · refine ((IsClosed.inter ?_ ?_).inter ?_).inter ?_ <;>
        exact isClosed_le (by fun_prop) (by fun_prop)
    · rintro p ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      simp only [mem_ofPred_eq] at h1 h2 h3 h4
      exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩
  have hne : ∀ p ∈ D, g p.1 ≠ g p.2 := by
    rintro p ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ he
    simp only [mem_ofPred_eq] at h1 h2 h3 h4
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hγi he.symm)
    have hpos : (0 : ℝ) < m := by
      by_contra h; push Not at h; nlinarith [Real.two_pi_pos]
    have hlt : (m : ℝ) < 1 := by
      by_contra h; push Not at h; nlinarith [Real.two_pi_pos]
    have : (0 : ℤ) < m := by exact_mod_cast hpos
    have : m < 1 := by exact_mod_cast hlt
    omega
  obtain ⟨η, hη, hηD⟩ : ∃ η > 0, ∀ p ∈ D, η ≤ dist (g p.1) (g p.2) := by
    rcases D.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨p₀, hp₀, hmin⟩ := hDc.exists_isMinOn h (f := fun p : ℝ × ℝ => dist (g p.1) (g p.2))
        ((hgc.comp continuous_fst).dist (hgc.comp continuous_snd)).continuousOn
      exact ⟨_, dist_pos.2 (hne p₀ hp₀), fun p hp => isMinOn_iff.1 hmin p hp⟩
  refine ⟨η, hη, fun a b hcc ha hb hP => ?_⟩
  obtain ⟨sa, rfl⟩ := hcc.2.1
  obtain ⟨sb, rfl⟩ := hcc.2.2.1
  obtain ⟨xa, rfl⟩ := Circle.exp_surjective sa
  obtain ⟨xb, rfl⟩ := Circle.exp_surjective sb
  obtain ⟨σ, hσ, hσe⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos xa
  obtain ⟨τ, hτ, hτe⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos xb σ
  simp only [hσe, hτe] at hcc hP ha hb ⊢
  have hστ : σ ≠ τ := fun h => IsArc.ne hcc.1 (by rw [h])
  have h1 : σ < τ := lt_of_le_of_ne hτ.1 hστ
  have hs := fin_split hγc hγi h1 hτ.2
  have hI : ∀ x ∈ Icc σ (σ + 2 * Real.pi), x ∈ Icc 0 (4 * Real.pi) := fun x hx =>
    ⟨by linarith [hσ.1, hx.1], by linarith [hσ.2, hx.2]⟩
  have hσI : σ ∈ Icc σ (σ + 2 * Real.pi) := ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
  have hσI' : σ + 2 * Real.pi ∈ Icc σ (σ + 2 * Real.pi) :=
    ⟨by linarith [Real.two_pi_pos], le_rfl⟩
  have hA : σ + ε ≤ τ := by
    obtain ⟨z, ⟨x, hx, rfl⟩, hfz⟩ := exists_far_of_ess hjct hth hu hδ.le hJ' hcc ha hb hs hP
    by_contra hcon; push Not at hcon
    have hxI : x ∈ Icc σ (σ + 2 * Real.pi) := ⟨hx.1, by linarith [hx.2, hτ.2]⟩
    have hd := hεg x (hI x hxI) σ (hI σ hσI)
      (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
    have := fin_abs_le (z := g x) hu ha
    linarith
  have hB : τ ≤ σ + 2 * Real.pi - ε := by
    obtain ⟨z, ⟨x, hx, rfl⟩, hfz⟩ :=
      exists_far_of_ess hjct hth hu hδ.le hJ' hcc ha hb (IsSplit.symm hs) hP
    by_contra hcon; push Not at hcon
    have hxI : x ∈ Icc σ (σ + 2 * Real.pi) := ⟨by linarith [hx.1], hx.2⟩
    have hd := hεg x (hI x hxI) _ (hI _ hσI')
      (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1])
    have := fin_abs_le (z := g x) hu ha
    have hper : g (σ + 2 * Real.pi) = g σ := by simp [hg]
    rw [hper] at hd
    linarith
  exact hηD (σ, τ) ⟨⟨⟨hσ.1, hσ.2.le⟩, hA⟩, hB⟩

/-- Finiteness of essential chords, in the form of the argument `hfin` of `cutInd_of_parts`. -/
theorem hfin (hjct : JCT) (hth : Theta) : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ →
    ∀ J, IsJordan J → {P | Ess u c δ J P}.Finite := by
  intro u c δ hu hδ J hJ
  obtain ⟨η, hη, hlen⟩ := fin_len hjct hth hu hδ hJ
  have hJc : IsCompact J := by
    obtain ⟨γ, hγc, -, rfl⟩ := hJ; exact isCompact_range hγc
  obtain ⟨R, hR⟩ := hJc.isBounded.exists_norm_le
  refine chords_finite hu hη (ins_subset_ball hR) _ (fun P hP => hP.1) ?_
  intro P hP a b hPab
  obtain ⟨a', b', hP', hcc, ha, hb⟩ := hP.1
  have h := hlen a' b' (hP' ▸ hcc) ha hb (hP' ▸ hP)
  exact h.trans (fin_dist_le (hPab ▸ hP' ▸ subset_rfl))

example (hjct : JCT) (hth : Theta)
    (hex : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J, IsJordan J →
      ¬ OneSided J (fun z => (u * z).re + c) δ → ∃ P, Ess u c δ J P)
    (hsep : ∀ (u : ℂ) (c : ℝ), ‖u‖ = 1 → SepMono u c) : CutInd :=
  cutInd_of_parts hth (hfin hjct hth) hex hsep

theorem ex_f_sub {u : ℂ} (hu : ‖u‖ = 1) (c : ℝ) (w z : ℂ) :
    |((u * w).re + c) - ((u * z).re + c)| ≤ dist w z := by
  have : ((u * w).re + c) - ((u * z).re + c) = (u * (w - z)).re := by
    rw [mul_sub, Complex.sub_re]; ring
  rw [this, dist_eq_norm]
  calc _ ≤ ‖u * (w - z)‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul, hu, one_mul]

theorem ex_convex_pos (u : ℂ) (c : ℝ) : Convex ℝ {z : ℂ | 0 < (u * z).re + c} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq] at *
  have e : u * (a • x + b • y) = (a : ℂ) * (u * x) + (b : ℂ) * (u * y) := by
    simp only [Complex.real_smul]; ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have : a * ((u * x).re + c) + b * ((u * y).re + c) =
      a * (u * x).re + b * (u * y).re + c := by
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  rw [← this]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]

theorem ex_comp {G S : Set ℂ} {p w : ℂ} (hS : IsPreconnected S) (hSG : S ⊆ G) (hw : w ∈ S)
    (hwC : w ∈ connectedComponentIn G p) : S ⊆ connectedComponentIn G p := by
  rw [connectedComponentIn_eq hwC]; exact hS.subset_connectedComponentIn hw hSG

theorem ex_mul_conj {u : ℂ} (hu : ‖u‖ = 1) : u * (starRingEnd ℂ) u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp

/-- A point of the line in a disc is a limit of the positive half-disc. -/
theorem ex_mem_closure_half {u : ℂ} (hu : ‖u‖ = 1) (c : ℝ) {x z : ℂ} {r : ℝ}
    (hx : x ∈ ball z r) (hfx : 0 ≤ (u * x).re + c) :
    x ∈ closure (ball z r ∩ {w | 0 < (u * w).re + c}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hd : dist x z < r := hx
  set t := min (ε / 2) ((r - dist x z) / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ ε / 2 := min_le_left _ _
  have ht2 : t ≤ (r - dist x z) / 2 := min_le_right _ _
  have hdist : dist x (x + (t : ℂ) * (starRingEnd ℂ) u) = t := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_conj, hu,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, mul_one]
  refine ⟨x + (t : ℂ) * (starRingEnd ℂ) u, ⟨?_, ?_⟩, by rw [hdist]; linarith⟩
  · rw [mem_ball]
    calc dist (x + (t : ℂ) * (starRingEnd ℂ) u) z
        ≤ dist (x + (t : ℂ) * (starRingEnd ℂ) u) x + dist x z := dist_triangle _ _ _
      _ < r := by rw [dist_comm, hdist]; linarith
  · have : u * (x + (t : ℂ) * (starRingEnd ℂ) u) =
        u * x + (t : ℂ) * (u * (starRingEnd ℂ) u) := by ring
    simp only [mem_setOf_eq]
    rw [this, ex_mul_conj hu, mul_one, Complex.add_re, Complex.ofReal_re]
    linarith

/-- Near a point of `ℓ` in the closure of a component `C` of `ins J ∩ {f > 0}`, the positive
half-disc lies in `C`. -/
theorem ex_half_sub {J : Set ℂ} (hopen : IsOpen (ins J)) {u : ℂ} {c : ℝ} {p x : ℂ}
    (hx : x ∈ ins J)
    (hxC : x ∈ closure (connectedComponentIn (ins J ∩ {z | 0 < (u * z).re + c}) p)) :
    ∃ r > 0, ball x r ⊆ ins J ∧ ball x r ∩ {z | 0 < (u * z).re + c} ⊆
      connectedComponentIn (ins J ∩ {z | 0 < (u * z).re + c}) p := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hopen x hx
  obtain ⟨w, hwC, hw⟩ := Metric.mem_closure_iff.1 hxC r hr
  have hwG := connectedComponentIn_subset _ _ hwC
  refine ⟨r, hr, hb, ex_comp ((convex_ball x r).inter (ex_convex_pos u c)).isPreconnected
    (inter_subset_inter_left _ hb) ⟨by rw [mem_ball, dist_comm]; exact hw, hwG.2⟩ hwC⟩

/-- Points of the line near an inner point of a chord lie on the open chord. -/
theorem ex_line_near {u : ℂ} (hu : u ≠ 0) {c : ℝ} {a b x : ℂ} (hab : a ≠ b)
    (ha : (u * a).re + c = 0) (hb : (u * b).re + c = 0) (hx : x ∈ openSegment ℝ a b) :
    ∃ r > 0, ∀ w ∈ ball x r, (u * w).re + c = 0 → w ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image'] at hx
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hx
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  refine ⟨min θ (1 - θ) * ‖b - a‖, mul_pos (lt_min h0 (by linarith)) hn, ?_⟩
  intro w hw hfw
  obtain ⟨s, rfl⟩ := line_param hu hab ha hb hfw
  rw [mem_ball, dist_eq_norm] at hw
  have e : a + (s : ℂ) * (b - a) - (a + θ • (b - a)) = ((s - θ : ℝ) : ℂ) * (b - a) := by
    simp only [Complex.real_smul]; push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hw
  have hlt : |s - θ| < min θ (1 - θ) := lt_of_mul_lt_mul_right hw hn.le
  have hm1 := min_le_left θ (1 - θ)
  have hm2 := min_le_right θ (1 - θ)
  have := abs_lt.1 hlt
  rw [openSegment_eq_image']
  exact ⟨s, ⟨by linarith, by linarith⟩, by simp only [Complex.real_smul]⟩

theorem ex_oseg_ins {J : Set ℂ} {a b : ℂ} (hcc : IsCrosscut J (segment ℝ a b) a b) :
    openSegment ℝ a b ⊆ ins J := by
  intro x hx
  have hab := IsArc.ne hcc.1
  refine hcc.2.2.2 ⟨openSegment_subset_segment _ _ _ hx, ?_⟩
  rintro (rfl | rfl)
  · exact hab (left_mem_openSegment_iff.1 hx)
  · exact hab (right_mem_openSegment_iff.1 hx)

/-- The two theta sides of a chord. -/
theorem ex_theta (hjct : JCT) (hth : Theta) {J A B : Set ℂ} {a b : ℂ} (hJ : IsJordan J)
    (hcc : IsCrosscut J (segment ℝ a b) a b) (hs : IsSplit J A B a b) :
    IsOpen (ins (A ∪ segment ℝ a b)) ∧ IsOpen (ins (B ∪ segment ℝ a b)) ∧
    Disjoint (ins (A ∪ segment ℝ a b)) (ins (B ∪ segment ℝ a b)) ∧
    (∀ w ∈ ins J, w ∉ segment ℝ a b → w ∈ ins (A ∪ segment ℝ a b) ∪ ins (B ∪ segment ℝ a b)) ∧
    segment ℝ a b ⊆ frontier (ins (A ∪ segment ℝ a b)) ∧
    segment ℝ a b ⊆ frontier (ins (B ∪ segment ℝ a b)) ∧
    ins (B ∪ segment ℝ a b) ⊆ ins J := by
  obtain ⟨hjX, hjY, hdisj, hins, -⟩ := hth.2 J _ A B a b hJ hcc hs
  obtain ⟨hoX, -, -, hfX, -⟩ := hjct _ hjX
  obtain ⟨hoY, -, -, hfY, -⟩ := hjct _ hjY
  refine ⟨hoX, hoY, hdisj, fun w hw hwP => ?_, by rw [hfX]; exact subset_union_right,
    by rw [hfY]; exact subset_union_right,
    fun w hw => by rw [hins]; exact Or.inl (Or.inr hw)⟩
  rw [hins] at hw
  rcases hw with h | h
  · exact h
  · exact absurd h.1 hwP

theorem ex_bad {X Y S : Set ℂ} {x u : ℂ} {c r : ℝ} (hr : 0 < r)
    (hl : ∀ w ∈ ball x r, (u * w).re + c = 0 → w ∈ S) (hYS : Disjoint Y S) (hXY : Disjoint X Y)
    (hxY : x ∈ closure Y) (h1 : ball x r ∩ {w | 0 < (u * w).re + c} ⊆ X)
    (h2 : ball x r ∩ {w | 0 < (-u * w).re + -c} ⊆ X) : False := by
  obtain ⟨y, hyY, hy⟩ := Metric.mem_closure_iff.1 hxY r hr
  have hyb : y ∈ ball x r := by rw [mem_ball, dist_comm]; exact hy
  rcases lt_trichotomy 0 ((u * y).re + c) with h | h | h
  · exact disjoint_left.1 hXY (h1 ⟨hyb, h⟩) hyY
  · exact disjoint_left.1 hYS hyY (hl y hyb h.symm)
  · exact disjoint_left.1 hXY
      (h2 ⟨hyb, by simp only [mem_setOf_eq, neg_mul, Complex.neg_re]; linarith⟩) hyY

/-- Local picture at an inner point of a chord: one half-disc in each theta side. -/
theorem ex_local (hjct : JCT) (hth : Theta) {J A B : Set ℂ} {a b x u : ℂ} {c : ℝ}
    (hu : ‖u‖ = 1) (hJ : IsJordan J) (hcc : IsCrosscut J (segment ℝ a b) a b)
    (ha : (u * a).re + c = 0) (hb : (u * b).re + c = 0) (hs : IsSplit J A B a b)
    (hx : x ∈ openSegment ℝ a b) :
    ∃ r > 0, ball x r ⊆ ins J ∧
      ((ball x r ∩ {w | 0 < (u * w).re + c} ⊆ ins (A ∪ segment ℝ a b) ∧
        ball x r ∩ {w | 0 < (-u * w).re + -c} ⊆ ins (B ∪ segment ℝ a b)) ∨
      (ball x r ∩ {w | 0 < (u * w).re + c} ⊆ ins (B ∪ segment ℝ a b) ∧
        ball x r ∩ {w | 0 < (-u * w).re + -c} ⊆ ins (A ∪ segment ℝ a b))) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨hoX, hoY, hdisj, hside, hfX, hfY, -⟩ := ex_theta hjct hth hJ hcc hs
  obtain ⟨hoJ, -⟩ := hjct J hJ
  have hxJ := ex_oseg_ins hcc hx
  obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.1 hoJ x hxJ
  obtain ⟨r2, hr2, hl⟩ := ex_line_near hu0 (IsArc.ne hcc.1) ha hb hx
  have hr : 0 < min r1 r2 := lt_min hr1 hr2
  have hbr1 : ball x (min r1 r2) ⊆ ball x r1 := ball_subset_ball (min_le_left _ _)
  have hbr2 : ball x (min r1 r2) ⊆ ball x r2 := ball_subset_ball (min_le_right _ _)
  have hl' : ∀ w ∈ ball x (min r1 r2), (u * w).re + c = 0 → w ∈ openSegment ℝ a b :=
    fun w hw h => hl w (hbr2 hw) h
  have hside' : ∀ w ∈ ball x (min r1 r2), (u * w).re + c ≠ 0 →
      w ∈ ins (A ∪ segment ℝ a b) ∪ ins (B ∪ segment ℝ a b) :=
    fun w hw hfw => hside w (hb1 (hbr1 hw)) (fun h => hfw (f_zero_of_mem_segment ha hb h))
  have hxs : x ∈ segment ℝ a b := openSegment_subset_segment _ _ _ hx
  have hxX := frontier_subset_closure (hfX hxs)
  have hxY := frontier_subset_closure (hfY hxs)
  have hYS : Disjoint (ins (B ∪ segment ℝ a b)) (openSegment ℝ a b) :=
    disjoint_left.2 fun w hw hw' => hw.1 (Or.inr (openSegment_subset_segment _ _ _ hw'))
  have hXS : Disjoint (ins (A ∪ segment ℝ a b)) (openSegment ℝ a b) :=
    disjoint_left.2 fun w hw hw' => hw.1 (Or.inr (openSegment_subset_segment _ _ _ hw'))
  have hP1 := ((convex_ball x (min r1 r2)).inter (ex_convex_pos u c)).isPreconnected
  have hP2 := ((convex_ball x (min r1 r2)).inter (ex_convex_pos (-u) (-c))).isPreconnected
  have hc1 := hP1.subset_or_subset hoX hoY hdisj (fun w hw => hside' w hw.1 hw.2.ne')
  have hc2 := hP2.subset_or_subset hoX hoY hdisj (fun w hw => hside' w hw.1 (by
    have := hw.2; simp only [mem_setOf_eq, neg_mul, Complex.neg_re] at this
    intro h0; linarith))
  refine ⟨min r1 r2, hr, hbr1.trans hb1, ?_⟩
  rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
  · exact (ex_bad hr hl' hYS hdisj hxY h1 h2).elim
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact (ex_bad hr hl' hXS hdisj.symm hxX h1 h2).elim

theorem ex_f_line {u a b : ℂ} {c : ℝ} (ha : (u * a).re + c = 0) (hb : (u * b).re + c = 0)
    (s : ℝ) : (u * (a + s • (b - a))).re + c = 0 := by
  have h : (u * b).re - (u * a).re = 0 := by linarith
  simp only [Complex.real_smul]
  rw [mul_add, mul_left_comm, Complex.add_re, Complex.re_ofReal_mul, mul_sub, Complex.sub_re, h,
    mul_zero]
  linarith

/-- If one inner point of a chord is in the closure of `C`, all of them are. -/
theorem ex_all {J : Set ℂ} (hopen : IsOpen (ins J)) {u : ℂ} (hu : ‖u‖ = 1) {c : ℝ}
    {p a b y : ℂ} (hcc : IsCrosscut J (segment ℝ a b) a b) (ha : (u * a).re + c = 0)
    (hb : (u * b).re + c = 0) (hy : y ∈ openSegment ℝ a b)
    (hyC : y ∈ closure (connectedComponentIn (ins J ∩ {z | 0 < (u * z).re + c}) p)) :
    openSegment ℝ a b ⊆ closure (connectedComponentIn (ins J ∩ {z | 0 < (u * z).re + c}) p) := by
  set C := connectedComponentIn (ins J ∩ {z | 0 < (u * z).re + c}) p with hC
  set g : ℝ → ℂ := fun θ => a + θ • (b - a) with hg
  have hgc : Continuous g := by fun_prop
  have hab := IsArc.ne hcc.1
  have hn : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set U := {t : ℝ | ∃ ε > 0, ∀ s : ℝ, |s - t| < ε → g s ∈ closure C} with hU
  have hK : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ closure C → t ∈ U := by
    intro t ht htC
    have hgt : g t ∈ ins J := ex_oseg_ins hcc (by rw [openSegment_eq_image']; exact ⟨t, ht, rfl⟩)
    obtain ⟨r, hr, -, hhalf⟩ := ex_half_sub hopen hgt htC
    refine ⟨r / ‖b - a‖, div_pos hr hn, fun s hs => ?_⟩
    have hsb : g s ∈ ball (g t) r := by
      rw [mem_ball, dist_eq_norm]
      have e : g s - g t = (s - t) • (b - a) := by simp only [hg]; rw [sub_smul]; abel
      rw [e, norm_smul, Real.norm_eq_abs]
      rwa [lt_div_iff₀ hn] at hs
    exact closure_mono hhalf (ex_mem_closure_half hu c hsb (ex_f_line ha hb s).symm.le)
  have hUo : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ε, hε, h⟩
    refine ⟨ε / 2, by linarith, fun t' ht' => ⟨ε / 2, by linarith, fun s hs => h s ?_⟩⟩
    rw [mem_ball, Real.dist_eq] at ht'
    calc |s - t| ≤ |s - t'| + |t' - t| := abs_sub_le _ _ _
      _ < ε := by linarith
  have hUsub : U ⊆ g ⁻¹' closure C := fun t ⟨ε, hε, h⟩ => h t (by simpa using hε)
  have hcl : closure U ⊆ g ⁻¹' closure C :=
    closure_minimal hUsub (isClosed_closure.preimage hgc)
  rw [openSegment_eq_image'] at hy
  obtain ⟨θ, hθ, rfl⟩ := hy
  have hsub : Ioo (0 : ℝ) 1 ⊆ U := isPreconnected_Ioo.subset_of_closure_inter_subset hUo
    ⟨θ, hθ, hK θ hθ hyC⟩ (fun t ⟨ht, ht'⟩ => hK t ht' (hcl ht))
  rw [openSegment_eq_image']
  rintro _ ⟨t, ht, rfl⟩
  exact hUsub (hsub ht)

/-- A curve that is not one-sided has an essential chord. -/
theorem hex (hjct : JCT) (hth : Theta) : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J,
    IsJordan J → ¬ OneSided J (fun z => (u * z).re + c) δ → ∃ P, Ess u c δ J P := by
  intro u c δ hu hδ J hJ hns
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨⟨p, hp, hfp⟩, ⟨q, hq, hfq⟩, -⟩ := exists_chord_of_not_oneSided hjct hJ hu hδ.le hns
  obtain ⟨hoJ, hcJ, -, -, -⟩ := hjct J hJ
  have hfc : Continuous fun z : ℂ => (u * z).re + c := by fun_prop
  set C := connectedComponentIn (ins J ∩ {z | 0 < (u * z).re + c}) p with hCdef
  have hCG : C ⊆ ins J ∩ {z | 0 < (u * z).re + c} := connectedComponentIn_subset _ _
  have hCo : IsOpen C := (hoJ.inter (isOpen_lt continuous_const hfc)).connectedComponentIn
  have hpC : p ∈ C := mem_connectedComponentIn ⟨hp, show 0 < (u * p).re + c by linarith⟩
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hclf : ∀ z ∈ closure C, 0 ≤ (u * z).re + c := fun z hz =>
    closure_minimal (fun w hw => (hCG hw).2.le) (isClosed_le continuous_const hfc) hz
  have hCside : ∀ a b A B, IsCrosscut J (segment ℝ a b) a b → (u * a).re + c = 0 →
      (u * b).re + c = 0 → IsSplit J A B a b →
      C ⊆ ins (A ∪ segment ℝ a b) ∨ C ⊆ ins (B ∪ segment ℝ a b) := by
    intro a b A B hcc ha hb hs
    obtain ⟨hoX, hoY, hdisj, hside, -⟩ := ex_theta hjct hth hJ hcc hs
    exact hCp.subset_or_subset hoX hoY hdisj fun w hw => hside w (hCG hw).1
      fun h => (hCG hw).2.ne' (f_zero_of_mem_segment ha hb h)
  let Good : ℂ → ℂ → Set ℂ → Set ℂ → Prop := fun a b A B =>
    IsCrosscut J (segment ℝ a b) a b ∧ (u * a).re + c = 0 ∧ (u * b).re + c = 0 ∧
      IsSplit J A B a b ∧ C ⊆ ins (A ∪ segment ℝ a b) ∧ openSegment ℝ a b ⊆ closure C
  have hgood : ∀ z ∈ ins J, (u * z).re + c = 0 → z ∈ closure C →
      ∃ a b A B, Good a b A B ∧ z ∈ openSegment ℝ a b := by
    intro z hzJ hfz hzC
    obtain ⟨a, b, hcc, ha, hb, hzs⟩ := exists_chord hjct hJ hu hzJ hfz
    obtain ⟨A, B, hs⟩ := hth.1 J a b hJ hcc.2.1 hcc.2.2.1 (IsArc.ne hcc.1)
    have hall := ex_all hoJ hu hcc ha hb hzs hzC
    rcases hCside a b A B hcc ha hb hs with h | h
    · exact ⟨a, b, A, B, ⟨hcc, ha, hb, hs, h, hall⟩, hzs⟩
    · exact ⟨a, b, B, A, ⟨hcc, ha, hb, IsSplit.symm hs, h, hall⟩, hzs⟩
  set W := (closure C ∩ ins J) ∪ ⋃ a, ⋃ b, ⋃ A, ⋃ B, ⋃ (_ : Good a b A B),
    ins (B ∪ segment ℝ a b) with hW
  have hYW : ∀ a b A B, Good a b A B → ins (B ∪ segment ℝ a b) ⊆ W := fun a b A B hg w hw =>
    Or.inr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, mem_iUnion.2 ⟨A, mem_iUnion.2 ⟨B,
      mem_iUnion.2 ⟨hg, hw⟩⟩⟩⟩⟩)
  have hCW : C ⊆ W := fun w hw => Or.inl ⟨subset_closure hw, (hCG hw).1⟩
  have hWo : IsOpen W := by
    rw [Metric.isOpen_iff]
    rintro z (⟨hzC, hzJ⟩ | hz)
    · rcases (hclf z hzC).eq_or_lt with h0 | hpos
      · obtain ⟨a, b, A, B, ⟨hcc, ha, hb, hs, hCX, hall⟩, hzs⟩ := hgood z hzJ h0.symm hzC
        obtain ⟨-, -, hdisj, -⟩ := ex_theta hjct hth hJ hcc hs
        obtain ⟨r, hr, hbJ, hsides⟩ := ex_local hjct hth hu hJ hcc ha hb hs hzs
        obtain ⟨r', hr', -, hhalf⟩ := ex_half_sub hoJ hzJ hzC
        have hρ : 0 < min r r' := lt_min hr hr'
        have hb1 : ball z (min r r') ⊆ ball z r := ball_subset_ball (min_le_left _ _)
        have hb2 : ball z (min r r') ⊆ ball z r' := ball_subset_ball (min_le_right _ _)
        have hneg : ball z r ∩ {w | 0 < (-u * w).re + -c} ⊆ ins (B ∪ segment ℝ a b) := by
          rcases hsides with h | ⟨h1, -⟩
          · exact h.2
          · exfalso
            obtain ⟨w, hw', -⟩ := Metric.mem_closure_iff.1
              (ex_mem_closure_half hu c (mem_ball_self hρ) h0.le) 1 one_pos
            exact disjoint_left.1 hdisj (hCX (hhalf ⟨hb2 hw'.1, hw'.2⟩)) (h1 ⟨hb1 hw'.1, hw'.2⟩)
        refine ⟨min r r', hρ, fun w hw => ?_⟩
        rcases lt_trichotomy 0 ((u * w).re + c) with h | h | h
        · exact hCW (hhalf ⟨hb2 hw, h⟩)
        · exact Or.inl ⟨closure_mono hhalf (ex_mem_closure_half hu c (hb2 hw) h.le),
            hbJ (hb1 hw)⟩
        · refine hYW a b A B ⟨hcc, ha, hb, hs, hCX, hall⟩ (hneg ⟨hb1 hw, ?_⟩)
          simp only [mem_ofPred_eq, neg_mul, Complex.neg_re]; linarith
      · obtain ⟨r, hr, -, hhalf⟩ := ex_half_sub hoJ hzJ hzC
        have hzC' : z ∈ C := hhalf ⟨mem_ball_self hr, hpos⟩
        obtain ⟨ε, hε, hεC⟩ := Metric.isOpen_iff.1 hCo z hzC'
        exact ⟨ε, hε, hεC.trans hCW⟩
    · simp only [mem_iUnion] at hz
      obtain ⟨a, b, A, B, hg, hzY⟩ := hz
      obtain ⟨-, hoY, -⟩ := ex_theta hjct hth hJ hg.1 hg.2.2.2.1
      obtain ⟨ε, hε, hεY⟩ := Metric.isOpen_iff.1 hoY z hzY
      exact ⟨ε, hε, hεY.trans (hYW a b A B hg)⟩
  have hWc : closure W ∩ ins J ⊆ W := by
    rintro z ⟨hzW, hzJ⟩
    obtain ⟨r0, hr0, hb0⟩ := Metric.isOpen_iff.1 hoJ z hzJ
    have key : ∀ r > 0, ball z r ⊆ ins J →
        ((u * z).re + c < 0 → ∀ w ∈ ball z r, (u * w).re + c < 0) → z ∈ W := by
      intro r hr hbJ hsgn
      have hcase1 : ∀ w ∈ ball z r, w ∈ closure C → z ∈ W := by
        intro w hwb hwC
        obtain ⟨w', hw'C, hw'⟩ := Metric.mem_closure_iff.1 hwC (r - dist w z) (by
          rw [mem_ball] at hwb; linarith)
        have hw'b : w' ∈ ball z r := by
          rw [mem_ball]
          calc dist w' z ≤ dist w' w + dist w z := dist_triangle _ _ _
            _ < r := by rw [dist_comm]; linarith
        have hfw' := (hCG hw'C).2
        have hH : ball z r ∩ {w | 0 < (u * w).re + c} ⊆ C :=
          ex_comp ((convex_ball z r).inter (ex_convex_pos u c)).isPreconnected
            (inter_subset_inter_left _ hbJ) ⟨hw'b, hfw'⟩ hw'C
        rcases le_or_gt 0 ((u * z).re + c) with h | h
        · exact Or.inl ⟨closure_mono hH (ex_mem_closure_half hu c (mem_ball_self hr) h), hzJ⟩
        · exact absurd (hsgn h w' hw'b) (not_lt.2 hfw'.le)
      obtain ⟨w, hwW, hwb⟩ := Metric.mem_closure_iff.1 hzW r hr
      replace hwb : w ∈ ball z r := by rw [mem_ball, dist_comm]; exact hwb
      rcases hwW with ⟨hwC, -⟩ | hw
      · exact hcase1 w hwb hwC
      · simp only [mem_iUnion] at hw
        obtain ⟨a, b, A, B, hg, hwY⟩ := hw
        obtain ⟨hcc, ha, hb, hs, hCX, hall⟩ := hg
        obtain ⟨hoX, hoY, hdisj, hside, -⟩ := ex_theta hjct hth hJ hcc hs
        by_cases hm : ∃ v ∈ ball z r, v ∈ segment ℝ a b
        · obtain ⟨v, hvb, hvs⟩ := hm
          have hvJ := hbJ hvb
          have hvo : v ∈ openSegment ℝ a b := by
            rw [← insert_endpoints_openSegment] at hvs
            rcases hvs with rfl | rfl | h
            · exact absurd hcc.2.1 hvJ.1
            · exact absurd hcc.2.2.1 hvJ.1
            · exact h
          exact hcase1 v hvb (hall hvo)
        · push Not at hm
          have hsub := ((convex_ball z r).isPreconnected).subset_or_subset hoX hoY hdisj
            fun v hv => hside v (hbJ hv) (hm v hv)
          rcases hsub with h | h
          · exact absurd hwY (disjoint_left.1 hdisj (h hwb))
          · exact hYW a b A B ⟨hcc, ha, hb, hs, hCX, hall⟩ (h (mem_ball_self hr))
    rcases le_or_gt 0 ((u * z).re + c) with h | h
    · exact key r0 hr0 hb0 fun h' => absurd h' (not_lt.2 h)
    · refine key (min r0 (-((u * z).re + c))) (lt_min hr0 (by linarith))
        ((ball_subset_ball (min_le_left _ _)).trans hb0) fun _ w hw => ?_
      have h1 := abs_le.1 (ex_f_sub hu c w z)
      have h2 : dist w z < -((u * z).re + c) := lt_of_lt_of_le hw (min_le_right _ _)
      linarith [h1.2]
  have hJW : ins J ⊆ W := hcJ.isPreconnected.subset_of_closure_inter_subset hWo
    ⟨p, hp, hCW hpC⟩ hWc
  rcases hJW hq with ⟨hqC, -⟩ | hqW
  · exact absurd (hclf q hqC) (by linarith)
  simp only [mem_iUnion] at hqW
  obtain ⟨a, b, A, B, ⟨hcc, ha, hb, hs, hCX, -⟩, hqY⟩ := hqW
  obtain ⟨hoX, hoY, hdisj, hside, -⟩ := ex_theta hjct hth hJ hcc hs
  have hpP : p ∉ segment ℝ a b := fun h => by
    have := f_zero_of_mem_segment ha hb h; linarith
  have hqP : q ∉ segment ℝ a b := fun h => by
    have := f_zero_of_mem_segment ha hb h; linarith
  refine ⟨segment ℝ a b, ⟨a, b, rfl, hcc, ha, hb⟩, p, ⟨hp, hpP⟩, q, ⟨hq, hqP⟩,
    by rw [abs_of_pos (by linarith)]; exact hfp, by rw [abs_of_neg (by linarith)]; linarith,
    fun S hS hSc hpS hqS => ?_⟩
  rcases hSc.subset_or_subset hoX hoY hdisj (fun v hv => hside v (hS hv).1 (hS hv).2) with h | h
  · exact disjoint_left.1 hdisj (h hqS) hqY
  · exact disjoint_left.1 hdisj (hCX hpC) (h hpS)

theorem ex_cutInd_check (hjct : JCT) (hth : Theta)
    (hfin : ∀ (u : ℂ) (c δ : ℝ), ‖u‖ = 1 → 0 < δ → ∀ J, IsJordan J →
      {P | Ess u c δ J P}.Finite)
    (hsep : ∀ (u : ℂ) (c : ℝ), ‖u‖ = 1 → SepMono u c) : CutInd :=
  cutInd_of_parts hth hfin (hex hjct hth) hsep

end Cut

end Schoenflies
