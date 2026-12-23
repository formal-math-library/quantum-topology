/-
The new leaves and the ends of the new edges in the window of a cut.
-/
import Canon.Lemmas.Published5.HopfLeaves
import Canon.Lemmas.Published5.WindowLeaf
import Canon.Published5.EdgeCut

/-!
# The window of a cut

The new leaves are disjoint and carry the curves of a Hopf link, each new edge ends in a chord of
its leaf and misses the other leaf, and near the ends of the window the new edges are the old one.
-/

namespace Published5.EdgeCutSanity

open Set

noncomputable section

theorem cutTurn_injective (b : Bool) : Function.Injective (cutTurn b) := fun p q h => by
  cases b
  · exact h
  · exact Prod.ext (congrArg Prod.fst h :) (neg_injective (congrArg Prod.snd h :))

theorem abs_re_cutTurn (b : Bool) (p : ℝ × ℂ) : |(cutTurn b p).2.re| = |p.2.re| := by
  cases b
  · rfl
  · exact abs_neg p.2.re

/-- Curves that run once counterclockwise around the new leaves. -/
theorem hopfCore_mem_cutLeaf (b : Bool) (t : ℝ) : hopfCore b t ∈ cutLeaf b := by
  have key : hopfCore false t ∈ cutLeaf false := by
    have hn : ‖(⟨-1 + 39 / 20 * Real.cos t, 39 / 20 * Real.sin t⟩ + 1 : ℂ)‖ = 39 / 20 := by
      have h : (⟨-1 + 39 / 20 * Real.cos t, 39 / 20 * Real.sin t⟩ + 1 : ℂ) =
          ((39 / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp [Complex.exp_ofReal_mul_I_re]
        · simp [Complex.exp_ofReal_mul_I_im]
      rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
        Real.norm_of_nonneg (by norm_num)]
    refine ⟨hopfCore false t, ⟨?_, ⟨rfl, ?_, fun k => ?_⟩, ?_⟩, rfl⟩
    · change 39 / 80 * Real.sin t = 39 / 20 * Real.sin t / 4
      ring
    · change ‖-(_ + 1 : ℂ)‖ ≤ _
      rw [norm_neg]
      exact hn.trans_le (by norm_num)
    · refine (Complex.re_le_norm _).trans ?_
      change ‖_ * -(_ + 1 : ℂ)‖ ≤ _
      rw [norm_mul, norm_neg, Complex.norm_conj, Clasper.norm_slotDir, one_mul]
      exact hn.trans_le (by norm_num)
    · exact hn.ge.trans' (by norm_num)
  cases b
  · exact key
  · obtain ⟨q, hq, e⟩ := key
    refine ⟨q, hq, ?_⟩
    obtain rfl : q = hopfCore false t := e
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp [hopfCore, cutTurn]
      ring
    · simp [hopfCore, cutTurn]

/-- The new leaves are disjoint. -/
theorem disjoint_cutLeaf : Disjoint (cutLeaf false) (cutLeaf true) := by
  rw [disjoint_left]
  rintro _ ⟨p, ⟨h1, ⟨-, h2, -⟩, h3⟩, rfl⟩ ⟨q, ⟨h4, ⟨-, h5, -⟩, h6⟩, e⟩
  obtain rfl : (q.1, -q.2) = p := e
  rw [norm_neg] at h2 h5
  exact tiltedRing_disjoint h4 h5 h6 h1 h2 h3

/-- The new leaves and stubs lie in the window. -/
theorem cutLeaf_subset (b : Bool) : cutLeaf b ⊆ cutWindow := by
  rintro _ ⟨p, ⟨h1, ⟨-, h2, h3⟩, -⟩, rfl⟩
  have h4 : ‖p.2 + 1‖ ≤ 29 / 10 := by rwa [← norm_neg]
  have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h4))
  have h6 := (abs_le.1 ((Complex.abs_im_le_norm _).trans h4))
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at h5 h6
  have h7 : p ∈ cutWindow := ⟨abs_lt.2 ⟨by linarith, by linarith⟩,
    abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  cases b
  · exact h7
  · refine ⟨h7.1, ?_, ?_⟩
    · change |(-p.2).re| < 5
      rw [Complex.neg_re, abs_neg]
      exact h7.2.1
    · change |(-p.2).im| < 3
      rw [Complex.neg_im, abs_neg]
      exact h7.2.2

/-- The new edges stay near the plane of the old one. -/
theorem abs_le_of_mem_cutStub {b : Bool} {p : ℝ × ℂ} (h : p ∈ cutStub b) :
    |p.1| ≤ 21 / 40 ∧ |p.2.im| ≤ 21 / 10 := by
  obtain ⟨p, ⟨h1, -, -, h2⟩, rfl⟩ := h
  have h3 : |p.1| ≤ 21 / 40 := h1 ▸ abs_tilt_le h2
  cases b
  · exact ⟨h3, h2⟩
  · exact ⟨h3, (abs_neg p.2.im).trans_le h2⟩

theorem cutStub_subset (b : Bool) : cutStub b ⊆ cutWindow := fun p h => by
  obtain ⟨h1, h2⟩ := abs_le_of_mem_cutStub h
  obtain ⟨p, ⟨-, h3, h4, -⟩, rfl⟩ := h
  refine ⟨h1.trans_lt (by norm_num), (abs_re_cutTurn b p).trans_lt ?_, h2.trans_lt (by norm_num)⟩
  exact abs_lt.2 ⟨h3, by linarith⟩

/-- Near the two ends of the window the new edges are the old one. -/
theorem mem_uncutBand_iff {p : ℝ × ℂ} (hp : 4 ≤ |p.2.re|) :
    p ∈ uncutBand ↔ p ∈ cutStub false ∪ cutStub true := by
  have hflat : ∀ q : ℝ × ℂ, q.2.re ≤ -4 →
      Real.smoothTransition (q.2.re + 4) * (q.2.im / 4) = 0 := fun q hq => by
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  constructor
  · rintro ⟨⟨-, h1, -⟩, h2, h3⟩
    obtain ⟨h4, h5⟩ := abs_lt.1 h1
    rcases le_abs.1 hp with h | h
    · refine .inr ⟨(p.1, -p.2), ⟨h2.trans (hflat (p.1, -p.2) (neg_le_neg h)).symm, neg_lt_neg h5,
        (neg_le_neg h).trans (by norm_num), (abs_neg p.2.im).trans_le h3⟩, Prod.ext rfl (neg_neg _)⟩
    · have h' : p.2.re ≤ -4 := by linarith
      exact .inl ⟨p, ⟨h2.trans (hflat p h').symm, h4, by linarith, h3⟩, rfl⟩
  · intro h
    have hW : p ∈ cutWindow := h.elim (cutStub_subset false ·) (cutStub_subset true ·)
    rcases h with ⟨q, ⟨h1, -, h2, h3⟩, rfl⟩ | ⟨q, ⟨h1, -, h2, h3⟩, rfl⟩
    · have h4 : q.2.re ≤ -4 := by
        rcases le_abs.1 (show 4 ≤ |q.2.re| from hp) with h | h <;> linarith
      exact ⟨hW, h1.trans (hflat q h4), h3⟩
    · have h4 : q.2.re ≤ -4 := by
        rcases le_abs.1 (show 4 ≤ |q.2.re| from hp.trans_eq (abs_neg _)) with h | h <;> linarith
      exact ⟨hW, h1.trans (hflat q h4), (abs_neg q.2.im).trans_le h3⟩

theorem re_mem_of_neg_add_one_mem {ζ : ℂ} (h : ((0 : ℝ), -(ζ + 1)) ∈ Clasper.stdDisc) :
    ζ.re ∈ Icc (-3) (19 / 10) := by
  have h1 : -(ζ.re + 1) ≤ 2 := by simpa [Clasper.slotDir] using h.2.2 0
  have h2 := (Complex.re_le_norm _).trans ((norm_neg _).symm.trans_le h.2.1)
  rw [Complex.add_re, Complex.one_re] at h2
  exact ⟨by linarith, by linarith⟩

/-- A new edge ends in a chord of its leaf. -/
theorem cutStub_inter_cutLeaf (b : Bool) :
    cutStub b ∩ cutLeaf b = {p | p ∈ cutLeaf b ∧ |p.2.re| = 3} := by
  ext x
  constructor
  · rintro ⟨⟨p, ⟨-, -, h1, -⟩, rfl⟩, hx⟩
    refine ⟨hx, ?_⟩
    obtain ⟨q, ⟨-, h2, -⟩, e⟩ := hx
    rw [cutTurn_injective b e] at h2
    rw [abs_re_cutTurn, le_antisymm h1 (re_mem_of_neg_add_one_mem h2).1]
    norm_num
  · rintro ⟨hx, h⟩
    refine ⟨?_, hx⟩
    obtain ⟨p, ⟨h1, h2, -⟩, rfl⟩ := hx
    obtain ⟨h3, h4⟩ := re_mem_of_neg_add_one_mem h2
    rw [abs_re_cutTurn] at h
    have h5 : p.2.re = -3 := by
      rcases abs_eq (by norm_num) |>.1 h with h | h <;> linarith
    refine ⟨p, ⟨?_, by linarith, h5.le, ?_⟩, rfl⟩
    · rw [h5, Real.smoothTransition.one_of_one_le (by norm_num), one_mul, h1]
    · have h6 := pow_le_pow_left₀ (norm_nonneg _) h2.2.1 2
      rw [norm_neg, Complex.sq_norm, Complex.normSq_apply] at h6
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, h5] at h6
      exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

/-- A new edge does not meet the other new leaf. -/
theorem disjoint_cutStub_cutLeaf (b : Bool) : Disjoint (cutStub b) (cutLeaf !b) := by
  rw [disjoint_left]
  rintro _ ⟨p, ⟨-, -, h1, -⟩, rfl⟩ ⟨q, ⟨-, h2, -⟩, e⟩
  have h3 := (re_mem_of_neg_add_one_mem h2).2
  have h4 : q.2.re = -p.2.re := by
    have h5 := congrArg (fun x : ℝ × ℂ => x.2.re) e
    cases b
    · exact neg_eq_iff_eq_neg.1 h5
    · exact h5
  linarith

/-- The two new leaves are distinct sets. -/
theorem cutLeaf_ne : cutLeaf false ≠ cutLeaf true := fun h => by
  have h1 := hopfCore_mem_cutLeaf false 0
  exact disjoint_left.1 disjoint_cutLeaf h1 (h ▸ h1)

/-- The two stubs are distinct sets. -/
theorem cutStub_ne : cutStub false ≠ cutStub true := by
  intro h
  have h0 : ((0 : ℝ), ((-4 : ℝ) : ℂ)) ∈ cutStub false :=
    ⟨(0, ((-4 : ℝ) : ℂ)), ⟨by simp, by simp; norm_num, by simp; norm_num, by simp; norm_num⟩, rfl⟩
  obtain ⟨p, ⟨-, -, h2, -⟩, hp⟩ := h.subset h0
  have h3 : -p.2.re = -4 := congrArg (fun z => z.2.re) hp
  linarith

end

end Published5.EdgeCutSanity
