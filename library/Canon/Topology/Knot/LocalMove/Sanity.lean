import Canon.Topology.Knot.LocalMove
import Mathlib.Algebra.Quandle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Path

open Set Filter Topology Real
open scoped ContDiff

namespace LocalMove

variable {X : Type*} [TopologicalSpace X]

lemma mem_twistTangle {k : ℤ} {p : (ℝ × ℝ) × ℝ} : p ∈ twistTangle k ↔
    ∃ ε ∈ ({1, -1} : Set ℝ), ∃ s ∈ Icc (0 : ℝ) 1,
      ((1 / 2 + ε * (1 / 2 - s * (1 - s)) * cos (π * k * s), s),
        ε * (1 / 2 - s * (1 - s)) * sin (π * k * s)) = p := by
  simp only [twistTangle, mem_iUnion, mem_image, exists_prop]

lemma twistTangle_subset_box (k : ℤ) : twistTangle k ⊆ box := by
  intro p hp
  obtain ⟨ε, hε, s, ⟨hs0, hs1⟩, rfl⟩ := mem_twistTangle.1 hp
  have hr0 : 0 ≤ 1 / 2 - s * (1 - s) := by nlinarith
  have hr1 : 1 / 2 - s * (1 - s) ≤ 1 / 2 := by nlinarith
  have c1 := neg_one_le_cos (π * k * s); have c2 := cos_le_one (π * k * s)
  have s1 := neg_one_le_sin (π * k * s); have s2 := sin_le_one (π * k * s)
  simp only [box, mem_prod, mem_Icc]
  rcases hε with rfl | hε
  · refine ⟨⟨⟨by nlinarith, by nlinarith⟩, hs0, hs1⟩, by nlinarith, by nlinarith⟩
  · rw [mem_singleton_iff.1 hε]
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, hs0, hs1⟩, by nlinarith, by nlinarith⟩

lemma quarterTurn_image_subset {T : Set ((ℝ × ℝ) × ℝ)} (h : T ⊆ box) :
    quarterTurn '' T ⊆ box := by
  rintro _ ⟨p, hp, rfl⟩
  have := h hp
  simp only [box, mem_prod, mem_Icc, quarterTurn] at this ⊢
  exact ⟨⟨⟨by linarith, by linarith⟩, this.1.1⟩, this.2⟩

lemma isReplacement_refl {T T' : Set ((ℝ × ℝ) × ℝ)} (hT : T ⊆ box) (hT' : T' ⊆ box) :
    IsReplacement T T' T T' :=
  ⟨id, IsOpenEmbedding.id, by simp only [image_id, inter_eq_left.2 hT],
    by simp only [image_id, inter_eq_left.2 hT'],
    by simp only [image_id, sdiff_eq_empty.2 hT, sdiff_eq_empty.2 hT']⟩

lemma IsReplacement.eq_of_eq {T : Set ((ℝ × ℝ) × ℝ)} {L L' : Set X}
    (h : IsReplacement T T L L') : L = L' := by
  obtain ⟨e, -, h1, h2, h3⟩ := h
  rw [← inter_union_sdiff L (e '' box), ← inter_union_sdiff L' (e '' box), h1, h2, h3]

lemma IsReplacement.tangle_eq {T T' : Set ((ℝ × ℝ) × ℝ)} {L : Set X}
    (h : IsReplacement T T' L L) : T = T' := by
  obtain ⟨e, he, h1, h2, -⟩ := h
  exact he.injective.image_injective (h1.symm.trans h2)

/-- The 3-move relates the trivial tangle and the three-half-twist tangle (in the box). -/
theorem isNMove_three_twistTangle : IsNMove 3 (twistTangle 0) (twistTangle 3) :=
  ⟨3, Or.inl rfl, Or.inl (isReplacement_refl (twistTangle_subset_box 0) (twistTangle_subset_box 3))⟩

/-- The 0-move does nothing: it relates only equal sets. -/
theorem IsNMove.eq_of_zero {L L' : Set X} (h : IsNMove 0 L L') : L = L' := by
  obtain ⟨k, hk, h | h⟩ := h <;>
    · obtain rfl : k = 0 := by simpa using hk
      exact h.eq_of_eq

lemma twistTangle_zero_ne {k : ℤ} (hk : k = 3 ∨ k = -3) :
    twistTangle 0 ≠ twistTangle k := by
  intro h
  have hp : ((1 / 2 + 1 * (1 / 2 - 1 / 6 * (1 - 1 / 6)) * cos (π * k * (1 / 6)), (1 / 6 : ℝ)),
      1 * (1 / 2 - 1 / 6 * (1 - 1 / 6)) * sin (π * k * (1 / 6))) ∈ twistTangle k :=
    mem_twistTangle.2 ⟨1, by simp, 1 / 6, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [← h] at hp
  obtain ⟨ε, -, s, -, hs⟩ := mem_twistTangle.1 hp
  have h2 := congrArg Prod.snd hs
  simp only [Int.cast_zero, mul_zero, zero_mul, sin_zero] at h2
  rcases hk with rfl | rfl
  · rw [show π * ((3 : ℤ) : ℝ) * (1 / 6) = π / 2 by push_cast; ring, sin_pi_div_two] at h2
    norm_num at h2
  · rw [show π * ((-3 : ℤ) : ℝ) * (1 / 6) = -(π / 2) by push_cast; ring, sin_neg,
      sin_pi_div_two] at h2
    norm_num at h2

/-- A 3-move always changes the link: no set is 3-move equivalent to itself in one step. -/
theorem not_isNMove_three_self (L : Set X) : ¬ IsNMove 3 L L := by
  rintro ⟨k, hk, ⟨e, he, h1, h2, -⟩ | ⟨e, he, h1, h2, -⟩⟩
  · exact twistTangle_zero_ne (by exact_mod_cast hk)
      (he.injective.image_injective (h1.symm.trans h2))
  · exact twistTangle_zero_ne (by exact_mod_cast hk)
      (he.injective.image_injective (h1.symm.trans h2)).symm

/-- No 3-move applies to the empty link (it meets no ball in a tangle). -/
theorem not_isNMove_three_empty (L' : Set X) : ¬ IsNMove 3 (∅ : Set X) L' := by
  have hne : ∀ k : ℤ, (twistTangle k).Nonempty := fun k =>
    ⟨_, mem_twistTangle.2 ⟨1, by simp, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  rintro ⟨k, -, ⟨e, -, h1, -⟩ | ⟨e, -, h1, -⟩⟩
  · exact ((hne 0).image e).ne_empty (by rw [← h1, empty_inter])
  · exact ((hne k).image e).ne_empty (by rw [← h1, empty_inter])

/-- The 3-move applies in the compact space `S³ = ℝ³ ∪ {∞}` (`OnePoint`): the trivial tangle and
the three-half-twist tangle, carried in by the inclusion of `ℝ³`, are related (a move with `+3`
half-twists; the chart is the inclusion, an open embedding that is not onto). -/
theorem isNMove_three_onePoint :
    IsNMove 3 (((↑) : (ℝ × ℝ) × ℝ → OnePoint ((ℝ × ℝ) × ℝ)) '' twistTangle 0)
      (((↑) : (ℝ × ℝ) × ℝ → OnePoint ((ℝ × ℝ) × ℝ)) '' twistTangle 3) := by
  refine ⟨3, Or.inl rfl, Or.inl ⟨(↑), OnePoint.isOpenEmbedding_coe, ?_, ?_, ?_⟩⟩
  · exact inter_eq_left.2 (image_mono (twistTangle_subset_box 0))
  · exact inter_eq_left.2 (image_mono (twistTangle_subset_box 3))
  · rw [sdiff_eq_empty.2 (image_mono (twistTangle_subset_box 0)),
      sdiff_eq_empty.2 (image_mono (twistTangle_subset_box 3))]

/-- The tangle with `k` half-twists is the trivial tangle, twisted: it is the image of the two
parallel strands under the map of the box that turns the level `y` by the angle `π k y` about
the axis `x = 1 / 2`, `z = 0`. -/
theorem twistTangle_eq_image (k : ℤ) :
    twistTangle k = (fun p : (ℝ × ℝ) × ℝ =>
      ((1 / 2 + (p.1.1 - 1 / 2) * cos (π * k * p.1.2) - p.2 * sin (π * k * p.1.2), p.1.2),
        (p.1.1 - 1 / 2) * sin (π * k * p.1.2) + p.2 * cos (π * k * p.1.2))) '' twistTangle 0 := by
  simp only [twistTangle, image_iUnion, image_image]
  refine iUnion_congr fun ε => iUnion_congr fun _ => image_congr fun s _ => ?_
  simp

/-- The three half-twists, written out: the tangle that the 3-move puts in is the image of the
two parallel strands under the screw motion of the box that turns the level `y` by the angle
`3 π y` about the axis `x = 1 / 2`, `z = 0` (three half-turns from the bottom to the top), and
the parallel strands and this image differ by a 3-move. -/
theorem isNMove_three_screw :
    twistTangle 3 = (fun p : (ℝ × ℝ) × ℝ =>
      ((1 / 2 + (p.1.1 - 1 / 2) * cos (3 * π * p.1.2) - p.2 * sin (3 * π * p.1.2), p.1.2),
        (p.1.1 - 1 / 2) * sin (3 * π * p.1.2) + p.2 * cos (3 * π * p.1.2))) '' twistTangle 0 ∧
    IsNMove 3 (twistTangle 0) ((fun p : (ℝ × ℝ) × ℝ =>
      ((1 / 2 + (p.1.1 - 1 / 2) * cos (3 * π * p.1.2) - p.2 * sin (3 * π * p.1.2), p.1.2),
        (p.1.1 - 1 / 2) * sin (3 * π * p.1.2) + p.2 * cos (3 * π * p.1.2))) '' twistTangle 0) := by
  have h : twistTangle 3 = (fun p : (ℝ × ℝ) × ℝ =>
      ((1 / 2 + (p.1.1 - 1 / 2) * cos (3 * π * p.1.2) - p.2 * sin (3 * π * p.1.2), p.1.2),
        (p.1.1 - 1 / 2) * sin (3 * π * p.1.2) + p.2 * cos (3 * π * p.1.2))) '' twistTangle 0 := by
    rw [twistTangle_eq_image 3]
    refine image_congr fun p _ => ?_
    rw [show π * ((3 : ℤ) : ℝ) * p.1.2 = 3 * π * p.1.2 by push_cast; ring]
  exact ⟨h, h ▸ isNMove_three_twistTangle⟩

/-- The two parallel strands of the move are the arcs `|x - 1 / 2| = 1 / 2 - y (1 - y)`, `z = 0`,
`0 ≤ y ≤ 1` of the box: they run from the bottom to the top and do not meet. -/
lemma twistTangle_zero_eq : twistTangle 0 = {p : (ℝ × ℝ) × ℝ |
    p.1.2 ∈ Icc (0 : ℝ) 1 ∧ |p.1.1 - 1 / 2| = 1 / 2 - p.1.2 * (1 - p.1.2) ∧ p.2 = 0} := by
  ext ⟨⟨x, y⟩, z⟩
  simp only [mem_twistTangle, Int.cast_zero, mul_zero, zero_mul, cos_zero, sin_zero, mul_one,
    Prod.mk.injEq, mem_ofPred_eq]
  constructor
  · rintro ⟨ε, hε, s, hs, ⟨rfl, rfl⟩, rfl⟩
    have hr : 0 ≤ 1 / 2 - s * (1 - s) := by nlinarith [hs.1, hs.2]
    refine ⟨hs, ?_, rfl⟩
    rcases hε with rfl | hε
    · rw [add_sub_cancel_left, one_mul, abs_of_nonneg hr]
    · rw [mem_singleton_iff.1 hε, add_sub_cancel_left, neg_one_mul, abs_neg, abs_of_nonneg hr]
  · rintro ⟨hy, hx, rfl⟩
    have hr : 0 ≤ 1 / 2 - y * (1 - y) := by nlinarith [hy.1, hy.2]
    rcases (abs_eq hr).1 hx with h | h
    · exact ⟨1, by simp, y, hy, ⟨by linarith, rfl⟩, rfl⟩
    · exact ⟨-1, by simp, y, hy, ⟨by linarith, rfl⟩, rfl⟩

/-- The same move with nothing left to the model tangles: the two arcs
`|x - 1 / 2| = 1 / 2 - y (1 - y)`, `z = 0`, `0 ≤ y ≤ 1`, and their image under the screw with
three half-turns differ by a 3-move. -/
theorem isNMove_three_arcs :
    IsNMove 3 {p : (ℝ × ℝ) × ℝ |
        p.1.2 ∈ Icc (0 : ℝ) 1 ∧ |p.1.1 - 1 / 2| = 1 / 2 - p.1.2 * (1 - p.1.2) ∧ p.2 = 0}
      ((fun p : (ℝ × ℝ) × ℝ =>
        ((1 / 2 + (p.1.1 - 1 / 2) * cos (3 * π * p.1.2) - p.2 * sin (3 * π * p.1.2), p.1.2),
          (p.1.1 - 1 / 2) * sin (3 * π * p.1.2) + p.2 * cos (3 * π * p.1.2))) ''
        {p : (ℝ × ℝ) × ℝ |
          p.1.2 ∈ Icc (0 : ℝ) 1 ∧ |p.1.1 - 1 / 2| = 1 / 2 - p.1.2 * (1 - p.1.2) ∧ p.2 = 0}) := by
  rw [← twistTangle_zero_eq]
  exact isNMove_three_screw.2

/-- The inverse replacement is a move as well: the relation is symmetric. -/
theorem IsNMove.symm {n : ℕ} {L L' : Set X} (h : IsNMove n L L') : IsNMove n L' L := by
  obtain ⟨k, hk, ⟨e, he, h1, h2, h3⟩ | ⟨e, he, h1, h2, h3⟩⟩ := h
  · exact ⟨k, hk, Or.inr ⟨e, he, h2, h1, h3.symm⟩⟩
  · exact ⟨k, hk, Or.inl ⟨e, he, h2, h1, h3.symm⟩⟩

/-- A move is carried along by a homeomorphism of the ambient space: it does not depend on where
the ball lies. -/
theorem IsNMove.image_homeomorph {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y) {n : ℕ}
    {L L' : Set X} (h : IsNMove n L L') : IsNMove n (φ '' L) (φ '' L') := by
  have key : ∀ {T T' : Set ((ℝ × ℝ) × ℝ)} {L L' : Set X}, IsReplacement T T' L L' →
      IsReplacement T T' (φ '' L) (φ '' L') := by
    rintro T T' L L' ⟨e, he, h1, h2, h3⟩
    refine ⟨φ ∘ e, φ.isOpenEmbedding.comp he, ?_, ?_, ?_⟩
    · rw [image_comp, image_comp, ← image_inter φ.injective, h1]
    · rw [image_comp, image_comp, ← image_inter φ.injective, h2]
    · rw [image_comp, ← image_sdiff φ.injective, ← image_sdiff φ.injective, h3]
  obtain ⟨k, hk, h | h⟩ := h
  · exact ⟨k, hk, Or.inl (key h)⟩
  · exact ⟨k, hk, Or.inr (key h)⟩

/-- Two arcs that meet at most in their common end point make an arc: the concatenation of two
injective paths with this property is injective. -/
lemma injective_path_trans {Y : Type*} [TopologicalSpace Y] {x y z : Y} {γ₁ : Path x y}
    {γ₂ : Path y z} (h₁ : Function.Injective γ₁) (h₂ : Function.Injective γ₂)
    (h : range γ₁ ∩ range γ₂ ⊆ {y}) : Function.Injective (γ₁.trans γ₂) := by
  have key : ∀ (s t : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) (ht : ¬ (t : ℝ) ≤ 1 / 2),
      γ₁ ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ ≠
        γ₂ ⟨2 * t - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩ := by
    intro s t hs ht hst
    have h0 : γ₂ _ = y := h ⟨⟨_, hst⟩, ⟨_, rfl⟩⟩
    have := congrArg Subtype.val (h₂ (h0.trans γ₂.source.symm))
    simp only [Icc.coe_zero] at this
    exact ht (by linarith)
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have := congrArg Subtype.val (h₁ hst)
    simp only at this
    exact Subtype.ext (by linarith)
  · exact absurd hst (key s t hs ht)
  · exact absurd hst.symm (key t s ht hs)
  · have := congrArg Subtype.val (h₂ hst)
    simp only at this
    exact Subtype.ext (by linarith)

/-- Two arcs with the same end points and no other common point make a simple closed curve: the
union of two injective paths, from `x` to `y` and back, that meet only in `x` and `y` is the
image of the circle `ℝ / ℤ` under a continuous injective map. -/
lemma exists_circle_of_arcs {Y : Type*} [TopologicalSpace Y] {x y : Y} (γ₁ : Path x y)
    (γ₂ : Path y x) (h₁ : Function.Injective γ₁) (h₂ : Function.Injective γ₂)
    (h : range γ₁ ∩ range γ₂ ⊆ {x, y}) :
    ∃ f : AddCircle (1 : ℝ) → Y, Continuous f ∧ Function.Injective f ∧
      range f = range γ₁ ∪ range γ₂ := by
  have key : ∀ (s t : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) (ht : ¬ (t : ℝ) ≤ 1 / 2),
      (t : ℝ) < 1 →
      γ₁ ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ ≠
        γ₂ ⟨2 * t - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩ := by
    intro s t hs ht ht1 hst
    rcases h ⟨⟨_, hst⟩, ⟨_, rfl⟩⟩ with h0 | h0
    · have := congrArg Subtype.val (h₂ (h0.trans γ₂.target.symm))
      simp only [Icc.coe_one] at this
      linarith
    · have := congrArg Subtype.val (h₂ ((mem_singleton_iff.1 h0).trans γ₂.source.symm))
      simp only [Icc.coe_zero] at this
      exact ht (by linarith)
  have hinj : ∀ s t : unitInterval, (s : ℝ) < 1 → (t : ℝ) < 1 →
      (γ₁.trans γ₂) s = (γ₁.trans γ₂) t → s = t := by
    intro s t hs1 ht1 hst
    rw [Path.trans_apply, Path.trans_apply] at hst
    split_ifs at hst with hs ht ht
    · have := congrArg Subtype.val (h₁ hst)
      simp only at this
      exact Subtype.ext (by linarith)
    · exact absurd hst (key s t hs ht ht1)
    · exact absurd hst.symm (key t s ht hs hs1)
    · have := congrArg Subtype.val (h₂ hst)
      simp only at this
      exact Subtype.ext (by linarith)
  have hcoe : ∀ a : AddCircle (1 : ℝ), ∃ s : unitInterval, (s : ℝ) < 1 ∧
      ((s : ℝ) : AddCircle (1 : ℝ)) = a ∧
      AddCircle.liftIco 1 0 (γ₁.trans γ₂).extend a = (γ₁.trans γ₂) s := by
    intro a
    have ha : a ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico 0 (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]; exact mem_univ a
    obtain ⟨s, hs, rfl⟩ := ha
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    exact ⟨⟨s, hs'⟩, by linarith [hs.2], rfl, by
      rw [AddCircle.liftIco_coe_apply hs, Path.extend_apply _ hs']⟩
  refine ⟨AddCircle.liftIco 1 0 (γ₁.trans γ₂).extend, ?_, ?_, ?_⟩
  · exact AddCircle.liftIco_continuous (by simp) (γ₁.trans γ₂).continuous_extend.continuousOn
  · intro a b hab
    obtain ⟨s, hs, rfl, hsa⟩ := hcoe a
    obtain ⟨t, ht, rfl, htb⟩ := hcoe b
    rw [hsa, htb] at hab
    rw [hinj s t hs ht hab]
  · rw [← Path.trans_range]
    apply Subset.antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨s, -, -, hsa⟩ := hcoe a
      exact ⟨s, hsa.symm⟩
    · rintro _ ⟨t, rfl⟩
      by_cases ht : (t : ℝ) < 1
      · refine ⟨((t : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        rw [AddCircle.liftIco_coe_apply ⟨t.2.1, by linarith⟩, Path.extend_apply _ t.2]
      · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.1 ht))
        refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        rw [AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩, ht1]
        simp

/-- A strand of the tangle with `k` half-twists, as a curve in the height `s`; the signs `ε = 1`
and `ε = -1` give the two strands. -/
noncomputable def twistStrand (k : ℤ) (ε s : ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 / 2 + ε * (1 / 2 - s * (1 - s)) * cos (π * k * s), s),
    ε * (1 / 2 - s * (1 - s)) * sin (π * k * s))

/-- A closing arc, as a curve: it runs outside the box in the plane `z = 0`, from the upper end
point `(1 / 2 + ε / 2, 1, 0)` down to the lower end point `(1 / 2 + ε / 2, 0, 0)`. -/
noncomputable def closingArc (ε s : ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 / 2 + ε * (1 / 2 + s * (1 - s)), 1 - s), 0)

lemma continuous_twistStrand (k : ℤ) (ε : ℝ) : Continuous (twistStrand k ε) := by
  unfold twistStrand
  fun_prop

lemma continuous_closingArc (ε : ℝ) : Continuous (closingArc ε) := by
  unfold closingArc
  fun_prop

lemma twistStrand_injective (k : ℤ) (ε : ℝ) : Function.Injective (twistStrand k ε) :=
  fun _ _ h => congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h

lemma closingArc_injective (ε : ℝ) : Function.Injective (closingArc ε) := fun s t h => by
  have h1 : 1 - s = 1 - t := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h
  linarith

lemma twistTangle_eq_strands (k : ℤ) :
    twistTangle k = twistStrand k 1 '' Icc 0 1 ∪ twistStrand k (-1) '' Icc 0 1 := by
  rw [twistTangle, biUnion_pair]
  rfl

lemma closingArcs_eq : {p : (ℝ × ℝ) × ℝ | p.1.2 ∈ Icc (0 : ℝ) 1 ∧
      |p.1.1 - 1 / 2| = 1 / 2 + p.1.2 * (1 - p.1.2) ∧ p.2 = 0} =
    closingArc 1 '' Icc 0 1 ∪ closingArc (-1) '' Icc 0 1 := by
  ext ⟨⟨x, y⟩, z⟩
  simp only [mem_ofPred_eq, mem_union, mem_image, closingArc, Prod.mk.injEq, mem_Icc]
  constructor
  · rintro ⟨hy, hx, rfl⟩
    have hu : 0 ≤ 1 / 2 + y * (1 - y) := by nlinarith [hy.1, hy.2]
    have he : (1 - y) * (1 - (1 - y)) = y * (1 - y) := by ring
    rcases (abs_eq hu).1 hx with h | h
    · exact Or.inl ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩,
        ⟨by rw [he]; linarith, by ring⟩, rfl⟩
    · exact Or.inr ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩,
        ⟨by rw [he]; linarith, by ring⟩, rfl⟩
  · rintro (⟨s, hs, ⟨rfl, rfl⟩, rfl⟩ | ⟨s, hs, ⟨rfl, rfl⟩, rfl⟩)
    · have hu : 0 ≤ 1 / 2 + s * (1 - s) := by nlinarith [hs.1, hs.2]
      refine ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, rfl⟩
      rw [show (1 / 2 + 1 * (1 / 2 + s * (1 - s)) - 1 / 2 : ℝ) = 1 / 2 + s * (1 - s) by ring,
        abs_of_nonneg hu]
      ring
    · have hu : 0 ≤ 1 / 2 + s * (1 - s) := by nlinarith [hs.1, hs.2]
      refine ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_, rfl⟩
      rw [show (1 / 2 + -1 * (1 / 2 + s * (1 - s)) - 1 / 2 : ℝ) = -(1 / 2 + s * (1 - s)) by ring,
        abs_neg, abs_of_nonneg hu]
      ring

/-- The two strands of a tangle do not meet. -/
lemma twistStrand_ne (k : ℤ) (s t : ℝ) : twistStrand k 1 s ≠ twistStrand k (-1) t := by
  intro h
  obtain rfl : s = t := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h
  have hr : 0 < 1 / 2 - s * (1 - s) := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h1 : 1 / 2 + 1 * (1 / 2 - s * (1 - s)) * cos (π * k * s) =
      1 / 2 + -1 * (1 / 2 - s * (1 - s)) * cos (π * k * s) :=
    congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) h
  have h2 : 1 * (1 / 2 - s * (1 - s)) * sin (π * k * s) =
      -1 * (1 / 2 - s * (1 - s)) * sin (π * k * s) :=
    congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) h
  have hc : cos (π * k * s) = 0 := by
    have : (1 / 2 - s * (1 - s)) * cos (π * k * s) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have hs : sin (π * k * s) = 0 := by
    have : (1 / 2 - s * (1 - s)) * sin (π * k * s) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have := sin_sq_add_cos_sq (π * k * s)
  rw [hc, hs] at this
  norm_num at this

/-- A strand and a closing arc meet at most in end points: at the bottom if they lie on the same
side, at the top if the strand has come over to the side of the arc. -/
lemma twistStrand_eq_closingArc {k : ℤ} {ε ε' s t : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (h : twistStrand k ε s = closingArc ε' t) :
    (s = 0 ∧ t = 1 ∧ ε' = ε) ∨ (s = 1 ∧ t = 0 ∧ ε' = ε * cos (π * k)) := by
  have hy : s = 1 - t := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h
  have h1 : 1 / 2 + ε * (1 / 2 - s * (1 - s)) * cos (π * k * s) =
      1 / 2 + ε' * (1 / 2 + t * (1 - t)) := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) h
  have h2 : ε * (1 / 2 - s * (1 - s)) * sin (π * k * s) = 0 :=
    congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) h
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε'2 : ε' ^ 2 = 1 := by rcases hε' with rfl | rfl <;> norm_num
  have hu : t * (1 - t) = 0 := by
    have e1 : (ε * (1 / 2 - s * (1 - s)) * cos (π * k * s)) ^ 2 +
        (ε * (1 / 2 - s * (1 - s)) * sin (π * k * s)) ^ 2 = (1 / 2 - s * (1 - s)) ^ 2 := by
      have := sin_sq_add_cos_sq (π * k * s)
      calc _ = ε ^ 2 * (1 / 2 - s * (1 - s)) ^ 2 *
            (sin (π * k * s) ^ 2 + cos (π * k * s) ^ 2) := by ring
        _ = _ := by rw [this, hε2]; ring
    have e2 : ε * (1 / 2 - s * (1 - s)) * cos (π * k * s) = ε' * (1 / 2 + t * (1 - t)) := by
      linarith
    rw [h2, e2, mul_pow, hε'2, hy] at e1
    nlinarith
  rcases mul_eq_zero.1 hu with ht | ht
  · right
    have ht0 : t = 0 := ht
    subst ht0
    have hs1 : s = 1 := by linarith
    subst hs1
    refine ⟨rfl, rfl, ?_⟩
    have : ε * (1 / 2) * cos (π * k * 1) = ε' * (1 / 2) := by
      have := h1
      norm_num at this
      linarith
    rw [mul_one] at this
    linarith
  · left
    have ht1 : t = 1 := by linarith
    subst ht1
    have hs0 : s = 0 := by linarith
    subst hs0
    refine ⟨rfl, rfl, ?_⟩
    have := h1
    norm_num at this
    linarith

/-- A continuous curve, run through over `[0, 1]`, as a path between given end points. -/
def curvePath (c : ℝ → (ℝ × ℝ) × ℝ) (hc : Continuous c) {x y : (ℝ × ℝ) × ℝ} (hx : c 0 = x)
    (hy : c 1 = y) : Path x y where
  toFun t := c t
  continuous_toFun := hc.comp continuous_subtype_val
  source' := by simpa using hx
  target' := by simpa using hy

lemma range_curvePath (c : ℝ → (ℝ × ℝ) × ℝ) (hc : Continuous c) {x y : (ℝ × ℝ) × ℝ}
    (hx : c 0 = x) (hy : c 1 = y) : range (curvePath c hc hx hy) = c '' Icc 0 1 :=
  (image_eq_range c (Icc 0 1)).symm

lemma injective_curvePath {c : ℝ → (ℝ × ℝ) × ℝ} (hc : Continuous c) {x y : (ℝ × ℝ) × ℝ}
    (hx : c 0 = x) (hy : c 1 = y) (h : Function.Injective c) :
    Function.Injective (curvePath c hc hx hy) := fun _ _ hst => Subtype.ext (h hst)

lemma cos_pi_mul_three : cos (π * ((3 : ℤ) : ℝ)) = -1 := by
  rw [show π * ((3 : ℤ) : ℝ) = π + 2 * π by push_cast; ring, cos_add_two_pi, cos_pi]

lemma closingArc_zero_eq (ε : ℝ) : closingArc ε 0 = ((1 / 2 + ε * (1 / 2), 1), 0) := by
  simp [closingArc]

lemma closingArc_one_eq (ε : ℝ) : closingArc ε 1 = ((1 / 2 + ε * (1 / 2), 0), 0) := by
  simp [closingArc]

lemma twistStrand_zero_eq (k : ℤ) (ε : ℝ) : twistStrand k ε 0 = ((1 / 2 + ε * (1 / 2), 0), 0) := by
  simp [twistStrand]

lemma twistStrand_zero_one_eq (ε : ℝ) : twistStrand 0 ε 1 = ((1 / 2 + ε * (1 / 2), 1), 0) := by
  simp [twistStrand]

lemma twistStrand_three_one_eq (ε : ℝ) : twistStrand 3 ε 1 = ((1 / 2 + -ε * (1 / 2), 1), 0) := by
  have hc : cos (π * 3) = -1 := by
    rw [show π * 3 = π + 2 * π by ring, cos_add_two_pi, cos_pi]
  have hs : sin (π * 3) = 0 := by
    rw [show π * 3 = π + 2 * π by ring, sin_add_two_pi, sin_pi]
  simp [twistStrand, hc, hs]

/-- The closure of the parallel strands on one side: the strand and the closing arc of the sign
`ε` make a simple closed curve. -/
lemma exists_circle_closure_zero {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ f : AddCircle (1 : ℝ) → (ℝ × ℝ) × ℝ, Continuous f ∧ Function.Injective f ∧
      range f = twistStrand 0 ε '' Icc 0 1 ∪ closingArc ε '' Icc 0 1 := by
  have h := exists_circle_of_arcs
    (curvePath (twistStrand 0 ε) (continuous_twistStrand 0 ε) rfl rfl)
    (curvePath (closingArc ε) (continuous_closingArc ε)
      ((closingArc_zero_eq ε).trans (twistStrand_zero_one_eq ε).symm)
      ((closingArc_one_eq ε).trans (twistStrand_zero_eq 0 ε).symm))
    (injective_curvePath _ _ _ (twistStrand_injective 0 ε))
    (injective_curvePath _ _ _ (closingArc_injective ε)) (by
      rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      rcases twistStrand_eq_closingArc hε hε ht.symm with ⟨hs, -, -⟩ | ⟨hs, -, -⟩
      · exact Or.inl (congrArg (twistStrand 0 ε) hs)
      · exact Or.inr (congrArg (twistStrand 0 ε) hs))
  simpa only [range_curvePath] using h

/-- The two closing arcs do not meet. -/
lemma closingArc_ne {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    closingArc 1 s ≠ closingArc (-1) t := by
  intro h
  have h1 : 1 / 2 + 1 * (1 / 2 + s * (1 - s)) = 1 / 2 + -1 * (1 / 2 + t * (1 - t)) :=
    congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) h
  nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hs.2), mul_nonneg ht.1 (sub_nonneg.2 ht.2)]

/-- The closure of the strands with three half-twists is a simple closed curve: a strand, the
closing arc on the other side, the other strand and the other closing arc, in this order. -/
lemma exists_circle_closure_three :
    ∃ f : AddCircle (1 : ℝ) → (ℝ × ℝ) × ℝ, Continuous f ∧ Function.Injective f ∧
      range f = (twistStrand 3 1 '' Icc 0 1 ∪ closingArc (-1) '' Icc 0 1) ∪
        (twistStrand 3 (-1) '' Icc 0 1 ∪ closingArc 1 '' Icc 0 1) := by
  have e12 : closingArc (-1) 0 = twistStrand 3 1 1 :=
    (closingArc_zero_eq (-1)).trans (twistStrand_three_one_eq 1).symm
  have e23 : twistStrand 3 (-1) 0 = closingArc (-1) 1 :=
    (twistStrand_zero_eq 3 (-1)).trans (closingArc_one_eq (-1)).symm
  have e34 : closingArc 1 0 = twistStrand 3 (-1) 1 := by
    rw [closingArc_zero_eq, twistStrand_three_one_eq, neg_neg]
  have e41 : closingArc 1 1 = twistStrand 3 1 0 :=
    (closingArc_one_eq 1).trans (twistStrand_zero_eq 3 1).symm
  have hc3 := cos_pi_mul_three
  have i₁ : Function.Injective
      ((curvePath (twistStrand 3 1) (continuous_twistStrand 3 1) rfl rfl).trans
        (curvePath (closingArc (-1)) (continuous_closingArc (-1)) e12 rfl)) := by
    refine injective_path_trans (injective_curvePath _ _ _ (twistStrand_injective 3 1))
      (injective_curvePath _ _ _ (closingArc_injective (-1))) ?_
    rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases twistStrand_eq_closingArc (Or.inl rfl) (Or.inr rfl) ht.symm with ⟨-, -, h⟩ | ⟨hs, -, -⟩
    · norm_num at h
    · exact congrArg (twistStrand 3 1) hs
  have i₂ : Function.Injective
      ((curvePath (twistStrand 3 (-1)) (continuous_twistStrand 3 (-1)) e23 rfl).trans
        (curvePath (closingArc 1) (continuous_closingArc 1) e34 e41)) := by
    refine injective_path_trans (injective_curvePath _ _ _ (twistStrand_injective 3 (-1)))
      (injective_curvePath _ _ _ (closingArc_injective 1)) ?_
    rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases twistStrand_eq_closingArc (Or.inr rfl) (Or.inl rfl) ht.symm with ⟨-, -, h⟩ | ⟨hs, -, -⟩
    · norm_num at h
    · exact congrArg (twistStrand 3 (-1)) hs
  have h := exists_circle_of_arcs _ _ i₁ i₂ (by
    rw [Path.trans_range, Path.trans_range]
    rintro _ ⟨⟨s, rfl⟩ | ⟨s, rfl⟩, ⟨t, ht⟩ | ⟨t, ht⟩⟩
    · exact absurd ht.symm (twistStrand_ne 3 s t)
    · rcases twistStrand_eq_closingArc (Or.inl rfl) (Or.inl rfl) ht.symm with ⟨hs, -, -⟩ | ⟨-, -, h⟩
      · exact Or.inl (congrArg (twistStrand 3 1) hs)
      · rw [hc3] at h
        norm_num at h
    · rcases twistStrand_eq_closingArc (Or.inr rfl) (Or.inr rfl) ht with ⟨-, hs, -⟩ | ⟨-, -, h⟩
      · exact Or.inr (congrArg (closingArc (-1)) hs)
      · rw [hc3] at h
        norm_num at h
    · exact absurd ht (closingArc_ne t.2 s.2))
  simpa only [Path.trans_range, range_curvePath] using h

/-- The closure of the parallel strands on the side `ε` lies on that side of the plane
`x = 1 / 2`. -/
lemma closure_zero_side {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ twistStrand 0 ε '' Icc 0 1 ∪ closingArc ε '' Icc 0 1) : 0 < ε * (p.1.1 - 1 / 2) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rcases hp with ⟨s, -, rfl⟩ | ⟨s, hs, rfl⟩
  · have hr : 0 < 1 / 2 - s * (1 - s) := by nlinarith [sq_nonneg (s - 1 / 2)]
    have : ε * ((twistStrand 0 ε s).1.1 - 1 / 2) = ε * ε * (1 / 2 - s * (1 - s)) := by
      simp only [twistStrand, Int.cast_zero, mul_zero, zero_mul, cos_zero, mul_one]
      ring
    rw [this, hε2, one_mul]
    exact hr
  · have hr : 0 < 1 / 2 + s * (1 - s) := by nlinarith [hs.1, hs.2]
    have : ε * ((closingArc ε s).1.1 - 1 / 2) = ε * ε * (1 / 2 + s * (1 - s)) := by
      simp only [closingArc]
      ring
    rw [this, hε2, one_mul]
    exact hr

lemma twistStrand_mem_twistTangle (k : ℤ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : twistStrand k ε s ∈ twistTangle k := by
  rw [twistTangle_eq_strands]
  rcases hε with rfl | rfl
  · exact Or.inl ⟨s, hs, rfl⟩
  · exact Or.inr ⟨s, hs, rfl⟩

/-- The move inside a link: whatever the rest `C` of the link is, as long as it meets the box at
most in the four end points of the strands, replacing the two parallel strands in the box by the
strands with three half-twists is a 3-move, and the part `C` stays as it is.  The strands may
thus go on beyond the box and close up. -/
theorem isNMove_three_union {C : Set ((ℝ × ℝ) × ℝ)}
    (hC : C ∩ box ⊆ {((0, 0), 0), ((1, 0), 0), ((0, 1), 0), ((1, 1), 0)}) :
    IsNMove 3 (twistTangle 0 ∪ C) (twistTangle 3 ∪ C) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e00 : ∀ k : ℤ, (((0, 0), 0) : (ℝ × ℝ) × ℝ) ∈ twistTangle k := fun k => by
    have := twistStrand_mem_twistTangle k (Or.inr rfl) h0
    rw [twistStrand_zero_eq] at this
    norm_num at this
    exact this
  have e10 : ∀ k : ℤ, (((1, 0), 0) : (ℝ × ℝ) × ℝ) ∈ twistTangle k := fun k => by
    have := twistStrand_mem_twistTangle k (Or.inl rfl) h0
    rw [twistStrand_zero_eq] at this
    norm_num at this
    exact this
  have ends0 : ({((0, 0), 0), ((1, 0), 0), ((0, 1), 0), ((1, 1), 0)} : Set ((ℝ × ℝ) × ℝ)) ⊆
      twistTangle 0 := by
    rintro p (rfl | rfl | rfl | rfl)
    · exact e00 0
    · exact e10 0
    · have := twistStrand_mem_twistTangle 0 (Or.inr rfl) h1
      rw [twistStrand_zero_one_eq] at this
      norm_num at this
      exact this
    · have := twistStrand_mem_twistTangle 0 (Or.inl rfl) h1
      rw [twistStrand_zero_one_eq] at this
      norm_num at this
      exact this
  have ends3 : ({((0, 0), 0), ((1, 0), 0), ((0, 1), 0), ((1, 1), 0)} : Set ((ℝ × ℝ) × ℝ)) ⊆
      twistTangle 3 := by
    rintro p (rfl | rfl | rfl | rfl)
    · exact e00 3
    · exact e10 3
    · have := twistStrand_mem_twistTangle 3 (Or.inl rfl) h1
      rw [twistStrand_three_one_eq] at this
      norm_num at this
      exact this
    · have := twistStrand_mem_twistTangle 3 (Or.inr rfl) h1
      rw [twistStrand_three_one_eq] at this
      norm_num at this
      exact this
  have key : ∀ k : ℤ, ({((0, 0), 0), ((1, 0), 0), ((0, 1), 0), ((1, 1), 0)} :
      Set ((ℝ × ℝ) × ℝ)) ⊆ twistTangle k → (twistTangle k ∪ C) ∩ box = twistTangle k ∧
      (twistTangle k ∪ C) \ box = C \ box := fun k hk =>
    ⟨by rw [union_inter_distrib_right, inter_eq_left.2 (twistTangle_subset_box k),
      union_eq_left.2 (hC.trans hk)],
     by rw [union_sdiff_distrib, sdiff_eq_empty.2 (twistTangle_subset_box k), empty_union]⟩
  refine ⟨3, Or.inl rfl, Or.inl ⟨id, IsOpenEmbedding.id, ?_, ?_, ?_⟩⟩
  · rw [image_id, image_id, (key 0 ends0).1]
  · rw [image_id, image_id, (key 3 ends3).1]
  · rw [image_id, (key 0 ends0).2, (key 3 ends3).2]

/-- **A 3-move between closed links.**  Close the strands up by the two arcs
`|x - 1 / 2| = 1 / 2 + y (1 - y)`, `0 ≤ y ≤ 1`, of the plane `z = 0`: they lie outside the box
and join the upper end points of the strands to the lower ones on either side.  The closure of
the two parallel strands and the closure of the strands with three half-twists differ by a
3-move.  The first is a link of two components, two disjoint simple closed curves (images of
the circle `ℝ / ℤ` under continuous injective maps); the second is a knot, one simple closed
curve: the move has joined the two components.  (These are the closed braids on two strands
with no crossing and with three crossings; only the numbers of components are established
here, not the knot types.) -/
theorem isNMove_three_closure :
    IsNMove 3
      (twistTangle 0 ∪ {p : (ℝ × ℝ) × ℝ | p.1.2 ∈ Icc (0 : ℝ) 1 ∧
        |p.1.1 - 1 / 2| = 1 / 2 + p.1.2 * (1 - p.1.2) ∧ p.2 = 0})
      (twistTangle 3 ∪ {p : (ℝ × ℝ) × ℝ | p.1.2 ∈ Icc (0 : ℝ) 1 ∧
        |p.1.1 - 1 / 2| = 1 / 2 + p.1.2 * (1 - p.1.2) ∧ p.2 = 0}) ∧
    (∃ f g : AddCircle (1 : ℝ) → (ℝ × ℝ) × ℝ, Continuous f ∧ Function.Injective f ∧
      Continuous g ∧ Function.Injective g ∧ Disjoint (range f) (range g) ∧
      range f ∪ range g = twistTangle 0 ∪ {p : (ℝ × ℝ) × ℝ | p.1.2 ∈ Icc (0 : ℝ) 1 ∧
        |p.1.1 - 1 / 2| = 1 / 2 + p.1.2 * (1 - p.1.2) ∧ p.2 = 0}) ∧
    ∃ f : AddCircle (1 : ℝ) → (ℝ × ℝ) × ℝ, Continuous f ∧ Function.Injective f ∧
      range f = twistTangle 3 ∪ {p : (ℝ × ℝ) × ℝ | p.1.2 ∈ Icc (0 : ℝ) 1 ∧
        |p.1.1 - 1 / 2| = 1 / 2 + p.1.2 * (1 - p.1.2) ∧ p.2 = 0} := by
  refine ⟨isNMove_three_union ?_, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, z⟩ ⟨⟨hy, hx, hz⟩, hb⟩
    simp only at hy hx hz
    have hxb : x ∈ Icc (0 : ℝ) 1 := hb.1.1
    have habs : |x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hxb.1], by linarith [hxb.2]⟩
    have hu : y * (1 - y) = 0 :=
      le_antisymm (by linarith) (mul_nonneg hy.1 (sub_nonneg.2 hy.2))
    have hx2 : |x - 1 / 2| = 1 / 2 := by rw [hx, hu, add_zero]
    have hx' : x = 1 ∨ x = 0 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hx2 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hy' : y = 0 ∨ y = 1 := by
      rcases mul_eq_zero.1 hu with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    subst hz
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp
  · obtain ⟨f, hf, hfi, hfr⟩ := exists_circle_closure_zero (Or.inl rfl)
    obtain ⟨g, hg, hgi, hgr⟩ := exists_circle_closure_zero (Or.inr rfl)
    refine ⟨f, g, hf, hfi, hg, hgi, ?_, ?_⟩
    · rw [hfr, hgr]
      refine disjoint_left.2 fun p hp hp' => ?_
      have h1 := closure_zero_side (Or.inl rfl) hp
      have h2 := closure_zero_side (Or.inr rfl) hp'
      linarith
    · rw [hfr, hgr, twistTangle_eq_strands, closingArcs_eq]
      ext p
      simp only [mem_union]
      tauto
  · obtain ⟨f, hf, hfi, hfr⟩ := exists_circle_closure_three
    refine ⟨f, hf, hfi, ?_⟩
    rw [hfr, twistTangle_eq_strands, closingArcs_eq]
    ext p
    simp only [mem_union]
    tauto

/-- The (2,2)-move relates the two-half-twist tangle and its quarter turn. -/
theorem isTwoTwoMove_twistTangle : IsTwoTwoMove (twistTangle 2) (quarterTurn '' twistTangle 2) :=
  ⟨2, Or.inl rfl, Or.inl (isReplacement_refl (twistTangle_subset_box 2)
    (quarterTurn_image_subset (twistTangle_subset_box 2)))⟩

lemma twistTangle_ne_quarterTurn {k : ℤ} (hk : k = 2 ∨ k = -2) :
    twistTangle k ≠ quarterTurn '' twistTangle k := by
  intro h
  have hp : ((1 / 2 + 1 * (1 / 2 - 1 / 4 * (1 - 1 / 4)) * cos (π * k * (1 / 4)), (1 / 4 : ℝ)),
      1 * (1 / 2 - 1 / 4 * (1 - 1 / 4)) * sin (π * k * (1 / 4))) ∈ twistTangle k :=
    mem_twistTangle.2 ⟨1, by simp, 1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [h] at hp
  obtain ⟨q, hq, hqp⟩ := hp
  obtain ⟨ε, -, s, -, rfl⟩ := mem_twistTangle.1 hq
  simp only [quarterTurn, Prod.mk.injEq] at hqp
  obtain ⟨⟨h1, -⟩, h3⟩ := hqp
  have hc : cos (π * k * (1 / 4)) = 0 := by
    rcases hk with rfl | rfl
    · rw [show π * ((2 : ℤ) : ℝ) * (1 / 4) = π / 2 by push_cast; ring, cos_pi_div_two]
    · rw [show π * ((-2 : ℤ) : ℝ) * (1 / 4) = -(π / 2) by push_cast; ring, cos_neg,
        cos_pi_div_two]
  rw [hc] at h1
  obtain rfl : s = 1 / 2 := by linarith
  rcases hk with rfl | rfl
  · rw [show π * ((2 : ℤ) : ℝ) * (1 / 2) = π by push_cast; ring, sin_pi,
      show π * ((2 : ℤ) : ℝ) * (1 / 4) = π / 2 by push_cast; ring, sin_pi_div_two] at h3
    norm_num at h3
  · rw [show π * ((-2 : ℤ) : ℝ) * (1 / 2) = -π by push_cast; ring, sin_neg, sin_pi,
      show π * ((-2 : ℤ) : ℝ) * (1 / 4) = -(π / 2) by push_cast; ring, sin_neg,
      sin_pi_div_two] at h3
    norm_num at h3

/-- A (2,2)-move always changes the link. -/
theorem not_isTwoTwoMove_self (L : Set X) : ¬ IsTwoTwoMove L L := by
  rintro ⟨k, hk, h | h⟩
  · exact twistTangle_ne_quarterTurn hk h.tangle_eq
  · exact twistTangle_ne_quarterTurn hk h.tangle_eq.symm

end LocalMove

namespace UnorientedKnotType

/-- Isotopic knots are the same vertex of the crossing-change graph. -/
theorem mk_eq_of_isotopic {f g : ParametrizedKnot} (h : f.Isotopic g) : mk f = mk g :=
  Quot.sound ⟨f, g, rfl, rfl, h⟩

/-- A knot and its reverse (any reparametrization, of degree `±1`) are the same vertex. -/
theorem mk_eq_of_reparam {d : ℤˣ} {f g : ParametrizedKnot} (h : f.Reparam d g) : mk f = mk g :=
  congrArg (Quot.mk _) (Quot.sound ⟨d, h⟩)

/-- Knots whose knot types differ by a crossing change are adjacent, unless isotopic. -/
theorem crossingChangeGraph_adj {f g : ParametrizedKnot}
    (h : KnotType.IsCrossingChange (KnotType.mk f) (KnotType.mk g)) (hne : mk f ≠ mk g) :
    crossingChangeGraph.Adj (mk f) (mk g) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl ⟨f, g, rfl, rfl, h⟩⟩

/-- Isotopic knots are never adjacent: the vertices are isotopy classes and the graph is simple. -/
theorem not_adj_of_isotopic {f g : ParametrizedKnot} (h : f.Isotopic g) :
    ¬ crossingChangeGraph.Adj (mk f) (mk g) := by
  rw [mk_eq_of_isotopic h]
  exact crossingChangeGraph.irrefl

/-- A knot and a reparametrization of it (its reverse, say) are never adjacent. -/
theorem not_adj_of_reparam {d : ℤˣ} {f g : ParametrizedKnot} (h : f.Reparam d g) :
    ¬ crossingChangeGraph.Adj (mk f) (mk g) := by
  rw [mk_eq_of_reparam h]
  exact crossingChangeGraph.irrefl

/-- Adjacent vertices have representatives whose knot types differ by a crossing change, in the
direction `K` to `K'` (the converse of `crossingChangeGraph_adj`: adjacency needs a crossing
change; false for the complete graph on distinct classes). -/
theorem Adj.exists_isCrossingChange {K K' : UnorientedKnotType}
    (h : crossingChangeGraph.Adj K K') :
    ∃ f g : ParametrizedKnot, mk f = K ∧ mk g = K' ∧
      KnotType.IsCrossingChange (KnotType.mk f) (KnotType.mk g) := by
  obtain ⟨-, ⟨f, g, hf, hg, hc⟩ | ⟨f, g, hf, hg, D, D', hD, hD', h1, z, w, hzw, h2, h3⟩⟩ :=
    (SimpleGraph.fromRel_adj _ _ _).1 h
  · exact ⟨f, g, hf, hg, hc⟩
  · exact ⟨g, f, hg, hf, D', D, hD', hD, h1.symm, z, w, hzw, by rw [h1]; exact h2,
      by rw [symmDiff_comm]; exact h3⟩

end UnorientedKnotType

namespace LongRope

/-- The diagonal `t ↦ (t, t, t)` is a long rope. -/
theorem exists_diagonal : ∃ K : LongRope, K.toFun = fun t => (t, t, t) :=
  ⟨{ toFun := fun t => (t, t, t)
     contDiff := contDiff_id.prodMk (contDiff_id.prodMk contDiff_id)
     injective := fun _ _ h => congrArg Prod.fst h
     deriv_ne_zero := fun t h => by
       rw [((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))).deriv] at h
       simpa using congrArg Prod.fst h
     eq_diagonal := fun _ _ => rfl }, rfl⟩

/-- Being asymptotic to the diagonal is not enough: `t ↦ (t, t, t + 1 / (1 + t²))` is not a
long rope. -/
theorem not_exists_asymptotic :
    ¬ ∃ K : LongRope, K.toFun = fun t => (t, t, t + 1 / (1 + t ^ 2)) := by
  rintro ⟨K, hK⟩
  have h3 := congrArg (fun v => v.2.2) ((congrFun hK 1).symm.trans (K.eq_diagonal 1 (by simp)))
  norm_num at h3

/-- A curve through one point twice is not a long rope. -/
theorem not_exists_of_eq {f : ℝ → ℝ × ℝ × ℝ} (h : f 0 = f 1) : ¬ ∃ K : LongRope, K.toFun = f :=
  fun ⟨K, hK⟩ => zero_ne_one (K.injective (by rw [hK]; exact h))

/-- The support is fixed: no long rope leaves the diagonal at `t = 2`. So the translate
`t ↦ K (t − a) + (a, a, a)` of a knotted rope is not a long rope for `a ≥ 3`, and the knotted
part cannot slide off to infinity. -/
theorem not_exists_ne_diagonal_two : ¬ ∃ K : LongRope, K.toFun 2 ≠ (2, 2, 2) :=
  fun ⟨K, hK⟩ => hK (K.eq_diagonal 2 (by norm_num))

/-- The weak `C^∞` topology is finer than pointwise convergence: evaluation at a parameter is
continuous on long ropes. -/
theorem continuous_toFun_apply (t : ℝ) : Continuous fun K : LongRope => K.toFun t := by
  have h : Continuous fun K : LongRope => fun k : ℕ => (⟨iteratedDeriv k K.toFun,
      K.contDiff.continuous_iteratedDeriv k (mod_cast le_top)⟩ : C(ℝ, ℝ × ℝ × ℝ)) :=
    continuous_induced_dom
  convert (continuous_eval_const t).comp ((continuous_apply 0).comp h) using 1
  funext K
  simp [iteratedDeriv_zero]

/-- A long rope lies in its own type space. -/
theorem mem_typeSpace (K : LongRope) : K ∈ K.typeSpace :=
  mem_pathComponent_self K

/-- Type spaces are the classes: `typeSpace K = typeSpace K'` for `K'` in `typeSpace K`. -/
theorem typeSpace_eq_of_mem {K K' : LongRope} (h : K' ∈ K.typeSpace) :
    K.typeSpace = K'.typeSpace :=
  (pathComponent_congr h).symm

lemma ext_toFun {K K' : LongRope} (h : K.toFun = K'.toFun) : K = K' := by
  cases K; cases K'; subst h; rfl

/-- The straight-line isotopy: if every convex combination `(1 − s) K + s K'`, `s ∈ [0, 1]`, is a
long rope (embedded, velocity nowhere zero), then `K'` is in the type space of `K`. The path
`s ↦ (1 − s) K + s K'` is continuous in the weak `C^∞` topology (each derivative is affine in
`s`); in the discrete topology this fails. -/
theorem mem_typeSpace_of_segment {K K' : LongRope}
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective fun t => (1 - s) • K.toFun t + s • K'.toFun t)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      deriv (fun t => (1 - s) • K.toFun t + s • K'.toFun t) t ≠ 0) :
    K' ∈ K.typeSpace := by
  let γ : unitInterval → LongRope := fun s =>
    { toFun := fun t => (1 - (s : ℝ)) • K.toFun t + (s : ℝ) • K'.toFun t
      contDiff := (K.contDiff.const_smul _).add (K'.contDiff.const_smul _)
      injective := hinj s s.2
      deriv_ne_zero := hderiv s s.2
      eq_diagonal := fun t ht => by
        rw [K.eq_diagonal t ht, K'.eq_diagonal t ht, ← add_smul, sub_add_cancel, one_smul] }
  have hγ : Continuous γ := by
    refine continuous_induced_rng.2 (continuous_pi fun k => ?_)
    let F : C(ℝ, ℝ × ℝ × ℝ) :=
      ⟨iteratedDeriv k K.toFun, K.contDiff.continuous_iteratedDeriv k (mod_cast le_top)⟩
    let G : C(ℝ, ℝ × ℝ × ℝ) :=
      ⟨iteratedDeriv k K'.toFun, K'.contDiff.continuous_iteratedDeriv k (mod_cast le_top)⟩
    have h : ∀ s : unitInterval, (⟨iteratedDeriv k (γ s).toFun,
        (γ s).contDiff.continuous_iteratedDeriv k (mod_cast le_top)⟩ : C(ℝ, ℝ × ℝ × ℝ)) =
        (1 - (s : ℝ)) • F + (s : ℝ) • G := fun s => by
      ext1 t
      change iteratedDeriv k (fun t => (1 - (s : ℝ)) • K.toFun t + (s : ℝ) • K'.toFun t) t = _
      rw [iteratedDeriv_fun_add ((K.contDiff.const_smul _).contDiffAt.of_le (mod_cast le_top))
        ((K'.contDiff.const_smul _).contDiffAt.of_le (mod_cast le_top)),
        iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_const_smul_field]
      rfl
    exact (continuous_congr h).2 (((continuous_const.sub continuous_subtype_val).smul
      continuous_const).add (continuous_subtype_val.smul continuous_const))
  exact ⟨⟨⟨γ, hγ⟩, ext_toFun (by funext t; simp [γ]), ext_toFun (by funext t; simp [γ])⟩⟩

/-- A closure of `K` passes through the knotted part `K([−1, 1])`. -/
theorem IsClosure.exists_apply_eq {K : LongRope} {f : ParametrizedKnot} (h : K.IsClosure f)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ z, f z = !₂[(K.toFun t).1, (K.toFun t).2.1, (K.toFun t).2.2] := by
  obtain ⟨R, hR, -, hf, -⟩ := h
  exact ⟨_, hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

noncomputable def closeDen (c : ℝ) : ℝ := c + 2 * smoothTransition (1 - 4 * c / cos 1)

noncomputable def closeOff (c : ℝ) : ℝ :=
  smoothTransition (2 - 2 * c / cos 1) * (2 + cos 1 - c)

lemma closeDen_of_le {c : ℝ} (h : cos 1 / 4 ≤ c) : closeDen c = c := by
  have h1 := cos_one_pos
  rw [closeDen, smoothTransition.zero_of_nonpos, mul_zero, add_zero]
  rw [sub_nonpos, le_div_iff₀ h1]; linarith

lemma closeDen_of_nonpos {c : ℝ} (h : c ≤ 0) : closeDen c = c + 2 := by
  have h1 := cos_one_pos
  rw [closeDen, smoothTransition.one_of_one_le, mul_one]
  have : 4 * c / cos 1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
  linarith

lemma closeDen_pos {c : ℝ} (h : -1 ≤ c) : 0 < closeDen c := by
  have h1 := cos_one_pos
  rcases le_or_gt c 0 with hc | hc
  · rw [closeDen_of_nonpos hc]; linarith
  rcases le_or_gt (cos 1 / 4) c with hc' | hc'
  · rw [closeDen_of_le hc']; exact hc
  · have : 0 < 1 - 4 * c / cos 1 := by rw [sub_pos, div_lt_one h1]; linarith
    have := smoothTransition.pos_of_pos this
    rw [closeDen]; positivity

lemma closeOff_of_le {c : ℝ} (h : cos 1 ≤ c) : closeOff c = 0 := by
  have h1 := cos_one_pos
  rw [closeOff, smoothTransition.zero_of_nonpos, zero_mul]
  rw [sub_nonpos, le_div_iff₀ h1]; linarith

lemma closeOff_of_le_half {c : ℝ} (h : c ≤ cos 1 / 2) : closeOff c = 2 + cos 1 - c := by
  have h1 := cos_one_pos
  rw [closeOff, smoothTransition.one_of_one_le, one_mul]
  rw [le_sub_comm, div_le_iff₀ h1]; linarith

lemma closeOff_strictAntiOn : StrictAntiOn closeOff (Iic (cos 1)) := by
  intro c hc c' hc' hlt
  have h1 := cos_one_pos
  have hpos : 0 < smoothTransition (2 - 2 * c / cos 1) := by
    apply smoothTransition.pos_of_pos
    rw [sub_pos, div_lt_iff₀ h1]; linarith [show c < cos 1 from hlt.trans_le hc']
  have hmono : smoothTransition (2 - 2 * c' / cos 1) ≤ smoothTransition (2 - 2 * c / cos 1) :=
    smoothTransition.monotone (by gcongr)
  have hn := smoothTransition.nonneg (2 - 2 * c' / cos 1)
  simp only [closeOff]
  have hc'' : (0 : ℝ) < 2 + cos 1 - c' := by linarith [show c' ≤ cos 1 from hc']
  calc smoothTransition (2 - 2 * c' / cos 1) * (2 + cos 1 - c')
      ≤ smoothTransition (2 - 2 * c / cos 1) * (2 + cos 1 - c') := by gcongr
    _ < smoothTransition (2 - 2 * c / cos 1) * (2 + cos 1 - c) := by gcongr

lemma contDiff_closeDen : ContDiff ℝ ∞ closeDen := by
  unfold closeDen
  exact contDiff_id.add (contDiff_const.mul
    ((smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)))

lemma contDiff_closeOff : ContDiff ℝ ∞ closeOff := by
  unfold closeOff
  exact ((smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)).mul (by fun_prop)

noncomputable def closeAlong (s c : ℝ) : ℝ := 2 * arctan (s / closeDen c)

lemma contDiff_closeAlong_exp :
    ContDiff ℝ ∞ fun t : ℝ => closeAlong (sin t) (cos t) := by
  unfold closeAlong
  exact contDiff_const.mul (contDiff_arctan.comp (contDiff_sin.div
    (contDiff_closeDen.comp contDiff_cos) fun t => (closeDen_pos (neg_one_le_cos t)).ne'))

noncomputable def closeFun (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[closeAlong (z : ℂ).im (z : ℂ).re + closeOff (z : ℂ).re,
    closeAlong (z : ℂ).im (z : ℂ).re + closeOff (z : ℂ).re,
    closeAlong (z : ℂ).im (z : ℂ).re - closeOff (z : ℂ).re]

lemma closeFun_exp (t : ℝ) : closeFun (Circle.exp t) =
    !₂[closeAlong (sin t) (cos t) + closeOff (cos t), closeAlong (sin t) (cos t) + closeOff (cos t),
      closeAlong (sin t) (cos t) - closeOff (cos t)] := by
  simp only [closeFun, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma closeFun_injective : Function.Injective closeFun := by
  intro z w h
  have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
  simp [closeFun] at h0 h2
  have hA : closeAlong (z : ℂ).im (z : ℂ).re = closeAlong (w : ℂ).im (w : ℂ).re := by linarith
  have hO : closeOff (z : ℂ).re = closeOff (w : ℂ).re := by linarith
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z; rw [Complex.normSq_apply] at this; nlinarith
  have hw : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe w; rw [Complex.normSq_apply] at this; nlinarith
  have h1 := cos_one_pos
  have key : ∀ {a b : Circle}, (a : ℂ).re < (b : ℂ).re → (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 →
      (b : ℂ).re ^ 2 + (b : ℂ).im ^ 2 = 1 →
      closeAlong (a : ℂ).im (a : ℂ).re = closeAlong (b : ℂ).im (b : ℂ).re →
      closeOff (a : ℂ).re = closeOff (b : ℂ).re → False := by
    intro a b hlt ha hb hA hO
    rcases le_or_gt (cos 1) (a : ℂ).re with hca | hca
    · have hda := closeDen_of_le (show cos 1 / 4 ≤ (a : ℂ).re by linarith)
      have hdb := closeDen_of_le (show cos 1 / 4 ≤ (b : ℂ).re by linarith)
      simp only [closeAlong, hda, hdb, mul_right_inj' (two_ne_zero' ℝ)] at hA
      have hq := arctan_injective hA
      have ha0 : 0 < (a : ℂ).re := by linarith
      have hb0 : 0 < (b : ℂ).re := by linarith
      rw [div_eq_div_iff ha0.ne' hb0.ne'] at hq
      have : (b : ℂ).re ^ 2 = (a : ℂ).re ^ 2 := by
        linear_combination (a : ℂ).re ^ 2 * hb - (b : ℂ).re ^ 2 * ha +
          ((a : ℂ).im * (b : ℂ).re + (b : ℂ).im * (a : ℂ).re) * hq
      nlinarith
    · have hlt' : closeOff (min (b : ℂ).re (cos 1)) < closeOff (a : ℂ).re :=
        closeOff_strictAntiOn hca.le (mem_Iic.2 (min_le_right _ _)) (lt_min hlt hca)
      rcases le_total (b : ℂ).re (cos 1) with hb' | hb'
      · rw [min_eq_left hb'] at hlt'; linarith
      · rw [min_eq_right hb', closeOff_of_le le_rfl, ← closeOff_of_le hb'] at hlt'; linarith
  have hre : (z : ℂ).re = (w : ℂ).re := by
    rcases lt_trichotomy (z : ℂ).re (w : ℂ).re with hlt | heq | hgt
    · exact (key hlt hz hw hA hO).elim
    · exact heq
    · exact (key hgt hw hz hA.symm hO.symm).elim
  simp only [closeAlong, hre, mul_right_inj' (two_ne_zero' ℝ)] at hA
  have hpos := closeDen_pos (show -1 ≤ (w : ℂ).re by nlinarith)
  have him := (div_left_inj' hpos.ne').1 (arctan_injective hA)
  exact Circle.ext (Complex.ext hre him)

lemma contDiff_closeFun_exp : ContDiff ℝ ∞ fun t => closeFun (Circle.exp t) := by
  simp only [closeFun_exp]
  have hA := contDiff_closeAlong_exp
  have hO : ContDiff ℝ ∞ fun t => closeOff (cos t) := contDiff_closeOff.comp contDiff_cos
  exact contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> [exact hA.add hO; exact hA.add hO; exact hA.sub hO]

lemma hasDerivAt_closeAlong_of_lt {t : ℝ} (h : cos 1 / 4 < cos t) :
    HasDerivAt (fun s => closeAlong (sin s) (cos s)) 2 t := by
  have hev : (fun s => closeAlong (sin s) (cos s)) =ᶠ[𝓝 t] fun s => 2 * arctan (sin s / cos s) := by
    filter_upwards [continuous_cos.continuousAt.eventually (lt_mem_nhds h)] with s hs
    simp only [closeAlong, closeDen_of_le hs.le]
  have hc : cos t ≠ 0 := by have := cos_one_pos; exact (show 0 < cos t by linarith).ne'
  have hd := ((hasDerivAt_arctan _).comp t
    ((hasDerivAt_sin t).div (hasDerivAt_cos t) hc)).const_mul 2
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

lemma hasDerivAt_closeAlong_of_neg {t : ℝ} (h : cos t < 0) :
    HasDerivAt (fun s => closeAlong (sin s) (cos s))
      (2 * (1 / (1 + (sin t / (cos t + 2)) ^ 2) *
        ((cos t * (cos t + 2) - sin t * -sin t) / (cos t + 2) ^ 2))) t := by
  have hev : (fun s => closeAlong (sin s) (cos s)) =ᶠ[𝓝 t]
      fun s => 2 * arctan (sin s / (cos s + 2)) := by
    filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds h)] with s hs
    simp only [closeAlong, closeDen_of_nonpos hs.le]
  have hc : cos t + 2 ≠ 0 := by linarith [neg_one_le_cos t]
  exact (((hasDerivAt_arctan _).comp t
    ((hasDerivAt_sin t).div ((hasDerivAt_cos t).add_const 2) hc)).const_mul 2).congr_of_eventuallyEq
      hev

lemma hasDerivAt_closeOff_of_lt {t : ℝ} (h : cos t < cos 1 / 2) :
    HasDerivAt (fun s => closeOff (cos s)) (sin t) t := by
  have hev : (fun s => closeOff (cos s)) =ᶠ[𝓝 t] fun s => 2 + cos 1 - cos s := by
    filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds h)] with s hs
    exact closeOff_of_le_half hs.le
  simpa using ((hasDerivAt_cos t).const_sub (2 + cos 1)).congr_of_eventuallyEq hev

lemma deriv_closeFun_exp_ne_zero (t : ℝ) :
    deriv (fun t => closeFun (Circle.exp t)) t ≠ 0 := by
  intro h0
  have hd : HasDerivAt (fun t => closeFun (Circle.exp t)) 0 t := by
    rw [← h0]; exact (contDiff_closeFun_exp.differentiable (by simp)).differentiableAt.hasDerivAt
  have hp : ∀ i : Fin 3, HasDerivAt (fun t => closeFun (Circle.exp t) i) 0 t := fun i => by
    have := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      t hd
    rw [map_zero] at this
    exact this
  have hsum : HasDerivAt (fun s => 2 * closeAlong (sin s) (cos s)) 0 t := by
    have e : (fun s => 2 * closeAlong (sin s) (cos s)) =
        fun s => closeFun (Circle.exp s) 0 + closeFun (Circle.exp s) 2 := by
      funext s; simp [closeFun_exp]; ring
    rw [e]; simpa using (hp 0).fun_add (hp 2)
  have hdiff : HasDerivAt (fun s => 2 * closeOff (cos s)) 0 t := by
    have e : (fun s => 2 * closeOff (cos s)) =
        fun s => closeFun (Circle.exp s) 0 - closeFun (Circle.exp s) 2 := by
      funext s; simp [closeFun_exp]; ring
    rw [e]; simpa using (hp 0).fun_sub (hp 2)
  have h1 := cos_one_pos
  have h1' := cos_le_one 1
  rcases lt_or_ge (cos 1 / 4) (cos t) with hc | hc
  · have := ((hasDerivAt_closeAlong_of_lt hc).const_mul 2).unique hsum; norm_num at this
  · have h2 := ((hasDerivAt_closeOff_of_lt (by linarith)).const_mul 2).unique hdiff
    have hs : sin t = 0 := by linarith
    have hcos : cos t = -1 := by
      have := sin_sq_add_cos_sq t; rw [hs] at this; nlinarith
    have h3 := ((hasDerivAt_closeAlong_of_neg (by linarith)).const_mul 2).unique hsum
    rw [hs, hcos] at h3; norm_num at h3

noncomputable def closeKnot : ParametrizedKnot where
  toFun := closeFun
  injective' := closeFun_injective
  contDiff' := contDiff_closeFun_exp
  deriv_ne_zero' := deriv_closeFun_exp_ne_zero

lemma closeAlong_eq {θ : ℝ} (h1 : -(π / 2) < θ) (h2 : θ < π / 2) (hc : cos 1 / 4 ≤ cos θ) :
    closeAlong (sin θ) (cos θ) = 2 * θ := by
  rw [closeAlong, closeDen_of_le hc, ← tan_eq_sin_div_cos, arctan_tan h1 h2]

lemma closeOff_nonneg {c : ℝ} (h : c ≤ 1) : 0 ≤ closeOff c := by
  have := cos_one_pos
  exact mul_nonneg (smoothTransition.nonneg _) (by linarith)

/-- The diagonal long rope has a closure `f`, a smooth planar closing arc in `x = y`
(`Real.smoothTransition`), so it lies in `spaceOfType (KnotType.mk f)`. -/
theorem exists_isClosure_diagonal (D : LongRope) (hD : D.toFun = fun t => (t, t, t)) :
    ∃ f, D.IsClosure f ∧ D ∈ spaceOfType (KnotType.mk f) := by
  have hc1 := cos_one_pos
  have hpi := pi_gt_three
  have hcl : D.IsClosure closeKnot := by
    refine ⟨2, one_le_two, fun t ht => ?_, fun t ht => ?_, fun θ hθ => ?_⟩
    · simp only [hD]
      have := abs_le.2 ⟨ht.1, ht.2⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · have hθ : |t / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hcos : cos 1 ≤ cos (t / 2) := by
        rw [← cos_abs (t / 2)]
        exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hθ
      have hA := closeAlong_eq (θ := t / 2) (by linarith [neg_abs_le (t / 2)])
        (by linarith [le_abs_self (t / 2)]) (by linarith)
      change closeFun _ = _
      rw [closeFun_exp, hA, closeOff_of_le hcos, hD]
      simp only [add_zero, sub_zero, mul_div_cancel₀ t two_ne_zero]
    · change closeFun _ 0 = closeFun _ 1 ∧ (2 ≤ |closeFun _ 0| ∨ 2 ≤ |closeFun _ 2|)
      simp only [closeFun_exp]
      refine ⟨by simp, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      rcases le_or_gt (cos θ) (cos 1 / 2) with hc | hc
      · rw [closeOff_of_le_half hc]
        rcases le_or_gt 0 (closeAlong (sin θ) (cos θ)) with hA | hA
        · left; rw [abs_of_nonneg (by linarith)]; linarith
        · right; rw [abs_of_neg (by linarith)]; linarith
      · have hO := closeOff_nonneg (cos_le_one θ)
        rcases lt_or_ge θ (π / 2) with h1 | h1
        · rw [closeAlong_eq (by linarith [hθ.1]) h1 (by linarith)]
          left; rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
        rcases le_or_gt θ (π + π / 2) with h2 | h2
        · linarith [cos_nonpos_of_pi_div_two_le_of_le h1 h2]
        have hA : closeAlong (sin θ) (cos θ) = 2 * (θ - 2 * π) := by
          rw [← sin_sub_two_pi, ← cos_sub_two_pi]
          exact closeAlong_eq (by linarith) (by linarith [hθ.2]) (by rw [cos_sub_two_pi]; linarith)
        rw [hA]; right; rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]
  exact ⟨closeKnot, hcl, closeKnot, hcl, rfl⟩

end LongRope

namespace StringLink

variable {n : ℕ}

/-- The trivial string link (vertical strands over the base points) exists. -/
theorem exists_trivial (n : ℕ) :
    ∃ σ : StringLink n, ∀ j t, σ.toFun j t = (GeometricBraid.basePoint j, t) :=
  ⟨{ toFun := fun j t => (GeometricBraid.basePoint j, t)
     contDiff := fun _ => contDiff_const.prodMk contDiff_id
     deriv_ne_zero := fun j t _ h => by
       rw [((hasDerivAt_const t (GeometricBraid.basePoint j)).prodMk (hasDerivAt_id' t)).deriv] at h
       simpa using congrArg Prod.snd h
     injOn := fun a _ b _ h => by
       have h1 : ((a.1 : ℕ) : ℝ) = (b.1 : ℕ) := congrArg (·.1.1) h
       exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (congrArg (·.2) h)
     source := fun _ => rfl
     target := fun _ => rfl
     height_mem := fun _ _ ht => ht }, fun _ _ => rfl⟩

/-- A strand from `(0, 0)` to `(1, 0)` (a braid, not a string link) is excluded. -/
theorem not_exists_crossed :
    ¬ ∃ σ : StringLink 2, ∀ t, σ.toFun 0 t = (((t : ℝ), 0), t) := by
  rintro ⟨σ, hσ⟩
  have h := (hσ 1).symm.trans (σ.target 0)
  have := congrArg (·.1.1) h
  simp [GeometricBraid.basePoint] at this

/-- The class of the trivial string link is the unit. -/
theorem toConcordanceGroup_eq_one (σ : StringLink n)
    (hσ : ∀ j t, σ.toFun j t = (GeometricBraid.basePoint j, t)) : toConcordanceGroup σ = 1 :=
  PresentedGroup.one_of_mem (Or.inr (Or.inr ⟨σ, hσ, rfl⟩))

/-- Concordant string links have the same class. -/
theorem Concordant.toConcordanceGroup_eq {σ τ : StringLink n} (h : Concordant σ τ) :
    toConcordanceGroup σ = toConcordanceGroup τ :=
  PresentedGroup.mk_eq_mk_of_inv_mul_mem (Or.inl ⟨σ, τ, h, rfl⟩)

/-- The class of a stack is the product of the classes. -/
theorem IsStack.toConcordanceGroup_mul {σ τ ρ : StringLink n} (h : IsStack σ τ ρ) :
    toConcordanceGroup σ * toConcordanceGroup τ = toConcordanceGroup ρ := by
  rw [toConcordanceGroup, toConcordanceGroup, PresentedGroup.of, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.mk_eq_mk_of_inv_mul_mem (Or.inr (Or.inl ⟨σ, τ, ρ, h, rfl⟩))

/-- If `σ` stacked below `τ` is the trivial string link, the class of `τ` is the inverse of the
class of `σ`. -/
theorem IsStack.toConcordanceGroup_eq_inv {σ τ ρ : StringLink n} (h : IsStack σ τ ρ)
    (hρ : ∀ j t, ρ.toFun j t = (GeometricBraid.basePoint j, t)) :
    toConcordanceGroup τ = (toConcordanceGroup σ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (h.toConcordanceGroup_mul.trans (toConcordanceGroup_eq_one ρ hρ))

/-- The concordance group on zero strands is trivial (every string link on no strands is the
trivial one). -/
theorem concordanceGroup_zero_eq_one (x : ConcordanceGroup 0) : x = 1 := by
  induction x using PresentedGroup.induction_on with
  | H z =>
    induction z using FreeGroup.induction_on with
    | C1 => exact map_one _
    | of σ => exact toConcordanceGroup_eq_one σ fun j => j.elim0
    | inv_of σ h => rw [map_inv, h, inv_one]
    | mul x y hx hy => rw [map_mul, hx, hy, one_mul]

lemma hasFDerivAt_product (f : ℝ → (ℝ × ℝ) × ℝ) (x : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f x.1) :
    HasFDerivAt (fun q : ℝ × ℝ => (f q.1, q.2))
      (((fderiv ℝ f x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
  (hf.hasFDerivAt.comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd

/-- Every string link is concordant to itself by the product concordance
`F j (t, u) = (σ j t, u)`, which meets every clause of `Concordant`. -/
theorem concordant_refl (σ : StringLink n) : Concordant σ σ := by
  refine ⟨fun j q => (σ.toFun j q.1, q.2), fun j => ((σ.contDiff j).comp contDiff_fst).prodMk
    contDiff_snd, ?_, ?_, fun j t _ => ⟨rfl, rfl⟩, fun j u _ => ?_, ?_⟩
  · intro j p hp
    obtain ⟨⟨hs0, hs1⟩, -⟩ := hp
    have hd : DifferentiableAt ℝ (σ.toFun j) p.1 :=
      ((σ.contDiff j).differentiable (by simp)).differentiableAt
    rw [(hasFDerivAt_product (σ.toFun j) p hd).fderiv, injective_iff_map_eq_zero]
    rintro ⟨v1, v2⟩ hv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hv
    obtain ⟨h1, rfl⟩ := hv
    have : (fderiv ℝ (σ.toFun j) p.1) v1 = v1 • deriv (σ.toFun j) p.1 := by
      rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
    rw [this, smul_eq_zero] at h1
    exact Prod.ext (h1.resolve_right (σ.deriv_ne_zero j p.1 ⟨hs0, hs1⟩)) rfl
  · rintro ⟨j, s, u⟩ ⟨-, hs, -⟩ ⟨j', s', u'⟩ ⟨-, hs', -⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have := σ.injOn (show (j, s) ∈ univ ×ˢ Icc 0 1 from ⟨trivial, hs⟩)
      (show (j', s') ∈ univ ×ˢ Icc 0 1 from ⟨trivial, hs'⟩) h1
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · exact ⟨by simp only [σ.source], by simp only [σ.target]⟩
  · rintro j ⟨s, u⟩ ⟨hs, hu⟩
    exact ⟨σ.height_mem j s hs, hu⟩

/-- The trivial string link is its own stack with itself. -/
theorem isStack_trivial (σ : StringLink n)
    (hσ : ∀ j t, σ.toFun j t = (GeometricBraid.basePoint j, t)) : IsStack σ σ σ :=
  fun j t _ => by constructor <;> simp [hσ]

end StringLink

namespace LongRope

/-- The diagonal `t ↦ (t, t, t)`: the straight long unknot. -/
def diagonal : LongRope where
  toFun t := (t, t, t)
  contDiff := contDiff_id.prodMk (contDiff_id.prodMk contDiff_id)
  injective := fun _ _ h => congrArg Prod.fst h
  deriv_ne_zero := fun t h => by
    rw [((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))).deriv] at h
    simpa using congrArg Prod.fst h
  eq_diagonal := fun _ _ => rfl

/-- The bulge `t ↦ smoothTransition (1 − t²)`: smooth, `0` for `1 ≤ |t|`, `1` at `t = 0`. -/
noncomputable def bulge (t : ℝ) : ℝ := smoothTransition (1 - t ^ 2)

lemma contDiff_bulge : ContDiff ℝ ∞ bulge := by
  unfold bulge
  exact (smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)

lemma bulge_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : bulge t = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [(one_le_sq_iff_one_le_abs t).2 ht])

lemma bulge_zero : bulge 0 = 1 := by
  simp [bulge, smoothTransition.one_of_one_le]

/-- A visibly non-straight long rope: the diagonal with a smooth bulge in the `y`-direction,
`t ↦ (t, t + bulge t, t)`, a long unknot in the plane `x = z` equal to the diagonal for
`1 ≤ |t|`. -/
noncomputable def bumped : LongRope where
  toFun t := (t, t + bulge t, t)
  contDiff := contDiff_id.prodMk ((contDiff_id.add contDiff_bulge).prodMk contDiff_id)
  injective := fun _ _ h => congrArg Prod.fst h
  deriv_ne_zero := fun t h => by
    have hb : HasDerivAt bulge (deriv bulge t) t :=
      ((contDiff_bulge.differentiable (by simp)) t).hasDerivAt
    have hd : HasDerivAt (fun t => (t, t + bulge t, t)) (1, 1 + deriv bulge t, 1) t :=
      (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).add hb).prodMk (hasDerivAt_id' t))
    rw [hd.deriv] at h
    simpa using congrArg Prod.fst h
  eq_diagonal := fun t ht => by simp [bulge_of_one_le_abs ht]

/-- The bumped rope leaves the diagonal: it passes through `(0, 1, 0)`. -/
theorem bumped_apply_zero : bumped.toFun 0 = (0, 1, 0) := by
  simp [bumped, bulge_zero]

/-- The bumped rope is a different point of the space of long ropes. -/
theorem bumped_ne_diagonal : bumped ≠ diagonal := fun h => by
  have := congrArg (fun K : LongRope => K.toFun 0) h
  simp [bumped, diagonal, bulge_zero] at this

/-- The diagonal has a knot type: it lies in some `spaceOfType κ`. -/
theorem diagonal_mem_spaceOfType : ∃ κ, diagonal ∈ spaceOfType κ := by
  obtain ⟨f, -, hf⟩ := exists_isClosure_diagonal diagonal rfl
  exact ⟨_, hf⟩

end LongRope

namespace StringLink

/-- The trivial string link on `n` strings: vertical strands over the base points. -/
def vertical (n : ℕ) : StringLink n where
  toFun j t := (GeometricBraid.basePoint j, t)
  contDiff := fun _ => contDiff_const.prodMk contDiff_id
  deriv_ne_zero := fun j t _ h => by
    rw [((hasDerivAt_const t (GeometricBraid.basePoint j)).prodMk (hasDerivAt_id' t)).deriv] at h
    simpa using congrArg Prod.snd h
  injOn := fun a _ b _ h => by
    have h1 : ((a.1 : ℕ) : ℝ) = (b.1 : ℕ) := congrArg (·.1.1) h
    exact Prod.ext (Fin.ext (by exact_mod_cast h1)) (congrArg (·.2) h)
  source := fun _ => rfl
  target := fun _ => rfl
  height_mem := fun _ _ ht => ht

/-- The trivial 2-string link: the unit of `C₂`. -/
def verticalTwo : StringLink 2 := vertical 2

/-- The trivial string link represents the unit of the concordance group. -/
theorem toConcordanceGroup_vertical (n : ℕ) : toConcordanceGroup (vertical n) = 1 :=
  toConcordanceGroup_eq_one _ fun _ _ => rfl

/-- The sign `2j − 1 = ∓1` of the strand `j : Fin 2`. -/
def twistSign (j : Fin 2) : ℝ := 2 * ((j : ℕ) : ℝ) - 1

lemma twistSign_injective : Function.Injective twistSign := fun j j' h => by
  have : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := by unfold twistSign at h; linarith
  exact Fin.ext (by exact_mod_cast this)

/-- The planar part of strand `j` of the full twist: the circle of radius `½` about `(½, 0)`,
starting at the base point `j` (`s = 2j − 1 = ∓1`). -/
noncomputable def twistCircle (j : Fin 2) (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + twistSign j / 2 * cos (2 * π * t), twistSign j / 2 * sin (2 * π * t))

lemma contDiff_twistCircle (j : Fin 2) : ContDiff ℝ ∞ (twistCircle j) := by
  unfold twistCircle
  exact (contDiff_const.add (contDiff_const.mul (contDiff_cos.comp (by fun_prop)))).prodMk
    (contDiff_const.mul (contDiff_sin.comp (by fun_prop)))

/-- The full twist on two strings (the pure braid `σ₁²`): strand `j` winds once about the axis
`(½, 0)`, `t ↦ ((½ + ½ s cos 2πt, ½ s sin 2πt), t)`, `s = 2j − 1`; the strands are antipodal on
the circle at every height, so they are disjoint. -/
noncomputable def fullTwist : StringLink 2 where
  toFun j t := (twistCircle j t, t)
  contDiff := fun j => (contDiff_twistCircle j).prodMk contDiff_id
  deriv_ne_zero := fun j t _ h => by
    have hd := (((contDiff_twistCircle j).differentiable (by simp)) t).hasDerivAt.prodMk
      (hasDerivAt_id' t)
    rw [hd.deriv] at h
    simpa using congrArg Prod.snd h
  injOn := fun a _ b _ h => by
    obtain ⟨j, t⟩ := a
    obtain ⟨j', t'⟩ := b
    have ht : t = t' := congrArg Prod.snd h
    subst ht
    have hc := congrArg Prod.fst h
    simp only [twistCircle, Prod.mk.injEq] at hc
    obtain ⟨hc1, hc2⟩ := hc
    refine Prod.ext (twistSign_injective ?_) rfl
    by_contra hne
    have hd : twistSign j - twistSign j' ≠ 0 := sub_ne_zero.2 hne
    have hcos : cos (2 * π * t) = 0 := by
      have : (twistSign j - twistSign j') * cos (2 * π * t) = 0 := by linear_combination 2 * hc1
      exact (mul_eq_zero.1 this).resolve_left hd
    have hsin : sin (2 * π * t) = 0 := by
      have : (twistSign j - twistSign j') * sin (2 * π * t) = 0 := by linear_combination 2 * hc2
      exact (mul_eq_zero.1 this).resolve_left hd
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hcos, hsin] at this
    norm_num at this
  source := fun j => by
    fin_cases j <;> norm_num [twistCircle, twistSign, GeometricBraid.basePoint]
  target := fun j => by
    fin_cases j <;>
      norm_num [twistCircle, twistSign, GeometricBraid.basePoint, cos_two_pi, sin_two_pi]
  height_mem := fun _ _ ht => ht

/-- The full twist is not the trivial string link: at mid-height strand `0` sits over the base
point `1`. -/
theorem fullTwist_ne_verticalTwo : fullTwist ≠ verticalTwo := fun h => by
  have hπ : 2 * π * (1 / 2) = π := by ring
  have := congrArg (fun σ : StringLink 2 => (σ.toFun 0 (1 / 2)).1.1) h
  simp only [fullTwist, verticalTwo, vertical, twistCircle] at this
  rw [hπ, cos_pi] at this
  norm_num [twistSign, GeometricBraid.basePoint] at this

end StringLink

