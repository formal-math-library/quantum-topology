import Canon.Topology.Knot.LocalMove.Delta
import Canon.Lemmas.Topology.ConeExtension
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set unitInterval

namespace LocalMove

variable {X : Type*} [TopologicalSpace X]

lemma abs_squeeze_lt (x : ℝ) : |x / (1 + |x|)| < 1 := by
  have h : 0 < 1 + |x| := by positivity
  rw [abs_div, abs_of_pos h, div_lt_one h]; linarith

lemma squeeze_injective : Function.Injective fun x : ℝ => x / (1 + |x|) := by
  have key : ∀ x : ℝ, x / (1 + |x|) / (1 - |x / (1 + |x|)|) = x := by
    intro x
    have h : 0 < 1 + |x| := by positivity
    have h' : 1 + |x| ≠ 0 := h.ne'
    have e : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by field_simp; ring
    rw [abs_div, abs_of_pos h, e]
    field_simp
  intro x y hxy
  calc x = _ := (key x).symm
    _ = _ := by simp only at hxy; rw [hxy]
    _ = y := key y

lemma continuous_braidStrand {n : ℕ} (β : GeometricBraid n) (j : Fin n) :
    Continuous (braidStrand β j) := by
  have hs := (β.strand j).continuous
  have hq : Continuous fun x : ℝ => x / (1 + |x|) :=
    continuous_id.div (continuous_const.add continuous_abs) fun x => by positivity
  have h1 : Continuous fun t => (β.strand j t).1 / (1 + |(β.strand j t).1|) :=
    hq.comp (continuous_fst.comp hs)
  have h2 : Continuous fun t => (β.strand j t).2 / (1 + |(β.strand j t).2|) :=
    hq.comp (continuous_snd.comp hs)
  exact (continuous_subtype_val.prodMk ((continuous_const.add h1).div_const 2)).prodMk h2

lemma braidStrand_mem_box {n : ℕ} (β : GeometricBraid n) (j : Fin n) (t : I) :
    braidStrand β j t ∈ box := by
  have h1 := abs_lt.1 (abs_squeeze_lt (β.strand j t).1)
  have h2 := abs_lt.1 (abs_squeeze_lt (β.strand j t).2)
  simp only [braidStrand, box, mem_prod, mem_Icc]
  exact ⟨⟨⟨t.2.1, t.2.2⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

lemma braidTangle_subset_box {n : ℕ} (β : GeometricBraid n) : braidTangle β ⊆ box := by
  rintro _ ⟨⟨j, t⟩, rfl⟩
  exact braidStrand_mem_box β j t

lemma interior_box : interior box = (Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo (-1 : ℝ) 1 := by
  simp only [box, interior_prod_eq, interior_Icc]

lemma braidStrand_mem_interior {n : ℕ} (β : GeometricBraid n) (j : Fin n) (t : I)
    (h0 : t ≠ 0) (h1 : t ≠ 1) : braidStrand β j t ∈ interior box := by
  have a1 := abs_lt.1 (abs_squeeze_lt (β.strand j t).1)
  have a2 := abs_lt.1 (abs_squeeze_lt (β.strand j t).2)
  have t0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
  have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
  rw [interior_box]
  simp only [braidStrand, mem_prod, mem_Ioo]
  exact ⟨⟨⟨t0, t1⟩, by linarith, by linarith⟩, by linarith, by linarith⟩

lemma braidStrand_zero_not_mem_interior {n : ℕ} (β : GeometricBraid n) (j : Fin n) :
    braidStrand β j 0 ∉ interior box := by
  rw [interior_box]
  simp only [braidStrand, Icc.coe_zero, Path.source, mem_prod, mem_Ioo, lt_self_iff_false,
    zero_lt_one, and_true, Nat.ofNat_pos, div_pos_iff_of_pos_right, false_and, not_false_eq_true]

lemma braidStrand_one_not_mem_interior {n : ℕ} (β : GeometricBraid n) (j : Fin n) :
    braidStrand β j 1 ∉ interior box := by
  rw [interior_box]
  simp only [braidStrand, Icc.coe_one, Path.target, mem_prod, mem_Ioo, zero_lt_one,
    lt_self_iff_false, and_false, Nat.ofNat_pos, div_pos_iff_of_pos_right, false_and,
    not_false_eq_true]

lemma braidStrand_injective {n : ℕ} (β : GeometricBraid n) :
    Function.Injective fun q : Fin n × I => braidStrand β q.1 q.2 := by
  rintro ⟨j, t⟩ ⟨k, s⟩ h
  simp only [braidStrand, Prod.mk.injEq] at h
  obtain ⟨⟨ht, hx⟩, hy⟩ := h
  obtain rfl : t = s := Subtype.ext ht
  have hx' : (β.strand j t).1 = (β.strand k t).1 := squeeze_injective (by simp only; linarith)
  have hy' : (β.strand j t).2 = (β.strand k t).2 := squeeze_injective hy
  exact Prod.ext (β.injective t (Prod.ext hx' hy')) rfl

lemma Delta.isReplacement_refl {T T' : Set ((ℝ × ℝ) × ℝ)} (hT : T ⊆ box) (hT' : T' ⊆ box) :
    IsReplacement T T' T T' :=
  ⟨id, Topology.IsOpenEmbedding.id, by simp only [image_id, inter_eq_left.2 hT],
    by simp only [image_id, inter_eq_left.2 hT'],
    by simp only [image_id, sdiff_eq_empty.2 hT, sdiff_eq_empty.2 hT']⟩

/-- Braid height `1/8`. -/
noncomputable def q₀ : I := ⟨1 / 8, by norm_num, by norm_num⟩
/-- Braid height `1/4`: the crossing of the first letter of a braid word. -/
noncomputable def q₁ : I := ⟨1 / 4, by norm_num, by norm_num⟩
/-- Braid height `5/8`: the crossing of the second letter. -/
noncomputable def q₂ : I := ⟨5 / 8, by norm_num, by norm_num⟩
/-- Braid height `13/16`: the crossing of the third letter. -/
noncomputable def q₃ : I := ⟨13 / 16, by norm_num, by norm_num⟩
/-- Braid height `29/32`: the crossing of the fourth letter. -/
noncomputable def q₄ : I := ⟨29 / 32, by norm_num, by norm_num⟩

lemma trans_strand_le {n : ℕ} (β γ : GeometricBraid n) (j : Fin n) (t : I)
    (h : (t : ℝ) ≤ 1 / 2) :
    (β.trans γ).strand j t = β.strand j ⟨2 * t, (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ :=
  (Path.trans_apply (β.strand j) (γ.strand (β.perm j)) t).trans (dif_pos h)

lemma trans_strand_gt {n : ℕ} (β γ : GeometricBraid n) (j : Fin n) (t : I)
    (h : ¬ (t : ℝ) ≤ 1 / 2) :
    (β.trans γ).strand j t =
      γ.strand (β.perm j) ⟨2 * t - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩ :=
  (Path.trans_apply (β.strand j) (γ.strand (β.perm j)) t).trans (dif_neg h)

lemma generator_strand {n : ℕ} (i : Fin (n - 1)) (p : Bool) (j : Fin n) (t : I) :
    (GeometricBraid.generator i p).strand j t = ((j : ℝ) + t * GeometricBraid.generatorShift i j,
      (if p then -1 else 1) * ((t : ℝ) * (1 - t)) * GeometricBraid.generatorShift i j) :=
  rfl

lemma generator_perm {n : ℕ} (i : Fin (n - 1)) (p : Bool) :
    (GeometricBraid.generator i p).perm = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ :=
  rfl

lemma deltaLeft_not_mem_deltaRight (j : Fin 3) :
    braidStrand deltaLeft j q₁ ∉ braidTangle deltaRight := by
  rintro ⟨⟨k, s⟩, h⟩
  obtain rfl : s = q₁ := Subtype.ext (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) h)
  fin_cases j <;> fin_cases k <;>
  · dsimp only [braidStrand, GeometricBraid.ofWord, deltaLeft, deltaRight, q₁] at h
    simp (disch := norm_num) only [trans_strand_le] at h
    norm_num [generator_strand, generator_perm, GeometricBraid.generatorShift,
      Equiv.swap_apply_def, abs_of_nonneg, abs_of_nonpos] at h

/-- The Δ move relates the two model tangles themselves (in the model space). -/
theorem isDeltaMove_deltaLeft_deltaRight :
    IsDeltaMove (braidTangle deltaLeft) (braidTangle deltaRight) :=
  Or.inl (Delta.isReplacement_refl (braidTangle_subset_box _) (braidTangle_subset_box _))

/-- The two sides of the Δ move are different tangles. -/
theorem braidTangle_deltaLeft_ne_deltaRight : braidTangle deltaLeft ≠ braidTangle deltaRight := by
  intro h
  apply deltaLeft_not_mem_deltaRight 0
  rw [← h]
  exact ⟨(0, q₁), rfl⟩

/-- A Δ move always changes the link. -/
theorem not_isDeltaMove_self (L : Set X) : ¬ IsDeltaMove L L := by
  rintro (⟨e, he, h1, h2, -⟩ | ⟨e, he, h1, h2, -⟩)
  · exact braidTangle_deltaLeft_ne_deltaRight (he.injective.image_injective (h1.symm.trans h2))
  · exact braidTangle_deltaLeft_ne_deltaRight
      (he.injective.image_injective (h1.symm.trans h2)).symm

/-- Both sides of the Δ move have the cyclic crossing pattern, strand `0` over `1`, `1` over `2`,
`2` over `0` (Reidemeister III would have a linear one). -/
theorem delta_crossings_cyclic :
    ((braidStrand deltaLeft 0 q₁).1 = (braidStrand deltaLeft 1 q₁).1 ∧
      (braidStrand deltaLeft 0 q₁).2 < (braidStrand deltaLeft 1 q₁).2) ∧
    ((braidStrand deltaLeft 2 q₂).1 = (braidStrand deltaLeft 0 q₂).1 ∧
      (braidStrand deltaLeft 2 q₂).2 < (braidStrand deltaLeft 0 q₂).2) ∧
    ((braidStrand deltaLeft 1 q₃).1 = (braidStrand deltaLeft 2 q₃).1 ∧
      (braidStrand deltaLeft 1 q₃).2 < (braidStrand deltaLeft 2 q₃).2) ∧
    ((braidStrand deltaRight 1 q₁).1 = (braidStrand deltaRight 2 q₁).1 ∧
      (braidStrand deltaRight 1 q₁).2 < (braidStrand deltaRight 2 q₁).2) ∧
    ((braidStrand deltaRight 2 q₂).1 = (braidStrand deltaRight 0 q₂).1 ∧
      (braidStrand deltaRight 2 q₂).2 < (braidStrand deltaRight 0 q₂).2) ∧
    ((braidStrand deltaRight 0 q₃).1 = (braidStrand deltaRight 1 q₃).1 ∧
      (braidStrand deltaRight 0 q₃).2 < (braidStrand deltaRight 1 q₃).2) := by
  dsimp only [braidStrand, GeometricBraid.ofWord, deltaLeft, deltaRight, q₁, q₂, q₃]
  simp (disch := norm_num) only [trans_strand_le, trans_strand_gt]
  norm_num [generator_strand, generator_perm, Equiv.swap_apply_def, Fin.ext_iff,
    GeometricBraid.generatorShift, abs_of_nonneg, abs_of_nonpos]

/-- A self Δ move is a Δ move. -/
theorem IsSelfDeltaMove.isDeltaMove {L L' : Set X} (h : IsSelfDeltaMove L L') :
    IsDeltaMove L L' := by
  obtain ⟨T, T', e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, he, h1, h2, h3, -⟩ := h
  exacts [Or.inl ⟨e, he, h1, h2, h3⟩, Or.inr ⟨e, he, h1, h2, h3⟩]

/-- An open embedding carries self Δ moves to self Δ moves, so they are local: the moves of `ℝ³`
are moves in every 3-manifold containing it, as the 3-sphere. -/
theorem IsSelfDeltaMove.image {Y : Type*} [TopologicalSpace Y] {L L' : Set X}
    (h : IsSelfDeltaMove L L') {f : X → Y} (hf : Topology.IsOpenEmbedding f) :
    IsSelfDeltaMove (f '' L) (f '' L') := by
  obtain ⟨T, T', e, hT, he, h1, h2, h3, x, hx, h5⟩ := h
  refine ⟨T, T', f ∘ e, hT, hf.comp he, ?_, ?_, ?_, f x, mem_image_of_mem f hx, ?_⟩
  · rw [image_comp, ← image_inter hf.injective, h1, image_comp]
  · rw [image_comp, ← image_inter hf.injective, h2, image_comp]
  · rw [image_comp, ← image_sdiff hf.injective, ← image_sdiff hf.injective, h3]
  · rw [image_comp]
    exact (image_mono h5).trans
      (hf.continuous.continuousOn.image_connectedComponentIn_subset hx)

/-- The Δ move between the model tangles is not a self Δ move: their three strands are three
components. -/
theorem not_isSelfDeltaMove_deltaLeft_deltaRight :
    ¬ IsSelfDeltaMove (braidTangle deltaLeft) (braidTangle deltaRight) := by
  rintro ⟨T, T', e, -, -, h1, -, h3, x, -, hC⟩
  have hp : ∀ j, braidStrand deltaLeft j q₁ ∈
      connectedComponentIn (braidTangle deltaLeft) x := by
    intro j
    have hmem : braidStrand deltaLeft j q₁ ∈ braidTangle deltaLeft := ⟨(j, q₁), rfl⟩
    have hbox : braidStrand deltaLeft j q₁ ∈ e '' box := by
      by_contra hn
      have h' : braidStrand deltaLeft j q₁ ∈ braidTangle deltaRight \ e '' box := by
        rw [← h3]; exact ⟨hmem, hn⟩
      exact deltaLeft_not_mem_deltaRight j h'.1
    apply hC
    rw [← h1]
    exact ⟨hmem, hbox⟩
  have hcl : ∀ j, IsClosed (range (braidStrand deltaLeft j)) :=
    fun j => (isCompact_range (continuous_braidStrand _ j)).isClosed
  have hdisj : ∀ j k t s, braidStrand deltaLeft j t = braidStrand deltaLeft k s → j = k :=
    fun j k t s h =>
      congrArg Prod.fst (braidStrand_injective deltaLeft (a₁ := (j, t)) (a₂ := (k, s)) h)
  have hC' := (isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn (x := x) (F := braidTangle deltaLeft)))
    (range (braidStrand deltaLeft 0))
    (range (braidStrand deltaLeft 1) ∪ range (braidStrand deltaLeft 2))
    (hcl 0) ((hcl 1).union (hcl 2)) ?_ ?_
  · rcases hC' with h | h
    · obtain ⟨t, ht⟩ := h (hp 1)
      exact absurd (hdisj _ _ _ _ ht) (by decide)
    · rcases h (hp 0) with ⟨t, ht⟩ | ⟨t, ht⟩ <;> exact absurd (hdisj _ _ _ _ ht) (by decide)
  · intro y hy
    obtain ⟨⟨k, t⟩, rfl⟩ := connectedComponentIn_subset _ _ hy
    fin_cases k
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr (Or.inl ⟨t, rfl⟩)
    · exact Or.inr (Or.inr ⟨t, rfl⟩)
  · ext y
    constructor
    · rintro ⟨-, ⟨t, rfl⟩, ⟨s, hs⟩ | ⟨s, hs⟩⟩ <;> exact absurd (hdisj _ _ _ _ hs) (by decide)
    · intro h
      exact h.elim

lemma IsOrientedReplacement.tangle_eq {k n : ℕ} {β β' : GeometricBraid k}
    {L : ParametrizedLink n} (h : IsOrientedReplacement β β' L L) :
    braidTangle β = braidTangle β' := by
  obtain ⟨e, -, h1, h2, -⟩ := h
  exact e.injective.image_injective (h1.symm.trans h2)

/-- The two sides of the # move are different tangles. -/
theorem braidTangle_sharpLeft_ne_sharpRight : braidTangle sharpLeft ≠ braidTangle sharpRight := by
  intro h
  have hp : braidStrand sharpLeft 1 q₀ ∈ braidTangle sharpRight := by
    rw [← h]; exact ⟨(1, q₀), rfl⟩
  obtain ⟨⟨k, s⟩, hk⟩ := hp
  obtain rfl : s = q₀ := Subtype.ext (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) hk)
  fin_cases k <;>
  · dsimp only [braidStrand, GeometricBraid.ofWord, sharpLeft, sharpRight, q₀] at hk
    simp (disch := norm_num) only [trans_strand_le] at hk
    norm_num [generator_strand, generator_perm, GeometricBraid.generatorShift,
      Equiv.swap_apply_def, abs_of_nonneg, abs_of_nonpos] at hk

/-- A # move always changes the link. -/
theorem _root_.ParametrizedLink.not_isSharpMove_self {n : ℕ} (L : ParametrizedLink n) :
    ¬ L.IsSharpMove L := by
  rintro (h | h)
  · exact braidTangle_sharpLeft_ne_sharpRight h.tangle_eq
  · exact braidTangle_sharpLeft_ne_sharpRight h.tangle_eq.symm

/-- In the # move the pair `0, 1` passes over the pair `2, 3` at all four crossings on the left
side, and under it at all four on the right side. -/
theorem sharp_crossings :
    ((braidStrand sharpLeft 1 q₁).1 = (braidStrand sharpLeft 2 q₁).1 ∧
      (braidStrand sharpLeft 1 q₁).2 < (braidStrand sharpLeft 2 q₁).2) ∧
    ((braidStrand sharpLeft 0 q₂).1 = (braidStrand sharpLeft 2 q₂).1 ∧
      (braidStrand sharpLeft 0 q₂).2 < (braidStrand sharpLeft 2 q₂).2) ∧
    ((braidStrand sharpLeft 1 q₃).1 = (braidStrand sharpLeft 3 q₃).1 ∧
      (braidStrand sharpLeft 1 q₃).2 < (braidStrand sharpLeft 3 q₃).2) ∧
    ((braidStrand sharpLeft 0 q₄).1 = (braidStrand sharpLeft 3 q₄).1 ∧
      (braidStrand sharpLeft 0 q₄).2 < (braidStrand sharpLeft 3 q₄).2) ∧
    ((braidStrand sharpRight 2 q₁).1 = (braidStrand sharpRight 1 q₁).1 ∧
      (braidStrand sharpRight 2 q₁).2 < (braidStrand sharpRight 1 q₁).2) ∧
    ((braidStrand sharpRight 2 q₂).1 = (braidStrand sharpRight 0 q₂).1 ∧
      (braidStrand sharpRight 2 q₂).2 < (braidStrand sharpRight 0 q₂).2) ∧
    ((braidStrand sharpRight 3 q₃).1 = (braidStrand sharpRight 1 q₃).1 ∧
      (braidStrand sharpRight 3 q₃).2 < (braidStrand sharpRight 1 q₃).2) ∧
    ((braidStrand sharpRight 3 q₄).1 = (braidStrand sharpRight 0 q₄).1 ∧
      (braidStrand sharpRight 3 q₄).2 < (braidStrand sharpRight 0 q₄).2) := by
  dsimp only [braidStrand, GeometricBraid.ofWord, sharpLeft, sharpRight, q₁, q₂, q₃, q₄]
  simp (disch := norm_num) only [trans_strand_le, trans_strand_gt]
  norm_num [generator_strand, generator_perm, Equiv.swap_apply_def, Fin.ext_iff,
    GeometricBraid.generatorShift, abs_of_nonneg, abs_of_nonpos]

/-- A # move is witnessed by a chart under which every model strand on the side of `L` is run by
`L` with increasing braid height (both pairs of the `#` parallel). -/
theorem _root_.ParametrizedLink.IsSharpMove.strands_increasing {n : ℕ}
    {L L' : ParametrizedLink n} (h : L.IsSharpMove L') :
    ∃ (β : GeometricBraid 4) (e : ((ℝ × ℝ) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      (β = sharpLeft ∨ β = sharpRight) ∧ ∀ j, ∃ (i : Fin n) (φ : I → ℝ), StrictMono φ ∧
        ∀ t, L.toFun (i, Circle.exp (φ t)) = e (braidStrand β j t) := by
  rcases h with ⟨e, -, -, -, -, -, h5, -⟩ | ⟨e, -, -, -, -, -, h5, -⟩
  exacts [⟨_, e, Or.inl rfl, h5⟩, ⟨_, e, Or.inr rfl, h5⟩]

/-- The two sides of the double crossing change are different tangles. -/
theorem braidTangle_doubleCrossingLeft_ne_right :
    braidTangle doubleCrossingLeft ≠ braidTangle doubleCrossingRight := by
  intro h
  have hp : braidStrand doubleCrossingLeft 0 q₀ ∈ braidTangle doubleCrossingRight := by
    rw [← h]; exact ⟨(0, q₀), rfl⟩
  obtain ⟨⟨k, s⟩, hk⟩ := hp
  obtain rfl : s = q₀ := Subtype.ext (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) hk)
  fin_cases k <;>
  · dsimp only [braidStrand, GeometricBraid.ofWord, doubleCrossingLeft, doubleCrossingRight,
      q₀] at hk
    simp (disch := norm_num) only [trans_strand_le] at hk
    norm_num [generator_strand, generator_perm, GeometricBraid.generatorShift,
      Equiv.swap_apply_def, abs_of_nonneg, abs_of_nonpos] at hk

/-- A double crossing change always changes the knot. -/
theorem _root_.ParametrizedLink.not_isDoubleCrossingChange_self
    (L : ParametrizedLink 1) : ¬ L.IsDoubleCrossingChange L := by
  rintro (h | h)
  · exact braidTangle_doubleCrossingLeft_ne_right h.tangle_eq
  · exact braidTangle_doubleCrossingLeft_ne_right h.tangle_eq.symm

/-- In a double crossing change (of knots) the component condition of Appleboim's linking-matrix
preserving move holds: the components `c j` running the model strands `j` (upwards) satisfy
`{c 0, c 1} = {c 2, c 3}`, on both sides. -/
theorem _root_.ParametrizedLink.IsDoubleCrossingChange.components
    {L L' : ParametrizedLink 1} (h : L.IsDoubleCrossingChange L') :
    ∃ (β β' : GeometricBraid 4) (e : ((ℝ × ℝ) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3))
      (c c' : Fin 4 → Fin 1),
      (β = doubleCrossingLeft ∧ β' = doubleCrossingRight ∨
        β = doubleCrossingRight ∧ β' = doubleCrossingLeft) ∧
      (∀ j, ∃ φ : I → ℝ, StrictMono φ ∧
        ∀ t, L.toFun (c j, Circle.exp (φ t)) = e (braidStrand β j t)) ∧
      (∀ j, ∃ φ : I → ℝ, StrictMono φ ∧
        ∀ t, L'.toFun (c' j, Circle.exp (φ t)) = e (braidStrand β' j t)) ∧
      ({c 0, c 1} : Set (Fin 1)) = {c 2, c 3} ∧ ({c' 0, c' 1} : Set (Fin 1)) = {c' 2, c' 3} := by
  have hc : ∀ c : Fin 4 → Fin 1, ({c 0, c 1} : Set (Fin 1)) = {c 2, c 3} := fun c => by
    rw [Subsingleton.elim (c 1) (c 0), Subsingleton.elim (c 2) (c 0),
      Subsingleton.elim (c 3) (c 0)]
  rcases h with ⟨e, -, -, -, -, -, h5, h6⟩ | ⟨e, -, -, -, -, -, h5, h6⟩
  · choose c φ hφ using h5
    choose c' φ' hφ' using h6
    exact ⟨_, _, e, c, c', Or.inl ⟨rfl, rfl⟩, fun j => ⟨φ j, hφ j⟩, fun j => ⟨φ' j, hφ' j⟩,
      hc c, hc c'⟩
  · choose c φ hφ using h5
    choose c' φ' hφ' using h6
    exact ⟨_, _, e, c, c', Or.inr ⟨rfl, rfl⟩, fun j => ⟨φ j, hφ j⟩, fun j => ⟨φ' j, hφ' j⟩,
      hc c, hc c'⟩

/-- The two crossings of the double crossing change have opposite signs (strands running up:
strand `0` over `1` is positive, strand `3` over `2` negative), and both are changed. -/
theorem doubleCrossing_crossings :
    ((braidStrand doubleCrossingLeft 0 q₁).1 = (braidStrand doubleCrossingLeft 1 q₁).1 ∧
      (braidStrand doubleCrossingLeft 0 q₁).2 < (braidStrand doubleCrossingLeft 1 q₁).2) ∧
    ((braidStrand doubleCrossingLeft 3 q₂).1 = (braidStrand doubleCrossingLeft 2 q₂).1 ∧
      (braidStrand doubleCrossingLeft 3 q₂).2 < (braidStrand doubleCrossingLeft 2 q₂).2) ∧
    ((braidStrand doubleCrossingRight 1 q₁).1 = (braidStrand doubleCrossingRight 0 q₁).1 ∧
      (braidStrand doubleCrossingRight 1 q₁).2 < (braidStrand doubleCrossingRight 0 q₁).2) ∧
    ((braidStrand doubleCrossingRight 2 q₂).1 = (braidStrand doubleCrossingRight 3 q₂).1 ∧
      (braidStrand doubleCrossingRight 2 q₂).2 < (braidStrand doubleCrossingRight 3 q₂).2) := by
  dsimp only [braidStrand, GeometricBraid.ofWord, doubleCrossingLeft, doubleCrossingRight, q₁,
    q₂]
  simp (disch := norm_num) only [trans_strand_le, trans_strand_gt]
  norm_num [generator_strand, generator_perm, Equiv.swap_apply_def, Fin.ext_iff,
    GeometricBraid.generatorShift, abs_of_nonneg, abs_of_nonpos]

end LocalMove

namespace ParametrizedLink

/-- Isotopic links are Δ link homotopic. -/
theorem Isotopic.deltaLinkHomotopic {n : ℕ} {L L' : ParametrizedLink n}
    (h : L.Isotopic L') : L.DeltaLinkHomotopic L' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- One self Δ step is a Δ link homotopy: a chart `e` carrying the Δ tangles (either way round)
onto the parts of `K` and `K'` in `e(box)`, `K` and `K'` agreeing at every parameter sent outside
`e(box)`, and the three arcs on the `K` side in one component of `K`. -/
theorem deltaLinkHomotopic_of_selfDelta {n : ℕ} {K K' : ParametrizedLink n}
    (T T' : Set ((ℝ × ℝ) × ℝ)) (e : ((ℝ × ℝ) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hT : T = LocalMove.braidTangle LocalMove.deltaLeft ∧
        T' = LocalMove.braidTangle LocalMove.deltaRight ∨
      T = LocalMove.braidTangle LocalMove.deltaRight ∧
        T' = LocalMove.braidTangle LocalMove.deltaLeft)
    (h1 : range K.toFun ∩ e '' LocalMove.box = e '' T)
    (h2 : range K'.toFun ∩ e '' LocalMove.box = e '' T')
    (h3 : ∀ p, K.toFun p ∉ e '' LocalMove.box → K'.toFun p = K.toFun p)
    (h4 : ∀ p, K'.toFun p ∉ e '' LocalMove.box → K.toFun p = K'.toFun p)
    (h5 : ∃ x ∈ range K.toFun, e '' T ⊆ connectedComponentIn (range K.toFun) x) :
    K.DeltaLinkHomotopic K' :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨T, T', e, hT, h1, h2, h3, h4, h5⟩)

/-- Δ link homotopy relates the images of the links by isotopies and the set-level self Δ moves
`LocalMove.IsSelfDeltaMove`: every link-level self Δ step is a self Δ move of the images. -/
theorem DeltaLinkHomotopic.eqvGen_isSelfDeltaMove {n : ℕ}
    {L L' : ParametrizedLink n} (h : L.DeltaLinkHomotopic L') :
    Relation.EqvGen (fun K K' : ParametrizedLink n =>
      K.Isotopic K' ∨ LocalMove.IsSelfDeltaMove (range K.toFun) (range K'.toFun)) L L' := by
  unfold ParametrizedLink.DeltaLinkHomotopic at h
  refine Relation.EqvGen.mono (fun K K' hK => ?_) _ _ h
  rcases hK with hK | ⟨T, T', e, hT, h1, h2, h3, h4, h5⟩
  · exact Or.inl hK
  refine Or.inr ⟨T, T', e, hT, e.isOpenEmbedding, h1, h2, ?_, h5⟩
  ext y
  constructor
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨⟨p, h3 p hp⟩, (h3 p hp).symm ▸ hp⟩
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨⟨p, h4 p hp⟩, (h4 p hp).symm ▸ hp⟩

end ParametrizedLink

/-! ### Charts that preserve the orientation of space -/

namespace ComplementaryLemmas.LocalMove

/-- The coordinates `((t, x), y)` of the model picture, as coordinates of `ℝ³`. -/
def coordinates : EuclideanSpace ℝ (Fin 3) ≃ₜ (ℝ × ℝ) × ℝ where
  toFun q := ((q 0, q 1), q 2)
  invFun p := !₂[p.1.1, p.1.2, p.2]
  left_inv q := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A linear map of `ℝ³` with the matrix `A` preserves orientation exactly when `A` has positive
determinant. -/
theorem isOrientationPreservingAt_mulVec_iff (A : Matrix (Fin 3) (Fin 3) ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreservingAt
      (fun q : EuclideanSpace ℝ (Fin 3) => WithLp.toLp 2 (A.mulVec q.ofLp)) q ↔ 0 < A.det := by
  rw [← Matrix.det_toEuclideanCLM]
  exact ContinuousLinearMap.isOrientationPreservingAt_iff_det_pos
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A) q

/-- The identification of the model picture with space in which a braid runs along the third axis,
with its strands side by side along the first axis. -/
def standardChart : ((ℝ × ℝ) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.2, p.2, p.1.1]
  invFun q := ((q 2, q 0), q 1)
  left_inv _ := rfl
  right_inv q := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Example. The identification `((t, x), y) ↦ (x, y, t)` of the model picture with space preserves
orientation. -/
theorem isPositiveChart_standardChart : IsPositiveChart standardChart := by
  intro q
  have h := (isOrientationPreservingAt_mulVec_iff !![0, 1, 0; 0, 0, 1; 1, 0, 0] q).2
    (by simp [Matrix.det_fin_three])
  convert h using 2 with v
  show (!₂[v 1, v 2, v 0] : EuclideanSpace ℝ (Fin 3)) = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The reflection of the model picture in the plane of the picture, which turns the over strand of
a crossing into the under strand. -/
def mirror : ((ℝ × ℝ) × ℝ) ≃ₜ (ℝ × ℝ) × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)

/-- A chart and its composite with the reflection in the plane of the picture never both preserve
orientation.  So a positive crossing of the model, read in a chart that is allowed, is not at the
same time a negative crossing read in the reflected chart. -/
theorem IsPositiveChart.not_mirror {e : ((ℝ × ℝ) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (he : IsPositiveChart e) : ¬ IsPositiveChart (mirror.trans e) := by
  intro hm
  let g := coordinates.trans e
  have h1 : IsOrientationPreservingAt g.symm (g (coordinates.symm (mirror (coordinates 0)))) :=
    (he (coordinates.symm (mirror (coordinates 0)))).of_leftInverse (g.symm_apply_apply _)
      (Filter.Eventually.of_forall fun _ => g.symm.continuous.continuousAt)
      (Filter.Eventually.of_forall g.apply_symm_apply)
  have h2 := h1.comp (x := 0) (g := fun q => mirror.trans e ((q 0, q 1), q 2)) (hm 0)
  have h3 := (isOrientationPreservingAt_mulVec_iff !![1, 0, 0; 0, 1, 0; 0, 0, -1] 0).1 (by
    convert h2 using 2 with v
    refine Eq.trans ?_ (g.symm_apply_apply (coordinates.symm (mirror (coordinates v)))).symm
    show _ = (!₂[v 0, v 1, -v 2] : EuclideanSpace ℝ (Fin 3))
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  simp [Matrix.det_fin_three] at h3
  linarith

end ComplementaryLemmas.LocalMove

namespace ComplementaryLemmas.LocalMove

/-! ### A crossing change -/

open _root_.LocalMove Real Filter Topology
open scoped ContDiff

/-- A strictly increasing function on an interval is a part of an increasing homeomorphism of the
line, which has slope `1` outside the interval. -/
theorem exists_homeomorph_eqOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : StrictMonoOn f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) :
    ∃ F : ℝ ≃ₜ ℝ, StrictMono F ∧ EqOn F f (Icc a b) ∧ (∀ x ≤ a, F x = f a + (x - a)) ∧
      ∀ x, b ≤ x → F x = f b + (x - b) := by
  let p : ℝ → ℝ := fun x => max a (min b x)
  have hp : ∀ x, p x ∈ Icc a b := fun x => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hpc : Continuous p := by fun_prop
  let g : ℝ → ℝ := fun x => f (p x) + (x - p x)
  have hg : StrictMono g := by
    intro x y hxy
    have h1 : p x ≤ p y := max_le_max le_rfl (min_le_min le_rfl hxy.le)
    have h2 : x - p x ≤ y - p y := by
      simp only [p]
      rcases le_total b x with h | h <;> rcases le_total b y with h' | h' <;>
        rcases le_total a x with k | k <;> rcases le_total a y with k' | k' <;>
        simp [h, h', k, k', hab] <;> linarith
    rcases h1.eq_or_lt with h | h
    · simp only [g, h]; linarith
    · have := hf (hp x) (hp y) h
      simp only [g]; linarith
  have hgc : Continuous g :=
    (hc.comp_continuous hpc hp).add (continuous_id.sub hpc)
  have hlow : ∀ x ≤ a, g x = f a + (x - a) := fun x hx => by
    have : p x = a := by simp [p, hx.trans hab, hx]
    simp only [g, this]
  have hhigh : ∀ x, b ≤ x → g x = f b + (x - b) := fun x hx => by
    have : p x = b := by simp [p, hx, hab]
    simp only [g, this]
  have hs : Function.Surjective g := by
    refine hgc.surjective ?_ ?_
    · refine (tendsto_congr' ?_).2 (tendsto_atTop_add_const_left _ (f b)
        (tendsto_atTop_add_const_right _ (-b) tendsto_id))
      filter_upwards [eventually_ge_atTop b] with x hx
      exact hhigh x hx
    · refine (tendsto_congr' ?_).2 (tendsto_atBot_add_const_left _ (f a)
        (tendsto_atBot_add_const_right _ (-a) tendsto_id))
      filter_upwards [eventually_le_atBot a] with x hx
      exact hlow x hx
  refine ⟨(hg.orderIsoOfSurjective g hs).toHomeomorph, hg, fun x hx => ?_, hlow, hhigh⟩
  have : p x = x := by simp [p, hx.1, hx.2]
  show g x = f x
  simp only [g, this, sub_self, add_zero]

/-- A chart that moves every coordinate by an increasing homeomorphism preserves orientation. -/
theorem isPositiveChart_of_strictMono {τ ξ ζ : ℝ ≃ₜ ℝ} (hτ : StrictMono τ) (hξ : StrictMono ξ)
    (hζ : StrictMono ζ) :
    IsPositiveChart (((τ.prodCongr ξ).prodCongr ζ).trans coordinates.symm) := by
  intro q
  refine isOrientationPreservingAt_of_segment one_pos ?_ ?_
  · exact ((((τ.prodCongr ξ).prodCongr ζ).trans coordinates.symm).continuous.comp
      coordinates.continuous).continuousOn
  · rintro t ⟨h0, h1⟩ y ⟨-, hy⟩ h
    refine hy (Set.mem_singleton_iff.2 ?_)
    have key : ∀ {f : ℝ ≃ₜ ℝ}, StrictMono f → ∀ a b : ℝ,
        (1 - t) * (f a - f b) + t * (a - b) = 0 → a = b := by
      intro f hf a b hab
      rcases lt_trichotomy a b with hlt | rfl | hlt
      · have := hf hlt
        rcases h0.eq_or_lt with rfl | ht
        · linarith
        · nlinarith
      · rfl
      · have := hf hlt
        rcases h0.eq_or_lt with rfl | ht
        · linarith
        · nlinarith
    ext i
    fin_cases i
    · exact key hτ _ _ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h)
    · exact key hξ _ _ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h)
    · exact key hζ _ _ (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h)

/-- The figure eight in the plane, run through with the angle `t`, and a height over the plane that
vanishes away from the crossing. -/
noncomputable def eightCurve (positive : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * cos t * sin t, sin t,
    (if positive then -1 else 1) * cos t * expNegInvGlue (1 / 4 - 16 * sin t ^ 2)]

theorem contDiff_eightCurve (positive : Bool) : ContDiff ℝ ∞ (eightCurve positive) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ _ fun t => 2 * cos t * sin t
    fun_prop
  · exact contDiff_sin
  · exact (contDiff_const.mul contDiff_cos).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_sin.pow 2))))

/-- An unknot with one crossing: the figure eight in the plane of the first two coordinates, lifted
near its crossing.  There both strands run in the direction of the first axis, and the strand that
runs from left to right lies in front of the other one where `positive` is true, and behind it
otherwise. -/
noncomputable def figureEight (positive : Bool) : ParametrizedLink 1 where
  toFun q := !₂[2 * (q.2 : ℂ).re * (q.2 : ℂ).im, (q.2 : ℂ).im,
    (if positive then -1 else 1) * (q.2 : ℂ).re * expNegInvGlue (1 / 4 - 16 * (q.2 : ℂ).im ^ 2)]
  injective' := by
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    have h0 : 2 * (z : ℂ).re * (z : ℂ).im = 2 * (w : ℂ).re * (w : ℂ).im := congrArg (· 0) h
    have h1 : (z : ℂ).im = (w : ℂ).im := congrArg (· 1) h
    have h2 : (if positive then -1 else 1) * (z : ℂ).re *
        expNegInvGlue (1 / 4 - 16 * (z : ℂ).im ^ 2) = (if positive then -1 else 1) * (w : ℂ).re *
        expNegInvGlue (1 / 4 - 16 * (w : ℂ).im ^ 2) := congrArg (· 2) h
    refine Prod.ext (Subsingleton.elim _ _) (Circle.ext (Complex.ext ?_ h1))
    by_cases hz : (w : ℂ).im = 0
    · rw [h1, hz] at h2
      have := (expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 4 - 16 * 0 ^ 2 by norm_num)).ne'
      have h3 := mul_right_cancel₀ this h2
      cases positive <;> simpa using h3
    · rw [h1] at h0
      have := mul_right_cancel₀ hz h0
      linarith
  contDiff' i := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_eightCurve positive
  deriv_ne_zero' i t h := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have hd := ((contDiff_eightCurve positive).differentiable (by simp) t).hasDerivAt
    rw [show deriv (eightCurve positive) t = 0 from h] at hd
    have hp (i : Fin 3) : HasDerivAt (fun s => eightCurve positive s i) 0 t :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
    have h0 := (hp 0).unique (((hasDerivAt_cos t).const_mul 2).mul (hasDerivAt_sin t))
    have h1 := (hp 1).unique (hasDerivAt_sin t)
    have h1' : cos t = 0 := h1.symm
    have h2 : sin t ^ 2 = 1 := by rw [← sin_sq_add_cos_sq t, h1']; ring
    have h0' : 0 = 2 * -sin t * sin t + 2 * cos t * cos t := h0
    rw [h1'] at h0'
    nlinarith

theorem figureEight_exp (positive : Bool) (i : Fin 1) (t : ℝ) :
    (figureEight positive).toFun (i, Circle.exp t) = eightCurve positive t := by
  simp only [figureEight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    eightCurve]

/-- The increasing function that gives the height of a strand of `figureEight` from the height of
the strand of the model picture. -/
noncomputable def eightHeight (w : ℝ) : ℝ :=
  √(63 / 64 + |w| / 16) * (expNegInvGlue w - expNegInvGlue (-w))

theorem strictMono_eightHeight : StrictMono eightHeight := by
  refine strictMono_of_odd_strictMonoOn_nonneg (fun w => ?_) fun v hv w hw hvw => ?_
  · simp only [eightHeight, abs_neg, neg_neg]; ring
  · have h : ∀ u : ℝ, 0 ≤ u → eightHeight u = √(63 / 64 + u / 16) * expNegInvGlue u :=
        fun u hu => by
      rw [eightHeight, abs_of_nonneg hu, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hu), sub_zero]
    rw [h v hv, h w hw]
    have h1 : √(63 / 64 + v / 16) < √(63 / 64 + w / 16) :=
      sqrt_lt_sqrt (by have : (0 : ℝ) ≤ v := hv; positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left (expNegInvGlue.monotone hvw.le) (sqrt_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right h1 (expNegInvGlue.pos_of_pos (lt_of_le_of_lt hv hvw)))

theorem continuous_eightHeight : Continuous eightHeight := by
  have h : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
  unfold eightHeight
  fun_prop

/-- The angle at which the strand `j` of the crossing of the figure eight reaches the height `t` of
the model picture. -/
noncomputable def eightAngle (j : Fin 2) (t : ℝ) : ℝ := j * π + arcsin ((2 * t - 1) / 8)

theorem strictMonoOn_eightAngle (j : Fin 2) : StrictMonoOn (eightAngle j) (Icc 0 1) := by
  intro s hs t ht hst
  refine add_lt_add_right (strictMonoOn_arcsin ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_) _ <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

theorem eightHeight_mul {ε v : ℝ} (hε : ε = 1 ∨ ε = -1) (hv : 0 ≤ v) :
    eightHeight (ε * v) = ε * √(63 / 64 + v / 16) * expNegInvGlue v := by
  have h := expNegInvGlue.zero_of_nonpos (neg_nonpos.2 hv)
  rcases hε with rfl | rfl <;> simp [eightHeight, abs_of_nonneg hv, h]

theorem eightCurve_eightAngle (positive : Bool) (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    eightCurve positive (eightAngle j t) =
      !₂[2 * ((2 * t - 1) / 8) * √(1 - ((2 * t - 1) / 8) ^ 2),
        (j + t * GeometricBraid.generatorShift 0 j - 1 / 2) / 4,
        eightHeight ((if positive then -1 else 1) * (t * (1 - t)) *
          GeometricBraid.generatorShift 0 j)] := by
  have h1 : -1 ≤ (2 * t - 1) / 8 := by linarith [ht.1]
  have h2 : (2 * t - 1) / 8 ≤ 1 := by linarith [ht.2]
  have hv : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  obtain ⟨δ, hδ, hj, hs, hc, hx⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      GeometricBraid.generatorShift 0 j = δ ∧ sin (eightAngle j t) = δ * ((2 * t - 1) / 8) ∧
      cos (eightAngle j t) = δ * √(1 - ((2 * t - 1) / 8) ^ 2) ∧
      (j : ℝ) + t * δ - 1 / 2 = 4 * (δ * ((2 * t - 1) / 8)) := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp [GeometricBraid.generatorShift],
        by simp [eightAngle, sin_arcsin h1 h2], by simp [eightAngle, cos_arcsin], by simp; ring⟩
    · have e : eightAngle 1 t = arcsin ((2 * t - 1) / 8) + π := by simp [eightAngle, add_comm]
      exact ⟨-1, Or.inr rfl, by simp [GeometricBraid.generatorShift],
        by rw [e, sin_add_pi, sin_arcsin h1 h2]; ring, by rw [e, cos_add_pi, cos_arcsin]; ring,
        by simp; ring⟩
  have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  rw [hj, hx, eightCurve, hs, hc]
  ext i
  fin_cases i
  · show 2 * (δ * √(1 - ((2 * t - 1) / 8) ^ 2)) * (δ * ((2 * t - 1) / 8)) =
      2 * ((2 * t - 1) / 8) * √(1 - ((2 * t - 1) / 8) ^ 2)
    linear_combination (2 * ((2 * t - 1) / 8) * √(1 - ((2 * t - 1) / 8) ^ 2)) * hδ2
  · show δ * ((2 * t - 1) / 8) = 4 * (δ * ((2 * t - 1) / 8)) / 4
    ring
  · show (if positive then -1 else 1) * (δ * √(1 - ((2 * t - 1) / 8) ^ 2)) *
        expNegInvGlue (1 / 4 - 16 * (δ * ((2 * t - 1) / 8)) ^ 2) =
      eightHeight ((if positive then -1 else 1) * (t * (1 - t)) * δ)
    rw [show (if positive then -1 else 1) * (t * (1 - t)) * δ =
      ((if positive then -1 else 1) * δ) * (t * (1 - t)) by ring, eightHeight_mul ?_ hv,
      show 1 / 4 - 16 * (δ * ((2 * t - 1) / 8)) ^ 2 = t * (1 - t) by
        linear_combination (-((2 * t - 1) ^ 2 / 4)) * hδ2,
      show 1 - ((2 * t - 1) / 8) ^ 2 = 63 / 64 + t * (1 - t) / 16 by ring]
    · ring
    · rcases hδ with rfl | rfl <;> cases positive <;> norm_num

/-- The first coordinate of the chart: the place on the first axis that belongs to the height `t` of
the model picture. -/
theorem exists_eightTime : ∃ τ : ℝ ≃ₜ ℝ, StrictMono τ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, τ t = 2 * ((2 * t - 1) / 8) * √(1 - ((2 * t - 1) / 8) ^ 2) := by
  obtain ⟨τ, hτ, h, -⟩ := exists_homeomorph_eqOn
    (f := fun t => 2 * ((2 * t - 1) / 8) * √(1 - ((2 * t - 1) / 8) ^ 2)) zero_le_one
    (fun s hs t ht hst => by
      have e : ∀ u ∈ Icc (0 : ℝ) 1, 2 * ((2 * u - 1) / 8) * √(1 - ((2 * u - 1) / 8) ^ 2) =
          sin (2 * arcsin ((2 * u - 1) / 8)) := fun u hu => by
        rw [sin_two_mul, cos_arcsin, sin_arcsin] <;> linarith [hu.1, hu.2]
      have hm : ∀ u ∈ Icc (0 : ℝ) 1, 2 * arcsin ((2 * u - 1) / 8) ∈ Icc (-(π / 2)) (π / 2) := by
        intro u hu
        have h2 : (1 : ℝ) / 8 ≤ √2 / 2 := by
          have : (1 : ℝ) ≤ √2 := one_le_sqrt.2 one_le_two
          linarith
        have h4 : arcsin (√2 / 2) = π / 4 := by
          rw [← sin_pi_div_four, arcsin_sin] <;> linarith [pi_pos]
        have h5 : arcsin ((2 * u - 1) / 8) ≤ π / 4 :=
          h4 ▸ monotone_arcsin (by linarith [hu.2])
        have h6 : -(π / 4) ≤ arcsin ((2 * u - 1) / 8) := by
          rw [← h4, ← arcsin_neg]
          exact monotone_arcsin (by linarith [hu.1])
        constructor <;> linarith
      simp only [e s hs, e t ht]
      refine strictMonoOn_sin (hm s hs) (hm t ht) ?_
      have := strictMonoOn_arcsin (a := (2 * s - 1) / 8) (b := (2 * t - 1) / 8)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (by linarith)
      linarith)
    (by fun_prop)
  exact ⟨τ, hτ, h⟩

/-- The second coordinate of the chart. -/
theorem exists_eightPlace : ∃ ξ : ℝ ≃ₜ ℝ, StrictMono ξ ∧ ξ 0 = -5 / 8 ∧ ξ 1 = 3 / 8 ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ξ ((1 + u / (1 + |u|)) / 2) = (u - 1 / 2) / 4 := by
  obtain ⟨ξ, hξ, h, h0, h1⟩ := exists_homeomorph_eqOn
    (f := fun x => ((2 * x - 1) / (2 - 2 * x) - 1 / 2) / 4) (a := 1 / 2) (b := 3 / 4)
    (by norm_num)
    (fun x hx y hy hxy => by
      have : (2 * x - 1) / (2 - 2 * x) < (2 * y - 1) / (2 - 2 * y) := by
        rw [div_lt_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])]
        nlinarith
      simp only
      linarith)
    (by
      refine ((ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_).sub
        continuousOn_const).div_const _
      linarith [hx.2])
  refine ⟨ξ, hξ, ?_, ?_, fun u hu => ?_⟩
  · rw [h0 0 (by norm_num)]; norm_num
  · rw [h1 1 (by norm_num)]; norm_num
  · have hu1 : 0 < 1 + u := by linarith [hu.1]
    rw [abs_of_nonneg hu.1, h ⟨?_, ?_⟩]
    · have : 2 - 2 * ((1 + u / (1 + u)) / 2) = 1 / (1 + u) := by field_simp; ring
      simp only [this]
      field_simp
      ring
    · have : 0 ≤ u / (1 + u) := div_nonneg hu.1 hu1.le
      linarith
    · have : u / (1 + u) ≤ 1 / 2 := by rw [div_le_div_iff₀ hu1 two_pos]; linarith [hu.2]
      linarith

/-- The third coordinate of the chart. -/
theorem exists_eightHeight : ∃ ζ : ℝ ≃ₜ ℝ, StrictMono ζ ∧
    ∀ w ∈ Icc (-1 : ℝ) 1, ζ (w / (1 + |w|)) = eightHeight w := by
  obtain ⟨ζ, hζ, h, -⟩ := exists_homeomorph_eqOn
    (f := fun y => eightHeight (y / (1 - |y|))) (a := -(1 / 2)) (b := 1 / 2) (by norm_num)
    (fun x hx y hy hxy => strictMono_eightHeight (by
      have hx' := abs_le.2 hx
      have hy' := abs_le.2 hy
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases abs_cases y with ⟨k, k'⟩ | ⟨k, k'⟩ <;>
        rw [h, k] at * <;> nlinarith [hx.1, hy.2]))
    (continuous_eightHeight.comp_continuousOn
      (continuousOn_id.div (by fun_prop) fun y hy => by linarith [abs_le.2 hy]))
  refine ⟨ζ, hζ, fun w hw => ?_⟩
  have hw' := abs_le.2 hw
  have h0 := abs_nonneg w
  have h1 : |w / (1 + |w|)| = |w| / (1 + |w|) := by
    rw [abs_div, abs_of_pos (show 0 < 1 + |w| by positivity)]
  rw [h (abs_le.1 (by rw [h1, div_le_div_iff₀ (by positivity) two_pos]; linarith))]
  simp only [h1]
  congr 1
  have : (1 : ℝ) + |w| ≠ 0 := by positivity
  field_simp
  ring

/-- A point of the figure eight with small second coordinate lies on one of the two strands of the
crossing. -/
theorem exists_eightAngle {z : Circle} {r : ℝ} (hr : r ^ 2 < 1) (h1 : (z : ℂ).im ^ 2 = r ^ 2)
    (h2 : (z : ℂ).re * (z : ℂ).im = r * √(1 - r ^ 2)) :
    ∃ j, z = Circle.exp (eightAngle j ((8 * r + 1) / 2)) := by
  have hs := abs_lt.1 ((sq_lt_one_iff_abs_lt_one r).1 hr)
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  have hc : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by linarith)
  have hc2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt (by linarith)
  have e : (2 * ((8 * r + 1) / 2) - 1) / 8 = r := by ring
  have key : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ (z : ℂ).re = δ * √(1 - r ^ 2) ∧ (z : ℂ).im = δ * r := by
    have h3 : (z : ℂ).re ^ 2 = √(1 - r ^ 2) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · refine ⟨1, Or.inl rfl, by linarith, ?_⟩
      rw [h] at h2
      have := mul_left_cancel₀ hc.ne' (h2.trans (mul_comm _ _))
      linarith
    · refine ⟨-1, Or.inr rfl, by linarith, ?_⟩
      rw [h] at h2
      have := mul_left_cancel₀ hc.ne'
        (show √(1 - r ^ 2) * (z : ℂ).im = √(1 - r ^ 2) * -r by linarith)
      linarith
  obtain ⟨δ, hδ | hδ, hre, him⟩ := key <;> subst hδ
  · refine ⟨0, Circle.ext (Complex.ext ?_ ?_)⟩ <;>
      simp only [eightAngle, e, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hre, him, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add,
        cos_arcsin, sin_arcsin hs.1.le hs.2.le, one_mul]
  · refine ⟨1, Circle.ext (Complex.ext ?_ ?_)⟩ <;>
      simp only [eightAngle, e, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hre, him, Fin.val_one, Nat.cast_one, one_mul, add_comm π,
        cos_add_pi, sin_add_pi, cos_arcsin, sin_arcsin hs.1.le hs.2.le, neg_mul]

/-- Example. The unknot `figureEight true` with one positive crossing and the unknot
`figureEight false` with one negative crossing differ by a crossing change. -/
theorem isOrientedReplacement_figureEight :
    IsOrientedReplacement (GeometricBraid.generator (n := 2) 0 true)
      (GeometricBraid.generator (n := 2) 0 false) (figureEight true) (figureEight false) := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_eightTime
  obtain ⟨ξ, hξ, hξ0, hξ1, hξ'⟩ := exists_eightPlace
  obtain ⟨ζ, hζ, hζ'⟩ := exists_eightHeight
  let e := ((τ.prodCongr ξ).prodCongr ζ).trans coordinates.symm
  have strand (p : Bool) (j : Fin 2) (t : I) (i : Fin 1) :
      (figureEight p).toFun (i, Circle.exp (eightAngle j t)) =
        e (braidStrand (GeometricBraid.generator (n := 2) 0 p) j t) := by
    rw [figureEight_exp, eightCurve_eightAngle p j t.2]
    have hu : (j : ℝ) + t * GeometricBraid.generatorShift 0 j ∈ Icc (0 : ℝ) 1 := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        simp [GeometricBraid.generatorShift, t.2.1, t.2.2]
    have hw : (if p then -1 else 1) * ((t : ℝ) * (1 - t)) * GeometricBraid.generatorShift 0 j ∈
        Icc (-1 : ℝ) 1 := by
      have h1 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg t.2.1 (by linarith [t.2.2])
      have h2 : (t : ℝ) * (1 - t) ≤ 1 := by nlinarith [t.2.1, t.2.2]
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> cases p <;>
        simp [GeometricBraid.generatorShift] <;> constructor <;> linarith
    ext i
    fin_cases i
    · exact (hτ' t t.2).symm
    · exact (hξ' _ hu).symm
    · exact (hζ' _ hw).symm
  have inbox (p : Bool) (z : Circle) (i : Fin 1) (h : (figureEight p).toFun (i, z) ∈ e '' box) :
      ∃ (j : Fin 2) (t : I), z = Circle.exp (eightAngle j t) := by
    obtain ⟨⟨⟨t, x⟩, y⟩, ⟨⟨ht, hx⟩, -⟩, h⟩ := h
    have h1 : τ t = 2 * (z : ℂ).re * (z : ℂ).im :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h2 : ξ x = (z : ℂ).im := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have hl : -5 / 8 ≤ (z : ℂ).im := by rw [← h2, ← hξ0]; exact hξ.monotone hx.1
    have hr : (z : ℂ).im ≤ 3 / 8 := by rw [← h2, ← hξ1]; exact hξ.monotone hx.2
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      linarith
    rw [hτ' t ht] at h1
    set r := (2 * t - 1) / 8 with hr0
    have hr2 : r ^ 2 ≤ 1 / 64 := by
      have : |r| ≤ 1 / 8 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [← sq_abs]; nlinarith [abs_nonneg r]
    have hc2 : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt (by linarith)
    have him : (z : ℂ).im ^ 2 ≤ 25 / 64 := by nlinarith
    have key : ((z : ℂ).im ^ 2 - r ^ 2) * (1 - (z : ℂ).im ^ 2 - r ^ 2) = 0 := by
      have h3 : (r * √(1 - r ^ 2)) ^ 2 = ((z : ℂ).re * (z : ℂ).im) ^ 2 := by
        congr 1; linarith
      have h4 : (z : ℂ).re ^ 2 = 1 - (z : ℂ).im ^ 2 := by linarith
      rw [mul_pow, mul_pow, hc2, h4] at h3
      linarith
    have h5 : (z : ℂ).im ^ 2 = r ^ 2 := by
      rcases mul_eq_zero.1 key with h | h <;> linarith
    obtain ⟨j, hj⟩ := exists_eightAngle (by linarith) h5 (by linarith)
    refine ⟨j, ⟨t, ht⟩, hj.trans ?_⟩
    rw [show (8 * r + 1) / 2 = t by rw [hr0]; ring]
  have range_inter (p : Bool) : range (figureEight p).toFun ∩ e '' box =
      e '' braidTangle (GeometricBraid.generator (n := 2) 0 p) := by
    ext v
    constructor
    · rintro ⟨⟨⟨i, z⟩, rfl⟩, h⟩
      obtain ⟨j, t, rfl⟩ := inbox p z i h
      exact ⟨_, ⟨(j, t), rfl⟩, (strand p j t i).symm⟩
    · rintro ⟨_, ⟨⟨j, t⟩, rfl⟩, rfl⟩
      exact ⟨⟨(0, Circle.exp (eightAngle j t)), strand p j t 0⟩, mem_image_of_mem e
        (braidStrand_mem_box _ j t)⟩
  have outside (p p' : Bool) (q : Fin 1 × Circle) (h : (figureEight p).toFun q ∉ e '' box) :
      (figureEight p').toFun q = (figureEight p).toFun q := by
    have hz : (q.2 : ℂ).re ^ 2 + (q.2 : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe q.2
      rw [Complex.normSq_apply] at this
      linarith
    by_cases hq : 1 / 64 ≤ (q.2 : ℂ).im ^ 2
    · have : expNegInvGlue (1 / 4 - 16 * (q.2 : ℂ).im ^ 2) = 0 :=
        expNegInvGlue.zero_of_nonpos (by linarith)
      simp only [figureEight, this, mul_zero]
    · obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, (q.2 : ℂ).im ^ 2 = r ^ 2 ∧
          (q.2 : ℂ).re * (q.2 : ℂ).im = r * √(1 - r ^ 2) := by
        rcases le_total 0 (q.2 : ℂ).re with h0 | h0
        · exact ⟨(q.2 : ℂ).im, rfl, by
            rw [show 1 - (q.2 : ℂ).im ^ 2 = (q.2 : ℂ).re ^ 2 by linarith, sqrt_sq h0, mul_comm]⟩
        · exact ⟨-(q.2 : ℂ).im, (neg_sq _).symm, by
            rw [neg_sq, show 1 - (q.2 : ℂ).im ^ 2 = (-(q.2 : ℂ).re) ^ 2 by linarith,
              sqrt_sq (by linarith)]
            ring⟩
      have hr1 : |r| < 1 / 8 := abs_lt_of_sq_lt_sq (by linarith) (by norm_num)
      have hr2 := abs_lt.1 hr1
      obtain ⟨j, hj⟩ := exists_eightAngle (by linarith) hr hr'
      refine absurd ?_ h
      rw [show q = (q.1, Circle.exp (eightAngle j ((8 * r + 1) / 2))) from Prod.ext rfl hj]
      exact ⟨_, braidStrand_mem_box _ j ⟨(8 * r + 1) / 2, by linarith, by linarith⟩,
        (strand p j ⟨_, _⟩ q.1).symm⟩
  refine ⟨e, isPositiveChart_of_strictMono hτ hξ hζ, range_inter _, range_inter _, outside _ _,
    outside _ _, fun j => ⟨0, fun t => eightAngle j t, fun s t hst => ?_, fun t => strand _ j t 0⟩,
    fun j => ⟨0, fun t => eightAngle j t, fun s t hst => ?_, fun t => strand _ j t 0⟩⟩ <;>
  exact strictMonoOn_eightAngle j s.2 t.2 hst

end ComplementaryLemmas.LocalMove
