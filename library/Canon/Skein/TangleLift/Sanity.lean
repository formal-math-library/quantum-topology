/-
Tests for lifts of stated tangles to the pieces of a cut surface.
-/
import Canon.Skein.TangleLift
import Canon.Skein.TangleGluing
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.HalfPlaneArc
import Canon.Lemmas.Skein.BigonArcs
import Canon.Lemmas.Skein.HelixBand
import Canon.Lemmas.Skein.JointTransverse
import Canon.Lemmas.Skein.MixedBand
import Canon.Lemmas.Skein.NarrowTransverse
import Canon.Lemmas.Skein.Cut.LiftCount
import Canon.Lemmas.Skein.StripJointTransverse

/-!
# Tests for `Skein.StatedTangle.IsVerticallyTransverse` and `Skein.StatedTangle.IsFaceLift`

The family form of a lift is compared with the gluing relations for one and for two pieces.
Cutting along the identity map does nothing, the empty tangle lifts to empty tangles, and a lift
is determined by the labels that it gives to the new ends.  A tangle that does not pass over a
subset is vertically transverse to it, and a vertically transverse tangle meets the subset in
vertical segments, no height occurring twice.

The last section cuts the closed half-plane along the line `a = 1` and looks at the piece beyond
the line.  An arc that crosses the line twice, transversally and at different heights, is
vertically transverse to the line; its lifts are the part of the arc beyond the line with any
labels on the two new ends, and two copies of the piece must give the same labels to ends that
are glued.  An arc that crosses the line twice at the same height is not vertically transverse
to it, and neither is an arc that touches the line without crossing it.

The section after it cuts the strip `[0, 1] × ℝ` along its middle line into its two halves.
Parallel arcs across the strip, `n` of them, are vertically transverse to the middle line when
their heights over it differ; their lifts are exactly the pairs of a left and a right half with
one common label at each of the `n` crossing points, so with signs as labels there are `2 ^ n`
lifts, which is the count of the sources.

The last test is about the direction of the framing.  A band across the same strip that makes
one full turn on the way passes over the middle line along a vertical segment, transversally and
only once, but upside down; it is not vertically transverse to the middle line, whatever
parametrisation is chosen.

The tests of the section after it are about the stated tangle beneath.  The ends of a
vertically transverse tangle are vertical, lie over the boundary of the surface and have
different heights over each of its components; two parallel bands across the strip which leave
one boundary line at the same height are not the bands of a vertically transverse tangle.

The section on closed bands has a circle whose framing makes one full turn.  Over a ray of the
first axis its band is a vertical segment crossed transversally and upwards, and it is vertically
transverse to that ray; over the diagonal ray the band is a slanted segment, with all heights
different, and it is not vertically transverse to that ray.

The section on cutting has the property for which the notion is defined: along a connected wall a
vertically transverse tangle is cut into tangles of the cut surface, in `2 ^ k` ways for `k`
crossings.

The section on cores relates the condition on the bands to the condition on the finitely many
points where the cores cross the subset.  A vertically transverse tangle has such points at
distinct heights; conversely, when these points have distinct heights, with vertical segments
through them, narrowing the bands gives an isotopic tangle with the same cores and ends which is
vertically transverse.  So parallel arcs whose heights over the middle line are merely distinct
are isotopic to vertically transverse arcs, also when their bands share a height there.

The last section is about vertical transversality to several subsets at once
(`Skein.StatedTangle.IsJointlyVerticallyTransverse`), where one parametrisation of the tangle
serves for all of them.  For one subset it is vertical transversality; it gives vertical
transversality to each member of the family and depends only on the set of the members.  The
arc that crosses the line `a = 1` twice at different heights is vertically transverse to the
line and to the empty set at once, while the arc that crosses at one height and the arc that
touches the line are not.  Parallel arcs across the strip at constant heights are vertically
transverse to all the vertical lines inside the strip at once: heights are compared line by
line.
-/

namespace Skein.TangleLiftSanity

open Set

open scoped Manifold ContDiff

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] {X : Set S} {X₁ : Set S₁} {L : Type*}

/-- For a single piece whose map glues two of its boundary components, a lift is the same as a
self-gluing of tangles. -/
theorem isFaceLift_unit_iff_isSelfGluing (j : S₁ → S) (hj : IsBoundarySelfGluing I j)
    (T : StatedTangle I (I.boundary S) L) (T₁ : StatedTangle I (I.boundary S₁) L) :
    StatedTangle.IsFaceLift (fun _ : Unit => j) T (fun _ => T₁) ↔
      StatedTangle.IsSelfGluing j T T₁ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hj, h1 (), h2 (), h3 () ()⟩
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨fun _ => h1, fun _ => h2, fun _ _ => h3⟩

/-- For two pieces whose maps glue them along a boundary component of each, a lift gives a gluing
of the two tangles. -/
theorem isGluing_of_isFaceLift (j₁ j₂ : S₁ → S) (hj : IsBoundaryGluing I j₁ j₂)
    (T : StatedTangle I (I.boundary S) L) (T₁ T₂ : StatedTangle I (I.boundary S₁) L)
    (h : StatedTangle.IsFaceLift (fun b : Bool => bif b then j₂ else j₁) T
      (fun b => bif b then T₂ else T₁)) :
    StatedTangle.IsGluing j₁ j₂ T T₁ T₂ := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hj, h1 false, h1 true, h2 false, h2 true,
    fun l p₁ p₂ hp hh => h3 false true l p₁ p₂ hp hh⟩

/-- A gluing of two tangles is a lift along the two maps of the gluing, which are injective. -/
theorem isFaceLift_of_isGluing (j₁ j₂ : S₁ → S) (T : StatedTangle I (I.boundary S) L)
    (T₁ T₂ : StatedTangle I (I.boundary S₁) L) (h : StatedTangle.IsGluing j₁ j₂ T T₁ T₂) :
    StatedTangle.IsFaceLift (fun b : Bool => bif b then j₂ else j₁) T
      (fun b => bif b then T₂ else T₁) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have hj₁ : Function.Injective j₁ := h0.1.injective
  have hj₂ : Function.Injective j₂ := h0.2.1.injective
  refine ⟨fun b => ?_, fun b => ?_, fun b b' l p q hpq hh => ?_⟩
  · cases b
    · exact h1
    · exact h2
  · cases b
    · exact h3
    · exact h4
  · cases b <;> cases b'
    · have : p = q := Prod.ext (hj₁ hpq) hh
      rw [this]
    · exact h5 l p q hpq hh
    · exact (h5 l q p hpq.symm hh.symm).symm
    · have : p = q := Prod.ext (hj₂ hpq) hh
      rw [this]

/-- Cutting along the identity map does nothing: a tangle is its own lift. -/
theorem isFaceLift_id (T : StatedTangle I X L) :
    StatedTangle.IsFaceLift (fun _ : Unit => (id : S → S)) T (fun _ => T) := by
  refine ⟨fun _ => ?_, fun _ l p _ => ?_, fun _ _ l p q hpq hh => ?_⟩
  · ext p
    simp
  · exact Iff.rfl
  · have : p = q := Prod.ext hpq hh
    rw [this]

/-- The empty tangle lifts to the family of empty tangles, along any maps. -/
theorem isFaceLift_empty {F : Type*} (j : F → S₁ → S) :
    StatedTangle.IsFaceLift j (StatedTangle.empty I X L) (fun _ => StatedTangle.empty I X₁ L) :=
  ⟨fun _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

/-- A family with a nonempty member is not a lift of the empty tangle. -/
theorem not_isFaceLift_empty_of_mem {F : Type*} (j : F → S₁ → S) (T₁ : F → StatedTangle I X₁ L)
    (f : F) (p : S₁ × ℝ) (hp : p ∈ (T₁ f).1.1) :
    ¬ StatedTangle.IsFaceLift j (StatedTangle.empty I X L) T₁ := by
  rintro ⟨h1, -, -⟩
  rw [h1 f] at hp
  exact hp

/-- Two lifts of the same tangle have the same bands. -/
theorem bandSet_eq_of_isFaceLift {F : Type*} (j : F → S₁ → S) (T : StatedTangle I X L)
    (T₁ T₁' : F → StatedTangle I X₁ L) (h : StatedTangle.IsFaceLift j T T₁)
    (h' : StatedTangle.IsFaceLift j T T₁') (f : F) : (T₁ f).1.1 = (T₁' f).1.1 := by
  rw [h.1 f, h'.1 f]

/-- Two lifts of the same tangle give the same labels to the ends that come from ends of the
tangle: they can differ only at the new ends. -/
theorem label_iff_of_isFaceLift {F : Type*} (j : F → S₁ → S) (T : StatedTangle I X L)
    (T₁ T₁' : F → StatedTangle I X₁ L) (h : StatedTangle.IsFaceLift j T T₁)
    (h' : StatedTangle.IsFaceLift j T T₁') (f : F) (l : L) (p : S₁ × ℝ) (hp : j f p.1 ∈ X) :
    p ∈ (T₁ f).1.2 l ↔ p ∈ (T₁' f).1.2 l := by
  rw [h.2.1 f l p hp, h'.2.1 f l p hp]

/-- In a lift, two ends of the pieces that are glued to each other carry the same label: if one
of them has the label `l`, the other one has it too. -/
theorem label_glued_of_isFaceLift {F : Type*} (j : F → S₁ → S) (T : StatedTangle I X L)
    (T₁ : F → StatedTangle I X₁ L) (h : StatedTangle.IsFaceLift j T T₁) (f g : F) (l : L)
    (z w : S₁) (t : ℝ) (hzw : j f z = j g w) (hz : (z, t) ∈ (T₁ f).1.2 l) :
    (w, t) ∈ (T₁ g).1.2 l :=
  (h.2.2 f g l (z, t) (w, t) hzw rfl).1 hz

/-- A tangle that does not pass over the subset `c` is vertically transverse to it. -/
theorem isVerticallyTransverse_of_forall_notMem [IsManifold I ∞ S] (c : Set S)
    (T : StatedSurfaceTangle I S) (h : ∀ p ∈ T.1.1, p.1 ∉ c) : T.IsVerticallyTransverse c := by
  obtain ⟨n, m, cl, a, σ, ht, hB, he⟩ := T.2
  refine ⟨n, m, cl, a, σ, ht, Prod.ext hB he, fun i p hp hc => ?_, fun j p hp hc => ?_,
    fun p hp _ _ hpc _ _ => absurd hpc (h p hp)⟩
  · exact absurd hc (h _ (by rw [hB]; exact Or.inl ⟨i, p.1, p.2, abs_le.2 hp, rfl⟩))
  · exact absurd hc (h _ (by rw [hB]; exact Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)))

/-- The empty tangle is vertically transverse to every subset. -/
theorem isVerticallyTransverse_empty [IsManifold I ∞ S] (c : Set S) :
    (StatedTangle.empty I (I.boundary S) ℤˣ).IsVerticallyTransverse c :=
  isVerticallyTransverse_of_forall_notMem c _ fun p hp => (hp : p ∈ (∅ : Set (S × ℝ))).elim

/-- Every tangle is vertically transverse to the empty subset: there is nothing to cross. -/
theorem isVerticallyTransverse_empty_set [IsManifold I ∞ S] (T : StatedSurfaceTangle I S) :
    T.IsVerticallyTransverse (∅ : Set S) :=
  isVerticallyTransverse_of_forall_notMem ∅ T fun _ _ h => h

/-- Distinct heights: a tangle that is vertically transverse to `c` does not pass over two
different points of `c` at the same height. -/
theorem eq_of_isVerticallyTransverse [IsManifold I ∞ S] (c : Set S)
    (T : StatedSurfaceTangle I S)
    (h : T.IsVerticallyTransverse c) {z w : S} {t : ℝ} (hz : z ∈ c) (hw : w ∈ c)
    (hzT : (z, t) ∈ T.1.1) (hwT : (w, t) ∈ T.1.1) : z = w := by
  obtain ⟨n, m, cl, a, σ, -, -, -, -, hh⟩ := h
  exact congrArg Prod.fst (hh _ hzT _ hwT hz hw rfl)

/-- At a vertical crossing, the segment across the band is a vertical segment of positive
length in the band. -/
theorem exists_segment_of_isVerticalCrossing {c : Set S} {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) (hcont : ContinuousOn (fun s => b (p.1, s)) (Icc (-1 : ℝ) 1))
    (h : IsVerticalCrossing I c b p) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ (b p).2 ∈ Icc t₁ t₂ ∧
      ∀ t' ∈ Icc t₁ t₂, ∃ s ∈ Icc (-1 : ℝ) 1, b (p.1, s) = ((b p).1, t') := by
  obtain ⟨hV, hU, -⟩ := h
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hg : ContinuousOn (fun s => (b (p.1, s)).2) (Icc (-1 : ℝ) 1) :=
    continuous_snd.comp_continuousOn hcont
  refine ⟨(b (p.1, -1)).2, (b (p.1, 1)).2, hU hm1 h1 (by norm_num),
    ⟨hU.monotoneOn hm1 hp hp.1, hU.monotoneOn hp h1 hp.2⟩, fun t' ht' => ?_⟩
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hg ht'
  exact ⟨s, hs, Prod.ext (hV s hs) hst⟩

/-- Vertical framing: a tangle that is vertically transverse to `c` meets `c × ℝ` in vertical
segments.  Through every point of the tangle over a point `z` of `c` there is a vertical
segment over `z`, of positive length, contained in the tangle. -/
theorem exists_segment_of_isVerticallyTransverse [IsManifold I ∞ S] (c : Set S)
    (T : StatedSurfaceTangle I S)
    (h : T.IsVerticallyTransverse c) {z : S} {t : ℝ} (hz : z ∈ c) (hzT : (z, t) ∈ T.1.1) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ t ∈ Icc t₁ t₂ ∧ ∀ t' ∈ Icc t₁ t₂, (z, t') ∈ T.1.1 := by
  obtain ⟨n, m, cl, a, σ, ht, hT, hcl, ha, -⟩ := h
  have hB : T.1.1 = bandSystemSet cl a := congrArg Prod.fst hT
  rw [hB] at hzT ⊢
  rcases hzT with ⟨i, s₀, u₀, hu₀, hq⟩ | hzT
  · have hcr := hcl i (s₀, u₀) (abs_le.1 hu₀) (by rw [hq]; exact hz)
    have hcont : ContinuousOn (fun s => cl i (s₀, s)) (Icc (-1 : ℝ) 1) :=
      ((ht.1.1.1 i).continuous.comp (by fun_prop : Continuous fun s : ℝ => (s₀, s))).continuousOn
    obtain ⟨t₁, t₂, h12, hmem, hall⟩ :=
      exists_segment_of_isVerticalCrossing (p := (s₀, u₀)) (abs_le.1 hu₀) hcont hcr
    rw [hq] at hmem hall
    refine ⟨t₁, t₂, h12, hmem, fun t' ht' => ?_⟩
    obtain ⟨s, hs, hsq⟩ := hall t' ht'
    exact Or.inl ⟨i, s₀, s, abs_le.2 hs, hsq⟩
  · obtain ⟨j, q, hq, hqz⟩ := mem_iUnion.1 hzT
    have hcr := ha j q hq (by rw [hqz]; exact hz)
    have hmaps : MapsTo (fun s : ℝ => (q.1, s)) (Icc (-1 : ℝ) 1) bandRect :=
      fun s hs => ⟨hq.1, hs⟩
    have hcont : ContinuousOn (fun s => a j (q.1, s)) (Icc (-1 : ℝ) 1) :=
      (ht.1.2.1 j).continuousOn.comp
        (by fun_prop : Continuous fun s : ℝ => (q.1, s)).continuousOn hmaps
    obtain ⟨t₁, t₂, h12, hmem, hall⟩ :=
      exists_segment_of_isVerticalCrossing (p := q) hq.2 hcont hcr
    rw [hqz] at hmem hall
    refine ⟨t₁, t₂, h12, hmem, fun t' ht' => ?_⟩
    obtain ⟨s, hs, hsq⟩ := hall t' ht'
    exact Or.inr (mem_iUnion.2 ⟨j, (q.1, s), ⟨hq.1, hs⟩, hsq⟩)

section Cut

open Skein.HalfPlaneArc Skein.HalfPlaneBand

/-- A real cut: the part of the big arc of the half-plane beyond the line `a = 1`, with any
labels on its two ends, is a lift of the big arc along the translation onto that part.  The two
ends of the piece are new, so the big arc has four lifts when the labels are signs. -/
theorem isFaceLift_shift_big_small (ε₀ ε₁ μ₀ μ₁ : ℤˣ) :
    StatedTangle.IsFaceLift (fun _ : Unit => shift) (big ε₀ ε₁) (fun _ => small μ₀ μ₁) := by
  refine ⟨fun _ => ?_, fun _ l p hp => ?_, fun _ _ l p q hpq hh => ?_⟩
  · rw [small_bandSet, big_bandSet, preimage_shift_big]
  · exact absurd hp (shift_notMem_boundary _)
  · have : p = q := Prod.ext (shift_injective hpq) hh
    rw [this]

/-- Different labels give different lifts. -/
theorem small_eq_small_iff (μ₀ μ₁ ν₀ ν₁ : ℤˣ) :
    (small μ₀ μ₁ : StatedTangle (modelWithCornersEuclideanHalfSpace 2)
      ((modelWithCornersEuclideanHalfSpace 2).boundary (EuclideanHalfSpace 2)) ℤˣ) =
        small ν₀ ν₁ ↔ μ₀ = ν₀ ∧ μ₁ = ν₁ := by
  constructor
  · intro h
    have h0 : ((pt 0 (1 / 3), (1 / 3 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (small ν₀ ν₁).1.2 μ₀ := by
      rw [← h]
      exact mem_small_ends_zero μ₀ μ₁
    have h1 : ((pt 0 (2 / 3), (2 / 3 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈ (small ν₀ ν₁).1.2 μ₁ := by
      rw [← h]
      exact mem_small_ends_one μ₀ μ₁
    exact ⟨(eq_of_mem_small_ends_zero h0).symm, (eq_of_mem_small_ends_one h1).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The band of a lift is the preimage of the band: the big arc itself is not a lift of the big
arc along the translation. -/
theorem not_isFaceLift_shift_big_big :
    ¬ StatedTangle.IsFaceLift (fun _ : Unit => shift) (big (1 : ℤˣ) 1)
      (fun _ => big (1 : ℤˣ) 1) := by
  rintro ⟨h1, -, -⟩
  have h := h1 ()
  rw [big_bandSet, preimage_shift_big] at h
  have hmem : ((pt 0 0, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈
      HalfPlaneArc.arcSet bigX 0 1 (fun u => u) (1 / 10) :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [curve, bigX], by norm_num⟩
  rw [h] at hmem
  obtain ⟨t, ht, hz, -⟩ := hmem
  have := (pt_eq_iff.1 hz).2
  linarith [ht.1]

/-- With two copies of the piece beyond the line, the two copies of each new end are glued to
each other, so they must carry the same label: the family with the same lift on both copies is a
lift. -/
theorem isFaceLift_bool_shift_big_small (μ₀ μ₁ : ℤˣ) :
    StatedTangle.IsFaceLift (fun _ : Bool => shift) (big (1 : ℤˣ) 1)
      (fun _ => small μ₀ μ₁) := by
  refine ⟨fun _ => ?_, fun _ l p hp => ?_, fun _ _ l p q hpq hh => ?_⟩
  · rw [small_bandSet, big_bandSet, preimage_shift_big]
  · exact absurd hp (shift_notMem_boundary _)
  · have : p = q := Prod.ext (shift_injective hpq) hh
    rw [this]

/-- With two copies of the piece beyond the line, a family that gives the label `+` to the lower
end of one copy and the label `-` to the lower end of the other copy is not a lift: glued ends
carry the same label. -/
theorem not_isFaceLift_bool_shift_of_labels_ne :
    ¬ StatedTangle.IsFaceLift (fun _ : Bool => shift) (big (1 : ℤˣ) 1)
      (fun b => bif b then small (1 : ℤˣ) 1 else small (-1 : ℤˣ) 1) := by
  rintro ⟨-, -, h3⟩
  have h := (h3 true false 1 (pt 0 (1 / 3), 1 / 3) (pt 0 (1 / 3), 1 / 3) rfl rfl).1
    (mem_small_ends_zero 1 1)
  have e : (-1 : ℤˣ) = 1 := eq_of_mem_small_ends_zero h
  exact absurd e (by decide)

/-- A real example: the big arc, which crosses the line `a = 1` twice, transversally and at
different heights, with vertical bands, is vertically transverse to the line. -/
theorem isVerticallyTransverse_line_big (ε₀ ε₁ : ℤˣ) :
    (big ε₀ ε₁).IsVerticallyTransverse line :=
  ⟨0, 1, fun i => i.elim0, fun _ => verticalBand (curve bigX 0 1) (fun u => u) (1 / 10),
    fun _ b => bif b then ε₁ else ε₀,
    isTangleParam_arc _ contDiff_bigX bigX_nonneg bigX_eq_zero_iff one_ne_zero contDiff_id
      (by norm_num) (by norm_num),
    Prod.ext (bandSystemSet_eq_arcSet _ bigX 0 1 (fun u => u) (by norm_num)).symm
      (bandEnds_eq_arcEnds bigX 0 1 (fun u => u) (by norm_num) ε₀ ε₁).symm,
    fun i => i.elim0, fun _ _ _ hC => verticalCrossing_bigX _ (by norm_num) hC,
    fun _ hp _ hq hpc hqc h => eq_of_mem_big_line hp hq hpc hqc h⟩

/-- The bad arc, which crosses the line `a = 1` twice at the same height, is not vertically
transverse to the line. -/
theorem not_isVerticallyTransverse_line_bad (ε₀ ε₁ : ℤˣ) :
    ¬ (bad ε₀ ε₁).IsVerticallyTransverse line := fun h =>
  pt_zero_one_third_ne (shift_injective (eq_of_isVerticallyTransverse line _ h
    (shift_pt_zero_mem_line _) (shift_pt_zero_mem_line _) (mem_bad_one_third ε₀ ε₁)
    (mem_bad_two_thirds ε₀ ε₁)))

/-- Transversality is required: the tangent arc, which touches the line `a = 1` at one point
without crossing it, is not vertically transverse to the line, although it passes over a single
point of the line and its band is vertical there. -/
theorem not_isVerticallyTransverse_line_tangent (ε₀ ε₁ : ℤˣ) :
    ¬ (tangent ε₀ ε₁).IsVerticallyTransverse line := by
  rintro ⟨n, m, cl, a, σ, ht, hT, hcl, ha, -⟩
  have hB : (tangent ε₀ ε₁).1.1 = bandSystemSet cl a := congrArg Prod.fst hT
  have hle : ∀ p ∈ bandSystemSet cl a, p.1.val 0 ≤ 1 := fun p hp =>
    val_zero_le_one_of_mem_tangent (by rw [← tangent_bandSet ε₀ ε₁, hB]; exact hp)
  have hP : ((shift (pt 0 (1 / 2)), (1 / 2 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈
      bandSystemSet cl a := by
    rw [← hB]
    exact mem_tangent_half ε₀ ε₁
  rcases hP with ⟨i, s₀, u₀, hu₀, hq⟩ | hP
  · have hline : (cl i (s₀, u₀)).1 ∈ line := by
      rw [hq]
      exact shift_pt_zero_mem_line _
    obtain ⟨-, -, htr⟩ := hcl i (s₀, u₀) (abs_le.1 hu₀) hline
    refine not_transverse_line_of_eventually_le (γ := fun t => (cl i (t, u₀)).1) (t₀ := s₀)
      ?_ ?_ hline htr
    · exact (continuous_fst.comp ((ht.1.1.1 i).continuous.comp
        (by fun_prop : Continuous fun t : ℝ => (t, u₀)))).continuousAt
    · exact Filter.Eventually.of_forall fun t => hle _ (Or.inl ⟨i, t, u₀, hu₀, rfl⟩)
  · obtain ⟨j, q, hq, hqz⟩ := mem_iUnion.1 hP
    have hline : (a j q).1 ∈ line := by
      rw [hqz]
      exact shift_pt_zero_mem_line _
    obtain ⟨-, -, htr⟩ := ha j q hq hline
    have hnb : a j q ∉ ((modelWithCornersEuclideanHalfSpace 2).prod
        (modelWithCornersSelf ℝ ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
      rw [hqz, ModelWithCorners.boundary_of_boundaryless_right]
      exact fun h => shift_notMem_boundary _ h.1
    have hq1 : ¬ (q.1 = 0 ∨ q.1 = 1) := fun h => hnb ((ht.1.2.2.2.2.1 j q hq).2 h)
    have hnhds : Icc (0 : ℝ) 1 ∈ nhds q.1 :=
      Icc_mem_nhds (lt_of_le_of_ne hq.1.1 fun h => hq1 (Or.inl h.symm))
        (lt_of_le_of_ne hq.1.2 fun h => hq1 (Or.inr h))
    refine not_transverse_line_of_eventually_le (γ := fun t => (a j (t, q.2)).1) (t₀ := q.1)
      ?_ ?_ hline htr
    · have hmaps : MapsTo (fun t : ℝ => (t, q.2)) (Icc (0 : ℝ) 1) bandRect :=
        fun t ht' => ⟨ht', hq.2⟩
      have hco : ContinuousOn (fun t => (a j (t, q.2)).1) (Icc (0 : ℝ) 1) :=
        continuous_fst.comp_continuousOn ((ht.1.2.1 j).continuousOn.comp
          (by fun_prop : Continuous fun t : ℝ => (t, q.2)).continuousOn hmaps)
      exact hco.continuousAt hnhds
    · filter_upwards [hnhds] with t ht'
      exact hle _ (Or.inr (mem_iUnion.2 ⟨j, (t, q.2), ⟨ht', hq.2⟩, rfl⟩))

/-- The big arc passes over the point `(1, 1/3)` of the line in a vertical segment around the
height `1/3`. -/
theorem exists_segment_big (ε₀ ε₁ : ℤˣ) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ (1 / 3 : ℝ) ∈ Icc t₁ t₂ ∧
      ∀ t' ∈ Icc t₁ t₂, (shift (pt 0 (1 / 3)), t') ∈ (big ε₀ ε₁).1.1 := by
  refine exists_segment_of_isVerticallyTransverse line _ (isVerticallyTransverse_line_big ε₀ ε₁)
    (shift_pt_zero_mem_line _) ?_
  rw [big_bandSet]
  refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_, by norm_num⟩
  rw [shift_pt le_rfl, curve, pt_eq_iff]
  refine ⟨?_, by norm_num⟩
  congr 1
  unfold bigX
  norm_num

end Cut

section Strip

open Skein.Bigon
open scoped Manifold

variable {n : ℕ} {L : Type*}

/-- The two halves of the strip `[0, 1] × ℝ` as a family of two maps of the strip into itself:
`(x, y) ↦ (x / 2, y)` and `(x, y) ↦ ((x + 1) / 2, y)`. -/
theorem halves_apply (i : Fin 2) (p : Icc (0 : ℝ) 1 × ℝ) :
    (((![stripLeft, stripRight] : Fin 2 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) i p).1 : ℝ) =
        ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2 ∧
      ((![stripLeft, stripRight] : Fin 2 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) i p).2 =
        p.2 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp [stripLeft]
  · simp [stripRight]

/-- A real example with several crossings: `n` parallel arcs across the strip, at different
levels, are vertically transverse to the middle line of the strip as soon as their heights over
the middle line are at distance at least `1` from each other. -/
theorem isVerticallyTransverse_midLine_levelTangle {y hl hr : Fin n → ℝ}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|)
    (σ : Fin n → Bool → ℤˣ) :
    (levelTangle y hl hr hy hL hR σ).IsVerticallyTransverse midLine :=
  Bigon.isVerticallyTransverse_midLine_levelTangle hy hL hR hM σ

/-- The lifts of parallel arcs to the two halves of the strip: a pair of stated tangles of the
strip is a lift exactly when it consists of the left half and the right half of the arcs, with
the given labels on the two boundary lines and one common label at each point of the middle
line. -/
theorem isFaceLift_halves_levelTangle_iff {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|) (η μ : Fin n → L)
    (T₀ : Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) :
    StatedTangle.IsFaceLift ![stripLeft, stripRight]
        (levelTangle y hl hr hy hL hR (endLabels η μ)) T₀ ↔
      ∃ ν : Fin n → L, T₀ = ![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
        levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] :=
  isFaceLift_levelTangle_iff halves_apply hy hL hR hM η μ T₀

/-- Every choice of labels at the crossing points gives a lift. -/
theorem isFaceLift_halves_levelTangle {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|) (η μ ν : Fin n → L) :
    StatedTangle.IsFaceLift ![stripLeft, stripRight]
      (levelTangle y hl hr hy hL hR (endLabels η μ))
      ![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
        levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] :=
  (isFaceLift_halves_levelTangle_iff hy hL hR hM η μ _).2 ⟨ν, rfl⟩

/-- The two halves of a lift carry the same labels on the middle line: a left half with the
labels `ν` and a right half with other labels `ν'` there do not form a lift. -/
theorem not_isFaceLift_halves_levelTangle_of_ne {y hl hr : Fin n → ℝ}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|) (η μ : Fin n → L)
    {ν ν' : Fin n → L} (hν : ν ≠ ν') :
    ¬ StatedTangle.IsFaceLift ![stripLeft, stripRight]
      (levelTangle y hl hr hy hL hR (endLabels η μ))
      ![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
        levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν' μ)] := by
  intro h
  obtain ⟨ν'', h''⟩ := (isFaceLift_halves_levelTangle_iff hy hL hR hM η μ _).1 h
  have h0 := congrFun h'' 0
  have h1 := congrFun h'' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have e0 : ν = ν'' := levelTangle_right_injective hy hL hM η h0
  subst e0
  refine hν (funext fun j => ?_)
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hp0 : (((path (y j) 0, midHeights hl hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 0 :=
    path_fst_coe _ h0'
  have hmem : ((path (y j) 0, midHeights hl hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      bandEnds (levelBand y (midHeights hl hr) hr) (endLabels ν' μ) (ν' j) :=
    (mem_bandEnds_levelBand_left _ _ _ _ _ hp0).2 ⟨j, rfl, rfl, by simp⟩
  have h2 : bandEnds (levelBand y (midHeights hl hr) hr) (endLabels ν' μ) =
      bandEnds (levelBand y (midHeights hl hr) hr) (endLabels ν μ) :=
    congrArg (fun T => T.1.2) h1
  rw [h2] at hmem
  obtain ⟨j', hj', hl', -⟩ := (mem_bandEnds_levelBand_left _ _ _ _ _ hp0).1 hmem
  have hjj : j = j' := hy hj'
  subst hjj
  exact hl'

/-- The count of the sources: parallel arcs that cross the middle line in `n` points have
exactly `2 ^ n` lifts with signs as labels, one for each choice of a sign at every crossing
point. -/
theorem ncard_isFaceLift_halves_levelTangle {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|) (η μ : Fin n → ℤˣ) :
    {T₀ : Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ |
      StatedTangle.IsFaceLift ![stripLeft, stripRight]
        (levelTangle y hl hr hy hL hR (endLabels η μ)) T₀}.ncard = 2 ^ n := by
  have hset : {T₀ : Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ |
      StatedTangle.IsFaceLift ![stripLeft, stripRight]
        (levelTangle y hl hr hy hL hR (endLabels η μ)) T₀} =
      range fun ν : Fin n → ℤˣ =>
        ![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
          levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] := by
    ext T₀
    rw [mem_ofPred_eq, isFaceLift_halves_levelTangle_iff hy hL hR hM η μ T₀, mem_range]
    exact exists_congr fun ν => eq_comm
  have hinj : Function.Injective fun ν : Fin n → ℤˣ =>
      (![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
        levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] :
        Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) := by
    intro ν ν' h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    exact levelTangle_right_injective hy hL hM η h0
  rw [hset, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int]

/-- The lifts of a vertically transverse tangle, on an example: `n` parallel arcs across the
strip, with signs at their ends, are vertically transverse to the middle line, and they lift to
the two halves of the strip cut along the middle line in exactly `2 ^ n` ways, one for each
choice of a sign at every crossing point; each lift is a pair of stated tangles of the halves. -/
theorem isVerticallyTransverse_midLine_levelTangle_and_ncard_lifts {y hl hr : Fin n → ℝ}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|) (η μ : Fin n → ℤˣ) :
    (levelTangle y hl hr hy hL hR (endLabels η μ)).IsVerticallyTransverse midLine ∧
      {T₀ : Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ |
        StatedTangle.IsFaceLift ![stripLeft, stripRight]
          (levelTangle y hl hr hy hL hR (endLabels η μ)) T₀}.ncard = 2 ^ n :=
  ⟨isVerticallyTransverse_midLine_levelTangle hy hL hR hM _,
    ncard_isFaceLift_halves_levelTangle hy hL hR hM η μ⟩

end Strip

section Helix

open Skein.Bigon
open scoped Manifold ContDiff

/-- The helix band `((t, s sin 2πt), s cos 2πt)` makes one full turn across the thickened strip.
In its own parametrisation it satisfies every condition for crossing the middle line vertically
and transversally except the direction: the segment across the band over the middle line is
vertical, the curves along the band cross the middle line transversally, but the segment is run
through downwards. -/
theorem helix_over_midLine {p : ℝ × ℝ} (hp : p ∈ bandRect) (hmid : (helix p).1 ∈ midLine) :
    (∀ s ∈ Icc (-1 : ℝ) 1, (helix (p.1, s)).1 = (helix p).1) ∧
      StrictAntiOn (fun s => (helix (p.1, s)).2) (Icc (-1) 1) ∧
      IsTransverseAtB ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) midLine (fun t => (helix (t, p.2)).1) p.1 := by
  have hp1 : p.1 = 1 / 2 := by rw [← helix_fst_fst_coe hp]; exact hmid
  refine ⟨fun s _ => helix_fst_eq_of_half hp1 s, fun s _ s' _ hss => ?_,
    helix_transverse_half hp hp1⟩
  show (helix (p.1, s')).2 < (helix (p.1, s)).2
  rw [hp1, (helix_half s).2.2, (helix_half s').2.2]
  linarith

/-- The framing over the subset must point upwards.  Let a stated tangle of the thickened strip
`([0, 1] × ℝ) × ℝ` have the helix band as its set of points: the band with points
`((t, s sin 2πt), s cos 2πt)` for `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`, which makes one full turn across
the strip.  Over the middle line `{1 / 2} × ℝ` the tangle is one vertical segment, which it
crosses transversally by `helix_over_midLine`; but the segment is run through downwards, the
upward framing of the two ends having been carried along the band through half a turn.  So the
tangle is not vertically transverse to the middle line, whatever parametrisation is chosen. -/
theorem not_isVerticallyTransverse_of_eq_helix
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hT : T.1.1 = (fun p : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one p.1,
      p.2 * Real.sin (2 * Real.pi * p.1)), p.2 * Real.cos (2 * Real.pi * p.1))) ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    {w ∈ T.1.1 | (w.1.1 : ℝ) = 1 / 2} =
        {w | (w.1.1 : ℝ) = 1 / 2 ∧ w.1.2 = 0 ∧ w.2 ∈ Icc (-1 : ℝ) 1} ∧
      ¬ T.IsVerticallyTransverse {w : Icc (0 : ℝ) 1 × ℝ | (w.1 : ℝ) = 1 / 2} := by
  have hT' : T.1.1 = helix '' bandRect := hT
  constructor
  · ext w
    rw [hT']
    exact mem_helix_image_half w
  · rintro ⟨n, m, cl, a, σ, hparam, hT₂, -, harc, -⟩
    have hB : bandSystemSet cl a = helix '' bandRect := (congrArg Prod.fst hT₂).symm.trans hT'
    exact not_upwards_over_middle_of_helix hparam hB fun j p hp hx =>
      ⟨(harc j p hp hx).1, (harc j p hp hx).2.1⟩

/-- There is a stated tangle as in `not_isVerticallyTransverse_of_eq_helix`: the helix band is a
stated tangle of the strip, with any two states on its ends, and it is not vertically transverse
to the middle line. -/
theorem exists_eq_helix_and_not_isVerticallyTransverse (ε₀ ε₁ : ℤˣ) :
    ∃ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      T.1.1 = (fun p : ℝ × ℝ => ((projIcc (0 : ℝ) 1 zero_le_one p.1,
        p.2 * Real.sin (2 * Real.pi * p.1)), p.2 * Real.cos (2 * Real.pi * p.1))) ''
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      ¬ T.IsVerticallyTransverse {w : Icc (0 : ℝ) 1 × ℝ | (w.1 : ℝ) = 1 / 2} :=
  ⟨helixTangle ε₀ ε₁, helixTangle_bands ε₀ ε₁,
    (not_isVerticallyTransverse_of_eq_helix _ (helixTangle_bands ε₀ ε₁)).2⟩

end Helix

section Ends

open Skein.Bigon
open scoped Manifold

/-- The tangle beneath is a stated tangle of the surface: two boundary points of a vertically
transverse tangle which lie over one connected component of the boundary of the surface and have
the same height coincide. -/
theorem eq_of_mem_boundary_of_isVerticallyTransverse [IsManifold I ∞ S] (c : Set S)
    (T : StatedSurfaceTangle I S)
    (h : T.IsVerticallyTransverse c) {p q : S × ℝ} (hp : p ∈ T.1.1) (hq : q ∈ T.1.1)
    (hpb : p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) (hqb : q ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (hc : connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1)
    (hh : p.2 = q.2) : p = q := by
  obtain ⟨n, m, cl, a, σ, hpar, hT, -⟩ := h
  rw [hT] at hp hq
  exact hpar.2.2.2 p hp q hq hpb hqb hc hh

/-- The ends of a vertically transverse tangle are vertical and lie over the boundary of the
surface: a point of an end with the state `l` is a point of the tangle on the boundary of the
thickened surface, its base point lies on the boundary of the surface, and the same end has
another point over this base point, at another height. -/
theorem mem_ends_of_isVerticallyTransverse [IsManifold I ∞ S] (c : Set S)
    (T : StatedSurfaceTangle I S)
    (h : T.IsVerticallyTransverse c) {l : ℤˣ} {p : S × ℝ} (hp : p ∈ T.1.2 l) :
    p ∈ T.1.1 ∧ p.1 ∈ I.boundary S ∧ p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ∧
      ∃ q ∈ T.1.2 l, q.1 = p.1 ∧ q.2 ≠ p.2 := by
  obtain ⟨n, m, cl, a, σ, hpar, hT, -⟩ := h
  have h1 : T.1.1 = bandSystemSet cl a := congrArg Prod.fst hT
  have h2 : T.1.2 = bandEnds a σ := congrArg Prod.snd hT
  rw [h1, h2]
  rw [h2] at hp
  obtain ⟨j, s, hs, hcase⟩ := hp
  have key : ∀ t ∈ ({0, 1} : Set ℝ), ∀ b : Bool, σ j b = l →
      (∀ s' ∈ Icc (-1 : ℝ) 1, a j (t, s') ∈ bandEnds a σ l) → a j (t, s) = p →
      p ∈ bandSystemSet cl a ∧ p.1 ∈ I.boundary S ∧ p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ∧
        ∃ q ∈ bandEnds a σ l, q.1 = p.1 ∧ q.2 ≠ p.2 := by
    intro t ht b hb hend hp
    have htr : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact left_mem_Icc.2 zero_le_one
      · exact right_mem_Icc.2 zero_le_one
    have hrect : ((t, s) : ℝ × ℝ) ∈ bandRect := ⟨htr, hs⟩
    have hbd : a j (t, s) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      (hpar.1.2.2.2.2.1 j (t, s) hrect).2 ht
    obtain ⟨s', hs', hne⟩ : ∃ s' ∈ Icc (-1 : ℝ) 1, s' ≠ s := by
      by_cases h1 : s = 1
      · exact ⟨-1, ⟨le_refl _, by norm_num⟩, by rw [h1]; norm_num⟩
      · exact ⟨1, ⟨by norm_num, le_refl _⟩, fun h => h1 h.symm⟩
    rw [← hp]
    refine ⟨Or.inr (mem_iUnion.2 ⟨j, (t, s), hrect, rfl⟩), (hpar.2.1 j t ht s hs).1, hbd,
      a j (t, s'), hend s' hs', ?_, ?_⟩
    · rw [(hpar.2.1 j t ht s' hs').2, (hpar.2.1 j t ht s hs).2]
    · exact fun heq => hne ((hpar.2.2.1 j t ht).injOn hs' hs heq)
  rcases hcase with ⟨hσ, hp⟩ | ⟨hσ, hp⟩
  · exact key 0 (Or.inl rfl) false hσ (fun s' hs' => ⟨j, s', hs', Or.inl ⟨hσ, rfl⟩⟩) hp
  · exact key 1 (Or.inr rfl) true hσ (fun s' hs' => ⟨j, s', hs', Or.inr ⟨hσ, rfl⟩⟩) hp

/-- Two ends on one boundary line must have different heights.  Two parallel bands across the
thickened strip which leave the left boundary line at the same height are not the bands of a
vertically transverse tangle, whatever their heights over the middle line and on the right
boundary line are: they are not the bands of a boundary tangle. -/
theorem not_isVerticallyTransverse_of_eq_levelBand_of_left_eq {y hl hr : Fin 2 → ℝ}
    (hy : Function.Injective y) (hleft : hl 0 = hl 1)
    (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hT : T.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (levelBand y hl hr)) :
    ¬ T.IsVerticallyTransverse midLine := by
  intro h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmem : ∀ j : Fin 2, ((path (y j) 0, hl j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ T.1.1 := by
    intro j
    rw [hT, mem_bandSystemSet_levelBand]
    refine ⟨j, rfl, ?_⟩
    simp [path_fst_coe _ h0]
  have hbd : ∀ j : Fin 2, path (y j) 0 ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := fun j =>
    (path_mem_boundary_iff _ h0).2 (Or.inl rfl)
  have hcomp : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (path (y 0) 0) = connectedComponentIn
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (path (y 1) 0) := by
    rw [connectedComponentIn_boundary_strip (hbd 0), connectedComponentIn_boundary_strip (hbd 1),
      path_fst_coe _ h0, path_fst_coe _ h0]
  have hpq := eq_of_mem_boundary_of_isVerticallyTransverse midLine T h (hmem 0) (hmem 1)
    (TangleStack.mem_boundary_prod_real_iff.2 (hbd 0))
    (TangleStack.mem_boundary_prod_real_iff.2 (hbd 1)) hcomp hleft
  have hy01 : y 0 = y 1 := congrArg (fun w : (Icc (0 : ℝ) 1 × ℝ) × ℝ => w.1.2) hpq
  exact absurd (hy hy01) (by decide)

end Ends

section ClosedBands

/-- A closed component: the band along the unit circle with one full turn of the framing is
vertically transverse to the positive first axis, which it crosses in one vertical segment. -/
theorem isVerticallyTransverse_ray_turningCircle :
    MixedBand.tangle.IsVerticallyTransverse {z : ℝ × ℝ | z.2 = 0 ∧ 0 < z.1} := by
  have h : {z : ℝ × ℝ | z.2 = 0 ∧ 0 < z.1} = MixedBand.ray 1 := by
    ext z
    simp [MixedBand.ray]
  rw [h]
  exact MixedBand.isVerticallyTransverse_ray (Or.inl rfl)

/-- The framing over the subset must be vertical, also on closed components: the same band meets
the open diagonal ray in one slanted segment, on which all heights differ, and it is not
vertically transverse to it. -/
theorem not_isVerticallyTransverse_diagonal_turningCircle :
    ¬ MixedBand.tangle.IsVerticallyTransverse {z : ℝ × ℝ | z.1 = z.2 ∧ 0 < z.1} := by
  intro h
  have hpos : (0 : ℝ) < √2 / 2 := by positivity
  obtain ⟨hmem, honly⟩ := MixedBand.mem_bandSet_diagonal
  obtain ⟨t₁, t₂, h12, -, hall⟩ := exists_segment_of_isVerticallyTransverse _ _ h
    (z := (√2 / 2, √2 / 2)) (t := 0) ⟨rfl, hpos⟩ hmem
  have e1 := honly t₁ (hall t₁ ⟨le_rfl, h12.le⟩)
  have e2 := honly t₂ (hall t₂ ⟨h12.le, le_rfl⟩)
  linarith

end ClosedBands

section Cutting

/-- The property for which the sources define the notion: let `j : S₁ → S` cut the surface `S`
along the connected curve `W`.  A tangle that is vertically transverse to `W` meets `W × ℝ` in
`k` disjoint vertical segments, and its preimage, with a sign on each segment, is a stated tangle
of `S₁`: there are exactly `2 ^ k` lifts. -/
theorem exists_segments_and_ncard_lifts {S₁ S : Type u} [TopologicalSpace S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₁] [IsManifold (𝓡∂ 2) ∞ S₁] [T2Space S₁]
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {j : S₁ → S} {W : Set S} (hj : IsCutMap j W) (hW : IsPreconnected W)
    {T : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsVerticallyTransverse W) :
    ∃ (k : ℕ) (x : Fin k → S) (lo hi : Fin k → ℝ), (∀ i, x i ∈ W ∧ lo i < hi i) ∧
      wallEnds W T = ⋃ i, {x i} ×ˢ Icc (lo i) (hi i) ∧
      (Pairwise fun i i' =>
        Disjoint ({x i} ×ˢ Icc (lo i) (hi i)) ({x i'} ×ˢ Icc (lo i') (hi i'))) ∧
      (IsSplittingHom.lifts j T).Finite ∧ (IsSplittingHom.lifts j T).ncard = 2 ^ k :=
  hj.exists_ncard_lifts_eq ((StatedTangle.isWallTransverse_iff hW T).2 hT)

end Cutting

section Cores

open Skein.Bigon

variable [IsManifold I ∞ S]

/-- The points where the cores of a vertically transverse tangle lie over `c` have distinct
heights, and the cores cross `c` there transversally with vertical upward segments across the
bands. -/
theorem exists_core_crossings_of_isVerticallyTransverse (c : Set S) (T : StatedSurfaceTangle I S)
    (h : T.IsVerticallyTransverse c) :
    ∃ (n m : ℕ) (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → ℤˣ), IsTangleParam I (I.boundary S) cl a ∧
      T.1 = (bandSystemSet cl a, bandEnds a σ) ∧
      (∀ i t, (cl i (t, 0)).1 ∈ c → IsVerticalCrossing I c (cl i) (t, 0)) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (a j (t, 0)).1 ∈ c → IsVerticalCrossing I c (a j) (t, 0)) ∧
      ∀ p ∈ (⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
        ∀ q ∈ (⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
          p.1 ∈ c → q.1 ∈ c → p.2 = q.2 → p = q := by
  obtain ⟨n, m, cl, a, σ, hp, hT, hcl, ha, hh⟩ := h
  have hsub : ∀ p ∈ (⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
      p ∈ T.1.1 := by
    intro p hp'
    rw [hT]
    rcases hp' with hp' | hp'
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp'
      exact Or.inl ⟨i, t, 0, by norm_num, rfl⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp'
      exact Or.inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num⟩, rfl⟩)
  exact ⟨n, m, cl, a, σ, hp, hT, fun i t => hcl i (t, 0) (by norm_num),
    fun j t ht => ha j (t, 0) ⟨ht, by norm_num⟩,
    fun p hp' q hq' => hh p (hsub p hp') q (hsub q hq')⟩

/-- The condition on finitely many points gives the condition on the bands.  Let `c` be closed and
miss the boundary of the surface.  If the cores of a tangle cross `c` transversally at points of
distinct heights, with vertical upward segments across the bands through these points, then
narrowing the bands gives an isotopic tangle, with the same ends and states and containing the
cores, which is vertically transverse to `c`. -/
theorem exists_isotopicB_isVerticallyTransverse_of_core_heights (c : Set S) (hc : IsClosed c)
    (hcb : Disjoint c (I.boundary S)) (T : StatedSurfaceTangle I S) {n m : ℕ}
    (cl : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (σ : Fin m → Bool → ℤˣ)
    (hp : IsTangleParam I (I.boundary S) cl a)
    (hT : T.1 = (bandSystemSet cl a, bandEnds a σ))
    (hcl : ∀ i t, (cl i (t, 0)).1 ∈ c → IsVerticalCrossing I c (cl i) (t, 0))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (a j (t, 0)).1 ∈ c → IsVerticalCrossing I c (a j) (t, 0))
    (hh : ∀ p ∈ (⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
      ∀ q ∈ (⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1,
      p.1 ∈ c → q.1 ∈ c → p.2 = q.2 → p = q) :
    ∃ T' : StatedSurfaceTangle I S, T.IsotopicB T' ∧ T'.1.2 = T.1.2 ∧ T'.1.1 ⊆ T.1.1 ∧
      ((⋃ i, range fun t => cl i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc 0 1) ⊆ T'.1.1 ∧
      T'.IsVerticallyTransverse c :=
  StatedTangle.exists_isotopicB_isVerticallyTransverse_of_core hc hcb hp hT hcl ha hh

/-- No gap between the heights is needed: parallel arcs across the strip whose heights over the
middle line are distinct, however close to each other, are isotopic, with the same ends and
states, to a tangle which is vertically transverse to the middle line. -/
theorem exists_isotopicB_isVerticallyTransverse_midLine_levelTangle {n : ℕ} {y hl hr : Fin n → ℝ}
    (hy : Function.Injective y) (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|) (hM : Function.Injective (midHeights hl hr))
    (σ : Fin n → Bool → ℤˣ) :
    ∃ T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
      StatedTangle.IsotopicB (levelTangle y hl hr hy hL hR σ) T' ∧
        T'.1.2 = (levelTangle y hl hr hy hL hR σ).1.2 ∧ T'.IsVerticallyTransverse midLine := by
  have hclosed : IsClosed midLine :=
    isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const
  have hdisj : Disjoint midLine
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) := by
    rw [disjoint_left]
    intro w (hw : (w.1 : ℝ) = 1 / 2) hb
    rcases (mem_boundary_strip_iff w).1 hb with h | h <;> rw [hw] at h <;> norm_num at h
  have hmono : ∀ (j : Fin n) (t : ℝ),
      StrictMonoOn (fun s => (levelBand y hl hr j (t, s)).2) (Icc (-1) 1) := by
    intro j t s _ s' _ hss
    show hl j + (hr j - hl j) * t + 1 / 4 * s < hl j + (hr j - hl j) * t + 1 / 4 * s'
    linarith
  have hcores : ∀ p ∈ (⋃ i : Fin 0, range fun t => (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
        (t, 0)) ∪ ⋃ j, (fun t => levelBand y hl hr j (t, 0)) '' Icc 0 1,
      ∀ q ∈ (⋃ i : Fin 0, range fun t => (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (t, 0)) ∪
        ⋃ j, (fun t => levelBand y hl hr j (t, 0)) '' Icc 0 1,
      p.1 ∈ midLine → q.1 ∈ midLine → p.2 = q.2 → p = q := by
    intro p hp q hq hpc hqc hh
    have harc : ∀ w ∈ (⋃ i : Fin 0, range fun t =>
        (i.elim0 : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (t, 0)) ∪
          ⋃ j, (fun t => levelBand y hl hr j (t, 0)) '' Icc 0 1,
        w.1 ∈ midLine → ∃ j, w = levelBand y hl hr j (1 / 2, 0) := by
      rintro w (hw | hw) hwc
      · obtain ⟨i, -⟩ := mem_iUnion.1 hw
        exact i.elim0
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
        obtain rfl : t = 1 / 2 := (path_fst_coe (y j) ht).symm.trans hwc
        exact ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := harc p hp hpc
    obtain ⟨j, rfl⟩ := harc q hq hqc
    have hh' : hl i + (hr i - hl i) * (1 / 2) + 1 / 4 * 0 =
        hl j + (hr j - hl j) * (1 / 2) + 1 / 4 * 0 := hh
    obtain rfl : i = j := hM (by simp only [midHeights]; linarith)
    rfl
  obtain ⟨T', h1, h2, -, -, h5⟩ := exists_isotopicB_isVerticallyTransverse_of_core_heights midLine
    hclosed hdisj (levelTangle y hl hr hy hL hR σ) (fun i : Fin 0 => i.elim0) (levelBand y hl hr) σ
    (isTangleParam_levelBand hy hL hR _) rfl (fun i => i.elim0)
    (fun j t ht hmid =>
      ⟨fun s _ => rfl, hmono j t, isTransverseAt_midLine_path (y j) ht hmid⟩) hcores
  exact ⟨T', h1, h2, h5⟩

/-- The example of two arcs across the strip with left heights `0`, `1` and right heights `9/8`,
`0`: their cores cross the middle line at the distinct heights `9/16` and `1/2`.  The bands of
half-width `1/4` share a height there, so these bands are not vertically transverse to the middle
line, and they are isotopic to bands that are. -/
theorem not_isVerticallyTransverse_close_and_exists_isotopicB
    (hy : Function.Injective fun j : Fin 2 => ((j : ℕ) : ℝ))
    (hL : ∀ i j : Fin 2, i ≠ j → 1 ≤ |(![0, 1] : Fin 2 → ℝ) i - ![0, 1] j|)
    (hR : ∀ i j : Fin 2, i ≠ j → 1 ≤ |(![9 / 8, 0] : Fin 2 → ℝ) i - ![9 / 8, 0] j|)
    (σ : Fin 2 → Bool → ℤˣ) :
    ¬ (levelTangle (fun j : Fin 2 => ((j : ℕ) : ℝ)) ![0, 1] ![9 / 8, 0] hy hL hR
        σ).IsVerticallyTransverse midLine ∧
      ∃ T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        StatedTangle.IsotopicB
            (levelTangle (fun j : Fin 2 => ((j : ℕ) : ℝ)) ![0, 1] ![9 / 8, 0] hy hL hR σ) T' ∧
          T'.IsVerticallyTransverse midLine := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, m, cl, a, σ', -, -, -, -, hh⟩
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hmem : ∀ j : Fin 2, ((path ((j : ℕ) : ℝ) (1 / 2), 1 / 2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
        (levelTangle (fun j : Fin 2 => ((j : ℕ) : ℝ)) ![0, 1] ![9 / 8, 0] hy hL hR σ).1.1 := by
      intro j
      refine (mem_bandSystemSet_levelBand _ _ _ _ _).2 ⟨j, rfl, ?_⟩
      rw [path_fst_coe _ hhalf]
      fin_cases j <;> norm_num
    have he := hh _ (hmem 0) _ (hmem 1) (path_fst_coe _ hhalf) (path_fst_coe _ hhalf) rfl
    have h01 := congrArg (fun w : (Icc (0 : ℝ) 1 × ℝ) × ℝ => w.1.2) he
    norm_num [path] at h01
  · obtain ⟨T', h1, -, h3⟩ := exists_isotopicB_isVerticallyTransverse_midLine_levelTangle hy hL hR
      (fun i j hij => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num [midHeights] at hij) σ
    exact ⟨T', h1, h3⟩

/-- The two arcs of the example exist: the heights at the two sides are at distance at least
`1`. -/
theorem close_arcs_hypotheses :
    Function.Injective (fun j : Fin 2 => ((j : ℕ) : ℝ)) ∧
      (∀ i j : Fin 2, i ≠ j → 1 ≤ |(![0, 1] : Fin 2 → ℝ) i - ![0, 1] j|) ∧
      ∀ i j : Fin 2, i ≠ j → 1 ≤ |(![9 / 8, 0] : Fin 2 → ℝ) i - ![9 / 8, 0] j| := by
  refine ⟨fun i j h => Fin.ext (Nat.cast_injective h), fun i j h => ?_, fun i j h => ?_⟩ <;>
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num

end Cores

section Joint

open Skein.HalfPlaneArc Skein.HalfPlaneBand

variable [IsManifold I ∞ S]

/-- **One cut.**  Vertical transversality to the one member of a family with one member, at
once, is vertical transversality to it: the two notions agree where both apply. -/
theorem isJointlyVerticallyTransverse_unit (c : Set S) (T : StatedSurfaceTangle I S) :
    T.IsJointlyVerticallyTransverse (fun _ : Unit => c) ↔ T.IsVerticallyTransverse c :=
  StatedTangle.isJointlyVerticallyTransverse_iff_of_forall_eq fun _ => rfl

/-- A tangle that is vertically transverse to all members of a family at once is vertically
transverse to each of them. -/
theorem isVerticallyTransverse_of_isJointlyVerticallyTransverse {ι : Type*} (c : ι → Set S)
    (T : StatedSurfaceTangle I S) (h : T.IsJointlyVerticallyTransverse c) (k : ι) :
    T.IsVerticallyTransverse (c k) :=
  h.isVerticallyTransverse k

/-- Vertical transversality to all members of a family at once depends only on the set of the
members: a family listed twice, or in another order, gives the same condition. -/
theorem isJointlyVerticallyTransverse_iff_of_range_eq {ι κ : Type*} (c : ι → Set S)
    (c' : κ → Set S) (h : range c = range c') (T : StatedSurfaceTangle I S) :
    T.IsJointlyVerticallyTransverse c ↔ T.IsJointlyVerticallyTransverse c' :=
  StatedTangle.isJointlyVerticallyTransverse_congr h

/-- The empty tangle is vertically transverse to all members of every family at once. -/
theorem isJointlyVerticallyTransverse_empty {ι : Type*} (c : ι → Set S) :
    (StatedTangle.empty I (I.boundary S) ℤˣ).IsJointlyVerticallyTransverse c :=
  StatedTangle.isJointlyVerticallyTransverse_of_forall_notMem fun _ p hp =>
    (hp : p ∈ (∅ : Set (S × ℝ))).elim

/-- A real example with two members: the big arc, which crosses the line `a = 1` twice,
transversally and at different heights, with vertical bands, is vertically transverse to the
line and to the empty set at once. -/
theorem isJointlyVerticallyTransverse_line_big (ε₀ ε₁ : ℤˣ) :
    (big ε₀ ε₁).IsJointlyVerticallyTransverse fun b : Bool => bif b then line else ∅ :=
  ((isJointlyVerticallyTransverse_unit line _).2
    (isVerticallyTransverse_line_big ε₀ ε₁)).of_forall_mem_range_or_notMem fun b => by
      cases b
      · exact Or.inr fun p _ hp => hp
      · exact Or.inl ⟨(), rfl⟩

/-- One member is enough to fail: the bad arc, which crosses the line `a = 1` twice at the same
height, is not vertically transverse to the line and the empty set at once, although it is
vertically transverse to the empty set. -/
theorem not_isJointlyVerticallyTransverse_line_bad (ε₀ ε₁ : ℤˣ) :
    ¬ (bad ε₀ ε₁).IsJointlyVerticallyTransverse fun b : Bool => bif b then line else ∅ :=
  fun h => not_isVerticallyTransverse_line_bad ε₀ ε₁ (h.isVerticallyTransverse true)

/-- Transversality is required at every member: the tangent arc, which touches the line
`a = 1` without crossing it, is not vertically transverse to the line and the empty set at
once. -/
theorem not_isJointlyVerticallyTransverse_line_tangent (ε₀ ε₁ : ℤˣ) :
    ¬ (tangent ε₀ ε₁).IsJointlyVerticallyTransverse fun b : Bool => bif b then line else ∅ :=
  fun h => not_isVerticallyTransverse_line_tangent ε₀ ε₁ (h.isVerticallyTransverse true)

/-- A real example with many cuts, all of them crossed: parallel arcs across the strip
`[0, 1] × ℝ` at constant heights, at distance at least `1` from each other, are vertically
transverse to all the vertical lines `{a} × ℝ`, `0 < a < 1`, at once.  Every arc crosses every
line; over one line the arcs have different heights, while one arc has the same height over all
the lines: heights are compared line by line. -/
theorem isJointlyVerticallyTransverse_vLine_levelTangle {n : ℕ} {y h : Fin n → ℝ}
    (hy : Function.Injective y) (hh : ∀ i j, i ≠ j → 1 ≤ |h i - h j|)
    (σ : Fin n → Bool → ℤˣ) :
    (Bigon.levelTangle y h h hy hh hh σ).IsJointlyVerticallyTransverse
      fun a : Ioo (0 : ℝ) 1 => Bigon.vLine a :=
  Bigon.isJointlyVerticallyTransverse_vLine_levelTangle hy hh σ

/-- The points of a tangle over one member of a family have different heights, when the tangle
is vertically transverse to all the members at once. -/
theorem eq_of_isJointlyVerticallyTransverse {ι : Type*} (c : ι → Set S)
    (T : StatedSurfaceTangle I S) (h : T.IsJointlyVerticallyTransverse c) (k : ι)
    {p q : S × ℝ} (hp : p ∈ T.1.1) (hq : q ∈ T.1.1) (hpc : p.1 ∈ c k) (hqc : q.1 ∈ c k)
    (hpq : p.2 = q.2) : p = q := by
  obtain ⟨n, m, cl, a, σ, -, -, hk⟩ := h
  exact (hk k).2.2 p hp q hq hpc hqc hpq

end Joint

end Skein.TangleLiftSanity
