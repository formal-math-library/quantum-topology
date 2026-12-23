/-
Tests for the disoriented smoothing of a crossing of a plane diagram.
-/
import Canon.Topology.Knot.Khovanov.DisorientedSmoothing
import Canon.Lemmas.Khovanov.PlaneCrossing
import Canon.Models.TorusLegs

/-!
# Tests for `Khovanov.PlaneDiagram.IsDisorientedSmoothingAt`

* General facts: a disoriented smoothing is taken at a crossing; its two seams are two different
  points of the smoothing inside the disc; a seam may be moved along its arc; the two fringe bits
  are opposite, and they are read from the sign of the crossing; only the values of the seams and
  of the bits at `1` and `-1` are read.
* The place in the cube: the resolution of `Khovanov.PlaneDiagram.IsSmoothingAt` that is not the
  oriented one carries a disoriented smoothing, and conversely a disoriented smoothing is that
  resolution, the one with the bit `true` at a positive crossing and `false` at a negative one
  (heights `1` and `-1` when the oriented smoothing is put in height `0`).
* The smoothing is local: no component of the diagram lies inside the disc.
* Examples: every crossing of the two standard trefoil diagrams has a disoriented smoothing; at
  the right-handed trefoil the bits are `true` on the outgoing arc and `false` on the incoming
  arc, at the left-handed trefoil the other way round; each seam lies on its own arc; the
  picture at a positive crossing is the resolution of `Khovanov.PlaneDiagram.IsSmoothingAt` with
  the bit `true`, and its bits are forced.
* Non-examples: a diagram without crossings has no disoriented smoothing; there is none at a
  point that is not a crossing; the oriented smoothing of a crossing of the right-handed trefoil
  is not a disoriented smoothing; the bits cannot be chosen.
-/

namespace DisorientedSmoothingSanity

open Set Real Khovanov Khovanov.PlaneDiagram Khovanov.PlaneDiagram.CableModelsLift

/-! ### General facts -/

/-- A disoriented smoothing is taken at a crossing of the diagram. -/
theorem mem_crossings {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ}
    {f : SignType → Bool} (h : D.IsDisorientedSmoothingAt x K C m f) : x ∈ D.crossings := by
  obtain ⟨-, -, hcr, -⟩ := h
  have : x ∈ D.crossings ∩ K := by rw [hcr]; rfl
  exact this.1

/-- The two seams are points of the smoothing inside the disc, and they are different. -/
theorem seam_mem_and_ne {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)}
    {m : SignType → ℝ × ℝ} {f : SignType → Bool} (h : D.IsDisorientedSmoothingAt x K C m f) :
    m 1 ∈ C ∩ K ∧ m (-1) ∈ C ∩ K ∧ m 1 ≠ m (-1) := by
  obtain ⟨-, -, -, -, -, i, p, j, q, -, y, z, γ, hγ, hdisj, hC, -⟩ := h
  obtain ⟨t, -, ht⟩ := (hγ 1 (by simp)).2.2.2.1
  obtain ⟨u, -, hu⟩ := (hγ (-1) (by simp)).2.2.2.1
  have h1 : m 1 ∈ range (γ 1) := ⟨t, ht⟩
  have h2 : m (-1) ∈ range (γ (-1)) := ⟨u, hu⟩
  refine ⟨by rw [hC]; exact Or.inl h1, by rw [hC]; exact Or.inr h2, fun e => ?_⟩
  exact Set.disjoint_left.1 hdisj h1 (e ▸ h2)

/-- The two fringe bits are opposite: on exactly one of the two arcs the fringe points toward the
over leg. -/
theorem fringe_ne {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ}
    {f : SignType → Bool} (h : D.IsDisorientedSmoothingAt x K C m f) : f 1 ≠ f (-1) := by
  obtain ⟨-, -, -, -, -, i, p, j, q, hX, y, z, γ, hγ, -⟩ := h
  rw [(hγ 1 (by simp)).2.2.2.2, (hγ (-1) (by simp)).2.2.2.2]
  rcases crossingSign_eq_one_or_neg_one hX with hs | hs <;> rw [hs] <;> decide

/-- The fringe bits are read from the sign of the crossing: at a positive crossing the fringe
points toward the over leg on the outgoing arc and away from it on the incoming arc; at a negative
crossing it is the other way round. -/
theorem fringe_iff_hasSign {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)}
    {m : SignType → ℝ × ℝ} {f : SignType → Bool} (h : D.IsDisorientedSmoothingAt x K C m f) :
    (f 1 = true ↔ D.HasSign x 1) ∧ (f (-1) = true ↔ D.HasSign x (-1)) := by
  obtain ⟨-, -, -, -, -, i, p, j, q, hX, y, z, γ, hγ, -⟩ := h
  rw [(hγ 1 (by simp)).2.2.2.2, (hγ (-1) (by simp)).2.2.2.2]
  rw [hasSign_iff_crossingSign hX, hasSign_iff_crossingSign hX]
  rcases crossingSign_eq_one_or_neg_one hX with hs | hs <;> rw [hs] <;> decide

/-- The fringe bits cannot be chosen: two disoriented smoothings of one crossing, in any two
discs and with any seams, carry the same bits. -/
theorem fringe_unique {D : PlaneDiagram} {x : ℝ × ℝ} {K C K' C' : Set (ℝ × ℝ)}
    {m m' : SignType → ℝ × ℝ} {f f' : SignType → Bool}
    (h : D.IsDisorientedSmoothingAt x K C m f) (h' : D.IsDisorientedSmoothingAt x K' C' m' f') :
    f 1 = f' 1 ∧ f (-1) = f' (-1) := by
  have h1 := fringe_iff_hasSign h
  have h2 := fringe_iff_hasSign h'
  exact ⟨Bool.eq_iff_iff.2 (h1.1.trans h2.1.symm), Bool.eq_iff_iff.2 (h1.2.trans h2.2.symm)⟩

/-- The position of a seam is free: a seam may be moved to another point of its arc, and the
result is a different disoriented smoothing with the same picture and the same bits. -/
theorem exists_other_seam {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)}
    {m : SignType → ℝ × ℝ} {f : SignType → Bool} (h : D.IsDisorientedSmoothingAt x K C m f) :
    ∃ m', m' 1 ≠ m 1 ∧ D.IsDisorientedSmoothingAt x K C m' f := by
  obtain ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ, hγ, hdisj, hC⟩ := h
  obtain ⟨t, ht, hmt⟩ := (hγ 1 (by simp)).2.2.2.1
  have hinj := (hγ 1 (by simp)).2.2.1
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ Ioo (0 : unitInterval) 1, u ≠ t := by
    let a : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let b : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
    have ha : a ∈ Ioo (0 : unitInterval) 1 :=
      ⟨show (0 : ℝ) < 1 / 3 by norm_num, show (1 / 3 : ℝ) < 1 by norm_num⟩
    have hb : b ∈ Ioo (0 : unitInterval) 1 :=
      ⟨show (0 : ℝ) < 2 / 3 by norm_num, show (2 / 3 : ℝ) < 1 by norm_num⟩
    by_cases hat : a = t
    · refine ⟨b, hb, fun hbt => ?_⟩
      have : (a : ℝ) = b := by rw [hat, hbt]
      norm_num [a, b] at this
    · exact ⟨a, ha, hat⟩
  refine ⟨fun e => if e = 1 then γ 1 u else m e, ?_, hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z,
    γ, fun e he => ?_, hdisj, hC⟩
  · simp only [↓reduceIte]
    rw [← hmt]
    exact fun e => hne (hinj e)
  · obtain ⟨h1, h2, h3, h5, h6⟩ := hγ e he
    refine ⟨h1, h2, h3, ?_, h6⟩
    by_cases he1 : e = 1
    · subst he1
      simp only [↓reduceIte]
      exact ⟨u, hu, rfl⟩
    · simp only [he1, ↓reduceIte]
      exact h5

/-- Only the values at `1` and `-1` of the seams and of the bits are read: the values at the
third index `0` of `SignType` carry no information, and changing them changes nothing. -/
theorem iff_of_eq_on {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)}
    {m m' : SignType → ℝ × ℝ} {f f' : SignType → Bool} (hm : m' 1 = m 1 ∧ m' (-1) = m (-1))
    (hf : f' 1 = f 1 ∧ f' (-1) = f (-1)) :
    D.IsDisorientedSmoothingAt x K C m f ↔ D.IsDisorientedSmoothingAt x K C m' f' := by
  have hm' : ∀ e ∈ ({1, -1} : Set SignType), m' e = m e := by
    rintro e (rfl | rfl)
    exacts [hm.1, hm.2]
  have hf' : ∀ e ∈ ({1, -1} : Set SignType), f' e = f e := by
    rintro e (rfl | rfl)
    exacts [hf.1, hf.2]
  constructor
  · rintro ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ, hγ, hdisj, hC⟩
    refine ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ, fun e he => ?_, hdisj, hC⟩
    rw [hm' e he, hf' e he]
    exact hγ e he
  · rintro ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ, hγ, hdisj, hC⟩
    refine ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ, fun e he => ?_, hdisj, hC⟩
    rw [← hm' e he, ← hf' e he]
    exact hγ e he

/-- The resolution of `Khovanov.PlaneDiagram.IsSmoothingAt` that is not the oriented one (the bit
is `true` exactly at a positive crossing) carries a disoriented smoothing: any interior points of
its two arcs serve as seams. -/
theorem exists_of_isSmoothingAt {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)} {b : Bool}
    (h : D.IsSmoothingAt x b K C) (hb : b = true ↔ D.HasSign x 1) :
    ∃ m f, D.IsDisorientedSmoothingAt x K C m f := by
  obtain ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ, hγ, hdisj, hC⟩ := h
  have hs : (if b then 1 else -1 : SignType) * D.crossingSign i p j q = 1 := by
    rw [hasSign_iff_crossingSign hX] at hb
    rcases crossingSign_eq_one_or_neg_one hX with h1 | h1
    · rw [hb.2 h1, h1]; decide
    · have : b = false := by
        cases b
        · rfl
        · rw [hb.1 rfl] at h1; exact absurd h1 (by decide)
      rw [this, h1]; decide
  let t : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht : t ∈ Ioo (0 : unitInterval) 1 :=
    ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  refine ⟨fun e => γ e t, fun e => decide (e * D.crossingSign i p j q = 1), hK, hx, hcr, h4, hc4,
    i, p, j, q, hX, y, z, γ, fun e he => ⟨(hγ e he).1, ?_, (hγ e he).2.2, ⟨t, ht, rfl⟩, rfl⟩,
    hdisj, hC⟩
  have hu := (hγ e he).2.1
  rw [hs, one_mul] at hu
  exact hu

/-- Conversely, a disoriented smoothing is the resolution of `Khovanov.PlaneDiagram.IsSmoothingAt`
whose bit is `true` exactly at a positive crossing: the resolution `1` of a positive crossing and
the resolution `0` of a negative one, never the oriented smoothing. -/
theorem isSmoothingAt_of_isDisorientedSmoothingAt {D : PlaneDiagram} {x : ℝ × ℝ}
    {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ} {f : SignType → Bool} {b : Bool}
    (h : D.IsDisorientedSmoothingAt x K C m f) (hb : b = true ↔ D.HasSign x 1) :
    D.IsSmoothingAt x b K C := by
  obtain ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ, hγ, hdisj, hC⟩ := h
  have hs : (if b then 1 else -1 : SignType) * D.crossingSign i p j q = 1 := by
    rw [hasSign_iff_crossingSign hX] at hb
    rcases crossingSign_eq_one_or_neg_one hX with h1 | h1
    · rw [hb.2 h1, h1]; decide
    · have : b = false := by
        cases b
        · rfl
        · rw [hb.1 rfl] at h1; exact absurd h1 (by decide)
      rw [this, h1]; decide
  refine ⟨hK, hx, hcr, h4, hc4, i, p, j, q, hX, y, z, γ,
    fun e he => ⟨(hγ e he).1, ?_, (hγ e he).2.2.1⟩, hdisj, hC⟩
  rw [hs, one_mul]
  exact (hγ e he).2.1

/-- **The place of the disoriented smoothing in the cube.**  The pictures with a disoriented
smoothing are exactly the resolutions with the bit `true` at a positive crossing and with the bit
`false` at a negative crossing.  The oriented smoothing is the other resolution; with it in height
`0`, the disoriented smoothing is the term in height `1` at a positive crossing and in height `-1`
at a negative crossing. -/
theorem exists_isDisorientedSmoothingAt_iff {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)}
    {b : Bool} (hb : b = true ↔ D.HasSign x 1) :
    (∃ m f, D.IsDisorientedSmoothingAt x K C m f) ↔ D.IsSmoothingAt x b K C :=
  ⟨fun ⟨_, _, h⟩ => isSmoothingAt_of_isDisorientedSmoothingAt h hb,
    fun h => exists_of_isSmoothingAt h hb⟩

/-- Smoothing a crossing changes only the two strands that cross: no component of the diagram lies
inside the disc. -/
theorem exists_notMem_interior {D : PlaneDiagram} {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)}
    {m : SignType → ℝ × ℝ} {f : SignType → Bool} (h : D.IsDisorientedSmoothingAt x K C m f)
    (k : Fin D.n) : ∃ t, (D.toFun k t).1 ∉ interior K := by
  by_contra! hk
  obtain ⟨-, -, hcr, -, -, i, p, j, q, -, -, -, -, -, -, -, a₁, b₁, a₂, b₂, hp, hq, him, -, -, -,
    -, -, hrim⟩ := h
  have hend : ∀ (l : Fin D.n) (a : ℝ), (D.toFun l a).1 ∈ D.image ∩ frontier K → l ≠ k := by
    rintro l a ha rfl
    exact ha.2.2 (hk a)
  have hi : i ≠ k := hend i a₁ (by rw [hrim]; simp)
  have hj : j ≠ k := hend j a₂ (by rw [hrim]; simp)
  have hall : ∀ t, (D.toFun k t).1 = x := fun t => by
    have hx : (D.toFun k t).1 ∈ D.crossings ∩ K := by
      refine ⟨?_, interior_subset (hk t)⟩
      have hm : (D.toFun k t).1 ∈ D.image ∩ K :=
        ⟨mem_iUnion.2 ⟨k, t, rfl⟩, interior_subset (hk t)⟩
      rw [him] at hm
      rcases hm with ⟨s, -, hs⟩ | ⟨s, -, hs⟩
      · exact ⟨i, k, s, t, hs, rfl, fun e => hi (D.eq i k s t e).1⟩
      · exact ⟨j, k, s, t, hs, rfl, fun e => hj (D.eq j k s t e).1⟩
    rwa [hcr, mem_singleton_iff] at hx
  refine D.deriv_ne_zero k 0 ?_
  rw [show (fun t => (D.toFun k t).1) = fun _ => x from funext hall]
  exact deriv_const 0 x

/-! ### Examples: the two trefoil diagrams -/

/-- The point `(-2, 0)` is a crossing of the right-handed trefoil diagram. -/
theorem neg_two_zero_mem : ((-2 : ℝ), (0 : ℝ)) ∈ posTrefoil.crossings := by
  rw [show posTrefoil = torus (-1) (by norm_num) from rfl, torus_crossings, pts]
  simp

/-- Every crossing of the right-handed trefoil diagram has a disoriented smoothing: in the disc
`trap x`, the picture in which every crossing is resolved the non-oriented way. -/
theorem posTrefoil_exists {x : ℝ × ℝ} (hx : x ∈ posTrefoil.crossings) :
    ∃ m f, posTrefoil.IsDisorientedSmoothingAt x (trap x)
      (resol (-1) (by norm_num) posTrefoil.crossingFinset) m f := by
  refine exists_of_isSmoothingAt
    (b := decide (x ∈ posTrefoil.crossingFinset)) (torus_isSmoothingAt_resol _ _ hx) ?_
  have hs : posTrefoil.HasSign x 1 := posTrefoil_hasSign hx
  simp only [mem_crossingFinset', hx, decide_true, hs]

/-- Every crossing of the left-handed trefoil diagram has a disoriented smoothing: in the disc
`trap x`, the picture in which no crossing is resolved with the bit `true`. -/
theorem negTrefoil_exists {x : ℝ × ℝ} (hx : x ∈ negTrefoil.crossings) :
    ∃ m f, negTrefoil.IsDisorientedSmoothingAt x (trap x) (resol 1 one_ne_zero ∅) m f := by
  refine exists_of_isSmoothingAt (b := decide (x ∈ (∅ : Finset (ℝ × ℝ))))
    (torus_isSmoothingAt_resol _ _ hx) ?_
  have hs : negTrefoil.HasSign x (-1) := negTrefoil_hasSign hx
  have hn : ¬ negTrefoil.HasSign x 1 := fun h => by
    have h1 := ((torus_hasSign_iff (c := 1) one_ne_zero).1 h).2
    rw [sign_pos one_pos] at h1
    exact absurd h1 (by decide)
  simp only [Finset.notMem_empty, decide_false, Bool.false_eq_true, hn]

/-- At the right-handed trefoil, whose crossings are positive, the fringe points toward the over
leg on the outgoing arc and toward the under leg on the incoming arc, in every disoriented
smoothing. -/
theorem posTrefoil_fringe {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ}
    {f : SignType → Bool} (h : posTrefoil.IsDisorientedSmoothingAt x K C m f) :
    f 1 = true ∧ f (-1) = false := by
  have hs : posTrefoil.HasSign x 1 := posTrefoil_hasSign (mem_crossings h)
  have hf := fringe_iff_hasSign h
  have hne := fringe_ne h
  have h1 : f 1 = true := hf.1.2 hs
  refine ⟨h1, ?_⟩
  rw [h1] at hne
  cases hfe : f (-1)
  · rfl
  · exact absurd hfe.symm hne

/-- At the left-handed trefoil, whose crossings are negative, the bits are the other way round. -/
theorem negTrefoil_fringe {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ}
    {f : SignType → Bool} (h : negTrefoil.IsDisorientedSmoothingAt x K C m f) :
    f 1 = false ∧ f (-1) = true := by
  have hs : negTrefoil.HasSign x (-1) := negTrefoil_hasSign (mem_crossings h)
  have hf := fringe_iff_hasSign h
  have hne := fringe_ne h
  have h1 : f (-1) = true := hf.2.2 hs
  refine ⟨?_, h1⟩
  rw [h1] at hne
  cases hfe : f 1
  · rfl
  · exact absurd hfe hne

/-- Each seam lies on its own arc: in a disoriented smoothing of a crossing of the right-handed
trefoil with the picture of `posTrefoil_exists`, the seam `m 1` is on the arc of the model that
joins the two outgoing legs and the seam `m (-1)` on the arc that joins the two incoming legs. -/
theorem posTrefoil_seam_mem_arc {x : ℝ × ℝ} (hx : x ∈ posTrefoil.crossings)
    {m : SignType → ℝ × ℝ} {f : SignType → Bool}
    (h : posTrefoil.IsDisorientedSmoothingAt x (trap x)
      (resol (-1) (by norm_num) posTrefoil.crossingFinset) m f) :
    m 1 ∈ range (arcPath (-1) (overP (-1) x) true true) ∧
      m (-1) ∈ range (arcPath (-1) (overP (-1) x) true false) := by
  obtain ⟨-, -, -, -, -, i, p, j, q, hX, y, z, γ, hγ, -, hC, -⟩ := h
  have hc : (-1 : ℝ) ≠ 0 := by norm_num
  have hC' := resol_inter_trap hc posTrefoil.crossingFinset hx
  rw [hC] at hC'
  have hsame : sameOf (-1 : ℝ) (decide (x ∈ posTrefoil.crossingFinset)) = true := by
    simp only [mem_crossingFinset', hx, decide_true, sameOf, ↓reduceIte]
    rw [sign_neg (by norm_num : (-1 : ℝ) < 0)]
    decide
  rw [arcs, hsame] at hC'
  obtain ⟨t, -, ht⟩ := (hγ 1 (by simp)).2.2.2.1
  obtain ⟨u, -, hu⟩ := (hγ (-1) (by simp)).2.2.2.1
  exact ⟨torus_range_subset_arc hc hX true true (γ 1) (hγ 1 (by simp)).1
      (by rw [← hC']; exact subset_union_left) ⟨t, ht⟩,
    torus_range_subset_arc hc hX true false (γ (-1)) (hγ (-1) (by simp)).1
      (by rw [← hC']; exact subset_union_right) ⟨u, hu⟩⟩

/-- At some positive crossing there is a disoriented smoothing with the bit `true` on the
outgoing arc and the bit `false` on the incoming arc. -/
theorem exists_positive_fringe :
    ∃ (D : PlaneDiagram) (x : ℝ × ℝ) (K C : Set (ℝ × ℝ)) (m : SignType → ℝ × ℝ)
      (f : SignType → Bool),
      D.IsDisorientedSmoothingAt x K C m f ∧ D.HasSign x 1 ∧ f 1 = true ∧ f (-1) = false := by
  obtain ⟨m, f, h⟩ := posTrefoil_exists neg_two_zero_mem
  exact ⟨_, _, _, _, m, f, h, posTrefoil_hasSign neg_two_zero_mem, posTrefoil_fringe h⟩

/-- There is a disoriented smoothing whose two bits are forced: no other bits fit the same
crossing, disc, picture and seams. -/
theorem exists_fringe_forced :
    ∃ (D : PlaneDiagram) (x : ℝ × ℝ) (K C : Set (ℝ × ℝ)) (m : SignType → ℝ × ℝ)
      (f : SignType → Bool), D.IsDisorientedSmoothingAt x K C m f ∧
        ∀ f', D.IsDisorientedSmoothingAt x K C m f' → f' 1 = f 1 ∧ f' (-1) = f (-1) := by
  obtain ⟨m, f, h⟩ := posTrefoil_exists neg_two_zero_mem
  exact ⟨_, _, _, _, m, f, h, fun f' h' => fringe_unique h' h⟩

/-- There is a disoriented smoothing of a positive crossing whose picture is the resolution of
`Khovanov.PlaneDiagram.IsSmoothingAt` with the bit `true`. -/
theorem exists_isSmoothingAt_true :
    ∃ (D : PlaneDiagram) (x : ℝ × ℝ) (K C : Set (ℝ × ℝ)) (m : SignType → ℝ × ℝ)
      (f : SignType → Bool),
      D.IsDisorientedSmoothingAt x K C m f ∧ D.HasSign x 1 ∧ D.IsSmoothingAt x true K C := by
  obtain ⟨m, f, h⟩ := posTrefoil_exists neg_two_zero_mem
  refine ⟨_, _, _, _, m, f, h, posTrefoil_hasSign neg_two_zero_mem, ?_⟩
  have h' := torus_isSmoothingAt_resol (c := -1) (by norm_num) posTrefoil.crossingFinset
    neg_two_zero_mem
  rwa [show decide (((-2 : ℝ), (0 : ℝ)) ∈ posTrefoil.crossingFinset) = true by
    simp only [mem_crossingFinset', neg_two_zero_mem, decide_true]] at h'

/-- There is a disoriented smoothing in which the seam `m 1` is joined, inside the picture in the
disc, to the point where the outgoing over leg leaves the disc. -/
theorem exists_seam_joinedIn :
    ∃ (D : PlaneDiagram) (x : ℝ × ℝ) (K C : Set (ℝ × ℝ)) (m : SignType → ℝ × ℝ)
      (f : SignType → Bool), D.IsDisorientedSmoothingAt x K C m f ∧
        ∃ i p j q y, D.IsCrossing x i p j q ∧ D.LegExit K i p 1 y ∧ JoinedIn (C ∩ K) y (m 1) := by
  obtain ⟨m, f, h⟩ := posTrefoil_exists neg_two_zero_mem
  refine ⟨_, _, _, _, m, f, h, ?_⟩
  obtain ⟨-, -, -, -, -, i, p, j, q, hX, y, z, γ, hγ, -, hC, -⟩ := h
  obtain ⟨t, -, ht⟩ := (hγ 1 (by simp)).2.2.2.1
  refine ⟨i, p, j, q, y 1, hX, (hγ 1 (by simp)).1, ?_⟩
  have hI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩)
  have hj : JoinedIn (range (γ 1)) (y 1) (m 1) :=
    (isPathConnected_range (γ 1).continuous).joinedIn _ ⟨0, (γ 1).source⟩ _ ⟨t, ht⟩
  exact hj.mono (by rw [hC]; exact subset_union_left)

/-! ### Non-examples -/

/-- A diagram without crossings, such as the round circle, has no disoriented smoothing. -/
theorem roundDiagram_not {x : ℝ × ℝ} {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ}
    {f : SignType → Bool} : ¬ CableModels.roundDiagram.IsDisorientedSmoothingAt x K C m f := by
  intro h
  have := mem_crossings h
  rw [CableModels.roundDiagram_crossings] at this
  exact this

/-- There is no disoriented smoothing at the origin, which is not a crossing of the trefoil
diagram. -/
theorem posTrefoil_not_at_origin {K C : Set (ℝ × ℝ)} {m : SignType → ℝ × ℝ}
    {f : SignType → Bool} : ¬ posTrefoil.IsDisorientedSmoothingAt (0, 0) K C m f := by
  intro h
  have h1 := mem_crossings h
  rw [show posTrefoil = torus (-1) (by norm_num) from rfl, torus_crossings, pts] at h1
  simp only [mem_insert_iff, Prod.mk.injEq, mem_singleton_iff] at h1
  rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> norm_num at h1

/-- The oriented smoothing is not a disoriented smoothing: at a crossing of the right-handed
trefoil, the picture in which the crossing is resolved the oriented way joins each outgoing leg to
an incoming leg, so it carries no disoriented smoothing whatever the seams and the bits. -/
theorem posTrefoil_not_oriented {x : ℝ × ℝ} (hx : x ∈ posTrefoil.crossings)
    {m : SignType → ℝ × ℝ} {f : SignType → Bool} :
    ¬ posTrefoil.IsDisorientedSmoothingAt x (trap x) (resol (-1) (by norm_num) ∅) m f := by
  intro h
  obtain ⟨-, -, -, -, -, i, p, j, q, hX, y, z, γ, hγ, -, hC, -⟩ := h
  have hc : (-1 : ℝ) ≠ 0 := by norm_num
  obtain ⟨h0, -, -⟩ := overP_spec hc hx
  obtain ⟨hy, hz⟩ := torus_legExit_eq hc hX true (hγ 1 (by simp)).1 (hγ 1 (by simp)).2.1
  have hC' := resol_inter_trap hc ∅ hx
  rw [hC] at hC'
  have hsame : sameOf (-1 : ℝ) (decide (x ∈ (∅ : Finset (ℝ × ℝ)))) = false := by
    simp only [Finset.notMem_empty, decide_false, sameOf, Bool.false_eq_true, ↓reduceIte]
    rw [sign_neg (by norm_num : (-1 : ℝ) < 0)]
    decide
  rw [arcs, hsame] at hC'
  have hA : y 1 ∈ range (arcPath (-1) (overP (-1) x) false true) :=
    ⟨0, by rw [Path.source, hy]⟩
  have hB : z 1 ∈ range (arcPath (-1) (overP (-1) x) false false) :=
    ⟨1, by rw [Path.target, hz]; rfl⟩
  have hpre : IsPreconnected (range (γ 1)) := isPreconnected_range (γ 1).continuous
  obtain ⟨P, -, hPA, hPB⟩ := isPreconnected_closed_iff.1 hpre _ _
    (isCompact_range (arcPath (-1) (overP (-1) x) false true).continuous).isClosed
    (isCompact_range (arcPath (-1) (overP (-1) x) false false).continuous).isClosed
    (by rw [← hC']; exact subset_union_left) ⟨y 1, ⟨0, (γ 1).source⟩, hA⟩
    ⟨z 1, ⟨1, (γ 1).target⟩, hB⟩
  exact Set.disjoint_left.1 (arc_disjoint h0 false) hPA hPB

end DisorientedSmoothingSanity
