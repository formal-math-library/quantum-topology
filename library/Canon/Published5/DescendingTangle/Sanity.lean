/-
Tests for descending tangle diagrams.
-/
import Canon.Lemmas.Published5.Strands
import Canon.Published5.DescendingTangle

/-!
# Tests for descending tangle diagrams

## Examples over the unit disc

* `isDescendingListing_arch_chord`: two arcs with two crossings, of which the first lies higher.
* `isDescendingOver_arch_chord`: these two arcs, with the base point of the higher one first.
* `isDescendingListing_loop`: an arc with one crossing with itself.
* `isDescendingOver_loop`: this arc, traversed from its higher end.
* `isDescendingOver_ring`, `isDescendingOver_chord_ring`: a circle, alone and below an arc.
* `isDescendingOver_elim0`: the empty tangle.

## Non-examples

* `not_isDescendingListing_chord_arch`: the two arcs in the other order.
* `not_isDescendingOver_chord_arch`: their base points in the other order.
* `not_isDescendingListing_loop`: the arc with its crossing changed.
* `not_isDescendingOver_loop`: the arc with one crossing, traversed from its lower end.
* `not_isDescendingOver_clasp`: two arcs that are hooked into each other.
* `not_isDescendingOver_half`: an arc that ends in the middle of the disc.

## Properties

* `IsDescendingListing.isCompact_image`: the strands are compact.
* `IsDescendingListing.exists_equiv`: the strands are determined by the tangle up to their order.
* `IsDescendingOver.ncard_eq`: so is the number of closed strands.
* `isDescendingListing_link_iff`: for a link with a plane diagram, the way along its components is
  descending exactly when each crossing of the diagram is met first as an overcrossing.
-/

namespace Published5

open Metric Set Diagram
open scoped Manifold

variable {L : Set (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {n m : ℕ}
  {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {γ' : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
  {b : Fin n → EuclideanSpace ℝ (Fin 3)} {b' : Fin m → EuclideanSpace ℝ (Fin 3)}

/-- Curves that have all the properties of a listing but that their points make up `L` are a listing
of the set of their points. -/
theorem isDescendingListing_iUnion (continuousOn : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (eq_of_eq : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ j t →
      i = j ∧ (s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0))
    (mem_ball : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, vertProj (γ i s) ∈ ball c r)
    (ends : ∀ i, (γ i 0 ≠ γ i 1 ∧ vertProj (γ i 0) ∈ sphere c r ∧ vertProj (γ i 1) ∈ sphere c r) ∨
      (γ i 0 = γ i 1 ∧ vertProj (γ i 0) ∈ ball c r))
    (descending : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, i < j ∨ i = j ∧ s < t →
      vertProj (γ i s) = vertProj (γ j t) → γ i s ≠ γ j t → γ j t 2 < γ i s 2) :
    IsDescendingListing (⋃ i, γ i '' Icc 0 1) c r γ where
  continuousOn := continuousOn
  iUnion_image := by
    refine (sep_eq_self_iff_mem_true.2 fun p hp => ?_).symm
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · rcases ends i with h | h
      · exact sphere_subset_closedBall h.2.1
      · exact ball_subset_closedBall h.2
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · rcases ends i with h | h
      · exact sphere_subset_closedBall h.2.2
      · exact ball_subset_closedBall (h.1 ▸ h.2)
    · exact ball_subset_closedBall (mem_ball i s ⟨h0, h1⟩)
  eq_of_eq := eq_of_eq
  mem_ball := mem_ball
  ends := ends
  descending := descending

/-- A single curve is a listing of the set of its points. -/
theorem isDescendingListing_single {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (continuousOn : ContinuousOn γ (Icc 0 1))
    (eq_of_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t →
      s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0)
    (mem_ball : ∀ s ∈ Ioo (0 : ℝ) 1, vertProj (γ s) ∈ ball c r)
    (ends : (γ 0 ≠ γ 1 ∧ vertProj (γ 0) ∈ sphere c r ∧ vertProj (γ 1) ∈ sphere c r) ∨
      (γ 0 = γ 1 ∧ vertProj (γ 0) ∈ ball c r))
    (descending : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t →
      vertProj (γ s) = vertProj (γ t) → γ s ≠ γ t → γ t 2 < γ s 2) :
    IsDescendingListing (γ '' Icc 0 1) c r fun _ : Fin 1 => γ := by
  have h := isDescendingListing_iUnion (γ := fun _ : Fin 1 => γ) (fun _ => continuousOn)
    (fun i j s hs t ht h => ⟨Subsingleton.elim i j, eq_of_eq s hs t ht h⟩) (fun _ => mem_ball)
    (fun _ => ends) fun i j s hs t ht h => descending s hs t ht
      (h.resolve_left (Subsingleton.elim i j ▸ lt_irrefl j)).2
  rwa [iUnion_const] at h

/-- Value. The arch at the height `0` and the chord at the height `-1`, in this order, have a
descending diagram: at both crossings the arch passes over the chord. -/
theorem isDescendingListing_arch_chord :
    IsDescendingListing (arch 0 '' Icc 0 1 ∪ chord (-1) '' Icc 0 1) 0 1 ![arch 0, chord (-1)] := by
  have h0 : (⋃ i, (![arch 0, chord (-1)] : Fin 2 → ℝ → _) i '' Icc 0 1) =
      arch 0 '' Icc 0 1 ∪ chord (-1) '' Icc 0 1 := by
    ext p
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
    rfl
  have hx : ∀ {s t : ℝ}, 4 * (2 * s - 1) / 5 = 4 * (2 * t - 1) / 5 → s = t := fun h => by linarith
  have hy : ∀ {s t : ℝ}, 2 * s - 1 = 2 * t - 1 → s = t := fun h => by linarith
  rw [← h0]
  refine isDescendingListing_iUnion ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact (continuous_arch continuous_const).continuousOn
    · exact (continuous_chord _).continuousOn
  · intro i j s _ t _ hst
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, Or.inl (hx (congrArg (fun p => p 0) hst))⟩
    · have h1 : (0 : ℝ) = -1 := congrArg (fun p => p 2) hst
      norm_num at h1
    · have h1 : (-1 : ℝ) = 0 := congrArg (fun p => p 2) hst
      norm_num at h1
    · exact ⟨rfl, Or.inl (hy (congrArg (fun p => p 0) hst))⟩
  · intro i s hs
    fin_cases i
    · exact arch_mem_ball _ hs
    · exact chord_mem_ball _ hs
  · intro i
    left
    rw [mem_sphere_iff_sq_add_sq, mem_sphere_iff_sq_add_sq]
    fin_cases i
    · refine ⟨fun h => zero_ne_one (hx (congrArg (fun p => p 0) h)), ?_, ?_⟩
      · change (4 * (2 * (0 : ℝ) - 1) / 5) ^ 2 + ((4 * (2 * (0 : ℝ) - 1) ^ 2 - 1) / 5) ^ 2 = 1
        norm_num
      · change (4 * (2 * (1 : ℝ) - 1) / 5) ^ 2 + ((4 * (2 * (1 : ℝ) - 1) ^ 2 - 1) / 5) ^ 2 = 1
        norm_num
    · refine ⟨fun h => zero_ne_one (hy (congrArg (fun p => p 0) h)), ?_, ?_⟩
      · change (2 * (0 : ℝ) - 1) ^ 2 + (0 : ℝ) ^ 2 = 1
        norm_num
      · change (2 * (1 : ℝ) - 1) ^ 2 + (0 : ℝ) ^ 2 = 1
        norm_num
  · intro i j s _ t _ hij hp _
    fin_cases i <;> fin_cases j
    · exact absurd (hx (congrArg (fun p => p 0) hp)) (by simpa using hij : s < t).ne
    · exact neg_one_lt_zero
    · simp at hij
    · exact absurd (hy (congrArg (fun p => p 0) hp)) (by simpa using hij : s < t).ne

/-- Non-example. In the other order the diagram of the arch and the chord is not descending. -/
theorem not_isDescendingListing_chord_arch : ¬ IsDescendingListing
    (arch 0 '' Icc 0 1 ∪ chord (-1) '' Icc 0 1) 0 1 ![chord (-1), arch 0] := fun h => by
  have h1 := h.descending 0 1 (7 / 10) (by norm_num) (3 / 4) (by norm_num) (Or.inl zero_lt_one)
    (by ext i; fin_cases i <;> norm_num [vertProj, arch, chord])
    (fun h1 => by have h2 : (-1 : ℝ) = 0 := congrArg (fun p => p 2) h1; norm_num at h2)
  have h2 : (0 : ℝ) < -1 := h1
  norm_num at h2

/-- Value. The strand with one crossing, at the height `-t`, has a descending diagram. -/
theorem isDescendingListing_loop :
    IsDescendingListing (loop (-id) '' Icc 0 1) 0 1 fun _ : Fin 1 => loop (-id) := by
  have h1 : ∀ {s t : ℝ}, loop (-id) s = loop (-id) t → s = t := fun h =>
    neg_injective (congrArg (fun p => p 2) h)
  refine isDescendingListing_single (continuous_loop continuous_id.neg).continuousOn
    (fun s _ t _ h => Or.inl (h1 h)) (fun s hs => loop_mem_ball _ hs)
    (Or.inl ⟨fun h => zero_ne_one (h1 h), ?_, ?_⟩) fun s _ t _ hst _ _ => neg_lt_neg hst
  · rw [mem_sphere_iff_sq_add_sq]
    norm_num [vertProj, loop]
  · rw [mem_sphere_iff_sq_add_sq]
    norm_num [vertProj, loop]

/-- Non-example. At the height `t` the strand passes its crossing first as an undercrossing. -/
theorem not_isDescendingListing_loop :
    ¬ IsDescendingListing (loop id '' Icc 0 1) 0 1 fun _ : Fin 1 => loop id := fun h => by
  have h1 := h.descending 0 0 (1 / 4) (by norm_num) (3 / 4) (by norm_num)
    (Or.inr ⟨rfl, by norm_num⟩) (by ext i; fin_cases i <;> norm_num [vertProj, loop])
    (fun h1 => by have h2 : (1 / 4 : ℝ) = 3 / 4 := congrArg (fun p => p 2) h1; norm_num at h2)
  have h2 : (3 / 4 : ℝ) < 1 / 4 := h1
  norm_num at h2

/-- Value. The strand with one crossing, at the height `-t`, is descending from its higher end. -/
theorem isDescendingOver_loop :
    IsDescendingOver (loop (-id) '' Icc 0 1) 0 1 fun _ : Fin 1 => loop (-id) 0 :=
  ⟨_, isDescendingListing_loop, fun _ => rfl⟩

/-- Non-example. From its lower end this strand passes its crossing first as an undercrossing. -/
theorem not_isDescendingOver_loop :
    ¬ IsDescendingOver (loop (-id) '' Icc 0 1) 0 1 fun _ : Fin 1 => loop (-id) 1 := by
  rintro ⟨γ, h, hb⟩
  have h1 : ∀ p ∈ loop (-id) '' Icc 0 1, p = loop (-id) (-p 2) := by
    rintro _ ⟨t, -, rfl⟩
    exact congrArg _ (neg_neg t).symm
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, γ 0 s ∈ loop (-id) '' Icc 0 1 := fun s hs =>
    (h.iUnion_image.subset (mem_iUnion.2 ⟨0, s, hs, rfl⟩)).1
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, γ 0 s = loop (-id) t := fun t ht => by
    obtain ⟨i, s, hs, h3⟩ := mem_iUnion.1 (h.iUnion_image.superset ⟨⟨t, ht, rfl⟩,
      mem_closedBall_of_mem_ball (continuous_loop continuous_id.neg) (fun _ => loop_mem_ball _) ht⟩)
    exact ⟨s, hs, Subsingleton.elim i 0 ▸ h3⟩
  have h4 : γ 0 0 ≠ γ 0 1 := by
    refine ((h.ends 0).resolve_right fun h4 => ?_).1
    rw [hb, mem_ball_iff_sq_add_sq] at h4
    norm_num [vertProj, loop] at h4
  have h5 : ContinuousOn (fun s => γ 0 s 2) (Icc 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn (h.continuousOn 0)
  have h6 : InjOn (fun s => γ 0 s 2) (Icc 0 1) := fun s hs t ht hst => by
    have h6 : γ 0 s = γ 0 t := by
      rw [h1 _ (h2 s hs), h1 _ (h2 t ht)]
      exact congrArg (fun x => loop (-id) (-x)) hst
    rcases (h.eq_of_eq 0 0 s hs t ht h6).2 with h7 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h7
    · exact absurd h6 h4
    · exact absurd h6.symm h4
  have h7 : StrictMonoOn (fun s => γ 0 s 2) (Icc 0 1) := by
    refine h5.strictMonoOn_of_injOn_Icc zero_le_one ?_ h6
    obtain ⟨t, ht, h7⟩ := h2 1 (right_mem_Icc.2 zero_le_one)
    rw [hb, ← h7]
    exact neg_le_neg ht.2
  obtain ⟨s, hs, hs'⟩ := h3 (1 / 4) (by norm_num)
  obtain ⟨t, ht, ht'⟩ := h3 (3 / 4) (by norm_num)
  have h8 : t < s := (h7.lt_iff_lt ht hs).1 (by
    rw [hs', ht']
    change (-(3 / 4) : ℝ) < -(1 / 4)
    norm_num)
  have h9 := h.descending 0 0 t ht s hs (Or.inr ⟨rfl, h8⟩)
    (by rw [hs', ht']; ext i; fin_cases i <;> norm_num [vertProj, loop])
    (fun h9 => h8.ne (h6 ht hs (congrArg (fun p => p 2) h9)))
  exact h9.not_gt (h7 ht hs h8)

/-- Value. A circle over the open disc is descending from each of its points. -/
theorem isDescendingOver_ring :
    IsDescendingOver (ring '' Icc 0 1) 0 1 fun _ : Fin 1 => ring 0 :=
  ⟨fun _ => ring, isDescendingListing_single continuous_ring.continuousOn
    (fun _ hs _ ht h => eq_or_of_vertProj_ring_eq hs ht (congrArg vertProj h))
    (fun s _ => ring_mem_ball s) (Or.inr ⟨ring_zero_eq_one, ring_mem_ball 0⟩)
    fun _ hs _ ht _ h hne => absurd (ring_eq_of_vertProj_eq hs ht h) hne, fun _ => rfl⟩

/-- Value. An arc that passes above a circle, with the base point of the arc before that of the
circle. -/
theorem isDescendingOver_chord_ring :
    IsDescendingOver (chord 1 '' Icc 0 1 ∪ ring '' Icc 0 1) 0 1 ![chord 1 0, ring 0] := by
  have h0 : (⋃ i, (![chord 1, ring] : Fin 2 → ℝ → _) i '' Icc 0 1) =
      chord 1 '' Icc 0 1 ∪ ring '' Icc 0 1 := by
    ext p
    simp only [mem_iUnion, Fin.exists_fin_two, mem_union]
    rfl
  have h1 : ∀ {s t : ℝ}, vertProj (chord 1 s) = vertProj (chord 1 t) → s = t := fun {s t} h => by
    have h2 : 2 * s - 1 = 2 * t - 1 := congrArg (fun p => p 0) h
    linarith
  refine ⟨![chord 1, ring], h0 ▸ isDescendingListing_iUnion ?_ ?_ ?_ ?_ ?_,
    fun i => by fin_cases i <;> rfl⟩
  · intro i
    fin_cases i
    · exact (continuous_chord _).continuousOn
    · exact continuous_ring.continuousOn
  · intro i j s hs t ht hst
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, Or.inl (h1 (congrArg vertProj hst))⟩
    · exact absurd (congrArg (fun p => p 2) hst : (1 : ℝ) = 0) one_ne_zero
    · exact absurd (congrArg (fun p => p 2) hst : (0 : ℝ) = 1) zero_ne_one
    · exact ⟨rfl, eq_or_of_vertProj_ring_eq hs ht (congrArg vertProj hst)⟩
  · intro i s hs
    fin_cases i
    · exact chord_mem_ball _ hs
    · exact ring_mem_ball s
  · intro i
    fin_cases i
    · refine Or.inl ⟨fun h => zero_ne_one (h1 (congrArg vertProj h)), ?_⟩
      rw [mem_sphere_iff_sq_add_sq, mem_sphere_iff_sq_add_sq]
      constructor <;> norm_num [vertProj, chord]
    · exact Or.inr ⟨ring_zero_eq_one, ring_mem_ball 0⟩
  · intro i j s hs t ht hij hp hne
    fin_cases i <;> fin_cases j
    · exact absurd (congrArg (chord 1) (h1 hp)) hne
    · exact zero_lt_one
    · simp at hij
    · exact absurd (ring_eq_of_vertProj_eq hs ht hp) hne

/-- Value. When no point of `L` lies over the disc, the diagram is empty, and it is descending. -/
theorem isDescendingOver_elim0 (h : ∀ p ∈ L, vertProj p ∉ closedBall c r) :
    IsDescendingOver L c r (finZeroElim : Fin 0 → EuclideanSpace ℝ (Fin 3)) :=
  ⟨finZeroElim, ⟨finZeroElim, (iUnion_of_empty _).trans (sep_eq_empty_iff_mem_false.2 h).symm,
    finZeroElim, finZeroElim, finZeroElim, finZeroElim⟩, finZeroElim⟩

namespace IsDescendingListing

/-- A strand is a compact set. -/
theorem isCompact_image (h : IsDescendingListing L c r γ) (i : Fin n) :
    IsCompact (γ i '' Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn (h.continuousOn i)

/-- A connected part of `L` over the disc lies on one strand. -/
theorem exists_subset_image (h : IsDescendingListing L c r γ) {A : Set (EuclideanSpace ℝ (Fin 3))}
    (hA : IsConnected A) (hL : A ⊆ {p ∈ L | vertProj p ∈ closedBall c r}) :
    ∃ i, A ⊆ γ i '' Icc 0 1 := by
  rw [← h.iUnion_image] at hL
  obtain ⟨x, hx⟩ := hA.1
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hL hx)
  refine ⟨i, ?_⟩
  have h1 : IsClosed (⋃ j : {j // j ≠ i}, γ j '' Icc 0 1) :=
    isClosed_iUnion_of_finite fun j => (h.isCompact_image j).isClosed
  have h2 : A ⊆ γ i '' Icc 0 1 ∪ ⋃ j : {j // j ≠ i}, γ j '' Icc 0 1 := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hL hy)
    by_cases hij : j = i
    · exact Or.inl (hij ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hij⟩, hj⟩)
  have h3 : ∀ y, y ∈ γ i '' Icc 0 1 → y ∉ ⋃ j : {j // j ≠ i}, γ j '' Icc 0 1 := by
    rintro _ ⟨s, hs, rfl⟩ h4
    obtain ⟨j, t, ht, htx⟩ := mem_iUnion.1 h4
    exact j.2 (h.eq_of_eq _ _ t ht s hs htx).1
  exact ((isPreconnected_iff_subset_of_disjoint_closed.1 hA.2) _ _ (h.isCompact_image i).isClosed
    h1 h2 (eq_empty_of_forall_notMem fun y hy => h3 y hy.2.1 hy.2.2)).resolve_right
      fun h4 => h3 x hi (h4 hx)

/-- A strand with a point over the rim of the disc is an arc, and the point is one of its ends. -/
theorem of_mem_sphere (h : IsDescendingListing L c r γ) {i : Fin n} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : vertProj (γ i s) ∈ sphere c r) : γ i 0 ≠ γ i 1 ∧ (s = 0 ∨ s = 1) := by
  have h1 : s = 0 ∨ s = 1 := by
    by_contra! h2
    exact (Metric.mem_ball.1 (h.mem_ball i s ⟨hs.1.lt_of_ne h2.1.symm, hs.2.lt_of_ne h2.2⟩)).ne hr
  refine ⟨fun h2 => ?_, h1⟩
  rcases h.ends i with h3 | h3
  · exact h3.1 h2
  · rcases h1 with rfl | rfl
    · exact (Metric.mem_ball.1 h3.2).ne hr
    · exact (Metric.mem_ball.1 (h2 ▸ h3.2)).ne hr

/-- A strand is closed when none of its points lies over the rim of the disc. -/
theorem eq_iff_forall_notMem_sphere (h : IsDescendingListing L c r γ) (i : Fin n) :
    γ i 0 = γ i 1 ↔ ∀ p ∈ γ i '' Icc 0 1, vertProj p ∉ sphere c r := by
  refine ⟨?_, fun h1 => ?_⟩
  · rintro h1 _ ⟨s, hs, rfl⟩ h2
    exact (h.of_mem_sphere hs h2).1 h1
  · exact (h.ends i).elim (fun h2 => absurd h2.2.1 (h1 _ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩))
      fun h2 => h2.1

/-- A strand is closed when it starts over the open disc. -/
theorem eq_iff_mem_ball (h : IsDescendingListing L c r γ) (i : Fin n) :
    γ i 0 = γ i 1 ↔ vertProj (γ i 0) ∈ ball c r := by
  rcases h.ends i with h1 | h1
  · exact iff_of_false h1.1 fun h2 => (Metric.mem_ball.1 h2).ne h1.2.1
  · exact iff_of_true h1.1 h1.2

/-- Property. The strands of a tangle are determined by it up to their order: two listings have the
same strands. -/
theorem exists_equiv (h : IsDescendingListing L c r γ) (h' : IsDescendingListing L c r γ') :
    ∃ e : Fin n ≃ Fin m, ∀ i, γ i '' Icc 0 1 = γ' (e i) '' Icc 0 1 := by
  have key : ∀ {n m : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
      {γ' : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}, IsDescendingListing L c r γ →
      IsDescendingListing L c r γ' → ∀ i, ∃ j, γ i '' Icc 0 1 ⊆ γ' j '' Icc 0 1 :=
    fun h h' i => h'.exists_subset_image
      ((isConnected_Icc zero_le_one).image _ (h.continuousOn i))
      ((subset_iUnion _ i).trans h.iUnion_image.subset)
  have inj : ∀ {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}, IsDescendingListing L c r γ →
      ∀ {i j}, γ i '' Icc 0 1 ⊆ γ j '' Icc 0 1 → i = j := fun h i j hij => by
    obtain ⟨t, ht, h1⟩ := hij ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    exact (h.eq_of_eq _ _ 0 (left_mem_Icc.2 zero_le_one) t ht h1.symm).1
  choose σ hσ using key h h'
  choose τ hτ using key h' h
  have h1 : ∀ i, τ (σ i) = i := fun i => (inj h ((hσ i).trans (hτ _))).symm
  have h2 : ∀ j, σ (τ j) = j := fun j => (inj h' ((hτ j).trans (hσ _))).symm
  refine ⟨⟨σ, τ, h1, h2⟩, fun i => (hσ i).antisymm ?_⟩
  have h3 := hτ (σ i)
  rwa [h1] at h3

/-- Property. Of two points over the same point of the disc, the higher one is passed first. -/
theorem lt_or_eq_and_lt (h : IsDescendingListing L c r γ) {i j : Fin n} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hp : vertProj (γ i s) = vertProj (γ j t))
    (hlt : γ j t 2 < γ i s 2) : i < j ∨ i = j ∧ s < t := by
  by_contra! h1
  have h2 : γ j t ≠ γ i s := fun h2 => hlt.ne (congrArg (fun p => p 2) h2)
  have h3 : j < i ∨ j = i ∧ t < s := by
    rcases h1.1.lt_or_eq with h3 | h3
    · exact Or.inl h3
    · exact Or.inr ⟨h3, (h1.2 h3.symm).lt_of_ne fun h4 => h2 (by rw [h3, h4])⟩
  exact hlt.not_gt (h.descending j i t ht s hs h3 hp.symm h2)

/-- Of three points of one strand over the rim of the disc, two are equal. -/
theorem eq_or_eq_or_eq (h : IsDescendingListing L c r γ) {i : Fin n}
    {p q w : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ γ i '' Icc 0 1) (hq : q ∈ γ i '' Icc 0 1)
    (hw : w ∈ γ i '' Icc 0 1) (hp' : vertProj p ∈ sphere c r) (hq' : vertProj q ∈ sphere c r)
    (hw' : vertProj w ∈ sphere c r) : p = q ∨ q = w ∨ p = w := by
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨t, ht, rfl⟩ := hq
  obtain ⟨u, hu, rfl⟩ := hw
  rcases (h.of_mem_sphere hs hp').2 with rfl | rfl <;>
    rcases (h.of_mem_sphere ht hq').2 with rfl | rfl <;>
    rcases (h.of_mem_sphere hu hw').2 with rfl | rfl <;> simp

end IsDescendingListing

/-- Property. The number of closed strands is determined by the tangle; it is the number of base
points over the open disc. -/
theorem IsDescendingOver.ncard_eq (h : IsDescendingOver L c r b) (h' : IsDescendingOver L c r b') :
    {i | vertProj (b i) ∈ ball c r}.ncard = {i | vertProj (b' i) ∈ ball c r}.ncard := by
  obtain ⟨γ, h, hb⟩ := h
  obtain ⟨γ', h', hb'⟩ := h'
  obtain ⟨e, he⟩ := h.exists_equiv h'
  simp only [← hb, ← hb', ← h.eq_iff_mem_ball, ← h'.eq_iff_mem_ball]
  refine Set.ncard_congr (fun i _ => e i) (fun i hi => ?_) (fun i j _ _ hij => e.injective hij)
    fun j hj => ⟨e.symm j, ?_, e.apply_symm_apply j⟩
  · exact (h'.eq_iff_forall_notMem_sphere _).2 (he i ▸ (h.eq_iff_forall_notMem_sphere i).1 hi)
  · refine (h.eq_iff_forall_notMem_sphere _).2 ?_
    rw [he, e.apply_symm_apply]
    exact (h'.eq_iff_forall_notMem_sphere j).1 hj

/-- Value. The arch lies above the chord, and its base point comes first: the diagram of the two is
descending. -/
theorem isDescendingOver_arch_chord :
    IsDescendingOver (arch 0 '' Icc 0 1 ∪ chord (-1) '' Icc 0 1) 0 1 ![arch 0 0, chord (-1) 0] :=
  ⟨_, isDescendingListing_arch_chord, fun i => by fin_cases i <;> rfl⟩

/-- Non-example. When the base point of the chord comes first, the chord is run through before the
arch that lies above it, and the diagram is not descending. -/
theorem not_isDescendingOver_chord_arch : ¬ IsDescendingOver
    (arch 0 '' Icc 0 1 ∪ chord (-1) '' Icc 0 1) 0 1 ![chord (-1) 0, arch 0 0] := by
  rintro ⟨γ, h, hb⟩
  have hf : Continuous (arch 0) := continuous_arch continuous_const
  obtain ⟨i, hi⟩ := h.exists_subset_image
    ((isConnected_Icc zero_le_one).image _ (continuous_chord (-1)).continuousOn) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨Or.inr ⟨t, ht, rfl⟩,
        mem_closedBall_of_mem_ball (continuous_chord (-1)) (fun _ => chord_mem_ball (-1)) ht⟩)
  obtain ⟨j, hj⟩ := h.exists_subset_image
    ((isConnected_Icc zero_le_one).image _ hf.continuousOn) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨Or.inl ⟨t, ht, rfl⟩, mem_closedBall_of_mem_ball hf (fun _ => arch_mem_ball _) ht⟩)
  obtain ⟨s, hs, hs'⟩ := hi ⟨0, by norm_num, rfl⟩
  obtain ⟨t, ht, ht'⟩ := hj ⟨0, by norm_num, rfl⟩
  obtain ⟨u, hu, hu'⟩ := hi ⟨7 / 10, by norm_num, rfl⟩
  obtain ⟨v, hv, hv'⟩ := hj ⟨3 / 4, by norm_num, rfl⟩
  obtain rfl : i = 0 := (h.eq_of_eq i 0 s hs 0 (by norm_num) (hs'.trans (hb 0).symm)).1
  obtain rfl : j = 1 := (h.eq_of_eq j 1 t ht 0 (by norm_num) (ht'.trans (hb 1).symm)).1
  have h1 := h.lt_or_eq_and_lt hv hu
    (by rw [hu', hv']; ext i; fin_cases i <;> norm_num [vertProj, arch, chord])
    (by rw [hu', hv']; exact neg_one_lt_zero)
  simp at h1

/-- Non-example. Two arcs that are hooked into each other, so that each of them passes over the
other at one crossing, have no descending diagram. -/
theorem not_isDescendingOver_clasp (b : Fin n → EuclideanSpace ℝ (Fin 3)) : ¬ IsDescendingOver
    (chord 0 '' Icc 0 1 ∪ arch (fun t => t - 1 / 2) '' Icc 0 1) 0 1 b := by
  rintro ⟨γ, h, -⟩
  have hf : Continuous (arch fun t => t - 1 / 2) := continuous_arch (by fun_prop)
  obtain ⟨i, hi⟩ := h.exists_subset_image
    ((isConnected_Icc zero_le_one).image _ (continuous_chord 0).continuousOn) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨Or.inl ⟨t, ht, rfl⟩,
        mem_closedBall_of_mem_ball (continuous_chord 0) (fun _ => chord_mem_ball 0) ht⟩)
  obtain ⟨j, hj⟩ := h.exists_subset_image
    ((isConnected_Icc zero_le_one).image _ hf.continuousOn) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨Or.inr ⟨t, ht, rfl⟩, mem_closedBall_of_mem_ball hf (fun _ => arch_mem_ball _) ht⟩)
  obtain ⟨s, hs, hs'⟩ := hi ⟨3 / 10, by norm_num, rfl⟩
  obtain ⟨t, ht, ht'⟩ := hj ⟨1 / 4, by norm_num, rfl⟩
  obtain ⟨u, hu, hu'⟩ := hi ⟨7 / 10, by norm_num, rfl⟩
  obtain ⟨v, hv, hv'⟩ := hj ⟨3 / 4, by norm_num, rfl⟩
  have h1 := h.lt_or_eq_and_lt hs ht
    (by rw [hs', ht']; ext i; fin_cases i <;> norm_num [vertProj, arch, chord])
    (by rw [hs', ht']; change (1 / 4 - 1 / 2 : ℝ) < 0; norm_num)
  have h2 := h.lt_or_eq_and_lt hv hu
    (by rw [hu', hv']; ext i; fin_cases i <;> norm_num [vertProj, arch, chord])
    (by rw [hu', hv']; change (0 : ℝ) < 3 / 4 - 1 / 2; norm_num)
  obtain rfl : i = j := (h1.elim le_of_lt fun h => h.1.le).antisymm
    (h2.elim le_of_lt fun h => h.1.le)
  rcases h.eq_or_eq_or_eq (hi ⟨0, by norm_num, rfl⟩) (hi ⟨1, by norm_num, rfl⟩)
    (hj ⟨0, by norm_num, rfl⟩)
    (by rw [mem_sphere_iff_sq_add_sq]; norm_num [vertProj, chord])
    (by rw [mem_sphere_iff_sq_add_sq]; norm_num [vertProj, chord])
    (by rw [mem_sphere_iff_sq_add_sq]; norm_num [vertProj, arch]) with h3 | h3 | h3 <;>
  · have h4 := congrArg (fun p => p 0) h3
    norm_num [arch, chord] at h4

/-- Non-example. An arc from the rim of the disc to its centre is not a tangle. -/
theorem not_isDescendingOver_half (b : Fin n → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsDescendingOver (chord 0 '' Icc 0 (1 / 2)) 0 1 b := by
  rintro ⟨γ, h, -⟩
  have h0 : vertProj (chord 0 0) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_iff_sq_add_sq]
    norm_num [vertProj, chord]
  have key : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, vertProj (γ i s) ∈ sphere 0 1 → γ i s = chord 0 0 := by
    intro i s hs h1
    obtain ⟨⟨t, ht, h2⟩, -⟩ := h.iUnion_image.subset (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
    rw [← h2, mem_sphere_iff_sq_add_sq] at h1
    have h3 : (2 * t - 1) ^ 2 + (0 : ℝ) ^ 2 = 1 := h1
    have h4 : t * (1 - t) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with rfl | h5
    · exact h2.symm
    · linarith [ht.2]
  obtain ⟨i, s, hs, h1⟩ := mem_iUnion.1 (h.iUnion_image.superset
    ⟨⟨0, by norm_num, rfl⟩, sphere_subset_closedBall h0⟩)
  rcases h.ends i with h2 | h2
  · exact h2.1 ((key i 0 (by norm_num) h2.2.1).trans (key i 1 (by norm_num) h2.2.2).symm)
  · exact (h.of_mem_sphere hs (h1 ▸ h0)).1 h2.1

/-- Property. For a link with a plane diagram inside the disc, the listing of its components is
descending exactly when each crossing of the diagram is met first as an overcrossing. -/
theorem isDescendingListing_link_iff {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (hr : ∀ i t, D i t ∈ ball c r) :
    IsDescendingListing L.carrier c r (fun i t => L i (t * (2 * Real.pi))) ↔
      ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, i < j ∨ i = j ∧ s < t →
        D i (s * (2 * Real.pi)) = D j (t * (2 * Real.pi)) →
        ¬ SameParam i j (s * (2 * Real.pi)) (t * (2 * Real.pi)) →
          D.IsOver i (s * (2 * Real.pi)) := by
  constructor
  · intro h' i j s hs t ht hij hD hne
    exact (h.2 i j _ _ hD hne).2 (h'.descending i j s hs t ht hij
      ((h.1 _ _).symm.trans (hD.trans (h.1 _ _))) fun h1 => hne (L.injective' _ _ _ _ h1))
  · intro h'
    have hp : ∀ i, Function.Periodic (fun t => L i (t * (2 * Real.pi))) 1 := fun i t => by
      change L i ((t + 1) * _) = _
      rw [add_mul, one_mul, L.periodic' i]
    have hi : ∀ i, (fun t => L i (t * (2 * Real.pi))) '' Icc 0 1 = range (L i) := fun i => by
      have h1 := (hp i).image_Icc one_pos 0
      rw [zero_add] at h1
      rw [h1]
      exact (mul_right_surjective₀ Real.two_pi_pos.ne').range_comp (L i)
    have hb : ∀ i t, vertProj (L i t) ∈ ball c r := fun i t => h.1 i t ▸ hr i t
    exact {
      continuousOn := fun i => ((L.contMDiff' i).continuous.comp (by fun_prop)).continuousOn
      iUnion_image := by
        rw [iUnion_congr hi]
        refine (sep_eq_self_iff_mem_true.2 fun p hp => ?_).symm
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
        exact ball_subset_closedBall (hb i s)
      eq_of_eq := fun i j s hs t ht hst => by
        obtain ⟨h1, k, hk⟩ := L.injective' _ _ _ _ hst
        rw [← sub_mul] at hk
        exact ⟨h1, eq_or_of_sub_eq_intCast hs ht (mul_right_cancel₀ Real.two_pi_pos.ne' hk)⟩
      mem_ball := fun i s _ => hb i _
      ends := fun i => Or.inr ⟨by have := hp i 0; rw [zero_add] at this; exact this.symm, hb i _⟩
      descending := fun i j s hs t ht hij hp hne => by
        have hne' : ¬ SameParam i j (s * (2 * Real.pi)) (t * (2 * Real.pi)) := by
          rintro ⟨rfl, k, hk⟩
          refine hne ?_
          have := (L.periodic' i).int_mul k (t * (2 * Real.pi))
          change L i (s * (2 * Real.pi)) = L i (t * (2 * Real.pi))
          rw [← this, ← hk]
          ring_nf
        have hD : D i (s * (2 * Real.pi)) = D j (t * (2 * Real.pi)) :=
          (h.1 _ _).trans (hp.trans (h.1 _ _).symm)
        exact (h.2 i j _ _ hD hne').1 (h' i j s hs t ht hij hD hne') }

end Published5
