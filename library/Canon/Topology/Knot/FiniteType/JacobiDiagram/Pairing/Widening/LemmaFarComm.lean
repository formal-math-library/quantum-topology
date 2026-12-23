import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing

namespace HorizontalChordTrialChecks

open JacobiDiagram (HalfEdge)

/-- On `linesCircles n 0`, two feet on strands are equal exactly when their strands and their
heights are.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
theorem foot_inr_eq_iff {n : ℕ} (a b : Fin n) (s t : ℕ) :
    (HalfEdge.foot (.inr a) s : HalfEdge (.linesCircles n 0) Empty) = .foot (.inr b) t ↔
      a = b ∧ s = t :=
  ⟨fun h => ⟨Sum.inr_injective (HalfEdge.foot.inj h).1, (HalfEdge.foot.inj h).2⟩,
    by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Auxiliary; no printed notion. The chord joining the strands `i ≠ j` at the height `t`.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
def chordAt {n : ℕ} (i j : Fin n) (h : i ≠ j) (t : ℕ) :
    JacobiDiagram (.linesCircles n 0) Empty where
  ends := {.foot (.inr i) t, .foot (.inr j) t}
  pair := Equiv.swap (.foot (.inr i) t) (.foot (.inr j) t)
  pair_pair := Equiv.swap_apply_self _ _
  pair_eq_self := fun e => by
    have hne : (HalfEdge.foot (.inr i) t : HalfEdge (.linesCircles n 0) Empty) ≠
        .foot (.inr j) t := fun e => h (Sum.inr_injective (HalfEdge.foot.inj e).1)
    rw [← not_iff_not, ← ne_eq, Equiv.swap_apply_ne_self_iff]
    simp only [hne, ne_eq, not_false_eq_true, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  inner_mem := fun v m m' h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self] at h

/-- Auxiliary; no printed notion. The diagram with the chord `(i, j)` at the height `s` and the
chord `(k, l)` at the height `t`, the four strands pairwise distinct.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
def twoChords {n : ℕ} (i j k l : Fin n) (s t : ℕ) (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) : JacobiDiagram (.linesCircles n 0) Empty where
  ends := {.foot (.inr i) s, .foot (.inr j) s, .foot (.inr k) t, .foot (.inr l) t}
  pair := fun e =>
    if e = .foot (.inr i) s then .foot (.inr j) s
    else if e = .foot (.inr j) s then .foot (.inr i) s
    else if e = .foot (.inr k) t then .foot (.inr l) t
    else if e = .foot (.inr l) t then .foot (.inr k) t
    else e
  pair_pair := fun e => by
    have := hij.symm; have := hkl.symm; have := hik.symm
    have := hil.symm; have := hjk.symm; have := hjl.symm
    split_ifs <;> simp_all [foot_inr_eq_iff, -HalfEdge.foot.injEq]
  pair_eq_self := fun e => by
    have := hij.symm; have := hkl.symm; have := hik.symm
    have := hil.symm; have := hjk.symm; have := hjl.symm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all [foot_inr_eq_iff, -HalfEdge.foot.injEq]
  inner_mem := fun v m m' h => by simp at h

/-- `twoChords` is horizontal.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
theorem isHorizontal_twoChords {n : ℕ} (i j k l : Fin n) (s t : ℕ) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (twoChords i j k l s t hij hkl hik hil hjk hjl).IsHorizontal := by
  have := hij.symm; have := hkl.symm; have := hik.symm
  have := hil.symm; have := hjk.symm; have := hjl.symm
  refine ⟨fun e he => ?_, fun x u hx => ?_⟩
  · simp only [twoChords, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · simp only [twoChords, Finset.mem_insert, Finset.mem_singleton, HalfEdge.foot.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inr j, fun h => hij (Sum.inr_injective h).symm,
        by simp_all [twoChords, -HalfEdge.foot.injEq]⟩
    · exact ⟨.inr i, fun h => hij (Sum.inr_injective h),
        by simp_all [twoChords, foot_inr_eq_iff, -HalfEdge.foot.injEq]⟩
    · exact ⟨.inr l, fun h => hkl (Sum.inr_injective h).symm,
        by simp_all [twoChords, foot_inr_eq_iff, -HalfEdge.foot.injEq]⟩
    · exact ⟨.inr k, fun h => hkl (Sum.inr_injective h),
        by simp_all [twoChords, foot_inr_eq_iff, -HalfEdge.foot.injEq]⟩

/-- In `twoChords` every strand carries at most one foot: two feet on one strand are at one
height.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
theorem eq_of_mem_twoChords {n : ℕ} (i j k l : Fin n) (s t : ℕ) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (x : Fin (TangleSkeleton.linesCircles n 0).circles ⊕ Fin (TangleSkeleton.linesCircles n 0).arcs)
    (u u' : ℕ) (hu : .foot x u ∈ (twoChords i j k l s t hij hkl hik hil hjk hjl).ends)
    (hu' : .foot x u' ∈ (twoChords i j k l s t hij hkl hik hil hjk hjl).ends) : u = u' := by
  have := hij.symm; have := hkl.symm; have := hik.symm
  have := hil.symm; have := hjk.symm; have := hjl.symm
  simp only [twoChords, Finset.mem_insert, Finset.mem_singleton, HalfEdge.foot.injEq] at hu hu'
  rcases hu with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    rcases hu' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
    first | rfl | exact absurd (Sum.inr_injective (h1.symm.trans h2)) ‹_›

/-- Auxiliary; no printed notion. The renaming that exchanges the heights `0` and `1` of every
foot and fixes every other half-edge.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
def swapLevels (n : ℕ) : HalfEdge (.linesCircles n 0) Empty → HalfEdge (.linesCircles n 0) Empty
  | .foot x u => .foot x (Equiv.swap 0 1 u)
  | e => e

/-- `swapLevels` is an involution.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
theorem swapLevels_swapLevels (n : ℕ) (e : HalfEdge (.linesCircles n 0) Empty) :
    swapLevels n (swapLevels n e) = e := by
  rcases e with _ | _ | ⟨x, u⟩ <;> simp [swapLevels]

/-- Exchanging the two levels of `twoChords i j k l 1 0` gives `twoChords k l i j 1 0`, up to
isomorphism of diagrams: the four feet lie on four strands, so every order along a strand is kept.
Catalogue: qt-def-algebra-of-horizontal-chord-diagrams. -/
theorem isIso_twoChords {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (twoChords i j k l 1 0 hij hkl hik hil hjk hjl).IsIso
      (twoChords k l i j 1 0 hkl hij hik.symm hjk.symm hil.symm hjl.symm) := by
  classical
  have := hij.symm; have := hkl.symm; have := hik.symm
  have := hil.symm; have := hjk.symm; have := hjl.symm
  let σ : Equiv.Perm (HalfEdge (.linesCircles n 0) Empty) :=
    ⟨swapLevels n, swapLevels n, swapLevels_swapLevels n, swapLevels_swapLevels n⟩
  refine ⟨σ, fun e => ?_, fun v => ⟨v, 0, fun m => by simp [σ, swapLevels]⟩, fun y => y.elim,
    fun _ => Equiv.swap 0 1, fun x u => rfl, fun a s t hs ht hst => ?_,
    fun x s t u hs ht hu hst htu => ?_⟩
  · rcases e with _ | y | ⟨c | (a : Fin n), u⟩
    · simp [σ, swapLevels, twoChords]
    · exact y.elim
    · exact c.elim0
    · rcases u with _ | _ | u
      · simp only [σ, swapLevels, twoChords, Equiv.coe_fn_mk, Equiv.swap_apply_left]
        split_ifs <;> simp_all [foot_inr_eq_iff, -HalfEdge.foot.injEq]
      · simp only [σ, swapLevels, twoChords, Equiv.coe_fn_mk, zero_add, Equiv.swap_apply_right]
        split_ifs <;> simp_all [foot_inr_eq_iff, -HalfEdge.foot.injEq]
      · have h2 : Equiv.swap 0 1 (u + 1 + 1) = u + 1 + 1 :=
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        simp only [σ, swapLevels, twoChords, Equiv.coe_fn_mk, h2]
        split_ifs <;> simp_all [foot_inr_eq_iff, -HalfEdge.foot.injEq]
  · have := eq_of_mem_twoChords i j k l 1 0 hij hkl hik hil hjk hjl _ s t hs ht
    omega
  · have := eq_of_mem_twoChords i j k l 1 0 hij hkl hik hil hjk hjl _ s t hs ht
    omega

end HorizontalChordTrialChecks
