import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra.Sanity

namespace ChordDiagramAlgebraSanity
open JacobiDiagram JacobiDiagram.HalfEdge TangleSkeleton
open scoped TensorProduct

/-- Under the source's hypotheses (chord diagrams on `p` numbered oriented lines, no circles),
`JacobiDiagram.IsIso` on chord diagrams on `linesCircles p 0` is the source's identification
of chord diagrams up to a diffeomorphism of the lines: `D ≅ D'` iff some map of the
feet of `D` onto those of `D'`, one-to-one, keeps each foot on its line, keeps the order along
each line and carries each chord of `D` to a chord of `D'`. That such a diffeomorphism of the
lines restricts to such a bijection of the feet, and that every such bijection extends to one
(piecewise linearly, then smoothed), is not proved here. Fails for a renaming that may reorder
the feet of a line, move a foot to another line, or break a chord.
See more: chmutov-duzhin-kontsevich-integral, §2.1, unnumbered (prose).
Catalogue: qt-con-algebra-of-chord-diagrams-on-p-lines. -/
theorem strand_isIso_iff_footBijection {p : ℕ} (D D' : {D : JacobiDiagram (linesCircles p 0) Empty // D.IsChordDiagram}) :
    D.1.IsIso D'.1 ↔ ∃ f : HalfEdge (linesCircles p 0) Empty → HalfEdge (linesCircles p 0) Empty,
      Set.BijOn f D.1.ends D'.1.ends ∧
      (∀ j t, .foot j t ∈ D.1.ends → ∃ t', f (.foot j t) = .foot j t') ∧
      (∀ a s t s' t', .foot (.inr a) s ∈ D.1.ends → .foot (.inr a) t ∈ D.1.ends →
        f (.foot (.inr a) s) = .foot (.inr a) s' → f (.foot (.inr a) t) = .foot (.inr a) t' →
          s < t → s' < t') ∧
      ∀ e ∈ D.1.ends, f (D.1.pair e) = D'.1.pair (f e) := by
  constructor
  · rintro ⟨σ, hσ, -, -, φ, hφ, hlin, -⟩
    have hmem : ∀ e, σ e ∈ D'.1.ends ↔ e ∈ D.1.ends := fun e => by
      rw [← not_iff_not, ← D'.1.pair_eq_self, ← D.1.pair_eq_self, hσ, σ.apply_eq_iff_eq]
    refine ⟨σ, ⟨fun e he => (hmem e).2 he, σ.injective.injOn, fun e he =>
      ⟨σ.symm e, (hmem _).1 (by rwa [σ.apply_symm_apply]), σ.apply_symm_apply e⟩⟩,
      fun j t _ => ⟨φ j t, hφ j t⟩, fun a s t s' t' hs ht hs' ht' hst => ?_,
      fun e _ => (hσ e).symm⟩
    rw [hφ] at hs' ht'
    obtain rfl := (HalfEdge.foot.inj hs').2
    obtain rfl := (HalfEdge.foot.inj ht').2
    exact hlin a s t hs ht hst
  · rintro ⟨f, ⟨-, hinj, hsurj⟩, hline, hord, hpair⟩
    have hD : ∀ e ∈ D.1.ends, ∃ a t, e = .foot (.inr a) t := fun e he => by
      obtain ⟨j, t, rfl⟩ := D.2 e he
      rcases j with c | a
      · exact absurd c.isLt (Nat.not_lt_zero _)
      · exact ⟨a, t, rfl⟩
    have hex : ∀ a, ∃ π : Equiv.Perm ℕ, ∀ t, .foot (.inr a) t ∈ D.1.ends →
        f (.foot (.inr a) t) = .foot (.inr a) (π t) := fun a => by
      classical
      let g : ℕ → ℕ := fun t =>
        if h : .foot (.inr a) t ∈ D.1.ends then Classical.choose (hline _ t h) else t
      have hg : ∀ t (h : .foot (.inr a) t ∈ D.1.ends),
          f (.foot (.inr a) t) = .foot (.inr a) (g t) := fun t h => by simp only [g, dif_pos h]; exact Classical.choose_spec (hline _ t h)
      let s : Set ℕ := {t | .foot (.inr a) t ∈ D.1.ends}
      have hs : s.Finite := D.1.ends.finite_toSet.preimage fun x _ y _ h => by cases h; rfl
      obtain ⟨π, hπ⟩ := Cardinal.extend_function_of_lt
        (⟨fun x : s => g x, fun x y h => Subtype.ext (by
          have h' := hinj x.2 y.2 (by rw [hg _ x.2, hg _ y.2]; exact congrArg _ h)
          exact (HalfEdge.foot.inj h').2)⟩ : s ↪ ℕ)
        (by rw [Cardinal.mk_nat]; exact hs.lt_aleph0) ⟨Equiv.refl ℕ⟩
      exact ⟨π, fun t h => by rw [hg t h]; exact congrArg _ (hπ ⟨t, h⟩).symm⟩
    choose π hπ using hex
    let σ : Equiv.Perm (HalfEdge (linesCircles p 0) Empty) :=
      { toFun := fun e => match e with
          | .foot (.inr a) t => .foot (.inr a) (π a t)
          | e => e
        invFun := fun e => match e with
          | .foot (.inr a) t => .foot (.inr a) ((π a).symm t)
          | e => e
        left_inv := by
          rintro (_ | _ | ⟨_ | a, t⟩) <;> simp
        right_inv := by
          rintro (_ | _ | ⟨_ | a, t⟩) <;> simp }
    have hσf : ∀ e ∈ D.1.ends, σ e = f e := fun e he => by
      obtain ⟨a, t, rfl⟩ := hD e he
      rw [hπ a t he]
      rfl
    have hσmem : ∀ e, σ e ∈ D'.1.ends → e ∈ D.1.ends := fun e h => by
      by_contra hn
      obtain ⟨e0, he0, hfe0⟩ := hsurj h
      have h1 : σ e0 = σ e := by rw [hσf e0 he0, hfe0]
      exact hn (σ.injective h1 ▸ he0)
    refine ⟨σ, fun e => ?_, fun v => ⟨v, 0, fun k => by rw [add_zero]; rfl⟩, fun y => y.elim,
      fun j t => match j with | .inl _ => t | .inr a => π a t, fun j t => ?_,
      fun a s t hs ht hst => ?_, fun j s t u hs ht hu hst htu => ?_⟩
    · by_cases he : e ∈ D.1.ends
      · rw [hσf e he, hσf _ (pair_mem D.1 e he), hpair e he]
      · rw [(D.1.pair_eq_self e).2 he]
        exact (D'.1.pair_eq_self _).2 fun h => he (hσmem e h)
    · rcases j with c | a <;> rfl
    · exact hord a s t (π a s) (π a t) hs ht (hπ a s hs) (hπ a t ht) hst
    · rcases j with c | a
      · exact absurd c.isLt (Nat.not_lt_zero _)
      · exact Or.inl ⟨hord a s t (π a s) (π a t) hs ht (hπ a s hs) (hπ a t ht) hst,
          hord a t u (π a t) (π a u) ht hu (hπ a t ht) (hπ a u hu) htu⟩

/-- The chord `{0, 2}` on the line: the printed diagram of the chord `{0, 1}`, other positions.
Helper for `isIso_chordL_chord02`.
See more: chmutov-duzhin-kontsevich-integral, §2.1, unnumbered (prose).
Catalogue: qt-con-algebra-of-chord-diagrams-on-p-lines. -/
def chord02 : JacobiDiagram Line Empty :=
  chordAt (foot l 0) (foot l 2) (by simp) rfl rfl

/-- Under the source's hypotheses (one oriented line), `JacobiDiagram.IsIso` identifies the chords
`{0, 1}` and `{0, 2}`. Both terms encode the same chord diagram on the line, so they lie in one
isomorphism class. The renaming swaps the feet `1` and `2`. The statement fails if positions are
compared by `=` rather than by their order.
See more: chmutov-duzhin-kontsevich-integral, §2.1, unnumbered (prose).
Catalogue: qt-con-algebra-of-chord-diagrams-on-p-lines. -/
theorem isIso_chordL_chord02 : IsIso chordL chord02 := by
  have hφ : ∀ (j : Fin Line.circles ⊕ Fin Line.arcs) t,
      Equiv.swap (foot l 1 : HalfEdge Line Empty) (foot l 2) (foot j t) =
        foot j (if t = 1 then 2 else if t = 2 then 1 else t) := fun j t => by
    obtain rfl := line_comp j
    by_cases h1 : t = 1
    · subst h1; simp
    · by_cases h2 : t = 2
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2), if_neg h1,
          if_neg h2]
  have hm : ∀ a s, foot (.inr a) s ∈ chordL.ends → s = 0 ∨ s = 1 := fun a s h => by
    have h' : (foot (.inr a) s : HalfEdge Line Empty) = foot l 0 ∨
        (foot (.inr a) s : HalfEdge Line Empty) = foot l 1 := by
      simpa [chordL, chordAt] using h
    rcases h' with h' | h'
    · exact Or.inl (HalfEdge.foot.inj h').2
    · exact Or.inr (HalfEdge.foot.inj h').2
  refine ⟨Equiv.swap (foot l 1) (foot l 2), ?_, fun v => ⟨v, 0, fun k => ?_⟩,
    fun y => y.elim, fun _ t => if t = 1 then 2 else if t = 2 then 1 else t, hφ,
    fun a s t hs ht hst => ?_, fun j s t u hs ht hu hst htu => ?_⟩
  · he_cases <;> simp [chordL, chord02, chordAt, Equiv.swap_apply_def]
  · rw [add_zero]; exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  · rcases hm a s hs with rfl | rfl <;> rcases hm a t ht with rfl | rfl <;> simp_all
  · obtain rfl := line_comp j
    rcases hm _ s hs with rfl | rfl <;> rcases hm _ t ht with rfl | rfl <;>
      rcases hm _ u hu with rfl | rfl <;> omega

/-- Non-example: the chord diagrams `seqD = {0, 1}, {2, 3}` and `crossD = {0, 2}, {1, 3}` on one
line do not satisfy `IsIso seqD crossD`, though the bijection `0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3` of their
feet carries chords to chords: it breaks the order along the line, which the source's
orientation-preserving diffeomorphism keeps. Fails if `IsIso` did not keep the order of feet.
See more: chmutov-duzhin-kontsevich-integral, §2.1, unnumbered (prose).
Catalogue: qt-con-algebra-of-chord-diagrams-on-p-lines. -/
theorem not_isIso_seqD_crossD : ¬ IsIso seqD crossD := by
  rintro ⟨σ, hσ, -, -, φ, hφ, hlin, -⟩
  have hmem : ∀ e, σ e ∈ crossD.ends ↔ e ∈ seqD.ends := fun e => by
    rw [← not_iff_not, ← crossD.pair_eq_self, ← seqD.pair_eq_self, hσ, σ.apply_eq_iff_eq]
  have hin : ∀ i, i ≤ 3 → foot l i ∈ seqD.ends := fun i hi => by
    interval_cases i <;> simp [seqD]
  have hr : ∀ i, i ≤ 3 → φ l i ≤ 3 := fun i hi => by
    have h := (hmem _).2 (hin i hi)
    rw [hφ] at h
    simp only [crossD, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> rw [(HalfEdge.foot.inj h).2] <;> omega
  have hl : ∀ i j, i < j → j ≤ 3 → φ l i < φ l j := fun i j hij hj =>
    hlin ⟨0, by decide⟩ i j (hin i (by omega)) (hin j hj) hij
  have h01 := hl 0 1 (by decide) (by decide)
  have h12 := hl 1 2 (by decide) (by decide)
  have h23 := hl 2 3 (by decide) (by decide)
  have h3 := hr 3 le_rfl
  have h1 : φ l 1 = 1 := by omega
  have h0 : φ l 0 = 0 := by omega
  have h := hσ (foot l 0)
  rw [hφ, h0] at h
  have e1 : seqD.pair (foot l 0) = foot l 1 := by simp [seqD, fourFeet]
  have e2 : crossD.pair (foot l 0) = foot l 2 := by simp [crossD, fourFeet]
  rw [e1, e2, hφ, h1] at h
  exact absurd (HalfEdge.foot.inj h).2 (by decide)

end ChordDiagramAlgebraSanity
