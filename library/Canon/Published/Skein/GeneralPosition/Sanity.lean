/-
Tests for tangles in general position.
-/
import Canon.Published.Skein.GeneralPosition
import Canon.Lemmas.Skein.TangleDiagram.ArchPair

/-!
# Tests for tangles in general position

* A vertically framed tangle with finitely many double points is in general position exactly when
  it stands in diagram position.
* Heights and framings play no part.
* Two crossing arches of the half-plane are in general position, and so are two crossing segments
  of the plane. A curve that stops, two touching curves, three concurrent segments and an arc that
  returns to its starting point on the boundary are not.
-/

namespace Published.Skein.GeneralPositionSanity

open _root_.Skein Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

/-- Link with diagram position. A tangle stands in diagram position exactly when its bands are
vertical, it is in general position and it has only finitely many double points. -/
theorem isDiagramPosition_iff {X : Set S} :
    IsDiagramPosition I X c a ↔ IsTangleParam I X c a ∧
      (∀ i t, ∀ s ∈ Icc (-1 : ℝ) 1, (c i (t, s)).1 = (c i (t, 0)).1) ∧
      (∀ j, ∀ p ∈ bandRect, (a j p).1 = (a j (p.1, 0)).1) ∧ IsInGeneralPosition I c a ∧
      {z : S | ∃ κ κ', ∃ t ∈ coreDomain n m κ, ∃ t' ∈ coreDomain n m κ',
        (κ, t) ≠ (κ', t') ∧ coreShadow c a κ t = z ∧ coreShadow c a κ' t' = z}.Finite := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, ⟨h4, fun κ κ' t ht t' ht' hne e => ?_, ?_⟩, h5⟩
    · exact ⟨(h6 κ κ' t ht t' ht' hne e).1, (h6 κ κ' t ht t' ht' hne e).2.1⟩
    · intro κ κ' κ'' t ht t' ht' t'' ht'' e e'
      by_cases hne : (κ, t) = (κ', t')
      · exact Or.inl hne
      · rcases (h6 κ κ' t ht t' ht' hne e).2.2 κ'' t'' ht'' e'.symm with h | h
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4.immersion, h5, fun κ κ' t ht t' ht' hne e => ?_⟩
    refine ⟨(h4.transverse κ κ' t ht t' ht' hne e).1, (h4.transverse κ κ' t ht t' ht' hne e).2,
      fun κ'' t'' ht'' e' => ?_⟩
    rcases h4.double κ κ' κ'' t ht t' ht' t'' ht'' e e'.symm with h | h | h
    · exact absurd h hne
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Property. General position depends on the projections of the middle lines alone, not on the
heights or the framing. -/
theorem congr (hc : ∀ i t, (c i (t, 0)).1 = (c' i (t, 0)).1)
    (ha : ∀ j t, (a j (t, 0)).1 = (a' j (t, 0)).1) (h : IsInGeneralPosition I c a) :
    IsInGeneralPosition I c' a' := by
  have e : coreShadow c a = coreShadow c' a' := by
    funext κ t
    rcases κ with i | j
    · exact hc i t
    · exact ha j t
  have e' : coreVelocity I c a = coreVelocity I c' a' := by
    unfold coreVelocity
    rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [← e']
    exact h.immersion
  · unfold HasTransverseDoublePoints
    rw [← e, ← e']
    exact h.transverse
  · rw [← e]
    exact h.double

/-- Property. The points of the tangle over a boundary point of the surface are not doubled. -/
theorem eq_of_mem_boundary (h : IsInGeneralPosition I c a) {κ κ' : Fin n ⊕ Fin m} {t t' : ℝ}
    (ht : t ∈ coreDomain n m κ) (ht' : t' ∈ coreDomain n m κ')
    (hb : coreShadow c a κ t ∈ I.boundary S) (e : coreShadow c a κ t = coreShadow c a κ' t') :
    (κ, t) = (κ', t') := by
  by_contra hne
  exact (h.transverse κ κ' t ht t' ht' hne e).1 hb

end General

/-- Example. The tangle of two crossing arches of the half-plane is in general position. -/
theorem archPair (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :
    IsInGeneralPosition (𝓡∂ 2) c ArchPair.bands :=
  (isDiagramPosition_iff.1 (ArchPair.isDiagramPosition c)).2.2.2.1

/-- Non-example. The tangle over an arc of the half-plane that returns to its starting point on the
boundary is not in general position. -/
theorem not_teardrop (c : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :
    ¬ IsInGeneralPosition (𝓡∂ 2) c
      fun _ : Fin 1 => verticalBand (arch teardropCoord) (fun t => t) (1 / 4) := by
  intro h
  have := eq_of_mem_boundary h (κ := Sum.inr 0) (κ' := Sum.inr 0) (t := 0) (t' := 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    ((arch_mem_boundary_iff teardropCoord (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    arch_teardropCoord_zero_eq_one
  simp at this

/-! ### Curves in the plane -/

/-- Computation. Bands over curves of the plane are in general position exactly when the curves are
immersed, any two branches cross transversally, and no three branches meet. -/
theorem plane_iff {m : ℕ} {a : Fin m → ℝ × ℝ → (ℝ × ℝ) × ℝ} {v : Fin m → ℝ → ℝ × ℝ}
    (hv : ∀ j t, HasDerivAt (fun u => (a j (u, 0)).1) (v j t) t) :
    IsInGeneralPosition 𝓘(ℝ, ℝ × ℝ) (fun i : Fin 0 => i.elim0) a ↔
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, v j t ≠ 0) ∧
      (∀ j k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (j, t) ≠ (k, u) →
        (a j (t, 0)).1 = (a k (u, 0)).1 → LinearIndependent ℝ ![v j t, v k u]) ∧
      ∀ j k l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        (a j (t, 0)).1 = (a k (u, 0)).1 → (a j (t, 0)).1 = (a l (w, 0)).1 →
          (j, t) = (k, u) ∨ (j, t) = (l, w) ∨ (k, u) = (l, w) := by
  have hv {j t} (ht : t ∈ Icc (0 : ℝ) 1) :
      coreVelocity 𝓘(ℝ, ℝ × ℝ) (fun i : Fin 0 => i.elim0) a (Sum.inr j) t = v j t := by
    have h := (hv j t).hasDerivWithinAt (s := Icc 0 1)
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => (a j (u, 0)).1) (Icc 0 1) t (1 : ℝ) = v j t
    rw [mfderivWithin_eq_fderivWithin]
    exact h.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hp {j k : Fin m} {t u : ℝ} :
      ((Sum.inr j : Fin 0 ⊕ Fin m), t) = (Sum.inr k, u) ↔ (j, t) = (k, u) := by
    simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun j t ht => hv ht ▸ h1 (Sum.inr j) t ht, fun j k t ht u hu hne e => ?_, ?_⟩
    · have := (h2 (Sum.inr j) (Sum.inr k) t ht u hu (hp.not.2 hne) e).2
      rwa [hv ht, hv hu] at this
    · intro j k l t ht u hu w hw e e'
      simpa only [hp] using h3 (Sum.inr j) (Sum.inr k) (Sum.inr l) t ht u hu w hw e e'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | j) t ht
      · exact i.elim0
      · rw [hv ht]
        exact h1 j t ht
    · rintro (i | j) (i | k) t ht u hu hne e
      · exact i.elim0
      · exact i.elim0
      · exact i.elim0
      · refine ⟨by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], ?_⟩
        rw [hv ht, hv hu]
        exact h2 j k t ht u hu (hp.not.1 hne) e
    · rintro (i | j) (i | k) (i | l) t ht u hu w hw e e'
      all_goals first
        | exact i.elim0
        | simpa only [hp] using h3 j k l t ht u hu w hw e e'

/-- Example. Two segments of the plane that cross at one point are in general position. -/
theorem crossing_segments :
    IsInGeneralPosition 𝓘(ℝ, ℝ × ℝ) (fun i : Fin 0 => i.elim0)
      ![verticalBand (fun t : ℝ => (t, t)) (fun _ => 0) 1,
        verticalBand (fun t : ℝ => (t, 1 - t)) (fun _ => 4) 1] := by
  rw [plane_iff (v := ![fun _ => (1, 1), fun _ => (1, -1)])]
  · refine ⟨?_, ?_, ?_⟩
    · intro j t _
      fin_cases j <;> simp
    · intro j k t _ u _ hne e
      rw [LinearIndependent.pair_iff]
      fin_cases j <;> fin_cases k <;> simp [verticalBand] at hne e ⊢ <;>
        first
          | exact absurd e hne
          | (intro x y h h'; constructor <;> linarith)
    · intro j k l t _ u _ w _ e e'
      fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [verticalBand] at e e' ⊢ <;>
        first
          | tauto
          | exact e.1.symm.trans e'.1
  · intro j t
    fin_cases j
    · exact (hasDerivAt_id t).prodMk (hasDerivAt_id t)
    · exact (hasDerivAt_id t).prodMk ((hasDerivAt_id t).const_sub 1)

/-- Non-example. A tangle whose projection stops at a point is not in general position. -/
theorem not_stopping :
    ¬ IsInGeneralPosition 𝓘(ℝ, ℝ × ℝ) (fun i : Fin 0 => i.elim0)
      ![verticalBand (fun t : ℝ => (t ^ 2, (0 : ℝ))) (fun t => t) 1] := by
  rw [plane_iff (v := fun _ t => (2 * t, 0))]
  · intro h
    exact h.1 0 0 (left_mem_Icc.2 zero_le_one) (by simp)
  · intro j t
    fin_cases j
    simpa using ((hasDerivAt_pow 2 t).prodMk (hasDerivAt_const t (0 : ℝ)))

/-- Non-example. A tangle with two branches that touch, run through in opposite directions, is not
in general position. -/
theorem not_touching :
    ¬ IsInGeneralPosition 𝓘(ℝ, ℝ × ℝ) (fun i : Fin 0 => i.elim0)
      ![verticalBand (fun t : ℝ => (t, (0 : ℝ))) (fun _ => 0) 1,
        verticalBand (fun t : ℝ => (-t, t ^ 2)) (fun _ => 4) 1] := by
  rw [plane_iff (v := ![fun _ => (1, 0), fun t => (-1, 2 * t)])]
  · intro h
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have := h.2.1 0 1 0 h0 0 h0 (by simp) (by simp [verticalBand])
    rw [LinearIndependent.pair_iff] at this
    simpa using this 1 1 (by simp)
  · intro j t
    fin_cases j
    · exact (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
    · simpa using (hasDerivAt_neg t).prodMk (hasDerivAt_pow 2 t)

/-- Non-example. A tangle with three branches over one point is not in general position. -/
theorem not_concurrent :
    ¬ IsInGeneralPosition 𝓘(ℝ, ℝ × ℝ) (fun i : Fin 0 => i.elim0)
      ![verticalBand (fun t : ℝ => (t, (0 : ℝ))) (fun _ => 0) 1,
        verticalBand (fun t : ℝ => ((0 : ℝ), t)) (fun _ => 4) 1,
        verticalBand (fun t : ℝ => (t, t)) (fun _ => 8) 1] := by
  rw [plane_iff (v := ![fun _ => (1, 0), fun _ => (0, 1), fun _ => (1, 1)])]
  · intro h
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have := h.2.2 0 1 2 0 h0 0 h0 0 h0 (by simp [verticalBand]) (by simp [verticalBand])
    simp at this
  · intro j t
    fin_cases j
    · exact (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
    · exact (hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)
    · exact (hasDerivAt_id t).prodMk (hasDerivAt_id t)

end Published.Skein.GeneralPositionSanity
