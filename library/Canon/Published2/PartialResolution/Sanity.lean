/-
Tests for partial resolutions of a link diagram.
-/
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Published2.PartialResolution

/-!
# Tests for `Published2.PartialResolution`

* Every partial state has exactly one resolvent, so that the order of the smoothings does not count.
* For one crossing the resolvent is the diagram with this crossing smoothed. For a state it has no
  crossings and as many components as the state has circles.
* The crossings of the resolvent are those at which nothing is prescribed. So a diagram is not its
  own resolvent if a crossing is to be smoothed.
-/

namespace Published2.PartialResolution.PartialResolutionSanity

open Diagram PD

variable (D : PD) (s : D.Crossing → Option Bool)

theorem exists_isResolvent : ∃ R, IsResolvent D s R := by
  obtain ⟨n, hn⟩ : ∃ n, D.numCrossings = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases h : ∀ c, s c = none
    · exact ⟨D, .refl h⟩
    · push Not at h
      obtain ⟨c, hc⟩ := h
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hc
      obtain ⟨R, hR⟩ := ih (n - 1) (by have := c.2; omega) (D.resolve c b)
        (fun x => s (skip c x)) (by rw [numCrossings_resolve, hn])
      exact ⟨R, .resolve c b hb hR⟩

theorem isResolvent_of_eq {D D' R : PD} (h : D = D') {s : D.Crossing → Option Bool}
    {s' : D'.Crossing → Option Bool} (hs : s ≍ s') (hR : IsResolvent D s R) :
    IsResolvent D' s' R := by
  subst h
  cases hs
  exact hR

theorem isResolvent_unique {R R' : PD} (h : IsResolvent D s R) (h' : IsResolvent D s R') :
    R = R' := by
  obtain ⟨n, hn⟩ : ∃ n, D.numCrossings = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing D R R' with
  | _ n ih =>
    cases h with
    | refl h0 =>
      cases h' with
      | refl => rfl
      | resolve c b hc => exact absurd (h0 c) (by simp [hc])
    | resolve c b hc h =>
      have hlt : n - 1 < n := by have := c.2; omega
      have hn' : ∀ c b, (D.resolve c b).numCrossings = n - 1 := fun c b => by
        rw [numCrossings_resolve, hn]
      cases h' with
      | refl h0 => exact absurd (h0 c) (by simp [hc])
      | resolve c' b' hc' h' =>
        by_cases hcc : c = c'
        · subst hcc
          obtain rfl : b = b' := Option.some_injective _ (hc.symm.trans hc')
          exact ih _ hlt _ _ h h' (hn' c b)
        · obtain ⟨R'', hR''⟩ := exists_isResolvent
            ((D.resolve c b).resolve (unskip c c' (Ne.symm hcc)) b')
            (fun x => s (skip c (skip (unskip c c' (Ne.symm hcc)) x)))
          have h1 := ih _ hlt _ _ h (.resolve (unskip c c' (Ne.symm hcc)) b'
            (by rw [skip_unskip, hc']) hR'') (hn' c b)
          have h2 := ih _ hlt _ _ h' (.resolve (unskip c' c hcc) b
            (by rw [skip_unskip, hc]) (isResolvent_of_eq (D.resolve_resolve_comm hcc b b')
              (heq_of_eq (funext fun x => congrArg s (skip_skip_comm c c' hcc x))) hR''))
            (hn' c' b')
          exact h1.trans h2.symm

/-- There is exactly one resolvent. -/
theorem existsUnique_isResolvent : ∃! R, IsResolvent D s R :=
  (exists_isResolvent D s).imp fun _ h => ⟨h, fun _ h' => isResolvent_unique D s h' h⟩

/-- For one crossing the resolvent is the diagram with this crossing smoothed. -/
theorem isResolvent_single (c : D.Crossing) (b : Bool) (R : PD) :
    IsResolvent D (Function.update (fun _ => none) c (some b)) R ↔ R = D.resolve c b := by
  have h : IsResolvent D (Function.update (fun _ => none) c (some b)) (D.resolve c b) :=
    .resolve c b (Function.update_self ..)
      (.refl fun x => Function.update_of_ne (skip_ne c x) ..)
  exact ⟨fun h' => isResolvent_unique D _ h' h, fun h' => h' ▸ h⟩

theorem isResolvent_of_forall_eq {D R : PD} {s : D.Crossing → Option Bool}
    (h : IsResolvent D s R) :
    ∀ t : D.State, (∀ c, s c = some (t c)) → R.numCrossings = 0 ∧ R.loops = D.numCircles t := by
  induction h with
  | @refl D s h0 =>
    intro t ht
    have hD : D.Crossing → False := fun c => by simpa [h0] using ht c
    have h1 : numCycles (D.smoothPerm t * D.edgePerm) = 0 :=
      (@Fintype.card_eq_zero_iff _ (_)).2 ⟨fun q => Quotient.inductionOn q fun d => hD d.1⟩
    rw [numCircles, h1]
    exact ⟨Nat.eq_zero_of_not_pos fun h => hD ⟨0, h⟩, (zero_add _).symm⟩
  | @resolve D s R c b hc h ih =>
    intro t ht
    have hb : t c = b := Option.some_injective _ ((ht c).symm.trans hc)
    obtain ⟨h1, h2⟩ := ih (fun x => t (skip c x)) fun x => ht (skip c x)
    exact ⟨h1, h2.trans (D.numCircles_resolve_of_eq c b t hb)⟩

/-- For a state the resolvent has no crossings, and its components are the circles of the state. -/
theorem isResolvent_state {t : D.State} {R : PD} (h : IsResolvent D (fun c => some (t c)) R) :
    R.numCrossings = 0 ∧ R.loops = D.numCircles t :=
  isResolvent_of_forall_eq h t fun _ => rfl

/-- The crossings of the resolvent are those at which no smoothing is prescribed. -/
theorem numCrossings_isResolvent {R : PD} (h : IsResolvent D s R) :
    R.numCrossings = Nat.card {c // s c = none} := by
  induction h with
  | refl h0 => simp [h0]
  | @resolve D s R c b hc h ih =>
    refine ih.trans (Nat.card_congr (.ofBijective (fun x => ⟨skip c x.1, x.2⟩) ⟨?_, ?_⟩))
    · exact fun x y hxy => Subtype.ext (skip_injective c (congrArg Subtype.val hxy))
    · rintro ⟨c', hc'⟩
      have hne : c' ≠ c := fun e => by simp [← e, hc'] at hc
      exact ⟨⟨unskip c c' hne, (congrArg s (skip_unskip c c' hne)).trans hc'⟩,
        Subtype.ext (skip_unskip c c' hne)⟩

/-- A diagram is not its own resolvent if a crossing is to be smoothed. -/
theorem not_isResolvent_self {c : D.Crossing} (hc : s c ≠ none) : ¬ IsResolvent D s D := fun h => by
  have h1 := numCrossings_isResolvent D s h
  have h2 : Nat.card {c // s c = none} < Nat.card D.Crossing :=
    Finite.card_subtype_lt hc
  rw [Nat.card_fin] at h2
  omega

end Published2.PartialResolution.PartialResolutionSanity
