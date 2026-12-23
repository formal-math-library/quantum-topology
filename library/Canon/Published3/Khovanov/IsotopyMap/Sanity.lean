/-
Tests for the chain map of an isotopy of link diagrams.
-/
import Canon.Published3.Khovanov.IsotopyMap
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.Khovanov.IsoInvariance

/-!
# Tests for `Published3.Khovanov.CodeIsotopy` and `Published3.Khovanov.isotopyMap`

* There is an isotopy from one diagram to another exactly when their codes differ by a relabelling.
* An isotopy carries each enhanced state to exactly one enhanced state, and the map permutes the
  basis vectors up to signs.
* The map commutes with the differentials.
* The half turn of the standard diagram of the Hopf link exchanges its crossings, which gives a
  sign. The exchange of the two circles of the unlink exchanges their labels.
* There is no isotopy from the diagram of the Hopf link to a diagram of the unknot with two
  crossings, and none from the diagram of the left-handed trefoil to that of the right-handed one.
-/

namespace Published3.Khovanov.IsotopyMapSanity

open Diagram Diagram.Example KhovanovB CubeRelabel

universe u

variable {R : Type u} [CommRing R] {D D' : PD} (φ : CodeIsotopy D D')

/-- The code `D'` is a relabelling of the code `D`. -/
theorem isIsoVia : D.IsIsoVia D' φ.crossing φ.turn :=
  ⟨by simpa using Fintype.card_congr φ.loop, φ.edge_eq, φ.isOver_eq⟩

/-- There is an isotopy from one diagram to another exactly when their codes differ by a
relabelling. -/
theorem nonempty_codeIsotopy_iff : Nonempty (CodeIsotopy D D') ↔ D.Iso D' := by
  refine ⟨fun ⟨φ⟩ => ⟨by simpa using Fintype.card_congr φ.loop, φ.crossing, φ.turn, φ.edge_eq,
    φ.isOver_eq⟩, ?_⟩
  rintro ⟨h, e, r, h1, h2⟩
  exact ⟨⟨e, r, finCongr h, h1, h2⟩⟩

/-- The arc that an arc becomes. -/
def arc : D.Edge → D'.Edge :=
  Sum.map
    (Quotient.map (sa := D.edgeSetoid) (sb := D'.edgeSetoid) (isIsoVia φ).dartEquiv (by
      rintro d d' (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ((isIsoVia φ).edge_dartEquiv d).symm))
    φ.loop

/-- Every arc comes from an arc. -/
theorem arc_surjective : Function.Surjective (arc φ) := by
  intro z
  induction z using D'.edge_cases with
  | dart d =>
    refine ⟨D.edgeOf ((isIsoVia φ).dartEquiv.symm d), ?_⟩
    exact congrArg D'.edgeOf ((isIsoVia φ).dartEquiv.apply_symm_apply d)
  | loop i => exact ⟨Sum.inr (φ.loop.symm i), congrArg Sum.inr (φ.loop.apply_symm_apply i)⟩

/-- Two arcs lie on one circle of a smoothing if and only if the arcs that they become do. -/
theorem circleOf_arc_eq_iff (s : D.State) (z₁ z₂ : D.Edge) :
    D.circleOf s z₁ = D.circleOf s z₂ ↔
      D'.circleOf (relabelState φ.crossing s) (arc φ z₁) =
        D'.circleOf (relabelState φ.crossing s) (arc φ z₂) := by
  induction z₁ using D.edge_cases with
  | dart d₁ =>
    induction z₂ using D.edge_cases with
    | dart d₂ => exact ((isIsoVia φ).dartCircle_dartEquiv_eq_iff s d₁ d₂).symm
    | loop j => exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
  | loop i =>
    induction z₂ using D.edge_cases with
    | dart d₂ => exact ⟨fun h => absurd h Sum.inr_ne_inl, fun h => absurd h Sum.inr_ne_inl⟩
    | loop j =>
      exact ⟨fun h => congrArg Sum.inr (congrArg φ.loop (Sum.inr_injective h)),
        fun h => congrArg Sum.inr (φ.loop.injective (Sum.inr_injective h))⟩

/-- The enhanced state to which the isotopy carries an enhanced state. -/
noncomputable def carry : EnhancedState D ≃ EnhancedState D' :=
  (EnhancedState.equivSigma D).trans
    ((enhancedEquiv D.circleOf D'.circleOf φ.crossing (arc φ) D.circleOf_surjective
      D'.circleOf_surjective (arc_surjective φ) (circleOf_arc_eq_iff φ)).trans
        (EnhancedState.equivSigma D').symm)

/-- The isotopy carries an enhanced state to the one given by `carry`. -/
theorem carries_carry (S : EnhancedState D) : φ.Carries S (carry φ S) := by
  have key := enhancedEquiv_snd D.circleOf_surjective D'.circleOf_surjective (arc_surjective φ)
    (circleOf_arc_eq_iff φ) (EnhancedState.equivSigma D S)
  refine ⟨fun c => ?_, fun c i => key (D.edgeOf (c, i)), fun l => key (Sum.inr l)⟩
  exact congrArg S.state (φ.crossing.symm_apply_apply c)

/-- Law. An isotopy carries each enhanced state to exactly one enhanced state, and the enhanced
states of the two diagrams correspond one to one. -/
theorem carries_iff (S : EnhancedState D) (S' : EnhancedState D') :
    φ.Carries S S' ↔ carry φ S = S' := by
  refine ⟨fun h => ?_, fun h => h ▸ carries_carry φ S⟩
  have h' := carries_carry φ S
  refine (EnhancedState.eq_iff_label _ _).2 ⟨funext fun c' => ?_, fun d => ?_, fun l => ?_⟩
  · obtain ⟨c, rfl⟩ := φ.crossing.surjective c'
    rw [h'.1, h.1]
  · obtain ⟨⟨c, i⟩, rfl⟩ := (isIsoVia φ).dartEquiv.surjective d
    exact (h'.2.1 c i).trans (h.2.1 c i).symm
  · obtain ⟨l, rfl⟩ := φ.loop.surjective l
    exact (h'.2.2 l).trans (h.2.2 l).symm

/-- Value. The coefficient of the image of a chain at the enhanced state to which `S` is carried
is the coefficient of the chain at `S`, up to the sign of the reordering. -/
theorem isotopyMap_apply (z : EnhancedState D → R) (S : EnhancedState D) :
    isotopyMap R φ z (carry φ S) = z S * reorderSign φ.crossing S.state := by
  have h : isotopyMap R φ z (carry φ S) = ∑ T, z T *
      if φ.Carries T (carry φ S) then (reorderSign φ.crossing T.state : R) else 0 := rfl
  rw [h, Finset.sum_eq_single S, if_pos (carries_carry φ S)]
  · intro T _ hT
    rw [if_neg fun hc => hT ((carry φ).injective ((carries_iff φ _ _).1 hc)), mul_zero]
  · exact fun h => absurd (Finset.mem_univ S) h

/-- Law. The map of an isotopy is bijective. -/
theorem bijective_isotopyMap : Function.Bijective (isotopyMap R φ) := by
  have key : ∀ S : EnhancedState D, (reorderSign φ.crossing S.state : R) *
      reorderSign φ.crossing S.state = 1 := fun S => by
    exact_mod_cast congrArg (Int.cast : ℤ → R) (reorderSign_mul_self φ.crossing S.state)
  constructor
  · intro z w h
    funext S
    have h' := congrFun h (carry φ S)
    rw [isotopyMap_apply, isotopyMap_apply] at h'
    linear_combination (reorderSign φ.crossing S.state : R) * h' - (z S - w S) * key S
  · intro w
    refine ⟨fun S => w (carry φ S) * reorderSign φ.crossing S.state, funext fun S' => ?_⟩
    obtain ⟨S, rfl⟩ := (carry φ).surjective S'
    rw [isotopyMap_apply]
    linear_combination w (carry φ S) * key S

/-- Law. The map of an isotopy commutes with the differentials. -/
theorem differential_isotopyMap (z : EnhancedState D → R) :
    differential R D' (isotopyMap R φ z) = isotopyMap R φ (differential R D z) := by
  have key : ∀ S T : EnhancedState D, incidence D' (carry φ S) (carry φ T) =
      reorderSign φ.crossing S.state * reorderSign φ.crossing T.state * incidence D S T := by
    intro S T
    rw [incidence_eq_planarCube D.isPlanar, incidence_eq_planarCube D'.isPlanar]
    exact cubeIncidence_enhancedEquiv D.circleOf_surjective D'.circleOf_surjective
      (arc_surjective φ) (circleOf_arc_eq_iff φ)
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      (fun c => D'.edgeOf (c, 0)) (fun c => D'.edgeOf (c, 2)) _ _ mulCoeff_comm comulCoeff_comm
      (fun s c => (isIsoVia φ).circleOf_marked_cases s c)
      (fun s c hs hne => by
        rcases D.isPlanar.circleOf_merge_or_split s c hs with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
        · exact h2
        · exact absurd h1 hne) _ _
  funext S'
  obtain ⟨S, rfl⟩ := (carry φ).surjective S'
  rw [isotopyMap_apply, differential_apply, differential_apply, ← (carry φ).sum_comp,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [isotopyMap_apply, key]
  have h := congrArg (Int.cast : ℤ → R) (reorderSign_mul_self φ.crossing T.state)
  push_cast at h ⊢
  linear_combination (z T * reorderSign φ.crossing S.state * incidence D T S : R) * h

/-- The half turn of the standard diagram of the Hopf link, which exchanges its two crossings. -/
def hopfTurn : CodeIsotopy hopf hopf where
  crossing := Equiv.swap (0 : Fin 2) (1 : Fin 2)
  turn _ := 0
  loop := Equiv.refl _
  edge_eq := by decide
  isOver_eq := by decide

set_option maxRecDepth 100000 in
/-- Value. The half turn of the Hopf link diagram exchanges the smoothings of the two crossings
and the labels at corresponding ends.  The enhanced states with the `1`-smoothing at both
crossings get the sign `-1`, and the others the sign `1`. -/
theorem isotopyMap_hopfTurn : ∀ S S' : EnhancedState hopf,
    isotopyMap ℤ hopfTurn (fun T => if T = S then 1 else 0) S' =
      if S'.state (0 : Fin 2) = S.state (1 : Fin 2) ∧ S'.state (1 : Fin 2) = S.state (0 : Fin 2) ∧
          ∀ i : ZMod 4, S'.labelAt (.inl ((0 : Fin 2), i)) = S.labelAt (.inl ((1 : Fin 2), i)) ∧
            S'.labelAt (.inl ((1 : Fin 2), i)) = S.labelAt (.inl ((0 : Fin 2), i)) then
        if S.state (0 : Fin 2) = true ∧ S.state (1 : Fin 2) = true then -1 else 1
      else 0 := by
  decide +kernel

/-- The isotopy that exchanges the two circles of the unlink. -/
def exchange : CodeIsotopy (unlink 2) (unlink 2) where
  crossing := Equiv.refl _
  turn _ := 0
  loop := Equiv.swap (0 : Fin 2) (1 : Fin 2)
  edge_eq c := c.elim0
  isOver_eq c := c.elim0

set_option maxRecDepth 100000 in
/-- Value. The exchange of the two circles of the unlink exchanges their labels. -/
theorem isotopyMap_exchange : ∀ S S' : EnhancedState (unlink 2),
    isotopyMap ℤ exchange (fun T => if T = S then 1 else 0) S' =
      if S'.labelAt (.inr (0 : Fin 2)) = S.labelAt (.inr (1 : Fin 2)) ∧
        S'.labelAt (.inr (1 : Fin 2)) = S.labelAt (.inr (0 : Fin 2)) then 1 else 0 := by
  decide +kernel

/-- Non-example. No isotopy carries the standard diagram of the Hopf link to the unknot diagram
with two crossings: in the second diagram an arc leads back to the crossing at which it starts. -/
theorem isEmpty_codeIsotopy_hopf : IsEmpty (CodeIsotopy hopf twoCrossingUnknot) := by
  have key : ∀ (σ : Equiv.Perm (Fin 2)) (t : Fin 2 → ZMod 4), ¬ ∀ (c : Fin 2) (i : ZMod 4),
      twoCrossingUnknotEdge (σ c, i + t c) =
        (σ (hopfEdge (c, i)).1, (hopfEdge (c, i)).2 + t (hopfEdge (c, i)).1) := by
    decide
  exact ⟨fun φ => key φ.crossing φ.turn φ.edge_eq⟩

/-- Non-example. No isotopy carries the diagram of the left-handed trefoil to that of the
right-handed trefoil, which has the same arcs: the over strands would become under strands. -/
theorem isEmpty_codeIsotopy_trefoil : IsEmpty (CodeIsotopy trefoilLeft trefoilRight) := by
  have h : ¬ trefoilLeft.Iso trefoilRight := by decide +kernel
  exact not_nonempty_iff.1 fun h1 => h (nonempty_codeIsotopy_iff.1 h1)

end Published3.Khovanov.IsotopyMapSanity
