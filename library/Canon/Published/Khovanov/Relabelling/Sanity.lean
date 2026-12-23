/-
Tests for the map between the Khovanov chain groups of two codes of one diagram.
-/
import Canon.Published.Khovanov.Relabelling
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Links.Khovanov.Relabelling
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the change of the order of the crossings in the Khovanov complex

The sign of an enhanced state is the sign of the permutation by which the two orders of its
`1`-smoothed crossings differ.  The map between the chain groups is bijective and commutes with the
differentials; it is the identity for the identical relabelling, and the map of a composite is the
composite of the maps.  For the Hopf link with its two crossings exchanged the enhanced states with
two `1`-smoothings change their sign and the others do not; without this sign the map would not
commute with the differentials.
-/

namespace Published.Khovanov.RelabellingSanity

open Diagram KhovanovB KhovanovB.CubeRelabel Diagram.Example

variable {D D' D'' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
  {e' : D'.Crossing ≃ D''.Crossing} {r' : D'.Crossing → ZMod 4}

/-! ### The sign of a state -/

/-- Property (the definition of the source). Number the `1`-smoothed crossings of a state in the
order of `D`, by `a`, and their images in the order of `D'`, by `b`.  If `σ` is the permutation by
which the two numberings differ, the sign of the state is the sign of `σ`. -/
theorem orderSign_eq_sign (e : D.Crossing ≃ D'.Crossing) (s : D.State) {k : ℕ}
    (a : Fin k → D.Crossing) (b : Fin k → D'.Crossing) (ha : StrictMono a) (hb : StrictMono b)
    (hs : ∀ c, s c = true ↔ c ∈ Set.range a) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i, e (a i) = b (σ i)) : orderSign e s = Equiv.Perm.sign σ := by
  have h1 : (Finset.univ.filter fun p : D.Crossing × D.Crossing =>
        p.1 < p.2 ∧ s p.1 = true ∧ s p.2 = true ∧ e p.2 < e p.1).card =
      ((Finset.univ.sigma fun j : Fin k => Finset.Iio j).filter fun p => ¬ σ p.2 < σ p.1).card := by
    refine (Finset.card_bij (fun p _ => (a p.2, a p.1)) ?_ ?_ ?_).symm
    · rintro ⟨j, i⟩ h
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and,
        not_lt] at h ⊢
      refine ⟨ha h.1, (hs _).2 ⟨i, rfl⟩, (hs _).2 ⟨j, rfl⟩, ?_⟩
      rw [hσ, hσ]
      exact hb (lt_of_le_of_ne h.2 fun H => ne_of_gt h.1 (σ.injective H))
    · rintro ⟨j, i⟩ - ⟨j', i'⟩ - h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl := ha.injective h1
      obtain rfl := ha.injective h2
      rfl
    · rintro ⟨c, c'⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨i, rfl⟩ := (hs _).1 h2
      obtain ⟨j, rfl⟩ := (hs _).1 h3
      rw [hσ, hσ] at h4
      refine ⟨⟨j, i⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and,
        not_lt]
      exact ⟨ha.lt_iff_lt.1 h1, (hb.lt_iff_lt.1 h4).le⟩
  rw [orderSign, h1, Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_sigma', Finset.prod_ite]
  simp

/-- The sign of a state for a composite of two relabellings is the product of its signs. -/
theorem orderSign_trans (e : D.Crossing ≃ D'.Crossing) (e' : D'.Crossing ≃ D''.Crossing)
    (s : D.State) : orderSign (e.trans e') s = orderSign e s * orderSign e' (s ∘ e.symm) := by
  have h0 : ∀ {n m : ℕ} (π : Fin n ≃ Fin m), reorderSign π (fun _ => false) = 1 := by
    intro n m π
    have h0 : inversions π (fun _ => false) = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ H => Bool.false_ne_true H.2.1)
    rw [reorderSign, h0, pow_zero]
  have key : ∀ T : Finset D.Crossing, reorderSign (e.trans e') (fun c => decide (c ∈ T)) =
      reorderSign e (fun c => decide (c ∈ T)) *
        reorderSign e' (relabelState e fun c => decide (c ∈ T)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h1 : (relabelState e fun c => decide (c ∈ (∅ : Finset D.Crossing))) =
          fun _ => false := rfl
      rw [h1]
      exact (h0 _).trans (by rw [h0, mul_one]; exact (h0 _).symm)
    | insert c T hc ih =>
      have hu : (fun c' => decide (c' ∈ insert c T)) =
          Function.update (fun c' => decide (c' ∈ T)) c true := by
        funext c'
        by_cases h : c' = c
        · subst h
          simp
        · simp [h]
      have hf : (fun c' => decide (c' ∈ T)) c = false := decide_eq_false hc
      have hf' : relabelState e (fun c' => decide (c' ∈ T)) (e c) = false := by
        rw [relabelState_apply, Equiv.symm_apply_apply]
        exact hf
      rw [hu, relabelState_update, reorderSign_update _ _ c hf, reorderSign_update _ _ c hf,
        reorderSign_update _ _ (e c) hf', ih]
      have h1 := edgeSign_mul_self (relabelState e fun c' => decide (c' ∈ T)) (e c)
      have h2 : CubeCommutes.edgeSign
          (relabelState (e.trans e') fun c' => decide (c' ∈ T)) ((e.trans e') c) =
          CubeCommutes.edgeSign (relabelState e'
            (relabelState e fun c' => decide (c' ∈ T))) (e' (e c)) := rfl
      rw [h2]
      linear_combination (-(reorderSign e (fun c' => decide (c' ∈ T)) *
        reorderSign e' (relabelState e fun c' => decide (c' ∈ T)) *
        CubeCommutes.edgeSign (fun c' => decide (c' ∈ T)) c * CubeCommutes.edgeSign
          (relabelState e' (relabelState e fun c' => decide (c' ∈ T))) (e' (e c)))) * h1
  have hs : s = fun c => decide (c ∈ Finset.univ.filter fun c => s c = true) := by
    funext c
    simp
  rw [hs]
  exact key _

/-! ### The map between the chain groups -/

/-- Property. The basis vector of an enhanced state goes to the basis vector of the corresponding
enhanced state, with the sign of the state. -/
theorem relabelChains_single (R : Type) [CommRing R] (h : D.IsIsoVia D' e r)
    (x : EnhancedState D) :
    relabelChains R h (Pi.single x 1) =
      (orderSign e x.state : R) • Pi.single (mapState h x) (1 : R) := by
  funext y
  obtain ⟨y, rfl⟩ := (stateEquiv h).surjective y
  change relabelChains R h (Pi.single x 1) (mapState h y) =
    (orderSign e x.state : R) * (Pi.single (mapState h x) (1 : R) : _ → R) (mapState h y)
  rw [relabelChains_apply_mapState]
  by_cases hy : y = x
  · subst hy
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : mapState h y ≠ mapState h x := fun H => hy ((stateEquiv h).injective H)
    rw [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hne, mul_zero, mul_zero]

/-- Property. The map between the chain groups is an isomorphism of complexes: it is bijective and
commutes with the differentials. -/
theorem relabelChains_isomorphism (R : Type) [CommRing R] (h : D.IsIsoVia D' e r) :
    Function.Bijective (relabelChains R h) ∧
      relabelChains R h ∘ₗ differential R D = differential R D' ∘ₗ relabelChains R h :=
  ⟨(relabelEquiv R h).bijective, LinearMap.ext (relabelChains_differential R h)⟩

/-- Property. The identical relabelling gives the identity of the chain group. -/
theorem relabelChains_refl (R : Type) [CommRing R]
    (h : D.IsIsoVia D (Equiv.refl _) fun _ => 0) : relabelChains R h = LinearMap.id := by
  have hx : ∀ x : EnhancedState D, mapState h x = x := by
    intro x
    refine (EnhancedState.eq_iff_label _ _).2 ⟨rfl, fun d => ?_, fun l => rfl⟩
    have hd : h.dartEquiv d = d := by simp [PD.IsIsoVia.dartEquiv_apply]
    have h1 := mapState_label_dart h x d
    rwa [hd] at h1
  have hs : ∀ s : D.State, orderSign (Equiv.refl D.Crossing) s = 1 := by
    intro s
    have h0 : (Finset.univ.filter fun p : D.Crossing × D.Crossing => p.1 < p.2 ∧ s p.1 = true ∧
        s p.2 = true ∧ Equiv.refl D.Crossing p.2 < Equiv.refl D.Crossing p.1).card = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ H => lt_asymm H.1 H.2.2.2)
    rw [orderSign, h0, pow_zero]
  refine LinearMap.ext fun f => funext fun x => ?_
  have h1 := relabelChains_apply_mapState R h f x
  rw [hx, hs, Int.cast_one, one_mul] at h1
  exact h1

/-- Property (the isomorphisms are natural). The map of a composite of two relabellings is the
composite of their maps. -/
theorem relabelChains_trans (R : Type) [CommRing R] (h : D.IsIsoVia D' e r)
    (h' : D'.IsIsoVia D'' e' r') :
    relabelChains R (h.trans h') = relabelChains R h' ∘ₗ relabelChains R h := by
  have hx : ∀ x : EnhancedState D, mapState (h.trans h') x = mapState h' (mapState h x) := by
    intro x
    refine (EnhancedState.eq_iff_label _ _).2 ⟨rfl, fun d => ?_, fun l => rfl⟩
    obtain ⟨d, rfl⟩ := (h.trans h').dartEquiv.surjective d
    rw [mapState_label_dart]
    have hd : (h.trans h').dartEquiv d = h'.dartEquiv (h.dartEquiv d) :=
      Prod.ext rfl (add_assoc _ _ _).symm
    rw [hd, mapState_label_dart, mapState_label_dart]
  refine LinearMap.ext fun f => funext fun y => ?_
  obtain ⟨x, rfl⟩ := (stateEquiv (h.trans h')).surjective y
  change relabelChains R (h.trans h') f (mapState (h.trans h') x) =
    relabelChains R h' (relabelChains R h f) (mapState (h.trans h') x)
  rw [relabelChains_apply_mapState, hx, relabelChains_apply_mapState,
    relabelChains_apply_mapState, orderSign_trans]
  change _ = (orderSign e' (x.state ∘ e.symm) : R) * _
  push_cast
  ring

/-! ### The Hopf link with its two crossings exchanged -/

/-- The exchange of the two crossings of the diagram of the Hopf link. -/
def swap : hopf.Crossing ≃ hopf.Crossing := Equiv.swap (0 : Fin 2) (1 : Fin 2)

/-- The exchange of the two crossings is a relabelling of the diagram of the Hopf link. -/
theorem hopfSwap : hopf.IsIsoVia hopf swap fun _ => 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · change ∀ (c : Fin 2) (i : ZMod 4), _
    decide
  · change ∀ (c : Fin 2) (i : ZMod 4), _
    decide

/-- A state of the diagram of the Hopf link, by the smoothings of its two crossings. -/
def st (a b : Bool) : hopf.State := ![a, b]

/-- The enhanced state of the Hopf link over a state `s` in which the circle through the first dart
has the label `x` if `l` is true, and all other circles have the label `1`. -/
def gen (s : hopf.State) (l : Bool) : EnhancedState hopf :=
  ⟨s, fun C => l && decide (C = hopf.dartCircle s ((0 : Fin 2), 0))⟩

/-- Value. The exchange of the two crossings changes the sign of the state in which both have the
`1`-smoothing. -/
theorem orderSign_true_true : orderSign swap (st true true) = -1 := by decide

/-- Value. The exchange of the two crossings keeps the sign of the other three states. -/
theorem orderSign_others : orderSign swap (st false false) = 1 ∧
    orderSign swap (st true false) = 1 ∧ orderSign swap (st false true) = 1 := by decide

/-- The cyclic permutation of the three crossings of the diagram of the trefoil. -/
def rotate : trefoilRight.Crossing ≃ trefoilRight.Crossing := finRotate 3

/-- Value. A cyclic permutation of three `1`-smoothed crossings, in either direction, is even and
keeps the sign of the state. -/
theorem orderSign_rotate : orderSign rotate (fun _ => true) = 1 ∧
    orderSign rotate.symm (fun _ => true) = 1 := by decide

/-- Value. The exchange of the two crossings sends the enhanced state in which the first crossing
alone has the `1`-smoothing to the one in which the second does. -/
theorem mapState_one : mapState hopfSwap (gen (st true false) true) = gen (st false true) true := by
  decide

/-- Value. The exchange of the two crossings keeps the enhanced state with two `1`-smoothings and
all labels `1`, and exchanges those in which one of the two circles has the label `x`. -/
theorem mapState_two :
    mapState hopfSwap (gen (st true true) false) = gen (st true true) false ∧
      mapState hopfSwap (gen (st true true) true) ≠ gen (st true true) false := by
  decide

/-- Value. The exchange of the two crossings sends the chain `x` of the enhanced state with two
`1`-smoothings and all labels `1` to `-x`. -/
theorem relabelChains_hopfSwap :
    relabelChains ℤ hopfSwap (Pi.single (gen (st true true) false) 1) =
      -Pi.single (gen (st true true) false) 1 := by
  rw [relabelChains_single, mapState_two.1]
  have h1 : orderSign swap (gen (st true true) false).state = -1 := orderSign_true_true
  rw [h1]
  simp

/-- Fails without the sign. The bijection of the enhanced states that the exchange of the two
crossings of the Hopf link gives does not commute with the differential: an entry of its matrix
changes its sign. -/
theorem incidence_hopfSwap :
    incidence hopf (gen (st true false) false) (gen (st true true) true) = -1 ∧
      incidence hopf (mapState hopfSwap (gen (st true false) false))
        (mapState hopfSwap (gen (st true true) true)) = 1 := by
  constructor <;> decide

end Published.Khovanov.RelabellingSanity
