/-
Tests for Khovanov's chain map of the second Reidemeister move.
-/
import Canon.Published3.Khovanov.BigonMap
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Links3.Khovanov.BigonHomology

/-!
# Tests for `Published3.Khovanov.bigonMap`

* For every second Reidemeister move the map sends cycles to cycles and induces an isomorphism of
  Khovanov homology in every bidegree.
* On the diagram of the unknot with two crossings, one strand passing over the other at both, the
  map is computed on the labels `1` and `x`.
* The trefoil diagram with one crossing changed has a face for a second move and one more crossing.
  There the map commutes with the differentials.
* The Hopf link diagram with two crossings has no such face.  The mirror image of the changed
  trefoil diagram has one, but there the two crossings are numbered in the other order.
-/

namespace Published3.Khovanov.BigonMapSanity

open Diagram Diagram.Example KhovanovB

/-- Law. For a second Reidemeister move, the map sends cycles to cycles, and the map that it induces
in homology is an isomorphism in every bidegree. -/
theorem exists_homology_equiv {R : Type*} [CommRing R] {D : PD} {a b : D.Dart}
    {a' : (D.resolve b.1 true).Crossing} (h : IsBigon D a b a')
    (o' : D.Orientation) (o : ((D.resolve b.1 true).resolve a' false).Orientation)
    (ho : ∀ (k : ((D.resolve b.1 true).resolve a' false).Crossing) (k' : D.Crossing) (r : ZMod 4),
      (k' : ℕ) = k + 2 → o.out (k, r) = o'.out (k', r)) (i j : ℤ) :
    ∃ e : homology R ((D.resolve b.1 true).resolve a' false) o i j ≃ₗ[R] homology R D o' i j,
      ∀ z : shiftedCycles R ((D.resolve b.1 true).resolve a' false) o i j,
        ∃ hz, e (cycleClass R _ o i j z) =
          cycleClass R D o' i j ⟨bigonMap R h o z.1, hz⟩ :=
  exists_homologyEquiv_bigonMap h o' o ho i j

/-- The unknot diagram with two crossings, one strand passing over the other at both, has a face at
which a second move can be undone. -/
theorem isBigon_twoCrossingUnknot :
    IsBigon twoCrossingUnknot ((1 : Fin 2), (1 : ZMod 4)) ((0 : Fin 2), (0 : ZMod 4)) (0 : Fin 1) :=
  ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- Value. On the unknot diagram with two crossings, the image of the label `l` of the unknot is `l`
itself, over the smoothing that undoes the move, plus `1 ⊗ x + x ⊗ 1` for `l = 1` and `x ⊗ x` for
`l = x`, over the smoothing with the small circle, which has the label `1`. -/
theorem bigonMap_twoCrossingUnknot : ∀ (l : Bool) (S : EnhancedState twoCrossingUnknot),
    bigonMap ℤ isBigon_twoCrossingUnknot
        ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
        (fun T => if T.label (Sum.inr (0 : Fin 1)) = l then 1 else 0) S =
      match S.state (0 : Fin 2), S.state (1 : Fin 2) with
      | true, false =>
        if S.label (twoCrossingUnknot.dartCircle S.state ((0 : Fin 2), (2 : ZMod 4))) = l
          then 1 else 0
      | false, true =>
        match S.label (twoCrossingUnknot.dartCircle S.state ((1 : Fin 2), (1 : ZMod 4))), l,
            S.label (twoCrossingUnknot.dartCircle S.state ((0 : Fin 2), (2 : ZMod 4))),
            S.label (twoCrossingUnknot.dartCircle S.state ((1 : Fin 2), (0 : ZMod 4))) with
        | false, false, false, true => 1
        | false, false, true, false => 1
        | false, true, true, true => 1
        | _, _, _, _ => 0
      | _, _ => 0 := by
  decide +kernel

/-- The trefoil diagram with one crossing changed, a diagram of the unknot: one strand passes over
the other one at the crossings `0` and `1`. -/
def looseTrefoil : PD :=
  ⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne,
    PD.overOfOdd ![true, false, true], PD.overOfOdd_rot _, 0⟩

/-- In the trefoil diagram with one crossing changed, the crossings `0` and `1` are the corners of a
face at which a second move can be undone. -/
theorem isBigon_looseTrefoil :
    IsBigon looseTrefoil ((1 : Fin 3), (2 : ZMod 4)) ((0 : Fin 3), (0 : ZMod 4)) (0 : Fin 2) :=
  ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- An orientation of the trefoil diagram with one crossing changed. -/
def looseTrefoilOrientation : looseTrefoil.Orientation :=
  ⟨outOf fun _ => 2, by decide, by decide, fun i => i.elim0⟩

/-- The directions of the trefoil diagram with one crossing changed, on the diagram with one
crossing from which it arises by a second move. -/
def undoneOrientation :
    ((looseTrefoil.resolve (0 : Fin 3) true).resolve (0 : Fin 2) false).Orientation where
  out := fun d : Fin 1 × ZMod 4 => looseTrefoilOrientation.out ((2 : Fin 3), d.2)
  out_edge := by decide
  out_opp := by decide
  loopDir _ := true

/-- Two linear maps of chains agree if they agree on the basis vectors. -/
theorem eq_of_forall_basis {X Y : Type*} [Fintype X] [DecidableEq X]
    {f g : (X → ℤ) →ₗ[ℤ] (Y → ℤ)}
    (h : ∀ (x : X) (y : Y), f (fun u => if u = x then 1 else 0) y =
      g (fun u => if u = x then 1 else 0) y) : f = g := by
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring (funext fun y => ?_)
  have hx : (Pi.single x 1 : X → ℤ) = fun u => if u = x then 1 else 0 := by
    funext u
    rw [Pi.single_apply]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.single_apply, hx]
  exact h x y

set_option maxRecDepth 100000 in
/-- Law. The map commutes with the differentials: here for the trefoil diagram with one crossing
changed. -/
theorem differential_comp_bigonMap :
    differential ℤ looseTrefoil ∘ₗ bigonMap ℤ isBigon_looseTrefoil undoneOrientation =
      bigonMap ℤ isBigon_looseTrefoil undoneOrientation ∘ₗ
        differential ℤ ((looseTrefoil.resolve (0 : Fin 3) true).resolve (0 : Fin 2) false) := by
  apply eq_of_forall_basis
  decide +kernel

/-- Non-example. The Hopf link diagram with two crossings has faces with two sides, but at each of
them either strand passes over once: no second move can be undone there. -/
theorem not_isBigon_hopf (a b : hopf.Dart) (a' : (hopf.resolve b.1 true).Crossing) :
    ¬ IsBigon hopf a b a' := fun h => by
  have key : ∀ a b : hopf.Dart, ¬ (hopf.edge (hopf.rot a) = b ∧ hopf.edge (hopf.rot b) = a ∧
      hopf.isOver a = true ∧ hopf.isOver b = false) := by
    decide
  exact key a b ⟨h.edge_rot_left, h.edge_rot_right, h.isOver_left, h.isOver_right⟩

/-- Non-example. In the mirror image of the trefoil diagram with one crossing changed, the corner
on the over strand is the one at the crossing `0`: the crossings are not numbered as the map asks.
-/
theorem not_isBigon_mirror (a b : looseTrefoil.mirror.Dart)
    (a' : (looseTrefoil.mirror.resolve b.1 true).Crossing) :
    ¬ IsBigon looseTrefoil.mirror a b a' := fun h => by
  have key : ∀ a b : looseTrefoil.mirror.Dart,
      ¬ (looseTrefoil.mirror.edge (looseTrefoil.mirror.rot a) = b ∧
        looseTrefoil.mirror.edge (looseTrefoil.mirror.rot b) = a ∧
        looseTrefoil.mirror.isOver a = true ∧ looseTrefoil.mirror.isOver b = false ∧
        (b.1 : ℕ) = 0 ∧ (a.1 : ℕ) = 1) := by
    decide
  exact key a b ⟨h.edge_rot_left, h.edge_rot_right, h.isOver_left, h.isOver_right, h.val_right,
    h.val_left⟩

end Published3.Khovanov.BigonMapSanity
