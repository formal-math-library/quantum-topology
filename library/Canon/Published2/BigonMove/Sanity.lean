/-
Tests for the second Reidemeister move at two given arcs.
-/
import Canon.Diagram.Reidemeister.Sanity
import Canon.Lemmas.Links2.BigonMove.Straight
import Canon.Published2.BigonMove

/-!
# Tests for `Published2.BigonMove`

* The move is a second Reidemeister move in the sense of `Diagram.PD.IsOmega2`, and with the
  directions of the strands an oriented one; it keeps the number of components and the writhe, and
  adds two crossings of opposite signs and two regions.
* Pushing one strand over another is pushing the other under the first.
* In the diagram of the unknot with one crossing, one loop pushed over the other gives the diagram
  with three crossings that the trefoil diagram becomes when one crossing is changed.
* The move does not give the diagram of the trefoil.  There are second Reidemeister moves that are
  made at no two arcs, on components without crossings.
-/

namespace Published2.BigonMove.BigonMoveSanity

open Diagram Diagram.PD Diagram.Example

variable (D : PD) (o : D.Orientation) {a b : D.Dart} (above : Bool) (hab : a ≠ b)
  (hface : D.nextCorner.SameCycle a b)

/-! ### The two new crossings -/

/-- An old dart keeps its label over or under. -/
theorem isOver_push_old (d : D.Dart) :
    (push D a b above hab hface).isOver (old d) = D.isOver d := by
  unfold push old
  simp only [Fin.addCases_left]

/-- The pushed strand passes the first new crossing along its darts `0` and `2`, over the other
strand or under it as prescribed. -/
theorem isOver_push_first (i : ZMod 4) :
    (push D a b above hab hface).isOver (first D.numCrossings i) =
      ((i == 0 || i == 2) == above) := by
  unfold push first
  simp only [Fin.addCases_right]
  rfl

/-- The pushed strand passes the second new crossing along its darts `1` and `3`, in the same way.
-/
theorem isOver_push_second (i : ZMod 4) :
    (push D a b above hab hface).isOver (second D.numCrossings i) =
      ((i == 1 || i == 3) == above) := by
  unfold push second
  simp only [Fin.addCases_right]
  rfl

/-- The two new crossings are the corners of a region with two sides: the arc that leaves the first
of them at its dart `3` ends at the dart `2` of the second, and the arc that leaves the second at
its dart `3` ends at the dart `2` of the first. -/
theorem edge_rot_push :
    (push D a b above hab hface).edge
        ((push D a b above hab hface).rot (first D.numCrossings 2)) = second D.numCrossings 2 ∧
      (push D a b above hab hface).edge
        ((push D a b above hab hface).rot (second D.numCrossings 2)) = first D.numCrossings 2 :=
  ⟨arcs_first D.edge a b 3, arcs_second D.edge a b 3⟩

/-- The two strands have different labels at the two corners of the new region: one of them is over
at both crossings. -/
theorem isOver_push_ne : (push D a b above hab hface).isOver (first D.numCrossings 2) ≠
    (push D a b above hab hface).isOver (second D.numCrossings 2) := by
  rw [isOver_push_first, isOver_push_second]
  revert above
  decide

/-- The strand through `a` is the one that is pushed: the arc that starts at `a` now ends at a new
crossing, and there it is over if `above` is true and under otherwise. -/
theorem isOver_edge_push :
    (push D a b above hab hface).isOver ((push D a b above hab hface).edge (old a)) = above := by
  have h : (push D a b above hab hface).edge (old a) = first D.numCrossings 0 :=
    (arcs_old D.edge a b a).trans (if_pos rfl)
  rw [h, isOver_push_first]
  cases above <;> rfl

/-! ### Erasing the two crossings -/

/-- No strand closes up when the strands are pulled straight through the two new crossings. -/
theorem closedStrands_push :
    (push D a b above hab hface).closedStrands
      [Fin.natAdd D.numCrossings 0, Fin.natAdd D.numCrossings 1] = 0 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := straight_second D.edge_edge D.edge_ne hab (ne_edge_of_sameCycle D hface)
  obtain ⟨⟨h3, h4⟩, -⟩ :=
    straight_first D.edge_edge D.edge_ne hab (ne_edge_of_sameCycle D hface) rfl
  exact sum_ite_eq_zero h1 h2 h3 h4

/-- The diagram before the move is the diagram after it with the two new crossings erased; the old
crossings and their darts keep their names. -/
theorem erasesVia_push :
    (push D a b above hab hface).ErasesVia
      [Fin.natAdd D.numCrossings 0, Fin.natAdd D.numCrossings 1] D (Fin.castAdd 2) fun _ => 0 := by
  refine ⟨?_, Fin.castAdd_injective _ _, fun b => ⟨fun hb c hc => ?_, fun hb => ?_⟩, fun c i => ?_,
    fun c i => ?_⟩
  · rw [closedStrands_push]
    rfl
  · rcases List.mem_pair.1 hb with h | h
    · exact old_ne_first (c, 0) 0 (Prod.ext (hc.trans h) rfl)
    · exact old_ne_second (c, 0) 0 (Prod.ext (hc.trans h) rfl)
  · rcases exists_cases (b, 0) with ⟨d, hd⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd (congrArg Prod.fst hd).symm (hb d.1)
    · exact List.mem_pair.2 (Or.inl (congrArg Prod.fst hi))
    · exact List.mem_pair.2 (Or.inr (congrArg Prod.fst hi))
  · rw [add_zero, add_zero]
    exact (straight_first D.edge_edge D.edge_ne hab (ne_edge_of_sameCycle D hface) rfl).2 (c, i)
  · rw [add_zero]
    exact isOver_push_old D above hab hface (c, i)

/-- An old dart keeps its direction. -/
theorem out_pushOrientation_old (d : D.Dart) :
    (pushOrientation D o a b above hab hface).out (old d) = o.out d :=
  directions_old o.out a b d

/-- The diagram before the move is the diagram after it with the two new crossings erased, also with
the directions of the strands. -/
theorem erasesCarrying_push :
    (push D a b above hab hface).ErasesCarrying
      [Fin.natAdd D.numCrossings 0, Fin.natAdd D.numCrossings 1] D
      (pushOrientation D o a b above hab hface).out o.out :=
  ⟨Fin.castAdd 2, fun _ => 0, erasesVia_push D above hab hface, fun c i => by
    rw [add_zero]
    exact out_pushOrientation_old D o above hab hface (c, i)⟩

/-- The diagram after the move is the diagram before it with two crossings added that are the
corners of a region with two sides. -/
theorem addsBigon_push : AddsBigon D (push D a b above hab hface) :=
  ⟨first D.numCrossings 2, second D.numCrossings 2, fun h => first_ne_second 2 2 (Prod.ext h rfl),
    (edge_rot_push D above hab hface).1, (edge_rot_push D above hab hface).2,
    isOver_push_ne D above hab hface, Fin.castAdd 2, fun _ => 0, erasesVia_push D above hab hface⟩

/-! ### A second Reidemeister move -/

/-- The diagrams before and after the move differ by a second Reidemeister move. -/
theorem isOmega2_push : D.IsOmega2 (push D a b above hab hface) :=
  ⟨Or.inl (addsBigon_push D above hab hface), Reidemeister.sameGenus_all _ _⟩

/-- With the directions of the strands the move is an oriented second Reidemeister move. -/
theorem isOrientedReidemeisterMove_push :
    ∃ σ, IsOrientedReidemeisterMove (.inr (.inl σ)) ⟨D, o⟩
      ⟨push D a b above hab hface, pushOrientation D o a b above hab hface⟩ := by
  refine Reidemeister.exists_isOrientedReidemeisterMove_of_bigon
    (X := ⟨D, o⟩) (Y := ⟨push D a b above hab hface, pushOrientation D o a b above hab hface⟩)
    (a := first D.numCrossings 2) (b := second D.numCrossings 2)
    (fun h => first_ne_second 2 2 (Prod.ext h rfl)) (edge_rot_push D above hab hface).1
    (edge_rot_push D above hab hface).2 (isOver_push_ne D above hab hface)
    (erasesCarrying_push D o above hab hface) fun b => le_rfl

/-- The move keeps the number of components. -/
theorem numComponents_push : (push D a b above hab hface).numComponentsB = D.numComponentsB :=
  (Reidemeister.addsBigon_counts (addsBigon_push D above hab hface)).2.symm

/-- The sign of an old crossing does not change. -/
theorem sign_push_old (c : D.Crossing) :
    (push D a b above hab hface).sign (pushOrientation D o a b above hab hface) (Fin.castAdd 2 c) =
      D.sign o c := by
  have h0 : (pushOrientation D o a b above hab hface).out (Fin.castAdd 2 c, 0) = o.out (c, 0) :=
    directions_old o.out a b (c, 0)
  have h1 : (pushOrientation D o a b above hab hface).out (Fin.castAdd 2 c, 1) = o.out (c, 1) :=
    directions_old o.out a b (c, 1)
  have h2 : (push D a b above hab hface).oddOver (Fin.castAdd 2 c) = D.oddOver c :=
    isOver_push_old D above hab hface (c, 1)
  unfold PD.sign
  rw [h0, h1, h2]

/-- The two new crossings have opposite signs. -/
theorem sign_push_new :
    (push D a b above hab hface).sign (pushOrientation D o a b above hab hface)
        (Fin.natAdd D.numCrossings 0) +
      (push D a b above hab hface).sign (pushOrientation D o a b above hab hface)
        (Fin.natAdd D.numCrossings 1) = 0 := by
  exact Reidemeister.sign_add_sign_of_bigon (push D a b above hab hface) _ (first D.numCrossings 2)
    (second D.numCrossings 2) (edge_rot_push D above hab hface).1
    (edge_rot_push D above hab hface).2 (isOver_push_ne D above hab hface)

/-- The move keeps the writhe. -/
theorem writhe_push :
    (push D a b above hab hface).writhe (pushOrientation D o a b above hab hface) = D.writhe o := by
  have h := sign_push_new D o above hab hface
  unfold PD.writhe
  refine (Fin.sum_univ_add (a := D.numCrossings) (b := 2) _).trans ?_
  rw [Fin.sum_univ_two, h, add_zero]
  exact Finset.sum_congr rfl fun c _ => sign_push_old D o above hab hface c

/-- Pushing the strand of `a` over the strand of `b` is, up to the order of the two new crossings,
pushing the strand of `b` under the strand of `a`. -/
theorem push_comm :
    (push D a b above hab hface).Iso (push D b a (!above) hab.symm hface.symm) := by
  have hab' := ne_edge_of_sameCycle D hface
  have hea : D.edge a ≠ b := fun h => hab' (by rw [← h, D.edge_edge])
  have heab : D.edge a ≠ D.edge b := fun h => hab (by rw [← D.edge_edge a, h, D.edge_edge])
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have k1 : ∀ (t : Bool) (j : ZMod 4), ((j == 1 || j == 3) == !t) = ((j == 0 || j == 2) == t) := by
    decide
  have k2 : ∀ (t : Bool) (j : ZMod 4), ((j == 0 || j == 2) == !t) = ((j == 1 || j == 3) == t) := by
    decide
  let e : Equiv.Perm (Fin (D.numCrossings + 2)) :=
    Equiv.swap (Fin.natAdd D.numCrossings 0) (Fin.natAdd D.numCrossings 1)
  let σ : Fin (D.numCrossings + 2) × ZMod 4 → Fin (D.numCrossings + 2) × ZMod 4 :=
    fun x => (e x.1, x.2)
  have σ0 : ∀ d, σ (old d) = old d := fun d => Prod.ext (Equiv.swap_apply_of_ne_of_ne
    (fun h => old_ne_first d d.2 (Prod.ext h rfl))
    fun h => old_ne_second d d.2 (Prod.ext h rfl)) rfl
  have σ1 : ∀ i, σ (first D.numCrossings i) = second D.numCrossings i := fun i =>
    Prod.ext (Equiv.swap_apply_left _ _) rfl
  have σ2 : ∀ i, σ (second D.numCrossings i) = first D.numCrossings i := fun i =>
    Prod.ext (Equiv.swap_apply_right _ _) rfl
  have key : ∀ x, arcs D.edge b a (σ x) = σ (arcs D.edge a b x) := by
    intro x
    rcases exists_cases x with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [σ0, arcs_old, arcs_old]
      by_cases h1 : d = a
      · rw [h1, if_neg hab, if_neg (D.edge_ne a).symm, if_pos rfl, if_pos rfl, σ1]
      by_cases h2 : d = D.edge b
      · rw [h2, if_neg (D.edge_ne b), if_neg heab.symm, if_neg hab'.symm, if_pos rfl,
          if_neg hab'.symm, if_pos rfl, σ1]
      by_cases h3 : d = b
      · rw [if_pos h3, if_neg h1, if_neg h2, if_pos h3, σ2]
      by_cases h4 : d = D.edge a
      · rw [if_neg h3, if_pos h4, if_neg h1, if_neg h2, if_neg h3, if_pos h4, σ2]
      · rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h3,
          if_neg h4, σ0]
    · rw [σ1, arcs_second, arcs_first]
      rcases hi i with rfl | rfl | rfl | rfl
      · exact (σ0 _).symm
      · exact (σ0 _).symm
      · exact (σ2 _).symm
      · exact (σ2 _).symm
    · rw [σ2, arcs_second, arcs_first]
      rcases hi i with rfl | rfl | rfl | rfl
      · exact (σ0 _).symm
      · exact (σ0 _).symm
      · exact (σ1 _).symm
      · exact (σ1 _).symm
  have label : ∀ x, (push D b a (!above) hab.symm hface.symm).isOver (σ x) =
      (push D a b above hab hface).isOver x := by
    intro x
    rcases exists_cases x with ⟨d, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [σ0, isOver_push_old, isOver_push_old]
    · rw [σ1, isOver_push_second, isOver_push_first]
      exact k1 above i
    · rw [σ2, isOver_push_second, isOver_push_first]
      exact k2 above i
  refine ⟨rfl, e, fun _ => 0, fun c i => ?_, fun c i => ?_⟩
  · rw [add_zero, add_zero]
    exact key (c, i)
  · rw [add_zero]
    exact label (c, i)

/-! ### Examples -/

/-- The two loops of the diagram of the unknot with one negative crossing run along one region. One
of them pushed over or under the other gives the diagram of the trefoil with one crossing changed.
-/
theorem push_kinkNeg : ∀ above,
    (push kinkNeg ((0 : Fin 1), 0) ((0 : Fin 1), 2) above (by decide) (by decide)).Iso
      trefoilChanged := by
  decide

/-- With the other sign of the crossing the move gives the mirror image. -/
theorem push_kink : ∀ above,
    (push kink ((0 : Fin 1), 0) ((0 : Fin 1), 2) above (by decide) (by decide)).Iso
      trefoilChanged.mirror := by
  decide

/-- The move does not give the diagram of the trefoil, in which the crossings alternate. -/
theorem not_iso_trefoil : ∀ (a b : kink.Dart) above hab hface,
    ¬ (push kink a b above hab hface).Iso trefoilLeft ∧
      ¬ (push kink a b above hab hface).Iso trefoilRight := by
  decide +kernel

/-- The second Reidemeister move that makes two circles overlap joins two components without
crossings, so it is made at no two arcs that end at crossings. -/
theorem isOmega2_unlink : (unlink 2).IsOmega2 splitPair ∧ ∀ (a b : (unlink 2).Dart) above hab hface,
    ¬ (push (unlink 2) a b above hab hface).Iso splitPair := by
  decide

end Published2.BigonMove.BigonMoveSanity
