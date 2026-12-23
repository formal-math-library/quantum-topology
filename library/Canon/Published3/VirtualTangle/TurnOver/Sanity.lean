/-
Tests for turning a virtual tangle diagram over.
-/
import Canon.Published3.VirtualTangle.TurnOver
import Canon.Lemmas.Diagram.TurnOver
import Canon.Lemmas.Khovanov.ArcAlgebra.Mirror

/-!
# Tests for turning a tangle diagram over

* Turning over twice gives the diagram back, and two records of one diagram are turned over to two
  records of one diagram.  A diagram that can be drawn without virtual crossings keeps this
  property.
* A crossing and the two crossingless diagrams with four ends are not changed.
* A curl on the lower strand goes to a curl on the upper strand.
* The trefoil, seen from behind, is the trefoil and not its mirror image.
-/

namespace Published3.VirtualTangleDiagram.TurnOverSanity

open BarNatan BarNatan.TangleDiagram

variable {k : ℕ}

/-- Arcs whose points are counted backwards twice are the arcs. -/
theorem reverseArcs_reverseArcs {n : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) k) :
    reverseArcs (reverseArcs A) = A := by
  obtain ⟨p, hp, hp', l⟩ := A
  have h : (fun x => backwards (backwards (p (backwards (backwards x))))) = p := by
    funext x
    rw [backwards_backwards, backwards_backwards]
  simp only [reverseArcs]
  congr 1

/-- Property. Turning over twice gives the diagram back. -/
theorem turnOver_turnOver (D : VirtualTangleDiagram k) : D.turnOver.turnOver = D :=
  congrArg (fun A => (⟨D.numCrossings, A, D.oddOver⟩ : VirtualTangleDiagram k))
    (reverseArcs_reverseArcs D.arcs)

/-- Counting backwards after a renumbering of the crossings and of their darts. -/
theorem backwards_relabel {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)
    (x : ArcEnd (Fin n) (fun _ => 4) k) :
    backwards (relabel e r x) = relabel e (fun c => -r c) (backwards x) := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · have key : ∀ a b : Fin 4, Fin.rev (a + b) = Fin.rev a + -b := by decide
    exact congrArg (fun p => (Sum.inr ⟨e c, p⟩ : ArcEnd (Fin n') (fun _ => 4) k)) (key p (r c))

/-- Property. Two records of one diagram are turned over to two records of one diagram. -/
theorem isIso_turnOver {D D' : VirtualTangleDiagram k} (h : IsIso D D') :
    IsIso D.turnOver D'.turnOver := by
  obtain ⟨hl, e, r, h, ho⟩ := h
  have key : ∀ a : Fin 4, (-a = 1 ∨ -a = 3) ↔ (a = 1 ∨ a = 3) := by decide
  have hx : ∀ x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k,
      backwards (D'.arcs.pair (backwards (relabel e (fun c => -r c) x))) =
        relabel e (fun c => -r c) (backwards (D.arcs.pair (backwards x))) := fun x => by
    rw [← backwards_relabel, ← h, backwards_relabel]
    simp
  refine ⟨hl, e, fun c => -r c, hx, fun c => ?_⟩
  exact (ho c).trans (congrArg (fun b => D.oddOver c != b) (decide_eq_decide.2 (key (r c)).symm))

/-- Counting backwards, as a permutation of the marked points. -/
def backwardsEquiv (n k : ℕ) : Equiv.Perm (ArcEnd (Fin n) (fun _ => 4) k) :=
  ⟨backwards, backwards, backwards_backwards, backwards_backwards⟩

/-- Counted backwards, the circles are run through in the opposite direction. -/
theorem rotPerm_backwards {n : ℕ} (x : ArcEnd (Fin n) (fun _ => 4) k) :
    ArcDiagram.rotPerm (Fin n) (fun _ => 4) k (backwards x) =
      backwards ((ArcDiagram.rotPerm (Fin n) (fun _ => 4) k)⁻¹ x) := by
  rcases x with q | ⟨c, p⟩
  · refine congrArg Sum.inl ((Equiv.symm_apply_eq _).2 ?_)
    rw [TangleB.PD.finRotate_rev]
    exact congrArg Fin.rev ((finRotate k).symm_apply_apply q).symm
  · exact congrArg (fun p => (Sum.inr ⟨c, p⟩ : ArcEnd (Fin n) (fun _ => 4) k))
      (TangleB.PD.finRotate_rev p)

/-- Arcs that can be drawn in the disc can be drawn there with the points counted backwards. -/
theorem isDrawable_reverseArcs {n : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) k) :
    (reverseArcs A).IsDrawable ↔ A.IsDrawable := by
  have hp : ∀ x, (reverseArcs A).pairPerm (backwardsEquiv n k x) =
      backwardsEquiv n k (A.pairPerm x) := fun x =>
    congrArg (fun y => backwards (A.pair y)) (backwards_backwards x)
  have h1 : (reverseArcs A).numFaces = A.numFaces := by
    have h : (ArcDiagram.rotPerm (Fin n) (fun _ => 4) k)⁻¹ * A.pairPerm =
        (A.pairPerm * ArcDiagram.rotPerm (Fin n) (fun _ => 4) k)⁻¹ := by
      rw [mul_inv_rev]
      exact congrArg _ (Equiv.ext fun x => (A.pairPerm.symm_apply_eq.2 (A.pair_pair x).symm).symm)
    unfold ArcDiagram.numFaces
    rw [Diagram.numCycles_eq_of_conj A.pairPerm (_ * A.pairPerm) (A.pairPerm * _) fun _ => rfl,
      ← Diagram.numCycles_inv (A.pairPerm * _), ← h]
    refine (Diagram.numCycles_eq_of_conj (backwardsEquiv n k) _ _ fun x => ?_).symm
    rw [Equiv.Perm.mul_apply, hp]
    exact rotPerm_backwards _
  have h2 : Diagram.numCycles (reverseArcs A).pairPerm = Diagram.numCycles A.pairPerm :=
    (Diagram.numCycles_eq_of_conj (backwardsEquiv n k) _ _ hp).symm
  have hc : ∀ x : ArcEnd (Fin n) (fun _ => 4) k,
      ArcDiagram.circle (backwards x) = ArcDiagram.circle x := by
    rintro (q | ⟨c, p⟩) <;> rfl
  have hb : ∀ c m, (reverseArcs A).ball c m = A.ball c m := by
    intro c m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ArcDiagram.ball, ArcDiagram.ball, ih]
      congr 1
      ext c'
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨backwards x, (hc x).symm ▸ hx, (hc _).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨backwards x, (hc x).symm ▸ hx, (hc _).trans
          (congrArg (fun y => ArcDiagram.circle (A.pair y)) (backwards_backwards x))⟩
  have h3 : (reverseArcs A).numPieces = A.numPieces := by
    unfold ArcDiagram.numPieces
    congr 2
    funext x
    exact hb _ _
  unfold ArcDiagram.IsDrawable
  rw [h1, h2, h3]

/-- Property. A diagram that can be drawn in the disc without virtual crossings keeps this property.
-/
theorem isDrawable_turnOver (D : VirtualTangleDiagram k) :
    D.turnOver.arcs.IsDrawable ↔ D.arcs.IsDrawable :=
  isDrawable_reverseArcs D.arcs

/-! ### Four ends -/

/-- The crossing: its four darts are joined to the four ends, in this order, and the strand between
the ends `1` and `3` is over if `o` is true. -/
def crossing (o : Bool) : VirtualTangleDiagram 4 := ⟨1, ArcDiagram.radial 4, fun _ => o⟩

/-- Two horizontal strands: the ends `0`, `1`, `2`, `3` being the corners at the bottom left, bottom
right, top right and top left, one strand joins `0` to `1` and the other `2` to `3`. -/
def horizontalStrands : VirtualTangleDiagram 4 :=
  ⟨0, tableArcs 4 0 ![1, 0, 3, 2] (by decide) (by decide), Fin.elim0⟩

/-- Two vertical strands, one from `0` to `3` and one from `1` to `2`. -/
def verticalStrands : VirtualTangleDiagram 4 :=
  ⟨0, tableArcs 4 0 ![3, 2, 1, 0] (by decide) (by decide), Fin.elim0⟩

/-- Two horizontal strands, the lower of which has a curl. -/
def lowerCurl : VirtualTangleDiagram 4 :=
  ⟨1, tableArcs 4 1 ![4, 5, 3, 2, 0, 1, 7, 6] (by decide) (by decide), fun _ => true⟩

/-- Two horizontal strands, the upper of which has a curl. -/
def upperCurl : VirtualTangleDiagram 4 :=
  ⟨1, tableArcs 4 1 ![1, 0, 6, 7, 5, 4, 2, 3] (by decide) (by decide), fun _ => true⟩

/-- Value. A crossing, turned over, is the same crossing: its picture is reflected, and its strands
are switched. -/
theorem isIso_turnOver_crossing (o : Bool) : IsIso (crossing o).turnOver (crossing o) := by
  revert o
  decide +kernel

/-- Value. The diagrams of two horizontal and of two vertical strands are not changed. -/
theorem isIso_turnOver_strands : IsIso horizontalStrands.turnOver horizontalStrands ∧
    IsIso verticalStrands.turnOver verticalStrands := by
  decide +kernel

/-- Value. The lower strand becomes the upper strand, and its curl goes with it. -/
theorem isIso_turnOver_lowerCurl : IsIso lowerCurl.turnOver upperCurl ∧
    ¬ IsIso lowerCurl.turnOver lowerCurl := by
  decide +kernel

/-! ### Closed diagrams -/

/-- The record of a link diagram without virtual crossings. -/
def ofPD (D : Diagram.PD) : VirtualTangleDiagram 0 where
  numCrossings := D.numCrossings
  arcs :=
    { pair := Sum.elim (fun q => q.elim0) fun y =>
        Sum.inr ⟨(D.edge (y.1, y.2)).1, (D.edge (y.1, y.2)).2⟩
      pair_pair := by
        rintro (q | ⟨c, p⟩)
        · exact q.elim0
        · exact congrArg (fun d : D.Dart => (Sum.inr ⟨d.1, d.2⟩ :
            ArcEnd (Fin D.numCrossings) (fun _ => 4) 0)) (D.edge_edge (c, p))
      pair_ne := by
        rintro (q | ⟨c, p⟩) h
        · exact q.elim0
        · have h1 := Sigma.mk.inj (Sum.inr_injective h)
          exact D.edge_ne (c, p) (Prod.ext h1.1 (eq_of_heq h1.2))
      loops := D.loops }
  oddOver := D.oddOver

/-- Link. For link diagrams on the sphere this is the diagram seen from the other side of the
sphere. -/
theorem isIso_turnOver_ofPD (D : Diagram.PD) : IsIso (ofPD D.turnOver) (ofPD D).turnOver := by
  have h : ∀ c : D.Crossing, D.oddOver c = (D.turnOver.oddOver c != true) := fun c => by
    have h4 : D.turnOver.oddOver c = !D.oddOver c := by
      change (!D.isOver (c, -1)) = !D.isOver (c, 1)
      rw [D.isOver_eq, D.isOver_eq]
      rfl
    rw [h4]
    cases D.oddOver c <;> rfl
  refine ⟨rfl, Equiv.refl _, fun _ => 3, ?_, h⟩
  rintro (q | ⟨c, p⟩)
  · exact q.elim0
  · have h1 : ∀ a : Fin 4, Fin.rev (a + 3) = -a := by decide
    have h2 : ∀ a : Fin 4, Fin.rev a = -a + 3 := by decide
    exact (congrArg (fun a : Fin 4 => (Sum.inr ⟨(D.edge (c, a)).1, Fin.rev (n := 4)
        (D.edge (c, a)).2⟩ : ArcEnd (Fin D.numCrossings) (fun _ => 4) 0)) (h1 p)).trans
      (congrArg (fun a : Fin 4 => (Sum.inr ⟨(D.edge (c, -p)).1, a⟩ :
        ArcEnd (Fin D.numCrossings) (fun _ => 4) 0)) (h2 _))

/-- The standard diagram of a trefoil; `o` tells which strand is over. -/
def trefoil (o : Bool) : VirtualTangleDiagram 0 :=
  ⟨3, tableArcs 0 3 ![7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4] (by decide) (by decide), fun _ => o⟩

/-- Value. Seen from behind, a trefoil is the same trefoil and not its mirror image. -/
theorem isIso_turnOver_trefoil : IsIso (trefoil true).turnOver (trefoil true) ∧
    ¬ IsIso (trefoil true).turnOver (trefoil false) := by
  decide +kernel

end Published3.VirtualTangleDiagram.TurnOverSanity
