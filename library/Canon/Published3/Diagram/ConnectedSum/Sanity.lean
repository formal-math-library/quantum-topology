/-
Tests of connected sums of oriented abstract link diagrams.
-/
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Published3.Diagram.AbstractLinkDiagram.Sanity
import Canon.Published3.Diagram.ConnectedSum

/-!
# Tests of connected sums

* For link diagrams in the plane the connected sum is that of their codes.
* The connected sum is symmetric, crossings keep their signs, and a circle is neutral.
* The sum of two virtual Hopf links has three components and depends on the base points.
* The virtual trefoil is no connected sum of two diagrams with one crossing.
* Sums of circles without crossings, and no sum with the empty diagram.
-/

namespace Published3.OrientedAbstractLinkDiagram.ConnectedSumSanity

open AbstractLinkDiagram.Sanity Diagram

/-! ### Link diagrams in the plane -/

/-- Diagrams with the same crossings are equal when their arcs, over strands, directions and
closed curves agree. -/
theorem ext {X Y : OrientedAbstractLinkDiagram} (h : X.numCrossings = Y.numCrossings)
    (hd : ∀ d : Fin X.numCrossings × ZMod 4, Y.edge (Fin.cast h d.1, d.2) =
        (Fin.cast h (X.edge d).1, (X.edge d).2) ∧
      Y.isOver (Fin.cast h d.1, d.2) = X.isOver d ∧ Y.out (Fin.cast h d.1, d.2) = X.out d)
    (hl : X.loops = Y.loops) : X = Y := by
  obtain ⟨⟨n, e, _, _, o, _, l⟩, u, _, _⟩ := X
  obtain ⟨⟨n', e', _, _, o', _, l'⟩, u', _, _⟩ := Y
  obtain rfl : n = n' := h
  obtain rfl : l = l' := hl
  obtain rfl : e = e' := funext fun d => (hd d).1.symm
  obtain rfl : o = o' := funext fun d => (hd d).2.1.symm
  obtain rfl : u = u' := funext fun d => (hd d).2.2.symm
  rfl

theorem connectedSum_ofOriented {D₁ D₂ : PD} (o₁ : D₁.Orientation) (o₂ : D₂.Orientation)
    (a : D₁.Dart) (b : D₂.Dart) (ha : o₁.out a = true) (hb : o₂.out b = true) :
    (ofOriented D₁ o₁).connectedSum (ofOriented D₂ o₂) (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) =
      ofOriented (D₁.connectSum a D₂ b) (o₁.connectSum o₂ (ha.trans hb.symm)) := by
  refine ext rfl (fun d => ⟨?_, rfl, rfl⟩) rfl
  obtain ⟨x, rfl⟩ := (PD.sumDart D₁ D₂).surjective d
  refine (PD.connectSum_edge_sumDart x).trans ?_
  change _ = PD.sumDart D₁ D₂ (Equiv.swap (Sum.inl a) (Sum.inr b) (Sum.map D₁.edge D₂.edge
    (Equiv.swap (Sum.inl a) (Sum.inr b) ((PD.sumDart D₁ D₂).symm (PD.sumDart D₁ D₂ x)))))
  rw [Equiv.symm_apply_apply]
  congr 1
  rcases x with d | d
  · by_cases h1 : d = a
    · subst h1
      simp [PD.connectSumEdge, Equiv.swap_apply_of_ne_of_ne, D₂.edge_ne]
    · by_cases h2 : d = D₁.edge a
      · subst h2
        simp [PD.connectSumEdge, Equiv.swap_apply_of_ne_of_ne, D₁.edge_ne, D₁.edge_edge]
      · have h3 : D₁.edge d ≠ a := fun h => h2 (by rw [← h, D₁.edge_edge])
        simp [PD.connectSumEdge, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]
  · by_cases h1 : d = b
    · subst h1
      simp [PD.connectSumEdge, Equiv.swap_apply_of_ne_of_ne, D₁.edge_ne]
    · by_cases h2 : d = D₂.edge b
      · subst h2
        simp [PD.connectSumEdge, Equiv.swap_apply_of_ne_of_ne, D₂.edge_ne, D₂.edge_edge]
      · have h3 : D₂.edge d ≠ b := fun h => h2 (by rw [← h, D₂.edge_edge])
        simp [PD.connectSumEdge, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]

/-! ### Symmetry and circles -/

/-- A renaming of the crossings that carries the arcs, over strands and directions of one diagram to
those of another. -/
theorem isSame_of_rename {X Y : OrientedAbstractLinkDiagram} (hl : X.loops = Y.loops)
    (φ : Fin X.numCrossings ≃ Fin Y.numCrossings) (h : ∀ d, Y.edge (φ d.1, d.2) =
      (φ (X.edge d).1, (X.edge d).2) ∧ Y.isOver (φ d.1, d.2) = X.isOver d ∧
        Y.out (φ d.1, d.2) = X.out d) : IsSame X Y := by
  refine ⟨hl, φ, 0, fun d => ?_⟩
  simp only [Pi.zero_apply, add_zero]
  exact h d

/-- The ends at the first crossings. -/
theorem splitEnds_castAdd (m n : ℕ) (c : Fin m) (i : ZMod 4) :
    splitEnds m n (Fin.castAdd n c, i) = .inl (c, i) := by
  simp [splitEnds]

/-- A circle is neutral: the sum with it is the given diagram. -/
theorem isSame_connectedSum_circle (X : OrientedAbstractLinkDiagram) (p : X.BasePoint) :
    IsSame (X.connectedSum (circles 1) p (.inr (0 : Fin 1))) X := by
  have h : ∀ d : Fin X.numCrossings × ZMod 4, splitEnds X.numCrossings 0 d = .inl d := fun d =>
    splitEnds_castAdd _ 0 d.1 d.2
  refine isSame_of_rename ?_ (Equiv.refl (Fin X.numCrossings)) fun d => ⟨?_, ?_, ?_⟩
  · rcases p with p | p <;> rfl
  · have h2 : (X.connectedSum (circles 1) p (.inr (0 : Fin 1))).edge d =
        (splitEnds X.numCrossings 0).symm (Sum.map X.edge id (splitEnds X.numCrossings 0 d)) := by
      rcases p with p | p <;> rfl
    refine Eq.trans ?_ h2.symm
    refine (Equiv.eq_symm_apply _).2 ((h _).trans ?_)
    exact (congrArg (Sum.map X.edge id) (h d)).symm
  · exact (congrArg (Sum.elim X.isOver (circles 1).isOver) (h d)).symm
  · exact (congrArg (Sum.elim X.out (circles 1).out) (h d)).symm

theorem splitEnds_finAddFlip (m n : ℕ) (d : Fin (m + n) × ZMod 4) :
    splitEnds n m (finAddFlip d.1, d.2) = (splitEnds m n d).swap := by
  obtain ⟨c, i⟩ := d
  induction c using Fin.addCases with
  | left c => simp [splitEnds]
  | right c => simp [splitEnds]

theorem exchange_swap {X Y : OrientedAbstractLinkDiagram} (p : X.BasePoint) (q : Y.BasePoint) (d) :
    exchange q p d.swap = (exchange p q d).swap := by
  rcases p with p | p <;> rcases q with q | q
  · simp only [exchange, Equiv.swap_apply_def]
    rcases d with d | d
    · by_cases h : d = p <;> simp [h]
    · by_cases h : d = q <;> simp [h]
  all_goals rfl

/-- The connected sum is symmetric. -/
theorem isSame_connectedSum_comm (X Y : OrientedAbstractLinkDiagram) (p : X.BasePoint)
    (q : Y.BasePoint) : IsSame (X.connectedSum Y p q) (Y.connectedSum X q p) := by
  have h1 : ∀ x : (Fin X.numCrossings × ZMod 4) ⊕ (Fin Y.numCrossings × ZMod 4),
      Sum.map Y.edge X.edge x.swap = (Sum.map X.edge Y.edge x).swap := by rintro (x | x) <;> rfl
  refine isSame_of_rename ?_ finAddFlip fun d => ⟨?_, ?_, ?_⟩
  · simp only [connectedSum, Bool.and_comm q.isLeft, Nat.add_comm Y.loops]
  · refine (splitEnds _ _).injective ?_
    refine Eq.trans ?_ (splitEnds_finAddFlip _ _ _).symm
    simp only [connectedSum, Equiv.apply_symm_apply]
    refine (congrArg (fun x => exchange q p (Sum.map Y.edge X.edge (exchange q p x)))
      (splitEnds_finAddFlip _ _ d)).trans ?_
    simp only [exchange_swap, h1]
  · refine (congrArg (Sum.elim Y.isOver X.isOver) (splitEnds_finAddFlip _ _ d)).trans ?_
    simp only [connectedSum]
    rcases splitEnds _ _ d with x | x <;> rfl
  · refine (congrArg (Sum.elim Y.out X.out) (splitEnds_finAddFlip _ _ d)).trans ?_
    simp only [connectedSum]
    rcases splitEnds _ _ d with x | x <;> rfl


/-- The ends at the last crossings. -/
theorem splitEnds_natAdd (m n : ℕ) (c : Fin n) (i : ZMod 4) :
    splitEnds m n (Fin.natAdd m c, i) = .inr (c, i) := by
  simp [splitEnds]

/-- The crossings keep their signs in the connected sum. -/
theorem sign_connectedSum (X Y : OrientedAbstractLinkDiagram) (p : X.BasePoint) (q : Y.BasePoint) :
    (∀ c, sign (X.connectedSum Y p q) (Fin.castAdd Y.numCrossings c) = sign X c) ∧
      ∀ c, sign (X.connectedSum Y p q) (Fin.natAdd X.numCrossings c) = sign Y c :=
  ⟨fun c => by simp only [sign, connectedSum, splitEnds_castAdd, Sum.elim_inl],
    fun c => by simp only [sign, connectedSum, splitEnds_natAdd, Sum.elim_inr]⟩

theorem IsSame.refl (X : OrientedAbstractLinkDiagram) : IsSame X X :=
  isSame_of_rename rfl (Equiv.refl _) fun _ => ⟨rfl, rfl, rfl⟩

theorem IsSame.trans {X Y Z : OrientedAbstractLinkDiagram} (h : IsSame X Y) (h' : IsSame Y Z) :
    IsSame X Z := by
  obtain ⟨hl, φ, r, h⟩ := h
  obtain ⟨hl', ψ, s, h'⟩ := h'
  refine ⟨hl.trans hl', φ.trans ψ, fun c => r c + s (φ c), fun d => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h d
  obtain ⟨k1, k2, k3⟩ := h' (φ d.1, d.2 + r d.1)
  simp only [Equiv.trans_apply, ← add_assoc] at *
  exact ⟨k1.trans (by rw [h1]), k2.trans h2, k3.trans h3⟩

instance (X Y : OrientedAbstractLinkDiagram) : Decidable (IsSame X Y) := by
  unfold IsSame
  infer_instance

instance (X Y Z : OrientedAbstractLinkDiagram) : Decidable (IsConnectedSum X Y Z) := by
  unfold IsConnectedSum
  infer_instance

/-! ### Examples -/

/-- The virtual Hopf link: one crossing of two closed curves, the under strand from the end `0` to
the end `2`, the over strand out of the end `1` or out of the end `3`. -/
def hopf (b : Bool) : OrientedAbstractLinkDiagram where
  numCrossings := 1
  edge d := (d.1, d.2 + 2)
  isOver d := d.2 = 1 || d.2 = 3
  loops := 0
  out d := d.2 = 2 || d.2 = if b then 1 else 3
  out_edge := by revert b; decide
  out_add_two := by revert b; decide

/-- A base point on the over strand of the positive virtual Hopf link. -/
def overPoint : (hopf true).BasePoint := .inl ⟨((0 : Fin 1), 1), rfl⟩

/-- A base point on the under strand of the positive virtual Hopf link. -/
def underPoint : (hopf true).BasePoint := .inl ⟨((0 : Fin 1), 2), rfl⟩

/-- The over strand of the first link goes on along the under strand of the second one: from the
end `1` at the first crossing to the end `0` at the second. -/
theorem edge_hopf :
    let d := ((hopf true).connectedSum (hopf true) overPoint underPoint).edge ((0 : Fin 2), 1)
    d.1.val = 1 ∧ d.2 = 0 := by
  decide

/-- The positive and the negative virtual Hopf link are different diagrams. -/
theorem not_isSame_negative : ¬ IsSame (hopf true) (hopf false) := by
  decide

/-- The sum of two links with two components each has three components. -/
theorem numComponents_hopf : numComponents ((hopf true).connectedSum (hopf true)
    overPoint underPoint).toAbstractLinkDiagram = 3 := by
  decide +kernel

/-- **The connected sum depends on the base points.** -/
theorem not_isSame_hopf :
    ¬ IsSame ((hopf true).connectedSum (hopf true) overPoint overPoint)
      ((hopf true).connectedSum (hopf true) overPoint underPoint) := by
  decide +kernel

/-- The virtual trefoil with a direction. -/
def directedTrefoil : OrientedAbstractLinkDiagram :=
  { virtualTrefoil with
    out := fun d => d.2 = 0 || d.2 = 3
    out_edge := by decide
    out_add_two := by decide }

/-- In a connected sum only two arcs run from one part to the other, so the virtual trefoil, with
four arcs between its crossings, is no connected sum of diagrams with one crossing each. -/
theorem not_isConnectedSum_trefoil :
    ¬ IsConnectedSum (hopf true) (hopf true) directedTrefoil := by
  decide +kernel

/-- The connected sum of `m + 1` and `n + 1` circles without crossings is `m + n + 1` circles. -/
theorem isConnectedSum_circles (m n : ℕ) (Z : OrientedAbstractLinkDiagram) :
    IsConnectedSum (circles (m + 1)) (circles (n + 1)) Z ↔ IsSame (circles (m + n + 1)) Z := by
  have h : ∀ p q, (circles (m + 1)).connectedSum (circles (n + 1)) p q = circles (m + n + 1) := by
    rintro (⟨⟨c, -⟩, -⟩ | p) q
    · exact c.elim0
    · refine ext rfl (fun d => d.1.elim0) ?_
      change m + 1 + (n + 1) - 1 = m + n + 1
      omega
  constructor
  · rintro ⟨p, q, hs⟩
    rwa [h] at hs
  · exact fun hs => ⟨.inr (0 : Fin (m + 1)), .inr (0 : Fin (n + 1)), by rwa [h]⟩

/-- A diagram without curves has no base point, so it has no connected sums. -/
theorem not_isConnectedSum_empty (Y Z : OrientedAbstractLinkDiagram) :
    ¬ IsConnectedSum (circles 0) Y Z := by
  rintro ⟨⟨⟨⟨c, -⟩, -⟩⟩ | c, -⟩
  · exact c.elim0
  · exact c.elim0

end Published3.OrientedAbstractLinkDiagram.ConnectedSumSanity
