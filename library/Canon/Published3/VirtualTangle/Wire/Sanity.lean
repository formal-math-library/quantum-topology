/-
Tests for the wiring of virtual tangle diagrams and for their skeletons.
-/
import Canon.Lemmas.BarNatan.TangleAct
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.VirtualTangle.Oriented
import Canon.Published3.VirtualTangle.Wire

/-!
# Tests for the circuit algebra of virtual tangle diagrams

* The laws of a circuit algebra: the identity wiring diagram acts as the identity, and wiring in two
  stages is wiring along the composed wiring diagram.
* Examples: braids with two strands, one crossing above the other.  The crossings of the pieces are
  the crossings of the result, and two strands that are closed up give two circles.
* The skeleton of such a braid joins the ends as its permutation says.  It does not see which strand
  of a crossing is over, while the diagrams differ.
* The directed circuit algebra: directed diagrams are wired together along directed wires, if every
  strand goes on along the wire at its end.  The directions and the signs of the crossings are kept,
  and the skeleton of a directed diagram is a directed `1`-manifold.
-/

namespace Published3.VirtualTangleDiagram.WireSanity

open BarNatan

variable {k : ℕ}

/-! ### The laws of a circuit algebra -/

/-- The identity wiring diagram acts as the identity. -/
theorem isIso_wire_radial (D : VirtualTangleDiagram k) :
    IsIso (wire (ArcDiagram.radial k) fun _ => D) D := by
  have hp (x : ArcEnd (Fin (∑ _ : Fin 1, D.numCrossings)) (fun _ => 4) k) :
      D.arcs.pair (TangleDiagram.relabel (ArcDiagram.radialEquiv _) (fun _ => 0) x) =
        TangleDiagram.relabel (ArcDiagram.radialEquiv _) (fun _ => 0)
          (ArcDiagram.reindexEnd finSigmaFinEquiv (((ArcDiagram.radial k).subst fun _ =>
            D.arcs).pair (ArcDiagram.reindexEndSymm finSigmaFinEquiv x))) := by
    rw [ArcDiagram.relabel_radialEquiv, ArcDiagram.relabel_radialEquiv,
      ArcDiagram.reindexEndSymm_reindexEnd, ArcDiagram.radialProj_subst_pair]
  refine ⟨?_, ArcDiagram.radialEquiv D.numCrossings, fun _ => 0, hp, fun c => ?_⟩
  · change (ArcDiagram.radial k).loops + ∑ _ : Fin 1, D.arcs.loops +
      Fintype.card (ArcDiagram.SubstLoop (ArcDiagram.radial k) fun _ : Fin 1 => D.arcs) =
        D.arcs.loops
    have := ArcDiagram.radial_isEmpty_substLoop D.arcs
    rw [Fintype.card_eq_zero, Fin.sum_univ_one, add_zero]
    exact zero_add _
  · rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
    rfl

/-- Wiring diagrams together in two stages is wiring them together along the composed wiring
diagram. -/
theorem isIso_wire_wire {d : ℕ} {e ks : Fin d → ℕ} {ls : ∀ i, Fin (e i) → ℕ}
    (W : ArcDiagram (Fin d) ks k) (V : ∀ i, ArcDiagram (Fin (e i)) (ls i) (ks i))
    (T : ∀ i j, VirtualTangleDiagram (ls i j)) :
    IsIso (wire ((W.subst V).reindex finSigmaFinEquiv) fun c =>
        T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
      (wire W fun i => wire (V i) (T i)) := by
  refine isIso_of_arcs_eq_reindex ((W.subst V).subst fun p => (T p.1 p.2).arcs)
    (ArcDiagram.crossingEquivLeft fun i j => (T i j).numCrossings)
    (ArcDiagram.crossingEquivRight fun i j => (T i j).numCrossings) ?_ ?_ fun x => ?_
  · exact (congrArg (fun X => X.reindex finSigmaFinEquiv)
      (ArcDiagram.reindex_subst finSigmaFinEquiv (W.subst V) fun p => (T p.1 p.2).arcs)).trans
      (ArcDiagram.reindex_reindex _ _ _)
  · exact (congrArg (fun X => X.reindex finSigmaFinEquiv)
      ((ArcDiagram.subst_reindex (fun _ => finSigmaFinEquiv) W
        fun i => (V i).subst fun j => (T i j).arcs).trans
        ((congrArg (fun X => X.reindex (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv))
          (ArcDiagram.subst_assoc W V fun i j => (T i j).arcs).symm).trans
            (ArcDiagram.reindex_reindex _ _ _)))).trans (ArcDiagram.reindex_reindex _ _ _)
  · let f (x : Σ p : Σ i : Fin d, Fin (e i), Fin (T p.1 p.2).numCrossings) : Bool :=
      (T x.1.1 x.1.2).oddOver x.2
    let n (i : Fin d) (j : Fin (e i)) : ℕ := (T i j).numCrossings
    exact (congrArg f (Equiv.symm_apply_apply (ArcDiagram.crossingEquivRight n) x)).trans
      (congrArg f (Equiv.symm_apply_apply (ArcDiagram.crossingEquivLeft n) x)).symm

/-! ### Examples -/

/-- The crossing: its four darts are joined to the four ends, in this order, and the strand between
the ends `1` and `3` is over if `o` is true. -/
def crossing (o : Bool) : VirtualTangleDiagram 4 := ⟨1, ArcDiagram.radial 4, fun _ => o⟩

/-- Two inputs with four points, one above the other.  The points `0`, `1`, `2`, `3` of a disk are
at its lower left, lower right, upper right and upper left. -/
def stackArcs : ArcDiagram (Fin 2) (fun _ => 4) 4 where
  pair := Sum.elim ![Sum.inr ⟨0, 0⟩, Sum.inr ⟨0, 1⟩, Sum.inr ⟨1, 2⟩, Sum.inr ⟨1, 3⟩]
    fun x => ![![Sum.inl 0, Sum.inl 1, Sum.inr ⟨1, 1⟩, Sum.inr ⟨1, 0⟩],
      ![Sum.inr ⟨0, 3⟩, Sum.inr ⟨0, 2⟩, Sum.inl 2, Sum.inl 3]] x.1 x.2
  loops := 0

/-- Two diagrams with four ends, the second above the first. -/
def stack (S T : VirtualTangleDiagram 4) : VirtualTangleDiagram 4 := wire stackArcs ![S, T]

/-- One input with four points, each upper one joined around the outside to the one below it. -/
def closeArcs : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair := Sum.map id fun x => ⟨x.1, x.2.rev⟩
  loops := 0

/-- Two vertical strands. -/
def vertical : VirtualTangleDiagram 4 :=
  ⟨0, TangleDiagram.tableArcs 4 0 ![3, 2, 1, 0] (by decide) (by decide), Fin.elim0⟩

/-- The strands of a crossing join opposite ends. -/
theorem skeleton_crossing : (crossing true).skeleton.outerPair = ![2, 3, 0, 1] := by
  decide +kernel

/-- The two strands change places at a crossing: they are back at their places after two crossings,
one above the other, and have changed places after three. -/
theorem skeleton_stack :
    (stack (crossing true) (crossing true)).skeleton.outerPair = ![3, 2, 1, 0] ∧
    (stack (stack (crossing true) (crossing true)) (crossing true)).skeleton.outerPair =
      ![2, 3, 0, 1] := by
  decide +kernel

/-- The crossings of the pieces are the crossings of the result. -/
theorem numCrossings_stack (S T : VirtualTangleDiagram 4) :
    (stack S T).numCrossings = S.numCrossings + T.numCrossings := by
  simp [stack, wire]

/-- Two strands that are closed up give two circles. -/
theorem loops_close : (wire closeArcs fun _ => vertical).arcs.loops = 2 := by decide

/-- The crossing and the opposite crossing, one above the other, which is the picture of the second
Reidemeister move, make another diagram than two equal crossings. -/
theorem not_isIso_stack :
    ¬ IsIso (stack (crossing true) (crossing false)) (stack (crossing true) (crossing true)) := by
  decide +kernel

/-- The skeleton does not see which strand of a crossing is over. -/
theorem skeleton_eq (D : VirtualTangleDiagram k) (o : Fin D.numCrossings → Bool) :
    ({ D with oddOver := o } : VirtualTangleDiagram k).skeleton = D.skeleton := rfl

/-! ### Directed diagrams -/

section Directed

variable {d : ℕ} {ks : Fin d → ℕ} (W : ArcDiagram (Fin d) ks k)
  (T : ∀ i, OrientedVirtualTangleDiagram (ks i)) (s : ArcEnd (Fin d) ks k → Bool)

/-- Whether a strand starts at an end of a wire, as `s` says, or of an arc of one of the `T i`. -/
def starts : ArcDiagram.SubstEnd (Fin d) ks k (fun i => Fin (T i).numCrossings) (fun _ _ => 4) →
    Bool :=
  Sum.elim s fun y => (T y.1).start y.2

/-- The directed circuit algebra.  Let the strands of the `T i` and the wires of `W` be directed:
`s x` tells whether a wire starts at its end `x`, every wire starts at one of its ends and stops at
the other one, and a wire starts at a point of an input exactly if the strand of the diagram placed
there goes out at this point.  Then the diagrams wired together are directed. -/
def wireDirected (hs : ∀ x, s (W.pair x) = !s x)
    (hT : ∀ i q, s (Sum.inr ⟨i, q⟩) = !(T i).start (Sum.inl q)) :
    OrientedVirtualTangleDiagram k where
  toVirtualTangleDiagram := wire W fun i => (T i).toVirtualTangleDiagram
  start x := starts T s (ArcDiagram.substIncl (ArcDiagram.reindexEndSymm
    (ks := fun _ : Σ i, Fin (T i).numCrossings => 4) finSigmaFinEquiv x))
  start_pair x := by
    have h (y) : starts T s (ArcDiagram.substIncl ((W.subst fun i => (T i).arcs).pair y)) =
        !starts T s (ArcDiagram.substIncl y) := by
      rw [ArcDiagram.substIncl_subst_pair]
      refine through_flip ?_ ?_ _
      · rintro (y | ⟨i, y⟩)
        exacts [hs y, (T i).start_pair y]
      · rintro ((q | ⟨i, q⟩) | ⟨i, (q | y)⟩) h
        exacts [absurd rfl h, by simp [ArcDiagram.substSeam, starts, hT], hT i q, absurd rfl h]
    refine (congrArg (fun y => starts T s (ArcDiagram.substIncl y)) ?_).trans (h _)
    exact ArcDiagram.reindexEndSymm_reindexEnd _ _
  start_opp c p := (T _).start_opp _ p

/-- The strands come in and go out as the wires say. -/
theorem start_wireDirected (hs : ∀ x, s (W.pair x) = !s x)
    (hT : ∀ i q, s (Sum.inr ⟨i, q⟩) = !(T i).start (Sum.inl q)) (q : Fin k) :
    (wireDirected W T s hs hT).start (Sum.inl q) = s (Sum.inl q) :=
  rfl

/-- The crossings keep their signs. -/
theorem sign_wireDirected (hs : ∀ x, s (W.pair x) = !s x)
    (hT : ∀ i q, s (Sum.inr ⟨i, q⟩) = !(T i).start (Sum.inl q))
    (c : Fin (wireDirected W T s hs hT).numCrossings) :
    (wireDirected W T s hs hT).sign c =
      (T (finSigmaFinEquiv.symm c).1).sign (finSigmaFinEquiv.symm c).2 :=
  rfl

end Directed

/-- The skeleton of a directed diagram is a directed `1`-manifold: each of its arcs joins an end
where a strand comes in to an end where one goes out. -/
theorem start_skeleton (D : OrientedVirtualTangleDiagram k) (q : Fin k) :
    D.start (Sum.inl (D.skeleton.outerPair q)) = !D.start (Sum.inl q) := by
  let f : ArcDiagram.SubstEnd (Fin D.numCrossings) (fun _ => 4) k (fun _ => Fin 0)
      (fun _ _ => 0) → Bool :=
    Sum.elim D.start fun y => Sum.elim (fun p => !D.start (Sum.inr ⟨y.1, p⟩))
      (fun z => z.1.elim0) y.2
  have h (x : ArcEnd (Σ _ : Fin D.numCrossings, Fin 0) (fun _ => 0) k) :
      f (ArcDiagram.substIncl ((D.arcs.subst fun _ => crossingSkeleton).pair x)) =
        !f (ArcDiagram.substIncl x) := by
    rw [ArcDiagram.substIncl_subst_pair]
    refine through_flip ?_ ?_ _
    · rintro (y | ⟨c, (p | z)⟩)
      exacts [D.start_pair y, congrArg (!·) (D.start_opp c p), z.1.elim0]
    · rintro ((q | ⟨c, p⟩) | ⟨c, (p | z)⟩) h
      exacts [absurd rfl h, rfl, (Bool.not_not _).symm, z.1.elim0]
  have e := ArcDiagram.inl_outerPair D.skeleton q
  change _ = ArcDiagram.reindexEnd (noHoleEquiv _)
    ((D.arcs.subst fun _ => crossingSkeleton).pair (Sum.inl q)) at e
  have h := h (Sum.inl q)
  generalize (D.arcs.subst fun _ => crossingSkeleton).pair (Sum.inl q) = z at e h
  rcases z with q' | z
  · rw [Sum.inl_injective e]
    exact h
  · exact z.1.2.elim0

end Published3.VirtualTangleDiagram.WireSanity
