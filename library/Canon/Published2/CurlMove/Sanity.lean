/-
Tests for adding a curl to a given strand of a link diagram.
-/
import Canon.Diagram.Isthmus
import Canon.Diagram.Reidemeister.Sanity
import Canon.Lemmas.Diagram.CurlUnique
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.LinkPoly.Curl
import Canon.Published2.CurlMove

/-!
# Tests for `Published2.CurlMove`

* The diagrams with a curl added are, up to the numbering of the crossings and of their ends, those
  of the relation `Diagram.PD.AddsCurl`.
* The new crossing has the prescribed sign, and changing it gives the curl of the other sign. The
  loop lies on the left of the strand.
* The number of components stays the same, and a positive curl multiplies the Kauffman bracket by
  `-A ^ 3`.
* The round circle with one curl, and with two curls on one side or on different sides.
-/

namespace Published2.CurlMove.CurlMoveSanity

open Diagram Diagram.PD Diagram.Example

variable (D : PD) (place : D.Dart ⊕ Fin D.loops) (positive : Bool)

/-! ### The new crossing -/

/-- An old dart keeps its label over or under. -/
theorem isOver_add_liftDart (d : D.Dart) :
    (add D place positive).isOver (liftDart d) = D.isOver d := by
  unfold add liftDart
  simp only [Fin.lastCases_castSucc]

/-- At the new crossing the ends `1` and `3` lie over exactly if the curl is positive. -/
theorem isOver_add_last (i : ZMod 4) :
    (add D place positive).isOver (Fin.last D.numCrossings, i) =
      ((i == 1 || i == 3) == positive) := by
  unfold add
  simp only [Fin.lastCases_last]

/-- The loop of the curl joins the ends `0` and `1` of the new crossing. -/
theorem edge_add_last : (add D place positive).edge (Fin.last D.numCrossings, 0) =
    (add D place positive).rot (Fin.last D.numCrossings, 0) := by
  cases place
  · exact arcs_last _ _ _
  · exact arcsBeside_last _ _

/-- The curl has the prescribed sign: for every orientation of the diagram the local writhe of the
new crossing is `1` for a positive curl and `-1` for a negative one. -/
theorem sign_add_last (o : (add D place positive).Orientation) :
    (add D place positive).sign o (Fin.last D.numCrossings) = if positive then 1 else -1 := by
  rw [(add D place positive).sign_of_edge_eq_rot o (Fin.last D.numCrossings, 0)
    (edge_add_last D place positive), isOver_add_last]
  cases positive <;> rfl

/-- Changing the new crossing gives the curl of the other sign. -/
theorem crossingChange_add : (add D place positive).crossingChange (Fin.last D.numCrossings) =
    add D place (!positive) := by
  have h : (fun d => if d.1 = Fin.last D.numCrossings then !(add D place positive).isOver d
      else (add D place positive).isOver d) = (add D place (!positive)).isOver := by
    funext d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · exact (if_neg (liftDart_fst_ne_last d)).trans ((isOver_add_liftDart D place positive d).trans
        (isOver_add_liftDart D place (!positive) d).symm)
    · refine (if_pos rfl).trans ((congrArg not (isOver_add_last D place positive i)).trans
        (Eq.trans ?_ (isOver_add_last D place (!positive) i).symm))
      revert positive i
      decide
  unfold crossingChange add at *
  simp only [PD.mk.injEq, heq_eq_eq, true_and, and_true]
  exact h

/-- The mirror image of a diagram with a curl is the mirror image of the diagram with the curl of
the other sign. -/
theorem mirror_add : (add D place positive).mirror = add D.mirror place (!positive) := by
  have h : (fun d => !(add D place positive).isOver d) = (add D.mirror place (!positive)).isOver := by
    funext d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · exact (congrArg not (isOver_add_liftDart D place positive d)).trans
        (isOver_add_liftDart D.mirror place (!positive) d).symm
    · refine (congrArg not (isOver_add_last D place positive i)).trans
        (Eq.trans ?_ (isOver_add_last D.mirror place (!positive) i).symm)
      revert positive i
      decide
  unfold mirror add at *
  simp only [PD.mk.injEq, heq_eq_eq, true_and, and_true]
  exact h

/-- The loop lies on the left of the strand followed from the dart `x`, that is on the right of the
strand followed from the other end: the region there goes on along the outer side of the loop. The
region inside the loop has one side. -/
theorem nextCorner_add (x : D.Dart) :
    (add D (.inl x) positive).nextCorner (liftDart (D.edge x)) = (Fin.last D.numCrossings, 0) ∧
      (add D (.inl x) positive).nextCorner (Fin.last D.numCrossings, 1) =
        (Fin.last D.numCrossings, 1) := by
  have h1 : arcs D.edge x (liftDart (D.edge x)) = (Fin.last D.numCrossings, 3) := by
    rw [arcs_liftDart, if_neg (D.edge_ne x), if_pos rfl]
  have h2 : arcs D.edge x (Fin.last D.numCrossings, 1) = (Fin.last D.numCrossings, 0) :=
    arcs_last D.edge x 1
  exact ⟨congrArg (fun d : Fin (D.numCrossings + 1) × ZMod 4 => (d.1, d.2 + 1)) h1,
    congrArg (fun d : Fin (D.numCrossings + 1) × ZMod 4 => (d.1, d.2 + 1)) h2⟩

/-! ### The relation of adding a curl -/

/-- One strand closes up when the new crossing is erased from a component that consists of the curl
alone, and none if the curl lies on an arc. -/
theorem closedStrands_add : (add D place positive).closedStrands [Fin.last D.numCrossings] =
    place.elim (fun _ => 0) fun _ => 1 := by
  refine ((add D place positive).closedStrands_curl_eq (d := (Fin.last D.numCrossings, 0))
    (edge_add_last D place positive)).trans ?_
  cases place with
  | inl x =>
    refine if_neg fun h => liftDart_fst_ne_last x ?_
    exact (congrArg Prod.fst (arcs_last D.edge x 2)).symm.trans h
  | inr l => exact if_pos (congrArg Prod.fst (arcsBeside_last D.edge 2))

/-- Pulling the strands straight through the new crossing gives the old arcs back. -/
theorem exits_add (d : D.Dart) : (add D place positive).Exits [Fin.last D.numCrossings]
    ((add D place positive).edge (liftDart d)) (liftDart (D.edge d)) := by
  have hnew : ∀ i, ((Fin.last D.numCrossings, i) : (add D place positive).Dart).1 ∈
      [Fin.last D.numCrossings] := fun _ => List.mem_singleton_self _
  have hold : ∀ d : D.Dart, (liftDart d : (add D place positive).Dart).1 ∉
      [Fin.last D.numCrossings] := fun d h => liftDart_fst_ne_last d (List.mem_singleton.1 h)
  cases place with
  | inl x =>
    have e0 : (add D (.inl x) positive).edge (Fin.last D.numCrossings, 0) =
      (Fin.last D.numCrossings, 1) := arcs_last D.edge x 0
    have e1 : (add D (.inl x) positive).edge (Fin.last D.numCrossings, 1) =
      (Fin.last D.numCrossings, 0) := arcs_last D.edge x 1
    have e2 : (add D (.inl x) positive).edge (Fin.last D.numCrossings, 2) = liftDart x :=
      arcs_last D.edge x 2
    have e3 : (add D (.inl x) positive).edge (Fin.last D.numCrossings, 3) = liftDart (D.edge x) :=
      arcs_last D.edge x 3
    by_cases hx : d = x
    · rw [hx, ← e2, edge_edge]
      refine .step (hnew 2) ?_
      change Exits _ _ ((add D (.inl x) positive).edge (Fin.last D.numCrossings, 0)) _
      rw [e0]
      refine .step (hnew 1) ?_
      change Exits _ _ ((add D (.inl x) positive).edge (Fin.last D.numCrossings, 3)) _
      rw [e3]
      exact .done (hold _)
    · by_cases hy : d = D.edge x
      · rw [hy, D.edge_edge, ← e3, edge_edge]
        refine .step (hnew 3) ?_
        change Exits _ _ ((add D (.inl x) positive).edge (Fin.last D.numCrossings, 1)) _
        rw [e1]
        refine .step (hnew 0) ?_
        change Exits _ _ ((add D (.inl x) positive).edge (Fin.last D.numCrossings, 2)) _
        rw [e2]
        exact .done (hold _)
      · have h : (add D (.inl x) positive).edge (liftDart d) = liftDart (D.edge d) :=
          (arcs_liftDart D.edge x d).trans ((if_neg hx).trans (if_neg hy))
        rw [h]
        exact .done (hold _)
  | inr l =>
    have h : (add D (.inr l) positive).edge (liftDart d) = liftDart (D.edge d) :=
      arcsBeside_liftDart D.edge d
    rw [h]
    exact .done (hold _)

/-- Erasing the new crossing gives the diagram back. -/
theorem erasesVia_add :
    (add D place positive).ErasesVia [Fin.last D.numCrossings] D Fin.castSucc fun _ => 0 := by
  refine ⟨?_, Fin.castSucc_injective _, fun b => ⟨fun hb x hx => ?_, fun hb => ?_⟩, fun x i => ?_,
    fun x i => ?_⟩
  · rw [closedStrands_add]
    cases place with
    | inl x => rfl
    | inr l => exact (Nat.succ_pred_eq_of_pos (Nat.zero_lt_of_lt l.2)).symm
  · exact Fin.castSucc_ne_last x (hx.trans (List.mem_singleton.1 hb))
  · by_contra h
    obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.2 fun e => h (List.mem_singleton.2 e)
    exact hb x hx
  · rw [add_zero, add_zero]
    exact straightened_eq_of_exits (List.nodup_singleton _)
      (fun h => liftDart_fst_ne_last (x, i) (List.mem_singleton.1 h))
      (exits_add D place positive (x, i))
  · rw [add_zero]
    exact isOver_add_liftDart D place positive (x, i)

/-- The diagram with a curl added is so in the sense of `Diagram.PD.AddsCurl`. -/
theorem addsCurl_add : D.AddsCurl positive (add D place positive) :=
  ⟨(Fin.last D.numCrossings, 0), edge_add_last D place positive,
    (isOver_add_last D place positive 0).trans (by cases positive <;> rfl), Fin.castSucc, fun _ => 0,
    erasesVia_add D place positive⟩

/-- A diagram is the diagram with a curl added at a given place if its darts correspond to those of
the latter in the same way as the arcs and the labels. -/
theorem iso_of_darts {D' : PD} {d : D'.Dart} {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (hf : Function.Injective f) (hc : ∀ b, b = d.1 ↔ ∀ x, f x ≠ b)
    (hl : (add D place positive).loops = D'.loops)
    (hover : ∀ z : D.Dart, D'.isOver (f z.1, z.2 + r z.1) = D.isOver z)
    (hover' : D'.isOver d = !positive)
    (h : ∀ Φ : (add D place positive).Dart → D'.Dart,
      (∀ z : D.Dart, Φ (liftDart z) = (f z.1, z.2 + r z.1)) →
      (∀ i, Φ (Fin.last D.numCrossings, i) = (d.1, i + d.2)) →
      ∀ x, D'.edge (Φ x) = Φ ((add D place positive).edge x)) :
    (add D place positive).Iso D' := by
  let F : Fin (D.numCrossings + 1) → D'.Crossing :=
    Fin.lastCases (motive := fun _ => D'.Crossing) d.1 f
  let R : Fin (D.numCrossings + 1) → ZMod 4 := Fin.lastCases (motive := fun _ => ZMod 4) d.2 r
  have F0 : F (Fin.last _) = d.1 := Fin.lastCases_last
  have F1 : ∀ x, F x.castSucc = f x := fun _ => Fin.lastCases_castSucc ..
  have R0 : R (Fin.last _) = d.2 := Fin.lastCases_last
  have R1 : ∀ x, R x.castSucc = r x := fun _ => Fin.lastCases_castSucc ..
  have hF : Function.Bijective F := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b =>
          rw [F0, F1] at hab
          exact absurd hab.symm ((hc d.1).1 rfl b)
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          rw [F0, F1] at hab
          exact absurd hab ((hc d.1).1 rfl a)
        | cast b =>
          rw [F1, F1] at hab
          rw [hf hab]
    · by_cases hb : b = d.1
      · exact ⟨Fin.last _, F0.trans hb.symm⟩
      · obtain ⟨x, hx⟩ := not_forall_not.1 fun h => hb ((hc b).2 h)
        exact ⟨x.castSucc, (F1 x).trans hx⟩
  have key : ∀ g : ZMod 4 → Bool, (∀ j, g (j + 1) = !g j) → ∀ i j,
      g (i + j) = ((i == 1 || i == 3) == !g j) := by decide
  refine ⟨hl, Equiv.ofBijective F hF, R, fun c i => h (fun x => (F x.1, x.2 + R x.1))
    (fun z => ?_) (fun i => ?_) (c, i), fun c i => ?_⟩
  · exact Prod.ext (F1 z.1) (congrArg (z.2 + ·) (R1 z.1))
  · exact Prod.ext F0 (congrArg (i + ·) R0)
  · change D'.isOver (F c, i + R c) = _
    induction c using Fin.lastCases with
    | last =>
      rw [F0, R0]
      refine (key (fun j => D'.isOver (d.1, j)) (D'.isOver_rot d.1) i d.2).trans
        (Eq.trans ?_ (isOver_add_last D place positive i).symm)
      rw [show D'.isOver (d.1, d.2) = !positive from hover', Bool.not_not]
    | cast c =>
      rw [F1, R1]
      exact (hover (c, i)).trans (isOver_add_liftDart D place positive (c, i)).symm

/-- Conversely, every diagram with a curl added in the sense of `Diagram.PD.AddsCurl` is the diagram
with a curl added at some place. -/
theorem addsCurl_iff {D' : PD} :
    D.AddsCurl positive D' ↔ ∃ place, (add D place positive).Iso D' := by
  refine ⟨fun ⟨d, hd, ho, f, r, hE⟩ => ?_, fun ⟨place, h⟩ =>
    (Reidemeister.addsCurl_iff_of_iso (Iso.refl D) h).1.1 (addsCurl_add D place positive)⟩
  have hc : ∀ b, b = d.1 ↔ ∀ x, f x ≠ b := fun b => List.mem_singleton.symm.trans (hE.2.2.1 b)
  have hover : ∀ z : D.Dart, D'.isOver (f z.1, z.2 + r z.1) = D.isOver z := fun z =>
    hE.2.2.2.2 z.1 z.2
  have hd' : D'.edge (D'.rot d) = d := by rw [← hd, D'.edge_edge]
  have p0 : (d.1, 0 + d.2) = d := Prod.ext rfl (zero_add _)
  have p1 : (d.1, 1 + d.2) = D'.rot d := Prod.ext rfl (add_comm _ _)
  have p2 : (d.1, 2 + d.2) = D'.opp d := Prod.ext rfl (add_comm _ _)
  have p3 : (d.1, 3 + d.2) = D'.opp (D'.rot d) :=
    Prod.ext rfl ((by decide : ∀ i : ZMod 4, 3 + i = i + 1 + 2) d.2)
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hE.curl_cases hd with ⟨h1, h2, h3⟩ | ⟨y, h1, h2, h3, h4⟩
  · refine ⟨.inr ⟨0, by omega⟩, iso_of_darts D _ positive hE.2.1 hc ?_ hover ho fun Φ k1 k2 x => ?_⟩
    · change D.loops - 1 = _
      omega
    · have h1' : D'.edge (D'.opp (D'.rot d)) = D'.opp d := by rw [← h1, D'.edge_edge]
      rcases exists_liftDart_or_last x with ⟨z, rfl⟩ | ⟨i, rfl⟩
      · refine (congrArg _ (k1 z)).trans ((h3 z).trans ?_)
        exact ((congrArg Φ (arcsBeside_liftDart D.edge z)).trans (k1 (D.edge z))).symm
      · refine (congrArg _ (k2 i)).trans
          (Eq.trans ?_ ((congrArg Φ (arcsBeside_last D.edge i)).trans (k2 _)).symm)
        rcases hi i with rfl | rfl | rfl | rfl
        · exact (congrArg _ p0).trans (hd.trans p1.symm)
        · exact (congrArg _ p1).trans (hd'.trans p0.symm)
        · exact (congrArg _ p2).trans (h1.trans p3.symm)
        · exact (congrArg _ p3).trans (h1'.trans p2.symm)
  · refine ⟨.inl y, iso_of_darts D _ positive hE.2.1 hc h3 hover ho fun Φ k1 k2 x => ?_⟩
    rcases exists_liftDart_or_last x with ⟨z, rfl⟩ | ⟨i, rfl⟩
    · refine (congrArg _ (k1 z)).trans (Eq.trans ?_ (congrArg Φ (arcs_liftDart D.edge y z)).symm)
      split_ifs with hy hy'
      · rw [hy, ← h1, D'.edge_edge]
        exact ((k2 2).trans p2).symm
      · rw [hy', ← h2, D'.edge_edge]
        exact ((k2 3).trans p3).symm
      · exact (h4 z hy hy').trans (k1 (D.edge z)).symm
    · refine (congrArg _ (k2 i)).trans (Eq.trans ?_ (congrArg Φ (arcs_last D.edge y i)).symm)
      rcases hi i with rfl | rfl | rfl | rfl
      · exact (congrArg _ p0).trans (hd.trans (((k2 1).trans p1).symm))
      · exact (congrArg _ p1).trans (hd'.trans (((k2 0).trans p0).symm))
      · exact (congrArg _ p2).trans (h1.trans (k1 y).symm)
      · exact (congrArg _ p3).trans (h2.trans (k1 (D.edge y)).symm)

/-- A curl keeps the number of components. -/
theorem numComponents_add : (add D place positive).numComponentsB = D.numComponentsB :=
  (addsCurl_add D place positive).numComponents_eq.symm

/-- A positive curl multiplies the Kauffman bracket by `-A ^ 3`, a negative one by `-A ^ (-3)`. -/
theorem kauffmanBracket_add :
    LinkPoly.kauffmanBracket (add D place true) =
        -LaurentPolynomial.T 3 * LinkPoly.kauffmanBracket D ∧
      LinkPoly.kauffmanBracket (add D place false) =
        -LaurentPolynomial.T (-3) * LinkPoly.kauffmanBracket D :=
  ⟨LinkPoly.kauffmanBracket_of_addsCurl_true (addsCurl_add D place true),
    LinkPoly.kauffmanBracket_of_addsCurl_false (addsCurl_add D place false)⟩

/-! ### Examples -/

/-- The round circle with a curl is the diagram of the unknot with one crossing of the same sign. -/
theorem add_unknot : (add unknot (.inr (0 : Fin 1)) true).Iso kink ∧
    (add unknot (.inr (0 : Fin 1)) false).Iso kinkNeg ∧
    ¬ (add unknot (.inr (0 : Fin 1)) false).Iso kink := by
  decide

/-- Of two circles only one gets the curl, and the other remains. -/
theorem add_unlink : ∀ i : Fin 2, (add (unlink 2) (.inr i) true).loops = 1 := fun _ => rfl

/-- A second positive curl on the circle with a positive curl, on the other side or on the same one:
the two ends of an arc give the curls on its two sides. -/
theorem add_kink : (add kink (.inl ((0 : Fin 1), 0)) true).Iso oppositeCurlsPos ∧
    (add kink (.inl ((0 : Fin 1), 1)) true).Iso sameCurls ∧ ¬ oppositeCurlsPos.Iso sameCurls := by
  decide

end Published2.CurlMove.CurlMoveSanity
