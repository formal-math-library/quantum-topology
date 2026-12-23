/-
Tests for two-edge cuts of link diagrams.
-/
import Canon.Diagram.Prime
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Diagram.CurlChain
import Canon.Lemmas.Links3.Diagram.TwoEdgeCut
import Canon.Published3.Diagram.TwoEdgeCut

/-!
# Tests for two-edge cuts

* The curve around one trefoil of the square knot is a two-edge cut.
* The two arcs of a cut lie between the same two regions; the arcs closed up join the two ends on
  each side of the curve, and no others are changed.
* A connected diagram is prime exactly when it has no two-edge cut; so the trefoil has none.
-/

namespace Published3

namespace TwoEdgeCutSanity

open Diagram Diagram.PD

variable {D : PD} (C : TwoEdgeCut D)

/-! ### An example -/

/-- The curve around one of the two trefoils of the square knot. -/
def squareCut : TwoEdgeCut Example.squareKnot where
  side c := decide (3 ≤ c.1)
  loopSide i := i.elim0
  fst := (⟨0, by decide⟩, 0)
  snd := (⟨1, by decide⟩, 3)
  crosses := by decide +kernel

/-- The arcs of the square knot closed up along this curve: at each of the two trefoils the arc that
led to the other one now leads back. -/
theorem closedArc_squareCut :
    squareCut.closedArc (⟨0, by decide⟩, 0) = (⟨1, by decide⟩, 3) ∧
      squareCut.closedArc (⟨3, by decide⟩, 0) = (⟨4, by decide⟩, 3) ∧
      squareCut.closedArc (⟨0, by decide⟩, 1) = Example.squareKnot.edge (⟨0, by decide⟩, 1) := by
  decide +kernel

/-- A component without crossings may lie inside the curve or outside: for the square knot with one
more circle there are two cuts that differ in this alone. -/
theorem exists_ne_of_loop : ∃ C C' : TwoEdgeCut { Example.squareKnot with loops := 1 },
    C ≠ C' ∧ C.side = C'.side ∧ C.fst = C'.fst ∧ C.snd = C'.snd :=
  ⟨{ squareCut with loopSide := fun _ => true }, { squareCut with loopSide := fun _ => false },
    fun h => Bool.noConfusion (congrFun (congrArg TwoEdgeCut.loopSide h) 0), rfl, rfl, rfl⟩

/-! ### The arcs and the regions at the cut -/

theorem isTwoCut : StandardForms.TuraevGenusZero.IsTwoCut D C.side C.fst C.snd where
  outside_left := ((C.crosses.2 C.fst).2 (.inl rfl)).1
  outside_right := ((C.crosses.2 C.snd).2 (.inr rfl)).1
  inside_left := ((C.crosses.2 C.fst).2 (.inl rfl)).2
  inside_right := ((C.crosses.2 C.snd).2 (.inr rfl)).2
  ne := C.crosses.1
  boundary d h₁ h₂ := (C.crosses.2 d).1 ⟨h₁, h₂⟩

/-- The two arcs that the curve crosses lie between the same two regions. -/
theorem regions_eq : D.nextCorner.SameCycle C.fst (D.edge C.snd) ∧
    D.nextCorner.SameCycle (D.edge C.fst) C.snd := by
  have key : ∀ {p q}, StandardForms.TuraevGenusZero.IsTwoCut D C.side p q →
      D.nextCorner.SameCycle p (D.edge q) := by
    intro p q h
    by_contra hn
    have hin : ∀ n : ℕ, C.side ((D.nextCorner ^ (n + 1)) p).1 = true := by
      intro n
      induction n with
      | zero => exact h.inside_left
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        set d := (D.nextCorner ^ (n + 1)) p with hd
        have hpd : D.nextCorner.SameCycle p d := ⟨(n + 1 : ℕ), by rw [zpow_natCast, hd]⟩
        show C.side (D.edge d).1 = true
        by_contra ho
        have hd' : ∀ {x}, D.edge d = x → d = D.edge x := fun e => by rw [← e, D.edge_edge]
        rcases h.boundary (D.edge d) (by simpa using ho) (by rwa [D.edge_edge]) with e | e
        · exact D.not_sameCycle_nextCorner_edge p (hd' e ▸ hpd)
        · exact hn (hd' e ▸ hpd)
    have h1 := hin (orderOf D.nextCorner - 1)
    rw [Nat.sub_add_cancel (orderOf_pos D.nextCorner), pow_orderOf_eq_one] at h1
    exact Bool.noConfusion (h1.symm.trans h.outside_left)
  exact ⟨key (isTwoCut C), (key (isTwoCut C).symm).symm⟩

/-- The arcs closed up: the two outer ends are joined, and so are the two inner ends. -/
theorem closedArc_ends : C.closedArc C.fst = C.snd ∧ C.closedArc C.snd = C.fst ∧
    C.closedArc (D.edge C.fst) = D.edge C.snd ∧ C.closedArc (D.edge C.snd) = D.edge C.fst :=
  ⟨TwoEdgeCutLemmas.detach_fst D.edge_edge D.edge_ne C.crosses.1,
    TwoEdgeCutLemmas.detach_snd D.edge_ne C.crosses.1,
    TwoEdgeCutLemmas.detach_edge_fst D.edge_edge D.edge_ne C.crosses.1,
    TwoEdgeCutLemmas.detach_edge_snd D.edge_edge D.edge_ne C.crosses.1⟩

/-- An arc between two crossings on one side of the curve is kept. -/
theorem closedArc_of_side_eq {d : D.Dart} (h : C.side (D.edge d).1 = C.side d.1) :
    C.closedArc d = D.edge d := by
  have h' := (isTwoCut C)
  refine TwoEdgeCutLemmas.detach_of_ne D.edge_edge ?_ ?_ ?_ ?_ <;> rintro rfl
  · rw [h'.inside_left, h'.outside_left] at h; exact Bool.noConfusion h
  · rw [h'.inside_right, h'.outside_right] at h; exact Bool.noConfusion h
  · rw [D.edge_edge, h'.inside_left, h'.outside_left] at h; exact Bool.noConfusion h
  · rw [D.edge_edge, h'.inside_right, h'.outside_right] at h; exact Bool.noConfusion h

/-! ### Prime diagrams -/

/-- A diagram whose crossings lie in one piece is prime exactly when it has no two-edge cut. -/
theorem isPrime_iff_isEmpty (h : D.numPieces ≤ 1) : D.IsPrime ↔ IsEmpty (TwoEdgeCut D) := by
  classical
  refine ⟨fun hp => ⟨fun C => ?_⟩, fun hC => ⟨h, fun x y hr hl => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := regions_eq C
    have e := hp.2 _ _ h1 (by rwa [D.edge_edge])
    have h3 := (isTwoCut C).inside_right
    rw [e, (isTwoCut C).outside_left] at h3
    exact Bool.noConfusion h3
  · by_contra hne
    have hxy : D.IsArcPair x y := ⟨Ne.symm hne, hr, hl⟩
    have hconn : ∀ c, Relation.ReflTransGen D.Adj x.1 c :=
      D.reachable_of_numPieces_eq_one (le_antisymm h (D.numPieces_pos_iff.2 x.1.pos)) x.1
    obtain ⟨-, hsep⟩ := hxy.cutRaw_isPlanar hconn
    have hside : ∀ d : D.Dart, Relation.ReflTransGen hxy.cutRaw.Adj x.1 d.1 →
        Relation.ReflTransGen hxy.cutRaw.Adj x.1 (D.pairCutPerm x y d).1 := fun d hd =>
      hd.tail ⟨d.2, rfl⟩
    have hx := hside x .refl
    rw [hxy.pairCutPerm_fst] at hx
    have hy : ¬ Relation.ReflTransGen hxy.cutRaw.Adj x.1 (D.edge x).1 := fun hd => hsep (by
      have := hside _ hd
      rwa [hxy.pairCutPerm_edge_fst] at this)
    refine hC.false
      { side := fun c => decide (Relation.ReflTransGen hxy.cutRaw.Adj x.1 c)
        loopSide := fun _ => true
        fst := y
        snd := D.edge x
        crosses := ⟨hxy.edge_ne_other.symm, fun d => ?_⟩ }
    simp only [decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hd
      push Not at hd
      have e1 : d ≠ x := fun e => h1 (by rw [e]; exact .refl)
      have e2 : d ≠ D.edge y := fun e => h1 (by rw [e]; exact hx)
      have h3 := hside _ h2
      have e3 : D.pairCutPerm x y (D.edge d) = d := by
        rw [pairCutPerm_of_ne, D.edge_edge]
        · exact fun e => hd.2 (by rw [← e, D.edge_edge])
        · exact fun e => e2 (by rw [← e, D.edge_edge])
        · exact fun e => e1 (by rw [← D.edge_edge d, e, D.edge_edge])
        · exact fun e => hd.1 (by rw [← D.edge_edge d, e, D.edge_edge])
      exact h1 (by rwa [e3] at h3)
    · rintro (e | e) <;> rw [e]
      · exact ⟨hsep, hx⟩
      · exact ⟨hy, by rw [D.edge_edge]; exact .refl⟩

/-- The standard diagram of the trefoil has no two-edge cut. -/
theorem isEmpty_trefoilLeft : IsEmpty (TwoEdgeCut LinkPoly.HomflyExample.trefoilLeft) :=
  (isPrime_iff_isEmpty (by decide)).1 (by decide)

end TwoEdgeCutSanity

end Published3
