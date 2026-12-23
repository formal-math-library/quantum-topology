/-
Tests for the two diagrams into which a two-edge cut splits a link diagram.
-/
import Canon.Lemmas.Diagram.CurlChain
import Canon.Lemmas.Links3.Diagram.ConnectSumRecognition
import Canon.Published3.Diagram.CutFactor

/-!
# Tests for the factors at a two-edge cut

* The factors of the square knot at the curve around one trefoil are the two trefoils, and each
  factor keeps the circles without crossings on its side.
* A link diagram with a two-edge cut is the connected sum of its two factors.
* A connected sum of two diagrams has these diagrams as its factors.
-/

namespace Published3

namespace CutFactorSanity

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

/-- The cut of the square knot has a trefoil of each handedness on its two sides. -/
theorem factor_squareCut :
    (squareCut.factor true).Iso LinkPoly.HomflyExample.trefoilRight ∧
      (squareCut.factor false).Iso LinkPoly.HomflyExample.trefoilLeft := by
  decide +kernel

/-- The square knot with a circle inside the curve and two circles outside. -/
def squareCutWithLoops : TwoEdgeCut { Example.squareKnot with loops := 3 } where
  side := squareCut.side
  loopSide := ![false, true, false]
  fst := squareCut.fst
  snd := squareCut.snd
  crosses := squareCut.crosses

/-- Each factor keeps the circles on its side. -/
theorem loops_factor :
    (squareCutWithLoops.factor true).loops = 1 ∧ (squareCutWithLoops.factor false).loops = 2 := by
  decide

/-! ### The arcs closed up -/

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
  have h' := C.isTwoCut
  refine TwoEdgeCutLemmas.detach_of_ne D.edge_edge ?_ ?_ ?_ ?_ <;> rintro rfl
  · rw [h'.inside_left, h'.outside_left] at h; exact Bool.noConfusion h
  · rw [h'.inside_right, h'.outside_right] at h; exact Bool.noConfusion h
  · rw [D.edge_edge, h'.inside_left, h'.outside_left] at h; exact Bool.noConfusion h
  · rw [D.edge_edge, h'.inside_right, h'.outside_right] at h; exact Bool.noConfusion h

/-! ### Cuts and connected sums -/

/-- Every dart on a side of the curve is a dart of the factor. -/
theorem exists_dart_eq {b : Bool} {d : D.Dart} (h : C.side d.1 = b) :
    ∃ x : (C.factor b).Dart, C.dart b x = d := by
  obtain ⟨i, hi⟩ := List.get_of_mem (C.mem_crossings.2 h)
  exact ⟨(i, d.2), Prod.ext hi rfl⟩

/-- The crossings of a factor lie on its side of the curve. -/
theorem side_dart (b : Bool) (x : (C.factor b).Dart) : C.side (C.dart b x).1 = b :=
  C.mem_crossings.1 (List.get_mem _ _)

/-- **The curve shows the diagram as a knot sum**: the diagram is the connected sum of its two
factors, along the arcs by which they were closed up. -/
theorem exists_iso_connectSum :
    ∃ (a : (C.factor true).Dart) (b : (C.factor false).Dart),
      C.dart true a = D.edge C.fst ∧ C.dart false b = C.snd ∧
        ((C.factor true).connectSum a (C.factor false) b).Iso D := by
  obtain ⟨a, ha⟩ := exists_dart_eq C C.isTwoCut.inside_left
  obtain ⟨b, hb⟩ := exists_dart_eq C C.isTwoCut.outside_right
  obtain ⟨h1, h2, h3, h4⟩ := closedArc_ends C
  have hE : ∀ b (x : (C.factor b).Dart),
      C.dart b ((C.factor b).edge x) = C.closedArc (C.dart b x) :=
    C.dart_factorEdge
  have hEa : C.dart true ((C.factor true).edge a) = D.edge C.snd := by rw [hE, ha, h3]
  have hEb : C.dart false ((C.factor false).edge b) = C.fst := by rw [hE, hb, h2]
  have hne : ∀ {x : (C.factor true).Dart} {y : (C.factor false).Dart},
      C.dart true x ≠ C.dart false y := fun {x y} e => Bool.noConfusion
    ((side_dart C true x).symm.trans ((congrArg (C.side ·.1) e).trans (side_dart C false y)))
  have hinj := C.dart_injective
  refine ⟨a, b, ha, hb, iso_of_connectSum (k₁ := (C.crossings true).get)
    (k₂ := (C.crossings false).get) (C.nodup_crossings _).injective_get
    (C.nodup_crossings _).injective_get (fun c c' e => hne (x := (c, 0)) (y := (c', 0))
      (Prod.ext e rfl)) (fun c => ?_) (fun d ha' hb' => ?_) (fun d ha' hb' => ?_) ?_ ?_
    (fun _ => rfl) (fun _ => rfl) ?_⟩
  · cases hc : C.side c
    · exact Or.inr (List.get_of_mem (C.mem_crossings.2 hc))
    · exact Or.inl (List.get_of_mem (C.mem_crossings.2 hc))
  · refine (TwoEdgeCutLemmas.detach_of_ne D.edge_edge ?_ ?_ ?_ ?_).symm.trans (hE true d).symm
    · exact fun e => hne (e.trans hEb.symm)
    · exact fun e => hne (e.trans hb.symm)
    · exact fun e => ha' (hinj _ (e.trans ha.symm))
    · exact fun e => hb' (hinj _ (e.trans hEa.symm))
  · refine (TwoEdgeCutLemmas.detach_of_ne D.edge_edge ?_ ?_ ?_ ?_).symm.trans (hE false d).symm
    · exact fun e => hb' (hinj _ (e.trans hEb.symm))
    · exact fun e => ha' (hinj _ (e.trans hb.symm))
    · exact fun e => hne (ha.trans e.symm)
    · exact fun e => hne (hEa.trans e.symm)
  · exact ((congrArg D.edge ha).trans (D.edge_edge _)).trans hEb.symm
  · exact (congrArg D.edge hb).trans hEa.symm
  · have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (C.loopSide · = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
    exact this

/-- A diagram whose crossings and arcs are those of one side, closed up, is the factor. -/
theorem iso_factor {D' : PD} {b : Bool} {k : D'.Crossing → D.Crossing} (hk : Function.Injective k)
    (hs : ∀ c, C.side c = b ↔ ∃ x, k x = c)
    (he : ∀ d, C.closedArc (k d.1, d.2) = (k (D'.edge d).1, (D'.edge d).2))
    (ho : ∀ d, D.isOver (k d.1, d.2) = D'.isOver d)
    (hl : D'.loops = (Finset.univ.filter (C.loopSide · = b)).card) : D'.Iso (C.factor b) := by
  have hex : ∀ x, ∃ i : (C.factor b).Crossing, (C.crossings b).get i = k x := fun x =>
    List.get_of_mem (C.mem_crossings.2 ((hs _).2 ⟨x, rfl⟩))
  choose i hi using hex
  have hinj := (C.nodup_crossings b).injective_get
  have hbij : Function.Bijective i :=
    ⟨fun x y h => hk (by rw [← hi, ← hi, h]), fun j => by
      obtain ⟨x, hx⟩ := (hs _).1 (side_dart C b (j, 0))
      exact ⟨x, hinj ((hi x).trans hx)⟩⟩
  have hd : ∀ d : D'.Dart, C.dart b (i d.1, d.2) = (k d.1, d.2) := fun d => Prod.ext (hi _) rfl
  refine (iso_iff _ _).2 ⟨Equiv.ofBijective i hbij, fun _ => 0, hl, fun c j => ?_, fun c j => ?_⟩
  · rw [add_zero, add_zero]
    refine C.dart_injective b ((C.dart_factorEdge b (i c, j)).trans ?_)
    rw [hd (c, j), he (c, j)]
    exact (hd _).symm
  · rw [add_zero]
    exact (congrArg D.isOver (hd (c, j))).trans (ho (c, j))

variable {D₁ D₂ : PD}

/-- The curve around the first summand of a connected sum. -/
def sumCut (a : D₁.Dart) (b : D₂.Dart) : TwoEdgeCut (D₁.connectSum a D₂ b) where
  side := Fin.addCases (motive := fun _ => Bool) (fun _ => true) fun _ => false
  loopSide := Fin.addCases (motive := fun _ => Bool) (fun _ => true) fun _ => false
  fst := sumInr a b b
  snd := sumInr a b (D₂.edge b)
  crosses := ⟨fun h => D₂.edge_ne b (sumInr_injective h).symm, fun d => by
    have hl : ∀ d : D₁.Dart, Fin.addCases (motive := fun _ => Bool) (fun _ => true)
        (fun _ => false) (sumInl a b d).1 = true := fun d => Fin.addCases_left d.1
    have hr : ∀ d : D₂.Dart, Fin.addCases (motive := fun _ => Bool) (fun _ => true)
        (fun _ => false) (sumInr a b d).1 = false := fun d => Fin.addCases_right d.1
    rcases exists_sumInl_or_sumInr d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [hl]
      simp [sumInl_ne_sumInr]
    · rw [hr, sumInr_injective.eq_iff, sumInr_injective.eq_iff]
      by_cases h1 : d = b
      · rw [h1, connectSum_edge_sumInr_self, hl]
        simp
      by_cases h2 : d = D₂.edge b
      · rw [h2, connectSum_edge_sumInr_edge, hl]
        simp
      rw [connectSum_edge_sumInr_of_ne h1 h2, hr]
      simp [h1, h2]⟩

/-- The two factors of a connected sum, for the curve around the first summand, are the two
summands. -/
theorem iso_factor_sumCut (a : D₁.Dart) (b : D₂.Dart) :
    D₁.Iso ((sumCut a b).factor true) ∧ D₂.Iso ((sumCut a b).factor false) := by
  have hl : ∀ c : D₁.Crossing, (sumCut a b).side (Fin.castAdd D₂.numCrossings c) = true := fun c =>
    Fin.addCases_left (motive := fun _ => Bool) (left := fun _ => true) (right := fun _ => false) c
  have hr : ∀ c : D₂.Crossing, (sumCut a b).side (Fin.natAdd D₁.numCrossings c) = false := fun c =>
    Fin.addCases_right (motive := fun _ => Bool) (left := fun _ => true) (right := fun _ => false) c
  have hloops : ∀ b', (Finset.univ.filter ((sumCut a b).loopSide · = b')).card =
      bif b' then D₁.loops else D₂.loops := by
    intro b'
    rw [Finset.card_filter]
    refine (Fin.sum_univ_add (a := D₁.loops) (b := D₂.loops) _).trans ?_
    have h₁ : ∀ i : Fin D₁.loops, (sumCut a b).loopSide (Fin.castAdd D₂.loops i) = true := fun i =>
      Fin.addCases_left (motive := fun _ => Bool) (left := fun _ => true)
        (right := fun _ => false) i
    have h₂ : ∀ i : Fin D₂.loops, (sumCut a b).loopSide (Fin.natAdd D₁.loops i) = false := fun i =>
      Fin.addCases_right (motive := fun _ => Bool) (left := fun _ => true)
        (right := fun _ => false) i
    simp only [h₁, h₂]
    cases b' <;> simp
  obtain ⟨h1, h2, h3, h4⟩ := closedArc_ends (sumCut a b)
  constructor
  · refine iso_factor (sumCut a b) (k := Fin.castAdd D₂.numCrossings) (Fin.castAdd_injective _ _)
      (fun c => ?_) (fun d => ?_) connectSum_isOver_sumInl ?_
    · rcases exists_castAdd_or_natAdd c with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact iff_of_true (hl x) ⟨x, rfl⟩
      · refine iff_of_false (by rw [hr]; exact Bool.noConfusion) ?_
        rintro ⟨y, hy⟩
        exact sumInl_ne_sumInr (a := a) (b := b) (y, 0) (x, 0) (Prod.ext hy rfl)
    · show (sumCut a b).closedArc (sumInl a b d) = sumInl a b (D₁.edge d)
      have hfst : (D₁.connectSum a D₂ b).edge (sumCut a b).fst = sumInl a b (D₁.edge a) :=
        connectSum_edge_sumInr_self
      have hsnd : (D₁.connectSum a D₂ b).edge (sumCut a b).snd = sumInl a b a :=
        connectSum_edge_sumInr_edge
      by_cases e1 : d = a
      · rw [e1, ← hsnd, h4, hfst]
      by_cases e2 : d = D₁.edge a
      · rw [e2, ← hfst, h3, hsnd, D₁.edge_edge]
      rw [closedArc_of_side_eq, connectSum_edge_sumInl_of_ne e1 e2]
      rw [connectSum_edge_sumInl_of_ne e1 e2]
      exact (hl _).trans (hl _).symm
    · exact (hloops true).symm
  · refine iso_factor (sumCut a b) (k := Fin.natAdd D₁.numCrossings) (Fin.natAdd_injective _ _)
      (fun c => ?_) (fun d => ?_) connectSum_isOver_sumInr (hloops false).symm
    · rcases exists_castAdd_or_natAdd c with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · refine iff_of_false (by rw [hl]; exact Bool.noConfusion) ?_
        rintro ⟨y, hy⟩
        exact sumInl_ne_sumInr (a := a) (b := b) (x, 0) (y, 0) (Prod.ext hy.symm rfl)
      · exact iff_of_true (hr x) ⟨x, rfl⟩
    · show (sumCut a b).closedArc (sumInr a b d) = sumInr a b (D₂.edge d)
      by_cases e1 : d = b
      · rw [e1]
        exact h1
      by_cases e2 : d = D₂.edge b
      · rw [e2, D₂.edge_edge]
        exact h2
      rw [closedArc_of_side_eq, connectSum_edge_sumInr_of_ne e1 e2]
      rw [connectSum_edge_sumInr_of_ne e1 e2]
      exact (hr _).trans (hr _).symm

end CutFactorSanity

end Published3
