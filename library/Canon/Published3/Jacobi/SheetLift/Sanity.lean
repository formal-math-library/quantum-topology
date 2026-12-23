import Canon.Published2.JacobiCabling.LiftSum
import Canon.Published3.Jacobi.SheetLift
import Canon.Lemmas.Jacobi.TwoChords

/-!
# Tests for liftings of the legs of a Jacobi diagram

The lifting keeps the graph and the legs on other components, and lists the legs sheet by sheet, as
the lifting to parallel copies that are joined end to end; an example with four legs is written out.
A diagram with `m` legs at the component has `n ^ m` liftings; with one sheet, or without legs at
the component, the diagram itself is the only one. The sixteen liftings of two parallel chords to
the double cover of the circle are twelve pairs of parallel chords and four pairs of crossing
chords.
-/

namespace Published3

namespace SheetLiftTest

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace SmallDiagram

variable {S : Type} [DecidableEq S] {n : ℕ}

/-- The graph is kept. -/
theorem sheetLift_graph (D : TangleDiagram S) (s : S) (f : D.L → Fin n) :
    (sheetLift D s f).graph = D.graph :=
  rfl

/-- The legs on other components are kept. -/
theorem sheetLift_legs_of_ne (D : TangleDiagram S) {s t : S} (f : D.L → Fin n) (h : t ≠ s) :
    (sheetLift D s f).legs t = D.legs t :=
  setLegs_legs_of_ne D _ h

/-- **The connected cover and the parallel copies.**  The legs are lifted to `n` parallel copies of
the component, the leg `l` to the copy `f l`.  When the copies are joined end to end to the
connected cover, the cover meets the legs on the first copy, then those on the second, and so on. -/
theorem sheetLift_legs_eq_flatMap (D : TangleDiagram S) (s : S) (f : D.L → Fin n) {c : D.L → S}
    (hc : ∀ l, l ∈ D.legs (c l)) : (sheetLift D s f).legs s = (List.finRange n).flatMap fun i =>
      (Published2.JacobiCabling.lifting D (fun p : S × Fin n => some p.1) (fun l => (c l, f l))
        hc).legs (s, i) := by
  refine (setLegs_legs_self D (lapSort_perm f _)).trans ?_
  refine congrArg (List.flatMap · (List.finRange n)) (funext fun i =>
    List.filter_congr fun l hl => ?_)
  have h : c l = s := by
    by_contra h
    exact D.legs_disjoint _ _ h (hc l) hl
  simp [h]

/-- On two sheets, the cover meets the legs on the first sheet and then those on the second. -/
theorem sheetLift_legs_two (D : TangleDiagram S) (s : S) (f : D.L → Fin 2) :
    (sheetLift D s f).legs s =
      (D.legs s).filter (fun l => f l = 0) ++ (D.legs s).filter fun l => f l = 1 :=
  (setLegs_legs_self D (lapSort_perm f _)).trans
    (congrArg ((D.legs s).filter (fun l => f l = 0) ++ ·) (List.append_nil _))

/-- Four legs on three sheets. -/
theorem sheetLift_parallelChords :
    (sheetLift parallelChords () (![2, 0, 1, 0] : Fin 4 → Fin 3)).legs () =
      ([1, 3, 2, 0] : List (Fin 4)) :=
  (setLegs_legs_self parallelChords (lapSort_perm _ _)).trans
    (show lapSort (![2, 0, 1, 0] : Fin 4 → Fin 3) [0, 1, 2, 3] = [1, 3, 2, 0] by decide)

omit [DecidableEq S] in
/-- A diagram with `m` legs at the component has `n ^ m` liftings. -/
theorem card_sheetChoices [NeZero n] (D : TangleDiagram S) (s : S) :
    (sheetChoices D s n).card = n ^ (D.legs s).length := by
  have h : sheetChoices D s n =
      Fintype.piFinset fun l => if l ∈ D.legs s then Finset.univ else {0} := by
    ext f
    simp only [sheetChoices, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun l => ?_
    by_cases hl : l ∈ D.legs s <;> simp [hl]
  have h1 : ∀ l, (if l ∈ D.legs s then (Finset.univ : Finset (Fin n)) else {0}).card =
      if l ∈ (D.legs s).toFinset then n else 1 := fun l => by
    by_cases hl : l ∈ D.legs s <;> simp [hl]
  rw [h, Fintype.card_piFinset, Finset.prod_congr rfl fun l _ => h1 l, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.prod_const, List.toFinset_card_of_nodup (D.legs_nodup s)]

variable {k : Type*} [CommRing k]

/-- A diagram without legs at the component is its only lifting. -/
theorem sheetLiftSum_of_legs_eq_nil [NeZero n] (κ : S → SiteKind) (D : TangleDiagram S) {s : S}
    (h : D.legs s = []) : sheetLiftSum k κ s n D = of k κ D := by
  have h1 : sheetChoices D s n = {0} := by
    ext f
    simp only [sheetChoices, h, List.not_mem_nil, not_false_eq_true, forall_true_left,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, funext_iff, Pi.zero_apply]
  have h2 : lapSort (0 : D.L → Fin n) (D.legs s) = D.legs s := by rw [h]; simp [lapSort]
  rw [sheetLiftSum, h1, Finset.sum_singleton, sheetLift, h2, setLegs_self]

/-- With one sheet, a diagram is its only lifting. -/
theorem sheetLiftSum_one (κ : S → SiteKind) (s : S) (D : TangleDiagram S) :
    sheetLiftSum k κ s 1 D = of k κ D := by
  have h1 : sheetChoices D s 1 = {0} :=
    Finset.ext fun f => by
      rw [Subsingleton.elim f 0]
      exact iff_of_true (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
        (Finset.mem_singleton_self _)
  have h2 : lapSort (0 : D.L → Fin 1) (D.legs s) = D.legs s :=
    (List.append_nil _).trans (List.filter_eq_self.2 fun _ _ => rfl)
  rw [sheetLiftSum, h1, Finset.sum_singleton, sheetLift, h2, setLegs_self]

/-- The double cover of a circle with two parallel chords, an example of Chmutov, Duzhin and
Mostovoy: of the sixteen liftings, twelve are two parallel chords and four are two crossing
chords. -/
theorem sheetLiftSum_parallelChords :
    sheetLiftSum k (fun _ : Unit => SiteKind.circle) () 2 parallelChords =
      12 • of k _ parallelChords + 4 • of k _ crossedChords := by
  let F : List (Fin 4) → TangleSpace k (fun _ : Unit => SiteKind.circle) := fun l =>
    of k _ (parallelChords.setLegs () l)
  have h1 : sheetChoices parallelChords () 2 = (Finset.univ : Finset (Fin 4 → Fin 2)) :=
    Finset.filter_true_of_mem fun f _ l hl =>
      absurd ((by decide : ∀ l : Fin 4, l ∈ ([0, 1, 2, 3] : List (Fin 4))) l) hl
  have h2 : ((Finset.univ : Finset (Fin 4 → Fin 2)).val.map fun f => lapSort f [0, 1, 2, 3]) =
      (([[0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 3], [1, 0, 2, 3],
        [2, 0, 1, 3], [3, 0, 1, 2], [2, 3, 0, 1], [0, 1, 3, 2], [0, 2, 3, 1], [1, 2, 3, 0],
        [0, 2, 1, 3], [0, 3, 1, 2], [1, 2, 0, 3], [1, 3, 0, 2]] : List (List (Fin 4))) :
          Multiset (List (Fin 4))) := by
    decide
  have h3 : sheetLiftSum k (fun _ : Unit => SiteKind.circle) () 2 parallelChords =
      (((Finset.univ : Finset (Fin 4 → Fin 2)).val.map fun f =>
        lapSort f [0, 1, 2, 3]).map F).sum := by
    rw [sheetLiftSum, h1, Multiset.map_map]
    rfl
  rw [h3, h2, Multiset.map_coe, Multiset.sum_coe]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, F]
  rw [of_setLegs_parallelChords [0, 1, 2, 3] (perm4 0 1 2 3 0 1 2 3),
    of_setLegs_parallelChords [1, 0, 2, 3] (perm4 1 0 2 3 1 0 2 3),
    of_setLegs_parallelChords [2, 0, 1, 3] (perm4 2 3 1 0 3 2 0 1),
    of_setLegs_parallelChords [3, 0, 1, 2] (perm4 2 3 0 1 2 3 0 1),
    of_setLegs_parallelChords [2, 3, 0, 1] (perm4 2 3 0 1 2 3 0 1),
    of_setLegs_parallelChords [0, 1, 3, 2] (perm4 0 1 3 2 0 1 3 2),
    of_setLegs_parallelChords [0, 2, 3, 1] (perm4 1 0 2 3 1 0 2 3),
    of_setLegs_parallelChords [1, 2, 3, 0] (perm4 0 1 2 3 0 1 2 3),
    of_setLegs_parallelChords_eq_crossedChords [0, 2, 1, 3] (perm4 0 2 1 3 0 2 1 3),
    of_setLegs_parallelChords_eq_crossedChords [0, 3, 1, 2] (perm4 0 2 3 1 0 3 1 2),
    of_setLegs_parallelChords_eq_crossedChords [1, 2, 0, 3] (perm4 2 0 1 3 1 2 0 3),
    of_setLegs_parallelChords_eq_crossedChords [1, 3, 0, 2] (perm4 2 0 3 1 1 3 0 2)]
  abel

end SheetLiftTest

end Published3
