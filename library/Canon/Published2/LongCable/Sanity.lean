/-
Tests for the cables of long knots.
-/
import Canon.Published2.LongCable
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.Diagram.CutCablePlanar
import Canon.Lemmas.Tangle.Pieces

/-!
# Tests for the cables of long knots

The long knot whose only crossing is a curl and its `2`-cable are written down, and it is checked
that they are cables.  Every knot diagram has a `k`-cable as a long knot, and it is unique up to the
names of its crossings.  Its closure is the `k`-cable of the knot diagram.
-/

namespace Published2.LongCable

open Diagram

/-- A tangle diagram has one piece when all its darts are reached from one of them. -/
private theorem numPieces_eq_one {a b m : ℕ} (R : TangleB.RawPD a b) (d : R.Dart)
    (h : R.reachStep^[m] {d} = Finset.univ) : R.numPieces = 1 := by
  have h2 : ∀ e, R.reachStep^[Fintype.card R.Dart] {e} = R.reachStep^[Fintype.card R.Dart] {d} :=
    fun e ↦ (R.iterate_reachStep_card_eq_of_rel
      (R.rel_of_mem_iterate_reachStep m d e (h ▸ Finset.mem_univ e))).symm
  have : Nonempty R.Dart := ⟨d⟩
  unfold TangleB.RawPD.numPieces
  rw [Finset.image_congr (g := fun _ ↦ R.reachStep^[Fintype.card R.Dart] {d}) fun e _ ↦ h2 e,
    Finset.image_const Finset.univ_nonempty, Finset.card_singleton]

/-! ### Examples -/

/-- The diagram of the unknot with one crossing, a curl. -/
private def curl : PD :=
  ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne, PD.overOfOdd fun _ ↦ true,
    PD.overOfOdd_rot _, 0⟩

/-- The line with one curl, as a tangle diagram with one crossing. -/
private def longCurl (b : Bool) : TangleB.PD 1 1 where
  numCrossings := 1
  edge := Sum.elim (fun x ↦ ![.inr (.inl 0), .inr (.inr 0), .inl (0, 3), .inl (0, 2)] x.2)
    (Sum.elim ![.inl (0, 0)] ![.inl (0, 1)])
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ ↦ b
  loops := 0
  planar := by decide +kernel

/-- Two parallel lines that are drawn with a curl: a tangle diagram with four crossings. -/
private def doubleCurl : TangleB.PD 2 2 :=
  TangleB.RawPD.toPD
    { numCrossings := 4
      edge := Sum.elim
        (fun x ↦ ![![.inr (.inl 0), .inl (1, 3), .inl (2, 0), .inl (3, 2)],
          ![.inr (.inl 1), .inr (.inr 1), .inl (3, 0), .inl (0, 1)],
          ![.inl (0, 2), .inl (3, 3), .inl (2, 3), .inl (2, 2)],
          ![.inl (1, 2), .inr (.inr 0), .inl (0, 3), .inl (2, 1)]] x.1 x.2)
        (Sum.elim ![.inl (0, 0), .inl (1, 0)] ![.inl (3, 1), .inl (1, 1)])
      edge_edge := by decide +kernel
      edge_ne := by decide +kernel
      oddOver := fun _ ↦ true
      loops := 0 }
    (by
      unfold TangleB.RawPD.IsPlanar
      rw [numPieces_eq_one (m := 9) _ (Sum.inr (Sum.inl 0)) (by decide +kernel)]
      decide +kernel)

/-- The `1`-cable of the diagram with one curl, cut open, is the line with one curl. -/
theorem isLongCable_longCurl : IsLongCable curl ((0 : Fin 1), 0) (longCurl true) :=
  ⟨Equiv.refl (Fin 1), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The `2`-cable of the diagram with one curl, cut open, consists of two parallel lines with a
curl. -/
theorem isLongCable_doubleCurl : IsLongCable curl ((0 : Fin 1), 0) doubleCurl :=
  ⟨Equiv.refl (Fin 4), by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- With the other strand in front at the crossing, the line with one curl is not a cable of this
diagram. -/
theorem not_isLongCable_longCurl_false : ¬ IsLongCable curl ((0 : Fin 1), 0) (longCurl false) := by
  rintro ⟨e, -, -, -, h, -⟩
  exact Bool.false_ne_true ((h (0 : Fin 1)).trans (by decide +kernel))

/-- If the long knot comes up to the other end of the arc, its curl lies on the other side of the
line. -/
theorem not_isLongCable_longCurl_one : ¬ IsLongCable curl ((0 : Fin 1), 1) (longCurl true) := by
  rintro ⟨e, h, -⟩
  have h1 := congrArg (Sum.elim Prod.snd fun _ ↦ 2) (h 0)
  revert h1
  exact (by decide +kernel : ¬ (0 : ZMod 4) = 1)

/-! ### General properties -/

variable {k : ℕ}

/-- **Uniqueness.**  Two tangle diagrams that are the same link diagram, cut open across the same
arcs, differ only in the names of their crossings. -/
theorem IsCutOpen.unique {P : Diagram.PD} {x : Fin k → P.Dart} {T T' : TangleB.PD k k}
    (h : IsCutOpen P x T) (h' : IsCutOpen P x T') :
    ∃ e : T.Crossing ≃ T'.Crossing,
      (∀ z, T'.edge (Sum.map (Prod.map e id) id z) = Sum.map (Prod.map e id) id (T.edge z)) ∧
        (∀ c, T'.oddOver (e c) = T.oddOver c) ∧ T'.loops = T.loops := by
  obtain ⟨e, hb, ht, he, ho, hl⟩ := h
  obtain ⟨e', hb', ht', he', ho', hl'⟩ := h'
  refine ⟨e.symm.trans e', ?_, fun c ↦ ?_, hl'.trans hl.symm⟩
  · rintro (z | p | p)
    · obtain ⟨y, rfl⟩ : ∃ y : P.Dart, z = (e y.1, y.2) := ⟨(e.symm z.1, z.2), by simp⟩
      by_cases h1 : ∃ p, y = x p
      · obtain ⟨p, rfl⟩ := h1
        rw [← hb p, T.edge_edge, hb p]
        simpa [← hb' p] using T'.edge_edge _
      · by_cases h2 : ∃ p, y = P.edge (x p)
        · obtain ⟨p, rfl⟩ := h2
          rw [← ht p, T.edge_edge, ht p]
          simpa [← ht' p] using T'.edge_edge _
        · have h3 : ∀ p, y ≠ x p ∧ y ≠ P.edge (x p) :=
            fun p ↦ ⟨fun e ↦ h1 ⟨p, e⟩, fun e ↦ h2 ⟨p, e⟩⟩
          rw [he y h3]
          simpa using he' y h3
    · simp [hb, hb']
    · simp [ht, ht']
  · simp only [Equiv.trans_apply]
    rw [ho', ← ho, e.apply_symm_apply]

/-- The end of the arc that starts at an end of a strand at a crossing of `T`, when the top end
points of `T` are joined to its bottom end points by parallel arcs outside the strip. -/
private def closureEdge (T : TangleB.PD k k) (z : T.Crossing × ZMod 4) : T.Dart :=
  match T.edge (.inl z) with
  | .inl w => .inl w
  | .inr (.inl p) => T.edge (.inr (.inr p))
  | .inr (.inr p) => T.edge (.inr (.inl p))

/-- **Closures.**  The closure of a link diagram that is cut open is the link diagram. -/
theorem IsCutOpen.closure {P : Diagram.PD} {x : Fin k → P.Dart} {T : TangleB.PD k k}
    (h : IsCutOpen P x T) : ∃ e : P.Crossing ≃ T.Crossing,
      (∀ y, closureEdge T (e y.1, y.2) = .inl (e (P.edge y).1, (P.edge y).2)) ∧
        (∀ c, T.oddOver (e c) = P.oddOver c) ∧ T.loops = P.loops := by
  obtain ⟨e, hb, ht, he, ho, hl⟩ := h
  refine ⟨e, fun y ↦ ?_, ho, hl⟩
  by_cases h1 : ∃ p, y = x p
  · obtain ⟨p, rfl⟩ := h1
    have h : T.edge (.inl (e (x p).1, (x p).2)) = .inr (.inl p) := by rw [← hb p, T.edge_edge]
    simp only [closureEdge, h, ht]
  · by_cases h2 : ∃ p, y = P.edge (x p)
    · obtain ⟨p, rfl⟩ := h2
      have h : T.edge (.inl (e (P.edge (x p)).1, (P.edge (x p)).2)) = .inr (.inr p) := by
        rw [← ht p, T.edge_edge]
      simp only [closureEdge, h, hb, P.edge_edge]
    · have h := he y fun p ↦ ⟨fun e ↦ h1 ⟨p, e⟩, fun e ↦ h2 ⟨p, e⟩⟩
      simp only [closureEdge, h]

/-- The closure of the `k`-cable of a long knot is the blackboard cable of the knot diagram with `k`
parallel copies. -/
theorem IsLongCable.closure {D : Diagram.PD} {d : D.Dart} {T : TangleB.PD k k}
    (h : IsLongCable D d T) : ∃ e : (D.cable fun _ ↦ k).Crossing ≃ T.Crossing,
      (∀ y, closureEdge T (e y.1, y.2) =
        .inl (e ((D.cable fun _ ↦ k).edge y).1, ((D.cable fun _ ↦ k).edge y).2)) ∧
        (∀ c, T.oddOver (e c) = (D.cable fun _ ↦ k).oddOver c) ∧
          T.loops = (D.cable fun _ ↦ k).loops :=
  IsCutOpen.closure h

/-- The `k`-cable of a long knot whose diagram has `n` crossings is drawn with `k² n` crossings. -/
theorem IsLongCable.numCrossings_eq {D : Diagram.PD} {d : D.Dart} {T : TangleB.PD k k}
    (h : IsLongCable D d T) : T.numCrossings = k ^ 2 * D.numCrossings := by
  obtain ⟨e, -⟩ := h
  rw [sq, ← D.numCrossings_cable_const k]
  exact (Fin.equiv_iff_eq.1 ⟨e⟩).symm

/-- A link diagram can be cut open across arcs that lie side by side. -/
private theorem isCutOpen_toPD {P : PD} {x : Fin k → P.Dart} (hx : Function.Injective x)
    (hxe : ∀ i j, P.edge (x i) ≠ x j) (h : (P.cutOpen hx hxe).IsPlanar) :
    IsCutOpen P x ((P.cutOpen hx hxe).toPD h) :=
  ⟨Equiv.refl _, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ hy ↦ P.cutEdge_of_ne (fun p ↦ (hy p).1.symm) fun p ↦ (hy p).2.symm, fun _ ↦ rfl, rfl⟩

/-- The ends of the copies of an arc at a crossing that the strand leaves. -/
private theorem modelCutDart_eq {D : PD} {o : D.Orientation} {d : D.Dart} (ho : o.out d = true)
    (p : Fin k) :
    (D.cable fun _ ↦ k).modelCutDart (D.cableEquiv k) (fun y ↦ !D.isOver y) o.out d p =
      D.cableDart (fun _ ↦ k) (D.cableEntry _ d p)
        (D.cableEntry_valid _ d p ⟨p.pos, p.pos⟩ p.2) := by
  have h : D.cableCoord (fun _ ↦ k) (D.cableDart (fun _ ↦ k) (D.cableEntry _ d p)
      (D.cableEntry_valid _ d p ⟨p.pos, p.pos⟩ p.2)) =
      (d, if D.isOver d then (p : ℕ) else k - 1 - p, 0) := by
    rw [PD.cableCoord, PD.cableTriple_cableDart]
    exact D.cableCoordRaw_cableEntry _ d p ⟨p.pos, p.pos⟩ p.2
  refine (Equiv.symm_apply_eq _).2 (Prod.ext (congrArg Prod.fst h).symm (Prod.ext (Fin.ext ?_)
    (Fin.ext (congrArg (fun z ↦ z.2.2) h).symm)))
  refine Eq.trans ?_ (congrArg (fun z ↦ z.2.1) h).symm
  simp only [StateCircles.Cable.strandDart, StateCircles.Cable.strandIdx, ho]
  cases D.isOver d <;> simp [Fin.val_rev]
  omega

/-- **Existence.**  The `k`-cable of a knot diagram can be cut open at every arc. -/
theorem exists_isLongCable (D : PD) (o : D.Orientation) (d : D.Dart) (k : ℕ) :
    ∃ T : TangleB.PD k k, IsLongCable D d T := by
  wlog ho : o.out d = true generalizing o
  · exact this ⟨fun y ↦ !o.out y, fun y ↦ by rw [o.out_edge], fun y ↦ by rw [o.out_opp], o.loopDir⟩
      (by simpa using ho)
  refine ⟨(D.cableCutOpen o d k).toPD (D.isPlanar.cableCutOpen o d ho k), ?_⟩
  unfold IsLongCable
  rw [← funext (modelCutDart_eq ho)]
  exact isCutOpen_toPD _ _ (D.isPlanar.cableCutOpen o d ho k)

end Published2.LongCable
