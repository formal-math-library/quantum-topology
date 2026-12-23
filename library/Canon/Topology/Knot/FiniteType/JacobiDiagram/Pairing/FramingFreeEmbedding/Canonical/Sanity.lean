import Canon.Topology.Knot.FiniteType.JacobiDiagram.Pairing.FramingFreeEmbedding.Canonical
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram.ChordSlideSanity

open ChordSlide

/-- `Θ²` on `↑`: the two isolated chords `{0, 1}`, `{2, 3}` (the standing `isolatedChords 2`). Its
upper chord slides one foot down: `slide_step` at `r = 1`, `(t, t') = (2, 3)` gives the diagram
with the chord at `(1, 2)` and the foot `1` moved to `3`, still paired with `0` (a renaming that did
not conjugate the pairing, or moved the feet the other way, fails the last two clauses).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem slideStep_thetaSquared :
    let a : Fin (TangleSkeleton.linesCircles 1 0).circles ⊕
      Fin (TangleSkeleton.linesCircles 1 0).arcs := .inr ⟨0, Nat.one_pos⟩
    let D := (LinearChordDiagram.isolatedChords 2).toJacobiDiagram a
    ∃ D₂ : JacobiDiagram _ Empty,
      (Submodule.Quotient.mk (.single D 1) : JacobiSpace ℤ _ Empty) =
        Submodule.Quotient.mk (.single D₂ 1) ∧
      D₂.pair (.foot a 1) = .foot a 2 ∧ D₂.pair (.foot a 3) = .foot a 0 := by
  intro a D
  have hc : D.pair (.foot a 2) = .foot a 3 := by
    simp [D, a, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords]
  have hr : HalfEdge.foot a 1 ∈ D.ends := by
    simp [D, a, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords]
  refine ⟨_, slide_step ℤ D a (by omega) (by omega) hr hc (fun s h1 h2 h3 => by omega),
    slide_step_pair D a (by omega) (by omega) hc, ?_⟩
  simp [D, a, permute_pair, Equiv.swap_apply_def, LinearChordDiagram.toJacobiDiagram,
    LinearChordDiagram.isolatedChords]

/-- The sliding on `Θ²`: `[Θ²] = θ · [Θ² without its upper chord]` in `A(↑)`, and the diagram
without the upper chord has exactly the feet `0, 1` (a `removeChord` that dropped the wrong chord,
or kept its feet, fails the second clause).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem slide_thetaSquared :
    let a : Fin (TangleSkeleton.linesCircles 1 0).arcs := ⟨0, Nat.one_pos⟩
    let D := (LinearChordDiagram.isolatedChords 2).toJacobiDiagram (.inr a)
    ∃ hc : D.pair (.foot (.inr a) 2) = .foot (.inr a) 3,
      (Submodule.Quotient.mk (.single D 1) : JacobiSpace ℤ _ Empty) =
        JacobiSpace.insertTheta ℤ a
          (Submodule.Quotient.mk (.single (removeChord D (.inr a) 2 3 hc) 1)) ∧
      ∀ s, HalfEdge.foot (.inr a) s ∈ (removeChord D (.inr a) 2 3 hc).ends ↔ s < 2 := by
  intro a D
  have hc : D.pair (.foot (.inr a) 2) = .foot (.inr a) 3 := by
    simp [D, a, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords]
  refine ⟨hc, slide ℤ a D (by omega) hc (fun s h1 h2 => by omega), fun s => ?_⟩
  rw [mem_removeChord]
  simp only [D, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords,
    Finset.mem_image, Finset.mem_range, HalfEdge.foot.injEq, true_and, ne_eq]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, h2, h3⟩
    omega
  · intro hs
    exact ⟨⟨s, by omega, rfl⟩, by omega, by omega⟩

/-- `p(Θ²) = 0`, from printed Exercise 4.4.6 (2) (CDM §4.4.5: `p` kills every diagram with an
isolated chord) on `A(↑)`, from the general statement.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem deframe_thetaSquared :
    JacobiSpace.deframe ℤ (.linesCircles 1 0) Empty (Submodule.Quotient.mk (.single
      ((LinearChordDiagram.isolatedChords 2).toJacobiDiagram (.inr ⟨0, Nat.one_pos⟩)) 1)) = 0 :=
  JacobiSpace.deframe_mk_of_chord ℤ _ ⟨0, Nat.one_pos⟩ (t := 2) (t' := 3) (by omega)
    (by simp [LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords])
    (fun s h1 h2 => by omega)

/-- `graft` on `Θ²` at the feet `1 < 2` (vertex `0`): slot `0` on the foot `1`, slot `1` on `3`
(old partner of `2`), slot `2` on `0` (old partner of `1`), the foot `2` removed; and it is the `S`
of the STU triple with `T = Θ²` (slots `1`, `2` exchanged would give `3` and `0` the other way).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem graft_thetaSquared :
    let a : Fin (TangleSkeleton.linesCircles 1 0).circles ⊕
      Fin (TangleSkeleton.linesCircles 1 0).arcs := .inr ⟨0, Nat.one_pos⟩
    let D := (LinearChordDiagram.isolatedChords 2).toJacobiDiagram a
    ∃ (hP : HalfEdge.foot a 1 ∈ D.ends) (hQ : HalfEdge.foot a 2 ∈ D.ends)
      (hPQ : D.pair (.foot a 1) ≠ .foot a 2) (hv : ∀ k, HalfEdge.inner 0 k ∉ D.ends),
      let G := graft D 0 (.foot a 1) (.foot a 2) hP hQ
        (fun h => absurd (HalfEdge.foot.inj h).2 (by omega)) hPQ hv (fun _ _ => by simp)
      G.pair (.inner 0 0) = .foot a 1 ∧ G.pair (.inner 0 1) = .foot a 3 ∧
        G.pair (.inner 0 2) = .foot a 0 ∧ HalfEdge.foot a 2 ∉ G.ends ∧
        ∃ U, IsSTU G D U := by
  intro a D
  have hP : HalfEdge.foot a 1 ∈ D.ends := by
    simp [D, a, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords]
  have hQ : HalfEdge.foot a 2 ∈ D.ends := by
    simp [D, a, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords]
  have p1 : D.pair (.foot a 1) = .foot a 0 := by
    simp [D, a, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords]
  have p2 : D.pair (.foot a 2) = .foot a 3 := by
    simp [D, a, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.isolatedChords]
  have hPQ : D.pair (.foot a 1) ≠ .foot a 2 := by rw [p1]; simp
  have hv : ∀ k, HalfEdge.inner 0 k ∉ D.ends := fun k => by
    simp [D, LinearChordDiagram.toJacobiDiagram]
  refine ⟨hP, hQ, hPQ, hv, ?_⟩
  obtain ⟨g0, -, g1, -, g2, -, -⟩ := graft_pair D 0 hP hQ
    (fun h => absurd (HalfEdge.foot.inj h).2 (by omega)) hPQ hv (fun _ _ => by simp)
  refine ⟨g0, g1.trans p2, g2.trans p1, ?_, _, isSTU_graft D 0 a (by omega) hP hQ hPQ hv
    (fun s h1 h2 => by omega)⟩
  simp [graft]

/-- `arcPerm` moves the feet of the interval by the permutation of positions: the swap of `0`
and `5` sends the foot `0` to `5`, `5` to `0`, and keeps the foot `1`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem arcPerm_swap :
    let a : Fin (TangleSkeleton.linesCircles 1 0).arcs := ⟨0, Nat.one_pos⟩
    arcPerm (Y := Empty) a (Equiv.swap 0 5) (.foot (.inr a) 0) = .foot (.inr a) 5 ∧
      arcPerm (Y := Empty) a (Equiv.swap 0 5) (.foot (.inr a) 5) = .foot (.inr a) 0 ∧
      arcPerm (Y := Empty) a (Equiv.swap 0 5) (.foot (.inr a) 1) = .foot (.inr a) 1 := by
  intro a
  refine ⟨?_, ?_, ?_⟩ <;> rw [arcPerm_foot, if_pos rfl] <;> simp [Equiv.swap_apply_def]

/-- The canonical embedding `A'(↑) ↪ A(↑)` over `ℤ`, as a term of the standing structure.
See more: bar-natan-le-thurston-wheels, §3.1, unnumbered, pdf p. 11.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
def canonicalInterval : FramingFreeJacobiSpace.Embedding ℤ (.linesCircles 1 0) Empty :=
  FramingFreeJacobiSpace.Embedding.canonical ℤ _ _ rfl

/-- `p(1) = 1`: the canonical embedding sends the class of the empty diagram of `↑` to the class
of the empty diagram, which is not zero in `A(↑)` (its chord weight is `1`); so the term is not
the zero map (the zero map, or a `p` that split off the empty part as well, fails).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem canonicalInterval_empty :
    let E : JacobiDiagram (.linesCircles 1 0) Empty :=
      LinearChordDiagram.empty.toJacobiDiagram (.inr ⟨0, Nat.one_pos⟩)
    canonicalInterval.toLinearMap (Submodule.Quotient.mk (Submodule.Quotient.mk (.single E 1))) =
        Submodule.Quotient.mk (.single E 1) ∧
      (Submodule.Quotient.mk (.single E 1) : JacobiSpace ℤ _ Empty) ≠ 0 := by
  intro E
  have hE : E.ends = ∅ := by
    simp [E, LinearChordDiagram.toJacobiDiagram, LinearChordDiagram.empty]
  have hw : JacobiDiagram.selfChordWeight ℤ E = 1 := by
    rw [JacobiDiagram.selfChordWeight, if_pos (show E.IsSelfChordDiagram from fun e he => by
      rw [hE] at he; exact absurd he (Finset.notMem_empty e))]
    exact Finset.prod_eq_one fun j _ => by simp [JacobiDiagram.feetOn, hE]
  refine ⟨?_, fun h => ?_⟩
  · refine (FramingFreeJacobiSpace.canonicalEmbedding_mk ℤ rfl _).trans ?_
    simp only [JacobiSpace.deframe, JacobiSpace.chordWeightSplit, LinearMap.comp_apply,
      JacobiSpace.coproduct, Submodule.liftQ_apply, JacobiDiagram.linearCoproduct,
      Finsupp.linearCombination_single, one_smul]
    rw [coproduct_eq, show E.ends.powerset = {∅} by rw [hE]; rfl, Finset.sum_singleton]
    have u0 : E.IsUnionOfComponents ∅ := ⟨Finset.empty_subset _, by simp, by simp⟩
    simp only [dif_pos u0, TensorProduct.map_tmul, Submodule.mkQ_apply, LinearMap.id_apply,
      JacobiSpace.selfChordWeight_mk, JacobiDiagram.selfChordWeight_restrict_empty]
    rw [show (1 : MvPolynomial (Fin (TangleSkeleton.linesCircles 1 0).circles ⊕
        Fin (TangleSkeleton.linesCircles 1 0).arcs) ℤ) = MvPolynomial.monomial 0 1 from rfl,
      JacobiSpace.thetaAction_monomial, one_smul]
    erw [JacobiDiagram.restrict_eq_self_of_eq_ends E _ _ Finset.sdiff_empty]
    simp [JacobiSpace.insertMonomial]
  · have := congrArg (JacobiSpace.selfChordWeight ℤ _ Empty) h
    rw [JacobiSpace.selfChordWeight_mk, hw, map_zero] at this
    exact one_ne_zero this

/-- The canonical embedding of `A'(↑)` is injective (a section of the quotient map).
See more: bar-natan-le-thurston-wheels, §3.1, unnumbered, pdf p. 11.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem canonicalInterval_injective : Function.Injective canonicalInterval.toLinearMap :=
  FramingFreeJacobiSpace.canonicalEmbedding_injective ℤ rfl

/-- On `A(↑)` the deframing operator kills the whole span of the diagrams with an isolated chord.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem framingRelations_le_ker_interval :
    JacobiSpace.framingRelations ℤ (.linesCircles 1 0) Empty ≤
      LinearMap.ker (JacobiSpace.deframe ℤ _ Empty) :=
  JacobiSpace.framingRelations_le_ker_deframe ℤ rfl

/-- CDM Exercise 4.4.6 (4) on `A(↑)`: the kernel of `p` is exactly the ideal `(Θ)`, here the span
of the diagrams with an isolated chord; and `p` is a projector (Exercise 4.4.6 (3)) on `A(↑)`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.4.5, pdf p. 110.
Catalogue: qt-def-the-framing-independent-diagram-space-a-x-and-its-embedding. -/
theorem ker_deframe_interval :
    LinearMap.ker (JacobiSpace.deframe ℤ (.linesCircles 1 0) Empty) =
        JacobiSpace.framingRelations ℤ _ Empty ∧
      ∀ x : JacobiSpace ℤ (.linesCircles 1 0) Empty,
        JacobiSpace.deframe ℤ _ _ (JacobiSpace.deframe ℤ _ _ x) = JacobiSpace.deframe ℤ _ _ x :=
  ⟨JacobiSpace.ker_deframe ℤ rfl, JacobiSpace.deframe_deframe ℤ rfl⟩

end JacobiDiagram.ChordSlideSanity
