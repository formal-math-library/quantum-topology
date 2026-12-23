/-
The cobordisms presented by unknots.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Invariant.Sanity
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PresentedExists
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnValue
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugClass

/-!
# The cobordisms presented by unknots

Surgery on an unknot in the cube gives the cube again if the framing is `1`, and another cobordism of
squares if the framing is `0`.  So an unknot drawn with one crossing presents the cube, and an
unknot drawn without crossings does not.

## Main definitions and results

* `StatementNotions.curledUnknot`: the unknot with one crossing.
* `StatementNotions.presentsCobordism_curledUnknot`: it presents the cube.
* `StatementNotions.exists_presentsCobordism_unknot`: the unknot without crossings presents another
  class.
-/

open CategoryTheory MonoidalCategory TangleB FiniteTypeFoundations Kirby

noncomputable section

namespace StatementNotions

/-- Where there are no arcs, digging changes nothing. -/
theorem isDugFrom_toCobordism (B : BottomTopTangle 0 0) : IsDugFrom B.toCobordism B :=
  ⟨.id _, Topology.IsEmbedding.id, by simp [BottomTopTangle.exterior], fun _ => rfl,
    fun _ _ h => congrArg B.bottom (Subtype.ext h.symm),
    fun _ _ h => congrArg B.top (Subtype.ext h.symm), fun i => i.elim0, fun i => i.elim0⟩

/-- Surgery is possible on every framed link in the cube. -/
theorem exists_isSurgeryOn_link {k : ℕ} (S : FramedTangleB (0 + 0) k) :
    ∃ B : BottomTopTangle 0 0, IsSurgeryOn S B :=
  let ⟨_, B, _, h, _⟩ := HasStandardEnds.exists_isPresentedClass (g := 0) (f := 0) (S := S)
    (fun a => isEmptyElim a) (fun i => i.elim0) fun i => i.elim0
  ⟨B, h⟩

/-- The result of surgery on a member is dug from the class of a framed link. -/
theorem dugClass_of_isSurgeryOn {v w : FT} {F : v ⟶ w} {k : ℕ} {S : FramedTangleB (0 + 0) k}
    (hS : FT.IsMember F S) {B : BottomTopTangle 0 0} (hB : IsSurgeryOn S B) :
    DugClass F (CobordismClass.mk B.toCobordism) :=
  ⟨k, S, B, _, hS, hB, isDugFrom_toCobordism B, rfl⟩

/-! ### Framing one -/

/-- An unknot drawn with one crossing. -/
def curledUnknot : KirbyDiagram 0 0 :=
  (KirbyDiagram.cup.comp (KirbyDiagram.crossingInv 1 1)).comp KirbyDiagram.cap

/-- The framed link that the unknot with one crossing draws. -/
def curledClass : FT.of [] ⟶ FT.of [] :=
  (FramedHom.cup true ≫ (β_ (FT.of [false]) (FT.of [true])).inv) ≫ FramedHom.cap true

/-- The crossing is one turn of the framing. -/
theorem isMember_curledClass : FT.IsMember curledClass (FramedTangleB.twistedRing 1) := by
  have h := (InvariantSanity.presents_kinkLink false).isClassOf_slabWord
  rw [← FramedHom.Stacking.real_ofWord] at h
  refine (congrArg (FT.IsMember · (FramedTangleB.twistedRing 1)) ?_).mpr h
  refine ((FT.wordFunctor_map_eq_iff curledClass
    (RibbonCat.ofWord _ (InvariantSanity.kinkLink false).isPath_slabWord)).1 ?_).symm
  refine ((FT.wordFunctor.map_comp _ _).trans
    (congrArg (· ≫ _) (FT.wordFunctor.map_comp _ _))).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg₂ (· ≫ ·) ((FT.wordFunctor_map_eq_iff _ _).2 (FT.classFunctor_map_cup true))
    (congrArg₂ (· ≫ ·) (congrArg Iso.inv ((FT.wordFunctor_mapIso_braiding [false] [true]).trans
      (RibbonCat.braiding_pt_pt false true)))
      ((FT.wordFunctor_map_eq_iff _ _).2 (FT.classFunctor_map_cap true)))

/-- **The unknot with one crossing presents the cube.** -/
theorem presentsCobordism_curledUnknot : PresentsCobordism (s := 0) (t := 0) curledUnknot
    (CobordismClass.mk (Cobordism.identity 0)) := by
  refine presentsCobordism_iff.2 ⟨_, _, curledClass,
    .comp (.comp (.cup true) (.crossingInv [false] [true])) (.cap true), ?_⟩
  rw [show CobordismClass.mk (Cobordism.identity 0) = CobordismClass.mk cubeCobordism from
    Quot.sound identity_zero_equivalent_cube]
  exact dugClass_of_isSurgeryOn isMember_curledClass
    SurgerySanity.ring_one_isSurgeryPresentation.2

/-! ### Framing zero -/

/-- The framed link that the unknot without crossings draws. -/
def flatClass : FT.of [] ⟶ FT.of [] :=
  FramedHom.cup true ≫ FramedHom.cap false

/-- Without crossings the framing does not turn. -/
theorem isMember_flatClass : FT.IsMember flatClass (FramedTangleB.twistedRing 0) := by
  have h := PresentsSanity.presents_circle.isClassOf_slabWord
  rw [← FramedHom.Stacking.real_ofWord] at h
  refine (congrArg (FT.IsMember · (FramedTangleB.twistedRing 0)) ?_).mpr h
  refine ((FT.wordFunctor_map_eq_iff flatClass
    (RibbonCat.ofWord _ QTangleExamples.circle.isPath_slabWord)).1 ?_).symm
  exact (FT.wordFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·)
    ((FT.wordFunctor_map_eq_iff _ _).2 (FT.classFunctor_map_cup true))
    ((FT.wordFunctor_map_eq_iff _ _).2 (FT.classFunctor_map_cap false)))

/-- **The unknot without crossings presents a class that is not the cube's.** -/
theorem exists_presentsCobordism_unknot :
    ∃ x, PresentsCobordism (s := 0) (t := 0) (KirbyDiagram.cup.comp KirbyDiagram.cap) x ∧
      x ≠ CobordismClass.mk (Cobordism.identity 0) := by
  obtain ⟨B, hB⟩ := exists_isSurgeryOn_link (FramedTangleB.twistedRing 0)
  refine ⟨_, presentsCobordism_iff.2 ⟨_, _, flatClass, .comp (.cup true) (.cap false),
    dugClass_of_isSurgeryOn isMember_flatClass hB⟩, fun h => ?_⟩
  obtain ⟨F, -⟩ := Cobordism.equivalent_of_mk_eq
    (h.trans (Quot.sound identity_zero_equivalent_cube))
  exact SurgerySanity.ring_zero_not_isSurgeryPresentation B
    ⟨(AlgebraicTopology.hasHomologyOfPoint_congr ℤ F).2 LMOExamples.isHomologyCube_emptyTangle, hB⟩

end StatementNotions

end
