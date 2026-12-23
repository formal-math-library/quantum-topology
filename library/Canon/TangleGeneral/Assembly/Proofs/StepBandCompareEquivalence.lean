import Canon.TangleGeneral.Assembly.Proofs.StepBandCompare
import Canon.TangleGeneral.Glued.Proofs.SingularOverTransposeEquivalence

/-!
# Configurations on a band are weakly equivalent to their readings in the truncation

The tangles on the band over standard simplices, with the intervals of the framed point, include
levelwise by weak equivalences in those over extended simplices with intervals, and meet the empty
tangles and the faces only in their own; the ends of an edge do not meet.  So restriction to them
is a trivial fibration, and configurations over an object are weakly equivalent to those in the
truncation.

## Main results

* `TangleGeneral.relativeOver_bandMember`: the conditions on the members.
* `TangleGeneral.rlp_bandCompare`, `fibration_bandCompare`: the comparison is a trivial fibration.
* `TangleGeneral.isWeakEquivalence_bandCompare`: the weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime timeIntervals)
open TangleGeneral.DimensionOne (withPointTime isWeakEquivalence_withPointTime)
open TangleGeneral.Glued

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {k n : ℕ}

/-- Intervals with those of the framed point determine the intervals. -/
theorem mono_timeIntervals : Mono (timeIntervals k n) :=
  (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).2 fun _ ↦
    (mono_iff_injective _).2 fun I I' e ↦ funext fun i ↦
      (IntSimplex.snocFamily_castSucc (K := fun i : Fin (k + n + 1) ↦ (K.unop i).len) I _ i
        ).symm.trans ((congrFun e i.castSucc :).trans
          (IntSimplex.snocFamily_castSucc (K := fun i : Fin (k + n + 1) ↦ (K.unop i).len) I' _ i))

/-- Configurations with the intervals of the framed point determine the configurations. -/
theorem mono_withPointTime {X : Type} [TopologicalSpace X] (a : C(X, Descent.Planes 0 k n)) :
    Mono (withPointTime a) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (NatTrans.mono_iff_mono_app _).2 fun _ ↦
    (mono_iff_injective _).2 fun _ _ e ↦ (congrArg Prod.fst e :)

variable {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P)
  (π : C(P × B, Descent.Planes 0 k n))

/-- The standard part with the intervals of the framed point is a monomorphism. -/
theorem mono_stdBand_withPointTime (x : (Functor.Elements T)ᵒᵖ) :
    Mono (Functor.whiskerLeft (forgetTime k n) ((stdBand q π).app x) ≫
      withPointTime (pathStart (extBandPlanes q π x.unop.2))) := by
  have h : Mono ((stdBand q π).app x) := mono_map_of_injective _ _ (injective_pathMap _ _
    fun a b e ↦ Prod.ext
      (((ExtSimplex.toStdSimplex_ofStdSimplex a.1).symm.trans
        (congrArg ExtSimplex.toStdSimplex (congrArg Prod.fst e :))).trans
          (ExtSimplex.toStdSimplex_ofStdSimplex b.1))
      (congrArg Prod.snd e :))
  have h' : Mono (Functor.whiskerLeft (forgetTime k n) ((stdBand q π).app x)) :=
    (NatTrans.mono_iff_mono_app _).2 fun K ↦ (NatTrans.mono_iff_mono_app _).1 h _
  exact @mono_comp _ _ _ _ _ _ h' _ (mono_withPointTime _)

/-- **The standard part of the band with the intervals of the framed point meets the empty tangles
and the faces only in its own.** -/
theorem relativeOver_bandMember :
    RelativeOver
      (Functor.whiskerRight (baseOver (bandBase (q ≫ extSing.toSing P) π))
        ((Functor.whiskeringLeft _ _ SSet.{0}).obj (forgetTime k n)))
      (baseOver (timedBandBase q π)) (prismRead (timeIntervals k n)) (bandMember q π) where
  comp := bandMember_base q π
  mono x := by
    have := mono_stdBand_withPointTime q π x
    exact Local.mono_whiskerRight _ _
  mono_part m := by
    have := mono_timeIntervals (k := k) (n := n)
    exact Local.mono_whiskerRight _ _
  isLocal x := Local.isLocal_of_levelwise fun K ↦
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 ((isWeakEquivalence_stdBand q π x
      ((forgetTime k n).obj K)).comp (isWeakEquivalence_withPointTime _ K))).whiskerRight _
  isLocal_part m := Local.isLocal_of_levelwise fun K ↦
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (Slices.isWeakEquivalence_timeIntervals K)).whiskerRight _
  mem_range m s {K l} y := by
    rintro ⟨⟨I, t⟩, e⟩
    exact ⟨(((DimensionOne.timeInit k n).app K).app l I, y.2),
      Prod.ext (emptyLabelled_eq_of_map
        (a := pathStart (bandPlanes (q ≫ extSing.toSing P) π s))
        (a' := pathStart (extBandPlanes q π s))
        (pathMap (π' := extBandPlanes q π s) (π := bandPlanes (q ≫ extSing.toSing P) π s)
          (stdPart B m) fun z ↦ congrArg π (extBandMap_stdPart q s z)) (fun _ ↦ rfl) y.1 _
          (congrArg (fun z ↦ z.1.1) e :).symm) rfl⟩
  mem_face m s i {K l} y := by
    rintro ⟨⟨⟨σ, I⟩, t⟩, e⟩
    obtain ⟨z, hz, -⟩ := exists_map_pathMap_of_square
      (π := extBandPlanes q π s) (πY := bandPlanes (q ≫ extSing.toSing P) π s)
      (πY' := extBandPlanes q π (T.δ i s))
      (πW := bandPlanes (q ≫ extSing.toSing P) π (T.δ i s)) (stdPart B (m + 1))
      (fun z ↦ congrArg π (extBandMap_stdPart q s z)) (extFace B i)
      (fun z ↦ extBandPlanes_affine q π (SimplexCategory.δ i).op rfl z) (injective_extFace i)
      (simplexFace B i)
      (fun z ↦ bandPlanes_affine (q ≫ extSing.toSing P) π (SimplexCategory.δ i).op rfl z)
      (stdPart B m) (fun z ↦ congrArg π (extBandMap_stdPart q (T.δ i s) z))
      (fun w ↦ Prod.ext (ExtSimplex.map_ofStdSimplex _ _).symm rfl) (faceRetraction B i)
      (fun z z' h ↦ simplexFace_faceRetraction i
        ((congrArg (fun w : ExtSimplex (m + 1) × B ↦ w.1.1 i) h).trans
          (ExtSimplex.map_succAbove_val_self i z'.1)))
      y.1 σ (congrArg (fun z ↦ z.1.1) e :).symm
    exact Or.inr ⟨(z, t), Prod.ext hz (congrArg Prod.snd e :)⟩
  mem_end s {i j} hij {K l} y y' e := by
    refine absurd ?_ hij
    have h := congrArg (fun t ↦ (SSet.stdSimplex.objEquiv t).toOrderHom 0)
      (congrArg Prod.snd e :)
    have h' : i.succAbove 0 = j.succAbove 0 := by
      refine Eq.trans (congrArg i.succAbove (Subsingleton.elim _ _)) (h.trans
        (congrArg j.succAbove (Subsingleton.elim _ _)))
    revert h'
    fin_cases i <;> fin_cases j <;> simp

variable (C : NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)

/-- **The comparison with the configurations in the truncation is a trivial fibration.** -/
theorem rlp_bandCompare (hC : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (bandCompare q π C x) :=
  (relativeOver_bandMember q π).rlp_fibreTranspose (readAdjunction k n)
    (meetsOver_timedBandBase q π) (Local.isTarget_replacement hC hK) _ _
    (constPoint_singTranspose C x)

/-- It is a fibration. -/
theorem fibration_bandCompare (hC : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Fibration (bandCompare q π C x) :=
  fibration_of_rlp (rlp_bandCompare q π C x hC hK)

/-- **The configurations over an object are weakly equivalent to those in the truncation.** -/
theorem isWeakEquivalence_bandCompare (hC : IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) : Canon.IsWeakEquivalence (bandCompare q π C x) :=
  (relativeOver_bandMember q π).isWeakEquivalence_fibreTranspose (readAdjunction k n)
    (meetsOver_timedBandBase q π) (Local.isTarget_replacement hC hK) _ _
    (constPoint_singTranspose C x)

end TangleGeneral
