import Canon.StandardForms.AnySize.Proofs.CounitFamily
import Canon.StandardForms.AnySize.Proofs.CounitPieces
import Canon.StandardForms.AnySize.Proofs.DiscPairs
import Canon.StandardForms.AnySize.Proofs.DualizableFamily
import Canon.StandardForms.AnySize.Proofs.PathArrows

/-!
# Pairs whose values at the cuts of circles are counits

A pair of a theory on 1-manifolds and a family of 2-morphisms over the round discs has a value at
every cut of the circle of a disc into two halves.  If these values are counits of adjunctions, then
so are those of the images of the pair under maps of targets.  The condition descends to the pieces
of the target onto which countable diagrams retract, and is the same for a small target and its lift
to a larger universe.

## Main definitions

* `StandardForms.AnySize.cutData C Z η k T`: the value of a pair at a cut.
* `StandardForms.AnySize.HasCutCounits E C s`: all values of the pair `s` at cuts give counits.

## Main results

* `StandardForms.AnySize.HasCutCounits.map`, `StandardForms.AnySize.HasCutCounits.of_incl`
* `StandardForms.AnySize.hasCutCounits_discPairsLift`: lifts of small targets.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma)
open CobordismLurie.AnyUniverse (SubDiagram RetractsCountable hasSupportedLevels_valueAt)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

section Data

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1} {R : SSet.{w}}
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1))
  (Z : (symmMonoidalFun A (C ⋙ truncation 1 1)).core _⦋0⦌)
  (η : (coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj R)
    (unitalCellIndex ⋙ Functor.uncurry.obj C)) _⦋0⦌)
  (k : R _⦋0⦌) (T : ((A.obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)

/-- The value of a pair of a theory `Z` and a family `η` of 2-morphisms at a member `k` of the
family and a composable pair `T`, a cut of the boundary of `k`. -/
def cutData : CutData (C.obj (1 : ℕ)) where
  glue := pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
    (pathMap ((evalEdge (F := objectsDiagram A) (G := Functor.uncurry.obj (C ⋙ truncation 1 1))
      (Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
        (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)) :
          (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × _) ⟶ ((1 : ℕ), op fun _ => ⦋1⦌))
      (withCell (A := A) (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T)).app _ Z) ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)
  side := pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
    (pathMap ((evalEdge (F := (Functor.const (Ends × UnitalArrowShape)).obj R)
      (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
      (Prod.mkHom (Limits.WidePushoutShape.Hom.init 0) (𝟙 _) :
        ((none, ⟨(1, none), Or.inl rfl⟩) : Ends × UnitalArrowShape) ⟶
          (some 0, ⟨(1, none), Or.inl rfl⟩)) k).app _ η) ≫
      (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)
  disc := HoArrow.ofEdge (X := pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
    (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
      ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj R)
        (G := unitalCellIndex ⋙ Functor.uncurry.obj C) (none, ⟨(1, none), Or.inl rfl⟩)
          k).app _ η))
  halves := ((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
    ((symmMonoidalFun.evalAt (A := A) (C ⋙ truncation 1 1) (op fun _ => ⦋2⦌) T).app _ Z)

variable {C} {C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)}

/-- Maps of targets carry the values at cuts to those of the images. -/
theorem cutData_map (g : C ⟶ C') :
    (cutData C Z η k T).map (g.app (1 : ℕ)) =
      cutData C' (((coherentAlong lowIndex _).map g).app _ Z)
        (((coherentAlong unitalCellIndex _).map g).app _ η) k T := by
  have h₁ := (g.app (1 : ℕ)).naturality (relabelLow ⦋1⦌).op
  have h₂ := (g.app (1 : ℕ)).naturality (relabelHigh ⦋1⦌).op
  have h₃ := (g.app (1 : ℕ)).naturality (relabelLow ⦋2⦌).op
  have h : ∀ {K L : SSet.{w}} {b b' : K ⟶ L}, b = b' → ∀ s, b.app (op ⦋0⦌) s = b'.app _ s := by
    rintro _ _ _ _ rfl _
    rfl
  unfold cutData CutData.map
  congr 1
  · refine (map_pathHoArrow _ _).trans (congrArg (pathHoArrow _) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))))
    exact pathMap_evalEdge_comp (Functor.whiskerLeft lowIndex (Functor.uncurry.map g)) _ _ Z
  · refine (map_pathHoArrow _ _).trans (congrArg (pathHoArrow _) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))))
    exact pathMap_evalEdge_comp (Functor.whiskerLeft unitalCellIndex (Functor.uncurry.map g)) _ _ η
  · exact (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge (h h₂ _))
  · exact h h₃ _

end Data

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The value of a pair at every cut of the circle of a disc gives the counit of an adjunction
between the values of the halves of the circle. -/
def HasCutCounits (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1))
    (s : ((discPairsFrom.{w} E).obj C) _⦋0⦌) : Prop :=
  ∀ k T, IsCircleCut E k T → IsCutCounit (ULift.{w} (Fin 2)) (C.obj (1 : ℕ))
    (cutData C s.1.1 s.1.2 (ULift.up k) (ULift.up T))

variable {E}

/-- Maps of targets keep pairs whose values at cuts give counits. -/
theorem HasCutCounits.map {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (g : C ⟶ C')
    {s : ((discPairsFrom.{w} E).obj C) _⦋0⦌} (h : HasCutCounits E C s) :
    HasCutCounits E C' (((discPairsFrom.{w} E).map g).app _ s) := fun k T hT =>
  (congrArg (IsCutCounit _ _) (cutData_map _ _ _ _ g)).mp ((h k T hT).map (g.app (1 : ℕ)))

/-- **Counits descend**: a pair in a piece onto which countable diagrams retract has values at cuts
that give counits if its image has. -/
theorem HasCutCounits.of_incl {D : SegalGamma × (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
    {Y : SubDiagram D} (hY : RetractsCountable Y)
    {s : ((discPairsFrom.{w} E).obj (Functor.curry.obj Y.diagram)) _⦋0⦌}
    (h : HasCutCounits E (Functor.curry.obj D)
      (((discPairsFrom.{w} E).map (Functor.curry.map Y.incl)).app _ s)) :
    HasCutCounits E (Functor.curry.obj Y.diagram) s := fun k T hT =>
  .of_incl (hasSupportedLevels_valueAt (1 : ℕ)) (ULift.up 0) hY
    ((congrArg (IsCutCounit _ _) (cutData_map _ _ _ _ (Functor.curry.map Y.incl))).mpr (h k T hT))

section Lift

open BraidedDualizability.BrTensModel.Small BraidedDualizability.FFTEngine

variable {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} (hZ : IsSymmetricMonoidalComplete Z)

/-- The condition on a pair for a small target, in terms of its values at cuts of circles. -/
theorem isCounitLift_iff (x : (circleLifts E Z hZ) _⦋0⦌) :
    IsCounitLift E Z hZ x ↔ ∀ k T, IsCircleCut E k T → IsCutCounit (Fin 2) (Z.obj (1 : ℕ))
      (cutData Z ((circleLifts.theory E Z hZ).app _ x) ((circleLifts.family E Z hZ).app _ x) k
        T) := by
  refine forall₃_congr fun k T hT => ⟨?_, ?_⟩
  · rintro ⟨v, q, e, ⟨-, u, hu, hv⟩, hq, hvq, ht, a, h⟩
    exact ⟨u, v, q, e, hu, hv, hq, hvq, a, ht, h⟩
  · rintro ⟨u, v, q, e, hu, hv, hq, hvq, a, ht, h⟩
    exact ⟨v, q, e, ⟨hT, u, hu, hv⟩, hq, hvq, ht, a, h⟩

/-- **Counits at cuts in lifts**: at the lift of a small target the values of a lifted pair at cuts
give counits if and only if those of the pair do. -/
theorem hasCutCounits_discPairsLift (x : (circleLifts E Z hZ) _⦋0⦌) :
    HasCutCounits E (liftGamma.{w} Z) ((discPairsLift E Z hZ).hom.app _ (ULift.up x)) ↔
      IsCounitLift E Z hZ x := by
  refine (forall₃_congr fun k T _ => ⟨fun h => ?_, fun h => ?_⟩).trans (isCounitLift_iff hZ x).symm
  · refine (congrArg (IsCutCounit (Fin 2) (Z.obj (1 : ℕ))) ?_).mp
      (h.family (downFamily Z _) Equiv.ulift)
    unfold cutData CutData.family
    congr 1
    · exact hoMap_pathHoArrow _ (.comp (commutes_evalEdge _ _ _ _ _ fun _ _ => rfl)
        ((downFamily Z _).natural (relabelLow ⦋1⦌).op))
    · exact hoMap_pathHoArrow _ (.comp (commutes_evalEdge _ _ _ _ _ fun _ _ => rfl)
        ((downFamily Z _).natural (relabelLow ⦋1⦌).op))
    · exact hoMap_ofEdge _ _
  · refine (congrArg (IsCutCounit _ ((liftGamma.{w} Z).obj (1 : ℕ))) ?_).mp
      (h.family (upFamily Z _) Equiv.ulift.symm)
    unfold cutData CutData.family
    congr 1
    · exact hoMap_pathHoArrow _ (.comp (commutes_evalEdge _ _ _ _ _ fun _ _ => rfl)
        ((upFamily Z _).natural (relabelLow ⦋1⦌).op))
    · exact hoMap_pathHoArrow _ (.comp (commutes_evalEdge _ _ _ _ _ fun _ _ => rfl)
        ((upFamily Z _).natural (relabelLow ⦋1⦌).op))
    · exact hoMap_ofEdge _ _

end Lift

end StandardForms.AnySize
