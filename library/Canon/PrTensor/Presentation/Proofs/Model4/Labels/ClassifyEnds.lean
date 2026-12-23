import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifiedEnds
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ClassifyHom

/-!
# Sources and targets of classifications along a later direction

A classification along a direction other than the first has Kan fibrations as sources and targets
when, at each index vanishing above that direction, equivalences of edges of the first direction
are fibred over pairs of equivalences of their ends; which holds when invertible edges between
pairs of vertices lift with given start.

* `BraidedDualizability.BrTensModel.hasFibrantEnds_classify_succ`
* `BraidedDualizability.BrTensModel.fibration_lift_coreMap_succEnd`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace Canon.MultiSimplex

variable {n : ℕ} (i : Fin n) {X : MultiSimplicialSpace.{u} (n + 1)}

/-- The ends of a classification along a later direction are maps of pinned diagrams. -/
theorem classify_succ_end_app (e : Fin 2) (k : (MultiSimplex n)ᵒᵖ) :
    ((classify i.succ X).slice.map (SimplexCategory.δ e).op).app k =
      (pinnedDiagramMap (succEnd i X e k)
        (directionObjects_le_preimage i.succ X _)).app (op (k.unop i)) := by
  refine Eq.trans ?_ (Category.comp_id _)
  exact congrArg (((classifyFamily i.succ X).map _).app (op (k.unop i)) ≫ ·)
    (((classifyFamily i.succ X).obj _).map_id _)

/-- The vertices at an index vanishing above the direction, read at an index with any first
entry. -/
theorem exists_isIso_directionVertices_headIndex (a : SimplexCategory) (k : (MultiSimplex n)ᵒᵖ) :
    ∃ w : headIndex a (op (zeroAbove i k.unop)) ⟶
        op (zeroAbove i.succ (headIndex a k).unop),
      IsIso w ∧ w ≫ (toZeroAbove i.succ (headIndex a k).unop).op =
        (((Functor.curry.obj (cons n)).obj a).map (toZeroAbove i k.unop)).op :=
  ⟨(eqToHom (zeroAbove_cons_succ i a k.unop)).op, inferInstance,
    Quiver.Hom.unop_inj (toZeroAbove_cons_succ i a k.unop)⟩

/-- The objects along the direction are degeneracies of the equivalences at indices vanishing
above it. -/
theorem directionObjects_headIndex (a : SimplexCategory) (k : (MultiSimplex n)ᵒᵖ) :
    directionObjects i.succ X (headIndex a k) =
      (SSet.core _).image ((directionVertices i.succ X).map
        (((Functor.curry.obj (cons n)).obj a).map (toZeroAbove i k.unop)).op) := by
  let D := directionVertices i.succ X
  obtain ⟨w, hw, e⟩ := exists_isIso_directionVertices_headIndex i a k
  rw [← e]
  refine le_antisymm ?_ ?_ <;> rintro l _ ⟨x, hx, rfl⟩
  · refine ⟨(D.map (inv w)).app l x, SSet.core_le_preimage (D.map (inv w)) l hx, ?_⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (D.map_comp _ _) l) _).symm.trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg D.map
      (IsIso.inv_hom_id_assoc w (toZeroAbove i.succ (headIndex a k).unop).op)) l) x
  · exact ⟨(D.map w).app l x, SSet.core_le_preimage (D.map w) l hx,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (D.map_comp w _) l) x).symm⟩

/-- The vertices at an index vanishing above the direction are included by a monomorphism. -/
theorem mono_directionVertices_headIndex (a : SimplexCategory) (k : (MultiSimplex n)ᵒᵖ) :
    Mono ((directionVertices i.succ X).map
      (((Functor.curry.obj (cons n)).obj a).map (toZeroAbove i k.unop)).op) := by
  obtain ⟨w, hw, e⟩ := exists_isIso_directionVertices_headIndex i a k
  rw [← e, Functor.map_comp]
  exact @mono_comp _ _ _ _ _ _ inferInstance _ (mono_degeneracy (i := i.succ) (X := X) _)

variable (X) in
/-- Pairs of vertices of lines are pairs of points. -/
theorem isPullback_levelVertices_endsBase (k : MultiSimplex n) :
    IsPullback
      (SimplicialSpace.levelVerticesMap (pullback.fst _ _ : endsBase i k X ⟶ _))
      (SimplicialSpace.levelVerticesMap (pullback.snd _ _ : endsBase i k X ⟶ _))
      (SSet.stdSimplex.isTerminalObj₀.from
        (SimplicialSpace.levelVertices (laterLine i k X ⦋0⦌)))
      (SSet.stdSimplex.isTerminalObj₀.from
        (SimplicialSpace.levelVertices (laterLine i k X ⦋0⦌))) := by
  have pb := (IsPullback.of_hasPullback
    (SimplicialSpace.isTerminalPoint.from (laterLine i k X ⦋0⦌))
    (SimplicialSpace.isTerminalPoint.from (laterLine i k X ⦋0⦌))).map
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)))
  refine IsPullback.mk' (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun _ u u' e₁ e₂ ↦ pb.hom_ext e₁ e₂) fun C u v _ ↦ ?_
  have w : u ≫ SimplicialSpace.levelVerticesMap (SimplicialSpace.isTerminalPoint.from _) =
      v ≫ SimplicialSpace.levelVerticesMap (SimplicialSpace.isTerminalPoint.from _) :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  exact ⟨pb.lift u v w, pb.lift_fst _ _ w, pb.lift_snd _ _ w⟩

variable {i}

variable (X) in
/-- The restrictions to the two ends of the first direction are those of the pair of ends. -/
theorem levelVerticesMap_endsMap (k : MultiSimplex n) :
    SimplicialSpace.levelVerticesMap (endsMap i k X) ≫
        SimplicialSpace.levelVerticesMap (pullback.fst _ _) = succEnd i X 1 (op k) ∧
      SimplicialSpace.levelVerticesMap (endsMap i k X) ≫
        SimplicialSpace.levelVerticesMap (pullback.snd _ _) = succEnd i X 0 (op k) :=
  ⟨(Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg SimplicialSpace.levelVerticesMap (pullback.lift_fst _ _ _)),
    (Functor.whiskerRight_comp _ _ _).symm.trans
      (congrArg SimplicialSpace.levelVerticesMap (pullback.lift_snd _ _ _))⟩

/-- Equivalences of edges of the first direction are fibred over pairs of equivalences of their
ends when invertible edges between pairs of vertices lift with given start. -/
theorem fibration_lift_coreMap_succEnd (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong i.succ X)
    (k : MultiSimplex n) (h₀ : HasLiftingProperty
      (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι (SSet.invertibleArrowsOver
        (SimplicialSpace.levelVerticesMap (endsMap i k X)))) :
    Fibration
      (lift (SSet.coreMap (succEnd i X 1 (op k))) (SSet.coreMap (succEnd i X 0 (op k)))) := by
  have hb := isDiscretelyFibrant_endsBase (j := i) (k := k) hX
  have hbS := isSegalSpace_endsBase (j := i) (k := k) hX (hS.isSegalSpace _)
  have hd := isDiscretelyFibrant_direction hX i.succ ((cons n).obj (⦋1⦌, k))
  have hfib := SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_endsMap i k hX)
  have : SSet.Quasicategory (SimplicialSpace.levelVertices (laterLine i k X ⦋1⦌)) :=
    quasicategory_directionVertices hS (headIndex ⦋1⦌ (op k))
  have : SSet.Quasicategory ((directionVertices i.succ X).obj (headIndex ⦋1⦌ (op k))) :=
    quasicategory_directionVertices hS _
  have := hb.quasicategory_levelVertices hbS
  have : SSet.Quasicategory ((directionVertices i.succ X).obj (headIndex ⦋0⦌ (op k))) :=
    quasicategory_directionVertices hS _
  have : SSet.InnerFibration (SimplicialSpace.levelVerticesMap (endsMap i k X)) :=
    hfib.innerFibration_levelVerticesMap hd hb (hS.isSegalSpace _) hbS
  have hK := SSet.kanComplex_core
    (hasEquivalenceHornFillers_directionVertices hS (headIndex ⦋0⦌ (op k)))
  have hc : Fibration (SSet.coreMap (SimplicialSpace.levelVerticesMap (endsMap i k X))) :=
    SSet.fibration_coreMap (hb.hasEquivalenceHornFillers_levelVertices hbS)
      (hfib.hasEquivalenceHornLifts_levelVerticesMap hd hb (hS.isSegalSpace _) hbS) h₀
  exact fibration_lift_coreMap (isPullback_levelVertices_endsBase i X k) hK hK
    (levelVerticesMap_endsMap X k).1 (levelVerticesMap_endsMap X k).2 hc

variable (i)

/-- A classification along a later direction has Kan fibrations as sources and targets if, at
indices vanishing above it, equivalences of edges of the first direction are fibred over pairs of
equivalences of their ends. -/
theorem hasFibrantEnds_classify_succ (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong i.succ X)
    (h₀ : ∀ k : MultiSimplex n, Fibration (lift
      (SSet.coreMap (succEnd i X 1 (op (zeroAbove i k))))
      (SSet.coreMap (succEnd i X 0 (op (zeroAbove i k)))))) :
    HasFibrantEnds (classify i.succ X) := by
  intro k
  let D := directionVertices i.succ X
  have hd := fun (a : SimplexCategory) (k' : MultiSimplex n) ↦
    isDiscretelyFibrant_direction hX i.succ ((cons n).obj (a, k'))
  have hb := fun k' : MultiSimplex n ↦ isDiscretelyFibrant_endsBase (j := i) (k := k') hX
  have hbS := fun k' : MultiSimplex n ↦
    isSegalSpace_endsBase (j := i) (k := k') hX (hS.isSegalSpace _)
  have hq := fun (a : SimplexCategory) (k' : MultiSimplex n) ↦
    quasicategory_directionVertices hS (headIndex a (op k'))
  have hqb : ∀ k', SSet.Quasicategory (SimplicialSpace.levelVertices (endsBase i k' X)) :=
    fun k' ↦ (hb k').quasicategory_levelVertices (hbS k')
  have hfib := fun k' ↦ SimplicialSpace.IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_endsMap i k' hX)
  have hin : ∀ k', SSet.InnerFibration (SimplicialSpace.levelVerticesMap (endsMap i k' X)) :=
    fun k' ↦ (hfib k').innerFibration_levelVerticesMap (hd ⦋1⦌ k') (hb k') (hS.isSegalSpace _)
      (hbS k')
  have hho : ∀ k', SSet.HasEquivalenceHornLifts
      (SimplicialSpace.levelVerticesMap (endsMap i k' X)) :=
    fun k' ↦ (hfib k').hasEquivalenceHornLifts_levelVerticesMap (hd ⦋1⦌ k') (hb k')
      (hS.isSegalSpace _) (hbS k')
  have hfst := fun k' ↦ (levelVerticesMap_endsMap X (i := i) k').1
  have hsnd := fun k' ↦ (levelVerticesMap_endsMap X (i := i) k').2
  -- the equivalences at the index vanishing above the direction
  let k₀ := zeroAbove i k.unop
  have : SSet.Quasicategory (SimplicialSpace.levelVertices (laterLine i k.unop X ⦋1⦌)) :=
    hq ⦋1⦌ k.unop
  have : SSet.Quasicategory (D.obj (headIndex ⦋0⦌ (op k₀))) := hq ⦋0⦌ k₀
  have hcore := h₀ k.unop
  have hmono := fun a ↦ mono_directionVertices_headIndex (X := X) i a k
  have hcomm : ∀ e : Fin 2,
      D.map (((Functor.curry.obj (cons n)).obj ⦋1⦌).map (toZeroAbove i k.unop)).op ≫
          succEnd i X e k =
        succEnd i X e (op k₀) ≫
          D.map (((Functor.curry.obj (cons n)).obj ⦋0⦌).map (toZeroAbove i k.unop)).op := by
    intro e
    refine (D.map_comp _ _).symm.trans ((congrArg D.map (Quiver.Hom.unop_inj ?_)).trans
      (D.map_comp _ _))
    refine ((cons n).map_comp _ _).symm.trans (Eq.trans ?_ ((cons n).map_comp _ _))
    exact congrArg (cons n).map (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  have hobj := fibration_lift_restrictMap_image (hcomm 1) (hcomm 0) (SSet.core_le_preimage _)
    (SSet.core_le_preimage _) hcore (directionObjects_headIndex i ⦋1⦌ k)
    (directionObjects_headIndex i ⦋0⦌ k) (directionObjects_headIndex i ⦋0⦌ k)
    (directionObjects_le_preimage i.succ X _) (directionObjects_le_preimage i.succ X _)
  have := fibration_lift_pinnedDiagramMap_app (isPullback_levelVertices_endsBase i X k.unop)
    ((hb k.unop).hasEquivalenceHornFillers_levelVertices (hbS k.unop)) (hho k.unop) (hfst k.unop)
    (hsnd k.unop) (directionObjects_le_core (headIndex ⦋1⦌ k)) _ _ hobj (op (k.unop i))
  rw [show lift ((classify i.succ X).sourceMap.app k) ((classify i.succ X).targetMap.app k) = _ from
    congrArg₂ lift (classify_succ_end_app i 1 k) (classify_succ_end_app i 0 k)]
  exact this

end BraidedDualizability.BrTensModel
