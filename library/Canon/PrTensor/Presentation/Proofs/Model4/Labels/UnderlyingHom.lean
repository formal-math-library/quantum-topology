import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare
import Canon.Lemmas.HigherCat.UnderlyingSegalZero

/-!
# Maps that become equivalences on underlying fold Segal spaces, on spaces of arrows

A map `f` of uple spaces with Kan levels is an *underlying equivalence* when the underlying fold
Segal space takes it to a levelwise weak equivalence.  So is the natural map from the underlying
fold Segal space, and the map induced by an underlying equivalence on a space of arrows is one
again.  Hence the iterated spaces of arrows of the underlying fold Segal space are compared, in
all depths, with those of the uple space.

## Main definitions and results

* `BraidedDualizability.BrTensModel.IsUnderlyingEquivalence`
* `BraidedDualizability.BrTensModel.IsUnderlyingEquivalence.homSpaceMap`
* `BraidedDualizability.BrTensModel.isUnderlyingEquivalence_counit`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace BraidedDualizability.BrTensModel

variable {n : ℕ}

/-- A map of uple spaces with Kan levels that becomes a levelwise weak equivalence on underlying
fold Segal spaces. -/
structure IsUnderlyingEquivalence {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) : Prop where
  /-- The levels of the source are Kan complexes. -/
  kan_source : ∀ k, SSet.KanComplex (X.obj k)
  /-- The levels of the target are Kan complexes. -/
  kan_target : ∀ k, SSet.KanComplex (Y.obj k)
  /-- The underlying fold Segal space of the map is a levelwise weak equivalence. -/
  isWeakEquivalence : ∀ k, IsWeakEquivalence (((underlyingSegal n).map f).app k)

/-- The natural map from the underlying fold Segal space is an underlying equivalence. -/
theorem isUnderlyingEquivalence_counit (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ k, SSet.KanComplex (X.obj k)) :
    IsUnderlyingEquivalence ((underlyingSegalCounit n).app X) :=
  ⟨kanComplex_underlyingSegal_obj n X hX, hX,
    isWeakEquivalence_underlyingSegal_map_counit_app n X hX⟩

namespace IsUnderlyingEquivalence

/-- An underlying equivalence is an equivalence on spaces of objects. -/
theorem isWeakEquivalence_zeroIndex {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hf : IsUnderlyingEquivalence f) : IsWeakEquivalence (f.app (op (zeroIndex n))) := by
  have h := congrArg (fun t => NatTrans.app t (op (zeroIndex n)))
    ((underlyingSegalCounit n).naturality f)
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex n X hf.kan_source) ?_
  refine (congrArg IsWeakEquivalence h).mp ?_
  exact (hf.isWeakEquivalence _).comp
    (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex n Y hf.kan_target)

/-- A map of squares of spaces of objects. -/
abbrev pairsMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) :
    objectPairs X ⟶ objectPairs Y :=
  ((vertexPowers n).map (((evaluation (Fin n → SimplexCategory)ᵒᵖ SSet.{u}).obj
    (op (zeroIndex n)) ⋙ Functor.const (Fin n → SimplexCategory)ᵒᵖ).map
      ((curryMap f).app (op ⦋0⦌)))).app (op ⦋1⦌)

/-- The pairs of objects are natural. -/
theorem objPair_comp_pairsMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (x y : X.Obj) :
    objPair X x y ≫ pairsMap f = objPair Y (objMap f x) (objMap f y) := by
  refine NatTrans.ext (funext fun k => vertexPower.hom_ext fun (v : Fin 2) => ?_)
  fin_cases v
  · exact congrArg (fun t => t.app (op (zeroIndex n))) (objPoint_comp_curryMap f x)
  · exact congrArg (fun t => t.app (op (zeroIndex n))) (objPoint_comp_curryMap f y)

/-- The step in the first direction commutes with the inclusion of the spaces of arrows. -/
theorem homToRestrict_comp_map {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) (x y : X.Obj) :
    homToRestrict X x y ≫ ((restrictObjects n).map (curryMap f)).app (op ⦋1⦌) =
      NUpleSimplicialSpace.homSpaceMap f x y ≫ homToRestrict Y (objMap f x) (objMap f y) := by
  refine NatTrans.ext (funext fun k => ?_)
  obtain ⟨hf, hg, e⟩ := restrictObjects_map_app_app Y.curry (curryMap f) (op ⦋1⦌) k
  refine ((congrArg ((homToRestrict X x y).app k ≫ ·) e).trans ?_)
  refine (congrArg (· ≫ _) (Category.comp_id _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
  dsimp only [NUpleSimplicialSpace.homSpaceMap, hoPullbackFunctor.map]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (congrArg (fun t => t.app k) (objPair_comp_pairsMap f x y)).trans
      (Category.id_comp _).symm
  · refine vertexPower.hom_ext fun (v : Fin 2) => ?_
    fin_cases v
    · exact congrArg (fun t => t.app k) (tensorHom_fst
        ((curryMap f).app (op ⦋0⦌)) ((curryMap f).app (op ⦋0⦌))).symm
    · exact congrArg (fun t => t.app k) (tensorHom_snd
        ((curryMap f).app (op ⦋0⦌)) ((curryMap f).app (op ⦋0⦌))).symm

/-- The step in the first direction commutes with the pairs of objects. -/
theorem restrictToPairs_comp_map {X Y : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) :
    restrictToPairs X ≫ pairsMap f =
      ((restrictObjects n).map (curryMap f)).app (op ⦋1⦌) ≫ restrictToPairs Y := by
  refine NatTrans.ext (funext fun k => ?_)
  obtain ⟨hf, hg, e⟩ := restrictObjects_map_app_app Y.curry (curryMap f) (op ⦋1⦌) k
  refine Eq.trans ?_ (congrArg (· ≫ (restrictToPairs Y).app k) e).symm
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _)).symm)
  exact (hoPullback.map_snd _ _ _ hf hg).symm

/-- An underlying equivalence induces one on the spaces of arrows, in at least two directions. -/
theorem homSpaceMap_succ_succ {X Y : NUpleSimplicialSpace.{u} (n + 2)} {f : X ⟶ Y}
    (hf : IsUnderlyingEquivalence f) (x y : X.Obj) :
    IsUnderlyingEquivalence (NUpleSimplicialSpace.homSpaceMap f x y) := by
  refine ⟨kanComplex_homSpace_obj hf.kan_source x y, kanComplex_homSpace_obj hf.kan_target _ _,
    fun k => ?_⟩
  let g := ((restrictObjects (n + 1)).map (curryMap f)).app (op ⦋1⦌)
  have kR : ∀ {W : NUpleSimplicialSpace.{u} (n + 2)}, (∀ l, SSet.KanComplex (W.obj l)) → ∀ l,
      SSet.KanComplex ((((restrictObjects (n + 1)).obj W.curry).obj (op ⦋1⦌)).obj l) :=
    fun hW l => kanComplex_restrictObjects_obj_obj _
      (fun a κ => hW (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))) _ l
  have kpt : ∀ l, SSet.KanComplex (((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj l) := fun _ => kanComplex_stdSimplex_zero
  have kP : ∀ {W : NUpleSimplicialSpace.{u} (n + 2)}, (∀ l, SSet.KanComplex (W.obj l)) → ∀ l,
      SSet.KanComplex ((objectPairs W).obj l) := fun {W} hW l =>
    have : SSet.KanComplex ((W.curry.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) := hW _
    kanComplex_vertexPower (op ⦋1⦌) ((W.curry.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1))))
  have sqX := preservesHomotopyCartesian_underlyingSegal (n + 1)
    (homToRestrict_restrictToPairs X x y) (kanComplex_homSpace_obj hf.kan_source x y)
    (kR hf.kan_source) kpt (kP hf.kan_source)
    (isHomotopyPullback_homToRestrict X x y hf.kan_source) k
  have sqY := preservesHomotopyCartesian_underlyingSegal (n + 1)
    (homToRestrict_restrictToPairs Y (objMap f x) (objMap f y))
    (kanComplex_homSpace_obj hf.kan_target _ _)
    (kR hf.kan_target) kpt (kP hf.kan_target)
    (isHomotopyPullback_homToRestrict Y _ _ hf.kan_target) k
  have hg : IsWeakEquivalence (((underlyingSegal (n + 1)).map g).app k) :=
    hf.isWeakEquivalence (op ((consFunctor (n + 1)).obj (⦋1⦌, k.unop)))
  have hp : IsWeakEquivalence (((underlyingSegal (n + 1)).map (pairsMap f)).app k) := by
    refine isWeakEquivalence_underlyingSegal_map_app (n + 1) _ _ (pairsMap f)
      (kP hf.kan_source) (kP hf.kan_target)
      (fun l => ?_) k
    have : SSet.KanComplex ((X.curry.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) :=
      hf.kan_source _
    have : SSet.KanComplex ((Y.curry.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) :=
      hf.kan_target _
    have h0 : IsWeakEquivalence (((curryMap f).app (op ⦋0⦌)).app (op (zeroIndex (n + 1)))) := by
      have e : (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) = zeroIndex (n + 2) :=
        funext fun i => by cases i using Fin.cases <;> rfl
      exact (congrArg (fun i => IsWeakEquivalence (f.app (op i))) e).mpr
        hf.isWeakEquivalence_zeroIndex
    exact h0.vertexPower_map (op ⦋1⦌)
  have := fun l => kanComplex_underlyingSegal_obj (n + 1) _ (kR hf.kan_source) l
  have := fun l => kanComplex_underlyingSegal_obj (n + 1) _ (kR hf.kan_target) l
  have := fun l => kanComplex_underlyingSegal_obj (n + 1) _
    (kP hf.kan_source) l
  have := fun l => kanComplex_underlyingSegal_obj (n + 1) _
    (kP hf.kan_target) l
  have := fun l => kanComplex_underlyingSegal_obj (n + 1) _ kpt l
  have wp : ((underlyingSegal (n + 1)).map (restrictToPairs X)).app k ≫
        ((underlyingSegal (n + 1)).map (pairsMap f)).app k =
      ((underlyingSegal (n + 1)).map g).app k ≫
        ((underlyingSegal (n + 1)).map (restrictToPairs Y)).app k := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, restrictToPairs_comp_map, Functor.map_comp,
      NatTrans.comp_app]
  have wo : ((underlyingSegal (n + 1)).map (objPair X x y)).app k ≫
        ((underlyingSegal (n + 1)).map (pairsMap f)).app k =
      𝟙 _ ≫ ((underlyingSegal (n + 1)).map (objPair Y (objMap f x) (objMap f y))).app k := by
    rw [Category.id_comp, ← NatTrans.comp_app, ← Functor.map_comp]
    refine congrArg (fun t => ((underlyingSegal (n + 1)).map t).app k) ?_
    exact objPair_comp_pairsMap f x y
  refine IsWeakEquivalence.of_comp_right sqY.isWeakEquivalence_lift ?_
  have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hg
    (isWeakEquivalence_id _) hp wp wo
  refine (congrArg IsWeakEquivalence ?_).mp (sqX.isWeakEquivalence_lift.comp hM)
  rw [hoPullback.lift_map, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ?_
  · rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      homToRestrict_comp_map]
  · refine (Category.comp_id _).trans (Eq.trans ?_
      (congrArg (fun t => t.app k) ((underlyingSegal (n + 1)).map_comp _ _)))
    refine congrArg (fun t => ((underlyingSegal (n + 1)).map t).app k) ?_
    exact NatTrans.ext (funext fun l => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- An underlying equivalence induces one on the spaces of arrows. -/
theorem homSpaceMap {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y}
    (hf : IsUnderlyingEquivalence f) (x y : X.Obj) :
    IsUnderlyingEquivalence (NUpleSimplicialSpace.homSpaceMap f x y) := by
  cases n with
  | zero =>
    exact ⟨kanComplex_homSpace_obj hf.kan_source x y, kanComplex_homSpace_obj hf.kan_target _ _,
      isWeakEquivalence_homSpaceMap_app f hf.kan_source hf.kan_target hf.isWeakEquivalence x y⟩
  | succ n => exact hf.homSpaceMap_succ_succ x y

end IsUnderlyingEquivalence

end BraidedDualizability.BrTensModel

end
