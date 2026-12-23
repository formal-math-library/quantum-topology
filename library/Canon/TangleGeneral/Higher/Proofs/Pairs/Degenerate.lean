import Canon.TangleGeneral.Higher.Proofs.Classes.AttachedPoint
import Canon.TangleGeneral.Higher.Proofs.Models.Regular
import Canon.TangleGeneral.Slices.Proofs.Slice
import Canon.TangleGeneral.Values.Proofs.Forced.Members
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.RegularDegenerate
import Mathlib.Analysis.Convex.Contractible

/-!
# Degenerate boxes and idle edges of marked tangles of every dimension

Marks form a contractible space, so marked tangles without critical points of the last time are,
as the tangles without, constant in that time on components.  So a box of a plane whose value lies
among them is degenerate in everything that receives them.

## Main results

* `TangleGeneral.Higher.contractibleSpace_mark`
* `TangleGeneral.Higher.surjective_mapπ₀_regularMarked`: constancy in the time.
* `TangleGeneral.Higher.isDegenerateBox_of_regularMarked`
-/

open CategoryTheory Simplicial Opposite HigherCat.Bridge HigherBord HigherTangle
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo (DualPart.pairFace)
open CobordismLow.DimensionTwo.DualPart
open TangleGeneral.Slices (forgetTime regularSub toRegular)
open TangleGeneral.Values (IsDegenerateBox IsIdleEdge pairValue plane planeIndex shape)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

/-- The inner products are a convex set of matrices. -/
theorem convex_posDef (m : ℕ) :
    Convex ℝ (Set.ofPred (Matrix.PosDef (n := Fin m) (R := ℝ))) := by
  intro A hA B hB a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha
  · simpa [show b = 1 by linarith] using hB
  · exact (hA.smul ha).add_posSemidef (hB.posSemidef.smul hb)

/-- **The marks form a contractible space.** -/
theorem contractibleSpace_mark (k n : ℕ) : ContractibleSpace (Mark k n) :=
  have : ContractibleSpace (InnerProduct (k + (n + 1))) :=
    (convex_posDef _).contractibleSpace ⟨1, Matrix.PosDef.one⟩
  inferInstance

/-- Equivalent diagrams are constant on components along the same maps. -/
theorem surjective_mapπ₀_of_equivalence {J : Type} [SmallCategory J] {R R' : J ⥤ SSet.{0}}
    (φ : R ⟶ R') (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) {K K' : J} (f : K ⟶ K')
    (h : Function.Surjective (SSet.mapπ₀ (R'.map f))) :
    Function.Surjective (SSet.mapπ₀ (R.map f)) := by
  intro c
  obtain ⟨b, hb⟩ := h (SSet.mapπ₀ (φ.app K') c)
  obtain ⟨a, rfl⟩ := (hφ K).bijective_mapπ₀.2 b
  refine ⟨a, (hφ K').bijective_mapπ₀.1 ?_⟩
  rw [← SSet.mapπ₀_comp_apply, φ.naturality, SSet.mapπ₀_comp_apply, hb]

variable (k n : ℕ)

/-- The marked tangles of the bottom step, without their marks, as tangles without critical points
of the last time. -/
def regularForget :
    (Continuous.markedSub (filtrationCondition k n 0) (Labels.baseMap 0 k (n + 1))).toDiagram ⟶
      (regularSub 0 k n).toDiagram :=
  Local.Sub.lift ((Continuous.markedSub (filtrationCondition k n 0) _).ι ≫
    Continuous.forgetMarks k (n + 1) (Mark k n)) _ fun z ↦
      Local.Sub.ext_iff.1 (markedSub_filtrationCondition_zero_baseMap (k := k) (n := n)) _ |>.1 z.2

/-- **Forgetting the marks of the bottom step is a weak equivalence at every level.** -/
theorem isWeakEquivalence_regularForget (K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((regularForget k n).app K) := by
  have := contractibleSpace_mark k n
  let T := Labels.toTang 0 k (n + 1)
  let S := Local.Sub.preimage T (regularSub 0 k n)
  have : IsIso T := (Labels.tangIso 0 k (n + 1)).isIso_hom
  let u : S.toDiagram ⟶ (regularSub 0 k n).toDiagram :=
    Local.Sub.lift (S.ι ≫ T) _ fun z ↦ z.2
  have hb : ∀ d l, Function.Bijective ((T.app d).app l) := fun d l ↦
    (isIso_iff_bijective _).1 inferInstance
  have : IsIso u := Local.Sub.isIso_lift _ _ _
    (fun {d l} ↦ (hb d l).1.comp Subtype.val_injective) fun {d l} z hz ↦ by
      obtain ⟨x, rfl⟩ := (hb d l).2 z
      exact ⟨⟨x, hz⟩, rfl⟩
  let M := Continuous.markedSub (filtrationCondition k n 0) (Labels.baseMap 0 k (n + 1))
  let e : M.toDiagram ⟶
      (Local.Sub.preimage (Continuous.forgetValue (Labels.baseMap 0 k (n + 1)) (Mark k n))
        S).toDiagram :=
    Local.Sub.lift (Continuous.markedSub (filtrationCondition k n 0) _).ι _ fun z ↦
      ((regularForget k n).app _).app _ z |>.2
  have : IsIso e := Local.Sub.isIso_lift _ _ _ (fun {d l} ↦ Subtype.val_injective) fun z hz ↦
    ⟨⟨z, (Local.Sub.ext_iff.1
      (markedSub_filtrationCondition_zero_baseMap (k := k) (n := n)) _).2 hz⟩, rfl⟩
  have hc : regularForget k n = e ≫ Continuous.forgetValueOn S ≫ u := rfl
  rw [hc, NatTrans.comp_app, NatTrans.comp_app]
  exact (isWeakEquivalence_of_isIso _).comp
    ((Continuous.isWeakEquivalence_forgetValueOn S K).comp (isWeakEquivalence_of_isIso _))

section Plane

variable {k n}

/-- A degeneracy in the time of a plane, once the time is forgotten, is invertible. -/
theorem isIso_forgetTime_planeIndex {J J' : Fin 2 → SimplexCategory} (θ : J ⟶ J')
    (hθ : IsIso (θ 0)) :
    IsIso ((forgetTime k (n + 1)).map ((planeIndex (k + n)).map θ).op) := by
  have : IsIso ((HigherCat.initFunctor (k + (n + 1))).map ((planeIndex (k + n)).map θ)) :=
    (isIso_pi_iff _).2 (Values.isIso_planeIndex_map_castSucc θ hθ (k + n))
  exact inferInstanceAs
    (IsIso ((HigherCat.initFunctor (k + (n + 1))).map ((planeIndex (k + n)).map θ)).op)

/-- **Marked tangles without critical points are constant in the time on components.** -/
theorem surjective_mapπ₀_regularMarked {J J' : Fin 2 → SimplexCategory} (θ : J ⟶ J')
    (hθ : IsIso (θ 0)) :
    Function.Surjective (SSet.mapπ₀
      ((Continuous.markedSub (filtrationCondition k (n + 1) 0)
        (Labels.baseMap 0 k (n + 1 + 1))).toDiagram.map ((planeIndex (k + n)).map θ).op)) :=
  surjective_mapπ₀_of_equivalence (regularForget k (n + 1))
    (isWeakEquivalence_regularForget k (n + 1)) _
    (Values.surjective_mapπ₀_of_forgetTime (toRegular 0 k (n + 1))
      (Slices.isWeakEquivalence_toRegular_app 0 k (n + 1)) _ (isIso_forgetTime_planeIndex θ hθ))

variable {Y : Local.Diagram (k + n + 2)}

/-- A value among the marked tangles without critical points is, up to paths, degenerate in the
time in whatever receives them. -/
theorem exists_degenerate_of_regularMarked
    (i : (Continuous.markedSub (filtrationCondition k (n + 1) 0)
      (Labels.baseMap 0 k (n + 1 + 1))).toDiagram ⟶ Y)
    (r : ((Continuous.markedSub (filtrationCondition k (n + 1) 0)
      (Labels.baseMap 0 k (n + 1 + 1))).toDiagram.obj
        (op ((planeIndex (k + n)).obj (cellIndex 1 1)))) _⦋0⦌) :
    ∃ z : (((NUpleSimplicialSpace.cells 1 (plane (k + n) Y)) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk ((i.app _).app (op ⦋0⦌) r) = SSet.π₀.mk
        ((((NUpleSimplicialSpace.cells 1 (plane (k + n) Y)) _⦋1⦌).σ (0 : Fin 1)).app
          (op ⦋0⦌) z) := by
  let θ : cellIndex 1 1 ⟶ cellIndex 1 0 := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋1⦌, SimplexCategory.σ (0 : Fin 1)) :
      ((⦋1⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))
  obtain ⟨c, hc⟩ := surjective_mapπ₀_regularMarked (k := k) (n := n) θ
    (inferInstanceAs (IsIso (𝟙 (⦋1⦌ : SimplexCategory)))) (SSet.π₀.mk r)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨(i.app _).app (op ⦋0⦌) z, ?_⟩
  refine Eq.trans ?_ (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (i.naturality ((planeIndex (k + n)).map θ).op) (op ⦋0⦌)) z))
  exact ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀ (i.app _)) hc.symm))

/-- **A box whose value lies among the marked tangles without critical points is degenerate** in
whatever receives them. -/
theorem isDegenerateBox_of_regularMarked
    (i : (Continuous.markedSub (filtrationCondition k (n + 1) 0)
      (Labels.baseMap 0 k (n + 1 + 1))).toDiagram ⟶ Y)
    {s : Values.Faces CobordismLow.Local.pairIndex} (v : (shape s).toDiagram ⟶ plane (k + n) Y)
    {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {h}
    (r : ((Continuous.markedSub (filtrationCondition k (n + 1) 0)
      (Labels.baseMap 0 k (n + 1 + 1))).toDiagram.obj
        (op ((planeIndex (k + n)).obj (cellIndex 1 1)))) _⦋0⦌)
    (hr : pairValue (mapSpace.ofHom v) α β h = (i.app _).app (op ⦋0⦌) r) :
    IsDegenerateBox v α β h := by
  obtain ⟨z, hz⟩ := exists_degenerate_of_regularMarked i r
  exact ⟨z, (congrArg SSet.π₀.mk hr).trans hz⟩

end Plane

end TangleGeneral.Higher
