import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellsFibre
import Canon.CobordismGeneral.Values.Proofs.Hom.FibreAdjointable
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.TangleGeneral.Values.Proofs.Pointed.LoopFibre

/-!
# The based plane

Taking based fibres over the earlier directions of a target gives a plane with a base object: a
diagram in the last two directions of the loops at the object.  It is a plane, and every edge of it
is adjointable when every edge of the plane of the target is, since adjoints pass to homotopy fibres
over a point of a space with complete rows.

## Main results

* `TangleGeneral.Values.isPlane_basedPlane`
* `TangleGeneral.Values.isAdjointable_basedPlane`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismGeneral.Values (consIndex)
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace TangleGeneral.Values

/-- Maps out of a constant point are determined at the zero index. -/
theorem pointHom_ext {N : ℕ} {A : Local.Diagram N}
    {α β : (Functor.const (Fin N → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ A}
    (h : α.app (op (zeroIndex N)) = β.app (op (zeroIndex N))) : α = β := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  have e := fun γ : (Functor.const (Fin N → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ A ↦
    (Category.id_comp _).symm.trans (γ.naturality (toZero K.unop).op)
  exact (e α).trans ((congrArg (· ≫ _) h).trans (e β).symm)

variable {n : ℕ}

/-- Levelwise equivalences of diagrams with Kan levels reflect the Segal and globularity
conditions. -/
theorem isNFoldSegal_of_map {A B : Local.Diagram n} (φ : A ⟶ B)
    (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) (hA : ∀ K, SSet.KanComplex (A.obj K))
    (hB : ∀ K, SSet.KanComplex (B.obj K)) (h : IsNFoldSegal B) : IsNFoldSegal A := by
  refine ⟨fun i k ↦ (isSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (sliceFunctor i k).op φ) (fun m ↦ hφ _) (fun m ↦ hA _)
    (fun m ↦ hB _)).2 (h.1 i k), fun i k l ↦ ?_⟩
  refine (hφ ((freezeFunctor i k).op.obj (op l))).of_comp_right ?_
  have e := φ.naturality ((freezeFunctor i k).map (toZero l)).op
  exact (show ((freezeFunctor i k).op ⋙ A).map (toZero l).op ≫ φ.app _ =
    φ.app _ ≫ B.map ((freezeFunctor i k).map (toZero l)).op from e) ▸ (hφ _).comp (h.2 i k l)

/-- Levelwise equivalences of diagrams with Kan levels reflect completeness. -/
theorem satisfiesCSS_of_map {A B : Local.Diagram n} (φ : A ⟶ B)
    (hφ : ∀ K, HigherCat.IsWeakEquivalence (φ.app K)) (hA : ∀ K, SSet.KanComplex (A.obj K))
    (hB : ∀ K, SSet.KanComplex (B.obj K)) {i : Fin n} (h : SatisfiesCSS B i) :
    SatisfiesCSS A i :=
  fun k ↦ (isCompleteSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op φ) (fun _ ↦ hφ _) (fun _ ↦ hA _)
    (fun _ ↦ hB _)).2 (h k)

variable (X : Local.Diagram (n + 1)) (x : NUpleSimplicialSpace.Obj X)

/-- The strict fibre of the ends, in their homotopy fibre. -/
def toHoFibre : loopFibre X x ⟶ hoPullbackFunctor (endsMap X) (endsPoint X x) :=
  hoPullbackFunctor.lift (isPullback_loopFibre X x).w

variable {X}

/-- The strict fibre of the ends is their homotopy fibre. -/
theorem isWeakEquivalence_toHoFibre (hX : Canon.IsInjectivelyFibrant X)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : HigherCat.IsWeakEquivalence ((toHoFibre X x).app K) :=
  have : HomotopicalAlgebra.Fibration (((evaluation _ SSet.{0}).obj K).map (endsMap X)) :=
    (isInjectiveFibration_endsMap hX).fibration_app K
  isWeakEquivalence_hoPullback_lift_of_fibration_fst
    ((isPullback_loopFibre X x).map ((evaluation _ SSet.{0}).obj K))

/-- The levels of the homotopy fibre of the ends are Kan complexes. -/
theorem kanComplex_hoFibre (hX : Canon.IsInjectivelyFibrant X)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((hoPullbackFunctor (endsMap X) (endsPoint X x)).obj K) :=
  kanComplex_homSpace_obj (fun M ↦ hX.kanComplex_obj M) x x K

/-- The based fibre of a Segal space is a Segal space. -/
theorem isNFoldSegal_loopFibre (hX : Canon.IsInjectivelyFibrant X) (h : IsNFoldSegal X) :
    IsNFoldSegal (loopFibre X x) :=
  isNFoldSegal_of_map (toHoFibre X x) (isWeakEquivalence_toHoFibre x hX)
    (isInjectivelyFibrant_loopFibre X x hX).kanComplex_obj (kanComplex_hoFibre x hX)
    (isNFoldSegal_hoPullbackFunctor _ _ (CobordismGeneral.Values.isNFoldSegal_consIndex h ⦋1⦌)
      (isNFoldSegal_tensor (CobordismGeneral.Values.isNFoldSegal_consIndex h ⦋0⦌)
        (CobordismGeneral.Values.isNFoldSegal_consIndex h ⦋0⦌))
      (isNFoldSegal_of_forall_isTerminal _ fun _ ↦ ⟨SSet.stdSimplex.isTerminalObj₀⟩))

/-- The based fibre keeps completeness in each later direction. -/
theorem satisfiesCSS_loopFibre (hX : Canon.IsInjectivelyFibrant X) {i : Fin n}
    (h : SatisfiesCSS X i.succ) : SatisfiesCSS (loopFibre X x) i :=
  satisfiesCSS_of_map (toHoFibre X x) (isWeakEquivalence_toHoFibre x hX)
    (isInjectivelyFibrant_loopFibre X x hX).kanComplex_obj (kanComplex_hoFibre x hX)
    (SatisfiesCSS.hoPullbackFunctor _ _ (CobordismGeneral.Values.satisfiesCSS_consIndex h ⦋1⦌)
      ((CobordismGeneral.Values.satisfiesCSS_consIndex h ⦋0⦌).tensor
        (CobordismGeneral.Values.satisfiesCSS_consIndex h ⦋0⦌)) (satisfiesCSS_const_point i))

/-- **The based plane is a plane.** -/
theorem isPlane_basedPlane (j : ℕ) {X : Local.Diagram (j + 2)} (x : NUpleSimplicialSpace.Obj X)
    (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : SatisfiesCSS X (Fin.last (j + 1))) : IsPlane (basedPlane j X x) := by
  induction j
  case zero => exact ⟨hf, hS, hC⟩
  case succ j ih =>
    exact ih (loopPoint X x) (isInjectivelyFibrant_loopFibre X x hf)
      (isNFoldSegal_loopFibre x hf hS) (satisfiesCSS_loopFibre x hf hC)

/-- Adjointability of every edge passes to the plane of a based fibre. -/
theorem isAdjointable_plane_loopFibre {j : ℕ} {X : Local.Diagram (j + 3)}
    (x : NUpleSimplicialSpace.Obj X) (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : SatisfiesCSS X (Fin.last (j + 2)))
    (hA : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 (plane (j + 1) X)) f)
    (f : levelPoint (NUpleSimplicialSpace.cells 1 (plane j (loopFibre X x))) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j (loopFibre X x))) f := by
  let i := Functor.whiskerLeft (planeIndex j).op (endsMap X)
  let p := Functor.whiskerLeft (planeIndex j).op (endsPoint X x)
  let a : NUpleSimplicialSpace.Obj
      (plane j (((consIndex ⦋0⦌ (j + 2)).op ⋙ X) ⊗ ((consIndex ⦋0⦌ (j + 2)).op ⋙ X))) :=
    SSet.yonedaEquiv (p.app (op (zeroIndex 2)))
  have hp : p = pointMap _ a := pointHom_ext (by
    refine SSet.yonedaEquiv.injective (Eq.trans ?_ (SSet.yonedaEquiv_const _).symm)
    rw [show toZero (zeroIndex 2) = 𝟙 _ from funext fun _ ↦ Subsingleton.elim _ _]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((plane j (((consIndex ⦋0⦌ (j + 2)).op ⋙ X) ⊗ ((consIndex ⦋0⦌ (j + 2)).op ⋙ X))).map_id
        (op (zeroIndex 2))) (op ⦋0⦌)) a).symm)
  let e : NUpleSimplicialSpace.cells 1 (hoPullbackFunctor i (pointMap _ a)) ≅
      pairFibre (cellsMap 1 i) (objectCell _ a) := cellsFibre i a
  let φ : plane j (loopFibre X x) ⟶ hoPullbackFunctor i p :=
    Functor.whiskerLeft (planeIndex j).op (toHoFibre X x)
  have hS₁ := isNFoldSegal_plane j (CobordismGeneral.Values.isNFoldSegal_consIndex hS ⦋1⦌)
  have hC₁ := satisfiesCSS_plane_one j (CobordismGeneral.Values.satisfiesCSS_consIndex
    (i := Fin.last (j + 1)) hC ⦋1⦌)
  have hS₀ := isNFoldSegal_plane j (isNFoldSegal_tensor
    (CobordismGeneral.Values.isNFoldSegal_consIndex hS ⦋0⦌)
    (CobordismGeneral.Values.isNFoldSegal_consIndex hS ⦋0⦌))
  have hC₀ := satisfiesCSS_plane_one j ((CobordismGeneral.Values.satisfiesCSS_consIndex
    (i := Fin.last (j + 1)) hC ⦋0⦌).tensor (CobordismGeneral.Values.satisfiesCSS_consIndex
    (i := Fin.last (j + 1)) hC ⦋0⦌))
  have hfib : ∀ g, IsAdjointable (NUpleSimplicialSpace.cells 1 (hoPullbackFunctor i p)) g := by
    rw [hp]
    intro g
    have h := (CobordismGeneral.Values.isAdjointable_pairFibre (objectCell _ a)
      (fun c ↦ CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row Nat.one_lt_two hC₀ c)
      (fun b ↦ hS₀.1.isSegalSpace_cells_column one_pos (by decide) b)
      (fun c ↦ CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row Nat.one_lt_two hC₁ c)
      (fun b ↦ hS₁.1.isSegalSpace_cells_column one_pos (by decide) b) hA
      (mapPoint e.hom g)).map e.inv
    rwa [show mapPoint e.inv (mapPoint e.hom g) = g from ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (NatTrans.congr_app e.hom_inv_id (op ⦋1⦌))
        (op ⦋0⦌)) (op ⦋0⦌)) g] at h
  exact IsAdjointable.of_map (cellsMap 1 φ)
    (fun _ _ ↦ (isInjectivelyFibrant_loopFibre X x hf).kanComplex_obj _)
    (fun _ _ ↦ kanComplex_hoFibre x hf _) (fun _ _ ↦ isWeakEquivalence_toHoFibre x hf _) (hfib _)

/-- **Every edge of the based plane is adjointable** when every edge of the plane is. -/
theorem isAdjointable_basedPlane (j : ℕ) {X : Local.Diagram (j + 2)}
    (x : NUpleSimplicialSpace.Obj X) (hf : Canon.IsInjectivelyFibrant X) (hS : IsNFoldSegal X)
    (hC : SatisfiesCSS X (Fin.last (j + 1)))
    (hA : ∀ f, IsAdjointable (NUpleSimplicialSpace.cells 1 (plane j X)) f)
    (f : levelPoint (NUpleSimplicialSpace.cells 1 (basedPlane j X x)) 1) :
    IsAdjointable (NUpleSimplicialSpace.cells 1 (basedPlane j X x)) f := by
  induction j
  case zero => exact hA f
  case succ j ih =>
    exact ih (loopPoint X x) (isInjectivelyFibrant_loopFibre X x hf)
      (isNFoldSegal_loopFibre x hf hS) (satisfiesCSS_loopFibre x hf hC)
      (isAdjointable_plane_loopFibre x hf hS hC hA) f

end TangleGeneral.Values
