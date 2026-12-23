import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.Local.Proofs.Coherent
import Canon.TangleGeneral.Targets.Proofs.Restriction

/-!
# Endomorphisms in the restriction of a target

For `k ≤ N`, the `k`-cell in `N + 1` directions is the `k`-cell in `N` directions read in one
more, and so is its boundary.  So the space of `k`-endomorphisms of an object does not change when a
target is restricted to the last index zero.

## Main definitions

* `TangleGeneral.cellForget`: the `k`-cell read in one more direction, as the `k`-cell there.
* `TangleGeneral.kEndTruncation`: the comparison of the spaces of `k`-endomorphisms.

## Main results

* `TangleGeneral.isWeakEquivalence_kEndTruncation`: it is a weak equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral

variable {N k : ℕ}

/-- The places after the first `k` of the `k`-cell are zero. -/
theorem cellIndex_last (hk : k ≤ N) : cellIndex (N + 1) k (Fin.last N) = ⦋0⦌ :=
  if_neg (not_lt.2 hk)

/-- Maps into the `k`-cell in `N + 1` directions are maps into the `k`-cell in `N` directions
from the index without its last entry. -/
def cellHomEquiv (hk : k ≤ N) (m : Fin (N + 1) → SimplexCategory) :
    ((initFunctor N).obj m ⟶ cellIndex N k) ≃ (m ⟶ cellIndex (N + 1) k) where
  toFun g := Fin.lastCases (motive := fun i => m i ⟶ cellIndex (N + 1) k i)
    ((m (Fin.last N)).const _ 0) fun j => g j
  invFun f j := f j.castSucc
  left_inv g := funext fun j => Fin.lastCases_castSucc ..
  right_inv f := funext fun i => by
    induction i using Fin.lastCases with
    | last =>
      have : Subsingleton (m (Fin.last N) ⟶ cellIndex (N + 1) k (Fin.last N)) := by
        rw [cellIndex_last hk]
        exact ⟨fun a b => SimplexCategory.isTerminalZero.hom_ext a b⟩
      exact Subsingleton.elim _ _
    | cast j => exact Fin.lastCases_castSucc ..

/-- The presheaf of the `k`-cell read in one more direction is that of the `k`-cell there. -/
def cellForgetPresheaf (hk : k ≤ N) :
    (initFunctor N).op ⋙ representablePresheaf.{u} (cellIndex N k) ≅
      representablePresheaf.{u} (cellIndex (N + 1) k) :=
  (NatIso.ofComponents (fun m => ((Equiv.ulift.trans (cellHomEquiv hk m.unop).symm).trans
      Equiv.ulift.symm).toIso)
    fun _ => rfl).symm

/-- A map into the `k`-cell in `N + 1` directions lies in the boundary exactly when its
restriction to the first `N` places does. -/
theorem mem_boundary_iff_init (hk : k ≤ N) {m : (Fin (N + 1) → SimplexCategory)ᵒᵖ}
    (f : ULift.{u} (m.unop ⟶ cellIndex (N + 1) k)) :
    (ULift.up ((cellHomEquiv hk m.unop).symm f.down) :
        ULift.{u} ((initFunctor N).obj m.unop ⟶ cellIndex N k)) ∈
        (representableBoundaryPresheaf.{u} (cellIndex N k)).obj ((initFunctor N).op.obj m) ↔
      f ∈ (representableBoundaryPresheaf.{u} (cellIndex (N + 1) k)).obj m := by
  rw [mem_cubeBoundary_iff, mem_cubeBoundary_iff]
  refine ⟨fun ⟨j, hj, h⟩ => ⟨j.castSucc, hj, h⟩, fun ⟨i, hi, h⟩ => ?_⟩
  induction i using Fin.lastCases with
  | last => exact absurd hi (not_lt.2 hk)
  | cast j => exact ⟨j, hi, h⟩

/-- The boundary presheaf of the `k`-cell read in one more direction is that of the `k`-cell
there. -/
def boundaryForgetPresheaf (hk : k ≤ N) :
    (initFunctor N).op ⋙ (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor ≅
      (representableBoundaryPresheaf.{u} (cellIndex (N + 1) k)).toFunctor :=
  (NatIso.ofComponents (fun m => ((((Equiv.ulift.trans (cellHomEquiv hk m.unop).symm).trans
      Equiv.ulift.symm).subtypeEquiv fun f => (mem_boundary_iff_init hk f).symm)).toIso)
    fun _ => rfl).symm

/-- The `k`-cell read in one more direction is the `k`-cell there. -/
def cellForget (hk : k ≤ N) :
    (initFunctor N).op ⋙ representable.{u} (cellIndex N k) ≅
      representable.{u} (cellIndex (N + 1) k) :=
  Functor.isoWhiskerRight (cellForgetPresheaf hk) (SimplicialObject.const (Type u))

/-- The boundary of the `k`-cell read in one more direction is the boundary of the `k`-cell
there. -/
def boundaryForget (hk : k ≤ N) :
    (initFunctor N).op ⋙ representableBoundary.{u} (cellIndex N k) ≅
      representableBoundary.{u} (cellIndex (N + 1) k) :=
  Functor.isoWhiskerRight (boundaryForgetPresheaf hk) (SimplicialObject.const (Type u))

variable {C : NUpleSimplicialSpace.{u} (N + 1)}

/-- The boundary of the cell sits in the cell as it does in one direction less. -/
theorem cellForget_comm (hk : k ≤ N) :
    extendHom (representableBoundaryι.{u} (cellIndex N k)) ≫ (cellForget hk).hom =
      (boundaryForget hk).hom ≫ representableBoundaryι.{u} (cellIndex (N + 1) k) :=
  rfl

variable (C) in
/-- The `k`-endomorphisms of an object as those in the truncation at the last index zero. -/
def kEndTruncation (hk : k ≤ N) (x : C.Obj) :
    kEnd k C x ⟶ kEnd k ((NUpleSimplicialSpace.truncation N 1).obj C) (truncationBase C x) :=
  pointedMapSpace.map (boundaryForget hk).hom (cellForget hk).hom (cellForget_comm hk) C x ≫
    pointedTranspose C (representableBoundaryι.{u} (cellIndex N k)) x

/-- **The spaces of `k`-endomorphisms agree under truncation**, for targets whose levels are Kan
complexes. -/
theorem isWeakEquivalence_kEndTruncation (hk : k ≤ N) (hC : ∀ d, SSet.KanComplex (C.obj d))
    (x : C.Obj) : IsWeakEquivalence (kEndTruncation C hk x) := by
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_pointedTranspose _ hC x)
  exact Local.isWeakEquivalence_pointedMap _ _ _ hC
    (Bridge.isWeakEquivalence_precomp (fun _ => isWeakEquivalence_of_isIso _) hC)
    (Bridge.isWeakEquivalence_precomp (fun _ => isWeakEquivalence_of_isIso _) hC) x

end TangleGeneral
