import Canon.TangleGeneral.Assembly.Proofs.Replacement
import Canon.TangleGeneral.Values.Proofs.Pointed.EndPlane
import Canon.TangleGeneral.Values.Proofs.Pointed.RelativeFace
import Canon.TangleGeneral.Values.Proofs.Pointed.TargetPlane
import Canon.TangleGeneral.Values.Proofs.Pointed.Universal

/-!
# The fibre of universal caps at an aligned parameter

At an aligned parameter two points are a composite, so their configurations are the based maps out
of the boundary of the corner, and with a cap on the square they are the based maps out of the
corner.

## Main definitions

* `TangleGeneral.Values.targetPlane C x`, `targetPoint C x`: the based plane of the replacement.
* `TangleGeneral.Values.squareFace`: the square of the corner.

## Main results

* `TangleGeneral.Values.isPullback_squareFace`: based maps out of the corner are those out of its
  boundary and out of the square.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow (Local.pairIndex Local.pairCorner Local.cornerBoundary Local.cornerBoundary_le)
open CobordismLow.DimensionTwo (DualPart.cellIndex DualPart.pairFace_mem_corner)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-! ### Based universal caps of a target -/

section Target

variable {j : ℕ} (C : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj C)

/-- The based plane of the injective replacement of a target. -/
abbrev targetPlane : Local.Diagram 2 :=
  basedPlane j (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x)

/-- The base object of the based plane. -/
abbrev targetPoint : NUpleSimplicialSpace.Obj (targetPlane C x) :=
  basedPoint j (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x)

variable {C} (hC : IsTangleTarget (j + 1) C)

include hC in
/-- The based plane of a target is a plane. -/
theorem isPlane_targetPlane : IsPlane (targetPlane C x) :=
  hC.replacement.isPlane_basedPlane
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun K ↦ hC.kanComplex K.unop) _

end Target

/-! ### The corner as its boundary and its square -/

section Square

/-- The square of the corner. -/
abbrev squareFace : op Local.pairIndex ⟶ op (DualPart.cellIndex 1 1) :=
  pairMap (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (2 : Fin 3))

/-- The square is in the corner. -/
theorem squareFace_mem : labelledFace squareFace ∈ Local.pairCorner :=
  DualPart.pairFace_mem_corner (by decide) (by decide) (Or.inl (by decide))

/-- The base lies in the boundary of the corner. -/
theorem cornerBase_le_boundary : cornerBase ≤ Local.cornerBoundary :=
  cornerBase_le_left.trans
    (CobordismLow.Local.cornerLeft_le.trans CobordismLow.Local.cornerSides_le)

variable {J : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- A face of the corner outside its boundary is a face of the square. -/
theorem mem_cornerBoundary_or_of_corner (g : op Local.pairIndex ⟶ J)
    (hg : labelledFace g ∈ Local.pairCorner) :
    labelledFace g ∈ Local.cornerBoundary ∨ ∃ a, squareFace ≫ a = g := by
  by_cases hn : ({1, 3} : Finset (Fin 4)) ⊆ (labelledFace g).1 0 ∧
      ({0, 1} : Finset (Fin 3)) ⊆ (labelledFace g).1 1
  swap
  · exact Or.inl ⟨hg, fun h ↦ hn h.2⟩
  obtain ⟨⟨ha, hb⟩, h2⟩ := hg
  have h2' : (2 : Fin 4) ∉ (labelledFace g).1 0 := fun h ↦ h2 ⟨zero_mem_labelledFace g,
    Finset.singleton_subset_iff.2 h,
    Finset.singleton_subset_iff.2 (hn.2 (Finset.mem_insert_self _ _))⟩
  let φ : Fin ((J.unop 0).len + 1) → Fin 4 := fun q ↦ (g.unop 0).toOrderHom q
  let ψ : Fin ((J.unop 1).len + 1) → Fin 3 := fun q ↦ (g.unop 1).toOrderHom q
  have hφ : ∀ q, φ q = 1 ∨ φ q = 3 := fun q ↦ by
    have hq : φ q ∈ (labelledFace g).1 0 := (mem_labelledFace_iff g 0 _).2 ⟨q, rfl⟩
    exact (by decide : ∀ v : Fin 4, v ∈ ({1, 2, 3} : Finset (Fin 4)) → v ≠ 2 → v = 1 ∨ v = 3) _
      (ha hq) fun e ↦ h2' (e ▸ hq)
  have hψ : ∀ q, ψ q = 0 ∨ ψ q = 1 := fun q ↦
    (by decide : ∀ v : Fin 3, v ∈ ({0, 1} : Finset (Fin 3)) → v = 0 ∨ v = 1) _
      (hb ((mem_labelledFace_iff g 1 _).2 ⟨q, rfl⟩))
  let e₀ : J.unop 0 ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun q ↦ if φ q = 1 then (0 : Fin 2) else 1, fun p q hpq ↦
      (by decide : ∀ v w : Fin 4, (v = 1 ∨ v = 3) → v ≤ w →
        (if v = 1 then (0 : Fin 2) else 1) ≤ if w = 1 then 0 else 1)
        _ _ (hφ p) ((g.unop 0).toOrderHom.monotone hpq)⟩
  let e₁ : J.unop 1 ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
    ⟨fun q ↦ if ψ q = 0 then (0 : Fin 2) else 1, fun p q hpq ↦
      (by decide : ∀ v w : Fin 3, (v = 0 ∨ v = 1) → v ≤ w →
        (if v = 0 then (0 : Fin 2) else 1) ≤ if w = 0 then 0 else 1)
        _ _ (hψ p) ((g.unop 1).toOrderHom.monotone hpq)⟩
  refine Or.inr ⟨Quiver.Hom.op fun i ↦ match i with
    | 0 => e₀
    | 1 => e₁, Quiver.Hom.unop_inj (funext fun i ↦ ?_)⟩
  match i with
  | 0 =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
    exact (by decide : ∀ v : Fin 4, (v = 1 ∨ v = 3) →
      (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom
        (if v = 1 then (0 : Fin 2) else 1) = v) _ (hφ q)
  | 1 =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
    exact (by decide : ∀ v : Fin 3, (v = 0 ∨ v = 1) →
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom (if v = 0 then (0 : Fin 2) else 1) = v) _ (hψ q)

/-- The square is a monomorphism. -/
theorem squareFace_comp_injective (a a' : op (DualPart.cellIndex 1 1) ⟶ J)
    (e : squareFace ≫ a = squareFace ≫ a') : a = a' := by
  refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
  match i with
  | 0 =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
    exact (by decide : ∀ v w : Fin 2,
      (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom v =
      (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom w → v = w) _ _
        (congrArg (fun t ↦ (t.unop 0).toOrderHom q) e)
  | 1 =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ ?_))
    exact (by decide : ∀ v w : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom v =
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom w → v = w) _ _
        (congrArg (fun t ↦ (t.unop 1).toOrderHom q) e)

variable (Y : Local.Diagram 2) (y : NUpleSimplicialSpace.Obj Y)

/-- **Based maps out of the corner are those out of its boundary and out of the square** with the
same restriction to the sides of the square. -/
theorem isPullback_squareFace :
    IsPullback (basedShrink Y y cornerBase_le_boundary Local.cornerBoundary_le)
      (basedFaceEval Y y (cornerBase_le_boundary.trans Local.cornerBoundary_le) squareFace
        squareFace_mem)
      (basedShapeTrace Y y cornerBase_le_boundary squareFace squareFace_mem)
      (basedFaceBoundary Y y cornerBase_le_boundary squareFace squareFace_mem) :=
  isPullback_basedFaceEval Y y _ _ _ _ (fun g hg ↦ mem_cornerBoundary_or_of_corner g hg)
    fun a a' e ↦ squareFace_comp_injective a a' e

end Square

end TangleGeneral.Values
