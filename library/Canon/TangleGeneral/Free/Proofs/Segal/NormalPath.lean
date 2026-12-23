import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeFamily
import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeSet
import Canon.TangleGeneral.Free.Proofs.Segal.NormalMember
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Normalising the levels of families of labelled tangles

Normalising and narrowing give, at each multi-index with a marked interval in a direction, a
homotopy of the level from the identity.  It commutes with the maps of the diagram which keep the
marked interval and the other directions.

## Main definitions

* `TangleGeneral.Segal.normalHomotopy π i K t`: the homotopy of the level.

## Main results

* `TangleGeneral.Segal.isTangFamily_pathMember`: the path consists of families.
* `TangleGeneral.Segal.ι₀_normalHomotopy`: the homotopy starts at the identity.
* `TangleGeneral.Segal.normalHomotopy_map`: it commutes with maps keeping the marked interval.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
open Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (labelModel)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}

/-- Normalising keeps families. -/
theorem isTangFamily_normalMember {K : Fin (k + n) → ℕ} {L : SimplexCategoryᵒᵖ}
    (v : ((labelModel π).level K).obj L) (i : Fin (k + n)) (t : Fin (K i + 1))
    (u : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) :
    IsTangFamily (normalMember v i t u) :=
  Free.isTangFamily_changeMember v.2 (isMemberChange_normalMember v i t u)

/-- The path consists of families. -/
theorem isTangFamily_pathMember {K : Fin (k + n) → ℕ} {L : SimplexCategoryᵒᵖ}
    (v : ((labelModel π).level K).obj L) (i : Fin (k + n)) (t : Fin (K i + 1))
    (u : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) :
    IsTangFamily (pathMember v i t u) :=
  isTangFamily_narrow (isTangFamily_normalMember v i t u) u

/-- The deformation of a level to normalised and narrowed families. -/
def normalHomotopy (π : C(X, Plane k n)) (i : Fin (k + n)) (K : Fin (k + n) → SimplexCategory)
    (t : Fin ((K i).len + 1)) :
    (labelModel π).diagram.obj (op K) ⊗ Δ[1] ⟶ (labelModel π).diagram.obj (op K) where
  app L := ↾fun x ↦
    ⟨pathMember (K := fun j ↦ (K j).len) (L := L) x.1 i t (edgeParam x.2),
      isTangFamily_pathMember (K := fun j ↦ (K j).len) (L := L) x.1 i t _⟩
  naturality L L' f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (funext fun s ↦ ?_)
    let y : ((labelModel π).level fun j ↦ (K j).len).obj L := x.1
    let y' : ((labelModel π).level fun j ↦ (K j).len).obj L' :=
      ((labelModel π).diagram.obj (op K)).map f x.1
    change pathMember y' i t (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) s =
      pathMember y i t (edgeParam x.2) (Canon.TopologicalSimplex.map f.unop s)
    rw [edgeParam_map]
    exact (pathMember_reindex (v := y) (v' := y') (u := edgeParam x.2) (fun _ ↦ OrderHom.id) f.unop
      (fun r ↦ ((labelModel π).regrid_self y.2 _).symm) rfl (fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩)
      (isTangFamily_normalMember y i t _) s).trans
        ((labelModel π).regrid_self (isTangFamily_pathMember y i t _) _)

/-- The deformation starts at the identity. -/
theorem ι₀_normalHomotopy (i : Fin (k + n)) (K : Fin (k + n) → SimplexCategory)
    (t : Fin ((K i).len + 1)) : SSet.ι₀ ≫ normalHomotopy π i K t = 𝟙 _ :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (funext fun s ↦
    pathMember_eq_self (K := fun j ↦ (K j).len) (L := L) x i t _ (Subtype.ext (edgeParam_ι₀ x s)))

/-- At the end of the deformation a family is normalised and narrowed. -/
theorem ι₁_normalHomotopy_app (i : Fin (k + n)) (K : Fin (k + n) → SimplexCategory)
    (t : Fin ((K i).len + 1)) {L : SimplexCategoryᵒᵖ}
    (x : ((labelModel π).diagram.obj (op K)).obj L) :
    ((SSet.ι₁ ≫ normalHomotopy π i K t).app L x).1 =
      pathMember (K := fun j ↦ (K j).len) (L := L) x i t (.const _ 1) :=
  congrArg (pathMember (K := fun j ↦ (K j).len) (L := L) x i t)
    (ContinuousMap.ext fun s ↦ Subtype.ext
      (edgeParam_ι₁ (X := (labelModel π).diagram.obj (op K)) x s))

/-- The deformations commute with maps along the direction alone keeping the marked interval. -/
theorem normalHomotopy_map {i : Fin (k + n)} {K K' : Fin (k + n) → SimplexCategory} (u : K' ⟶ K)
    {t : Fin ((K i).len + 1)} {t' : Fin ((K' i).len + 1)} (ht : (u i).toOrderHom t' = t)
    (hu : ∀ j, j ≠ i → (K' j).len = (K j).len ∧ ∀ y, ((u j).toOrderHom y : ℕ) = y) :
    (labelModel π).diagram.map u.op ▷ _ ≫ normalHomotopy π i K' t' =
      normalHomotopy π i K t ≫ (labelModel π).diagram.map u.op := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (funext fun s ↦ ?_)
  let y : ((labelModel π).level fun j ↦ (K j).len).obj L := x.1
  let y' : ((labelModel π).level fun j ↦ (K' j).len).obj L :=
    ((labelModel π).diagram.map u.op).app L x.1
  have h := pathMember_reindex (v := y) (v' := y') (t := t) (u := edgeParam x.2)
    (fun j ↦ (u j).toOrderHom) (𝟙 L.unop)
    (fun r ↦ by rw [Canon.TopologicalSimplex.map_id]; rfl) ht hu
    (isTangFamily_normalMember y i t _) s
  simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.comp_id, ContinuousMap.id_apply] at h
  exact h

end TangleGeneral.Segal
