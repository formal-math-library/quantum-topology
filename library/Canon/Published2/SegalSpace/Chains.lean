import Canon.HigherCat.PathSpace
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Chains of arrows in a simplicial space

A simplicial space has a space `X₁` of arrows over its space `X₀` of objects. A chain of arrows
is a finite sequence of arrows with a path in `X₀` from the target of each arrow to the source of
the next one. The Segal map sends a simplex to the chain of its consecutive edges.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2

variable (X : SimplicialObject SSet.{u}) (m : ℕ)

/-- A simplex of the space of chains of `m + 1` arrows: `m + 1` simplices of `X₁` and, for any two
consecutive ones, a simplex of the path space of `X₀` from the target of the first to the source
of the second.

See more: rezk-model-homotopy-theory p.11
Convention: a chain in the homotopy fibre product, in its path-space model; for `X` Reedy fibrant, as in the source, the fibre product is included in it by a weak equivalence. -/
@[ext]
structure ArrowChain (n : SimplexCategoryᵒᵖ) : Type u where
  /-- The arrows of the chain. -/
  arrow : Fin (m + 1) → (X _⦋1⦌).obj n
  /-- The paths between the end points of consecutive arrows. -/
  path : Fin m → (pathSpace (X _⦋0⦌)).obj n
  path_start (i : Fin m) : (pathSpace.ev _ 0).app n (path i) = (X.δ 0).app n (arrow i.castSucc)
  path_end (i : Fin m) : (pathSpace.ev _ 1).app n (path i) = (X.δ 1).app n (arrow i.succ)

/-- The space `X₁ ×_{X₀} ⋯ ×_{X₀} X₁` of chains of `m + 1` composable arrows of a simplicial space
`X`, as a homotopy fibre product: the target of each arrow is joined to the source of the next one
by a path in `X₀`.

See more: rezk-model-homotopy-theory p.11
Convention: the homotopy fibre product is the path-space model; for `X` Reedy fibrant, as in the source, the fibre product is included in it by a weak equivalence. -/
noncomputable def chainSpace : SSet.{u} where
  obj n := ArrowChain X m n
  map f := ↾fun c : ArrowChain X m _ ↦
    { arrow i := (X _⦋1⦌).map f (c.arrow i)
      path i := (pathSpace (X _⦋0⦌)).map f (c.path i)
      path_start i := by
        rw [NatTrans.naturality_apply, c.path_start, NatTrans.naturality_apply]
      path_end i := by
        rw [NatTrans.naturality_apply, c.path_end, NatTrans.naturality_apply] }
  map_id n := ConcreteCategory.hom_ext _ _ fun c ↦ ArrowChain.ext
    (funext fun i ↦ (X _⦋1⦌).map_id_apply _ _)
    (funext fun i ↦ (pathSpace (X _⦋0⦌)).map_id_apply _ _)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun c ↦ ArrowChain.ext
    (funext fun i ↦ (X _⦋1⦌).map_comp_apply _ _ _)
    (funext fun i ↦ (pathSpace (X _⦋0⦌)).map_comp_apply _ _ _)

/-- The target of the last arrow of a chain. -/
noncomputable def chainSpace.target : chainSpace X m ⟶ X _⦋0⦌ where
  app n := ↾fun c : ArrowChain X m n ↦ (X.δ 0).app n (c.arrow (Fin.last m))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ ↦ NatTrans.naturality_apply (X.δ 0) f _

variable {X m} in
/-- Both ends of the constant path at a vertex `v` of a simplex are the face of any edge at `v`. -/
private theorem ev_const_vertex {n : SimplexCategoryᵒᵖ} (x : (X _⦋m⦌).obj n) (v : Fin (m + 1))
    (e : ⦋1⦌ ⟶ ⦋m⦌) (j k : Fin 2) (h : (SimplexCategory.δ j ≫ e).toOrderHom 0 = v) :
    (pathSpace.ev (X _⦋0⦌) k).app n
        ((X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ v).op ≫ pathSpace.const _).app n x) =
      (X.δ j).app n ((X.map e.op).app n x) := by
  have hv : SimplexCategory.const ⦋0⦌ ⦋m⦌ v = SimplexCategory.δ j ≫ e :=
    (congrArg _ h.symm).trans (SimplexCategory.eq_const_of_zero _).symm
  rw [← NatTrans.comp_app_apply, Category.assoc, pathSpace.const_ev, Category.comp_id, hv,
    op_comp, X.map_comp]
  rfl

/-- The Segal map `X_{m+1} ⟶ X₁ ×_{X₀} ⋯ ×_{X₀} X₁` of a simplicial space: it sends a simplex to
the chain of its edges `{0, 1}, …, {m, m + 1}`, with constant paths at the vertices in between.

See more: rezk-model-homotopy-theory p.11 -/
noncomputable def segalMap : X _⦋m + 1⦌ ⟶ chainSpace X m where
  app n := ↾fun x ↦
    { arrow i := (X.map (SimplexCategory.mkOfSucc i).op).app n x
      path i := (X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i.succ.castSucc).op ≫
        pathSpace.const _).app n x
      path_start i := ev_const_vertex x _ _ 0 0 (by rfl)
      path_end i := ev_const_vertex x _ _ 1 1 (by rfl) }
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ ArrowChain.ext
    (funext fun _ ↦ NatTrans.naturality_apply _ f x)
    (funext fun _ ↦ NatTrans.naturality_apply _ f x)

end Published2
