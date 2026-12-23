import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The total décalage of a simplicial set

The ordinal sum `[k] ⊕ [n] = [k + 1 + n]` puts `[n]` after `[k]`.  Composing a simplicial set `Y`
with it gives a bisimplicial set, the total décalage of `Y`, whose simplices of bidegree `(k, n)`
are the `(k + 1 + n)`-simplices of `Y`, that is the maps `Δ[k] ⋆ Δ[n] ⟶ Y`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (tensorObjOf tensorHomOf)

namespace Published3

private lemma tensorHomOf_id (k n : SimplexCategory) :
    tensorHomOf (𝟙 k) (𝟙 n) = 𝟙 (tensorObjOf k n) :=
  id_tensorHom_id (WithInitial.of k) (WithInitial.of n)

private lemma tensorHomOf_comp {k k' k'' n n' n'' : SimplexCategory} (f : k ⟶ k') (f' : k' ⟶ k'')
    (g : n ⟶ n') (g' : n' ⟶ n'') :
    tensorHomOf (f ≫ f') (g ≫ g') = tensorHomOf f g ≫ tensorHomOf f' g' :=
  (tensorHom_comp_tensorHom (C := AugmentedSimplexCategory) (X₁ := .of k) (Y₁ := .of k')
    (Z₁ := .of k'') (X₂ := .of n) (Y₂ := .of n') (Z₂ := .of n'') f g f' g').symm

/-- The **total décalage** of a simplicial set `Y`: the bisimplicial set whose simplices of
bidegree `(k, n)` are the `(k + 1 + n)`-simplices of `Y`, the composite of `Y` with the ordinal
sum.  It is given as a simplicial object in simplicial sets: its value at `[n]` is the simplicial
set with `k`-simplices the `(k + 1 + n)`-simplices of `Y`, where an operator acts on the first
`k + 1` vertices, and the operators in `n` act on the last `n + 1` vertices.

Original citation: Illusie, Complexe cotangent et déformations II.
See more: standard notion (Stevenson, Décalage and Kan's simplicial loop group functor, arXiv:1112.0474, §3,
Lemma 6). -/
def totalDecalage (Y : SSet.{u}) : SimplicialObject SSet.{u} where
  obj n :=
    { obj k := Y.obj (op (tensorObjOf k.unop n.unop))
      map f := Y.map (tensorHomOf f.unop (𝟙 n.unop)).op
      map_id k := by rw [unop_id, tensorHomOf_id, op_id, Y.map_id]
      map_comp f g := by
        rw [unop_comp, ← Y.map_comp, ← op_comp, ← tensorHomOf_comp, Category.comp_id] }
  map g :=
    { app k := Y.map (tensorHomOf (𝟙 k.unop) g.unop).op
      naturality k l f := by
        have h : tensorHomOf (𝟙 l.unop) g.unop ≫ tensorHomOf f.unop (𝟙 _) =
            tensorHomOf f.unop (𝟙 _) ≫ tensorHomOf (𝟙 k.unop) g.unop := by
          rw [← tensorHomOf_comp, ← tensorHomOf_comp]
          simp only [Category.comp_id, Category.id_comp]
        exact (Y.map_comp _ _).symm.trans
          ((congrArg (fun φ ↦ Y.map φ.op) h).trans (Y.map_comp _ _)) }
  map_id n := NatTrans.ext (funext fun k ↦
    (congrArg (fun φ ↦ Y.map φ.op) (tensorHomOf_id k.unop n.unop)).trans (Y.map_id _))
  map_comp f g := NatTrans.ext (funext fun k ↦ by
    have h := tensorHomOf_comp (𝟙 k.unop) (𝟙 k.unop) g.unop f.unop
    rw [Category.comp_id] at h
    exact (congrArg (fun φ ↦ Y.map φ.op) h).trans
      (Y.map_comp (tensorHomOf (𝟙 k.unop) f.unop).op (tensorHomOf (𝟙 k.unop) g.unop).op))

end Published3
