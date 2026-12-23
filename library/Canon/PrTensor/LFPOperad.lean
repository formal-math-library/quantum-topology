/-
The ∞-operad of locally finitely presentable linear categories.
-/
import Canon.InfinityCat.FullSubcomplex
import Canon.PrTensor.OperadCells
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# The ∞-operad of locally finitely presentable linear categories

For a commutative ring `k`, the locally finitely presentable `k`-linear categories, the
cocontinuous `k`-linear functors that preserve compact objects and the natural isomorphisms form
a (2,1)-category `LFP_k`, with the Kelly–Deligne tensor product.  This file presents it as a
simplicial subset of `PrTensor.PrOp k`, the simplicial set of finite families of locally
presentable `k`-linear categories.

## Main definitions

* `PrTensor.PrOp.Fam.Hom.IsCompact`: a morphism of families sends families of compact objects to
  families of compact objects.
* `PrTensor.PrOp.compactEdges k`: the simplices of `PrOp k` all of whose edges are such
  morphisms.
* `PrTensor.LFPOp k`: the simplices of `PrOp k` whose vertices are families of locally finitely
  presentable categories and whose edges preserve compact objects.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace PrTensor

variable {k : Type w} [CommRing k]

/-- A morphism of families preserves compact objects: whenever all the variables are compact
objects, that is finitely presentable objects, so are all the coordinates of the value.  For a
functor of one variable this is preservation of compact objects; for no variable it says that
the object is compact. -/
def PrOp.Fam.Hom.IsCompact {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) : Prop :=
  ∀ x : X.total, (∀ i, IsFinitelyPresentable.{w} (x i)) →
    ∀ j, IsFinitelyPresentable.{w} ((PrOp.Fam.Hom.functor f).obj x j)

/-- The simplices of `PrOp k` all of whose edges, the degenerate ones included, are morphisms of
families that preserve compact objects. -/
noncomputable def PrOp.compactEdges (k : Type w) [CommRing k] : (PrOp.{w} k).Subcomplex where
  obj Δ := {x | ∀ e : ⦋1⦌ ⟶ Δ.unop, PrOp.Fam.Hom.IsCompact (PrOp.hom ((PrOp.{w} k).map e.op x))}
  map {U V} f x hx e := by
    have h := hx (e ≫ f.unop)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h
    exact h

/-- The simplicial set of finite families of locally finitely presentable `k`-linear
categories and compact functors, as a simplicial subset of `PrOp k`: the (2,1)-category `LFP_k`
of locally finitely presentable `k`-linear categories, compact cocontinuous `k`-linear functors
and natural isomorphisms, with its Kelly–Deligne tensor product, in the form of its category of
operators.

A simplex of `PrOp k` belongs to it when every vertex of the simplex is a family of categories
each of which is locally finitely presentable, that is, cocomplete with a small family of
compact objects of which every object is a filtered colimit, and every edge of the simplex is a
morphism that preserves compact objects.  So an edge between the one-member families of `C` and
of `D` over the identity is a compact cocontinuous `k`-linear functor from `C` to `D`, an edge
from the family of `A` and `B` to the family of `D` over the fold map is a functor of two
variables that is cocontinuous and `k`-linear in each variable and sends two compact objects to
a compact object, and an edge from the empty family to that of `D` is a compact object of `D`.
The map to the nerve of pointed finite sets is the restriction of `PrOp.proj k`.

See more: cooke-excision-skein-categories p.32
See more: cooke-excision-skein-categories p.33
See more: lurie-ha p.708
Convention: the tensor product is not chosen, the functors of several variables that are cocontinuous and linear in each variable and send compact objects to a compact object stand for the compact functors out of it; with no variable such a functor is a compact object, the image of `k`. -/
noncomputable def LFPOp (k : Type w) [CommRing k] : (PrOp.{w} k).Subcomplex :=
  InfinityCat.fullSubcomplex (PrOp.{w} k)
    {v | ∀ i, IsLocallyFinitelyPresentable.{w} ((PrOp.family v).cat i)} ⊓ PrOp.compactEdges k

end PrTensor
