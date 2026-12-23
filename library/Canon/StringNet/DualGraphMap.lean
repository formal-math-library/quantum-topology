import Canon.Lemmas.StringNet.Multilinear
import Canon.StringNet.Loop
import Canon.StringNet.StateSpace
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Simples
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# From the state space of a cell decomposition to string nets

A vector of the state space `H(Σ, Δ)` of a cell decomposition `Δ` colours the graph dual to
`Δ`: the labelling gives the colours of the strands, which cross the edges, and the vector
gives the colours of the vertices, which lie in the faces. This file defines the resulting maps
to the string-net space of the surface without the vertices of `Δ` and, by filling in the
vertices, to the string-net space of the closed surface: Kirillov's map `π_Δ` of (5.1) and its
factorisation (5.2).

## Main definitions

* `StringNet.weightedDualGraphMap`: the map from the state space to the string-net space of the
  surface without the vertices with any weights of the labels.
* `StringNet.puncturedDualGraphMap`: that map with symmetric square roots of the dimensions as
  weights, for a spherical fusion category.
* `StringNet.dualGraphMap`: the map `π_Δ` to the string-net space of the closed surface.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct DirectSum

section Weighted

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The map from the state space of the cell decomposition `M` to the string-net space of the
surface without the vertices of `M` with weights given by any function `r` on the classes of
simple objects: a tensor product of morphisms `ψ f`, one for every face, in the summand of the
labelling `l`, goes to the class of the graph dual to the decomposition with the representative
of `l e` on the strand across every edge `e` and `ψ f` at the vertex in every face `f`,
multiplied by the product over the edges `e` of `r (l e)`. -/
noncomputable def weightedDualGraphMap (r : SimpleClass C → k) :
    labelSumSpace k C M o base →ₗ[k] space k C M o base :=
  open Classical in
  DirectSum.toModule k (E → SimpleClass C) (space k C M o base) fun l =>
    (∏ᶠ e : E, r (l e)) • PiTensorProduct.lift (mkMultilinear k M o base fun e => (l e).out)

end Weighted

/-- The map `H_TV(Σ, Δ) → H^string_Δ` from the state space of the cell decomposition `M` to the
string-net space of the punctured surface, the surface without the vertices of `M`: the first
arrow of the factorisation (5.2), which Lemma 5.3 shows to be an isomorphism. A tensor product
of morphisms `ψ f`, one for every face, in the summand of the labelling `l`, goes to the class
of the graph dual to the decomposition with the representative of `l e` on the strand across
every edge `e` and `ψ f` at the vertex in every face `f`, multiplied by the product over the
edges `e` of the number `r (l e)`. Here `r` is a choice of square roots of the dimensions of the
simple objects in a spherical fusion category, with the same root for dual objects, so that the
product does not depend on the directions of the edges.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-string-net-turaev-viro p.13
Convention: the first arrow of (5.2), before filling in the vertices; the fixed square roots are the argument `r`, equal on dual objects, with `√d_1 = 1` not asked (another choice flips signs of summands); `o` and `base` are the edge orientation and first sides of both spaces, and do not matter. -/
noncomputable def puncturedDualGraphMap (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    stateSpace k C M o base →ₗ[k] space k C M o base.1 :=
  weightedDualGraphMap k M o base.1 r.1

/-- The map `π_Δ` of (5.1) from the state space of the cell decomposition `M` to the string-net
space of the closed surface: a vector colours the graph dual to the decomposition, with the
square roots `r` of the dimensions of the labels as weights, and the graph is read in the closed
surface. It is the composite (5.2) of `StringNet.puncturedDualGraphMap` and the surjection
`StringNet.toClosed`.

See more: kirillov-string-net-turaev-viro p.11
See more: kirillov-string-net-turaev-viro p.12
Convention: the fixed square roots are the argument `r`, equal on dual objects; `√d_1 = 1` is not asked (another choice flips signs of summands); `o` and `base` are the orientation of the edges and the first sides of the faces with which both spaces are written. -/
noncomputable def dualGraphMap (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i}) :
    stateSpace k C M o base →ₗ[k] closedSpace k C M o base.1 :=
  toClosed k C M o base.1 ∘ₗ puncturedDualGraphMap k M o base r

end StringNet
