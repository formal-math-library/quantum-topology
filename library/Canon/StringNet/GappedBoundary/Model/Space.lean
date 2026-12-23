import Canon.Lemmas.FurtherNotions.GappedBoundary.HomInner
import Canon.StringNet.GappedBoundary.Model.Lattice
import Canon.TensorCat.CStarModule
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# The Hilbert space of the Levin–Wen model with a gapped boundary

The bulk edges of a lattice in a surface with boundary carry the simple objects of a fusion category
`C`, the boundary edges those of a `C`-module category `M`, and the vertices three labels and a
morphism between them. The space of the model is the tensor product of the spaces of all edges and
vertices. For a unitary fusion category `C` and a unitary module category `M` it is a Hilbert space:
the labels of an edge are orthonormal, and the morphisms at a vertex have the inner product of the
source, a trace divided by the root of the product of the quantum dimensions of the three labels.

## Main definitions

* `StringNet.bulkSpin`, `StringNet.boundarySpin`: the spins at a vertex with labelled edges.
* `StringNet.boundaryDim`: the quantum dimension of a boundary label, or any object of `M`.
* `StringNet.bulkSpinInner`, `StringNet.boundarySpinInner`: the inner products of these spins.
* `StringNet.SurfaceLattice.Space`: the space of the model.
* `StringNet.SurfaceLattice.spaceInner`: its inner product.
* `StringNet.SurfaceLattice.siteMap`: an operator made of operators on the edges and vertices.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory
open PivotalCategoryB (scalarDim)
open FurtherNotions.GappedBoundary

section Spins

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- The spins at a bulk vertex whose single edge has the label `a`, the left one `b` and the
right one `c`: `Hom(a, b ⊗ c)` at a vertex that splits, `Hom(b ⊗ c, a)` at one that merges. -/
def bulkSpin (split : Bool) (a b c : C) : ModuleCat.{v} k :=
  match split with
  | true => ModuleCat.of k (a ⟶ b ⊗ c)
  | false => ModuleCat.of k (b ⊗ c ⟶ a)

/-- The spins at a boundary vertex whose bulk edge has the label `x`, the boundary edge that
comes in `m` and the one that goes out `n`: `Hom(m, x ⊙ n)` when the bulk edge leaves the
vertex, `Hom(x ⊙ m, n)` when it comes in. -/
def boundarySpin (split : Bool) (x : C) (m n : M) : ModuleCat.{v₂} k :=
  match split with
  | true => ModuleCat.of k (m ⟶ x ⊙ₗ n)
  | false => ModuleCat.of k (x ⊙ₗ m ⟶ n)

instance finite_bulkSpin [h : IsFusion k C] (split : Bool) (a b c : C) :
    Module.Finite k (bulkSpin k split a b c) := by
  cases split <;> exact h.toIsMultifusion.toIsMultitensor.toIsLocallyFinite.finite_hom _ _

instance finite_boundarySpin [h : IsModuleCategory k C M] (split : Bool) (x : C) (m n : M) :
    Module.Finite k (boundarySpin k split x m n) := by
  cases split <;> exact h.toIsLocallyFinite.finite_hom _ _

end Spins

section SpinInner

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

variable (C) in
/-- The quantum dimension `d_m` of an object `m` of `M`, in particular of a boundary label.  It is
the dimension of `m` for the spherical duality in the category `B` of `C`, `M` and their duals
(`StringNet.eq_boundaryDim_iff_exists_exactPairing`).  Its square is the dimension of `m ⊗ m̄`, the
object of `C` that contains a simple object `i` as often as there are independent morphisms from
`i ⊙ m` to `m`.

See more: kitaev-kong-models-gapped-boundaries p.11
Convention: in the source's category of `C`, `M` and their duals `d_m = d_m̄`, so `d_m²` is the dimension of `m ⊗ m̄`, given there. `‖d_i‖` is `d_i` for the source's spherical structure. `M` is indecomposable in the source; in a sum of module categories the formula is meant for objects of one summand. -/
@[nolint unusedArguments]
def boundaryDim [IsFusion ℂ C] [IsModuleCategory ℂ C M] (m : M) : ℝ :=
  √(∑ᶠ i : SimpleClass C, ‖scalarDim ℂ i.out‖ * Module.finrank ℂ (i.out ⊙ₗ m ⟶ m))

variable [hC : IsFusion ℂ C]

/-- The quantum dimension of a boundary label is positive. -/
theorem boundaryDim_pos [IsModuleCategory ℂ C M] (m : M) [Simple m] : 0 < boundaryDim C m :=
  Real.sqrt_pos.2 (sum_dim_end_pos m)

variable [DaggerCategory C] [IsCStarFusion C]

/-- The inner product of the spins at a bulk vertex: `⟨ξ, η⟩` is the trace of `η ∘ ξ†` divided by
`√(d_a d_b d_c)`. The trace is `d_a` times the scalar of an endomorphism of `a`, which is `ξ† ∘ η`
at a vertex that splits; at one that merges the spins have the inner product of their adjoints.

See more: kitaev-kong-models-gapped-boundaries p.8
Convention: linear in the second variable, as in the source. `‖d‖` is `d` for the source's spherical structure, whose dimensions are positive. -/
@[instance_reducible]
def bulkSpinInner (split : Bool) (a b c : C) [Simple a] [Simple b] [Simple c] :
    InnerProductSpace.Core ℂ (bulkSpin ℂ split a b c) :=
  have := hC.toIsMultifusion.toIsMultitensor.toIsLocallyFinite
  have hr : 0 < ‖scalarDim ℂ a‖ / √(‖scalarDim ℂ a‖ * ‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖) := by
    have := norm_scalarDim_pos a
    have := norm_scalarDim_pos b
    have := norm_scalarDim_pos c
    positivity
  have hs {T : C} (ξ : a ⟶ T) := endScalar_comp_dagger_pos
    IsUnitaryFusion.eq_zero_of_dagger_comp_self IsCStarFusion.cstarPositive ξ
  match split with
  | true => homInner hr hs
  | false => adjointInner (homInner hr hs)

/-- The inner product of the spins at a boundary vertex, by the formula of a bulk vertex: `⟨ξ, η⟩`
is the trace of `η ∘ ξ†` divided by `√(d_x d_m d_n)`, where the trace is the quantum dimension of
the boundary label on the side of one edge times the scalar of an endomorphism of this label.  It is
the closed diagram of `ξ†` and `η` in the source's category of `C`, `M` and their duals, divided by
the same root (`StringNet.boundarySpinInner_iff_exists_dual`).

See more: kitaev-kong-models-gapped-boundaries p.8; kitaev-kong-models-gapped-boundaries p.10
Convention: the source's formula for `C`, read in its category that contains `C` and `M` (p. 11). -/
@[instance_reducible]
def boundarySpinInner [DaggerCategory M] [hM : IsCStarModuleCategory C M] (split : Bool) (x : C)
    (m n : M) [Simple x] [Simple m] [Simple n] :
    InnerProductSpace.Core ℂ (boundarySpin ℂ split x m n) :=
  have := hM.toIsModuleCategory.toIsLocallyFinite
  have hr (y : M) [Simple y] :
      0 < boundaryDim C y / √(‖scalarDim ℂ x‖ * boundaryDim C m * boundaryDim C n) := by
    have := norm_scalarDim_pos x
    have := boundaryDim_pos (C := C) m
    have := boundaryDim_pos (C := C) n
    have := boundaryDim_pos (C := C) y
    positivity
  have hs {y T : M} [Simple y] (ξ : y ⟶ T) :=
    endScalar_comp_dagger_pos hM.eq_zero_of_dagger_comp_self hM.cstarPositive ξ
  match split with
  | true => homInner (hr m) hs
  | false => adjointInner (homInner (hr n) hs)

end SpinInner

end StringNet

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

section Linear

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} (L : SurfaceLattice V W E)

/-- The spins of a bulk vertex: a space of morphisms for every labelling of its three edges. -/
abbrev BulkSite (v : V) :=
  ∀ t : Fin 3 → SimpleClass C, bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out

/-- The spins of a boundary vertex: a space of morphisms for every labelling of its bulk edge
and of the two boundary edges at it. -/
abbrev BoundarySite (w : W) :=
  ∀ t : SimpleClass C × SimpleClass M × SimpleClass M,
    boundarySpin k (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out

/-- The space of the model: the tensor product of a space with the simple objects of `C` as
basis for every bulk edge, of one with those of `M` for every boundary edge, and of the spins of
every vertex, a spin carrying three labels and a morphism between them. For unitary `C` and `M` it
is a Hilbert space, with the inner product `StringNet.SurfaceLattice.spaceInner`.

See more: kitaev-kong-models-gapped-boundaries p.7; kitaev-kong-models-gapped-boundaries p.10
Convention: the source's physical space `ℋ`, the spins not yet tied to the labels of the edges. This is its linear structure, over any field; its inner product over `ℂ` is `StringNet.SurfaceLattice.spaceInner`. For infinitely many labels, outside the source's domain, the factors are products over the labels. -/
def Space : Type _ :=
  ((⨂[k] _ : E, (SimpleClass C → k)) ⊗[k] (⨂[k] _ : W, (SimpleClass M → k))) ⊗[k]
    ((⨂[k] v : V, L.BulkSite k C v) ⊗[k] (⨂[k] w : W, L.BoundarySite k C M w))

instance : AddCommGroup (L.Space k C M) := by
  delta Space
  exact Module.addCommMonoidToAddCommGroup k

instance : Module k (L.Space k C M) := by
  delta Space
  infer_instance

/-- An operator made of an operator on every edge and every vertex. -/
def siteMap (fE : E → Module.End k (SimpleClass C → k)) (fW : W → Module.End k (SimpleClass M → k))
    (fV : ∀ v, Module.End k (L.BulkSite k C v))
    (fB : ∀ w, Module.End k (L.BoundarySite k C M w)) : Module.End k (L.Space k C M) :=
  TensorProduct.map (TensorProduct.map (PiTensorProduct.map fE) (PiTensorProduct.map fW))
    (TensorProduct.map (PiTensorProduct.map fV) (PiTensorProduct.map fB))

open Classical in
/-- The operator on the space of an edge that changes the label `y` into `y'` and kills the
other labels. -/
def relabel {I : Type*} (y y' : I) : Module.End k (I → k) :=
  LinearMap.single k (fun _ => k) y' ∘ₗ LinearMap.proj y

end Linear

section Hilbert

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [hM : IsCStarModuleCategory C M] {V W E : Type*} (L : SurfaceLattice V W E)

/-- The inner product of the space of the model, for a unitary fusion category `C` and a unitary
module category `M`: the labels of an edge are orthonormal, spins with different labels are
orthogonal, those with the same have the inner product of their morphisms, and the inner product of
two products of vectors of all edges and vertices is the product of the inner products.

See more: kitaev-kong-models-gapped-boundaries p.7; kitaev-kong-models-gapped-boundaries p.10 -/
@[instance_reducible]
def spaceInner : InnerProductSpace.Core ℂ (L.Space ℂ C M) :=
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have : Finite (SimpleClass M) :=
    have := hM.finite_semisimple.1
    SimpleClass.finite_of_isFiniteAbelian ℂ M
  have (v : V) : FiniteDimensional ℂ (L.BulkSite ℂ C v) := inferInstance
  have (w : W) : FiniteDimensional ℂ (L.BoundarySite ℂ C M w) := inferInstance
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite W
  letI := Fintype.ofFinite E
  letI := Fintype.ofFinite (SimpleClass C)
  letI := Fintype.ofFinite (SimpleClass M)
  .tensor
    (.tensor (.piTensor fun _ : E => .pi fun _ : SimpleClass C => .scalar ℂ)
      (.piTensor fun _ : W => .pi fun _ : SimpleClass M => .scalar ℂ))
    (.tensor
      (.piTensor fun v => .pi fun t => bulkSpinInner (L.split v) (t 0).out (t 1).out (t 2).out)
      (.piTensor fun w => .pi fun t =>
        boundarySpinInner (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out))

instance : NormedAddCommGroup (L.Space ℂ C M) :=
  L.spaceInner.toNormedAddCommGroup

instance : InnerProductSpace ℂ (L.Space ℂ C M) :=
  .ofCore L.spaceInner.toCore

end Hilbert

end StringNet.SurfaceLattice
