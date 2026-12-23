import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Inner products on real vector bundles

An inner product on a real vector bundle with finite-dimensional fibres is a family of inner
products on its fibres that varies continuously with the base point. Continuity is expressed on
the fibre product of the total space with itself over the base, which Mathlib provides as the
total space of the fibrewise product, with the topology of a subspace of the product of two
copies of the total space.

The definition uses the fibres, which are finite-dimensional real vector spaces, and the
topology of the total space, and nothing else of the bundle. It is therefore stated for a
family of finite-dimensional real vector spaces over the base whose total space carries a
topology: the vector bundles of Mathlib, which have one model fibre, are such families, and so
are the vector bundles whose rank differs from one part of the base to another.

## Main definitions

* `VectorBundle.InnerProduct F E`: the inner products on the family `E` of vector spaces, where
  `Bundle.TotalSpace F E` is its total space.
-/

open Bundle

/-- An inner product on a real vector bundle `E` over `B` with finite-dimensional fibres: a
family of bilinear forms `b_x` on the fibres `E x`, each of them symmetric and positive
definite, such that `(v, w) ↦ b_x(v, w)` is a continuous real function on the fibre product
`E ×_B E` of the total space with itself, a subspace of the product of two copies of the total
space. Of the bundle only the fibres and the topology of the total space `Bundle.TotalSpace F E`
are used, so `E` may be any family of finite-dimensional real vector spaces with a topology on
its total space; the type `F` is the label that Mathlib's total space carries, the model fibre
when `E` is a vector bundle in the sense of Mathlib, and the rank of `E` need not be constant.
See more: lurie-classification-tft-cobordism-hypothesis p.2 -/
structure VectorBundle.InnerProduct {B : Type*} [TopologicalSpace B] (F : Type*) (E : B → Type*)
    [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)] where
  /-- The bilinear form `b_x` on the fibre over `x`. -/
  form (x : B) : LinearMap.BilinForm ℝ (E x)
  /-- Each form `b_x` is symmetric. -/
  symm (x : B) (v w : E x) : form x v w = form x w v
  /-- Each form `b_x` is positive definite. -/
  pos (x : B) (v : E x) (hv : v ≠ 0) : 0 < form x v v
  /-- The forms vary continuously with the base point. -/
  continuous : Continuous fun p : TotalSpace (F × F) (fun x => E x × E x) =>
    form p.proj p.snd.1 p.snd.2
