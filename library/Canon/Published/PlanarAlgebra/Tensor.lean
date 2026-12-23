/-
The planar algebra of tensors, after V. F. R. Jones, Planar algebras I, Example 2.6.
-/
import Canon.Lemmas.Links.PlanarAlgebra.TangleTensor
import Canon.PlanarAlgebra.Basic

/-!
# The planar algebra of tensors

Let `V` be a vector space with a finite basis indexed by `I`, and `V̂` its dual. An endomorphism of
the alternating tensor product `V ⊗ V̂ ⊗ V ⊗ ⋯` of `k` factors is a tensor with `k` upper and `k`
lower indices, that is, a square matrix whose rows and columns are indexed by `Fin k → I`. These
algebras form a planar algebra: a labelled planar tangle is sent to its state sum, which contracts
the indices along the strings.

## Main definitions

* `Published.PlanarAlgebra.addIndex`: the inclusion of the tensors of one level into the next.
* `Published.PlanarAlgebra.tensorPlanarAlgebra`: the planar algebra of tensors, labelled by the
  tensors themselves.
-/

universe v w

namespace Published.PlanarAlgebra

open PlanarAlgebraB

variable (K : Type v) (I : Type w) [CommRing K] [Fintype I] [DecidableEq I]

/-- The inclusion of the tensors with `k` upper and `k` lower indices into those with `k + 1`, the
tensor product with the identity of the last factor: the entry is that of the given tensor at the
first `k` indices if the last upper and the last lower index are equal, and `0` otherwise. -/
def addIndex (k : ℕ) :
    Matrix (Fin k → I) (Fin k → I) K →ₐ[K] Matrix (Fin (k + 1) → I) (Fin (k + 1) → I) K :=
  AlgHom.ofLinearMap
    { toFun B := Matrix.of fun x y =>
        if x (Fin.last k) = y (Fin.last k) then B (Fin.init x) (Fin.init y) else 0
      map_add' B B' := by ext; simp [ite_add_zero]
      map_smul' c B := by ext; simp }
    (by
      ext x y
      have h : x = y ↔ x (Fin.last k) = y (Fin.last k) ∧ Fin.init x = Fin.init y :=
        ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by
          rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, h.1, h.2]⟩
      simp [Matrix.one_apply, ← ite_and, h])
    fun B B' => by
      ext x y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
      rw [← (Fin.snocEquiv fun _ => I).sum_comp, Fintype.sum_prod_type]
      have h (c : I) (z : Fin k → I) :
        Fin.snocEquiv (fun _ => I) (c, z) = (Fin.snoc z c : Fin (k + 1) → I) := rfl
      simp [h, Fin.init_snoc]

variable [Nonempty I]

/-- The planar algebra of tensors on a vector space `V` with a basis indexed by `I`. Its level `k`
consists of the endomorphisms of the alternating tensor product `V ⊗ V̂ ⊗ V ⊗ ⋯` of `k` factors,
written as tensors with `k` upper and `k` lower indices; a tensor is included into the next level by
its tensor product with an identity. The labels are the tensors themselves, and a labelled tangle
presents its state sum.

See more: jones-planar-algebras-i p.38
Convention: `V` is not zero, as otherwise level zero is not contained in level one; the upper indices are those at the top of a tangle and index the rows of the matrices. -/
noncomputable def tensorPlanarAlgebra :
    Presentation K (fun k => Matrix (Fin k → I) (Fin k → I) K)
      (fun k => Matrix (Fin k → I) (Fin k → I) K) (addIndex K I) where
  toFun := tensorHom fun _ x => x
  surjective := tensorHom_surjective _ fun _ => Function.Involutive.surjective fun _ => rfl
  incl_injective k B B' h := by
    ext x y
    obtain ⟨c⟩ := ‹Nonempty I›
    have := congrFun (congrFun h (Fin.snoc x c)) (Fin.snoc y c)
    simpa [addIndex] using this
  map_addStrand k T := by
    ext x y
    rw [tensorHom_of, tensorHom_of, tangleTensor_addStrand]
    rfl
  annular j k T x hx := tensorHom_mapDomain_act _ T hx

end Published.PlanarAlgebra
