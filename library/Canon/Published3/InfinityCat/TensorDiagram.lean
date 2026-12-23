/-
The diagram of the tensor products of a diagram of finite families of objects.
-/
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Diagrams of tensor products

Let `S` be a symmetric monoidal ∞-category, given by `q : V ⟶ N(Fin_*)`. The objects of `V` are the
finite families of objects of `S`, and a family is sent to its tensor product by a coCartesian
morphism. In this way a diagram of families and active morphisms gives a diagram in `S`. For an
algebra over an operad it is the functor that sends the family of `k` inputs to the tensor product
of `k` copies of the algebra.

## Main definition

* `Published3.IsTensorDiagram q f D`: the diagram `D` is formed by the tensor products of `f`.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace Published3

open _root_.InfinityCat

variable {K V : SSet.{w}}

/-- Let `q : V ⟶ N(Fin_*)` be a symmetric monoidal ∞-category `S` and `f : K ⟶ V` a diagram of
finite families of objects of `S`. The diagram `D : K ⟶ S` is the **diagram of tensor products** of
`f` if there is a transformation from `f` to `D` whose component at every object `k` of `K` exhibits
`D k` as the tensor product of the family `f k`: it is the coCartesian morphism over the pointed map
that sends all indices of the family to the one index of `⟨1⟩`.

See more: lurie-ha p.976 ; lurie-classification-tft-cobordism-hypothesis p.90
Convention: stated for a diagram of families of objects of `S` in place of the powers of one algebra; `D` is determined up to equivalence. -/
def IsTensorDiagram (q : V ⟶ NFin.{w}) (f : K ⟶ V) (D : K ⟶ (underlying q : SSet.{w})) : Prop :=
  ∃ h : K ⊗ Δ[1] ⟶ V, ι₀ ≫ h = f ∧ ι₁ ≫ h = D ≫ (underlying q).ι ∧ ∀ k : K _⦋0⦌,
    IsCoCartesianEdge q (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)) ∧
      ∃ n, q.app _ (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)) = (NFin.fold n).edge

end Published3
