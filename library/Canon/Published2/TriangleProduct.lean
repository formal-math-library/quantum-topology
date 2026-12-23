/-
Products of filtered complexes that are associative up to homotopy, and those that count triangles.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.TriangleLevels
import Canon.FloerAnalysis.TriangleMap
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure

/-!
# The product that counts holomorphic triangles

For every pair `i < j` of families of circles of a Heegaard multi-diagram there is a complex, and
for every triple `i < j < l` the count of holomorphic triangles multiplies the complexes of `i < j`
and of `j < l` to that of `i < l`.

* `Published2.TriangleProduct.IsAssociative`: such products respect the filtrations and the
  differentials, and are associative up to filtered homotopy.
* `Published2.TriangleProduct.AreTrianglesAssociative`: this for the triangle maps of a
  multi-diagram. -/

open scoped Manifold TensorProduct
open FloerAnalysis Set

namespace Published2.TriangleProduct

/-- Let a complex over the field with two elements, spanned by generators with levels, be given for
every pair `i < j`, and for every triple `i < j < l` a product `f` of the complexes of `i < j` and
of `j < l` with values in that of `i < l`. These products are *associative up to filtered homotopy*:
they are filtered chain maps, and `f (f (x ⊗ y) ⊗ z)` and `f (x ⊗ f (y ⊗ z))` are filtered chain
homotopic as maps of `x ⊗ y ⊗ z`.

See more: standard notion (products of chain complexes that are associative up to chain homotopy)
See more: ozsvath-szabo-holomorphic-disks p.77 ; ozsvath-szabo-holomorphic-disks p.69
Convention: on the chain level, where the source states the law for the homology and proves it by the homotopy; for products of any complexes over `F₂` with levels on generators. -/
structure IsAssociative {ι Γ : Type*} [Preorder ι] [Preorder Γ] [Add Γ] {G : ι → ι → Type*}
    (A : ∀ i j, G i j → Γ) (δ : ∀ i j, i < j → (G i j →₀ ZMod 2) →ₗ[ZMod 2] (G i j →₀ ZMod 2))
    (f : ∀ i j l, (G i j →₀ ZMod 2) ⊗[ZMod 2] (G j l →₀ ZMod 2) →ₗ[ZMod 2] (G i l →₀ ZMod 2)) :
    Prop where
  /-- The products are filtered chain maps. -/
  isFilteredChainMap : ∀ i j l (hij : i < j) (hjl : j < l),
    IsFilteredChainMap (Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne)
      (tensorLevel (A i j) (A j l)) (A i l) (tensorDifferential (δ i j hij) (δ j l hjl))
      (δ i l (hij.trans hjl)) (f i j l)
  /-- The two products of three factors are filtered chain homotopic. -/
  areFilteredHomotopic : ∀ i j l m (hij : i < j) (hjl : j < l) (hlm : l < m),
    AreFilteredHomotopic ((Finsupp.basisSingleOne.tensorProduct
        Finsupp.basisSingleOne).tensorProduct Finsupp.basisSingleOne)
      (tensorLevel (tensorLevel (A i j) (A j l)) (A l m)) (A i m)
      (tensorDifferential (tensorDifferential (δ i j hij) (δ j l hjl)) (δ l m hlm))
      (δ i m ((hij.trans hjl).trans hlm)) (f i l m ∘ₗ (f i j l).rTensor _)
      ((f i j m ∘ₗ (f j l m).lTensor _) ∘ₗ (TensorProduct.assoc (ZMod 2) _ _ _).toLinearMap)

/-- The *triangle maps of the Heegaard multi-diagram* `D` *are associative* for the paths `J` and
the families `K` of almost complex structures: for all compatible filtration levels given by the
points `z`, the maps that count `K`-holomorphic triangles are filtered chain maps between the hat
complexes of the pairs and are associative up to filtered chain homotopy.  For a quadruple `α, β, γ,
δ` the latter compares `f_{αγδ} (f_{αβγ} (x ⊗ y) ⊗ z)` with `f_{αβδ} (x ⊗ f_{βγδ} (y ⊗ z))`.

See more: standard notion (products of chain complexes that are associative up to chain homotopy)
See more: ozsvath-szabo-holomorphic-disks p.77 ; ozsvath-szabo-holomorphic-disks p.69
Convention: hat complexes over `F₂`, all Spin^c structures at once; on the chain level, as in the proof of Theorem 8.16; any number of families, four for a quadruple; true for generic `J` and `K` by a theorem, not by definition. -/
def AreTrianglesAssociative {n : ℕ} (D : MultiDiagram n) (z : Finset D.Surface)
    (J : Fin n → Fin n →
      HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (K : Fin n → Fin n → Fin n →
      EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ A, D.IsLevelSystem z A →
    IsAssociative A (fun i j h => (D.pair i j h.ne).hatDifferential (J i j)) fun i j l =>
      triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w (K i j l)

end Published2.TriangleProduct
