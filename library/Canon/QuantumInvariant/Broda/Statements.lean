import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.CraneYetter.Invariant
import Canon.EulerStructure.Canonical
import Canon.Manifold.Signature
import Canon.QuantumInvariant.Broda.Componentwise
import Canon.TensorCat.Centralizer
import Canon.TensorCat.SemisimpleSpherical

/-!
# The Broda and Crane–Yetter invariants of a category with trivial centre

The statement `Broda.isInvariant_iff_of_hasTrivialMugerCenter` is Proposition 6.2 of Crane,
Kauffman and Yetter: for a semisimple ribbon category with trivial centre the generalized Broda
invariant and the Crane–Yetter state sum of a closed oriented 4-manifold are determined by its
signature and its Euler characteristic.
-/

universe w v u

namespace Broda

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

/-- **Proposition 6.2 of Crane, Kauffman and Yetter.**  Let `C` be a semisimple ribbon (tortile)
category over a field `k`, with twist `θ`: a braided fusion category with a ribbon structure
whose simple objects have only the scalars as endomorphisms.  Suppose that `C` has trivial
centre: every object whose double braiding with every object is the identity is a finite direct
sum of copies of the unit object.  Let `a₊ = ∑ θ_i d_i²` and `a₋ = ∑ θ_i⁻¹ d_i²` be the Gauss
sums of `C`, the values of the unknots of framing `1` and `-1` labelled by `ω_C`, let `N = ∑ d_i²`
be the dimension of `C`, and let `b` be the value of the Hopf link labelled by `ω_C`.  Then:

* `C` is 3-conformed and 4-conformed, and `N = b = a₊ a₋`, which is `x²` for the source's
  `x = (a₊ a₋)^(1/2)`;
* let `x` be a square root of `a₊ a₋` and let `y = a₊ / x`, the multiplicative central charge
  for this root.  Every closed oriented 4-manifold `W`, connected or not, has a signature `σ`;
  it has exactly one generalized Broda invariant computed with `x` as square root of `b`, the
  product of the values of presentations of its components, and this invariant is `y ^ σ`;
  and `W` has a triangulation of class `C¹`, and the state sum of Crane, Kauffman and Yetter
  of any such triangulation has exactly one value, `x ^ χ(W) * y ^ σ`, where `χ(W)` is the
  Euler characteristic of `W`.

Catalogue: qt-thm-newst-042
Convention: semisimple as in the source: simple objects have only scalar endomorphisms (`hS`); a closed 4-manifold is compact, smooth, without boundary, with any finite number of components; its Crane–Yetter invariant is the state sum of any triangulation of class `C¹`; `y = a₊ / x`.
First proved or stated (we believe): Roberts (1995), Skein theory and Turaev-Viro invariants [quantum SU(2) case; preprint 1993]; Crane, Kauffman, Yetter (1993), Evaluating the Crane-Yetter invariant [quantum SU(2) case, using Roberts's results]; Crane, Kauffman, Yetter (1994), State-sum invariants of 4-manifolds [general modular case]. -/
theorem isInvariant_iff_of_hasTrivialMugerCenter {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hZ : HasTrivialMugerCenter C) :
    IsThreeConformed k θ ∧ IsFourConformed k θ ∧
      premodularDim k θ = hopfValue k θ ∧
      hopfValue k θ = gaussSum k θ 1 * gaussSum k θ (-1) ∧
      ∀ x y : k, x ^ 2 = gaussSum k θ 1 * gaussSum k θ (-1) → x * y = gaussSum k θ 1 →
        ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
          [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
          (o : Manifold.Orientation (𝓡 4) W),
          (∃ s : ℤ, Manifold.IsSignature 1 o s) ∧
            ∀ s : ℤ, Manifold.IsSignature 1 o s →
              (∀ z : k, IsComponentwiseInvariant k θ x W o z ↔ z = y ^ s) ∧
              (∃ T₀ : TriangulationB W, T₀.IsOfClass (𝓡 4) 1) ∧
                ∀ T₀ : TriangulationB W, T₀.IsOfClass (𝓡 4) 1 →
                  ∀ z : k, CraneYetter.IsStateSum k θ W o T₀ z ↔
                    z = x ^ AlgebraicTopology.eulerCharacteristic W * y ^ s :=
  sorry

end Broda
