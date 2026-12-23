/-
The quantum group categories are modular, and their Reshetikhin–Turaev and state sum invariants:
statement.
-/
import Canon.Bordism.Basic
import Canon.Manifold.OrientedDiffeomorphic
import Canon.QuantumGroup.RestrictedBraiding
import Canon.ReshetikhinTuraev.Invariant
import Canon.RootSystem.LacingNumber
import Canon.RootSystem.LevelWeights
import Canon.RootSystem.ReducedWord
import Canon.StateSum.ManifoldInvariant
import Canon.TensorCat.Modular
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientBraided
import Canon.TensorCat.QuotientPivotal
import Canon.TensorCat.Unitary
import Canon.Tilting.Category

/-!
# The modular categories of quantum groups and their invariants of 3-manifolds

* The quotient of the tilting modules of the quantum group of a simple Lie algebra at the root of
  unity of a level `k ≥ 1` by the negligible morphisms is a modular category, braided equivalent
  to a unitary one; its Reshetikhin–Turaev invariant is an invariant of closed oriented
  3-manifolds, and the square of its absolute value is the state sum invariant of the same
  category.
-/

open QuantumGroup CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace ReshetikhinTuraev

/-- **Modularity of the quantum group categories, and their invariants of 3-manifolds.**

Let `C` be the Cartan datum of a simple Lie algebra, with lacing number `m`, dual Coxeter number
`h^∨` and Cartan matrix of determinant `D`, let `k ≥ 1` be a level, `q = exp(π i / (m (k + h^∨)))`
and `s = exp(π i / (m (k + h^∨) D))`, so that `q = s ^ D`, and let `w₀` be a reduced word of the
longest element of the Weyl group.  Then the tilting modules of the restricted quantum group at
`q` contain the unit and are closed under tensor products and duals, so that, with the pivotal
element `K_{2ρ}`, they form a pivotal monoidal category.  This category has a braiding and a twist
`θ` given on the underlying vector spaces by the R-matrix along `w₀`, where `q^(x, y)` is read as
`s ^ (D (x, y))`.  Let `Q` be its quotient by the negligible morphisms, with the braiding, the
duals, the pivotal structure and the twist that it inherits.

* `Q` is a modular category: it is pre-modular and its S-matrix is non-degenerate.  It carries
  a unitary structure: some unitary modular category, a fusion category with a dagger, has a
  `ℂ`-linear braided equivalence to `Q`.
* The isomorphism classes of simple objects of `Q` are indexed by the dominant weights `x` of
  level `k`, those with `0 ≤ ⟨x, θ^∨⟩ ≤ k` for the highest root `θ`: the class of `x` is the
  class of the image of an indecomposable tilting module of highest weight `x`.
* The sum `w` of the squares of the dimensions of the simple objects of `Q`, one from each
  isomorphism class, is a positive real number.
* Computed with the square root `√w`, the 3-sphere has exactly one Reshetikhin–Turaev invariant,
  `(√w)⁻¹`; every closed oriented 3-manifold `M`, connected or not, has exactly one
  Reshetikhin–Turaev invariant `τ` (the product over the components of `M` of the surgery
  invariants); and every closed oriented 3-manifold related to `M` by an orientation-preserving
  diffeomorphism has the same invariant `τ`.
* `M` has exactly one state sum invariant for `Q`, computed with one simple object from each
  isomorphism class, and it is `|τ|²`.

Catalogue: qt-thm-modularity-and-reshetikhin-turaev-invariant-from-quantum-6j
Convention: unitary structure: a linear braided equivalence of the quotient with a unitary modular category, asserted to exist (modules come with no inner products); no other claim uses it; the R-matrix uses a reduced word of the longest element and the root `s` of `q`; closed manifolds are smooth.
First proved or stated (we believe): Reshetikhin, Turaev (1991), Invariants of 3-manifolds via link polynomials and quantum groups; Andersen (1992), Tensor products of quantized tilting modules; Turaev, Wenzl (1993), Quantum invariants of 3-manifolds associated with classical simple Lie algebras [modularity, among several authors]. -/
theorem isModular_and_isInvariant_tilting_quotient {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)))
    (w₀ : List I) (hw : C.IsLongestWord w₀) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ))
      (_ : (Tilting.isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory),
      let N := TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory
      (∀ (X Y : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t) ∧
      (∀ (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
        (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v) ∧
      TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId N θ) ∧
      (∃ (U : Type 1) (_ : Category.{0} U) (_ : Preadditive U) (_ : Linear ℂ U)
          (_ : MonoidalCategory U) (_ : BraidedCategory U) (_ : TensorCat.IsFusion ℂ U)
          (_ : TensorCat.DaggerCategory U) (F : U ⥤ N.Quotient) (_ : F.Braided),
        TensorCat.IsUnitaryModular U ∧ F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ) ∧
      (∃ e : C.levelWeights k ≃ TensorCat.SimpleClass N.Quotient,
        ∀ x : C.levelWeights k,
          ∃ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
          Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) T.obj ∧
          Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T)) ∧
      ∃ w : ℝ, 0 < w ∧
        (w : ℂ) = TensorCat.premodularDim ℂ (TensorIdeal.Quotient.natIsoId N θ) ∧
        (∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
            ((√w : ℝ) : ℂ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (Manifold.sphereOrientation 3) z ↔ z = (((√w)⁻¹ : ℝ) : ℂ)) ∧
        ∀ M : BordismB.ClosedOrientedManifold 3,
          ∃ τ : ℂ,
            (∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
              ((√w : ℝ) : ℂ) M.carrier M.orientation z ↔ z = τ) ∧
            (∀ M' : BordismB.ClosedOrientedManifold 3,
              M.orientation.Diffeomorphic M'.orientation →
                ∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
                  ((√w : ℝ) : ℂ) M'.carrier M'.orientation z ↔ z = τ) ∧
            ∀ z : ℂ, StateSum.IsManifoldInvariant ℂ N.Quotient M.carrier M.orientation z ↔
              z = ((‖τ‖ ^ 2 : ℝ) : ℂ) :=
  sorry

end ReshetikhinTuraev
