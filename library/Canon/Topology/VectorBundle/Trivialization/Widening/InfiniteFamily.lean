import Canon.Topology.VectorBundle.Trivialization
import Mathlib.Analysis.InnerProductSpace.l2Space

open Bundle Set

namespace Bundle.NowhereDependentWidening

/-- Outside the usual regime: the infinitely many constant sections `b ↦ eᵢ` (`i : ℕ`) of the
trivial bundle `ℝ × ℓ²(ℕ, ℝ)`, `eᵢ` a Hilbert basis, are nowhere dependent.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, text after Definition 2.4; Cohen, Bundles,
Homotopy, and Manifolds.
Catalogue: ht-def-frame-of-a-vector-bundle. -/
theorem isNowhereDependent_hilbertBasis :
    IsNowhereDependent ℝ (lp (fun _ : ℕ => ℝ) 2) (E := Trivial ℝ (lp (fun _ : ℕ => ℝ) 2))
      (fun (i : ℕ) (_ : ℝ) => (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)) i) :=
  ⟨fun _ => (Trivial.homeomorphProd ℝ _).symm.continuous.comp
      (continuous_id.prodMk continuous_const),
    fun _ => (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)).orthonormal.linearIndependent⟩

/-- The usual standing assumption fails of that family: it is indexed by `ℕ`, which is in
bijection with no `Fin n`, so it is no finite collection `s₁, …, sₙ`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, text after Definition 2.4; Cohen, Bundles,
Homotopy, and Manifolds.
Catalogue: ht-def-frame-of-a-vector-bundle. -/
theorem isEmpty_equiv_nat_fin (n : ℕ) : IsEmpty (ℕ ≃ Fin n) :=
  ⟨fun φ => by
    have : Finite ℕ := Finite.of_equiv _ φ.symm
    exact _root_.not_finite ℕ⟩

/-- The standard case given back: the two constant sections `b ↦ e₀`, `b ↦ e₁` of `ε²_ℝ` are
nowhere dependent, and `Fin 2` is a finite index type.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, text after Definition 2.4; Cohen, Bundles,
Homotopy, and Manifolds.
Catalogue: ht-def-frame-of-a-vector-bundle. -/
theorem isNowhereDependent_euclideanTrivial_two :
    IsNowhereDependent ℝ (EuclideanSpace ℝ (Fin 2)) (E := EuclideanTrivial ℝ 2)
      (fun (i : Fin 2) (_ : ℝ) => EuclideanSpace.basisFun (Fin 2) ℝ i) :=
  ⟨fun _ => (Trivial.homeomorphProd ℝ _).symm.continuous.comp
      (continuous_id.prodMk continuous_const),
    fun _ => (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.linearIndependent⟩

end Bundle.NowhereDependentWidening
