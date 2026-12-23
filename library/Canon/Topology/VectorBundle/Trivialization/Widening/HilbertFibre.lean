import Canon.Topology.VectorBundle.Trivialization
import Mathlib.Analysis.InnerProductSpace.l2Space

open Bundle Set

namespace Bundle.TrivializationWidening

/-- Outside the usual regime: the identity `ℝ × ℓ² → ℝ × ℓ²` is a linear trivialization over
all of `ℝ` of the trivial bundle with fibre `ℓ²(ℕ, ℝ)`, and that bundle is a real vector bundle
in Mathlib's sense; over each `b` its fibre map is a linear isomorphism onto `ℓ²`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1; Landsman, Lecture
Notes on C-star-Algebras, arXiv:math-ph/9807030, Definition 3.1.2; Freed, Bordism: old and new,
Definition 25.19.
Catalogue: ht-def-local-trivialization-of-a-vector-bundle. -/
theorem isLinear_trivialization_hilbertFibre :
    (Trivial.trivialization ℝ (lp (fun _ : ℕ => ℝ) 2)).IsLinear ℝ ∧
      (Trivial.trivialization ℝ (lp (fun _ : ℕ => ℝ) 2)).baseSet = univ ∧
      VectorBundle ℝ (lp (fun _ : ℕ => ℝ) 2) (Trivial ℝ (lp (fun _ : ℕ => ℝ) 2)) :=
  ⟨inferInstance, rfl, inferInstance⟩

/-- The usual standing assumption fails of the fibre `ℓ²(ℕ, ℝ)`: for no `n` is it linearly
isomorphic to `ℝⁿ`, since it holds an infinite linearly independent family (a Hilbert basis).
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1; Landsman, Lecture
Notes on C-star-Algebras, arXiv:math-ph/9807030, Definition 3.1.2; Freed, Bordism: old and new,
Definition 25.19.
Catalogue: ht-def-local-trivialization-of-a-vector-bundle. -/
theorem isEmpty_linearEquiv_hilbertFibre_euclidean (n : ℕ) :
    IsEmpty (lp (fun _ : ℕ => ℝ) 2 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  refine ⟨fun φ => ?_⟩
  have : Module.Finite ℝ (lp (fun _ : ℕ => ℝ) 2) := Module.Finite.equiv φ.symm
  exact Module.Finite.not_linearIndependent_of_infinite _
    (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2)).orthonormal.linearIndependent

/-- The standard case given back: over any base `B`, the trivial bundle `ε^n_B` has a global linear
trivialization, with model fibre `ℝⁿ`.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1; Landsman, Lecture
Notes on C-star-Algebras, arXiv:math-ph/9807030, Definition 3.1.2; Freed, Bordism: old and new,
Definition 25.19.
Catalogue: ht-def-local-trivialization-of-a-vector-bundle. -/
theorem isLinear_trivialization_euclideanTrivial (B : Type*) [TopologicalSpace B] (n : ℕ) :
    ∃ e : Trivialization (EuclideanSpace ℝ (Fin n))
        (π (EuclideanSpace ℝ (Fin n)) (EuclideanTrivial B n)),
      e.IsLinear ℝ ∧ e.baseSet = univ ∧ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n :=
  ⟨Trivial.trivialization B _, inferInstance, rfl, finrank_euclideanSpace_fin⟩

end Bundle.TrivializationWidening
