import Canon.Topology.VectorBundle.Classical.Operations

open Bundle

namespace StablyIsomorphicWidening

/-- Over the real line, the real trivial line bundle `ε¹` is stably isomorphic to itself, by the
identity of `ε¹ ⊕ ε¹`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 5.30; Cohen, Bundles, Manifolds, and
Homotopy, Definition 3.16; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-stable-isomorphism-of-vector-bundles. -/
theorem trivial_one_refl :
    StablyIsomorphic ℝ (EuclideanSpace ℝ (Fin 1)) (TrivialOfRank ℝ ℝ 1)
      (EuclideanSpace ℝ (Fin 1)) (TrivialOfRank ℝ ℝ 1) :=
  ⟨1, ⟨{ fiberEquiv := fun _ => LinearEquiv.refl ℝ _
         continuous_toFun := continuous_id
         continuous_invFun := continuous_id }⟩⟩

/-- Over the real line, `ε¹` and `ε⁰` are not stably isomorphic: a fibre of `ε¹ ⊕ εⁿ` has
dimension `1 + n`, one of `ε⁰ ⊕ εⁿ` has dimension `n`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 5.30; Cohen, Bundles, Manifolds, and
Homotopy, Definition 3.16; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-stable-isomorphism-of-vector-bundles. -/
theorem not_trivial_one_zero :
    ¬ StablyIsomorphic ℝ (EuclideanSpace ℝ (Fin 1)) (TrivialOfRank ℝ ℝ 1)
      (EuclideanSpace ℝ (Fin 0)) (TrivialOfRank ℝ ℝ 0) := by
  rintro ⟨n, ⟨h⟩⟩
  have := (h.fiberEquiv 0).finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin n)) at this
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin] at this
  omega

/-- The usual standing assumption fails at this instance: the base, the real line, is not
compact.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 5.30; Cohen, Bundles, Manifolds, and
Homotopy, Definition 3.16; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-def-stable-isomorphism-of-vector-bundles. -/
theorem not_compactSpace_real : ¬ CompactSpace ℝ :=
  not_compactSpace_iff.2 inferInstance

end StablyIsomorphicWidening
