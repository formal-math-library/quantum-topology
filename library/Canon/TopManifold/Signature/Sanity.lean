/-
Tests for the signature of a closed topological manifold.
-/
import Canon.TopManifold.Signature
import Canon.Bordism.IntersectionFormModTorsion.Sanity
import Canon.Manifold.ClosedSignature.Sanity

/-!
# Tests for `AlgebraicTopology.manifoldSignature`

* It is `b⁺ - b⁻` for the form `(a, b) ↦ ⟨a ∪ b, [M]⟩` on `H^{2k}(M; ℝ)`
  (`manifoldSignature_eq_sigPos_sub_sigNeg`), and on integral classes that form is the
  intersection form modulo torsion (`middleIntersectionForm_intCast`).
* On a closed smooth oriented manifold it is `Manifold.signature`, for every fundamental cycle of
  the orientation (`manifoldSignature_eq_signature`).
* Values: the positive and the negative point have `1` and `-1`, the 4-torus `0`, the complex
  projective plane `1` and two of them `2`.
* Reversing the orientation changes the sign (`manifoldSignature_neg`); the zero chain of the
  2-torus orients nothing, so the fundamental cycle is no free parameter.
-/

namespace AlgebraicTopology.ManifoldSignatureTest

open Module TopManifold BordismB BordismB.IntersectionFormModTorsionSanity
open CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff

section Topological

variable {k : ℕ} {M : Type} [TopologicalSpace M] {z : singularChain M (2 * k + 2 * k)}

/-- The signature is `b⁺ - b⁻` of every bilinear form on `H^{2k}(M; ℝ)` with the values
`⟨φ ∪ ψ, z⟩` on cocycles. -/
theorem manifoldSignature_eq_sigPos_sub_sigNeg (hM : IsClosedManifold (2 * k + 2 * k) M)
    (hz : TopManifold.IsFundamentalCycle z)
    (β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M ℝ (2 * k)))
    (hβ : ∀ φ ψ : singularCocyclesB ℝ M ℝ (2 * k),
      β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 ψ.1) z) :
    manifoldSignature hM z hz =
      (sigPos β.toQuadraticMap : ℤ) - (sigNeg β.toQuadraticMap : ℤ) := by
  have h := Manifold.SignatureTest.equivalent_toQuadraticMap_of_empty rfl
    (middleIntersectionForm_mk hz) hβ
  rw [manifoldSignature, h.sigPos_eq, h.sigNeg_eq]

/-- The opposite orientation has the opposite signature. -/
theorem manifoldSignature_neg (hM : IsClosedManifold (2 * k + 2 * k) M)
    (hz : TopManifold.IsFundamentalCycle z) (hz' : TopManifold.IsFundamentalCycle (-z)) :
    manifoldSignature hM (-z) hz' = -manifoldSignature hM z hz := by
  have h : middleIntersectionForm hz' = -middleIntersectionForm hz := by
    refine QuadraticMap.ext fun a => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rw [neg_apply, middleIntersectionForm_mk, middleIntersectionForm_mk, map_neg]
  rw [manifoldSignature, manifoldSignature, h, sigPos_neg, sigNeg_neg, neg_sub]

/-- **The real form extends the integral intersection form**: the class of an integral cocycle,
read with real coefficients, has the value of `TopManifold.IsIntersectionForm` at that class. -/
theorem middleIntersectionForm_intCast {hM : IsClosedManifold (2 * k + 2 * k) M}
    (hz : TopManifold.IsFundamentalCycle z)
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M ℤ (2 * k) ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M ℤ (2 * k)))}
    (hQ : TopManifold.IsIntersectionForm hM z hz Q) (φ : singularCocyclesB ℤ M ℤ (2 * k)) :
    ∃ φ' : relativeCocycles ℝ M ℝ (∅ : Set M) (2 * k),
      (∀ σ, φ'.1 σ = (φ.1 σ : ℝ)) ∧
        middleIntersectionForm hz (Submodule.Quotient.mk φ') =
          (Q (Submodule.Quotient.mk (Submodule.Quotient.mk φ))
            (Submodule.Quotient.mk (Submodule.Quotient.mk φ)) : ℝ) := by
  refine ⟨⟨fun σ => (φ.1 σ : ℝ), ⟨LinearMap.mem_ker.2
    ((singularCochainMap_restrict_eq_zero_iff ℝ).2 fun σ h =>
      absurd (h (stdSimplex.vertex 0)) (Set.notMem_empty _)), ?_⟩⟩, fun σ => rfl, ?_⟩
  · refine mem_singularCocycles.2 (funext fun σ => ?_)
    have h := congrFun (mem_singularCocycles.1 φ.2) σ
    simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Pi.zero_apply] at h ⊢
    exact_mod_cast h
  · rw [middleIntersectionForm_mk, hQ φ φ]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [cochainCup_apply, LinearMap.mul_apply', zsmul_eq_mul, Int.cast_mul, smul_eq_mul]

/-- **The real bilinear form extends the integral intersection form**: on the classes of two
integral cocycles, read with real coefficients, it takes the value of
`TopManifold.IsIntersectionForm` at their classes modulo torsion. -/
theorem middleIntersectionBilin_intCast {hM : IsClosedManifold (2 * k + 2 * k) M}
    (hz : TopManifold.IsFundamentalCycle z)
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M ℤ (2 * k) ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M ℤ (2 * k)))}
    (hQ : TopManifold.IsIntersectionForm hM z hz Q) (φ ψ : singularCocyclesB ℤ M ℤ (2 * k))
    (φ' ψ' : relativeCocycles ℝ M ℝ (∅ : Set M) (2 * k))
    (hφ : ∀ σ, φ'.1 σ = (φ.1 σ : ℝ)) (hψ : ∀ σ, ψ'.1 σ = (ψ.1 σ : ℝ)) :
    middleIntersectionBilin hz (Submodule.Quotient.mk φ') (Submodule.Quotient.mk ψ') =
      (Q (Submodule.Quotient.mk (Submodule.Quotient.mk φ))
        (Submodule.Quotient.mk (Submodule.Quotient.mk ψ)) : ℝ) := by
  rw [middleIntersectionBilin_mk, hQ φ ψ]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [cochainCup_apply, LinearMap.mul_apply', zsmul_eq_mul, Int.cast_mul, smul_eq_mul,
    hφ, hψ]

end Topological

/-- **The smooth case**: for every fundamental cycle of the orientation of a closed smooth
oriented manifold it is `Manifold.signature`. -/
theorem manifoldSignature_eq_signature {k : ℕ} (M : ClosedOrientedManifold (2 * k + 2 * k))
    {z : singularChain M.carrier (2 * k + 2 * k)}
    (hz : Manifold.IsFundamentalCycle M.orientation z) :
    manifoldSignature (isClosedManifold_carrier M) z (isFundamentalCycle_of_smooth M hz) =
      Manifold.signature k M.orientation := by
  obtain ⟨β, hβ⟩ := ClosedOrientedManifold.exists_bilinForm_of_boundary_eq_zero (R := ℝ)
    hz.boundary_eq_zero
  rw [manifoldSignature_eq_sigPos_sub_sigNeg _ _ β hβ,
    Manifold.ClosedSignatureTest.signature_eq_sigPos_sub_sigNeg M β ⟨z, hz, hβ⟩]

/-- Every closed smooth oriented manifold of dimension `4k` has the value of
`Manifold.signature`. -/
theorem exists_manifoldSignature_eq {k : ℕ} (M : ClosedOrientedManifold (2 * k + 2 * k)) :
    ∃ (hM : IsClosedManifold (2 * k + 2 * k) M.carrier)
      (z : singularChain M.carrier (2 * k + 2 * k)) (hz : TopManifold.IsFundamentalCycle z),
      manifoldSignature hM z hz = Manifold.signature k M.orientation :=
  let ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace M.orientation
    finrank_euclideanSpace_fin
  ⟨_, z, _, manifoldSignature_eq_signature M hz⟩

/-- The positive point has signature `1`. -/
theorem manifoldSignature_point
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (z : singularChain (EuclideanSpace ℝ (Fin 0)) (2 * 0 + 2 * 0))
    (hz : Manifold.IsFundamentalCycle (Manifold.Orientation.ofModel (𝓡 0) b.orientation) z) :
    ∀ hM hz', manifoldSignature (k := 0) (M := EuclideanSpace ℝ (Fin 0)) hM z hz' = 1 :=
  fun _ _ => (manifoldSignature_eq_signature (k := 0)
    ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.ofModel (𝓡 0) b.orientation⟩ hz).trans
      (Manifold.ClosedSignatureTest.signature_zero_point b)

/-- The point, with a fundamental cycle, has signature `1`, and with another `-1`. -/
theorem exists_manifoldSignature_point :
    (∃ hM z hz, manifoldSignature (k := 0) (M := EuclideanSpace ℝ (Fin 0)) hM z hz = 1) ∧
      ∃ hM z hz, manifoldSignature (k := 0) (M := EuclideanSpace ℝ (Fin 0)) hM z hz = -1 := by
  have b := finBasis ℝ (EuclideanSpace ℝ (Fin 0))
  obtain ⟨h₁, z₁, hz₁, e₁⟩ := exists_manifoldSignature_eq (k := 0)
    ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.ofModel (𝓡 0) b.orientation⟩
  obtain ⟨h₂, z₂, hz₂, e₂⟩ := exists_manifoldSignature_eq (k := 0)
    ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.ofModel (𝓡 0) (-b.orientation)⟩
  exact ⟨⟨h₁, z₁, hz₁, e₁.trans (Manifold.ClosedSignatureTest.signature_zero_point b)⟩,
    h₂, z₂, hz₂, e₂.trans (Manifold.ClosedSignatureTest.signature_zero_point_neg b)⟩

/-- The one-simplex chain of the point has signature `1`. -/
theorem manifoldSignature_single_point
    (p : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌) :
    ∀ hM hz, manifoldSignature (k := 0) (M := EuclideanSpace ℝ (Fin 0)) hM
      (Finsupp.single p 1) hz = 1 := fun _ hz => by
  refine sigPos_sub_sigNeg_eq_one_of_subsingleton rfl p _ fun φ => ?_
  rw [middleIntersectionForm_mk, Finsupp.linearCombination_single, one_smul]
  exact cochainCup_zero_zero_apply φ.1 φ.1 p

/-- The point with the opposite chain has signature `-1`. -/
theorem manifoldSignature_single_point_neg
    (p : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌) :
    ∀ hM hz, manifoldSignature (k := 0) (M := EuclideanSpace ℝ (Fin 0)) hM
      (-Finsupp.single p 1) hz = -1 := fun hM hz => by
  have hz₁ : TopManifold.IsFundamentalCycle (Finsupp.single p (1 : ℤ)) :=
    isFundamentalCycle_of_smooth ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.ofModel (𝓡 0)
      (finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation⟩
      (Manifold.isFundamentalCycle_single_of_subsingleton _ p)
  rw [manifoldSignature_neg (k := 0) hM hz₁ hz, manifoldSignature_single_point p hM hz₁]

/-- The 4-torus has signature `0`. -/
theorem exists_manifoldSignature_flatTorus_four :
    ∃ hM z hz, manifoldSignature (k := 1) (M := Manifold.FlatTorus 4) hM z hz = 0 := by
  obtain ⟨hM, z, hz, e⟩ := exists_manifoldSignature_eq (k := 1)
    ⟨Manifold.FlatTorus 4, Manifold.FlatTorus.orientation 4⟩
  exact ⟨hM, z, hz, e.trans Manifold.ClosedSignatureTest.signature_flatTorus_four⟩

/-- The complex projective plane has signature `1`. -/
theorem exists_manifoldSignature_projectivePlane :
    ∃ hM z hz, manifoldSignature (k := 1) (M := Kirby.ProjectivePlane) hM z hz = 1 := by
  obtain ⟨hM, z, hz, e⟩ := exists_manifoldSignature_eq (k := 1)
    (⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩ : ClosedOrientedManifold 4)
  exact ⟨hM, z, hz, e.trans Manifold.ClosedSignatureTest.signature_projectivePlane⟩

/-- Two projective planes side by side have signature `2`. -/
theorem exists_manifoldSignature_two_projectivePlanes :
    ∃ hM z hz,
      manifoldSignature (k := 1) (M := Kirby.ProjectivePlane ⊕ Kirby.ProjectivePlane) hM z hz =
        2 := by
  obtain ⟨hM, z, hz, e⟩ := exists_manifoldSignature_eq (k := 1)
    (⟨Kirby.ProjectivePlane ⊕ Kirby.ProjectivePlane,
      Kirby.ProjectivePlane.orientation.sum Kirby.ProjectivePlane.orientation⟩ :
      ClosedOrientedManifold 4)
  exact ⟨hM, z, hz, e.trans Manifold.ClosedSignatureTest.signature_two_projectivePlanes⟩

/-- The zero chain of the torus is no fundamental cycle. -/
theorem not_isFundamentalCycle_zero :
    ¬ TopManifold.IsFundamentalCycle (0 : singularChain flatTorus.carrier (1 + 1)) :=
  not_isFundamentalCycle_zero_flatTorus

end AlgebraicTopology.ManifoldSignatureTest
