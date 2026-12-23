/-
Tests for the spatial tensor product.
-/
import Canon.VonNeumann.SpatialTensor
import Canon.Lemmas.VonNeumann.SpatialTensor.Algebra
import Canon.Lemmas.VonNeumann.SpatialTensor.Assoc
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation
import Canon.Lemmas.VonNeumann.AllOperators
import Canon.Lemmas.Subfactor.ConditionalExpectation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the spatial tensor product

* On pure tensors the inner product is multiplicative, and the tensors of the members of two
  orthonormal families are orthonormal.
* All operators tensor all operators are all operators; scalars tensor scalars are the scalars.
* Scalars tensor all operators do not contain the `x ⊗ 1` of a non-scalar `x`.
* The product is symmetric and associative, with the scalars as unit, and monotone; its commutant is
  the product of the commutants.
-/

noncomputable section

namespace VonNeumannAlgebra.SpatialTensorTests

universe u v

open HilbertTensor
open scoped InnerProductSpace

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
/-- The inner product of pure tensors is the product of the inner products. -/
theorem inner_pure (x x' : H) (y y' : K) :
    ⟪tensorVector x y, tensorVector x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ :=
  inner_tensorVector x x' y y'

omit [CompleteSpace H] [CompleteSpace K] in
/-- The tensors of two orthonormal families are orthonormal. -/
theorem orthonormal_pure {ι κ : Type*} {e : ι → H} {f : κ → K} (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) : Orthonormal ℂ fun p : ι × κ => tensorVector (e p.1) (f p.2) := by
  classical
  refine orthonormal_iff_ite.2 fun p q => ?_
  rw [inner_tensorVector, orthonormal_iff_ite.1 he, orthonormal_iff_ite.1 hf]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2]

/-- The product of the two amplified elements is `x ξ ⊗ y η` on `ξ ⊗ η`, in either order. -/
theorem leftFactor_mul_rightFactor {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (x : M.toStarSubalgebra) (y : N.toStarSubalgebra) (ξ : H) (η : K) :
    (leftFactor N x * rightFactor M y).1 (tensorVector ξ η) =
        tensorVector (x.1 ξ) (y.1 η) ∧
      leftFactor N x * rightFactor M y = rightFactor M y * leftFactor N x := by
  have h1 : ∀ (a : H →L[ℂ] H) (b : K →L[ℂ] K) v w,
      (leftAmp a * rightAmp b : HilbertTensor H K →L[ℂ] _) (tensorVector v w) =
        tensorVector (a v) (b w) := fun a b v w => by simp
  refine ⟨h1 x.1 y.1 ξ η, Subtype.ext (HilbertTensor.ext fun v w => ?_)⟩
  show (leftAmp x.1 : HilbertTensor H K →L[ℂ] _) (rightAmp y.1 (tensorVector v w)) =
    rightAmp y.1 (leftAmp x.1 (tensorVector v w))
  simp

/-- The amplification respects the adjoint. -/
theorem leftFactor_star {M : VonNeumannAlgebra H} (N : VonNeumannAlgebra K)
    (x : M.toStarSubalgebra) : leftFactor N (star x) = star (leftFactor N x) := by
  refine Subtype.ext ?_
  show leftAmp (star x.1) = star (leftAmp x.1)
  rw [leftAmp_eq_map, leftAmp_eq_map, star_map, star_one]

/-- A real example: the matrix algebras of two and three dimensions give all operators of their
tensor product. -/
theorem spatialTensor_matrix :
    spatialTensor (allOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 3))) =
      allOperators (HilbertTensor (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 3))) :=
  spatialTensor_allOperators

/-- Scalars tensor scalars are the scalars. -/
theorem spatialTensor_scalarOperators :
    spatialTensor (scalarOperators H) (scalarOperators K) = scalarOperators (HilbertTensor H K) := by
  refine le_antisymm (spatialTensor_le fun x hx y hy => ?_) ?_
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
    obtain ⟨d, rfl⟩ := mem_scalarOperators.1 hy
    exact mem_scalarOperators.2 ⟨c * d, by
      rw [map_smul_left, map_smul_right, HilbertTensor.map_one, smul_smul]⟩
  · intro T hT
    obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hT
    exact Subfactor.smul_mem_vonNeumann _ c (one_mem _)

/-- Scalars tensor all operators leave out `p ⊗ 1` for a matrix unit `p`. -/
theorem leftAmp_rankOne_notMem :
    (leftAmp (InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))) :
      HilbertTensor (EuclideanSpace ℂ (Fin 2)) ℂ →L[ℂ] HilbertTensor (EuclideanSpace ℂ (Fin 2)) ℂ)
      ∉ spatialTensor (scalarOperators (EuclideanSpace ℂ (Fin 2))) (allOperators ℂ) := fun h => by
  set a : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  set b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hc := map_mem_commutant_spatialTensor (M := scalarOperators (EuclideanSpace ℂ (Fin 2)))
    (N := allOperators ℂ)
    (a := InnerProductSpace.rankOne ℂ b a)
    (by rw [commutant_scalarOperators]; exact mem_allOperators _)
    (b := (1 : ℂ →L[ℂ] ℂ)) (one_mem _)
  have h1 := congrArg (fun T : HilbertTensor (EuclideanSpace ℂ (Fin 2)) ℂ →L[ℂ]
      HilbertTensor (EuclideanSpace ℂ (Fin 2)) ℂ => ⟪tensorVector a 1, T (tensorVector a 1)⟫_ℂ)
    (mem_commutant_iff.1 hc _ h)
  simp [a, b, EuclideanSpace.inner_single_left] at h1

/-- Symmetry: the exchange of the factors carries `M ⊗̄ N` to `N ⊗̄ M`. -/
theorem swap_mem_iff {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {T : HilbertTensor H K →L[ℂ] HilbertTensor H K} :
    (comm H K).conjStarAlgEquiv T ∈ spatialTensor N M ↔ T ∈ spatialTensor M N :=
  mem_spatialTensor_swap_iff

/-- The product is monotone. -/
theorem le_allOperators_tensor (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    spatialTensor M N ≤ spatialTensor M (allOperators K) :=
  spatialTensor_mono le_rfl (le_allOperators N)

/-- The product of the commutants commutes with the product. -/
theorem commutant_tensor_le (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    spatialTensor M.commutant N.commutant ≤ (spatialTensor M N).commutant :=
  spatialTensor_commutant_le M N

/-- **The commutation theorem**: the commutant of the product is the product of the commutants. -/
theorem commutant_spatialTensor (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    (spatialTensor M N).commutant = spatialTensor M.commutant N.commutant :=
  VonNeumannAlgebra.commutant_spatialTensor M N

/-- The unit: with scalars as second factor every element of the product is some `x ⊗ 1`. -/
theorem mem_spatialTensor_scalarOperators_iff {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {M : VonNeumannAlgebra H}
    {T : HilbertTensor H K →L[ℂ] HilbertTensor H K} :
    T ∈ spatialTensor M (scalarOperators K) ↔ ∃ x ∈ M, leftAmp x = T := by
  refine ⟨fun h => ?_, fun ⟨x, hx, h⟩ => h ▸ leftAmp_mem_spatialTensor hx⟩
  have hK : IsScalar (scalarOperators K) := fun x =>
    (mem_scalarOperators.1 x.2).imp fun c hc => Subtype.ext hc
  obtain ⟨x, hx⟩ := surjective_leftFactorHom hK ⟨T, h⟩
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- Associativity: an isomorphism moves the brackets and keeps the three factors. -/
theorem exists_assoc {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] (M : VonNeumannAlgebra H)
    (N : VonNeumannAlgebra K) (R : VonNeumannAlgebra L) :
    ∃ Φ : NormalStarAlgHom (spatialTensor (spatialTensor M N) R)
        (spatialTensor M (spatialTensor N R)), Function.Bijective Φ.toStarAlgHom ∧
      (∀ x, Φ (leftFactor R (leftFactor N x)) = leftFactor (spatialTensor N R) x) ∧
      (∀ y, Φ (leftFactor R (rightFactor M y)) = rightFactor M (leftFactor R y)) ∧
      ∀ z, Φ (rightFactor (spatialTensor M N) z) = rightFactor M (rightFactor N z) :=
  exists_spatialTensor_assoc M N R

end VonNeumannAlgebra.SpatialTensorTests

end
