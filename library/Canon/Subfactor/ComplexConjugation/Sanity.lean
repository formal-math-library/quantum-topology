import Canon.Subfactor.ComplexConjugation
import Canon.Subfactor.Conjugacy.Sanity
import Canon.Lemmas.Subfactor.ComplexConjugation
import Canon.Lemmas.VonNeumann.Basic
import Canon.Subfactor.FactorPrincipalGraph.Sanity
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for complex conjugate inclusions

* Every inclusion has a complex conjugate, on the conjugate Hilbert space; a subfactor of index `2`
  has one which is again a subfactor of index `2` with the same principal graph.
* The identity of a nonzero algebra is no complex conjugation: `I` has to go to `-I`.
* The relation is symmetric, two complex conjugations compose to a conjugacy, and so the complex
  conjugates of one inclusion are all conjugate to each other.
* The scalars in all operators are no complex conjugate of all operators in themselves.
-/

namespace Subfactor

universe u v w

open scoped ComplexConjugate

open VonNeumannAlgebra ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The operators of `M`, seen on the conjugate Hilbert space, give a complex conjugate. -/
theorem isComplexConjugateVia_complexConjugate {N M : VonNeumannAlgebra H} (hNM : N ≤ M) :
    ∃ θ : M.toStarSubalgebra ≃+* M.complexConjugate.toStarSubalgebra,
      IsComplexConjugateVia N M N.complexConjugate M.complexConjugate θ :=
  ⟨_, isComplexConjugateVia_complexConjugateEquiv hNM⟩

/-- A subfactor of index `2` of a hyperfinite factor has a complex conjugate, again such a
subfactor, with the same principal graph. -/
theorem exists_isComplexConjugateVia_subfactor :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra H) (P Q : VonNeumannAlgebra K)
      (θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra) (Γ : PointedGraph (Fin 3)),
      IsComplexConjugateVia N M P Q θ ∧ N.IsPrincipalGraph M Γ ∧ P.IsPrincipalGraph Q Γ ∧
        Q.IsHyperfiniteB ∧ jonesIndex N M = 2 ∧ jonesIndex P Q = 2 := by
  obtain ⟨H, i1, i2, i3, N, M, hyp, hidx, h⟩ :=
    FactorPrincipalGraphSanity.exists_isHyperfinite_isPrincipalGraph_line
  obtain ⟨θ, hθ⟩ := isComplexConjugateVia_complexConjugate h.2.2.1
  exact ⟨H, i1, i2, i3, ConjugateSpace H, inferInstance, inferInstance, inferInstance, N, M,
    N.complexConjugate, M.complexConjugate, θ, _, hθ, h, h.complexConjugate,
    hyp.complexConjugate, hidx, (jonesIndex_complexConjugate N M).trans hidx⟩

/-- A complex conjugation sends the scalar `I` to `-I`. -/
theorem IsComplexConjugateVia.apply_I {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra} (h : IsComplexConjugateVia N M P Q θ) :
    θ (Complex.I • 1) = -Complex.I • 1 := by
  rw [h.2.2.2.1, map_one, Complex.conj_I]

/-- A complex conjugation keeps positive elements positive in the algebraic sense. -/
theorem IsComplexConjugateVia.map_star_mul_self {N M : VonNeumannAlgebra H}
    {P Q : VonNeumannAlgebra K} {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra}
    (h : IsComplexConjugateVia N M P Q θ) (x : M.toStarSubalgebra) :
    θ (star x * x) = star (θ x) * θ x := by
  rw [map_mul, h.2.2.1]

/-- The identity of the operators of the line is no complex conjugation. -/
theorem not_isComplexConjugateVia_refl_line :
    ¬ IsComplexConjugateVia (allOperators (EuclideanSpace ℂ (Fin 1)))
      (allOperators (EuclideanSpace ℂ (Fin 1))) (allOperators (EuclideanSpace ℂ (Fin 1)))
      (allOperators (EuclideanSpace ℂ (Fin 1))) (RingEquiv.refl _) := by
  intro h
  have h' := h.apply_I
  rw [RingEquiv.refl_apply] at h'
  have h1 := congrArg (fun T : (allOperators (EuclideanSpace ℂ (Fin 1))).toStarSubalgebra =>
    T.1 (EuclideanSpace.single 0 1) 0) h'
  simp [Complex.ext_iff] at h1
  norm_num at h1

/-- The relation is symmetric. -/
theorem IsComplexConjugateVia.symm {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
    {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra} (h : IsComplexConjugateVia N M P Q θ) :
    IsComplexConjugateVia P Q N M θ.symm := by
  obtain ⟨hNM, hPQ, hstar, hsmul, hmem⟩ := h
  refine ⟨hPQ, hNM, fun x => θ.injective ?_, fun c x => θ.injective ?_, fun y => ?_⟩
  · rw [hstar, θ.apply_symm_apply, θ.apply_symm_apply]
  · rw [hsmul, θ.apply_symm_apply, θ.apply_symm_apply, Complex.conj_conj]
  · rw [← hmem, θ.apply_symm_apply]

/-- Two complex conjugations compose to a conjugacy. -/
theorem IsComplexConjugateVia.areConjugate {N M : VonNeumannAlgebra H}
    {P Q : VonNeumannAlgebra K} {A B : VonNeumannAlgebra L}
    {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra}
    {θ' : Q.toStarSubalgebra ≃+* B.toStarSubalgebra} (h : IsComplexConjugateVia N M P Q θ)
    (h' : IsComplexConjugateVia P Q A B θ') : AreConjugate N M A B := by
  let ψ : M.toStarSubalgebra ≃⋆ₐ[ℂ] B.toStarSubalgebra :=
    { θ.trans θ' with
      map_star' := fun x => show θ' (θ (star x)) = star (θ' (θ x)) by rw [h.2.2.1, h'.2.2.1]
      map_smul' := fun c x => show θ' (θ (c • x)) = c • θ' (θ x) by
        rw [h.2.2.2.1, h'.2.2.2.1, Complex.conj_conj] }
  exact ⟨ψ, fun x => (h'.2.2.2.2 (θ x)).trans (h.2.2.2.2 x)⟩

/-- Any two complex conjugates of an inclusion are conjugate. -/
theorem IsComplexConjugateVia.areConjugate_of_same {N M : VonNeumannAlgebra H}
    {P Q : VonNeumannAlgebra K} {A B : VonNeumannAlgebra L}
    {θ : M.toStarSubalgebra ≃+* Q.toStarSubalgebra}
    {θ' : M.toStarSubalgebra ≃+* B.toStarSubalgebra} (h : IsComplexConjugateVia N M P Q θ)
    (h' : IsComplexConjugateVia N M A B θ') : AreConjugate P Q A B :=
  h.symm.areConjugate h'

/-- The scalars in all operators of the plane have no complex conjugate that is all operators of
the conjugate plane in themselves. -/
theorem not_exists_isComplexConjugateVia_scalarOperators :
    ¬ ∃ θ : (allOperators (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra ≃+*
        (allOperators (EuclideanSpace ℂ (Fin 2))).complexConjugate.toStarSubalgebra,
      IsComplexConjugateVia (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))).complexConjugate
        (allOperators (EuclideanSpace ℂ (Fin 2))).complexConjugate θ := by
  rintro ⟨θ, -, -, -, -, hmem⟩
  let p : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    innerSL ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) |>.smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  obtain ⟨c, hc⟩ := (mem_scalarOperators (H := EuclideanSpace ℂ (Fin 2))).1
    ((hmem ⟨p, mem_allOperators p⟩).1 (θ _).2)
  change p = c • 1 at hc
  have h0 := congrArg (fun T => T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0) hc
  have h1 := congrArg (fun T => T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1) hc
  simp [p, EuclideanSpace.inner_single_left] at h0 h1
  rw [← h1] at h0
  simp at h0

/-- The scalars in all operators of the plane have a complex conjugate: the scalars in all
operators of the conjugate plane. -/
theorem exists_isComplexConjugateVia_scalarOperators :
    ∃ θ : (allOperators (EuclideanSpace ℂ (Fin 2))).toStarSubalgebra ≃+*
        (allOperators (EuclideanSpace ℂ (Fin 2))).complexConjugate.toStarSubalgebra,
      IsComplexConjugateVia (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2)))
        (scalarOperators (EuclideanSpace ℂ (Fin 2))).complexConjugate
        (allOperators (EuclideanSpace ℂ (Fin 2))).complexConjugate θ :=
  isComplexConjugateVia_complexConjugate fun x _ => mem_allOperators x

end Subfactor
