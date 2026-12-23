import Canon.Subfactor.ComplexConjugate
import Canon.Subfactor.Conjugacy.Sanity
import Canon.Subfactor.Factor
import Canon.Lemmas.Subfactor.ComplexConjugate
import Canon.VonNeumann.Hyperfinite.Sanity
import Canon.Subfactor.FactorPrincipalGraph.Sanity
import Canon.Lemmas.VonNeumann.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the complex conjugate of a von Neumann algebra

* The conjugate space: its inner product is the complex conjugate of the one of `H`.
* The complex conjugate carries the conjugate scalars: on the plane `I` times an operator becomes
  `-I` times it, and the matrix coefficients are the complex conjugate ones.
* The identification of operators is conjugate-linear, commutes with adjoints and keeps norms.
* The complex conjugate has the image operators as elements, keeps inclusions, commutants and the
  factor property, sends all operators to all operators and scalars to scalars.
* The complex conjugate of a hyperfinite factor of type II₁ is one, and that of a hyperfinite
  subfactor of index two is a subfactor of index two with the same principal graph.
* The complex conjugate of the complex conjugate is conjugate to the inclusion one started with.
-/

namespace VonNeumannAlgebra

universe u

namespace ComplexConjugateSanity

open ContinuousLinearMap Subfactor
open scoped ComplexConjugate

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The inner product of the conjugate space is the complex conjugate of the original one. -/
theorem inner_conjugateSpace (x y : H) :
    inner ℂ (ConjugateSpace.toConj x) (ConjugateSpace.toConj y) = conj (inner ℂ x y) :=
  (inner_conj_symm y x).symm

omit [CompleteSpace H] in
/-- Passing to the conjugate space is conjugate-linear. -/
theorem conjugateSpaceEquiv_smul (c : ℂ) (T : H →L[ℂ] H) :
    conjugateSpaceEquiv H (c • T) = conj c • conjugateSpaceEquiv H T := by
  ext x
  change c • T (ConjugateSpace.toConj.symm x) = conj (conj c) • T (ConjugateSpace.toConj.symm x)
  rw [Complex.conj_conj]

omit [CompleteSpace H] in
/-- Multiplication by `I` becomes multiplication by `-I`, and not by `I` on a nonzero space. -/
theorem conjugateSpaceEquiv_I [Nontrivial H] :
    conjugateSpaceEquiv H (Complex.I • 1) = -Complex.I • 1 ∧
      conjugateSpaceEquiv H (Complex.I • 1) ≠ Complex.I • 1 := by
  have h : conjugateSpaceEquiv H (Complex.I • 1) = -Complex.I • 1 := by
    rw [conjugateSpaceEquiv_smul, map_one, Complex.conj_I]
  refine ⟨h, fun h' => ?_⟩
  have h'' : conjugateSpaceEquiv H ((Complex.I + Complex.I) • 1) = conjugateSpaceEquiv H 0 := by
    rw [add_smul, map_add, map_zero]
    nth_rewrite 1 [h']
    rw [h]
    exact (add_smul _ _ _).symm.trans ((congrArg (fun c => c • _) (add_neg_cancel _)).trans
      (zero_smul ℂ (1 : ConjugateSpace H →L[ℂ] ConjugateSpace H)))
  have h''' := (conjugateSpaceEquiv H).injective h''
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have := congrArg (fun T : H →L[ℂ] H => T x) h'''
  simp [← two_mul, hx] at this

omit [CompleteSpace H] in
/-- The norm is kept. -/
theorem norm_conjugateSpaceEquiv (T : H →L[ℂ] H) : ‖conjugateSpaceEquiv H T‖ = ‖T‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (fun x =>
      (T.le_opNorm (ConjugateSpace.toConj.symm x) :)))
    (ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) (fun x =>
      ((conjugateSpaceEquiv H T).le_opNorm (ConjugateSpace.toConj x) :)))

/-- The adjoint is kept. -/
theorem adjoint_conjugateSpaceEquiv (T : H →L[ℂ] H) :
    adjoint (conjugateSpaceEquiv H T) = conjugateSpaceEquiv H (adjoint T) :=
  conjugateSpaceEquiv_star T

/-- The elements of the complex conjugate are the images of the elements of `M`. -/
theorem mem_complexConjugate_iff (M : VonNeumannAlgebra H) (T : H →L[ℂ] H) :
    conjugateSpaceEquiv H T ∈ M.complexConjugate ↔ T ∈ M :=
  (conjugateSpaceEquiv H).injective.mem_set_image

/-- Inclusions are kept and reflected. -/
theorem complexConjugate_le_iff (N M : VonNeumannAlgebra H) :
    N.complexConjugate ≤ M.complexConjugate ↔ N ≤ M := by
  refine ⟨fun h T hT => ?_, fun h => ?_⟩
  · exact (mem_complexConjugate_iff M T).1 (h ((mem_complexConjugate_iff N T).2 hT))
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, h ha, rfl⟩

/-- Different algebras have different complex conjugates. -/
theorem complexConjugate_injective :
    Function.Injective (complexConjugate : VonNeumannAlgebra H → _) := fun N M h =>
  le_antisymm ((complexConjugate_le_iff N M).1 h.le) ((complexConjugate_le_iff M N).1 h.ge)

/-- The commutant of the complex conjugate is the complex conjugate of the commutant. -/
theorem commutant_complexConjugate (M : VonNeumannAlgebra H) :
    M.complexConjugate.commutant = M.commutant.complexConjugate := by
  refine SetLike.ext fun S => ?_
  obtain ⟨T, rfl⟩ := (conjugateSpaceEquiv H).surjective S
  rw [mem_complexConjugate_iff, mem_commutant_iff, mem_commutant_iff]
  refine ⟨fun h g hg => ?_, fun h => ?_⟩
  · exact (conjugateSpaceEquiv H).injective
      (by simpa using h _ ((mem_complexConjugate_iff M g).2 hg))
  · rintro _ ⟨g, hg, rfl⟩
    rw [← map_mul, ← map_mul, h g hg]

/-- All operators go to all operators, and scalars to scalars. -/
theorem complexConjugate_allOperators_scalarOperators :
    (allOperators H).complexConjugate = allOperators (ConjugateSpace H) ∧
      (scalarOperators H).complexConjugate = scalarOperators (ConjugateSpace H) := by
  have h : (allOperators H).complexConjugate = allOperators (ConjugateSpace H) := by
    refine SetLike.ext fun S => ?_
    obtain ⟨T, rfl⟩ := (conjugateSpaceEquiv H).surjective S
    simp [mem_complexConjugate_iff]
  exact ⟨h, by rw [scalarOperators, ← commutant_complexConjugate, h]; rfl⟩

/-- On the plane every operator gives an element of the complex conjugate of all operators. -/
theorem complexConjugate_allOperators_plane :
    ∀ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      conjugateSpaceEquiv (EuclideanSpace ℂ (Fin 2)) T ∈
        (allOperators (EuclideanSpace ℂ (Fin 2))).complexConjugate :=
  fun T => (mem_complexConjugate_iff _ T).2 (mem_allOperators T)

/-- With an operator `T` of `M`, the complex conjugate has all multiples of the image of `T`, and
the image of `c • T` is `conj c` times the image of `T`. -/
theorem complexConjugate_smul (M : VonNeumannAlgebra H) {T : H →L[ℂ] H} (hT : T ∈ M) (c : ℂ) :
    conj c • conjugateSpaceEquiv H T ∈ M.complexConjugate ∧
      conjugateSpaceEquiv H (c • T) = conj c • conjugateSpaceEquiv H T := by
  refine ⟨?_, conjugateSpaceEquiv_smul c T⟩
  rw [← conjugateSpaceEquiv_smul]
  exact (mem_complexConjugate_iff M _).2 (M.toStarSubalgebra.toSubalgebra.smul_mem hT c)

/-- The matrix coefficients of an element of the complex conjugate are the complex conjugates of
those of an element of `M`. -/
theorem complexConjugate_matrixCoefficient (M : VonNeumannAlgebra H) :
    ∀ S ∈ M.complexConjugate, ∃ T ∈ M, ∀ x y : H,
      inner ℂ (ConjugateSpace.toConj x) (S (ConjugateSpace.toConj y)) = conj (inner ℂ x (T y)) := by
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨T, hT, fun x y => (inner_conj_symm (T y) x).symm⟩

/-- In the complex conjugate of all operators of the plane, `I` times the identity of the plane
becomes `-I` times the identity, which is not `I` times it. -/
theorem complexConjugate_I_plane :
    conjugateSpaceEquiv (EuclideanSpace ℂ (Fin 2)) (Complex.I • 1) ∈
        (allOperators (EuclideanSpace ℂ (Fin 2))).complexConjugate ∧
      conjugateSpaceEquiv (EuclideanSpace ℂ (Fin 2)) (Complex.I • 1) = -Complex.I • 1 ∧
      conjugateSpaceEquiv (EuclideanSpace ℂ (Fin 2)) (Complex.I • 1) ≠ Complex.I • 1 :=
  ⟨complexConjugate_allOperators_plane _, conjugateSpaceEquiv_I⟩

/-- The complex conjugate is a factor exactly when the algebra is one. -/
theorem isFactorB_complexConjugate_iff (M : VonNeumannAlgebra H) :
    M.complexConjugate.IsFactorB ↔ M.IsFactorB := by
  refine ⟨fun h z hz hz' => ?_, fun h z hz hz' => ?_⟩
  · obtain ⟨c, hc⟩ := h _ ((mem_complexConjugate_iff M z).2 hz)
      (by rw [commutant_complexConjugate]; exact (mem_complexConjugate_iff _ z).2 hz')
    refine ⟨conj c, (conjugateSpaceEquiv H).injective ?_⟩
    rw [hc, conjugateSpaceEquiv_smul, map_one, Complex.conj_conj]
  · obtain ⟨T, rfl⟩ := (conjugateSpaceEquiv H).surjective z
    rw [mem_complexConjugate_iff] at hz
    rw [commutant_complexConjugate, mem_complexConjugate_iff] at hz'
    obtain ⟨c, rfl⟩ := h T hz hz'
    exact ⟨conj c, by rw [conjugateSpaceEquiv_smul, map_one]⟩

/-- A real example: some hyperfinite factor of type II₁ has as complex conjugate again a
hyperfinite factor of type II₁. -/
theorem exists_complexConjugate_isIIOneFactor :
    ∃ M : VonNeumannAlgebra (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)),
      M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧ M.complexConjugate.IsIIOneFactor ∧
        M.complexConjugate.IsHyperfiniteB :=
  ⟨_, GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm,
    isHyperfinite_groupVN_finitaryPerm,
    GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm.complexConjugate,
    isHyperfinite_groupVN_finitaryPerm.complexConjugate⟩

/-- The complex conjugate of a hyperfinite subfactor of index two is a hyperfinite subfactor of
index two with the same principal graph. -/
theorem exists_complexConjugate_subfactor :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (Γ : PointedGraph (Fin 3)),
      M.IsHyperfiniteB ∧ jonesIndex N M = 2 ∧ N.IsPrincipalGraph M Γ ∧
        M.complexConjugate.IsHyperfiniteB ∧
        jonesIndex N.complexConjugate M.complexConjugate = 2 ∧
        N.complexConjugate.IsPrincipalGraph M.complexConjugate Γ := by
  obtain ⟨H, i1, i2, i3, N, M, hyp, hidx, h⟩ :=
    FactorPrincipalGraphSanity.exists_isHyperfinite_isPrincipalGraph_line
  exact ⟨H, i1, i2, i3, N, M, _, hyp, hidx, h, hyp.complexConjugate,
    (jonesIndex_complexConjugate N M).trans hidx, h.complexConjugate⟩

/-- The complex conjugate of the complex conjugate of an inclusion is conjugate to it. -/
theorem areConjugate_complexConjugate_complexConjugate (N M : VonNeumannAlgebra H) :
    AreConjugate N M N.complexConjugate.complexConjugate M.complexConjugate.complexConjugate := by
  let φ : (H →L[ℂ] H) ≃+* _ :=
    (conjugateSpaceEquiv H).trans (conjugateSpaceEquiv (ConjugateSpace H))
  have hmem : ∀ (A : VonNeumannAlgebra H) (T : H →L[ℂ] H),
      φ T ∈ A.complexConjugate.complexConjugate ↔ T ∈ A := fun A T =>
    (mem_complexConjugate_iff _ _).trans (mem_complexConjugate_iff A T)
  let θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] M.complexConjugate.complexConjugate.toStarSubalgebra :=
    { toFun := fun x => ⟨φ x, (hmem M x).2 x.2⟩
      invFun := fun y => ⟨φ.symm y, (hmem M _).1 (by rw [φ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul φ x.1 y.1)
      map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1)
      map_star' := fun x => Subtype.ext <| by
        change conjugateSpaceEquiv _ (conjugateSpaceEquiv H (star x.1)) =
          star (conjugateSpaceEquiv _ (conjugateSpaceEquiv H x.1))
        rw [conjugateSpaceEquiv_star, conjugateSpaceEquiv_star]
      map_smul' := fun c x => Subtype.ext <| by
        change conjugateSpaceEquiv _ (conjugateSpaceEquiv H (c • x.1)) =
          c • conjugateSpaceEquiv _ (conjugateSpaceEquiv H x.1)
        rw [conjugateSpaceEquiv_smul, conjugateSpaceEquiv_smul, Complex.conj_conj] }
  exact ⟨θ, fun x => hmem N x⟩

end ComplexConjugateSanity

end VonNeumannAlgebra
