import Canon.QuantumGroup.Woronowicz.Corepresentation.Sanity
import Canon.QuantumGroup.Woronowicz.Sanity
import Canon.StandardForms.CompactQuantumGroup.Corepresentation

/-!
# Tests of irreducible corepresentations

On `ℂ^m` irreducibility is that of the matrix, with examples of dimensions one and two.  The zero
space and a sum of two trivial corepresentations are not irreducible.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactTensorWitnesses CompactMatrixQuantumGroup
open scoped CStarAlgebra

namespace StandardForms.CompactQuantumGroupCorepresentationSanity

open StandardForms.CompactQuantumGroup

variable {A : Type} [CStarAlgebra A] {m : ℕ}

/-- Every operator on `ℂ^m` is that of its matrix. -/
theorem exists_rectOp (S : Vec m →L[ℂ] Vec m) :
    ∃ T : Matrix (Fin m) (Fin m) ℂ, CorepresentationSanity.rectOp T = S :=
  ⟨Matrix.toEuclideanLin.symm S.toLinearMap, ContinuousLinearMap.ext fun x => by
    simp [CorepresentationSanity.rectOp]⟩

/-- The operator of a scalar matrix is the scalar. -/
theorem rectOp_smul_one (c : ℂ) :
    CorepresentationSanity.rectOp (c • 1 : Matrix (Fin m) (Fin m) ℂ) =
      c • (1 : Vec m →L[ℂ] Vec m) :=
  ContinuousLinearMap.ext fun x => by simp [CorepresentationSanity.rectOp]

/-- On `ℂ^m` the notion gives back irreducibility of matrices. -/
theorem isIrreducibleCorepresentation_iff (v : Matrix (Fin m) (Fin m) A) :
    IsIrreducibleCorepresentation (matrixMultiplier v) ↔ IsIrreducibleMatrix v := by
  have hinj : ∀ T T' : Matrix (Fin m) (Fin m) ℂ,
      CorepresentationSanity.rectOp T = CorepresentationSanity.rectOp T' → T = T' :=
    fun T T' h => Matrix.toEuclideanLin.injective
      (LinearMap.toContinuousLinearMap.injective h)
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, fun T hT => ?_⟩
    · subst h0
      exact false_of_nontrivial_of_subsingleton (Vec 0)
    · obtain ⟨c, hc⟩ := h _ ((CorepresentationSanity.isIntertwiner_iff v v T).2 hT)
      exact ⟨c, hinj _ _ (hc.trans (rectOp_smul_one c).symm)⟩
  · rintro ⟨hm, h⟩
    refine ⟨⟨⟨EuclideanSpace.single ⟨0, hm⟩ 1, 0, by simp⟩⟩, fun S hS => ?_⟩
    obtain ⟨T, rfl⟩ := exists_rectOp S
    obtain ⟨c, rfl⟩ := h T ((CorepresentationSanity.isIntertwiner_iff v v T).1 hS)
    exact ⟨c, rectOp_smul_one c⟩

/-- Example: the trivial corepresentation on `ℂ` is irreducible, over any algebra. -/
theorem isIrreducibleCorepresentation_trivial :
    IsIrreducibleCorepresentation (matrixMultiplier (1 : Matrix (Fin 1) (Fin 1) A)) :=
  (isIrreducibleCorepresentation_iff _).2
    ⟨one_pos, fun T _ => ⟨T 0 0, Matrix.ext fun i j => by
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0]⟩⟩

/-- Example: the nontrivial character of the group with two elements is an irreducible unitary
corepresentation. -/
theorem isIrreducibleCorepresentation_character :
    IsUnitaryCorepresentation (FinitePoints.comul WoronowiczSanity.addOp)
        (matrixMultiplier (Matrix.of fun _ _ : Fin 1 => WoronowiczSanity.character)) ∧
      IsIrreducibleCorepresentation
        (matrixMultiplier (Matrix.of fun _ _ : Fin 1 => WoronowiczSanity.character)) :=
  ⟨(CorepresentationSanity.isUnitaryCorepresentation_iff _ _).2
      WoronowiczSanity.isUnitaryCorepMatrix_character,
    (isIrreducibleCorepresentation_iff _).2 (WoronowiczSanity.isIrreducibleMatrix_one_one _)⟩

/-- Example: the two-dimensional representation of the symmetries of the square. -/
theorem isIrreducibleCorepresentation_dihedral :
    IsUnitaryCorepresentation (FinitePoints.comul WoronowiczSanity.dihedralOp)
        (matrixMultiplier WoronowiczSanity.dihedralMatrix) ∧
      IsIrreducibleCorepresentation (matrixMultiplier WoronowiczSanity.dihedralMatrix) :=
  ⟨(CorepresentationSanity.isUnitaryCorepresentation_iff _ _).2
      WoronowiczSanity.isUnitaryCorepMatrix_dihedral,
    (isIrreducibleCorepresentation_iff _).2 WoronowiczSanity.isIrreducibleMatrix_dihedral⟩

/-- Non-example: two copies of the trivial corepresentation. -/
theorem not_isIrreducibleCorepresentation_one :
    ¬IsIrreducibleCorepresentation
      (matrixMultiplier (1 : Matrix (Fin 2) (Fin 2) (Fin 2 → ℂ))) := fun h =>
  WoronowiczSanity.not_isIrreducibleMatrix_one ((isIrreducibleCorepresentation_iff _).1 h)

/-- Non-example: the corepresentation on the zero space. -/
theorem not_isIrreducibleCorepresentation_zero (v : 𝓜(ℂ, compactTensor (Vec 0) A)) :
    ¬IsIrreducibleCorepresentation v := fun h =>
  have := h.1
  false_of_nontrivial_of_subsingleton (Vec 0)

/-- An irreducible corepresentation may have operators that are no scalars; only its
self-intertwiners are scalars. -/
theorem exists_not_isIntertwiner :
    ∃ S : Vec 2 →L[ℂ] Vec 2,
      ¬IsIntertwiner (matrixMultiplier WoronowiczSanity.dihedralMatrix)
        (matrixMultiplier WoronowiczSanity.dihedralMatrix) S := by
  refine ⟨CorepresentationSanity.rectOp !![1, 0; 0, 0], fun hS => ?_⟩
  obtain ⟨c, hc⟩ := WoronowiczSanity.isIrreducibleMatrix_dihedral.2 _
    ((CorepresentationSanity.isIntertwiner_iff _ _ _).1 hS)
  have a := congrFun (congrFun hc 0) 0
  have b := congrFun (congrFun hc 1) 1
  simp at a b
  rw [← a] at b
  exact one_ne_zero b.symm

/-- A self-intertwiner of an irreducible corepresentation commutes with every operator. -/
theorem commute_of_isIntertwiner {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {v : 𝓜(ℂ, compactTensor H A)} (h : IsIrreducibleCorepresentation v)
    {S : H →L[ℂ] H} (hS : IsIntertwiner v v S) (T : H →L[ℂ] H) : Commute S T := by
  obtain ⟨c, rfl⟩ := h.2 S hS
  exact (Commute.one_left T).smul_left c

end StandardForms.CompactQuantumGroupCorepresentationSanity

end
