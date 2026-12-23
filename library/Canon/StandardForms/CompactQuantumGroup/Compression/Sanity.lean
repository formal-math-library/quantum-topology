import Canon.Analysis.CStarAlgebra.CompactTensor.Sanity
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Decomposition.FiniteMultiplier
import Canon.StandardForms.CompactQuantumGroup.Compression
import Canon.StandardForms.CompactQuantumGroup.Corepresentation.Sanity

/-!
# Tests of compressions

The coefficients of a compression are those of `(P ⊗ 1) v (P ⊗ 1)`, there is at most one, the
compression of `S ⊗ 1` is `P S P ⊗ 1`, and an invariant line of a corepresentation carries an
irreducible one while a line that is not invariant may carry no unitary.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup QuantumCorep
  CompactTensorWitnesses
open scoped InnerProductSpace CStarAlgebra

namespace StandardForms.CompactQuantumGroupCompressionSanity

open StandardForms.CompactQuantumGroup

variable {A : Type} [CStarAlgebra A] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- `K(0) ⊗ A` is zero. -/
theorem eq_zero_of_subsingleton [Subsingleton H] (z : compactTensor H A) : z = 0 :=
  Subtype.ext <| (Submodule.mem_bot ℂ).1 <|
    mapsTo_compactSubmodule H A (ContinuousLinearMap.id ℂ _) ⊥ (by simp)
      (fun p q a => by simp [Subsingleton.elim p 0, CStarMinTensor.tmul]) z.2

/-- On a nonzero space the coefficient is the one read with any unit vector. -/
theorem isMatrixCoefficient_iff_coeff {e : H} (he : ‖e‖ = 1) (v : 𝓜(ℂ, compactTensor H A))
    (ξ η : H) (c : A) : IsMatrixCoefficient v ξ η c ↔ c = coeff e v ξ η :=
  ⟨eq_coeff_of_isMatrixCoefficient he, fun h => h ▸ isMatrixCoefficient_coeff he ξ η⟩

/-- The coefficient of `S ⊗ 1` has no other value than `⟪ξ, S η⟫`. -/
theorem isMatrixCoefficient_opMultiplier_iff (S : H →L[ℂ] H) (ξ η : H) (c : A) :
    IsMatrixCoefficient (opMultiplier A S) ξ η c ↔ c = ⟪ξ, S η⟫_ℂ • (1 : A) :=
  ⟨fun h => CorepresentationSanity.isMatrixCoefficient_unique _ _ _ h
      (CorepresentationSanity.isMatrixCoefficient_opMultiplier S ξ η),
    fun h => h ▸ CorepresentationSanity.isMatrixCoefficient_opMultiplier S ξ η⟩

/-- The coefficients of `(P ⊗ 1) v (P ⊗ 1)` are those of `v` at the projected vectors. -/
theorem isMatrixCoefficient_sandwich (v : 𝓜(ℂ, compactTensor H A)) (K : Submodule ℂ H)
    [CompleteSpace K] (ξ η : H) (c : A) :
    IsMatrixCoefficient (opMultiplier A K.starProjection * v * opMultiplier A K.starProjection)
        ξ η c ↔
      IsMatrixCoefficient v (K.starProjection ξ) (K.starProjection η) c := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨fun h => ⟨fun _ => (eq_zero_of_subsingleton _).trans (eq_zero_of_subsingleton _).symm,
        fun _ => h.2 (Subsingleton.elim _ _)⟩,
      fun h => ⟨fun _ => (eq_zero_of_subsingleton _).trans (eq_zero_of_subsingleton _).symm,
        fun _ => h.2 (Subsingleton.elim _ _)⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have h : coeff e (opMultiplier A K.starProjection * v * opMultiplier A K.starProjection) ξ η =
      coeff e v (K.starProjection ξ) (K.starProjection η) := by
    rw [coeff_apply, coeff_apply, DoubleCentralizer.mul_fst, DoubleCentralizer.mul_fst]
    have hval : ∀ Z : compactTensor H A,
        ((opMultiplier A K.starProjection).fst Z : CStarMinTensor (H →L[ℂ] H) A) =
          tmul K.starProjection (1 : A) * (Z : CStarMinTensor (H →L[ℂ] H) A) := fun _ => rfl
    simp only [mul_apply_eq_comp]
    rw [hval, CompactTensorSanity.opMultiplier_fst]
    rw [entry_op_mul _ _ he, (isSelfAdjoint_starProjection K).adjoint_eq]
  rw [isMatrixCoefficient_iff_coeff he, isMatrixCoefficient_iff_coeff he, h]

/-- The compression is `(P ⊗ 1) v (P ⊗ 1)`: the latter's coefficient at any two vectors is that of
the compression at their projections. -/
theorem isCompression_iff_sandwich (v : 𝓜(ℂ, compactTensor H A)) (K : Submodule ℂ H)
    [CompleteSpace K] (w : 𝓜(ℂ, compactTensor K A)) :
    IsCompression v K w ↔ ∀ (ξ η : H) (c : A),
      IsMatrixCoefficient (opMultiplier A K.starProjection * v * opMultiplier A K.starProjection)
          ξ η c ↔
        IsMatrixCoefficient w (K.orthogonalProjectionOnto ξ) (K.orthogonalProjectionOnto η) c := by
  refine ⟨fun h ξ η c => ?_, fun h ξ η c => ?_⟩
  · rw [isMatrixCoefficient_sandwich, h]
    rfl
  · have h' := h ξ η c
    rw [isMatrixCoefficient_sandwich, Submodule.starProjection_eq_self_iff.2 ξ.2,
      Submodule.starProjection_eq_self_iff.2 η.2,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h'
    exact h'.symm

/-- Multipliers with the same coefficients are equal. -/
theorem multiplier_eq_of_coefficients {v w : 𝓜(ℂ, compactTensor H A)}
    (h : ∀ ξ η c, IsMatrixCoefficient v ξ η c → IsMatrixCoefficient w ξ η c) : v = w := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact DoubleCentralizer.ext_fst fun x =>
      (eq_zero_of_subsingleton _).trans (eq_zero_of_subsingleton _).symm
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  refine DoubleCentralizer.ext_fst fun x => Subtype.ext ?_
  refine DFunLike.congr_fun (compactTensor_clm_ext
    (S := (compactSubmodule H A).subtypeL.comp v.fst)
    (T := (compactSubmodule H A).subtypeL.comp w.fst) fun x y a => ?_) x
  change ((v.fst (rankOneTmul x y a) : compactTensor H A) : CStarMinTensor (H →L[ℂ] H) A) =
    (w.fst (rankOneTmul x y a) : compactTensor H A)
  refine congrArg Subtype.val ?_
  rw [rankOneTmul_eq_mul he x y a, DoubleCentralizer.fst_mul_right,
    DoubleCentralizer.fst_mul_right]
  refine congrArg (· * rankOneTmul e y a) (eq_of_entry he fun p q => ?_)
  rw [entry_fst_col he, entry_fst_col he,
    eq_coeff_of_isMatrixCoefficient he (h p x _ (isMatrixCoefficient_coeff he p x))]

/-- A multiplier has at most one compression to a subspace. -/
theorem eq_of_isCompression {v : 𝓜(ℂ, compactTensor H A)} {K : Submodule ℂ H} [CompleteSpace K]
    {w w' : 𝓜(ℂ, compactTensor K A)} (h : IsCompression v K w) (h' : IsCompression v K w') :
    w = w' :=
  multiplier_eq_of_coefficients fun ξ η c hc => (h' ξ η c).2 ((h ξ η c).1 hc)

/-- The compression of `S ⊗ 1` is `P S P ⊗ 1`, on `K`. -/
theorem isCompression_opMultiplier (S : H →L[ℂ] H) (K : Submodule ℂ H) [CompleteSpace K] :
    IsCompression (opMultiplier A S) K
      (opMultiplier A ((K.orthogonalProjectionOnto.comp S).comp K.subtypeL)) := fun ξ η c => by
  rw [isMatrixCoefficient_opMultiplier_iff, isMatrixCoefficient_opMultiplier_iff]
  simp

/-- The phase `i` compresses to the phase `i`, not to its conjugate. -/
theorem isCompression_I :
    IsCompression (opMultiplier ℂ (Complex.I • (1 : Vec 1 →L[ℂ] Vec 1))) ⊤
      (opMultiplier ℂ (Complex.I • (1 : (⊤ : Submodule ℂ (Vec 1)) →L[ℂ] _))) := fun ξ η c => by
  rw [isMatrixCoefficient_opMultiplier_iff, isMatrixCoefficient_opMultiplier_iff]
  simp

/-- On a nonzero space `0 ⊗ 1` is no unitary, over a nonzero algebra. -/
theorem opMultiplier_zero_notMem_unitary [Nontrivial H] [Nontrivial A] :
    opMultiplier A (0 : H →L[ℂ] H) ∉ unitary (𝓜(ℂ, compactTensor H A)) := by
  intro h
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  have hz : (opMultiplier A (0 : H →L[ℂ] H)).fst (rankOneTmul e e 1) = 0 := by
    rw [CompactTensorSanity.opMultiplier_fst]
    exact Subtype.ext (by simp [rankOneTmul, CStarMinTensor.tmul])
  have h1 := congrArg (fun x : compactTensor H A => CStarMinTensor.entry e e e
    (x : CStarMinTensor (H →L[ℂ] H) A)) (star_fst_col_mul (e := e) h e e)
  simp [hz, coe_rankOneTmul, entry_tmul _ _ he, he] at h1

/-- An axis of `ℂ²`. -/
abbrev axis (i : Fin 2) : Submodule ℂ (Vec 2) :=
  Submodule.span ℂ {EuclideanSpace.single i 1}

/-- The first axis is not invariant under the exchange of the two: the compression of that unitary
to it is zero, which is no unitary. -/
theorem isCompression_swap :
    IsCompression (opMultiplier ℂ
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin !![0, 1; 1, 0]) :
          Vec 2 →L[ℂ] Vec 2))
      (Submodule.span ℂ {(EuclideanSpace.single 0 1 : Vec 2)})
      (opMultiplier ℂ (H := Submodule.span ℂ {(EuclideanSpace.single 0 1 : Vec 2)}) 0) := by
  intro ξ η c
  rw [isMatrixCoefficient_opMultiplier_iff, isMatrixCoefficient_opMultiplier_iff]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ξ.2
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 η.2
  have h0 : ⟪(ξ : Vec 2),
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin !![0, 1; 1, 0]) :
        Vec 2 →L[ℂ] Vec 2) η⟫_ℂ = 0 := by
    rw [← ha, ← hb]
    simp [PiLp.inner_apply, Matrix.toLpLin_apply]
  rw [h0]
  simp

/-- That compression is no unitary. -/
theorem notMem_unitary_swap :
    opMultiplier ℂ (H := axis 0) 0 ∉ unitary (𝓜(ℂ, compactTensor (axis 0) ℂ)) :=
  have : Nontrivial (axis 0) :=
    ⟨⟨EuclideanSpace.single 0 1, Submodule.mem_span_singleton_self _⟩, 0, by simp⟩
  opMultiplier_zero_notMem_unitary

/-- The representation of the group with two elements that is trivial on the first axis and the
nontrivial character on the second. -/
def diagMatrix : Matrix (Fin 2) (Fin 2) (Fin 2 → ℂ) :=
  Matrix.diagonal ![1, WoronowiczSanity.character]

/-- The second axis as a space with an orthonormal basis of one vector. -/
theorem exists_basis_axis :
    ∃ b : OrthonormalBasis (Fin 1) ℂ (axis 1), ∀ k, (b k : Vec 2) = EuclideanSpace.single 1 1 := by
  let e : axis 1 := ⟨EuclideanSpace.single 1 1, Submodule.mem_span_singleton_self _⟩
  have ho : Orthonormal ℂ fun _ : Fin 1 => e :=
    ⟨fun _ => by simp [e], fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  refine ⟨OrthonormalBasis.mk ho ?_, fun k => by rw [OrthonormalBasis.coe_mk]⟩
  intro x _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
  rw [Set.range_const, Submodule.mem_span_singleton]
  exact ⟨a, Subtype.ext (by simpa [e] using ha)⟩

/-- Example: the representation `diag(1, χ)` compresses on the second axis to the irreducible
corepresentation `χ`, and not to the trivial one. -/
theorem isCompression_character :
    (∃ w : 𝓜(ℂ, compactTensor (axis 1) (Fin 2 → ℂ)),
      IsCompression (matrixMultiplier diagMatrix) (axis 1) w ∧
      IsUnitaryCorepresentation (FinitePoints.comul WoronowiczSanity.addOp) w ∧
      IsIrreducibleCorepresentation w) ∧
    ¬IsCompression (matrixMultiplier diagMatrix) (axis 1)
      (opMultiplier (Fin 2 → ℂ) (H := axis 1) 1) := by
  obtain ⟨b, hb⟩ := exists_basis_axis
  have hcoef : ∀ k l, IsMatrixCoefficient (matrixMultiplier diagMatrix) (b k : Vec 2) (b l : Vec 2)
      ((Matrix.of fun _ _ : Fin 1 => WoronowiczSanity.character) k l) := fun k l => by
    rw [hb k, hb l]
    simpa [diagMatrix] using
      CorepresentationSanity.isMatrixCoefficient_matrixMultiplier diagMatrix 1 1
  constructor
  · obtain ⟨V, hV, hc, hs⟩ := exists_compression (matrixMultiplier diagMatrix) b hcoef
      WoronowiczSanity.isUnitaryCorepMatrix_character
      (WoronowiczSanity.isIrreducibleMatrix_one_one _)
    exact ⟨V, hc, hV, ⟨⟨b 0, 0, b.orthonormal.ne_zero 0⟩⟩, hs⟩
  · intro h
    have h' := CorepresentationSanity.isMatrixCoefficient_unique _ _ _ (hcoef 0 0)
      ((h (b 0) (b 0) _).1 (CorepresentationSanity.isMatrixCoefficient_opMultiplier 1 _ _))
    have h1 := congrFun h' 1
    simp [WoronowiczSanity.character, hb 0] at h1
    norm_num at h1

end StandardForms.CompactQuantumGroupCompressionSanity

end
