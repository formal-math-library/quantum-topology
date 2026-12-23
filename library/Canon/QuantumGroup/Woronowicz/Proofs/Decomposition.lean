import Canon.Lemmas.QuantumGroup.Corep.Averaging
import Canon.Lemmas.QuantumGroup.Corep.InvariantSubspace
import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.Lemmas.QuantumGroup.Haar.Existence
import Canon.QuantumGroup.Woronowicz.Statements

/-!
# Decomposition of unitary corepresentations

Every unitary corepresentation of a compact matrix quantum group on a Hilbert space is an orthogonal
sum of finite-dimensional irreducible ones.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor QuantumHaar QuantumCorep
open scoped InnerProductSpace

universe u

namespace CompactMatrixQuantumGroup

/-- Every unitary corepresentation of a compact matrix quantum group is an orthogonal direct sum of
finite-dimensional irreducible unitary corepresentations.

Route: the source gives no proof and refers to Woronowicz. As there, the existence of the Haar state
(`QuantumHaar.exists_haar`) comes first; averaging rank-one operators with it gives compact
self-adjoint self-intertwiners that move every nonzero vector
(`QuantumCorep.exists_compact_intertwiner`; a zero algebra has all operators as intertwiners); their
eigenspaces give minimal invariant subspaces and Zorn's lemma an orthogonal family of these with
dense span
(`QuantumCorep.exists_orthogonal_family`), each carrying an irreducible unitary corepresentation
matrix (`QuantumCorep.coeffMatrix_mem_unitary`, `QuantumCorep.comul_coeff`,
`QuantumCorep.exists_eq_smul_one_of_commute`). -/
theorem exists_irreducible_decomposition_proved {A : Type u} [CStarAlgebra A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : Subsingleton A ∨ IsCompactMatrixQuantumGroup Δ u) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (v : 𝓜(ℂ, compactTensor H A))
    (hv : IsUnitaryCorepresentation Δ v) :
    ∃ (ι : Type u) (K : ι → Submodule ℂ H),
      Pairwise (fun i j => K i ⟂ K j) ∧ (⨆ i, K i).topologicalClosure = ⊤ ∧
      ∀ i, K i ≠ ⊥ ∧ ∃ _ : FiniteDimensional ℂ (K i),
        IsIntertwiner v v (K i).starProjection ∧
        ∃ (m : ℕ) (b : OrthonormalBasis (Fin m) ℂ (K i)) (w : Matrix (Fin m) (Fin m) A),
          (∀ k l, IsMatrixCoefficient v (b k : H) (b l : H) (w k l)) ∧
          IsUnitaryCorepMatrix Δ w ∧ IsIrreducibleMatrix w := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨PEmpty, PEmpty.elim, fun i => i.elim, Subsingleton.elim _ _, fun i => i.elim⟩
  obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
  set c := coeff e v
  have hT : ∀ ξ : H, ξ ≠ 0 → ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ IsCompactOperator T ∧
      Intertwines c T ∧ ⟪ξ, T ξ⟫_ℂ ≠ 0 := by
    intro ξ hξ
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact ⟨rankOne ℂ ξ ξ, star_rankOne H ξ ξ, isCompactOperator_rankOne ξ ξ,
        fun p q => Subsingleton.elim _ _, by simp [inner_smul_right, hξ]⟩
    replace hu := hu.resolve_left fun h => false_of_nontrivial_of_subsingleton A
    have hbar : IsUnit (u.map star) := by
      have h := hu.isUnit_transpose.star
      rwa [show star u.transpose = u.map star from Matrix.ext fun _ _ => rfl] at h
    obtain ⟨h, hh, -, hl⟩ := exists_haar (dense_coeffSpan hu.comul_apply hu.dense_adjoin)
      (dense_span_inl_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
      (dense_span_inr_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
    obtain ⟨T, hsa, hc, hi, hne⟩ := exists_compact_intertwiner he hh hl hv hξ
    exact ⟨T, hsa, hc, fun p q => by rw [hi, ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq],
      hne⟩
  obtain ⟨S, hmin, hpw, hdense⟩ := exists_orthogonal_family hT
  refine ⟨S, fun K => K, fun K K' hne => hpw K.2 K'.2 fun h => hne (Subtype.ext h), ?_,
    fun ⟨K, hK⟩ => ⟨(hmin K hK).1, ?_⟩⟩
  · rwa [← sSup_eq_iSup']
  have hfin : FiniteDimensional ℂ K := (hmin K hK).2.1
  have hinv := (hmin K hK).2.2.1
  let b := stdOrthonormalBasis ℂ K
  have hb : Orthonormal ℂ fun k => (b k : H) := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hcol : ∀ x, (∀ k, ⟪(b k : H), x⟫_ℂ = 0) → ∀ k, c x (b k : H) = 0 := fun x hx k =>
    (hinv _ (b k).2 x (mem_orthogonal_of_inner_eq_zero b hx)).2
  have hrow : ∀ x, (∀ k, ⟪(b k : H), x⟫_ℂ = 0) → ∀ k, c (b k : H) x = 0 := fun x hx k =>
    (hinv _ (b k).2 x (mem_orthogonal_of_inner_eq_zero b hx)).1
  have hw := coeffMatrix_mem_unitary he hb hcol hrow hv.1
  refine ⟨hfin, isIntertwiner_self_of_coeff he hinv.intertwines_starProjection, _, b,
    Matrix.of fun k l => c (b k : H) (b l : H),
    fun k l => isMatrixCoefficient_coeff he _ _,
    ⟨hw, fun i j => comul_coeff he hb hcol hv i j⟩, ?_, fun T hT' => ?_⟩
  · exact Nat.pos_of_ne_zero fun h0 => (hmin K hK).1 (Submodule.finrank_eq_zero.1 h0)
  · exact exists_eq_smul_one_of_commute b (hmin K hK) hw hT'

end CompactMatrixQuantumGroup

end
