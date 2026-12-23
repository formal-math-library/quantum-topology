import Canon.StandardForms.CompactQuantumGroup.Decomposition.Statements
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Decomposition.FiniteMultiplier
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Decomposition.InvariantState

/-!
# Decomposition of unitary corepresentations: the proof

An invariant state gives the subspaces with a matrix unitary corepresentation on each;
that matrix is turned into a multiplier of the tensor product of the compact operators of the
subspace with the algebra.  An irreducible corepresentation lives on a finite-dimensional space,
as the projection onto a summand is then a nonzero scalar projection, hence the identity.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace StandardForms.CompactQuantumGroup

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A nonzero subspace whose orthogonal projection is a scalar is the whole space. -/
theorem eq_top_of_starProjection_eq_smul_one {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (hK : K ≠ ⊥) {c : ℂ} (h : K.starProjection = c • 1) : K = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hc : c • x = x := by
    have h' := Submodule.starProjection_eq_self_iff.2 hx
    rwa [h] at h'
  have hc1 : c = 1 := by
    by_contra hne
    have h' : (c - 1) • x = 0 := by rw [sub_smul, one_smul, hc, sub_self]
    exact hx0 ((smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hne))
  refine Submodule.eq_top_iff'.2 fun y => Submodule.starProjection_eq_self_iff.1 ?_
  rw [h, hc1, one_smul]
  rfl

end

/-- A unitary corepresentation on a nonzero Hilbert space with only scalar self-intertwiners lives
on a finite-dimensional space when there is a left invariant state or the algebra is zero. -/
theorem finiteDimensional_of_forall_isIntertwiner_eq_smul_one {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    (hA : Subsingleton A ∨ ∃ h : StrongDual ℂ A,
      CStarAlgebra.IsState h.toLinearMap ∧ ∀ a, QuantumHaar.leftConv Δ h a = h a • 1)
    {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {v : 𝓜(ℂ, compactTensor H A)}
    (hv : IsUnitaryCorepresentation Δ v)
    (hirr : ∀ S : H →L[ℂ] H, IsIntertwiner v v S → ∃ c : ℂ, S = c • 1) :
    FiniteDimensional ℂ H := by
  obtain ⟨ι, K, -, hdense, hK⟩ := exists_irreducible_subspaces hA hv
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    rw [iSup_of_empty, IsClosed.submodule_topologicalClosure_eq] at hdense
    · exact bot_ne_top hdense
    · simp
  obtain ⟨hne, hfin, hint, -⟩ := hK i
  obtain ⟨c, hc⟩ := hirr _ hint
  have htop : K i = ⊤ := eq_top_of_starProjection_eq_smul_one hne hc
  exact Module.Finite.equiv ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv)

/-- Proof of `exists_irreducible_decomposition`.

Route: the source quotes the theorem from Woronowicz.  A left invariant state exists for a
compact matrix quantum group and for a compact quantum group (`exists_invariant_state`); averaging
rank-one operators with it gives orthogonal finite-dimensional invariant subspaces with an
irreducible unitary matrix corepresentation on a basis of each (`exists_irreducible_subspaces`).
On each `exists_compression` turns that matrix into the compression of `v`.
Finite dimension of an irreducible space is
`finiteDimensional_of_forall_isIntertwiner_eq_smul_one`. -/
theorem exists_irreducible_decomposition_proved {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    (hΔ : (∃ (n : ℕ) (u : Matrix (Fin n) (Fin n) A),
      0 < n ∧ (Subsingleton A ∨ IsCompactMatrixQuantumGroup Δ u)) ∨ IsCompactQuantumGroup Δ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : 𝓜(ℂ, compactTensor H A)) (hv : IsUnitaryCorepresentation Δ v) :
    (∃ (ι : Type u) (K : ι → Submodule ℂ H),
      Pairwise (fun i j => K i ⟂ K j) ∧ (⨆ i, K i).topologicalClosure = ⊤ ∧
      ∀ i, K i ≠ ⊥ ∧ ∃ _ : FiniteDimensional ℂ (K i),
        IsIntertwiner v v (K i).starProjection ∧
        ∃ w : 𝓜(ℂ, compactTensor (K i) A), IsCompression v (K i) w ∧
          IsUnitaryCorepresentation Δ w ∧ IsIrreducibleCorepresentation w) ∧
    (IsIrreducibleCorepresentation v → FiniteDimensional ℂ H) := by
  have hA : Subsingleton A ∨ ∃ h : StrongDual ℂ A,
      CStarAlgebra.IsState h.toLinearMap ∧ ∀ a, QuantumHaar.leftConv Δ h a = h a • 1 := by
    rcases subsingleton_or_nontrivial A with hs | hs
    · exact .inl hs
    · refine .inr (exists_invariant_state ?_)
      rcases hΔ with ⟨n, u, -, hu⟩ | hΔ
      · exact .inr ⟨n, u, hu.resolve_left fun _ => false_of_nontrivial_of_subsingleton A⟩
      · exact .inl hΔ
  refine ⟨?_, fun ⟨_, h⟩ => finiteDimensional_of_forall_isIntertwiner_eq_smul_one hA hv h⟩
  obtain ⟨ι, K, hperp, hdense, hK⟩ := exists_irreducible_subspaces hA hv
  refine ⟨ι, K, hperp, hdense, fun i => ?_⟩
  obtain ⟨hne, hfin, hint, m, b, w, hvw, hw, hirr⟩ := hK i
  obtain ⟨V, hV, hcoef, hscal⟩ := exists_compression v b hvw hw hirr
  exact ⟨hne, hfin, hint, V, hcoef, hV, Submodule.nontrivial_iff_ne_bot.2 hne, hscal⟩

end StandardForms.CompactQuantumGroup

end
