import Canon.Subfactor.HyperfiniteSubfactor
import Canon.Subfactor.IsSubfactor.Sanity
import Canon.Subfactor.FactorPrincipalGraph.Sanity
import Canon.Subfactor.PrincipalGraph.Sanity
import Canon.Subfactor.Witnesses.HyperfiniteInfiniteIndex
import Canon.Lemmas.Subfactor.ComplexConjugation
import Canon.Lemmas.Subfactor.SubfactorFactor
import Canon.VonNeumann.Witnesses.UncountableGroup

/-!
# Tests for subfactors of finite index of a hyperfinite factor of type II₁

* Links: such a subfactor is a subfactor in the sense of `Subfactor.IsSubfactor`; an inclusion
  with a principal graph is one as soon as the larger factor is hyperfinite; the smaller algebra
  need only be asked to be a factor.
* Examples: the hyperfinite factor in itself, the fixed points of an automorphism of order two,
  of index `2`, and the diagonal in the `n × n` matrices, of index `n ^ 2`.
* What is not one: a factor that is not hyperfinite, in itself; a subfactor of infinite index of
  the hyperfinite factor; the scalars; the pair in the wrong order.
* Properties: the index is at least `1`, and `1` only for the whole factor; subfactors compose;
  the complex conjugate of one is one.
-/

namespace Subfactor

namespace IsFiniteIndexHyperfiniteSubfactorSanity

open VonNeumannAlgebra

open scoped ENNReal

universe v

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M P : VonNeumannAlgebra H}

/-! ### Links with the notions beneath -/

/-- Such a subfactor is a subfactor, an inclusion of factors. -/
theorem isSubfactor (h : IsFiniteIndexHyperfiniteSubfactor N M) : IsSubfactor N M :=
  IsSubfactorSanity.isSubfactor_of_isIIOneFactor h.2.1 h.2.2.1 h.1

/-- An inclusion with a principal graph and hyperfinite larger factor is such a subfactor. -/
theorem of_isPrincipalGraph {V : Type v} {Γ : PointedGraph V} (h : N.IsPrincipalGraph M Γ)
    (hyp : M.IsHyperfiniteB) : IsFiniteIndexHyperfiniteSubfactor N M :=
  ⟨h.2.2.1, h.1, h.2.1, hyp, h.2.2.2.1⟩

/-- Every subfactor, in the sense of `Subfactor.IsSubfactor`, of finite index of a hyperfinite
factor of type II₁ is one: the smaller factor is then of type II₁ of itself. -/
theorem iff_isSubfactor : IsFiniteIndexHyperfiniteSubfactor N M ↔
    IsSubfactor N M ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧ jonesIndex N M < ⊤ :=
  ⟨fun h => ⟨isSubfactor h, h.2.2.1, h.2.2.2.1, lt_top_iff_ne_top.2 h.2.2.2.2⟩,
    fun ⟨h, hM, hyp, hi⟩ =>
      ⟨h.1, IsIIOneFactor.of_jonesIndex_ne_top h.2.1 hM h.1 hi.ne, hM, hyp, hi.ne⟩⟩

/-- A von Neumann algebra is such a subfactor of itself exactly when it is a hyperfinite factor
of type II₁: the index `1` is allowed. -/
theorem self_iff : IsFiniteIndexHyperfiniteSubfactor M M ↔ M.IsIIOneFactor ∧ M.IsHyperfiniteB :=
  ⟨fun h => ⟨h.2.2.1, h.2.2.2.1⟩, fun h => ⟨le_rfl, h.1, h.1, h.2, by
    rw [IndexSanity.jonesIndex_self h.1.2.2]; exact ENNReal.one_ne_top⟩⟩

/-! ### Examples -/

/-- The hyperfinite factor `L(S_∞)` of type II₁ is such a subfactor of itself, of index `1`. -/
theorem groupVN_finitaryPerm :
    IsFiniteIndexHyperfiniteSubfactor (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm)
      (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm) :=
  self_iff.2 ⟨GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm,
    ⟨fun n => GroupVonNeumann.groupSpan (GroupVonNeumann.permBelow n),
      GroupVonNeumann.groupSpan_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_finitaryPerm⟩⟩

/-- A subfactor of index `2`, in which the larger factor is not contained in the smaller one. -/
theorem exists_jonesIndex_eq_two :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsFiniteIndexHyperfiniteSubfactor N M ∧
        jonesIndex N M = 2 ∧ ¬ M ≤ N := by
  obtain ⟨H, i1, i2, i3, N, M, hM, hyp, hN, hNM, hidx, -, -, -⟩ :=
    Subfactor.exists_isHyperfinite_isPrincipalGraph_line
  refine ⟨H, i1, i2, i3, N, M, ⟨hNM, hN, hM, hyp, ?_⟩, hidx, fun hMN => ?_⟩
  · rw [hidx]; exact ENNReal.ofNat_ne_top
  · rw [le_antisymm hNM hMN, IndexSanity.jonesIndex_self hM.2.2] at hidx
    norm_num at hidx

/-- A subfactor of index `n ^ 2` for every `n ≥ 1`, so the index is not bounded. -/
theorem exists_jonesIndex_eq_sq (n : ℕ) (hn : n ≠ 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsFiniteIndexHyperfiniteSubfactor N M ∧
        jonesIndex N M = (n : ℝ≥0∞) ^ 2 := by
  obtain ⟨H, i1, i2, i3, N, M, hM, hyp, hN, hNM, hidx, -, -, -⟩ :=
    Subfactor.exists_isHyperfinite_isPrincipalGraph_edges n hn
  refine ⟨H, i1, i2, i3, N, M, ⟨hNM, hN, hM, hyp, ?_⟩, hidx⟩
  rw [hidx]
  exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)

/-- A subfactor of index `9`. -/
theorem exists_jonesIndex_eq_nine :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsFiniteIndexHyperfiniteSubfactor N M ∧
        jonesIndex N M = 9 := by
  obtain ⟨H, i1, i2, i3, N, M, h, hidx⟩ := exists_jonesIndex_eq_sq 3 (by norm_num)
  exact ⟨H, i1, i2, i3, N, M, h, hidx.trans (by norm_num)⟩

/-! ### What is not one -/

/-- The larger factor must be hyperfinite: the von Neumann algebra of all permutations of `ℕ` is
a factor of type II₁ but not such a subfactor of itself. -/
theorem not_groupVN_perm_nat :
    ¬ IsFiniteIndexHyperfiniteSubfactor (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) :=
  fun h => GroupVonNeumann.not_isHyperfinite_groupVN_perm_nat h.2.2.2.1

/-- The index must be finite: the stabiliser of a point in `S_∞` gives a factor of type II₁ of
infinite index in the hyperfinite factor `L(S_∞)`. -/
theorem not_groupVN_finitaryStabilizer :
    ¬ IsFiniteIndexHyperfiniteSubfactor
      (GroupVonNeumann.groupVN GroupVonNeumann.finitaryStabilizer)
      (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)) :=
  fun h => h.2.2.2.2 GroupVonNeumann.jonesIndex_groupVN_finitaryStabilizer.2.2.2

/-- So not every factor of type II₁ is such a subfactor of itself. -/
theorem exists_isIIOneFactor_not_self :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H), M.IsIIOneFactor ∧ ¬ IsFiniteIndexHyperfiniteSubfactor M M :=
  ⟨_, _, _, _, _, (GroupVonNeumann.jonesIndex_groupVN_stabilizer (0 : ℕ)).2.1,
    not_groupVN_perm_nat⟩

/-- So not every inclusion of a factor of type II₁ in the hyperfinite one is such a subfactor. -/
theorem exists_isHyperfinite_not :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N ≤ M ∧ N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        M.IsHyperfiniteB ∧ ¬ IsFiniteIndexHyperfiniteSubfactor N M :=
  ⟨_, _, _, _, _, _, GroupVonNeumann.jonesIndex_groupVN_finitaryStabilizer.2.2.1,
    GroupVonNeumann.jonesIndex_groupVN_finitaryStabilizer.1,
    GroupVonNeumann.jonesIndex_groupVN_finitaryStabilizer.2.1,
    GroupVonNeumann.isHyperfinite_groupVN_top_finitaryPerm, not_groupVN_finitaryStabilizer⟩

/-- The smaller algebra must be of type II₁: the scalars are such a subfactor of nothing. -/
theorem not_scalarOperators : ¬ IsFiniteIndexHyperfiniteSubfactor (scalarOperators H) M :=
  fun h => FactorSanity.not_isIIOneFactor_scalarOperators h.2.1

/-- The larger algebra must be of type II₁: nothing is such a subfactor of all operators. -/
theorem not_allOperators : ¬ IsFiniteIndexHyperfiniteSubfactor N (allOperators H) :=
  fun h => FactorSanity.not_isIIOneFactor_allOperators h.2.2.1

/-- The pair is ordered: for a proper subfactor the reversed pair is not one. -/
theorem not_reversed (h : IsFiniteIndexHyperfiniteSubfactor N M) (hne : N ≠ M) :
    ¬ IsFiniteIndexHyperfiniteSubfactor M N :=
  fun h' => hne (le_antisymm h.1 h'.1)

/-! ### Properties -/

/-- The index lies in `[1, ∞)`, and is `1` only for the whole factor. -/
theorem one_le_jonesIndex_lt_top (h : IsFiniteIndexHyperfiniteSubfactor N M) :
    (1 ≤ jonesIndex N M ∧ jonesIndex N M < ⊤) ∧ (jonesIndex N M = 1 ↔ N = M) :=
  ⟨⟨IndexSanity.one_le_jonesIndex h.2.1 h.2.2.1 h.1, lt_top_iff_ne_top.2 h.2.2.2.2⟩,
    IndexSanity.jonesIndex_eq_one_iff h.2.1 h.2.2.1 h.1⟩

/-- Such subfactors compose when the middle algebra is the same. -/
theorem trans (h : IsFiniteIndexHyperfiniteSubfactor N M)
    (h' : IsFiniteIndexHyperfiniteSubfactor M P) : IsFiniteIndexHyperfiniteSubfactor N P := by
  refine ⟨h.1.trans h'.1, h.2.1, h'.2.2.1, h'.2.2.2.1, ?_⟩
  rw [IndexSanity.jonesIndex_mul h.2.1 h.2.2.1 h'.2.2.1 h.1 h'.1]
  exact ENNReal.mul_ne_top h'.2.2.2.2 h.2.2.2.2

/-- The complex conjugate of such a subfactor is one, of the same index. -/
theorem complexConjugate (h : IsFiniteIndexHyperfiniteSubfactor N M) :
    IsFiniteIndexHyperfiniteSubfactor N.complexConjugate M.complexConjugate ∧
      jonesIndex N.complexConjugate M.complexConjugate = jonesIndex N M :=
  ⟨⟨(isComplexConjugateVia_complexConjugateEquiv h.1).2.1, h.2.1.complexConjugate,
      h.2.2.1.complexConjugate, h.2.2.2.1.complexConjugate,
      (jonesIndex_complexConjugate N M).trans_ne h.2.2.2.2⟩,
    jonesIndex_complexConjugate N M⟩

end IsFiniteIndexHyperfiniteSubfactorSanity

end Subfactor
