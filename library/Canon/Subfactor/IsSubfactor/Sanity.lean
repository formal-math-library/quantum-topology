import Canon.Subfactor.IsSubfactor
import Canon.Subfactor.Factor.Sanity
import Canon.Subfactor.Index.Sanity
import Canon.Subfactor.Witnesses.MatrixAmplification
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Witnesses.InfiniteIndex

/-!
# Tests for subfactors

`Subfactor.IsSubfactor N M` says that `N ⊆ M` is an inclusion of factors on one Hilbert space.

* First properties: a factor is a subfactor of itself, subfactors compose, two algebras that are
  subfactors of each other are equal, and `N ⊆ M` is a subfactor exactly when `M' ⊆ N'` is one.
* The extreme cases: the scalars in `M`, and `N` in the algebra of all operators, are
  subfactors exactly when `M`, respectively `N`, is a factor.
* Examples: the scalars in the algebra of all operators; every inclusion of factors of type
  II₁; the fixed points of an automorphism of order two of a group von Neumann algebra, of
  index `2`; a factor in the matrices over it, of index `n²`; and an inclusion of group von
  Neumann algebras of infinite index. So a subfactor may have any type and any index.
* What is not a subfactor: the diagonal operators in the algebra of all operators of `ℓ²`, since
  the smaller algebra is not a factor; the scalars in the diagonal operators, since the larger
  algebra is not a factor; and the algebra of all operators with the scalars, in this order,
  since it is not an inclusion.
-/

namespace Subfactor

namespace IsSubfactorSanity

open VonNeumannAlgebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M P : VonNeumannAlgebra H}

/-! ### First properties -/

/-- The two algebras of a subfactor are factors, and the first is contained in the second. -/
theorem isFactor_of_isSubfactor (h : IsSubfactor N M) : N.IsFactorB ∧ M.IsFactorB ∧ N ≤ M :=
  ⟨h.2.1, h.2.2, h.1⟩

/-- An inclusion of factors is a subfactor. -/
theorem isSubfactor_of_isFactor (hN : N.IsFactorB) (hM : M.IsFactorB) (hNM : N ≤ M) :
    IsSubfactor N M :=
  ⟨hNM, hN, hM⟩

/-- A von Neumann algebra is a subfactor of itself exactly when it is a factor. -/
theorem isSubfactor_self_iff : IsSubfactor M M ↔ M.IsFactorB :=
  ⟨fun h => h.2.2, fun h => ⟨le_rfl, h, h⟩⟩

/-- Subfactors compose: if `N ⊆ M` and `M ⊆ P` are subfactors, so is `N ⊆ P`. -/
theorem isSubfactor_trans (h : IsSubfactor N M) (h' : IsSubfactor M P) : IsSubfactor N P :=
  ⟨h.1.trans h'.1, h.2.1, h'.2.2⟩

/-- Two von Neumann algebras that are subfactors of each other are equal. -/
theorem eq_of_isSubfactor (h : IsSubfactor N M) (h' : IsSubfactor M N) : N = M :=
  le_antisymm h.1 h'.1

/-- **Commutants.** `N ⊆ M` is a subfactor exactly when the inclusion `M' ⊆ N'` of the
commutants is a subfactor. -/
theorem isSubfactor_commutant_iff : IsSubfactor M.commutant N.commutant ↔ IsSubfactor N M := by
  have key : ∀ A B : VonNeumannAlgebra H, A ≤ B → B.commutant ≤ A.commutant := by
    intro A B hAB x hx
    rw [VonNeumannAlgebra.mem_commutant_iff] at hx ⊢
    exact fun g hg => hx g (hAB hg)
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, (FactorSanity.isFactor_commutant_iff N).1 h3,
      (FactorSanity.isFactor_commutant_iff M).1 h2⟩
    have h4 := key _ _ h1
    rwa [VonNeumannAlgebra.commutant_commutant, VonNeumannAlgebra.commutant_commutant] at h4
  · rintro ⟨h1, h2, h3⟩
    exact ⟨key _ _ h1, (FactorSanity.isFactor_commutant_iff M).2 h3,
      (FactorSanity.isFactor_commutant_iff N).2 h2⟩

/-! ### The extreme cases -/

/-- The scalars form a subfactor of `M` exactly when `M` is a factor. -/
theorem isSubfactor_scalarOperators_iff : IsSubfactor (scalarOperators H) M ↔ M.IsFactorB := by
  refine ⟨fun h => h.2.2, fun h => ⟨fun x hx => ?_, FactorSanity.isFactor_scalarOperators, h⟩⟩
  obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
  exact M.smul_one_mem c

/-- `N` is a subfactor of the algebra of all operators exactly when `N` is a factor. -/
theorem isSubfactor_allOperators_iff : IsSubfactor N (allOperators H) ↔ N.IsFactorB :=
  ⟨fun h => h.2.1, fun h => ⟨le_allOperators N, h, FactorSanity.isFactor_allOperators⟩⟩

/-- **A subfactor of type I.** The scalars in the algebra of all bounded operators of a Hilbert
space form a subfactor. -/
theorem isSubfactor_scalarOperators_allOperators :
    IsSubfactor (scalarOperators H) (allOperators H) :=
  isSubfactor_scalarOperators_iff.2 FactorSanity.isFactor_allOperators

/-- A closed instance: the scalars in the algebra of all bounded operators of `ℓ²`. -/
theorem isSubfactor_scalarOperators_allOperators_l2 :
    IsSubfactor (scalarOperators (lp (fun _ : ℕ => ℂ) 2))
      (allOperators (lp (fun _ : ℕ => ℂ) 2)) :=
  isSubfactor_scalarOperators_allOperators

/-! ### Subfactors of type II₁ -/

/-- **Inclusions of factors of type II₁ are subfactors.** -/
theorem isSubfactor_of_isIIOneFactor (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) : IsSubfactor N M :=
  ⟨hNM, hN.1, hM.1⟩

/-- **A subfactor of index two.** Let `Λ` be a nontrivial subgroup of a group `G` such that
every nontrivial element of `G` has infinitely many conjugates under `Λ`. The fixed points of
the automorphism of the von Neumann algebra of `G` that changes the sign of the translations by
the elements outside `Λ` form a subfactor; when `Λ` has index two, its index is `2`. -/
theorem isSubfactor_fixedVN {G : Type*} [Group G] (Λ : Subgroup G) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    IsSubfactor (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) ∧
      ((∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) → ∀ g : G, g ∉ Λ →
        jonesIndex (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) = 2) :=
  ⟨isSubfactor_of_isIIOneFactor (GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC)
    (GroupVonNeumann.isIIOneFactor_groupVN_top_of_subgroup Λ hne hICC)
    (GroupVonNeumann.fixedVN_le Λ), fun h2 _ hg => IndexSanity.jonesIndex_fixedVN Λ h2 hg⟩

/-- **A subfactor of index `n²`.** If the von Neumann algebra `R` contains matrix units indexed
by `ι` whose relative commutant `N` in `R` is a factor of type II₁, then `N ⊆ R` is a subfactor
of index `(card ι)²`. -/
theorem isSubfactor_unitsCommutant {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → ι → K →L[ℂ] K}
    {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e) (hR : ∀ i j, e i j ∈ R)
    (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor) :
    IsSubfactor (MatrixAmplification.unitsCommutant R e) R ∧
      jonesIndex (MatrixAmplification.unitsCommutant R e) R = (Fintype.card ι : ℝ≥0∞) ^ 2 :=
  ⟨isSubfactor_of_isIIOneFactor hN (MatrixAmplification.isIIOneFactor_of_unitsCommutant he hR hN)
    (MatrixAmplification.unitsCommutant_le he),
    MatrixAmplification.jonesIndex_unitsCommutant he hR hN.2.2⟩

/-- **A subfactor of infinite index.** For an infinite set `α` and a point `a`, the von Neumann
algebra of the stabiliser of `a` in that of the group of all permutations of `α` is a subfactor,
and its index is infinite: the notion does not ask for a finite index. -/
theorem isSubfactor_groupVN_stabilizer {α : Type*} [Infinite α] (a : α) :
    IsSubfactor (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm α) a))
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm α))) ∧
      jonesIndex (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm α) a))
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm α))) = ⊤ := by
  obtain ⟨hN, hM, hNM, hidx⟩ := GroupVonNeumann.jonesIndex_groupVN_stabilizer a
  exact ⟨isSubfactor_of_isIIOneFactor hN hM hNM, hidx⟩

/-! ### What is not a subfactor -/

/-- The smaller algebra must be a factor: the diagonal operators of `ℓ²` in the algebra of all
operators are not a subfactor, the diagonal operators having a centre larger than the
scalars. -/
theorem not_isSubfactor_diagonal_allOperators :
    ¬ IsSubfactor (DiagonalOperators.diagonal ℕ) (allOperators (lp (fun _ : ℕ => ℂ) 2)) :=
  fun h => FactorSanity.not_isFactor_diagonal_l2 h.2.1

/-- The larger algebra must be a factor: the scalars in the diagonal operators of `ℓ²` are not a
subfactor. -/
theorem not_isSubfactor_scalarOperators_diagonal :
    ¬ IsSubfactor (scalarOperators (lp (fun _ : ℕ => ℂ) 2)) (DiagonalOperators.diagonal ℕ) :=
  fun h => FactorSanity.not_isFactor_diagonal_l2 h.2.2

/-- The pair is ordered: the algebra of all operators of `ℓ²` with the scalars, in this order,
is not a subfactor, although both are factors; a coordinate projection is not a scalar. -/
theorem not_isSubfactor_allOperators_scalarOperators :
    ¬ IsSubfactor (allOperators (lp (fun _ : ℕ => ℂ) 2))
      (scalarOperators (lp (fun _ : ℕ => ℂ) 2)) := by
  intro h
  obtain ⟨c, hc⟩ := mem_scalarOperators.1
    (h.1 (mem_allOperators (DiagonalOperators.coordProj ℕ 0)))
  have h0 := congrArg (fun T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 =>
    T (lp.single 2 1 (1 : ℂ)) 1) hc
  have h1 := congrArg (fun T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 =>
    T (lp.single 2 0 (1 : ℂ)) 0) hc
  simp [DiagonalOperators.coordProj_apply] at h0 h1
  rw [← h0] at h1
  exact one_ne_zero h1

/-- A von Neumann algebra that is not a factor is a subfactor of nothing and has no
subfactors. -/
theorem not_isSubfactor_of_not_isFactor (hM : ¬ M.IsFactorB) :
    ¬ IsSubfactor M N ∧ ¬ IsSubfactor N M :=
  ⟨fun h => hM h.2.1, fun h => hM h.2.2⟩

end IsSubfactorSanity

end Subfactor
