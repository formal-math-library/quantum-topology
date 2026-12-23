import Mathlib
import Canon.Subfactor.PimsnerPopa
import Canon.Subfactor.ConditionalExpectation.Sanity
import Canon.Subfactor.Factor.Sanity
import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.IndexRestriction
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.VonNeumann.TypeI
import Canon.Subfactor.Witnesses.MatrixAmplification
import Canon.Subfactor.Witnesses.SubgroupIndex
import Canon.Subfactor.JonesTower
import Canon.Lemmas.Subfactor.JonesTowerBasis
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.PimsnerPopaSum
import Canon.Lemmas.Subfactor.CommutantTrace
import Canon.Lemmas.Subfactor.OrthonormalBasis
import Canon.Lemmas.Subfactor.FiniteIndexExpectation
import Canon.Lemmas.Subfactor.JonesTowerNextFactor
import Canon.Lemmas.VonNeumann.MinimalIndexKosaki

/-!
# Tests for Pimsner–Popa bases and the index of a conditional expectation

A Pimsner–Popa basis belongs to factors `N ⊆ M` of type `II₁` of finite Jones index, with the
trace of `M` and the conditional expectation that preserves it.  Examples: a unitary of `M`, over
`M` itself; the translations by coset representatives of a subgroup, when both group von Neumann
algebras are factors of type `II₁`; the identity and the translation operator of `x ↦ -x` for
the affine group of the rationals over its orientation-preserving maps, of index `2`; orthonormal
bases; the basis of the next level of the Jones tower.  What fails: the rescaled matrix units of
the `n × n` matrices over the scalars satisfy the expansion for the expectation of the normalised
trace and are no Pimsner–Popa basis, the matrices being no factor of type `II₁`, and the family
`1` is a basis of `M` over itself exactly when `M` is a factor of type `II₁`; no family is a
basis for a functional `φ` with `φ 1 ≠ 1`, or for the map `x ↦ 4 • x`, for which a scalar
satisfies the expansion; a family with a member outside `M`, the empty family and, in index two,
a one-element family are no bases.  Two faithful tracial states and the conditional expectations
that preserve them agree on `M`, so that being a Pimsner–Popa basis depends on `N`, `M` and the
family only; for factors of type `II₁` it is the expansion alone, the finite index follows, and
a basis exists exactly when the Jones index is finite.

Examples of the index: the identity expectation of a factor (index `1`), the expectation of the
`n × n` matrices onto the scalars given by a faithful state with eigenvalues `w j` (rescaled
matrix units form a quasi-basis, the index is `∑ j, (w j)⁻¹`, which is `n ^ 2` for the normalised
trace), the trace-preserving expectation of the von Neumann algebra of a group onto that of a
subgroup of finite index (the translations by coset representatives form a quasi-basis and, when
both algebras are factors, the index is the index of the subgroup; it is `2` for the affine group
of the rationals over its orientation-preserving maps), the trace-preserving expectation of the
`n × n` matrices over a factor of type `II₁` onto the diagonal copy of the factor (index
`n ^ 2`), and expectations onto the scalars without a finite quasi-basis (index `⊤`).  The index
is an index of factors: when one of the two algebras is not a factor it is `⊤` by default, as for
the identity of the von Neumann algebra of a commutative group, which has the quasi-basis `1` of
sum `1`, and for the expectation of the `2 × 2` matrices onto the diagonal matrices, which has a
quasi-basis of sum `2`, and for an expectation of a von Neumann algebra that is not a factor onto
a factor, with a quasi-basis of sum `2` as well.
The index agrees with Kosaki's own definition `E⁻¹ 1` by operator-valued weights, for factors of
every type and all maps `E`.
The index of the trace-preserving expectation of a subfactor is its Jones index, and the sum
`∑ i, b i * star (b i)` over any of its bases is that index.  In the Jones tower of a subfactor
the bases are the finite families `b` with `∑ i, b i * e₁ * star (b i) = 1`, and a basis `b` of
`M` over `N` gives the basis `b j * (δ • e₁)` of the next level over `M`, for `δ ^ 2 = [M : N]`,
with the same index.  For a basis `b` of `M` over `N` and `x` commuting with `N`, the operator
`∑ i, b i * x * star (b i)` commutes with `M` and does not depend on the basis; divided by the
scalar `∑ i, b i * star (b i)` it is a faithful expectation of the commutant of `N` onto the
commutant of `M` (formula (4.1.5) of Jones), and for a quasi-basis of the matrices over the
scalars it is the normalised trace.  When `M` acts in standard form (its trace is the vector
functional of a cyclic vector), the commutant of `N` has a trace and this map is the conditional
expectation that preserves it; for the subfactor of index two of the affine group of the
rationals it is `x ↦ 2⁻¹ • (x + s * x * star s)`.  A basis of `M` over `N` has at least `[M : N]`
elements, and the basis of coset representatives is orthonormal of length the index.  Every
subfactor of finite index has an orthonormal basis of the shortest length (Pimsner and Popa): of
length `n + 1` for `n ≤ [M : N] < n + 1`, with `E (star c * c)` a projection of trace
`[M : N] - n` for the last element `c`, and of length exactly `[M : N]` when the index is an
integer, in which case it is a basis of `M` as a right module over `N`.  On the zero Hilbert
space the empty family is a quasi-basis of sum `0`, and every index is `⊤` by default, so that no
index is below `1`.
-/

namespace Subfactor

namespace PimsnerPopaSanity

open scoped ENNReal NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Pimsner–Popa bases -/

/-- The one-element family `1` is a Pimsner–Popa basis of a factor `M` of type `II₁`, with its
trace `τ`, over itself. -/
theorem isPimsnerPopaBasis_one {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    (hM : M.IsIIOneFactor) (hτ : M.IsTrace τ) :
    IsPimsnerPopaBasis M M τ id (fun _ : Fin 1 => (1 : H →L[ℂ] H)) :=
  IsQuasiBasis.isPimsnerPopaBasis_of_isIIOneFactor ⟨fun _ => one_mem M, fun x _ => by simp⟩
    hM hM (ConditionalExpectationSanity.isConditionalExpectation_id hτ)

/-- An element `u` of `M` with `u * star u = 1`, for instance a unitary, is a one-element
Pimsner–Popa basis of a factor `M` of type `II₁`, with its trace `τ`, over itself. -/
theorem isPimsnerPopaBasis_of_mul_star_eq_one {M : VonNeumannAlgebra H}
    {τ : (H →L[ℂ] H) → ℂ} (hM : M.IsIIOneFactor) (hτ : M.IsTrace τ) {u : H →L[ℂ] H}
    (hu : u ∈ M) (h : u * star u = 1) : IsPimsnerPopaBasis M M τ id (fun _ : Fin 1 => u) :=
  IsQuasiBasis.isPimsnerPopaBasis_of_isIIOneFactor
    ⟨fun _ => hu, fun x _ => by simp [← mul_assoc, h]⟩ hM hM
    (ConditionalExpectationSanity.isConditionalExpectation_id hτ)

/-- **The factors are of type `II₁`.** For a von Neumann algebra `M` with a trace `τ`, the
one-element family `1` is a Pimsner–Popa basis of `M` over itself exactly when `M` is a factor of
type `II₁`. -/
theorem isPimsnerPopaBasis_one_iff {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}
    (hτ : M.IsTrace τ) :
    IsPimsnerPopaBasis M M τ id (fun _ : Fin 1 => (1 : H →L[ℂ] H)) ↔ M.IsIIOneFactor :=
  ⟨fun hb => hb.isIIOneFactor_right, fun hM => isPimsnerPopaBasis_one hM hτ⟩

/-- **Matrices over the scalars are outside the notion.** Along an orthonormal basis `e` of `n`
vectors, `x ↦ tr x • 1` is the conditional expectation of all bounded operators onto the scalars
that preserves the normalised trace `tr`, and the matrix units `√n • |e i⟩⟨e j|` satisfy the
expansion for it. They are no Pimsner–Popa basis: the algebra of all bounded operators is not a
factor of type `II₁`. -/
theorem not_isPimsnerPopaBasis_scaledUnit {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : OrthonormalBasis ι ℂ H) :
    IsConditionalExpectation (VonNeumannAlgebra.scalarOperators H)
        (VonNeumannAlgebra.allOperators H)
        (weightedFunctional (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e)
        (scalarExpectation (weightedFunctional (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e)) ∧
      IsQuasiBasis (VonNeumannAlgebra.allOperators H)
        (scalarExpectation (weightedFunctional (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e))
        (scaledUnit (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e) ∧
      ¬ IsPimsnerPopaBasis (VonNeumannAlgebra.scalarOperators H)
        (VonNeumannAlgebra.allOperators H)
        (weightedFunctional (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e)
        (scalarExpectation (weightedFunctional (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e))
        (scaledUnit (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e) :=
  ⟨ConditionalExpectationSanity.isConditionalExpectation_normalizedTrace e,
    isQuasiBasis_scaledUnit (fun _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) e,
    fun hb => VonNeumannAlgebra.not_isIIOneFactor_allOperators hb.isIIOneFactor_right⟩

/-- The empty family is not a Pimsner–Popa basis. -/
theorem not_isPimsnerPopaBasis_empty (N M : VonNeumannAlgebra H)
    (φ : (H →L[ℂ] H) → ℂ) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (b : Fin 0 → H →L[ℂ] H) :
    ¬ IsPimsnerPopaBasis N M φ E b := by
  intro h
  obtain ⟨τ, hτ⟩ := h.isIIOneFactor_right.2.2
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have h1 := h.isQuasiBasis.2 1 (one_mem M)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact zero_ne_one h1

/-- A family with a member outside `M` is not a Pimsner–Popa basis of `M`, even when the
expansion formula holds. -/
theorem not_isPimsnerPopaBasis_of_notMem (M : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) → ℂ)
    {u : H →L[ℂ] H} (hu : u ∉ M) : ¬ IsPimsnerPopaBasis M M φ id (fun _ : Fin 1 => u) :=
  fun h => hu (h.isQuasiBasis.1 0)

/-- **The functional is the trace.** No family is a Pimsner–Popa basis for a functional `φ` with
`φ 1 ≠ 1`, such as the zero functional or twice the trace. -/
theorem not_isPimsnerPopaBasis_of_map_one_ne (N M : VonNeumannAlgebra H)
    {φ : (H →L[ℂ] H) → ℂ} (hφ : φ 1 ≠ 1) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) {ι : Type*}
    [Fintype ι] (b : ι → H →L[ℂ] H) : ¬ IsPimsnerPopaBasis N M φ E b :=
  fun hb => hφ hb.isConditionalExpectation.isFaithfulTracialState.map_one

/-- **The map is the conditional expectation.** On any von Neumann algebra `M` the one-element
family `2⁻¹ • 1` satisfies the expansion for the map `x ↦ 4 • x`; it is no Pimsner–Popa basis of
`M` over a subalgebra, whatever the functional: the map does not fix `1`. -/
theorem not_isPimsnerPopaBasis_four_smul (N M : VonNeumannAlgebra H) (φ : (H →L[ℂ] H) → ℂ) :
    IsQuasiBasis M (fun x => (4 : ℂ) • x) (fun _ : Fin 1 => (2⁻¹ : ℂ) • (1 : H →L[ℂ] H)) ∧
      ¬ IsPimsnerPopaBasis N M φ (fun x => (4 : ℂ) • x)
        (fun _ : Fin 1 => (2⁻¹ : ℂ) • (1 : H →L[ℂ] H)) := by
  refine ⟨⟨fun _ => M.smul_mem _ (one_mem M), fun x _ => ?_⟩, fun hb => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, star_smul, star_one, smul_mul_assoc,
      one_mul, mul_smul_comm, smul_smul]
    norm_num
  · obtain ⟨τ, hτ⟩ := hb.isIIOneFactor_right.2.2
    have hH : Nontrivial H := nontrivial_of_isTrace hτ
    have h1 : (4 : ℂ) • (1 : H →L[ℂ] H) = 1 := hb.isExpectation.map_one
    have h2 : ((4 : ℂ) - 1) • (1 : H →L[ℂ] H) = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact one_ne_zero h3

/-- **A basis from coset representatives.** Let a group `G` be the disjoint union of the left
cosets `(r i) Λ` of a subgroup `Λ`, with the group von Neumann algebras `L(Λ)` and `L(G)` factors
of type `II₁`. Then the left translations by the `r i` form a Pimsner–Popa basis of `L(G)` over
`L(Λ)`, for the canonical trace of `L(G)` and the expectation that preserves it. -/
theorem isPimsnerPopaBasis_leftRegular {G : Type*} [Group G] (Λ : Subgroup G)
    (hΛ : (GroupVonNeumann.groupVN Λ).IsIIOneFactor)
    (hG : (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsIIOneFactor) {n : ℕ}
    (r : Fin n → G) (hr : ∀ k : G, ∃! i, (r i)⁻¹ * k ∈ Λ) :
    IsPimsnerPopaBasis (GroupVonNeumann.groupVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      GroupVonNeumann.groupTrace
      (VonNeumannAlgebra.traceExpectation (GroupVonNeumann.groupVN Λ) GroupVonNeumann.groupTrace)
      (fun i => GroupVonNeumann.leftRegular G (r i)) :=
  IsQuasiBasis.isPimsnerPopaBasis_of_isIIOneFactor
    ⟨fun i => GroupVonNeumann.leftRegular_mem_groupVN (Subgroup.mem_top (r i)),
      fun _ hx => GroupVonNeumann.sum_leftRegular_mul_traceExpectation Λ r hr hx⟩ hΛ hG
    (ConditionalExpectationSanity.isConditionalExpectation_traceExpectation
      (GroupVonNeumann.isTrace_groupVN ⊤) (GroupVonNeumann.groupVN_mono le_top))

open GroupVonNeumann in
/-- **A basis of a subfactor of index two.** In the affine group of the rational line, the von
Neumann algebras of the orientation-preserving maps and of the whole group are factors of type
`II₁` of Jones index `2`, and the identity together with the translation operator of `x ↦ -x` is
a Pimsner–Popa basis, for the canonical trace and the expectation that preserves it. -/
theorem isPimsnerPopaBasis_posAffine :
    (groupVN posAffine).IsIIOneFactor ∧ (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).IsIIOneFactor ∧
      VonNeumannAlgebra.jonesIndex (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) = 2 ∧
      IsPimsnerPopaBasis (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) groupTrace
        (VonNeumannAlgebra.traceExpectation (groupVN posAffine) groupTrace)
        ![1, leftRegular (ℚ ≃ᵃ[ℚ] ℚ) (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ))] := by
  obtain ⟨h1, h2, -, h3⟩ := jonesIndex_groupVN_posAffine
  refine ⟨h1, h2, h3, ?_⟩
  have hs := homothety_neg_one_notMem_posAffine
  have hs' : (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ))⁻¹ ∉ posAffine := fun h =>
    hs (by simpa using posAffine.inv_mem h)
  have hb := isPimsnerPopaBasis_leftRegular posAffine h1 h2
    ![1, AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ)] fun σ => by
      by_cases hσ : σ ∈ posAffine
      · refine ⟨0, by simpa using hσ, fun i hi => ?_⟩
        fin_cases i
        · rfl
        · exfalso
          have h1 : (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ))⁻¹ * σ ∈ posAffine := hi
          exact hs' (by simpa using posAffine.mul_mem h1 (posAffine.inv_mem hσ))
      · refine ⟨1, mul_mem_posAffine_of_notMem hs' hσ, fun i hi => ?_⟩
        fin_cases i
        · exfalso
          have h1 : (1 : ℚ ≃ᵃ[ℚ] ℚ)⁻¹ * σ ∈ posAffine := hi
          exact hσ (by simpa using h1)
        · rfl
  convert hb using 1
  funext i
  fin_cases i
  · exact leftRegular_one.symm
  · rfl

open GroupVonNeumann in
/-- **A proper subfactor with a basis.** On some Hilbert space there are von Neumann algebras
`N ⊆ M` with a Pimsner–Popa basis of `M` over `N` of two elements such that `M` does not lie in
`N`: the subfactor of index two of the affine group of the rational line. -/
theorem exists_isPimsnerPopaBasis_not_le :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
      (b : Fin 2 → H →L[ℂ] H), IsPimsnerPopaBasis N M τ E b ∧ ¬ M ≤ N := by
  refine ⟨_, _, _, _, _, _, _, _, _, isPimsnerPopaBasis_posAffine.2.2.2, fun h => ?_⟩
  have h1 := apply_delta_one_eq_zero_of_notMem
    (h (leftRegular_mem_groupVN (Subgroup.mem_top
      (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ)))))
    homothety_neg_one_notMem_posAffine
  rw [leftRegular_delta, mul_one, delta_apply_self] at h1
  exact one_ne_zero h1

open GroupVonNeumann in
/-- **The star in the expansion.** In the von Neumann algebra of the permutations of the natural
numbers, a factor of type `II₁`, the unitary `u = i • 1` has `u * u = -1` and is a one-element
Pimsner–Popa basis of the factor over itself: the expansion is `u * E (star u * x)`, not
`u * E (u * x)`. -/
theorem exists_isPimsnerPopaBasis_mul_self_ne_one :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) (u : H →L[ℂ] H),
      u * u ≠ 1 ∧ IsPimsnerPopaBasis M M τ id (fun _ : Fin 1 => u) := by
  refine ⟨_, _, _, _, _, _,
    Complex.I • (1 : GroupL2 (Equiv.Perm ℕ) →L[ℂ] GroupL2 (Equiv.Perm ℕ)), fun h => ?_,
    isPimsnerPopaBasis_of_mul_star_eq_one isIIOneFactor_groupVN_perm_nat (isTrace_groupVN ⊤)
      (VonNeumannAlgebra.smul_mem _ _ (one_mem _)) (by simp [smul_smul])⟩
  have h2 := congrArg
    (fun T : GroupL2 (Equiv.Perm ℕ) →L[ℂ] GroupL2 (Equiv.Perm ℕ) => T (delta 1) 1) h
  simp [smul_smul, delta_apply_self] at h2
  norm_num at h2

open GroupVonNeumann in
/-- **The basis lies in `M`.** For the von Neumann algebra `M` of the orientation-preserving
affine maps of the rational line, a factor of type `II₁`, the family `1` is a Pimsner–Popa basis
of `M` over itself; the translation operator `u` of `x ↦ -x` is unitary, so that
`u * (star u * x) = x`, and it is no basis of `M` over itself: it does not lie in `M`. -/
theorem exists_not_isPimsnerPopaBasis_of_mul_star_eq_one :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ) (u : H →L[ℂ] H),
      IsPimsnerPopaBasis M M τ id (fun _ : Fin 1 => (1 : H →L[ℂ] H)) ∧ u * star u = 1 ∧
        ¬ IsPimsnerPopaBasis M M τ id (fun _ : Fin 1 => u) := by
  refine ⟨_, _, _, _, groupVN posAffine, groupTrace,
    leftRegular (ℚ ≃ᵃ[ℚ] ℚ) (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ)),
    isPimsnerPopaBasis_one isPimsnerPopaBasis_posAffine.1 (isTrace_groupVN posAffine), ?_,
    not_isPimsnerPopaBasis_of_notMem _ _ fun hmem => ?_⟩
  · rw [star_leftRegular, ← leftRegular_mul, mul_inv_cancel, leftRegular_one]
  · have h1 := apply_delta_one_eq_zero_of_notMem hmem homothety_neg_one_notMem_posAffine
    rw [leftRegular_delta, mul_one, delta_apply_self] at h1
    exact one_ne_zero h1

open GroupVonNeumann in
/-- **The map is the conditional expectation.** For the von Neumann algebra `M` of the
permutations of the natural numbers, a factor of type `II₁`, the family `1` is a Pimsner–Popa
basis of `M` over itself for the identity map; the family `2⁻¹ • 1` satisfies the expansion for
the map `x ↦ 4 • x` and is no Pimsner–Popa basis for it. -/
theorem exists_not_isPimsnerPopaBasis_four_smul :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (τ : (H →L[ℂ] H) → ℂ),
      IsPimsnerPopaBasis M M τ id (fun _ : Fin 1 => (1 : H →L[ℂ] H)) ∧
        ¬ IsPimsnerPopaBasis M M τ (fun x => (4 : ℂ) • x)
          (fun _ : Fin 1 => (2⁻¹ : ℂ) • (1 : H →L[ℂ] H)) :=
  ⟨_, _, _, _, _, _, isPimsnerPopaBasis_one isIIOneFactor_groupVN_perm_nat (isTrace_groupVN ⊤),
    (not_isPimsnerPopaBasis_four_smul _ _ _).2⟩

variable {N M P : VonNeumannAlgebra H} {E E' F : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {φ : (H →L[ℂ] H) → ℂ}

/-- The map of a Pimsner–Popa basis of `M` over `N` is the conditional expectation of `M`, with
the given trace, onto `N`. -/
theorem isConditionalExpectation_of_isPimsnerPopaBasis {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b) :
    IsConditionalExpectation N M φ E :=
  hb.isConditionalExpectation

/-- The functional of a Pimsner–Popa basis of `M` over `N` is tracial on `M`. -/
theorem mul_comm_of_isPimsnerPopaBasis {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M φ E b) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    φ (x * y) = φ (y * x) :=
  hb.isConditionalExpectation.isFaithfulTracialState.mul_comm hx hy

/-- The one-element family `1` is not a Pimsner–Popa basis of `M` over a proper subalgebra `N`
for the identity map, although the expansion formula holds: the identity is not an expectation
onto `N`. -/
theorem not_isPimsnerPopaBasis_one_id_of_ne (h : N ≠ M) (φ : (H →L[ℂ] H) → ℂ) :
    ¬ IsPimsnerPopaBasis N M φ id (fun _ : Fin 1 => (1 : H →L[ℂ] H)) :=
  fun hb => ConditionalExpectationSanity.not_isConditionalExpectation_id_of_ne h φ
    hb.isConditionalExpectation

/-- The members of a Pimsner–Popa basis of `M` over `N` lie in `M`. -/
theorem mem_of_isPimsnerPopaBasis {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M φ E b) (i : ι) : b i ∈ M :=
  hb.isQuasiBasis.mem i

/-- The map of a Pimsner–Popa basis for a trace `τ` of `M` is the trace-preserving expectation
on `M`. -/
theorem eq_traceExpectation_of_isPimsnerPopaBasis {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M τ E b)
    {x : H →L[ℂ] H} (hx : x ∈ M) : E x = VonNeumannAlgebra.traceExpectation N τ x :=
  ConditionalExpectationSanity.eq_traceExpectation_of_isConditionalExpectation hτ
    hb.isConditionalExpectation hx

/-- The sum `∑ i, b i * star (b i)` is the same for all Pimsner–Popa bases of `M` over `N`. -/
theorem sum_mul_star_eq_of_isPimsnerPopaBasis
    {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ι → H →L[ℂ] H} {c : κ → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M φ E b) (hc : IsPimsnerPopaBasis N M φ E c) :
    ∑ i, b i * star (b i) = ∑ j, c j * star (c j) :=
  hb.isQuasiBasis.sum_mul_star_eq hb.isExpectation hc.isQuasiBasis

/-- The sum `∑ i, b i * star (b i)` of a Pimsner–Popa basis of `M` over `N` commutes with
`M`. -/
theorem sum_mul_star_comm_of_isPimsnerPopaBasis
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b)
    {m : H →L[ℂ] H} (hm : m ∈ M) :
    m * ∑ i, b i * star (b i) = (∑ i, b i * star (b i)) * m :=
  hb.isQuasiBasis.sum_mul_star_comm hb.isExpectation hm

/-- The expansion of `x` in a Pimsner–Popa basis of `M` over `N`, with the coefficients on the
left. -/
theorem expansion_right_of_isPimsnerPopaBasis
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b)
    {x : H →L[ℂ] H} (hx : x ∈ M) : ∑ i, E (x * b i) * star (b i) = x :=
  hb.isQuasiBasis.expansion_right hb.isExpectation hx

/-- A conditional expectation with a Pimsner–Popa basis whose sum `∑ i, b i * star (b i)` is a
nonzero real scalar `r` satisfies the Pimsner–Popa inequality `r⁻¹ x⋆ x ≤ E (x⋆ x)`. -/
theorem inv_smul_le_of_isPimsnerPopaBasis
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr0 : r ≠ 0)
    {x : H →L[ℂ] H} (hx : x ∈ M) : ((r⁻¹ : ℝ) : ℂ) • (star x * x) ≤ E (star x * x) :=
  hb.isQuasiBasis.inv_smul_le hb.isExpectation hr hr0 hx

/-- A conditional expectation with a Pimsner–Popa basis of positive scalar sum is faithful. -/
theorem isFaithfulOn_of_isPimsnerPopaBasis
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr0 : 0 < r) :
    IsFaithfulOn M E :=
  hb.isQuasiBasis.isFaithfulOn hb.isExpectation hr hr0

/-- Products of Pimsner–Popa bases along `N ≤ M ≤ P` form a basis of `P` over `N` for the
composite expectation. -/
theorem isPimsnerPopaBasis_comp {ι κ : Type*} [Fintype ι]
    [Fintype κ] {b : ι → H →L[ℂ] H} {c : κ → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b)
    (hc : IsPimsnerPopaBasis M P φ F c) :
    IsPimsnerPopaBasis N P φ (E ∘ F) (fun p : κ × ι => c p.1 * b p.2) :=
  (hb.isQuasiBasis.comp hc.isExpectation hc.isQuasiBasis).isPimsnerPopaBasis_of_isIIOneFactor
    hb.isIIOneFactor_left hc.isIIOneFactor_right
    (ConditionalExpectationSanity.isConditionalExpectation_comp hb.isConditionalExpectation
      hc.isConditionalExpectation)

/-- A Pimsner–Popa basis `b` of `M` over `N` gives the dual basis
`(star (b i), x ↦ E (x * b i))` of `M` as a left `N`-module: `M` is finitely generated and
projective over `N`. -/
theorem isDualBasis_of_isPimsnerPopaBasis {n : ℕ}
    {b : Fin n → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b) :
    VonNeumannAlgebra.IsDualBasis N M (fun i => star (b i)) (fun i x => E (x * b i)) :=
  hb.isQuasiBasis.isDualBasis hb.isExpectation

/-- Being a Pimsner–Popa basis of `M` over `N` depends only on the values of the map on `M`. -/
theorem isPimsnerPopaBasis_congr {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M φ E b) (h : ∀ x ∈ M, E x = E' x) :
    IsPimsnerPopaBasis N M φ E' b :=
  (hb.isQuasiBasis.congr h).isPimsnerPopaBasis hb.isIIOneFactor_left hb.isIIOneFactor_right
    hb.jonesIndex_ne_top
    (ConditionalExpectationSanity.isConditionalExpectation_congr h hb.isConditionalExpectation)

/-- **The trace and the expectation of a Pimsner–Popa basis are no free data.** A family `b`
that is a Pimsner–Popa basis of `M` over `N` for a functional `τ` and a map `E` is a
Pimsner–Popa basis for every faithful tracial state `τ'` of `M` and every conditional
expectation `E'` that preserves `τ'`: the two functionals are the trace of `M` and agree on `M`,
and so do the two maps. Being a basis therefore depends on `N`, `M` and `b` only. -/
theorem isPimsnerPopaBasis_of_isConditionalExpectation {τ τ' : (H →L[ℂ] H) → ℂ} {ι : Type*}
    [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M τ E b)
    (hE' : IsConditionalExpectation N M τ' E') :
    IsPimsnerPopaBasis N M τ' E' b ∧ (∀ x ∈ M, τ' x = τ x) ∧ ∀ x ∈ M, E' x = E x := by
  have hM := hb.isIIOneFactor_right.1
  have hτ := hb.isTrace
  have hτ' : M.IsTrace τ' := hE'.isFaithfulTracialState.isTrace hM hτ
  have hττ' : ∀ x ∈ M, τ' x = τ x := fun x hx => hτ.eq_of_isFactor hM hτ' hx
  have hE'τ : IsConditionalExpectation N M τ E' :=
    ⟨hb.isConditionalExpectation.isFaithfulTracialState, hE'.isExpectation, fun x hx => by
      rw [← hττ' _ (hE'.isExpectation.le (hE'.isExpectation.map_mem hx)), hE'.map_eq hx,
        hττ' x hx]⟩
  have hEE' : ∀ x ∈ M, E x = E' x := fun x hx =>
    ConditionalExpectationSanity.eq_of_isConditionalExpectation hb.isConditionalExpectation hE'τ hx
  exact ⟨(hb.isQuasiBasis.congr hEE').isPimsnerPopaBasis hb.isIIOneFactor_left
    hb.isIIOneFactor_right hb.jonesIndex_ne_top hE', hττ', fun x hx => (hEE' x hx).symm⟩

/-- **Existence.** For factors `N ⊆ M` of type `II₁` of finite Jones index and the trace `τ` of
`M`, the trace-preserving conditional expectation has a finite Pimsner–Popa basis. -/
theorem exists_isPimsnerPopaBasis_traceExpectation {τ : (H →L[ℂ] H) → ℂ}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hτ : M.IsTrace τ)
    (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H),
      IsPimsnerPopaBasis N M τ (VonNeumannAlgebra.traceExpectation N τ) b := by
  obtain ⟨n, b, hb⟩ := VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hNM hτ h
  exact ⟨n, b, hb.isPimsnerPopaBasis hN hM h
    (ConditionalExpectationSanity.isConditionalExpectation_traceExpectation hτ hNM)⟩

/-- **Finite index is the condition for a basis.** For factors `N ⊆ M` of type `II₁` and the
trace `τ` of `M`, the trace-preserving conditional expectation has a finite Pimsner–Popa basis
exactly when the Jones index of `N` in `M` is finite. -/
theorem exists_isPimsnerPopaBasis_traceExpectation_iff {τ : (H →L[ℂ] H) → ℂ}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hτ : M.IsTrace τ) :
    (∃ (n : ℕ) (b : Fin n → H →L[ℂ] H),
      IsPimsnerPopaBasis N M τ (VonNeumannAlgebra.traceExpectation N τ) b) ↔
      VonNeumannAlgebra.jonesIndex N M ≠ ⊤ :=
  ⟨fun ⟨_, _, hb⟩ => hb.jonesIndex_ne_top,
    exists_isPimsnerPopaBasis_traceExpectation hN hM hNM hτ⟩

/-- **The sum `∑ b b⋆` over a Pimsner–Popa basis is the Jones index.** A Pimsner–Popa basis `b`
of `M` over `N` has `∑ i, b i * star (b i) = [M : N]`, and the Jones index is finite. -/
theorem sum_mul_star_eq_jonesIndex {τ : (H →L[ℂ] H) → ℂ} {n : ℕ} {b : Fin n → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M τ E b) :
    VonNeumannAlgebra.jonesIndex N M ≠ ⊤ ∧
      ∑ i, b i * star (b i) =
        (((VonNeumannAlgebra.jonesIndex N M).toReal : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  have hN := hb.isIIOneFactor_left.1
  have hM := hb.isIIOneFactor_right.1
  have hτ := hb.isTrace
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb.isQuasiBasis.exists_sum_eq_smul_one hM hb.isExpectation
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have h := jonesIndex_eq_of_isQuasiBasis_of_isFactor hN hb.isExpectation hτ
    (fun _ hx => hb.isConditionalExpectation.map_eq hx) hb.isQuasiBasis hr'
  rw [h, ENNReal.ofReal_coe_nnreal]
  exact ⟨ENNReal.coe_ne_top, by rw [ENNReal.coe_toReal]; exact hr'⟩

/-- **A Pimsner–Popa basis has at least `[M : N]` elements.** For a Pimsner–Popa basis `b` of
`M` over `N` with `n` elements, the Jones index is at most `n`: the matrix
`(E (star (b i) * b j))` over `N` is a projection, of trace `[M : N]`. So a basis has at least
`[M : N]` elements when the index is an integer, and at least `⌊[M : N]⌋ + 1` otherwise. -/
theorem jonesIndex_le_card_of_isPimsnerPopaBasis {τ : (H →L[ℂ] H) → ℂ} {n : ℕ}
    {b : Fin n → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M τ E b) :
    VonNeumannAlgebra.jonesIndex N M ≤ n := by
  obtain ⟨htop, hr⟩ := sum_mul_star_eq_jonesIndex hb
  have hτ := hb.isTrace
  have hE := hb.isExpectation
  have hq := hb.isQuasiBasis
  have hmem : ∀ i j, E (star (b i) * b j) ∈ M := fun i j =>
    hE.map_mem' (mul_mem (star_mem (hq.mem i)) (hq.mem j))
  -- the diagonal entries `q i = E (b i⋆ b i)` have trace at most `1`
  have hdiag : ∀ i, (τ (E (star (b i) * b i))).re ≤ 1 := by
    intro i
    set q := E (star (b i) * b i) with hqdef
    have hqM : q ∈ M := hmem i i
    have hqsa : star q = q := by
      rw [hqdef, ← hE.map_star (mul_mem (star_mem (hq.mem i)) (hq.mem i)), star_mul, star_star]
    have hexp : q = ∑ j, E (star (b i) * b j) * star (E (star (b i) * b j)) := by
      have h1 : star (b i) * b i = ∑ j, star (b i) * b j * E (star (b j) * b i) := by
        calc star (b i) * b i = star (b i) * ∑ j, b j * E (star (b j) * b i) := by
              rw [hq.expansion (hq.mem i)]
          _ = ∑ j, star (b i) * b j * E (star (b j) * b i) := by
              rw [Finset.mul_sum]
              simp only [mul_assoc]
      rw [hqdef, h1, hE.map_sum _ fun j _ => mul_mem (mul_mem (star_mem (hq.mem i)) (hq.mem j))
        (hmem j i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hE.map_mul_right (mul_mem (star_mem (hq.mem i)) (hq.mem j))
        (hE.map_mem (mul_mem (star_mem (hq.mem j)) (hq.mem i))),
        ← hE.map_star (mul_mem (star_mem (hq.mem i)) (hq.mem j)), star_mul, star_star]
    -- `τ q ≥ τ (q * q)`
    have h2 : (τ (q * q)).re ≤ (τ q).re := by
      have hterm : ∀ j, 0 ≤ (τ (E (star (b i) * b j) * star (E (star (b i) * b j)))).re := by
        intro j
        rw [hτ.mul_comm (hmem i j) (star_mem (hmem i j))]
        exact (Complex.nonneg_iff.mp (hτ.star_mul_self_nonneg (hmem i j))).1
      have h3 : (τ q).re = ∑ j, (τ (E (star (b i) * b j) * star (E (star (b i) * b j)))).re := by
        conv_lhs => rw [hexp]
        rw [hτ.map_sum _ _ fun j _ => mul_mem (hmem i j) (star_mem (hmem i j)), Complex.re_sum]
      rw [h3]
      have h4 := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
      rwa [← hqdef, hqsa] at h4
    -- `τ ((1 - q) * (1 - q)) ≥ 0`
    have h5 : 0 ≤ (τ (star (1 - q) * (1 - q))).re :=
      (Complex.nonneg_iff.mp (hτ.star_mul_self_nonneg (sub_mem (one_mem M) hqM))).1
    have h6 : τ (star (1 - q) * (1 - q)) = 1 - 2 * τ q + τ (q * q) := by
      have : star (1 - q) * (1 - q) = 1 - (2 : ℂ) • q + q * q := by
        rw [star_sub, star_one, hqsa, two_smul]
        noncomm_ring
      rw [this, hτ.map_add (sub_mem (one_mem M) (M.smul_mem 2 hqM)) (mul_mem hqM hqM),
        hτ.map_sub (one_mem M) (M.smul_mem 2 hqM), hτ.map_one, hτ.map_smul 2 hqM]
    rw [h6] at h5
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at h5
    linarith
  -- the trace of `∑ b i * star (b i)` is the index, and it is the sum of the traces of the `q i`
  have hsum : (VonNeumannAlgebra.jonesIndex N M).toReal =
      ∑ i, (τ (E (star (b i) * b i))).re := by
    have h1 : τ (∑ i, b i * star (b i)) = ((VonNeumannAlgebra.jonesIndex N M).toReal : ℂ) := by
      rw [hr, hτ.map_smul _ (one_mem M), hτ.map_one, mul_one]
    rw [hτ.map_sum _ _ fun i _ => mul_mem (hq.mem i) (star_mem (hq.mem i))] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.ofReal_re] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hτ.mul_comm (hq.mem i) (star_mem (hq.mem i)),
      hb.isConditionalExpectation.map_eq (mul_mem (star_mem (hq.mem i)) (hq.mem i))]
  have hle : (VonNeumannAlgebra.jonesIndex N M).toReal ≤ n := by
    rw [hsum]
    calc ∑ i, (τ (E (star (b i) * b i))).re ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hdiag i
      _ = n := by simp
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hle

open GroupVonNeumann in
/-- **The expansion is part of the notion.** For the subfactor of index two of the affine group
of the rational line, no one-element family is a Pimsner–Popa basis, whatever the functional and
the map: a basis has at least two elements. -/
theorem not_isPimsnerPopaBasis_posAffine_of_card_one
    (φ : (GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) →L[ℂ] GroupL2 (ℚ ≃ᵃ[ℚ] ℚ)) → ℂ)
    (E : (GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) →L[ℂ] GroupL2 (ℚ ≃ᵃ[ℚ] ℚ)) →
      GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) →L[ℂ] GroupL2 (ℚ ≃ᵃ[ℚ] ℚ))
    (b : Fin 1 → GroupL2 (ℚ ≃ᵃ[ℚ] ℚ) →L[ℂ] GroupL2 (ℚ ≃ᵃ[ℚ] ℚ)) :
    ¬ IsPimsnerPopaBasis (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) φ E b := by
  intro hb
  have h := jonesIndex_le_card_of_isPimsnerPopaBasis hb
  rw [jonesIndex_groupVN_posAffine.2.2.2] at h
  exact absurd h (by norm_num)

/-- **The notion, for factors of type `II₁`.** For factors `N ⊆ M` of type `II₁`, the trace `φ`
of `M` and the conditional expectation `E` that preserves it, a finite family `b` is a
Pimsner–Popa basis of `M` over `N` exactly when it lies in `M` and every `x` in `M` is
`∑ i, b i * E (star (b i) * x)`; the Jones index is then finite. -/
theorem isPimsnerPopaBasis_iff_of_isIIOneFactor (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hE : IsConditionalExpectation N M φ E) {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} :
    IsPimsnerPopaBasis N M φ E b ↔
      (∀ i, b i ∈ M) ∧ ∀ x ∈ M, ∑ i, b i * E (star (b i) * x) = x :=
  ⟨fun hb => hb.isQuasiBasis,
    fun hq => IsQuasiBasis.isPimsnerPopaBasis_of_isIIOneFactor hq hN hM hE⟩

/-- **A Pimsner–Popa basis in the form with the Jones projection.** In the Jones tower of a
subfactor `N ⊆ M` of finite index, let `ι` identify `M` with the level `T 1`, carrying `N` onto
`T 0` and a trace `τ` of `M` to the trace of the tower, and let `E` be the conditional
expectation of `M` onto `N` that preserves `τ`. Then a finite family `b` in `M` is a
Pimsner–Popa basis of `M` over `N` exactly when `∑ i, ι (b i) * e₁ * star (ι (b i)) = 1` for the
first Jones projection `e₁`. -/
theorem isPimsnerPopaBasis_iff_sum_mul_e_mul_star {B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    (h : IsJonesTower N M T e tr) {τ : (H →L[ℂ] H) → ℂ}
    (hE : IsConditionalExpectation N M τ E) (ι : M.toStarSubalgebra ≃⋆ₐ[ℂ] T 1)
    (hι : ∀ x : M.toStarSubalgebra, (ι x : B) ∈ T 0 ↔ (x : H →L[ℂ] H) ∈ N)
    (htr : ∀ x : M.toStarSubalgebra, tr (ι x) = τ x) {n : ℕ} (b : Fin n → M.toStarSubalgebra) :
    IsPimsnerPopaBasis N M τ E (fun i => (b i : H →L[ℂ] H)) ↔
      ∑ i, (ι (b i) : B) * e 1 * star (ι (b i) : B) = 1 := by
  have ha := h.isAlgebraic
  have hEmem : ∀ x : M.toStarSubalgebra, E x ∈ M.toStarSubalgebra := fun x =>
    hE.isExpectation.le (hE.isExpectation.map_mem x.2)
  -- the expectation, transported to the tower
  have hexe : ∀ x : M.toStarSubalgebra,
      e 1 * (ι x : B) * e 1 = (ι ⟨E x, hEmem x⟩ : B) * e 1 := fun x =>
    (ConditionalExpectationSanity.e_mul_mul_e_of_isConditionalExpectation h hE ι hι htr x).1
      ⟨E x, hEmem x⟩ rfl
  have hcoe : ∀ x : M.toStarSubalgebra, (∑ i, b i * ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩ :
      M.toStarSubalgebra) = x ↔
      ∑ i, (b i : H →L[ℂ] H) * E (star (b i : H →L[ℂ] H) * x) = x := fun x => by
    rw [← Subtype.coe_inj]
    simp
  constructor
  · intro hb
    have key : ∀ z ∈ Submodule.span ℂ {z : B | ∃ x ∈ T (0 + 1), ∃ y ∈ T (0 + 1),
        z = x * e (0 + 1) * y}, (∑ i, (ι (b i) : B) * e 1 * star (ι (b i) : B)) * z = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x', hx', y, -, rfl⟩ := hz
        obtain ⟨x, rfl⟩ : ∃ x : M.toStarSubalgebra, (ι x : B) = x' :=
          ⟨ι.symm ⟨x', hx'⟩, by rw [ι.apply_symm_apply]⟩
        have h1 : ∀ i, (ι (b i) : B) * e 1 * star (ι (b i) : B) * ((ι x : B) * e (0 + 1) * y) =
            (ι (b i * ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩) : B) * (e 1 * y) := by
          intro i
          have h2 := hexe (star (b i) * x)
          rw [map_mul, map_star] at h2
          calc (ι (b i) : B) * e 1 * star (ι (b i) : B) * ((ι x : B) * e (0 + 1) * y)
              = (ι (b i) : B) * (e 1 * (star (ι (b i) : B) * (ι x : B)) * e 1) * y := by
                simp only [mul_assoc]
            _ = (ι (b i * ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩) : B) * (e 1 * y) := by
                have h3 : e 1 * (star (ι (b i) : B) * (ι x : B)) * e 1 =
                    (ι ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩ : B) * e 1 := h2
                rw [h3, map_mul]
                simp only [mul_assoc, MulMemClass.coe_mul]
        rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul]
        have h4 := (hcoe x).mpr (hb.isQuasiBasis.2 x x.2)
        have h5 : ∑ i, (ι (b i * ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩) : B) =
            (ι x : B) := by
          have h6 := congrArg (fun w : M.toStarSubalgebra => (ι w : B)) h4
          simp only [map_sum, AddSubmonoidClass.coe_finsetSum] at h6
          exact h6
        rw [h5, mul_assoc]
      | zero => rw [mul_zero]
      | add z w _ _ hz hw => rw [mul_add, hz, hw]
      | smul c z _ hz => rw [mul_smul_comm, hz]
    have h1 : (1 : B) ∈ Submodule.span ℂ {z : B | ∃ x ∈ T (0 + 1), ∃ y ∈ T (0 + 1),
        z = x * e (0 + 1) * y} := by
      rw [ha.span_eq 0]
      exact one_mem (T (0 + 2))
    have := key 1 h1
    rwa [mul_one] at this
  · intro hsum
    refine IsQuasiBasis.isPimsnerPopaBasis ⟨fun i => (b i).2, fun x' hx' => ?_⟩
      h.isIIOneFactor_fst h.isIIOneFactor_snd h.index_ne_top hE
    obtain ⟨x, rfl⟩ : ∃ x : M.toStarSubalgebra, (x : H →L[ℂ] H) = x' := ⟨⟨x', hx'⟩, rfl⟩
    refine (hcoe x).mp (ι.injective (Subtype.coe_injective ?_))
    have hmem : ((ι (∑ i, b i * ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩) : B) -
        (ι x : B)) ∈ T (0 + 1) := sub_mem (ι _).2 (ι x).2
    refine sub_eq_zero.mp (ha.eq_zero_of_mul_e 0 hmem ?_)
    have h1 : ∀ i, (ι (b i * ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩) : B) * e 1 =
        (ι (b i) : B) * e 1 * star (ι (b i) : B) * ((ι x : B) * e 1) := by
      intro i
      have h2 := hexe (star (b i) * x)
      rw [map_mul, map_star] at h2
      have h3 : e 1 * (star (ι (b i) : B) * (ι x : B)) * e 1 =
          (ι ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩ : B) * e 1 := h2
      rw [map_mul]
      calc ((ι (b i) * ι ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩ : T 1) : B) * e 1
          = (ι (b i) : B) * ((ι ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩ : B) * e 1) := by
            simp only [mul_assoc, MulMemClass.coe_mul]
        _ = (ι (b i) : B) * e 1 * star (ι (b i) : B) * ((ι x : B) * e 1) := by
            rw [← h3]
            simp only [mul_assoc]
    show ((ι (∑ i, b i * ⟨E (star (b i) * x), hEmem (star (b i) * x)⟩) : B) - (ι x : B)) *
      e 1 = 0
    rw [sub_mul, map_sum]
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, hsum, one_mul, sub_self]

/-! ### The index: values -/

/-- The index of the identity expectation of a factor `M` onto itself is `1`. -/
theorem kosakiIndex_id [Nontrivial H] (M : VonNeumannAlgebra H) (hM : M.IsFactorB) :
    kosakiIndex M M id = 1 := by
  have hE := ConditionalExpectationSanity.isExpectation_id M
  rw [kosakiIndex_eq_quasiBasisIndex hM hM hE]
  exact (quasiBasisIndex_eq_one_iff hE).mpr rfl

/-- On the zero Hilbert space all operators are equal, so every map is an expectation with the
empty family as a quasi-basis, of sum `0 • 1`: the infimum of the sums of the bases is `0`
there. -/
theorem quasiBasisIndex_of_subsingleton [Subsingleton H] (M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : quasiBasisIndex M E = 0 := by
  refine le_antisymm ?_ zero_le
  refine (iInf₂_le (0 : ℝ≥0) ⟨0, fun _ => 1, ⟨fun _ => one_mem M,
    fun _ _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩).trans ?_
  simp

/-- On the zero Hilbert space every index is `⊤`: the zero algebra is not counted as a factor,
and no index is `0`. -/
theorem kosakiIndex_of_subsingleton [Subsingleton H] (N M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : kosakiIndex N M E = ⊤ :=
  kosakiIndex_eq_top_of_subsingleton

/-- The index of the expectation of all bounded operators onto the scalars given by a faithful
weighted sum of vector states along an orthonormal basis, with weights `w j` of sum `1`, is
`∑ j, (w j)⁻¹`. -/
theorem kosakiIndex_weightedFunctional {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) :
    kosakiIndex (VonNeumannAlgebra.scalarOperators H) (VonNeumannAlgebra.allOperators H)
      (scalarExpectation (weightedFunctional w e)) = ENNReal.ofReal (∑ j, (w j)⁻¹) := by
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  obtain ⟨i⟩ := hι
  have hH : Nontrivial H := ⟨⟨e i, 0, e.orthonormal.ne_zero i⟩⟩
  have hb := isQuasiBasis_scaledUnit hw e
  have hE := ConditionalExpectationSanity.isExpectation_weightedFunctional (fun i => (hw i).le)
    hw1 (fun i => e.orthonormal.1 i)
  have hs : 0 ≤ ∑ j, (w j)⁻¹ := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hw j).le
  have hr : ∑ p, scaledUnit w e p * star (scaledUnit w e p) =
      ((Real.toNNReal (∑ j, (w j)⁻¹) : ℝ≥0) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [sum_scaledUnit_mul_star hw e]
    congr 1
    rw [show ((Real.toNNReal (∑ j, (w j)⁻¹) : ℝ≥0) : ℂ) =
      (((Real.toNNReal (∑ j, (w j)⁻¹) : ℝ≥0) : ℝ) : ℂ) from rfl, Real.coe_toNNReal _ hs]
  rw [kosakiIndex_eq_quasiBasisIndex
    (fun z hz _ => VonNeumannAlgebra.mem_scalarOperators.1 hz)
    VonNeumannAlgebra.isFactor_allOperators hE, quasiBasisIndex_eq hE hb hr]
  rfl

/-- The expectation of the `2 × 2` matrices onto the scalars given by the normalised trace has
index `4`. -/
theorem kosakiIndex_weightedFunctional_half :
    kosakiIndex (VonNeumannAlgebra.scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (VonNeumannAlgebra.allOperators (EuclideanSpace ℂ (Fin 2)))
      (scalarExpectation (weightedFunctional (fun _ => 1 / 2)
        (EuclideanSpace.basisFun (Fin 2) ℂ))) = 4 := by
  rw [kosakiIndex_weightedFunctional _ (fun _ => by norm_num) (by simp)]
  norm_num

/-- The expectation of the `2 × 2` matrices onto the scalars given by the state with eigenvalues
`1/3` and `2/3` has index `9/2`, which is not an integer and not the index of a subfactor of
type `II₁` below `4`. -/
theorem kosakiIndex_weightedFunctional_third :
    kosakiIndex (VonNeumannAlgebra.scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (VonNeumannAlgebra.allOperators (EuclideanSpace ℂ (Fin 2)))
      (scalarExpectation (weightedFunctional ![1 / 3, 2 / 3]
        (EuclideanSpace.basisFun (Fin 2) ℂ))) = ENNReal.ofReal (9 / 2) := by
  rw [kosakiIndex_weightedFunctional _ (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)]
  congr 1
  simp [Fin.sum_univ_two]
  norm_num

/-- On a nonzero finite-dimensional Hilbert space of dimension `n`, the expectation of all
operators onto the scalars given by the normalised trace has index `n ^ 2`. -/
theorem kosakiIndex_normalizedTrace [FiniteDimensional ℂ H] [Nontrivial H] :
    kosakiIndex (VonNeumannAlgebra.scalarOperators H) (VonNeumannAlgebra.allOperators H)
      (scalarExpectation (VonNeumannAlgebra.normalizedTrace H)) =
      (Module.finrank ℂ H : ℝ≥0∞) ^ 2 := by
  set n := Module.finrank ℂ H with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ H)
  have h1 : scalarExpectation (VonNeumannAlgebra.normalizedTrace H) =
      scalarExpectation (weightedFunctional (fun _ : Fin n => (n : ℝ)⁻¹)
        (stdOrthonormalBasis ℂ H)) := by
    funext x
    rw [scalarExpectation, scalarExpectation,
      VonNeumannAlgebra.normalizedTrace_eq_sum (stdOrthonormalBasis ℂ H), weightedFunctional,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vectorFunctional]
    push_cast
    rfl
  rw [h1, kosakiIndex_weightedFunctional _ (fun _ => inv_pos.mpr hn0)
    (by simp [hn0.ne'])]
  simp only [inv_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sq, ENNReal.ofReal_pow hn0.le, ENNReal.ofReal_natCast]

/-- On an infinite-dimensional Hilbert space, every map of all bounded operators to the scalars
has index `⊤`: there is no finite quasi-basis. -/
theorem kosakiIndex_scalarExpectation_eq_top (hH : ¬ FiniteDimensional ℂ H)
    (φ : (H →L[ℂ] H) → ℂ) :
    kosakiIndex (VonNeumannAlgebra.scalarOperators H) (VonNeumannAlgebra.allOperators H)
      (scalarExpectation φ) = ⊤ := by
  have hH' : Nontrivial H := not_subsingleton_iff_nontrivial.1 fun _ => hH inferInstance
  by_cases hE : IsExpectation (VonNeumannAlgebra.scalarOperators H)
      (VonNeumannAlgebra.allOperators H) (scalarExpectation φ)
  · rw [kosakiIndex_eq_quasiBasisIndex
      (fun z hz _ => VonNeumannAlgebra.mem_scalarOperators.1 hz)
      VonNeumannAlgebra.isFactor_allOperators hE]
    unfold quasiBasisIndex
    refine iInf₂_eq_top.mpr fun r hr => ?_
    obtain ⟨n, b, hb, -⟩ := hr
    refine absurd (finiteDimensional_of_forall_eq_sum b (fun i x => φ (star (b i) * x))
      fun x => ?_) hH
    have h := hb.2 x (VonNeumannAlgebra.mem_allOperators x)
    simpa [scalarExpectation] using h
  · exact kosakiIndex_eq_top hE

/-- In dimension at least two the expectation of all bounded operators onto the scalars given by
a vector state has index `⊤`: it is a conditional expectation without a finite quasi-basis,
because it is not faithful. -/
theorem kosakiIndex_vectorFunctional_eq_top {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (i j : ι) (hij : i ≠ j) :
    kosakiIndex (VonNeumannAlgebra.scalarOperators H) (VonNeumannAlgebra.allOperators H)
      (scalarExpectation (vectorFunctional (e i))) = ⊤ := by
  have hH : Nontrivial H := ⟨⟨e i, 0, e.orthonormal.ne_zero i⟩⟩
  have hE := ConditionalExpectationSanity.isExpectation_vectorFunctional (e i)
    (e.orthonormal.1 i)
  rw [kosakiIndex_eq_quasiBasisIndex
    (fun z hz _ => VonNeumannAlgebra.mem_scalarOperators.1 hz)
    VonNeumannAlgebra.isFactor_allOperators hE]
  by_contra h
  obtain ⟨n, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top h
  have hr' : ∑ k, b k * star (b k) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have h1 : (1 : ℝ) ≤ r := hb.one_le hE hr'
  exact ConditionalExpectationSanity.not_isFaithfulOn_vectorFunctional e i j hij
    (hb.isFaithfulOn hE hr' (lt_of_lt_of_le one_pos h1))

/-- The zero map has index `⊤`: it is not a conditional expectation. -/
theorem kosakiIndex_zero [Nontrivial H] (N M : VonNeumannAlgebra H) :
    kosakiIndex N M (fun _ => 0) = ⊤ :=
  kosakiIndex_eq_top fun h => zero_ne_one h.map_one

/-- The identity map has index `⊤` over a proper subalgebra: it is not a conditional expectation
onto it, although it has the one-element family `1` as a quasi-basis. -/
theorem kosakiIndex_id_of_ne (h : N ≠ M) : kosakiIndex N M id = ⊤ :=
  kosakiIndex_eq_top fun hE => h (le_antisymm hE.le fun _ hx => hE.map_mem hx)

/-- A map that does not fix the identity has index `⊤`, whether or not the expansion formula
holds for some family: it is not a conditional expectation. -/
theorem kosakiIndex_eq_top_of_map_one_ne (N M : VonNeumannAlgebra H)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (h : E 1 ≠ 1) : kosakiIndex N M E = ⊤ :=
  kosakiIndex_eq_top fun hE => h hE.map_one

/-- For a factor `M₀` of type `II₁` and a trace `τ` of the `ι × ι` matrices over `M₀`, the
trace-preserving expectation of the matrices onto the diagonal copy of `M₀` has index
`(card ι) ^ 2`. -/
theorem kosakiIndex_traceExpectation_matrixAlgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M₀ : VonNeumannAlgebra H} (hM₀ : M₀.IsIIOneFactor)
    {τ : (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) → ℂ}
    (hτ : (MatrixAmplification.matrixAlgebra ι M₀).IsTrace τ) :
    kosakiIndex (MatrixAmplification.diagonalAlgebra ι M₀)
      (MatrixAmplification.matrixAlgebra ι M₀)
      (VonNeumannAlgebra.traceExpectation (MatrixAmplification.diagonalAlgebra ι M₀) τ) =
      (Fintype.card ι : ℝ≥0∞) ^ 2 := by
  have hH := nontrivial_of_isTrace hτ
  rw [← MatrixAmplification.jonesIndex_diagonalAlgebra_matrixAlgebra ι hM₀.2.2,
    kosakiIndex_eq_quasiBasisIndex (MatrixAmplification.isIIOneFactor_diagonalAlgebra ι hM₀).1
      (MatrixAmplification.isIIOneFactor_matrixAlgebra ι hM₀).1
      (hτ.isExpectation_traceExpectation
        (MatrixAmplification.diagonalAlgebra_le_matrixAlgebra ι))]
  exact (jonesIndex_eq_quasiBasisIndex_traceExpectation
    (fun _ _ _ _ hM hNM hτ h =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
    (MatrixAmplification.isIIOneFactor_diagonalAlgebra ι hM₀).1
    (MatrixAmplification.isIIOneFactor_matrixAlgebra ι hM₀).1
    (MatrixAmplification.diagonalAlgebra_le_matrixAlgebra ι) hτ).symm

/-- If a group `G` is the disjoint union of `n` left cosets of a subgroup `Λ`, and the von
Neumann algebras `L(Λ)` and `L(G)` are factors, the trace-preserving expectation of `L(G)` onto
`L(Λ)` has index `n`; no matrix units are involved. -/
theorem kosakiIndex_traceExpectation_groupVN_of_cosets {G : Type*} [Group G] (Λ : Subgroup G)
    (hΛ : (GroupVonNeumann.groupVN Λ).IsFactorB)
    (hG : (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsFactorB)
    {n : ℕ} (r : Fin n → G) (hr : ∀ k : G, ∃! i, (r i)⁻¹ * k ∈ Λ) :
    kosakiIndex (GroupVonNeumann.groupVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (VonNeumannAlgebra.traceExpectation (GroupVonNeumann.groupVN Λ)
        GroupVonNeumann.groupTrace) = n := by
  have hH : Nontrivial (GroupVonNeumann.GroupL2 G) :=
    nontrivial_of_isTrace (GroupVonNeumann.isTrace_groupVN (⊤ : Subgroup G))
  have hE := (GroupVonNeumann.isTrace_groupVN (⊤ : Subgroup G)).isExpectation_traceExpectation
    (GroupVonNeumann.groupVN_mono (le_top : Λ ≤ ⊤))
  have hb : IsQuasiBasis (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (VonNeumannAlgebra.traceExpectation (GroupVonNeumann.groupVN Λ) GroupVonNeumann.groupTrace)
      (fun i => GroupVonNeumann.leftRegular G (r i)) :=
    ⟨fun i => GroupVonNeumann.leftRegular_mem_groupVN (Subgroup.mem_top (r i)),
      fun _ hx => GroupVonNeumann.sum_leftRegular_mul_traceExpectation Λ r hr hx⟩
  have hs : ∑ i, GroupVonNeumann.leftRegular G (r i) * star (GroupVonNeumann.leftRegular G (r i))
      = (((n : ℝ≥0) : ℂ)) • (1 : GroupVonNeumann.GroupL2 G →L[ℂ] GroupVonNeumann.GroupL2 G) := by
    rw [GroupVonNeumann.sum_leftRegular_mul_star r]
    norm_cast
  rw [kosakiIndex_eq_quasiBasisIndex hΛ hG hE, quasiBasisIndex_eq hE hb hs]
  norm_cast

/-- **The index of a subgroup.** For a subgroup `Λ` of finite index in a group `G` such that the
von Neumann algebras `L(Λ)` and `L(G)` are factors, the trace-preserving expectation of `L(G)`
onto `L(Λ)` has index `[G : Λ]`. -/
theorem kosakiIndex_traceExpectation_groupVN {G : Type*} [Group G] (Λ : Subgroup G)
    [Λ.FiniteIndex] (hΛ : (GroupVonNeumann.groupVN Λ).IsFactorB)
    (hG : (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsFactorB) :
    kosakiIndex (GroupVonNeumann.groupVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (VonNeumannAlgebra.traceExpectation (GroupVonNeumann.groupVN Λ)
        GroupVonNeumann.groupTrace) = Λ.index := by
  have : Finite (G ⧸ Λ) := Subgroup.finite_quotient_of_finiteIndex
  let e : Fin Λ.index ≃ G ⧸ Λ := (Finite.equivFin (G ⧸ Λ)).symm
  refine kosakiIndex_traceExpectation_groupVN_of_cosets Λ hΛ hG (fun i => (e i).out) fun k => ?_
  have key : ∀ i, ((e i).out)⁻¹ * k ∈ Λ ↔ e i = QuotientGroup.mk k := by
    intro i
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  exact ⟨e.symm (QuotientGroup.mk k), (key _).mpr (e.apply_symm_apply _), fun i hi => by
    rw [← (key i).mp hi, Equiv.symm_apply_apply]⟩

open GroupVonNeumann in
/-- **A subfactor of index two.** In the affine group of the rational line, the
trace-preserving expectation of the von Neumann algebra of the whole group onto that of the
orientation-preserving maps, both factors of type `II₁`, has index `2`. -/
theorem kosakiIndex_traceExpectation_posAffine :
    kosakiIndex (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)))
      (VonNeumannAlgebra.traceExpectation (groupVN posAffine) groupTrace) = 2 := by
  obtain ⟨h1, h2, h3, -⟩ := isPimsnerPopaBasis_posAffine
  have hH := nontrivial_of_isTrace (isTrace_groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)))
  rw [kosakiIndex_eq_quasiBasisIndex h1.1 h2.1
    ((isTrace_groupVN ⊤).isExpectation_traceExpectation (groupVN_mono le_top))]
  exact (jonesIndex_eq_quasiBasisIndex_traceExpectation
    (fun _ _ _ _ hM hNM hτ h =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
    h1.1 h2.1 (groupVN_mono le_top) (isTrace_groupVN ⊤)).symm.trans h3

open GroupVonNeumann in
/-- **An orthonormal basis of length the index.** If a group `G` is the disjoint union of `n`
left cosets `(r i) Λ` of a subgroup `Λ`, with `L(Λ)` and `L(G)` factors of type `II₁`, the basis
`b` of `L(G)` over `L(Λ)` formed by the translations by the `r i` is orthonormal for the
trace-preserving expectation `E`, that is `E (star (b i) * b j)` is `1` for `i = j` and `0`
otherwise, and its length `n` is the index of `E`. -/
theorem isPimsnerPopaBasis_leftRegular_orthonormal {G : Type*} [Group G] (Λ : Subgroup G)
    (hΛ : (groupVN Λ).IsIIOneFactor) (hG : (groupVN (⊤ : Subgroup G)).IsIIOneFactor)
    {n : ℕ} (r : Fin n → G) (hr : ∀ k : G, ∃! i, (r i)⁻¹ * k ∈ Λ) :
    IsPimsnerPopaBasis (groupVN Λ) (groupVN (⊤ : Subgroup G)) groupTrace
        (VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace)
        (fun i => leftRegular G (r i)) ∧
      (∀ i j, VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace
        (star (leftRegular G (r i)) * leftRegular G (r j)) = if i = j then 1 else 0) ∧
      kosakiIndex (groupVN Λ) (groupVN (⊤ : Subgroup G))
        (VonNeumannAlgebra.traceExpectation (groupVN Λ) groupTrace) = n := by
  have hb := isPimsnerPopaBasis_leftRegular Λ hΛ hG r hr
  refine ⟨hb, fun i j => ?_,
    kosakiIndex_traceExpectation_groupVN_of_cosets Λ hΛ.1 hG.1 r hr⟩
  obtain ⟨h1, h0, -⟩ :=
    ConditionalExpectationSanity.map_leftRegular_of_isConditionalExpectation Λ
      hb.isConditionalExpectation
  rw [star_leftRegular, ← leftRegular_mul]
  split_ifs with hij
  · subst hij
    rw [inv_mul_cancel, h1 1 (one_mem Λ), leftRegular_one]
  · refine h0 _ fun hmem => hij ?_
    obtain ⟨k, -, hk⟩ := hr (r j)
    have hj : (r j)⁻¹ * r j ∈ Λ := by rw [inv_mul_cancel]; exact one_mem Λ
    rw [hk i hmem, hk j hj]

/-! ### The index: the guard on factors -/

/-- **The index is an index of factors.** When `N` or `M` is not a factor the value is `⊤` by
default, whatever the map: there the sum `∑ i, b i * star (b i)` of a quasi-basis is central in
`M` but need not be a scalar. -/
theorem kosakiIndex_eq_top_of_not_isFactor (N M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) (h : ¬ (N.IsFactorB ∧ M.IsFactorB)) :
    kosakiIndex N M E = ⊤ :=
  Subfactor.kosakiIndex_eq_top_of_not_isFactor h

/-- **The guard, for the identity.** On a von Neumann algebra `M` that is not a factor the
identity is a conditional expectation of `M` onto itself and the one-element family `1` is a
quasi-basis for it, with sum `1`; the index is nevertheless `⊤`, not `1`: the index is that of
Kosaki, for factors. -/
theorem kosakiIndex_id_of_not_isFactor [Nontrivial H] {M : VonNeumannAlgebra H}
    (hM : ¬ M.IsFactorB) :
    IsExpectation M M id ∧ IsQuasiBasis M id (fun _ : Fin 1 => (1 : H →L[ℂ] H)) ∧
      quasiBasisIndex M id = 1 ∧ kosakiIndex M M id = ⊤ := by
  have hE : IsExpectation M M id :=
    ⟨le_rfl, fun _ hx => hx, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h,
      fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨hE, ⟨fun _ => one_mem M, fun x _ => by simp⟩, (quasiBasisIndex_eq_one_iff hE).mpr rfl,
    Subfactor.kosakiIndex_eq_top_of_not_isFactor fun h => hM h.1⟩

open GroupVonNeumann in
/-- Concretely, the von Neumann algebra of a commutative group with more than one element is not
a factor: its identity expectation has index `⊤`, although the one-element family `1` is a
quasi-basis of sum `1`, so that the infimum over the quasi-bases is `1`. -/
theorem kosakiIndex_id_groupVN_of_comm {G : Type*} [CommGroup G] {g : G} (hg : g ≠ 1) :
    kosakiIndex (groupVN (⊤ : Subgroup G)) (groupVN (⊤ : Subgroup G)) id = ⊤ ∧
      quasiBasisIndex (groupVN (⊤ : Subgroup G)) id = 1 := by
  have hH : Nontrivial (GroupL2 G) := nontrivial_of_isTrace (isTrace_groupVN (⊤ : Subgroup G))
  have h := kosakiIndex_id_of_not_isFactor
    (VonNeumannAlgebra.FactorSanity.not_isFactor_groupVN_of_comm hg)
  exact ⟨h.2.2.2, h.2.2.1⟩

/-- **The guard, for the diagonal.** Let `p` be a projection and `u` a self-adjoint unitary with
`u * p * u = 1 - p`, and let `D` be the von Neumann algebra of the operators that commute with
`p`. The map `x ↦ p * x * p + (1 - p) * x * (1 - p)` is a conditional expectation of all bounded
operators onto `D`, and the family `1, u` is a quasi-basis for it with `1 * 1⋆ + u * u⋆ = 2`; but
`D` is not a factor, and the index is `⊤`, not `2`. -/
theorem kosakiIndex_pinching [Nontrivial H] {p u : H →L[ℂ] H} (hp : star p = p)
    (hpp : p * p = p) (hu : star u = u) (huu : u * u = 1) (hupu : u * p * u = 1 - p) :
    IsExpectation (VonNeumannAlgebra.ofCommutant {p}) (VonNeumannAlgebra.allOperators H)
        (fun x => p * x * p + (1 - p) * x * (1 - p)) ∧
      IsQuasiBasis (VonNeumannAlgebra.allOperators H)
        (fun x => p * x * p + (1 - p) * x * (1 - p)) ![1, u] ∧
      quasiBasisIndex (VonNeumannAlgebra.allOperators H)
        (fun x => p * x * p + (1 - p) * x * (1 - p)) = 2 ∧
      ¬ (VonNeumannAlgebra.ofCommutant {p}).IsFactorB ∧
      kosakiIndex (VonNeumannAlgebra.ofCommutant {p}) (VonNeumannAlgebra.allOperators H)
        (fun x => p * x * p + (1 - p) * x * (1 - p)) = ⊤ := by
  have hS : ∀ g ∈ ({p} : Set (H →L[ℂ] H)), star g ∈ ({p} : Set (H →L[ℂ] H)) := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg ⊢
    rw [hg, hp]
  have hmem : ∀ {a : H →L[ℂ] H}, a ∈ VonNeumannAlgebra.ofCommutant {p} ↔ p * a = a * p := by
    intro a
    rw [VonNeumannAlgebra.mem_ofCommutant_of_star_mem hS]
    exact ⟨fun h => h p rfl, fun h g hg => by rw [Set.mem_singleton_iff.1 hg, h]⟩
  have hq : star (1 - p) = 1 - p := by rw [star_sub, star_one, hp]
  have hqq : (1 - p) * (1 - p) = 1 - p := by
    rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hpp, sub_self, sub_zero]
  have hpq : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hpp, sub_self]
  have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  have hne : ∀ c : ℂ, p ≠ c • (1 : H →L[ℂ] H) := by
    intro c hc
    have hinj := smul_left_injective ℂ (one_ne_zero (α := H →L[ℂ] H))
    have h1 : c * c = c := by
      apply hinj
      show (c * c) • (1 : H →L[ℂ] H) = c • 1
      rw [← smul_smul, ← smul_one_mul c (c • (1 : H →L[ℂ] H)), ← hc, hpp]
    have h2 : c + c = 1 := by
      apply hinj
      show (c + c) • (1 : H →L[ℂ] H) = (1 : ℂ) • 1
      have h3 : u * p * u = p := by
        rw [hc, mul_smul_comm, mul_one, smul_mul_assoc, huu]
      rw [add_smul, one_smul, ← hc]
      rw [h3] at hupu
      exact eq_sub_iff_add_eq.mp hupu
    have h4 : c = 1 / 2 := by linear_combination (1 / 2 : ℂ) * h2
    rw [h4] at h1
    norm_num at h1
  have hE : IsExpectation (VonNeumannAlgebra.ofCommutant {p}) (VonNeumannAlgebra.allOperators H)
      (fun x => p * x * p + (1 - p) * x * (1 - p)) := by
    refine ⟨VonNeumannAlgebra.le_allOperators _, fun x _ => hmem.mpr ?_, fun x _ y _ => ?_,
      fun c x _ => ?_, fun x _ hx => ?_, fun a ha x _ b hb => ?_, fun a ha => ?_⟩
    · rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, hpp, ← mul_assoc, ← mul_assoc, hpq,
        zero_mul, zero_mul, add_zero, mul_assoc (p * x) p p, hpp, mul_assoc _ (1 - p) p, hqp,
        mul_zero, add_zero]
    · simp only [mul_add, add_mul]
      abel
    · simp only [mul_smul_comm, smul_mul_assoc, smul_add]
    · exact add_nonneg (IsSelfAdjoint.conjugate_nonneg hx hp)
        (IsSelfAdjoint.conjugate_nonneg hx hq)
    · have ha' := hmem.mp ha
      have hb' := hmem.mp hb
      have haq : (1 - p) * a = a * (1 - p) := by rw [sub_mul, mul_sub, one_mul, mul_one, ha']
      have hbq : (1 - p) * b = b * (1 - p) := by rw [sub_mul, mul_sub, one_mul, mul_one, hb']
      show p * (a * x * b) * p + (1 - p) * (a * x * b) * (1 - p) =
        a * (p * x * p + (1 - p) * x * (1 - p)) * b
      rw [mul_add, add_mul]
      congr 1
      · calc p * (a * x * b) * p = (p * a) * x * (b * p) := by simp only [mul_assoc]
          _ = (a * p) * x * (p * b) := by rw [ha', hb']
          _ = a * (p * x * p) * b := by simp only [mul_assoc]
      · calc (1 - p) * (a * x * b) * (1 - p) = ((1 - p) * a) * x * (b * (1 - p)) := by
              simp only [mul_assoc]
          _ = (a * (1 - p)) * x * ((1 - p) * b) := by rw [haq, hbq]
          _ = a * ((1 - p) * x * (1 - p)) * b := by simp only [mul_assoc]
    · have ha' := hmem.mp ha
      show p * a * p + (1 - p) * a * (1 - p) = a
      have haq : (1 - p) * a = a * (1 - p) := by rw [sub_mul, mul_sub, one_mul, mul_one, ha']
      rw [ha', haq, mul_assoc, hpp, mul_assoc, hqq, ← mul_add, add_sub_cancel, mul_one]
  have huq : u * (1 - p) * u = p := by
    rw [mul_sub, mul_one, sub_mul, huu, hupu, sub_sub_cancel]
  have hb : IsQuasiBasis (VonNeumannAlgebra.allOperators H)
      (fun x => p * x * p + (1 - p) * x * (1 - p)) ![1, u] := by
    refine ⟨fun i => VonNeumannAlgebra.mem_allOperators _, fun x _ => ?_⟩
    rw [Fin.sum_univ_two]
    show 1 * (p * (star 1 * x) * p + (1 - p) * (star 1 * x) * (1 - p)) +
      u * (p * (star u * x) * p + (1 - p) * (star u * x) * (1 - p)) = x
    rw [star_one, one_mul, one_mul, hu, mul_add]
    have h1 : u * (p * (u * x) * p) = (1 - p) * x * p := by
      calc u * (p * (u * x) * p) = (u * p * u) * x * p := by simp only [mul_assoc]
        _ = (1 - p) * x * p := by rw [hupu]
    have h2 : u * ((1 - p) * (u * x) * (1 - p)) = p * x * (1 - p) := by
      calc u * ((1 - p) * (u * x) * (1 - p)) = (u * (1 - p) * u) * x * (1 - p) := by
            simp only [mul_assoc]
        _ = p * x * (1 - p) := by rw [huq]
    rw [h1, h2]
    have : p * x * p + (1 - p) * x * (1 - p) + ((1 - p) * x * p + p * x * (1 - p)) =
        (p + (1 - p)) * x * (p + (1 - p)) := by
      simp only [mul_add, add_mul]
      abel
    rw [this, add_sub_cancel, one_mul, mul_one]
  have hsum : ∑ i, (![1, u] : Fin 2 → H →L[ℂ] H) i * star ((![1, u] : Fin 2 → H →L[ℂ] H) i) =
      (((2 : ℝ≥0) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Fin.sum_univ_two]
    show 1 * star 1 + u * star u = _
    rw [star_one, one_mul, hu, huu]
    norm_num [two_smul]
  have hD := VonNeumannAlgebra.FactorSanity.not_isFactor_ofCommutant_singleton hp hne
  refine ⟨hE, hb, ?_, hD, Subfactor.kosakiIndex_eq_top_of_not_isFactor fun h => hD h.1⟩
  have := quasiBasisIndex_eq hE hb hsum
  simpa using this

/-- The diagonal of the `2 × 2` matrices: for the projection `p` onto the first coordinate of
`ℂ²` and the operator `u` that exchanges the two coordinates, the hypotheses of
`kosakiIndex_pinching` hold. So the expectation of the `2 × 2` matrices onto the diagonal
matrices, which has the quasi-basis `1, u` with sum `2`, has index `⊤`: the diagonal is no
factor. -/
theorem kosakiIndex_pinching_euclidean :
    ∃ p u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (star p = p ∧ p * p = p ∧ star u = u ∧ u * u = 1 ∧ u * p * u = 1 - p) ∧
      IsExpectation (VonNeumannAlgebra.ofCommutant {p}) (VonNeumannAlgebra.allOperators _)
        (fun x => p * x * p + (1 - p) * x * (1 - p)) ∧
      quasiBasisIndex (VonNeumannAlgebra.allOperators _)
        (fun x => p * x * p + (1 - p) * x * (1 - p)) = 2 ∧
      kosakiIndex (VonNeumannAlgebra.ofCommutant {p}) (VonNeumannAlgebra.allOperators _)
        (fun x => p * x * p + (1 - p) * x * (1 - p)) = ⊤ := by
  have hP : star (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hPP : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hU : star (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hUU : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hUPU : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] * !![0, 1; 1, 0] =
      1 - !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, 0],
    Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0], ?_⟩
  have h1 : star (Matrix.toEuclideanCLM (𝕜 := ℂ) (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, 0] := by rw [← map_star, hP]
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, 0] =
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, 0] := by rw [← map_mul, hPP]
  have h3 : star (Matrix.toEuclideanCLM (𝕜 := ℂ) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0] := by rw [← map_star, hU]
  have h4 : Matrix.toEuclideanCLM (𝕜 := ℂ) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0] = 1 := by rw [← map_mul, hUU, map_one]
  have h5 : Matrix.toEuclideanCLM (𝕜 := ℂ) (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, 0] *
      Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 1, 0] =
      1 - Matrix.toEuclideanCLM (𝕜 := ℂ) !![1, 0; 0, 0] := by
    rw [← map_mul, ← map_mul, hUPU, map_sub, map_one]
  have h6 := kosakiIndex_pinching h1 h2 h3 h4 h5
  exact ⟨⟨h1, h2, h3, h4, h5⟩, h6.1, h6.2.2.1, h6.2.2.2.2⟩

/-- **The guard, for the larger algebra.** Let `p` be a projection and `u` a self-adjoint unitary
with `u * p * u = 1 - p`; let `M` be the von Neumann algebra of the operators that commute with
`p`, and `N` that of the operators that commute with `p` and with `u`. The average
`x ↦ 2⁻¹ • (x + u * x * u)` is a conditional expectation of `M` onto `N`, and the family
`1, p - (1 - p)` is a quasi-basis for it, with sum `2`. Here `N` is a factor, but `M` is not:
`p` is in its centre. So the index is `⊤`, not `2`: the guard on the larger algebra decides
alone. -/
theorem kosakiIndex_average [Nontrivial H] {p u : H →L[ℂ] H} (hp : star p = p)
    (hpp : p * p = p) (hu : star u = u) (huu : u * u = 1) (hupu : u * p * u = 1 - p) :
    IsExpectation (VonNeumannAlgebra.ofCommutant {p, u}) (VonNeumannAlgebra.ofCommutant {p})
        (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) ∧
      IsQuasiBasis (VonNeumannAlgebra.ofCommutant {p})
        (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) ![1, p - (1 - p)] ∧
      quasiBasisIndex (VonNeumannAlgebra.ofCommutant {p})
        (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) = 2 ∧
      (VonNeumannAlgebra.ofCommutant {p, u}).IsFactorB ∧
      ¬ (VonNeumannAlgebra.ofCommutant {p}).IsFactorB ∧
      kosakiIndex (VonNeumannAlgebra.ofCommutant {p, u}) (VonNeumannAlgebra.ofCommutant {p})
        (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) = ⊤ := by
  have hS1 : ∀ g ∈ ({p} : Set (H →L[ℂ] H)), star g ∈ ({p} : Set (H →L[ℂ] H)) := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg ⊢
    rw [hg, hp]
  have hS2 : ∀ g ∈ ({p, u} : Set (H →L[ℂ] H)), star g ∈ ({p, u} : Set (H →L[ℂ] H)) := by
    intro g hg
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
    rcases hg with h | h
    · exact Or.inl (by rw [h, hp])
    · exact Or.inr (by rw [h, hu])
  have hmemM : ∀ {a : H →L[ℂ] H}, a ∈ VonNeumannAlgebra.ofCommutant {p} ↔ p * a = a * p := by
    intro a
    rw [VonNeumannAlgebra.mem_ofCommutant_of_star_mem hS1]
    exact ⟨fun h => h p rfl, fun h g hg => by rw [Set.mem_singleton_iff.1 hg, h]⟩
  have hmemN : ∀ {a : H →L[ℂ] H}, a ∈ VonNeumannAlgebra.ofCommutant {p, u} ↔
      p * a = a * p ∧ u * a = a * u := by
    intro a
    rw [VonNeumannAlgebra.mem_ofCommutant_of_star_mem hS2]
    refine ⟨fun h => ⟨h p (Or.inl rfl), h u (Or.inr rfl)⟩, fun h g hg => ?_⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with h' | h'
    · rw [h', h.1]
    · rw [h', h.2]
  have hpu : p * u = u * (1 - p) := by
    calc p * u = u * u * p * u := by rw [huu, one_mul]
      _ = u * (u * p * u) := by simp only [mul_assoc]
      _ = u * (1 - p) := by rw [hupu]
  have hup : u * p = (1 - p) * u := by
    calc u * p = u * p * (u * u) := by rw [huu, mul_one]
      _ = u * p * u * u := by simp only [mul_assoc]
      _ = (1 - p) * u := by rw [hupu]
  have hne : ∀ c : ℂ, p ≠ c • (1 : H →L[ℂ] H) := by
    intro c hc
    have hinj := smul_left_injective ℂ (one_ne_zero (α := H →L[ℂ] H))
    have h1 : c * c = c := by
      apply hinj
      show (c * c) • (1 : H →L[ℂ] H) = c • 1
      rw [← smul_smul, ← smul_one_mul c (c • (1 : H →L[ℂ] H)), ← hc, hpp]
    have h2 : c + c = 1 := by
      apply hinj
      show (c + c) • (1 : H →L[ℂ] H) = (1 : ℂ) • 1
      have h3 : u * p * u = p := by
        rw [hc, mul_smul_comm, mul_one, smul_mul_assoc, huu]
      rw [add_smul, one_smul, ← hc]
      rw [h3] at hupu
      exact eq_sub_iff_add_eq.mp hupu
    have h4 : c = 1 / 2 := by linear_combination (1 / 2 : ℂ) * h2
    rw [h4] at h1
    norm_num at h1
  have hE : IsExpectation (VonNeumannAlgebra.ofCommutant {p, u})
      (VonNeumannAlgebra.ofCommutant {p}) (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) := by
    refine ⟨fun a ha => hmemM.mpr (hmemN.mp ha).1, fun x hx => hmemN.mpr ⟨?_, ?_⟩,
      fun x _ y _ => ?_, fun c x _ => ?_, fun x _ hx => ?_, fun a ha x _ b hb => ?_,
      fun a ha => ?_⟩
    · have hx' := hmemM.mp hx
      have hxq : (1 - p) * x = x * (1 - p) := by rw [sub_mul, mul_sub, one_mul, mul_one, hx']
      have h1 : p * (u * x * u) = u * x * u * p := by
        calc p * (u * x * u) = p * u * x * u := by simp only [mul_assoc]
          _ = u * ((1 - p) * x) * u := by rw [hpu]; simp only [mul_assoc]
          _ = u * x * ((1 - p) * u) := by rw [hxq]; simp only [mul_assoc]
          _ = u * x * u * p := by rw [← hup]; simp only [mul_assoc]
      show p * ((2⁻¹ : ℂ) • (x + u * x * u)) = (2⁻¹ : ℂ) • (x + u * x * u) * p
      rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hx', h1]
    · have h1 : u * (u * x * u) = x * u := by
        calc u * (u * x * u) = u * u * x * u := by simp only [mul_assoc]
          _ = x * u := by rw [huu, one_mul]
      have h2 : u * x * u * u = u * x := by
        calc u * x * u * u = u * x * (u * u) := by simp only [mul_assoc]
          _ = u * x := by rw [huu, mul_one]
      show u * ((2⁻¹ : ℂ) • (x + u * x * u)) = (2⁻¹ : ℂ) • (x + u * x * u) * u
      rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1, h2, add_comm]
    · show (2⁻¹ : ℂ) • (x + y + u * (x + y) * u) =
        (2⁻¹ : ℂ) • (x + u * x * u) + (2⁻¹ : ℂ) • (y + u * y * u)
      rw [← smul_add, mul_add, add_mul]
      congr 1
      abel
    · show (2⁻¹ : ℂ) • (c • x + u * (c • x) * u) = c • (2⁻¹ : ℂ) • (x + u * x * u)
      rw [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm]
    · have h1 : (0 : H →L[ℂ] H) ≤ x + u * x * u :=
        add_nonneg hx (IsSelfAdjoint.conjugate_nonneg hx hu)
      show 0 ≤ (2⁻¹ : ℂ) • (x + u * x * u)
      have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.coe_smul]
      exact smul_nonneg (by norm_num) h1
    · have ha' := (hmemN.mp ha).2
      have hb' := (hmemN.mp hb).2
      show (2⁻¹ : ℂ) • (a * x * b + u * (a * x * b) * u) =
        a * ((2⁻¹ : ℂ) • (x + u * x * u)) * b
      have h1 : u * (a * x * b) * u = a * (u * x * u) * b := by
        calc u * (a * x * b) * u = u * a * x * (b * u) := by simp only [mul_assoc]
          _ = a * u * x * (u * b) := by rw [ha', hb']
          _ = a * (u * x * u) * b := by simp only [mul_assoc]
      rw [h1, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    · have ha' := (hmemN.mp ha).2
      show (2⁻¹ : ℂ) • (a + u * a * u) = a
      have h1 : u * a * u = a := by
        calc u * a * u = a * (u * u) := by rw [ha', mul_assoc]
          _ = a := by rw [huu, mul_one]
      rw [h1, ← two_smul ℂ a, smul_smul]
      norm_num
  have hv : u * (p - (1 - p)) = -((p - (1 - p)) * u) := by
    rw [mul_sub, sub_mul, hup, ← hpu]
    abel
  have hvs : star (p - (1 - p)) = p - (1 - p) := by
    rw [star_sub, star_sub, star_one, hp]
  have hvv : (p - (1 - p)) * (p - (1 - p)) = 1 := by
    have : p - (1 - p) = 2 • p - 1 := by rw [two_smul]; abel
    rw [this, mul_sub, sub_mul, sub_mul, mul_one, one_mul, one_mul, smul_mul_assoc,
      mul_smul_comm, hpp]
    rw [two_smul, two_smul]
    abel
  have hb : IsQuasiBasis (VonNeumannAlgebra.ofCommutant {p})
      (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) ![1, p - (1 - p)] := by
    refine ⟨fun i => ?_, fun x _ => ?_⟩
    · fin_cases i
      · exact one_mem _
      · refine hmemM.mpr ?_
        show p * (p - (1 - p)) = (p - (1 - p)) * p
        rw [mul_sub, sub_mul, mul_sub, sub_mul, mul_one, one_mul]
    · rw [Fin.sum_univ_two]
      show 1 * ((2⁻¹ : ℂ) • (star 1 * x + u * (star 1 * x) * u)) +
        (p - (1 - p)) * ((2⁻¹ : ℂ) • (star (p - (1 - p)) * x +
          u * (star (p - (1 - p)) * x) * u)) = x
      have h1 : (p - (1 - p)) * (u * ((p - (1 - p)) * x) * u) = -(u * x * u) := by
        calc (p - (1 - p)) * (u * ((p - (1 - p)) * x) * u)
            = (p - (1 - p)) * (u * (p - (1 - p))) * x * u := by simp only [mul_assoc]
          _ = -((p - (1 - p)) * (p - (1 - p)) * u * x * u) := by
              rw [hv]
              simp only [mul_neg, neg_mul, mul_assoc]
          _ = -(u * x * u) := by rw [hvv, one_mul]
      rw [star_one, one_mul, one_mul, hvs, mul_smul_comm, mul_add, ← mul_assoc, hvv, one_mul,
        h1, ← smul_add]
      have : x + u * x * u + (x + -(u * x * u)) = (2 : ℂ) • x := by
        rw [two_smul]
        abel
      rw [this, smul_smul]
      norm_num
  have hsum : ∑ i, (![1, p - (1 - p)] : Fin 2 → H →L[ℂ] H) i *
      star ((![1, p - (1 - p)] : Fin 2 → H →L[ℂ] H) i) =
      (((2 : ℝ≥0) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [Fin.sum_univ_two]
    show 1 * star 1 + (p - (1 - p)) * star (p - (1 - p)) = _
    rw [star_one, one_mul, hvs, hvv]
    norm_num [two_smul]
  have hpup : p * u * p = 0 := by
    rw [hpu, mul_assoc, sub_mul, one_mul, hpp, sub_self, mul_zero]
  have hN : (VonNeumannAlgebra.ofCommutant {p, u}).IsFactorB := by
    intro z hz hz'
    obtain ⟨hzp, hzu⟩ := hmemN.mp hz
    rw [VonNeumannAlgebra.mem_commutant_iff] at hz'
    have hΦ : ∀ t : H →L[ℂ] H, p * t * p + u * (p * t * p) * u ∈
        VonNeumannAlgebra.ofCommutant {p, u} := by
      intro t
      refine hmemN.mpr ⟨?_, ?_⟩
      · rw [mul_add, add_mul]
        congr 1
        · simp only [mul_assoc, hpp]
          rw [← mul_assoc p p, hpp]
        · calc p * (u * (p * t * p) * u) = p * u * p * (t * p * u) := by simp only [mul_assoc]
            _ = u * (p * t) * (p * u * p) := by rw [hpup, zero_mul, mul_zero]
            _ = u * (p * t * p) * u * p := by simp only [mul_assoc]
      · rw [mul_add, add_mul]
        rw [add_comm]
        congr 1
        · calc u * (u * (p * t * p) * u) = u * u * (p * t * p) * u := by simp only [mul_assoc]
            _ = p * t * p * u := by rw [huu, one_mul]
        · calc u * (p * t * p) = u * (p * t * p) * (u * u) := by rw [huu, mul_one]
            _ = u * (p * t * p) * u * u := by simp only [mul_assoc]
    have h1 : ∀ t : H →L[ℂ] H, z * (p * t * p) = p * t * p * z := by
      intro t
      have h := hz' _ (hΦ t)
      have h2 : p * (p * t * p + u * (p * t * p) * u) * p = p * t * p := by
        rw [mul_add, add_mul]
        have : p * (u * (p * t * p) * u) * p = 0 := by
          calc p * (u * (p * t * p) * u) * p = p * u * p * (t * (p * u * p)) := by
                simp only [mul_assoc]
            _ = 0 := by rw [hpup, zero_mul]
        rw [this, add_zero]
        simp only [mul_assoc, hpp]
        rw [← mul_assoc p p, hpp]
      calc z * (p * t * p) = z * (p * (p * t * p + u * (p * t * p) * u) * p) := by rw [h2]
        _ = p * (z * (p * t * p + u * (p * t * p) * u)) * p := by
            rw [← mul_assoc p z, hzp]; simp only [mul_assoc]
        _ = p * ((p * t * p + u * (p * t * p) * u) * z) * p := by rw [h]
        _ = p * (p * t * p + u * (p * t * p) * u) * (z * p) := by simp only [mul_assoc]
        _ = p * (p * t * p + u * (p * t * p) * u) * (p * z) := by rw [hzp]
        _ = p * (p * t * p + u * (p * t * p) * u) * p * z := by simp only [mul_assoc]
        _ = p * t * p * z := by rw [h2]
    have h2 : ∀ t : H →L[ℂ] H, z * t = t * z := by
      intro t
      have e1 := h1 t
      have e2 : z * ((1 - p) * t * (1 - p)) = (1 - p) * t * (1 - p) * z := by
        have := h1 (u * t * u)
        have hq : (1 - p) * t * (1 - p) = u * (p * (u * t * u) * p) * u := by
          calc (1 - p) * t * (1 - p) = (u * p * u) * t * (u * p * u) := by rw [hupu]
            _ = u * (p * (u * t * u) * p) * u := by simp only [mul_assoc]
        rw [hq]
        calc z * (u * (p * (u * t * u) * p) * u) = u * (z * (p * (u * t * u) * p)) * u := by
              rw [← mul_assoc u z, hzu]; simp only [mul_assoc]
          _ = u * (p * (u * t * u) * p * z) * u := by rw [this]
          _ = u * (p * (u * t * u) * p) * (z * u) := by simp only [mul_assoc]
          _ = u * (p * (u * t * u) * p) * (u * z) := by rw [hzu]
          _ = u * (p * (u * t * u) * p) * u * z := by simp only [mul_assoc]
      have e3 : z * (p * t * (1 - p)) = p * t * (1 - p) * z := by
        have := h1 (t * u)
        have hq : p * t * (1 - p) = p * (t * u) * p * u := by
          calc p * t * (1 - p) = p * t * (u * p * u) := by rw [hupu]
            _ = p * (t * u) * p * u := by simp only [mul_assoc]
        rw [hq]
        calc z * (p * (t * u) * p * u) = z * (p * (t * u) * p) * u := by simp only [mul_assoc]
          _ = p * (t * u) * p * z * u := by rw [this]
          _ = p * (t * u) * p * (z * u) := by simp only [mul_assoc]
          _ = p * (t * u) * p * (u * z) := by rw [hzu]
          _ = p * (t * u) * p * u * z := by simp only [mul_assoc]
      have e4 : z * ((1 - p) * t * p) = (1 - p) * t * p * z := by
        have := h1 (u * t)
        have hq : (1 - p) * t * p = u * (p * (u * t) * p) := by
          calc (1 - p) * t * p = (u * p * u) * t * p := by rw [hupu]
            _ = u * (p * (u * t) * p) := by simp only [mul_assoc]
        rw [hq]
        calc z * (u * (p * (u * t) * p)) = u * (z * (p * (u * t) * p)) := by
              rw [← mul_assoc u z, hzu]; simp only [mul_assoc]
          _ = u * (p * (u * t) * p * z) := by rw [this]
          _ = u * (p * (u * t) * p) * z := by simp only [mul_assoc]
      have ht : t = p * t * p + p * t * (1 - p) + (1 - p) * t * p + (1 - p) * t * (1 - p) := by
        have : p * t * p + p * t * (1 - p) + (1 - p) * t * p + (1 - p) * t * (1 - p) =
            (p + (1 - p)) * t * (p + (1 - p)) := by
          simp only [mul_add, add_mul]
          abel
        rw [this, add_sub_cancel, one_mul, mul_one]
      calc z * t = z * (p * t * p + p * t * (1 - p) + (1 - p) * t * p +
            (1 - p) * t * (1 - p)) := by rw [← ht]
        _ = (p * t * p + p * t * (1 - p) + (1 - p) * t * p + (1 - p) * t * (1 - p)) * z := by
            rw [mul_add, mul_add, mul_add, e1, e2, e3, e4, add_mul, add_mul, add_mul]
        _ = t * z := by rw [← ht]
    refine VonNeumannAlgebra.isFactor_allOperators z (VonNeumannAlgebra.mem_allOperators z) ?_
    rw [VonNeumannAlgebra.mem_commutant_iff]
    exact fun g _ => (h2 g).symm
  have hM : ¬ (VonNeumannAlgebra.ofCommutant {p}).IsFactorB := by
    intro h
    have h1 : p ∈ VonNeumannAlgebra.ofCommutant {p} := hmemM.mpr rfl
    have h2 : p ∈ (VonNeumannAlgebra.ofCommutant {p}).commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      exact fun g hg => (hmemM.mp hg).symm
    obtain ⟨c, hc⟩ := h p h1 h2
    exact hne c hc
  refine ⟨hE, hb, ?_, hN, hM, Subfactor.kosakiIndex_eq_top_of_not_isFactor fun h => hM h.2⟩
  have := quasiBasisIndex_eq hE hb hsum
  simpa using this

/-- On `ℂ²` there are a projection `p` and a self-adjoint unitary `u` with `u * p * u = 1 - p`
(`kosakiIndex_pinching_euclidean`), so `kosakiIndex_average` applies: a conditional expectation
of a von Neumann algebra that is not a factor onto a factor, with a quasi-basis of sum `2`, whose
index is `⊤` by default. -/
theorem kosakiIndex_average_euclidean :
    ∃ p u : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsExpectation (VonNeumannAlgebra.ofCommutant {p, u}) (VonNeumannAlgebra.ofCommutant {p})
        (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) ∧
      quasiBasisIndex (VonNeumannAlgebra.ofCommutant {p})
        (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) = 2 ∧
      (VonNeumannAlgebra.ofCommutant {p, u}).IsFactorB ∧
      ¬ (VonNeumannAlgebra.ofCommutant {p}).IsFactorB ∧
      kosakiIndex (VonNeumannAlgebra.ofCommutant {p, u}) (VonNeumannAlgebra.ofCommutant {p})
        (fun x => (2⁻¹ : ℂ) • (x + u * x * u)) = ⊤ := by
  obtain ⟨p, u, ⟨h1, h2, h3, h4, h5⟩, -⟩ := kosakiIndex_pinching_euclidean
  have h := kosakiIndex_average h1 h2 h3 h4 h5
  exact ⟨p, u, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### The index: properties -/

/-- **Kosaki's own definition.** For factors of every type the index from finite bases is the scalar
`E⁻¹ 1`, where `E⁻¹` is Kosaki's operator-valued weight of the commutant of `N` to that of `M`. -/
theorem kosakiIndex_eq_inverseWeight (N M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : kosakiIndex N M E = FurtherNotions.kosakiIndex N M E :=
  kosakiIndex_eq N M E

/-- The index of a conditional expectation `E` of a factor `M` onto a subfactor `N`,
trace-preserving or not, is the scalar of any finite family `b` in `M` with
`x = ∑ i, b i * E (star (b i) * x)` on `M` and with scalar sum `∑ i, b i * star (b i)`: the
infimum in the definition is attained by every such family. -/
theorem kosakiIndex_eq_of_forall_sum_eq [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : IsExpectation N M E)
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hmem : ∀ i, b i ∈ M)
    (hb : ∀ x ∈ M, ∑ i, b i * E (star (b i) * x) = x) {r : ℝ≥0}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) : kosakiIndex N M E = r := by
  rw [kosakiIndex_eq_quasiBasisIndex hN hM hE]
  exact quasiBasisIndex_eq hE ⟨hmem, hb⟩ hr

/-- The index of the conditional expectation of a Pimsner–Popa basis of `M` over `N` is the
scalar of the basis, when its sum is a scalar: the infimum in the definition is attained by every
such basis. -/
theorem kosakiIndex_eq_of_isPimsnerPopaBasis {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M φ E b) {r : ℝ≥0}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) : kosakiIndex N M E = r := by
  have hH : Nontrivial H := nontrivial_of_isTrace hb.isTrace
  rw [kosakiIndex_eq_quasiBasisIndex hb.isIIOneFactor_left.1 hb.isIIOneFactor_right.1
    hb.isExpectation]
  exact quasiBasisIndex_eq hb.isExpectation hb.isQuasiBasis hr

/-- Every finite Pimsner–Popa basis has scalar sum, so the index of its conditional expectation
is finite. -/
theorem kosakiIndex_ne_top_of_isPimsnerPopaBasis {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M φ E b) : kosakiIndex N M E ≠ ⊤ := by
  have hH : Nontrivial H := nontrivial_of_isTrace hb.isTrace
  rw [kosakiIndex_eq_quasiBasisIndex hb.isIIOneFactor_left.1 hb.isIIOneFactor_right.1
    hb.isExpectation]
  exact hb.isQuasiBasis.quasiBasisIndex_ne_top hb.isIIOneFactor_right.1 hb.isExpectation

/-- The index of a conditional expectation of a factor `M` onto a subfactor `N`, trace-preserving
or not, is at least `1`. -/
theorem one_le_kosakiIndex_of_isExpectation [Nontrivial H] (hN : N.IsFactorB)
    (hM : M.IsFactorB) (hE : IsExpectation N M E) : 1 ≤ kosakiIndex N M E := by
  rw [kosakiIndex_eq_quasiBasisIndex hN hM hE]
  exact one_le_quasiBasisIndex hE

/-- The index of any map is at least `1`, on every Hilbert space: outside the expectations
between factors on a nonzero space it is `⊤`. -/
theorem one_le_kosakiIndex (N M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : 1 ≤ kosakiIndex N M E := by
  by_cases h : Nontrivial H ∧ N.IsFactorB ∧ M.IsFactorB ∧ IsExpectation N M E
  · have := h.1
    rw [kosakiIndex_eq_quasiBasisIndex h.2.1 h.2.2.1 h.2.2.2]
    exact one_le_quasiBasisIndex h.2.2.2
  · rw [show kosakiIndex N M E = ⊤ from iInf_neg h]
    exact le_top

/-- The index of a conditional expectation of a factor `M` onto a subfactor `N`, trace-preserving
or not, is `1` exactly when `N = M`. -/
theorem kosakiIndex_eq_one_iff_eq [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : IsExpectation N M E) : kosakiIndex N M E = 1 ↔ N = M := by
  rw [kosakiIndex_eq_quasiBasisIndex hN hM hE]
  exact quasiBasisIndex_eq_one_iff hE

/-- The index is multiplicative along factors `N ≤ M ≤ P`, for conditional expectations of `M`
onto `N` and of `P` onto `M`, trace-preserving or not. -/
theorem kosakiIndex_comp_of_isFactor [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hP : P.IsFactorB) (hE : IsExpectation N M E) (hF : IsExpectation M P F) :
    kosakiIndex N P (E ∘ F) = kosakiIndex M P F * kosakiIndex N M E := by
  rw [kosakiIndex_eq_quasiBasisIndex hN hM hE, kosakiIndex_eq_quasiBasisIndex hM hP hF,
    kosakiIndex_eq_quasiBasisIndex hN hP (hE.comp hF)]
  exact quasiBasisIndex_comp hE hF
    fun z hz hc => hM z hz (VonNeumannAlgebra.mem_commutant_iff.mpr hc)

/-- The index of a conditional expectation of `M` onto `N`, trace-preserving or not, depends only
on its values on `M`. -/
theorem kosakiIndex_congr_of_eqOn (hE : IsExpectation N M E)
    (h : ∀ x ∈ M, E x = E' x) : kosakiIndex N M E = kosakiIndex N M E' := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [kosakiIndex_eq_top_of_subsingleton, kosakiIndex_eq_top_of_subsingleton]
  by_cases hf : N.IsFactorB ∧ M.IsFactorB
  · rw [kosakiIndex_eq_quasiBasisIndex hf.1 hf.2 hE,
      kosakiIndex_eq_quasiBasisIndex hf.1 hf.2
        (ConditionalExpectationSanity.isExpectation_congr h hE)]
    exact quasiBasisIndex_congr h
  · rw [Subfactor.kosakiIndex_eq_top_of_not_isFactor hf,
      Subfactor.kosakiIndex_eq_top_of_not_isFactor hf]

/-- **The Jones index is the index of the trace-preserving expectation.** For factors `N ≤ M`
and a trace `τ` of `M`, the Jones index of `N` in `M` equals the index of the trace-preserving
conditional expectation of `M` onto `N`; both are `⊤` together. -/
theorem jonesIndex_eq_kosakiIndex_of_isFactor {τ : (H →L[ℂ] H) → ℂ} (hN : N.IsFactorB)
    (hM : M.IsFactorB) (hNM : N ≤ M) (hτ : M.IsTrace τ) :
    VonNeumannAlgebra.jonesIndex N M =
      kosakiIndex N M (VonNeumannAlgebra.traceExpectation N τ) := by
  have hH := nontrivial_of_isTrace hτ
  rw [kosakiIndex_eq_quasiBasisIndex hN hM (hτ.isExpectation_traceExpectation hNM)]
  exact jonesIndex_eq_quasiBasisIndex_traceExpectation
    (fun _ _ _ _ hM hNM hτ h =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
    hN hM hNM hτ

/-- **The Jones index is the index of the conditional expectation that preserves the trace.**
For factors `N ≤ M` and a trace `τ` of `M`, every conditional expectation of `M` onto `N` that
preserves `τ` has the Jones index of `N` in `M` as its index. -/
theorem kosakiIndex_eq_jonesIndex_of_isConditionalExpectation {τ : (H →L[ℂ] H) → ℂ}
    (hN : N.IsFactorB) (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (hE : IsConditionalExpectation N M τ E) :
    kosakiIndex N M E = VonNeumannAlgebra.jonesIndex N M := by
  rw [jonesIndex_eq_kosakiIndex_of_isFactor hN hM hE.isExpectation.le hτ]
  exact kosakiIndex_congr_of_eqOn hE.isExpectation fun x hx =>
    ConditionalExpectationSanity.eq_traceExpectation_of_isConditionalExpectation hτ hE hx

/-- **The Jones index is an index of a normal faithful conditional expectation.** For factors
`N ≤ M` and a trace `τ` of `M`, the trace-preserving expectation is a normal faithful conditional
expectation of `M` onto `N`, and its index is the Jones index of `N` in `M`. -/
theorem exists_isConditionalExpectation_kosakiIndex_eq_jonesIndex {τ : (H →L[ℂ] H) → ℂ}
    (hN : N.IsFactorB) (hM : M.IsFactorB) (hNM : N ≤ M) (hτ : M.IsTrace τ) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsConditionalExpectation N M τ E ∧ IsNormalOn M E ∧
      IsFaithfulOn M E ∧ kosakiIndex N M E = VonNeumannAlgebra.jonesIndex N M :=
  ⟨VonNeumannAlgebra.traceExpectation N τ,
    ConditionalExpectationSanity.isConditionalExpectation_traceExpectation hτ hNM,
    hτ.isNormalOn_traceExpectation hNM, hτ.isFaithfulOn_traceExpectation hNM,
    (jonesIndex_eq_kosakiIndex_of_isFactor hN hM hNM hτ).symm⟩

/-- **Jones' restriction for the index of a trace-preserving expectation.** If a conditional
expectation of `M` onto `N` preserves a trace of `M` and has index below `4` (so that `N` and
`M` are factors), then the index is `4 cos² (π / n)` for some `n ≥ 3`. -/
theorem kosakiIndex_eq_four_mul_cos_sq_of_lt_four {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    (hE : IsConditionalExpectation N M τ E) (h : kosakiIndex N M E < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ kosakiIndex N M E = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2) := by
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hf : N.IsFactorB ∧ M.IsFactorB := by
    by_contra hf
    rw [Subfactor.kosakiIndex_eq_top_of_not_isFactor hf] at h
    exact absurd h (by simp)
  rw [kosakiIndex_eq_quasiBasisIndex hf.1 hf.2 hE.isExpectation] at h ⊢
  obtain ⟨k, b, r, hb, hr⟩ := exists_basis_of_quasiBasisIndex_ne_top (ne_top_of_lt h)
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hidx := quasiBasisIndex_eq hE.isExpectation hb hr
  rcases restriction_of_pimsnerPopaBasis hτ hE.isExpectation (fun x hx => hE.map_eq hx) hb hr'
    with h4 | ⟨m, hm, hc⟩
  · exfalso
    rw [hidx] at h
    have h4' : (4 : ℝ≥0) ≤ r := by exact_mod_cast h4
    exact absurd h (not_lt.mpr (by exact_mod_cast h4'))
  · refine ⟨m, hm, ?_⟩
    rw [hidx, ← hc, ENNReal.ofReal_coe_nnreal]

/-! ### Orthonormal bases -/

/-- **An orthonormal Pimsner–Popa basis of the shortest length** (Pimsner–Popa). Suppose that
`M` has a finite Pimsner–Popa basis over `N`, with trace `τ` and conditional expectation `E`, and
let `n` be the integer with `n ≤ [M : N] < n + 1`. Then there is a basis `c 0, …, c n` of length
`n + 1` that is orthonormal: `E (star (c i) * c j) = 0` for `i ≠ j`, `E (star (c i) * c i) = 1`
for `i < n`, and `E (star (c n) * c n)` is a projection of trace `[M : N] - n`. -/
theorem exists_isPimsnerPopaBasis_orthonormal {τ : (H →L[ℂ] H) → ℂ} {m : ℕ}
    {b : Fin m → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M τ E b) {n : ℕ}
    (hn : (n : ℝ≥0∞) ≤ VonNeumannAlgebra.jonesIndex N M)
    (hn' : VonNeumannAlgebra.jonesIndex N M < n + 1) :
    ∃ c : Fin (n + 1) → H →L[ℂ] H, IsPimsnerPopaBasis N M τ E c ∧
      (∀ i j, i ≠ j → E (star (c i) * c j) = 0) ∧
      (∀ i : Fin n, E (star (c i.castSucc) * c i.castSucc) = 1) ∧
      IsStarProjection (E (star (c (Fin.last n)) * c (Fin.last n))) ∧
      τ (E (star (c (Fin.last n)) * c (Fin.last n))) =
        (((VonNeumannAlgebra.jonesIndex N M).toReal - n : ℝ) : ℂ) := by
  have hN := hb.isIIOneFactor_left.1
  have hτ := hb.isTrace
  obtain ⟨htop, hr⟩ := sum_mul_star_eq_jonesIndex hb
  have h1 : (n : ℝ) ≤ (VonNeumannAlgebra.jonesIndex N M).toReal := by
    have h := ENNReal.toReal_mono htop hn
    rwa [ENNReal.toReal_natCast] at h
  have h2 : (VonNeumannAlgebra.jonesIndex N M).toReal < n + 1 := by
    have h := (ENNReal.toReal_lt_toReal htop (ENNReal.natCast_ne_top (n + 1))).mpr
      (by rwa [Nat.cast_add, Nat.cast_one])
    rwa [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at h
  obtain ⟨c, hc, h⟩ := hτ.exists_isQuasiBasis_orthonormal hN hb.isExpectation
    (fun _ hx => hb.isConditionalExpectation.map_eq hx) hb.isQuasiBasis hr h1 h2
  exact ⟨c, hc.isPimsnerPopaBasis hb.isIIOneFactor_left hb.isIIOneFactor_right
    hb.jonesIndex_ne_top hb.isConditionalExpectation, h⟩

/-- **An orthonormal basis of length the index, in integer index** (Pimsner–Popa). For factors
`N ≤ M` of type `II₁` and the trace `τ` of `M`, if the Jones index `[M : N]` is the natural
number `n`, then `M` has a Pimsner–Popa basis `c 0, …, c (n - 1)` over `N` of length exactly
`n`, for the trace-preserving expectation `E`, with `E (star (c i) * c j)` equal to `1` for
`i = j` and to `0` otherwise. The index of `E` is `n`, and `c` is a basis of `M` as a right
module over `N`: every `x` in `M` is `∑ i, c i * a i` for unique `a i` in `N`. -/
theorem exists_isPimsnerPopaBasis_orthonormal_of_jonesIndex_eq_natCast
    {τ : (H →L[ℂ] H) → ℂ} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hτ : M.IsTrace τ) {n : ℕ} (h : VonNeumannAlgebra.jonesIndex N M = n) :
    ∃ c : Fin n → H →L[ℂ] H,
      IsPimsnerPopaBasis N M τ (VonNeumannAlgebra.traceExpectation N τ) c ∧
      (∀ i j, VonNeumannAlgebra.traceExpectation N τ (star (c i) * c j) =
        if i = j then 1 else 0) ∧
      kosakiIndex N M (VonNeumannAlgebra.traceExpectation N τ) = n ∧
      ∀ x ∈ M, ∃! a : Fin n → H →L[ℂ] H, (∀ i, a i ∈ N) ∧ ∑ i, c i * a i = x := by
  have htop : VonNeumannAlgebra.jonesIndex N M ≠ ⊤ := by
    rw [h]
    exact ENNReal.natCast_ne_top n
  obtain ⟨m, b, hb⟩ := exists_isPimsnerPopaBasis_traceExpectation hN hM hNM hτ htop
  obtain ⟨-, hr⟩ := sum_mul_star_eq_jonesIndex hb
  rw [h, ENNReal.toReal_natCast, Complex.ofReal_natCast] at hr
  have hE := hb.isExpectation
  obtain ⟨c, hc, horth⟩ := hτ.exists_isQuasiBasis_orthonormal_of_natCast hN.1 hE
    (fun _ hx => hb.isConditionalExpectation.map_eq hx) hb.isQuasiBasis hr
  refine ⟨c, hc.isPimsnerPopaBasis hN hM htop hb.isConditionalExpectation, horth, ?_,
    fun x hx => ?_⟩
  · rw [← jonesIndex_eq_kosakiIndex_of_isFactor hN.1 hM.1 hNM hτ, h]
  · refine ⟨fun i => VonNeumannAlgebra.traceExpectation N τ (star (c i) * x),
      ⟨fun i => hE.map_mem (mul_mem (star_mem (hc.mem i)) hx), hc.expansion hx⟩,
      fun a ha => ?_⟩
    obtain ⟨haN, ha⟩ := ha
    funext j
    have hmem : ∀ i, star (c j) * c i ∈ M := fun i => mul_mem (star_mem (hc.mem j)) (hc.mem i)
    rw [← ha, Finset.mul_sum,
      hE.map_sum _ fun i _ => mul_mem (star_mem (hc.mem j)) (mul_mem (hc.mem i) (hNM (haN i)))]
    have hterm : ∀ i, VonNeumannAlgebra.traceExpectation N τ (star (c j) * (c i * a i)) =
        if j = i then a i else 0 := fun i => by
      rw [← mul_assoc, hE.map_mul_right (hmem i) (haN i), horth j i]
      split_ifs
      · rw [one_mul]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq Finset.univ j]
    simp

/-! ### The next level of the Jones tower -/

/-- **The basis of the next level of the Jones tower** (the last claim of Jones's (4.1.8)). Let
`N = L 0 ⊆ M = L 1 ⊆ L 2 ⊆ ⋯` be a Jones tower of von Neumann algebras on one Hilbert space, with
Jones projections `e` and trace `tr`, let `b` be a Pimsner–Popa basis of `M` over `N` and let
`δ` be real with `δ ^ 2 = [M : N]`. Then there is a conditional expectation `F` of `L 2` onto
`M` that preserves `tr`, the family `b j * (δ • e 1)` is a Pimsner–Popa basis of `L 2` over `M`
for `F`, so that `L 2` is a factor of type `II₁`, and the index of `F` is `[M : N]`. -/
theorem exists_isPimsnerPopaBasis_mul_e {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H}
    {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ} (h : IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr)
    (hL0 : L 0 = N) (hL1 : L 1 = M)
    {EN : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M (fun x => tr x) EN b) {δ : ℝ}
    (hδ : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    ∃ F : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsPimsnerPopaBasis M (L 2) (fun x => tr x) F (fun j => b j * ((δ : ℂ) • e 1)) ∧
      kosakiIndex M (L 2) F = VonNeumannAlgebra.jonesIndex N M := by
  subst hL0 hL1
  have hL := h.isAlgebraic
  obtain ⟨r, hr, hre⟩ := hL.exists_tau_pos
  have hidx := h.jonesIndex_eq
  rw [hδ, hre, Complex.ofReal_re] at hidx
  have hδr : δ ^ 2 = r⁻¹ :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg δ) (inv_nonneg.mpr hr.le)).mp hidx
  have hδc : (δ : ℂ) * δ * tr (e 1) = 1 := by
    rw [hre]
    have : δ * δ * r = 1 := by rw [← sq, hδr, inv_mul_cancel₀ hr.ne']
    exact_mod_cast this
  obtain ⟨F, hF, -⟩ := hL.exists_isConditionalExpectation 1
  obtain ⟨hPP, hsum⟩ := hL.isPimsnerPopaBasis_mul_smul_e 0 hb (Complex.conj_ofReal δ) hδc hF
  refine ⟨F, hPP, ?_⟩
  have hsum' : ∑ j, b j * ((δ : ℂ) • e 1) * star (b j * ((δ : ℂ) • e 1)) =
      (((⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [hsum]
    congr 1
    push_cast
    ring
  rw [kosakiIndex_eq_of_isPimsnerPopaBasis hPP hsum', hδ]
  exact (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg δ)).symm

/-- **The basis of the level after the next.** In the setting of
`exists_isPimsnerPopaBasis_mul_e` the construction repeats one level up: there is a conditional
expectation `F` of `L 3` onto `L 2` that preserves `tr`, and the family
`b j * (δ • e 1) * (δ • e 2)` is a Pimsner–Popa basis of `L 3` over `L 2` for `F`, so that `L 3`
is again a factor of type `II₁` of finite index over `L 2`. -/
theorem exists_isPimsnerPopaBasis_mul_e_mul_e {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H}
    {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ} (h : IsJonesTower N M (fun k => (L k).toStarSubalgebra) e tr)
    (hL0 : L 0 = N) (hL1 : L 1 = M)
    {EN : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M (fun x => tr x) EN b) {δ : ℝ}
    (hδ : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    ∃ F : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsPimsnerPopaBasis (L 2) (L 3) (fun x => tr x) F
        (fun j => b j * ((δ : ℂ) • e 1) * ((δ : ℂ) • e 2)) := by
  subst hL0 hL1
  have hL := h.isAlgebraic
  obtain ⟨r, hr, hre⟩ := hL.exists_tau_pos
  have hidx := h.jonesIndex_eq
  rw [hδ, hre, Complex.ofReal_re] at hidx
  have hδr : δ ^ 2 = r⁻¹ :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg δ) (inv_nonneg.mpr hr.le)).mp hidx
  have hδc : (δ : ℂ) * δ * tr (e 1) = 1 := by
    rw [hre]
    have : δ * δ * r = 1 := by rw [← sq, hδr, inv_mul_cancel₀ hr.ne']
    exact_mod_cast this
  obtain ⟨F₁, hF₁, -⟩ := hL.exists_isConditionalExpectation 1
  obtain ⟨F₂, hF₂, -⟩ := hL.exists_isConditionalExpectation 2
  have h₁ := (hL.isPimsnerPopaBasis_mul_smul_e 0 hb (Complex.conj_ofReal δ) hδc hF₁).1
  exact ⟨F₂, (hL.isPimsnerPopaBasis_mul_smul_e 1 h₁ (Complex.conj_ofReal δ) hδc hF₂).1⟩

/-! ### Formula (4.1.5): from the commutant of `N` onto the commutant of `M` -/

/-- For a Pimsner–Popa basis `b` of `M` over `N` and an operator `x` that commutes with `N`, the
operator `∑ i, b i * x * star (b i)` commutes with `M`. -/
theorem sum_mul_mul_star_mem_commutant_of_isPimsnerPopaBasis
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b)
    {x : H →L[ℂ] H} (hx : x ∈ N.commutant) : ∑ i, b i * x * star (b i) ∈ M.commutant :=
  hb.isQuasiBasis.sum_mul_mul_star_mem_commutant hb.isExpectation hx

/-- For an operator `x` that commutes with `N`, the operator `∑ i, b i * x * star (b i)` is the
same for all Pimsner–Popa bases `b` of `M` over `N`. -/
theorem sum_mul_mul_star_eq_of_isPimsnerPopaBasis
    {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ι → H →L[ℂ] H} {c : κ → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M φ E b) (hc : IsPimsnerPopaBasis N M φ E c)
    {x : H →L[ℂ] H} (hx : x ∈ N.commutant) :
    ∑ i, b i * x * star (b i) = ∑ j, c j * x * star (c j) :=
  hb.isQuasiBasis.sum_mul_mul_star_eq hb.isExpectation hc.isQuasiBasis hx

/-- Formula (4.1.5) of the source, without traces: for a Pimsner–Popa basis `b` of `M` over `N`
with `∑ i, b i * star (b i) = r • 1`, `r > 0`, the map `x ↦ r⁻¹ • ∑ i, b i * x * star (b i)` is
an expectation of the commutant of `N` onto the commutant of `M`. -/
theorem isExpectation_commutant_of_isPimsnerPopaBasis
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b) {r : ℝ}
    (hr : ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr0 : 0 < r) :
    IsExpectation M.commutant N.commutant
      (fun x => ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i)) :=
  hb.isQuasiBasis.isExpectation_commutant hb.isExpectation hr hr0

/-- The expectation `x ↦ r⁻¹ • ∑ i, b i * x * star (b i)` of the commutant of `N` onto the
commutant of `M` is faithful. -/
theorem isFaithfulOn_commutant_of_isPimsnerPopaBasis
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M φ E b) {r : ℝ}
    (hr0 : 0 < r) :
    IsFaithfulOn N.commutant (fun x => ((r⁻¹ : ℝ) : ℂ) • ∑ i, b i * x * star (b i)) :=
  hb.isQuasiBasis.isFaithfulOn_commutant hb.isExpectation hr0

/-- Formula (4.1.5) for the scalars in the operators of a space of dimension `n` with the
normalised trace: for the basis of rescaled matrix units, where `∑ p, u p * star (u p) = n² • 1`,
the expectation `x ↦ n⁻² • ∑ p, u p * x * star (u p)` of all the operators (the commutant of the
scalars) onto the scalars (the commutant of all the operators) is the normalised trace. -/
theorem inv_smul_sum_scaledUnit_mul_mul_star {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : OrthonormalBasis ι ℂ H) (x : H →L[ℂ] H) :
    ((((Fintype.card ι : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) •
        ∑ p, scaledUnit (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e p * x *
          star (scaledUnit (fun _ : ι => ((Fintype.card ι : ℝ))⁻¹) e p) =
      VonNeumannAlgebra.normalizedTrace H x • (1 : H →L[ℂ] H) := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∀ _ : ι, (0 : ℝ) < ((Fintype.card ι : ℝ))⁻¹ := fun _ => inv_pos.mpr hn
  rw [sum_scaledUnit_mul_mul_star_const, sum_scaledUnit_mul_star hw,
    weightedFunctional_const_eq_normalizedTrace, smul_smul, smul_smul]
  congr 1
  simp only [inv_inv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  have hn' : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Formula (4.1.5) for the scalars in the operators of a nonzero space of dimension `n`, with
the normalised trace, which are no factors of type `II₁`: for every finite quasi-basis `b` of all
the operators for the expectation onto the scalars, the expectation
`x ↦ n⁻² • ∑ j, b j * x * star (b j)` of all the operators (the commutant of the scalars) onto
the scalars (the commutant of all the operators) is the normalised trace. -/
theorem inv_smul_sum_mul_mul_star_of_isQuasiBasis_normalizedTrace
    [FiniteDimensional ℂ H] [Nontrivial H] {κ : Type*} [Fintype κ] {b : κ → H →L[ℂ] H}
    (hb : IsQuasiBasis (VonNeumannAlgebra.allOperators H)
      (scalarExpectation (VonNeumannAlgebra.normalizedTrace H)) b) (x : H →L[ℂ] H) :
    ((((Module.finrank ℂ H : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • ∑ j, b j * x * star (b j) =
      VonNeumannAlgebra.normalizedTrace H x • (1 : H →L[ℂ] H) := by
  have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos
  have : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, hpos⟩⟩
  have hn : (0 : ℝ) < (Fintype.card (Fin (Module.finrank ℂ H)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hn0 : (Module.finrank ℂ H : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hc := isQuasiBasis_scaledUnit
    (w := fun _ => ((Fintype.card (Fin (Module.finrank ℂ H)) : ℝ))⁻¹)
    (fun _ => inv_pos.mpr hn) (stdOrthonormalBasis ℂ H)
  have hE := (ConditionalExpectationSanity.isConditionalExpectation_normalizedTrace
    (stdOrthonormalBasis ℂ H)).isExpectation
  rw [weightedFunctional_const_eq_normalizedTrace] at hc hE
  rw [hb.sum_mul_mul_star_eq hE hc
    (by rw [VonNeumannAlgebra.commutant_scalarOperators]
        exact VonNeumannAlgebra.mem_allOperators x),
    ← inv_smul_sum_scaledUnit_mul_mul_star (stdOrthonormalBasis ℂ H) x, Fintype.card_fin]

/-- **Formula (4.1.5) of Jones.** Let `b` be a Pimsner–Popa basis of `M` over `N`, with trace
`τ`, where the factors `N ⊆ M` act on `H` in the standard form of `M`: the trace `τ` is the
vector functional of a vector `Ω` with `M Ω` dense. Then the commutant of `N` has a trace, and
for every trace `σ` of the commutant of `N` the map `x ↦ [M : N]⁻¹ • ∑ i, b i * x * star (b i)`
is the conditional expectation of the commutant of `N` onto the commutant of `M` that preserves
`σ`. -/
theorem isConditionalExpectation_commutant_of_isPimsnerPopaBasis {τ : (H →L[ℂ] H) → ℂ} {Ω : H}
    (hcyc : Dense {v : H | ∃ x ∈ M, x Ω = v}) (hΩ : ∀ x ∈ M, τ x = inner ℂ Ω (x Ω))
    {n : ℕ} {b : Fin n → H →L[ℂ] H} (hb : IsPimsnerPopaBasis N M τ E b) :
    (∃ σ, N.commutant.IsTrace σ) ∧ ∀ σ, N.commutant.IsTrace σ →
      IsConditionalExpectation M.commutant N.commutant σ
        (fun x => ((((VonNeumannAlgebra.jonesIndex N M).toReal)⁻¹ : ℝ) : ℂ) •
          ∑ i, b i * x * star (b i)) := by
  have hN := hb.isIIOneFactor_left.1
  have hτ := hb.isTrace
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨-, hr⟩ := sum_mul_star_eq_jonesIndex hb
  have hr0 : 0 < (VonNeumannAlgebra.jonesIndex N M).toReal :=
    lt_of_lt_of_le one_pos (hb.isQuasiBasis.one_le hb.isExpectation hr)
  have hnorm : ‖Ω‖ = 1 := by
    have h1 : inner ℂ Ω Ω = (1 : ℂ) := by
      rw [← hτ.2.1, hΩ 1 (one_mem M), one_apply_eq_self]
    have h3 : ‖Ω‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1, RCLike.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ω) two_ne_zero).mp h3
  have htr : TracialVector.IsTracial M Ω := fun x hx y hy => by
    rw [← hΩ _ (mul_mem hx hy), ← hΩ _ (mul_mem hy hx)]
    exact hτ.2.2.1 x hx y hy
  have hEΩ : ∀ x ∈ M, inner ℂ Ω (E x Ω) = inner ℂ Ω (x Ω) := fun x hx => by
    rw [← hΩ _ (hb.isExpectation.map_mem' hx), ← hΩ x hx]
    exact hb.isConditionalExpectation.map_eq hx
  exact ⟨⟨_, TracialVector.isTrace_commutant_of_isQuasiBasis hnorm hcyc htr hb.isExpectation
    hEΩ hb.isQuasiBasis hr hr0⟩, fun σ hσ =>
      TracialVector.isConditionalExpectation_commutant hN hnorm hcyc htr hb.isExpectation hEΩ
        hb.isQuasiBasis hr hr0 hσ⟩

open GroupVonNeumann in
/-- **Formula (4.1.5) for a subfactor of index two.** In the affine group of the rational line,
let `N` and `M` be the von Neumann algebras of the orientation-preserving maps and of the whole
group, acting on the square-summable functions on the group, and `s` the translation operator of
`x ↦ -x`. Then the commutant of `N` has a trace, and `x ↦ 2⁻¹ • (x + s * x * star s)` is the
conditional expectation of the commutant of `N` onto the commutant of `M` that preserves it. -/
theorem isConditionalExpectation_commutant_posAffine :
    (∃ σ, (groupVN posAffine).commutant.IsTrace σ) ∧
      ∀ σ, (groupVN posAffine).commutant.IsTrace σ →
        IsConditionalExpectation (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).commutant
          (groupVN posAffine).commutant σ
          (fun x => (2⁻¹ : ℂ) • (x +
            leftRegular (ℚ ≃ᵃ[ℚ] ℚ) (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ)) * x *
              star (leftRegular (ℚ ≃ᵃ[ℚ] ℚ)
                (AffineEquiv.homothetyUnitsMulHom (0 : ℚ) (-1 : ℚˣ))))) := by
  obtain ⟨hN, hM, hidx, hb⟩ := isPimsnerPopaBasis_posAffine
  have key := isConditionalExpectation_commutant_of_isPimsnerPopaBasis isCyclic_groupVN_top
    (fun x _ => by rw [groupTrace_eq, inner_delta_left]) hb
  refine ⟨key.1, fun σ hσ => ?_⟩
  have h2 := key.2 σ hσ
  rw [hidx] at h2
  convert h2 using 2 with x
  rw [Fin.sum_univ_two]
  simp

end PimsnerPopaSanity

end Subfactor
