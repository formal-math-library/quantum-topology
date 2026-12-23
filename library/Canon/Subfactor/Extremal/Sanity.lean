import Canon.Subfactor.Extremal
import Canon.Subfactor.Index
import Canon.Subfactor.RelativeCommutant
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.Subfactor.PimsnerPopaSum
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Subfactor.Witnesses.BlockCommutant
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Witnesses.IntervalCorner
import Canon.Subfactor.Index.Sanity
import Canon.Lemmas.Subfactor.JonesTowerNextFactor

/-!
# Sanity checks for irreducible and extremal inclusions

`Subfactor.IsIrreducible`:

* `isIrreducible_self_iff`: `M ≤ M` is irreducible exactly when `M` is a factor;
  `IsIrreducible.isFactor_left`, `IsIrreducible.isFactor_right`: both algebras of an irreducible
  inclusion are factors; `IsIrreducible.of_le_left`, `IsIrreducible.of_le_right`: intermediate
  algebras.
* `isIrreducible_iff_relativeCommutant_eq_bot`: the definition in terms of
  `Subfactor.relativeCommutant`.
* `not_isIrreducible_scalarOperators_allOperators`: the scalars are not irreducible in the
  `2 × 2` matrices; `not_isIrreducible_allOperators_scalarOperators`: the order of the two
  algebras matters.
* `isIrreducible_fixedVN_posAffine`: a subfactor of index two of type II₁ that is irreducible;
  `not_isIrreducible_unitsCommutant`, `not_isIrreducible_diagonalAlgebra_matrixAlgebra`: the
  inclusion of `M₀` in the `n × n` matrices over `M₀` is not, for `n ≥ 2`.

`Subfactor.TracesAgree`, the identity of the two traces for arbitrary von Neumann algebras:

* `IsIrreducible.tracesAgree`: it holds for irreducible inclusions; `tracesAgree_self_iff`: for
  an algebra `M` with a trace, it holds for `M ≤ M` exactly when `M` is a factor.
* `TracesAgree.sum_mul_mul_star`, `tracesAgree_iff_of_isQuasiBasis`: for a factor `M` it may be
  tested on a single trace-preserving expectation and a single basis, indexed by any finite
  type.
* `tracesAgree_scalarOperators_allOperators`: it holds for the scalars in the matrices of any
  size; `tracesAgree_blockCommutant_iff`: inside the `n × n` matrices over a factor `M₀` with a
  trace, it holds for the block-diagonal matrices with scalar blocks over `M₀` exactly when all
  blocks have the same size; `not_tracesAgree_blockCommutant_fin_three`,
  `exists_isIIOneFactor_not_tracesAgree`: blocks of sizes one and two inside the `3 × 3`
  matrices over a factor of type II₁, where the two traces take the values `1 / 5` and `1 / 3`
  at the first diagonal unit; this subalgebra is not a factor.
* `tracesAgree_of_jonesIndex_eq_top`, `tracesAgree_groupVN_stabilizer_perm_nat`: it holds for
  want of a finite basis when the index is infinite, which is why an extremal inclusion is asked
  to have finite index; `tracesAgree_of_not_le`: it holds when `N` is not contained in `M`.

`Subfactor.IsExtremal`:

* `IsExtremal.sum_mul_mul_star`, `isExtremal_iff_of_isQuasiBasis`: for factors of type II₁ the
  inclusion is extremal exactly when the identity of the traces holds for one trace-preserving
  expectation and one finite basis.
* `IsIrreducible.isExtremal`: irreducible inclusions of factors of type II₁ of finite index are
  extremal; `isExtremal_self_iff`: `M ≤ M` is extremal exactly when `M` is a factor of type II₁.
* `isExtremal_diagonalAlgebra_matrixAlgebra`, `isExtremal_diagonalAlgebra_matrixAlgebra_perm`,
  `exists_isIIOneFactor_isExtremal_not_isIrreducible`: the subfactor `M₀ ≤ Mₙ(M₀)` of index
  `n²` is extremal and not irreducible; `exists_isExtremal_jonesIndex_eq_four`: an extremal
  subfactor of index four exists, so the index stands in the identity of the traces;
  `isExtremal_fixedVN_posAffine`: a subfactor of index two.
* `not_isExtremal_scalarOperators_allOperators`: the scalars in the matrices are not an extremal
  inclusion, although the traces agree, because the algebras are not of type II₁;
  `not_isExtremal_groupVN_stabilizer_perm_nat`: a subfactor of type II₁ of infinite index is
  not extremal; `exists_isExtremal_not_le`,
  `not_isExtremal_matrixAlgebra_diagonalAlgebra_perm`: the order of the two algebras matters.
* `not_tracesAgree_subalgN`, `not_isExtremal_subalgN_one_third`,
  `exists_isIIOneFactor_jonesIndex_not_isExtremal`: a subfactor of type II₁ of index `9 / 2`
  that is not extremal, because the two traces differ at a projection of the relative commutant.
-/

namespace Subfactor

open VonNeumannAlgebra MatrixAmplification

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M P : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {τ : (H →L[ℂ] H) → ℂ}

/-! ### Irreducible inclusions -/

/-- The inclusion of `M` in itself is irreducible exactly when `M` is a factor. -/
theorem isIrreducible_self_iff (M : VonNeumannAlgebra H) : IsIrreducible M M ↔ M.IsFactorB :=
  ⟨fun h => h.2, fun h => ⟨le_rfl, h⟩⟩

/-- The smaller algebra of an irreducible inclusion is a factor. -/
theorem IsIrreducible.isFactor_left (h : IsIrreducible N M) : N.IsFactorB :=
  fun z hz hz' => h.2 z (h.1 hz) hz'

/-- The larger algebra of an irreducible inclusion is a factor. -/
theorem IsIrreducible.isFactor_right (h : IsIrreducible N M) : M.IsFactorB := fun z hz hz' =>
  h.2 z hz (mem_commutant_iff.mpr fun g hg => mem_commutant_iff.mp hz' g (h.1 hg))

/-- An intermediate algebra of an irreducible inclusion gives an irreducible inclusion in the
larger algebra. -/
theorem IsIrreducible.of_le_left (h : IsIrreducible N M) (hNP : N ≤ P) (hPM : P ≤ M) :
    IsIrreducible P M :=
  ⟨hPM, fun x hx hx' =>
    h.2 x hx (mem_commutant_iff.mpr fun g hg => mem_commutant_iff.mp hx' g (hNP hg))⟩

/-- The smaller algebra of an irreducible inclusion is irreducible in every intermediate
algebra. -/
theorem IsIrreducible.of_le_right (h : IsIrreducible N M) (hNP : N ≤ P) (hPM : P ≤ M) :
    IsIrreducible N P :=
  ⟨hNP, fun x hx hx' => h.2 x (hPM hx) hx'⟩

/-- Irreducibility says that the relative commutant `N' ∩ M` is the algebra of scalars. -/
theorem isIrreducible_iff_relativeCommutant_eq_bot :
    IsIrreducible N M ↔
      N ≤ M ∧ relativeCommutant N.toStarSubalgebra M.toStarSubalgebra = ⊥ := by
  refine and_congr Iff.rfl ?_
  rw [eq_bot_iff]
  constructor
  · rintro h x ⟨hx1, hx2⟩
    have hx1' : ∀ g ∈ N, g * x = x * g := fun g hg =>
      ((StarSubalgebra.mem_centralizer_iff ℂ).mp hx1 g hg).1
    obtain ⟨c, rfl⟩ := h x hx2 (mem_commutant_iff.mpr hx1')
    exact StarSubalgebra.mem_bot.mpr ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · intro h x hx hx'
    have hmem : x ∈ relativeCommutant N.toStarSubalgebra M.toStarSubalgebra := by
      refine ⟨(StarSubalgebra.mem_centralizer_iff ℂ).mpr fun g hg => ?_, hx⟩
      exact ⟨mem_commutant_iff.mp hx' g hg, mem_commutant_iff.mp hx' _ (star_mem hg)⟩
    obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.mp (h hmem)
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

/-- The larger algebra comes second: all the operators on the plane are not irreducibly included
in the scalars. -/
theorem not_isIrreducible_allOperators_scalarOperators :
    ¬ IsIrreducible (allOperators (EuclideanSpace ℂ (Fin 2)))
      (scalarOperators (EuclideanSpace ℂ (Fin 2))) := fun h =>
  rankOne_notMem_scalarOperators (EuclideanSpace.basisFun (Fin 2) ℂ) (i := 0) (j := 1)
    (by decide) (h.1 (mem_allOperators _))

/-- The scalars are not irreducibly included in the operators on the plane: every operator
commutes with them. -/
theorem not_isIrreducible_scalarOperators_allOperators :
    ¬ IsIrreducible (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) := fun h =>
  rankOne_notMem_scalarOperators (EuclideanSpace.basisFun (Fin 2) ℂ) (i := 0) (j := 1)
    (by decide) (mem_scalarOperators.mpr (h.2 _ (mem_allOperators _)
      (by rw [commutant_scalarOperators]; exact mem_allOperators _)))

/-! ### The identity of the two traces -/

/-- For an irreducible inclusion the two traces agree on `N' ∩ M`, which consists of the
scalars. -/
theorem IsIrreducible.tracesAgree (h : IsIrreducible N M) : TracesAgree N M := by
  intro τ E n b hτ _ _ x hx hxN
  obtain ⟨c, rfl⟩ := h.2 x hx hxN
  rw [hτ.map_smul c (one_mem M), hτ.map_one, mul_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, mul_one, smul_mul_assoc]

/-- For an algebra `M` with a trace, the two traces agree for the inclusion of `M` in itself
exactly when `M` is a factor. -/
theorem tracesAgree_self_iff (hτ : ∃ τ, M.IsTrace τ) : TracesAgree M M ↔ M.IsFactorB := by
  constructor
  · intro h z hz hz'
    obtain ⟨τ, hτ⟩ := hτ
    have hE : IsExpectation M M id :=
      ⟨le_rfl, fun x hx => hx, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h,
        fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    have hb : IsQuasiBasis M id (fun _ : Fin 1 => (1 : H →L[ℂ] H)) :=
      ⟨fun _ => one_mem M, fun x _ => by simp⟩
    have h1 := h τ id 1 _ hτ (hE.isConditionalExpectation hτ fun _ _ => rfl) hb z hz hz'
    simp only [Finset.univ_unique, Finset.sum_singleton, star_one, one_mul, mul_one] at h1
    exact ⟨τ z, h1⟩
  · intro h
    exact ((isIrreducible_self_iff M).mpr h).tracesAgree

/-- The identity of the two traces holds for Pimsner–Popa bases indexed by any finite type. -/
theorem TracesAgree.sum_mul_mul_star {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (h : TracesAgree N M) (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b) {x : H →L[ℂ] H}
    (hx : x ∈ M) (hxN : x ∈ N.commutant) :
    ∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i) := by
  have h1 := h τ E _ (b ∘ (Fintype.equivFin ι).symm) hτ
    (hE.isConditionalExpectation hτ hτE) (hb.reindex _) x hx hxN
  simp only [Function.comp_apply] at h1
  rwa [Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => b i * x * star (b i)),
    Equiv.sum_comp (Fintype.equivFin ι).symm (fun i => b i * star (b i))] at h1

/-- For a factor `M`, the identity of the two traces may be tested on one trace, one
trace-preserving conditional expectation and one Pimsner–Popa basis. -/
theorem tracesAgree_iff_of_isQuasiBasis {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hM : M.IsFactorB) (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b) :
    TracesAgree N M ↔ ∀ x ∈ M, x ∈ N.commutant →
      ∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i) := by
  constructor
  · intro h x hx hxN
    exact h.sum_mul_mul_star hτ hE hτE hb hx hxN
  · intro h τ' E' n b' hτ' ⟨_, hE', hτE'⟩ hb' x hx hxN
    have hττ' : ∀ y ∈ M, τ' y = τ y := fun y hy => hτ.eq_of_isFactor hM hτ' hy
    have hEE' : ∀ y ∈ M, E' y = E y := by
      intro y hy
      rw [hτ.eq_traceExpectation hE hτE hy]
      refine hτ.eq_traceExpectation hE' (fun z hz => ?_) hy
      rw [← hττ' _ (hE'.map_mem' hz), hτE' z hz, hττ' z hz]
    have hb'' : IsQuasiBasis M E b' := hb'.congr hEE'
    rw [hb''.sum_mul_mul_star_eq hE hb hxN, hb''.sum_mul_star_eq hE hb, hττ' x hx]
    exact h x hx hxN

/-- For the scalars in all the operators of a finite-dimensional Hilbert space the two traces
agree: for the matrix units `u` rescaled to a basis, `∑ u * x * star u` is `(dim H)²` times the
normalised trace of `x`. -/
theorem tracesAgree_scalarOperators_allOperators [FiniteDimensional ℂ H] :
    TracesAgree (scalarOperators H) (allOperators H) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · intro τ E n b hτ
    exfalso
    have h1 : (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    have h2 := hτ.map_one
    rw [h1, hτ.map_zero] at h2
    exact zero_ne_one h2
  · have : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have hw : ∀ _ : Fin (Module.finrank ℂ H),
        (0 : ℝ) < ((Fintype.card (Fin (Module.finrank ℂ H)) : ℝ))⁻¹ := fun _ =>
      inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
    exact (tracesAgree_iff_of_isQuasiBasis isFactor_allOperators
      (isTrace_weightedFunctional_const (stdOrthonormalBasis ℂ H))
      (isExpectation_scalarExpectation_weightedFunctional (fun i => (hw i).le)
        sum_inv_card _)
      (fun x _ => weightedFunctional_scalarExpectation sum_inv_card _ x)
      (isQuasiBasis_scaledUnit hw _)).mpr
      fun x _ _ => sum_scaledUnit_mul_mul_star_const _ x

/-- A finite Pimsner–Popa basis for a trace-preserving conditional expectation of a factor onto
a factor makes the Jones index finite. -/
theorem jonesIndex_ne_top_of_isQuasiBasis (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hτ : M.IsTrace τ) (hE : IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x)
    {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} (hb : IsQuasiBasis M E b) :
    jonesIndex N M ≠ ⊤ := by
  have hH := nontrivial_of_isTrace hτ
  have h := hb.quasiBasisIndex_ne_top hM hE
  rwa [jonesIndex_eq_quasiBasisIndex hN hE hτ hτE h]

/-- When `N` is not contained in `M` there is no conditional expectation of `M` onto `N`, so
that the two traces agree for want of a basis. This is why an extremal inclusion is asked to be
an inclusion. -/
theorem tracesAgree_of_not_le (h : ¬ N ≤ M) : TracesAgree N M := fun _ _ _ _ _ hE =>
  absurd hE.isExpectation.le h

/-- An inclusion of factors of infinite Jones index has no finite Pimsner–Popa basis for a
trace-preserving conditional expectation, so that the two traces agree for want of a basis.
This is why an extremal inclusion is asked to have finite index. -/
theorem tracesAgree_of_jonesIndex_eq_top (hN : N.IsFactorB) (hM : M.IsFactorB)
    (h : jonesIndex N M = ⊤) : TracesAgree N M := by
  intro τ E n b hτ ⟨_, hE, hτE⟩ hb x _ _
  exact absurd h (jonesIndex_ne_top_of_isQuasiBasis hN hM hτ hE hτE hb)

/-! ### Extremal inclusions -/

/-- The identity of an extremal inclusion holds for Pimsner–Popa bases indexed by any finite
type. -/
theorem IsExtremal.sum_mul_mul_star {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (h : IsExtremal N M) (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hτE : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b) {x : H →L[ℂ] H}
    (hx : x ∈ M) (hxN : x ∈ N.commutant) :
    ∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i) :=
  h.2.2.2.2.sum_mul_mul_star hτ hE hτE hb hx hxN

/-- For factors `N` and `M` of type II₁, extremality may be tested on one trace, one
trace-preserving conditional expectation of `M` onto `N` and one finite Pimsner–Popa basis. -/
theorem isExtremal_iff_of_isQuasiBasis {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hτ : M.IsTrace τ)
    (hE : IsExpectation N M E) (hτE : ∀ x ∈ M, τ (E x) = τ x) (hb : IsQuasiBasis M E b) :
    IsExtremal N M ↔ ∀ x ∈ M, x ∈ N.commutant →
      ∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i) := by
  rw [← tracesAgree_iff_of_isQuasiBasis hM.1 hτ hE hτE hb]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hN, hM, hE.le,
    jonesIndex_ne_top_of_isQuasiBasis hN.1 hM.1 hτ hE hτE hb, h⟩⟩

/-- **Extremality, from a Pimsner–Popa basis.** For a Pimsner–Popa basis `b` of `M` over `N`,
with the trace `τ` of `M`, the inclusion is extremal exactly when
`∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i)` for every `x` in `M` that commutes
with `N`. -/
theorem isExtremal_iff_of_isPimsnerPopaBasis {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H}
    (hb : IsPimsnerPopaBasis N M τ E b) :
    IsExtremal N M ↔ ∀ x ∈ M, x ∈ N.commutant →
      ∑ i, b i * x * star (b i) = τ x • ∑ i, b i * star (b i) :=
  isExtremal_iff_of_isQuasiBasis hb.isIIOneFactor_left hb.isIIOneFactor_right hb.isTrace
    hb.isExpectation (fun _ hx => hb.isConditionalExpectation.map_eq hx) hb.isQuasiBasis

/-- Irreducible inclusions of factors of type II₁ of finite index are extremal. -/
theorem IsIrreducible.isExtremal (h : IsIrreducible N M) (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hidx : jonesIndex N M ≠ ⊤) : IsExtremal N M :=
  ⟨hN, hM, h.1, hidx, h.tracesAgree⟩

/-- The inclusion of `M` in itself is extremal exactly when `M` is a factor of type II₁. -/
theorem isExtremal_self_iff : IsExtremal M M ↔ M.IsIIOneFactor := by
  refine ⟨fun h => h.1, fun h => ?_⟩
  refine ((isIrreducible_self_iff M).mpr h.1).isExtremal h h ?_
  rw [jonesIndex_self h.2.2]
  exact ENNReal.one_ne_top

/-- The scalars in all the operators of a Hilbert space are not an extremal inclusion, although
in finite dimension the two traces agree: the algebras are not factors of type II₁. -/
theorem not_isExtremal_scalarOperators_allOperators :
    ¬ IsExtremal (scalarOperators H) (allOperators H) := fun h =>
  not_isIIOneFactor_allOperators h.2.1

end General

/-! ### Matrix amplifications -/

section Amplification

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
variable {M : VonNeumannAlgebra K} {e : ι → ι → K →L[ℂ] K}

/-- The algebra of the operators of `M` that commute with a system of at least two matrix units
is not irreducible in `M`: the diagonal units commute with it. -/
theorem not_isIrreducible_unitsCommutant [Nontrivial K] [Nontrivial ι] (he : IsMatrixUnits e)
    (hM : ∀ i j, e i j ∈ M) : ¬ IsIrreducible (unitsCommutant M e) M := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hne : ∀ k, e k k ≠ 0 := by
    intro k hk
    have h1 : ∀ l, e l l = 0 := fun l => by
      rw [← he.mul_same l k l, ← he.mul_same l k k, hk, mul_zero, zero_mul]
    have h2 := he.2.1
    rw [Finset.sum_eq_zero fun l _ => h1 l] at h2
    exact zero_ne_one h2
  obtain ⟨a, ha⟩ := h.2 (e i i) (hM i i) (mem_commutant_iff.mpr fun g hg =>
    (((mem_unitsCommutant_iff he).mp hg).2 i i).symm)
  have h1 : e i i * e j j = 0 := he.mul_of_ne i hij j
  rw [ha, smul_mul_assoc, one_mul] at h1
  rcases smul_eq_zero.mp h1 with h2 | h2
  · rw [h2, zero_smul] at ha
    exact hne i ha
  · exact hne j h2

/-- **Block-diagonal subalgebras.** Let `M` contain a system of matrix units whose commutant in
`M` is a factor, and let `M` have a trace. For the inclusion in `M` of the operators that
commute with the units `e i j` with `i` and `j` of the same colour, the two traces agree exactly
when all the colour classes have the same size. -/
theorem tracesAgree_blockCommutant_iff (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    (hN : (unitsCommutant M e).IsFactorB) (hτ : ∃ τ, M.IsTrace τ) (c : ι → κ) :
    TracesAgree (blockCommutant M e c) M ↔ ∀ i j, blockSize c i = blockSize c j := by
  obtain ⟨τ, hτ⟩ := hτ
  have hNM : blockCommutant M e c ≤ M := blockCommutant_le he
  constructor
  · intro h
    have key : ∀ k, (blockSize c k : ℂ)
        = (Fintype.card ι : ℂ)⁻¹ * ((∑ j, blockSize c j : ℕ) : ℂ) := by
      intro k
      have h1 := h.sum_mul_mul_star hτ (hτ.isExpectation_traceExpectation hNM)
        (fun x hx => hτ.traceExpectation_trace hNM hx) (isQuasiBasis_blockUnits he hM hτ c)
        (hM k k) (unit_mem_commutant_blockCommutant he k)
      rw [sum_blockUnits_mul_unit_mul_star he c k, sum_blockUnits_mul_star he c,
        he.trace_unit hM hτ k, smul_smul] at h1
      have h2 := congrArg τ h1
      rwa [hτ.map_smul _ (one_mem M), hτ.map_smul _ (one_mem M), hτ.map_one, mul_one,
        mul_one] at h2
    intro i j
    exact Nat.cast_injective (R := ℂ) ((key i).trans (key j).symm)
  · intro hc τ' E' n b' hτ' ⟨_, hE', hτE'⟩ hb' x hx hxN
    have hb0 := (isQuasiBasis_blockUnits he hM hτ' c).congr
      (fun y hy => (hτ'.eq_traceExpectation hE' hτE' hy).symm)
    rw [hb'.sum_mul_mul_star_eq hE' hb0 hxN, hb'.sum_mul_star_eq hE' hb0,
      sum_blockUnits_mul_mul_star he c x, sum_blockUnits_mul_star he c]
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
    · simp
    · have hxN' : x ∈ (unitsCommutant M e).commutant := mem_commutant_iff.mpr fun g hg =>
        mem_commutant_iff.mp hxN g (unitsCommutant_le_blockCommutant he hg)
      simp_rw [hc _ j₀]
      rw [← Finset.smul_sum, sum_unit_mul_mul_unit he hM hN hτ' hx hxN', smul_smul, smul_smul,
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
      congr 1
      push_cast
      ring

/-- For the inclusion in `M` of the commutant of a system of matrix units the two traces agree,
when this commutant is a factor and `M` has a trace. -/
theorem tracesAgree_unitsCommutant (he : IsMatrixUnits e) (hM : ∀ i j, e i j ∈ M)
    (hN : (unitsCommutant M e).IsFactorB) (hτ : ∃ τ, M.IsTrace τ) :
    TracesAgree (unitsCommutant M e) M := by
  rw [← blockCommutant_const he ()]
  exact (tracesAgree_blockCommutant_iff he hM hN hτ _).mpr fun _ _ => rfl

end Amplification

/-! ### Examples in factors of type II₁ -/

section Examples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ι : Type*) [Fintype ι] [DecidableEq ι] {M₀ : VonNeumannAlgebra H}

/-- For a factor `M₀` of type II₁, the inclusion of `M₀` in the matrices over `M₀`, of index
`(card ι)²`, is extremal. -/
theorem isExtremal_diagonalAlgebra_matrixAlgebra [Nonempty ι] (hM₀ : M₀.IsIIOneFactor) :
    IsExtremal (diagonalAlgebra ι M₀) (matrixAlgebra ι M₀) := by
  have hv := isIsometryFamily_summand ι H
  obtain ⟨τ₀, hτ₀⟩ := hM₀.2.2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨isIIOneFactor_diagonalAlgebra ι hM₀, isIIOneFactor_matrixAlgebra ι hM₀,
    diagonalAlgebra_le_matrixAlgebra ι, ?_, ?_⟩
  · rw [jonesIndex_diagonalAlgebra_matrixAlgebra ι hM₀.2.2]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  · exact tracesAgree_unitsCommutant (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)
      (isFactor_diagonal hv hM₀.1)
      ⟨_, isTrace_ampTrace (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)
        (isTrace_diagonal hv i₀ hτ₀)⟩

/-- The inclusion of `M₀` in the matrices of size at least two over `M₀` is not irreducible. -/
theorem not_isIrreducible_diagonalAlgebra_matrixAlgebra [Nontrivial ι] [Nontrivial H]
    (M₀ : VonNeumannAlgebra H) :
    ¬ IsIrreducible (diagonalAlgebra ι M₀) (matrixAlgebra ι M₀) := by
  have hv := isIsometryFamily_summand ι H
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have : Nontrivial (PiLp 2 fun _ : ι => H) := by
    refine ⟨⟨summand ι H i₀ ξ, 0, fun h => hξ ?_⟩⟩
    have h1 := congrArg (fun η : PiLp 2 fun _ : ι => H => η i₀) h
    simpa [summand_apply] using h1
  exact not_isIrreducible_unitsCommutant (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)

/-- Inside the `3 × 3` matrices over a factor `M₀` with a trace, for the algebra of the
block-diagonal matrices with a block of size one and a block of size two, each a scalar matrix
over `M₀`, the two traces do not agree: the trace takes the value `1 / 3` at the first diagonal
unit, and the normalised sum over a basis the value `1 / 5`. -/
theorem not_tracesAgree_blockCommutant_fin_three (hM₀ : M₀.IsFactorB)
    (hτ₀ : ∃ τ₀, M₀.IsTrace τ₀) :
    ¬ TracesAgree (blockCommutant (matrixAlgebra (Fin 3) M₀) (unit (summand (Fin 3) H))
      (![0, 1, 1] : Fin 3 → Fin 2)) (matrixAlgebra (Fin 3) M₀) := by
  have hv := isIsometryFamily_summand (Fin 3) H
  obtain ⟨τ₀, hτ₀⟩ := hτ₀
  intro h
  have h1 := (tracesAgree_blockCommutant_iff (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)
    (isFactor_diagonal hv hM₀)
    ⟨_, isTrace_ampTrace (isMatrixUnits_unit hv) (unit_mem_matrices hv M₀)
      (isTrace_diagonal hv 0 hτ₀)⟩ _).mp h
  exact absurd (h1 0 1) (by decide)

/-- The group von Neumann algebra of the permutations of `ℕ` inside the `2 × 2` matrices over
it is an extremal subfactor. -/
theorem isExtremal_diagonalAlgebra_matrixAlgebra_perm :
    IsExtremal (diagonalAlgebra (Fin 2) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
      (matrixAlgebra (Fin 2) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))) :=
  isExtremal_diagonalAlgebra_matrixAlgebra (Fin 2) GroupVonNeumann.isIIOneFactor_groupVN_perm_nat

/-- A subfactor of type II₁ and index four that is extremal and not irreducible: the group von
Neumann algebra of the permutations of `ℕ` inside the `2 × 2` matrices over it. -/
theorem exists_isIIOneFactor_isExtremal_not_isIrreducible :
    ∃ N M : VonNeumannAlgebra (PiLp 2 fun _ : Fin 2 => GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ jonesIndex N M = 4 ∧ IsExtremal N M ∧
        ¬ IsIrreducible N M := by
  have hR := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  have hH : Nontrivial (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)) := by
    by_contra hH
    rw [not_nontrivial_iff_subsingleton] at hH
    obtain ⟨τ, hτ⟩ := hR.2.2
    have h1 : (1 : GroupVonNeumann.GroupL2 (Equiv.Perm ℕ) →L[ℂ]
        GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)) = 0 := Subsingleton.elim _ _
    have h2 := hτ.map_one
    rw [h1, hτ.map_zero] at h2
    exact zero_ne_one h2
  refine ⟨diagonalAlgebra (Fin 2) _, matrixAlgebra (Fin 2) _,
    isIIOneFactor_diagonalAlgebra (Fin 2) hR, isIIOneFactor_matrixAlgebra (Fin 2) hR, ?_,
    isExtremal_diagonalAlgebra_matrixAlgebra_perm,
    not_isIrreducible_diagonalAlgebra_matrixAlgebra (Fin 2) _⟩
  rw [jonesIndex_diagonalAlgebra_matrixAlgebra (Fin 2) hR.2.2, Fintype.card_fin]
  norm_num

/-- An extremal inclusion need not have index one: on some Hilbert space there is an extremal
subfactor of Jones index four. -/
theorem exists_isExtremal_jonesIndex_eq_four :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsExtremal N M ∧ jonesIndex N M = 4 := by
  obtain ⟨N, M, -, -, h4, hext, -⟩ := exists_isIIOneFactor_isExtremal_not_isIrreducible
  exact ⟨_, _, _, _, N, M, hext, h4⟩

/-- An inclusion of a von Neumann algebra that is not a factor in a factor of type II₁ for which
the two traces do not agree; it is not extremal. -/
theorem exists_isIIOneFactor_not_tracesAgree :
    ∃ N M : VonNeumannAlgebra (PiLp 2 fun _ : Fin 3 => GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)),
      M.IsIIOneFactor ∧ N ≤ M ∧ ¬ TracesAgree N M ∧ ¬ IsExtremal N M := by
  have hR := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  exact ⟨_, matrixAlgebra (Fin 3) _, isIIOneFactor_matrixAlgebra (Fin 3) hR,
    blockCommutant_le (isMatrixUnits_unit (isIsometryFamily_summand (Fin 3) _)),
    not_tracesAgree_blockCommutant_fin_three hR.1 hR.2.2,
    fun h => not_tracesAgree_blockCommutant_fin_three hR.1 hR.2.2 h.2.2.2.2⟩

/-- The `2 × 2` matrices over the group von Neumann algebra of the permutations of `ℕ` are not
contained in the diagonal copy of that algebra. -/
theorem not_matrixAlgebra_le_diagonalAlgebra_perm :
    ¬ matrixAlgebra (Fin 2) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) ≤
      diagonalAlgebra (Fin 2) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) := by
  intro h
  have hR := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  have hH : Nontrivial (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)) := by
    by_contra hH
    rw [not_nontrivial_iff_subsingleton] at hH
    obtain ⟨τ, hτ⟩ := hR.2.2
    have h1 : (1 : GroupVonNeumann.GroupL2 (Equiv.Perm ℕ) →L[ℂ]
        GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)) = 0 := Subsingleton.elim _ _
    have h2 := hτ.map_one
    rw [h1, hτ.map_zero] at h2
    exact zero_ne_one h2
  have heq := le_antisymm (diagonalAlgebra_le_matrixAlgebra (Fin 2)
    (M₀ := GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))) h
  have hirr := (isIrreducible_self_iff _).mpr (isIIOneFactor_matrixAlgebra (Fin 2) hR).1
  rw [← heq] at hirr
  nth_rewrite 2 [heq] at hirr
  exact not_isIrreducible_diagonalAlgebra_matrixAlgebra (Fin 2) _ hirr

/-- There is an extremal subfactor `N ≤ M` with `M` not contained in `N`: the smaller algebra
comes first. -/
theorem exists_isExtremal_not_le :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsExtremal N M ∧ ¬ M ≤ N :=
  ⟨_, _, _, _, _, _, isExtremal_diagonalAlgebra_matrixAlgebra_perm,
    not_matrixAlgebra_le_diagonalAlgebra_perm⟩

/-- The order of the two algebras matters: the `2 × 2` matrices over the group von Neumann
algebra of the permutations of `ℕ` are not an extremal inclusion in that algebra. -/
theorem not_isExtremal_matrixAlgebra_diagonalAlgebra_perm :
    ¬ IsExtremal (matrixAlgebra (Fin 2) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
      (diagonalAlgebra (Fin 2) (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))) :=
  fun h => not_matrixAlgebra_le_diagonalAlgebra_perm h.2.2.1

/-- Infinite index: for the group von Neumann algebra of the stabiliser of a point inside that of
all the permutations of `ℕ`, an inclusion of factors of type II₁, the two traces agree for want
of a finite basis. -/
theorem tracesAgree_groupVN_stabilizer_perm_nat :
    TracesAgree (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm ℕ) (0 : ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) :=
  let h := VonNeumannAlgebra.IndexSanity.jonesIndex_groupVN_stabilizer_perm_nat
  tracesAgree_of_jonesIndex_eq_top h.1.1 h.2.1.1 h.2.2

/-- This inclusion of factors of type II₁ of infinite index is not extremal. -/
theorem not_isExtremal_groupVN_stabilizer_perm_nat :
    ¬ IsExtremal (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm ℕ) (0 : ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) := fun h =>
  h.2.2.2.1 VonNeumannAlgebra.IndexSanity.jonesIndex_groupVN_stabilizer_perm_nat.2.2

/-- A subfactor of type II₁ and index two that is irreducible: the fixed points of the
automorphism of order two of the von Neumann algebra of the affine group of the rational line
given by the sign of the slope. -/
theorem isIrreducible_fixedVN_posAffine :
    IsIrreducible (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
      (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) :=
  ⟨GroupVonNeumann.fixedVN_le _, fun _ hx hxN =>
    GroupVonNeumann.exists_eq_smul_one_of_comm _ GroupVonNeumann.infinite_conj_posAffine
      (GroupVonNeumann.mul_rightRegular_of_mem_groupVN hx)
      (fun _ hh => mem_commutant_iff.mp hxN _ (GroupVonNeumann.leftRegular_mem_fixedVN _ hh))⟩

/-- The same subfactor of index two is extremal. -/
theorem isExtremal_fixedVN_posAffine :
    IsExtremal (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
      (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) :=
  isIrreducible_fixedVN_posAffine.isExtremal
    VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN_posAffine.1
    VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN_posAffine.2.1
    (by
      rw [VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN_posAffine.2.2]
      exact ENNReal.ofNat_ne_top)

open PartialTranslation in
/-- A subfactor of type II₁ of finite index for which the two traces do not agree: for
`0 < t < 1 / 2`, in the factor of the partial translations of the unit interval, the subfactor of
the partial translations of `[0, t)`, each added to its copy in `[t, 1)`. The projection `p` of
`[0, t)` commutes with the subfactor. For a basis `b`, the sum `∑ i, b i * p * star (b i)` acts
on the range of `p` as `1 / t`, whereas the trace `t` of `p` times `∑ i, b i * star (b i)`, the
index `1 / t + 1 / (1 - t)`, is `1 / (1 - t)`. -/
theorem not_tracesAgree_subalgN {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ht : t < 1 / 2) :
    ¬ TracesAgree (intervalData.{0}.subAlg (subalgN t ht0 ht1)) (intervalData.{0}.subAlg ⊤) := by
  intro hagree
  have hNM : intervalData.{0}.subAlg (subalgN t ht0 ht1) ≤ intervalData.{0}.subAlg ⊤ :=
    TracialData.subAlg_mono le_top
  have hω := TracialData.isTrace_subAlg (D := intervalData.{0}) ⊤
  have hE := hω.isExpectation_traceExpectation hNM
  have hidx := jonesIndex_subalgN.{0} ht0 ht1
  have hfin : jonesIndex (intervalData.{0}.subAlg (subalgN t ht0 ht1))
      (intervalData.{0}.subAlg ⊤) ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofReal_ne_top
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top isFactor_interval hNM hω hfin
  have := nontrivial_of_isTrace hω
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one isFactor_interval hE
  have hr' := jonesIndex_eq_of_isQuasiBasis_of_isFactor (isFactor_subalgN ht0 ht1) hE hω
    (fun _ hx => hω.traceExpectation_trace hNM hx) hb hr
  have h1t : 0 < 1 - t := by linarith
  have hrt : (r : ℝ) = t⁻¹ + (1 - t)⁻¹ := by
    rw [hidx] at hr'
    exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) r.2).mp hr').symm
  have hωp := inner_Ω_rep_proj.{0} ht0 ht1
  have h1 := hagree _ _ n b hω
    (hE.isConditionalExpectation hω fun _ hx => hω.traceExpectation_trace hNM hx) hb _
    (TracialData.rep_mem_subAlg trivial) (rep_proj_mem_commutant ht0 ht1)
  have h2 := sum_mul_rep_proj_mul_star_mul ht0 ht1 hb
  rw [h1, hr, hωp, smul_smul, smul_mul_assoc, one_mul] at h2
  have hp0 : intervalData.{0}.rep (elt 0 t 0) ≠ 0 := by
    intro h0
    rw [h0, zero_apply, inner_zero_right] at hωp
    exact ht0.ne' (by exact_mod_cast hωp.symm)
  have h3 : ((t : ℂ) * ((r : ℝ) : ℂ) - (t : ℂ)⁻¹) • intervalData.{0}.rep (elt 0 t 0) = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : t * (r : ℝ) = t⁻¹ := by
      have h6 : ((t * (r : ℝ) : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
        push_cast
        exact sub_eq_zero.mp h4
      exact_mod_cast h6
    rw [hrt] at h5
    field_simp at h5
    nlinarith
  · exact hp0 h4

/-- The subfactor of type II₁ attached to the subinterval of length `1 / 3`, of index `9 / 2`,
is not extremal: at the projection of `[0, 1 / 3)` the two sides of the identity of the traces
are `3` and `3 / 2`. -/
theorem not_isExtremal_subalgN_one_third :
    ¬ IsExtremal
      (PartialTranslation.intervalData.{0}.subAlg
        (PartialTranslation.subalgN (1 / 3) (by norm_num) (by norm_num)))
      (PartialTranslation.intervalData.{0}.subAlg ⊤) := fun h =>
  not_tracesAgree_subalgN (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2

/-- An inclusion of factors of type II₁ of finite index, here `9 / 2`, for which the two traces
do not agree; it is not extremal. -/
theorem exists_isIIOneFactor_jonesIndex_not_isExtremal :
    ∃ N M : VonNeumannAlgebra PartialTranslation.intervalData.{0}.Space,
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M = ENNReal.ofReal (9 / 2) ∧
        ¬ TracesAgree N M ∧ ¬ IsExtremal N M :=
  ⟨_, _, PartialTranslation.isIIOneFactor_subalgN _ _, PartialTranslation.isIIOneFactor_interval,
    TracialData.subAlg_mono le_top, PartialTranslation.jonesIndex_subalgN_one_third,
    not_tracesAgree_subalgN (by norm_num) (by norm_num) (by norm_num),
    not_isExtremal_subalgN_one_third⟩

end Examples

end Subfactor
