import Canon.Subfactor.Index
import Canon.Lemmas.VonNeumann.Basic
import Canon.Lemmas.VonNeumann.Trace
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.VonNeumann.TypeI
import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Subfactor.Witnesses.MatrixAmplification
import Canon.Subfactor.Witnesses.InfiniteIndex
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Witnesses.IntervalSubfactor
import Canon.Subfactor.Witnesses.SubgroupIndex
import Canon.Subfactor.Witnesses.TemperleyLiebTower
import Canon.Lemmas.Subfactor.IndexRestriction
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Subfactor.Witnesses.FiniteGroupActions
import Canon.Subfactor.Witnesses.FiniteGroupFixedPoints

/-!
# Tests for the Jones index

Dual bases: the identity basis, generation, the idempotent matrix. Values of the index: `1` for
an algebra in itself, `(dim H)²` for the scalars in all operators of a finite-dimensional space
(the matrix algebra is free of that rank over the scalars), `∞` when the larger algebra is not
finitely generated or the smaller one has no trace. Well-definedness: over a factor every dual
basis and every trace give the same number. Inclusions of factors of type II₁: the values `4`
(a factor in the `2 × 2` matrices over it), `2` (the fixed points of an automorphism of order
two), `9 / 2` (a subfactor of the factor of partial translations of the unit interval) and `∞`
(a point stabiliser in the permutations of `ℕ`), the bound `1 ≤ [M : N]` with equality exactly
for `N = M`, and the agreement with the index of the trace-preserving conditional expectation.
The index of the von Neumann algebra of a subgroup is the index of the subgroup, which gives
inclusions of factors of type II₁ of every integer index. Finite groups acting on a factor of
type II₁: the fixed points of an automorphism of order `n` have index `n`, and the factor has
index `|Q|` in its crossed product by an outer action of a finite group `Q`. The values of the
index: below `4` only the numbers `4 cos² (π / n)`, so that an index below `(3 + √5) / 2` is `1`
or `2`; each of these numbers and every `r` in `[4, ∞]` is the index of an inclusion of factors
of type II₁. Link with Pimsner–Popa bases.
-/

namespace VonNeumannAlgebra

namespace IndexSanity

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Dual bases -/

/-- The identity is a dual basis of an algebra over itself. -/
theorem isDualBasis_self (M : VonNeumannAlgebra H) :
    IsDualBasis M M (fun _ : Fin 1 => (1 : H →L[ℂ] H)) (fun _ x => x) :=
  ⟨fun _ => one_mem M, fun _ x hx => hx, fun _ x _ y _ => rfl, fun _ a _ x _ => rfl,
    fun x _ => by simp⟩

variable {N M : VonNeumannAlgebra H} {n : ℕ} {b : Fin n → H →L[ℂ] H}
  {f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H}

/-- A dual basis generates: every element of `M` is a combination of the `b i` with coefficients
in `N`, so `M` is a finitely generated left `N`-module. -/
theorem IsDualBasis.exists_eq_sum (h : IsDualBasis N M b f) {x : H →L[ℂ] H} (hx : x ∈ M) :
    ∃ a : Fin n → H →L[ℂ] H, (∀ i, a i ∈ N) ∧ x = ∑ i, a i * b i :=
  ⟨fun i => f i x, fun i => h.2.1 i x hx, (h.2.2.2.2 x hx).symm⟩

/-- The coordinate maps of a dual basis are complex linear on `M`: homogeneity follows from left
`N`-linearity, since `N` contains the scalars. -/
theorem IsDualBasis.map_smul (h : IsDualBasis N M b f) (i : Fin n) (c : ℂ) {x : H →L[ℂ] H}
    (hx : x ∈ M) : f i (c • x) = c • f i x := by
  have h1 := h.2.2.2.1 i (c • (1 : H →L[ℂ] H)) (N.smul_mem c (one_mem N)) x hx
  rwa [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul] at h1

/-- The matrix `(f j (b i))` over `N` attached to a dual basis is idempotent; it presents `M` as
a direct summand of the free module of rank `n`, and the index is its trace. -/
theorem IsDualBasis.idempotent (hNM : N ≤ M) (h : IsDualBasis N M b f) (i j : Fin n) :
    ∑ k, f k (b i) * f j (b k) = f j (b i) := by
  have h1 : f j (b i) = f j (∑ k, f k (b i) * b k) := by rw [h.2.2.2.2 (b i) (h.1 i)]
  rw [h1, h.map_sum j Finset.univ _
    fun k _ => mul_mem (hNM (h.2.1 k _ (h.1 i))) (h.1 k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (h.2.2.2.1 j _ (h.2.1 k _ (h.1 i)) _ (h.1 k)).symm

/-! ### Well-definedness and general values -/

/-- Well-definedness over a factor: for a factor `N` every finite dual basis of `M` over `N` and
every trace of `N` compute the Jones index. -/
theorem jonesIndex_eq_of_isFactor (hN : N.IsFactorB) (hNM : N ≤ M) (hbf : IsDualBasis N M b f)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : N.IsTrace τ) :
    jonesIndex N M = ENNReal.ofReal (∑ i, τ (f i (b i))).re := by
  unfold jonesIndex
  refine le_antisymm ?_ ?_
  · exact iInf_le_of_le n (iInf_le_of_le b (iInf_le_of_le f (iInf_le_of_le τ
      (iInf_le_of_le hbf (iInf_le_of_le hτ le_rfl)))))
  · refine le_iInf fun m => le_iInf fun c => le_iInf fun g => le_iInf fun τ' =>
      le_iInf fun hcg => le_iInf fun hτ' => ?_
    have h1 : ∑ j, τ' (g j (c j)) = ∑ j, τ (g j (c j)) :=
      Finset.sum_congr rfl fun j _ =>
        VonNeumannAlgebra.IsTrace.eq_of_isFactor hN hτ hτ' (hcg.2.1 j _ (hcg.1 j))
    rw [h1, IsDualBasis.sum_trace_eq hNM hcg hbf hτ]

/-- The Jones index of an algebra with a trace in itself is `1`. -/
theorem jonesIndex_self (hN : ∃ τ, N.IsTrace τ) : jonesIndex N N = 1 := by
  have h := jonesIndex_eq_of_isDualBasis le_rfl hN (isDualBasis_self N) 1 fun τ hτ => by
    simp [hτ.map_one]
  simpa using h

/-- The index is `∞` exactly when `N` has no trace or `M` has no finite dual basis over `N`. -/
theorem jonesIndex_eq_top_iff :
    jonesIndex N M = ⊤ ↔ ¬ ((∃ τ, N.IsTrace τ) ∧
      ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H) (f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H),
        IsDualBasis N M b f) := by
  unfold jonesIndex
  constructor
  · rintro h ⟨⟨τ, hτ⟩, n, b, f, hbf⟩
    have hle : (⨅ (n : ℕ) (b : Fin n → H →L[ℂ] H) (f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H)
        (τ : (H →L[ℂ] H) → ℂ) (_ : IsDualBasis N M b f) (_ : N.IsTrace τ),
        ENNReal.ofReal (∑ i, τ (f i (b i))).re) ≤ ENNReal.ofReal (∑ i, τ (f i (b i))).re :=
      iInf_le_of_le n (iInf_le_of_le b (iInf_le_of_le f (iInf_le_of_le τ
        (iInf_le_of_le hbf (iInf_le_of_le hτ le_rfl)))))
    rw [h] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
  · intro h
    simp only [iInf_eq_top]
    intro n b f τ hbf hτ
    exact absurd ⟨⟨τ, hτ⟩, n, b, f, hbf⟩ h

/-- Over the scalars, a finite dual basis forces the algebra to be finite-dimensional; so the
index of the scalars in an infinite-dimensional von Neumann algebra is `∞`. -/
theorem jonesIndex_scalarOperators_eq_top (hM : ¬ FiniteDimensional ℂ M.toStarSubalgebra) :
    jonesIndex (scalarOperators H) M = ⊤ := by
  rw [jonesIndex_eq_top_iff]
  rintro ⟨-, n, b, f, hbf⟩
  apply hM
  have hle : M.toStarSubalgebra.toSubalgebra.toSubmodule ≤ Submodule.span ℂ (Set.range b) := by
    intro x hx
    have hx' : x ∈ M := hx
    rw [← hbf.2.2.2.2 x hx']
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨c, hc⟩ := mem_scalarOperators.1 (hbf.2.1 i x hx')
    rw [hc, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  exact Submodule.finiteDimensional_of_le hle

/-- The matrix units of an orthonormal basis, with the matrix coefficients as coordinate maps,
form a dual basis of the algebra of all operators over the scalars. -/
theorem isDualBasis_matrixUnits {d : ℕ} (e : OrthonormalBasis (Fin d) ℂ H) :
    IsDualBasis (scalarOperators H) (allOperators H)
      (fun k : Fin (d * d) => InnerProductSpace.rankOne ℂ (e (finProdFinEquiv.symm k).1)
        (e (finProdFinEquiv.symm k).2))
      (fun k x => inner ℂ (e (finProdFinEquiv.symm k).1) (x (e (finProdFinEquiv.symm k).2)) •
        (1 : H →L[ℂ] H)) := by
  refine ⟨fun k => mem_allOperators _, fun k x _ => mem_scalarOperators.2 ⟨_, rfl⟩,
    fun k x _ y _ => ?_, fun k a ha x _ => ?_, fun x _ => ?_⟩
  · simp only [add_apply, inner_add_right, add_smul]
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.1 ha
    simp only [smul_mul_assoc, one_mul, smul_apply, inner_smul_right, mul_smul]
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    ext v
    simp only [sum_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
      InnerProductSpace.rankOne_apply]
    have h1 : ∀ i : Fin d, ∑ j : Fin d, inner ℂ (e i) (x (e j)) • inner ℂ (e j) v • e i =
        inner ℂ (e i) (x v) • e i := by
      intro i
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      have h2 : x v = ∑ j, inner ℂ (e j) v • x (e j) := by
        conv_lhs => rw [← e.sum_repr' v]
        rw [map_sum]
        simp_rw [map_smul]
      rw [h2, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, mul_comm]
    simp_rw [h1]
    exact e.sum_repr' (x v)

/-- Value: the index of the scalars in the algebra of all operators on a Hilbert space of finite
dimension `d` is `d²`: the algebra of `d × d` matrices is free of rank `d²` over the scalars. -/
theorem jonesIndex_scalarOperators_allOperators [FiniteDimensional ℂ H] [Nontrivial H] :
    jonesIndex (scalarOperators H) (allOperators H) = (Module.finrank ℂ H : ℝ≥0∞) ^ 2 := by
  set d := Module.finrank ℂ H with hd
  have hτ : (scalarOperators H).IsTrace (normalizedTrace H) :=
    isTrace_allOperators_normalizedTrace.of_le (le_allOperators _)
  have h := jonesIndex_eq_of_isDualBasis (le_allOperators (scalarOperators H)) ⟨_, hτ⟩
    (isDualBasis_matrixUnits (stdOrthonormalBasis ℂ H)) ((d : ℝ) ^ 2) fun τ hτ' => by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply, InnerProductSpace.rankOne_apply]
      have h1 : ∀ i j : Fin d, τ (inner ℂ (stdOrthonormalBasis ℂ H i)
          (inner ℂ (stdOrthonormalBasis ℂ H j) (stdOrthonormalBasis ℂ H j) •
            stdOrthonormalBasis ℂ H i) • (1 : H →L[ℂ] H)) = 1 := by
        intro i j
        rw [hτ'.map_smul _ (one_mem _), hτ'.map_one, mul_one, inner_smul_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
        simp
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
  rw [h, ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast]

/-- Value: the index of the scalars in the algebra of `2 × 2` matrices is `4`. -/
theorem jonesIndex_scalarOperators_allOperators_two :
    jonesIndex (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) = 4 := by
  rw [jonesIndex_scalarOperators_allOperators, finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- Value: the index of the scalars in the algebra of all bounded operators on `ℓ²` is `∞`. -/
theorem jonesIndex_scalarOperators_allOperators_l2 :
    jonesIndex (scalarOperators (lp (fun _ : ℕ => ℂ) 2))
      (allOperators (lp (fun _ : ℕ => ℂ) 2)) = ⊤ :=
  jonesIndex_scalarOperators_eq_top (not_finiteDimensional_allOperators not_finiteDimensional_l2)

/-- Value: without a trace on the smaller algebra the index is `∞` by convention; for instance
the index of the algebra of all bounded operators on `ℓ²` in itself. -/
theorem jonesIndex_allOperators_l2_self :
    jonesIndex (allOperators (lp (fun _ : ℕ => ℂ) 2))
      (allOperators (lp (fun _ : ℕ => ℂ) 2)) = ⊤ := by
  rw [jonesIndex_eq_top_iff]
  rintro ⟨⟨τ, hτ⟩, -⟩
  exact not_isTrace_allOperators not_finiteDimensional_l2 τ hτ

/-- Value: the index of the algebra of `2 × 2` matrices in itself is `1`. -/
theorem jonesIndex_allOperators_two_self :
    jonesIndex (allOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) = 1 :=
  jonesIndex_self ⟨_, isTrace_allOperators_normalizedTrace⟩

/-- Value: the index of the group von Neumann algebra of the permutations of the natural numbers,
a factor of type II₁, in itself is `1`. -/
theorem jonesIndex_groupVN_perm_nat_self :
    jonesIndex (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) = 1 :=
  jonesIndex_self ⟨_, GroupVonNeumann.isTrace_groupVN _⟩

/-! ### Inclusions of factors of type II₁ -/

/-- Value on factors of type II₁: the group von Neumann algebra of the permutations of `ℕ`,
sitting diagonally in the `2 × 2` matrices over it, is an inclusion of factors of type II₁ of
index `4`. -/
theorem jonesIndex_diagonalAlgebra_matrixAlgebra_groupVN :
    (MatrixAmplification.diagonalAlgebra (Fin 2)
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))).IsIIOneFactor ∧
      (MatrixAmplification.matrixAlgebra (Fin 2)
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))).IsIIOneFactor ∧
      jonesIndex
        (MatrixAmplification.diagonalAlgebra (Fin 2)
          (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))))
        (MatrixAmplification.matrixAlgebra (Fin 2)
          (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))) = 4 := by
  have h := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  refine ⟨MatrixAmplification.isIIOneFactor_diagonalAlgebra (Fin 2) h,
    MatrixAmplification.isIIOneFactor_matrixAlgebra (Fin 2) h, ?_⟩
  rw [MatrixAmplification.jonesIndex_diagonalAlgebra_matrixAlgebra (Fin 2) h.2.2,
    Fintype.card_fin]
  norm_num

/-- Value on factors of type II₁: the group von Neumann algebra of the stabiliser of a point has
infinite index in that of all permutations of `ℕ`; both are factors of type II₁. -/
theorem jonesIndex_groupVN_stabilizer_perm_nat :
    (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm ℕ) (0 : ℕ))).IsIIOneFactor ∧
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).IsIIOneFactor ∧
      jonesIndex (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm ℕ) (0 : ℕ)))
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) = ⊤ :=
  let h := GroupVonNeumann.jonesIndex_groupVN_stabilizer (0 : ℕ)
  ⟨h.1, h.2.1, h.2.2.2⟩

section FixedPoints

open GroupVonNeumann

/-- Value (fixed points of an automorphism of order two): for a subgroup `Λ` of index two of a
group `G`, the fixed point algebra of the automorphism of `L(G)` that changes the sign of the
translations outside `Λ` has index `2` in `L(G)`; a translation `u` outside `Λ` gives the basis
`1, u`. -/
theorem jonesIndex_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) :
    jonesIndex (fixedVN Λ) (groupVN (⊤ : Subgroup G)) = 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = signOp Λ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = leftRegular G g := ⟨_, rfl⟩
  have hss : s * s = 1 := by rw [hs]; exact signOp_mul_signOp Λ
  have hss' : ∀ t, s * (s * t) = t := fun t => by rw [← mul_assoc, hss, one_mul]
  have hsu : s * u = -(u * s) := by
    rw [hs, hu]; exact signOp_mul_leftRegular_of_notMem Λ h2 hg
  have huu : star u * u = 1 := by
    rw [hu, star_leftRegular, ← leftRegular_mul, inv_mul_cancel, leftRegular_one]
  have huu' : u * star u = 1 := by
    rw [hu, star_leftRegular, ← leftRegular_mul, mul_inv_cancel, leftRegular_one]
  have hus : star u * s = -(s * star u) := by
    have h := congrArg star hsu
    rw [star_mul, star_neg, star_mul, hs, star_signOp] at h
    rw [hs]; exact h
  have huM : u ∈ groupVN (⊤ : Subgroup G) := by
    rw [hu]; exact leftRegular_mem_groupVN (Subgroup.mem_top g)
  have hconj : ∀ {x : GroupL2 G →L[ℂ] GroupL2 G}, x ∈ groupVN (⊤ : Subgroup G) →
      s * x * s ∈ groupVN (⊤ : Subgroup G) := fun hx => by
    rw [hs]; exact signOp_mul_mul_signOp_mem Λ h2 hx
  have hfix : ∀ {x : GroupL2 G →L[ℂ] GroupL2 G}, x ∈ fixedVN Λ ↔
      x ∈ groupVN (⊤ : Subgroup G) ∧ s * x = x * s := by
    intro x; rw [hs]; exact mem_fixedVN_iff
  have hd : IsDualBasis (fixedVN Λ) (groupVN (⊤ : Subgroup G)) ![1, u]
      ![fun x => (1 / 2 : ℂ) • (x + s * x * s),
        fun x => ((1 / 2 : ℂ) • (x - s * x * s)) * star u] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact one_mem _
      · exact huM
    · intro i x hx
      fin_cases i
      · refine hfix.2 ⟨(groupVN ⊤).smul_mem _ (add_mem hx (hconj hx)), ?_⟩
        show s * ((1 / 2 : ℂ) • (x + s * x * s)) = ((1 / 2 : ℂ) • (x + s * x * s)) * s
        simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_assoc, hss, hss', mul_one]
        rw [add_comm]
      · refine hfix.2 ⟨mul_mem ((groupVN ⊤).smul_mem _ (sub_mem hx (hconj hx))) (star_mem huM),
          ?_⟩
        show s * (((1 / 2 : ℂ) • (x - s * x * s)) * star u)
          = (((1 / 2 : ℂ) • (x - s * x * s)) * star u) * s
        simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, hss', hus,
          mul_neg, neg_sub_neg]
    · intro i x _ y _
      fin_cases i
      · show (1 / 2 : ℂ) • (x + y + s * (x + y) * s)
          = (1 / 2 : ℂ) • (x + s * x * s) + (1 / 2 : ℂ) • (y + s * y * s)
        rw [← smul_add, mul_add, add_mul]
        congr 1
        abel
      · show ((1 / 2 : ℂ) • (x + y - s * (x + y) * s)) * star u
          = ((1 / 2 : ℂ) • (x - s * x * s)) * star u + ((1 / 2 : ℂ) • (y - s * y * s)) * star u
        rw [← add_mul, ← smul_add, mul_add, add_mul]
        congr 2
        abel
    · intro i a ha x _
      have has : s * a = a * s := (hfix.1 ha).2
      have has' : ∀ t, s * (a * t) = a * (s * t) := fun t => by
        rw [← mul_assoc, has, mul_assoc]
      fin_cases i
      · show (1 / 2 : ℂ) • (a * x + s * (a * x) * s) = a * ((1 / 2 : ℂ) • (x + s * x * s))
        simp only [mul_smul_comm, mul_add, mul_assoc, has']
      · show ((1 / 2 : ℂ) • (a * x - s * (a * x) * s)) * star u
          = a * (((1 / 2 : ℂ) • (x - s * x * s)) * star u)
        simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, has']
    · intro x _
      rw [Fin.sum_univ_two]
      show (1 / 2 : ℂ) • (x + s * x * s) * 1 + ((1 / 2 : ℂ) • (x - s * x * s)) * star u * u = x
      rw [mul_one, mul_assoc _ (star u) u, huu, mul_one, ← smul_add]
      have : x + s * x * s + (x - s * x * s) = (2 : ℂ) • x := by
        rw [two_smul]
        abel
      rw [this, smul_smul]
      norm_num
  have hN : ∃ τ, (fixedVN Λ).IsTrace τ :=
    ⟨_, (isTrace_groupVN (⊤ : Subgroup G)).of_le (fixedVN_le Λ)⟩
  have h := jonesIndex_eq_of_isDualBasis (fixedVN_le Λ) hN hd 2 fun τ hτ => by
    rw [Fin.sum_univ_two]
    show τ ((1 / 2 : ℂ) • (1 + s * 1 * s)) + τ (((1 / 2 : ℂ) • (u - s * u * s)) * star u) = _
    have e1 : (1 / 2 : ℂ) • (1 + s * 1 * s) = (1 : GroupL2 G →L[ℂ] GroupL2 G) := by
      rw [mul_one, hss, ← two_smul ℂ (1 : GroupL2 G →L[ℂ] GroupL2 G), smul_smul]
      norm_num
    have e2 : ((1 / 2 : ℂ) • (u - s * u * s)) * star u = (1 : GroupL2 G →L[ℂ] GroupL2 G) := by
      rw [hsu, neg_mul, mul_assoc, hss, mul_one, sub_neg_eq_add, ← two_smul ℂ u, smul_smul,
        smul_mul_assoc, huu']
      norm_num
    rw [e1, e2, hτ.map_one]
    norm_num
  rw [h]
  norm_num

/-- Value on factors of type II₁: in the group von Neumann algebra of the affine group of the
rational line, the fixed points of the automorphism that changes the sign of the translations by
orientation-reversing maps form a factor of type II₁ of index `2`. -/
theorem jonesIndex_fixedVN_posAffine :
    (fixedVN posAffine).IsIIOneFactor ∧
      (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))).IsIIOneFactor ∧
      jonesIndex (fixedVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) = 2 :=
  ⟨isIIOneFactor_fixedVN_posAffine, isIIOneFactor_groupVN_affine,
    jonesIndex_fixedVN posAffine (fun _ _ ha hb => mul_mem_posAffine_of_notMem ha hb)
      homothety_neg_one_notMem_posAffine⟩

end FixedPoints

/-- A value that is not an integer: in the factor of type II₁ of the partial translations of the
unit interval, the subfactor attached to the subinterval of length `1 / 3` has index `9 / 2`. -/
theorem jonesIndex_subalgN_one_third :
    (PartialTranslation.intervalData.{0}.subAlg
        (PartialTranslation.subalgN (1 / 3) (by norm_num) (by norm_num))).IsIIOneFactor ∧
      (PartialTranslation.intervalData.{0}.subAlg ⊤).IsIIOneFactor ∧
      jonesIndex
        (PartialTranslation.intervalData.{0}.subAlg
          (PartialTranslation.subalgN (1 / 3) (by norm_num) (by norm_num)))
        (PartialTranslation.intervalData.{0}.subAlg ⊤) = ENNReal.ofReal (9 / 2) :=
  ⟨PartialTranslation.isIIOneFactor_subalgN _ _, PartialTranslation.isIIOneFactor_interval,
    PartialTranslation.jonesIndex_subalgN_one_third⟩

/-- The source's definition: for factors `N ≤ M` and a trace `τ` of `M`, the Jones index is the
index of the `τ`-preserving conditional expectation of `M` onto `N`. -/
theorem jonesIndex_eq_kosakiIndex_traceExpectation (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hNM : N ≤ M) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    jonesIndex N M = Subfactor.kosakiIndex N M (traceExpectation N τ) := by
  have hH : Nontrivial H := Subfactor.nontrivial_of_isTrace hτ
  rw [Subfactor.kosakiIndex_eq_quasiBasisIndex hN hM (hτ.isExpectation_traceExpectation hNM)]
  exact Subfactor.jonesIndex_eq_quasiBasisIndex_traceExpectation
    (fun _ _ _ _ hM hNM hτ h => exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
    hN hM hNM hτ

/-- The index of an inclusion of factors of type II₁ is at least `1`. -/
theorem one_le_jonesIndex (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) :
    1 ≤ jonesIndex N M := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hH : Nontrivial H := Subfactor.nontrivial_of_isTrace hτ
  have hE := hτ.isExpectation_traceExpectation hNM
  rw [jonesIndex_eq_kosakiIndex_traceExpectation hN.1 hM.1 hNM hτ,
    Subfactor.kosakiIndex_eq_quasiBasisIndex hN.1 hM.1 hE]
  exact Subfactor.one_le_quasiBasisIndex hE

/-- The index of an inclusion of factors of type II₁ is `1` exactly when the two coincide. -/
theorem jonesIndex_eq_one_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) :
    jonesIndex N M = 1 ↔ N = M := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  exact Subfactor.jonesIndex_eq_one_iff_of_basis
    (fun _ _ _ _ hM hNM hτ h => exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
    hN.1 hM.1 hNM hτ

/-- The index is multiplicative along inclusions `N ≤ M ≤ P` of factors of type II₁:
`[P : N] = [P : M] * [M : N]`, where the product is infinite as soon as one of the two indices
is, both being at least `1`. -/
theorem jonesIndex_mul {P : VonNeumannAlgebra H} (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hP : P.IsIIOneFactor) (hNM : N ≤ M) (hMP : M ≤ P) :
    jonesIndex N P = jonesIndex M P * jonesIndex N M := by
  obtain ⟨τ, hτ⟩ := hP.2.2
  exact Subfactor.jonesIndex_mul_of_basis
    (fun _ _ _ _ hM hNM hτ h => exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
    hN.1 hM.1 hP.1 hNM hMP hτ

/-- No default value is reached on inclusions of factors of type II₁: there the trace sum of
every finite dual basis, for every trace of `N`, is a real number `c ≥ 1`, so taking the real
part and cutting off at `0` in the definition of the index change nothing. -/
theorem IsDualBasis.exists_one_le_sum_trace_eq (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hbf : IsDualBasis N M b f) {τ : (H →L[ℂ] H) → ℂ} (hτ : N.IsTrace τ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∑ i, τ (f i (b i)) = (c : ℂ) := by
  obtain ⟨σ, hσ⟩ := hM.2.2
  have hH : Nontrivial H := Subfactor.nontrivial_of_isTrace hσ
  have hE := hσ.isExpectation_traceExpectation hNM
  obtain ⟨u, hu⟩ := hσ.exists_isQuasiBasis_of_isDualBasis hM.1 hNM hbf
  obtain ⟨r, hr⟩ := hu.exists_sum_eq_smul_one hM.1 hE
  have hr' : ∑ i, u i * star (u i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  refine ⟨r, hu.one_le hE hr', ?_⟩
  rw [IsDualBasis.sum_trace_eq hNM hbf (hu.isDualBasis hE) hτ,
    ← hu.sum_trace_map_star_mul hσ (fun x hx => hσ.traceExpectation_trace hNM hx) hr']
  exact Finset.sum_congr rfl fun i _ => IsTrace.eq_of_isFactor hN.1 (hσ.of_le hNM) hτ
    (hE.map_mem (mul_mem (star_mem (hu.mem i)) (hu.mem i)))

/-! ### The index of a subgroup -/

/-- For a subgroup `Λ` of finite index of a group `G`, the Jones index of the von Neumann algebra
of `Λ` in the von Neumann algebra of `G`, both acting on `ℓ²(G)`, is the index of `Λ` in `G`. -/
theorem jonesIndex_groupVN_eq_subgroup_index {G : Type*} [Group G] (Λ : Subgroup G)
    [Λ.FiniteIndex] :
    jonesIndex (GroupVonNeumann.groupVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) =
      Λ.index :=
  GroupVonNeumann.jonesIndex_groupVN_eq_index Λ

/-- When the von Neumann algebra of `G` is a factor, the Jones index of the von Neumann algebra
of a subgroup `Λ` of infinite index is `∞`. -/
theorem jonesIndex_groupVN_eq_top_of_index_eq_zero {G : Type*} [Group G] (Λ : Subgroup G)
    (hG : (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsFactorB) (h : Λ.index = 0) :
    jonesIndex (GroupVonNeumann.groupVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) = ⊤ := by
  rw [GroupVonNeumann.jonesIndex_groupVN Λ hG, if_pos h]

/-- For every integer `n ≥ 1` there is an inclusion of factors of type II₁ of Jones index `n`:
the von Neumann algebra of a subgroup of index `n` of the affine group of the rational line in
the von Neumann algebra of the whole group. -/
theorem exists_isIIOneFactor_jonesIndex_eq_natCast {n : ℕ} (hn : n ≠ 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        jonesIndex N M = n :=
  ⟨_, _, _, _, _, _, GroupVonNeumann.jonesIndex_groupVN_valAffine hn⟩

/-! ### Finite groups acting on a factor of type II₁ -/

/-- **The index of a fixed point algebra, `[M : M^G] = |G|`, for the cyclic group of every
order.** For every `n ≥ 1` there are a factor `M` of type II₁ and a unitary `W` on its Hilbert
space such that conjugation by `W` is an automorphism of `M` of order exactly `n`, and the fixed
point algebra `N` of this automorphism is a factor of type II₁ with `[M : N] = n`. -/
theorem exists_fixedPoints_jonesIndex_eq_natCast {n : ℕ} (hn : n ≠ 0) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K) (W : K →L[ℂ] K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        W * star W = 1 ∧ star W * W = 1 ∧ (∀ x ∈ M, W * x * star W ∈ M) ∧ W ^ n = 1 ∧
        (∀ j, 0 < j → j < n → ∃ x ∈ M, W ^ j * x ≠ x * W ^ j) ∧
        (∀ x, x ∈ N ↔ x ∈ M ∧ W * x = x * W) ∧ jonesIndex N M = n :=
  ⟨_, _, _, _, GroupVonNeumann.exists_isIIOneFactor_fixedPoints_jonesIndex hn⟩

/-- **The index of a fixed point algebra, `[M : M^G] = |G|`, for every finite group.** For every
finite group `Q` there are a factor `M` of type II₁ and a unitary representation `W` of `Q` on
its Hilbert space such that conjugation by each `W q` is an automorphism of `M`, outer for
`q ≠ 1` (no unitary of `M` implements it), and the fixed point algebra `N` of these
automorphisms is a factor of type II₁ with `[M : N]` the order of `Q`. -/
theorem exists_fixedPoints_jonesIndex_eq_card (Q : Type) [Group Q] [Fintype Q] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K) (W : Q → K →L[ℂ] K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        W 1 = 1 ∧ (∀ q q', W (q * q') = W q * W q') ∧ (∀ q, star (W q) = W q⁻¹) ∧
        (∀ q, ∀ x ∈ M, W q * x * W q⁻¹ ∈ M) ∧
        (∀ q, q ≠ 1 → ¬ ∃ u ∈ M, star u * u = 1 ∧ u * star u = 1 ∧
          ∀ x ∈ M, W q * x * W q⁻¹ = u * x * star u) ∧
        (∀ x, x ∈ N ↔ x ∈ M ∧ ∀ q, W q * x = x * W q) ∧
        jonesIndex N M = Fintype.card Q :=
  GroupVonNeumann.exists_isIIOneFactor_fixedPoints Q

/-- **The index of a crossed product, `[N ⋊ G : N] = |G|`, for every finite group.** For every
finite group `Q` there are factors `N ≤ M` of type II₁ and a unitary representation `u` of `Q`
in `M` that normalises `N`, such that every element of `M` is in a unique way a sum
`∑ q, a q * u q` with coefficients in `N` and only the scalars of `M` commute with `N`, so that
`M` is the crossed product of `N` by an outer action of `Q`; and `[M : N]` is the order of
`Q`. -/
theorem exists_crossedProduct_jonesIndex_eq_card (Q : Type) [Group Q] [Fintype Q] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K) (u : Q → K →L[ℂ] K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        N ≤ M ∧ (∀ q, u q ∈ M) ∧ u 1 = 1 ∧ (∀ q q', u (q * q') = u q * u q') ∧
        (∀ q, star (u q) = u q⁻¹) ∧ (∀ q, ∀ x ∈ N, u q * x * u q⁻¹ ∈ N) ∧
        (∀ m ∈ M, ∃ a : Q → K →L[ℂ] K, (∀ q, a q ∈ N) ∧ m = ∑ q, a q * u q) ∧
        (∀ a : Q → K →L[ℂ] K, (∀ q, a q ∈ N) → ∑ q, a q * u q = 0 → ∀ q, a q = 0) ∧
        (∀ m ∈ M, (∀ x ∈ N, m * x = x * m) → ∃ c : ℂ, m = c • (1 : K →L[ℂ] K)) ∧
        jonesIndex N M = Fintype.card Q :=
  GroupVonNeumann.exists_isIIOneFactor_crossedProduct Q

/-! ### The values of the index -/

/-- Jones' restriction: an index below `4` of an inclusion of factors of type II₁ is
`4 cos² (π / n)` for some `n ≥ 3`. -/
theorem exists_jonesIndex_eq_four_mul_cos_sq (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (h : jonesIndex N M < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ jonesIndex N M = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2) := by
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hH : Nontrivial H := Subfactor.nontrivial_of_isTrace hτ
  have hE := hτ.isExpectation_traceExpectation hNM
  have hτE : ∀ x ∈ M, τ (traceExpectation N τ x) = τ x :=
    fun x hx => hτ.traceExpectation_trace hNM hx
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_jonesIndex_ne_top hM.1 hNM hτ (ne_top_of_lt h)
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM.1 hE
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have hidx := Subfactor.jonesIndex_eq_of_isQuasiBasis_of_isFactor hN.1 hE hτ hτE hb hr'
  rcases Subfactor.restriction_of_pimsnerPopaBasis hτ hE hτE hb hr' with h4 | ⟨m, hm, hc⟩
  · exfalso
    rw [hidx] at h
    have h4' : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact ENNReal.ofReal_le_ofReal h4
    exact absurd h (not_lt.mpr h4')
  · exact ⟨m, hm, by rw [hidx, hc]⟩

/-- The index is quantised: an index below the square of the golden ratio `(3 + √5) / 2` of an
inclusion of factors of type II₁ is `1` or `2`. -/
theorem jonesIndex_eq_one_or_eq_two_of_lt (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (h : jonesIndex N M < ENNReal.ofReal ((3 + Real.sqrt 5) / 2)) :
    jonesIndex N M = 1 ∨ jonesIndex N M = 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h4 : ENNReal.ofReal ((3 + Real.sqrt 5) / 2) < 4 := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by nlinarith)
  obtain ⟨n, hn, hidx⟩ := exists_jonesIndex_eq_four_mul_cos_sq hN hM hNM (h.trans h4)
  obtain rfl | rfl | hn5 : n = 3 ∨ n = 4 ∨ 5 ≤ n := by omega
  · left
    rw [hidx, Nat.cast_ofNat, Real.cos_pi_div_three]
    norm_num
  · right
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hidx, Nat.cast_ofNat, Real.cos_pi_div_four, div_pow, h2]
    norm_num
  · exfalso
    have hn5' : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    have hle : Real.pi / n ≤ Real.pi / 5 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn5'
    have hpos : 0 ≤ Real.pi / n := div_nonneg Real.pi_pos.le (by linarith)
    have hcos : Real.cos (Real.pi / 5) ≤ Real.cos (Real.pi / n) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hpos (by linarith [Real.pi_pos]) hle
    rw [Real.cos_pi_div_five] at hcos
    have hsq : (3 + Real.sqrt 5) / 2 ≤ 4 * Real.cos (Real.pi / n) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (1 + Real.sqrt 5) / 4 := by positivity
      have := pow_le_pow_left₀ h0 hcos 2
      nlinarith
    rw [hidx] at h
    exact absurd h (not_lt.mpr (ENNReal.ofReal_le_ofReal hsq))

/-- An inclusion of factors of type II₁ of index below `2` is an equality. -/
theorem eq_of_jonesIndex_lt_two (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : jonesIndex N M < 2) : N = M := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ((3 + Real.sqrt 5) / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rcases jonesIndex_eq_one_or_eq_two_of_lt hN hM hNM (h.trans_le h2) with h1 | h1
  · exact (jonesIndex_eq_one_iff hN hM hNM).mp h1
  · exact absurd h (by rw [h1]; exact lt_irrefl _)

/-- Every number `4 cos² (π / n)`, `n ≥ 3`, is the Jones index of an inclusion of factors of type
II₁. -/
theorem exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq {n : ℕ} (hn : 3 ≤ n) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        jonesIndex N M = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2) :=
  Subfactor.exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq.{0} n hn

/-- The square of the golden ratio, `4 cos² (π / 5) = (3 + √5) / 2`, is the Jones index of an
inclusion of factors of type II₁; by `jonesIndex_eq_one_or_eq_two_of_lt` every smaller index is
`1` or `2`. -/
theorem exists_isIIOneFactor_jonesIndex_eq_goldenRatio_sq :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        jonesIndex N M = ENNReal.ofReal ((3 + Real.sqrt 5) / 2) := by
  obtain ⟨K, i1, i2, i3, N, M, hN, hM, hNM, h⟩ :=
    exists_isIIOneFactor_jonesIndex_eq_four_mul_cos_sq (n := 5) (by norm_num)
  refine ⟨K, i1, i2, i3, N, M, hN, hM, hNM, ?_⟩
  rw [h, Nat.cast_ofNat, Real.cos_pi_div_five]
  congr 1
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- Every `r` in `[4, ∞]` is the Jones index of an inclusion of factors of type II₁. -/
theorem exists_isIIOneFactor_jonesIndex_eq_of_four_le (r : ℝ≥0∞) (hr : 4 ≤ r) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        jonesIndex N M = r :=
  PartialTranslation.exists_isIIOneFactor_jonesIndex_eq.{0} r hr

/-! ### Link with Pimsner–Popa bases -/

/-- Link with the index of a conditional expectation: for a factor `N`, a trace `τ` of `M` and a
finite Pimsner–Popa basis `u` of `M` over `N` for the `τ`-preserving conditional expectation `E`,
the Jones index is the scalar `∑ i, u i * star (u i)`. -/
theorem jonesIndex_eq_of_isPimsnerPopaBasis (hN : N.IsFactorB) {E : (H →L[ℂ] H) → H →L[ℂ] H}
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) {m : ℕ} {u : Fin m → H →L[ℂ] H}
    (hu : Subfactor.IsPimsnerPopaBasis N M τ E u) {c : ℝ}
    (hc : ∑ i, u i * star (u i) = (c : ℂ) • (1 : H →L[ℂ] H)) :
    jonesIndex N M = ENNReal.ofReal c :=
  Subfactor.jonesIndex_eq_of_isQuasiBasis_of_isFactor hN hu.isExpectation hτ
    (fun _ hx => hu.isConditionalExpectation.map_eq hx) hu.isQuasiBasis hc

end IndexSanity

end VonNeumannAlgebra
