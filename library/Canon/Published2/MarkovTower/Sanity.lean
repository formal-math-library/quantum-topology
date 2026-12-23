import Canon.Algebra.Star.TracialState
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.ToCommutingSquares
import Canon.Lemmas.LambdaLattice.Weighted
import Canon.Lemmas.Subfactor.TowerPositive
import Canon.Published2.MarkovTower

/-!
# Tests for Markov towers

Examples: the rows of a λ-lattice, with or without a trace, among them the tensor powers of a matrix
algebra; the Jones tower of a subfactor of finite index; the constant towers of parameter one.

Non-examples: constant towers with other Jones projections; a Markov tower without a trace that its
expectations preserve.

Properties: an element of an algebra of the tower commutes with the later Jones projections; right
multiplication by a Jones projection is injective on the algebra before it; the elements that
commute with the Jones projection form the algebra before that one; the tower and its Jones
projections determine the expectations; the trace of a tracial Markov tower is a Markov trace.
-/

namespace Published2.MarkovTowerSanity

open Published2 Module
open scoped ComplexOrder

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-! ### Examples -/

/-- **Every row of a λ-lattice of commuting squares is a Markov tower.** -/
theorem isMarkovTower_commutingSquareLattice (L : CommutingSquareLattice 𝔄) (i : ℕ) :
    IsMarkovTower (fun n => L.alg i (i + n)) (fun n => L.condR i (i + n))
      (fun n => ⟨L.e (i + n + 1), L.e_mem_alg (by omega) (by omega)⟩) (L.modulus⁻¹ ^ 2) where
  le_succ n := L.alg_le_succ _ _
  apply_of_mem n := L.condR_of_mem i (i + n)
  apply_mul_mul n a b x y h := Subtype.ext (L.condR_mul_mul i (i + n) a b x y h)
  apply_nonneg n x := by
    obtain ⟨y, hy⟩ := L.condR_nonneg i (i + n) x
    exact AddSubmonoid.subset_closure ⟨y, hy.symm⟩
  eq_zero_of_apply n := L.condR_faithful i (i + n)
  pos := pow_pos (inv_pos.2 L.modulus_pos) 2
  isStarProjection n :=
    have h := L.e_isStarProjection (i + n + 1) (by omega)
    ⟨Subtype.ext h.1, Subtype.ext h.2⟩
  isJonesSequence := by
    rw [Complex.ofReal_pow, Complex.ofReal_inv]
    exact ⟨fun n => (L.e_isStarProjection _ (by omega)).1,
      fun m => L.e_mul_e_succ_mul_e (i + m + 1) (by omega),
      fun m => L.e_succ_mul_e_mul_e_succ (i + m + 1) (by omega),
      fun m n h => L.e_mul_comm _ _ (by omega) (by omega)⟩
  mul_mul n := L.e_mul_mul_e i (i + n) (by omega)
  apply_e n := Subtype.ext (by
    rw [L.condR_e i (i + (n + 1)) (by omega) _ rfl, Complex.ofReal_pow, Complex.ofReal_inv]
    rfl)
  pull_down n x := by
    let e := L.e (i + n + 1)
    let S := (L.alg i (i + (n + 2))).toSubalgebra.toSubmodule
    let T := (L.alg i (i + (n + 1))).toSubalgebra.toSubmodule
    have hT : FiniteDimensional ℂ T := L.alg_finite _ _
    have hS : FiniteDimensional ℂ S := L.alg_finite _ _
    have hfin : finrank ℂ (T.map (LinearMap.mulRight ℂ e)) = finrank ℂ T := by
      rw [← LinearMap.range_domRestrict]
      exact LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2
        fun y hy => Subtype.ext (L.eq_zero_of_mul_e_eq_zero (by omega) y.2 hy)))
    have heq := Submodule.eq_of_le_of_finrank_eq
      (Submodule.map_mono (L.alg_le_succ i (i + (n + 1))) :
        T.map (LinearMap.mulRight ℂ e) ≤ S.map (LinearMap.mulRight ℂ e))
      (hfin.trans (L.finrank_alg_mul_e i (i + (n + 1)) (by omega)).symm)
    obtain ⟨y, hy, h⟩ := heq.ge ⟨x, x.2, rfl⟩
    exact ⟨⟨y, hy⟩, h.symm⟩

/-- **Every row of a λ-lattice with a trace is a tracial Markov tower.** -/
theorem isTracialMarkovTower_lambdaLattice (L : LambdaLattice 𝔄) (i : ℕ) :
    IsTracialMarkovTower (fun n => L.alg i (i + n)) L.tr
      (fun n => L.restrictCond i (i + n + 1) i (i + n))
      (fun n => ⟨L.e (i + n + 1), L.toCommutingSquareLattice.e_mem_alg (by omega) (by omega)⟩)
      (L.modulus⁻¹ ^ 2) :=
  { isMarkovTower_commutingSquareLattice L.toCommutingSquareLattice i with
    finiteDimensional := fun _ => L.alg_finite _ _
    tr_one := L.tr_one
    tr_mul_comm := fun _ x y => L.tr_mul_comm x y
    tr_star_mul_self_pos := fun _ x hx => L.tr_star_mul_self_pos x fun h => hx (Subtype.ext h)
    tr_apply := fun _ _ => L.tr_cond _ _ _ }

/-- The tensor powers of the algebra of `n × n` matrices, with the partial traces and the
projections onto the maximally entangled vectors, form a tracial Markov tower with the parameter
`n⁻²`. -/
theorem exists_isTracialMarkovTower_tensorPower (n : ℕ) [NeZero n] :
    ∃ E e, IsTracialMarkovTower (TensorTower.interval n 0) TensorTower.tr E e ((n : ℝ)⁻¹ ^ 2) ∧
      ∀ k, (e k : TensorTower n) = TensorTower.jones n (k + 1) ∧
        ∀ x, (E k x : TensorTower n) = TensorTower.intervalCond 0 k x := by
  have h : (fun k => TensorTower.interval n 0 (0 + k)) = TensorTower.interval n 0 :=
    funext fun k => by rw [zero_add]
  rw [← h]
  exact ⟨_, _, isTracialMarkovTower_lambdaLattice (LambdaLattice.tensorLattice n) 0, fun k =>
    ⟨congrArg (fun j => TensorTower.jones n (j + 1)) (zero_add k), fun x =>
      congrArg (fun j => TensorTower.intervalCond 0 j (x : TensorTower n)) (zero_add k)⟩⟩

open Subfactor.Tower in
/-- **The Jones tower of a subfactor of finite index is a Markov tower**, whose parameter is the
inverse of the index and whose expectations preserve the trace. -/
theorem exists_isMarkovTower_of_isJonesTower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {T : ℕ → StarSubalgebra ℂ 𝔄} {e : ℕ → 𝔄} {tr : 𝔄 →ₗ[ℂ] ℂ}
    (h : Subfactor.IsJonesTower N M T e tr) :
    ∃ E, IsMarkovTower T E (fun n => ⟨e (n + 1), h.isAlgebraic.e_mem n⟩)
      (VonNeumannAlgebra.jonesIndex N M).toReal⁻¹ ∧
        ∀ n (x : T (n + 1)), tr (E n x) = tr x := by
  have hT := h.isAlgebraic
  obtain ⟨τ, hτ, hτe⟩ := hT.exists_tau_pos
  have hindex : (VonNeumannAlgebra.jonesIndex N M).toReal⁻¹ = τ := by
    rw [h.jonesIndex_eq, hτe, Complex.ofReal_re, ENNReal.toReal_ofReal (inv_pos.2 hτ).le, inv_inv]
  let E (n : ℕ) : T (n + 1) →ₗ[ℂ] T n :=
    { toFun := fun x => ⟨cexp T tr n x, cexp_mem T tr n x⟩
      map_add' := fun x y => Subtype.ext (cexp_eq hT (add_mem x.2 y.2)
        (add_mem (cexp_mem T tr n x) (cexp_mem T tr n y)) fun z hz => by
          change tr ((cexp T tr n x + cexp T tr n y) * z) = tr ((x + y : 𝔄) * z)
          rw [add_mul, map_add, tr_cexp_mul hT x.2 hz, tr_cexp_mul hT y.2 hz, ← map_add, ← add_mul])
      map_smul' := fun c x => Subtype.ext (cexp_smul hT c x.2) }
  refine ⟨E, hindex ▸
    { le_succ := hT.mono
      apply_of_mem := fun n x hx => cexp_eq hT x.2 hx fun _ _ => rfl
      apply_mul_mul := fun n a b x y hy => Subtype.ext ?_
      apply_nonneg := fun n x => ?_
      eq_zero_of_apply := fun n x hx => Subtype.ext (cexp_star_mul_self_eq_zero hT x.2
        (congrArg Subtype.val hx))
      pos := hτ
      isStarProjection := fun n => ⟨Subtype.ext (hT.e_isStarProjection n).1,
        Subtype.ext (hT.e_isStarProjection n).2⟩
      isJonesSequence := ⟨fun n => hT.e_mul_self n, fun n => hτe ▸ hT.e_mul_e_succ_mul_e n,
        fun n => hτe ▸ hT.e_succ_mul_e_mul_e_succ n,
        fun m n hmn => hT.e_mul_comm (by omega) (by omega)⟩
      mul_mul := fun n x => e_mul_mul_e_eq_cexp hT x.2
      apply_e := fun n => Subtype.ext ((cexp_e hT n).trans (by rw [hτe]; rfl))
      pull_down := fun n x => ?_ }, fun n x => tr_cexp hT x.2⟩
  · change cexp T tr n y = a * cexp T tr n x * b
    rw [hy, cexp_mul_right hT b.2 (mul_mem (hT.mono n a.2) x.2), cexp_mul_left hT a.2 x.2]
  · obtain ⟨m, a, ha⟩ := exists_isBasisPairAt_star h n
    have hx (k : Fin m) : star (a k) * (x : 𝔄) ∈ T (n + 1) := mul_mem (ha.2.1 k) x.2
    let c (k : Fin m) : T n := ⟨_, cexp_mem T tr n (star (a k) * x)⟩
    have h1 (k : Fin m) : star (x : 𝔄) * (a k * c k) = star (star (a k) * (x : 𝔄)) * c k := by
      rw [star_mul, star_star, mul_assoc]
    have key : E n (star x * x) = ∑ k, star (c k) * c k := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      change cexp T tr n (star (x : 𝔄) * x) = _
      rw [← ha.sum_mul_cexp hT x.2, Finset.mul_sum, ha.sum_mul_cexp hT x.2, cexp_sum hT _ _
        fun k _ => h1 k ▸ mul_mem (star_mem (hx k)) (hT.mono n (c k).2)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h1 k, cexp_mul_right hT (c k).2 (star_mem (hx k)), cexp_star hT (hx k)]
      rfl
    rw [key]
    exact sum_mem fun k _ => AddSubmonoid.subset_closure ⟨_, rfl⟩
  · obtain ⟨y, hy, h1⟩ := hT.exists_mul_mul_e_eq n x.2 (one_mem (T (n + 1)))
    exact ⟨⟨y, hy⟩, by simpa using h1⟩

/-- **A Markov tower need not have a trace.**  The tensor powers of the algebra of `2 × 2` matrices,
with the expectations for a state that is not the trace, form a Markov tower whose expectations
preserve no trace. -/
theorem exists_isMarkovTower_forall_not_isTracialMarkovTower :
    ∃ (M : ℕ → StarSubalgebra ℂ (TensorTower 2)) (E : _) (e : _) (τ : ℝ), IsMarkovTower M E e τ ∧
      ∀ tr, ¬ IsTracialMarkovTower M tr E e τ := by
  refine ⟨_, _, _, _, isMarkovTower_commutingSquareLattice
    (CommutingSquareLattice.weighted (1 / 3) (by norm_num) (by norm_num)) 0, fun tr h => ?_⟩
  have h1 (c₀ c₁ : ℂ) :
      tr (TensorTower.diag 0 c₀ c₁) = (1 - (1 / 3 : ℝ)) * c₀ + (1 / 3 : ℝ) * c₁ := by
    have h2 := h.tr_apply 0 ⟨_, CommutingSquareLattice.diag_mem_weighted_alg _ _ c₀ c₁⟩
    rw [CommutingSquareLattice.weighted_condR_diag _ _ c₀ c₁ _ rfl, map_smul, h.tr_one] at h2
    simpa using h2.symm
  have hu (k l : Fin 2) : TensorTower.siteUnit 0 k l ∈ TensorTower.loc 2 (Finset.Ico 0 1) :=
    TensorTower.siteUnit_mem_loc 0 k l
  have h2 : tr (TensorTower.siteUnit 0 0 1 * TensorTower.siteUnit 0 1 0) =
      tr (TensorTower.siteUnit 0 1 0 * TensorTower.siteUnit 0 0 1) :=
    h.tr_mul_comm 1 ⟨_, hu 0 1⟩ ⟨_, hu 1 0⟩
  have h3 := h1 1 0
  have h4 := h1 0 1
  rw [TensorTower.diag, one_smul, zero_smul, add_zero] at h3
  rw [TensorTower.diag, one_smul, zero_smul, zero_add] at h4
  rw [TensorTower.siteUnit_mul_siteUnit_same, TensorTower.siteUnit_mul_siteUnit_same, h3, h4] at h2
  norm_num at h2

/-! ### Properties -/

section properties

variable {M : ℕ → StarSubalgebra ℂ 𝔄} {tr : 𝔄 →ₗ[ℂ] ℂ} {E : ∀ n, M (n + 1) →ₗ[ℂ] M n}
  {e : ∀ n, M (n + 2)} {τ : ℝ}

/-- An element of an algebra of the tower commutes with the later Jones projections. -/
theorem commute_jones (h : IsMarkovTower M E e τ) {k n : ℕ} (hkn : k ≤ n) (x : M k) :
    Commute (x : 𝔄) (e n) := by
  have hle : M k ≤ M n := monotone_nat_of_le_succ h.le_succ hkn
  have key : ∀ y ∈ M n, y * e n = e n * y * e n := fun y hy => by
    have h1 := h.mul_mul n ⟨y, h.le_succ n hy⟩
    rw [h.apply_of_mem n _ hy] at h1
    exact h1.symm
  have h1 := congrArg star (key (star x) (star_mem (hle x.2)))
  have he : star (e n : 𝔄) = e n := congrArg Subtype.val (h.isStarProjection n).2
  rw [star_mul, star_mul, star_mul, star_star, he] at h1
  exact (key x (hle x.2)).trans ((mul_assoc _ _ _).trans h1.symm)

/-- An element of `M (n + 1)` is determined by its product with the Jones projection `e n`. -/
theorem eq_of_mul_jones_eq (h : IsMarkovTower M E e τ) (n : ℕ) {x y : M (n + 1)}
    (hxy : (x : 𝔄) * e n = y * e n) : x = y := by
  have key (x : M (n + 1)) :
      E (n + 1) ⟨x * e n, mul_mem (h.le_succ _ x.2) (e n).2⟩ = (τ : ℂ) • x := by
    rw [h.apply_mul_mul (n + 1) x 1 (e n) _ (by simp), h.apply_e, mul_one, mul_smul_comm, mul_one]
  have h1 := key x
  simp only [hxy] at h1
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 h.pos.ne') (h1.symm.trans (key y))

/-- **The algebras are determined by the next one and the Jones projection**: `M n` consists of the
elements of `M (n + 1)` that commute with `e n`. -/
theorem mem_iff_commute (h : IsMarkovTower M E e τ) (n : ℕ) (x : M (n + 1)) :
    (x : 𝔄) ∈ M n ↔ Commute (x : 𝔄) (e n) := by
  refine ⟨fun hx => commute_jones h le_rfl ⟨x, hx⟩, fun hc => ?_⟩
  have h1 := h.mul_mul n x
  have he : (e n : 𝔄) * e n = e n := congrArg Subtype.val (h.isStarProjection n).1
  rw [← hc.eq, mul_assoc, he] at h1
  exact congrArg Subtype.val (eq_of_mul_jones_eq h n (y := ⟨E n x, h.le_succ n (E n x).2⟩) h1) ▸
    (E n x).2

/-- **The expectations are determined** by the algebras and the Jones projections. -/
theorem expectation_unique (h : IsMarkovTower M E e τ) {E' : ∀ n, M (n + 1) →ₗ[ℂ] M n} {τ' : ℝ}
    (h' : IsMarkovTower M E' e τ') : E = E' := by
  refine funext fun n => LinearMap.ext fun x => Subtype.ext ?_
  exact congrArg (fun y : M (n + 1) => (y : 𝔄)) (eq_of_mul_jones_eq h n
    (x := ⟨E n x, h.le_succ n (E n x).2⟩) (y := ⟨E' n x, h.le_succ n (E' n x).2⟩)
    ((h.mul_mul n x).symm.trans (h'.mul_mul n x)))

/-- The involution of the algebras is proper, as in a C*-algebra. -/
theorem eq_zero_of_star_mul_self (h : IsMarkovTower M E e τ) (n : ℕ) (x : M n)
    (hx : star x * x = 0) : x = 0 := by
  have h1 : star (⟨x, h.le_succ n x.2⟩ : M (n + 1)) * ⟨x, h.le_succ n x.2⟩ = 0 :=
    Subtype.ext (congrArg (fun y : M n => (y : 𝔄)) hx)
  have h2 := h.eq_zero_of_apply n ⟨x, h.le_succ n x.2⟩ (by rw [h1, map_zero])
  exact Subtype.ext (congrArg (fun y : M (n + 1) => (y : 𝔄)) h2)

/-- **The Markov property of the trace**: `tr (x * e n) = τ * tr x` for `x` in `M (n + 1)`. -/
theorem tr_mul_jones (h : IsTracialMarkovTower M tr E e τ) (n : ℕ) (x : M (n + 1)) :
    tr (x * e n) = τ * tr x := by
  have h1 := h.tr_apply (n + 1) ⟨x * e n, mul_mem (h.le_succ _ x.2) (e n).2⟩
  rw [h.apply_mul_mul (n + 1) x 1 (e n) _ (by simp), h.apply_e, mul_one, mul_smul_comm,
    mul_one] at h1
  rw [← h1]
  exact map_smul tr (τ : ℂ) (x : 𝔄)

/-- The expectations of a tracial Markov tower are those that belong to the trace. -/
theorem isTraceExpectation (h : IsTracialMarkovTower M tr E e τ) (n : ℕ) {F : 𝔄 → 𝔄}
    (hF : ∀ x : M (n + 1), F x = E n x) :
    Subfactor.IsTraceExpectation tr (M n) (M (n + 1)) F where
  le := h.le_succ n
  apply_mem x hx := by
    have h1 := hF ⟨x, hx⟩
    rw [h1]
    refine ⟨(E n _).2, fun z hz => ?_⟩
    have h2 := h.tr_apply n ⟨z * x, mul_mem (h.le_succ _ hz) hx⟩
    rw [h.apply_mul_mul n ⟨z, hz⟩ 1 ⟨x, hx⟩ _ (by simp), mul_one] at h2
    exact h2
  tr_mul_comm a ha b hb := h.tr_mul_comm (n + 1) ⟨a, ha⟩ ⟨b, hb⟩
  tr_star_mul_self_pos y hy h0 :=
    h.tr_star_mul_self_pos (n + 1) ⟨y, hy⟩ fun h1 => h0 (congrArg Subtype.val h1)

end properties

/-- **Constant towers.**  When all the algebras are equal to an algebra with a proper involution,
they form a Markov tower exactly when the Jones projections are the unit and the parameter is
one. -/
theorem isMarkovTower_const_iff [Nontrivial 𝔄] (hp : ∀ x : 𝔄, star x * x = 0 → x = 0)
    (e : ℕ → (⊤ : StarSubalgebra ℂ 𝔄)) (τ : ℝ) :
    IsMarkovTower (fun _ => ⊤) (fun _ => LinearMap.id) e τ ↔ (∀ n, e n = 1) ∧ τ = 1 := by
  refine ⟨fun h => ?_, fun ⟨he, hτ⟩ => ?_⟩
  · have h1 : ∀ n, e n = (τ : ℂ) • 1 := h.apply_e
    have h2 := (h.isStarProjection 0).1.eq
    rw [h1, smul_mul_smul_comm, one_mul] at h2
    have h3 : τ * τ = τ := by exact_mod_cast smul_left_injective ℂ one_ne_zero h2
    have h4 : τ = 1 := mul_left_cancel₀ h.pos.ne' (h3.trans (mul_one τ).symm)
    exact ⟨fun n => by rw [h1, h4, Complex.ofReal_one, one_smul], h4⟩
  · subst hτ
    obtain rfl : e = fun _ => 1 := funext he
    exact
      { le_succ := fun _ => le_rfl
        apply_of_mem := fun _ _ _ => rfl
        apply_mul_mul := fun _ _ _ _ _ h => Subtype.ext h
        apply_nonneg := fun _ x => AddSubmonoid.subset_closure ⟨x, rfl⟩
        eq_zero_of_apply := fun _ x h => Subtype.ext (hp x (congrArg Subtype.val h))
        pos := one_pos
        isStarProjection := fun _ => .one _
        isJonesSequence := by
          rw [Complex.ofReal_one]
          exact ⟨fun _ => .one, fun _ => by simp, fun _ => by simp, fun _ _ _ => .one_left _⟩
        mul_mul := fun _ x => by simp
        apply_e := fun _ => by simp
        pull_down := fun _ x => ⟨x, rfl⟩ }

/-- A constant tower with the parameter one is a tracial Markov tower for a faithful tracial state
exactly when the algebra has finite dimension. -/
theorem isTracialMarkovTower_const_iff [Nontrivial 𝔄] (tr : 𝔄 →ₗ[ℂ] ℂ)
    (htr : tr.IsFaithfulTracialState) :
    IsTracialMarkovTower (fun _ => ⊤) tr (fun _ => LinearMap.id) (fun _ => 1) 1 ↔
      FiniteDimensional ℂ 𝔄 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h.finiteDimensional 0
    exact Module.Finite.of_surjective (⊤ : StarSubalgebra ℂ 𝔄).subtype.toLinearMap
      fun x => ⟨⟨x, trivial⟩, rfl⟩
  · have hp (x : 𝔄) (hx : star x * x = 0) : x = 0 := by
      by_contra h0
      exact (htr.2.2.2 x h0).ne' (by rw [hx, map_zero])
    exact
      { (isMarkovTower_const_iff hp _ 1).2 ⟨fun _ => rfl, rfl⟩ with
        finiteDimensional := fun _ => FiniteDimensional.of_injective
          (⊤ : StarSubalgebra ℂ 𝔄).subtype.toLinearMap Subtype.val_injective
        tr_one := htr.1
        tr_mul_comm := fun _ x y => htr.2.1 x y
        tr_star_mul_self_pos := fun _ x hx => by
          have h1 := Complex.pos_iff.1 (htr.2.2.2 x fun h => hx (Subtype.ext h))
          exact ⟨_, h1.1, Complex.ext rfl h1.2.symm⟩
        tr_apply := fun _ _ => rfl }

/-- The trace of a tracial Markov tower is normalised. -/
theorem not_isTracialMarkovTower_two :
    ¬ IsTracialMarkovTower (fun _ => (⊤ : StarSubalgebra ℂ ℂ)) ((2 : ℂ) • LinearMap.id)
      (fun _ => LinearMap.id) (fun _ => 1) 1 := by
  intro h
  have h1 := h.tr_one
  norm_num at h1

end Published2.MarkovTowerSanity
