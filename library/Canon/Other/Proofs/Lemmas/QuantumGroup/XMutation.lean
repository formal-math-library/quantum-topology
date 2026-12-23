import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.QuantumMutation
import Canon.Other.Proofs.QuantumGroup.Cluster.XMutation
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Existence and uniqueness of quantum X-mutations

The change of basis `e i ↦ e i + max (ε i k) 0 • e k`, `e k ↦ -e k` followed by the multiplicative
part of a quantum mutation obeys the rule of `IsQuantumXMutation`; a map with this rule is unique
and bijective.
-/

namespace Canon

variable {R : Type*} [CommRing R] {D : Type*} [DivisionRing D] [Algebra R D] (q : Rˣ)

theorem xMutationProd_succ (a : ℕ) (x : D) :
    xMutationProd q (a + 1) x = xMutationProd q a x * (1 + (q : R) ^ (2 * a + 1) • x) := by
  simp [xMutationProd, List.range_succ]

theorem commute_xMutationProd {y x : D} (h : Commute y x) (a : ℕ) :
    Commute y (xMutationProd q a x) := by
  induction a with
  | zero => simp [xMutationProd]
  | succ a ih =>
    rw [xMutationProd_succ]
    exact ih.mul_right ((Commute.one_right y).add_right (h.smul_right _))

/-- The product moves past an element that commutes with `x` up to `q ^ (-2 a)`. -/
theorem mul_xMutationProd {y x : D} (a : ℕ)
    (h : y * x = ((q ^ (-(2 * (a : ℤ))) : Rˣ) : R) • (x * y)) :
    y * xMutationProd q a x = xMutationProd q⁻¹ a x * y := by
  let g := fun j : ℕ => 1 + ((q⁻¹ : Rˣ) : R) ^ (2 * j + 1) • x
  have step : ∀ j, j < a →
      y * (1 + (q : R) ^ (2 * j + 1) • x) = g (a - 1 - j) * y := fun j hj => by
    have : (q ^ (2 * j + 1) : Rˣ) * q ^ (-(2 * (a : ℤ))) = (q⁻¹) ^ (2 * (a - 1 - j) + 1) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, inv_zpow']
      congr 1
      omega
    simp only [g, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, h, smul_smul,
      smul_mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, this]
  have key : ∀ l : List ℕ, (∀ j ∈ l, j < a) →
      y * (l.map fun j => 1 + (q : R) ^ (2 * j + 1) • x).prod =
        (l.map fun j => g (a - 1 - j)).prod * y := fun l => by
    induction l with
    | nil => simp
    | cons j l ih =>
      intro hl
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
        step j (hl j List.mem_cons_self), mul_assoc,
        ih fun i hi => hl i (List.mem_cons_of_mem _ hi), mul_assoc]
  rw [xMutationProd, key _ fun j hj => List.mem_range.1 hj, xMutationProd]
  congr 1
  rw [show (List.range a).map (fun j => g (a - 1 - j)) = ((List.range a).map g).reverse by
    rw [← List.map_reverse, List.range_eq_range', List.reverse_range', List.map_map,
      ← List.range_eq_range']
    simp [Function.comp_def]]
  refine (List.reverse_perm _).prod_eq' (List.pairwise_reverse.2 (List.pairwise_map.2 ?_))
  refine List.pairwise_of_forall fun i j => ?_
  exact ((Commute.one_right _).add_right
    (((Commute.one_left _).add_left ((Commute.refl x).smul_left _)).smul_right _))

/-- The product in `x⁻¹` for `q⁻¹`, multiplied by `x ^ a`. -/
theorem xMutationProd_inv_mul_pow {x : D} (hx : x ≠ 0) (a : ℕ) :
    xMutationProd q⁻¹ a x⁻¹ * x ^ a =
      ((q ^ (-((a : ℤ) * a)) : Rˣ) : R) • xMutationProd q a x := by
  induction a with
  | zero => simp [xMutationProd]
  | succ a ih =>
    have e : (1 + ((q⁻¹ : Rˣ) : R) ^ (2 * a + 1) • x⁻¹) * x =
        ((q⁻¹ : Rˣ) : R) ^ (2 * a + 1) • (1 + (q : R) ^ (2 * a + 1) • x) := by
      rw [add_mul, one_mul, smul_mul_assoc, inv_mul_cancel₀ hx, smul_add, smul_smul, ← mul_pow,
        Units.inv_mul, one_pow, one_smul, add_comm]
    have hc : Commute x (1 + ((q⁻¹ : Rˣ) : R) ^ (2 * a + 1) • x⁻¹) :=
      (Commute.one_right x).add_right ((Commute.refl x).inv_right₀.smul_right _)
    rw [xMutationProd_succ, pow_succ x a, mul_assoc, ← mul_assoc _ (x ^ a), ← (hc.pow_left a).eq,
      mul_assoc (x ^ a), e, ← mul_assoc, ih, mul_smul_comm, smul_mul_assoc, smul_smul,
      xMutationProd_succ, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      inv_zpow', ← zpow_add]
    congr 3
    push_cast
    ring

open BasedQuantumTorus

variable {ι : Type*} [Fintype ι]

theorem dotProduct_mulVec_add_single [DecidableEq ι] {ε : Matrix ι ι ℤ} (hε : ε.transpose = -ε)
    (k : ι) (c a b : ι → ℤ) :
    (a + Pi.single k (c ⬝ᵥ a)) ⬝ᵥ ε.mulVec (b + Pi.single k (c ⬝ᵥ b)) =
      a ⬝ᵥ (Matrix.of fun i j => ε i j + c i * ε k j + c j * ε i k).mulVec b := by
  have hkk : ε k k = 0 := by
    have := congrFun (congrFun hε k) k
    simp at this
    omega
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_smul, smul_eq_mul, hkk,
    mul_zero, add_zero, dotProduct_smul]
  simp only [dotProduct, Matrix.mulVec, Matrix.col, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  ·     exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq ι]

/-- The coefficients of the change of basis of the mutation at `k`. -/
def xMutationShift (ε : Matrix ι ι ℤ) (k : ι) : ι → ℤ :=
  fun i => if i = k then -2 else max (ε i k) 0

theorem mutateForm_apply {ε : Matrix ι ι ℤ} (hε : ε.transpose = -ε) (k i j : ι) :
    mutateForm ε k i j =
      ε i j + xMutationShift ε k i * ε k j + xMutationShift ε k j * ε i k := by
  have h : ∀ a b, ε b a = -ε a b := fun a b => congrFun (congrFun hε a) b
  have hk : ε k k = 0 := by have := h k k; omega
  by_cases hi : i = k
  · subst hi
    by_cases hj : j = i <;> simp [mutateForm, mutateExchangeMatrix, xMutationShift, hk, hj]
    omega
  by_cases hj : j = k
  · subst hj
    simp [mutateForm, mutateExchangeMatrix, xMutationShift, hk, hi]
    omega
  simp only [mutateForm, mutateExchangeMatrix, xMutationShift, hi, hj, false_or, if_false,
    Subtype.mk.injEq]
  rw [h k j]
  rcases le_total (ε i k) 0 with p | p <;> rcases le_total (ε k j) 0 with r | r
  all_goals
    simp [abs_of_nonpos, abs_of_nonneg, p, r]
    try ring_nf
    try omega

/-- The exponent map of the change of basis at `k`. -/
def xMutationExponent (ε : Matrix ι ι ℤ) (k : ι) : (ι → ℤ) →+ (ι → ℤ) where
  toFun a := a + Pi.single k (xMutationShift ε k ⬝ᵥ a)
  map_zero' := by simp
  map_add' a b := by rw [dotProduct_add, Pi.single_add]; abel

theorem xMutationExponent_injective (ε : Matrix ι ι ℤ) (k : ι) :
    Function.Injective (xMutationExponent ε k) := by
  intro a b hab
  simp only [xMutationExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hab
  have h := congrArg (fun z => xMutationShift ε k ⬝ᵥ z) hab
  simp only [dotProduct_add, dotProduct_single, show xMutationShift ε k k = -2 by
    simp [xMutationShift]] at h
  have h' : xMutationShift ε k ⬝ᵥ a = xMutationShift ε k ⬝ᵥ b := by omega
  rwa [h', add_left_inj] at hab

variable [IsDomain R]

/-- A subalgebra closed under inverses that contains the generators contains every element. -/
theorem eq_top_of_gen_mem {u : Rˣ} {L : Matrix ι ι ℤ} (K : Subalgebra R (FractionRing u L))
    (hinv : ∀ x ∈ K, x⁻¹ ∈ K) (hgen : ∀ i, toFractionRing u L (gen u L i) ∈ K) : K = ⊤ := by
  have smul_unit : ∀ (c : Rˣ) x, (c : R) • x ∈ K → x ∈ K := fun c x h => by
    simpa [smul_smul] using K.smul_mem h ((c⁻¹ : Rˣ) : R)
  have hmon : ∀ a, toFractionRing u L (monomial u L a) ∈ K := by
    let G : AddSubgroup (ι → ℤ) :=
      { carrier := {a | toFractionRing u L (monomial u L a) ∈ K}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => smul_unit (u ^ (a ⬝ᵥ L.mulVec b)) _ <| by
          rw [← map_smul, ← monomial_mul_monomial, map_mul]
          exact mul_mem ha hb
        neg_mem' := fun {a} ha => smul_unit (u ^ (a ⬝ᵥ L.mulVec a)) _ <| by
          rw [← map_smul]
          have := congrArg (toFractionRing u L) (monomial_mul_neg_smul u L a)
          rw [map_mul, map_one] at this
          rw [eq_inv_of_mul_eq_one_right this]
          exact hinv _ ha }
    intro a
    change a ∈ G
    rw [← Finset.univ_sum_single a]
    refine sum_mem fun i _ => ?_
    rw [show (Pi.single i (a i) : ι → ℤ) = a i • Pi.single i (1 : ℤ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]]
    exact G.zsmul_mem (hgen i) _
  rw [eq_top_iff]
  rintro x -
  have hx : ∀ z, toFractionRing u L z ∈ K := fun z => by
    induction z using BasedQuantumTorus.induction_on with
    | algebraMap r => rw [AlgHom.commutes]; exact K.algebraMap_mem r
    | monomial a => exact hmon a
    | mul z w hz hw => rw [map_mul]; exact mul_mem hz hw
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  obtain ⟨r, s, -, rfl⟩ := exists_inv_mul_eq u L x
  exact mul_mem (hinv _ (hx s)) (hx r)

variable {ε : Matrix ι ι ℤ} {k : ι}

/-- A quantum X-mutation is determined by the exchange form and the index. -/
theorem IsQuantumXMutation.eq {Φ Ψ : FractionRing q (mutateForm ε k) →ₐ[R] FractionRing q ε}
    (hΦ : IsQuantumXMutation q ε k Φ) (hΨ : IsQuantumXMutation q ε k Ψ) : Φ = Ψ := by
  have : AlgHom.equalizer Φ Ψ = ⊤ := eq_top_of_gen_mem _
    (fun x hx => by
      rw [AlgHom.mem_equalizer] at hx ⊢
      rw [map_inv₀, map_inv₀, hx])
    fun i => by
      rw [AlgHom.mem_equalizer]
      by_cases h : i = k
      · rw [h, hΦ.map_self, hΨ.map_self]
      · rw [hΦ.map_of_ne i h, hΨ.map_of_ne i h]
  exact AlgHom.ext fun x => (AlgHom.mem_equalizer ..).1 (this ▸ Algebra.mem_top)

omit [DecidableEq ι] in
theorem xMutationProd_smul_monomial_ne_zero (p : Rˣ) (a : ℕ) (t : R) {c : ι → ℤ} (hc : c ≠ 0) :
    xMutationProd p a (t • toFractionRing q ε (monomial q ε c)) ≠ 0 := by
  induction a with
  | zero => simp [xMutationProd]
  | succ a ih =>
    rw [xMutationProd_succ]
    refine mul_ne_zero ih ?_
    rw [smul_smul, ← map_one (toFractionRing q ε), ← map_smul, ← map_add]
    refine toFractionRing_ne_zero _ _ fun h => ?_
    have := congrArg (fun z => (basis q ε).repr z 0) h
    rw [← monomial_zero q ε] at this
    simp [-monomial_zero, hc] at this

theorem xMutationProd_gen_ne_zero (p : Rˣ) (a : ℕ) (k : ι) :
    xMutationProd p a (toFractionRing q ε (gen q ε k)) ≠ 0 := by
  have hv : (Pi.single k 1 : ι → ℤ) ≠ 0 := fun h => by simpa using congrFun h k
  simpa [gen] using xMutationProd_smul_monomial_ne_zero q p a (1 : R) (ε := ε) hv

theorem xMutationProd_gen_inv_ne_zero (p : Rˣ) (a : ℕ) (k : ι) :
    xMutationProd p a (toFractionRing q ε (gen q ε k))⁻¹ ≠ 0 := by
  have hv : (-Pi.single k 1 : ι → ℤ) ≠ 0 := fun h => by simpa using congrFun h k
  have h := monomial_mul_neg_smul q ε (Pi.single k 1)
  rw [inv_eq_of_mul_eq_one_right (a := toFractionRing q ε (gen q ε k))
    (by rw [← map_mul, gen, h, map_one]), map_smul]
  exact xMutationProd_smul_monomial_ne_zero q p a _ hv

theorem xMutationFactor_ne_zero (k i : ι) : xMutationFactor q ε k i ≠ 0 := by
  rw [xMutationFactor]
  split_ifs
  exacts [xMutationProd_gen_ne_zero q q _ k, inv_ne_zero (xMutationProd_gen_inv_ne_zero q q _ k)]

/-- A quantum X-mutation is bijective. -/
theorem IsQuantumXMutation.bijective
    {Φ : FractionRing q (mutateForm ε k) →ₐ[R] FractionRing q ε}
    (hΦ : IsQuantumXMutation q ε k Φ) : Function.Bijective Φ := by
  refine ⟨RingHom.injective Φ.toRingHom, fun x => ?_⟩
  have hinv : ∀ y ∈ Φ.range, y⁻¹ ∈ Φ.range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨y⁻¹, map_inv₀ Φ y⟩
  have hk : toFractionRing q ε (gen q ε k) ∈ Φ.range := by
    rw [← inv_inv (toFractionRing q ε (gen q ε k)), ← hΦ.map_self]
    exact hinv _ ⟨_, rfl⟩
  have hF : ∀ i, xMutationFactor q ε k i ∈ Φ.range := fun i => by
    have hp : ∀ a, ∀ z ∈ Φ.range, xMutationProd q a z ∈ Φ.range := fun a z hz => by
      induction a with
      | zero => simp [xMutationProd]
      | succ a ih =>
        rw [xMutationProd_succ]
        exact mul_mem ih (add_mem (one_mem _) (Subalgebra.smul_mem _ hz _))
    rw [xMutationFactor]
    split_ifs
    exacts [hp _ _ hk, hinv _ (hp _ _ (hinv _ hk))]
  have htop : Φ.range = ⊤ := eq_top_of_gen_mem _ hinv fun i => by
    by_cases h : i = k
    · rwa [h]
    · rw [← mul_inv_cancel_right₀ (xMutationFactor_ne_zero q k i)
        (toFractionRing q ε (gen q ε i)), ← hΦ.map_of_ne i h]
      exact mul_mem ⟨_, rfl⟩ (hinv _ (hF i))
  exact (htop ▸ Algebra.mem_top : x ∈ Φ.range)

/-- The quantum X-mutation exists for every skew-symmetric form and index. -/
theorem exists_isQuantumXMutation (hε : ε.transpose = -ε) (k : ι) :
    ∃ Φ : FractionRing q (mutateForm ε k) →ₐ[R] FractionRing q ε,
      IsQuantumXMutation q ε k Φ := by
  have hL : (-ε).transpose = - -ε := by rw [Matrix.transpose_neg, hε]
  set v : ι → ℤ := Pi.single k 1 with hvdef
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h k
  have hkk : ε k k = 0 := by
    have := congrFun (congrFun hε k) k
    simp at this
    omega
  have compat : ∀ a b, q⁻¹ ^ (xMutationExponent ε k a ⬝ᵥ
      (-ε).mulVec (xMutationExponent ε k b)) = q ^ (a ⬝ᵥ (mutateForm ε k).mulVec b) :=
    fun a b => by
      simp only [xMutationExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.neg_mulVec,
        dotProduct_neg, inv_zpow', neg_neg, dotProduct_mulVec_add_single hε k]
      congr 3
      ext i j
      simp [mutateForm_apply hε]
  have hback : ∀ a b : ι → ℤ, q ^ ((AddMonoidHom.id _ a) ⬝ᵥ ε.mulVec (AddMonoidHom.id _ b)) =
      q⁻¹ ^ (a ⬝ᵥ (-ε).mulVec b) := by
    simp [Matrix.neg_mulVec, inv_zpow']
  let B : FractionRing q⁻¹ (-ε) →ₐ[R] FractionRing q ε :=
    mapFraction (AddMonoidHom.id _) hback Function.injective_id
  have hB : ∀ a, B (toFractionRing q⁻¹ (-ε) (monomial _ _ a)) =
      toFractionRing q ε (monomial q ε a) := fun a =>
    (liftFraction_toFractionRing _ _ _).trans (by simp)
  let f := B.comp ((mutationHom (u := q⁻¹) v hL hv).comp
    (BasedQuantumTorus.map (xMutationExponent ε k) compat))
  have hf : Function.Injective f := (RingHom.injective B.toRingHom).comp
    ((mutationHom_injective v hL hv).comp
      (map_injective _ compat (xMutationExponent_injective ε k)))
  refine ⟨liftFraction f hf, ⟨hε, ?_, fun i hi => ?_⟩⟩
  · have hk : xMutationExponent ε k v = -v := by
      simp only [v, xMutationExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct_single,
        mul_one, show xMutationShift ε k k = -2 by simp [xMutationShift]]
      rw [← Pi.single_add, ← Pi.single_neg]
      rfl
    rw [liftFraction_toFractionRing]
    simp only [f, gen, AlgHom.comp_apply, map_monomial, ← hvdef, hk, mutationHom_monomial,
      show mutationDegree (-ε) v (-v) = 0 by simp [mutationDegree, v, Matrix.mulVec_neg, hkk],
      mutationProd_zero, one_mul, hB]
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← map_mul, monomial_mul_monomial]
    simp [v, Matrix.mulVec_neg, hkk]
  · set x := toFractionRing q ε (gen q ε k) with hxdef
    set y := toFractionRing q ε (gen q ε i) with hydef
    have hyx : y * x = ((q ^ (2 * ε i k) : Rˣ) : R) • (x * y) := by
      rw [hxdef, hydef, ← map_mul, ← map_mul, ← map_smul, gen_mul_gen]
      congr 4
      have := congrFun (congrFun hε i) k
      simp at this
      omega
    have hx : x ≠ 0 := toFractionRing_ne_zero _ _ (isUnit_monomial _ _ _).ne_zero
    have hyxi : y * x⁻¹ = ((q ^ (-(2 * ε i k)) : Rˣ) : R) • (x⁻¹ * y) := by
      have : x⁻¹ * (y * x) * x⁻¹ = ((q ^ (2 * ε i k) : Rˣ) : R) • (y * x⁻¹) := by
        rw [hyx, mul_smul_comm, inv_mul_cancel_left₀ hx, smul_mul_assoc]
      rw [mul_assoc, mul_inv_cancel_right₀ hx] at this
      rw [this, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]
    have hfac : ∀ m : ℤ, B (toFractionRing q⁻¹ (-ε) (mutationFactor q⁻¹ (-ε) v m)) =
        1 + ((q ^ (2 * m + 1) : Rˣ) : R) • x := fun m => by
      rw [mutationFactor, map_add, map_one, map_smul, map_add, map_one, map_smul, hB, inv_zpow',
        neg_neg]
      rfl
    have hneg : ∀ a : ℕ, B (mutationNeg q⁻¹ (-ε) v a) = xMutationProd q⁻¹ a x := fun a => by
      induction a with
      | zero => simp [mutationNeg, xMutationProd]
      | succ a ih =>
        rw [mutationNeg, map_mul, ih, hfac, xMutationProd_succ, ← Units.val_pow_eq_pow_val,
          ← zpow_natCast, inv_zpow']
        congr 5
    have hpos : ∀ a : ℕ, B (mutationPos q⁻¹ (-ε) v a) = (xMutationProd q a x)⁻¹ := fun a => by
      induction a with
      | zero => simp [mutationPos, xMutationProd]
      | succ a ih =>
        rw [mutationPos, map_mul, map_inv₀, ih, hfac, xMutationProd_succ, mul_inv_rev,
          ← Units.val_pow_eq_pow_val, ← zpow_natCast]
        refine (Commute.inv_left₀ (Commute.inv_right₀ ?_)).eq
        exact (Commute.one_right _).add_right
          ((commute_xMutationProd q (Commute.refl x) a).symm.smul_right _)
    have hdeg : mutationDegree (-ε) v (Pi.single i 1 + Pi.single k (max (ε i k) 0)) = ε i k := by
      have := congrFun (congrFun hε i) k
      simp at this
      simp [mutationDegree, v, Matrix.mulVec_add, Matrix.mulVec_single, hkk]
      omega
    rw [liftFraction_toFractionRing]
    simp only [f, gen, AlgHom.comp_apply, map_monomial, mutationHom_monomial, map_mul, hB]
    rw [show xMutationExponent ε k (Pi.single i 1) =
      Pi.single i 1 + Pi.single k (max (ε i k) 0) by
        simp [xMutationExponent, xMutationShift, hi], hdeg]
    rcases le_or_gt (ε i k) 0 with h | h
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, ε i k = -(a : ℤ) := ⟨(ε i k).natAbs, by omega⟩
      rw [max_eq_right h, Pi.single_zero, add_zero, xMutationFactor, if_pos h, ha, Int.natAbs_neg,
        Int.natAbs_natCast]
      have hP : mutationProd q⁻¹ (-ε) v (-(a : ℤ)) = mutationNeg q⁻¹ (-ε) v a := by
        cases a with
        | zero => rfl
        | succ a => rfl
      rw [hP, hneg]
      refine (mul_xMutationProd q a ?_).symm
      change y * x = _
      rw [hyx, ha, mul_neg]
      rfl
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, ε i k = (a : ℤ) := ⟨(ε i k).natAbs, by omega⟩
      rw [max_eq_left h.le, xMutationFactor, if_neg h.not_ge, ha, Int.natAbs_natCast]
      change B (mutationPos q⁻¹ (-ε) v a) * _ = _
      have hpow : ∀ m : ℕ, x ^ m = toFractionRing q ε (monomial q ε (Pi.single k (m : ℤ))) :=
        fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, hxdef, gen, ← map_mul, monomial_mul_monomial]
          simp [← Pi.single_add, Matrix.mulVec_single, hkk]
      have hM : toFractionRing q ε (monomial q ε (Pi.single i 1 + Pi.single k (a : ℤ))) =
          ((q ^ ((a : ℤ) * a) : Rˣ) : R) • (x ^ a * y) := by
        rw [hpow, hydef, gen, ← map_mul, monomial_mul_monomial, ← map_smul, smul_smul,
          ← Units.val_mul, ← zpow_add, add_comm (Pi.single k _)]
        have := congrFun (congrFun hε i) k
        simp at this
        simp [Matrix.mulVec_single, this, ha]
      have hinv : (xMutationProd q⁻¹ a x⁻¹)⁻¹ =
          ((q ^ ((a : ℤ) * a) : Rˣ) : R) • ((xMutationProd q a x)⁻¹ * x ^ a) := by
        have hne : xMutationProd q⁻¹ a x⁻¹ * x ^ a ≠ 0 ∨ xMutationProd q a x = 0 := by
          rw [xMutationProd_inv_mul_pow q hx]
          by_cases h0 : xMutationProd q a x = 0
          · exact Or.inr h0
          · left
            intro h'
            refine h0 ?_
            simpa [smul_smul] using congrArg (fun z => ((q ^ ((a : ℤ) * a) : Rˣ) : R) • z) h'
        have key := congrArg (·⁻¹) (xMutationProd_inv_mul_pow q hx a)
        simp only [mul_inv_rev] at key
        have hs : ∀ (c : Rˣ) (z : FractionRing q ε), ((c : R) • z)⁻¹ =
            ((c⁻¹ : Rˣ) : R) • z⁻¹ := fun c z => by
          by_cases hz : z = 0
          · simp [hz]
          · refine inv_eq_of_mul_eq_one_right ?_
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hz, Units.mul_inv,
              one_smul]
        rw [hs, ← zpow_neg, neg_neg, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero a hx),
          mul_smul_comm] at key
        rw [key]
        congr 1
        exact ((commute_xMutationProd q (Commute.refl x) a).pow_left a).inv_right₀.eq
      rw [hpos, hM, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, ← hinv]
      have hy := mul_xMutationProd q (x := x⁻¹) (y := y) a (by rw [hyxi, ha])
      rw [eq_mul_inv_iff_mul_eq₀ (xMutationProd_gen_inv_ne_zero q q a k), mul_assoc, hy,
        ← mul_assoc, inv_mul_cancel₀ (xMutationProd_gen_inv_ne_zero q q⁻¹ a k), one_mul]

omit [DecidableEq ι] in
/-- A semilinear map to the opposite ring sends the product in a fixed element to that for `q⁻¹`. -/
theorem map_op_xMutationProd (σ : R →+* R) (hσ : Units.map (σ : R →* R) q = q⁻¹)
    (Θ : FractionRing q ε →+* (FractionRing q ε)ᵐᵒᵖ)
    (hs : ∀ r, Θ (algebraMap R _ r) = MulOpposite.op (algebraMap R _ (σ r)))
    {z : FractionRing q ε} (hz : Θ z = MulOpposite.op z) (a : ℕ) :
    Θ (xMutationProd q a z) = MulOpposite.op (xMutationProd q⁻¹ a z) := by
  induction a with
  | zero => simp [xMutationProd]
  | succ a ih =>
    have hq : σ (q : R) = ((q⁻¹ : Rˣ) : R) := congrArg Units.val hσ
    rw [xMutationProd_succ, xMutationProd_succ, map_mul, ih, map_add, map_one, Algebra.smul_def,
      map_mul, hs, hz, ← MulOpposite.op_one, ← MulOpposite.op_mul, ← MulOpposite.op_add,
      ← MulOpposite.op_mul, map_pow, hq, ← Algebra.commutes, ← Algebra.smul_def]
    exact congrArg MulOpposite.op ((Commute.one_left _).add_left
      ((commute_xMutationProd q⁻¹ (Commute.refl z) a).smul_left _)).eq

/-- A quantum X-mutation sends every generator to an element that the involution fixes, as Lemma
3.3 of Fock and Goncharov says: a semilinear map to the opposite ring that inverts `q` and fixes
the generators fixes the images. -/
theorem IsQuantumXMutation.map_op {Φ : FractionRing q (mutateForm ε k) →ₐ[R] FractionRing q ε}
    (hΦ : IsQuantumXMutation q ε k Φ) (σ : R →+* R) (hσ : Units.map (σ : R →* R) q = q⁻¹)
    (Θ : FractionRing q ε →+* (FractionRing q ε)ᵐᵒᵖ)
    (hs : ∀ r, Θ (algebraMap R _ r) = MulOpposite.op (algebraMap R _ (σ r)))
    (hg : ∀ i, Θ (toFractionRing q ε (gen q ε i)) =
      MulOpposite.op (toFractionRing q ε (gen q ε i))) (i : ι) :
    Θ (Φ (toFractionRing q _ (gen q _ i))) =
      MulOpposite.op (Φ (toFractionRing q _ (gen q _ i))) := by
  by_cases hi : i = k
  · subst hi
    rw [hΦ.map_self, map_inv₀, hg, ← MulOpposite.op_inv]
  rw [hΦ.map_of_ne i hi, map_mul, hg]
  set x := toFractionRing q ε (gen q ε k) with hxdef
  set y := toFractionRing q ε (gen q ε i) with hydef
  have hyx : y * x = ((q ^ (2 * ε i k) : Rˣ) : R) • (x * y) := by
    rw [hxdef, hydef, ← map_mul, ← map_mul, ← map_smul, gen_mul_gen]
    congr 4
    have := congrFun (congrFun hΦ.skew i) k
    simp at this
    omega
  have hx : x ≠ 0 := toFractionRing_ne_zero _ _ (isUnit_monomial _ _ _).ne_zero
  rw [xMutationFactor]
  split_ifs with h
  · rw [map_op_xMutationProd q σ hσ Θ hs (hg k), ← MulOpposite.op_mul]
    refine congrArg MulOpposite.op (mul_xMutationProd q _ ?_).symm
    rw [show -(2 * ((ε i k).natAbs : ℤ)) = 2 * ε i k by omega]
    exact hyx
  · rw [map_inv₀, map_op_xMutationProd q σ hσ Θ hs
      (by rw [map_inv₀, hg k, ← MulOpposite.op_inv]), ← MulOpposite.op_inv, ← MulOpposite.op_mul]
    refine congrArg MulOpposite.op ((inv_mul_eq_iff_eq_mul₀
      (xMutationProd_gen_inv_ne_zero q q⁻¹ _ k)).2 ?_)
    rw [← mul_assoc, ← mul_xMutationProd q (y := y) (x := x⁻¹) (ε i k).natAbs ?_,
      mul_inv_cancel_right₀ (xMutationProd_gen_inv_ne_zero q q _ k)]
    have h' : x⁻¹ * (y * x) * x⁻¹ = ((q ^ (2 * ε i k) : Rˣ) : R) • (y * x⁻¹) := by
      rw [hyx, mul_smul_comm, inv_mul_cancel_left₀ hx, smul_mul_assoc]
    rw [mul_assoc, mul_inv_cancel_right₀ hx] at h'
    rw [show -(2 * ((ε i k).natAbs : ℤ)) = -(2 * ε i k) by omega, h', smul_smul, ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

end Canon
