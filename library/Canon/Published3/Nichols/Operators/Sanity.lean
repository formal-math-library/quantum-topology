import Canon.Published3.Nichols.BraidedAdjoint
import Canon.Published3.Nichols.Operators
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NoncommRing

/-!
# Tests of the operators on a Nichols algebra

* The generators generate the algebra, they are linearly independent, and a product rule and the
  values at the generators determine a skew derivation;
* an element with zero skew derivatives is a scalar, which gives relations of the algebra: the powers
  of a generator, and which braided commutators of generators vanish;
* the braided adjoint action is a skew derivation, the commutator if the braiding is the flip, and the
  second power of it at a generator vanishes if `q i i * q i j * q j i = 1`, as for quantum `sl₃`.
-/

namespace Published3.NicholsAlgebra

open FreeAlgebra

variable {k I : Type*} [Field k] [DecidableEq I] {q : I → I → kˣ}

/-- The projection from the free algebra. -/
abbrev proj (q : I → I → kˣ) : FreeAlgebra k I →ₐ[k] NicholsAlgebra q :=
  Ideal.Quotient.mkₐ k (nicholsIdeal q)

/-- An element of the Nichols algebra is the class of an element of the free algebra. -/
theorem proj_surjective : Function.Surjective (proj q) :=
  Ideal.Quotient.mkₐ_surjective k _

/-- Property. The generators generate the Nichols algebra. -/
theorem adjoin_range_gen : Algebra.adjoin k (Set.range (gen q)) = ⊤ := by
  have h : Set.range (gen q) = proj q '' Set.range (ι k) := (Set.range_comp _ _)
  rw [h, ← AlgHom.map_adjoin, adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact proj_surjective

/-- An induction principle. -/
theorem induction_on {P : NicholsAlgebra q → Prop} (x : NicholsAlgebra q)
    (scalar : ∀ r, P (algebraMap k _ r)) (gen : ∀ i, P (gen q i))
    (mul : ∀ a b, P a → P b → P (a * b)) (add : ∀ a b, P a → P b → P (a + b)) : P x := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  induction a with
  | grade0 r => rw [AlgHom.commutes]; exact scalar r
  | grade1 i => exact gen i
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- Value. The torus multiplies the generators by scalars. -/
@[simp] theorem scale_gen (c : I → k) (i : I) : scale q c (gen q i) = c i • gen q i :=
  congrArg (proj q) (lift_ι_apply _ _)

/-- Property. The torus acts: two families of scalars act by their product. -/
theorem scale_scale (c d : I → k) (x : NicholsAlgebra q) :
    scale q c (scale q d x) = scale q (c * d) x := by
  induction x using induction_on with
  | scalar r => simp only [AlgHom.commutes]
  | gen i => simp [smul_smul, mul_comm]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Property. The unit of the torus acts trivially. -/
theorem scale_one (x : NicholsAlgebra q) : scale q 1 x = x := by
  induction x using induction_on with
  | scalar r => simp only [AlgHom.commutes]
  | gen i => simp
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Value. The right skew derivation at the generators. -/
@[simp] theorem rightDerivation_gen (i j : I) :
    rightDerivation q i (gen q j) = if i = j then 1 else 0 := by
  refine (congrArg (proj q) (Nichols.rightDerivation_ι q i j)).trans ?_
  split_ifs <;> simp

/-- Value. The left skew derivation at the generators. -/
@[simp] theorem leftDerivation_gen (i j : I) :
    leftDerivation q i (gen q j) = if i = j then 1 else 0 := by
  refine (congrArg (proj q) (Nichols.leftDerivation_ι q i j)).trans ?_
  split_ifs <;> simp

/-- The torus action by units is the change of scale of the free algebra. -/
theorem proj_rescale (c : I → kˣ) (a : FreeAlgebra k I) :
    proj q (Nichols.rescale c a) = scale q (fun j => (c j : k)) (proj q a) :=
  rfl

/-- Property. The product rule of the right skew derivation. -/
theorem rightDerivation_mul (i : I) (x y : NicholsAlgebra q) :
    rightDerivation q i (x * y) =
      x * rightDerivation q i y + rightDerivation q i x * scale q (fun j => (q i j : k)) y := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  obtain ⟨b, rfl⟩ := proj_surjective y
  exact congrArg (proj q) (Nichols.rightDerivation_mul q i a b)

/-- Property. The product rule of the left skew derivation. -/
theorem leftDerivation_mul (i : I) (x y : NicholsAlgebra q) :
    leftDerivation q i (x * y) =
      leftDerivation q i x * y + scale q (fun j => (q j i : k)) x * leftDerivation q i y := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  obtain ⟨b, rfl⟩ := proj_surjective y
  exact congrArg (proj q) (Nichols.leftDerivation_mul q i a b)

/-- The skew derivation of a scalar is zero. -/
@[simp] theorem rightDerivation_algebraMap (i : I) (r : k) :
    rightDerivation q i (algebraMap k _ r) = 0 :=
  (congrArg (proj q) (Nichols.rightDerivation_algebraMap q i r)).trans (map_zero _)

/-- The skew derivation of a scaled element. -/
theorem rightDerivation_scale (i : I) (c : I → k) (x : NicholsAlgebra q) :
    rightDerivation q i (scale q c x) = c i • scale q c (rightDerivation q i x) := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  exact congrArg (proj q) (Nichols.rightDerivation_scale q i c a)

/-- Property. The right skew derivation is the only linear map with the product rule and these values
at the generators. -/
theorem eq_rightDerivation (i : I) (D : NicholsAlgebra q →ₗ[k] NicholsAlgebra q)
    (h : ∀ j, D (gen q j) = if i = j then 1 else 0)
    (hD : ∀ x y, D (x * y) = x * D y + D x * scale q (fun j => (q i j : k)) y) :
    D = rightDerivation q i := by
  have h1 : D 1 = 0 := by simpa using hD 1 1
  refine LinearMap.ext fun x => ?_
  induction x using induction_on with
  | scalar r =>
    rw [rightDerivation_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  | gen j => rw [h, rightDerivation_gen]
  | mul a b ha hb => rw [hD, rightDerivation_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- Property. Right and left skew derivations commute. -/
theorem rightDerivation_leftDerivation (i j : I) (x : NicholsAlgebra q) :
    rightDerivation q i (leftDerivation q j x) = leftDerivation q j (rightDerivation q i x) := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  exact congrArg (proj q) (Nichols.rightDerivation_leftDerivation q i j a)

/-- The constant term of an element of the Nichols algebra. -/
noncomputable def constantTerm (q : I → I → kˣ) : NicholsAlgebra q →ₐ[k] k :=
  Ideal.Quotient.liftₐ (nicholsIdeal q) algebraMapInv fun _ h => h []

/-- The generators have no constant term. -/
@[simp] theorem constantTerm_gen (i : I) : constantTerm q (gen q i) = 0 :=
  (lift_ι_apply _ _ : algebraMapInv (ι k i) = (0 : k))

instance : Nontrivial (NicholsAlgebra q) := (constantTerm q).toRingHom.domain_nontrivial

/-- Property. An element whose right skew derivatives vanish is a scalar. -/
theorem eq_algebraMap_of_rightDerivation_eq_zero {x : NicholsAlgebra q}
    (h : ∀ i, rightDerivation q i x = 0) : x = algebraMap k _ (constantTerm q x) := by
  obtain ⟨a, rfl⟩ := proj_surjective x
  have h0 : a - algebraMap k _ (algebraMapInv a) ∈ nicholsIdeal q := by
    refine mem_nicholsIdeal_iff.2 ⟨by simp [algebraMapInv], fun i => ?_⟩
    rw [map_sub, Nichols.rightDerivation_algebraMap, sub_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h i)
  exact (Ideal.Quotient.eq.2 h0).trans rfl

/-- An element without constant term vanishes if its right skew derivatives do. -/
theorem eq_zero_of_rightDerivation {x : NicholsAlgebra q} (h0 : constantTerm q x = 0)
    (h : ∀ i, rightDerivation q i x = 0) : x = 0 := by
  rw [eq_algebraMap_of_rightDerivation_eq_zero h, h0, map_zero]

/-- Property. The generators are linearly independent. -/
theorem linearIndependent_gen : LinearIndependent k (gen q) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h := congrArg (rightDerivation q i) hc
  simp only [map_sum, map_smul, rightDerivation_gen, smul_ite, smul_zero, Finset.sum_ite_eq, hi,
    if_true, map_zero] at h
  exact (smul_eq_zero.1 h).resolve_right one_ne_zero

/-- Value. The right skew derivation of a power of a generator. -/
theorem rightDerivation_gen_pow (i : I) (n : ℕ) : rightDerivation q i (gen q i ^ (n + 1)) =
    (∑ m ∈ Finset.range (n + 1), (q i i : k) ^ m) • gen q i ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ m ∈ Finset.range (n + 2), (q i i : k) ^ m =
        1 + (∑ m ∈ Finset.range (n + 1), (q i i : k) ^ m) * q i i := by
      rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_mul, pow_zero, add_comm]
      simp only [pow_succ]
    rw [pow_succ, rightDerivation_mul, ih, rightDerivation_gen, if_pos rfl, mul_one, scale_gen,
      smul_mul_smul_comm, ← pow_succ, h, add_smul, one_smul]

/-- Value. The `n`-th power of the generator `x i` vanishes exactly when one of the sums
`1 + q i i + ⋯ + (q i i) ^ m` with `m < n` does. -/
theorem gen_pow_eq_zero_iff (i : I) (n : ℕ) : gen q i ^ n = 0 ↔
    ∃ m < n, ∑ l ∈ Finset.range (m + 1), (q i i : k) ^ l = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : gen q i ^ (n + 1) = 0 ↔
        gen q i ^ n = 0 ∨ ∑ l ∈ Finset.range (n + 1), (q i i : k) ^ l = 0 := by
      constructor
      · intro h
        have h1 := rightDerivation_gen_pow (q := q) i n
        rw [h, map_zero, eq_comm, smul_eq_zero] at h1
        exact h1.symm
      · rintro (h | h)
        · rw [pow_succ, h, zero_mul]
        · refine eq_zero_of_rightDerivation (by simp) fun j => ?_
          by_cases hj : j = i
          · rw [hj, rightDerivation_gen_pow, h, zero_smul]
          · induction n + 1 with
            | zero => rw [pow_zero, ← map_one (algebraMap k _), rightDerivation_algebraMap]
            | succ n ih' => rw [pow_succ, rightDerivation_mul, ih', rightDerivation_gen, if_neg hj,
                mul_zero, zero_mul, add_zero]
    rw [hstep, ih]
    constructor
    · rintro (⟨m, hm, h⟩ | h)
      · exact ⟨m, hm.trans n.lt_succ_self, h⟩
      · exact ⟨n, n.lt_succ_self, h⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact Or.inl ⟨m, hm, h⟩
      · exact Or.inr h

/-- Value. The braided adjoint action. -/
theorem braidedAdjoint_apply (i : I) (y : NicholsAlgebra q) : braidedAdjoint q i y =
    gen q i * y - scale q (fun j => (q i j : k)) y * gen q i :=
  rfl

/-- Property. The braided adjoint action is the class of that on the free algebra. -/
theorem braidedAdjoint_proj (i : I) (a : FreeAlgebra k I) :
    braidedAdjoint q i (proj q a) = proj q (Nichols.braidedAdjoint q i a) :=
  rfl

/-- Value. The braided adjoint action at a generator. -/
theorem braidedAdjoint_gen (i j : I) : braidedAdjoint q i (gen q j) =
    gen q i * gen q j - (q i j : k) • (gen q j * gen q i) := by
  rw [braidedAdjoint_apply, scale_gen, smul_mul_assoc]

/-- Property. The braided adjoint action of a product. -/
theorem braidedAdjoint_mul (i : I) (x y : NicholsAlgebra q) : braidedAdjoint q i (x * y) =
    braidedAdjoint q i x * y + scale q (fun j => (q i j : k)) x * braidedAdjoint q i y := by
  simp only [braidedAdjoint_apply, map_mul]
  noncomm_ring

/-- Property. If the braiding is the flip, the braided adjoint action is the commutator. -/
theorem braidedAdjoint_of_eq_one (hq : ∀ i j, q i j = 1) (i : I) (y : NicholsAlgebra q) :
    braidedAdjoint q i y = gen q i * y - y * gen q i := by
  have h : (fun j => (q i j : k)) = 1 := by
    funext j
    simp [hq]
  rw [braidedAdjoint_apply, h, scale_one]

/-- The right skew derivations of the braided adjoint action. -/
theorem rightDerivation_braidedAdjoint (i l : I) (y : NicholsAlgebra q) :
    rightDerivation q l (braidedAdjoint q i y) = gen q i * rightDerivation q l y -
      ((q i l : k) * q l i) • (scale q (fun j => (q i j : k)) (rightDerivation q l y) * gen q i) := by
  rw [braidedAdjoint_apply, map_sub, rightDerivation_mul, rightDerivation_mul, rightDerivation_scale,
    scale_gen, rightDerivation_gen, smul_mul_smul_comm]
  by_cases h : l = i
  · subst h
    rw [if_pos rfl, one_mul, mul_one]
    abel
  · rw [if_neg h, zero_mul, mul_zero, add_zero, zero_add]

/-- The right skew derivations of the braided commutator of two generators. -/
theorem rightDerivation_braidedAdjoint_gen (i j l : I) :
    rightDerivation q l (braidedAdjoint q i (gen q j)) =
      if l = j then (1 - (q i j : k) * q j i) • gen q i else 0 := by
  rw [rightDerivation_braidedAdjoint, rightDerivation_gen]
  by_cases h : l = j
  · subst h
    rw [if_pos rfl, if_pos rfl, map_one, mul_one, one_mul, sub_smul, one_smul]
  · rw [if_neg h, if_neg h, map_zero, mul_zero, zero_mul, smul_zero, sub_zero]

/-- Value. The braided commutator of two generators vanishes exactly when `q i j * q j i = 1`. -/
theorem braidedAdjoint_gen_eq_zero_iff (i j : I) :
    braidedAdjoint q i (gen q j) = 0 ↔ (q i j : k) * q j i = 1 := by
  constructor
  · intro h
    have h1 := rightDerivation_braidedAdjoint_gen (q := q) i j j
    rw [h, map_zero, if_pos rfl, eq_comm, smul_eq_zero, sub_eq_zero] at h1
    exact (h1.resolve_right (linearIndependent_gen.ne_zero i)).symm
  · intro h
    refine eq_zero_of_rightDerivation (by simp [braidedAdjoint_gen]) fun l => ?_
    rw [rightDerivation_braidedAdjoint_gen, h, sub_self, zero_smul, ite_self]

/-- Property. The second power of the braided adjoint action of `x i` vanishes at `x j` if
`q i i * q i j * q j i = 1`. This is a quantum Serre relation. -/
theorem braidedAdjoint_braidedAdjoint_gen {i j : I} (h : (q i i : k) * (q i j * q j i) = 1) :
    braidedAdjoint q i (braidedAdjoint q i (gen q j)) = 0 := by
  refine eq_zero_of_rightDerivation (by simp [braidedAdjoint_apply]) fun l => ?_
  rw [rightDerivation_braidedAdjoint, rightDerivation_braidedAdjoint_gen]
  by_cases hl : l = j
  · subst hl
    rw [if_pos rfl, map_smul, scale_gen, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_comm,
      smul_smul (q i l * q l i : k), mul_comm _ (q i i : k), h, one_smul, sub_self]
  · rw [if_neg hl, map_zero, mul_zero, zero_mul, smul_zero, sub_zero]

end Published3.NicholsAlgebra
