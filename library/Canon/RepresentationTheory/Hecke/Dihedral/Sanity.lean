import Canon.RepresentationTheory.Hecke.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Dihedral

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.DihedralSanity

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

theorem operator_of_isLeftDescent {w : W} {i : Fin 2} (h : cs.IsLeftDescent w i) :
    cs.iwahoriHeckeOperator p i (Finsupp.single w 1) =
      p.a i • Finsupp.single w 1 + p.b i • Finsupp.single (cs.simple i * w) 1 := by
  simp only [iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul, h, ↓reduceIte]

theorem operator_of_not_isLeftDescent {w : W} {i : Fin 2} (h : ¬cs.IsLeftDescent w i) :
    cs.iwahoriHeckeOperator p i (Finsupp.single w 1) = Finsupp.single (cs.simple i * w) 1 := by
  simp only [iwahoriHeckeOperator, Finsupp.linearCombination_single, one_smul, h, ↓reduceIte]

theorem ext_single {x y : cs.iwahoriHeckeAlgebra p}
    (h : ∀ w : W, (x : Module.End R (W →₀ R)) (Finsupp.single w 1) =
      (y : Module.End R (W →₀ R)) (Finsupp.single w 1)) : x = y :=
  Subtype.ext <| Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring (h w)

theorem generator_mul_self (i : Fin 2) :
    cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeGenerator p i =
      p.a i • cs.iwahoriHeckeGenerator p i + algebraMap R _ (p.b i) := by
  refine ext_single cs p fun w ↦ ?_
  have hw := cs.isLeftDescent_iff_not_isLeftDescent_mul (w := w) (i := i)
  by_cases h : cs.IsLeftDescent w i
  · have h' := hw.mp h
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
      Subalgebra.coe_algebraMap, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.algebraMap_end_apply, iwahoriHeckeGenerator, operator_of_isLeftDescent cs p h,
      map_add, map_smul, operator_of_not_isLeftDescent cs p h', simple_mul_simple_cancel_left]
  · have h' : cs.IsLeftDescent (cs.simple i * w) i := by_contra fun h'' ↦ h (hw.mpr h'')
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
      Subalgebra.coe_algebraMap, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.algebraMap_end_apply, iwahoriHeckeGenerator, operator_of_not_isLeftDescent cs p h,
      operator_of_isLeftDescent cs p h', simple_mul_simple_cancel_left]

theorem word_apply_single_one {ω : List (Fin 2)} (hω : cs.IsReduced ω) :
    (cs.iwahoriHeckeWord p ω : Module.End R (W →₀ R)) (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω) 1 := by
  induction ω with
  | nil => simp only [iwahoriHeckeWord, List.map_nil, List.prod_nil, OneMemClass.coe_one,
    Module.End.one_apply, wordProd_nil]
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa only [List.drop_succ_cons, List.drop_zero] using hω.drop 1
    have hd : ¬cs.IsLeftDescent (cs.wordProd ω) i := by
      unfold IsLeftDescent
      rw [← cs.wordProd_cons, hω.eq, hω'.eq]
      simp only [List.length_cons, add_lt_iff_neg_left, not_lt_zero, not_false_eq_true]
    have hcons : cs.iwahoriHeckeWord p (i :: ω) =
        cs.iwahoriHeckeGenerator p i * cs.iwahoriHeckeWord p ω := by
      simp only [iwahoriHeckeWord, List.map_cons, List.prod_cons]
    rw [hcons, Subalgebra.coe_mul, Module.End.mul_apply, ih hω']
    change cs.iwahoriHeckeOperator p i _ = _
    rw [operator_of_not_isLeftDescent cs p hd, cs.wordProd_cons]

theorem standard_one : cs.iwahoriHeckeStandard p 1 = 1 := by
  have h := Classical.choose_spec (cs.exists_isReduced (1 : W))
  have h0 : Classical.choose (cs.exists_isReduced (1 : W)) = [] := by
    rw [← List.length_eq_zero_iff, ← h.1.eq, ← h.2, cs.length_one]
  rw [iwahoriHeckeStandard, h0]
  rfl

theorem trace_one : cs.iwahoriHeckeTrace p 1 = 1 := by
  change (Finsupp.single (1 : W) (1 : R)) 1 = 1
  simp only [Finsupp.single_eq_same]

open Classical in
theorem trace_standard (w : W) :
    cs.iwahoriHeckeTrace p (cs.iwahoriHeckeStandard p w) = if w = 1 then 1 else 0 := by
  have h := Classical.choose_spec (cs.exists_isReduced w)
  change (cs.iwahoriHeckeStandard p w : Module.End R (W →₀ R)) (Finsupp.single 1 1) 1 = _
  rw [iwahoriHeckeStandard, word_apply_single_one cs p h.1, ← h.2, Finsupp.single_apply]

theorem simple_ne_one (i : Fin 2) : cs.simple i ≠ 1 := fun h ↦ by
  simpa only [h, length_one, zero_ne_one] using cs.length_simple i

/-- The map `W → DihedralGroup m`, `s_a ↦ sr a` (`m = M 0 1`). -/
def toDihedral : W →* DihedralGroup (M 0 1) :=
  cs.lift ⟨fun i ↦ DihedralGroup.sr ((i : ℕ) : ZMod (M 0 1)), by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Nat.mod_succ,
        Nat.cast_one, DihedralGroup.sr_mul_sr, sub_self, sub_zero, zero_sub, DihedralGroup.r_zero,
        CoxeterMatrix.diagonal, one_pow, DihedralGroup.r_pow, CharP.cast_eq_zero, mul_zero,
        M.symmetric 1 0]⟩

theorem toDihedral_simple (i : Fin 2) :
    toDihedral cs (cs.simple i) = DihedralGroup.sr ((i : ℕ) : ZMod (M 0 1)) :=
  cs.lift_apply_simple _ i

theorem simple_zero_ne_one : cs.simple 0 ≠ cs.simple 1 := by
  intro h
  have h1 := congrArg (toDihedral cs) h
  simp only [toDihedral_simple, DihedralGroup.sr.injEq] at h1
  have h2 : ((1 : ℕ) : ZMod (M 0 1)) = 0 := by
    simpa only [Fin.isValue, Nat.cast_one, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.zero_mod,
      Nat.cast_zero] using h1.symm
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_one] at h2
  exact M.off_diagonal 0 1 (by decide) h2

theorem simple_injective : Function.Injective cs.simple := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h (simple_zero_ne_one cs)
  · exact absurd h.symm (simple_zero_ne_one cs)
  · rfl

theorem mul_ne_one {i j : Fin 2} (hij : i ≠ j) : cs.simple i * cs.simple j ≠ 1 := fun h ↦
  hij (simple_injective cs (by rw [eq_inv_of_mul_eq_one_left h, inv_simple]))

theorem simple_mul_mul_ne_one (i j : Fin 2) : cs.simple i * cs.simple j * cs.simple i ≠ 1 := by
  intro h
  apply simple_ne_one cs j
  have : cs.simple j = cs.simple i * (cs.simple i * cs.simple j * cs.simple i) * cs.simple i := by
    simp only [mul_assoc, simple_mul_simple_cancel_left, simple_mul_simple_self, mul_one]
  rw [this, h, mul_one, simple_mul_simple_self]

theorem choose_simple (i : Fin 2) : Classical.choose (cs.exists_isReduced (cs.simple i)) = [i] := by
  obtain ⟨hred, hprod⟩ := Classical.choose_spec (cs.exists_isReduced (cs.simple i))
  have hlen : (Classical.choose (cs.exists_isReduced (cs.simple i))).length = 1 := by
    rw [← hred.eq, ← hprod, cs.length_simple]
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
  rw [hj, wordProd_singleton] at hprod
  rw [hj, simple_injective cs hprod]

theorem standard_simple (i : Fin 2) :
    cs.iwahoriHeckeStandard p (cs.simple i) = cs.iwahoriHeckeGenerator p i := by
  rw [iwahoriHeckeStandard, choose_simple]
  simp only [iwahoriHeckeWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]

theorem length_le_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) : cs.length u ≤ cs.length w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

theorem length_lt_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) (hne : u ≠ w) :
    cs.length u < cs.length w := by
  induction h with
  | refl => exact absurd rfl hne
  | tail hab hbc _ =>
    obtain ⟨_, _, _, hlt⟩ := hbc; exact (length_le_of_bruhatLE cs hab).trans_lt hlt

theorem bruhat_interval_one : {y | cs.BruhatLE y (1 : W)} = {1} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have := length_lt_of_bruhatLE cs h hne
    simp only [length_one, not_lt_zero] at this
  · rintro rfl
    exact Relation.ReflTransGen.refl

theorem bruhat_interval_simple (i : Fin 2) :
    {y | cs.BruhatLE y (cs.simple i)} = {1, cs.simple i} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hy : y = cs.simple i
    · exact Or.inr hy
    · have := length_lt_of_bruhatLE cs h hy
      rw [length_simple, Nat.lt_one_iff, length_eq_zero_iff] at this
      exact Or.inl this
  · rintro (rfl | rfl)
    · exact Relation.ReflTransGen.single
        ⟨cs.simple i, cs.isReflection_simple i, (one_mul _).symm,
          by simp only [length_one, length_simple, Order.lt_one_iff]⟩
    · exact Relation.ReflTransGen.refl

variable (L : Fin 2 → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- Lusztig's quadratic relation `T_s² = (v_s − v_s⁻¹) T_s + 1`, i.e.
`(T_s − v_s)(T_s + v_s⁻¹) = 0` with `v_s = v^{L(s)}`.
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem lusztig_generator_mul_self (i : Fin 2) :
    cs.iwahoriHeckeGenerator (.lusztig L hL) i * cs.iwahoriHeckeGenerator (.lusztig L hL) i =
      (T (L i) - T (-L i) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeGenerator (.lusztig L hL) i + 1 := by
  rw [generator_mul_self,
    ← map_one (algebraMap ℤ[T;T⁻¹] (cs.iwahoriHeckeAlgebra (.lusztig L hL)))]
  rfl

/-- Degenerate case: `L(1) = 0` (the empty reduced expression).
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem reducedWeight_one : cs.reducedWeight L 1 = 0 := by
  have h := Classical.choose_spec (cs.exists_isReduced (1 : W))
  have h0 : Classical.choose (cs.exists_isReduced (1 : W)) = [] := by
    rw [← List.length_eq_zero_iff, ← h.1.eq, ← h.2, cs.length_one]
  rw [reducedWeight, h0]
  rfl

/-- `L(s_a) = L_a`: the weight of a simple reflection is its parameter, not its length `1`.
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem reducedWeight_simple (i : Fin 2) : cs.reducedWeight L (cs.simple i) = L i := by
  rw [reducedWeight, choose_simple]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- `1_k` is `s(k)` of `Canon.GroupTheory.Coxeter.SmallGroups` (`dihedralAlternating` is an alias).
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem dihedralAlternating_zero_eq_alternatingS : cs.dihedralAlternating 0 = cs.alternatingS :=
  rfl

/-- `2_k` is `r(k)` of `Canon.GroupTheory.Coxeter.SmallGroups` (`dihedralAlternating` is an alias).
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem dihedralAlternating_one_eq_alternatingR : cs.dihedralAlternating 1 = cs.alternatingR :=
  rfl

/-- Test (§1.4): `1_2 = s₁s₂`, the alternating word starts with `s₁` and multiplies left to right.
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem dihedralAlternating_zero_two :
    cs.dihedralAlternating 0 2 = cs.simple 0 * cs.simple 1 := by
  rw [dihedralAlternating, alternatingS, show (alternatingWord (1 : Fin 2) 0 2).reverse = [0, 1] by
    decide, wordProd_cons, wordProd_singleton]

theorem alt_zero_one : cs.dihedralAlternating 0 1 = cs.simple 0 := by
  rw [dihedralAlternating, alternatingS, show (alternatingWord (1 : Fin 2) 0 1).reverse = [0] by
    decide, wordProd_singleton]

theorem alt_one_zero : cs.dihedralAlternating 1 0 = 1 := by
  rw [dihedralAlternating, alternatingR, show (alternatingWord (0 : Fin 2) 1 0).reverse = [] by
    decide, wordProd_nil]

theorem alt_one_one : cs.dihedralAlternating 1 1 = cs.simple 1 := by
  rw [dihedralAlternating, alternatingR, show (alternatingWord (0 : Fin 2) 1 1).reverse = [1] by
    decide, wordProd_singleton]

theorem alt_one_two : cs.dihedralAlternating 1 2 = cs.simple 1 * cs.simple 0 := by
  rw [dihedralAlternating, alternatingR, show (alternatingWord (0 : Fin 2) 1 2).reverse = [1, 0] by
    decide, wordProd_cons, wordProd_singleton]

/-- Test (§1.4): `1_3 = s₁s₂s₁`, the alternating word alternates its letters, starting with `s₁`.
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem alt_zero_three :
    cs.dihedralAlternating 0 3 = cs.simple 0 * cs.simple 1 * cs.simple 0 := by
  rw [dihedralAlternating, alternatingS,
    show (alternatingWord (1 : Fin 2) 0 3).reverse = [0, 1, 0] by decide,
    wordProd_cons, wordProd_cons, wordProd_singleton, mul_assoc]

theorem alt_one_three :
    cs.dihedralAlternating 1 3 = cs.simple 1 * cs.simple 0 * cs.simple 1 := by
  rw [dihedralAlternating, alternatingR,
    show (alternatingWord (0 : Fin 2) 1 3).reverse = [1, 0, 1] by decide,
    wordProd_cons, wordProd_cons, wordProd_singleton, mul_assoc]

/-- Degenerate case: `Γ_1 = T_1 = 1` (the interval below `1` is `{1}`, `L(1) = 0`).
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem dihedralGamma_one : cs.dihedralGamma L hL 1 = 1 := by
  rw [dihedralGamma, bruhat_interval_one, finsum_mem_singleton, reducedWeight_one, sub_self,
    T_zero, one_smul, standard_one]

/-- `Γ_s = T_s + v^{−L(s)} = T_s + v_s⁻¹`, Lusztig's `c_s` (interval `{1, s}`).
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
theorem dihedralGamma_simple (i : Fin 2) :
    cs.dihedralGamma L hL (cs.simple i) =
      cs.iwahoriHeckeGenerator (.lusztig L hL) i + (T (-L i) : ℤ[T;T⁻¹]) • 1 := by
  rw [dihedralGamma, bruhat_interval_simple, finsum_mem_pair (simple_ne_one cs i).symm,
    reducedWeight_one, reducedWeight_simple, standard_one, standard_simple, sub_self, T_zero,
    one_smul, zero_sub, add_comm]

/-- Degenerate case: `Γ'_1 = Γ_1 = 1` (`ℓ(1) = 0` is even).
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
theorem dihedralGammaPrime_one : cs.dihedralGammaPrime L hL 1 = 1 := by
  have h0 : ¬Odd (cs.length (1 : W)) := by
    rw [length_one]
    exact fun ⟨k, hk⟩ ↦ by omega
  rw [dihedralGammaPrime, if_neg fun h ↦ h0 h.1, if_neg fun h ↦ h0 h.1, dihedralGamma_one]

/-- `Γ'_{1_1} = Γ_{s₁} = T_{s₁} + v^{−L₁}`: the formula `Γ'_{1,2k+1}` starts at `2k + 1 = 3`.
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
theorem dihedralGammaPrime_simple_zero :
    cs.dihedralGammaPrime L hL (cs.simple 0) =
      cs.iwahoriHeckeGenerator (.lusztig L hL) 0 + (T (-L 0) : ℤ[T;T⁻¹]) • 1 := by
  have h1 : ¬(Odd (cs.length (cs.simple 0)) ∧ (M 0 1 = 0 ∨ cs.length (cs.simple 0) < M 0 1) ∧
      cs.simple 0 = cs.dihedralAlternating 1 (cs.length (cs.simple 0))) := by
    rw [length_simple, alt_one_one]
    exact fun h ↦ simple_zero_ne_one cs h.2.2
  have h2 : ¬(Odd (cs.length (cs.simple 0)) ∧ (M 0 1 = 0 ∨ cs.length (cs.simple 0) < M 0 1) ∧
      3 ≤ cs.length (cs.simple 0) ∧
        cs.simple 0 = cs.dihedralAlternating 0 (cs.length (cs.simple 0))) := by
    rw [length_simple]
    exact fun h ↦ absurd h.2.2.1 (by decide)
  rw [dihedralGammaPrime, if_neg h1, if_neg h2, dihedralGamma_simple]

/-- `Γ'_{2_1} = T_{s₂} + v^{−L₂}`: the case `k = 0` of `Γ'_{2,2k+1}` (empty sum, tail coefficient
`1`), which agrees with `Γ_{s₂}`.
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
theorem dihedralGammaPrime_simple_one :
    cs.dihedralGammaPrime L hL (cs.simple 1) =
      cs.iwahoriHeckeGenerator (.lusztig L hL) 1 + (T (-L 1) : ℤ[T;T⁻¹]) • 1 := by
  have hc : Odd (cs.length (cs.simple 1)) ∧ (M 0 1 = 0 ∨ cs.length (cs.simple 1) < M 0 1) ∧
      cs.simple 1 = cs.dihedralAlternating 1 (cs.length (cs.simple 1)) := by
    have := M.off_diagonal 0 1 (by decide)
    rw [length_simple, alt_one_one]
    exact ⟨odd_one, by omega, rfl⟩
  rw [dihedralGammaPrime, if_pos hc, length_simple]
  simp only [dihedralGammaPrimeTwo, Nat.reduceDiv, Finset.range_zero, Fin.isValue, mul_zero,
    zero_tsub, zero_add, alt_one_one, standard_simple, alt_one_zero, standard_one, Int.reduceNeg,
    neg_mul, smul_add, Finset.sum_empty, Finset.range_one, Finset.sum_singleton, pow_zero,
    CharP.cast_eq_zero, zero_mul, T_zero, mul_one, neg_zero, sub_self, one_smul]

/-- The `T_1`-coefficient of `Γ'_{2,3}`: `τ(Γ'_{2,3}) = (1 − v^{2L₁}) v^{−L₁−2L₂}` (only
`v^{−L₂}T_{2,0}` in the tail contributes).
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
theorem trace_dihedralGammaPrimeTwo_one :
    cs.iwahoriHeckeTrace _ (cs.dihedralGammaPrimeTwo L hL 1) =
      (1 - T (2 * L 0)) * T (-L 0 - 2 * L 1) := by
  rw [show -L 0 - 2 * L 1 = (-L 0 - L 1) + -L 1 by ring, T_add, dihedralGammaPrimeTwo]
  simp only [Finset.sum_range_one, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, alt_one_three,
    alt_one_two, dihedralAlternating_zero_two, alt_zero_one, alt_one_one, alt_one_zero,
    standard_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_smul, trace_standard,
    trace_one, simple_ne_one cs 0, simple_ne_one cs 1, mul_ne_one cs (i := 0) (j := 1) (by decide),
    mul_ne_one cs (i := 1) (j := 0) (by decide), simple_mul_mul_ne_one cs 1 0, ↓reduceIte,
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, Nat.cast_zero, zero_mul, T_zero, neg_zero,
    sub_zero, pow_zero]
  ring_nf

/-- The `T_1`-coefficient of `Γ'_{1,3}`: `τ(Γ'_{1,3}) = (1 + v^{2L₁}) v^{−2L₁−L₂}` (only the
`y = 1` term of `Σ_{y ≤ 1_1}` contributes, with `L(1_3) = 2L₁ + L₂`).
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
theorem trace_dihedralGammaPrimeOne_one :
    cs.iwahoriHeckeTrace _ (cs.dihedralGammaPrimeOne L hL 1) =
      (1 + T (2 * L 0)) * T (-2 * L 0 - L 1) := by
  rw [dihedralGammaPrimeOne]
  simp only [show 2 * 1 - 1 = 1 from rfl, alt_zero_one]
  rw [bruhat_interval_simple, finsum_mem_pair (simple_ne_one cs 0).symm]
  simp only [Fin.isValue, mul_one, Nat.reduceAdd, alt_zero_three, dihedralAlternating_zero_two,
    alt_one_two, Int.reduceNeg, neg_mul, alt_one_one, reducedWeight_one, Nat.cast_one,
    Int.reduceAdd, one_mul, zero_sub, neg_add_rev, T_mul, map_add, trace_standard,
    simple_mul_mul_ne_one cs 0 1, ↓reduceIte, map_smul, mul_ne_one cs (i := 0) (j := 1) (by decide),
    smul_eq_mul, mul_zero, add_zero, mul_ne_one cs (i := 1) (j := 0) (by decide),
    simple_ne_one cs 1, simple_ne_one cs 0, zero_add]
  ring_nf

/-- `Γ'_{1,3}` in full, `T_{s₁s₂s₁} + v^{−L₁}T_{s₁s₂} + v^{−L₁}T_{s₂s₁} + v^{−2L₁}T_{s₂}
+ (v^{L₁−L₂} + v^{−L₁−L₂})T_{s₁} + (v^{−L₂} + v^{−2L₁−L₂})`, which is `c_{s₁}c_{s₂}c_{s₁}`
(`= c_{s₁s₂s₁}` when `L₂ > L₁`: nothing to subtract).
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
theorem dihedralGammaPrimeOne_one :
    cs.dihedralGammaPrimeOne L hL 1 =
      cs.iwahoriHeckeStandard (.lusztig L hL) (cs.simple 0 * cs.simple 1 * cs.simple 0) +
      (T (-L 0) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard (.lusztig L hL) (cs.simple 0 * cs.simple 1) +
      (T (-L 0) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeStandard (.lusztig L hL) (cs.simple 1 * cs.simple 0) +
      (T (-2 * L 0) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeGenerator (.lusztig L hL) 1 +
      (T (L 0 - L 1) + T (-L 0 - L 1) : ℤ[T;T⁻¹]) • cs.iwahoriHeckeGenerator (.lusztig L hL) 0 +
      (T (-L 1) + T (-2 * L 0 - L 1) : ℤ[T;T⁻¹]) • 1 := by
  rw [dihedralGammaPrimeOne]
  simp only [show 2 * 1 - 1 = 1 from rfl, alt_zero_one]
  rw [bruhat_interval_simple, finsum_mem_pair (simple_ne_one cs 0).symm]
  simp only [mul_one, Nat.reduceAdd, alt_zero_three, dihedralAlternating_zero_two, alt_one_two,
    alt_one_one, reducedWeight_one, reducedWeight_simple, standard_one, standard_simple,
    Nat.cast_one, one_mul]
  have e1 : (T (0 - ((1 + 1) * L 0 + L 1)) * (1 + T (2 * L 0)) : ℤ[T;T⁻¹]) =
      T (-L 1) + T (-2 * L 0 - L 1) := by
    rw [mul_add, mul_one, ← T_add, add_comm]; congr 2 <;> ring
  have e2 : (T (L 0 - ((1 + 1) * L 0 + L 1)) * (1 + T (2 * L 0)) : ℤ[T;T⁻¹]) =
      T (L 0 - L 1) + T (-L 0 - L 1) := by
    rw [mul_add, mul_one, ← T_add, add_comm]; congr 2 <;> ring
  rw [e1, e2]
  abel

end CoxeterSystem.DihedralSanity

namespace LaurentPolynomial.DihedralSanity

/-- Degenerate case (equal parameters): `ζ = v⁰ + v⁰ = 2` when `L₁ = L₂`.
Catalogue: rt-not-notation-infinite-dihedral-case-f-m-n. -/
theorem dihedralZeta_of_eq (L : Fin 2 → ℤ) (h : L 0 = L 1) : dihedralZeta L = 2 := by
  rw [dihedralZeta, h, sub_self, T_zero, one_add_one_eq_two]

/-- `f_1 f_2 = v^{L₁+L₂} + v^{−L₁−L₂} + ζ`: the product of the `f_a` in terms of `ζ`.
Catalogue: rt-not-notation-infinite-dihedral-case-f-m-n. -/
theorem dihedralF_mul (L : Fin 2 → ℤ) :
    dihedralF L 0 * dihedralF L 1 = T (L 0 + L 1) + T (-(L 0 + L 1)) + dihedralZeta L := by
  simp only [dihedralF, dihedralZeta, add_mul, mul_add, ← T_add]
  ring_nf

/-- Degenerate case: `f_a = 2` when `L_a = 0`.
Catalogue: rt-not-notation-infinite-dihedral-case-f-m-n. -/
theorem dihedralF_of_eq_zero (L : Fin 2 → ℤ) (a : Fin 2) (h : L a = 0) : dihedralF L a = 2 := by
  rw [dihedralF, h, neg_zero, T_zero, one_add_one_eq_two]

/-- `δ_{0<1} = 1`.
Catalogue: rt-not-notation-infinite-dihedral-case-f-m-n. -/
theorem ltIndicator_zero_one : ltIndicator 0 1 = 1 := by
  simp only [ltIndicator, zero_lt_one, ↓reduceIte]

/-- `δ_{n<n} = 0`: the inequality is strict.
Catalogue: rt-not-notation-infinite-dihedral-case-f-m-n. -/
theorem ltIndicator_self (n : ℤ) : ltIndicator n n = 0 := by
  simp only [ltIndicator, lt_self_iff_false, ↓reduceIte]

end LaurentPolynomial.DihedralSanity
