import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Irreducible
import Canon.Lemmas.QuantumSl2.BalancedInversion
import Canon.Lemmas.QuantumSl2.HabiroPProduct
import Canon.Lemmas.RepresentationRing.Generators
import Canon.Lemmas.RepresentationRing.Irreducible
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation.Sanity

/-!
# Tests for the irreducible representations of `U_h(sl₂)`

The representation `V_n` is the irreducible representation of rank `n + 1`, up to isomorphism.  Its
standard basis `v_0, …, v_n` consists of weight vectors with the expected values of `H`, `E`, `F`
and `K`, and it is obtained from the highest weight vector `v_0` by `v_i = F^i v_0 / [i]!`.  The
formulas (5.1), (5.2) and (5.3) of the source hold for its basis, the vectors `F̃^(i) v_0`.  The
Casimir element acts by `v^(n+1) + v^(-n-1)` and the quantum dimension is `[n + 1]`.  The
representations `V_0`, `V_1` and `V_2` are computed, as is the action modulo `h`.  Different `V_n`
are not isomorphic, and the representation of rank two with `H`, `E`, `F` acting by zero is not
`V_1`.
-/

noncomputable section

open PowerSeries QuantumSl2

namespace ComparisonTheorems.RepresentationRing.IrrepSanity

/-! ### The standard basis -/

/-- The vector `v_i` of the standard basis of `V_n`; it is `0` unless `0 ≤ i ≤ n`. -/
def vec (n : ℕ) (i : ℤ) : irrep n :=
  show Fin (n + 1) → ℚ⟦X⟧ from fun j => if ((j : ℕ) : ℤ) = i then 1 else 0

/-- The vectors `v_i` with `i < 0` or `i > n` are zero. -/
theorem vec_eq_zero (n : ℕ) (i : ℤ) (h : i < 0 ∨ (n : ℤ) < i) : vec n i = 0 :=
  funext fun j => if_neg (by omega)

/-- The vectors `v_0, …, v_n` form a basis of `V_n` over `ℚ⟦h⟧`. -/
def basis (n : ℕ) : Module.Basis (Fin (n + 1)) ℚ⟦X⟧ (irrep n) :=
  Pi.basisFun ℚ⟦X⟧ (Fin (n + 1))

/-- The members of the basis are the vectors `v_i`. -/
theorem basis_apply (n : ℕ) (i : Fin (n + 1)) : basis n i = vec n (i : ℕ) := by
  refine (Pi.basisFun_apply ℚ⟦X⟧ (Fin (n + 1)) i).trans (funext fun j => ?_)
  show _ = if ((j : ℕ) : ℤ) = ((i : ℕ) : ℤ) then (1 : ℚ⟦X⟧) else 0
  rw [Pi.single_apply]
  simp only [Fin.ext_iff, Nat.cast_inj]

/-- Value: the rank of `V_n` is `n + 1`. -/
theorem finrank_irrep (n : ℕ) : Module.finrank ℚ⟦X⟧ (irrep n) = n + 1 :=
  Module.finrank_fin_fun ℚ⟦X⟧

/-! ### The generators on the standard basis -/

/-- A generator acts on `V_n` by its matrix. -/
theorem gen_smul (n : ℕ) (g : Generator) (w : irrep n) :
    (gen 0 g : Uh) • w = (irrepMatrix n (0, g)).mulVec w :=
  congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ⟦X⟧ => M.mulVec w)
    (TensorPower.lift_gen (irrepMatrix n) (evalSeries_irrepMatrix n) 0 g)

/-- Value: `H v_i = (n - 2i) v_i`. -/
theorem H_smul_vec (n : ℕ) (i : ℤ) :
    (gen 0 .H : Uh) • vec n i = ((n - 2 * i : ℤ) : ℚ⟦X⟧) • vec n i := by
  rw [gen_smul]
  funext j
  refine (Matrix.mulVec_diagonal _ _ j).trans ?_
  show _ * (if ((j : ℕ) : ℤ) = i then (1 : ℚ⟦X⟧) else 0) = _ * (if _ then (1 : ℚ⟦X⟧) else 0)
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- Value: `E v_i = [n - i + 1] v_{i-1}`. -/
theorem E_smul_vec (n : ℕ) (i : ℤ) :
    (gen 0 .E : Uh) • vec n i = balancedInt vUnit (n - i + 1) • vec n (i - 1) := by
  rw [gen_smul]
  funext j
  show ∑ k : Fin (n + 1), (if (j : ℕ) + 1 = k then balancedInt vUnit (n - k + 1) else 0) *
    (if ((k : ℕ) : ℤ) = i then (1 : ℚ⟦X⟧) else 0) =
      _ * (if ((j : ℕ) : ℤ) = i - 1 then (1 : ℚ⟦X⟧) else 0)
  by_cases hj : ((j : ℕ) : ℤ) = i - 1
  · rw [if_pos hj, mul_one]
    by_cases hn : (j : ℕ) + 1 < n + 1
    · rw [Finset.sum_eq_single ⟨j + 1, hn⟩]
      · rw [if_pos rfl, if_pos (by push_cast; omega), mul_one]
        congr 1
        push_cast
        omega
      · intro k _ hk
        rw [if_neg fun h => hk (Fin.ext h.symm), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega), zero_mul],
        show (n : ℤ) - i + 1 = 0 by omega]
      simp [balancedInt]
  · rw [if_neg hj, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1 h2 <;> first | omega | simp

/-- Value: `F v_i = [i + 1] v_{i+1}`. -/
theorem F_smul_vec (n : ℕ) (i : ℤ) :
    (gen 0 .F : Uh) • vec n i = balancedInt vUnit (i + 1) • vec n (i + 1) := by
  rw [gen_smul]
  funext j
  show ∑ k : Fin (n + 1), (if (j : ℕ) = k + 1 then balancedInt vUnit (k + 1) else 0) *
    (if ((k : ℕ) : ℤ) = i then (1 : ℚ⟦X⟧) else 0) =
      _ * (if ((j : ℕ) : ℤ) = i + 1 then (1 : ℚ⟦X⟧) else 0)
  by_cases hj : ((j : ℕ) : ℤ) = i + 1
  · rw [if_pos hj, mul_one]
    by_cases hn : 0 < (j : ℕ)
    · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
      · rw [if_pos (by simp; omega), if_pos (by push_cast; omega), mul_one]
        congr 1
        push_cast
        omega
      · intro k _ hk
        rw [if_neg fun h => hk (Fin.ext (by simp; omega)), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero fun k _ => by rw [if_neg (by omega), zero_mul],
        show i + 1 = 0 by omega]
      simp [balancedInt]
  · rw [if_neg hj, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1 h2 <;> first | omega | simp

/-- Series in `H` act on the vector `v_i` through its weight `n - 2i`. -/
theorem expElt_H_smul_vec (n : ℕ) (s : ℚ) (i : ℤ) :
    (CartanSeries.expElt s (gen 0 .H) : Uh) • vec n i =
      rescale (s * (n - 2 * i : ℤ)) (exp ℚ) • vec n i := by
  have hpow : ∀ k : ℕ, ((gen 0 .H : Uh) ^ k) • vec n i =
      ((C ((n - 2 * i : ℤ) : ℚ) : ℚ⟦X⟧) ^ k) • vec n i := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, smul_comm, H_smul_vec, smul_smul, pow_succ, map_intCast]
  have := SharedLemmasB.HadicSlTwo.isAdicComplete_of_free (V := irrep n)
  have e1 : ∀ x : Uh, x • vec n i =
      ((LinearMap.applyₗ (R := ℚ⟦X⟧) (vec n i)).comp
        (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (irrep n)).toLinearMap) x := fun _ => rfl
  have e2 : ∀ c : ℚ⟦X⟧, c • vec n i = LinearMap.toSpanSingleton ℚ⟦X⟧ (irrep n) (vec n i) c :=
    fun _ => rfl
  have e3 : rescale (s * (n - 2 * i : ℤ)) (exp ℚ) =
      CartanSeries.expElt s (C ((n - 2 * i : ℤ) : ℚ) : ℚ⟦X⟧) := by
    simpa using (UhRibbon.expElt_const (B := ℚ⟦X⟧) s ((n - 2 * i : ℤ) : ℚ)).symm
  rw [e3, e1, e2, CartanSeries.expElt, CartanSeries.expElt, Hadic.map_hsum, Hadic.map_hsum]
  refine Hadic.hsum_congr _ fun k => ?_
  rw [map_smul, map_smul, ← e1, ← e2, hpow]

/-- The formula (5.1) of the source: `K v_i = v^(n - 2i) v_i`. -/
theorem K_smul_vec (n : ℕ) (i : ℤ) :
    (K 0 : Uh) • vec n i = ((vUnit ^ (n - 2 * i : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • vec n i := by
  rw [StructureMaps.K_eq_expElt, expElt_H_smul_vec, SharedLemmasB.HadicSlTwo.vUnit_zpow]
  congr 3
  ring

/-- The formula (5.1) of the source: `K⁻¹ v_i = v^(-(n - 2i)) v_i`. -/
theorem Kinv_smul_vec (n : ℕ) (i : ℤ) :
    (Kinv 0 : Uh) • vec n i = ((vUnit ^ (-(n - 2 * i) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • vec n i := by
  rw [StructureMaps.Kinv_eq_expElt, expElt_H_smul_vec, SharedLemmasB.HadicSlTwo.vUnit_zpow]
  congr 3
  push_cast
  ring

/-! ### The highest weight vector and irreducibility -/

/-- Powers of `F` on the highest weight vector: `F^i v_0 = [i]! v_i`. -/
theorem F_pow_smul_vec (n i : ℕ) :
    (gen 0 .F ^ i : Uh) • vec n 0 = balancedFactorial vUnit i • vec n i := by
  induction i with
  | zero => simp [balancedFactorial]
  | succ i ih =>
    rw [pow_succ', mul_smul, ih, smul_comm, F_smul_vec, smul_smul, balancedFactorial,
      balancedFactorial, Finset.prod_range_succ, Nat.cast_add_one]

/-- The standard basis is obtained from the highest weight vector: `v_i = F^i v_0 / [i]!`. -/
theorem dividedF_smul_vec (n i : ℕ) : (dividedF 0 i : Uh) • vec n 0 = vec n i := by
  rw [dividedF, smul_assoc, F_pow_smul_vec, smul_smul, mul_comm, balancedFactorial_mul_inv,
    one_smul]

/-- `V_n` has the highest weight vector `v_0`, of weight `n`: `E v_0 = 0`, `H v_0 = n v_0` and
`U_h v_0 = V_n`. -/
def highestWeightVector (n : ℕ) : HighestWeightVector (irrep n) n where
  vec := vec n 0
  E_smul := by rw [E_smul_vec, vec_eq_zero n (0 - 1) (by omega), smul_zero]
  H_smul := by rw [H_smul_vec, mul_zero, sub_zero, Int.cast_natCast]
  span_eq := by
    refine eq_top_iff.2 fun w _ => ?_
    rw [← (basis n).sum_repr w]
    refine sum_mem fun i _ => ?_
    rw [basis_apply, ← dividedF_smul_vec, ← smul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- `V_n` is an irreducible representation of rank `n + 1`. -/
theorem irrep_mem (n : ℕ) : irrep n ∈ irreducibleClass n := by
  refine ⟨⟨inferInstanceAs (Nontrivial (Fin (n + 1) → ℚ⟦X⟧)), fun W hW => ?_⟩, finrank_irrep n⟩
  let op (g : Generator) : Module.End ℚ⟦X⟧ (irrep n) := Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ _ (gen 0 g : Uh)
  have hop : ∀ g x, op g x = (gen 0 g : Uh) • x := fun _ _ => rfl
  have key := eq_bot_or_eq_top (n := n) (v := fun i : ℕ => vec n i) (W := W.restrictScalars ℚ⟦X⟧)
    (e := op .E) (f := op .F) (basis n) (fun i => (basis_apply n i).symm)
    ((hop _ _).trans (highestWeightVector n).E_smul) (fun i => ?_) (fun i => ?_) hW
    (fun x hx => hop _ x ▸ W.smul_mem _ hx) fun x hx => hop _ x ▸ W.smul_mem _ hx
  · rwa [Submodule.restrictScalars_eq_bot_iff, Submodule.restrictScalars_eq_top_iff] at key
  · rw [hop, E_smul_vec, Nat.cast_add_one, add_sub_cancel_right]
    rcases le_or_gt i n with h | h
    · rw [← Nat.cast_sub h, quantumScalar_natCast]
      congr 2
      push_cast [h]
      ring
    · rw [vec_eq_zero n i (by omega), smul_zero, smul_zero]
  · rw [hop, F_smul_vec, ← Nat.cast_add_one, ← Nat.cast_add_one, quantumScalar_natCast]

/-- Every irreducible representation of rank `n + 1` is isomorphic to `V_n`. -/
theorem nonempty_equiv {n : ℕ} {V : FinRep} (hV : V ∈ irreducibleClass n) :
    Nonempty (V ≃ₗ[Uh] irrep n) := by
  obtain ⟨θ, hθ⟩ := exists_equiv_of_mem_irreducibleClass hV
  refine ⟨equivOfOperators (N := irrep n) θ fun g x => (hθ g x).trans ?_⟩
  rw [← irrepMatrix_eq]
  exact (gen_smul n g _).symm

/-- Different `V_n` are not isomorphic. -/
theorem eq_of_equiv {m n : ℕ} (e : irrep m ≃ₗ[Uh] irrep n) : m = n := by
  have h := (e.restrictScalars ℚ⟦X⟧).finrank_eq
  rw [finrank_irrep, finrank_irrep] at h
  exact Nat.succ_injective h

/-- Non-example: the representation of rank two with `H`, `E` and `F` acting by zero is not
isomorphic to `V_1`. -/
theorem exists_finrank_eq_two_not_equiv : ∃ V : FinRep.{0}, Module.finrank ℚ⟦X⟧ V = 2 ∧
    IsEmpty (V ≃ₗ[Uh] irrep 1) := by
  obtain ⟨V, hV, -, h⟩ := IrreducibleClassSanity.exists_finrank_eq_two_notMem
  exact ⟨V, hV, ⟨fun e => h (IrreducibleClassSanity.mem_irreducibleClass_of_linearEquiv e.symm
    (irrep_mem 1))⟩⟩

/-! ### Scalars and traces -/

/-- Linear endomorphisms of `V_n` that agree on the standard basis are equal. -/
theorem smul_eq_smul (n : ℕ) (x : Uh) (c : ℚ⟦X⟧) (h : ∀ i ≤ n, x • vec n i = c • vec n i)
    (w : irrep n) : x • w = c • w := by
  have e : Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (irrep n) x = c • LinearMap.id :=
    (basis n).ext fun i => by
      rw [basis_apply]
      exact h i i.is_le
  exact LinearMap.congr_fun e w

/-- The product `F E` acts on `v_i` by `[i] [n - i + 1]`. -/
theorem F_E_smul_vec (n : ℕ) (i : ℤ) : (gen 0 .F * gen 0 .E : Uh) • vec n i =
    (balancedInt vUnit i * balancedInt vUnit (n - i + 1)) • vec n i := by
  rw [mul_smul, E_smul_vec, smul_comm, F_smul_vec, sub_add_cancel, smul_smul, mul_comm]

/-- The Casimir element of the source, `(v - v⁻¹)² F E + v K + v⁻¹ K⁻¹`, acts on `V_n` by the
scalar `v^(n+1) + v^(-n-1)`. -/
theorem casimir_smul (n : ℕ) (w : irrep n) : (casimir : Uh) • w =
    ((vUnit : ℚ⟦X⟧) ^ (n + 1) + ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ (n + 1)) • w := by
  refine smul_eq_smul n _ _ (fun i hi => ?_) w
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have e1 : vUnit ^ (((i + d : ℕ) : ℤ) - 2 * i) = vUnit ^ d * vUnit⁻¹ ^ i := by
    rw [← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
    congr 1
    push_cast
    ring
  have e2 : vUnit ^ (-(((i + d : ℕ) : ℤ) - 2 * i)) = vUnit ^ i * vUnit⁻¹ ^ d := by
    rw [← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add]
    congr 1
    push_cast
    ring
  have e3 : ((i + d : ℕ) : ℤ) - i + 1 = (d + 1 : ℕ) := by push_cast; ring
  rw [casimir, add_smul, add_smul, smul_assoc, smul_assoc, smul_assoc, F_E_smul_vec, K_smul_vec,
    Kinv_smul_vec, e1, e2, e3]
  simp only [smul_smul, ← add_smul]
  congr 1
  have h2 := balancedInt_natCast_mul_sub vUnit i
  have h3 := balancedInt_natCast_mul_sub vUnit (d + 1)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h2 h3 ⊢
  linear_combination ((vUnit : ℚ⟦X⟧) - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) * balancedInt vUnit (d + 1 : ℕ) *
    h2 + ((vUnit : ℚ⟦X⟧) ^ i - ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ i) * h3

/-- The quantum dimension of `V_n` is `[n + 1]`, as for the unknot of the source. -/
theorem quantumTrace_one (n : ℕ) : quantumTrace (irrep n) 1 = balancedInt vUnit (n + 1) := by
  have e : ∀ i : Fin (n + 1), (LinearMap.toMatrix (basis n) (basis n)
      (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (irrep n) (Kinv 0 * 1 : Uh))).diag i =
        ((vUnit ^ (-(n - 2 * (i : ℕ)) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := fun i => by
    have h : Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ (irrep n) (Kinv 0 * 1 : Uh) (basis n i) =
        ((vUnit ^ (-(n - 2 * (i : ℕ)) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • basis n i := by
      rw [mul_one, basis_apply]
      exact Kinv_smul_vec n i
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  refine (LinearMap.trace_eq_matrix_trace ℚ⟦X⟧ (basis n) _).trans ?_
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun i => ((vUnit ^ (-(n - 2 * (i : ℕ)) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧),
    balancedInt, Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul,
    ← Finset.sum_range_reflect, show ((n : ℤ) + 1).natAbs = n + 1 by omega]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  congr 2
  omega

/-! ### Small ranks and the value at `h = 0` -/

/-- Value: `V_0` is the trivial representation; `H`, `E` and `F` act by zero. -/
theorem gen_smul_irrep_zero (g : Generator) (w : irrep 0) : (gen 0 g : Uh) • w = 0 := by
  rw [← (basis 0).sum_repr w, Fin.sum_univ_one, smul_comm, basis_apply, Fin.val_zero, Nat.cast_zero]
  cases g
  · rw [H_smul_vec]; simp
  · rw [E_smul_vec, vec_eq_zero 0 (0 - 1) (by omega), smul_zero, smul_zero]
  · rw [F_smul_vec, vec_eq_zero 0 (0 + 1) (by omega), smul_zero, smul_zero]

/-- Value: in `V_1` the operators `E` and `F` exchange the two basis vectors. -/
theorem E_F_smul_vec_one : (gen 0 .E : Uh) • vec 1 1 = vec 1 0 ∧
    (gen 0 .F : Uh) • vec 1 0 = vec 1 1 := by
  have h : balancedInt vUnit 1 = 1 := by simp [balancedInt]
  constructor
  · rw [E_smul_vec]
    simp [h]
  · rw [F_smul_vec]
    simp [h]

/-- Value: in `V_2` one has `E v_1 = (v + v⁻¹) v_0` and `F v_1 = (v + v⁻¹) v_2`. -/
theorem E_F_smul_vec_two :
    (gen 0 .E : Uh) • vec 2 1 = ((vUnit : ℚ⟦X⟧) + ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) • vec 2 0 ∧
      (gen 0 .F : Uh) • vec 2 1 = ((vUnit : ℚ⟦X⟧) + ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) • vec 2 2 := by
  have h : balancedInt vUnit 2 = (vUnit : ℚ⟦X⟧) + ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    rw [balancedInt, Int.sign_eq_one_of_pos two_pos]
    simp [Finset.sum_range_succ]
  constructor
  · rw [E_smul_vec, show ((2 : ℕ) : ℤ) - 1 + 1 = 2 by norm_num, sub_self, h]
  · rw [F_smul_vec, one_add_one_eq_two, h]

/-- Modulo `h` the representation `V_n` is that of `sl₂` with `E v_i = (n - i + 1) v_{i-1}` and
`F v_i = (i + 1) v_{i+1}`. -/
theorem exists_E_smul_vec_eq (n i : ℕ) (hi : i ≤ n) : ∃ x y : irrep n,
    (gen 0 .E : Uh) • vec n i = ((n - i + 1 : ℤ) : ℚ⟦X⟧) • vec n (i - 1) + (X : ℚ⟦X⟧) • x ∧
      (gen 0 .F : Uh) • vec n i = ((i + 1 : ℤ) : ℚ⟦X⟧) • vec n (i + 1) + (X : ℚ⟦X⟧) • y := by
  have h : ∀ m : ℕ, ∃ r : ℚ⟦X⟧, balancedInt vUnit m = ((m : ℤ) : ℚ⟦X⟧) + X * r := fun m => by
    have h0 : X ∣ balancedInt vUnit m - ((m : ℤ) : ℚ⟦X⟧) := by
      rw [X_dvd_iff, map_sub, constantCoeff_balancedInt_vUnit, Int.cast_natCast, map_natCast,
        sub_self]
    obtain ⟨r, hr⟩ := h0
    exact ⟨r, by rw [← hr]; ring⟩
  obtain ⟨r, hr⟩ := h (n - i + 1)
  obtain ⟨s, hs⟩ := h (i + 1)
  push_cast [hi] at hr hs
  refine ⟨r • vec n (i - 1), s • vec n (i + 1), ?_, ?_⟩
  · rw [E_smul_vec, hr, add_smul, mul_smul]
    push_cast
    rfl
  · rw [F_smul_vec, hs, add_smul, mul_smul]
    push_cast
    rfl

/-! ### The basis of the source -/

/-- The `q`-integer and the balanced one: `[k + 1]_q = v^k [k + 1]`. -/
theorem qInt_qUnit (k : ℕ) :
    qInt qUnit (k + 1) = (vUnit : ℚ⟦X⟧) ^ k * balancedInt vUnit (k + 1) := by
  rw [qInt, balancedInt, Int.sign_eq_one_of_pos (by omega), Int.cast_one, one_mul,
    show (-((k : ℤ) + 1)).toNat = 0 by omega, Finset.sum_range_zero, sub_zero,
    show ((k : ℤ) + 1).toNat = k + 1 by omega, show ((k : ℤ) + 1).natAbs = k + 1 by omega,
    Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, qUnit, ← zpow_natCast, ← zpow_natCast,
    ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 2
  push_cast
  omega

/-- The two quantum factorials: `[m]_q! = v^(m(m-1)/2) [m]!`. -/
theorem qFactorial_qUnit (m : ℕ) :
    qFactorial qUnit m = (vUnit : ℚ⟦X⟧) ^ m.choose 2 * balancedFactorial vUnit m := by
  induction m with
  | zero => simp [qFactorial, balancedFactorial]
  | succ m ih =>
    rw [qFactorial, Finset.prod_range_succ, ← qFactorial, ih, qInt_qUnit, balancedFactorial,
      balancedFactorial, Finset.prod_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right,
      pow_add]
    ring

/-- The constant coefficient of `[m]_q!` is not zero. -/
theorem constantCoeff_qFactorial_ne_zero (m : ℕ) : constantCoeff (qFactorial qUnit m) ≠ 0 := by
  rw [qFactorial_qUnit, map_mul, map_pow, constantCoeff_vUnit, one_pow, one_mul,
    constantCoeff_balancedFactorial]
  exact_mod_cast m.factorial_ne_zero

/-- Powers of `K` on the standard basis. -/
theorem K_pow_smul_vec (n m : ℕ) (i : ℤ) : (K 0 ^ m : Uh) • vec n i =
    ((vUnit ^ (m * (n - 2 * i) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • vec n i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_smul, K_smul_vec, smul_comm, ih, smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    ring

/-- The weight vectors `F̃^(i) v_0` of the source, in the standard basis. -/
theorem dividedFTilde_smul_vec (n i : ℕ) : (dividedFTilde 0 i : Uh) • vec n 0 =
    ((vUnit ^ (n * i - i.choose 2 : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • vec n i := by
  have h : qFactorial qUnit i * (qFactorial qUnit i)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (constantCoeff_qFactorial_ne_zero i)
  have h' : qFactorial qUnit i * ((vUnit ^ (n * i - i.choose 2 : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
      ((vUnit ^ (i * (n - 2 * 0) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * balancedFactorial vUnit i := by
    rw [qFactorial_qUnit, mul_right_comm, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast, ← zpow_add]
    congr 3
    ring
  rw [dividedFTilde, smul_assoc, mul_smul, K_pow_smul_vec, smul_comm (gen 0 .F ^ i : Uh),
    F_pow_smul_vec, smul_smul, smul_smul, mul_assoc, ← h', ← mul_assoc, mul_comm _ (qFactorial _ _),
    h, one_mul]

/-- The weight vectors of the library, `F̃^(i) v_0` for `0 ≤ i ≤ n`, in the standard basis. -/
theorem weightVector_eq (n i : ℕ) : (highestWeightVector n).weightVector i =
    ((vUnit ^ (n * i - i.choose 2 : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • vec n i := by
  rw [HighestWeightVector.weightVector]
  split_ifs with h
  · exact dividedFTilde_smul_vec n i
  · rw [vec_eq_zero n i (by omega), smul_zero]

/-- The weight vectors of negative index are zero. -/
theorem weightVector_of_neg (n : ℕ) (i : ℤ) (hi : i < 0) :
    (highestWeightVector n).weightVector i = 0 :=
  if_neg (by omega)

/-- The case `m = 1` of the formula (5.2) of the source. -/
theorem scaledE_smul_weightVector (n i : ℕ) (hi : i ≤ n) :
    (scaledE 0 : Uh) • (highestWeightVector n).weightVector i =
      qNum qUnit (n - i + 1) • (highestWeightVector n).weightVector (i - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hd : ((i + d : ℕ) : ℤ) - i + 1 = (d + 1 : ℕ) := by push_cast; ring
  rw [weightVector_eq, smul_comm, scaledE, smul_assoc, E_smul_vec, hd, smul_smul, smul_smul,
    mul_assoc, mul_comm (_ - _) (balancedInt _ _), balancedInt_natCast_mul_sub]
  rcases i with _ | i
  · rw [vec_eq_zero _ _ (by simp), weightVector_of_neg _ _ (by simp), smul_zero, smul_zero]
  · rw [Nat.cast_add_one i, add_sub_cancel_right, weightVector_eq, smul_smul]
    congr 1
    have e : vUnit ^ (((i + 1 + d : ℕ) : ℤ) * (i + 1) - (i + 1).choose 2) =
        vUnit ^ (d + 1) * vUnit ^ (((i + 1 + d : ℕ) : ℤ) * i - i.choose 2) := by
      rw [← zpow_natCast vUnit (d + 1), ← zpow_add, Nat.choose_succ_succ' i 1, Nat.choose_one_right]
      congr 1
      push_cast
      ring
    have h1 : (vUnit : ℚ⟦X⟧) ^ (d + 1) * ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ (d + 1) = 1 := by
      rw [← mul_pow, vUnit.mul_inv, one_pow]
    rw [e, Units.val_mul, qNum, zpow_natCast, qUnit, ← pow_mul, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, pow_mul, pow_two]
    linear_combination -((vUnit ^ (((i + 1 + d : ℕ) : ℤ) * i - i.choose 2) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * h1

/-- The formula (5.2) of the source: `e^m v_i = {n - i + m}_{q,m} v_{i-m}` for `e = (v - v⁻¹) E`
and the basis `v_i = F̃^(i) v_0`. -/
theorem scaledE_pow_smul_weightVector (n m i : ℕ) (hi : i ≤ n) :
    (scaledE 0 ^ m : Uh) • (highestWeightVector n).weightVector i =
      qFallingProd qUnit (n - i + m) m • (highestWeightVector n).weightVector (i - m) := by
  induction m generalizing i with
  | zero => simp [qFallingProd]
  | succ m ih =>
    rw [pow_succ, mul_smul, scaledE_smul_weightVector n i hi, smul_comm]
    rcases i with _ | i
    · rw [weightVector_of_neg _ _ (by simp), weightVector_of_neg _ _ (by omega), smul_zero,
        smul_zero, smul_zero]
    · have e1 : (n : ℤ) - (i + 1 : ℕ) + (m + 1 : ℕ) = n - i + m := by push_cast; ring
      have e2 : (n : ℤ) - (i + 1 : ℕ) + 1 = n - i + m - m := by push_cast; ring
      have e3 : ((i + 1 : ℕ) : ℤ) - (m + 1 : ℕ) = i - m := by push_cast; ring
      have e4 : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
      rw [e1, e2, e3, e4, ih i (by omega), smul_smul, qFallingProd, qFallingProd,
        Finset.prod_range_succ, mul_comm]

/-- The case `m = 1` of the formula (5.3) of the source. -/
theorem F_smul_weightVector (n i : ℕ) :
    (gen 0 .F : Uh) • (highestWeightVector n).weightVector i =
      (((vUnit ^ (-n : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * qInt qUnit (i + 1)) •
        (highestWeightVector n).weightVector (i + 1 : ℕ) := by
  rw [weightVector_eq, weightVector_eq, smul_comm, F_smul_vec, smul_smul, smul_smul, qInt_qUnit,
    Nat.cast_add_one i]
  congr 1
  have e : vUnit ^ ((n : ℤ) * i - i.choose 2) =
      vUnit ^ (-n : ℤ) * vUnit ^ i * vUnit ^ ((n : ℤ) * (i + 1) - (i + 1).choose 2) := by
    rw [← zpow_natCast vUnit i, ← zpow_add, ← zpow_add, Nat.choose_succ_succ' i 1,
      Nat.choose_one_right]
    congr 1
    push_cast
    ring
  rw [e, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]
  ring

/-- The `q`-integers as quotients: `[k + 1]_q (q - 1) = {k + 1}_q`. -/
theorem qInt_mul_sub_one (k : ℕ) :
    qInt qUnit (k + 1) * ((qUnit : ℚ⟦X⟧) - 1) = qNum qUnit (k + 1) := by
  rw [qInt, show (-((k : ℤ) + 1)).toNat = 0 by omega, Finset.sum_range_zero, sub_zero,
    show ((k : ℤ) + 1).toNat = k + 1 by omega, qNum, ← Nat.cast_add_one, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val]
  exact geom_sum_mul _ _

/-- The `q`-binomial coefficients as quotients of products of `q`-integers. -/
theorem qFactorial_mul_qBinomial_succ (i m : ℕ) :
    qFactorial qUnit (m + 1) * qBinomial qUnit (i + (m + 1) : ℕ) (m + 1) =
      qFactorial qUnit m * qBinomial qUnit (i + m : ℕ) m * qInt qUnit ((i + m : ℕ) + 1) := by
  have hq : (qUnit : ℚ⟦X⟧) - 1 ≠ 0 := fun h => by
    have h1 := congrArg (coeff 1) h
    rw [qUnit, Units.val_pow_eq_pow_val, UhRibbon.vUnit_pow, map_sub, coeff_rescale, coeff_exp,
      coeff_one] at h1
    norm_num at h1
  have h1 : ∀ m : ℕ, qFactorial qUnit m * ((qUnit : ℚ⟦X⟧) - 1) ^ m = qFallingProd qUnit m m := by
    intro m
    induction m with
    | zero => simp [qFactorial, qFallingProd]
    | succ m ih =>
      rw [qFactorial, Finset.prod_range_succ, ← qFactorial, Nat.cast_add_one m,
        qFallingProd_succ_succ, ← ih, ← qInt_mul_sub_one]
      ring
  have h2 : ∀ m : ℕ, qFactorial qUnit m * qBinomial qUnit (i + m : ℕ) m *
      ((qUnit : ℚ⟦X⟧) - 1) ^ m = qFallingProd qUnit (i + m : ℕ) m := fun m => by
    rw [qFallingProd_eq_qBinomialNat_mul, ← h1]
    show _ * qBinomialNat _ _ _ * _ = _
    ring
  refine mul_right_cancel₀ (pow_ne_zero (m + 1) hq) ?_
  rw [h2, ← Nat.add_assoc, Nat.cast_add_one (i + m), qFallingProd_succ_succ, ← h2,
    ← qInt_mul_sub_one]
  ring

/-- The formula (5.3) of the source: `F̃^(m) v_i = q^(-mi) [i + m choose m]_q v_{i+m}` for the basis
`v_i = F̃^(i) v_0`. -/
theorem dividedFTilde_smul_weightVector (n m i : ℕ) :
    (dividedFTilde 0 m : Uh) • (highestWeightVector n).weightVector i =
      (((qUnit ^ (-(m * i) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * qBinomial qUnit (i + m : ℕ) m) •
        (highestWeightVector n).weightVector (i + m : ℕ) := by
  have key : (gen 0 .F ^ m * K 0 ^ m : Uh) • (highestWeightVector n).weightVector i =
      (qFactorial qUnit m * (((qUnit ^ (-(m * i) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
        qBinomial qUnit (i + m : ℕ) m)) • (highestWeightVector n).weightVector (i + m : ℕ) := by
    induction m with
    | zero =>
      have h : qBinomial qUnit (i : ℤ) 0 = 1 := by cases i <;> rfl
      simp [qFactorial, h]
    | succ m ih =>
      have hK : (K 0 : Uh) • (highestWeightVector n).weightVector i =
          ((vUnit ^ (n - 2 * i : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) •
            (highestWeightVector n).weightVector i := by
        rw [weightVector_eq, smul_comm, K_smul_vec, smul_comm]
      have e : vUnit ^ (n - 2 * i : ℤ) * qUnit ^ (-(m * i) : ℤ) * vUnit ^ (-n : ℤ) =
          qUnit ^ (-((m + 1 : ℕ) * i) : ℤ) := by
        rw [qUnit, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
        congr 1
        push_cast
        ring
      rw [pow_succ', pow_succ, show gen 0 .F * gen 0 .F ^ m * (K 0 ^ m * K 0) =
          gen 0 .F * (gen 0 .F ^ m * K 0 ^ m * K 0 : Uh) by simp only [mul_assoc], mul_smul,
        mul_smul, hK, smul_comm _ (_ : ℚ⟦X⟧), ih, smul_comm _ (_ : ℚ⟦X⟧), smul_comm _ (_ : ℚ⟦X⟧),
        F_smul_weightVector, smul_smul, smul_smul, ← e, Nat.add_assoc]
      congr 1
      have h := qFactorial_mul_qBinomial_succ i m
      simp only [Units.val_mul]
      linear_combination -((vUnit ^ (n - 2 * i : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
        ((qUnit ^ (-(m * i) : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * ((vUnit ^ (-n : ℤ) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * h
  rw [dividedFTilde, smul_assoc, key, smul_smul, ← mul_assoc, mul_comm _ (qFactorial _ _),
    PowerSeries.mul_inv_cancel _ (constantCoeff_qFactorial_ne_zero m), one_mul]

end ComparisonTheorems.RepresentationRing.IrrepSanity

end
