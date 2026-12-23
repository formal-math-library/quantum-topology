import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.QuantumGroup.PBW

/-!
# The R-matrix and its inverse as sums of monomials

On finite-dimensional modules of type one at a transcendental parameter the R-matrix is the weight
scalar times the ordered product over the word of the q-exponentials of `E_β ⊗ F_β`. The inverse
of the q-exponential `∑ c_n z^n` of a nilpotent `z` is `∑ (-1)^n p^(-n(n-1)) c_n z^n`, so the
inverse R-matrix is the product of these in the reversed order, times the inverse scalar. Both are
finite sums of tensors of weight projections and monomials in divided powers of root vectors.

## Main statements

* `Canon.LusztigSpecialisation.exists_weightProjections`: the projections to the weight spaces.
* `Canon.LusztigSpecialisation.IsRMatrixAction.eq_sum`: the expansion of the R-matrix.
* `Canon.LusztigSpecialisation.IsRMatrixAction.eq_sum_of_mul_eq_one`: that of its inverse.
-/

noncomputable section

open TensorProduct

namespace Canon

lemma prod_reverse_ofFn_sum_eq {S ι : Type*} [Semiring S] [Fintype ι] :
    ∀ {n : ℕ} (f : Fin n → ι → S), (List.ofFn fun r => ∑ j, f r j).reverse.prod =
      ∑ m : Fin n → ι, (List.ofFn fun r => f r (m r)).reverse.prod
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      prod_reverse_ofFn_sum_eq, Finset.sum_mul_sum, Finset.sum_comm, ← Fintype.sum_prod_type',
      ← (Fin.consEquiv fun _ => ι).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [List.ofFn_succ]

lemma prod_ofFn_mul_prod_reverse_ofFn {S : Type*} [Monoid S] :
    ∀ {n : ℕ} (a b : Fin n → S), (∀ r, a r * b r = 1) →
      (List.ofFn a).prod * (List.ofFn b).reverse.prod = 1
  | 0, a, b, _ => by simp
  | n + 1, a, b, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.prod_cons, List.prod_append,
      List.prod_singleton, mul_assoc, ← mul_assoc (List.prod _),
      prod_ofFn_mul_prod_reverse_ofFn _ _ fun r => h r.succ, one_mul, h 0]

lemma list_prod_map_smul {K S ι : Type*} [CommSemiring K] [Semiring S] [Algebra K S] (c : ι → K)
    (a : ι → S) : ∀ L : List ι, (L.map fun r => c r • a r).prod = (L.map c).prod • (L.map a).prod
  | [] => by simp
  | r :: L => by simp [list_prod_map_smul c a L, smul_smul, mul_comm (c r)]

lemma prod_reverse_ofFn_smul {K S : Type*} [CommSemiring K] [Semiring S] [Algebra K S] {n : ℕ}
    (c : Fin n → K) (a : Fin n → S) :
    (List.ofFn fun r => c r • a r).reverse.prod = (∏ r, c r) • (List.ofFn a).reverse.prod := by
  simp only [List.ofFn_eq_map, ← List.map_reverse, list_prod_map_smul]
  rw [List.map_reverse (f := c), List.prod_reverse, Fin.prod_univ_def]

lemma prod_map_tensorMap {K V W ι : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (a : ι → Module.End K V) (b : ι → Module.End K W) :
    ∀ L : List ι, (L.map fun r => TensorProduct.map (a r) (b r)).prod =
      TensorProduct.map (L.map a).prod (L.map b).prod
  | [] => by simp
  | r :: L => by simp [prod_map_tensorMap a b L, TensorProduct.map_mul]

namespace QuantumGroup

/-- The sum `∑ (-1)^n p^(-n(n-1)) c_n z^n` inverts the q-exponential of a nilpotent `z`. -/
lemma inverse_mul_qExponential {k A : Type*} [Field k] [Ring A] [Algebra k A] {p : kˣ}
    (hp : ∀ n, qFactorial p n ≠ (0 : k)) {z : A} {M : ℕ} (hz : z ^ M = 0) :
    (∑ n ∈ Finset.range M, ((-1 : k) ^ n * ((p ^ (-((n : ℤ) * ((n : ℤ) - 1))) : kˣ) : k) *
        quasiRCoefficient p n) • z ^ n) *
      ∑ n ∈ Finset.range M, quasiRCoefficient p n • z ^ n = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · rw [Finset.range_zero, Finset.sum_empty, zero_mul, ← hz, pow_zero]
  set c := quasiRCoefficient p with hc
  set c' : ℕ → k := fun n => (-1 : k) ^ n * ((p ^ (-((n : ℤ) * ((n : ℤ) - 1))) : kˣ) : k) * c n
    with hc'
  have h1 : ∀ N, ∑ a ∈ Finset.range (N + 1), c' a * c (N - a) = if N = 0 then 1 else 0 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hc', hc, quasiRCoefficient, qFactorial_zero]
    rw [if_neg hN.ne', ← mul_zero (c N), ← sum_neg_one_pow_mul_qBinom p hN, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
    have he : p ^ (-((a : ℤ) * ((a : ℤ) - 1))) =
        p ^ (-((a : ℤ) * (((a + b : ℕ) : ℤ) - 1))) * p ^ (a * b) := by
      rw [← zpow_natCast p (a * b), ← zpow_add]
      congr 1
      push_cast
      ring
    simp only [hc', Nat.add_sub_cancel_left]
    rw [he, Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination (-((-1 : k) ^ a *
      ((p ^ (-((a : ℤ) * (((a + b : ℕ) : ℤ) - 1))) : kˣ) : k))) *
        quasiRCoefficient_add p hp a b
  rw [Finset.sum_mul_sum]
  calc _ = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range (M - a), (c' a * c b) • z ^ (a + b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le M a)) fun b hb hb' => ?_]
        · exact Finset.sum_congr rfl fun b _ => by rw [smul_mul_smul_comm, pow_add]
        · rw [smul_mul_smul_comm, ← pow_add, pow_eq_zero_of_le ?_ hz, smul_zero]
          simp only [Finset.mem_range, not_lt] at hb hb'
          omega
    _ = ∑ N ∈ Finset.range M, (∑ a ∈ Finset.range (N + 1), c' a * c (N - a)) • z ^ N := by
        rw [← Finset.sum_range_diag_flip M fun a b => (c' a * c b) • z ^ (a + b)]
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
    _ = 1 := by simp [h1, ite_smul, hpos]

end QuantumGroup

namespace LusztigSpecialisation

open QuantumGroup

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I} (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
  {W : Type*} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W]

omit [Fintype I] in
include hζ in
/-- The projections to the weight spaces, and a finite set holding every weight. -/
theorem exists_weightProjections (hV : IsTypeOne D ζ V) :
    ∃ (pr : (I → ℤ) → Module.End k V) (S : Finset (I → ℤ)),
      (∀ μ, ∀ v ∈ weightSpace D ζ V μ, pr μ v = v) ∧
        (∀ μ ν, μ ≠ ν → ∀ v ∈ weightSpace D ζ V ν, pr μ v = 0) ∧
          (∀ ν, weightSpace D ζ V ν ≠ ⊥ → ν ∈ S) ∧ ∀ μ ∉ S, pr μ = 0 := by
  classical
  obtain ⟨s, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  have key : ∀ ν, ∀ v ∈ weightSpace D ζ V ν, ∀ a, b.repr v a ≠ 0 → wt a = ν := fun ν v hv _ ha =>
    eq_of_repr_ne_zero hζ b hb (mem_weightSpace.1 hv).1 ha
  refine ⟨fun μ => b.constr k fun a => if wt a = μ then b a else 0, Finset.univ.image wt,
    fun μ v hv => ?_, fun μ ν hne v hv => ?_, fun ν hν => ?_, fun μ hμ => b.ext fun a => ?_⟩
  · simp only [Module.Basis.constr_apply_fintype]
    conv_rhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases eq_or_ne (b.repr v a) 0 with h | h <;>
      simp_all [Module.Basis.equivFun_apply, key μ v hv a]
  · simp only [Module.Basis.constr_apply_fintype]
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases eq_or_ne (b.repr v a) 0 with h | h
    · simp [Module.Basis.equivFun_apply, h]
    · simp [key ν v hv a h, hne.symm]
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
    obtain ⟨a, ha⟩ : ∃ a, b.repr v a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (b.repr.injective (by ext a; simp [hall a]))
    exact Finset.mem_image.2 ⟨a, Finset.mem_univ a, key ν v hv a ha⟩
  · rw [b.constr_basis, LinearMap.zero_apply, if_neg]
    exact fun h => hμ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩)

omit [Fintype I] [FiniteDimensional k V] in
lemma genericAction_rMatrixMonomialE (m : Fin word.length → ℕ) :
    genericAction D hζ V (rMatrixMonomialE D.rootLattice qVar word m) =
      (∏ r, (qFactorial (ζ ^ D.d (word.get r)) (m r))⁻¹) •
        (List.ofFn fun r =>
          genericAction D hζ V (rootVectorE D.rootLattice qVar word r) ^ m r).prod := by
  rw [rMatrixMonomialE, genericAction_prod_ofFn_smul]
  simp only [map_inv₀, map_qFactorial_qVar]

omit [Fintype I] [FiniteDimensional k V] in
lemma genericAction_rMatrixMonomialF (m : Fin word.length → ℕ) :
    genericAction D hζ V (rMatrixMonomialF D.rootLattice qVar word m) =
      (∏ r, (qFactorial (ζ ^ D.d (word.get r)) (m r))⁻¹) •
        (List.ofFn fun r =>
          genericAction D hζ V (rootVectorF D.rootLattice qVar word r) ^ m r).prod := by
  rw [rMatrixMonomialF, genericAction_prod_ofFn_smul]
  simp only [map_inv₀, map_qFactorial_qVar]

omit [Fintype I] [FiniteDimensional k V] in
lemma genericAction_prod_reverse_ofFn_smul {n : ℕ} (c : Fin n → RatFunc ℚ)
    (x : Fin n → GenericQuantumGroup D) (m : Fin n → ℕ) :
    genericAction D hζ V (List.ofFn fun r => c r • x r ^ m r).reverse.prod =
      (∏ r, ratHom hζ (c r)) •
        (List.ofFn fun r => genericAction D hζ V (x r) ^ m r).reverse.prod := by
  rw [map_list_prod, List.map_reverse, List.map_ofFn, ← prod_reverse_ofFn_smul]
  congr 3
  ext1 r
  simp [genericAction_smul, map_pow]

omit [Fintype I] [FiniteDimensional k V] in
lemma genericAction_pbwDividedE (m : Fin word.length → ℕ) :
    genericAction D hζ V (pbwDividedE D.rootLattice qVar word m) =
      (∏ r, (qFactorial (ζ ^ D.d (word.get r)) (m r))⁻¹) •
        (List.ofFn fun r =>
          genericAction D hζ V (rootVectorE D.rootLattice qVar word r) ^ m r).reverse.prod := by
  rw [pbwDividedE, genericAction_prod_reverse_ofFn_smul]
  simp only [map_inv₀, map_qFactorial_qVar]

omit [Fintype I] [FiniteDimensional k V] in
lemma genericAction_pbwDividedF (m : Fin word.length → ℕ) :
    genericAction D hζ V (pbwDividedF D.rootLattice qVar word m) =
      (∏ r, (qFactorial (ζ ^ D.d (word.get r)) (m r))⁻¹) •
        (List.ofFn fun r =>
          genericAction D hζ V (rootVectorF D.rootLattice qVar word r) ^ m r).reverse.prod := by
  rw [pbwDividedF, genericAction_prod_reverse_ofFn_smul]
  simp only [map_inv₀, map_qFactorial_qVar]

omit [Fintype I] in
include hζ in
lemma qFactorial_zeta_pow_ne_zero (i : I) (n : ℕ) : qFactorial (ζ ^ D.d i) n ≠ (0 : k) := by
  rw [← map_qFactorial_qVar hζ]
  exact (map_ne_zero _).2 (qFactorial_ne_zero (parameterIsGeneric_qVar _) _)

section Expansion

variable {R : V ⊗[k] W →ₗ[k] V ⊗[k] W} {M : ℕ}
  {pr : (I → ℤ) → Module.End k V} {pr' : (I → ℤ) → Module.End k W} {S T : Finset (I → ℤ)}
  (hid : ∀ μ, ∀ v ∈ weightSpace D ζ V μ, pr μ v = v)
  (hzero : ∀ μ ν, μ ≠ ν → ∀ v ∈ weightSpace D ζ V ν, pr μ v = 0)
  (hS : ∀ ν, weightSpace D ζ V ν ≠ ⊥ → ν ∈ S)
  (hid' : ∀ μ, ∀ w ∈ weightSpace D ζ W μ, pr' μ w = w)
  (hzero' : ∀ μ ν, μ ≠ ν → ∀ w ∈ weightSpace D ζ W ν, pr' μ w = 0)
  (hT : ∀ ν, weightSpace D ζ W ν ≠ ⊥ → ν ∈ T)
  (hM : ∀ r, genericAction D hζ V (rootVectorE D.rootLattice qVar word r) ^ M = 0)

omit [Fintype I] [FiniteDimensional k V] [FiniteDimensional k W] in
include hid hzero hS hid' hzero' hT in
lemma sum_smul_map_weightProjection_tmul (f : (I → ℤ) → (I → ℤ) → k) {μ ν : I → ℤ} {v : V} {w : W}
    (hv : v ∈ weightSpace D ζ V μ) (hw : w ∈ weightSpace D ζ W ν) :
    (∑ a ∈ S, ∑ b ∈ T, f a b • TensorProduct.map (pr a) (pr' b)) (v ⊗ₜ w) = f μ ν • (v ⊗ₜ w) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hμ : μ ∈ S := hS μ fun e => hv0 (by rwa [e, Submodule.mem_bot] at hv)
  have hν : ν ∈ T := hT ν fun e => hw0 (by rwa [e, Submodule.mem_bot] at hw)
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul]
  rw [Finset.sum_eq_single_of_mem μ hμ fun a _ ha => Finset.sum_eq_zero fun b _ => by
      rw [hzero a μ ha v hv, zero_tmul, smul_zero],
    Finset.sum_eq_single_of_mem ν hν fun b _ hb => by
      rw [hzero' b ν hb w hw, tmul_zero, smul_zero],
    hid μ v hv, hid' ν w hw]

include hid hzero hS hid' hzero' hT hM in
/-- The R-matrix is the weight scalar after the sum of monomials. -/
lemma IsRMatrixAction.eq_weightScalar_mul (hD : D.IsFiniteType)
    (h : IsRMatrixAction D ζ s word V W R) :
    R = (∑ μ ∈ S, ∑ ν ∈ T, ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) •
        TensorProduct.map (pr μ) (pr' ν)) *
      ∑ m : Fin word.length → Fin M, rMatrixCoefficient D ζ word (fun r => m r) •
        TensorProduct.map
          (genericAction D hζ V (rMatrixMonomialE D.rootLattice qVar word fun r => m r))
          (genericAction D hζ W (rMatrixMonomialF D.rootLattice qVar word fun r => m r)) := by
  obtain ⟨-, hword, hV, hW, hR⟩ := h
  obtain ⟨_, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  obtain ⟨_, _, b', wt', hb'⟩ := exists_weightBasis D ζ W hW
  refine (b.tensorProduct b').ext fun ⟨a, c⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, (hR _ _ _ (hb a) _ (hb' c)).2, Finset.mul_sum,
    LinearMap.sum_apply]
  have hsupp : Function.support
      (fun m => rMatrixTerm D ζ s word V W m (wt a) (wt' c) (b a) (b' c)) ⊆
        Set.range fun (m : Fin word.length → Fin M) r => (m r : ℕ) := by
    intro m hm
    by_contra hout
    have hex : ∃ r, M ≤ m r := by
      by_contra hall
      push Not at hall
      exact hout ⟨fun r => ⟨m r, hall r⟩, rfl⟩
    obtain ⟨r, hr⟩ := hex
    refine hm ?_
    show rMatrixTerm D ζ s word V W m _ _ _ _ = 0
    rw [rMatrixTerm, ← genericAction_coe hζ (formMonomialE D word m) (b a), coe_formMonomialE,
      genericAction_rMatrixMonomialE,
      List.prod_eq_zero (List.mem_ofFn.2 ⟨r, (pow_eq_zero_of_le hr (hM r) : _)⟩), smul_zero,
      LinearMap.zero_apply, zero_tmul, smul_zero]
  have hinj : Function.Injective fun (m : Fin word.length → Fin M) r => (m r : ℕ) :=
    fun a b e => funext fun r => Fin.ext (congrFun e r)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.map ⟨_, hinj⟩) (by
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]; exact hsupp), Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Module.End.mul_apply, LinearMap.smul_apply, TensorProduct.map_tmul, map_smul,
    sum_smul_map_weightProjection_tmul hid hzero hS hid' hzero' hT _
      (rMatrixMonomialE_apply_mem hζ hD hword.1 hV _ (hb a))
      (rMatrixMonomialF_apply_mem hζ hD hword.1 hW _ (hb' c)), smul_smul]
  simp only [Function.Embedding.coeFn_mk, rMatrixTerm, ← genericAction_coe hζ, coe_formMonomialE,
    coe_formMonomialF]

omit [Fintype I] [FiniteDimensional k V] [FiniteDimensional k W] in
lemma sum_smul_map_rMatrixMonomial_eq_prod :
    (∑ m : Fin word.length → Fin M, rMatrixCoefficient D ζ word (fun r => m r) •
        TensorProduct.map
          (genericAction D hζ V (rMatrixMonomialE D.rootLattice qVar word fun r => m r))
          (genericAction D hζ W (rMatrixMonomialF D.rootLattice qVar word fun r => m r))) =
      (List.ofFn fun r => ∑ n ∈ Finset.range M, quasiRCoefficient (ζ ^ D.d (word.get r)) n •
        TensorProduct.map (genericAction D hζ V (rootVectorE D.rootLattice qVar word r))
          (genericAction D hζ W (rootVectorF D.rootLattice qVar word r)) ^ n).prod := by
  simp only [Finset.sum_range, TensorProduct.map_pow]
  rw [prod_ofFn_sum_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_ofFn_smul, List.ofFn_eq_map (f := fun r => TensorProduct.map _ _), prod_map_tensorMap,
    ← List.ofFn_eq_map, ← List.ofFn_eq_map, genericAction_rMatrixMonomialE,
    genericAction_rMatrixMonomialF, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    smul_smul, smul_smul]
  congr 1
  rw [rMatrixCoefficient, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have := qFactorial_zeta_pow_ne_zero (D := D) hζ (word.get r) (m r)
  rw [quasiRCoefficient]
  field_simp

omit [Fintype I] [FiniteDimensional k V] [FiniteDimensional k W] in
lemma sum_smul_map_pbwDivided_eq_prod :
    (∑ m : Fin word.length → Fin M, (rMatrixCoefficient D ζ word (fun r => m r) *
          (∏ r, (-1 : k) ^ (m r : ℕ) *
            (((ζ ^ D.d (word.get r)) ^ (-((m r : ℤ) * ((m r : ℤ) - 1))) : kˣ) : k))) •
        TensorProduct.map
          (genericAction D hζ V (pbwDividedE D.rootLattice qVar word fun r => m r))
          (genericAction D hζ W (pbwDividedF D.rootLattice qVar word fun r => m r))) =
      (List.ofFn fun r => ∑ n ∈ Finset.range M, ((-1 : k) ^ n *
          (((ζ ^ D.d (word.get r)) ^ (-((n : ℤ) * ((n : ℤ) - 1))) : kˣ) : k) *
            quasiRCoefficient (ζ ^ D.d (word.get r)) n) •
        TensorProduct.map (genericAction D hζ V (rootVectorE D.rootLattice qVar word r))
          (genericAction D hζ W (rootVectorF D.rootLattice qVar word r)) ^ n).reverse.prod := by
  simp only [Finset.sum_range, TensorProduct.map_pow]
  rw [prod_reverse_ofFn_sum_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_reverse_ofFn_smul, List.ofFn_eq_map (f := fun r => TensorProduct.map _ _),
    ← List.map_reverse, prod_map_tensorMap, List.map_reverse, List.map_reverse,
    ← List.ofFn_eq_map, ← List.ofFn_eq_map, genericAction_pbwDividedE,
    genericAction_pbwDividedF, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    smul_smul, smul_smul]
  congr 1
  rw [rMatrixCoefficient, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have := qFactorial_zeta_pow_ne_zero (D := D) hζ (word.get r) (m r)
  rw [quasiRCoefficient]
  field_simp

include hid hzero hS hid' hzero' hT hM in
/-- The R-matrix as a sum of weight projections after monomials. -/
theorem IsRMatrixAction.eq_sum (hD : D.IsFiniteType) (h : IsRMatrixAction D ζ s word V W R) :
    R = ∑ m : Fin word.length → Fin M, ∑ μ ∈ S, ∑ ν ∈ T,
      (rMatrixCoefficient D ζ word (fun r => m r) *
          ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k)) •
        TensorProduct.map
          (pr μ * genericAction D hζ V (rMatrixMonomialE D.rootLattice qVar word fun r => m r))
          (pr' ν *
            genericAction D hζ W (rMatrixMonomialF D.rootLattice qVar word fun r => m r)) := by
  refine (h.eq_weightScalar_mul hζ hid hzero hS hid' hzero' hT hM hD).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_mul_smul_comm, ← TensorProduct.map_mul, mul_comm (rMatrixCoefficient D ζ word _)]

include hid hzero hS hid' hzero' hT hM in
/-- A left inverse of the R-matrix is a right inverse, the sum of monomials in the reversed order
after weight projections. -/
theorem IsRMatrixAction.eq_sum_of_mul_eq_one (hD : D.IsFiniteType)
    (h : IsRMatrixAction D ζ s word V W R) {R' : V ⊗[k] W →ₗ[k] V ⊗[k] W}
    (hR' : R' ∘ₗ R = LinearMap.id) :
    R' = ∑ m : Fin word.length → Fin M, ∑ μ ∈ S, ∑ ν ∈ T,
      (rMatrixCoefficient D ζ word (fun r => m r) *
          (∏ r, (-1 : k) ^ (m r : ℕ) *
            (((ζ ^ D.d (word.get r)) ^ (-((m r : ℤ) * ((m r : ℤ) - 1))) : kˣ) : k)) *
          ((s ^ (-(D.symmetriserGcd * D.weightExponent μ ν)) : kˣ) : k)) •
        TensorProduct.map
          (genericAction D hζ V (pbwDividedE D.rootLattice qVar word fun r => m r) * pr μ)
          (genericAction D hζ W (pbwDividedF D.rootLattice qVar word fun r => m r) *
            pr' ν) ∧
      R ∘ₗ R' = LinearMap.id := by
  obtain ⟨-, -, hV, hW, -⟩ := id h
  obtain ⟨_, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  obtain ⟨_, _, b', wt', hb'⟩ := exists_weightBasis D ζ W hW
  set P := fun e : ℤ → ℤ => ∑ μ ∈ S, ∑ ν ∈ T,
    ((s ^ e (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k) •
      TensorProduct.map (pr μ) (pr' ν) with hP
  set Θ' := ∑ m : Fin word.length → Fin M, (rMatrixCoefficient D ζ word (fun r => m r) *
        (∏ r, (-1 : k) ^ (m r : ℕ) *
          (((ζ ^ D.d (word.get r)) ^ (-((m r : ℤ) * ((m r : ℤ) - 1))) : kˣ) : k))) •
      TensorProduct.map
        (genericAction D hζ V (pbwDividedE D.rootLattice qVar word fun r => m r))
        (genericAction D hζ W (pbwDividedF D.rootLattice qVar word fun r => m r)) with hΘ'
  have hPP : P id * P Neg.neg = 1 := by
    refine (b.tensorProduct b').ext fun ⟨a, c⟩ => ?_
    rw [Module.Basis.tensorProduct_apply, Module.End.mul_apply, hP,
      sum_smul_map_weightProjection_tmul hid hzero hS hid' hzero' hT _ (hb a) (hb' c), map_smul,
      sum_smul_map_weightProjection_tmul hid hzero hS hid' hzero' hT _ (hb a) (hb' c), smul_smul,
      ← Units.val_mul, ← zpow_add, id_eq, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
      Module.End.one_apply]
  have hRR' : R * (Θ' * P Neg.neg) = 1 := by
    rw [h.eq_weightScalar_mul hζ hid hzero hS hid' hzero' hT hM hD, hΘ',
      sum_smul_map_rMatrixMonomial_eq_prod, sum_smul_map_pbwDivided_eq_prod, mul_assoc,
      ← mul_assoc (List.prod _), prod_ofFn_mul_prod_reverse_ofFn, one_mul]
    · exact hPP
    · intro r
      refine mul_eq_one_comm.1 (inverse_mul_qExponential
        (qFactorial_zeta_pow_ne_zero (D := D) hζ (word.get r)) ?_)
      rw [TensorProduct.map_pow, hM r, TensorProduct.map_zero_left]
  have e : R' = Θ' * P Neg.neg := left_inv_eq_right_inv (show R' * R = 1 from hR') hRR'
  refine ⟨e.trans ?_, e ▸ hRR'⟩
  rw [hΘ', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [smul_mul_smul_comm, ← TensorProduct.map_mul]

end Expansion

end LusztigSpecialisation

end Canon

end
