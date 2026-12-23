import Canon.Lemmas.Links3.QuantumGroup.IntegralSl2Module
import Canon.Published3.QuantumGroup.IntegralSl2Module
import Canon.Published3.QuantumGroup.WeightRep

/-!
# Tests for the weight modules of the integral form of quantum `sl₂`

* The Weyl module of highest weight `n` is an example, at every unit of every commutative ring.
* Every object of the category `Rep_q(SL₂)` is one.
* Over a field, at a parameter that is not a root of unity, they are the weight representations of
  quantum `sl₂`: the divided powers are determined by `E^(1)` and `F^(1)`.
* The formula for `F^(a) E^(b)`, and the value of `E^(a) F^(a)` on a highest weight vector.
* A nonzero module does not have the single weight `1`.
-/

namespace Published3.QuantumGroup

universe u

open _root_.QuantumGroup

/-- The Weyl module of highest weight `n`: the basis vector `e_j` has the weight `n - 2 j`,
`E^(a) e_j = [n - j + a choose a] e_(j - a)` and `F^(a) e_j = [j + a choose a] e_(j + a)`. -/
theorem exists_integralSl2Module_weyl {k : Type u} [CommRing k] (q : kˣ) (n : ℕ) :
    ∃ M : IntegralSl2Module q (Fin (n + 1) → k),
      (∀ j : Fin (n + 1), Pi.single j 1 ∈ M.weight (n - 2 * (j : ℕ))) ∧
      (∀ (a : ℕ) (i j : Fin (n + 1)), M.E a (Pi.single j 1) i =
        if (i : ℕ) + a = j then qBinomial q (n - i) a else 0) ∧
      ∀ (a : ℕ) (i j : Fin (n + 1)), M.F a (Pi.single j 1) i =
        if (i : ℕ) = j + a then qBinomial q i a else 0 := by
  refine ⟨.ofLusztigRep (.weyl ReductiveDatum.sl2 k q (n : ℤ) n rfl), fun j => ?_, fun a i j => ?_,
    fun a i j => ?_⟩
  · have h := ReductiveDatum.sl2.single_mem_weylDegree k (n : ℤ) n j 1
    have e : (n : ℤ) - (j : ℕ) • ReductiveDatum.sl2.root default = n - 2 * (j : ℕ) := by
      change (n : ℤ) - (j : ℕ) • (2 : ℤ) = _
      rw [nsmul_eq_mul, mul_comm]
    rwa [e] at h
  · refine (ReductiveDatum.sl2.weylRep_E_single k q (n : ℤ) n rfl 0 a i j).trans ?_
    exact congrArg (fun p => if (i : ℕ) + a = j then qBinomial p (n - i) a else 0) (pow_one q)
  · refine (ReductiveDatum.sl2.weylRep_F_single k q (n : ℤ) n rfl 0 a i j).trans ?_
    exact congrArg (fun p => if (i : ℕ) = j + a then qBinomial p i a else 0) (pow_one q)

/-- An object of `Rep_q(SL₂)` is a weight module of the integral form, with the same weight spaces
and the same divided powers. -/
theorem exists_integralSl2Module_lusztigRep {k : Type u} [CommRing k] {q : kˣ}
    (M : LusztigRep ReductiveDatum.sl2 k q) : ∃ N : IntegralSl2Module q M.V,
      N.weight = M.weight ∧
      (∀ a, N.E a = M.ρ (RestrictedUq.E ReductiveDatum.sl2.latticeDatum k q 0 a)) ∧
      ∀ a, N.F a = M.ρ (RestrictedUq.F ReductiveDatum.sl2.latticeDatum k q 0 a) :=
  ⟨.ofLusztigRep M, rfl, fun _ => rfl, fun _ => rfl⟩

section WeightRep

/-- The operators `E^(1)` and `F^(1)` make a weight module of the integral form a weight
representation of quantum `sl₂`. -/
theorem exists_weightRep_integralSl2Module {k V : Type u} [CommRing k] {q : kˣ} [AddCommGroup V]
    [Module k V] (M : IntegralSl2Module q V) :
    ∃ (N : WeightRep ReductiveDatum.sl2.coroot_root k q) (e : N.V ≃ₗ[k] V),
      (∀ n, (N.weight n).map e.toLinearMap = M.weight n) ∧
      (∀ v, e (N.E 0 v) = M.E 1 (e v)) ∧ ∀ v, e (N.F 0 v) = M.F 1 (e v) :=
  ⟨{ V := V
     weight := M.weight
     iSupIndep_weight := M.iSupIndep_weight
     iSup_weight := M.iSup_weight
     E := fun _ => M.E 1
     F := fun _ => M.F 1
     E_mem := fun _ n v hv => M.E_mem 1 n v hv
     F_mem := fun _ n v hv => M.F_mem 1 n v hv
     lie_self := fun i n v hv => by
       rw [M.E_one_F_one hv]
       exact congrArg (fun p => qInt p n • v) (pow_one q).symm
     lie_of_ne := fun i j h => absurd (Subsingleton.elim i j) h
     serre_E := fun i j h => absurd (Subsingleton.elim i j) h
     serre_F := fun i j h => absurd (Subsingleton.elim i j) h }, LinearEquiv.refl k V,
    fun _ => Submodule.map_id _, fun _ => rfl, fun _ => rfl⟩

/-- Over a field, at a parameter that is not a root of unity, a weight representation of quantum
`sl₂` is a weight module of the integral form in exactly one way. -/
theorem existsUnique_integralSl2Module_weightRep {K : Type u} [Field K] {p : Kˣ}
    (hp : ∀ n : ℤ, p ^ n = 1 → n = 0) (N : WeightRep ReductiveDatum.sl2.coroot_root K p) :
    ∃! M : IntegralSl2Module p N.V, M.weight = N.weight ∧ M.E 1 = N.E 0 ∧ M.F 1 = N.F 0 := by
  refine ⟨.ofPair hp N.iSupIndep_weight N.iSup_weight (N.E_mem 0) (N.F_mem 0) fun n v hv => ?_,
    ⟨rfl, dividedPower_one _ _, dividedPower_one _ _⟩, fun M hM => ?_⟩
  · rw [N.lie_self 0 n v hv]
    exact congrArg (fun r => qInt r n • v) (pow_one p)
  · have hE : M.E = dividedPowerB p (N.E 0) := funext fun a =>
      eq_dividedPower_of_qFactorial_smul_eq p _ (qFactorial_ne_zero p hp a).isUnit
        (by rw [← M.E_one_pow, hM.2.1])
    have hF : M.F = dividedPowerB p (N.F 0) := funext fun a =>
      eq_dividedPower_of_qFactorial_smul_eq p _ (qFactorial_ne_zero p hp a).isUnit
        (by rw [← M.F_one_pow, hM.2.2])
    obtain ⟨w, _, _, E, F, _, _, _, _, _, _, _⟩ := M
    obtain rfl : w = N.weight := hM.1
    obtain rfl : E = _ := hE
    obtain rfl : F = _ := hF
    rfl

end WeightRep

section Values

variable {k V : Type*} [CommRing k] {q : kˣ} [AddCommGroup V] [Module k V]
  (M : IntegralSl2Module q V)

/-- The products of the divided powers in the other order. -/
theorem integralSl2Module_F_E (a b : ℕ) {n : ℤ} {v : V} (hv : v ∈ M.weight n) :
    M.F a (M.E b v) = ∑ j ∈ Finset.range (min a b + 1),
      qBinomialInt q (a - b - n) j • M.E (b - j) (M.F (a - j) v) :=
  M.F_E a b hv

/-- On a vector of weight `n` that the divided powers of `E` kill, `E^(a) F^(a)` is the binomial
coefficient `[n choose a]`. -/
theorem integralSl2Module_E_F_highestWeight {n : ℤ} {v : V} (hv : v ∈ M.weight n)
    (hE : ∀ a, a ≠ 0 → M.E a v = 0) (a : ℕ) :
    M.E a (M.F a v) = qBinomialInt q n a • v := by
  rw [M.E_F a a n v hv, min_self, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, sub_self,
    zero_add, Nat.sub_self, M.E_zero, M.F_zero, Module.End.one_apply, Module.End.one_apply]
  intro j hj
  rw [hE (a - j) (by have := Finset.mem_range.1 hj; omega), map_zero, smul_zero]

/-- The weights of a nonzero module are not all equal to `1`. -/
theorem integralSl2Module_weight_one_ne_top [Nontrivial V] : M.weight 1 ≠ ⊤ := by
  intro h
  have h0 (n : ℤ) (hn : n ≠ 1) : M.weight n = ⊥ := by
    have := M.iSupIndep_weight.pairwiseDisjoint hn
    rwa [Function.onFun, h, disjoint_top] at this
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv1 : v ∈ M.weight 1 := h ▸ Submodule.mem_top
  have hE : M.E 1 v = 0 := by
    have := M.E_mem 1 1 v hv1
    rwa [h0 _ (by norm_num), Submodule.mem_bot] at this
  have hF : M.F 1 v = 0 := by
    have := M.F_mem 1 1 v hv1
    rwa [h0 _ (by norm_num), Submodule.mem_bot] at this
  have := M.E_one_F_one hv1
  rw [hE, hF, map_zero, map_zero, sub_zero, qInt_one, one_smul] at this
  exact hv this.symm

end Values

end Published3.QuantumGroup
