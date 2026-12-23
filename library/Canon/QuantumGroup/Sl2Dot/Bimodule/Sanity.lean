/-
Tests for the idempotents, the two actions and the integral form of the idempotented form of
quantum `sl₂`.
-/
import Canon.QuantumGroup.Sl2Dot.Bimodule
import Canon.QuantumGroup.Sl2Dot.Sanity
import Canon.QuantumGroup.IdempotentedSl2.Sanity

/-!
# Tests for the structure of `U̇(sl₂)`

The four components of `QuantumGroup.Sl2Dot.idempotentedForm` are written `idempotentedForm.1`
(the idempotents), `idempotentedForm.2.1` (the left action), `idempotentedForm.2.2.1` (the right
action) and `idempotentedForm.2.2.2` (the integral form).

* Idempotents: `1_n` is the generator `1_n` of `Uext`; `1_n 1_m = δ_{n,m} 1_n`; no `1_n` is zero
  and distinct weights give distinct idempotents; `1_n` acts as a unit on no more than `1_n U̇`:
  `U̇` has no unit, and every element is the sum of its components `1_m x 1_n`, in one way only.
* Actions: they are multiplication in `Uext`, they commute with each other, and they are
  compatible with the product of `U̇`; `K 1_n = 1_n K = q^n 1_n`, `E 1_n = 1_{n+2} E`,
  `F 1_n = 1_{n-2} F` and `(E F - F E) 1_n = [n] 1_n`; an element of weight `d` sends
  `1_m U̇` to `1_{m+d} U̇` on the left and `U̇ 1_n` to `U̇ 1_{n-d}` on the right; `E 1_n` is not
  zero and differs from `1_n E`; `1_n` acts as the projection `x ↦ 1_n x`.
* The quantum group: with `U = QuantumGroup.GenericSlTwo ℚ` acting through its homomorphism to
  `Uext`, the map `x ↦ 1_m x 1_n` from `U` has kernel `(K - q^m) U + U (K - q^n)` and image
  `1_m U̇ 1_n`, and `(1_m x 1_n) (1_n y 1_l) = 1_m x y 1_l` for `x` of weight `m - n`, while
  products with different middle weights vanish.
* Integral form: it contains `1_n`, `K 1_n`, `E^(a) 1_n` and `F^(a) 1_n`, it is stable under
  multiplication by `q` and `q⁻¹` and under the product, `E^(a) 1_n = 1_{n+2a} E^(a)` there, and
  `c 1_0` lies in it exactly when `c` is in `ℤ[q, q⁻¹]`: `(1 / 2) 1_0` and `(1 / [2]) 1_0` do
  not, while `E² / [2] · 1_n` does.
* Link: the ring `QuantumGroup.Udot.Sl2`, the direct sum of the weight spaces of the idempotented
  quantum group of the root datum of `sl₂`, is isomorphic to `U̇`, compatibly with `1_n`, `E 1_n`
  and `F 1_n`.
-/

namespace QuantumGroup.Sl2Dot

open MulOpposite

section Idempotents

/-- The element of `Uext` under the idempotent `1_n` of `U̇` is the generator `1_n`. -/
theorem idempotentedForm_incl_idem (n : ℤ) : Udot.incl (idempotentedForm.1 n) = idem n :=
  rfl

/-- The idempotents are orthogonal: `1_n 1_m = δ_{n,m} 1_n`. -/
theorem idempotentedForm_idem_mul_idem (n m : ℤ) :
    idempotentedForm.1 n * idempotentedForm.1 m = if n = m then idempotentedForm.1 n else 0 := by
  refine Udot.ext ?_
  rw [map_mul, idempotentedForm_incl_idem, idempotentedForm_incl_idem, rels.p_mul_p]
  split_ifs with h
  · rfl
  · rw [map_zero]

/-- No idempotent `1_n` is zero. -/
theorem idempotentedForm_idem_ne_zero (n : ℤ) : idempotentedForm.1 n ≠ 0 := fun h =>
  idem_ne_zero n (by rw [← idempotentedForm_incl_idem, h, map_zero])

/-- Distinct weights have distinct idempotents. -/
theorem idempotentedForm_idem_injective : Function.Injective idempotentedForm.1 := by
  intro n m h
  by_contra hnm
  have h1 := idempotentedForm_idem_mul_idem n m
  rw [if_neg hnm, ← h, idempotentedForm_idem_mul_idem n n, if_pos rfl] at h1
  exact idempotentedForm_idem_ne_zero n h1

/-- The idempotent `1_n` of `U̇` is the element `1 1_n 1` of `U̇`. -/
theorem idempotentedForm_idem_eq_of (n : ℤ) : idempotentedForm.1 n = Udot.of 1 n 1 :=
  Udot.ext (by rw [idempotentedForm_incl_idem, Udot.incl_of, one_mul, mul_one])

/-- The direct sum decomposition `U̇ = ⊕ 1_m U̇ 1_n`: every element of `U̇` is, in exactly one
way, a finite sum of elements `c (m, n)` of the spaces `1_m U̇ 1_n`. -/
theorem idempotentedForm_existsUnique_sum_components (x : Udot) :
    ∃! c : ℤ × ℤ →₀ Udot,
      (∀ p : ℤ × ℤ, idempotentedForm.1 p.1 * c p * idempotentedForm.1 p.2 = c p) ∧
        (c.sum fun _ y => y) = x := by
  simp only [idempotentedForm_idem_eq_of]
  exact Udot.existsUnique_sum_components x

/-- `U̇` has no unit: no element `u` has `x u = x` for all `x`. -/
theorem idempotentedForm_not_exists_unit :
    ¬ ∃ u : Udot, ∀ n : ℤ, idempotentedForm.1 n * u = idempotentedForm.1 n := by
  rintro ⟨u, hu⟩
  obtain ⟨S, hS⟩ := exists_finset_sum_idem_mul_of_mem (Udot.incl_mem u)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset S
  have h1 := congrArg Udot.incl (hu n)
  rw [map_mul, idempotentedForm_incl_idem] at h1
  apply idem_ne_zero n
  rw [← h1, ← hS S (Finset.Subset.refl S), Finset.mul_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hnm : n ≠ m := fun h => hn (h ▸ hm)
  rw [← mul_assoc, rels.p_mul_p_of_ne hnm, zero_mul]

end Idempotents

section Actions

/-- The left action is multiplication on the left in `Uext`. -/
theorem idempotentedForm_incl_lmul (u : Uext) (x : Udot) :
    Udot.incl (idempotentedForm.2.1 u x) = u * Udot.incl x :=
  rfl

/-- The right action is multiplication on the right in `Uext`. -/
theorem idempotentedForm_incl_rmul (u : Uext) (x : Udot) :
    Udot.incl (idempotentedForm.2.2.1 (op u) x) = Udot.incl x * u :=
  rfl

/-- The two actions commute: `(u x) v = u (x v)`. -/
theorem idempotentedForm_lmul_rmul (u v : Uext) (x : Udot) :
    idempotentedForm.2.1 u (idempotentedForm.2.2.1 (op v) x) =
      idempotentedForm.2.2.1 (op v) (idempotentedForm.2.1 u x) :=
  Udot.ext (by
    rw [idempotentedForm_incl_lmul, idempotentedForm_incl_rmul, idempotentedForm_incl_rmul,
      idempotentedForm_incl_lmul, mul_assoc])

/-- The left action is compatible with the product of `U̇`: `u (x y) = (u x) y`. -/
theorem idempotentedForm_lmul_mul (u : Uext) (x y : Udot) :
    idempotentedForm.2.1 u (x * y) = idempotentedForm.2.1 u x * y :=
  Udot.ext (by rw [idempotentedForm_incl_lmul, map_mul, map_mul, idempotentedForm_incl_lmul,
    mul_assoc])

/-- The right action is compatible with the product of `U̇`: `(x y) u = x (y u)`. -/
theorem idempotentedForm_rmul_mul (u : Uext) (x y : Udot) :
    idempotentedForm.2.2.1 (op u) (x * y) = x * idempotentedForm.2.2.1 (op u) y :=
  Udot.ext (by rw [idempotentedForm_incl_rmul, map_mul, map_mul, idempotentedForm_incl_rmul,
    mul_assoc])

/-- The two actions are balanced over the product of `U̇`: `(x u) y = x (u y)`. -/
theorem idempotentedForm_rmul_mul_eq_mul_lmul (u : Uext) (x y : Udot) :
    idempotentedForm.2.2.1 (op u) x * y = x * idempotentedForm.2.1 u y :=
  Udot.ext (by rw [map_mul, map_mul, idempotentedForm_incl_rmul, idempotentedForm_incl_lmul,
    mul_assoc])

/-- The idempotent `1_n` of `Uext` acts on the left as the product with the idempotent `1_n` of
`U̇`, and likewise on the right. -/
theorem idempotentedForm_lmul_idem (n : ℤ) (x : Udot) :
    idempotentedForm.2.1 (idem n) x = idempotentedForm.1 n * x ∧
      idempotentedForm.2.2.1 (op (idem n)) x = x * idempotentedForm.1 n :=
  ⟨Udot.ext (by rw [idempotentedForm_incl_lmul, map_mul, idempotentedForm_incl_idem]),
    Udot.ext (by rw [idempotentedForm_incl_rmul, map_mul, idempotentedForm_incl_idem])⟩

/-- `K 1_n = 1_n K = q^n 1_n`. -/
theorem idempotentedForm_K_idem (n : ℤ) :
    idempotentedForm.2.1 K (idempotentedForm.1 n) = q ^ n • idempotentedForm.1 n ∧
      idempotentedForm.2.2.1 (op K) (idempotentedForm.1 n) = q ^ n • idempotentedForm.1 n :=
  ⟨Udot.ext (by
      rw [idempotentedForm_incl_lmul, map_smul, idempotentedForm_incl_idem, rels.k_mul_p]),
    Udot.ext (by
      rw [idempotentedForm_incl_rmul, map_smul, idempotentedForm_incl_idem, rels.p_mul_k])⟩

/-- `K⁻¹ 1_n = q^(-n) 1_n`. -/
theorem idempotentedForm_Kinv_idem (n : ℤ) :
    idempotentedForm.2.1 Kinv (idempotentedForm.1 n) = q ^ (-n) • idempotentedForm.1 n := by
  have h := congrArg (idempotentedForm.2.1 Kinv) (idempotentedForm_K_idem n).1
  rw [← Module.End.mul_apply, ← map_mul, rels.k'_mul_k, map_one, Module.End.one_apply,
    map_smul] at h
  rw [zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero n q_ne_zero)]
  exact h.symm

/-- `E 1_n = 1_{n+2} E`. -/
theorem idempotentedForm_E_idem (n : ℤ) :
    idempotentedForm.2.1 E (idempotentedForm.1 n) =
      idempotentedForm.2.2.1 (op E) (idempotentedForm.1 (n + 2)) :=
  Udot.ext (by
    rw [idempotentedForm_incl_lmul, idempotentedForm_incl_rmul, idempotentedForm_incl_idem,
      idempotentedForm_incl_idem, rels.e_mul_p])

/-- `F 1_n = 1_{n-2} F`. -/
theorem idempotentedForm_F_idem (n : ℤ) :
    idempotentedForm.2.1 F (idempotentedForm.1 n) =
      idempotentedForm.2.2.1 (op F) (idempotentedForm.1 (n - 2)) :=
  Udot.ext (by
    rw [idempotentedForm_incl_lmul, idempotentedForm_incl_rmul, idempotentedForm_incl_idem,
      idempotentedForm_incl_idem, rels.f_mul_p])

/-- The commutator relation on `1_n`: `(E F - F E) 1_n = [n] 1_n`, with the quantum integer
`QuantumGroup.qInt` at `q`. -/
theorem idempotentedForm_commutator_idem (n : ℤ) :
    idempotentedForm.2.1 (E * F - F * E) (idempotentedForm.1 n) =
      qInt qUnit n • idempotentedForm.1 n := by
  have h := Udot.of_E_mul_F_sub n
  refine Udot.ext ?_
  have h' := congrArg Udot.incl h
  rw [map_sub, Udot.incl_of, Udot.incl_of, map_smul, Udot.incl_of, mul_one, mul_one, one_mul,
    mul_one] at h'
  rw [idempotentedForm_incl_lmul, map_smul, idempotentedForm_incl_idem, sub_mul]
  exact h'

/-- `E 1_n` is not zero. -/
theorem idempotentedForm_E_idem_ne_zero (n : ℤ) :
    idempotentedForm.2.1 E (idempotentedForm.1 n) ≠ 0 := by
  intro h
  apply Udot.of_E_ne_zero n
  refine Udot.ext ?_
  have h' := congrArg Udot.incl h
  rw [idempotentedForm_incl_lmul, idempotentedForm_incl_idem, map_zero] at h'
  rw [Udot.incl_of, mul_one, map_zero]
  exact h'

/-- The two actions differ: `E 1_n ≠ 1_n E`. -/
theorem idempotentedForm_E_idem_ne (n : ℤ) :
    idempotentedForm.2.1 E (idempotentedForm.1 n) ≠
      idempotentedForm.2.2.1 (op E) (idempotentedForm.1 n) := by
  intro h
  apply idempotentedForm_E_idem_ne_zero n
  have h1 : idempotentedForm.2.1 E (idempotentedForm.1 n) * idempotentedForm.1 n =
      idempotentedForm.2.2.1 (op E) (idempotentedForm.1 n) * idempotentedForm.1 n := by rw [h]
  rw [← idempotentedForm_lmul_mul, idempotentedForm_idem_mul_idem, if_pos rfl,
    idempotentedForm_rmul_mul_eq_mul_lmul, idempotentedForm_E_idem,
    ← idempotentedForm_rmul_mul, idempotentedForm_idem_mul_idem,
    if_neg (by omega : ¬ n = n + 2), map_zero] at h1
  rw [idempotentedForm_E_idem]
  exact h1

/-- An element `v` of `Uext` of weight `d`, `K v = q^d v K`, sends `1_m U̇` to `1_{m+d} U̇`:
`v (1_m y) = 1_{m+d} v (1_m y)`. -/
theorem idempotentedForm_lmul_of_weight {v : Uext} {d : ℤ}
    (hv : K * v = (q ^ d : RatFunc ℚ) • (v * K)) (m : ℤ) (y : Udot) :
    idempotentedForm.2.1 v (idempotentedForm.1 m * y) =
      idempotentedForm.1 (m + d) * idempotentedForm.2.1 v (idempotentedForm.1 m * y) := by
  refine Udot.ext ?_
  rw [map_mul (Udot.incl), idempotentedForm_incl_lmul, map_mul (Udot.incl),
    idempotentedForm_incl_idem, idempotentedForm_incl_idem, ← mul_assoc, ← mul_assoc,
    ← UdotSl2.mul_idem_eq_of_weight hv m]

/-- The elements `u 1_n v` of `U̇` come from the idempotent `1_n` by the two actions. -/
theorem idempotentedForm_lmul_rmul_idem (u v : Uext) (n : ℤ) :
    idempotentedForm.2.1 u (idempotentedForm.2.2.1 (op v) (idempotentedForm.1 n)) =
      Udot.of u n v :=
  Udot.ext (by
    rw [idempotentedForm_incl_lmul, idempotentedForm_incl_rmul, idempotentedForm_incl_idem,
      Udot.incl_of, mul_assoc])

/-- The element `u 1_n` of `U̇`, with `u` acting on the left. -/
theorem idempotentedForm_lmul_idem_eq_of (u : Uext) (n : ℤ) :
    idempotentedForm.2.1 u (idempotentedForm.1 n) = Udot.of u n 1 :=
  Udot.ext (by rw [idempotentedForm_incl_lmul, idempotentedForm_incl_idem, Udot.incl_of, mul_one])

end Actions

section QuantumGroup

open UdotSl2 (uE uF uK uKinv ofU)

/-- The quantum group `U = U_q(sl₂)` acts through `E`, `F`, `K`, `K⁻¹` of `Uext`: its generators
act on the left as these elements do. -/
theorem idempotentedForm_lmul_ofU :
    idempotentedForm.2.1 (ofU uE) = idempotentedForm.2.1 E ∧
      idempotentedForm.2.1 (ofU uF) = idempotentedForm.2.1 F ∧
      idempotentedForm.2.1 (ofU uK) = idempotentedForm.2.1 K ∧
      idempotentedForm.2.1 (ofU uKinv) = idempotentedForm.2.1 Kinv := by
  rw [UdotSl2.ofU_uE, UdotSl2.ofU_uF, UdotSl2.ofU_uK, UdotSl2.ofU_uKinv]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The class `1_m x 1_n` in `U̇` of an element `x` of the quantum group `U = U_q(sl₂)`: the
idempotent `1_n`, acted on by `x` from the left, times `1_m`. -/
noncomputable def Udot.cut (m n : ℤ) (x : GenericSlTwo ℚ) : Udot :=
  idempotentedForm.1 m * idempotentedForm.2.1 (ofU x) (idempotentedForm.1 n)

/-- The element of `Uext` under the class `1_m x 1_n` is the product `1_m x 1_n`. -/
theorem Udot.incl_cut (m n : ℤ) (x : GenericSlTwo ℚ) :
    Udot.incl (Udot.cut m n x) = Sl2Dot.idem m * (ofU x * Sl2Dot.idem n) := by
  rw [Udot.cut, map_mul, idempotentedForm_incl_idem, idempotentedForm_incl_lmul,
    idempotentedForm_incl_idem]

/-- The class `1_m x 1_n` is linear in `x`. -/
theorem Udot.cut_add_smul (m n : ℤ) (c : RatFunc ℚ) (x y : GenericSlTwo ℚ) :
    Udot.cut m n (c • x + y) = c • Udot.cut m n x + Udot.cut m n y :=
  Udot.ext (by
    rw [map_add, map_smul, Udot.incl_cut, Udot.incl_cut, Udot.incl_cut, map_add, map_smul,
      add_mul, mul_add, smul_mul_assoc, mul_smul_comm])

/-- **Lusztig's quotient.**  The class `1_m x 1_n` of `x` in `U` is zero exactly when `x` lies in
`(K - q^m) U + U (K - q^n)`: the weight space `1_m U̇ 1_n` is the quotient of `U` by this
subspace. -/
theorem Udot.cut_eq_zero_iff (m n : ℤ) (x : GenericSlTwo ℚ) :
    Udot.cut m n x = 0 ↔ ∃ a b : GenericSlTwo ℚ,
      x = (uK - (q ^ m : RatFunc ℚ) • 1) * a + b * (uK - (q ^ n : RatFunc ℚ) • 1) := by
  rw [← UdotSl2.mem_lusztigKer_iff, ← UdotSl2.cutMap_eq_zero_iff, UdotSl2.cutMap_apply,
    ← Udot.incl_cut]
  exact ⟨fun h => by rw [h, map_zero], fun h => Udot.ext (by rw [h, map_zero])⟩

/-- Every element of the weight space `1_m U̇ 1_n` is a class `1_m x 1_n` with `x` in `U`. -/
theorem Udot.exists_cut_eq (m n : ℤ) (y : Udot) :
    ∃ x : GenericSlTwo ℚ, Udot.cut m n x = idempotentedForm.1 m * y * idempotentedForm.1 n := by
  obtain ⟨x, hx⟩ := UdotSl2.exists_cutMap_eq m n (Udot.incl_mem y)
  refine ⟨x, Udot.ext ?_⟩
  rw [Udot.incl_cut, ← UdotSl2.cutMap_apply, hx, map_mul, map_mul, idempotentedForm_incl_idem,
    idempotentedForm_incl_idem, mul_assoc]

/-- `1_n = 1_n 1 1_n`, and `1_m 1 1_n = 0` for `m ≠ n`. -/
theorem Udot.cut_one (m n : ℤ) :
    Udot.cut m n 1 = if m = n then idempotentedForm.1 n else 0 := by
  rw [Udot.cut, map_one, map_one, Module.End.one_apply, idempotentedForm_idem_mul_idem]
  split_ifs with h
  · rw [h]
  · rfl

/-- The image of `U_d` in `1_m U̇ 1_n` is zero unless `d = m - n`: for `x` of weight `d`, that is
`K x = q^d x K`, with `d ≠ m - n`, the class `1_m x 1_n` is zero. -/
theorem Udot.cut_eq_zero_of_weight (m n d : ℤ) (x : GenericSlTwo ℚ)
    (hx : uK * x = (q ^ d : RatFunc ℚ) • (x * uK)) (hd : d ≠ m - n) : Udot.cut m n x = 0 := by
  refine Udot.ext ?_
  have hv : K * ofU x = (q ^ d : RatFunc ℚ) • (ofU x * K) := by
    have h := congrArg ofU hx
    rwa [map_mul, map_smul, map_mul, UdotSl2.ofU_uK] at h
  rw [Udot.incl_cut, map_zero, UdotSl2.mul_idem_eq_of_weight hv n, ← mul_assoc,
    rels.p_mul_p_of_ne (by omega), zero_mul]

/-- The product of `U̇` on classes: `(1_m x 1_n) (1_n' y 1_l) = δ_{n,n'} 1_m x y 1_l` for `y` in
`U` of weight `n' - l`, that is `K y = q^(n' - l) y K`. -/
theorem Udot.cut_mul_cut (m n n' l : ℤ) (x y : GenericSlTwo ℚ)
    (hy : uK * y = (q ^ (n' - l) : RatFunc ℚ) • (y * uK)) :
    Udot.cut m n x * Udot.cut n' l y = if n = n' then Udot.cut m l (x * y) else 0 := by
  refine Udot.ext ?_
  have hv : K * ofU y = (q ^ (n' - l) : RatFunc ℚ) • (ofU y * K) := by
    have h := congrArg ofU hy
    rwa [map_mul, map_smul, map_mul, UdotSl2.ofU_uK] at h
  have h1 : Sl2Dot.idem n' * (ofU y * Sl2Dot.idem l) = ofU y * Sl2Dot.idem l := by
    have h := UdotSl2.mul_idem_eq_of_weight hv l
    rw [show l + (n' - l) = n' by ring] at h
    exact h.symm
  rw [map_mul, Udot.incl_cut, Udot.incl_cut]
  split_ifs with h
  · subst h
    rw [Udot.incl_cut, map_mul]
    simp only [mul_assoc]
    rw [h1, h1]
  · rw [map_zero]
    simp only [mul_assoc]
    rw [← mul_assoc (Sl2Dot.idem n), rels.p_mul_p_of_ne h, zero_mul, mul_zero, mul_zero]

/-- The left action of `U` on classes: for `x` in `U` of weight `d`, that is `K x = q^d x K`, and
`y` of weight `m - n`, `x (1_m y 1_n) = 1_{m+d} x y 1_n`. -/
theorem Udot.lmul_cut_of_weight (m n d : ℤ) (x y : GenericSlTwo ℚ)
    (hx : uK * x = (q ^ d : RatFunc ℚ) • (x * uK))
    (hy : uK * y = (q ^ (m - n) : RatFunc ℚ) • (y * uK)) :
    idempotentedForm.2.1 (ofU x) (Udot.cut m n y) = Udot.cut (m + d) n (x * y) := by
  have hvx : K * ofU x = (q ^ d : RatFunc ℚ) • (ofU x * K) := by
    have h := congrArg ofU hx
    rwa [map_mul, map_smul, map_mul, UdotSl2.ofU_uK] at h
  have hvy : K * ofU y = (q ^ (m - n) : RatFunc ℚ) • (ofU y * K) := by
    have h := congrArg ofU hy
    rwa [map_mul, map_smul, map_mul, UdotSl2.ofU_uK] at h
  have hvxy : K * (ofU x * ofU y) = (q ^ (m + d - n) : RatFunc ℚ) • (ofU x * ofU y * K) := by
    rw [← mul_assoc, hvx, smul_mul_assoc, mul_assoc, hvy, mul_smul_comm, smul_smul,
      ← zpow_add₀ q_ne_zero, mul_assoc, show d + (m - n) = m + d - n by ring]
  have h1 : Sl2Dot.idem m * (ofU y * Sl2Dot.idem n) = ofU y * Sl2Dot.idem n := by
    have h := UdotSl2.mul_idem_eq_of_weight hvy n
    rw [show n + (m - n) = m by ring] at h
    exact h.symm
  have h2 : Sl2Dot.idem (m + d) * (ofU x * ofU y * Sl2Dot.idem n) =
      ofU x * ofU y * Sl2Dot.idem n := by
    have h := UdotSl2.mul_idem_eq_of_weight hvxy n
    rw [show n + (m + d - n) = m + d by ring] at h
    exact h.symm
  refine Udot.ext ?_
  rw [idempotentedForm_incl_lmul, Udot.incl_cut, Udot.incl_cut, map_mul, h1, h2, mul_assoc]

/-- The right action of the generators of `U` on classes: `(1_m y 1_n) E = 1_m y E 1_{n-2}`,
`(1_m y 1_n) F = 1_m y F 1_{n+2}` and `(1_m y 1_n) K = q^n 1_m y 1_n`. -/
theorem Udot.rmul_cut_gen (m n : ℤ) (y : GenericSlTwo ℚ) :
    idempotentedForm.2.2.1 (op (ofU uE)) (Udot.cut m n y) = Udot.cut m (n - 2) (y * uE) ∧
      idempotentedForm.2.2.1 (op (ofU uF)) (Udot.cut m n y) = Udot.cut m (n + 2) (y * uF) ∧
      idempotentedForm.2.2.1 (op (ofU uK)) (Udot.cut m n y) = q ^ n • Udot.cut m n y := by
  refine ⟨Udot.ext ?_, Udot.ext ?_, Udot.ext ?_⟩
  · rw [idempotentedForm_incl_rmul, Udot.incl_cut, Udot.incl_cut, map_mul, UdotSl2.ofU_uE,
      mul_assoc, mul_assoc, mul_assoc, rels.e_mul_p, sub_add_cancel]
  · rw [idempotentedForm_incl_rmul, Udot.incl_cut, Udot.incl_cut, map_mul, UdotSl2.ofU_uF,
      mul_assoc, mul_assoc, mul_assoc, rels.f_mul_p, add_sub_cancel_right]
  · rw [idempotentedForm_incl_rmul, map_smul, Udot.incl_cut, UdotSl2.ofU_uK, mul_assoc,
      mul_assoc, rels.p_mul_k, mul_smul_comm, mul_smul_comm]

end QuantumGroup

section IntegralForm

/-- The integral form contains the idempotents `1_n`. -/
theorem idempotentedForm_idem_mem (n : ℤ) : idempotentedForm.1 n ∈ idempotentedForm.2.2.2 := by
  rw [idempotentedForm_idem_eq_of]
  exact of_one_mem n

/-- The integral form contains the divided powers `E^(a) 1_n` and `F^(a) 1_n`, in particular
`E 1_n` and `F 1_n`. -/
theorem idempotentedForm_divPow_idem_mem (a : ℕ) (n : ℤ) :
    idempotentedForm.2.1 (dividedPowerB qUnit E a) (idempotentedForm.1 n) ∈
        idempotentedForm.2.2.2 ∧
      idempotentedForm.2.1 (dividedPowerB qUnit F a) (idempotentedForm.1 n) ∈
        idempotentedForm.2.2.2 := by
  rw [idempotentedForm_lmul_idem_eq_of, idempotentedForm_lmul_idem_eq_of]
  exact ⟨of_divPow_E_mem a n, of_divPow_F_mem a n⟩

/-- The integral form contains `E 1_n` and `F 1_n`. -/
theorem idempotentedForm_E_idem_mem (n : ℤ) :
    idempotentedForm.2.1 E (idempotentedForm.1 n) ∈ idempotentedForm.2.2.2 ∧
      idempotentedForm.2.1 F (idempotentedForm.1 n) ∈ idempotentedForm.2.2.2 := by
  have h := idempotentedForm_divPow_idem_mem 1 n
  rwa [divPow_one, divPow_one] at h

/-- The integral form is stable under multiplication by the powers of `q`: it is a module over
`ℤ[q, q⁻¹]`. -/
theorem idempotentedForm_zpow_smul_mem (k : ℤ) {x : Udot} (hx : x ∈ idempotentedForm.2.2.2) :
    q ^ k • x ∈ idempotentedForm.2.2.2 :=
  zpow_smul_mem_integralForm k hx

/-- The integral form contains `K 1_n` and `K⁻¹ 1_n`. -/
theorem idempotentedForm_K_idem_mem (n : ℤ) :
    idempotentedForm.2.1 K (idempotentedForm.1 n) ∈ idempotentedForm.2.2.2 ∧
      idempotentedForm.2.1 Kinv (idempotentedForm.1 n) ∈ idempotentedForm.2.2.2 := by
  rw [(idempotentedForm_K_idem n).1, idempotentedForm_Kinv_idem]
  exact ⟨idempotentedForm_zpow_smul_mem n (idempotentedForm_idem_mem n),
    idempotentedForm_zpow_smul_mem (-n) (idempotentedForm_idem_mem n)⟩

/-- In the integral form, `E^(a) 1_n = 1_{n+2a} E^(a)` and `F^(a) 1_n = 1_{n-2a} F^(a)`. -/
theorem idempotentedForm_divPow_idem (a : ℕ) (n : ℤ) :
    idempotentedForm.2.1 (dividedPowerB qUnit E a) (idempotentedForm.1 n) =
        idempotentedForm.2.2.1 (op (dividedPowerB qUnit E a)) (idempotentedForm.1 (n + 2 * a)) ∧
      idempotentedForm.2.1 (dividedPowerB qUnit F a) (idempotentedForm.1 n) =
        idempotentedForm.2.2.1 (op (dividedPowerB qUnit F a))
          (idempotentedForm.1 (n - 2 * a)) := by
  constructor
  · have h := congrArg Udot.incl (Udot.of_divPow_E a n)
    rw [Udot.incl_of, Udot.incl_of, mul_one, one_mul] at h
    exact Udot.ext (by
      rw [idempotentedForm_incl_lmul, idempotentedForm_incl_rmul, idempotentedForm_incl_idem,
        idempotentedForm_incl_idem, h])
  · have h := congrArg Udot.incl (Udot.of_divPow_F a n)
    rw [Udot.incl_of, Udot.incl_of, mul_one, one_mul] at h
    exact Udot.ext (by
      rw [idempotentedForm_incl_lmul, idempotentedForm_incl_rmul, idempotentedForm_incl_idem,
        idempotentedForm_incl_idem, h])

/-- The coefficient ring of the integral form is `ℤ[q, q⁻¹]`: a multiple `c 1_0` of the
idempotent `1_0` lies in the integral form exactly when `c` lies in the subring of `ℚ(q)`
generated by `q` and `q⁻¹`. -/
theorem idempotentedForm_smul_idem_mem_iff (c : RatFunc ℚ) :
    c • idempotentedForm.1 0 ∈ idempotentedForm.2.2.2 ↔ c ∈ Subring.closure {q, q⁻¹} := by
  rw [idempotentedForm_idem_eq_of]
  exact smul_of_one_mem_integralForm_iff c

/-- `(1 / 2) 1_0` and `(1 / [2]) 1_0` do not lie in the integral form: it is not all of `U̇`. -/
theorem idempotentedForm_inv_two_smul_idem_notMem :
    (2 : RatFunc ℚ)⁻¹ • idempotentedForm.1 0 ∉ idempotentedForm.2.2.2 ∧
      (qInt qUnit 2)⁻¹ • idempotentedForm.1 0 ∉ idempotentedForm.2.2.2 := by
  rw [idempotentedForm_idem_eq_of]
  exact ⟨inv_two_smul_of_one_notMem, inv_qInt_two_smul_of_one_notMem⟩

/-- The integral form contains `E² / [2] · 1_n`, although `1 / [2]` is not a Laurent polynomial:
the divided powers are there, not only the powers. -/
theorem idempotentedForm_inv_qInt_two_smul_sq_mem (n : ℤ) :
    (qInt qUnit 2)⁻¹ • idempotentedForm.2.1 (E ^ 2) (idempotentedForm.1 n) ∈
      idempotentedForm.2.2.2 := by
  rw [idempotentedForm_lmul_idem_eq_of]
  exact (inv_qInt_two_smul_of_sq_mem n).1

end IntegralForm

section Link

open QuantumGroup.Udot in
/-- The idempotented form assembled from its weight spaces, `QuantumGroup.Udot.Sl2`, is isomorphic
to `U̇`: the isomorphism `QuantumGroup.Udot.Sl2.toSl2Dot` of rings carries its elements `1_n`,
`E 1_n` and `F 1_n` to the idempotent `1_n` and to `E 1_n`, `F 1_n` given by the left action. -/
theorem idempotentedForm_toSl2Dot (n : ℤ) :
    Sl2.toSl2Dot (Sl2.idem n) = idempotentedForm.1 n ∧
      Sl2.toSl2Dot (Sl2.genE n (n + 2) rfl) = idempotentedForm.2.1 E (idempotentedForm.1 n) ∧
      Sl2.toSl2Dot (Sl2.genF n (n - 2) rfl) = idempotentedForm.2.1 F (idempotentedForm.1 n) := by
  refine ⟨Udot.ext ?_, Udot.ext ?_, Udot.ext ?_⟩
  · rw [Sl2.incl_toSl2Dot_idem, idempotentedForm_incl_idem]
  · exact ((Sl2.incl_toSl2Dot_gen n).1 (n + 2) rfl).trans
      (by rw [idempotentedForm_incl_lmul, idempotentedForm_incl_idem])
  · exact ((Sl2.incl_toSl2Dot_gen n).2 (n - 2) rfl).trans
      (by rw [idempotentedForm_incl_lmul, idempotentedForm_incl_idem])

end Link

end QuantumGroup.Sl2Dot
