import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RMatrix.Evaluation

/-!
# The inverse of the quasi-R-matrix

The factor of the quasi-R-matrix at a root is the inverse of the q-exponential of the root, so the
quasi-R-matrix of a word is exactly inverse to the ordered product of q-exponentials of the
Drinfeld–Jimbo R-matrix with the legs exchanged. This holds over any `ℚ`-algebra, for any matrix,
scalings and word.

## Main definitions

* `Canon.FormalQuantumGroup.rootExpProd`: the ordered product of the q-exponentials of a word.

## Main results

* `Canon.FormalQuantumGroup.quasiRMatrix_mul_flip_rootExpProd`: the inverse.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon

section OrderedProduct

variable {R : Type*} [Ring R]

/-- An ordered product of finite sums, expanded. -/
theorem prod_reverse_ofFn_sum {ι : Type*} [Fintype ι] : ∀ {n : ℕ} (f : Fin n → ι → R),
    (List.ofFn fun r ↦ ∑ i, f r i).reverse.prod =
      ∑ g : Fin n → ι, (List.ofFn fun r ↦ f r (g r)).reverse.prod
  | 0, f => by simp
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ ι).sum_comp, Fintype.sum_prod_type]
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [prod_reverse_ofFn_sum fun r ↦ f r.succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _

/-- An ordered product of products whose two sides commute with one another splits. -/
theorem prod_reverse_ofFn_mul : ∀ {n : ℕ} (a b : Fin n → R), (∀ r s, Commute (a r) (b s)) →
    (List.ofFn fun r ↦ a r * b r).reverse.prod =
      (List.ofFn a).reverse.prod * (List.ofFn b).reverse.prod
  | 0, _, _, _ => by simp
  | n + 1, a, b, h => by
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    rw [prod_reverse_ofFn_mul (fun r ↦ a r.succ) (fun r ↦ b r.succ) fun r s ↦ h _ _]
    have hc : Commute (a 0) (List.ofFn fun r ↦ b r.succ).reverse.prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨s, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hx)
      exact h _ _
    rw [mul_assoc, ← mul_assoc (List.ofFn fun r ↦ b r.succ).reverse.prod, ← hc.eq]
    simp only [mul_assoc]

/-- A map into the centre takes the product over a finite type to an ordered product. -/
theorem prod_reverse_ofFn_map {S : Type*} [CommSemiring S] (φ : S →+* R) {n : ℕ}
    (f : Fin n → S) : φ (∏ r, f r) = (List.ofFn fun r ↦ φ (f r)).reverse.prod := by
  rw [← List.prod_ofFn, ← List.prod_reverse, map_list_prod, List.map_reverse, List.map_ofFn]
  rfl

/-- Series agree below degree `M` with the product if the factors do. -/
theorem coeff_mul_congr_of_lt {M : ℕ} {u u' v v' : PowerSeries R}
    (h : ∀ N < M, coeff N u = coeff N u') (h' : ∀ N < M, coeff N v = coeff N v') :
    ∀ N < M, coeff N (u * v) = coeff N (u' * v') := fun N hN ↦ by
  simp only [coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [h p.1 (by omega), h' p.2 (by omega)]

/-- Factors with product one modulo `ℏ ^ M` give ordered products with product one. -/
theorem coeff_prod_reverse_mul_prod {M : ℕ} : ∀ {n : ℕ} (s e : Fin n → PowerSeries R),
    (∀ r, ∀ N < M, coeff N (s r * e r) = coeff N 1) →
      ∀ N < M, coeff N ((List.ofFn s).reverse.prod * (List.ofFn e).prod) = coeff N 1
  | 0, _, _, _, N, _ => by simp
  | n + 1, s, e, h, N, hN => by
    rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.prod_cons, mul_assoc, ← mul_assoc (s 0)]
    rw [coeff_mul_congr_of_lt (fun _ _ ↦ rfl)
      (coeff_mul_congr_of_lt (h 0) fun _ _ ↦ rfl) N hN, one_mul]
    exact coeff_prod_reverse_mul_prod _ _ (fun r ↦ h r.succ) N hN

end OrderedProduct

namespace FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {p : PowerSeries k}

/-- The sums `1 + p + ⋯ + p ^ n` are units when `p` has constant term one. -/
theorem isUnit_geomSum (hp : constantCoeff p = 1) (n : ℕ) :
    IsUnit (∑ s ∈ Finset.range (n + 1), p ^ s) :=
  isUnit_iff_constantCoeff.2 (by
    simpa [hp] using (IsUnit.mk0 _ (Nat.cast_add_one_ne_zero (R := ℚ) n)).map (algebraMap ℚ k))

/-- The recursion of the coefficients of the q-exponential. -/
theorem qExpCoeff_succ_mul (hp : constantCoeff p = 1) (m : ℕ) :
    qExpCoeff p (m + 1) * ∑ s ∈ Finset.range (m + 1), p ^ s = qExpCoeff p m := by
  have hu : ∀ n, IsUnit (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), p ^ s) := fun n ↦
    IsUnit.prod_iff.2 fun j _ ↦ isUnit_geomSum hp j
  apply (hu m).mul_left_cancel
  rw [qExpCoeff, qExpCoeff, Ring.mul_inverse_cancel _ (hu m), mul_left_comm,
      ← Finset.prod_range_succ,
    Ring.inverse_mul_cancel _ (hu (m + 1))]

/-- The coefficients `(-1) ^ m p ^ (m (m - 1) / 2) / (m)_p!` of the inverse of the q-exponential. -/
def qExpInvCoeff (p : PowerSeries k) (m : ℕ) : PowerSeries k :=
  (-1) ^ m * p ^ m.choose 2 * qExpCoeff p m

/-- The convolution of the coefficients of the q-exponential and of its inverse vanishes in
positive degree: `(n)_p` times the one in degree `n` is `1 - p ^ (n - 1)` times the one before. -/
theorem sum_qExpInvCoeff_mul_qExpCoeff (hp : constantCoeff p = 1) :
    ∀ n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
      qExpInvCoeff p x.1 * qExpCoeff p x.2 = 0 := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set T := fun n ↦ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      qExpInvCoeff p x.1 * qExpCoeff p x.2
    set g : ℕ → PowerSeries k := fun m ↦ ∑ s ∈ Finset.range m, p ^ s
    have hadd : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1),
        g (n + 1) * (qExpInvCoeff p x.1 * qExpCoeff p x.2) =
          qExpInvCoeff p x.1 * (g x.2 * qExpCoeff p x.2) +
            p ^ x.2 * (g x.1 * qExpInvCoeff p x.1 * qExpCoeff p x.2) := fun x hx ↦ by
      rw [show n + 1 = x.2 + x.1 by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx; omega]
      simp only [g, Finset.sum_range_add, pow_add, ← Finset.mul_sum]
      ring
    have h : g (n + 1) * T (n + 1) = (1 - p ^ n) * T n := by
      simp only [T, Finset.mul_sum]
      rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ',
        Finset.Nat.sum_antidiagonal_succ]
      simp only [g, Finset.range_zero, Finset.sum_empty, zero_mul, mul_zero, zero_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mul_comm (∑ s ∈ _, _) (qExpCoeff p (x.2 + 1)), qExpCoeff_succ_mul hp,
        show (∑ s ∈ Finset.range (x.1 + 1), p ^ s) * qExpInvCoeff p (x.1 + 1) =
          -(p ^ x.1 * qExpInvCoeff p x.1) by
        rw [qExpInvCoeff, qExpInvCoeff, Nat.choose_succ_succ', Nat.choose_one_right, pow_add,
          pow_succ (-1 : PowerSeries k), ← qExpCoeff_succ_mul hp x.1]
        ring, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add]
      ring
    refine (isUnit_geomSum hp n).mul_left_cancel ?_
    rw [mul_zero]
    refine h.trans ?_
    rcases n with - | n
    · simp
    · rw [show T (n + 1) = 0 from ih n n.lt_succ_self, mul_zero]

variable {A : Type*} [Ring A] [Algebra k A]

/-- Below degree `M` the partial sum of the inverse q-exponential is inverse to the
q-exponential. -/
theorem coeff_sum_qExpInvCoeff_mul_qExp (hp : constantCoeff p = 1) {x : PowerSeries A}
    (hx : constantCoeff x = 0) {M : ℕ} :
    ∀ N < M, coeff N ((∑ m ∈ Finset.range M, scalarSeries (qExpInvCoeff p m) * x ^ m) *
      qExp p x) = coeff N 1 := fun N hN ↦ by
  rw [coeff_mul_congr_of_lt (fun _ _ ↦ rfl) (fun j hj ↦ coeff_qExp hx p hj) N hN,
    Finset.sum_mul_sum, ← Finset.sum_product', map_sum]
  have hterm : ∀ a b : ℕ, coeff N (scalarSeries (qExpInvCoeff p a) * x ^ a *
      (scalarSeries (qExpCoeff p b) * x ^ b)) =
      coeff N (scalarSeries (qExpInvCoeff p a * qExpCoeff p b) * x ^ (a + b)) := fun a b ↦ by
    rw [(scalarSeries (k := k) (A := A)).map_mul, pow_add, mul_assoc, ← mul_assoc (x ^ a),
      ← ((scalarSeries_commute _ (x ^ a)).eq)]
    simp only [mul_assoc]
  simp only [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ × ℕ ↦ q.1 + q.2)
    (t := Finset.range (M + M)) (fun q hq ↦ by simp at hq ⊢; omega),
    Finset.sum_eq_single_of_mem 0 (by simp; omega)]
  · rw [Finset.sum_eq_single_of_mem (0, 0) (by simp; omega) fun q hq hne ↦
      (hne (by simp [Prod.ext_iff] at hq ⊢; omega)).elim]
    simp [qExpInvCoeff, qExpCoeff, scalarSeries]
  · intro n _ hn
    by_cases hnN : N < n
    · refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [(Finset.mem_filter.1 hq).2, coeff_mul]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
      rw [coeff_pow_eq_zero_of_lt hx (by omega), mul_zero]
    · rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.1 hq).2], ← map_sum,
        ← Finset.sum_mul, ← map_sum]
      have hfib : ((Finset.range M ×ˢ Finset.range M).filter fun q ↦ q.1 + q.2 = n) =
          Finset.HasAntidiagonal.antidiagonal n := by
        ext q
        simp
        omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hfib, sum_qExpInvCoeff_mul_qExpCoeff hp n, map_zero, zero_mul,
        map_zero]

variable {I : Type*} [Fintype I] [DecidableEq I] (a : I → I → ℤ) (d : I → kˣ)

/-- The ordered product, in increasing order of the positions of a word, of the q-exponentials of
`(q_r - q_r⁻¹) E_r ⊗ F_r` at `q_r⁻²`. -/
def rootExpProd (w : List I) : PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  (List.ofFn fun r : Fin w.length ↦
    qExp (((q d (w.get r))⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)
      (scalarSeries ((q d (w.get r) : PowerSeries k) -
          (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) *
        (legSeries 0 (braidWord a d (w.take r) (freeE (w.get r))) *
          legSeries 1 (braidWord a d (w.take r) (freeF (w.get r)))))).prod

/-- The R-matrix as the product of root exponentials and the Cartan exponential. -/
theorem drinfeldJimboRSeries_eq (D : CartanDatum I) (w : List I) :
    drinfeldJimboRSeries k D w = rootExpProd D.a (D.doubledScaling k) w *
      expSeries (k := k) (∑ i, ∑ j,
        algebraMap ℚ k ((D.d i : ℚ) * (Matrix.of fun i j ↦ ((D.d i : ℤ) * D.a i j : ℚ))⁻¹ i j *
          D.d j) • cartanPair i j) :=
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The series `q_i⁻²` is `1` modulo `ℏ`. -/
theorem constantCoeff_q_inv_sq (i : I) :
    constantCoeff (((q d i)⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
  rw [Units.val_pow_eq_pow_val, map_pow, ← coeff_zero_eq_constantCoeff_apply]
  simp [q, QuantumGroup.formalExp, coeff_rescale, -coeff_zero_eq_constantCoeff]

omit [Fintype I] [DecidableEq I] in
/-- The series `q_i - q_i⁻¹` vanishes modulo `ℏ`. -/
theorem constantCoeff_q_sub_inv (i : I) :
    constantCoeff ((q d i : PowerSeries k) - (((q d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) =
      0 := by
  simp [q, QuantumGroup.formalExp, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    -coeff_zero_eq_constantCoeff]

omit [Fintype I] [DecidableEq I] in
/-- `q ^ (-C(m, 2)) / [m]! = p ^ C(m, 2) / (m)_p!` at `p = q⁻²`. -/
theorem invFactorial_mul_zpow (i : I) : ∀ m : ℕ,
    ((q d i ^ (-(m.choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) * invFactorial d i m =
      (((q d i)⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) ^ m.choose 2 *
        qExpCoeff (((q d i)⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) m := fun m ↦ by
  set Q := q d i
  set p : PowerSeries k := ((Q⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) with hp
  set P : PowerSeries k := ∏ j ∈ Finset.range m, ∑ s ∈ Finset.range (j + 1), p ^ s
  have hP : IsUnit P :=
    IsUnit.prod_iff.2 fun j _ ↦ isUnit_geomSum (constantCoeff_q_inv_sq d i) j
  have hf : qFactorial Q m = ((Q ^ (m.choose 2 : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) * P := by
    simp only [P]
    clear hP P
    induction m with
    | zero => simp [qFactorial]
    | succ m ih =>
      rw [qFactorial_succ, Finset.prod_range_succ, ih, Nat.choose_succ_succ', Nat.choose_one_right,
        Nat.cast_add, add_comm (m : ℤ), zpow_add, Units.val_mul]
      have : qNat Q (m + 1) = ((Q ^ (m : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) *
          ∑ s ∈ Finset.range (m + 1), p ^ s := by
        rw [qNat, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hp, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
        congr 1
        rw [← zpow_neg_one, ← zpow_natCast, ← zpow_natCast (Q ^ _), ← zpow_mul, ← zpow_mul,
          ← zpow_add]
        congr 1
        push_cast
        ring
      rw [this]
      ring
  have hu : IsUnit (qFactorial Q m) := hf ▸ (Units.isUnit _).mul hP
  apply hu.mul_left_cancel
  rw [invFactorial, mul_left_comm, Ring.mul_inverse_cancel _ hu, mul_one, hf, qExpCoeff,
    mul_assoc, mul_left_comm P, Ring.mul_inverse_cancel _ hP, mul_one, hp,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [← zpow_neg_one, ← zpow_natCast, ← zpow_natCast (Q ^ _), ← zpow_mul, ← zpow_mul, ← zpow_add]
  congr 1
  push_cast
  ring

omit [Fintype I] in
/-- With its legs exchanged the product of q-exponentials is that of those of
`(q_r - q_r⁻¹) F_r ⊗ E_r`. -/
theorem flip_rootExpProd (w : List I) : HAdic.flip (rootExpProd a d w) =
    (List.ofFn fun r : Fin w.length ↦
      qExp (((q d (w.get r))⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)
        (scalarSeries ((q d (w.get r) : PowerSeries k) -
            (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) *
          (legSeries 0 (braidWord a d (w.take r) (freeF (w.get r))) *
            legSeries 1 (braidWord a d (w.take r) (freeE (w.get r)))))).prod := by
  rw [rootExpProd, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
  rw [Function.comp_apply]
  generalize hδ : (q d (w.get r) : PowerSeries k) -
    (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) = δ
  have hz : constantCoeff (scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) δ *
      (legSeries 0 (braidWord a d (w.take r) (freeE (w.get r))) *
        legSeries 1 (braidWord a d (w.take r) (freeF (w.get r))))) = 0 := by
    rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, scalarSeries, coeff_map,
      coeff_zero_eq_constantCoeff_apply, ← hδ, constantCoeff_q_sub_inv, map_zero, zero_mul]
  have hFE : Commute (legSeries (k := k) (0 : Fin 2) (braidWord a d (w.take r) (freeF (w.get r))))
      (legSeries (k := k) 1 (braidWord a d (w.take r) (freeE (w.get r)))) :=
    HAdic.commute_of_coeff fun i j ↦ by
      simp only [legSeries, mapAlgHom_apply, coeff_map]
      exact commute_singleAlgHom (k := k) (A := Free I k) (by decide : (0 : Fin 2) ≠ 1) _ _
  rw [HAdic.flip, ← HAdic.extend_constSeries_comp, extend_qExp _ hz,
    HAdic.extend_constSeries_comp, map_mul, mapAlgHom_scalarSeries, map_mul,
    HAdic.mapAlgHom_placeLegs_legSeries, HAdic.mapAlgHom_placeLegs_legSeries]
  exact congrArg (fun z ↦ qExp (((q d (w.get r))⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)
    (scalarSeries δ * z)) hFE.symm.eq

omit [Fintype I] in
/-- The quasi-R-matrix is inverse to the product of q-exponentials with the legs exchanged. -/
theorem quasiRMatrix_mul_flip_rootExpProd (w : List I) :
    quasiRMatrix a d w * HAdic.flip (rootExpProd a d w) = 1 := by
  let p : Fin w.length → PowerSeries k := fun r ↦
    (((q d (w.get r))⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)
  let δ : Fin w.length → PowerSeries k := fun r ↦ (q d (w.get r) : PowerSeries k) -
    (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)
  let F : Fin w.length → PowerSeries (⨂[k] _ : Fin 2, Free I k) := fun r ↦
    legSeries 0 (braidWord a d (w.take r) (freeF (w.get r)))
  let E : Fin w.length → PowerSeries (⨂[k] _ : Fin 2, Free I k) := fun r ↦
    legSeries 1 (braidWord a d (w.take r) (freeE (w.get r)))
  let y := fun r ↦ scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) (δ r) * (F r * E r)
  have hFE : ∀ r s, Commute (F r) (E s) := fun r s ↦ HAdic.commute_of_coeff fun i j ↦ by
    simp only [F, E, legSeries, mapAlgHom_apply, coeff_map]
    exact commute_singleAlgHom (k := k) (A := Free I k) (by decide : (0 : Fin 2) ≠ 1) _ _
  have hδ : ∀ r, constantCoeff (scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) (δ r)) = 0 :=
    fun r ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, scalarSeries, coeff_map,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_q_sub_inv, map_zero]
  have hy : ∀ r, constantCoeff (y r) = 0 := fun r ↦ by
    rw [map_mul, hδ r, zero_mul]
  have hflip : HAdic.flip (rootExpProd a d w) = (List.ofFn fun r ↦ qExp (p r) (y r)).prod :=
    flip_rootExpProd a d w
  have hterm : ∀ n : Fin w.length → ℕ, quasiRTerm a d w n =
      (List.ofFn fun r ↦ scalarSeries (qExpInvCoeff (p r) (n r)) * y r ^ n r).reverse.prod :=
    fun n ↦ by
    have hsplit : ∀ r, scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) (qExpInvCoeff (p r) (n r)) *
        y r ^ n r = scalarSeries (qExpInvCoeff (p r) (n r) * δ r ^ n r) *
          (F r ^ n r * E r ^ n r) := fun r ↦ by
      rw [map_mul, map_pow, Commute.mul_pow (scalarSeries_commute _ _), (hFE r r).mul_pow,
        mul_assoc]
    simp only [hsplit]
    rw [prod_reverse_ofFn_mul _ _ fun r s ↦ scalarSeries_commute _ _,
      prod_reverse_ofFn_mul _ _ fun r s ↦ ((hFE r s).pow_pow (n r) (n s)), quasiRTerm]
    congr 1
    · refine Eq.trans (congrArg scalarSeries (Finset.prod_congr rfl fun r _ ↦ ?_))
        (prod_reverse_ofFn_map _ fun r ↦ qExpInvCoeff (p r) (n r) * δ r ^ n r)
      rw [qExpInvCoeff, mul_assoc ((-1 : PowerSeries k) ^ n r),
          mul_assoc ((-1 : PowerSeries k) ^ n r),
        invFactorial_mul_zpow]
      ring
    · simp only [map_list_prod, List.map_reverse, List.map_ofFn, F, E, Function.comp_def, map_pow]
  refine PowerSeries.ext fun N ↦ ?_
  rw [hflip, ← coeff_prod_reverse_mul_prod
    (fun r ↦ ∑ m : Fin (N + 1), scalarSeries (qExpInvCoeff (p r) m) * y r ^ (m : ℕ))
    (fun r ↦ qExp (p r) (y r)) (fun r j hj ↦ by
      rw [Fin.sum_univ_eq_sum_range fun m ↦ scalarSeries (qExpInvCoeff (p r) m) * y r ^ m]
      exact coeff_sum_qExpInvCoeff_mul_qExp (constantCoeff_q_inv_sq d _) (hy r) j hj)
    N N.lt_succ_self]
  refine coeff_mul_congr_of_lt (fun j hj ↦ ?_) (fun _ _ ↦ rfl) N N.lt_succ_self
  rw [prod_reverse_ofFn_sum, map_sum, quasiRMatrix, coeff_mk]
  simp only [← hterm]
  -- exponents above `j` give no term of degree `j`
  have h0 : ∀ n : Fin w.length → ℕ, (∃ r, j < n r) → coeff j (quasiRTerm a d w n) = 0 := by
    rintro n ⟨r, hr⟩
    have hdvd : (X : PowerSeries k) ^ n r ∣ ∏ s, (-1) ^ n s *
        ((q d (w.get s) ^ (-((n s).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
        invFactorial d (w.get s) (n s) * δ s ^ n s :=
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.2 (constantCoeff_q_sub_inv d _)) _)
        _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
    rw [quasiRTerm, coeff_scalarSeries_mul]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hz
    rw [X_pow_dvd_iff.1 hdvd z.1 (by omega), zero_smul]
  refine (Finset.sum_nbij
    (t := Finset.univ.filter fun n : Fin w.length → Fin (N + 1) ↦ ∀ r, (n r : ℕ) ≤ j)
    (fun n r ↦ Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ hj)) (n r))
    (g := fun n ↦ coeff j (quasiRTerm a d w fun r ↦ n r)) ?_ ?_ ?_ ?_).trans ?_
  · exact fun n _ ↦ by simp [Nat.le_of_lt_succ (n _).is_lt]
  · intro n _ n' _ h
    funext r
    exact Fin.castLE_injective _ (congrFun h r)
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hn
    exact ⟨fun r ↦ ⟨n r, by have := hn r; omega⟩, by simp, funext fun r ↦ rfl⟩
  · exact fun _ _ ↦ rfl
  exact Finset.sum_filter_of_ne fun n _ hn r ↦ not_lt.1 fun hr ↦ hn (h0 _ ⟨r, hr⟩)

end FormalQuantumGroup

end Canon

end
