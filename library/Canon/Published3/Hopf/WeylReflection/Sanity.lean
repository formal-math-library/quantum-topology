/-
Tests of the bicharacter, the Cartan matrix and the reflections of a diagonal braiding.
-/
import Canon.Published3.Hopf.WeylReflection
import Canon.RingTheory.HopfAlgebra.BraidedVectorSpace.Diagonal

/-!
# Tests of the reflections of diagonal braidings

* The bicharacter is the only bimultiplicative map with the values `qᵢⱼ`.
* The Cartan matrix of a braiding of Cartan type is the matrix of that type, and its reflections are
  twist-equivalent to the braiding.
* The braiding of the quantum superalgebra of `sl(2|1)` with one odd simple root is reflected to the
  braiding with two odd simple roots, which is not twist-equivalent to the first.
* Reflecting twice at the same place gives the braiding back, if the entries in the row of the
  Cartan matrix exist.
* In an arithmetic root system the Cartan matrices, the reflections and the reflected braidings are
  those of the system.
-/

namespace Published3.DiagonalBraidingSanity

open DiagonalBraiding

variable {I k : Type*} [Field k] [Fintype I]

theorem bicharacter_add_left (q : I → I → kˣ) (v v' w : I → ℤ) :
    bicharacter q (v + v') w = bicharacter q v w * bicharacter q v' w := by
  simp [bicharacter, Matrix.bicharacter, add_mul, zpow_add, Finset.prod_mul_distrib]

theorem bicharacter_add_right (q : I → I → kˣ) (v w w' : I → ℤ) :
    bicharacter q v (w + w') = bicharacter q v w * bicharacter q v w' := by
  simp [bicharacter, Matrix.bicharacter, mul_add, zpow_add, Finset.prod_mul_distrib]

theorem bicharacter_smul_left (q : I → I → kˣ) (n : ℤ) (v w : I → ℤ) :
    bicharacter q (n • v) w = bicharacter q v w ^ n := by
  simp only [bicharacter, Matrix.bicharacter, ← Finset.prod_zpow, ← zpow_mul, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring_nf

theorem bicharacter_smul_right (q : I → I → kˣ) (n : ℤ) (v w : I → ℤ) :
    bicharacter q v (n • w) = bicharacter q v w ^ n := by
  simp only [bicharacter, Matrix.bicharacter, ← Finset.prod_zpow, ← zpow_mul, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring_nf

variable [DecidableEq I]

/-- The value at two basis vectors is the entry of the matrix. -/
theorem bicharacter_single (q : I → I → kˣ) (i j : I) :
    bicharacter q (Pi.single i 1) (Pi.single j 1) = q i j := by
  rw [bicharacter, Matrix.bicharacter,
    Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp),
    Finset.prod_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
  simp

/-- **The bicharacter is determined** by its values at the basis vectors. -/
theorem eq_bicharacter (q : I → I → kˣ) (f : (I → ℤ) → (I → ℤ) → kˣ)
    (hl : ∀ v v' w, f (v + v') w = f v w * f v' w) (hr : ∀ v w w', f v (w + w') = f v w * f v w')
    (h : ∀ i j, f (Pi.single i 1) (Pi.single j 1) = q i j) : f = bicharacter q := by
  have key : ∀ F G : (I → ℤ) → kˣ, (∀ v w, F (v + w) = F v * F w) →
      (∀ v w, G (v + w) = G v * G w) → (∀ i, F (Pi.single i 1) = G (Pi.single i 1)) → F = G := by
    intro F G hF hG h
    have e : AddMonoidHom.mk' (fun v => Additive.ofMul (F v)) (fun v w => hF v w) =
        AddMonoidHom.mk' (fun v => Additive.ofMul (G v)) (fun v w => hG v w) :=
      AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int (h i)
    exact funext fun v => DFunLike.congr_fun e v
  funext v w
  refine congrFun (key (f · w) (bicharacter q · w) (fun v v' => hl v v' w)
    (fun v v' => bicharacter_add_left q v v' w) fun i => ?_) v
  refine congrFun (key (f _) (bicharacter q _) (hr _) (bicharacter_add_right q _) fun j => ?_) w
  rw [h, bicharacter_single]

omit [Fintype I] [DecidableEq I] in
theorem isCartanRoot_iff {q : I → I → kˣ} {i j : I} {m : ℕ} :
    (Matrix.of q).IsCartanRoot i j m ↔
      ∑ l ∈ Finset.range (m + 1), (q i i : k) ^ l = 0 ∨ q i i ^ m * (q i j * q j i) = 1 := by
  rw [Matrix.IsCartanRoot, mul_eq_zero, sub_eq_zero, Units.val_eq_one, ← mul_assoc]
  rfl

omit [Fintype I] in
theorem cartanMatrix_self (q : I → I → kˣ) (i : I) : cartanMatrix q i i = 2 := by
  simp [cartanMatrix]

omit [Fintype I] in
theorem cartanMatrix_eq_neg {q : I → I → kˣ} {i j : I} (hij : i ≠ j) {m : ℕ}
    (hm : (Matrix.of q).IsCartanRoot i j m) (hn : ∀ n < m, ¬ (Matrix.of q).IsCartanRoot i j n) :
    cartanMatrix q i j = -m := by
  have h : sInf {m : ℕ | (Matrix.of q).IsCartanRoot i j m} = m :=
    le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ fun n h => not_lt.1 fun hlt => hn n hlt h)
  simp [cartanMatrix, hij, h]

omit [Fintype I] in
/-- **The Cartan matrix of a braiding of Cartan type** is the matrix of that type. -/
theorem cartanMatrix_eq {q : I → I → kˣ} {a : Matrix I I ℤ}
    (h : (Matrix.of fun i j => (q i j : k)).IsCartanTypeWith a) : cartanMatrix q = a := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · rw [cartanMatrix_self, h.diag]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 (h.nonpos i j hij))
  have hc : q i j * q j i = q i i ^ (-m : ℤ) := by
    rw [← hm, neg_neg]
    exact Units.ext (by simpa using h.mul_eq_zpow i j)
  have hp : ∀ n : ℕ, 0 < n → n ≤ m → q i i ^ n ≠ 1 := by
    intro n h0 hn h1
    have ho := h.neg_lt_orderOf i j hij
    rw [Matrix.of_apply, orderOf_units, hm] at ho
    have hle := orderOf_le_of_pow_eq_one h0 h1
    have hpos := (isOfFinOrder_iff_pow_eq_one.2 ⟨n, h0, h1⟩).orderOf_pos
    omega
  rw [← neg_neg (a i j), hm]
  refine cartanMatrix_eq_neg hij (isCartanRoot_iff.2 (.inr ?_)) fun n hn hr => ?_
  · rw [hc, zpow_neg, zpow_natCast, mul_inv_cancel]
  · obtain h0 | h1 := isCartanRoot_iff.1 hr
    · have hg := mul_geom_sum (q i i : k) (n + 1)
      rw [h0, mul_zero] at hg
      exact hp (n + 1) n.succ_pos hn (Units.ext (by simpa using (sub_eq_zero.1 hg.symm)))
    · refine hp (m - n) (by omega) (by omega) ?_
      rw [hc, zpow_neg, zpow_natCast, mul_inv_eq_one] at h1
      rw [← mul_left_cancel_iff (a := q i i ^ n), ← pow_add, Nat.add_sub_cancel' hn.le, h1, mul_one]

/-- **The reflection of a basis vector**: `αⱼ` goes to `αⱼ - aᵢⱼ αᵢ`. -/
theorem reflection_single (q : I → I → kˣ) (i j : I) :
    reflection q i (Pi.single j 1) = Pi.single j 1 - cartanMatrix q i j • Pi.single i 1 := by
  simp [reflection, Module.reflection_apply]

/-- The reflection at `i` turns `αᵢ` into its negative. -/
theorem reflection_single_self (q : I → I → kˣ) (i : I) :
    reflection q i (Pi.single i 1) = -Pi.single i 1 := by
  rw [reflection_single, cartanMatrix_self, two_smul, sub_add_cancel_left]

/-- The reflection is an involution. -/
theorem reflection_reflection (q : I → I → kˣ) (i : I) (v : I → ℤ) :
    reflection q i (reflection q i v) = v :=
  Module.involutive_reflection _ v

/-- **The entries of the reflected matrix**. -/
theorem reflect_apply (q : I → I → kˣ) (i j l : I) :
    reflect q i j l = q j l * q j i ^ (-cartanMatrix q i l) * q i l ^ (-cartanMatrix q i j) *
      q i i ^ (cartanMatrix q i j * cartanMatrix q i l) := by
  simp only [reflect, reflection_single, sub_eq_add_neg, ← neg_smul, bicharacter_add_left,
    bicharacter_add_right, bicharacter_smul_left, bicharacter_smul_right, bicharacter_single]
  rw [mul_zpow, ← zpow_mul, neg_mul_neg]
  simp only [zpow_neg]
  ac_rfl

/-- **The reflections of a braiding of Cartan type** are twist-equivalent to the braiding. -/
theorem isTwistEquivalent_reflect {q : I → I → kˣ} {a : Matrix I I ℤ}
    (h : (Matrix.of fun i j => (q i j : k)).IsCartanTypeWith a) (i : I) :
    (Matrix.of fun j l => (reflect q i j l : k)).IsTwistEquivalent
      (Matrix.of fun j l => (q j l : k)) := by
  have hc : ∀ j, q i j * q j i = q i i ^ a i j := fun j =>
    Units.ext (by simpa using h.mul_eq_zpow i j)
  have hs : ∀ j l, reflect q i j l * reflect q i l j = q j l * q l j := by
    intro j l
    rw [reflect_apply, reflect_apply, cartanMatrix_eq h]
    calc _ = q j l * q l j * ((q i j * q j i) ^ (-a i l) * (q i l * q l i) ^ (-a i j) *
          (q i i ^ (a i j * a i l) * q i i ^ (a i l * a i j))) := by
          simp only [mul_zpow, zpow_neg, mul_inv]
          ac_rfl
      _ = q j l * q l j := by
          rw [hc, hc, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add, ← zpow_add]
          ring_nf
          simp
  refine ⟨fun j => ?_, fun j l => ?_⟩
  · have hj : reflect q i j j = q j j := by
      rw [reflect_apply, cartanMatrix_eq h]
      calc _ = q j j * ((q i j * q j i) ^ (-a i j) * q i i ^ (a i j * a i j)) := by
            simp only [mul_zpow, zpow_neg, mul_inv]
            ac_rfl
        _ = q j j := by
            rw [hc, ← zpow_mul, ← zpow_add]
            ring_nf
            simp
    simp [hj]
  · simp only [Matrix.of_apply, ← Units.val_mul, hs]

omit [Fintype I] [DecidableEq I] in
/-- The braiding of the quantum superalgebra of `sl(2|1)` with one odd simple root has the Cartan
matrix of type `A₂`. -/
theorem cartanMatrix_super {t : kˣ} (ht : t ≠ 1) :
    cartanMatrix ![![t, t⁻¹], ![1, -1]] = !![2, -1; -1, 2] := by
  have h : ∀ i j : Fin 2, i ≠ j → cartanMatrix ![![t, t⁻¹], ![1, -1]] i j = -1 := fun i j hij => by
    refine (cartanMatrix_eq_neg hij (m := 1) (isCartanRoot_iff.2 ?_)
      fun n hn h => ?_).trans (by simp)
    · fin_cases i <;> fin_cases j <;> simp_all [Finset.sum_range_succ]
    · obtain rfl := Nat.lt_one_iff.1 hn
      have h' := isCartanRoot_iff.1 h
      fin_cases i <;> fin_cases j <;> simp_all
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanMatrix_self, h]

omit [Fintype I] [DecidableEq I] in
/-- **The reflection at the odd root** gives the other braiding of `sl(2|1)`, in which both simple
roots are odd. -/
theorem reflect_super {t : kˣ} (ht : t ≠ 1) :
    reflect ![![t, t⁻¹], ![1, -1]] 1 = ![![-1, -t], ![-1, -1]] := by
  funext j l
  rw [reflect_apply, cartanMatrix_super ht]
  fin_cases j <;> fin_cases l <;> simp [pow_succ]

omit [Fintype I] [DecidableEq I] in
/-- The two braidings of `sl(2|1)` are not twist-equivalent. -/
theorem not_isTwistEquivalent_reflect_super {t : kˣ} (ht : t ≠ 1) (ht' : (t : k) ≠ -1) :
    ¬ (Matrix.of fun j l => (reflect ![![t, t⁻¹], ![1, -1]] 1 j l : k)).IsTwistEquivalent
      (Matrix.of fun j l => ((![![t, t⁻¹], ![1, -1]] : Fin 2 → Fin 2 → kˣ) j l : k)) := by
  intro h
  have h0 := h.1 0
  rw [reflect_super ht] at h0
  exact ht' (by simpa using h0.symm)

theorem reflect_self (q : I → I → kˣ) (i : I) : reflect q i i i = q i i := by
  rw [reflect_apply, cartanMatrix_self, ← zpow_one_add, ← zpow_add, ← zpow_add]
  norm_num

theorem reflect_mul_reflect (q : I → I → kˣ) (i j : I) :
    reflect q i i j * reflect q i j i =
      (q i j * q j i)⁻¹ * q i i ^ (2 * cartanMatrix q i j) := by
  rw [reflect_apply, reflect_apply, cartanMatrix_self]
  generalize q i i = p, q i j = x, q j i = y, cartanMatrix q i j = a
  calc _ = x * x ^ (-2 : ℤ) * (y * y ^ (-2 : ℤ)) *
        (p ^ (-a) * p ^ (2 * a) * (p ^ (-a) * p ^ (a * 2))) := by ac_rfl
    _ = _ := by
      rw [← zpow_one_add, ← zpow_one_add, ← zpow_add, ← zpow_add, ← zpow_add, ← mul_zpow]
      ring_nf
      rw [zpow_neg_one]

/-- The reflected matrix has the same row of the Cartan matrix, if the entries of the row exist. -/
theorem cartanMatrix_reflect {q : I → I → kˣ} {i : I}
    (h : ∀ j, j ≠ i → ∃ m, (Matrix.of q).IsCartanRoot i j m) (j : I) :
    cartanMatrix (reflect q i) i j = cartanMatrix q i j := by
  classical
  obtain rfl | hij := eq_or_ne i j
  · rw [cartanMatrix_self, cartanMatrix_self]
  obtain ⟨m, hm, hn⟩ : ∃ m, (Matrix.of q).IsCartanRoot i j m ∧
      ∀ n < m, ¬ (Matrix.of q).IsCartanRoot i j n :=
    ⟨Nat.find (h j hij.symm), Nat.find_spec (h j hij.symm), fun n hn => Nat.find_min _ hn⟩
  have hr := reflect_mul_reflect q i j
  rw [cartanMatrix_eq_neg hij hm hn] at hr ⊢
  have hm' := isCartanRoot_iff.1 hm
  refine cartanMatrix_eq_neg hij (isCartanRoot_iff.2 ?_) fun n hnm hc => ?_
  · rw [reflect_self, hr]
    refine hm'.imp_right fun h1 => ?_
    rw [inv_eq_of_mul_eq_one_left h1, ← zpow_natCast, ← zpow_add, ← zpow_add]
    ring_nf
    simp
  · rw [isCartanRoot_iff, reflect_self, hr] at hc
    obtain h0 | h1 := hc
    · exact hn n hnm (isCartanRoot_iff.2 (.inl h0))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have hq : q i j * q j i = q i i ^ (n : ℤ) * q i i ^ (2 * -((n + d + 1 : ℕ) : ℤ)) := by
      rw [mul_left_comm, inv_mul_eq_one] at h1
      rw [h1, zpow_natCast]
    rw [hq] at hm'
    obtain h0 | h2 := hm'
    · refine hn d (by omega) (isCartanRoot_iff.2 (.inr ?_))
      have hg := mul_geom_sum (q i i : k) (n + d + 1 + 1)
      rw [h0, mul_zero] at hg
      have hg' : q i i ^ (n + d + 1 + 1) = 1 := Units.ext (by simpa using (sub_eq_zero.1 hg.symm))
      rw [hq, ← zpow_natCast, ← zpow_add, ← zpow_add, ← inv_eq_one, ← zpow_neg, ← hg',
        ← zpow_natCast]
      congr 1
      push_cast
      ring
    · have h3 : q i i ^ (d + 1) = 1 := by
        rw [← zpow_natCast, ← zpow_add, ← zpow_add, ← inv_eq_one, ← zpow_neg] at h2
        rw [← h2, ← zpow_natCast]
        congr 1
        push_cast
        ring
      by_cases hp : q i i = 1
      · exact hn 0 (by omega) (isCartanRoot_iff.2 (.inr (by rw [hq, hp]; simp)))
      · refine hn d (by omega) (isCartanRoot_iff.2 (.inl ?_))
        have hg := mul_geom_sum (q i i : k) (d + 1)
        rw [← Units.val_pow_eq_pow_val, h3, Units.val_one, sub_self] at hg
        exact (mul_eq_zero.1 hg).resolve_left (sub_ne_zero.2 (by simpa using hp))

/-- **Reflecting twice** at the same place gives the braiding back. -/
theorem reflect_reflect {q : I → I → kˣ} {i : I}
    (h : ∀ j, j ≠ i → ∃ m, (Matrix.of q).IsCartanRoot i j m) :
    reflect (reflect q i) i = q := by
  have hr : ∀ j, reflection (reflect q i) i (Pi.single j 1) = reflection q i (Pi.single j 1) :=
    fun j => by rw [reflection_single, reflection_single, cartanMatrix_reflect h]
  have hb : (fun v w => bicharacter q (reflection q i v) (reflection q i w)) =
      bicharacter (reflect q i) :=
    eq_bicharacter _ _ (fun v v' w => by rw [map_add, bicharacter_add_left])
      (fun v w w' => by rw [map_add, bicharacter_add_right]) fun _ _ => rfl
  funext j l
  rw [reflect, hr, hr, ← hb]
  simp only [reflection_reflection, bicharacter_single]

section ArithmeticRootSystem

variable {A : Type*} (R : ArithmeticRootSystem k I A) (a : A)

/-- **In an arithmetic root system** the Cartan matrix of each braiding is that of the object. -/
theorem cartanMatrix_bichar : cartanMatrix (fun i j => R.bichar a i j) = R.cartan a := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · rw [cartanMatrix_self, (R.cartan_isGeneralizedCartan a).diag]
  rw [cartanMatrix_eq_neg hij (R.cartan_isCartanRoot a i j hij) (R.cartan_minimal a i j hij)]
  have h := (R.cartan_isGeneralizedCartan a).nonpos i j hij
  omega

/-- The reflections of the braidings are those of the system. -/
theorem reflection_bichar (i : I) (v : I → ℤ) :
    reflection (fun i j => R.bichar a i j) i v = R.reflection i a v := by
  simp [reflection, Module.reflection_apply, cartanMatrix_bichar, Matrix.mulVec, dotProduct]

/-- The reflected braiding is the braiding of the reflected object. -/
theorem reflect_bichar (i j l : I) :
    reflect (fun i j => R.bichar a i j) i j l = R.bichar (R.r i a) j l := by
  rw [R.bichar_r, reflect, reflection_bichar, reflection_bichar]
  rfl

end ArithmeticRootSystem

end Published3.DiagonalBraidingSanity
