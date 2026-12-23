/-
Tests of the product over the roots in the Hilbert series of a Nichols algebra.
-/
import Canon.Published3.Hopf.WeylReflection.Sanity
import Canon.Published3.Nichols.Algebra.Sanity
import Canon.Published3.Nichols.RootProduct
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Tests of the product over the roots

* The roots of a word are roots of the arithmetic root system, if there is one.
* The height of a root is the order of the value of the bicharacter, if this is not `1`.
* The factor of a simple root counts the powers of a generator of the Nichols algebra.
* The roots and the product for the quantum superalgebra of `sl(2|1)`.
-/

namespace Published3.RootProductSanity

open DiagonalBraiding DiagonalBraidingSanity

section General

variable {I k : Type*} [Field k] [DecidableEq I] [Fintype I]

/-- **In an arithmetic root system** the roots of a word are roots of the system. -/
theorem mem_roots_of_mem_wordRoots {A : Type*} (R : ArithmeticRootSystem k I A) (a : A)
    (w : List I) : ∀ β ∈ wordRoots (fun i j => R.bichar a i j) w, β ∈ R.roots a := by
  induction w generalizing a with
  | nil => simp [wordRoots]
  | cons i w ih =>
    intro β hβ
    rw [wordRoots, List.mem_cons, List.mem_map] at hβ
    obtain rfl | ⟨γ, hγ, rfl⟩ := hβ
    · simpa using (R.smul_single_mem_iff a i 1).2 (Or.inl rfl)
    · have h1 : reflect (fun i j => R.bichar a i j) i = fun j l => R.bichar (R.r i a) j l :=
        funext₂ (reflect_bichar R a i)
      rw [h1] at hγ
      obtain ⟨δ, hδ, rfl⟩ := (R.image_reflection a i).symm ▸ ih _ γ hγ
      rwa [← reflection_bichar, reflection_reflection]

omit [DecidableEq I] in
/-- **The height of a root is an order**, unless the value of the bicharacter is `1`. -/
theorem rootHeight_eq_orderOf {q : I → I → kˣ} {β : I → ℤ} (h : bicharacter q β β ≠ 1) :
    rootHeight q β = orderOf (bicharacter q β β) := by
  have h1 : ∀ N, ∑ m ∈ Finset.range N, (bicharacter q β β : k) ^ m = 0 ↔
      bicharacter q β β ^ N = 1 := fun N => by
    have h2 : (bicharacter q β β : k) ≠ 1 := fun h' => h (Units.ext h')
    rw [geom_sum_eq h2, div_eq_zero_iff, or_iff_left (sub_ne_zero.2 h2), sub_eq_zero,
      Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  simp only [rootHeight, h1]
  by_cases hf : IsOfFinOrder (bicharacter q β β)
  · exact le_antisymm (Nat.sInf_le ⟨hf.orderOf_pos, pow_orderOf_eq_one _⟩)
      (le_csInf ⟨_, hf.orderOf_pos, pow_orderOf_eq_one _⟩ fun N hN =>
        orderOf_le_of_pow_eq_one hN.1 hN.2)
  · rw [orderOf_eq_zero hf, Nat.sInf_eq_zero]
    exact Or.inr (Set.eq_empty_of_forall_notMem fun N hN =>
      hf (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN.1, hN.2⟩))

/-- **The height of a simple root** is the number of powers of the generator that are not zero in
the Nichols algebra. -/
theorem lt_rootHeight_iff {q : I → I → kˣ} {i : I} (h : rootHeight q (Pi.single i 1) ≠ 0) (n : ℕ) :
    n < rootHeight q (Pi.single i 1) ↔
      Ideal.Quotient.mk (nicholsIdeal q) (FreeAlgebra.ι k i ^ n) ≠ 0 := by
  rw [rootHeight, bicharacter_single] at h ⊢
  have hs := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero h))
  rw [← not_le, not_iff_not, Ideal.Quotient.eq_zero_iff_mem, NicholsAlgebraTests.pow_mem_iff]
  refine ⟨fun hn => ⟨_, lt_of_lt_of_le (Nat.sub_one_lt h) hn, ?_⟩,
    fun ⟨m, hm, h0⟩ => le_trans (Nat.sInf_le ⟨m.succ_pos, h0⟩) hm⟩
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]
  exact hs.2

/-- The product for one letter: the Hilbert series of the subalgebra of one generator. -/
theorem rootProduct_singleton (q : I → I → kˣ) (i : I) : rootProduct q [i] =
    ∑ m ∈ Finset.range (rootHeight q (Pi.single i 1)),
      AddMonoidAlgebra.single (m • Pi.single i 1) 1 := by
  simp [rootProduct, wordRoots]

/-- The bicharacter of the reflected braiding. -/
theorem bicharacter_reflect (q : I → I → kˣ) (i : I) (v w : I → ℤ) :
    bicharacter (reflect q i) v w = bicharacter q (reflection q i v) (reflection q i w) :=
  (congrFun₂ (eq_bicharacter (reflect q i)
    (fun v w => bicharacter q (reflection q i v) (reflection q i w))
    (fun v v' w => by rw [map_add, bicharacter_add_left])
    (fun v w w' => by rw [map_add, bicharacter_add_right]) fun _ _ => rfl) v w).symm

/-- **The product is recursive**: after the first letter it is the reflected product of the
reflected braiding. -/
theorem rootProduct_cons (q : I → I → kˣ) (i : I) (w : List I) : rootProduct q (i :: w) =
    rootProduct q [i] * AddMonoidAlgebra.mapDomainRingHom ℤ
      (reflection q i).toLinearMap.toAddMonoidHom (rootProduct (reflect q i) w) := by
  rw [rootProduct_singleton, rootProduct, wordRoots, List.map_cons, List.prod_cons, rootProduct,
    map_list_prod, List.map_map, List.map_map]
  congr 3
  funext β
  have h : rootHeight q (reflection q i β) = rootHeight (reflect q i) β := by
    simp only [rootHeight, bicharacter_reflect]
  rw [Function.comp_apply, Function.comp_apply, map_sum, h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_nsmul]
  exact AddMonoidAlgebra.mapDomain_single.symm

end General

section Super

variable {k : Type} [Field k] {t : kˣ}

/-- The second braiding of the quantum superalgebra of `sl(2|1)` has the Cartan matrix of type
`A₂`. -/
theorem cartanMatrix_super' (ht : t ≠ 1) :
    cartanMatrix ![![-1, -t], ![-1, -1]] = !![2, -1; -1, 2] := by
  have h : ∀ i j : Fin 2, i ≠ j → cartanMatrix ![![-1, -t], ![-1, -1]] i j = -1 := fun i j hij => by
    refine (cartanMatrix_eq_neg hij (m := 1) (isCartanRoot_iff.2 ?_)
      fun n hn h => ?_).trans (by simp)
    · fin_cases i <;> fin_cases j <;> simp_all [Finset.sum_range_succ]
    · obtain rfl := Nat.lt_one_iff.1 hn
      have h' := isCartanRoot_iff.1 h
      fin_cases i <;> fin_cases j <;> simp_all
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanMatrix_self, h]

/-- **The positive roots of `sl(2|1)`**, from the word that begins with the odd simple root. -/
theorem wordRoots_super (ht : t ≠ 1) :
    wordRoots ![![t, t⁻¹], ![1, -1]] [1, 0, 1] = [![0, 1], ![1, 1], ![1, 0]] := by
  have h1 : (Pi.single 0 1 : Fin 2 → ℤ) = ![1, 0] := by decide
  have h2 : (Pi.single 1 1 : Fin 2 → ℤ) = ![0, 1] := by decide
  have h3 : reflection ![![t, t⁻¹], ![1, -1]] 1 ![1, 0] = ![1, 1] := by
    rw [← h1, reflection_single, cartanMatrix_super ht]
    decide
  have h4 : reflection ![![-1, -t], ![-1, -1]] 0 ![0, 1] = ![1, 1] := by
    rw [← h2, reflection_single, cartanMatrix_super' ht]
    decide
  have h5 : reflection ![![t, t⁻¹], ![1, -1]] 1 ![1, 1] = ![1, 0] := by
    rw [← h3, reflection_reflection]
  simp only [wordRoots, reflect_super ht, h1, h2, h3, h4, h5, List.map_cons, List.map_nil]

/-- The height of an odd root is `2`, also in characteristic two. -/
theorem rootHeight_eq_two {I : Type} [Fintype I] {q : I → I → kˣ} {β : I → ℤ}
    (h : bicharacter q β β = -1) : rootHeight q β = 2 := by
  rw [rootHeight, h]
  refine le_antisymm (Nat.sInf_le ⟨two_pos, by simp [Finset.sum_range_succ]⟩)
    (le_csInf ⟨2, two_pos, by simp [Finset.sum_range_succ]⟩ fun N hN => ?_)
  by_contra h1
  obtain rfl : N = 1 := by have := hN.1; omega
  simpa using hN.2

/-- **The Hilbert series for `sl(2|1)`**, with two odd roots and one even root. -/
theorem rootProduct_super (ht : t ≠ 1) : rootProduct ![![t, t⁻¹], ![1, -1]] [1, 0, 1] =
    (1 + AddMonoidAlgebra.single ![0, 1] 1) * ((1 + AddMonoidAlgebra.single ![1, 1] 1) *
      ∑ m ∈ Finset.range (orderOf t), AddMonoidAlgebra.single ![(m : ℤ), 0] 1) := by
  have h1 : bicharacter ![![t, t⁻¹], ![1, -1]] ![0, 1] ![0, 1] = -1 := by
    simp [bicharacter, Matrix.bicharacter, Fin.prod_univ_two]
  have h2 : bicharacter ![![t, t⁻¹], ![1, -1]] ![1, 1] ![1, 1] = -1 := by
    simp [bicharacter, Matrix.bicharacter, Fin.prod_univ_two]
  have h3 : bicharacter ![![t, t⁻¹], ![1, -1]] ![1, 0] ![1, 0] = t := by
    simp [bicharacter, Matrix.bicharacter, Fin.prod_univ_two]
  have h4 : rootHeight ![![t, t⁻¹], ![1, -1]] ![1, 0] = orderOf t := by
    rw [rootHeight_eq_orderOf (h3.symm ▸ ht), h3]
  have h5 : ∀ β : Fin 2 → ℤ, ∑ m ∈ Finset.range 2, AddMonoidAlgebra.single (m • β) (1 : ℤ) =
      1 + AddMonoidAlgebra.single β 1 := fun β => by
    rw [Finset.sum_range_succ, Finset.sum_range_one, zero_smul, one_smul]
    rfl
  have h6 : ∀ m : ℕ, m • (![1, 0] : Fin 2 → ℤ) = ![(m : ℤ), 0] := fun m => by
    ext i
    fin_cases i <;> simp
  rw [rootProduct, wordRoots_super ht]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    rootHeight_eq_two h1, rootHeight_eq_two h2, h4, h5, h6]

/-- **The Hilbert series of the exterior algebra** on one generator. -/
theorem rootProduct_exterior : rootProduct (fun _ _ : Unit => (-1 : ℚˣ)) [()] =
    1 + AddMonoidAlgebra.single (fun _ => 1) 1 := by
  have h1 : (Pi.single () 1 : Unit → ℤ) = fun _ => 1 := by decide
  rw [rootProduct_singleton, rootHeight_eq_two (by rw [bicharacter_single]), h1,
    Finset.sum_range_succ, Finset.sum_range_one, zero_smul, one_smul]
  rfl

end Super

end Published3.RootProductSanity
