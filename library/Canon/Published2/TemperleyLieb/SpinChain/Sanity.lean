import Canon.Export.Invariant.TLTensorAction
import Canon.Published2.TemperleyLieb.Relations.Sanity
import Canon.Published2.TemperleyLieb.SpinChain

/-!
# Tests for the operators of the six-vertex model

Values: the matrix on two spins, the generators of the official action `Export.tlTensorAction` of
the Temperley–Lieb algebra, the exchange of two spins.

Properties: the operators satisfy the Temperley–Lieb relations exactly when the two entries on the
diagonal are inverse to each other; the signs off the diagonal depend on the basis.
-/

namespace Published2.TemperleyLiebSpinChainSanity

open Published2.TemperleyLieb Published2.TemperleyLiebRelationsSanity

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The operator of a chain of two spins, on the four states. -/
theorem spinOperator_two (u v : R) (f : (Fin 2 → Fin 2) → R) :
    spinOperator u v 0 Nat.one_lt_two f ![0, 0] = 0 ∧
    spinOperator u v 0 Nat.one_lt_two f ![0, 1] = u * f ![0, 1] + f ![1, 0] ∧
    spinOperator u v 0 Nat.one_lt_two f ![1, 0] = f ![0, 1] + v * f ![1, 0] ∧
    spinOperator u v 0 Nat.one_lt_two f ![1, 1] = 0 := by
  have h1 : (![0, 1] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0] := by decide
  have h2 : (![1, 0] : Fin 2 → Fin 2) ∘ Equiv.swap 0 1 = ![0, 1] := by decide
  refine ⟨rfl, congrArg (u * f ![0, 1] + f ·) h1, ?_, rfl⟩
  rw [add_comm]
  exact congrArg (v * f ![1, 0] + f ·) h2

/-- The operators with inverse elements `-ζ` and `-ζ⁻¹` are the generators of the official action
`Export.tlTensorAction` of the Temperley–Lieb algebra on a tensor power. -/
theorem tlTensorAction_e (ζ : Rˣ) (i : Fin (n - 1)) :
    Export.tlTensorAction ζ n (TemperleyLieb.e R _ n i) =
      spinOperator (-(ζ : R)) (-((ζ⁻¹ : Rˣ) : R)) i (Nat.add_lt_of_lt_sub i.2) := by
  have hab : Export.leftPos i ≠ Export.rightPos i := by
    simp [Fin.ext_iff, Export.leftPos, Export.rightPos]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := Export.cupWeight_values ζ
  rw [Export.tlTensorAction, TemperleyLieb.Model.lift_e]
  refine LinearMap.ext fun f => funext fun s => ?_
  have hs : ∀ x y : Fin 2, x = s (Export.leftPos i) → y = s (Export.rightPos i) →
      Export.setLetters s (Export.leftPos i) (Export.rightPos i) x y = s := by
    rintro _ _ rfl rfl
    simp [Export.setLetters]
  have hs' : ∀ x y : Fin 2, x = s (Export.rightPos i) → y = s (Export.leftPos i) →
      Export.setLetters s (Export.leftPos i) (Export.rightPos i) x y =
        s ∘ Equiv.swap (Export.leftPos i) (Export.rightPos i) := by
    rintro _ _ rfl rfl
    funext k
    simp only [Export.setLetters, Function.update_apply, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  rw [Export.cupCapOp_apply]
  change _ = if s (Export.leftPos i) = s (Export.rightPos i) then 0
    else (if s (Export.leftPos i) = 0 then -(ζ : R) else -((ζ⁻¹ : Rˣ) : R)) * f s +
      f (s ∘ Equiv.swap (Export.leftPos i) (Export.rightPos i))
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h2 (s (Export.leftPos i)) with ha | ha <;> rcases h2 (s (Export.rightPos i)) with hb | hb
  · rw [ha, hb, h₀, zero_mul, if_pos rfl]
  · rw [hs 0 1 ha.symm hb.symm, hs' 1 0 hb.symm ha.symm, ha, hb, h₁, if_neg zero_ne_one, if_pos rfl]
    linear_combination (f (s ∘ Equiv.swap (Export.leftPos i) (Export.rightPos i))) * ζ.mul_inv
  · rw [hs 1 0 ha.symm hb.symm, hs' 0 1 hb.symm ha.symm, ha, hb, h₂, if_neg one_ne_zero,
      if_neg one_ne_zero]
    ring
  · rw [ha, hb, h₃, zero_mul, if_pos rfl]

/-- The operators of a chain satisfy the Temperley–Lieb relations exactly when the two elements are
inverse to each other. -/
theorem relations_iff (u v : R) (N : ℕ) :
    Relations (u + v) (fun i : Fin (N + 1) =>
      spinOperator (n := N + 2) u v i (Nat.succ_lt_succ i.2)) ↔ u * v = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let s : Fin (N + 2) → Fin 2 := Function.update 0 0 1
    have h0 : s 0 = 1 := Function.update_self _ _ _
    have h1 : s 1 = 0 := Function.update_of_ne Fin.zero_lt_one.ne' _ _
    have h3 : (s ∘ Equiv.swap 0 1) 0 = 0 := by rw [Function.comp_apply, Equiv.swap_apply_left, h1]
    have h4 : (s ∘ Equiv.swap 0 1) 1 = 1 := by rw [Function.comp_apply, Equiv.swap_apply_right, h0]
    have h5 : (s ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = s := by
      funext k
      simp
    let T := spinOperator (n := N + 2) u v 0 (Nat.succ_lt_succ N.succ_pos)
    have hs : ∀ f, T f s = v * f s + f (s ∘ Equiv.swap 0 1) := fun f => by
      change (if s 0 = s 1 then 0 else (if s 0 = 0 then u else v) * f s +
        f (s ∘ Equiv.swap 0 1)) = _
      rw [h0, h1, if_neg one_ne_zero, if_neg one_ne_zero]
    have ht : ∀ f, T f (s ∘ Equiv.swap 0 1) = u * f (s ∘ Equiv.swap 0 1) + f s := fun f => by
      change (if (s ∘ Equiv.swap 0 1) 0 = (s ∘ Equiv.swap 0 1) 1 then 0 else
        (if (s ∘ Equiv.swap 0 1) 0 = 0 then u else v) * f (s ∘ Equiv.swap 0 1) +
          f ((s ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1)) = _
      rw [h3, h4, if_neg zero_ne_one, if_pos rfl, h5]
    have h6 := congrFun (LinearMap.congr_fun (h.mul_self 0) (Pi.single s 1)) s
    change T (T (Pi.single s 1)) s = (u + v) * T (Pi.single s 1) s at h6
    have h7 : (s ∘ Equiv.swap 0 1) ≠ s := fun h =>
      zero_ne_one (h3.symm.trans ((congrFun h 0).trans h0))
    rw [hs, hs, ht, Pi.single_eq_same, Pi.single_eq_of_ne h7] at h6
    linear_combination -h6
  · obtain ⟨ζ, rfl, rfl⟩ : ∃ ζ : Rˣ, u = -(ζ : R) ∧ v = -((ζ⁻¹ : Rˣ) : R) :=
      ⟨⟨-u, -v, by rw [neg_mul_neg, h], by rw [neg_mul_neg, mul_comm, h]⟩, (neg_neg u).symm,
        (neg_neg v).symm⟩
    have h1 : Relations (-(ζ : R) - ((ζ⁻¹ : Rˣ) : R)) (TemperleyLieb.e R _ (N + 2)) :=
      ⟨TemperleyLieb.Model.e_mul_self _ _, TemperleyLieb.Model.e_mul_e_mul_e _ _, fun i j hij =>
        (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R _ (N + 2))
          (Or.inr (Or.inr ⟨i, j, hij, rfl, rfl⟩))).trans (map_mul _ _ _))⟩
    have h2 := relations_map h1 (Export.tlTensorAction ζ (N + 2))
    simp only [tlTensorAction_e] at h2
    rw [← sub_eq_add_neg]
    exact h2

/-- The sign of a state: the product of `(-1) ^ k` over the positions `k` of the spins `1`. -/
private def sign (s : Fin n → Fin 2) : ℤˣ :=
  ∏ k : Fin n, (-1) ^ ((k : ℕ) * s k)

/-- Exchanging two different neighbouring spins changes the sign of a state. -/
private theorem sign_comp_swap {a b : Fin n} (hab : (a : ℕ) + 1 = b) {s : Fin n → Fin 2}
    (h : s a ≠ s b) : sign (s ∘ Equiv.swap a b) = -sign s := by
  have h1 : sign (s ∘ Equiv.swap a b) = ∏ k : Fin n, (-1) ^ ((Equiv.swap a b k : ℕ) * s k) := by
    rw [sign, ← Equiv.prod_comp (Equiv.swap a b)]
    simp
  have h2 : ∀ k : Fin n, ((-1) ^ ((Equiv.swap a b k : ℕ) * s k) : ℤˣ) =
      (-1) ^ ((k : ℕ) * s k) * ((if k = a then (-1) ^ (s a : ℕ) else 1) *
        if k = b then (-1) ^ (s b : ℕ) else 1) := by
    intro k
    have hne : a ≠ b := fun h => by omega
    rw [Equiv.swap_apply_def]
    split_ifs with h3 h4 h4
    · exact absurd (h3.symm.trans h4) hne
    · rw [h3, ← hab, add_mul, one_mul, pow_add, mul_one]
    · rw [h4, ← hab, add_mul, one_mul, pow_add, one_mul, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    · rw [mul_one, mul_one]
  rw [h1, Finset.prod_congr rfl fun k _ => h2 k, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _), ← pow_add]
  have h3 : ∀ x y : Fin 2, x ≠ y → ((-1) ^ ((x : ℕ) + y) : ℤˣ) = -1 := by decide
  rw [h3 _ _ h, mul_neg, mul_one]
  rfl

/-- **The matrix of Pasquier and Saleur**: when the basis vectors change their signs, the entries
off the diagonal do. -/
theorem exists_sign (n : ℕ) : ∃ ε : (Fin n → Fin 2) → ℤˣ, ∀ (u v : R) (i : ℕ) (h : i + 1 < n)
    (f : (Fin n → Fin 2) → R) (s : Fin n → Fin 2),
    spinOperator u v i h (fun t => ε t • f t) s = -(ε s • spinOperator (-u) (-v) i h f s) := by
  refine ⟨sign, fun u v i h f s => ?_⟩
  change (if s ⟨i, Nat.lt_of_succ_lt h⟩ = s ⟨i + 1, h⟩ then 0 else
    (if s ⟨i, Nat.lt_of_succ_lt h⟩ = 0 then u else v) * (sign s • f s) +
      sign (s ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩) •
        f (s ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩)) =
    -(sign s • if s ⟨i, Nat.lt_of_succ_lt h⟩ = s ⟨i + 1, h⟩ then 0 else
      (if s ⟨i, Nat.lt_of_succ_lt h⟩ = 0 then -u else -v) * f s +
        f (s ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩))
  by_cases h1 : s ⟨i, Nat.lt_of_succ_lt h⟩ = s ⟨i + 1, h⟩
  · rw [if_pos h1, if_pos h1, smul_zero, neg_zero]
  · rw [if_neg h1, if_neg h1, sign_comp_swap rfl h1]
    split_ifs <;> simp only [Units.smul_def, Units.val_neg, zsmul_eq_mul, Int.cast_neg] <;> ring

/-- For `u = v = -1`, the case of the isotropic chain, the operator exchanges the two spins and
subtracts the identity. -/
theorem spinOperator_neg_one (i : ℕ) (h : i + 1 < n) (f : (Fin n → Fin 2) → R) (s : Fin n → Fin 2) :
    spinOperator (-1) (-1) i h f s =
      f (s ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩) - f s := by
  change (if s ⟨i, Nat.lt_of_succ_lt h⟩ = s ⟨i + 1, h⟩ then 0 else
    (if s ⟨i, Nat.lt_of_succ_lt h⟩ = 0 then -1 else -1) * f s +
      f (s ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩)) = _
  split_ifs with h1
  · have h2 : s ∘ Equiv.swap ⟨i, Nat.lt_of_succ_lt h⟩ ⟨i + 1, h⟩ = s := by
      funext k
      rw [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h3 h4
      · rw [h3, h1]
      · rw [h4, h1]
      · rfl
    rw [h2, sub_self]
  · ring
  · ring

end Published2.TemperleyLiebSpinChainSanity
