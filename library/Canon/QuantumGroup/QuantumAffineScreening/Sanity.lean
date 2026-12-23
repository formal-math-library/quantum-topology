/-
Tests for the screening operators.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.QuantumAffineScreening

/-!
# Tests for screening operators

The values on variables, the Leibniz rule and the uniqueness that they give, the relations of the
module, and for quantum affine `sl(2)` that `Y_a + Y_{a q²}⁻¹` is killed and `Y_a` is not; for
`q_i` not a root of unity the module is free on the classes modulo `q_i^{2ℤ}`, which fails at
`q = 1`.
-/

namespace QuantumGroup

namespace QuantumAffineScreeningSanity

open QuantumGroup.QuantumAffine

universe u

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The class of `P S_{i,x}`. -/
noncomputable def symb (i : I) (x : ℂˣ) (P : QCharacterRing I) : ScreeningModule C q i :=
  Submodule.Quotient.mk (Finsupp.single x P)

/-- Value. `S_i` sends a monomial to itself times the sum of its symbols. -/
theorem screeningOperator_single (i : I) (m : I × ℂˣ →₀ ℤ) (c : ℤ) :
    screeningOperator C q i (AddMonoidAlgebra.single m c) = c • screeningValue C q i m := by
  simp [screeningOperator]

/-- Value. `S_i Y_{j,a} = δ_{ij} Y_{i,a} S_{i,a}`. -/
theorem screeningOperator_variable (i j : I) (a : ℂˣ) :
    screeningOperator C q i (AddMonoidAlgebra.single (Finsupp.single (j, a) 1) 1) =
      if j = i then symb C q i a (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1) else 0 := by
  rw [screeningOperator_single, one_smul, screeningValue, Finsupp.sum_single_index (by simp)]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- The screening operator satisfies the Leibniz rule. -/
theorem screeningOperator_mul (i : I) (P Q : QCharacterRing I) :
    screeningOperator C q i (P * Q) =
      P • screeningOperator C q i Q + Q • screeningOperator C q i P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_smul, smul_add]; abel
  | single m c =>
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, add_smul, smul_add]; abel
    | single n d =>
      rw [AddMonoidAlgebra.single_mul_single, screeningOperator_single, screeningOperator_single,
        screeningOperator_single]
      simp only [screeningValue, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
      congr 1
      rw [Finsupp.sum_add_index' (fun x => by split <;> simp) (fun x b₁ b₂ => by
        split <;> simp), Finsupp.smul_sum, Finsupp.smul_sum, Finsupp.smul_sum, Finsupp.smul_sum,
        smul_add, Finsupp.smul_sum, Finsupp.smul_sum, add_comm]
      congr 1 <;> refine Finsupp.sum_congr fun x _ => ?_ <;> split_ifs <;>
        simp [AddMonoidAlgebra.single_mul_single, Finsupp.smul_single, mul_assoc,
          mul_left_comm, add_comm]

/-- Leibniz and the values on the variables determine the operator. -/
theorem screeningOperator_unique (i : I) (D : QCharacterRing I →+ ScreeningModule C q i)
    (hD : ∀ P Q, D (P * Q) = P • D Q + Q • D P)
    (hvar : ∀ j a, D (AddMonoidAlgebra.single (Finsupp.single (j, a) 1) 1) =
      if j = i then symb C q i a (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1) else 0) :
    ∀ P, D P = screeningOperator C q i P := by
  have h1 : D 1 = screeningOperator C q i 1 := by
    have a := hD 1 1
    have b := screeningOperator_mul C q i 1 1
    rw [mul_one, one_smul] at a b
    rw [left_eq_add.1 a, left_eq_add.1 b]
  have hmono : ∀ m : I × ℂˣ →₀ ℤ, D (AddMonoidAlgebra.single m 1) =
      screeningOperator C q i (AddMonoidAlgebra.single m 1) := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => simpa [AddMonoidAlgebra.one_def] using h1
    | add m n hm hn =>
      have : (AddMonoidAlgebra.single (m + n) 1 : QCharacterRing I) =
          AddMonoidAlgebra.single m 1 * AddMonoidAlgebra.single n 1 := by
        simp [AddMonoidAlgebra.single_mul_single]
      rw [this, hD, screeningOperator_mul, hm, hn]
    | single x t =>
      obtain ⟨j, a⟩ := x
      let Y : ℤ → QCharacterRing I := fun t => AddMonoidAlgebra.single (Finsupp.single (j, a) t) 1
      have hY : ∀ s t, Y (s + t) = Y s * Y t := fun s t => by
        simp [Y, AddMonoidAlgebra.single_mul_single]
      have h0 : Y 0 = 1 := by simp [Y, AddMonoidAlgebra.one_def]
      have hv : D (Y 1) = screeningOperator C q i (Y 1) :=
        (hvar j a).trans (screeningOperator_variable C q i j a).symm
      have hinv : D (Y (-1)) = screeningOperator C q i (Y (-1)) := by
        have hu : Y (-1) * Y 1 = 1 := by rw [← hY, neg_add_cancel, h0]
        have ea := hD (Y (-1)) (Y 1)
        have eb := screeningOperator_mul C q i (Y (-1)) (Y 1)
        rw [hu, h1] at ea
        rw [hu] at eb
        rw [eb, hv] at ea
        have := congrArg (Y (-1) • ·) (add_left_cancel ea)
        simpa [smul_smul, hu] using this.symm
      change D (Y t) = screeningOperator C q i (Y t)
      induction t with
      | zero => rwa [h0]
      | succ t ih => rw [hY, hD, screeningOperator_mul, ih, hv]
      | pred t ih => rw [sub_eq_add_neg, hY, hD, screeningOperator_mul, ih, hinv]
  intro P
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m c =>
    have : (AddMonoidAlgebra.single m c : QCharacterRing I) = c • AddMonoidAlgebra.single m 1 := by
      simp
    rw [this, map_zsmul, map_zsmul, hmono]

/-- The relation `S_{i,x q_i²} = A_{i,x q_i} S_{i,x}`. -/
theorem screeningModule_relation (i : I) (x : ℂˣ) :
    symb C q i (x * qPow C q i ^ 2) 1 =
      symb C q i x (AddMonoidAlgebra.single (aExponent C q i (x * qPow C q i)) 1) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨x, rfl⟩)

/-- Value. `S_i Y_{j,a}⁻¹ = -δ_{ij} Y_{i,a}⁻¹ S_{i,a}`. -/
theorem screeningOperator_variable_inv (i j : I) (a : ℂˣ) :
    screeningOperator C q i (AddMonoidAlgebra.single (Finsupp.single (j, a) (-1)) 1) =
      if j = i then
        -(Submodule.Quotient.mk (Finsupp.single a
          (AddMonoidAlgebra.single (Finsupp.single (i, a) (-1)) 1)) : ScreeningModule C q i)
      else 0 := by
  rw [screeningOperator_single, one_smul, screeningValue, Finsupp.sum_single_index (by simp)]
  split_ifs with h
  · subst h
    rw [AddMonoidAlgebra.single_neg, Finsupp.single_neg, Submodule.Quotient.mk_neg]
  · rfl

/-- The relations contain each generator and no symbol. -/
theorem screeningRelations_mem_and_not_mem (i : I) (x : ℂˣ) :
    Finsupp.single (x * qPow C q i ^ 2) (1 : QCharacterRing I) -
        Finsupp.single x (AddMonoidAlgebra.single (aExponent C q i (x * qPow C q i)) 1) ∈
      screeningRelations C q i ∧
    Finsupp.single x (1 : QCharacterRing I) ∉ screeningRelations C q i := by
  refine ⟨Submodule.subset_span ⟨x, rfl⟩, ?_⟩
  let ε : QCharacterRing I →+* ℤ := (AddMonoidAlgebra.lift ℤ ℤ (I × ℂˣ →₀ ℤ) 1).toRingHom
  let : Module (QCharacterRing I) ℤ := Module.compHom ℤ ε
  let ψ : (ℂˣ →₀ QCharacterRing I) →ₗ[QCharacterRing I] ℤ :=
    Finsupp.linearCombination (QCharacterRing I) fun _ => (1 : ℤ)
  have hψ : ∀ x P, ψ (Finsupp.single x P) = ε P := fun x P => by
    rw [Finsupp.linearCombination_single]
    exact mul_one (ε P)
  have hle : screeningRelations C q i ≤ ψ.ker := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    simp [hψ, ε]
  intro h
  simpa [hψ] using LinearMap.mem_ker.1 (hle h)

/-- A variable is not killed: there is an additive map that reads the value of `S_i Y_{i,a}` as
one. -/
theorem screeningOperator_variable_ne_zero (i : I) (a : ℂˣ) :
    screeningOperator C q i (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1) ≠ 0 := by
  let ε : QCharacterRing I →+* ℤ := (AddMonoidAlgebra.lift ℤ ℤ (I × ℂˣ →₀ ℤ) 1).toRingHom
  let : Module (QCharacterRing I) ℤ := Module.compHom ℤ ε
  let ψ : (ℂˣ →₀ QCharacterRing I) →ₗ[QCharacterRing I] ℤ :=
    Finsupp.linearCombination (QCharacterRing I) fun _ => (1 : ℤ)
  have hψ : ∀ x P, ψ (Finsupp.single x P) = ε P := fun x P => by
    rw [Finsupp.linearCombination_single]
    exact mul_one (ε P)
  have hle : screeningRelations C q i ≤ ψ.ker := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    simp [hψ, ε]
  intro h
  rw [screeningOperator_variable, if_pos rfl] at h
  have := congrArg ((screeningRelations C q i).liftQ ψ hle) h
  rw [map_zero, symb, Submodule.liftQ_apply, hψ] at this
  simp [ε] at this

/-- The values on `Y_a` and on `Y_{a q²}⁻¹` differ: forgetting the monomials they are `1` and
`-1`. -/
theorem screeningValue_ne (q a : ℂˣ) :
    screeningValue (CartanDatum.typeA 1) q 0 (Finsupp.single (0, a) 1) ≠
      screeningValue (CartanDatum.typeA 1) q 0 (Finsupp.single (0, a * q ^ 2) (-1)) := by
  let ε : QCharacterRing (Fin 1) →+* ℤ :=
    (AddMonoidAlgebra.lift ℤ ℤ (Fin 1 × ℂˣ →₀ ℤ) 1).toRingHom
  let : Module (QCharacterRing (Fin 1)) ℤ := Module.compHom ℤ ε
  let ψ : (ℂˣ →₀ QCharacterRing (Fin 1)) →ₗ[QCharacterRing (Fin 1)] ℤ :=
    Finsupp.linearCombination (QCharacterRing (Fin 1)) fun _ => (1 : ℤ)
  have hψ : ∀ x P, ψ (Finsupp.single x P) = ε P := fun x P => by
    rw [Finsupp.linearCombination_single]
    exact mul_one (ε P)
  have hle : screeningRelations (CartanDatum.typeA 1) q 0 ≤ ψ.ker := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    simp [hψ, ε]
  intro h
  have := congrArg ((screeningRelations (CartanDatum.typeA 1) q 0).liftQ ψ hle) h
  rw [screeningValue, screeningValue, Submodule.liftQ_apply, Submodule.liftQ_apply,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), if_pos rfl, if_pos rfl,
    hψ, hψ] at this
  simp [ε] at this

/-- For `sl(2)` the fundamental q-character `Y_a + Y_{a q²}⁻¹` is killed. -/
theorem screeningOperator_fundamental (q a : ℂˣ) :
    screeningOperator (CartanDatum.typeA 1) q 0
      (AddMonoidAlgebra.single (Finsupp.single (0, a) 1) 1 +
        AddMonoidAlgebra.single (Finsupp.single (0, a * q ^ 2) (-1)) 1) = 0 := by
  have hq : qPow (CartanDatum.typeA 1) q 0 = q := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  have hA : aExponent (CartanDatum.typeA 1) q 0 (a * q) =
      Finsupp.single (0, a) 1 + Finsupp.single (0, a * q ^ 2) 1 := by
    simp [aExponent, _root_.QuantumAffine.rootExponent, CartanDatum.typeA, CartanDatum.ofSymm,
      mul_assoc, pow_two]
  have hrel := screeningModule_relation (CartanDatum.typeA 1) q 0 a
  rw [hq, hA] at hrel
  rw [map_add, screeningOperator_variable, if_pos rfl, screeningOperator_single, one_smul]
  have hneg : screeningValue (CartanDatum.typeA 1) q 0
      (Finsupp.single (0, a * q ^ 2) (-1)) =
      (AddMonoidAlgebra.single (Finsupp.single ((0 : Fin 1), a * q ^ 2) (-1)) (-1) :
        QCharacterRing (Fin 1)) • symb (CartanDatum.typeA 1) q 0 (a * q ^ 2) 1 := by
    rw [screeningValue, Finsupp.sum_single_index (by simp), if_pos rfl, symb,
      ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hneg, hrel, symb, symb, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul, AddMonoidAlgebra.single_mul_single]
  have : Finsupp.single ((0 : Fin 1), a * q ^ 2) (-1 : ℤ) +
      (Finsupp.single (0, a) 1 + Finsupp.single (0, a * q ^ 2) 1) = Finsupp.single (0, a) 1 := by
    rw [Finsupp.single_neg]; abel
  rw [this, ← AddMonoidAlgebra.single_add]
  simp

/-- For `q_i` not a root of unity `𝒴_i` has, for each `a`, a coordinate that is `1` at `S_{i,a}`
and `0` at the symbols outside the class `a q_i^{2ℤ}`. -/
theorem exists_coordinate (i : I) (a : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1) :
    ∃ Φ : ScreeningModule C q i →ₗ[QCharacterRing I] QCharacterRing I,
      (∀ P, Φ (symb C q i a P) = P) ∧
        ∀ b, (∀ k : ℤ, b ≠ a * (qPow C q i ^ 2) ^ k) → ∀ P, Φ (symb C q i b P) = 0 := by
  classical
  set w : ℂˣ := qPow C q i ^ 2 with hw
  have hinj : ∀ k l : ℤ, a * w ^ k = a * w ^ l → k = l := fun k l h => by
    have h1 : w ^ (k - l) = 1 := by rw [zpow_sub, mul_left_cancel h, mul_inv_cancel]
    by_contra hne
    have hd : 2 * (k - l).natAbs ≠ 0 := by omega
    rcases Int.natAbs_eq (k - l) with e | e <;> rw [e] at h1
    · exact hq _ hd (by rwa [pow_mul, ← hw, ← zpow_natCast])
    · exact hq _ hd (by rwa [pow_mul, ← hw, ← zpow_natCast, ← inv_eq_one, ← zpow_neg])
  let A : ℤ → (I × ℂˣ →₀ ℤ) := fun k => aExponent C q i (a * w ^ k * qPow C q i)
  let E : ℤ → (I × ℂˣ →₀ ℤ) := fun k =>
    if 0 ≤ k then ∑ t ∈ Finset.range k.toNat, A t
    else -∑ t ∈ Finset.range (-k).toNat, A (-t - 1)
  have hE : ∀ k, E (k + 1) = E k + A k := fun k => by
    rcases lt_or_ge k 0 with hk | hk
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
      rcases n with _ | n
      · simp [E]
      · have e : (n + 1 + 1 : ℕ) = (-(-((n + 1 : ℕ) : ℤ) - 1)).toNat := by omega
        simp only [E, if_neg (by omega : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ) - 1 + 1)),
          if_neg (not_le.2 hk), ← e, show (-(-((n + 1 : ℕ) : ℤ) - 1 + 1)).toNat = n + 1 by omega,
          Finset.sum_range_succ _ (n + 1)]
        abel
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      simp only [E, if_pos hk, if_pos (by omega : (0 : ℤ) ≤ (n : ℤ) + 1), Int.toNat_natCast,
        show ((n : ℤ) + 1).toNat = n + 1 by omega, Finset.sum_range_succ]
  let φ : ℂˣ → QCharacterRing I := fun x =>
    if h : ∃ k : ℤ, x = a * w ^ k then AddMonoidAlgebra.single (E h.choose) 1 else 0
  have hφ : ∀ k, φ (a * w ^ k) = AddMonoidAlgebra.single (E k) 1 := fun k => by
    have h : ∃ l : ℤ, a * w ^ k = a * w ^ l := ⟨k, rfl⟩
    simp only [φ, dif_pos h, ← hinj _ _ h.choose_spec]
  let ψ := Finsupp.linearCombination (QCharacterRing I) φ
  have hle : screeningRelations C q i ≤ ψ.ker := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, smul_eq_mul]
    by_cases hx : ∃ k : ℤ, x = a * w ^ k
    · obtain ⟨k, rfl⟩ := hx
      rw [hφ, show a * w ^ k * qPow C q i ^ 2 = a * w ^ (k + 1) by
        rw [zpow_add, zpow_one, mul_assoc], hφ, AddMonoidAlgebra.single_mul_single, one_mul, hE,
        add_comm]
    · have hx' : ¬ ∃ k : ℤ, x * qPow C q i ^ 2 = a * w ^ k := fun ⟨k, hk⟩ => hx ⟨k - 1, by
        rw [zpow_sub, zpow_one, ← mul_assoc, ← hk, ← hw, mul_inv_cancel_right]⟩
      simp only [φ, dif_neg hx, dif_neg hx', mul_zero]
  refine ⟨(screeningRelations C q i).liftQ ψ hle, fun P => ?_, fun b hb P => ?_⟩ <;>
    rw [symb, Submodule.liftQ_apply, Finsupp.linearCombination_single, smul_eq_mul]
  · have h0 := hφ 0
    rw [zpow_zero, mul_one] at h0
    simp [h0, E, ← AddMonoidAlgebra.one_def]
  · simp only [φ, dif_neg (not_exists.2 hb), mul_zero]

/-- The symbol `S_{i,a}` is free over the ring of q-characters. -/
theorem symb_eq_zero (i : I) (a : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1)
    (P : QCharacterRing I) (h : symb C q i a P = 0) : P = 0 := by
  obtain ⟨Φ, h1, -⟩ := exists_coordinate C q i a hq
  rw [← h1 P, h, map_zero]

/-- Symbols of different classes modulo `q_i^{2ℤ}` differ. -/
theorem symb_ne_symb (i : I) (a b : ℂˣ) (hq : ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1)
    (hb : ∀ k : ℤ, b ≠ a * (qPow C q i ^ 2) ^ k) : symb C q i a 1 ≠ symb C q i b 1 := fun h => by
  obtain ⟨Φ, h1, h2⟩ := exists_coordinate C q i a hq
  have := congrArg Φ h
  rw [h1, h2 b hb] at this
  exact one_ne_zero this

/-- For `q_i` not a root of unity `𝒴_i` is free on the symbols of any representatives of
`ℂ^×/q_i^{2ℤ}`. -/
theorem screeningModule_free (i : I) (hq : ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1)
    (r : ℂˣ ⧸ Subgroup.zpowers (qPow C q i ^ 2) → ℂˣ) (hr : ∀ c, (r c : ℂˣ ⧸ _) = c) :
    LinearIndependent (QCharacterRing I) (M := ScreeningModule C q i)
        (fun c => (Submodule.Quotient.mk (Finsupp.single (r c) 1) : ScreeningModule C q i)) ∧
      Submodule.span (QCharacterRing I) (Set.range fun c =>
        (Submodule.Quotient.mk (Finsupp.single (r c) 1) : ScreeningModule C q i)) =
        (⊤ : Submodule (QCharacterRing I) (ScreeningModule C q i)) := by
  classical
  constructor
  · rw [linearIndependent_iff]
    intro l hl
    ext1 c
    obtain ⟨Φ, h1, h2⟩ := exists_coordinate C q i (r c) hq
    have h := congrArg Φ hl
    rw [map_zero, Finsupp.linearCombination_apply, map_finsuppSum,
      Finsupp.sum_eq_single c] at h
    · rw [map_smul, smul_eq_mul, ← symb, h1 1, mul_one] at h
      exact h
    · intro d _ hd
      rw [map_smul]
      refine smul_eq_zero_of_right _ (h2 _ (fun k hk => hd ?_) 1)
      rw [← hr d, ← hr c]
      exact (QuotientGroup.eq.2 (Subgroup.mem_zpowers_iff.2 ⟨k, by simp [hk]⟩)).symm
    · simp
  · set M := Submodule.span (QCharacterRing I) (Set.range fun c =>
      (Submodule.Quotient.mk (Finsupp.single (r c) 1) : ScreeningModule C q i))
    have hstep : ∀ x, symb C q i (x * (qPow C q i ^ 2)) 1 =
        (AddMonoidAlgebra.single (aExponent C q i (x * qPow C q i)) 1 : QCharacterRing I) •
          symb C q i x 1 := fun x => by
      rw [screeningModule_relation]
      simp [symb, ← Submodule.Quotient.mk_smul]
    have hiff : ∀ x, symb C q i (x * (qPow C q i ^ 2)) 1 ∈ M ↔ symb C q i x 1 ∈ M := fun x => by
      set A := aExponent C q i (x * qPow C q i)
      refine ⟨fun h => ?_, fun h => hstep x ▸ M.smul_mem _ h⟩
      have h' := M.smul_mem (AddMonoidAlgebra.single (-A) (1 : ℤ)) h
      rw [hstep, smul_smul, AddMonoidAlgebra.single_mul_single] at h'
      simpa [← AddMonoidAlgebra.one_def, A] using h'
    have hz : ∀ k : ℤ, ∀ c, symb C q i (r c * (qPow C q i ^ 2) ^ k) 1 ∈ M := fun k c => by
      induction k with
      | zero => simpa [symb] using Submodule.subset_span (Set.mem_range_self c)
      | succ n ih => rw [zpow_add, zpow_one, ← mul_assoc]; exact (hiff _).2 ih
      | pred n ih =>
        refine (hiff _).1 ?_
        rwa [mul_assoc, ← zpow_add_one, sub_add_cancel]
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    induction f using Finsupp.induction_linear with
    | zero => exact M.zero_mem
    | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact M.add_mem (hf trivial) (hg trivial)
    | single x P =>
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 <| QuotientGroup.eq.1 (hr (x : ℂˣ ⧸ Subgroup.zpowers (qPow C q i ^ 2)))
      have hx : r (x : ℂˣ ⧸ Subgroup.zpowers (qPow C q i ^ 2)) * (qPow C q i ^ 2) ^ k = x := by
        rw [hk, mul_inv_cancel_left]
      have hP : (Submodule.Quotient.mk (Finsupp.single x P) : ScreeningModule C q i) =
          P • symb C q i x 1 := by simp [symb, ← Submodule.Quotient.mk_smul]
      rw [hP, ← hx]
      exact M.smul_mem _ (hz _ _)

/-- At `q = 1`, a root of unity, `𝒴` of `sl(2)` is not free: a nonzero symbol is annihilated by
`A_1 - 1`. -/
theorem screeningModule_not_free_one :
    ¬ Module.Free (QCharacterRing (Fin 1)) (ScreeningModule (CartanDatum.typeA 1) 1 0) := by
  intro hfree
  have hq : qPow (CartanDatum.typeA 1) 1 0 = 1 := by
    simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
  set A := aExponent (CartanDatum.typeA 1) 1 0 1 with hA
  have hAne : A ≠ 0 := by
    simp [hA, aExponent, _root_.QuantumAffine.rootExponent, CartanDatum.typeA, CartanDatum.ofSymm,
      ← Finsupp.single_add]
  have hS : symb (CartanDatum.typeA 1) 1 0 1 1 ≠ 0 := fun h => by
    refine screeningOperator_variable_ne_zero (CartanDatum.typeA 1) 1 0 1 ?_
    rw [screeningOperator_variable, if_pos rfl]
    have := congrArg ((AddMonoidAlgebra.single (Finsupp.single ((0 : Fin 1), (1 : ℂˣ)) 1) 1 :
      QCharacterRing (Fin 1)) • ·) h
    simpa [symb, ← Submodule.Quotient.mk_smul] using this
  have h0 : ((AddMonoidAlgebra.single A 1 : QCharacterRing (Fin 1)) - 1) •
      symb (CartanDatum.typeA 1) 1 0 1 1 = 0 := by
    have h := screeningModule_relation (CartanDatum.typeA 1) 1 0 1
    simp only [hq, one_pow, mul_one, ← hA] at h
    rw [sub_smul, one_smul, sub_eq_zero]
    exact Eq.trans (by simp [symb, ← Submodule.Quotient.mk_smul]) h.symm
  rcases smul_eq_zero.1 h0 with h | h
  · rw [sub_eq_zero, AddMonoidAlgebra.one_def] at h
    have := congrArg (fun f => f.coeff A) h
    simp [hAne.symm] at this
  · exact hS h

/-- For `sl(2)` the symbol `S_1` is free. -/
theorem symb_eq_zero_slTwo (q : ℂˣ) :
    (∀ n : ℕ, n ≠ 0 → qPow (CartanDatum.typeA 1) q 0 ^ n ≠ 1) →
      ∀ P : QCharacterRing (Fin 1),
        (Submodule.Quotient.mk (Finsupp.single (1 : ℂˣ) P) :
          ScreeningModule (CartanDatum.typeA 1) q 0) = 0 → P = 0 :=
  fun hq => symb_eq_zero _ q 0 1 hq

/-- For `sl(2)` the symbol `S_1` differs from `S_b` for `b` outside `q^{2ℤ}`. -/
theorem symb_ne_symb_slTwo (q : ℂˣ) :
    (∀ n : ℕ, n ≠ 0 → qPow (CartanDatum.typeA 1) q 0 ^ n ≠ 1) →
      ∀ b : ℂˣ, (∀ k : ℤ, b ≠ 1 * (qPow (CartanDatum.typeA 1) q 0 ^ 2) ^ k) →
        (Submodule.Quotient.mk (Finsupp.single (1 : ℂˣ) 1) :
          ScreeningModule (CartanDatum.typeA 1) q 0) ≠ Submodule.Quotient.mk (Finsupp.single b 1) :=
  fun hq b hb => symb_ne_symb _ q 0 1 b hq hb

/-- The exponents at node `i` of the monomial `m`, read as coefficients of the symbols. -/
noncomputable def symbolSum (i : I) (m : I × ℂˣ →₀ ℤ) : ℂˣ →₀ QCharacterRing I :=
  m.sum fun x n => if x.1 = i then Finsupp.single x.2 (AddMonoidAlgebra.single 0 n) else 0

omit [Fintype I] in
/-- The exponents at a node add up. -/
theorem symbolSum_add (i : I) (m n : I × ℂˣ →₀ ℤ) :
    symbolSum i (m + n) = symbolSum i m + symbolSum i n :=
  Finsupp.sum_add_index' (fun x => by split <;> simp) (fun x b₁ b₂ => by split <;> simp)

omit [Fintype I] in
/-- The symbol of a single variable. -/
theorem symbolSum_single (i j : I) (a : ℂˣ) :
    symbolSum i (Finsupp.single (j, a) 1) = if j = i then Finsupp.single a 1 else 0 := by
  rw [symbolSum, Finsupp.sum_single_index (by simp)]
  simp [AddMonoidAlgebra.one_def]

/-- The two variables at node `i` of `A_{i,a q_i}` are `Y_{i,a}` and `Y_{i,a q_i²}`. -/
theorem symbolSum_aExponent (i : I) (a : ℂˣ) :
    symbolSum i (aExponent C q i (a * qPow C q i)) =
      Finsupp.single a 1 + Finsupp.single (a * qPow C q i ^ 2) 1 := by
  let L : (I × ℂˣ →₀ ℤ) →+ (ℂˣ →₀ QCharacterRing I) :=
    AddMonoidHom.mk' (symbolSum i) (symbolSum_add i)
  change L _ = _
  simp only [aExponent, _root_.QuantumAffine.rootExponent, map_sub, map_add, map_sum]
  have hL : ∀ j b, L (Finsupp.single (j, b) 1) = if j = i then Finsupp.single b 1 else 0 :=
    symbolSum_single i
  simp only [hL, if_pos]
  rw [Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => if_neg (Finset.ne_of_mem_erase hj),
    sub_zero]
  simp [qPow, mul_assoc, pow_two]

/-- Frenkel and Mukhin's generators of the kernel: `Y_{i,a} + Y_{i,a} A_{i,a q_i}⁻¹` is killed,
for every Cartan datum and node, so also where `q_i` is not `q`. -/
theorem screeningOperator_kernel_generator (i : I) (a : ℂˣ) :
    screeningOperator C q i
      (AddMonoidAlgebra.single (Finsupp.single (i, a) 1) 1 +
        AddMonoidAlgebra.single
          (Finsupp.single (i, a) 1 - aExponent C q i (a * qPow C q i)) 1) = 0 := by
  set A := aExponent C q i (a * qPow C q i)
  set m := Finsupp.single (i, a) (1 : ℤ) - A with hm
  have hmA : m + A = Finsupp.single (i, a) 1 := sub_add_cancel _ _
  have hval : ∀ k, screeningValue C q i k =
      (AddMonoidAlgebra.single k 1 : QCharacterRing I) •
        (Submodule.Quotient.mk (symbolSum i k) : ScreeningModule C q i) := fun k => by
    rw [screeningValue, symbolSum, ← Submodule.Quotient.mk_smul, Finsupp.smul_sum]
    refine congrArg _ (Finsupp.sum_congr fun x _ => ?_)
    split_ifs <;> simp [Finsupp.smul_single, AddMonoidAlgebra.single_mul_single]
  have hsum : symbolSum i m = -Finsupp.single (a * qPow C q i ^ 2) 1 := by
    have h := symbolSum_add i m A
    rw [hmA, symbolSum_single, if_pos rfl, symbolSum_aExponent] at h
    exact eq_neg_of_add_eq_zero_left (by linear_combination (norm := abel) -h)
  rw [map_add, screeningOperator_variable, if_pos rfl, screeningOperator_single, one_smul, hval,
    hsum, Submodule.Quotient.mk_neg, smul_neg]
  change symb C q i a _ + -(_ • symb C q i (a * qPow C q i ^ 2) 1) = 0
  rw [screeningModule_relation]
  simp [symb, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
    AddMonoidAlgebra.single_mul_single, A, m, hmA]

/-- At the long root of `B₂`, where `q_i = q²`, the same element is killed. -/
theorem screeningOperator_kernel_generator_typeB2 (q a : ℂˣ) :
    screeningOperator CartanDatum.typeB2 q 1
      (AddMonoidAlgebra.single (Finsupp.single ((1 : Fin 2), a) 1) 1 +
        AddMonoidAlgebra.single (Finsupp.single ((1 : Fin 2), a) 1 -
          aExponent CartanDatum.typeB2 q 1 (a * qPow CartanDatum.typeB2 q 1)) 1) = 0 :=
  screeningOperator_kernel_generator CartanDatum.typeB2 q 1 a

end QuantumAffineScreeningSanity

end QuantumGroup
