import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleCharacter
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Module
import Canon.Lemmas.QuantumAffine.ScreeningConverse
import Canon.Lemmas.QuantumAffine.SlTwoSimple
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorOrder
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleModules
import Canon.Published2.QCharacter.Special
import Canon.QuantumGroup.QuantumAffineScreening.Sanity

/-!
# Tests for special modules

* The trivial module and all Kirillov–Reshetikhin modules are special.
* Special modules are simple: the zero module and direct sums are not special.
* Not every simple module is special: for `𝔰𝔩₂` the one with highest monomial `Y_1² Y_{q²}` is not.
-/

namespace Published2.QCharacter.SpecialSanity

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine AddMonoidAlgebra

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The trivial module is special. -/
theorem isSpecial_of_isTrivialModule (hq : ¬ IsOfFinOrder q) {V : TypeOneModule C q}
    (hV : IsTrivialModule C q V) : IsSpecial C q V := by
  rw [IsSpecial, qCharacter_of_isTrivialModule hq V hV, AddMonoidAlgebra.one_def]
  refine ⟨0, fun _ => le_rfl, Finsupp.single_eq_same, fun n _ hn => ?_⟩
  by_contra h
  exact hn (Finsupp.single_eq_of_ne h)

/-- A module with the q-character `0`, such as the zero module, is not special. -/
theorem not_isSpecial_of_subsingleton (hq : ¬ IsOfFinOrder q) {V : TypeOneModule C q}
    [Subsingleton V] : ¬ IsSpecial C q V := by
  rintro ⟨m, -, hm, -⟩
  rw [coeff_qCharacter V.typeOne hq, Submodule.finrank_eq_zero.2 Submodule.eq_bot_of_subsingleton]
    at hm
  exact zero_ne_one (Nat.cast_zero.symm.trans hm)

variable [Fintype I] [DecidableEq I]

/-- Kirillov–Reshetikhin modules are special. -/
theorem isSpecial_of_isKirillovReshetikhin (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {i : I}
    {k : ℕ} {a : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] (hV : IsKirillovReshetikhin C q V i k a) :
    IsSpecial C q V := by
  obtain ⟨h1, h2⟩ := qCharacter_kirillovReshetikhin hC hq hV
  refine ⟨_, fun x => ?_, h1, fun m hm hne => ?_⟩
  · rw [stringExponent, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun t _ => by rw [Finsupp.single_apply]; split_ifs <;> norm_num
  · by_contra hn
    obtain ⟨hk, y, hy, he⟩ := h2 m hne hn
    obtain ⟨x, hx⟩ :=
      (isStrictlyRightNegative_of_mem_belowSet hC hq ⟨_, ⟨hk, rfl⟩, y, hy, he⟩).exists_neg
    exact (hm x).not_gt hx

/-- Special modules are simple. -/
theorem isSimpleModule_of_isSpecial (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {V : TypeOneModule C q} (h : IsSpecial C q V) : IsSimpleModule (QuantumAffine C q) V := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ =>
    not_isSpecial_of_subsingleton hq h
  obtain ⟨m, -, h1, h2⟩ := h
  refine (isSimpleModule_iff _ _).2 ⟨fun W => ?_⟩
  by_contra! hW
  have : Nontrivial (V.ofSubmodule hq W) := Submodule.nontrivial_iff_ne_bot.2 hW.1
  have : Nontrivial (V.ofQuotient W) := Submodule.Quotient.nontrivial_iff.2 hW.2
  obtain ⟨a, ha, ha'⟩ := exists_dominant_coeff_ne_zero hC hq (V.ofSubmodule hq W)
  obtain ⟨b, hb, hb'⟩ := exists_dominant_coeff_ne_zero hC hq (V.ofQuotient W)
  have h3 := fun m => coeff_qCharacter_eq_add hq V W m
  have h4 := fun m => coeff_qCharacter_nonneg hq (V.ofSubmodule hq W) m
  have h5 := fun m => coeff_qCharacter_nonneg hq (V.ofQuotient W) m
  obtain rfl := h2 a ha (by have := h3 a; have := h4 a; have := h5 a; omega)
  obtain rfl := h2 b hb (by have := h3 b; have := h4 b; have := h5 b; omega)
  have := h3 b; have := h4 b; have := h5 b
  omega

/-- A direct sum of two nonzero modules is not special. -/
theorem not_isSpecial_prodModule (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {V W : TypeOneModule C q} [Nontrivial V] [Nontrivial W] :
    ¬ IsSpecial C q (QuantumAffineExampleModules.prodModule V W) := fun h => by
  have := (isSimpleModule_iff (QuantumAffine C q) (V × W)).1 (isSimpleModule_of_isSpecial hC hq h)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  rcases eq_bot_or_eq_top (LinearMap.ker (LinearMap.fst (QuantumAffine C q) V W)) with h0 | h0
  · have h1 : ((0, w) : V × W) ∈ LinearMap.ker (LinearMap.fst (QuantumAffine C q) V W) := rfl
    rw [h0, Submodule.mem_bot] at h1
    exact hw (congrArg Prod.snd h1)
  · have h1 : ((v, 0) : V × W) ∈ LinearMap.ker (LinearMap.fst (QuantumAffine C q) V W) :=
      h0 ▸ Submodule.mem_top
    exact hv h1

/-- Not every simple module is special: for `𝔰𝔩₂` the one with highest monomial `Y_1² Y_{q²}` is
not. -/
theorem exists_simple_not_isSpecial {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    ∃ V : TypeOneModule CartanDatum.slTwo q,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo q) V ∧ ¬ IsSpecial CartanDatum.slTwo q V := by
  classical
  obtain ⟨V, hV, v, hv⟩ := exists_slTwo_simple_highest hq {1, 1, q ^ 2}
  refine ⟨V, hV, fun ⟨m, _, _, h2⟩ => ?_⟩
  have hC := EvalTensor.slTwo_isFiniteType
  have h12 : q ^ 2 ≠ 1 := fun h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h⟩)
  have h24 : q ^ 2 * q ^ 2 ≠ q ^ 2 := fun h => h12 (by simpa using h)
  have h14 : q ^ 2 * q ^ 2 ≠ 1 := fun h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, by rw [← h, ← pow_add]⟩)
  let Y : ℂˣ → (Fin 1 × ℂˣ →₀ ℤ) := fun b => Finsupp.single (0, b) 1
  let M := Y 1 + Y 1 + Y (q ^ 2)
  have hY : ∀ b c, Y b (0, c) = if b = c then 1 else 0 := fun b c => by
    simp [Y, Finsupp.single_apply]
  have htop := (coeff_qCharacter_highest hC hq V hv.1 (cartan_eq_of_isHighestLWeightVector
    V.typeOne.1 (qPow_sub_inv_ne_zero hq) (μ := fun _ => {1, 1, q ^ 2}) (fun _ => rfl) hv)
    hv.2.2.1).1
  rw [show ∑ i : Fin 1, variablesAt i {1, 1, q ^ 2} = M by
    simp [variablesAt, M, Y, add_assoc]] at htop
  obtain rfl := h2 M (fun x => by
    obtain ⟨i, b⟩ := x
    obtain rfl := Fin.eq_zero i
    simp only [M, Finsupp.add_apply, hY]
    split_ifs <;> norm_num) (htop ▸ one_ne_zero)
  set χ := qCharacter CartanDatum.slTwo q V with hχ
  let f : ℂˣ → QCharacterRing (Fin 1) := fun b => single (Y b) 1 + single (-Y (b * q ^ 2)) 1
  have hf : ∀ b, screeningOperator CartanDatum.slTwo q 0 (f b) = 0 := fun b => by
    have := QuantumAffineScreeningSanity.screeningOperator_fundamental q b
    rwa [Finsupp.single_neg] at this
  set P := f 1 * f 1 * f (q ^ 2) - (f 1 + f 1) with hPdef
  have hP : P = single M 1 + single (Y 1 + Y 1 - Y (q ^ 2 * q ^ 2)) 1 +
        single (Y 1 - Y (q ^ 2) - Y (q ^ 2 * q ^ 2)) 2 +
        single (-Y (q ^ 2) - Y (q ^ 2) - Y (q ^ 2 * q ^ 2)) 1 + single (-Y (q ^ 2)) (-1) := by
    have h1 : (single (Y (q ^ 2)) 1 * single (-Y (q ^ 2)) 1 : QCharacterRing (Fin 1)) = 1 := by
      rw [single_mul_single, add_neg_cancel, one_mul, one_def]
    have h2 : ∀ m, (single m 2 : QCharacterRing (Fin 1)) = 2 * single m 1 := fun m => by
      rw [two_mul, ← single_add]
      rfl
    have h3 : ∀ m n, (single (m + n) 1 : QCharacterRing (Fin 1)) = single m 1 * single n 1 :=
      fun m n => by rw [single_mul_single, one_mul]
    simp only [hPdef, f, M, one_mul, h2, sub_eq_add_neg, h3, single_neg]
    linear_combination (2 * single (Y 1) 1 + single (-Y (q ^ 2)) 1) * h1
  have hcoeff : ∀ x, P.coeff x = (if M = x then 1 else 0) +
      (if Y 1 + Y 1 - Y (q ^ 2 * q ^ 2) = x then 1 else 0) +
      (if Y 1 - Y (q ^ 2) - Y (q ^ 2 * q ^ 2) = x then 2 else 0) +
      (if -Y (q ^ 2) - Y (q ^ 2) - Y (q ^ 2 * q ^ 2) = x then 1 else 0) -
      (if -Y (q ^ 2) = x then 1 else 0) := fun x => by
    rw [hP]
    simp [Finsupp.single_apply, sub_eq_add_neg]
  have hne : ∀ {m n : Fin 1 × ℂˣ →₀ ℤ} (b), m (0, b) < n (0, b) → m ≠ n := fun b hn h =>
    hn.ne (h ▸ rfl)
  have hzero : P - χ = 0 := by
    refine eq_zero_of_forall_exists_neg hC hq (fun j => ?_) fun x hx => ?_
    · obtain rfl := Fin.eq_zero j
      rw [map_sub, map_sub, map_add, hf, screeningOperator_mul_eq_zero
        (screeningOperator_mul_eq_zero (hf _) (hf _)) (hf _),
        screeningOperator_qCharacter _ hC hq V.typeOne]
      simp
    · by_contra! hx'
      have h3 : Y 1 + Y 1 - Y (q ^ 2 * q ^ 2) ≠ x := hne (q ^ 2 * q ^ 2)
        (lt_of_lt_of_le (by simp [hY, h14.symm]) (hx' _))
      have h4 : Y 1 - Y (q ^ 2) - Y (q ^ 2 * q ^ 2) ≠ x := hne (q ^ 2 * q ^ 2)
        (lt_of_lt_of_le (by simp [hY, h14.symm, h24.symm]) (hx' _))
      have h5 : -Y (q ^ 2) - Y (q ^ 2) - Y (q ^ 2 * q ^ 2) ≠ x := hne (q ^ 2 * q ^ 2)
        (lt_of_lt_of_le (by simp [hY, h24.symm]) (hx' _))
      have h6 : -Y (q ^ 2) ≠ x := hne (q ^ 2) (lt_of_lt_of_le (by simp [hY]) (hx' _))
      rw [coeff_sub, Finsupp.sub_apply, hcoeff, if_neg h3, if_neg h4, if_neg h5, if_neg h6] at hx
      split_ifs at hx with h
      · exact hx (by rw [← h, htop]; rfl)
      · exact h (h2 x hx' fun h0 => hx (by rw [h0]; rfl)).symm
  have h3 : M ≠ -Y (q ^ 2) := (hne (q ^ 2) (by simp [M, hY, h12.symm])).symm
  have h4 : Y 1 + Y 1 - Y (q ^ 2 * q ^ 2) ≠ -Y (q ^ 2) :=
    hne (q ^ 2 * q ^ 2) (by simp [hY, h14.symm, h24.symm])
  have h5 : Y 1 - Y (q ^ 2) - Y (q ^ 2 * q ^ 2) ≠ -Y (q ^ 2) :=
    hne (q ^ 2 * q ^ 2) (by simp [hY, h14.symm, h24.symm])
  have h6 : -Y (q ^ 2) - Y (q ^ 2) - Y (q ^ 2 * q ^ 2) ≠ -Y (q ^ 2) :=
    hne (q ^ 2 * q ^ 2) (by simp [hY, h24.symm])
  have h7 := DFunLike.congr_fun (congrArg coeff hzero) (-Y (q ^ 2))
  rw [coeff_sub, Finsupp.sub_apply, hcoeff, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos rfl,
    coeff_zero, Finsupp.zero_apply] at h7
  have h8 : 0 ≤ χ.coeff (-Y (q ^ 2)) := coeff_qCharacter_nonneg hq V _
  linarith

end Published2.QCharacter.SpecialSanity
