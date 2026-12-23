import Canon.Other.Proofs.Lemmas.KnotPolynomial.HExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidInverse
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.Degree
import Mathlib.Algebra.SkewMonoidAlgebra.Basic

/-!
# The operators of a braid word at `A = exp h`

A labelling of the positions of a braid gives each of them a dimension and a label. At `A = exp h`
a letter acts on functions of labellings as a series in `h` whose coefficients are finite sums of
functions times affine changes of the labelling. The series of a word is the product of those of
its letters and records its state sum term by term. Its functions have excess zero, and the
commutator of two series all whose changes are translations gains one unit of excess, as a
translation lowers the degree of a polynomial.

## Main definitions

* `Canon.Perturbative.OperatorSeries`, `Canon.Perturbative.wordOperator`
* `Canon.Perturbative.IsExcess`, `Canon.Perturbative.IsTranslational`

## Main results

* `Canon.Perturbative.coeff_wordOperator`
* `Canon.Perturbative.isExcess_wordOperator`, `Canon.Perturbative.IsExcess.mul`
* `Canon.Perturbative.IsExcess.commutator`
-/

noncomputable section

open Finset PowerSeries
open Canon.KnotPolynomial (expUnit expUnit_mul expUnit_zpow coeff_expUnit constantCoeff_expUnit)

namespace Canon.Perturbative

open BraidWord QHolonomicity

variable {m : ℕ}

/-- The dimensions and the labels at the positions of a braid. -/
abbrev Labels (m : ℕ) : Type := (Fin m → ℤ) × (Fin m → ℤ)

/-- An affine change of the labellings moves a function by composing it with the inverse. -/
@[instance_reducible]
def labelsAction :
    MulSemiringAction (Labels m ≃ᵃ[ℤ] Labels m) (Labels m → ℚ) where
  smul g f := f ∘ ⇑g⁻¹
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

attribute [local instance] labelsAction

theorem labels_smul_apply (g : Labels m ≃ᵃ[ℤ] Labels m) (f : Labels m → ℚ) (v : Labels m) :
    (g • f) v = f (g⁻¹ v) := rfl

/-- Series in `h` of finite sums of functions of labellings times affine changes. -/
abbrev OperatorSeries (m : ℕ) : Type :=
  (SkewMonoidAlgebra (Labels m → ℚ) (Labels m ≃ᵃ[ℤ] Labels m))⟦X⟧

/-- The entry of a letter with the step `k`, at `A = exp h`. -/
def letterSeries (l : Fin (m - 1) × Bool) (k : ℕ) (v : Labels m) : ℚ⟦X⟧ :=
  crossingEntry (expUnit 1) l.2 (v.1 (upperPos l)) (v.1 (lowerPos l)) (v.2 (upperPos l))
    (v.2 (lowerPos l)) k

theorem coeff_finsetSum_apply {ι k G : Type*} [AddCommMonoid k] (t : Finset ι)
    (f : ι → SkewMonoidAlgebra k G) (g : G) :
    (∑ i ∈ t, f i).coeff g = ∑ i ∈ t, (f i).coeff g := by
  rw [show (∑ i ∈ t, f i).coeff = ∑ i ∈ t, (f i).coeff from
    _root_.map_sum SkewMonoidAlgebra.coeffAddEquiv f t, Finsupp.finsetSum_apply]

theorem expUnit_one_pow_two : expUnit 1 ^ 2 = expUnit 2 := by
  rw [pow_two, expUnit_mul]; norm_num

theorem qBrace_expUnit_two (i : ℤ) :
    qBrace (expUnit 2) i =
      rescale (2 * i : ℚ) (exp ℚ) - rescale (-(2 * i) : ℚ) (exp ℚ) := by
  rw [qBrace, expUnit_zpow, expUnit_zpow]
  simp [expUnit]

theorem X_dvd_qBrace_expUnit_two (i : ℤ) : (X : ℚ⟦X⟧) ∣ qBrace (expUnit 2) i := by
  rw [X_dvd_iff, qBrace, expUnit_zpow, expUnit_zpow, map_sub, constantCoeff_expUnit,
    constantCoeff_expUnit, sub_self]

theorem X_pow_dvd_qBraceProd_expUnit_two (a : ℤ) (k : ℕ) :
    (X : ℚ⟦X⟧) ^ k ∣ qBraceProd (expUnit 2) a k := by
  rw [qBraceProd, show (X : ℚ⟦X⟧) ^ k = ∏ _j ∈ range k, X by simp]
  exact prod_dvd_prod_of_dvd _ _ fun j _ => X_dvd_qBrace_expUnit_two _

/-- `{k}_k` is `h ^ k` times a unit. -/
theorem exists_qBraceProd_expUnit_two_self (k : ℕ) :
    ∃ u : ℚ⟦X⟧ˣ, qBraceProd (expUnit 2) k k = X ^ k * (u : ℚ⟦X⟧) := by
  have hone : ∀ i : ℤ, i ≠ 0 → ∃ u : ℚ⟦X⟧ˣ, qBrace (expUnit 2) i = X * (u : ℚ⟦X⟧) := fun i hi => by
    obtain ⟨f, hf⟩ := X_dvd_qBrace_expUnit_two i
    have h1 : constantCoeff f = 4 * i := by
      have := congrArg (coeff 1) hf
      rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, qBrace, expUnit_zpow,
        expUnit_zpow, map_sub, coeff_expUnit, coeff_expUnit] at this
      rw [← this]
      push_cast
      simp
      ring
    have hu : IsUnit f := isUnit_iff_constantCoeff.2 <| by
      rw [h1]
      exact isUnit_iff_ne_zero.2 (mul_ne_zero (by norm_num) (Int.cast_ne_zero.2 hi))
    exact ⟨hu.unit, hf⟩
  suffices ∀ t ≤ k, ∃ u : ℚ⟦X⟧ˣ, qBraceProd (expUnit 2) k t = X ^ t * (u : ℚ⟦X⟧) from this k le_rfl
  intro t ht
  induction t with
  | zero => exact ⟨1, by simp⟩
  | succ t ih =>
    obtain ⟨u, hu⟩ := ih (by omega)
    obtain ⟨u', hu'⟩ := hone ((k : ℤ) - t) (by omega)
    refine ⟨u * u', ?_⟩
    rw [qBraceProd, prod_range_succ, ← qBraceProd, hu, hu', Units.val_mul, pow_succ]
    ring

/-- A letter with the step `k` starts at `h ^ k`. -/
theorem X_pow_dvd_letterSeries (l : Fin (m - 1) × Bool) (k : ℕ) (v : Labels m) :
    (X : ℚ⟦X⟧) ^ k ∣ letterSeries l k v := by
  rw [letterSeries, crossingEntry, fallFactor, expUnit_one_pow_two]
  exact ((X_pow_dvd_qBraceProd_expUnit_two _ k).mul_left _).mul_left _

theorem degreeLT_two_dimension (p : Fin m) :
    DegreeLT 2 fun v : Labels m => (v.1 p : ℚ) :=
  degreeLT_two_addMonoidHom
    (((Int.castAddHom ℚ).comp (Pi.evalAddMonoidHom (fun _ : Fin m => ℤ) p)).comp
      (AddMonoidHom.fst _ (Fin m → ℤ)))

theorem degreeLT_two_label (p : Fin m) :
    DegreeLT 2 fun v : Labels m => (v.2 p : ℚ) :=
  degreeLT_two_addMonoidHom
    (((Int.castAddHom ℚ).comp (Pi.evalAddMonoidHom (fun _ : Fin m => ℤ) p)).comp
      (AddMonoidHom.snd (Fin m → ℤ) _))

section Affine

variable {V : Type*} [AddCommGroup V] {L : V → ℤ}

theorem hasExcess_qBrace (hL : DegreeLT 2 fun v => (L v : ℚ)) :
    HasExcess 1 fun v => qBrace (expUnit 2) (L v) := by
  simp only [qBrace_expUnit_two]
  exact hasExcess_rescale_exp_sub (hL.const_mul 2) (hL.const_mul 2).neg

theorem hasExcess_qBraceProd (hL : DegreeLT 2 fun v => (L v : ℚ)) (k : ℕ) :
    HasExcess k fun v => qBraceProd (expUnit 2) (L v) k := by
  have h := HasExcess.finsetProd (range k) (d := fun _ => 1)
    (F := fun j (v : V) => qBrace (expUnit 2) (L v - (j : ℤ))) fun j _ => hasExcess_qBrace <| by
      simpa [Pi.sub_def] using hL.sub ((degreeLT_one_const (j : ℚ)).mono one_le_two)
  simpa [qBraceProd, Finset.prod_fn] using h

theorem hasExcess_qChoose (hL : DegreeLT 2 fun v => (L v : ℚ)) (k : ℕ) :
    HasExcess (-k) fun v => qChoose (expUnit 2) (L v) k := by
  obtain ⟨u, hu⟩ := exists_qBraceProd_expUnit_two_self k
  refine (HasExcess.of_X_pow_mul (k := k) ?_).mono (d := (k : ℤ) + 0 - 2 * k) (by omega)
  convert (hasExcess_qBraceProd hL k).mul (hasExcess_const (↑u⁻¹ : ℚ⟦X⟧)) using 1
  funext v
  rw [Pi.mul_apply, qBraceProd_eq_qChoose_mul, hu, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  ring

end Affine

/-- The entries of a letter have excess zero. -/
theorem hasExcess_letterSeries (l : Fin (m - 1) × Bool) (k : ℕ) :
    HasExcess 0 (letterSeries l k) := by
  have hN := degreeLT_two_dimension (upperPos l)
  have hM := degreeLT_two_dimension (lowerPos l)
  have ha := degreeLT_two_label (upperPos l)
  have hb := degreeLT_two_label (lowerPos l)
  have hc : ∀ r : ℚ, DegreeLT 2 fun _ : Labels m => r := fun r =>
    (degreeLT_one_const r).mono one_le_two
  have hexp : DegreeLT 3 fun v : Labels m => (entryExponent l.2 (v.1 (upperPos l) - 1)
      (v.1 (lowerPos l) - 1) (v.2 (upperPos l)) (v.2 (lowerPos l)) k : ℚ) := by
    cases l.2
    · convert ((((hN.sub (hc 1)).sub ((ha.sub (hc k)).const_mul 2)).mul (a := 1) (b := 1)
        ((hM.sub (hc 1)).sub ((hb.add (hc k)).const_mul 2))).neg.sub
          ((hc ((k : ℚ) * (k - 1))).mono (by norm_num))) using 1
      funext v
      simp [entryExponent, mul_add]
    · convert ((((hN.sub (hc 1)).sub (ha.const_mul 2)).mul (a := 1) (b := 1)
        ((hM.sub (hc 1)).sub (hb.const_mul 2))).add
          ((hc ((k : ℚ) * (k - 1))).mono (by norm_num))) using 1
      funext v
      simp [entryExponent]
  have hfall : HasExcess 0 fun v : Labels m =>
      fallFactor (expUnit 2) (v.1 (upperPos l)) (v.2 (upperPos l)) k := by
    have h₁ := hasExcess_qChoose ha k
    have h₂ := hasExcess_qBraceProd (L := fun v : Labels m =>
      v.1 (upperPos l) - 1 - v.2 (upperPos l) + (k : ℤ))
      (by simpa [Pi.add_def, Pi.sub_def] using ((hN.sub (hc 1)).sub ha).add (hc k)) k
    exact (h₁.mul h₂).mono (by omega)
  have h := ((hasExcess_const (V := Labels m)
    (((if l.2 then 1 else -1) ^ k : ℚ⟦X⟧))).mul (hasExcess_rescale_exp hexp)).mul hfall
  refine (show _ = HasExcess 0 (letterSeries l k) from ?_) ▸ h.mono (e := 0) (by simp)
  congr 1
  funext v
  simp only [letterSeries, crossingEntry, expUnit_zpow, expUnit_one_pow_two, one_mul, Pi.mul_apply]
  rfl

/-- The change of a labelling across a letter with the step `k`, from the top to the bottom. -/
def stepMap (l : Fin (m - 1) × Bool) (k : ℕ) : Labels m ≃ᵃ[ℤ] Labels m :=
  ((LinearEquiv.funCongrLeft ℤ ℤ (letterSwap l)).prodCongr
      (LinearEquiv.funCongrLeft ℤ ℤ (letterSwap l))).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℤ (Labels m) (0, stepLabels l k 0))

theorem stepMap_apply (l : Fin (m - 1) × Bool) (k : ℕ) (v : Labels m) :
    stepMap l k v = (v.1 ∘ letterSwap l, stepLabels l k v.2) := by
  refine Prod.ext ?_ (funext fun p => ?_)
  · simp [stepMap, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft]
  · simp [stepMap, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft, stepLabels]
    ring

/-- The change of a labelling across a word, from the top to the bottom. -/
def stepsMap : (w : BraidWord m) → (Fin w.length → ℕ) → Labels m ≃ᵃ[ℤ] Labels m
  | [], _ => 1
  | l :: w, k => stepsMap w (fun i => k i.succ) * stepMap l (k 0)

theorem stepsMap_apply : ∀ (w : BraidWord m) (k : Fin w.length → ℕ) (v : Labels m),
    stepsMap w k v = (v.1 ∘ BraidGroup.toPerm (BraidGroup.ofWord w), afterLabels w k v.2)
  | [], _, v => by simp [stepsMap, afterLabels]
  | l :: w, k, v => by
    rw [stepsMap, AffineEquiv.coe_mul, Function.comp_apply, stepMap_apply, stepsMap_apply w]
    refine Prod.ext (funext fun p => ?_) rfl
    simp only [Function.comp_apply, toPerm_ofWord_cons_apply]

/-- The series of a letter. -/
def letterOperator (l : Fin (m - 1) × Bool) : OperatorSeries m :=
  .mk fun j => ∑ k ∈ range (j + 1),
    SkewMonoidAlgebra.single (stepMap l k)⁻¹ fun v => coeff j (letterSeries l k v)

/-- The series of a word. -/
def wordOperator (w : BraidWord m) : OperatorSeries m := (w.map letterOperator).prod

theorem wordOperator_nil : wordOperator ([] : BraidWord m) = 1 := rfl

theorem wordOperator_cons (l : Fin (m - 1) × Bool) (w : BraidWord m) :
    wordOperator (l :: w) = letterOperator l * wordOperator w := List.prod_cons

theorem wordOperator_append (v w : BraidWord m) :
    wordOperator (v ++ w) = wordOperator v * wordOperator w := by
  rw [wordOperator, List.map_append, List.prod_append]; rfl

theorem coeff_letterOperator (l : Fin (m - 1) × Bool) {j B : ℕ} (hB : j < B) :
    coeff j (letterOperator l) = ∑ k : Fin B,
      SkewMonoidAlgebra.single (stepMap l k)⁻¹ fun v => coeff j (letterSeries l k v) := by
  rw [letterOperator, coeff_mk, Fin.sum_univ_eq_sum_range (fun k =>
    SkewMonoidAlgebra.single (stepMap l k)⁻¹ fun v => coeff j (letterSeries l k v))]
  refine sum_subset (by simpa using hB) fun k _ hk => ?_
  rw [show (fun v => coeff j (letterSeries l k v)) = 0 from funext fun v =>
    X_pow_dvd_iff.1 (X_pow_dvd_letterSeries l k v) j (by simpa using hk),
    SkewMonoidAlgebra.single_zero]

/-- The series of a word records the terms of its states. -/
theorem coeff_wordOperator : ∀ (w : BraidWord m) {j B : ℕ}, j < B →
    coeff j (wordOperator w) = ∑ k : Fin w.length → Fin B,
      SkewMonoidAlgebra.single (stepsMap w fun i => (k i : ℕ))⁻¹
        fun v => coeff j (stateTerm (expUnit 1) w (fun i => (k i : ℕ)) v.1 v.2)
  | [], j, B, _ => by
    rw [wordOperator_nil, coeff_one]
    refine Eq.trans ?_ (Fintype.sum_unique (ι := Fin 0 → Fin B) _).symm
    simp only [stepsMap, stateTerm, coeff_one, inv_one]
    split_ifs
    · rfl
    · exact (SkewMonoidAlgebra.single_zero _).symm
  | l :: w, j, B, hB => by
    calc coeff j (wordOperator (l :: w))
        = ∑ p ∈ antidiagonal j, ∑ k₀ : Fin B, ∑ k : Fin w.length → Fin B,
            SkewMonoidAlgebra.single ((stepMap l k₀)⁻¹ * (stepsMap w fun i => (k i : ℕ))⁻¹)
              ((fun v => coeff p.1 (letterSeries l k₀ v)) * fun v => coeff p.2 (stateTerm
                (expUnit 1) w (fun i => (k i : ℕ)) (v.1 ∘ letterSwap l)
                (stepLabels l k₀ v.2))) := by
          rw [wordOperator_cons, coeff_mul]
          refine sum_congr rfl fun p hp => ?_
          have := mem_antidiagonal.1 hp
          rw [coeff_letterOperator l (show p.1 < B by omega),
            coeff_wordOperator w (show p.2 < B by omega), sum_mul_sum]
          refine sum_congr rfl fun k₀ _ => sum_congr rfl fun k _ => ?_
          rw [SkewMonoidAlgebra.single_mul_single]
          congr 2
          funext v
          rw [labels_smul_apply, inv_inv, stepMap_apply]
      _ = ∑ k₀ : Fin B, ∑ k : Fin w.length → Fin B,
            SkewMonoidAlgebra.single ((stepsMap w fun i => (k i : ℕ)) * stepMap l k₀)⁻¹
              fun v => coeff j (letterSeries l k₀ v * stateTerm (expUnit 1) w
                (fun i => (k i : ℕ)) (v.1 ∘ letterSwap l) (stepLabels l k₀ v.2)) := by
          rw [sum_comm]
          refine sum_congr rfl fun k₀ _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_inv_rev, ← SkewMonoidAlgebra.singleAddHom_apply]
          simp only [← SkewMonoidAlgebra.singleAddHom_apply]
          rw [← map_sum]
          congr 1
          funext v
          simp [coeff_mul]
      _ = _ := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (w.length + 1) => Fin B) _ _
            fun k => rfl

/-- Two letters of opposite signs at the same positions cancel. -/
theorem letterOperator_mul_inverse (i : Fin (m - 1)) (pos : Bool) :
    letterOperator (i, pos) * letterOperator (i, !pos) = 1 := by
  set l : Fin (m - 1) × Bool := (i, pos)
  set l' : Fin (m - 1) × Bool := (i, !pos)
  have hu : upperPos l' = lowerPos l := by cases pos <;> simp [l, l', upperPos, lowerPos]
  have hd : lowerPos l' = upperPos l := by cases pos <;> simp [l, l', upperPos, lowerPos]
  have hs : (letterSwap l' : Equiv.Perm (Fin m)) = letterSwap l := rfl
  have hmap : ∀ a b, stepMap l' b * stepMap l a = stepMap l' 0 * stepMap l (a + b) :=
    fun a b => AffineEquiv.ext fun v => by
      simp only [AffineEquiv.coe_mul, Function.comp_apply, stepMap_apply]
      refine Prod.ext rfl (funext fun p => ?_)
      rcases eq_or_ne p (upperPos l') with rfl | h₁
      · simp only [stepLabels_upperPos, hd]
        push_cast
        ring
      rcases eq_or_ne p (lowerPos l') with rfl | h₂
      · simp only [stepLabels_lowerPos, hu]
        push_cast
        ring
      · simp only [stepLabels_of_ne _ _ h₁ h₂, stepLabels_of_ne _ _ (hd ▸ h₂) (hu ▸ h₁)]
  have hv : ∀ r : ℕ, 0 < r → qBrace (expUnit 1 ^ 2) r ≠ 0 := fun r => qBrace_sq_ne_zero
    fun k hk => by
      have h := congrArg (fun u : ℚ⟦X⟧ˣ => coeff 1 (u : ℚ⟦X⟧)) hk
      simpa [expUnit_zpow, coeff_expUnit, coeff_one] using h
  ext1 j
  set F : ℕ → ℕ → SkewMonoidAlgebra (Labels m → ℚ) (Labels m ≃ᵃ[ℤ] Labels m) := fun a b =>
    SkewMonoidAlgebra.single (stepMap l' 0 * stepMap l (a + b))⁻¹
      fun v => coeff j (letterSeries l a v * letterSeries l' b (stepMap l a v))
  have hF : coeff j (letterOperator l * letterOperator l') =
      ∑ r ∈ range (j + 1), ∑ a ∈ range (r + 1), F a (r - a) := by
    rw [sum_range_diag_flip, ← mul_one (letterOperator l'),
      ← wordOperator_nil, ← wordOperator_cons, ← wordOperator_cons,
      coeff_wordOperator _ (Nat.lt_succ_self j)]
    calc _ = ∑ a : Fin (j + 1), ∑ b : Fin (j + 1), F a b := by
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun k => ?_
          simp only [finTwoArrowEquiv_apply, F, stepsMap, one_mul, stateTerm, mul_one]
          rw [← hmap]
          simp [letterSeries, stepMap_apply]
      _ = ∑ a ∈ range (j + 1), ∑ b ∈ range (j + 1), F a b := by
          rw [Fin.sum_univ_eq_sum_range fun a => ∑ b : Fin (j + 1), F a b]
          exact sum_congr rfl fun a _ => Fin.sum_univ_eq_sum_range (F a) _
      _ = _ := by
          refine sum_congr rfl fun a ha => (sum_subset (by simp) fun b _ hb => ?_).symm
          have hab : j < a + b := by
            have := mem_range.1 ha
            simp at hb
            omega
          show SkewMonoidAlgebra.single _ _ = 0
          rw [show (fun v => coeff j (letterSeries l a v * letterSeries l' b (stepMap l a v))) = 0
            from funext fun v => X_pow_dvd_iff.1 (pow_add (X : ℚ⟦X⟧) a b ▸
              mul_dvd_mul (X_pow_dvd_letterSeries l a v) (X_pow_dvd_letterSeries l' b _)) j hab,
            SkewMonoidAlgebra.single_zero]
  have hsum : ∀ r v, ∑ a ∈ range (r + 1),
      letterSeries l a v * letterSeries l' (r - a) (stepMap l a v) = if r = 0 then 1 else 0 := by
    intro r v
    rw [← sum_crossingEntry_mul_crossingEntry_not (expUnit 1) hv pos (v.1 (upperPos l))
      (v.1 (lowerPos l)) (v.2 (upperPos l)) (v.2 (lowerPos l)) r]
    refine sum_congr rfl fun a _ => ?_
    simp only [letterSeries, stepMap_apply, hu, hd, stepLabels_lowerPos, stepLabels_upperPos,
      Function.comp_apply, letterSwap_lowerPos, letterSwap_upperPos]
    rfl
  rw [hF, coeff_one]
  have hinner : ∀ r ∈ range (j + 1), ∑ a ∈ range (r + 1), F a (r - a) =
      SkewMonoidAlgebra.single (stepMap l' 0 * stepMap l r)⁻¹
        (fun _ => coeff j (if r = 0 then 1 else 0 : ℚ⟦X⟧)) := fun r _ => by
    rw [show (fun _ : Labels m => coeff j (if r = 0 then 1 else 0 : ℚ⟦X⟧)) = ∑ a ∈ range (r + 1),
        fun v => coeff j (letterSeries l a v * letterSeries l' (r - a) (stepMap l a v)) from
      funext fun v => by rw [Finset.sum_apply, ← map_sum, hsum],
      ← SkewMonoidAlgebra.singleAddHom_apply, map_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [SkewMonoidAlgebra.singleAddHom_apply]
    simp only [F, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 ha))]
  rw [sum_congr rfl hinner, sum_eq_single 0 (fun r _ hr => by
    simp only [if_neg hr, map_zero]
    exact SkewMonoidAlgebra.single_zero _) (fun h => absurd (mem_range.2 (by omega)) h)]
  rw [show stepMap l' 0 * stepMap l 0 = 1 from AffineEquiv.ext fun v => by
    simp only [AffineEquiv.coe_mul, Function.comp_apply, stepMap_apply]
    refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
    · simp [letterSwap, l, l']
    · simp [stepLabels, letterSwap, l, l'], inv_one, if_pos rfl, coeff_one]
  split_ifs
  · rfl
  · exact SkewMonoidAlgebra.single_zero _

/-- At every power `h ^ j` the functions of the series have degree at most `2 j - d`. -/
def IsExcess (d : ℤ) (T : OperatorSeries m) : Prop :=
  ∀ (j : ℕ) g, DegreeLT (2 * (j : ℤ) + 1 - d).toNat ((coeff j T).coeff g)

/-- All the changes of labellings in the series are translations. -/
def IsTranslational (T : OperatorSeries m) : Prop :=
  ∀ j : ℕ, ∀ g ∈ (coeff j T).support, ∃ t, ∀ v, g v = v + t

variable {d e : ℤ} {T U : OperatorSeries m}

theorem IsExcess.mono (hT : IsExcess d T) (h : e ≤ d) : IsExcess e T :=
  fun j g => (hT j g).mono (by omega)

theorem IsExcess.sub (hT : IsExcess d T) (hU : IsExcess d U) : IsExcess d (T - U) := fun j g => by
  rw [map_sub, SkewMonoidAlgebra.coeff_sub]
  exact (hT j g).sub (hU j g)

theorem isExcess_one : IsExcess 0 (1 : OperatorSeries m) := fun j g => by
  classical
  rw [coeff_one]
  split_ifs with h
  · subst h
    rw [SkewMonoidAlgebra.coeff_one, Finsupp.single_apply]
    split_ifs
    exacts [degreeLT_one_const 1, degreeLT_zero _]
  · exact degreeLT_zero _

/-- Excesses add in a product. -/
theorem IsExcess.mul (hT : IsExcess d T) (hU : IsExcess e U) : IsExcess (d + e) (T * U) :=
  fun j g => by
    classical
    rw [coeff_mul, coeff_finsetSum_apply]
    refine DegreeLT.finsetSum _ fun p hp => ?_
    rw [SkewMonoidAlgebra.coeff_mul, SkewMonoidAlgebra.sum_def']
    refine DegreeLT.finsetSum _ fun g₁ _ => ?_
    rw [SkewMonoidAlgebra.sum_def']
    refine DegreeLT.finsetSum _ fun g₂ _ => ?_
    split_ifs
    · rw [← mem_antidiagonal.1 hp]
      exact (hT p.1 g₁).mul_excess ((hU p.2 g₂).comp (L := (g₁⁻¹).linear) fun v s => by
        simpa [add_comm] using (g₁⁻¹).map_vadd v s)
    · exact degreeLT_zero _

theorem isExcess_wordOperator : ∀ w : BraidWord m, IsExcess 0 (wordOperator w)
  | [] => isExcess_one
  | l :: w => by
    rw [wordOperator_cons]
    refine (IsExcess.mul (d := 0) (fun j g => ?_) (isExcess_wordOperator w)).mono (by omega)
    classical
    rw [letterOperator, coeff_mk, coeff_finsetSum_apply]
    refine DegreeLT.finsetSum _ fun k _ => ?_
    rw [SkewMonoidAlgebra.coeff_single_apply]
    split_ifs
    exacts [hasExcess_letterSeries l k j, degreeLT_zero _]

/-- A word with trivial permutation only translates the labels. -/
theorem isTranslational_wordOperator {w : BraidWord m}
    (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) : IsTranslational (wordOperator w) := by
  classical
  intro j g hg
  rw [coeff_wordOperator w (Nat.lt_succ_self j)] at hg
  rw [SkewMonoidAlgebra.mem_support_iff, coeff_finsetSum_apply] at hg
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hg
  rw [SkewMonoidAlgebra.coeff_single_apply] at hk
  obtain rfl := (ite_ne_right_iff.1 hk).1
  refine ⟨-(0, afterLabels w (fun i => (k i : ℕ)) 0), fun v => ?_⟩
  refine (AffineEquiv.injective (stepsMap w fun i => (k i : ℕ))) ?_
  rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply, stepsMap_apply]
  have h := afterLabels_add w (fun i => (k i : ℕ)) 0
    (v.2 - afterLabels w (fun i => (k i : ℕ)) 0)
  simp only [hw, zero_add] at h
  simp [hw, ← sub_eq_add_neg]
  exact Prod.ext rfl (by simpa using h.symm)

/-- The commutator of two translational series gains one unit of excess. -/
theorem IsExcess.commutator (hT : IsExcess d T) (hU : IsExcess e U) (hT' : IsTranslational T)
    (hU' : IsTranslational U) : IsExcess (d + e + 1) (T * U - U * T) := fun j g => by
  classical
  have hswap : coeff j (U * T) = ∑ p ∈ antidiagonal j, coeff p.2 U * coeff p.1 T := by
    rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    rfl
  rw [map_sub, hswap, coeff_mul, ← sum_sub_distrib, coeff_finsetSum_apply]
  refine DegreeLT.finsetSum _ fun p hp => ?_
  rw [SkewMonoidAlgebra.coeff_sub, Finsupp.sub_apply, SkewMonoidAlgebra.coeff_mul,
    SkewMonoidAlgebra.coeff_mul, SkewMonoidAlgebra.sum_def', SkewMonoidAlgebra.sum_def']
  simp only [SkewMonoidAlgebra.sum_def']
  rw [sum_comm (s := (coeff p.2 U).support), ← sum_sub_distrib]
  refine DegreeLT.finsetSum _ fun g₁ hg₁ => ?_
  rw [← sum_sub_distrib]
  refine DegreeLT.finsetSum _ fun g₂ hg₂ => ?_
  obtain ⟨s, hs⟩ := hT' p.1 g₁ hg₁
  obtain ⟨t, ht⟩ := hU' p.2 g₂ hg₂
  have hinv : ∀ {g : Labels m ≃ᵃ[ℤ] Labels m} {s : Labels m}, (∀ v, g v = v + s) →
      ∀ v, g⁻¹ v = v + -s := fun {g} {s} h v => g.injective (by
        rw [AffineEquiv.inv_def, AffineEquiv.apply_symm_apply, h]; simp)
  have hcomm : g₂ * g₁ = g₁ * g₂ := AffineEquiv.ext fun v => by
    simp only [AffineEquiv.coe_mul, Function.comp_apply, hs, ht]; ring
  rw [hcomm]
  split_ifs
  · set F := (coeff p.1 T).coeff g₁
    set G := (coeff p.2 U).coeff g₂
    rw [show F * g₁ • G - G * g₂ • F =
      F * ((fun v => G (v + -s)) - G) + -(G * ((fun v => F (v + -t)) - F)) from funext fun v => by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, labels_smul_apply,
          hinv hs, hinv ht]
        ring]
    rw [← mem_antidiagonal.1 hp]
    have hF := hT p.1 g₁
    have hG := hU p.2 g₂
    have hF' : DegreeLT (2 * (p.1 : ℤ) + 1 - (d + 1)).toNat ((fun v => F (v + -t)) - F) :=
      (hF.sub_translate _).mono (by omega)
    have hG' : DegreeLT (2 * (p.2 : ℤ) + 1 - (e + 1)).toNat ((fun v => G (v + -s)) - G) :=
      (hG.sub_translate _).mono (by omega)
    exact ((hF.mul_excess hG').mono (by omega)).add ((hG.mul_excess hF').mono (by omega)).neg
  · simpa using degreeLT_zero _

end Canon.Perturbative

end
