import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.AnalyticColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DoubletPowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.WeightAdditive

/-!
# Deleting a Kirby coloured circle and its meridian

A circle with a Kirby colour of degree `γ` around a strand `V_a` whose colour is weighted by
`d(a)` leaves the weight of `a` below. At the parameters `r - 1 - 2 j` of the degree `0`
at most four weights survive, and an additive number that follows the phases of the line modules
takes their combination to `Δ₊ Δ₋` times its value at the trivial colour.

## Main definitions

* `Canon.UnrolledWeightModule.deletionWeight`

## Main results

* `Canon.UnrolledWeightModule.sum_deletionWeight_mul_of_relations`
* `Canon.UnrolledWeightModule.sum_deletionWeight_mul`
* `Canon.UnrolledWeightModule.sum_prod_deletionWeight_mul`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finset Module

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The weight of the colour `V_a` of a strand encircled by a Kirby colour `Ω_γ`:
`(-1)^(r-1) r ∑ d(c) q^(a c)` over the parameters `c` of the Kirby colour. -/
def deletionWeight (r : ℕ) (γ a : ℂ) : ℂ :=
  ∑ i ∈ range r, modifiedDim r (γ + r - 1 - 2 * i) *
    ((-1) ^ (r - 1) * r * qPow r (a * (γ + r - 1 - 2 * i)))

omit [r.AtLeastTwo] in
lemma add_sub_two_mul_ne_intCast {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n) (i : ℕ) (n : ℤ) :
    γ + r - 1 - 2 * i ≠ n := fun h =>
  hγ (n - r + 1 + 2 * i) (by push_cast; linear_combination h)

/-- The modified dimension is even off the integers. -/
lemma modifiedDim_neg {a : ℂ} (ha : ∀ n : ℤ, a ≠ n) : modifiedDim r (-a) = modifiedDim r a := by
  have hn : ∀ n : ℤ, -a ≠ n := fun n h => ha (-n) (by push_cast; linear_combination -h)
  have h1 := modifiedDim_mul_qBracket (r := r) ha
  have h2 := modifiedDim_mul_qBracket (r := r) hn
  have hneg : ∀ x, qBracket r (-x) = -qBracket r x := fun x => by
    rw [qBracket, qBracket, neg_neg]; ring
  rw [show (r : ℂ) * -a = -(r * a) by ring, hneg, hneg] at h2
  refine mul_right_cancel₀ (qBracket_mul_self_ne_zero (r := r) ha) ?_
  linear_combination -h1 - h2

/-- Reversing the encircling circle reverses the parameter. -/
lemma deletionWeight_neg {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n) (a : ℂ) :
    deletionWeight r (-γ) a = deletionWeight r γ (-a) := by
  rw [deletionWeight, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hlt := mem_range.1 hi
  rw [show -γ + r - 1 - 2 * ((r - 1 - i : ℕ) : ℂ) = -(γ + r - 1 - 2 * i) by
    push_cast [Nat.cast_sub (show i ≤ r - 1 by omega), Nat.cast_sub (show 1 ≤ r by omega)]; ring,
    modifiedDim_neg (add_sub_two_mul_ne_intCast hγ i), mul_neg, neg_mul]

/-- The sum of the powers of `q^(-2 n)` over a period. -/
lemma sum_qPow_neg_two_mul (n : ℤ) :
    ∑ i ∈ range r, qPow r (-(2 * (n : ℂ) * i)) = if (r : ℤ) ∣ n then (r : ℂ) else 0 := by
  have h : ∀ i : ℕ, qPow r (-(2 * (n : ℂ) * i)) = qPow r (-(2 * (n : ℂ))) ^ i := fun i => by
    rw [← qPow_nat_mul]; congr 1; ring
  simp only [h]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [(qPow_eq_one_iff (NeZero.ne r)).2 ⟨-k, by push_cast; ring⟩]
    simp
  · have hne : qPow r (-(2 * (n : ℂ))) ≠ 1 := fun e => by
      obtain ⟨k, hk⟩ := (qPow_eq_one_iff (NeZero.ne r)).1 e
      refine hd ⟨-k, ?_⟩
      have : (n : ℂ) = ((r * -k : ℤ) : ℂ) := by push_cast; linear_combination -hk / 2
      exact_mod_cast this
    rw [geom_sum_eq hne, ← qPow_nat_mul,
      (qPow_eq_one_iff (NeZero.ne r)).2 ⟨-n, by push_cast; ring⟩, sub_self, zero_div]

/-- The weights at integral parameters. -/
theorem deletionWeight_intCast_mul {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n) (a : ℤ) :
    deletionWeight r γ a * qBracket r (r * (γ + r - 1)) =
      (r : ℂ) ^ 3 * ((if (r : ℤ) ∣ a + 1 then qPow r ((a + 1) * (γ + r - 1)) else 0) -
        if (r : ℤ) ∣ a - 1 then qPow r ((a - 1) * (γ + r - 1)) else 0) := by
  have hper : ∀ i : ℕ,
      qBracket r (r * (γ + r - 1)) = qBracket r (r * (γ + r - 1 - 2 * i)) := fun i => by
    have h : ∀ j : ℤ, qPow r (2 * r * (j : ℂ)) = 1 :=
      fun j => (qPow_eq_one_iff (NeZero.ne r)).2 ⟨j, rfl⟩
    simp only [qBracket]
    rw [show (r : ℂ) * (γ + r - 1 - 2 * i) =
        r * (γ + r - 1) + 2 * r * ((-(i : ℤ) : ℤ) : ℂ) by push_cast; ring,
      show -((r : ℂ) * (γ + r - 1) + 2 * r * ((-(i : ℤ) : ℤ) : ℂ)) =
        -(r * (γ + r - 1)) + 2 * r * ((i : ℤ) : ℂ) by push_cast; ring,
      qPow_add, qPow_add r (-(r * (γ + r - 1))), h, h, mul_one, mul_one]
  have hterm : ∀ i : ℕ, modifiedDim r (γ + r - 1 - 2 * i) *
        ((-1) ^ (r - 1) * r * qPow r (a * (γ + r - 1 - 2 * i))) * qBracket r (r * (γ + r - 1)) =
      (r : ℂ) ^ 2 * (qPow r ((a + 1) * (γ + r - 1)) * qPow r (-(2 * ((a + 1 : ℤ) : ℂ) * i)) -
        qPow r ((a - 1) * (γ + r - 1)) * qPow r (-(2 * ((a - 1 : ℤ) : ℂ) * i))) := fun i => by
    have h1 := modifiedDim_mul_qBracket (r := r) (add_sub_two_mul_ne_intCast (r := r) hγ i)
    have h2 : ((-1 : ℂ) ^ (r - 1)) * (-1) ^ (r - 1) = 1 := by rw [← mul_pow]; simp
    have h3 : qBracket r (γ + r - 1 - 2 * i) * qPow r (a * (γ + r - 1 - 2 * i)) =
        qPow r ((a + 1) * (γ + r - 1)) * qPow r (-(2 * ((a + 1 : ℤ) : ℂ) * i)) -
          qPow r ((a - 1) * (γ + r - 1)) * qPow r (-(2 * ((a - 1 : ℤ) : ℂ) * i)) := by
      simp only [qBracket, sub_mul, ← qPow_add]
      congr 2 <;> push_cast <;> ring
    rw [hper i]
    linear_combination ((-1 : ℂ) ^ (r - 1) * r * qPow r (a * (γ + r - 1 - 2 * i))) * h1 +
      ((r : ℂ) ^ 2 * qBracket r (γ + r - 1 - 2 * i) * qPow r (a * (γ + r - 1 - 2 * i))) * h2 +
      (r : ℂ) ^ 2 * h3
  rw [deletionWeight, Finset.sum_mul, sum_congr rfl fun i _ => hterm i, ← mul_sum,
    sum_sub_distrib, ← mul_sum, ← mul_sum, sum_qPow_neg_two_mul, sum_qPow_neg_two_mul]
  split_ifs <;> ring

/-- The weight spaces of `V_α` count its standard weights. -/
lemma weightDim_highestWeightModule (α μ : ℂ) :
    (weightDim (highestWeightModule r α) μ : ℂ) =
      ∑ i ∈ range r, if hwWeight r α i = μ then 1 else 0 := by
  classical
  rw [← Fin.sum_univ_eq_sum_range (fun i => if hwWeight r α i = μ then (1 : ℂ) else 0)]
  by_cases h : ∃ i : Fin r, hwWeight r α i = μ
  · obtain ⟨i, rfl⟩ := h
    rw [sum_eq_single i (fun j _ hj => if_neg fun e => hj (hwWeight_injective α e))
      (fun hi => absurd (mem_univ i) hi), if_pos rfl]
    have hne : (⟨Pi.single i 1, single_mem_weightSpace α i⟩ :
        weightSpace (highestWeightModule r α).obj (hwWeight r α i)) ≠ 0 := fun e =>
      one_ne_zero (α := ℂ) ((Pi.single_eq_same (M := fun _ : Fin r => ℂ) i 1).symm.trans
        (congrFun (congrArg Subtype.val e) i))
    rw [weightDim, finrank_eq_one _ hne fun v =>
      ⟨(show Fin r → ℂ from v.1) i, Subtype.ext (eq_single_of_mem_weightSpace v.2).symm⟩,
      Nat.cast_one]
  · have hbot : weightSpace (highestWeightModule r α).obj μ = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun v hv => funext fun i =>
        apply_eq_zero_of_mem_weightSpace hv fun e => h ⟨i, e.symm⟩
    rw [sum_eq_zero fun i _ => if_neg fun e => h ⟨i, e⟩, weightDim, hbot, finrank_bot,
      Nat.cast_zero]

/-- The weight spaces of a line module, counted in `ℂ`. -/
lemma cast_weightDim_lineModule (k : ℤ) (μ : ℂ) :
    (weightDim (lineModule r k) μ : ℂ) = if (k : ℂ) * r = μ then 1 else 0 := by
  rw [weightDim_lineModule]
  simp only [eq_comm, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- A line module on the right moves the weights by its weight. -/
theorem weightDim_tensor_lineModule (X : UnrolledWeightModule r) (k : ℤ) (μ : ℂ) :
    weightDim (X ⊗ lineModule r k) μ = weightDim X (μ - k * r) := by
  let e : (X ⊗ lineModule r k).obj ≃ₗ[ℂ] X.obj := TensorProduct.rid ℂ X.obj
  have hL : ∀ y : (lineModule r k).obj,
      (lineModule r k).obj.action H y = ((k : ℂ) * r) • y := fun y =>
    mem_weightSpace.1 (mem_weightSpace_lineModule k y)
  have hH : ∀ t, e ((X ⊗ lineModule r k).obj.action H t) =
      X.obj.action H (e t) + ((k : ℂ) * r) • e t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      exact ((congrArg e (map_add _ a b)).trans (map_add e _ _)).trans
        ((congrArg₂ (· + ·) ha hb).trans (by rw [map_add e a b, map_add, smul_add]; abel))
    | tmul x y =>
      refine (congrArg e (H_tmul x y)).trans ((map_add e _ _).trans ?_)
      rw [hL]
      show (show ℂ from y) • X.obj.action H x + (((k : ℂ) * r) * (show ℂ from y)) • x =
        X.obj.action H ((show ℂ from y) • x) + ((k : ℂ) * r) • (show ℂ from y) • x
      rw [map_smul, mul_smul]
  have hmap : (weightSpace (X ⊗ lineModule r k).obj μ).map e.toLinearMap =
      weightSpace X.obj (μ - k * r) := by
    ext g
    obtain ⟨t, rfl⟩ := e.surjective g
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, e.injective.eq_iff, exists_eq_right,
      mem_weightSpace, sub_smul, eq_sub_iff_add_eq]
    rw [← e.injective.eq_iff, hH, map_smul e]
  rw [weightDim, ← LinearEquiv.finrank_map_eq e, hmap]
  rfl

/-- The weighted colours of degree `0`: two relations between the values at `±(r - 1)` and, for
even `r`, at `±1` leave `Δ₊ Δ₋` times the value `E₀` of the trivial colour. -/
theorem sum_deletionWeight_mul_of_relations (hr : ¬ 4 ∣ r) {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n)
    (f : ℂ → ℂ) (E₀ : ℂ)
    (hhi : qPow r (r * (γ + r - 1)) * f ((r : ℂ) - 1) -
        qPow r (-(r * (γ + r - 1))) * f (1 - r) = qBracket r (r * (γ + r - 1)) * E₀)
    (hlo : Even r → f (-1) - f 1 = qBracket r (r * (γ + r - 1)) * E₀) :
    ∑ j ∈ range r, deletionWeight r γ ((r : ℂ) - 1 - 2 * j) * f ((r : ℂ) - 1 - 2 * j) =
      deltaPlus r * deltaMinus r * E₀ := by
  classical
  set c : ℂ := γ + r - 1 with hc
  have hc0 : qBracket r (r * c) ≠ 0 := qBracket_mul_self_ne_zero
    (fun n h => add_sub_two_mul_ne_intCast (r := r) hγ 0 n (by simpa [hc] using h))
  have hterm : ∀ j ∈ range r, deletionWeight r γ ((r : ℂ) - 1 - 2 * j) *
        f ((r : ℂ) - 1 - 2 * j) * qBracket r (r * c) =
      (r : ℂ) ^ 3 *
        ((if r ∣ 2 * j then
            qPow r (((r : ℂ) - 2 * j) * c) * f ((r : ℂ) - 1 - 2 * j)
          else 0) -
        if r ∣ 2 * (j + 1) then
            qPow r (((r : ℂ) - 2 * (j + 1)) * c) * f ((r : ℂ) - 1 - 2 * j)
          else 0) := fun j _ => by
    have h := deletionWeight_intCast_mul (r := r) hγ ((r : ℤ) - 1 - 2 * j)
    have d1 : (r : ℤ) ∣ (r : ℤ) - 1 - 2 * j + 1 ↔ r ∣ 2 * j := by
      rw [show (r : ℤ) - 1 - 2 * j + 1 = r - ((2 * j : ℕ) : ℤ) by push_cast; ring,
        dvd_sub_right (dvd_refl _)]
      exact Int.natCast_dvd_natCast
    have d2 : (r : ℤ) ∣ (r : ℤ) - 1 - 2 * j - 1 ↔ r ∣ 2 * (j + 1) := by
      rw [show (r : ℤ) - 1 - 2 * j - 1 = r - ((2 * (j + 1) : ℕ) : ℤ) by push_cast; ring,
        dvd_sub_right (dvd_refl _)]
      exact Int.natCast_dvd_natCast
    simp only [d1, d2] at h
    push_cast at h
    rw [← hc, show (r : ℂ) - 1 - 2 * j + 1 = r - 2 * j by ring,
      show (r : ℂ) - 1 - 2 * j - 1 = r - 2 * (j + 1) by ring] at h
    rw [mul_right_comm, h]
    split_ifs <;> ring
  refine mul_right_cancel₀ hc0 ?_
  rw [Finset.sum_mul, sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, ← sum_filter, ← sum_filter]
  have hdelta := halfOrder_mul_delta (r := r) hr
  rcases Nat.even_or_odd r with he | ho
  · obtain ⟨s, hs⟩ : ∃ s, r = 4 * s + 2 := ⟨r / 4, by obtain ⟨k, hk⟩ := he; omega⟩
    have f1 : ((range r).filter fun j => r ∣ 2 * j) = {0, 2 * s + 1} := by
      ext j
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      refine ⟨fun ⟨hj, k, hk⟩ => ?_, fun h => ?_⟩
      · rcases k with _ | _ | k
        · omega
        · omega
        · exfalso; nlinarith
      · rcases h with rfl | rfl
        · exact ⟨by omega, dvd_zero _⟩
        · exact ⟨by omega, 1, by omega⟩
    have f2 : ((range r).filter fun j => r ∣ 2 * (j + 1)) = {2 * s, 4 * s + 1} := by
      ext j
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      refine ⟨fun ⟨hj, k, hk⟩ => ?_, fun h => ?_⟩
      · rcases k with _ | _ | _ | k
        · omega
        · omega
        · omega
        · exfalso; nlinarith
      · rcases h with rfl | rfl
        · exact ⟨by omega, 1, by omega⟩
        · exact ⟨by omega, 2, by omega⟩
    have hd : deltaPlus r * deltaMinus r = 2 * (r : ℂ) ^ 3 := by
      rw [halfOrder, if_pos he, show r / 2 = 2 * s + 1 by omega] at hdelta
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (2 * s))) (hdelta.trans ?_)
      rw [hs]; push_cast; ring
    rw [f1, f2, sum_pair (by omega), sum_pair (by omega), hd]
    replace hlo := hlo he
    rw [show (r : ℂ) = 4 * s + 2 by rw [hs]; push_cast; ring] at hhi hlo ⊢
    push_cast
    ring_nf at hhi hlo ⊢
    simp only [qPow_zero] at *
    linear_combination ((4 * (s : ℂ) + 2) ^ 3) * (hhi + hlo)
  · have f1 : ((range r).filter fun j => r ∣ 2 * j) = {0} := by
      ext j
      simp only [mem_filter, mem_range, mem_singleton]
      exact ⟨fun ⟨hj, h⟩ => Nat.eq_zero_of_dvd_of_lt
        ((Nat.coprime_two_right.2 ho).dvd_of_dvd_mul_left h) hj,
        fun h => h ▸ ⟨NeZero.pos r, dvd_zero _⟩⟩
    have f2 : ((range r).filter fun j => r ∣ 2 * (j + 1)) = {r - 1} := by
      ext j
      simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hj, h⟩ => ?_, fun h => ?_⟩
      · have := Nat.le_of_dvd j.succ_pos ((Nat.coprime_two_right.2 ho).dvd_of_dvd_mul_left h)
        omega
      · have := NeZero.pos r
        subst h
        exact ⟨by omega, by rw [show r - 1 + 1 = r by omega]; exact dvd_mul_left _ _⟩
    have hd : deltaPlus r * deltaMinus r = (r : ℂ) ^ 3 := by
      rw [halfOrder, if_neg (Nat.not_even_iff_odd.2 ho)] at hdelta
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne r)) (hdelta.trans ?_)
      ring
    rw [f1, f2, sum_singleton, sum_singleton, hd,
      Nat.cast_sub (show 1 ≤ r from NeZero.pos r)]
    push_cast
    rw [show ((r : ℂ) - 2 * 0) * c = r * c by ring, show (r : ℂ) - 1 - 2 * 0 = r - 1 by ring,
      show ((r : ℂ) - 2 * (r - 1 + 1)) * c = -(r * c) by ring,
      show (r : ℂ) - 1 - 2 * (r - 1) = 1 - r by ring]
    linear_combination ((r : ℂ) ^ 3) * hhi

section Additive

variable {F : UnrolledWeightModule r → ℂ} (hiso : ∀ X Y, (X ≅ Y) → F X = F Y)
  (hadd : ∀ (X : UnrolledWeightModule r) (p : Submodule ℂ X.obj)
    (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p),
    F X = F (subObject p hp) + F (quotientObject p hp))

include hiso hadd in
/-- `V_(a+2)` and the lowest weight of `V_a` have the composition factors of `V_a` and the highest
weight of `V_(a+2)`. -/
theorem apply_highestWeightModule_add_two (k : ℤ) :
    F (highestWeightModule r ((k + 1) * r + 1)) + F (lineModule r k) =
      F (highestWeightModule r ((k + 1) * r - 1)) + F (lineModule r (k + 2)) := by
  have h := sum_mul_eq_zero_of_weightDim hiso hadd (ι := Fin 4) ![1, 1, -1, -1]
    ![highestWeightModule r ((k + 1) * r + 1), lineModule r k,
      highestWeightModule r ((k + 1) * r - 1), lineModule r (k + 2)] fun μ => by
    let f : ℕ → ℂ := fun i => if ((k : ℂ) + 2) * r - 2 * i = μ then 1 else 0
    have h0 : ∀ i : ℕ, hwWeight r ((k + 1) * r + 1) i = ((k : ℂ) + 2) * r - 2 * i := fun i => by
      rw [hwWeight]; ring
    have h1 : ∀ i : ℕ, hwWeight r ((k + 1) * r - 1) i =
        ((k : ℂ) + 2) * r - 2 * (i + 1 : ℕ) := fun i => by rw [hwWeight]; push_cast; ring
    have e : ∑ i ∈ range r, f i + f r = ∑ i ∈ range r, f (i + 1) + f 0 :=
      (sum_range_succ f r).symm.trans (sum_range_succ' f r)
    simp only [f, Nat.cast_zero, mul_zero, sub_zero,
      show ((k : ℂ) + 2) * r - 2 * r = k * r by ring] at e
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, weightDim_highestWeightModule,
      cast_weightDim_lineModule, h0, h1, Int.cast_add, Int.cast_ofNat]
    linear_combination e
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  linear_combination h

include hiso hadd in
/-- An additive number with the phases of the line modules of degree `0` turns the weighted
colours of degree `0` into `Δ₊ Δ₋` times its value at the trivial line. -/
theorem sum_deletionWeight_mul (hr : ¬ 4 ∣ r) {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n)
    (hline : ∀ k : ℤ, Even ((r : ℤ) * k) → F (lineModule r k) =
      qPow r (-(k * r * (γ + r - 1))) * F (lineModule r 0))
    (hper : F (highestWeightModule r (r + 1)) =
      qPow r (-(2 * r * (γ + r - 1))) * F (highestWeightModule r (1 - r))) :
    ∑ j ∈ range r, deletionWeight r γ ((r : ℂ) - 1 - 2 * j) *
        F (highestWeightModule r ((r : ℂ) - 1 - 2 * j)) =
      deltaPlus r * deltaMinus r * F (lineModule r 0) := by
  set c : ℂ := γ + r - 1 with hc
  have hX := apply_highestWeightModule_add_two hiso hadd (r := r) 0
  have hY := apply_highestWeightModule_add_two hiso hadd (r := r) (-1)
  simp only [Int.cast_zero, zero_add, one_mul, Int.cast_neg, Int.cast_one, neg_add_cancel,
    zero_mul, zero_sub] at hX hY
  rw [hper, hline 2 (even_two.mul_left _)] at hX
  rw [show (-1 : ℤ) + 2 = 1 by norm_num] at hY
  push_cast at hX
  -- the two ends of the range
  have hhi : qPow r (r * c) * F (highestWeightModule r ((r : ℂ) - 1)) -
      qPow r (-(r * c)) * F (highestWeightModule r (1 - r)) =
      qBracket r (r * c) * F (lineModule r 0) := by
    have e1 : qPow r (r * c) * qPow r (-(2 * r * c)) = qPow r (-(r * c)) := by
      rw [← qPow_add]; congr 1; ring
    rw [qBracket]
    linear_combination -(qPow r (r * c)) * hX +
      (F (highestWeightModule r (1 - r)) - F (lineModule r 0)) * e1
  -- the two parameters `±1`
  have hlo : Even r → F (highestWeightModule r (-1)) - F (highestWeightModule r 1) =
      qBracket r (r * c) * F (lineModule r 0) := fun he => by
    have he' : ∀ k : ℤ, Even ((r : ℤ) * k) := fun k => (he.natCast (α := ℤ)).mul_right k
    rw [hline (-1) (he' _), hline 1 (he' _)] at hY
    push_cast at hY
    rw [qBracket]
    rw [show -(-1 * (r : ℂ) * c) = r * c by ring, show -(1 * (r : ℂ) * c) = -(r * c) by ring]
      at hY
    linear_combination -hY
  exact sum_deletionWeight_mul_of_relations hr hγ (fun a => F (highestWeightModule r a)) _
    hhi hlo

include hiso hadd in
/-- The same for either orientation `t` of the deleted circle. -/
theorem sum_deletionWeight_mul_of_sign (hr : ¬ 4 ∣ r) {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n) {t : ℤ}
    (ht : t = 1 ∨ t = -1)
    (hline : ∀ k : ℤ, Even ((r : ℤ) * k) → F (lineModule r k) =
      qPow r (-(t * k * r * (γ + r - 1))) * F (lineModule r 0))
    (hper : F (highestWeightModule r (r + 1)) =
      qPow r (-(t * 2 * r * (γ + r - 1))) * F (highestWeightModule r (1 - r))) :
    ∑ j ∈ range r, deletionWeight r γ (t * ((r : ℂ) - 1 - 2 * j)) *
        F (highestWeightModule r ((r : ℂ) - 1 - 2 * j)) =
      deltaPlus r * deltaMinus r * F (lineModule r 0) := by
  rcases ht with rfl | rfl
  · simp only [Int.cast_one, one_mul] at hline hper ⊢
    exact sum_deletionWeight_mul hiso hadd hr hγ hline hper
  · have hn : ∀ n : ℤ, -γ ≠ n := fun n h => hγ (-n) (by push_cast; linear_combination -h)
    have h : ∀ k : ℤ, qPow r (-(((-1 : ℤ) : ℂ) * k * r * (γ + r - 1))) =
        qPow r (-((k : ℂ) * r * (-γ + r - 1))) := fun k => by
      have h1 : qPow r (2 * r * ((k * (r - 1) : ℤ) : ℂ)) = 1 :=
        (qPow_eq_one_iff (NeZero.ne r)).2 ⟨_, rfl⟩
      refine Eq.trans ?_ ((congrArg (qPow r (-((k : ℂ) * r * (-γ + r - 1))) * ·) h1).trans
        (mul_one _))
      rw [← qPow_add]
      congr 1; push_cast; ring
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [sum_congr rfl fun j _ => congrArg (· * _) (deletionWeight_neg hγ _).symm]
    refine sum_deletionWeight_mul hiso hadd hr hn (fun k hk => (hline k hk).trans ?_)
      (hper.trans ?_)
    · rw [h]
    · rw [← Int.cast_ofNat (R := ℂ) 2, h]

end Additive

/-- The deletion of several circles at once, for a number that is additive in every colour and
follows the phases of the line modules in each of them beside colours of a class `P` that has
those of degree `0` in the window. -/
theorem sum_prod_deletionWeight_mul (hr : ¬ 4 ∣ r) {P : UnrolledWeightModule r → Prop}
    (hP : ∀ j : Fin r, P (highestWeightModule r ((r : ℂ) - 1 - 2 * (j : ℕ))))
    (hP₀ : P (lineModule r 0)) {n : ℕ} {γ : Fin n → ℂ}
    (hγ : ∀ i, ∀ k : ℤ, γ i ≠ k) {t : Fin n → ℤ} (ht : ∀ i, t i = 1 ∨ t i = -1)
    {F : (Fin n → UnrolledWeightModule r) → ℂ}
    (hiso : ∀ U i X Y, (X ≅ Y) → F (Function.update U i X) = F (Function.update U i Y))
    (hadd : ∀ U i (X : UnrolledWeightModule r) (p : Submodule ℂ X.obj)
      (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p),
      F (Function.update U i X) = F (Function.update U i (subObject p hp)) +
        F (Function.update U i (quotientObject p hp)))
    (hline : ∀ U i (k : ℤ), (∀ j, P (U j)) → Even ((r : ℤ) * k) →
      F (Function.update U i (lineModule r k)) =
      qPow r (-(t i * k * r * (γ i + r - 1))) * F (Function.update U i (lineModule r 0)))
    (hper : ∀ U i, (∀ j, P (U j)) →
      F (Function.update U i (highestWeightModule r (r + 1))) =
      qPow r (-(t i * 2 * r * (γ i + r - 1))) *
        F (Function.update U i (highestWeightModule r (1 - r)))) :
    ∑ j : Fin n → Fin r, (∏ i, deletionWeight r (γ i) (t i * ((r : ℂ) - 1 - 2 * (j i : ℕ)))) *
        F (fun i => highestWeightModule r ((r : ℂ) - 1 - 2 * (j i : ℕ))) =
      (deltaPlus r * deltaMinus r) ^ n * F (fun _ => lineModule r 0) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Fintype.sum_unique, univ_eq_empty, prod_empty]
    exact congrArg F (funext fun i => i.elim0)
  | succ n ih =>
    let a : Fin r → ℂ := fun j => (r : ℂ) - 1 - 2 * (j : ℕ)
    have hstep : ∀ j₀ : Fin r,
        ∑ j : Fin n → Fin r, (∏ i, deletionWeight r (γ i.succ) (t i.succ * a (j i))) *
          F (Fin.cons (highestWeightModule r (a j₀)) fun i => highestWeightModule r (a (j i))) =
        (deltaPlus r * deltaMinus r) ^ n *
          F (Fin.cons (highestWeightModule r (a j₀)) fun _ => lineModule r 0) := fun j₀ =>
      ih (fun i => hγ i.succ) (fun i => ht i.succ)
        (F := fun U => F (Fin.cons (highestWeightModule r (a j₀)) U))
        (fun U i X Y e => by simpa only [Fin.cons_update] using hiso _ _ X Y e)
        (fun U i X p hp => by simpa only [Fin.cons_update] using hadd _ _ X p hp)
        (fun U i k hU hk => by
          simpa only [Fin.cons_update] using
            hline _ _ k (Fin.forall_fin_succ.2 ⟨by simpa using hP j₀, by simpa using hU⟩) hk)
        (fun U i hU => by
          simpa only [Fin.cons_update] using
            hper _ _ (Fin.forall_fin_succ.2 ⟨by simpa using hP j₀, by simpa using hU⟩))
    let U₀ : Fin (n + 1) → UnrolledWeightModule r := fun _ => lineModule r 0
    have hcons : ∀ X, (Fin.cons X fun _ : Fin n => lineModule r 0) = Function.update U₀ 0 X :=
      fun X => funext (Fin.cases (by simp) fun i => by simp [U₀, Fin.succ_ne_zero])
    have h₀ := sum_deletionWeight_mul_of_sign (F := fun X => F (Function.update U₀ 0 X))
      (fun X Y e => hiso _ _ X Y e) (fun X p hp => hadd _ _ X p hp) hr (hγ 0) (ht 0)
      (hline U₀ 0 · fun _ => hP₀) (hper U₀ 0 fun _ => hP₀)
    rw [← Fin.sum_univ_eq_sum_range (fun j => deletionWeight r (γ 0) (t 0 * ((r : ℂ) - 1 - 2 * j)) *
        F (Function.update U₀ 0 (highestWeightModule r ((r : ℂ) - 1 - 2 * j))))] at h₀
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin r).sum_comp, Fintype.sum_prod_type]
    calc _ = ∑ j₀ : Fin r, deletionWeight r (γ 0) (t 0 * a j₀) *
          ((deltaPlus r * deltaMinus r) ^ n *
            F (Fin.cons (highestWeightModule r (a j₀)) fun _ => lineModule r 0)) := by
          refine sum_congr rfl fun j₀ _ => ?_
          rw [← hstep, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [Fin.prod_univ_succ, show (fun i => highestWeightModule r ((r : ℂ) - 1 -
              2 * (((Fin.consEquiv fun _ => Fin r) (j₀, j) i : Fin r) : ℕ))) =
            Fin.cons (highestWeightModule r (a j₀)) (fun i => highestWeightModule r (a (j i)))
            from funext (Fin.cases rfl fun _ => rfl)]
          exact mul_assoc _ _ _
      _ = _ := by
          rw [pow_succ, mul_assoc, ← show F (Function.update U₀ 0 (lineModule r 0)) = F U₀ by
            rw [Function.update_eq_self_iff.2 rfl], ← h₀, mul_sum]
          refine sum_congr rfl fun j₀ _ => ?_
          rw [hcons]
          ring

end Canon.UnrolledWeightModule
