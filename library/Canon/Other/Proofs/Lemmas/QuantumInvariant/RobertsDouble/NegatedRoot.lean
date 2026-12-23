import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.Lemmas.QuantumGroup.NegatedParameter
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Spin network terms at the negated root

On an even colouring the spin network term is the same at `q` and at `-q`: the sign of a
tetrahedral coefficient is that of half the colours on its edges times one sign for each of its
faces, the sign of a trihedral coefficient is that of half the colours on its face, and every face
lies on two tetrahedra.

## Main results

* `Canon.thetaCoefficient_neg_unit`, `Canon.tetrahedralCoefficient_neg_unit`
* `Canon.GluedTriangulation.spinNetworkTerm_neg_unit`
-/

open Finset

namespace Canon

variable {K : Type*} [Field K] (q : Kˣ)

/-- The sum of the products in pairs of three numbers. -/
def colourPairSum (x y z : ℕ) : ℕ := x * y + x * z + y * z

theorem colourPairSum_comp_perm (g : Fin 3 → ℕ) (π : Equiv.Perm (Fin 3)) :
    colourPairSum (g (π 0)) (g (π 1)) (g (π 2)) = colourPairSum (g 0) (g 1) (g 2) := by
  have h₁ := Equiv.sum_comp π g
  have h₂ := Equiv.sum_comp π fun l => g l ^ 2
  simp only [Fin.sum_univ_three] at h₁ h₂
  have h₃ := congrArg (· ^ 2) h₁
  simp only [colourPairSum]
  linarith

private theorem two_mul_choose_two (n : ℕ) : 2 * (n.choose 2 : ℤ) = (n : ℤ) ^ 2 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    push_cast
    linarith

/-- The sign of a trihedral coefficient under `q ↦ -q`. -/
theorem thetaCoefficient_neg_unit (a b c : ℕ) :
    thetaCoefficient (-q) (b + c) (a + c) (a + b) =
      (-1) ^ (a + b + c) * thetaCoefficient q (b + c) (a + c) (a + b) := by
  have hs : (b + c + (a + c) + (a + b)) / 2 = a + b + c := by omega
  have hc : (b + c + (a + c) - (a + b)) / 2 = c := by omega
  have ha : (a + c + (a + b) - (b + c)) / 2 = a := by omega
  have hb : (a + b + (b + c) - (a + c)) / 2 = b := by omega
  simp only [thetaCoefficient, hs, ha, hb, hc, qFactorial_neg_unit]
  have he : c.choose 2 + a.choose 2 + b.choose 2 + (a + b + c + 1).choose 2 =
      (b + c).choose 2 + (a + c).choose 2 + (a + b).choose 2 + (a + b + c) := by
    have := two_mul_choose_two a; have := two_mul_choose_two b; have := two_mul_choose_two c
    have h₁ := two_mul_choose_two (b + c); have h₂ := two_mul_choose_two (a + c)
    have h₃ := two_mul_choose_two (a + b); have h₄ := two_mul_choose_two (a + b + c + 1)
    push_cast at h₁ h₂ h₃ h₄
    have h : (2 : ℤ) * (c.choose 2 + a.choose 2 + b.choose 2 + (a + b + c + 1).choose 2 : ℕ) =
        2 * ((b + c).choose 2 + (a + c).choose 2 + (a + b).choose 2 + (a + b + c) : ℕ) := by
      push_cast
      linarith
    exact_mod_cast mul_left_cancel₀ two_ne_zero h
  have h0 : ∀ n : ℕ, ((-1 : K)) ^ n ≠ 0 := fun n => pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  set P := (-1 : K) ^ (b + c).choose 2 * (-1) ^ (a + c).choose 2 * (-1) ^ (a + b).choose 2
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (h0 _) (h0 _)) (h0 _)
  have key : (-1 : K) ^ c.choose 2 * (-1) ^ a.choose 2 * (-1) ^ b.choose 2 *
      (-1) ^ (a + b + c + 1).choose 2 = (-1) ^ (a + b + c) * P := by
    simp only [P, ← pow_add, he]
    ring_nf
  set F := qFactorial q
  calc _ = ((-1) ^ (a + b + c) * (F c * F a * F b * F (a + b + c + 1)) *
          ((-1 : K) ^ c.choose 2 * (-1) ^ a.choose 2 * (-1) ^ b.choose 2 *
            (-1) ^ (a + b + c + 1).choose 2)) / (F (b + c) * F (a + c) * F (a + b) * P) := by
        simp only [P]; ring
    _ = _ := by
        rw [key, ← mul_assoc, mul_div_mul_right _ _ hP]
        ring

/-- The sign of a tetrahedral coefficient under `q ↦ -q`, for even colours. -/
theorem tetrahedralCoefficient_neg_unit {i j k l m n : ℕ}
    (h : k ≤ i + j ∧ j ≤ i + k ∧ i ≤ j + k) (h' : n ≤ i + m ∧ m ≤ i + n ∧ i ≤ m + n)
    (h'' : n ≤ j + l ∧ l ≤ j + n ∧ j ≤ l + n) (h''' : m ≤ k + l ∧ l ≤ k + m ∧ k ≤ l + m) :
    tetrahedralCoefficient (-q) (2 * i) (2 * j) (2 * k) (2 * l) (2 * m) (2 * n) =
      (-1) ^ (i + j + k + l + m + n +
          (colourPairSum i j k + colourPairSum i m n + colourPairSum j l n + colourPairSum k l m)) *
        tetrahedralCoefficient q (2 * i) (2 * j) (2 * k) (2 * l) (2 * m) (2 * n) := by
  have hT : faceSums (2 * i) (2 * j) (2 * k) (2 * l) (2 * m) (2 * n) =
      ![i + j + k, i + m + n, j + l + n, k + l + m] := by
    funext a; fin_cases a <;> simp [faceSums] <;> omega
  have hQ : quadSums (2 * i) (2 * j) (2 * k) (2 * l) (2 * m) (2 * n) =
      ![i + j + l + m, i + k + l + n, j + k + m + n] := by
    funext a; fin_cases a <;> simp [quadSums] <;> omega
  set R := i + j + k + l + m + n +
    (colourPairSum i j k + colourPairSum i m n + colourPairSum j l n + colourPairSum k l m) with hR
  simp only [tetrahedralCoefficient, quantumSixJ, hT, hQ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.mem_Icc, Finset.sup_le_iff, Finset.le_inf'_iff] at hz
  have hz₁ : ∀ a, ![i + j + k, i + m + n, j + l + n, k + l + m] a ≤ z :=
    fun a => hz.1 a (mem_univ a)
  have hz₂ : ∀ b, z ≤ ![i + j + l + m, i + k + l + n, j + k + m + n] b :=
    fun b => hz.2 b (mem_univ b)
  obtain ⟨hi, hm, hn, hl⟩ := And.intro (hz₁ 0) (And.intro (hz₁ 1) (And.intro (hz₁ 2) (hz₁ 3)))
  obtain ⟨g₁, g₂, g₃⟩ := And.intro (hz₂ 0) (And.intro (hz₂ 1) (hz₂ 2))
  simp only [Fin.isValue, Matrix.cons_val] at hi hm hn hl g₁ g₂ g₃
  simp only [qFactorial_neg_unit, Fin.prod_univ_three, Fin.prod_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  set t₁ := i + j + k
  set t₂ := i + m + n
  set t₃ := j + l + n
  set t₄ := k + l + m
  set u₁ := i + j + l + m
  set u₂ := i + k + l + n
  set u₃ := j + k + m + n
  have hsign : Even (R + ((z + 1).choose 2 +
      ((z - t₁).choose 2 + (z - t₂).choose 2 + (z - t₃).choose 2 + (z - t₄).choose 2) +
      ((u₁ - z).choose 2 + (u₂ - z).choose 2 + (u₃ - z).choose 2) +
      ((u₁ - t₁).choose 2 + (u₁ - t₂).choose 2 + (u₁ - t₃).choose 2 + (u₁ - t₄).choose 2 +
        ((u₂ - t₁).choose 2 + (u₂ - t₂).choose 2 + (u₂ - t₃).choose 2 + (u₂ - t₄).choose 2) +
        ((u₃ - t₁).choose 2 + (u₃ - t₂).choose 2 + (u₃ - t₃).choose 2 + (u₃ - t₄).choose 2)) +
      ((2 * i).choose 2 + (2 * j).choose 2 + (2 * k).choose 2 + (2 * l).choose 2 +
        (2 * m).choose 2 + (2 * n).choose 2))) := by
    rw [← Int.even_coe_nat]
    obtain ⟨a, ha⟩ := Int.even_mul_pred_self ((i : ℤ) + l)
    obtain ⟨b, hb⟩ := Int.even_mul_pred_self ((j : ℤ) + m)
    obtain ⟨c, hc⟩ := Int.even_mul_pred_self ((k : ℤ) + n)
    refine ⟨2 * (z : ℤ) ^ 2 - 2 * z * (i + j + k + l + m + n) +
      (((i : ℤ) + j + k) ^ 2 + (i + m + n) ^ 2 + (j + l + n) ^ 2 + (k + l + m) ^ 2) +
      ((i : ℤ) ^ 2 + j ^ 2 + k ^ 2 + l ^ 2 + m ^ 2 + n ^ 2) -
      (((i : ℤ) + l) * (j + m) + (i + l) * (k + n) + (j + m) * (k + n)) + a + b + c, ?_⟩
    apply mul_left_cancel₀ (two_ne_zero' ℤ)
    have e : ∀ p s : ℕ, s ≤ p → 2 * ((p - s).choose 2 : ℤ) =
        ((p : ℤ) - s) ^ 2 - ((p : ℤ) - s) :=
      fun p s hps => by rw [two_mul_choose_two, Nat.cast_sub hps]
    simp only [R, colourPairSum, Nat.cast_add, Nat.cast_mul, mul_add, two_mul_choose_two,
      e z t₁ hi, e z t₂ hm, e z t₃ hn, e z t₄ hl, e u₁ z g₁, e u₂ z g₂, e u₃ z g₃,
      e u₁ t₁ (by omega), e u₁ t₂ (by omega), e u₁ t₃ (by omega), e u₁ t₄ (by omega),
      e u₂ t₁ (by omega), e u₂ t₂ (by omega), e u₂ t₃ (by omega), e u₂ t₄ (by omega),
      e u₃ t₁ (by omega), e u₃ t₂ (by omega), e u₃ t₃ (by omega), e u₃ t₄ (by omega)]
    simp only [t₁, t₂, t₃, t₄, u₁, u₂, u₃, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linear_combination 2 * ha + 2 * hb + 2 * hc
  have hsq : ∀ a : ℕ, ((-1 : K) ^ a)⁻¹ = (-1) ^ a := fun a => by
    rw [← inv_pow, inv_neg_one]
  rw [← neg_one_pow_congr (R := K) (Nat.even_add.1 hsign).symm]
  simp only [div_eq_mul_inv, mul_inv, hsq, pow_add]
  ring

namespace GluedTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTriangulation M)

/-- On an even admissible colouring the spin network term is the same at `q` and at `-q`. -/
theorem spinNetworkTerm_neg_unit {r : ℕ} {c : T.Edge → ℕ}
    (hc : c ∈ T.so3AdmissibleColorings r) :
    T.spinNetworkTerm (-q) c = T.spinNetworkTerm q c := by
  classical
  obtain ⟨⟨-, hadm⟩, heven⟩ :
      ((∀ e, c e ≤ r - 2) ∧ ∀ t, IsAdmissibleSextuple r (c (T.edge t 0 1)) (c (T.edge t 0 2))
        (c (T.edge t 1 2)) (c (T.edge t 2 3)) (c (T.edge t 1 3)) (c (T.edge t 0 3))) ∧
        ∀ e, Even (c e) := by
    simpa [so3AdmissibleColorings, admissibleColorings, IsAdmissibleColoring, and_assoc] using hc
  choose x hx using fun e => (heven e).two_dvd
  -- half the colours of a face, and their products in pairs
  let s : T.Face → ℕ := Quot.lift
    (fun f => x (T.faceEdge f 0) + x (T.faceEdge f 1) + x (T.faceEdge f 2)) fun f g h => by
      obtain ⟨π, hπ⟩ := T.exists_faceEdge_partner f
      subst h
      simp only [hπ]
      simpa [Fin.sum_univ_three] using Equiv.sum_comp π fun l => x (T.faceEdge (T.partner f) l)
  let G : T.Face → ℕ := Quot.lift
    (fun f => colourPairSum (x (T.faceEdge f 0)) (x (T.faceEdge f 1)) (x (T.faceEdge f 2)))
    fun f g h => by
      obtain ⟨π, hπ⟩ := T.exists_faceEdge_partner f
      subst h
      simp only [hπ]
      exact colourPairSum_comp_perm (fun l => x (T.faceEdge (T.partner f) l)) π
  have hedge : ∀ e, T.edgeWeight (-q) c e = T.edgeWeight q c e := fun e => by
    rw [edgeWeight, edgeWeight, colorWeight, colorWeight, qInt_neg_unit, Nat.add_sub_cancel,
      (heven e).neg_one_pow, one_mul]
  have hθ : ∀ f, T.thetaWeight (-q) c f = (-1) ^ s f * T.thetaWeight q c f := by
    intro f
    induction f using Quot.ind with
    | _ f =>
    show thetaCoefficient (-q) _ _ _ = (-1) ^ _ * thetaCoefficient q _ _ _
    obtain ⟨t, p⟩ := f
    set e₀ := T.faceEdge (t, p) 0
    set e₁ := T.faceEdge (t, p) 1
    set e₂ := T.faceEdge (t, p) 2
    obtain ⟨h₀, h₁, h₂⟩ :
        x e₀ ≤ x e₁ + x e₂ ∧ x e₁ ≤ x e₀ + x e₂ ∧ x e₂ ≤ x e₀ + x e₁ := by
      have := hadm t
      simp only [IsAdmissibleSextuple, IsAdmissibleTriple, hx] at this
      obtain rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
      all_goals
        simp only [e₀, e₁, e₂, T.faceEdge_zero t, T.faceEdge_one t, T.faceEdge_two t,
          T.faceEdge_three t]
        omega
    have key := thetaCoefficient_neg_unit q (x e₁ + x e₂ - x e₀) (x e₀ + x e₂ - x e₁)
      (x e₀ + x e₁ - x e₂)
    rw [show x e₀ + x e₂ - x e₁ + (x e₀ + x e₁ - x e₂) = c e₀ by have := hx e₀; omega,
      show x e₁ + x e₂ - x e₀ + (x e₀ + x e₁ - x e₂) = c e₁ by have := hx e₁; omega,
      show x e₁ + x e₂ - x e₀ + (x e₀ + x e₂ - x e₁) = c e₂ by have := hx e₂; omega,
      show c e₂ + (x e₀ + x e₁ - x e₂) = x e₀ + x e₁ + x e₂ by have := hx e₂; omega] at key
    exact key
  let X : T.Tetrahedron → ℕ := fun t => x (T.edge t 0 1) + x (T.edge t 0 2) + x (T.edge t 1 2) +
    x (T.edge t 2 3) + x (T.edge t 1 3) + x (T.edge t 0 3)
  have htet : ∀ t, T.tetrahedralWeight (-q) c t =
      (-1) ^ X t * (∏ p, (-1) ^ G (T.face (t, p))) * T.tetrahedralWeight q c t := by
    intro t
    have := hadm t
    simp only [IsAdmissibleSextuple, IsAdmissibleTriple, hx] at this
    rw [tetrahedralWeight, tetrahedralWeight]
    simp only [hx]
    rw [tetrahedralCoefficient_neg_unit q (by omega) (by omega) (by omega) (by omega)]
    congr 1
    rw [prod_pow_eq_pow_sum, ← pow_add, Fin.sum_univ_four]
    congr 1
    simp only [X, G, TetrahedralGluing.face, T.faceEdge_zero t, T.faceEdge_one t,
      T.faceEdge_two t, T.faceEdge_three t, colourPairSum]
    ring
  have hX : ∑ t, X t = ∑ f, s f := by
    have h := T.prod_face_sq fun f => 2 ^ s f
    simp only [prod_pow_eq_pow_sum, ← pow_add] at h
    have h' := Nat.pow_right_injective le_rfl h
    rw [Fintype.sum_prod_type] at h'
    simp only [Fin.sum_univ_four, s, TetrahedralGluing.face, T.faceEdge_zero, T.faceEdge_one,
      T.faceEdge_two, T.faceEdge_three] at h'
    have : ∑ f, s f + ∑ f, s f = ∑ t, (X t + X t) := h'.trans (sum_congr rfl fun t _ => by
      simp only [X]; ring)
    rw [sum_add_distrib] at this
    omega
  have hG : ∏ t, ∏ p, (-1 : K) ^ G (T.face (t, p)) = 1 := by
    rw [← Fintype.prod_prod_type (f := fun p => (-1 : K) ^ G (T.face p)),
      ← T.prod_face_sq fun f => (-1 : K) ^ G f, ← prod_mul_distrib]
    refine prod_eq_one fun f _ => ?_
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rw [spinNetworkTerm, spinNetworkTerm, prod_congr rfl fun e _ => hedge e,
    prod_congr rfl fun t _ => htet t, prod_congr rfl fun f _ => hθ f, prod_mul_distrib,
    prod_mul_distrib, prod_mul_distrib, hG, mul_one, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    hX, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))]

end GluedTriangulation

end Canon
