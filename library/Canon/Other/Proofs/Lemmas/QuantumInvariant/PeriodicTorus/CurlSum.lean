import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredMarkov
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LatticeReciprocity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelDictionary

/-!
# The unknots framed `±1` and the scale at a level of `SU(n)`

The value of a curl in the colour of the level is the sum of the squares of the dimensions times
the twists. By reciprocity it is a constant times `r ^ ((n - 1) / 2)`, an exponential in `1 / r` and
the inverse of the pairing of the staircase with itself, whose size also gives the scale.

## Main results

* `Canon.CartanDatum.isColourValue_curl_levelColour`
* `Canon.CartanDatum.sum_twist_mul_dimension_sq_eq`, `Canon.CartanDatum.levelScale_eq`
-/

noncomputable section

open Finset

namespace Canon

variable {m : ℕ}

/-- The alternating pairing summed against the second vector's signs. -/
theorem sum_sign_mul_levelPairing (r : ℕ) (u v : Fin (m + 1) → ℤ) :
    ∑ σ : Equiv.Perm (Fin (m + 1)), (σ.sign : ℂ) * levelPairing r (u ∘ σ) v =
      (Nat.factorial (m + 1) : ℂ) * levelPairing r u v := by
  have h : ∀ σ : Equiv.Perm (Fin (m + 1)),
      (σ.sign : ℂ) * levelPairing r (u ∘ σ) v = levelPairing r u v := fun σ => by
    rw [levelPairing_comm, levelPairing_comp_perm, levelPairing_comm r v, ← mul_assoc]
    rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e]
  simp [sum_congr rfl fun σ _ => h σ, Fintype.card_perm]

/-- The sum over a box of an exponential in a vector of sum zero, which is zero unless it is. -/
theorem sum_box_expPiI_eq_zero {r : ℕ} (hr : 0 < r) {η : Fin (m + 1) → ℤ} (hη : ∑ i, η i = 0)
    {i : Fin (m + 1)} (hi : ¬ (r : ℤ) ∣ η i) :
    ∑ l : Fin (m + 1) → Fin ((m + 1) * r),
      expPiI (-(2 * tracelessForm (fun j => (l j : ℤ)) η) / r) = 0 := by
  have hprod : ∀ l : Fin (m + 1) → Fin ((m + 1) * r),
      expPiI (-(2 * tracelessForm (fun j => (l j : ℤ)) η) / r) =
        ∏ j, expPiI (-(2 * (η j : ℚ)) / r) ^ (l j : ℕ) := fun l => by
    simp only [← AddChar.map_nsmul_eq_pow, prod_expPiI]
    congr 1
    rw [tracelessForm_of_sum_eq_zero _ hη]
    push_cast
    rw [mul_sum, ← sum_neg_distrib, sum_div]
    exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul]; ring
  simp only [hprod]
  rw [← Fintype.prod_sum fun j (x : Fin ((m + 1) * r)) => expPiI (-(2 * (η j : ℚ)) / r) ^ (x : ℕ)]
  refine prod_eq_zero (mem_univ i) ?_
  have hr' : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hne : expPiI (-(2 * (η i : ℚ)) / r) ≠ 1 := fun h => by
    obtain ⟨z, hz⟩ := expPiI_eq_one_iff.1 h
    refine hi ⟨-z, ?_⟩
    field_simp at hz
    exact_mod_cast (by linarith : (η i : ℚ) = r * -z)
  rw [Fin.sum_univ_eq_sum_range fun x => expPiI (-(2 * (η i : ℚ)) / r) ^ x, geom_sum_eq hne,
    ← AddChar.map_nsmul_eq_pow, show ((m + 1) * r) • (-(2 * (η i : ℚ)) / r) =
      2 * ((-(((m + 1 : ℕ) : ℤ) * η i) : ℤ) : ℚ) by rw [nsmul_eq_mul]; push_cast; field_simp,
    expPiI_two_mul, sub_self, zero_div]

namespace LusztigSpecialisation

/-- A curl multiplies the dimension of a colour by the twist to the exponent. -/
theorem IsColouredInvariant.eq_of_curl {I : Type*} [Fintype I] {D : CartanDatum I}
    (hD : D.IsFiniteType) {q t : ℂˣ} (ht : t ^ D.weightDenominator = q) (ε : ℤˣ) {w : I → ℕ}
    {v : ℂ} (hv : IsColouredInvariant D q t (fun _ : Unit => WeylModule D q w)
      (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ()) v) :
    v = ((t ^ (weylTwistExponent D w * ε) : ℂˣ) : ℂ) * D.weylQuantumDimension q w := by
  obtain ⟨u, hu⟩ := exists_isColouredInvariant_weylModule (k := ℂ) (fun _ : Unit => w) hD ht
    (1 : BraidGroup 1) (fun _ => ()) fun _ => rfl
  have hM : BraidGroup.MarkovEquivalent (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
      (1 : BraidGroup 1) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact .symm _ _ (.rel _ _ (by simpa [BraidGroup.stabilization] using
        BraidGroup.MarkovMove.stabilization Nat.one_pos (1 : BraidGroup 1) true))
    · exact .symm _ _ (.rel _ _ (by simpa [BraidGroup.stabilization] using
        BraidGroup.MarkovMove.stabilization Nat.one_pos (1 : BraidGroup 1) false))
  have hu' : u = D.weylQuantumDimension q w := by
    rw [hu.eq_prod_one]
    simp [CartanDatum.weylQuantumDimension, CartanDatum.quantumDimension]
  rw [hv.eq_zpow_mul_of_markovEquivalent hD hM hu, hu']
  simp [BraidGroup.exponentSum_σ]

end LusztigSpecialisation

namespace CartanDatum

open LusztigSpecialisation

variable {k : ℕ}

/-- The value of a curl in a colour supported in a finite set of weights. -/
theorem IsFiniteType.isColourValue_curl {I : Type*} [Fintype I] {D : CartanDatum I}
    (hD : D.IsFiniteType) (ζ : ℂˣ) (ε : ℤˣ) (C : Colour I ℂ) {S : Finset (I → ℕ)}
    (hS : C.support ⊆ S) :
    D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ()) (fun _ : Unit => C)
      (∑ w ∈ S, C w * (((D.rMatrixRoot ζ ^ weylTwistExponent D w : ℂˣ) : ℂ) ^ (ε : ℤ) *
        D.weylQuantumDimension (D.quantumParameter ζ) w)) := by
  classical
  set β := BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)
  have hcycle : ∀ p q : Fin 2, (BraidGroup.toPerm β).SameCycle p q := fun p q => by
    have hp : BraidGroup.toPerm β = Equiv.swap (0 : Fin 2) 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [β, Equiv.swap_inv] <;> rfl
    rw [hp]
    fin_cases p <;> fin_cases q <;>
      first | exact Equiv.Perm.SameCycle.refl _ _ | exact ⟨1, by simp⟩
  have hex := fun w : I → ℕ => exists_isColouredInvariant_weylModule (k := ℂ)
    (fun _ : Unit => w) hD (hD.rMatrixRoot_pow ζ) β (fun _ => ()) fun _ => rfl
  choose value hvalue using hex
  refine ⟨⟨fun _ => ⟨0, rfl⟩, fun p q => ⟨fun _ => hcycle p q, fun _ => rfl⟩⟩,
    fun g => value (g ()), fun g _ => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ : ∃ w, g = fun _ => w := ⟨g (), rfl⟩
    exact hvalue w
  rw [← sum_subset hS fun w _ hw => by rw [Finsupp.notMem_support_iff.1 hw, zero_mul]]
  refine sum_bij' (fun w _ => fun _ => w) (fun g _ => g ()) (fun w hw => by simpa using hw)
    (fun g hg => by simp only [Fintype.mem_piFinset] at hg; exact hg ()) (fun w _ => rfl)
    (fun g _ => rfl) fun w _ => ?_
  show _ = (∏ _j : Unit, C w) * value w
  rw [(hvalue w).eq_of_curl hD (hD.rMatrixRoot_pow ζ) ε, Fintype.prod_unique, zpow_mul]
  simp only [Units.val_zpow_eq_zpow_val]

/-- The value of a curl in the colour of the level. -/
theorem isColourValue_curl_levelColour (ε : ℤˣ) :
    (typeA m).IsColourValue (suLevelRoot (m + 1) k) (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
      (fun _ => ()) (fun _ : Unit => levelColour (m + 1) k)
      (∑ a ∈ levelWeights (m + 1) k,
        suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2) := by
  classical
  have hcoef : ∀ w, levelColour (m + 1) k w =
      if w ∈ levelWeights (m + 1) k then suQuantumDimension (m + 1) k w else 0 := fun w => by
    rw [levelColour, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, sum_ite_eq']
    rfl
  have h := (TypeA.isFiniteType (m := m)).isColourValue_curl (suLevelRoot (m + 1) k) ε
    (levelColour (m + 1) k) (S := levelWeights (m + 1) k) fun w hw => by
      by_contra hn
      exact Finsupp.mem_support_iff.1 hw (by rw [hcoef, if_neg hn])
  convert h using 1
  refine sum_congr rfl fun w hw => ?_
  rw [hcoef, if_pos hw, sq, mul_left_comm]
  rfl

variable [NeZero m]

/-- The sum of the squares of the dimensions times the twists, to the power `ε`. -/
theorem sum_twist_mul_dimension_sq_eq (ε : ℤˣ) :
    ∑ a ∈ levelWeights (m + 1) k,
        suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2 =
      (if ε = 1 then 1 else (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ)) *
        (Real.sqrt (m + 1 : ℕ) : ℂ) * Complex.exp (Real.pi * Complex.I / 4 * ((ε : ℤ) * m : ℤ)) *
        (Real.sqrt (k + (m + 1) : ℕ) : ℂ) ^ m *
        expPiI (-(3 * ((ε : ℤ) : ℚ) * tracelessForm (staircaseWeight (m + 1))
          (staircaseWeight (m + 1))) / (k + (m + 1) : ℕ)) /
        levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) := by
  set r := k + (m + 1) with hr
  have hr0 : 0 < r := by omega
  have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr0.ne'
  set δ := staircaseWeight (m + 1) with hδ
  set D₀ := levelPairing r δ δ with hD₀
  have hD₀' : D₀ ≠ 0 := levelPairing_staircase_self_ne_zero
  have hε : ((ε : ℤ) : ℤ) ≠ 0 := Units.ne_zero ε
  have habs : (ε : ℤ).natAbs = 1 := Int.units_natAbs ε
  set s : ℂ := if ε = 1 then 1 else
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ) with hs
  set G : (Fin (m + 1) → ℤ) → ℂ := fun l =>
    expPiI (((ε : ℤ) : ℚ) * (tracelessForm l l - tracelessForm δ δ) / r) * levelPairing r l δ ^ 2
    with hG
  have hdiag : ∀ l (c : ℤ), G (l + fun _ => c) = G l := fun l c => by
    simp only [hG, tracelessForm_add_left, tracelessForm_add_right, tracelessForm_const,
      tracelessForm_comm l fun _ => c, levelPairing_add_const, add_zero]
  have hroot : ∀ l b : Fin (m + 1) → ℤ, ∑ i, b i = 0 → G (l + (r : ℤ) • b) = G l := fun l b hb => by
    obtain ⟨q, hq⟩ := exists_tracelessForm_self_eq_two_mul hb
    simp only [hG, levelPairing_add_smul hr0 l δ hb]
    congr 1
    refine expPiI_eq_of_sub ((ε : ℤ) * (∑ i, l i * b i + r * q)) ?_
    simp only [tracelessForm_add_left, tracelessForm_add_right, tracelessForm_smul_left,
      tracelessForm_smul_right, tracelessForm_comm b l, tracelessForm_of_sum_eq_zero l hb, hq]
    push_cast
    field_simp
    ring
  have hwall : ∀ l (i j : Fin (m + 1)), i ≠ j → (r : ℤ) ∣ l i - l j → G l = 0 :=
    fun l i j hij h => by
      simp only [hG, hδ, levelPairing_staircase_eq_weilKernel,
        weilKernel_eq_zero 0 0 one_pos hr0 hij h]
      ring
  -- the box sum through the weights of the level
  have h1 := sum_box_eq_sum_levelWeights hr hdiag hroot hwall
  have hweight : ∀ a ∈ levelWeights (m + 1) k, ∑ σ : Equiv.Perm (Fin (m + 1)),
      G (levelVector a ∘ σ) = (Nat.factorial (m + 1) : ℂ) *
        (D₀ ^ 2 * (suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2)) :=
    fun a _ => by
      have hσ : ∀ σ : Equiv.Perm (Fin (m + 1)), G (levelVector a ∘ σ) =
          D₀ ^ 2 * (suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2) :=
        fun σ => by
          rw [suQuantumDimension_eq, suTwistValue_eq, ← AddChar.map_zsmul_eq_zpow]
          simp only [hG]
          rw [levelPairing_comm, levelPairing_comp_perm, levelPairing_comm r δ,
            tracelessForm_comp_perm, mul_pow, show ((σ.sign : ℂ)) ^ 2 = 1 by
              rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e],
            zsmul_eq_mul, one_mul, mul_div_assoc, div_pow]
          simp only [← hr, ← hδ, ← hD₀]
          field_simp
      simp [sum_congr rfl fun σ _ => hσ σ, Fintype.card_perm]
  rw [sum_congr rfl hweight, ← mul_sum, ← mul_sum] at h1
  -- the box sum by reciprocity
  have hx : ∀ x : Fin m → Fin (ε : ℤ).natAbs,
      (vectorOfSum 0 fun i => ((x i : ℕ) : ℤ)) = 0 := fun x => by
    funext i
    have : ∀ i, ((x i : ℕ) : ℤ) = 0 := fun i => by
      have := (x i).isLt
      omega
    induction i using Fin.lastCases <;> simp [vectorOfSum, this]
  have hsum : ∑ σ : Equiv.Perm (Fin (m + 1)), ∑ τ : Equiv.Perm (Fin (m + 1)),
      (σ.sign : ℂ) * (τ.sign : ℂ) *
        expPiI (-(2 * ((ε : ℤ) : ℚ) * tracelessForm (δ ∘ σ) (δ ∘ τ)) / r) =
      (Nat.factorial (m + 1) : ℂ) * (s * D₀) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [hs, if_pos rfl, one_mul, hD₀, ← sum_sign_mul_levelPairing]
      refine sum_congr rfl fun σ _ => ?_
      rw [levelPairing, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      push_cast
      ring_nf
    · rw [hs, if_neg (by decide), hD₀, hδ, ← levelPairing_neg_staircase, ← hδ,
        ← sum_sign_mul_levelPairing]
      refine sum_congr rfl fun σ _ => ?_
      rw [levelPairing, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      rw [show (-δ) ∘ ⇑τ = -(δ ∘ ⇑τ) from rfl, tracelessForm_comm _ (-(δ ∘ ⇑τ)),
        tracelessForm_neg_left, tracelessForm_comm (δ ∘ ⇑τ)]
      push_cast
      ring_nf
  set K := ((m + 1 : ℕ) : ℂ) ^ m * (Real.sqrt (m + 1 : ℕ) : ℂ) *
    Complex.exp (Real.pi * Complex.I / 4 * ((ε : ℤ) * m : ℤ)) * (Real.sqrt r : ℂ) ^ (m + 2) with hK
  set E := expPiI (-(3 * ((ε : ℤ) : ℚ) * tracelessForm δ δ) / r) with hE
  have h2 : ∑ l : Fin (m + 1) → Fin ((m + 1) * r), G (fun i => (l i : ℤ)) =
      K * E * ((Nat.factorial (m + 1) : ℂ) * (s * D₀)) := by
    have hexp : ∀ l : Fin (m + 1) → ℤ, G l =
        ∑ σ : Equiv.Perm (Fin (m + 1)), ∑ τ : Equiv.Perm (Fin (m + 1)),
          (σ.sign : ℂ) * (τ.sign : ℂ) * expPiI (-(((ε : ℤ) : ℚ) * tracelessForm δ δ) / r) *
            expPiI (((((ε : ℤ) : ℤ) : ℚ) * tracelessForm l l -
              2 * tracelessForm l (δ ∘ σ + δ ∘ τ)) / r) := fun l => by
      simp only [hG, levelPairing]
      rw [sq, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      rw [show ∀ a b c d e : ℂ, a * (b * c * (d * e)) = b * d * (a * c * e) from
        fun _ _ _ _ _ => by ring, mul_assoc (_ * _), ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, tracelessForm_add_right]
      ring_nf
    rw [sum_congr rfl fun l _ => hexp _, sum_comm, sum_congr rfl fun σ _ => sum_comm, ← hsum,
      mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    have hsq : (Real.sqrt ((1 : ℕ) : ℝ) : ℂ) = 1 := by simp
    have : ∑ x : Fin m → Fin (ε : ℤ).natAbs, expPiI (-(tracelessForm
        (δ ∘ σ + δ ∘ τ + (r : ℤ) • vectorOfSum 0 fun i => ((x i : ℕ) : ℤ))
        (δ ∘ σ + δ ∘ τ + (r : ℤ) • vectorOfSum 0 fun i => ((x i : ℕ) : ℤ)) /
          (((ε : ℤ) : ℚ) * r))) = expPiI (-(2 * ((ε : ℤ) : ℚ) * (tracelessForm δ δ +
            tracelessForm (δ ∘ σ) (δ ∘ τ))) / r) := by
      simp only [hx, smul_zero, add_zero, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_fin, habs, one_pow, one_smul]
      congr 1
      rw [tracelessForm_add_left, tracelessForm_add_right, tracelessForm_add_right,
        tracelessForm_comp_perm, tracelessForm_comp_perm, tracelessForm_comm (δ ∘ ⇑τ)]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> field_simp <;> ring
    have hAB : expPiI (-(((ε : ℤ) : ℚ) * tracelessForm δ δ) / r) *
        expPiI (-(2 * ((ε : ℤ) : ℚ) * (tracelessForm δ δ + tracelessForm (δ ∘ σ) (δ ∘ τ))) / r) =
          expPiI (-(3 * ((ε : ℤ) : ℚ) * tracelessForm δ δ) / r) *
            expPiI (-(2 * ((ε : ℤ) : ℚ) * tracelessForm (δ ∘ σ) (δ ∘ τ)) / r) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      ring_nf
    rw [← mul_sum, sum_tracelessForm_reciprocity hε hr0 (δ ∘ σ + δ ∘ τ), this, habs, hsq, one_pow,
      div_one, show ((ε : ℤ)).sign = (ε : ℤ) by rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl,
      hK, hE]
    linear_combination (σ.sign : ℂ) * (τ.sign : ℂ) * (((m + 1 : ℕ) : ℂ) ^ m *
      (Real.sqrt (m + 1 : ℕ) : ℂ) * Complex.exp (Real.pi * Complex.I / 4 * ((ε : ℤ) * m : ℤ)) *
        (Real.sqrt r : ℂ) ^ (m + 2)) * hAB
  rw [h2] at h1
  have hn : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr0.ne'
  have hsr : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hfac : (Nat.factorial (m + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [eq_div_iff hD₀']
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m hn) hrC) hfac)
    hD₀') ?_
  rw [hK, pow_add, hsr] at h1
  linear_combination -h1

/-- The values of the unknots framed `±1` do not vanish. -/
theorem sum_twist_mul_dimension_sq_ne_zero (ε : ℤˣ) :
    ∑ a ∈ levelWeights (m + 1) k,
        suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2 ≠ 0 := by
  have h1 : (0 : ℝ) < Real.sqrt (m + 1 : ℕ) := Real.sqrt_pos.2 (by exact_mod_cast m.succ_pos)
  have h2 : (0 : ℝ) < Real.sqrt (k + (m + 1) : ℕ) :=
    Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k + (m + 1)))
  rw [sum_twist_mul_dimension_sq_eq]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_)
    (Complex.exp_ne_zero _)) (pow_ne_zero _ (Complex.ofReal_ne_zero.2 h2.ne')))
    (Complex.exp_ne_zero _)) levelPairing_staircase_self_ne_zero
  · split_ifs
    · exact one_ne_zero
    · exact Int.cast_ne_zero.2 (Units.ne_zero _)
  · exact Complex.ofReal_ne_zero.2 h1.ne'

/-- The scale is the size of the pairing of the staircase with itself over `√(n r ^ (n - 1))`. -/
theorem levelScale_eq :
    levelScale (m + 1) k = ‖levelPairing (k + (m + 1)) (staircaseWeight (m + 1))
        (staircaseWeight (m + 1))‖ /
      (Real.sqrt (m + 1 : ℕ) * Real.sqrt (k + (m + 1) : ℕ) ^ m) := by
  set r := k + (m + 1) with hr
  have hr0 : 0 < r := by omega
  set δ := staircaseWeight (m + 1) with hδ
  set D₀ := levelPairing r δ δ with hD₀
  set G : (Fin (m + 1) → ℤ) → ℂ := fun l => levelPairing r l δ * levelPairing r l (-δ) with hG
  have h1 := sum_box_eq_sum_levelWeights hr (G := G)
    (fun l c => by simp only [hG, levelPairing_add_const])
    (fun l b hb => by simp only [hG, levelPairing_add_smul hr0 l _ hb])
    (fun l i j hij h => by
      simp only [hG, hδ, levelPairing_staircase_eq_weilKernel,
        weilKernel_eq_zero 0 0 one_pos hr0 hij h, zero_mul])
  have hweight : ∀ a ∈ levelWeights (m + 1) k, ∑ σ : Equiv.Perm (Fin (m + 1)),
      G (levelVector a ∘ σ) = (Nat.factorial (m + 1) : ℂ) *
        ((‖levelPairing r (levelVector a) δ‖ ^ 2 : ℝ) : ℂ) := fun a _ => by
    have hσ : ∀ σ : Equiv.Perm (Fin (m + 1)), G (levelVector a ∘ σ) =
        ((‖levelPairing r (levelVector a) δ‖ ^ 2 : ℝ) : ℂ) := fun σ => by
      simp only [hG]
      rw [levelPairing_comm, levelPairing_comp_perm, levelPairing_comm r (levelVector a ∘ _) (-δ),
        levelPairing_comp_perm, levelPairing_comm r δ, levelPairing_comm r (-δ),
        ← conj_levelPairing, mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e]
    simp [sum_congr rfl fun σ _ => hσ σ, Fintype.card_perm]
  rw [sum_congr rfl hweight, ← mul_sum] at h1
  have h2 : ∑ l : Fin (m + 1) → Fin ((m + 1) * r), G (fun i => (l i : ℤ)) =
      (Nat.factorial (m + 1) : ℂ) * (((m + 1) * r : ℕ) : ℂ) ^ (m + 1) := by
    have hexp : ∀ l : Fin (m + 1) → ℤ, G l =
        ∑ σ : Equiv.Perm (Fin (m + 1)), ∑ τ : Equiv.Perm (Fin (m + 1)),
          (σ.sign : ℂ) * (τ.sign : ℂ) *
            expPiI (-(2 * tracelessForm l (δ ∘ σ + -(δ ∘ τ))) / r) := fun l => by
      simp only [hG, levelPairing]
      rw [sum_mul_sum]
      refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
      rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, tracelessForm_add_right]
      congr 2
      rw [show (-δ) ∘ ⇑τ = -(δ ∘ ⇑τ) from rfl]
      ring
    rw [sum_congr rfl fun l _ => hexp _, sum_comm, sum_congr rfl fun σ _ => sum_comm]
    simp only [← mul_sum]
    rw [sum_congr rfl fun σ _ => (sum_eq_single σ (fun τ _ hτ => ?_) (by simp))]
    · simp only [add_neg_cancel, tracelessForm_comm _ (0 : Fin (m + 1) → ℤ)]
      have h0 : ∀ l : Fin (m + 1) → ℤ, tracelessForm 0 l = 0 := fun l => tracelessForm_const 0 l
      simp [h0, ← Int.cast_mul, ← Units.val_mul, Fintype.card_perm]
    · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
        by_contra hall
        push Not at hall
        exact hτ (Equiv.ext hall).symm
      rw [sum_box_expPiI_eq_zero hr0 (i := i) (by
        simp [sum_add_distrib, Equiv.sum_comp σ δ, Equiv.sum_comp τ δ]) ?_, mul_zero]
      intro hd
      have := Int.eq_zero_of_abs_lt_dvd hd (by
        have := (σ i).isLt
        have := (τ i).isLt
        simp only [hδ, Pi.add_apply, Pi.neg_apply, Function.comp_apply, staircaseWeight, abs_lt]
        omega)
      simp only [hδ, Pi.add_apply, Pi.neg_apply, Function.comp_apply, staircaseWeight] at this
      exact hi (Fin.ext (by omega))
  rw [h2, mul_left_comm (((m + 1 : ℕ) : ℂ) ^ m * r)] at h1
  have h3 : ∑ a ∈ levelWeights (m + 1) k, ‖levelPairing r (levelVector a) δ‖ ^ 2 =
      ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ m := by
    have h4 := mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) h1
    rw [← Complex.ofReal_sum] at h4
    refine Complex.ofReal_injective (mul_left_cancel₀
      (mul_ne_zero (pow_ne_zero m (Nat.cast_ne_zero.2 m.succ_ne_zero : ((m + 1 : ℕ) : ℂ) ≠ 0))
        (Nat.cast_ne_zero.2 hr0.ne' : (r : ℂ) ≠ 0)) (h4.symm.trans ?_))
    push_cast
    rw [mul_pow, pow_succ, pow_succ]
    ring
  have hD₀' : 0 < ‖D₀‖ := norm_pos_iff.2 levelPairing_staircase_self_ne_zero
  have h5 : ∑ a ∈ levelWeights (m + 1) k,
      ‖suQuantumDimension (m + 1) k a‖ ^ 2 = ((m + 1 : ℕ) : ℝ) * (r : ℝ) ^ m / ‖D₀‖ ^ 2 := by
    rw [← h3, sum_div]
    exact sum_congr rfl fun a _ => by rw [suQuantumDimension_eq, norm_div, div_pow]
  show (Real.sqrt (∑ w ∈ levelWeights (m + 1) k, ‖suQuantumDimension (m + 1) k w‖ ^ 2))⁻¹ = _
  rw [h5, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hD₀'.le,
    inv_div]
  congr 2
  rw [← Real.sqrt_sq (show (0 : ℝ) ≤ Real.sqrt r ^ m by positivity), ← pow_mul, mul_comm m,
    pow_mul, Real.sq_sqrt (Nat.cast_nonneg r)]

end CartanDatum

end Canon

end
