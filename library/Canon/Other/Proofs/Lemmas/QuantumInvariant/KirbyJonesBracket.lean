import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.MixedCrossingParity
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMirror
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.QuantumInvariant.WRT.Basic

/-!
# Habiro's colour and the Kirby colour

The sign `(-1) ^ i` for each positive kink of a component coloured by `V_i` is that of the
substitution `A ↦ -A` in the bracket. So for the diagram of a link `J_D(Ω_r, …, Ω_r)` at `z` is
the bracket coloured by the Kirby colour with `r - 1` colours at `-z`, and `τ_ζ` is `θ_{2r}`
there.
-/

noncomputable section

namespace Canon

open LaurentPolynomial

/-- The value of the unknot coloured by `e_i` is `(-1) ^ i [i + 1]`. -/
theorem unknotColourValue_eq (i : ℕ) :
    unknotColourValue i = (-1) ^ i * bracketQInt ((i : ℕ) + 1) := by
  have hinv : (((isUnit_T (R := ℤ) 2).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
    rw [← Units.mul_eq_one_iff_inv_eq, IsUnit.unit_spec, ← T_add]
    simp
  rw [unknotColourValue, show circleValue =
      -(((isUnit_T (R := ℤ) 2).unit : ℤ[T;T⁻¹]) +
        ((isUnit_T (R := ℤ) 2).unit⁻¹ : ℤ[T;T⁻¹]ˣ)) by
    rw [hinv, IsUnit.unit_spec, circleValue]; ring, chebyshevS_eval_neg_eq_qInt, bracketQInt]
  norm_num

/-- The bracket of a diagram at `-A` is that at `A` times `-1` for each crossing. -/
theorem UnorientedDiagram.bracketEval_neg_kauffmanBracket (D : UnorientedDiagram) (a : ℂˣ) :
    bracketEval (-a) D.kauffmanBracket =
      (-1) ^ D.numCrossings * bracketEval a D.kauffmanBracket := by
  have hc : bracketEval (-a) circleValue = bracketEval a circleValue := by
    simp only [bracketEval_circleValue, Units.val_neg]
    rw [(show Even (2 : ℤ) from ⟨1, rfl⟩).neg_zpow, (show Even (-2 : ℤ) from ⟨-1, rfl⟩).neg_zpow]
  simp only [UnorientedDiagram.kauffmanBracket, map_sum, map_mul, map_pow, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [bracketEval_T, bracketEval_T, Units.val_neg, neg_eq_neg_one_mul, mul_zpow, ← mul_assoc,
    zpow_sub₀ (by norm_num), zpow_mul, zpow_natCast]
  norm_num

/-- The exponents in `S n` have the parity of `n`. -/
theorem natCast_eq_of_coeff_chebyshevS_ne_zero (n j : ℕ)
    (h : (Polynomial.Chebyshev.S ℤ (n : ℤ)).coeff j ≠ 0) : (j : ZMod 2) = n := by
  induction n using Nat.twoStepInduction generalizing j with
  | zero => rcases j with _ | j <;> simp_all [Polynomial.coeff_one]
  | one =>
    rw [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.coeff_X] at h
    simp_all [eq_comm]
  | more n ih0 ih1 =>
    have hS : Polynomial.Chebyshev.S ℤ ((n + 2 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.S ℤ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.S ℤ (n : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.S_add_two ℤ n
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [hS, Polynomial.coeff_sub] at h
    rcases j with _ | j
    · rw [Polynomial.coeff_X_mul_zero, zero_sub, neg_ne_zero] at h
      rw [ih0 0 h, Nat.cast_add, Nat.cast_ofNat, h2, add_zero]
    · rw [Polynomial.coeff_X_mul] at h
      by_cases h1 : (Polynomial.Chebyshev.S ℤ ((n + 1 : ℕ) : ℤ)).coeff j = 0
      · rw [h1, zero_sub, neg_ne_zero] at h
        rw [ih0 _ h, Nat.cast_add n 2, Nat.cast_ofNat, h2, add_zero]
      · rw [Nat.cast_succ, ih1 j h1, Nat.cast_succ, Nat.cast_add n 2, Nat.cast_ofNat, add_assoc,
          one_add_one_eq_two]

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- At `-A` a coloured bracket of the diagram of a link changes by `-1` for each odd colour at
each self-crossing of its component. -/
theorem IsProjectionOf.bracketEval_neg_coloredBracket (hD : D.IsProjectionOf L) (a : ℂˣ)
    (n : D.Component → ℕ) :
    bracketEval (-a) (D.coloredBracket fun i => (n i : ℤ)) =
      (∏ i, (-1 : ℂ) ^ ((n i : ℤ) * D.selfWrithe i)) *
        bracketEval a (D.coloredBracket fun i => (n i : ℤ)) := by
  simp only [coloredBracket, decoratedBracket, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hpar : ∀ i, (j i : ZMod 2) = n i := fun i =>
    natCast_eq_of_coeff_chebyshevS_ne_zero _ _
      (Polynomial.mem_support_iff.1 (Fintype.mem_piFinset.1 hj i))
  have hcast : (((D.cable j).numCrossings : ℤ) : ZMod 2) =
      ((∑ i, (n i : ℤ) * D.selfWrithe i : ℤ) : ZMod 2) := by
    rw [show (D.cable j).numCrossings =
      ∑ c, j (D.componentAt (c, false)) * j (D.componentAt (c, true)) from rfl]
    push_cast
    rw [hD.sum_mul_componentAt fun i => (j i : ZMod 2)]
    simp only [hpar]
  have hsign : ((-1 : ℂ) ^ (D.cable j).numCrossings) =
      ∏ i, (-1 : ℂ) ^ ((n i : ℤ) * D.selfWrithe i) := by
    have key : ∀ (f : D.Component → ℤ) (s : Finset D.Component),
        ∏ i ∈ s, (-1 : ℂ) ^ f i = (-1 : ℂ) ^ ∑ i ∈ s, f i := fun f s => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (by norm_num)]
    rw [← zpow_natCast (-1 : ℂ) (D.cable j).numCrossings, key]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 hcast
    rw [eq_add_of_sub_eq' hk, zpow_add₀ (by norm_num), zpow_mul,
      show (-1 : ℂ) ^ ((2 : ℕ) : ℤ) = 1 by norm_num, one_zpow, mul_one]
  rw [UnorientedDiagram.bracketEval_neg_kauffmanBracket, hsign]
  simp only [bracketEval, LaurentPolynomial.eval₂_C]
  ring

/-- For the diagram of a link, `J_D(Ω_r, …, Ω_r)` at `z` is the bracket coloured by the Kirby
colour with `r - 1` colours at `-z`. -/
theorem IsProjectionOf.bracketEval_kirbyJones (hD : D.IsProjectionOf L) (r : ℕ) (z : ℂˣ) :
    bracketEval z (D.kirbyJones r) = bracketEval (-z) (D.kirbyBracket (r - 1)) := by
  simp only [kirbyJones, kirbyBracket, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hb : ∀ i, bracketEval (-z) (unknotColourValue (c i)) =
      (-1 : ℂ) ^ ((c i : ℕ) : ℤ) * bracketEval z (bracketQInt ((c i : ℕ) + 1)) := fun i => by
    have : bracketEval (-z) (unknotColourValue (c i)) = bracketEval z
        (unknotColourValue (c i)) := by
      simp only [bracketEval_unknotColourValue, Units.val_neg]
      rw [(show Even (2 : ℤ) from ⟨1, rfl⟩).neg_zpow, (show Even (-2 : ℤ) from ⟨-1, rfl⟩).neg_zpow]
    rw [this, unknotColourValue_eq, map_mul, map_pow, map_neg, map_one, zpow_natCast]
  rw [hD.bracketEval_neg_coloredBracket z fun i => (c i : ℕ)]
  simp only [hb, Finset.prod_mul_distrib, framedColoredJones, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right, map_mul]
  rw [show ∀ k : ℤ, bracketEval z (C k) = (k : ℂ) from fun k => LaurentPolynomial.eval₂_C _ _ k,
    Int.cast_prod]
  simp only [Int.cast_negOnePow, mul_add, mul_one, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num),
    Finset.prod_mul_distrib]
  ring

/-- For the diagram of a link, `τ_ζ` at `z` is `θ_{2r}` at `-z`. -/
theorem IsProjectionOf.wrtValue_eq_thetaValue (hD : D.IsProjectionOf L) {r : ℕ}
    (hr : r ≠ 1) (z : ℂˣ) : D.wrtValue r z = D.thetaValue (2 * r) (-z) := by
  have hK' := KnotExample.curlMirror_isProjectionOf_curlKnot
  have hK := hK'.mirror
  rw [mirror_mirror] at hK
  rw [wrtValue, if_neg hr, thetaValue, hD.bracketEval_kirbyJones, hK.bracketEval_kirbyJones,
    hK'.bracketEval_kirbyJones, show (2 * r - 1) / 2 = r - 1 by omega]

end LinkDiagram

end Canon
