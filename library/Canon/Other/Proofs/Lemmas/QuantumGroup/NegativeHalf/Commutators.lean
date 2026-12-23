import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Star
import Canon.Other.Proofs.Lemmas.QuantumGroup.VermaModule
import Canon.Other.Proofs.QuantumGroup.QuasiRMatrix

/-!
# The commutators of the generators with the images of `f`

The commutator of `E i` with the image of `x` in the negative part, and of `F i` with its image in
the positive part, in terms of `e'_i` and of its conjugate by the anti-automorphism `rev`, and the
adjunctions of these two derivations for Lusztig's form.
-/

noncomputable section

namespace Canon

open QuantumGroup (E F K Ki flipHom)

variable {I : Type*} {D : CartanDatum I}

namespace NegativeHalf

/-- The conjugate of `e'_i` by the anti-automorphism `rev`, a derivation from the right. -/
def rightSkewDerivation (i : I) : NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D :=
  rev D ∘ₗ skewDerivation i ∘ₗ rev D

/-- Reversal commutes with the twist by `K_i`. -/
lemma rev_twist (i : I) (x : NegativeHalf D) : rev D (twist i x) = twist i (rev D x) := by
  induction x using induction with
  | algebraMap r => simp
  | theta l => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The right skew derivation kills one. -/
@[simp] lemma rightSkewDerivation_one (i : I) :
    rightSkewDerivation (D := D) i 1 = 0 := by
  simp [rightSkewDerivation]

open scoped Classical in
/-- The rule of the right skew derivation on a generator times an element. -/
lemma rightSkewDerivation_theta_mul (i l : I) (x : NegativeHalf D) :
    rightSkewDerivation i (theta l * x) =
      theta l * rightSkewDerivation i x + if l = i then twist i x else 0 := by
  simp only [rightSkewDerivation, LinearMap.comp_apply, rev_mul, rev_theta, skewDerivation_mul,
    skewDerivation_theta, map_add]
  split_ifs <;> simp [rev_twist]

/-- The right skew derivation lowers the degree by its colour. -/
lemma rightSkewDerivation_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ weightSpace (Finsupp.single i 1 + ν)) : rightSkewDerivation i x ∈ weightSpace ν :=
  rev_mem_weightSpace (skewDerivation_mem_weightSpace i (rev_mem_weightSpace hx))

/-- The right skew derivation kills a degree without its colour. -/
lemma rightSkewDerivation_eq_zero (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D} (hν : ν i = 0)
    (hx : x ∈ weightSpace ν) : rightSkewDerivation i x = 0 := by
  simp [rightSkewDerivation,
    skewDerivation_eq_zero_of_apply_eq_zero i hν (rev_mem_weightSpace hx)]

/-- Right multiplication by `θ_i` is adjoint to the derivation from the right. -/
lemma form_mul_theta_left (i : I) (x y : NegativeHalf D) :
    form D (x * theta i) y = formWeight D i * form D x (rightSkewDerivation i y) := by
  rw [show x * theta i = rev D (theta i * rev D x) by simp, form_rev_left, form_theta_mul,
    form_rev_left]
  rfl

/-- The positive copy sends a generator to `E i`. -/
@[simp] lemma toPositivePart_theta (i : I) :
    toPositivePart D (theta i) = (E i : QuantumGroup D.rootLattice qVar) :=
  lift_theta _ _ i

/-- The flip takes the negative copy to the positive one. -/
lemma flipHom_toQuantumGroup (x : NegativeHalf D) :
    flipHom D.rootLattice qVar (toQuantumGroup D.rootLattice x) = toPositivePart D x :=
  AlgHom.congr_fun (φ₁ := (flipHom D.rootLattice qVar).comp (toQuantumGroup D.rootLattice))
    (algHom_ext fun i => by simp) x

/-- Moving `K_i` across the negative copy applies the twist. -/
lemma Ki_mul_toQuantumGroup (i : I) (x : NegativeHalf D) :
    (Ki i : QuantumGroup D.rootLattice qVar) * toQuantumGroup D.rootLattice x =
      toQuantumGroup D.rootLattice (twist i x) * Ki i := by
  induction x using induction with
  | algebraMap r => simp [Algebra.commutes]
  | theta l =>
    rw [toQuantumGroup_theta, QuantumGroup.Ki_eq, QuantumGroup.K_mul_F, twist_theta, map_smul,
      toQuantumGroup_theta, smul_mul_assoc, RootDatum.coroot_root]
    simp only [CartanDatum.dot, D.symmetrizable i l]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]

/-- The commutator of `E i` with the image of `f` in the negative part. -/
lemma E_mul_toQuantumGroup_sub (i : I) (x : NegativeHalf D) :
    (E i : QuantumGroup D.rootLattice qVar) * toQuantumGroup D.rootLattice x -
        toQuantumGroup D.rootLattice x * E i =
      (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
        (toQuantumGroup D.rootLattice (rightSkewDerivation i x) * Ki i -
          (K (-D.rootLattice.root i) : QuantumGroup D.rootLattice qVar) *
            toQuantumGroup D.rootLattice (skewDerivation i x)) := by
  classical
  induction x using induction_left with
  | one => simp
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul, add_sub_add_comm, ha, hb, smul_add]
  | smul c a ha =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, ha]
    rw [smul_comm]
  | theta l a ha =>
    rw [sub_eq_iff_eq_add] at ha
    set y := toQuantumGroup D.rootLattice a
    set G : QuantumGroup D.rootLattice qVar := K (-D.rootLattice.root i)
    have hEF : (E i : QuantumGroup D.rootLattice qVar) * F l = F l * E i +
        if l = i then (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((qVar ^ D.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ • (Ki i - G) else 0 := by
      split_ifs with h
      · subst h
        rw [← QuantumGroup.E_mul_F_self]
        abel
      · rw [QuantumGroup.E_mul_F_of_ne (Ne.symm h), add_zero]
    have hFG : (F l : QuantumGroup D.rootLattice qVar) * G =
        ((qVar ^ (-D.dot i l) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (G * F l) := by
      simp only [G]
      rw [QuantumGroup.K_mul_F, smul_smul, ← Units.val_mul, ← zpow_add, map_neg,
        RootDatum.coroot_root, mul_neg, neg_neg]
      simp [CartanDatum.dot, D.symmetrizable i l]
    rw [rightSkewDerivation_theta_mul, skewDerivation_mul, skewDerivation_theta, twist_theta]
    simp only [map_add, map_mul, map_smul, toQuantumGroup_theta, smul_mul_assoc, ← mul_assoc,
      hEF, add_mul]
    rw [mul_assoc (F l) (E i), ha]
    simp only [mul_add, mul_smul_comm, mul_sub, ← mul_assoc, hFG, smul_mul_assoc]
    split_ifs with h
    · simp only [map_one, ← Ki_mul_toQuantumGroup, smul_mul_assoc, sub_mul, mul_one]
      simp only [y, smul_sub, smul_add]
      abel
    · simp only [zero_mul, map_zero, mul_zero, add_zero, zero_add]
      simp only [y, smul_sub]
      abel

end NegativeHalf

end Canon

end
