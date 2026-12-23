import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus.Basis
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.Module

/-!
# Twist derivations of the symmetric quantum torus

When the `ℓ`-th power of the parameter is one, the normalised monomials at exponents divisible by
`ℓ` are central. Multiplying the derivation `e(x) ↦ det(v, x) e(x)` by the central antisymmetric
element `e(ℓ v) - e(-ℓ v)` gives a derivation of the symmetric part, and a homomorphism which
scales exponents by `ℓ` intertwines it with `ℓ` times the one at parameter one.

## Main results

* `Canon.QuantumTorus.adjoin_symmetricElement`: three symmetric elements generate;
* `Canon.QuantumTorus.symmetricTwist_mul`: the Leibniz rule;
* `Canon.QuantumTorus.map_symmetricElement_of_three`: a homomorphism scaling three exponents
  scales all of them;
* `Canon.QuantumTorus.symmetricTwist_map`: the intertwining.
-/

noncomputable section

namespace Canon.QuantumTorus

open Module

/-- A property of exponents which is insensitive to sign and passes from `x`, `y`, `x - y` to
`x + y` holds everywhere when it holds at `0`, at the two axes and at the diagonal. -/
theorem forall_exponent_of_three {P : ℤ × ℤ → Prop} (hneg : ∀ x, P x → P (-x)) (h0 : P 0)
    (h10 : P (1, 0)) (h01 : P (0, 1)) (h11 : P (1, 1))
    (hstep : ∀ x y, P x → P y → P (x - y) → P (x + y)) (x : ℤ × ℤ) : P x := by
  have line : ∀ x e : ℤ × ℤ, P e → P x → P (x + e) → ∀ n : ℤ, P (x + n • e) ∧ P (x + n • e + e) :=
      by
    intro x e he hx hxe n
    induction n using Int.induction_on with
    | zero => simpa using ⟨hx, hxe⟩
    | succ k hk =>
      rw [add_zsmul, one_zsmul, ← add_assoc]
      exact ⟨hk.2, hstep _ _ hk.2 he (by rw [add_sub_cancel_right]; exact hk.1)⟩
    | pred k hk =>
      rw [sub_zsmul, one_zsmul]
      have h := hstep (x + (-(k : ℤ)) • e) (-e) hk.1 (hneg _ he)
        (by rw [sub_neg_eq_add]; exact hk.2)
      constructor
      · convert h using 1
        abel
      · convert hk.1 using 1
        abel
  obtain ⟨p, q⟩ := x
  have hp₀ : P (p, 0) := by simpa using (line 0 (1, 0) h10 h0 (by simpa using h10) p).1
  have hp₁ : P (p, 1) := by
    simpa using (line (0, 1) (1, 0) h10 h01 (by simpa using h11) p).1
  simpa using (line (p, 0) (0, 1) h01 hp₀ (by simpa using hp₁) q).1

variable {R : Type*} [CommRing R]

-- stated for semimodules, so that it applies to the operations of nested subalgebras
private lemma add_add_neg_one_smul {M : Type*} [AddCommMonoid M] [Module R M] (a b : M) :
    a + b + (-1 : R) • b = a := by
  nth_rewrite 1 [← one_smul R b]
  rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]

/-- The normalised monomials multiply by the determinant of their exponents. -/
lemma weylBasis_mul (A : Rˣ) (x y : ℤ × ℤ) :
    weylBasis A x * weylBasis A y =
      ((A ^ (x.1 * y.2 - x.2 * y.1) : Rˣ) : R) • weylBasis A (x + y) := by
  simp [weylMonomial_mul]

/-- The inversion negates the exponent of a normalised monomial. -/
lemma inversion_weylBasis (A : Rˣ) (x : ℤ × ℤ) :
    inversion (A ^ 2) (weylBasis A x) = weylBasis A (-x) := by
  simp [inversion_weylMonomial]

/-- A symmetric element in the quantum torus. -/
lemma coe_symmetricElement (A : Rˣ) (x : ℤ × ℤ) :
    (symmetricElement A x : QuantumTorus R (A ^ 2)) = weylBasis A x + weylBasis A (-x) := by
  simp [symmetricElement, symmetricMonomial]

/-- The three symmetric elements of the axes and the diagonal generate the symmetric part. -/
theorem adjoin_symmetricElement (A : Rˣ) :
    Algebra.adjoin R ({symmetricElement A (1, 0), symmetricElement A (0, 1),
      symmetricElement A (1, 1)} : Set (symmetricSubalgebra (A ^ 2))) = ⊤ := by
  set T := Algebra.adjoin R ({symmetricElement A (1, 0), symmetricElement A (0, 1),
    symmetricElement A (1, 1)} : Set (symmetricSubalgebra (A ^ 2)))
  have hall : ∀ x, symmetricElement A x ∈ T := by
    refine forall_exponent_of_three (fun x hx => by rwa [symmetricElement_neg]) ?_
      (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp)) fun x y hx hy hxy => ?_
    · rw [symmetricElement_zero, symmetricBasis_zero]
      exact T.smul_mem (one_mem T) _
    · have h : symmetricElement A x * symmetricElement A y +
          (-((A ^ (-(x.1 * y.2 - x.2 * y.1)) : Rˣ) : R)) • symmetricElement A (x - y) =
          ((A ^ (x.1 * y.2 - x.2 * y.1) : Rˣ) : R) • symmetricElement A (x + y) := by
        rw [symmetricElement_mul, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      have hu : symmetricElement A (x + y) = ((A ^ (-(x.1 * y.2 - x.2 * y.1)) : Rˣ) : R) •
          (((A ^ (x.1 * y.2 - x.2 * y.1) : Rˣ) : R) • symmetricElement A (x + y)) := by
        rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_smul]
      rw [hu, ← h]
      exact T.smul_mem (add_mem (mul_mem hx hy) (T.smul_mem hxy _)) _
  refine eq_top_iff.2 fun z _ => ?_
  refine (Submodule.span_le (p := Subalgebra.toSubmodule T)).2 ?_
    ((symmetricBasis A).span_eq.ge (Submodule.mem_top : z ∈ ⊤))
  rintro _ ⟨x, rfl⟩
  show symmetricBasis A x ∈ T
  by_cases hx : x = .zero
  · subst hx
    rw [symmetricBasis_zero]
    exact one_mem T
  · rw [← symmetricElement_upper A hx]
    exact hall _

/-- The map multiplying a normalised monomial by the determinant with `v` and by the
antisymmetric element of `ℓ • v`. -/
def weylTwist (A : Rˣ) (ℓ : ℕ) (v : ℤ × ℤ) :
    QuantumTorus R (A ^ 2) →ₗ[R] QuantumTorus R (A ^ 2) :=
  (weylBasis A).constr R fun x => ((v.1 * x.2 - v.2 * x.1 : ℤ) : R) •
    (weylBasis A ((ℓ : ℤ) • v + x) - weylBasis A (-((ℓ : ℤ) • v) + x))

/-- The twist of a normalised monomial. -/
lemma weylTwist_weylBasis (A : Rˣ) (ℓ : ℕ) (v x : ℤ × ℤ) :
    weylTwist A ℓ v (weylBasis A x) = ((v.1 * x.2 - v.2 * x.1 : ℤ) : R) •
      (weylBasis A ((ℓ : ℤ) • v + x) - weylBasis A (-((ℓ : ℤ) • v) + x)) :=
  (weylBasis A).constr_basis R _ _

/-- The twist commutes with the inversion. -/
lemma inversion_weylTwist (A : Rˣ) (ℓ : ℕ) (v : ℤ × ℤ) (f : QuantumTorus R (A ^ 2)) :
    inversion (A ^ 2) (weylTwist A ℓ v f) = weylTwist A ℓ v (inversion (A ^ 2) f) := by
  have h : (inversion (A ^ 2)).toLinearMap ∘ₗ weylTwist A ℓ v =
      weylTwist A ℓ v ∘ₗ (inversion (A ^ 2)).toLinearMap := by
    refine (weylBasis A).ext fun x => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, weylTwist_weylBasis,
      inversion_weylBasis, map_smul, map_sub, neg_add, neg_neg, Prod.fst_neg, Prod.snd_neg,
      mul_neg, sub_neg_eq_add]
    rw [show -(v.1 * x.2) + v.2 * x.1 = -(v.1 * x.2 - v.2 * x.1) by ring, Int.cast_neg,
      neg_smul, smul_sub, smul_sub, neg_sub]
  exact LinearMap.congr_fun h f

/-- At a parameter whose `ℓ`-th power is one the twist is a derivation. -/
theorem weylTwist_mul (A : Rˣ) (ℓ : ℕ) (hA : A ^ ℓ = 1) (v : ℤ × ℤ)
    (f g : QuantumTorus R (A ^ 2)) :
    weylTwist A ℓ v (f * g) = weylTwist A ℓ v f * g + f * weylTwist A ℓ v g := by
  have h1 : ∀ k : ℤ, A ^ ((ℓ : ℤ) * k) = 1 := fun k => by
    rw [zpow_mul, zpow_natCast, hA, one_zpow]
  have h : (LinearMap.mul R (QuantumTorus R (A ^ 2))).compr₂ (weylTwist A ℓ v) =
      (LinearMap.mul R (QuantumTorus R (A ^ 2))).comp (weylTwist A ℓ v) +
        (LinearMap.mul R (QuantumTorus R (A ^ 2))).compl₂ (weylTwist A ℓ v) := by
    refine (weylBasis A).ext fun x => (weylBasis A).ext fun y => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.compl₂_apply, LinearMap.mul_apply', weylBasis_mul, map_smul, weylTwist_weylBasis,
      smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, Prod.fst_add,
      Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have e1 : A ^ ((ℓ * v.1 + x.1) * y.2 - (ℓ * v.2 + x.2) * y.1) =
        A ^ (x.1 * y.2 - x.2 * y.1) := by
      rw [show (ℓ * v.1 + x.1) * y.2 - (ℓ * v.2 + x.2) * y.1 =
        (ℓ : ℤ) * (v.1 * y.2 - v.2 * y.1) + (x.1 * y.2 - x.2 * y.1) by ring, zpow_add, h1,
        one_mul]
    have e2 : A ^ ((-(ℓ * v.1) + x.1) * y.2 - (-(ℓ * v.2) + x.2) * y.1) =
        A ^ (x.1 * y.2 - x.2 * y.1) := by
      rw [show (-(ℓ * v.1) + x.1) * y.2 - (-(ℓ * v.2) + x.2) * y.1 =
        (ℓ : ℤ) * -(v.1 * y.2 - v.2 * y.1) + (x.1 * y.2 - x.2 * y.1) by ring, zpow_add, h1,
        one_mul]
    have e3 : A ^ (x.1 * (ℓ * v.2 + y.2) - x.2 * (ℓ * v.1 + y.1)) =
        A ^ (x.1 * y.2 - x.2 * y.1) := by
      rw [show x.1 * (ℓ * v.2 + y.2) - x.2 * (ℓ * v.1 + y.1) =
        (ℓ : ℤ) * (x.1 * v.2 - x.2 * v.1) + (x.1 * y.2 - x.2 * y.1) by ring, zpow_add, h1,
        one_mul]
    have e4 : A ^ (x.1 * (-(ℓ * v.2) + y.2) - x.2 * (-(ℓ * v.1) + y.1)) =
        A ^ (x.1 * y.2 - x.2 * y.1) := by
      rw [show x.1 * (-(ℓ * v.2) + y.2) - x.2 * (-(ℓ * v.1) + y.1) =
        (ℓ : ℤ) * -(x.1 * v.2 - x.2 * v.1) + (x.1 * y.2 - x.2 * y.1) by ring, zpow_add, h1,
        one_mul]
    rw [e1, e2, e3, e4,
      show (ℓ : ℤ) • v + x + y = (ℓ : ℤ) • v + (x + y) by abel,
      show -((ℓ : ℤ) • v) + x + y = -((ℓ : ℤ) • v) + (x + y) by abel,
      show x + ((ℓ : ℤ) • v + y) = (ℓ : ℤ) • v + (x + y) by abel,
      show x + (-((ℓ : ℤ) • v) + y) = -((ℓ : ℤ) • v) + (x + y) by abel]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add]
    module
  exact LinearMap.congr_fun (LinearMap.congr_fun h f) g

/-- The twist of the symmetric part. -/
def symmetricTwist (A : Rˣ) (ℓ : ℕ) (v : ℤ × ℤ) :
    symmetricSubalgebra (A ^ 2) →ₗ[R] symmetricSubalgebra (A ^ 2) :=
  LinearMap.codRestrict (Subalgebra.toSubmodule (symmetricSubalgebra (A ^ 2)))
    (weylTwist A ℓ v ∘ₗ (symmetricSubalgebra (A ^ 2)).val.toLinearMap) fun f => by
      show weylTwist A ℓ v f.1 ∈ symmetricSubalgebra (A ^ 2)
      rw [mem_symmetricSubalgebra, inversion_weylTwist, mem_symmetricSubalgebra.1 f.2]

/-- The value of the twist of the symmetric part in the quantum torus. -/
lemma coe_symmetricTwist (A : Rˣ) (ℓ : ℕ) (v : ℤ × ℤ) (f : symmetricSubalgebra (A ^ 2)) :
    (symmetricTwist A ℓ v f : QuantumTorus R (A ^ 2)) = weylTwist A ℓ v f.1 := rfl

/-- The Leibniz rule for the twist of the symmetric part. -/
theorem symmetricTwist_mul (A : Rˣ) (ℓ : ℕ) (hA : A ^ ℓ = 1) (v : ℤ × ℤ)
    (f g : symmetricSubalgebra (A ^ 2)) :
    symmetricTwist A ℓ v (f * g) = symmetricTwist A ℓ v f * g + f * symmetricTwist A ℓ v g :=
  Subtype.ext <| weylTwist_mul A ℓ hA v f.1 g.1

/-- The twist annihilates the unit. -/
lemma symmetricTwist_one (A : Rˣ) (ℓ : ℕ) (v : ℤ × ℤ) : symmetricTwist A ℓ v 1 = 0 :=
  Subtype.ext <| by
    rw [coe_symmetricTwist, OneMemClass.coe_one, ZeroMemClass.coe_zero,
      show (1 : QuantumTorus R (A ^ 2)) = weylBasis A 0 by simp [weylMonomial_zero],
      weylTwist_weylBasis]
    simp

/-- The twist of a symmetric element. -/
theorem symmetricTwist_symmetricElement (A : Rˣ) (ℓ : ℕ) (v x : ℤ × ℤ) :
    symmetricTwist A ℓ v (symmetricElement A x) =
      ((v.1 * x.2 - v.2 * x.1 : ℤ) : R) • symmetricElement A ((ℓ : ℤ) • v + x) +
        (-((v.1 * x.2 - v.2 * x.1 : ℤ) : R)) • symmetricElement A ((ℓ : ℤ) • v - x) := by
  refine Subtype.ext ?_
  simp only [coe_symmetricTwist, coe_symmetricElement, map_add, weylTwist_weylBasis,
    SetLike.val_smul, AddMemClass.coe_add, neg_add, neg_sub, Prod.fst_neg, Prod.snd_neg,
    mul_neg, sub_neg_eq_add]
  rw [show (ℓ : ℤ) • v + -x = (ℓ : ℤ) • v - x by abel,
    show -((ℓ : ℤ) • v) + -x = -((ℓ : ℤ) • v) - x by abel,
    show x - (ℓ : ℤ) • v = -((ℓ : ℤ) • v) + x by abel]
  rw [show -(v.1 * x.2) + v.2 * x.1 = -(v.1 * x.2 - v.2 * x.1) by ring, Int.cast_neg, neg_smul,
    neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, ← smul_sub, ← smul_sub]
  congr 1
  abel

/-- A homomorphism out of the symmetric part at parameter one which scales the exponents of the
axes and of the diagonal by `ℓ` scales all exponents by `ℓ`. -/
theorem map_symmetricElement_of_three (A : Rˣ) (ℓ : ℕ) (hA : A ^ ℓ = 1)
    (G : symmetricSubalgebra ((1 : Rˣ) ^ 2) →ₐ[R] symmetricSubalgebra (A ^ 2))
    (hG : ∀ x ∈ ({(1, 0), (0, 1), (1, 1)} : Set (ℤ × ℤ)),
      G (symmetricElement 1 x) = symmetricElement A ((ℓ : ℤ) • x)) (x : ℤ × ℤ) :
    G (symmetricElement 1 x) = symmetricElement A ((ℓ : ℤ) • x) := by
  have hA' : ∀ k : ℤ, A ^ ((ℓ : ℤ) * k) = 1 := fun k => by
    rw [zpow_mul, zpow_natCast, hA, one_zpow]
  refine forall_exponent_of_three
    (P := fun z => G (symmetricElement 1 z) = symmetricElement A ((ℓ : ℤ) • z)) (fun x hx => by
      rwa [symmetricElement_neg, smul_neg, symmetricElement_neg]) ?_ (hG _ (by simp))
    (hG _ (by simp)) (hG _ (by simp)) (fun x y hx hy hxy => ?_) x
  · simp [symmetricElement_zero, map_smul]
  · have h1 : symmetricElement (1 : Rˣ) (x + y) =
        symmetricElement 1 x * symmetricElement 1 y + (-1 : R) • symmetricElement 1 (x - y) := by
      simp only [symmetricElement_mul, one_zpow, Units.val_one, one_smul]
      rw [add_add_neg_one_smul]
    rw [h1, map_add, map_smul]
    rw [map_mul, hx, hy, hxy, symmetricElement_mul, smul_sub, smul_add]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show (ℓ : ℤ) * x.1 * ((ℓ : ℤ) * y.2) - (ℓ : ℤ) * x.2 * ((ℓ : ℤ) * y.1) =
      (ℓ : ℤ) * ((ℓ : ℤ) * (x.1 * y.2 - x.2 * y.1)) by ring, zpow_neg, hA']
    simp [add_add_neg_one_smul]

/-- A homomorphism scaling exponents by `ℓ` takes `ℓ` times the twist at parameter one to the
twist. -/
theorem symmetricTwist_map (A : Rˣ) (ℓ : ℕ)
    (G : symmetricSubalgebra ((1 : Rˣ) ^ 2) →ₐ[R] symmetricSubalgebra (A ^ 2))
    (hG : ∀ x, G (symmetricElement 1 x) = symmetricElement A ((ℓ : ℤ) • x)) (v : ℤ × ℤ)
    (f : symmetricSubalgebra ((1 : Rˣ) ^ 2)) :
    symmetricTwist A ℓ v (G f) = G ((ℓ : R) • symmetricTwist 1 1 v f) := by
  have h : symmetricTwist A ℓ v ∘ₗ G.toLinearMap =
      G.toLinearMap ∘ₗ ((ℓ : R) • symmetricTwist 1 1 v) := by
    refine (symmetricBasis 1).ext fun y => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
    by_cases hy : y = .zero
    · subst hy
      rw [symmetricBasis_zero, map_one, symmetricTwist_one, symmetricTwist_one, smul_zero,
        map_zero]
    · rw [← symmetricElement_upper 1 hy, hG, symmetricTwist_symmetricElement,
        symmetricTwist_symmetricElement, map_smul, map_add, map_smul, map_smul, hG, hG,
        smul_add (ℓ : R), smul_smul (ℓ : R), smul_smul (ℓ : R)]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Nat.cast_one, one_smul, smul_add,
        smul_sub]
      push_cast
      congr 2 <;> ring
  exact LinearMap.congr_fun h f

end Canon.QuantumTorus

end
