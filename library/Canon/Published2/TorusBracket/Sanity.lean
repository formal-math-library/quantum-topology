import Canon.Lemmas.Skein.QuantumTorus
import Canon.Published2.TorusBracket
import Mathlib.Algebra.Ring.Rat
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Tests of the commutation relations of the skein algebra of the torus

* All pairs satisfy the relation for the monomials of the quantum torus.
* The relation is symmetric, and for vectors on a line it says that their elements commute.
* The Jacobi identity deduces the relation of `a + b` and `y` from those of smaller vectors.
* A constant family of rational numbers does not satisfy it.
-/

namespace Published2.TorusBracketSanity

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem detForm_apply (x y : ℤ × ℤ) : Skein.detForm x y = x.1 * y.2 - x.2 * y.1 := rfl

private theorem detForm_swap (x y : ℤ × ℤ) : Skein.detForm y x = -Skein.detForm x y := by
  rw [detForm_apply, detForm_apply]
  ring

/-- The generators of the quantum torus satisfy the relation. -/
theorem satisfiesBracket_quantumTorus (s : Rˣ) (x y : ℤ × ℤ) :
    SatisfiesBracket s (Skein.QuantumTorus.e s Skein.detForm) x y := by
  rw [SatisfiesBracket, Skein.QuantumTorus.e_mul_e, Skein.QuantumTorus.e_mul_e, detForm_swap x y,
    add_comm y, sub_smul]

/-- The relation is symmetric. -/
theorem satisfiesBracket_comm (s : Rˣ) (P : ℤ × ℤ → A) (x y : ℤ × ℤ) :
    SatisfiesBracket s P x y ↔ SatisfiesBracket s P y x := by
  rw [SatisfiesBracket, SatisfiesBracket, detForm_swap x y, neg_neg, add_comm y, ← neg_inj, neg_sub, ← neg_smul,
    neg_sub]

/-- For vectors on a line, the relation says that their elements commute. -/
theorem satisfiesBracket_smul_iff (s : Rˣ) (P : ℤ × ℤ → A) (x : ℤ × ℤ) (j k : ℤ) :
    SatisfiesBracket s P (j • x) (k • x) ↔ Commute (P (j • x)) (P (k • x)) := by
  have h : Skein.detForm (j • x) (k • x) = 0 := by
    rw [detForm_apply, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd]
    simp only [smul_eq_mul]
    ring
  rw [SatisfiesBracket, h, neg_zero, sub_self, zero_smul, sub_eq_zero]
  rfl

/-- The relation of `a + b` and `y` follows from that of `a` and `b`, and from four relations with
`y`, when `{det (a, b)}` can be cancelled. -/
theorem satisfiesBracket_add (s : Rˣ) (P : ℤ × ℤ → A) (a b y : ℤ × ℤ)
    (hreg : IsSMulRegular A (((s ^ Skein.detForm a b : Rˣ) : R) - ((s ^ (-Skein.detForm a b) : Rˣ) : R)))
    (hab : SatisfiesBracket s P a b) (hya : SatisfiesBracket s P y a) (hyb : SatisfiesBracket s P y b)
    (hyab : SatisfiesBracket s P (y + a) b) (hyba : SatisfiesBracket s P (y + b) a) :
    SatisfiesBracket s P (a + b) y := by
  rw [SatisfiesBracket] at *
  refine hreg ?_
  have h1 : (P a * P b - P b * P a) * P y - P y * (P a * P b - P b * P a) =
      ((P y * P b - P b * P y) * P a - P a * (P y * P b - P b * P y)) -
        ((P y * P a - P a * P y) * P b - P b * (P y * P a - P a * P y)) := by
    noncomm_ring
  rw [hab, hya, hyb] at h1
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub] at h1
  rw [hyab, hyba, add_right_comm y b a, add_comm (y + a) b, ← add_assoc, add_right_comm b y a, add_comm b a,
    smul_smul, smul_smul, ← sub_smul] at h1
  refine h1.trans ?_
  simp only [smul_smul, map_add, AddMonoidHom.add_apply, detForm_swap a b, detForm_swap y a, detForm_swap y b]
  congr 1
  simp only [zpow_add, zpow_neg, neg_add, neg_neg, Units.val_mul]
  ring

/-- The constant family `1` does not satisfy the relation at `s = 2`. -/
theorem not_satisfiesBracket_const :
    ¬ SatisfiesBracket (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => (1 : ℚ)) (1, 0) (0, 1) := by
  rw [SatisfiesBracket, detForm_apply]
  norm_num

end Published2.TorusBracketSanity
