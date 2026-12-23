/-
Tests for the rotations whose quotient of the sphere is a lens space.
-/
import Canon.Manifold3.LensSpace
import Canon.Published3.Manifold3.LensRotation
import Canon.Topology.CWComplex.Classical.Skeleton

/-!
# Tests for the action of a cyclic group on the 3-sphere

* The generator acts by `(z, w) ↦ (ζ z, ζ ^ q w)`, and its `k`-th power by the rotation
  `LensSpace.diagRotation`.
* The quotient of the sphere by the action is the lens space.
* The action is free off the origin exactly if `p` and `q` are coprime.
-/

namespace Published3.LensRotationSanity

open Real

variable {p : ℕ} [NeZero p] {q : ℤ}

/-- The root of unity of an integer is a power of `ζ`. -/
theorem toCircle_intCast (k : ℤ) : ZMod.toCircle (k : ZMod p) = Circle.exp (2 * π / p) ^ k := by
  ext
  rw [ZMod.toCircle_intCast, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
  push_cast
  ring_nf

/-- The generator acts by `(z, w) ↦ (ζ z, ζ ^ q w)`. -/
theorem lensRotation_one (x : EuclideanSpace ℂ (Fin 2)) :
    lensRotation p q (Multiplicative.ofAdd 1) x 0 = Circle.exp (2 * π / p) * x 0 ∧
      lensRotation p q (Multiplicative.ofAdd 1) x 1 =
        (Circle.exp (2 * π / p) ^ q : Circle) * x 1 := by
  constructor
  · have h : ZMod.toCircle (1 * 1 : ZMod p) = Circle.exp (2 * π / p) := by
      simpa using toCircle_intCast (p := p) 1
    exact congrArg (fun c : Circle => (c : ℂ) * x 0) h
  · have h : ZMod.toCircle ((q : ZMod p) * 1) = Circle.exp (2 * π / p) ^ q := by
      rw [mul_one]
      exact toCircle_intCast q
    exact congrArg (fun c : Circle => (c : ℂ) * x 1) h

/-- The `k`-th power of the generator acts by the rotation `LensSpace.diagRotation`. -/
theorem lensRotation_eq_diagRotation (p : ℕ+) (q k : ℤ) (x : EuclideanSpace ℂ (Fin 2)) :
    lensRotation p q (Multiplicative.ofAdd (k : ZMod p)) x = LensSpace.diagRotation p q k x := by
  have h (j : ℤ) : (ZMod.toCircle (j : ZMod p) : ℂ) =
      Complex.exp (2 * π * Complex.I / (p : ℕ)) ^ j := by
    rw [ZMod.toCircle_intCast, ← Complex.exp_int_mul]
    ring_nf
  ext i
  fin_cases i
  · simpa [lensRotation, LensSpace.diagRotation] using Or.inl (h k)
  · simpa [lensRotation, LensSpace.diagRotation] using Or.inl (h (q * k))

/-- The quotient of the sphere by the action is the lens space. -/
theorem mk_eq_mk_iff (x y : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Manifold3.LensSpace.mk p q x = Manifold3.LensSpace.mk p q y ↔
      ∃ h, lensRotation p q h x = (y : EuclideanSpace ℂ (Fin 2)) := by
  have key : ∀ k : ℤ, lensRotation p q (Multiplicative.ofAdd (k : ZMod p)) x =
      (y : EuclideanSpace ℂ (Fin 2)) ↔
        (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * π / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * π / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 := by
    intro k
    have h0 : lensRotation p q (Multiplicative.ofAdd (k : ZMod p)) x 0 =
        (Circle.exp (2 * π / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 :=
      congrArg (fun c : Circle => (c : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 0)
        ((congrArg _ (one_mul _)).trans (toCircle_intCast k))
    have h1 : lensRotation p q (Multiplicative.ofAdd (k : ZMod p)) x 1 =
        (Circle.exp (2 * π / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
      congrArg (fun c : Circle => (c : ℂ) * (x : EuclideanSpace ℂ (Fin 2)) 1)
        ((congrArg _ (Int.cast_mul q k).symm).trans (toCircle_intCast (q * k)))
    rw [PiLp.ext_iff, Fin.forall_fin_two, h0, h1]
    exact and_congr eq_comm eq_comm
  refine (Quotient.eq (r := Manifold3.lensSetoid p q)).trans ?_
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, (key k).2 hk⟩
  · rintro ⟨h, hh⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective h
    exact ⟨k, (key k).1 hh⟩

/-- The action is free off the origin exactly if `p` and `q` are coprime. -/
theorem free_iff : (∀ h, h ≠ 1 → ∀ x, x ≠ 0 → lensRotation p q h x ≠ x) ↔ IsCoprime (p : ℤ) q := by
  have hu : IsCoprime (p : ℤ) q ↔ IsUnit (q : ZMod p) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
  rw [hu]
  constructor
  · intro hf
    by_contra hq
    obtain ⟨h, hh, hqh⟩ : ∃ h : ZMod p, h ≠ 0 ∧ (q : ZMod p) * h = 0 := by
      by_contra hne
      push Not at hne
      have hinj : Function.Injective fun h : ZMod p => (q : ZMod p) * h := fun a b hab => by
        by_contra h0
        exact hne (a - b) (sub_ne_zero.2 h0) (by rw [mul_sub]; exact sub_eq_zero.2 hab)
      obtain ⟨r, hr⟩ := Finite.injective_iff_surjective.1 hinj 1
      exact hq (IsUnit.of_mul_eq_one r hr)
    refine hf (Multiplicative.ofAdd h) (fun h1 => hh (Multiplicative.ofAdd.injective h1))
      (EuclideanSpace.single 1 1) (by simp) ?_
    ext i
    fin_cases i
    · simp [lensRotation]
    · simp [lensRotation, hqh]
  · intro hq h hh x hx hfix
    have hone : ∀ {c : Circle} {z : ℂ}, z ≠ 0 → (c : ℂ) * z = z → c = 1 := fun hz hc =>
      Circle.ext (mul_right_cancel₀ hz (hc.trans (one_mul _).symm))
    have hinj : ∀ {a : ZMod p}, ZMod.toCircle a = 1 → a = 0 := fun ha =>
      ZMod.injective_toCircle (ha.trans (AddChar.map_zero_eq_one _).symm)
    have h0 : (ZMod.toCircle (1 * h.toAdd : ZMod p) : ℂ) * x 0 = x 0 :=
      congrArg (fun y : EuclideanSpace ℂ (Fin 2) => y 0) hfix
    have h1 : (ZMod.toCircle ((q : ZMod p) * h.toAdd) : ℂ) * x 1 = x 1 :=
      congrArg (fun y : EuclideanSpace ℂ (Fin 2) => y 1) hfix
    have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hx (PiLp.ext (Fin.forall_fin_two.2 hne))
    refine hh (Multiplicative.toAdd.injective ?_)
    rcases hx' with hx0 | hx1
    · exact (one_mul _).symm.trans (hinj (hone hx0 h0))
    · exact (hq.mul_right_eq_zero).1 (hinj (hone hx1 h1))

end Published3.LensRotationSanity
