import Canon.JonesRep.PathModel
import Canon.Published3.TemperleyLieb.BracketCrossing
import Canon.Skein.Braid.Representation
import Canon.TemperleyLieb.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the bracket of a crossing

In the algebra of Temperley–Lieb diagrams the two smoothings have the two weights. For the weights
`A`, `A⁻¹` the crossing is the image of an Artin generator in the Temperley–Lieb representation of
the braid group, and the three Reidemeister moves have their usual effect.
-/

namespace Published3.BracketCrossing.Sanity

section diagrams

variable {k : Type*} [CommRing k] (δ x y : k) {n : ℕ} (i : ℕ) (h : i + 1 < n)

/-- Value. In the algebra of diagrams the coefficient of the parallel strands is `x`, that of the
diagram with a cup and a cap is `y`, and no other diagram occurs. -/
theorem coefficients :
    (TemperleyLiebB.TL.basis k δ n).repr (bracketCrossing x y (TemperleyLiebB.TL.gen k δ i h)) =
      Finsupp.single (TemperleyLiebB.Diagram.id n) x +
        Finsupp.single (TemperleyLiebB.Diagram.cupCap i h) y := by
  have h₁ : TemperleyLiebB.TL.basis k δ n (TemperleyLiebB.Diagram.id n) = 1 := rfl
  rw [bracketCrossing, ← h₁, TemperleyLiebB.TL.gen, map_add, map_smul, map_smul,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.smul_single_one,
    Finsupp.smul_single_one]

end diagrams

variable {R : Type*} [CommRing R] (a : Rˣ)

/-- Example. The Temperley–Lieb representation of the braid group sends the Artin generator `σ i` to
the crossing with the weights `A`, `A⁻¹` and its inverse to the one with the weights `A⁻¹`, `A`. -/
theorem braidRep_sigma (n : ℕ) (i : Fin (n - 1)) :
    (TemperleyLieb.braidRep n a (BraidGroup.sigma i)).val =
        bracketCrossing (a : R) (a⁻¹ : Rˣ) (TemperleyLieb.e R _ n i) ∧
      (TemperleyLieb.braidRep n a (BraidGroup.sigma i)⁻¹).val =
        bracketCrossing ((a⁻¹ : Rˣ) : R) a (TemperleyLieb.e R _ n i) := by
  have h : TemperleyLieb.braidRep n a (BraidGroup.sigma i) = TemperleyLieb.braidGenerator n a i :=
    PresentedGroup.toGroup.of _
  rw [map_inv, h]
  exact ⟨rfl, rfl⟩

/-- Example. In the path model of Aharonov, Jones and Landau an Artin generator acts as the crossing
with the weights `A⁻¹`, `A`. -/
theorem braidMatrix_eq (r n ℓ : ℕ) (i : Fin (n - 1)) :
    JonesRep.braidMatrix r n ℓ i = bracketCrossing (JonesRep.kauffmanA r)⁻¹ (JonesRep.kauffmanA r)
      ((JonesRep.tl r n ℓ i).map Complex.ofReal) :=
  add_comm _ _

variable {A : Type*} [Ring A] [Algebra R A] {x y d : R} {e f : A}

/-- Property. The first Reidemeister move: a crossing next to a cap is the cap, multiplied by
`-x⁻³`. -/
theorem mul_cap (he : e * e = (-(a : R) ^ 2 - (a⁻¹ : Rˣ) ^ 2) • e) :
    bracketCrossing (a : R) (a⁻¹ : Rˣ) e * e = (-((a⁻¹ : Rˣ) : R) ^ 3) • e := by
  have h : (a : R) * (a⁻¹ : Rˣ) = 1 := a.mul_inv
  rw [bracketCrossing, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, he]
  linear_combination (norm := module) (-(a : R) * h) • e

/-- Property. The second Reidemeister move: two opposite crossings cancel if `x y = 1` and
`x² + y² + x y d = 0`, where `d` is the value of a circle. -/
theorem mul_opposite (he : e * e = d • e) (h : x * y = 1) (hd : x ^ 2 + y ^ 2 + x * y * d = 0) :
    bracketCrossing x y e * bracketCrossing y x e = 1 := by
  simp only [bracketCrossing, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, he]
  linear_combination (norm := module) h • (1 : A) + hd • e

/-- Property. The third Reidemeister move: under the same condition on `d` the crossings of two
neighbouring pairs of strands satisfy the braid relation. -/
theorem braid_relation (he : e * e = d • e) (hf : f * f = d • f) (hef : e * f * e = e)
    (hfe : f * e * f = f) (hd : x ^ 2 + y ^ 2 + x * y * d = 0) :
    bracketCrossing x y e * bracketCrossing x y f * bracketCrossing x y e =
      bracketCrossing x y f * bracketCrossing x y e * bracketCrossing x y f := by
  simp only [bracketCrossing, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, he, hf, hef,
    hfe]
  linear_combination (norm := module) (y * hd) • (e - f)

end Published3.BracketCrossing.Sanity
