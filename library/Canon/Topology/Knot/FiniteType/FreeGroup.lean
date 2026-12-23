import Canon.GroupTheory.DimensionSubgroup
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Topology.Knot.Kontsevich.HorizontalChord
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open Complex MeasureTheory
open scoped Real

variable {m : ℕ}

/-- The `m`-punctured plane `ℂ ∖ {z 0, …, z (m - 1)}`, with the subspace topology.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 358.
Catalogue: qt-con-fundamental-group-of-the-m-punctured-plane-is-free-of-rank-m. -/
abbrev PuncturedPlane (z : Fin m ↪ ℂ) : Type := {w : ℂ // w ∉ Set.range z}

namespace PuncturedPlane

section Standard

variable (m)

/-- The standard punctures `z j = j`, `j = 0, …, m - 1`, on the real axis.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 358.
Catalogue: qt-con-fundamental-group-of-the-m-punctured-plane-is-free-of-rank-m. -/
def standardPunctures : Fin m ↪ ℂ :=
  ⟨fun j => ((j : ℕ) : ℂ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩

/-- The `j`th standard puncture is `j`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 358.
Catalogue: qt-con-fundamental-group-of-the-m-punctured-plane-is-free-of-rank-m. -/
@[simp] theorem standardPunctures_apply (j : Fin m) : standardPunctures m j = ((j : ℕ) : ℂ) := rfl

/-- The basepoint `-i` of the standard punctured plane, below the punctures.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 358.
Catalogue: qt-con-fundamental-group-of-the-m-punctured-plane-is-free-of-rank-m. -/
def basepoint : PuncturedPlane (standardPunctures m) :=
  ⟨-I, fun ⟨j, hj⟩ => by
    simpa only [standardPunctures_apply, natCast_im, neg_im, I_im, zero_eq_neg, one_ne_zero] using
      congrArg Complex.im hj⟩

/-- The generator `x_k`: the counterclockwise circle through `-i` centred at
`c = k - (k²/2 + 1/4) i`, whose disc contains the puncture `k` and no other
(`|j - c|² - |-i - c|² = (j - k)² - 1/2`). Its winding number about the puncture `j`, the
coefficient of `X_j` in its Chen expansion, is `1` for `j = k` and `0` otherwise. Not claimed:
that Figure 12.2.0.1 (p. 359) draws `x_i` with this orientation, or on this side of the strands
`i + 1, …, m`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 358.
Catalogue: qt-con-fundamental-group-of-the-m-punctured-plane-is-free-of-rank-m. -/
def generatorLoop (k : Fin m) : Path (basepoint m) (basepoint m) :=
  let c : ℂ := ((k : ℕ) : ℂ) - ((((k : ℕ) : ℝ) * (k : ℕ) / 2 + 1 / 4 : ℝ) : ℂ) * I
  have avoid (x : ℝ) : c + (-I - c) * exp (x * I) ∉ Set.range (standardPunctures m) := by
    rintro ⟨j, hj⟩
    have h1 : Complex.normSq (standardPunctures m j - c) = Complex.normSq (-I - c) := by
      rw [hj, add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_eq_norm_sq (exp _),
        norm_exp_ofReal_mul_I, one_pow, mul_one]
    simp only [c, Complex.normSq_apply] at h1
    simp only [standardPunctures_apply, one_div, ofReal_add, ofReal_div, ofReal_mul, ofReal_natCast,
      ofReal_ofNat, ofReal_inv, sub_re, natCast_re, mul_re, add_re, div_ofNat_re, natCast_im,
      mul_zero, sub_zero, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', I_re, add_im,
      div_ofNat_im, mul_im, zero_mul, add_zero, zero_div, inv_im, im_ofNat, neg_zero, I_im, mul_one,
      sub_self, sub_im, zero_sub, neg_add_rev, neg_neg, neg_re, mul_neg, neg_mul, neg_im] at h1
    have h2 : (2 : ℝ) * (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) ^ 2 = 1 := by linarith
    have h3 : (2 : ℤ) * (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ^ 2 = 1 := by exact_mod_cast h2
    exact (show ¬ (2 : ℤ) ∣ 1 by norm_num) ⟨_, h3.symm⟩
  { toFun := fun t => ⟨c + (-I - c) * exp (((2 * π * (t : ℝ) : ℝ) : ℂ) * I), avoid _⟩
    continuous_toFun := (by fun_prop : Continuous fun t : unitInterval =>
      c + (-I - c) * exp (((2 * π * (t : ℝ) : ℝ) : ℂ) * I)).subtype_mk _
    source' := Subtype.ext (by
      simp only [Set.Icc.coe_zero, mul_zero, ofReal_zero, zero_mul, exp_zero, mul_one,
        add_sub_cancel, basepoint])
    target' := Subtype.ext (by
      simp only [Set.Icc.coe_one, mul_one, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I,
        add_sub_cancel, basepoint]) }

/-- The identification `F_m → π₁(ℂ ∖ {0, …, m-1}, -i)`, `x_k ↦ [generatorLoop k]`; braids with
the first `m` strands straight are loops of the last strand in the punctured plane. In a product
the left factor runs first: `x_j x_k ↦ [(generatorLoop j).trans (generatorLoop k)]`. p. 28 puts
`T1` on top of `T2` in `T1 · T2`; not claimed: that the book's braids run from top to bottom.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 358.
Catalogue: qt-con-fundamental-group-of-the-m-punctured-plane-is-free-of-rank-m. -/
def fromFreeGroup : FreeGroup (Fin m) →*
    FundamentalGroup.Concat (PuncturedPlane (standardPunctures m)) (basepoint m) :=
  FreeGroup.lift fun k => FundamentalGroup.Concat.mk (generatorLoop m k)

end Standard

variable {z : Fin m ↪ ℂ}

/-- A singular path in the `m`-punctured plane: a loop at `b` in `ℂ` (the last strand of a braid
whose first `m` strands are vertical) meeting the punctures exactly at the finitely many times
`doublePoints`, each time transversally (differentiable with nonzero velocity).
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 359.
Catalogue: qt-def-singular-path-in-the-m-punctured-plane. -/
structure SingularPath (z : Fin m ↪ ℂ) (b : PuncturedPlane z) where
  /-- The path of the last strand, in `ℂ`. -/
  toPath : Path (b : ℂ) (b : ℂ)
  /-- The times of the double points. -/
  doublePoints : Finset unitInterval
  /-- The double points are exactly the times at which the path is on a puncture. -/
  mem_doublePoints : ∀ t, t ∈ doublePoints ↔ toPath t ∈ Set.range z
  /-- The velocity of the last strand at each double point. -/
  velocity : unitInterval → ℂ
  /-- At each double point the extended path is differentiable with derivative `velocity t`. -/
  hasDerivAt : ∀ t ∈ doublePoints, HasDerivAt toPath.extend (velocity t) t
  /-- Transversality: the velocity at each double point is nonzero. -/
  velocity_ne_zero : ∀ t ∈ doublePoints, velocity t ≠ 0

variable {b : PuncturedPlane z}

/-- `δ` resolves every double point `t` of `γ` to the side `ε t`: `δ = γ + D`, with `D t` on the
left of the velocity (`ε t = true`) or on its right, and `γ + λD` off the punctures, `0 < λ ≤ 1`.
Sign: `true` (left) carries `+1` in `singularPathFiltration`. For one double point whose push to
the right is the class `x_k` and push to the left the unit, the signed sum is `1 - x_k`; p. 360
prints `x_i - 1` (not claimed: that the printed `x_i` is this `x_k` rather than its inverse,
Figure 12.2.0.1 not compared; modulo `J²`, `x_k⁻¹ - 1` is `1 - x_k`). If the printed `x_i` is
this counterclockwise loop (Figure 12.2.0.1, not compared), the two readings differ by `(-1)^n`,
`n` double points, and span the same filtration.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 359.
Catalogue: qt-con-singular-path-filtration-on-zfm. -/
def SingularPath.IsResolution (γ : SingularPath z b) (ε : γ.doublePoints → Bool) (δ : Path b b) :
    Prop :=
  ∃ D : C(unitInterval, ℂ), (∀ s, (δ s : ℂ) = γ.toPath s + D s) ∧
    (∀ t : γ.doublePoints, 0 < (if ε t then 1 else -1) * (D t.1 / γ.velocity t.1).im) ∧
    ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ s, γ.toPath s + l * D s ∉ Set.range z

variable (z b) in
/-- The singular path filtration of `ℤF_m = ℤ[π₁]`: the span of `∑_ε (∏_t ±1) [δ ε]` over singular
paths `γ` with at least `k` double points and their resolutions `δ ε`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 359.
Catalogue: qt-con-singular-path-filtration-on-zfm. -/
def singularPathFiltration (k : ℕ) :
    Submodule ℤ (MonoidAlgebra ℤ (FundamentalGroup.Concat (PuncturedPlane z) b)) :=
  Submodule.span ℤ {x | ∃ (γ : SingularPath z b) (δ : (γ.doublePoints → Bool) → Path b b),
    k ≤ γ.doublePoints.card ∧ (∀ ε, γ.IsResolution ε (δ ε)) ∧
    x = ∑ ε, (∏ t, if ε t then 1 else -1 : ℤ) •
      MonoidAlgebra.of ℤ _ (FundamentalGroup.Concat.mk (δ ε))}

/-- A Vassiliev invariant of order `k`: a linear map on `ℤF_m` that vanishes on
`singularPathFiltration z b (k + 1)`, i.e. on the part of the filtration coming from singular
paths with more than `k` double points.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 359.
Catalogue: qt-def-vassiliev-invariant-of-order-k. -/
def IsVassilievInvariant {A : Type*} [AddCommGroup A]
    (f : MonoidAlgebra ℤ (FundamentalGroup.Concat (PuncturedPlane z) b) →+ A) (k : ℕ) : Prop :=
  ∀ x ∈ singularPathFiltration z b (k + 1), f x = 0

end PuncturedPlane

open PuncturedPlane in
/-- `g ∈ F_m` is `n`-trivial (`(k-1)`-trivial for `k = n + 1`): no Vassiliev invariant of order
`≤ n` distinguishes it from the unit.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2, p. 360.
Catalogue: qt-def-k-1-trivial-element-of-the-free-group. -/
def FreeGroup.IsVassilievTrivial (n : ℕ) (g : FreeGroup (Fin m)) : Prop :=
  ∀ (A : Type) [AddCommGroup A] (f : MonoidAlgebra ℤ
      (FundamentalGroup.Concat (PuncturedPlane (standardPunctures m)) (basepoint m)) →+ A),
    IsVassilievInvariant f n → f (MonoidAlgebra.of ℤ _ (fromFreeGroup m g)) = f 1

/-- The Kontsevich integral of a loop `γ` in `ℂ ∖ z` as its Chen expansion for the connection
`∑_j (2πi)⁻¹ dz/(z - z j) X_j`: the coefficient of the word `w` in `ℂ⟨⟨X_0, …, X_{m-1}⟩⟩`.
The letters of `w` are read earliest time leftmost; p. 357 prints the integral over
`0 < t_k < ⋯ < t_1 < 1` with `w(t_1)`, the latest time, leftmost: the coefficient here on `w` is
the printed one on `w.reverse`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §12.2.3, prose, p. 361.
Catalogue: qt-con-kontsevich-integral-of-the-free-group-as-a-chen-expansion. -/
def PuncturedPlane.chenExpansion {z : Fin m ↪ ℂ} {b : PuncturedPlane z} (γ : Path b b)
    (w : FreeMonoid (Fin m)) : ℂ :=
  ∫ t in {t : Fin w.toList.length → ℝ | StrictMono t ∧ ∀ r, t r ∈ Set.Ioo 0 1},
    ∏ r, (2 * π * I)⁻¹ * (deriv (fun s => (γ.extend s : ℂ)) (t r) /
      ((γ.extend (t r) : ℂ) - z (w.toList.get r)))

end
