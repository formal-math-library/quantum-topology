import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Straightening a strand in coordinates

A strand that runs transversally to the levels is written in coordinates `(x, P)` with a level `x`
and a place `P` in the plane, with a vector `w` nowhere tangent to it. Moving `P` by a fraction
`β` to a target and turning `w` by the same fraction upwards keeps the vector nowhere tangent, and
at `β = 1` puts the strand at the target with vertical vector.
-/

noncomputable section

open Set
open scoped ContDiff Topology

namespace Canon.Skein

/-- The place moved by the fraction `β` to the target `q`. -/
def slidePlace (β : ℝ) (q P : ℂ) : ℂ := (1 - β) • P + β • q

/-- The derivative of the moved place when that of the fraction is `dβ` and the strand has the
velocity `(x', P')`. -/
def slideVelocity (β dβ : ℝ) (q : ℂ) (x' : ℝ) (P P' : ℂ) : ℂ :=
  (1 - β) • P' + (dβ * x') • (q - P)

/-- The part of the vector `w` across a strand of velocity `(x', P')`, along the levels. -/
def residual (x' : ℝ) (P' : ℂ) (w : ℝ × ℂ) : ℂ := w.2 - (w.1 / x') • P'

/-- A non-zero vector `W` of the plane turned by the fraction `β` to `i`, with the branch of the
angle near that of `a`. -/
def turnVector (β : ℝ) (a W : ℂ) : ℂ :=
  Complex.exp ((1 - β) • (Complex.log (W / a) + Complex.log a) + β • Complex.log Complex.I)

/-- The vector of a moved strand: the part along the strand fades, the part across it turns. -/
def slideVector (β dβ : ℝ) (q a : ℂ) (x' : ℝ) (P P' : ℂ) (w : ℝ × ℂ) : ℝ × ℂ :=
  ((1 - β) * w.1,
    ((1 - β) * (w.1 / x')) • slideVelocity β dβ q x' P P' + turnVector β a (residual x' P' w))

/-- The fraction zero leaves the place. -/
lemma slidePlace_zero (q P : ℂ) : slidePlace 0 q P = P := by simp [slidePlace]

/-- The fraction one reaches the target. -/
lemma slidePlace_one (q P : ℂ) : slidePlace 1 q P = q := by simp [slidePlace]

/-- The fraction zero leaves the vector. -/
lemma turnVector_zero {a W : ℂ} (ha : a ≠ 0) (hW : W ≠ 0) : turnVector 0 a W = W := by
  simp [turnVector, Complex.exp_add, Complex.exp_log (div_ne_zero hW ha), Complex.exp_log ha, ha]

/-- The fraction one turns the vector to `i`. -/
lemma turnVector_one (a W : ℂ) : turnVector 1 a W = Complex.I := by
  simp [turnVector, Complex.exp_log Complex.I_ne_zero]

/-- A turned vector is not zero. -/
lemma turnVector_ne_zero (β : ℝ) (a W : ℂ) : turnVector β a W ≠ 0 := Complex.exp_ne_zero _

/-- The fraction zero leaves the framing vector. -/
lemma slideVector_zero {a : ℂ} (q : ℂ) {x' : ℝ} (P P' : ℂ) (w : ℝ × ℂ) (ha : a ≠ 0)
    (hW : residual x' P' w ≠ 0) : slideVector 0 0 q a x' P P' w = w := by
  refine Prod.ext (by simp [slideVector]) ?_
  rw [slideVector, turnVector_zero ha hW]
  simp [slideVelocity, residual]

/-- The fraction one gives the vertical vector. -/
lemma slideVector_one (dβ : ℝ) (q a : ℂ) (x' : ℝ) (P P' : ℂ) (w : ℝ × ℂ) :
    slideVector 1 dβ q a x' P P' w = (0, Complex.I) := by
  simp [slideVector, turnVector_one]

/-- The moved vector is never tangent to the moved strand. -/
lemma linearIndependent_slide (β dβ : ℝ) (q a : ℂ) {x' : ℝ} (hx : x' ≠ 0) (P P' : ℂ) (w : ℝ × ℂ) :
    LinearIndependent ℝ
      ![(x', slideVelocity β dβ q x' P P'), slideVector β dβ q a x' P P' w] := by
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h₁ : s * x' + t * ((1 - β) * w.1) = 0 := congrArg Prod.fst h
  have h₂ : s • slideVelocity β dβ q x' P P' + t • (slideVector β dβ q a x' P P' w).2 = 0 :=
    congrArg Prod.snd h
  have hs : s = -(t * ((1 - β) * (w.1 / x'))) := by field_simp; linarith
  have ht : t • turnVector β a (residual x' P' w) = 0 := by
    rw [← h₂, slideVector, hs]
    module
  obtain rfl : t = 0 := (smul_eq_zero.1 ht).resolve_right (turnVector_ne_zero _ _ _)
  exact ⟨by simpa using hs, rfl⟩

/-- A strand transverse to the levels with a vector nowhere tangent has a non-zero part across. -/
lemma residual_ne_zero {x' : ℝ} {P' : ℂ} {w : ℝ × ℂ} (hx : x' ≠ 0)
    (h : LinearIndependent ℝ ![(x', P'), w]) : residual x' P' w ≠ 0 := by
  intro e
  have := (LinearIndependent.pair_iff.1 h (-(w.1 / x')) 1 ?_).2
  · exact one_ne_zero this
  refine Prod.ext ?_ ?_
  · simp [div_mul_cancel₀ _ hx]
  · simp only [residual, sub_eq_zero] at e
    simp [e]

/-- A convex set containing place and target contains the moved place. -/
lemma slidePlace_mem {s : Set ℂ} (hs : Convex ℝ s) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) {q P : ℂ}
    (hq : q ∈ s) (hP : P ∈ s) : slidePlace β q P ∈ s :=
  hs hP hq (by linarith [hβ.2]) hβ.1 (by ring)

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
  {β dβ x' : X → ℝ} {P P' : X → ℂ} {w : X → ℝ × ℂ} {z : X} (q a : ℂ)

/-- The moved place depends smoothly on the data. -/
lemma contDiffAt_slidePlace (hβ : ContDiffAt ℝ n β z) (hP : ContDiffAt ℝ n P z) :
    ContDiffAt ℝ n (fun y => slidePlace (β y) q (P y)) z :=
  ((contDiffAt_const.sub hβ).smul hP).add (hβ.smul contDiffAt_const)

/-- The moved vector depends smoothly on the data where the part across keeps to the branch. -/
lemma contDiffAt_slideVector (hβ : ContDiffAt ℝ n β z) (hdβ : ContDiffAt ℝ n dβ z)
    (hx : ContDiffAt ℝ n x' z) (hP : ContDiffAt ℝ n P z) (hP' : ContDiffAt ℝ n P' z)
    (hw : ContDiffAt ℝ n w z) (hx0 : x' z ≠ 0)
    (hW : residual (x' z) (P' z) (w z) / a ∈ Complex.slitPlane) :
    ContDiffAt ℝ n (fun y => slideVector (β y) (dβ y) q a (x' y) (P y) (P' y) (w y)) z := by
  have h1 : ContDiffAt ℝ n (fun y => 1 - β y) z := contDiffAt_const.sub hβ
  have hq : ContDiffAt ℝ n (fun y => (w y).1 / x' y) z := hw.fst.div hx hx0
  have hV : ContDiffAt ℝ n (fun y => slideVelocity (β y) (dβ y) q (x' y) (P y) (P' y)) z :=
    (h1.smul hP').add ((hdβ.mul hx).smul (contDiffAt_const.sub hP))
  have hR : ContDiffAt ℝ n (fun y => residual (x' y) (P' y) (w y)) z := hw.snd.sub (hq.smul hP')
  have hL : ContDiffAt ℝ n (fun y => Complex.log (residual (x' y) (P' y) (w y) / a)) z :=
    ((Complex.contDiffAt_log hW).restrict_scalars ℝ).comp z
      (f := fun y => residual (x' y) (P' y) (w y) / a) (hR.div_const a)
  exact (h1.mul hw.fst).prodMk (((h1.mul hq).smul hV).add
    ((Complex.contDiff_exp.contDiffAt).comp z
      ((h1.smul (hL.add contDiffAt_const)).add (hβ.smul contDiffAt_const))))

end Smooth

end Canon.Skein
