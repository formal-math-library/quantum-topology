/-
Tests for the shear that covers a Dehn twist.
-/
import Canon.Published2.DehnTwist.Shear
import Mathlib.Topology.Instances.Int

/-!
# Tests for the shear of the strip

* The shear covers the Dehn twist of the annulus, and it is the only continuous lift of the twist
  to the strip that fixes a point of the lower edge.
* It commutes with the deck transformations, fixes the lower edge and moves the upper edge by the
  number of turns; so the shear by one turn is not the identity.
* Shears with one angle function compose by adding the numbers of turns, and they are smooth.
-/

namespace Published2.DehnTwist.ShearSanity

open Set
open scoped ContDiff

/-- The covering of the annulus by the strip. -/
noncomputable def cover (p : ℝ × Icc (0 : ℝ) 1) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp (2 * Real.pi * p.1), p.2)

/-- Two points of the strip lie over the same point of the annulus when they have the same height
and their first coordinates differ by an integer. -/
theorem cover_eq_iff (p q : ℝ × Icc (0 : ℝ) 1) :
    cover p = cover q ↔ p.2 = q.2 ∧ ∃ m : ℤ, p.1 = q.1 + m := by
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine ⟨h2, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨m, mul_left_cancel₀ hpi ?_⟩
    rw [hm]
    ring
  · rintro ⟨h, m, hm⟩
    refine Prod.ext ?_ h
    exact Circle.exp_eq_exp.2 ⟨m, by rw [hm]; ring⟩

/-- The shear covers the Dehn twist of the annulus. -/
theorem annulusTwist_cover (f : Profile) (n : ℤ) (p : ℝ × Icc (0 : ℝ) 1) :
    f.annulusTwist n (cover p) = cover ((f.shear n (p.1, p.2)).1, p.2) := by
  refine Prod.ext ?_ rfl
  change Circle.exp (2 * Real.pi * p.1) * Circle.exp (2 * Real.pi * f p.2) ^ n =
    Circle.exp (2 * Real.pi * (p.1 + n * f p.2))
  rw [← Circle.exp_intCast_mul, ← Circle.exp_add]
  ring_nf

/-- The shear is the only continuous lift of the Dehn twist to the strip that fixes a point of the
lower edge. -/
theorem eq_shear_of_lift (f : Profile) (n : ℤ) {G : ℝ × Icc (0 : ℝ) 1 → ℝ × Icc (0 : ℝ) 1}
    (hG : Continuous G) (h : ∀ p, cover (G p) = f.annulusTwist n (cover p)) {x : ℝ}
    (hx : G (x, 0) = (x, 0)) (p : ℝ × Icc (0 : ℝ) 1) :
    ((G p).1, ((G p).2 : ℝ)) = f.shear n (p.1, p.2) := by
  have h1 (q : ℝ × Icc (0 : ℝ) 1) : (G q).2 = q.2 ∧ ∃ m : ℤ, (G q).1 - (q.1 + n * f q.2) = m := by
    have h2 := h q
    rw [annulusTwist_cover, cover_eq_iff] at h2
    obtain ⟨h3, m, hm⟩ := h2
    exact ⟨h3, m, sub_eq_of_eq_add' hm⟩
  choose m hm using fun q => (h1 q).2
  have hc : Continuous m := by
    have hf := f.contDiff.continuous
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have h2 : ((↑) : ℤ → ℝ) ∘ m = fun q => (G q).1 - (q.1 + n * f q.2) :=
      funext fun q => (hm q).symm
    rw [h2]
    fun_prop
  have h0 : (m (x, 0) : ℝ) = 0 := by
    obtain ⟨a, ha, hfa⟩ := f.eq_zero
    rw [← hm, hx]
    simp [hfa 0 ha.le]
  have h2 : m p = m (x, 0) := PreconnectedSpace.constant inferInstance hc
  have h3 := hm p
  rw [h2, h0, sub_eq_zero] at h3
  exact Prod.ext h3 (congrArg Subtype.val (h1 p).1)

/-- The shear commutes with the deck transformations of the strip. -/
theorem shear_add_intCast (f : Profile) (n m : ℤ) (x t : ℝ) :
    f.shear n (x + m, t) = ((f.shear n (x, t)).1 + m, t) :=
  Prod.ext (add_right_comm x (m : ℝ) (n * f t)) rfl

/-- The shear fixes the lower edge and the points below it. -/
theorem shear_of_nonpos (f : Profile) (n : ℤ) (x : ℝ) {t : ℝ} (ht : t ≤ 0) :
    f.shear n (x, t) = (x, t) := by
  obtain ⟨a, ha, hfa⟩ := f.eq_zero
  refine Prod.ext ?_ rfl
  change x + n * f t = x
  rw [hfa t (ht.trans ha.le), mul_zero, add_zero]

/-- The shear moves the upper edge and the points above it by the number of turns. -/
theorem shear_of_one_le (f : Profile) (n : ℤ) (x : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    f.shear n (x, t) = (x + n, t) := by
  obtain ⟨b, hb, hfb⟩ := f.eq_one
  refine Prod.ext ?_ rfl
  change x + n * f t = x + n
  rw [hfb t (hb.le.trans ht), mul_one]

/-- Shears with one angle function compose by adding the numbers of turns. -/
theorem shear_add (f : Profile) (m n : ℤ) : f.shear (m + n) = f.shear m * f.shear n := by
  refine Homeomorph.ext fun p => Prod.ext ?_ rfl
  change p.1 + (m + n : ℤ) * f p.2 = p.1 + n * f p.2 + m * f p.2
  push_cast
  ring

/-- The shear is smooth. -/
theorem contDiff_shear (f : Profile) (n : ℤ) : ContDiff ℝ ∞ (f.shear n) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.2 := f.contDiff.comp contDiff_snd
  exact (contDiff_fst.add (contDiff_const.mul h)).prodMk contDiff_snd

end Published2.DehnTwist.ShearSanity
