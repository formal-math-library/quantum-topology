/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.BraidRep.Homological.Bigelow
import Canon.Lemmas.Braid.Homological.Conf.SlotTranslates
import Canon.Published3.Braid.LawrenceCover

/-!
# The rays below the punctures in Lawrence's covering spaces

Take `k` of the `m` standard punctures of the disc and the vertical rays that run from them down to
the boundary.  The tuples with one point on each of these rays form a `k`-dimensional closed
submanifold of the space of `k`-tuples, and a lift of it to the covering space has an intersection
pairing with the homology of degree `k`.  These functionals are dual to the classes that span the
homological representations of Lawrence and Bigelow, and they determine how a class changes under a
braid.

## Main definitions

* `Published3.LawrenceCover.rayPairing J`: the pairing, with values in `ℤ[q^±1, t^±1]`.
* `Published3.LawrenceCover.rayFunctional u S`: the pairing at `q = u`, `t = -u⁻¹`.
-/

namespace Published3.LawrenceCover

open Set Metric Function Braid AlgebraicTopology

noncomputable section

variable {m k : ℕ}

/-- The open strip below the puncture number `j`, in the lower half plane. -/
def strip (j : Fin m) : Set ℂ :=
  {z | |z.re - standardCoord m j| < 1 / ((m : ℝ) + 1) ∧ z.im < 0}

/-- The strips are open. -/
theorem isOpen_strip (j : Fin m) : IsOpen (strip j) := by
  have h : Continuous fun z : ℂ => |z.re - standardCoord m j| := by fun_prop
  exact (isOpen_lt h continuous_const).inter (isOpen_lt Complex.continuous_im continuous_const)

/-- The strips below different punctures are disjoint, and the one further to the right has the
greater real parts. -/
theorem re_lt_re_of_mem_strip {i j : Fin m} (h : i < j) {z w : ℂ} (hz : z ∈ strip i)
    (hw : w ∈ strip j) : z.re < w.re := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hij : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
  have h1 : standardCoord m i + 2 / ((m : ℝ) + 1) ≤ standardCoord m j := by
    rw [standardCoord, standardCoord, ← add_div, div_le_div_iff_of_pos_right hm]
    linarith
  have h2 := (abs_lt.1 hz.1).2
  have h3 := (abs_lt.1 hw.1).1
  have h4 : 2 / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by ring
  linarith

/-- The standard punctures are real. -/
theorem im_eq_zero_of_mem {p : ball (0 : ℂ) 1} (hp : p ∈ standardPunctures m) : (p : ℂ).im = 0 := by
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 (mem_image_of_mem _ hp)
  rw [← hj, Complex.ofReal_im]

/-- The rays from the punctures number `J 0 < ⋯ < J (k - 1)` down to the boundary, each as the zero
set of the real part, taken from the puncture, in the strip below the puncture; with the principal
logarithms of the differences `z - p` with the punctures and of the differences `w - z` of a point
and one further to the left. -/
def rays (J : Fin k ↪o Fin m) : Config.PlanarSlots (standardPunctures m) k where
  region i := strip (J i)
  isOpen_region i := isOpen_strip (J i)
  disjoint_region := (pairwise_disjoint_on _).2 fun i j h => Set.disjoint_left.2 fun z hz hz' =>
    (re_lt_re_of_mem_strip (J.strictMono h) hz hz').false
  height i z := z.re - standardCoord m (J i)
  continuousOn_height i := by fun_prop
  isClosed_zero i := by
    have hc : Continuous fun z : UnmarkedPoint (standardPunctures m) => (z.1 : ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h : {z : UnmarkedPoint (standardPunctures m) | (z.1 : ℂ) ∈ strip (J i) ∧
        (z.1 : ℂ).re - standardCoord m (J i) = 0} =
        {z | (z.1 : ℂ).re = standardCoord m (J i) ∧ (z.1 : ℂ).im ≤ 0} := by
      refine Set.ext fun z => ⟨fun hz => ⟨sub_eq_zero.1 hz.2, hz.1.2.le⟩, fun hz => ?_⟩
      have hz0 := sub_eq_zero.2 hz.1
      refine ⟨⟨by rw [hz0, abs_zero]; positivity, hz.2.lt_of_ne fun h0 => z.2 ?_⟩, hz0⟩
      exact mem_punctures_standardPunctures.2 ⟨J i, Complex.ext hz.1.symm h0.symm⟩
    rw [h]
    exact (isClosed_eq (Complex.continuous_re.comp hc) continuous_const).inter
      (isClosed_le (Complex.continuous_im.comp hc) continuous_const)
  prodLog _ z := ∑ p ∈ standardPunctures m, Complex.log (z - p)
  continuousOn_prodLog i := continuousOn_finsetSum _ fun p hp =>
    ContinuousOn.clog (by fun_prop) fun z hz => Complex.mem_slitPlane_iff.2 (Or.inr (by
      rw [Complex.sub_im, im_eq_zero_of_mem hp, sub_zero]
      exact hz.1.2.ne))
  exp_prodLog i z hz hz' := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun p hp =>
      Complex.exp_log (sub_ne_zero.2 fun e => hz' ⟨p, hp, e.symm⟩)
  sepLog _ _ z w := 2 * Complex.log (w - z)
  continuousOn_sepLog i j h := (ContinuousOn.clog (by fun_prop) fun q hq =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by
      rw [Complex.sub_re, sub_pos]
      exact re_lt_re_of_mem_strip (J.strictMono h) hq.1 hq.2))).const_mul 2
  exp_sepLog i j h z hz w hw := by
    have hne : w - z ≠ 0 := sub_ne_zero.2 fun e =>
      (re_lt_re_of_mem_strip (J.strictMono h) hz hw).ne (congrArg Complex.re e).symm
    rw [two_mul, Complex.exp_add, Complex.exp_log hne]
    ring

/-- The functional `⟨R̃, ·⟩` on the homology of degree `k` of the covering space, the pairing with
a lift `R̃` of the product `R` of the rays that run from the punctures number `J 0 < ⋯ < J (k - 1)`
straight down to the boundary: a class `y` goes to `∑_g (g R̃, y) g` in `ℤ[q^±1, t^±1]`, the sum
over the covering transformations `g = q^a t^b` of the intersection numbers of `y` with the
translates of `R̃`.  The functional is an element of the cohomology of degree `k`.

See more: bigelow-homological-definition-jones p.4
See more: bigelow-homological-definition-jones p.7
Convention: `R` has a boundary but is closed among the tuples, punctures removed: it pairs with closed manifolds; `R̃` lifts by principal logarithms of differences with punctures and with points to the left; orientations of `Braid.PlatDisc.standardBallPairing`, rays run down; `q`, `t` are `![1, 0]`, `![0, 1]`. -/
def rayPairing (J : Fin k ↪o Fin m) :
    (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k →ₗ[ℤ]
      MonoidAlgebra ℤ (Multiplicative (Fin 2 → ℤ)) :=
  (rays J).toSlotData.chart.pairing ℤ (PlatDisc.orientationFunctional k)
    (rays J).toSlotData.translatesLocallyFinite

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The value of the monomial `q^a t^b` at `q = u` and `t = -u⁻¹`. -/
def monomialValue : Multiplicative (Fin 2 → ℤ) →* R where
  toFun a := ((u ^ a.toAdd 0 * (-u⁻¹) ^ a.toAdd 1 : Rˣ) : R)
  map_one' := by simp
  map_mul' a b := by
    rw [← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    rfl

/-- The pairing of a class of degree `k` with the product of the rays from the punctures of a
`k`-element set `S` down to the boundary, specialised at `q = u` and `t = -u⁻¹`, the specialisation
that gives the Jones polynomial.

See more: bigelow-homological-definition-jones p.5
See more: bigelow-homological-definition-jones p.7
Convention: `u` is a unit of any commutative ring; the functional is `0` for a set of another size than `k`. -/
def rayFunctional (S : Finset (Fin m)) :
    (singularChainComplexB ℤ (LawrenceCover (standardPunctures m) k)).homology k →ₗ[ℤ] R :=
  if h : S.card = k then
    (MonoidAlgebra.lift ℤ R _ (monomialValue u)).toLinearMap ∘ₗ rayPairing (S.orderEmbOfFin h)
  else 0

end

end Published3.LawrenceCover
