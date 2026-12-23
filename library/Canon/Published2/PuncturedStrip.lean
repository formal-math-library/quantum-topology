import Canon.FloerAnalysis.SobolevStrip
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Sobolev sections on a strip with boundary punctures

The strip `[0, 1] × ℝ` without finitely many boundary points has an end at each of them.  Sobolev
spaces on the punctured strip are taken for a metric that makes these ends half-infinite strips, and
for a weight that grows or decays exponentially in the ends.

## Main definitions

* `Published2.PuncturedStrip.domain P₀ P₁`: the strip without boundary punctures.
* `Published2.PuncturedStrip.HasStripLikeEnds P₀ P₁ ρ`: the metric `ρ² (ds² + dt²)` has strip-like
  ends.
* `Published2.PuncturedStrip.ExponentialWeight P₀ P₁`: the exponential weights.
* `Published2.PuncturedStrip.area P₀ P₁ ρ`: the area of this metric.
* `Published2.PuncturedStrip.sections hρ σ F₀ F₁ p`: the sections of class `W^{1,p}` with a weight
  `e^σ` and given boundary conditions.
-/

open scoped ContDiff ENNReal Real Topology
open FloerAnalysis Filter MeasureTheory Set

noncomputable section

namespace Published2.PuncturedStrip

/-- The **strip with boundary punctures**: the closed strip `[0, 1] × ℝ`, in the coordinates
`(s, t)`, without finitely many points of its boundary, the points `(0, t)` with `t` in `P₀` and the
points `(1, t)` with `t` in `P₁`.

See more: standard textbooks -/
def domain (P₀ P₁ : Finset ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 1 ×ˢ univ) \ ({0} ×ˢ ↑P₀ ∪ {1} ×ˢ ↑P₁)

/-- The conformal metric `ρ² (ds² + dt²)` on the strip with boundary punctures has **strip-like
ends**.  Near each puncture `ζ` there is a holomorphic coordinate `w`, with `w = 0` at `ζ` and with
real values on the boundary, for which the metric is `|dw|² / (π |w|)²`: the function `π⁻¹ log w`
takes the end to a half-infinite strip of width one with its flat metric.  Far up and far down the
metric is the flat one of the strip itself.

Original citation: Seidel, Fukaya categories and Picard-Lefschetz theory.
See more: standard notion (Auroux, A beginner's introduction to Fukaya categories, arXiv:1301.7056, Section
2.1) -/
structure HasStripLikeEnds (P₀ P₁ : Finset ℝ) (ρ : ℝ × ℝ → ℝ) : Prop where
  /-- The metric is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ ρ (domain P₀ P₁)
  /-- The metric is positive definite. -/
  pos : ∀ x ∈ domain P₀ P₁, 0 < ρ x
  /-- The end at a puncture. -/
  exists_coordinate : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ (P₁ : Set ℝ) →
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w ζ ∧ w ζ = 0 ∧ deriv w ζ ≠ 0 ∧ ∀ᶠ z in 𝓝 ζ,
      (z.re = ζ.re → (w z).im = 0) ∧
      ((z.re, z.im) ∈ domain P₀ P₁ → ρ (z.re, z.im) = ‖deriv w z‖ / (π * ‖w z‖))
  /-- The two ends of the strip itself. -/
  eventually_eq_one : ∀ᶠ x in cocompact (ℝ × ℝ), x ∈ domain P₀ P₁ → ρ x = 1

/-- An **exponential weight** `e^σ` on the strip with boundary punctures.  The function `σ` is
smooth, and in each end it is `δ |τ|`, where `τ` is the coordinate along the half-infinite strip and
the real number `δ` depends on the end.  At a puncture `|τ| = -π⁻¹ log |w|` for a holomorphic
coordinate `w` with `w = 0` at the puncture and with real values on the boundary; far up and far
down `τ = t`.

See more: eens-knot-contact-homology p.94 ; ozsvath-szabo-holomorphic-disks p.21 -/
@[ext]
structure ExponentialWeight (P₀ P₁ : Finset ℝ) where
  /-- The logarithm of the weight. -/
  toFun : ℝ × ℝ → ℝ
  /-- The weight is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (domain P₀ P₁)
  /-- The end at a puncture. -/
  exists_coordinate : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ (P₁ : Set ℝ) →
    ∃ (δ : ℝ) (w : ℂ → ℂ), AnalyticAt ℂ w ζ ∧ w ζ = 0 ∧ deriv w ζ ≠ 0 ∧ ∀ᶠ z in 𝓝 ζ,
      (z.re = ζ.re → (w z).im = 0) ∧
      ((z.re, z.im) ∈ domain P₀ P₁ → toFun (z.re, z.im) = δ * (-Real.log ‖w z‖ / π))
  /-- The end far up. -/
  exists_top : ∃ δ : ℝ, ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1, toFun (s, t) = δ * |t|
  /-- The end far down. -/
  exists_bot : ∃ δ : ℝ, ∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1, toFun (s, t) = δ * |t|

variable {P₀ P₁ : Finset ℝ} {ρ : ℝ × ℝ → ℝ}

instance : CoeFun (ExponentialWeight P₀ P₁) fun _ => ℝ × ℝ → ℝ := ⟨ExponentialWeight.toFun⟩

/-- The weight that is constantly one. -/
instance : Zero (ExponentialWeight P₀ P₁) where
  zero :=
    { toFun := 0
      contDiffOn := contDiffOn_const
      exists_coordinate ζ hζ := ⟨0, fun z => -Complex.I * (z - ζ), by fun_prop, by simp, by simp,
        .of_forall fun z => ⟨fun h => by simp [h], fun _ => by simp⟩⟩
      exists_top := ⟨0, by simp⟩
      exists_bot := ⟨0, by simp⟩ }

/-- The **area** of the metric `ρ² (ds² + dt²)` on the strip with boundary punctures.

See more: standard textbooks -/
def area (P₀ P₁ : Finset ℝ) (ρ : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (domain P₀ P₁)).withDensity fun x => ENNReal.ofReal (ρ x ^ 2)

private theorem HasStripLikeEnds.ae_of_area (hρ : HasStripLikeEnds P₀ P₁ ρ) {q : ℝ × ℝ → Prop}
    (h : ∀ᵐ x ∂area P₀ P₁ ρ, q x) : ∀ᵐ x ∂volume.restrict (domain P₀ P₁), q x := by
  have hm : MeasurableSet (domain P₀ P₁) :=
    (measurableSet_Icc.prod .univ).diff (((measurableSet_singleton _).prod P₀.measurableSet).union
      ((measurableSet_singleton _).prod P₁.measurableSet))
  refine (withDensity_absolutelyContinuous'
    ((hρ.contDiffOn.continuousOn.aemeasurable hm).pow_const 2).ennreal_ofReal ?_).ae_le h
  filter_upwards [ae_restrict_mem hm] with x hx
  exact (ENNReal.ofReal_pos.2 (pow_pos (hρ.pos x hx) 2)).ne'

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The space of the **sections of class** `W^{1,p}` on the strip with boundary punctures, with an
exponential weight `e^σ`, with values in `V` and with the boundary conditions `u (0, t) ∈ F₀ t` and
`u (1, t) ∈ F₁ t` off the punctures.  The norm is the one of `L^p` for the metric `ρ² (ds² + dt²)`
with strip-like ends, applied to the products of the weight with the section `u` and with its weak
derivatives in the directions of the orthonormal frame `ρ⁻¹ ∂_s`, `ρ⁻¹ ∂_t`.  An element consists of
these three products.

See more: standard ; eens-knot-contact-homology p.94 ; ozsvath-szabo-holomorphic-disks p.21
Convention: the boundary conditions are those of a continuous representative, which exists for `p > 2`. -/
def sections (hρ : HasStripLikeEnds P₀ P₁ ρ) (σ : ExponentialWeight P₀ P₁)
    (F₀ F₁ : ℝ → Submodule ℝ V) (p : ℝ≥0∞) : Submodule ℝ (Lp (V × V × V) p (area P₀ P₁ ρ)) where
  carrier := {ξ | ∃ u u₀ u₁ : ℝ × ℝ → V, ContinuousOn u (domain P₀ P₁) ∧
    HasWeakPartial (domain P₀ P₁) (1, 0) u u₀ ∧ HasWeakPartial (domain P₀ P₁) (0, 1) u u₁ ∧
    (∀ᵐ x ∂volume.restrict (domain P₀ P₁),
      ξ x = Real.exp (σ x) • (u x, (ρ x)⁻¹ • u₀ x, (ρ x)⁻¹ • u₁ x)) ∧
    (∀ t ∉ P₀, u (0, t) ∈ F₀ t) ∧ ∀ t ∉ P₁, u (1, t) ∈ F₁ t}
  add_mem' := by
    rintro ξ η ⟨u, u₀, u₁, hu, h₀, h₁, h, hb⟩ ⟨v, v₀, v₁, hv, k₀, k₁, k, hb'⟩
    refine ⟨u + v, u₀ + v₀, u₁ + v₁, hu.add hv, h₀.add k₀, h₁.add k₁, ?_,
      fun t ht => add_mem (hb.1 t ht) (hb'.1 t ht), fun t ht => add_mem (hb.2 t ht) (hb'.2 t ht)⟩
    filter_upwards [hρ.ae_of_area (Lp.coeFn_add ξ η), h, k] with x hx h k
    rw [hx, Pi.add_apply, h, k]
    simp
  zero_mem' := by
    refine ⟨0, 0, 0, continuousOn_const, hasWeakPartial_zero _ _, hasWeakPartial_zero _ _, ?_,
      fun t _ => zero_mem _, fun t _ => zero_mem _⟩
    filter_upwards [hρ.ae_of_area (Lp.coeFn_zero (V × V × V) p (area P₀ P₁ ρ))] with x hx
    rw [hx]
    simp [← Prod.zero_eq_mk]
  smul_mem' := by
    rintro c ξ ⟨u, u₀, u₁, hu, h₀, h₁, h, hb⟩
    refine ⟨c • u, c • u₀, c • u₁, hu.const_smul c, h₀.const_smul c, h₁.const_smul c, ?_,
      fun t ht => Submodule.smul_mem _ c (hb.1 t ht),
      fun t ht => Submodule.smul_mem _ c (hb.2 t ht)⟩
    filter_upwards [hρ.ae_of_area (Lp.coeFn_smul c ξ), h] with x hx h
    rw [hx, Pi.smul_apply, h]
    simp [smul_comm c]

end Published2.PuncturedStrip
