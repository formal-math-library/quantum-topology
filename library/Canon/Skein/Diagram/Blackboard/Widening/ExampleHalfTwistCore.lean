import Canon.Skein.Diagram.Blackboard
import Canon.Topology.Knot.ColoredJones.KauffmanBracket.SolidTorusOrientation

noncomputable section

open Set unitInterval Real
open scoped Manifold

namespace HalfTwistCoreExample

/-- The flat thickening `(t, s, u) ↦ (e^{it}, s - ½, u - ½)` of the core of the solid torus. -/
def flatCoreMap : C(ℝ × I × I, SolidTorus) :=
  ⟨fun p => (Circle.exp p.1, (p.2.1 : ℝ) - 1 / 2, (p.2.2 : ℝ) - 1 / 2), by fun_prop⟩

/-- The shrinking isotopy `(τ, x, y, z) ↦ (e^{ix/4}, (1 - 3τ/4) y, (1 - 3τ/4) z)`: from
`SolidTorus.chart` at `τ = 0` to the flat core read through the band's chart at `τ = 1`. -/
def shrink : C(I × SkeinCube, SolidTorus) :=
  ⟨fun q => (Circle.exp (q.2.1.1 / 4), (1 - 3 / 4 * (q.1 : ℝ)) * q.2.1.2.1,
    (1 - 3 / 4 * (q.1 : ℝ)) * q.2.1.2.2), by fun_prop⟩

/-- The embedding `(x, y, z) ↦ (e^{ix/2}, 2c y, 2c z)`, `c = 1 - 3τ/4`, of the cube, whose
restriction to the half-size cube is the stage `τ` of `shrink`. -/
def stage (τ : I) : C(SkeinCube, SolidTorus) :=
  ⟨fun p => (Circle.exp (p.1.1 / 2), 2 * (1 - 3 / 4 * (τ : ℝ)) * p.1.2.1,
    2 * (1 - 3 / 4 * (τ : ℝ)) * p.1.2.2), by fun_prop⟩

/-- Each `stage τ` is an embedding of the cube: it is injective (`x / 2 ∈ [-½, ½]`, and
`2c > 0`), and the cube is compact. -/
theorem stage_isEmbedding (τ : I) : Topology.IsEmbedding (stage τ) := by
  refine ((stage τ).continuous.isClosedEmbedding ?_).isEmbedding
  intro p q h
  simp only [stage, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hc : 0 < 2 * (1 - 3 / 4 * (τ : ℝ)) := by linarith [τ.2.2]
  obtain ⟨⟨hp1, -, -⟩, hp4, -, -⟩ := p.2
  obtain ⟨⟨hq1, -, -⟩, hq4, -, -⟩ := q.2
  simp only [Prod.fst_neg, Prod.fst_one] at hp1 hp4 hq1 hq4
  have hx : p.1.1 / 2 = q.1.1 / 2 :=
    Circle.exp_injOn_Icc (a := -(1 / 2)) (b := 1 / 2) (by linarith [Real.two_le_pi])
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  exact Subtype.ext (Prod.ext (by linarith)
    (Prod.ext (mul_left_cancel₀ hc.ne' h2) (mul_left_cancel₀ hc.ne' h3)))

/-- Every stage of `shrink` is a tame ball: the half-size restriction of `stage τ`. -/
theorem shrink_isTameBall (τ : I) : IsTameBall SolidTorus (shrink.curry τ) := by
  refine ⟨stage τ, stage_isEmbedding τ, ContinuousMap.ext fun p => ?_⟩
  show (Circle.exp (p.1.1 / 4), (1 - 3 / 4 * (τ : ℝ)) * p.1.2.1,
      (1 - 3 / 4 * (τ : ℝ)) * p.1.2.2) =
    (Circle.exp (((1 / 2 : ℝ) • p.1).1 / 2), 2 * (1 - 3 / 4 * (τ : ℝ)) * ((1 / 2 : ℝ) • p.1).2.1,
      2 * (1 - 3 / 4 * (τ : ℝ)) * ((1 / 2 : ℝ) • p.1).2.2)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact Prod.ext (congrArg Circle.exp (by ring)) (Prod.ext (by ring) (by ring))

/-- The flat core is positively oriented: its thickening read through the standard chart of the
band is joined through tame balls (`shrink`) to the oriented cube chart `SolidTorus.chart`. -/
theorem flatCore_mem_isotopicBalls :
    (flatCoreMap.comp ⟨fun p => (p.1.1 / 4, (SkeinCube.annulusChart p).2), by fun_prop⟩) ∈
      isotopicBalls SolidTorus SolidTorus.chart := by
  refine ⟨shrink, shrink_isTameBall, fun x => ?_, fun x => ?_⟩
  · show (Circle.exp (x.1.1 / 4), (1 - 3 / 4 * ((0 : I) : ℝ)) * x.1.2.1,
        (1 - 3 / 4 * ((0 : I) : ℝ)) * x.1.2.2) = (Circle.exp (x.1.1 / 4), x.1.2.1, x.1.2.2)
    simp only [Icc.coe_zero, mul_zero, sub_zero, one_mul]
  · show (Circle.exp (x.1.1 / 4), (1 - 3 / 4 * ((1 : I) : ℝ)) * x.1.2.1,
        (1 - 3 / 4 * ((1 : I) : ℝ)) * x.1.2.2) =
      (Circle.exp (x.1.1 / 4), (2 + x.1.2.1) / 4 - 1 / 2, (2 + x.1.2.2) / 4 - 1 / 2)
    simp only [Icc.coe_one]
    exact Prod.ext rfl (Prod.ext (by ring) (by ring))

end HalfTwistCoreExample
