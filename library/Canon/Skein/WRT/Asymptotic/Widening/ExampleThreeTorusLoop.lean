import Canon.Skein.Module.ThreeManifold
import Canon.Lemmas.Topology.ManifoldGraph.LieGroup
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace ThreeTorusLoop

section Torus

/-- The model `ℝ¹ × ℝ¹` of the torus `T² = S¹ × S¹` has real dimension `2`.
See more: Marché–Santharoubane, Asymptotics of quantum representations of surface groups,
Definition 1.5 (`Σ` a surface; here the torus).

Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
local instance instFactFinrankTorus :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2) :=
  ⟨by rw [Module.finrank_prod, finrank_euclideanSpace_fin]⟩

/-- The orientation of `T² × S¹ = (S¹ × S¹) × S¹` by the left-invariant frame of the Lie group
`S¹ × S¹ × S¹`, on the product model and Mathlib's charts of the circle.
See more: Marché–Santharoubane, Asymptotics of quantum representations of surface groups,
Definition 1.5 (the manifold `Σ × S¹` of the definition, `Σ = T²`, oriented).

Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
def orientation :
    ManifoldOrientation (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) ((Circle × Circle) × Circle) :=
  ManifoldOrientation.ofLieGroup _ _

/-- The family of squares `b(θ, s, u) = (θ e^{is}, e^{iu})` in the torus `S¹ × S¹`: for each `θ`
an embedded square about the loop `γ(θ) = b(θ, ½, ½) = (θ e^{i/2}, e^{i/2})`, a translate of the
loop `θ ↦ (θ, 1)`. The map `b` is not injective (`b(θ, s, u) = b(θ e^{is}, 0, u)`).
See more: Marché–Santharoubane, Asymptotics of quantum representations of surface groups,
Definition 1.5 (the map `b : S¹ × [0, 1]² → Σ`).
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
def band : C(Circle × unitInterval × unitInterval, Circle × Circle) :=
  ⟨fun x => (x.1 * Circle.exp x.2.1, Circle.exp x.2.2), by fun_prop⟩

/-- On `[0, 1]` the map `t ↦ e^{it}` is injective (`1 < 2π`).
See more: Marché–Santharoubane, Asymptotics of quantum representations of surface groups,
Definition 1.5 (the map `b(t, ·)` injective).

Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem exp_unitInterval_injective {a c : unitInterval}
    (h : Circle.exp a = Circle.exp c) : a = c := by
  have h' : Circle.exp ((c : ℝ) - a) = 1 := by rw [Circle.exp_sub, h, div_self']
  obtain ⟨m, hm'⟩ := Circle.exp_eq_one.1 h'
  have hπ := Real.two_le_pi
  have ha := a.2
  have hc := c.2
  have hm0 : m = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hlt
      nlinarith [ha.1, ha.2, hc.1, hc.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      nlinarith [ha.1, ha.2, hc.1, hc.2]
  subst hm0
  exact Subtype.ext (by simp at hm'; linarith)

/-- Each square `b(θ, ·)` is injective.
See more: Marché–Santharoubane, Asymptotics of quantum representations of surface groups,
Definition 1.5 (the map `b(t, ·)` injective).
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem band_injective : ∀ θ, Function.Injective fun y => band (θ, y) := by
  rintro θ ⟨s, u⟩ ⟨s', u'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (exp_unitInterval_injective (mul_left_cancel h1))
    (exp_unitInterval_injective h2)

/-- The map `b` itself is not injective: `b(1, 1, 0) = b(e^{i}, 0, 0)`; only each square
`b(θ, ·)` is.
See more: Marché–Santharoubane, Asymptotics of quantum representations of surface groups,
Definition 1.5 (`b(t, ·)` injective; nothing more is asked).
Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
theorem band_not_injective : ¬ Function.Injective band := by
  intro h
  have e := @h (1, 1, 0) (Circle.exp 1, 0, 0) (by simp [band])
  have e1 := congrArg Prod.fst e
  have h1 : Circle.exp (1 : unitInterval) = Circle.exp (0 : unitInterval) := by
    simpa using e1.symm
  exact one_ne_zero (congrArg Subtype.val (exp_unitInterval_injective h1))

open LaurentPolynomial in
/-- The augmentation of the skein module of `T² × S¹` over `ZMod 3` at `A = -1`: every framed
link `↦ 1`. It is well defined because every Kauffman relation has coefficient sum
`1 - A - A⁻¹ = 3 = 0` and every unknot relation `1 + A² + A⁻² = 3 = 0`. It does not see knotting.
See more: Marché–Santharoubane, Asymptotics of quantum representations of surface groups,
Definition 1.5 (read through a linear form on `K(Σ × S¹)`).

Catalogue: qt-def-colored-closed-graph-of-a-loop-and-its-normalized-trace. -/
def augmentation :
    Kauffman.skeinModule ((Circle × Circle) × Circle) orientation (ZMod 3) (-1) →ₗ[ZMod 3]
      ZMod 3 :=
  Submodule.liftQ _ (Finsupp.linearCombination (ZMod 3) fun _ => (1 : ZMod 3)) <| by
    have h₁ : (1 : ZMod 3) - ((-1 : (ZMod 3)ˣ) : ZMod 3) - ((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) = 0 :=
      by decide
    have h₂ : (1 : ZMod 3) + (((-1 : (ZMod 3)ˣ) : ZMod 3) ^ 2 +
        (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) ^ 2) = 0 := by decide
    rw [Submodule.span_le]
    rintro _ ⟨x, hx | hx, rfl⟩
    · obtain ⟨β, -, L, L₀, L₁, -, -, -, -, -, -, rfl⟩ := hx
      simp [Finsupp.mapRange_sub, Finsupp.mapRange_single, eval₂_T, ← h₁]
    · obtain ⟨β, -, L, L', -, -, rfl⟩ := hx
      simp [Finsupp.mapRange_add, Finsupp.mapRange_single, eval₂_T, ← h₂]

end Torus

end ThreeTorusLoop
