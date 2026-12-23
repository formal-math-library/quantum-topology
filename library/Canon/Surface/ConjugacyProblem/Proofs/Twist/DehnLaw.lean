/-
The law of twists along a multicurve for the twist of classes.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Defs
import Canon.Surface.ConjugacyProblem.Proofs.Twist.DehnShift

/-!
# The law of twists along a multicurve

Twists along disjoint bands about a multicurve give an automorphism which fixes the classes that
miss the multicurve and shifts the twist against each of its classes by the given number up to a
constant.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.exists_twist`: the law.
-/

noncomputable section

open Set Function Filter Topology Canon Surface
open scoped Manifold ContDiff Pointwise
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy.MarkedSurface

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier}

/-- **The law of twists along a multicurve.** -/
theorem exists_twist (hp : IsCoveringMap p) (hps : Surjective p) {F₀ C : Finset M.Curve}
    (hC : (M.curveData F₀).IsMulti C) (s : M.Curve → ℤ) :
    ∃ φ : MulAut (SurfaceGroup G), (∀ x, (∀ c ∈ C, M.inter c x = 0) → φ • x = x) ∧
      ∀ c ∈ C, ∀ x y, M.inter c x ≠ 0 → M.inter c y ≠ 0 →
        (twist p hp hps c (φ • x) y - (twist p hp hps c x y - s c)).natAbs ≤ 18 := by
  classical
  -- only the classes which some class meets have a frame
  set C' := C.filter fun c => ∃ x, M.inter c x ≠ 0
  have hspec : ∀ c : C', M.Carries (frame p hp hps c.1).1.curve c.1.1 ∧
      Crosses (frame p hp hps c.1).1.range (frame p hp hps c.1).2 := fun c =>
    frame_spec hp hps (Finset.mem_filter.1 c.2).2.choose_spec
  obtain ⟨φ, hfix, hshift⟩ := M.exists_twist_shift hp hps
    (F₀ := F₀) (C := C') (fun a ha b hb => hC a (Finset.mem_filter.1 ha).1 b
      (Finset.mem_filter.1 hb).1) s (fun c => (frame p hp hps c.1).1) (fun c => (hspec c).1)
    (fun c => (frame p hp hps c.1).2) fun c => (hspec c).2.1
  refine ⟨φ, fun x hx => hfix x fun c hc => hx c (Finset.mem_filter.1 hc).1,
    fun c hc x y hx hy => ?_⟩
  have hc' : c ∈ C' := Finset.mem_filter.2 ⟨hc, x, hx⟩
  obtain ⟨X, Y, g, hr⟩ := exists_isReading hp hps hx hy
  have h₂ := natAbs_lineTwist_sub_twist_le hp hps hx hr
  obtain ⟨hX, hY, hXc, hYc, hg, hgs⟩ := hr
  obtain ⟨X', hX', hX'c, hX's⟩ := hshift ⟨c, hc'⟩ x X hX hXc
  have hx' : M.inter c (φ • x) ≠ 0 := by
    rw [← hfix c fun c' hc' => hC c' (Finset.mem_filter.1 hc').1 c hc, M.inter_smul]
    exact hx
  have h₁ := natAbs_lineTwist_sub_twist_le hp hps hx'
    (show IsReading hp hps c (φ • x) y X' Y g from ⟨hX', hY, hX'c, hYc, hg, hgs⟩)
  have h₃ := hX's y Y hY g hg (by rcases hg with rfl | rfl; exacts [hYc, hYc.inv]) hgs
  dsimp only at h₃
  omega

end NormalSurfaces.Conjugacy.MarkedSurface

end
