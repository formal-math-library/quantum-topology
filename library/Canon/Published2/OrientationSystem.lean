/-
Change of a coherent system of orientations by signs at the intersection points.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Rescaling a coherent system of orientations

Two coherent systems of orientations are equivalent when they agree over all periodic classes of
disks.  They then differ by a sign `σ(x)` at every intersection point `x`, and the map
`x ↦ σ(x) x` is an isomorphism of their chain complexes.  This file gives the other direction: the
system obtained from a given one by changing the orientation over every class of disks from `x`
to `y` by the sign `σ(x) σ(y)`.

## Main definitions

* `Published2.OrientationSystem.rescale σ o`: the system `o` changed by the signs `σ`.
-/

open HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.OrientationSystem

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X}

/-- The coherent system of orientations obtained from the system `o` by the signs `σ(x) = ± 1` of
the intersection points: over a class of disks from `x` to `y` its section of the determinant line
is that of `o` times `σ(x) σ(y)`.  Signs at the points are compatible with gluing because the sign
of the middle point occurs twice.  Over a class from a point to itself nothing changes, so the new
system is equivalent to `o`.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.41
Convention: the source compares two equivalent systems over the classes out of one base point, where `σ` is `1`; by gluing the ratio over a class from `x` to `y` is then `σ(x) σ(y)`, the rule taken here for any signs `σ` on all intersection points. -/
def rescale (σ : ↥(Tα ∩ Tβ) → ℤˣ) (o : CoherentOrientation 𝒥 Tα Tβ) :
    CoherentOrientation 𝒥 Tα Tβ where
  sign x y φ J r b := σ x * σ y * o.sign φ J r b
  sign_eq_one_or x y φ J r b hJ hr hb := by
    rcases o.sign_eq_one_or φ J r b hJ hr hb with h | h <;>
    rcases Int.units_eq_one_or (σ x) with hx | hx <;>
    rcases Int.units_eq_one_or (σ y) with hy | hy <;> simp [h, hx, hy]
  sign_mul_relSign x y φ J r b b' hJ hr hb hb' := by
    rw [o.sign_mul_relSign φ J r b b' hJ hr hb hb', ← mul_assoc]
  sign_transport x y φ J r b b' s hJ hc hf hb hb' ht := by
    rw [o.sign_transport φ J r b b' s hJ hc hf hb hb' ht, mul_left_comm]
  sign_reframe x y φ J r q b hJ hr hq hm ho hb := by
    rw [o.sign_reframe φ J r q b hJ hr hq hm ho hb]
  sign_glue x y z φ φ' J r r' b b' R hJ hr hr' hs hs' hf hb hb' := by
    obtain ⟨T₀, hT₀⟩ := o.sign_glue φ φ' J r r' b b' R hJ hr hr' hs hs' hf hb hb'
    refine ⟨T₀, fun T hT ψ hψ => ?_⟩
    rw [hT₀ T hT ψ hψ]
    rcases Int.units_eq_one_or (σ y) with hy | hy <;>
      simp only [StripRep.gluingSign, hy] <;> split_ifs <;> push_cast <;> ring
  sign_sphereSum x y φ φ' J r r' b n M p v Q hJ hr hr' hs hQ hb hb' := by
    rw [o.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' hs hQ hb hb']

end Published2.OrientationSystem
