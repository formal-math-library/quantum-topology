import Canon.Topology.ThreeManifold.TuraevViro.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog


noncomputable section

open Set Topology Real
open scoped Manifold

/-- The Dehn filling of a space `S` along the parametrised tori `b i`: a solid torus `S¹ × D²` is
attached for each `i` by sending its boundary point `(z, u)` to `b i (z, u)`, so that the curve
`u ↦ b i (z, u)` bounds a meridian disc in the result. For a 3-manifold `S` and injective `b i`
onto disjoint boundary components this is the filling along the slopes of these curves.

See more: purcell-hyperbolic-knot-theory p.119
See more: detcherry-kalfagianni-gromov-norm p.17
Convention: several tori are filled at once, with `ι` indexing them; the maps `b i` are any continuous maps, and where they are not injective onto disjoint boundary components the value is the quotient space, with no manifold claimed. -/
def DehnFilling {S ι : Type*} [TopologicalSpace S] (b : ι → C(Circle × Circle, S)) : Type _ :=
  Quot fun x y : S ⊕ Σ _ : ι, Circle × Metric.closedBall (0 : ℂ) 1 =>
    ∃ (i : ι) (z u : Circle), x = .inr ⟨i, z, ⟨u, by
      simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]⟩⟩ ∧
      y = .inl (b i (z, u))

instance {S ι : Type*} [TopologicalSpace S] (b : ι → C(Circle × Circle, S)) :
    TopologicalSpace (DehnFilling b) :=
  inferInstanceAs (TopologicalSpace (Quot _))

namespace DehnFilling

variable {S ι : Type*} [TopologicalSpace S] (b : ι → C(Circle × Circle, S))

/-- The class of a point of `S` in the filling. -/
def ofSpace (s : S) : DehnFilling b :=
  Quot.mk _ (.inl s)

/-- The class of a point of the `i`-th solid torus `S¹ × D²` in the filling. -/
def ofSolidTorus (i : ι) (p : Circle × Metric.closedBall (0 : ℂ) 1) : DehnFilling b :=
  Quot.mk _ (.inr ⟨i, p⟩)

end DehnFilling

def TwistedIBundleKleinBottle : Type :=
  Quot fun p q : unitInterval × UnitAddCircle × Icc (-1 : ℝ) 1 =>
    (p.1 : ℝ) = 1 ∧ (q.1 : ℝ) = 0 ∧ q.2.1 = -p.2.1 ∧ (q.2.2 : ℝ) = -p.2.2

instance : TopologicalSpace TwistedIBundleKleinBottle :=
  inferInstanceAs (TopologicalSpace (Quot _))

end
