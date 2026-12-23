/-
Systems of disjoint solid tori in a 3-manifold and the link formed by their cores.
-/
import Canon.Knot.Tube

/-!
# Disjoint solid tori and their cores

A system of disjoint solid tori in a 3-manifold is given by maps `ν i : ℝ × ℂ → M`, periodic in the
first variable, which parametrize the tori: the point `ν i (t, w)` lies over the angle `t` of the
core, and `w` is the coordinate of the meridian disc.  Such maps are a tubular neighbourhood of the
link formed by the cores of the tori.

## Main definitions

* `Published2.SurgeryTori.IsSolidTori`: maps that parametrize disjoint solid tori.
* `Published2.SurgeryTori.coreLink`: the link formed by the cores of the solid tori.
-/

open scoped Manifold ContDiff

namespace Published2.SurgeryTori

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The maps `ν i` **parametrize disjoint solid tori** in the 3-manifold `M`: they are a tubular
neighbourhood of some link.

See more: standard textbooks
Convention: the solid torus `S¹ × D²` is the part `‖w‖ ≤ 1` of `S¹ × ℂ`, all of which is embedded; the circle `S¹` is `ℝ` modulo `2π`. -/
def IsSolidTori (ν : Fin n → ℝ × ℂ → M) : Prop :=
  ∃ (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L), T.toFun = ν

/-- The **link formed by the cores** of the disjoint solid tori parametrized by `ν`: its `i`-th
component is the curve `t ↦ ν i (t, 0)`.  For the solid tori of a surgery on `ℝ³` this is the
surgery link.

See more: standard textbooks -/
def coreLink {ν : Fin n → ℝ × ℂ → M} (hν : IsSolidTori ν) : Knot.Link (𝓡 3) M n :=
  have h : ∃ L : Knot.Link (𝓡 3) M n, ∀ i, L i = fun t => ν i (t, 0) := by
    obtain ⟨L, T, rfl⟩ := hν
    exact ⟨L, fun i => funext fun t => (T.core i t).symm⟩
  { isManifold := h.elim fun L _ => L.isManifold
    t2Space := h.elim fun L _ => L.t2Space
    toFun := fun i t => ν i (t, 0)
    contMDiff' := fun i => h.elim fun L e => e i ▸ L.contMDiff i
    periodic' := fun i => h.elim fun L e => e i ▸ L.periodic i
    mfderiv_ne_zero' := fun i => h.elim fun L e => e i ▸ L.mfderiv_ne_zero i
    injective' := fun i j s t hst => h.elim fun L e =>
      L.injective (((congrFun (e i) s).trans hst).trans (congrFun (e j) t).symm) }

end Published2.SurgeryTori
