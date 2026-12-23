import Canon.Published3.Triangulation.Double
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Folding the double of a triangulation

The double of a space that tetrahedra with some free faces triangulate contains two copies of that
space, and it can be folded together onto the space.

## Main definitions

* `Published3.doubleFold G`: the map of the double onto the space of `G` that folds it together.
* `Published3.doubleInclusion G i`: the inclusion of the space of `G` as the copy `i` of the double.
-/

namespace Published3

variable {n : ℕ} (G : PartialGluing n)

/-- The **folding map** of the double of `G` onto the space of `G`: it takes both copies of a
tetrahedron to that tetrahedron by the identity.

See more: standard textbooks -/
def doubleFold : C((doubledGluing G).space, G.space) where
  toFun := Quot.lift (fun x => Quot.mk _ ⟨x.1.1, x.2⟩) (by
    rintro ⟨⟨t, i⟩, x⟩ ⟨⟨u, j⟩, y⟩ ⟨a, hx, hu, hy⟩
    obtain h | ⟨⟨g, σ⟩, h⟩ := (G.pairing (t, a)).eq_none_or_eq_some
    · have e := doubledPairing_of_none G h i
      simp only [doubledGluing, e, Equiv.Perm.coe_one, id_eq, Prod.mk.injEq] at hu hy
      obtain ⟨rfl, -⟩ := hu
      rw [show y = x from Subtype.ext (funext hy)]
    · have e := doubledPairing_of_some G h i
      simp only [doubledGluing, e, Prod.mk.injEq] at hu hy
      exact Quot.sound ⟨a, g, σ, h, hx, hu.1, hy⟩)
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun t =>
      continuous_sigmaMk (σ := fun _ : Fin n => stdSimplex ℝ (Fin 4)) (i := t.1)

/-- The **inclusion** of the space of `G` in its double as the copy with the number `i`: it takes
every tetrahedron `t` to its copy `(t, i)` by the identity.

See more: standard textbooks -/
def doubleInclusion (i : Bool) : C(G.space, (doubledGluing G).space) where
  toFun := Quot.lift (fun x => Quot.mk _ ⟨(x.1, i), x.2⟩) (by
    rintro ⟨t, x⟩ ⟨u, y⟩ ⟨a, g, σ, h, hx, hu, hy⟩
    have e := doubledPairing_of_some G h i
    refine Quot.sound ⟨a, hx, ?_, ?_⟩ <;> simp only [doubledGluing, e]
    · rw [hu]
    · exact hy)
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun t =>
      continuous_sigmaMk (σ := fun _ : Fin n × Bool => stdSimplex ℝ (Fin 4)) (i := (t, i))

end Published3
