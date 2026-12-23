/-
Meridians of a family of disjoint solid tori.
-/
import Canon.Published2.SolidTori.Core
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Meridians of solid tori

A family of disjoint solid tori in a space `X` is a tubular neighbourhood of a link, the union of
the core circles.  The meridian of one of the solid tori is the boundary circle of a disc
`{z} × D²`; it runs in the complement of the link.

## Main definitions

* `Published2.SolidTori.IsDisjointFamily ν`: the maps `ν i` embed solid tori disjointly.
* `Published2.SolidTori.meridian h i z`: the meridian of the `i`-th solid torus over the point `z`
  of the circle, as a loop in the complement of all the cores.
-/

open Metric Topology

namespace Published2.SolidTori

variable {X ι : Type*} [TopologicalSpace X]

/-- The maps `ν i : S¹ × D² → X` parametrise a family of disjoint solid tori in the space `X`, a
closed tubular neighbourhood of the link that consists of their cores: each of them is a
topological embedding, and the images of different ones are disjoint.

See more: purcell-hyperbolic-knot-theory p.14
Convention: any family of topological embeddings in any space; the source has the components of a link in the 3-sphere, where an embedded solid torus is a neighbourhood of its core. -/
structure IsDisjointFamily (ν : ι → Circle × closedBall (0 : ℂ) 1 → X) : Prop where
  /-- Each map embeds the solid torus. -/
  isEmbedding (i : ι) : IsEmbedding (ν i)
  /-- Different solid tori do not meet. -/
  disjoint : Pairwise fun i j => Disjoint (Set.range (ν i)) (Set.range (ν j))

variable {ν : ι → Circle × closedBall (0 : ℂ) 1 → X}

/-- A point of a solid torus of a disjoint family lies off all the cores when its disc coordinate
is not zero. -/
theorem IsDisjointFamily.mem_coresComplement (h : IsDisjointFamily ν) (i : ι) (z : Circle)
    {w : closedBall (0 : ℂ) 1} (hw : w ≠ 0) : ν i (z, w) ∈ coresComplement ν := by
  intro hc
  obtain ⟨j, y, hy⟩ := Set.mem_iUnion.1 hc
  by_cases hij : j = i
  · subst hij
    exact hw (congrArg Prod.snd ((h.isEmbedding j).injective hy)).symm
  · exact Set.disjoint_left.1 (h.disjoint hij) ⟨_, hy⟩ ⟨_, rfl⟩

/-- The meridian of the `i`-th solid torus of a disjoint family over the point `z` of the circle:
the boundary `u ↦ ν i (z, u)` of the disc `ν i ({z} × D²)`, as a loop in the complement of all the
cores.

See more: purcell-hyperbolic-knot-theory p.239
Convention: the source fixes no direction; the meridian is run counterclockwise in the disc coordinate of the parametrisation. -/
def meridian (h : IsDisjointFamily ν) (i : ι) (z : Circle) : C(Circle, coresComplement ν) where
  toFun u := ⟨ν i (z, ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩),
    h.mem_coresComplement i _ fun hu => Circle.coe_ne_zero u (congrArg Subtype.val hu)⟩
  continuous_toFun := ((h.isEmbedding i).continuous.comp (by fun_prop)).subtype_mk _

end Published2.SolidTori
