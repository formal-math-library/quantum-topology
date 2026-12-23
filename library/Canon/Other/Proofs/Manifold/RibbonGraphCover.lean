import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# The sets covered by a ribbon graph, transported by a map

Statements such as "this ribbon graph is made up of those" or "these two coincide over a region"
do not depend on how the strands are parametrised. We therefore record a strand as a set: every
point contributes its colour, its framing vector and the ray spanned by its velocity, all
transported by a given map. A coupon is recorded as its parametrised square and its label.

## Main definitions

* `Canon.EmbeddedRibbonGraph.strandsAlong`: the transported strands over a region.
* `Canon.EmbeddedRibbonGraph.couponsAlong`: the transported coupons.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon
namespace EmbeddedRibbonGraph

universe u v

-- Colours and coupon labels.
variable {C : Type u}
variable {Q : List (TangleEnd C) → List (TangleEnd C) → Type v}

-- The manifold containing the ribbon graph.
variable {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {X : Type*}
  [TopologicalSpace X]
  {L : ModelWithCorners ℝ V X} {P : Type*}
  [TopologicalSpace P] [ChartedSpace X P]
  [IsManifold L ∞ P]

-- The target of the transporting map.
variable {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {Y : Type*}
  [TopologicalSpace Y]
  {K : ModelWithCorners ℝ W Y} {R : Type*}
  [TopologicalSpace R] [ChartedSpace Y R]

variable (G : EmbeddedRibbonGraph C Q L P) (f : P → R)

variable (K) in
/-- The part of the strands lying over the region `A`, transported by `f`. A strand point in `A`
yields a triple: the strand's colour, the framing vector pushed forward and based at the image
point, and the open ray through the pushed-forward velocity. -/
def strandsAlong (A : Set P) :
    Set (C × TangentBundle K R × Set W) :=
  {y | ∃ j, ∃ t ∈ G.domain j, G.curve j t ∈ A ∧
    y = (G.strandColour j,
      ⟨f (G.curve j t),
        differential L K f (G.curve j t) (G.band j t).2⟩,
      (fun c : ℝ ↦
        c • differential L K f (G.curve j t) (G.velocity j t)) '' Ioi 0)}

/-- The coupons transported by `f`: each coupon gives the pair of its label and
its parametrised square followed by `f`. -/
def couponsAlong :
    Set (CouponLabel C Q × (Icc (0 : ℝ × ℝ) 1 → R)) :=
  range fun j ↦ (G.label j, fun p ↦ f (G.coupon j p))

end EmbeddedRibbonGraph
end Canon

end
