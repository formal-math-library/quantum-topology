/-
The monoidal structure, the duals, the braiding and the twist of the category of coloured ribbon
diagrams over a cylinder `C × [0, 1]`, after Cooke, Excision of skein categories and
factorisation homology, Remark 1.7.
-/
import Canon.RibbonGraph.Monoidal
import Canon.RibbonGraph.Skein
import Canon.Lemmas.RibbonGraph.Surface.Empty

/-!
# The ribbon structure of the category of ribbon diagrams over a cylinder

Let `C` be a 1-manifold. The surface `C × [0, 1]` is a cylinder over `C`, and two copies of it are
retracted in the coordinate of `[0, 1]`, one onto the half below `1 / 2` and one onto the half
above. This juxtaposition is the tensor product of the category of ribbon diagrams over the
cylinder; the unit is the empty set of points, the dual of an object reverses the directions of
its points, and the unit and counit of the duality are the cap and the cup. When every
connected component of `C` is an interval, crossing the ribbons of two objects gives a braiding
and turning the ribbons of an object once gives a twist, and the category is a ribbon category.

Here the 1-manifold is an open subset `J` of a manifold `N` modelled on the line, and the
cylinder is the open subset `J × (0, 1)` of the surface `N × ℝ`. Points of the surface are pairs
`(n, s)` with `s` the coordinate of `[0, 1]`, and points of `(N × ℝ) × ℝ` are pairs `((n, s), t)`
with `t` the height. Over the open unit interval of the line the cylinder is the open square,
and the structure is the one of `RibbonGraphB.RibbonCat.IsCrossingTwist`.

## Main definitions

* `RibbonGraphB.cylinderOpens`: the cylinder `J × (0, 1)`.
* `RibbonGraphB.SurfaceBoundary.tensor`, `RibbonGraphB.SurfaceBoundary.dual`: the tensor product
  of two objects and the dual of an object.
* `RibbonGraphB.SurfaceDiagram.IsTensor`: a diagram is the juxtaposition of two diagrams.
* `RibbonGraphB.SurfaceBoundary.arcsFigure`: the figure of the arcs that join the points of an
  object to the points of its dual.
* `RibbonGraphB.IsIntervalComponent`: a map parametrises a connected component of `J` by the
  open unit interval, so that the component is an interval.
* `RibbonGraphB.chartLine`: the maps into `N` that are affine in a chart.
* `RibbonGraphB.SurfaceRibbonCat.IsCylinderJuxtaposition`: a monoidal structure is the one of the
  juxtaposition of two copies of the cylinder.
* `RibbonGraphB.SurfaceRibbonCat.IsCylinderRibbon`: a monoidal structure with duals, and a
  braiding and a twist when the components are intervals, are the ones of the cylinder.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {N : Type*} [TopologicalSpace N]

/-- The cylinder over the open subset `J` of `N`: the open subset `J × (0, 1)` of `N × ℝ`. -/
def cylinderOpens (J : Opens N) : Opens (N × ℝ) :=
  ⟨(J : Set N) ×ˢ Ioo (0 : ℝ) 1, J.isOpen.prod isOpen_Ioo⟩

variable [ChartedSpace (ℝ × ℝ) (N × ℝ)]

/-- A framed point of the surface `N × ℝ` moved along its fibre by the affine map
`s ↦ a + b * s` of the coordinate of `[0, 1]`: the point `(n, s)` goes to `(n, a + b * s)`, and
the framing vector `(v₁, v₂)` to `(v₁, b * v₂)`, its image under the differential. -/
def fibreMove (a b : ℝ) (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ)) :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) :=
  ⟨(ξ.proj.1, a + b * ξ.proj.2), ((ξ.snd : ℝ × ℝ).1, b * (ξ.snd : ℝ × ℝ).2)⟩

/-- The map of `(N × ℝ) × ℝ` that moves every fibre by the affine map `s ↦ a + b * s` of the
coordinate of `[0, 1]` and keeps heights: `((n, s), t) ↦ ((n, a + b * s), t)`. -/
def fibreSpace (a b : ℝ) (q : (N × ℝ) × ℝ) : (N × ℝ) × ℝ :=
  ((q.1.1, a + b * q.1.2), q.2)

/-- The map of `(N × ℝ) × ℝ` that moves every fibre, at the height `t`, by an affine map of the
coordinate of `[0, 1]` which is `s ↦ a + b * s` up to the height `1 / 3` and `s ↦ a' + b' * s`
from the height `2 / 3` on, and runs along the segment between the two in between. -/
def fibreSlide (a b a' b' : ℝ) (q : (N × ℝ) × ℝ) : (N × ℝ) × ℝ :=
  ((q.1.1, (1 - smoothStep (1 / 3) (2 / 3) q.2) * (a + b * q.1.2) +
    smoothStep (1 / 3) (2 / 3) q.2 * (a' + b' * q.1.2)), q.2)

namespace SurfaceBoundary

variable {J : Opens N}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of two objects over the cylinder `J × (0, 1)`, moved into the two halves of the
cylinder, lie over the cylinder, with framings that do not vanish, at distinct positions. -/
theorem tensor_pts (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C)
    {S : Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) × C × Bool)}
    (hS : S = (fun a => (fibreMove 0 (1 / 2) a.1, a.2)) '' A.pts ∪
      (fun a => (fibreMove (1 / 2) (1 / 2) a.1, a.2)) '' B.pts) :
    (∀ a ∈ S, a.1.proj ∈ cylinderOpens J) ∧ (∀ a ∈ S, a.1.snd ≠ 0) ∧
      ∀ a ∈ S, ∀ b ∈ S, a.1.proj = b.1.proj → a = b := by
  subst hS
  refine ⟨?_, ?_, ?_⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · have h := A.mem_surface a ha
      have h2 : a.1.proj.2 ∈ Ioo (0 : ℝ) 1 := h.2
      exact ⟨h.1, by show (0 : ℝ) < 0 + 1 / 2 * a.1.proj.2; linarith [h2.1],
        by show 0 + 1 / 2 * a.1.proj.2 < (1 : ℝ); linarith [h2.2]⟩
    · have h := B.mem_surface a ha
      have h2 : a.1.proj.2 ∈ Ioo (0 : ℝ) 1 := h.2
      exact ⟨h.1, by show (0 : ℝ) < 1 / 2 + 1 / 2 * a.1.proj.2; linarith [h2.1],
        by show 1 / 2 + 1 / 2 * a.1.proj.2 < (1 : ℝ); linarith [h2.2]⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · intro h0
      apply A.framing_ne_zero a ha
      have h1 : ((a.1.snd : ℝ × ℝ).1, 1 / 2 * (a.1.snd : ℝ × ℝ).2) = 0 := h0
      rw [Prod.mk_eq_zero] at h1
      exact Prod.ext h1.1 (by show (a.1.snd : ℝ × ℝ).2 = 0; linarith [h1.2])
    · intro h0
      apply B.framing_ne_zero a ha
      have h1 : ((a.1.snd : ℝ × ℝ).1, 1 / 2 * (a.1.snd : ℝ × ℝ).2) = 0 := h0
      rw [Prod.mk_eq_zero] at h1
      exact Prod.ext h1.1 (by show (a.1.snd : ℝ × ℝ).2 = 0; linarith [h1.2])
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) h
    · have h' : (a.1.proj.1, 0 + 1 / 2 * a.1.proj.2) = (b.1.proj.1, 0 + 1 / 2 * b.1.proj.2) := h
      rw [Prod.mk.injEq] at h'
      rw [A.position_injective a ha b hb (Prod.ext h'.1 (by linarith [h'.2]))]
    · exfalso
      have h' : (a.1.proj.1, 0 + 1 / 2 * a.1.proj.2) =
          (b.1.proj.1, 1 / 2 + 1 / 2 * b.1.proj.2) := h
      rw [Prod.mk.injEq] at h'
      have h1 : a.1.proj.2 ∈ Ioo (0 : ℝ) 1 := (A.mem_surface a ha).2
      have h2 : b.1.proj.2 ∈ Ioo (0 : ℝ) 1 := (B.mem_surface b hb).2
      linarith [h'.2, h1.2, h2.1]
    · exfalso
      have h' : (a.1.proj.1, 1 / 2 + 1 / 2 * a.1.proj.2) =
          (b.1.proj.1, 0 + 1 / 2 * b.1.proj.2) := h
      rw [Prod.mk.injEq] at h'
      have h1 : a.1.proj.2 ∈ Ioo (0 : ℝ) 1 := (B.mem_surface a ha).2
      have h2 : b.1.proj.2 ∈ Ioo (0 : ℝ) 1 := (A.mem_surface b hb).2
      linarith [h'.2, h1.1, h2.2]
    · have h' : (a.1.proj.1, 1 / 2 + 1 / 2 * a.1.proj.2) =
          (b.1.proj.1, 1 / 2 + 1 / 2 * b.1.proj.2) := h
      rw [Prod.mk.injEq] at h'
      rw [B.position_injective a ha b hb (Prod.ext h'.1 (by linarith [h'.2]))]

/-- The tensor product of two objects over the cylinder `J × (0, 1)`: the points of the first
object, moved into the half `s < 1 / 2` by `(n, s) ↦ (n, s / 2)`, together with the points of
the second object, moved into the half `s > 1 / 2` by `(n, s) ↦ (n, (1 + s) / 2)`. Framing
vectors are moved by the differentials of these maps. -/
def tensor (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C where
  pts := (fun a => (fibreMove 0 (1 / 2) a.1, a.2)) '' A.pts ∪
    (fun a => (fibreMove (1 / 2) (1 / 2) a.1, a.2)) '' B.pts
  finite := (A.finite.image _).union (B.finite.image _)
  mem_surface := (tensor_pts A B rfl).1
  framing_ne_zero := (tensor_pts A B rfl).2.1
  position_injective := (tensor_pts A B rfl).2.2

omit [ChartedSpace (ℝ × ℝ) (N × ℝ)] in
/-- The dual of an object over a surface: the same points with the same framings and colours,
and with the opposite directions. -/
def dual {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
    (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := (fun a => (a.1, a.2.1, !a.2.2)) '' A.pts
  finite := A.finite.image _
  mem_surface := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_surface a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]

/-- The figure of the associator of three objects over the cylinder: the vertical ribbons over
`A`, `B` and `D`, each sliding along its fibres from its place in `(A ⊗ B) ⊗ D` to its place in
`A ⊗ (B ⊗ D)`. -/
def assocFigure (A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    SurfaceFigure (N × ℝ) C :=
  A.cylinder.mapSpace (fibreSlide 0 (1 / 4) 0 (1 / 2)) ⊔
    B.cylinder.mapSpace (fibreSlide (1 / 4) (1 / 4) (1 / 2) (1 / 4)) ⊔
    D.cylinder.mapSpace (fibreSlide (1 / 2) (1 / 2) (3 / 4) (1 / 4))

/-- The figure of the left unitor of an object over the cylinder: the vertical ribbons over `A`,
sliding along their fibres from their place in `𝟙 ⊗ A`, in the half `s > 1 / 2`, to their place
in `A`. -/
def leftUnitorFigure (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    SurfaceFigure (N × ℝ) C :=
  A.cylinder.mapSpace (fibreSlide (1 / 2) (1 / 2) 0 1)

/-- The figure of the right unitor of an object over the cylinder: the vertical ribbons over
`A`, sliding along their fibres from their place in `A ⊗ 𝟙`, in the half `s < 1 / 2`, to their
place in `A`. -/
def rightUnitorFigure (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) :
    SurfaceFigure (N × ℝ) C :=
  A.cylinder.mapSpace (fibreSlide 0 (1 / 2) 0 1)

variable [ChartedSpace ℝ N]

/-- The segment of the 1-manifold `N` along which the arc of a point at `(n, s)` is pushed by
`c`: in the chart of `N` at `n`, the points with coordinates between that of `n` and that of
`n` increased by `c * s`. -/
def pushSegment (c : ℝ) (p : N × ℝ) : Set N :=
  (chartAt ℝ p.1).symm '' Icc (chartAt ℝ p.1 p.1) (chartAt ℝ p.1 p.1 + c * p.2)

/-- The number `c` is an admissible push for the arcs over the object `P` of the cylinder
`J × (0, 1)`: it is not negative; for each point of `P` the coordinates of its segment
`RibbonGraphB.SurfaceBoundary.pushSegment` lie in the chart and the segment lies in `J`; the
segments of two points at different positions of `N` are disjoint; and `c` is positive when two
points of `P` lie in one fibre. Then the arcs over distinct points do not meet, and of two arcs
over one fibre the arc of the point with the larger coordinate `s` is pushed further. -/
def IsPush (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) (c : ℝ) : Prop :=
  0 ≤ c ∧
    (∀ a ∈ P.pts, Icc (chartAt ℝ a.1.proj.1 a.1.proj.1)
        (chartAt ℝ a.1.proj.1 a.1.proj.1 + c * a.1.proj.2) ⊆ (chartAt ℝ a.1.proj.1).target ∧
      pushSegment c a.1.proj ⊆ J) ∧
    (∀ a ∈ P.pts, ∀ b ∈ P.pts, a.1.proj.1 ≠ b.1.proj.1 →
      Disjoint (pushSegment c a.1.proj) (pushSegment c b.1.proj)) ∧
    ∀ a ∈ P.pts, ∀ b ∈ P.pts, a.1.proj.1 = b.1.proj.1 → a ≠ b → 0 < c

end SurfaceBoundary

/-- Space read in the chart of `N` at `n`: the point `(x, s, t)` is the point over
`((chartAt ℝ n).symm x, s)` at the height `t`. -/
def fibreChartSpace [ChartedSpace ℝ N] (n : N) (q : ℝ × ℝ × ℝ) : (N × ℝ) × ℝ :=
  (((chartAt ℝ n).symm q.1, q.2.1), q.2.2)

/-- The figure of the arcs over an object of the cylinder, pushed by `c`: for each point of the
object, at `(n, s)`, framed by `v`, of colour `X` and of direction `d`, the ribbon of colour `X`
along the arc `RibbonGraphB.arc top c (x, s)`, drawn in the chart of `N` at `n`, in which `n` has
the coordinate `x`. It joins the point over `(n, s / 2)` to the point over `(n, (1 + s) / 2)`,
with both ends on the top face (`top = true`) or both on the bottom face, it is framed by
`RibbonGraphB.arcFraming v`, and it is directed against the arc when `d` is `+` and along it
when `d` is `-`. -/
def SurfaceBoundary.arcsFigure [ChartedSpace ℝ N] {J : Opens N} (top : Bool) (c : ℝ)
    (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) : SurfaceFigure (N × ℝ) C :=
  ⨆ a ∈ P.pts, (arcFigure top c (chartAt ℝ a.1.proj.1 a.1.proj.1, a.1.proj.2) a.1.snd
    (-outward a.2.2) a.2.1).push (fibreChartSpace a.1.proj.1)

/-- The subset of the 1-manifold `N` that the map `γ` of the line into `N` parametrises by the
open unit interval: the image of that interval. -/
def stripBase (γ : ℝ → N) : Set N :=
  γ '' Ioo 0 1

/-- The map `γ` of the line into the 1-manifold `N` parametrises, by the open unit interval, a
connected component of the open subset `J`, which is then an interval: on the open unit interval
`γ` is smooth and injective and its derivative, read in the charts of `N`, is positive, and the
image of the open unit interval is a connected component of `J`. -/
def IsIntervalComponent [ChartedSpace ℝ N] (J : Opens N) (γ : ℝ → N) : Prop :=
  ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ γ (Ioo 0 1) ∧ InjOn γ (Ioo 0 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, (0 : ℝ) < mfderiv 𝓘(ℝ) 𝓘(ℝ) γ x (1 : ℝ)) ∧
    ∃ x, connectedComponentIn (J : Set N) x = stripBase γ

/-- Every connected component of the open subset `J` of the 1-manifold `N` is an interval: each
point of `J` lies in a connected component that some map parametrises by the open unit interval,
as in `RibbonGraphB.IsIntervalComponent`. -/
def HasIntervalComponents [ChartedSpace ℝ N] (J : Opens N) : Prop :=
  ∀ x ∈ J, ∃ γ, IsIntervalComponent J γ ∧ x ∈ stripBase γ

/-- The map of the line into the 1-manifold `N` that is affine in a chart, for the triple
`σ = (n, l, w)`: the number `x` goes to the point of `N` that has the coordinate `l + w * x` in
the chart of `N` at `n`. -/
def chartLine [ChartedSpace ℝ N] (σ : N × ℝ × ℝ) (x : ℝ) : N :=
  (chartAt ℝ σ.1).symm (σ.2.1 + σ.2.2 * x)

section Strips

variable (γ : ℝ → N)

/-- The parametrisation, by the open square, of the strip over the subset of `N` that `γ`
parametrises: the point `(x, s)` of the square goes to the point `(γ x, s)` of `N × ℝ`. -/
def stripMap (p : ℝ × ℝ) : N × ℝ :=
  (γ p.1, p.2)

/-- The parametrisation of the strip of `γ`, with heights: `(x, s, t)` goes to the point over
`RibbonGraphB.stripMap γ (x, s)` at the height `t`. -/
def stripSpace (q : ℝ × ℝ × ℝ) : (N × ℝ) × ℝ :=
  (stripMap γ (q.1, q.2.1), q.2.2)

/-- The points over the strip of `γ` that an object of the square gives: positions are moved by
the parametrisation `RibbonGraphB.stripMap γ`, framings by its differential, and colours and
directions are kept. -/
def stripPts (A : Boundary C) : Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ) × C × Bool) :=
  (fun a => ((⟨stripMap γ a.1, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (stripMap γ) a.1 a.2.1⟩ :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) (N × ℝ)), a.2.2)) '' A.pts

end Strips

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (N × ℝ)] [IsOrientedAtlas (N × ℝ)]

/-- The diagram `H` over the cylinder is the juxtaposition of the diagrams `F` and `G`: its
figure is the union of the figure of `F` retracted into the half `s < 1 / 2` of the cylinder and
of the figure of `G` retracted into the half `s > 1 / 2`. -/
def SurfaceDiagram.IsTensor {J : Opens N}
    {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C}
    (F : SurfaceDiagram (cylinderOpens J) A B) (G : SurfaceDiagram (cylinderOpens J) A' B')
    (H : SurfaceDiagram (cylinderOpens J) (A.tensor A') (B.tensor B')) : Prop :=
  H.figure = F.figure.mapSpace (fibreSpace 0 (1 / 2)) ⊔
    G.figure.mapSpace (fibreSpace (1 / 2) (1 / 2))

variable {k : Type w} [CommRing k] [ChartedSpace ℝ N]

/-- The monoidal structure `M` on the category of `C`-coloured ribbon diagrams over the cylinder
`J × (0, 1)` is the one induced by the juxtaposition of two copies of the cylinder, each
retracted in the coordinate of `[0, 1]`. Here `J` is an open subset of a 1-manifold `N`, and the
surface `N × ℝ` has the charts of `N` times the identity of the line.

* The tensor product of two objects is `RibbonGraphB.SurfaceBoundary.tensor`: the first is placed
  in the half `s < 1 / 2` and the second in the half `s > 1 / 2`. The unit object is the empty
  set of points.
* The tensor product of morphisms is bilinear. Any two diagrams have a juxtaposition, and the
  tensor product of the morphisms given by two diagrams is the morphism given by it.
* The associator and the two unitors are given by the diagrams of vertical ribbons in which
  every tensor factor slides along its fibres from its place in the source to its place in the
  target. A structure morphism and the morphism of a diagram, whose objects are equal but not
  by definition, are compared as arrows.

See more: cooke-excision-skein-categories p.5
Convention: the 1-manifold is an open subset J of a manifold N modelled on ℝ, with cylinder J × (0, 1) in N × ℝ; no structure qualifies unless N × ℝ has the charts of N times the identity; l and r are s ↦ s / 2 and s ↦ (1 + s) / 2; the associator and unitors, implicit in the source, slide factors along fibres. -/
def SurfaceRibbonCat.IsCylinderJuxtaposition (J : Opens N)
    (M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C)) : Prop :=
  letI := M
  (∀ p : N × ℝ, chartAt (ℝ × ℝ) p = (chartAt ℝ p.1).prod (OpenPartialHomeomorph.refl ℝ)) ∧
  (∀ A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
    SurfaceRibbonCat.of k A ⊗ SurfaceRibbonCat.of k B = SurfaceRibbonCat.of k (A.tensor B)) ∧
  (𝟙_ (SurfaceRibbonCat k (cylinderOpens J) C) =
    SurfaceRibbonCat.of k (SurfaceBoundary.empty (cylinderOpens J) C)) ∧
  (∀ {A B A' B' : SurfaceRibbonCat k (cylinderOpens J) C} (f f' : A ⟶ B) (g : A' ⟶ B'),
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g) ∧
  (∀ {A B A' B' : SurfaceRibbonCat k (cylinderOpens J) C} (f : A ⟶ B) (g g' : A' ⟶ B'),
    f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g') ∧
  (∀ {A B A' B' : SurfaceRibbonCat k (cylinderOpens J) C} (r : k) (f : A ⟶ B) (g : A' ⟶ B'),
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g)) ∧
  (∀ {A B A' B' : SurfaceRibbonCat k (cylinderOpens J) C} (r : k) (f : A ⟶ B) (g : A' ⟶ B'),
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g)) ∧
  (∀ {A B A' B' : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C}
    (F : SurfaceDiagram (cylinderOpens J) A B) (G : SurfaceDiagram (cylinderOpens J) A' B'),
    ∃ H : SurfaceDiagram (cylinderOpens J) (A.tensor A') (B.tensor B'), F.IsTensor G H ∧
      Arrow.mk (F.toHom k ⊗ₘ G.toHom k) = Arrow.mk (H.toHom k)) ∧
  (∀ A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
    ∃ E : SurfaceDiagram (cylinderOpens J) ((A.tensor B).tensor D) (A.tensor (B.tensor D)),
      E.figure = SurfaceBoundary.assocFigure A B D ∧
        Arrow.mk (α_ (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B)
          (SurfaceRibbonCat.of k D)).hom = Arrow.mk (E.toHom k)) ∧
  (∀ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
    ∃ E : SurfaceDiagram (cylinderOpens J)
        ((SurfaceBoundary.empty (cylinderOpens J) C).tensor A) A,
      E.figure = A.leftUnitorFigure ∧
        Arrow.mk (λ_ (SurfaceRibbonCat.of k A)).hom = Arrow.mk (E.toHom k)) ∧
  ∀ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
    ∃ E : SurfaceDiagram (cylinderOpens J)
        (A.tensor (SurfaceBoundary.empty (cylinderOpens J) C)) A,
      E.figure = A.rightUnitorFigure ∧
        Arrow.mk (ρ_ (SurfaceRibbonCat.of k A)).hom = Arrow.mk (E.toHom k)

/-- The monoidal structure `M` with right duals `Rg` on the category of `C`-coloured ribbon
diagrams over the cylinder `J × (0, 1)` is the one induced by juxtaposition, with duals by
reversing directions; and, when every connected component of `J` is an interval, the braiding
`Br` and the twist `ϑ` are the ones given by crossing ribbons and by twisting ribbons, and they
make the category a ribbon category. Here `J` is an open subset of a 1-manifold `N`.

* The monoidal structure is the one of `RibbonGraphB.SurfaceRibbonCat.IsCylinderJuxtaposition`.
* The dual of an object has the same points, framings and colours, and the opposite directions.
  The unit of the duality is the cap, arcs with both ends on the top face that join each point
  of the object to the same point of its dual, and the counit is the cup, on the bottom face.
  The arcs are pushed apart along the charts of `N`, towards larger chart coordinates, by any
  admissible number `c` (`RibbonGraphB.SurfaceBoundary.IsPush`): the arc of a point with the
  coordinate `s` is pushed by `c * s`, so of two arcs over one fibre the arc of the point with
  the larger `s` is pushed further.
* If every connected component of `J` is an interval, the braiding and the twist are drawn in
  strips. A strip is the image of the square under `(x, s) ↦ (γ x, s)`, where `γ` parametrises
  a component by the open unit interval (`RibbonGraphB.IsIntervalComponent`). Let the points of
  two objects `A` and `B` be given, component by component, by objects `A' i` and `B' i` of the
  square through strips over distinct components. The crossing in these strips is the diagram
  drawn in each strip as the braiding over the square: the ribbons over `A` pass in front of
  those over `B`. The full turn in these strips is the diagram in which, in each strip, the
  block of `A` makes one full turn. Any two objects are so given in some strips in which the
  braiding of `A` and `B` is the crossing and the twist of `A` is the full turn; and this holds
  in all strips whose parametrisations are affine in a chart of `N` (`RibbonGraphB.chartLine`).
  The twist is a ribbon structure.

See more: cooke-excision-skein-categories p.5
See more: cooke-excision-skein-categories p.6
See more: cooke-excision-skein-categories p.5 ; cooke-excision-skein-categories p.6
Convention: a component of J is an interval if a smooth injective chart-increasing map parametrises it by (0, 1); in strips of some such maps, and of all chart-affine ones, the first factor crosses in front, seen from large parameter; caps and cups are pushed to larger chart coordinate, more for larger s. -/
def SurfaceRibbonCat.IsCylinderRibbon (J : Opens N)
    (M : MonoidalCategory (SurfaceRibbonCat k (cylinderOpens J) C))
    (Rg : @RightRigidCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M)
    (Br : HasIntervalComponents J →
      @BraidedCategory (SurfaceRibbonCat k (cylinderOpens J) C) _ M)
    (ϑ : HasIntervalComponents J → (𝟭 (SurfaceRibbonCat k (cylinderOpens J) C) ≅
      𝟭 (SurfaceRibbonCat k (cylinderOpens J) C))) : Prop :=
  letI := M
  letI := Rg
  SurfaceRibbonCat.IsCylinderJuxtaposition J M ∧
  (∀ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
    (SurfaceRibbonCat.of k A)ᘁ = SurfaceRibbonCat.of k A.dual) ∧
  (∀ (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) (c : ℝ), P.IsPush c →
    ∃ E : SurfaceDiagram (cylinderOpens J) (SurfaceBoundary.empty (cylinderOpens J) C)
        (P.tensor P.dual),
      E.figure = P.arcsFigure true c ∧
        Arrow.mk (η_ (SurfaceRibbonCat.of k P) (SurfaceRibbonCat.of k P)ᘁ) =
          Arrow.mk (E.toHom k)) ∧
  (∀ (P : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C) (c : ℝ), P.IsPush c →
    ∃ E : SurfaceDiagram (cylinderOpens J) (P.dual.tensor P)
        (SurfaceBoundary.empty (cylinderOpens J) C),
      E.figure = P.arcsFigure false c ∧
        Arrow.mk (ε_ (SurfaceRibbonCat.of k P) (SurfaceRibbonCat.of k P)ᘁ) =
          Arrow.mk (E.toHom k)) ∧
  ∀ h : HasIntervalComponents J,
    letI := Br h
    (∀ (m : ℕ) (σ : Fin m → N × ℝ × ℝ) (A' B' : Fin m → Boundary C)
      (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C),
      (∀ i, IsIntervalComponent J (chartLine (σ i))) →
      Pairwise (fun i j => Disjoint (stripBase (chartLine (σ i))) (stripBase (chartLine (σ j)))) →
      A.pts = ⋃ i, stripPts (chartLine (σ i)) (A' i) →
      B.pts = ⋃ i, stripPts (chartLine (σ i)) (B' i) →
      ∃ E : SurfaceDiagram (cylinderOpens J) (A.tensor B) (B.tensor A),
        E.figure = ⨆ i, (Boundary.braidFigure (A' i) (B' i)).push
            (stripSpace (chartLine (σ i))) ∧
          Arrow.mk (β_ (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B)).hom =
            Arrow.mk (E.toHom k)) ∧
    (∀ (m : ℕ) (σ : Fin m → N × ℝ × ℝ) (A' : Fin m → Boundary C)
      (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C),
      (∀ i, IsIntervalComponent J (chartLine (σ i))) →
      Pairwise (fun i j => Disjoint (stripBase (chartLine (σ i))) (stripBase (chartLine (σ j)))) →
      A.pts = ⋃ i, stripPts (chartLine (σ i)) (A' i) →
      ∃ E : SurfaceDiagram (cylinderOpens J) A A,
        E.figure = ⨆ i, ((A' i).tubeFigure Block.fullTurn).push
            (stripSpace (chartLine (σ i))) ∧
          Arrow.mk ((ϑ h).hom.app (SurfaceRibbonCat.of k A)) = Arrow.mk (E.toHom k)) ∧
    (∀ A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (cylinderOpens J) C,
      ∃ (m : ℕ) (γ : Fin m → ℝ → N) (A' B' : Fin m → Boundary C),
        (∀ i, IsIntervalComponent J (γ i)) ∧
        Pairwise (fun i j => Disjoint (stripBase (γ i)) (stripBase (γ j))) ∧
        A.pts = ⋃ i, stripPts (γ i) (A' i) ∧ B.pts = ⋃ i, stripPts (γ i) (B' i) ∧
        (∃ E : SurfaceDiagram (cylinderOpens J) (A.tensor B) (B.tensor A),
          E.figure = ⨆ i, (Boundary.braidFigure (A' i) (B' i)).push (stripSpace (γ i)) ∧
            Arrow.mk (β_ (SurfaceRibbonCat.of k A) (SurfaceRibbonCat.of k B)).hom =
              Arrow.mk (E.toHom k)) ∧
        ∃ E : SurfaceDiagram (cylinderOpens J) A A,
          E.figure = ⨆ i, ((A' i).tubeFigure Block.fullTurn).push (stripSpace (γ i)) ∧
            Arrow.mk ((ϑ h).hom.app (SurfaceRibbonCat.of k A)) = Arrow.mk (E.toHom k)) ∧
    TensorCat.IsRibbon (ϑ h)

end RibbonGraphB

end
