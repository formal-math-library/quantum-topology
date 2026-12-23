/-
Smooth families of coloured ribbon diagrams.
-/
import Canon.RibbonGraph.Diagram

/-!
# Smooth families of ribbon diagrams

A smooth family of ribbon diagrams over a set `I` of times is one coloured ribbon graph with
curves, framings and squares that depend smoothly on the time and the parameter together, and
that form a ribbon diagram at every time of `I`.  It is a deformation of a ribbon diagram through
ribbon diagrams; unlike an ambient isotopy it may change the order of contact of a leg with its
coupon.

## Main definitions

* `RibbonGraphB.Shape`, `RibbonGraphB.Diagram.shape`: the data of a ribbon diagram, without the
  conditions.
* `RibbonGraphB.Diagram.Family`: smooth families of diagrams on one graph.
* `RibbonGraphB.Diagram.Family.diagram`: the diagram of a family at a time.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The data of a ribbon diagram: a coloured ribbon graph with the curves and the framings of
its ribbons and the squares of its coupons.  No condition is put on them: this is the type of
tuples in which a diagram is compared with a family of diagrams at a time. -/
abbrev Shape (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :=
  Σ graph : RibbonGraphB, graph.Colouring C × (Fin graph.ribbons → ℝ → ℝ × ℝ × ℝ) ×
    (Fin graph.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Shape

/-- The tuple of the data of a ribbon diagram. -/
abbrev mk (graph : RibbonGraphB) (colouring : graph.Colouring C)
    (strand framing : Fin graph.ribbons → ℝ → ℝ × ℝ × ℝ)
    (plaque : Fin graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) : Shape C :=
  ⟨graph, colouring, strand, framing, plaque⟩

/-- The ribbon graph of the data. -/
abbrev graph (S : Shape C) : RibbonGraphB := S.1

/-- The colouring of the data. -/
abbrev colouring (S : Shape C) : S.graph.Colouring C := S.2.1

/-- The core curves of the data. -/
abbrev strand (S : Shape C) : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ := S.2.2.1

/-- The framing vectors of the data. -/
abbrev framing (S : Shape C) : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ := S.2.2.2.1

/-- The squares of the coupons of the data. -/
abbrev plaque (S : Shape C) : Fin S.graph.coupons → ℝ × ℝ → ℝ × ℝ × ℝ := S.2.2.2.2

end Shape

namespace Diagram

variable {A B : Boundary C}

/-- The data of a ribbon diagram. -/
def shape (D : Diagram A B) : Shape C :=
  ⟨D.graph, D.colouring, D.strand, D.framing, D.plaque⟩

/-- A ribbon diagram is determined by its data. -/
theorem shape_injective : Function.Injective (shape : Diagram A B → Shape C) := by
  intro D D' h
  cases D
  cases D'
  simp only [shape, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

/-- The diagram `D`, with the data `S` that it is known to have in place of its own. -/
def ofShape (D : Diagram A B) (S : Shape C) (h : D.shape = S) : Diagram A B where
  graph := S.graph
  colouring := S.colouring
  strand := S.strand
  framing := S.framing
  plaque := S.plaque
  boundary_covered := by subst h; exact D.boundary_covered
  plaque_upward := by subst h; exact D.plaque_upward
  strand_contDiff := by subst h; exact D.strand_contDiff
  framing_contDiff := by subst h; exact D.framing_contDiff
  plaque_contDiff := by subst h; exact D.plaque_contDiff
  framing_independent := by subst h; exact D.framing_independent
  plaque_immersion := by subst h; exact D.plaque_immersion
  annular_periodic := by subst h; exact D.annular_periodic
  strand_injective := by subst h; exact D.strand_injective
  plaque_injective := by subst h; exact D.plaque_injective
  strand_plaque := by subst h; exact D.strand_plaque
  legs_attached := by subst h; exact D.legs_attached
  strand_mem_openCube := by subst h; exact D.strand_mem_openCube
  plaque_mem_openCube := by subst h; exact D.plaque_mem_openCube
  free_end := by subst h; exact D.free_end

/-- The diagram `D` with the data that it is known to have is `D` itself. -/
theorem ofShape_eq (D : Diagram A B) (S : Shape C) (h : D.shape = S) : D.ofShape S h = D := by
  subst h
  rfl

/-- **A smooth family of ribbon diagrams** with bottom `A` and top `B` over the set `I` of
times: a coloured ribbon graph, with maps `strand r`, `framing r` of the time and the parameter
and maps `plaque c` of the time and the point of the plane, smooth on `I × ℝ` and on `I × ℝ²`,
such that at every time of `I` these are the curves, the framings and the squares of a ribbon
diagram with that coloured graph. -/
structure Family (A B : Boundary C) (I : Set ℝ) where
  /-- The ribbon graph of the diagrams. -/
  graph : RibbonGraphB
  /-- Its colouring. -/
  colouring : graph.Colouring C
  /-- The core curves of the ribbons, as maps of the time and the parameter. -/
  strand : Fin graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The framings of the ribbons, as maps of the time and the parameter. -/
  framing : Fin graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The squares of the coupons, as maps of the time and the point of the plane. -/
  plaque : Fin graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  strand_contDiffOn : ∀ r, ContDiffOn ℝ ∞ (strand r) (I ×ˢ univ)
  framing_contDiffOn : ∀ r, ContDiffOn ℝ ∞ (framing r) (I ×ˢ univ)
  plaque_contDiffOn : ∀ c, ContDiffOn ℝ ∞ (plaque c) (I ×ˢ univ)
  exists_diagram : ∀ t ∈ I, ∃ D : Diagram A B, D.shape =
    ⟨graph, colouring, fun r s => strand r (t, s), fun r s => framing r (t, s),
      fun c q => plaque c (t, q)⟩

namespace Family

variable {I : Set ℝ} (F : Family A B I)

/-- The data of a family at a time. -/
def shapeAt (t : ℝ) : Shape C :=
  ⟨F.graph, F.colouring, fun r s => F.strand r (t, s), fun r s => F.framing r (t, s),
    fun c q => F.plaque c (t, q)⟩

/-- The diagram of a family at a time of its set of times. -/
def diagram (t : ℝ) (ht : t ∈ I) : Diagram A B :=
  (F.exists_diagram t ht).choose.ofShape (F.shapeAt t) (F.exists_diagram t ht).choose_spec

/-- The diagram of a family at a time has the ribbon graph of the family. -/
@[simp]
theorem diagram_graph (t : ℝ) (ht : t ∈ I) : (F.diagram t ht).graph = F.graph := rfl

/-- The diagram of a family at a time has the colouring of the family. -/
@[simp]
theorem diagram_colouring (t : ℝ) (ht : t ∈ I) : (F.diagram t ht).colouring = F.colouring := rfl

/-- The diagram of a family `F` at the time `t` has the core curves `s ↦ F.strand r (t, s)`. -/
@[simp]
theorem diagram_strand (t : ℝ) (ht : t ∈ I) (r : Fin F.graph.ribbons) (s : ℝ) :
    (F.diagram t ht).strand r s = F.strand r (t, s) := rfl

/-- The diagram of a family `F` at the time `t` has the framings `s ↦ F.framing r (t, s)`. -/
@[simp]
theorem diagram_framing (t : ℝ) (ht : t ∈ I) (r : Fin F.graph.ribbons) (s : ℝ) :
    (F.diagram t ht).framing r s = F.framing r (t, s) := rfl

/-- The diagram of a family `F` at the time `t` has the squares `q ↦ F.plaque c (t, q)`. -/
@[simp]
theorem diagram_plaque (t : ℝ) (ht : t ∈ I) (c : Fin F.graph.coupons) (q : ℝ × ℝ) :
    (F.diagram t ht).plaque c q = F.plaque c (t, q) := rfl

/-- The data of the diagram of a family at the time `t` are the data `F.shapeAt t` of the family at
that time. -/
theorem shape_diagram (t : ℝ) (ht : t ∈ I) : (F.diagram t ht).shape = F.shapeAt t := rfl

/-- A diagram with the data of a family at a time is the diagram of the family at that time. -/
theorem eq_diagram {D : Diagram A B} {t : ℝ} (ht : t ∈ I) (h : D.shape = F.shapeAt t) :
    D = F.diagram t ht :=
  shape_injective (h.trans (F.shape_diagram t ht).symm)

/-- The restriction of a family to a smaller set of times. -/
def restrict {J : Set ℝ} (hJ : J ⊆ I) : Family A B J where
  graph := F.graph
  colouring := F.colouring
  strand := F.strand
  framing := F.framing
  plaque := F.plaque
  strand_contDiffOn r := (F.strand_contDiffOn r).mono (prod_mono hJ subset_rfl)
  framing_contDiffOn r := (F.framing_contDiffOn r).mono (prod_mono hJ subset_rfl)
  plaque_contDiffOn c := (F.plaque_contDiffOn c).mono (prod_mono hJ subset_rfl)
  exists_diagram t ht := F.exists_diagram t (hJ ht)

/-- The diagram at a time of the restriction of a family to a smaller set of times is the diagram of
the family at that time. -/
theorem restrict_diagram {J : Set ℝ} (hJ : J ⊆ I) (t : ℝ) (ht : t ∈ J) :
    (F.restrict hJ).diagram t ht = F.diagram t (hJ ht) :=
  (F.eq_diagram (hJ ht) rfl)

end Family

end Diagram

end RibbonGraphB

end
