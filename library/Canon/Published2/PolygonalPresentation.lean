import Canon.Published2.PolygonalPresentation.Basic

/-!
# Voltages and derived surfaces

A voltage assignment gives each letter of a polygonal presentation an element of a group `G`. It
determines a covering of the presented surface, branched at most at the corners of the polygons:
there is a copy of each polygon for each element of `G`, and who crosses a side multiplies by its
voltage.

## Main definitions

* `Published2.VoltagePresentation ι L G`: polygonal presentations with voltages.
* `VoltagePresentation.sideVoltage`: the voltage of a signed letter.
* `VoltagePresentation.derived`: the presentation of the derived surface.
* `VoltagePresentation.projection`: the projection of the derived surface onto the surface.
-/

open Metric

namespace Published2

/-- A **polygonal presentation with voltages** in a group `G`: a polygonal presentation together
with a voltage assignment, which gives each letter an element of `G`, its voltage. The letters are
the edges of the dual graph, whose vertices are the polygons: the letter `a` is directed from the
polygon with a side `a` to the polygon with a side `a⁻¹`.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358, Section 2.2; Dalfó,
Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of graphs, arXiv:1903.10776
Convention: meant for oriented surfaces, where a signed letter labels at most one side; a letter on two sides with the same sign gives them no direction, and its voltage plays no role. -/
structure VoltagePresentation (ι L G : Type*) extends PolygonalPresentation ι L where
  /-- The voltage of each letter. -/
  voltage : L → G

namespace VoltagePresentation

variable {ι L G : Type*} [Group G] (S : VoltagePresentation ι L G)

/-- The **voltage of a signed letter**: the voltage of the letter if its sign is positive, and the
inverse of this voltage if the sign is negative.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358, Section 2.2; Dalfó,
Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of graphs, arXiv:1903.10776 -/
def sideVoltage (s : L × Bool) : G := if s.2 then S.voltage s.1 else (S.voltage s.1)⁻¹

/-- The **derived presentation** of a polygonal presentation with voltages in `G`. Its realisation
is the derived surface. There is a copy of each polygon and of each letter for each element of `G`.
The copy `(a, g)` of the letter `a` labels the side `a` of a polygon with the number `g` and the
side `a⁻¹` of a polygon with the number `g * v`, where `v` is the voltage of `a`. So the neighbour
of a polygon with the number `g` across a side has the number `g` times the voltage of this side.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358, Section 2.2; Dalfó,
Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of graphs, arXiv:1903.10776
Convention: sides with the same signed letter, which oriented surfaces do not have, are glued in each copy, whatever the voltage. -/
def derived : PolygonalPresentation (ι × G) (L × G) where
  word x := (S.word x.1).map fun s => ((s.1, if s.2 then x.2 else x.2 * S.sideVoltage s), s.2)
  word_ne_nil x h := S.word_ne_nil x.1 (List.map_eq_nil_iff.1 h)

/-- Forgetting the numbers of the polygons respects the gluing relations. -/
private theorem glue_of_derived {x y : Σ _ : ι × G, closedBall (0 : ℂ) 1} (h : S.derived.Glue x y) :
    S.Glue ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩ := by
  have base (s : S.derived.Side) : ∃ s₀ : S.Side, s₀.label = (s.label.1.1, s.label.2) ∧
      ∀ t, ⟨(s.point t).1.1, (s.point t).2⟩ = s₀.point t :=
    ⟨⟨s.1.1, s.2, s.2.2.trans_eq (List.length_map _)⟩,
      by simp [PolygonalPresentation.Side.label, derived],
      fun t => by simp [PolygonalPresentation.Side.point, derived]⟩
  obtain ⟨s, s', h, t, ht⟩ | ⟨s, s', h, t, ht⟩ := h <;>
    obtain ⟨⟨s₀, h₀, hs₀⟩, ⟨s₁, h₁, hs₁⟩⟩ := base s, base s' <;>
    rw [hs₀, hs₁]
  · exact .same s₀ s₁ (by rw [h₀, h₁, h]) t ht
  · exact .inverse s₀ s₁ (by rw [h₀, h₁, h]) t ht

/-- The **natural projection** of the derived surface onto the surface itself, which forgets the
numbers of the polygons.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: Schluchter, Cosets, voltages, and derived embeddings, arXiv:1411.4358, Section 2.2; Dalfó,
Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of graphs, arXiv:1903.10776 -/
def projection : C(S.derived.Realisation, S.Realisation) where
  toFun := Quot.map (fun x => ⟨x.1.1, x.2⟩) fun _ _ => S.glue_of_derived
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun x => continuous_sigmaMk (σ := fun _ => closedBall (0 : ℂ) 1) (i := x.1)

end VoltagePresentation

end Published2
