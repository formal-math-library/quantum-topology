/-
The triangulations of the cusps of an ideal triangulation and their first homology.
-/
import Canon.KnotResurgence.CuspLoop
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Cusp triangulations

The truncation triangles of an ideal triangulation triangulate the cusp tori: the triangle `(t, a)`
at the vertex `a` of the tetrahedron `t` has a corner `(t, a, c)` on each edge `{a, c}` of `t`, and
a side `(t, a, b)` in each face opposite to a vertex `b ≠ a`.  Throughout, a tetrahedron is
positively oriented by the numbering of its vertices, and a cusp torus is oriented as seen from
the cusp: if `(a, b, c, d)` is an even ordering, then `b`, `d`, `c` follow each other anticlockwise
around the triangle at `a`.

The first homology of the cusp tori is the homology of the cell structure dual to the cusp
triangulation: a 1-cycle gives every side of every triangle its flux, the number of crossings out
of the triangle less those into it, and the boundary of the 2-cell at a vertex is the circle that
links the vertex anticlockwise.

## Main definitions

* `TuraevViro.GluedTetrahedra.Cusp`, `TuraevViro.GluedTetrahedra.CuspVertex`: the cusps and the
  vertices of their triangulations.
* `TuraevViro.GluedTetrahedra.IsTorusCusped`: ideal triangulations all of whose cusps are tori.
* `TuraevViro.GluedTetrahedra.peripheralCycles`, `TuraevViro.GluedTetrahedra.peripheralBoundaries`,
  `TuraevViro.GluedTetrahedra.PeripheralHomology`: the first homology of the cusp tori.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The cusps of an ideal triangulation: the vertices of its tetrahedra up to the identifications
made by the gluings of the faces.  The graph with the cusps as vertices and the edges of the
triangulation as edges is the graph `G` of Garoufalidis, Hodgson, Rubinstein and Segerman.

See more: ghrs-1-efficient-triangulations p.20
Convention: the classes are defined for every gluing; they are the cusps when all vertices are ideal. -/
def Cusp : Type :=
  Quot T.VertexStep

/-- The cusp of the vertex `a` of the tetrahedron `t`. -/
def cuspAt (t : T.Tet) (a : Fin 4) : T.Cusp :=
  Quot.mk _ (t, a)

instance : Finite T.Cusp :=
  inferInstanceAs (Finite (Quot _))

instance : Fintype T.Cusp :=
  Fintype.ofFinite _

/-- The corners of the truncation triangles: the corner `(t, a, c)` of the triangle at the vertex
`a` of `t` lies on the edge `{a, c}`. -/
abbrev Corner : Type :=
  {x : T.Tet × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2}

/-- One gluing step on corners: across a face the corner `(t, a, c)` goes to the image of `a` and
`c` under the gluing map. -/
def CornerStep (x y : T.Corner) : Prop :=
  ∃ f : T.Face, x.1.1 = (T.side (f, false)).1 ∧ x.1.2.1 ≠ (T.side (f, false)).2 ∧
    x.1.2.2 ≠ (T.side (f, false)).2 ∧
      y.1 = ((T.side (f, true)).1, T.perm f x.1.2.1, T.perm f x.1.2.2)

/-- The vertices of the cusp triangulation: the corners of the truncation triangles up to the
gluings, that is, the ends of the edges of the triangulation.

See more: ghrs-1-efficient-triangulations p.19 -/
def CuspVertex : Type :=
  Quot T.CornerStep

instance : Finite T.CuspVertex :=
  inferInstanceAs (Finite (Quot T.CornerStep))

instance : Fintype T.CuspVertex :=
  Fintype.ofFinite _

/-- The vertex of the cusp triangulation at a corner. -/
def vertexAt (x : T.Corner) : T.CuspVertex :=
  Quot.mk _ x

/-- The cusp on which a vertex of the cusp triangulation lies. -/
def CuspVertex.cusp (v : T.CuspVertex) : T.Cusp :=
  Quot.lift (fun x : T.Corner => T.cuspAt x.1.1 x.1.2.1)
    (fun x y ⟨f, hx, ha, _, hy⟩ => Quot.sound <| by
      have : T.VertexStep (x.1.1, x.1.2.1) (y.1.1, y.1.2.1) := ⟨f, hx, ha, by rw [hy]⟩
      tauto) v

open Classical in
/-- An **oriented ideal triangulation with torus cusps**, each tetrahedron numbered positively:
all vertices are ideal, the gluings respect the orientations given by the numberings of the
vertices, and the triangulated surface at every cusp has Euler characteristic zero, so that,
being closed, connected and oriented, it is a torus: it has half as many vertices as triangles.

See more: ghrs-1-efficient-triangulations p.7
See more: ghrs-1-efficient-triangulations p.8
Convention: each tetrahedron is identified with the oriented standard simplex by its numbering, preserving orientation, so an orientable gluing numbered incoherently is renumbered first; the torus is recognised by Euler characteristic `V - E + F = V - F / 2` (classification of surfaces, not proved here). -/
def IsTorusCusped : Prop :=
  T.IsOrientedIdeal ∧ ∀ h : T.Cusp,
    2 * #{v : T.CuspVertex | CuspVertex.cusp T v = h} = #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = h}

/-- The flux through the sides of the dual boundary of weights `w` on corners: through the side
of the triangle at `a` that joins the corners `c` and `d`, for an even ordering `(a, b, c, d)`,
it is `w c - w d`. -/
def sideFlux (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (a b : Fin 4) : ℤ :=
  ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b, (w t a (π 2) - w t a (π 3))

/-- The **1-cycles on the cusp tori**: integers `φ (t, a, b)` at the sides of the truncation
triangles, the outward fluxes, with sum zero in each triangle, and with opposite values on the two
sides glued to each other.  The boundary has truncation triangles at the ideal vertices only, so
there is no flux at any other vertex.

See more: ghrs-1-efficient-triangulations p.20
Convention: cycles of the cell structure dual to the cusp triangulation; the flux is positive out of the triangle; the unused entries, those `φ (t, a, a)` and those at vertices that are not ideal, are zero. -/
def peripheralCycles : AddSubgroup (T.Tet → Fin 4 → Fin 4 → ℤ) where
  carrier := {φ | (∀ t a, φ t a a = 0) ∧ (∀ t a, ∑ b, φ t a b = 0) ∧
    (∀ f a, a ≠ (T.side (f, false)).2 →
      φ (T.side (f, true)).1 (T.perm f a) (T.side (f, true)).2 =
        -φ (T.side (f, false)).1 a (T.side (f, false)).2) ∧
    ∀ t a b, ¬T.ideal t a → φ t a b = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro φ ψ ⟨h₁, h₂, h₃, h₄⟩ ⟨k₁, k₂, k₃, k₄⟩
    exact ⟨fun t a => by simp [h₁, k₁], fun t a => by simp [sum_add_distrib, h₂, k₂],
      fun f a ha => by simp [h₃ f a ha, k₃ f a ha, add_comm],
      fun t a b h => by simp [h₄ t a b h, k₄ t a b h]⟩
  neg_mem' := by
    rintro φ ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨fun t a => by simp [h₁], fun t a => by simp [h₂], fun f a ha => by simp [h₃ f a ha],
      fun t a b h => by simp [h₄ t a b h]⟩

/-- A weight at each vertex of the cusp triangulation, read at the corners. -/
def vertexWeight (u : T.CuspVertex → ℤ) (t : T.Tet) (a c : Fin 4) : ℤ :=
  if h : a ≠ c then u (T.vertexAt ⟨(t, a, c), h⟩) else 0

/-- The **boundaries among the 1-cycles on the cusp tori**: for an oriented ideal triangulation,
the combinations of the anticlockwise circles that link the vertices of the cusp triangulations.

See more: ghrs-1-efficient-triangulations p.19
Convention: domain: oriented ideal gluings (`IsOrientedIdeal`), the source's oriented setting; there each tetrahedron is positive by its numbering and a vertex circle, anticlockwise seen from the cusp, is the boundary of its dual 2-cell; for other gluings the same sums stand as a default, without that meaning. -/
def peripheralBoundaries : AddSubgroup (T.Tet → Fin 4 → Fin 4 → ℤ) where
  carrier := Set.range fun u => T.sideFlux (T.vertexWeight u)
  zero_mem' := ⟨0, by ext; simp [sideFlux, vertexWeight]⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u + v, ?_⟩
    ext t a b
    simp only [sideFlux, vertexWeight, Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun π _ => ?_
    split_ifs <;> ring
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    refine ⟨-u, ?_⟩
    ext t a b
    simp only [sideFlux, vertexWeight, Pi.neg_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun π _ => ?_
    split_ifs <;> ring

/-- The **peripheral homology** `H₁(∂M; ℤ)` of an oriented ideal triangulation: the first homology
of its cusp tori, as cycles modulo boundaries on the dual cell structure of the cusp triangulations.

See more: ghrs-1-efficient-triangulations p.20
Convention: cellular homology (equal to the singular one, not proved); domain: oriented ideal gluings (`IsOrientedIdeal`), as the source's `M` is oriented; for other gluings the cycles modulo the sums of vertex circles among them stand as a default, not the homology of the boundary. -/
abbrev PeripheralHomology : Type :=
  T.peripheralCycles ⧸ T.peripheralBoundaries.addSubgroupOf T.peripheralCycles

end TuraevViro.GluedTetrahedra

end
