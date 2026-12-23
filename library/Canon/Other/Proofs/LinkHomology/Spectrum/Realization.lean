import Canon.Other.Proofs.LinkHomology.Spectrum.BoxMap
import Canon.Other.Proofs.LinkHomology.Spectrum.Desuspension
import Canon.Other.Proofs.LinkHomology.Spectrum.HomotopyColimit
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# The realisation of a spatial refinement

A spatial refinement gives a homotopy coherent diagram of wedges of spheres on the cube. Its
extension by a point over the enlarged cube has a homotopy colimit, whose `k`-fold formal
desuspension is the realisation.
-/

namespace Canon

namespace LinkHomology

open scoped unitInterval

/-- The enlarged cube category: the cube with one further object `star`, which receives one
morphism from each vertex other than the zero vertex and none from that vertex, and has only
its identity morphism out of it. It is recorded as a poset, morphisms going downwards. -/
def CubePlus (n : ℕ) : Type := Option (CubeVertex n)

namespace CubePlus

variable {n : ℕ}

/-- A vertex of the cube as an object of the enlarged cube. -/
def vertex (v : CubeVertex n) : CubePlus n := some v

/-- The added object. -/
def star : CubePlus n := none

/-- There is a morphism from `b` to `a`. -/
def LE' (a b : CubePlus n) : Prop :=
  (∃ v w, a = vertex v ∧ b = vertex w ∧ v ≤ w) ∨
    (a = star ∧ ∀ v, b = vertex v → v ≠ ⊥)

instance instPartialOrder : PartialOrder (CubePlus n) where
  le := LE'
  le_refl a := by
    rcases a with - | v
    · exact .inr ⟨rfl, fun v h => nomatch h⟩
    · exact .inl ⟨v, v, rfl, rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with ⟨v, w, rfl, rfl, hvw⟩ | ⟨rfl, hb⟩
    · rcases hbc with ⟨w', x, hw, rfl, hwx⟩ | ⟨h, -⟩
      · cases hw; exact .inl ⟨v, x, rfl, rfl, hvw.trans hwx⟩
      · cases h
    · rcases hbc with ⟨w, x, rfl, rfl, hwx⟩ | ⟨rfl, hc⟩
      · refine .inr ⟨rfl, fun v hv hv0 => hb w rfl ?_⟩
        cases hv
        exact le_antisymm (hv0 ▸ hwx) bot_le
      · exact .inr ⟨rfl, hc⟩
  le_antisymm a b hab hba := by
    rcases hab with ⟨v, w, rfl, rfl, hvw⟩ | ⟨rfl, -⟩
    · rcases hba with ⟨w', v', hw, hv, hwv⟩ | ⟨h, -⟩
      · cases hw; cases hv; rw [le_antisymm hvw hwv]
      · cases h
    · rcases hba with ⟨w', v', -, hv, -⟩ | ⟨rfl, -⟩
      · cases hv
      · rfl

theorem vertex_le_vertex {v w : CubeVertex n} : vertex v ≤ vertex w ↔ v ≤ w := by
  refine ⟨?_, fun h => .inl ⟨v, w, rfl, rfl, h⟩⟩
  rintro (⟨v', w', hv, hw, h⟩ | ⟨h, -⟩)
  · cases hv; cases hw; exact h
  · cases h

theorem vertex_lt_vertex {v w : CubeVertex n} : vertex v < vertex w ↔ v < w := by
  simp only [lt_iff_le_not_ge, vertex_le_vertex]

theorem not_lt_star {a : CubePlus n} : ¬ a < star := by
  rintro ⟨h, h'⟩
  rcases h with ⟨v, w, -, hw, -⟩ | ⟨rfl, -⟩
  · cases hw
  · exact h' (.inr ⟨rfl, fun v hv => nomatch hv⟩)

theorem ne_star_of_lt {a b : CubePlus n} (h : a < b) : b ≠ star :=
  fun hb => not_lt_star (hb ▸ h)

/-- An element strictly above another, read as a vertex of the cube. -/
def toVertex (a : CubePlus n) (h : a ≠ star) : CubeVertex n :=
  a.get (Option.ne_none_iff_isSome.1 h)

theorem vertex_toVertex {a : CubePlus n} (h : a ≠ star) : vertex (a.toVertex h) = a :=
  Option.some_get _

theorem isChainBetween_toVertex {x : CubeVertex n} {y : CubeVertex n} {m : ℕ}
    {c : Fin m → CubePlus n} (hc : IsChainBetween (vertex x) c (vertex y)) :
    IsChainBetween x (fun i => (c i).toVertex (ne_star_of_lt (hc.2.2.1 i))) y := by
  refine ⟨vertex_lt_vertex.1 hc.1, fun i => ?_, fun i => ?_, fun i j h => ?_⟩ <;>
    rw [← vertex_lt_vertex, vertex_toVertex]
  exacts [hc.2.1 i, hc.2.2.1 i, by rw [vertex_toVertex]; exact hc.2.2.2 i j h]

end CubePlus

namespace SpatialRefinement

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- The space of the extended diagram at an object. -/
def diagramSpace (F : BurnsideCubeFunctor n) (k : ℕ) : CubePlus n → Type
  | some v => SphereWedge k (F.obj v)
  | none => PUnit

/-- The topology of the space of the extended diagram at an object. -/
instance diagramTopology : ∀ x : CubePlus n, TopologicalSpace (diagramSpace F k x)
  | some v => inferInstanceAs (TopologicalSpace (SphereWedge k (F.obj v)))
  | none => inferInstanceAs (TopologicalSpace PUnit)

/-- The base point of the space of the extended diagram at an object. -/
def diagramBase : ∀ x : CubePlus n, diagramSpace F k x
  | some _ => SphereWedge.base
  | none => PUnit.unit

/-- The box maps of one chain of cube vertices, as a continuous family. -/
noncomputable def vertexMap {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n}
    (hc : IsChainBetween u c w) :
    C((Fin m → I) × SphereWedge k (F.obj u), SphereWedge k (F.obj w)) :=
  ⟨fun q => SphereWedge.boxMap F.tgt (r.boxes hc q.1) q.2,
    SphereWedge.continuous_boxMap_family F.tgt (r.boxes hc).continuous⟩

/-- The maps of the extended diagram. -/
noncomputable def diagramMap : ∀ {x y : CubePlus n} {m : ℕ} {c : Fin m → CubePlus n},
    IsChainBetween x c y → C((Fin m → I) × diagramSpace F k x, diagramSpace F k y)
  | some _, some _, _, _, hc => r.vertexMap (CubePlus.isChainBetween_toVertex hc)
  | _, none, _, _, _ => @ContinuousMap.const _ _ _ (diagramTopology none) PUnit.unit
  | none, some _, _, _, hc => absurd hc.1 CubePlus.not_lt_star

theorem diagramMap_comp {u w : CubeVertex n} {z : CubePlus n} (hz : z ≠ CubePlus.star)
    {mb ma : ℕ} {cb : Fin mb → CubePlus n} {ca : Fin ma → CubePlus n}
    (hb : IsChainBetween (CubePlus.vertex u) cb z)
    (ha : IsChainBetween z ca (CubePlus.vertex w))
    (hb' : IsChainBetween u (fun j => (cb j).toVertex
      (CubePlus.ne_star_of_lt (hb.2.2.1 j))) (z.toVertex hz))
    (ha' : IsChainBetween (z.toVertex hz) (fun j => (ca j).toVertex
      (CubePlus.ne_star_of_lt (ha.2.2.1 j))) w)
    (tb : Fin mb → I) (ta : Fin ma → I) (p : SphereWedge k (F.obj u)) :
    r.diagramMap ha (ta, r.diagramMap hb (tb, p)) =
      SphereWedge.boxMap F.tgt (r.boxes ha' ta) (SphereWedge.boxMap F.tgt (r.boxes hb' tb) p) := by
  rcases z with - | v
  · exact absurd rfl hz
  · rfl

/-- The homotopy coherent diagram of a spatial refinement on the enlarged cube: a wedge of
`k`-spheres at each vertex with the box maps of the refinement, and a point at the added
object.

-/
noncomputable def diagram : HomotopyCoherentDiagram (CubePlus n) where
  space := diagramSpace F k
  topologicalSpace := diagramTopology
  base := diagramBase
  map := r.diagramMap
  map_base {x y m c} hc t := by
    rcases y with - | w
    · rfl
    rcases x with - | u
    · exact absurd hc.1 CubePlus.not_lt_star
    rfl
  map_one {x y m c} hc i t ht p := by
    rcases y with - | w
    · rfl
    rcases x with - | u
    · exact absurd hc.1 CubePlus.not_lt_star
    show SphereWedge.boxMap _ _ p = SphereWedge.boxMap _ _ p
    exact congrArg (SphereWedge.boxMap _ · p)
      (BoxSpace.ext (funext fun a => r.boxes_one (CubePlus.isChainBetween_toVertex hc) i t ht a))
  map_zero {x y m c} hc i t ht p := by
    rcases y with - | w
    · rfl
    rcases x with - | u
    · exact absurd hc.1 CubePlus.not_lt_star
    have hc' := CubePlus.isChainBetween_toVertex hc
    refine Eq.trans ?_ (r.diagramMap_comp (CubePlus.ne_star_of_lt (hc.2.2.1 i)) (hc.before i)
      (hc.after i) (hc'.before i) (hc'.after i) (t ∘ Fin.castLE i.isLt.le)
      (fun j => t ⟨i + 1 + j, by omega⟩) p).symm
    exact SphereWedge.boxMap_comp F.tgt F.tgt _ _ _ (F.comp (hc'.before i).1 (hc'.after i).1)
      (F.src_comp _ _) (F.tgt_comp _ _)
      (fun q => r.boxes_zero hc' i t ht q.1.2 q.1.1 q.2) p

/-- The points of the based space that underlies the realisation: the homotopy colimit of the
diagram of wedges of `k`-spheres extended by a point over the enlarged cube. -/
abbrev Realization : Type := r.diagram.Hocolim

/-- The base point of the homotopy colimit of the extended diagram. -/
noncomputable def Realization.basePoint : r.Realization :=
  HomotopyCoherentDiagram.Hocolim.basePoint r.diagram

/-- The realisation of a `k`-dimensional spatial refinement as a spectrum: the `k`-fold formal
desuspension of the suspension spectrum of the based space that is the homotopy colimit of the
extended diagram.



-/
noncomputable def realization : DesuspendedSpace where
  space := r.Realization
  topologicalSpace := inferInstance
  base := Realization.basePoint r
  shift := k

end SpatialRefinement

end LinkHomology

end Canon
