import Canon.Published2.CutSets
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Cut sets of a space that is given by its continuous families

A space, such as a space of manifolds, can be described by its continuous families: by a presheaf on
topological spaces, whose elements over `P` are the continuous maps from `P` to the space. This file
describes in the same way the simplicial space of discrete cut sets of such a space.

* `Published2.CutSets.DiscreteCutFamily F Z q P`: the families of discrete cut sets with parameters
  in `P`.
* `Published2.CutSets.discreteCutFamilies F Z`: the simplicial space that they describe.
-/

namespace Published2.CutSets

open CategoryTheory Opposite

universe w

variable {k : ℕ}

/-- A continuous family of **discrete cut sets** with `q + 1` levels, with parameters in `P`, for a
space that is given by the presheaf `F` of its continuous families, and for a set `Z` of critical
levels in `ℝ^k` of its points, the families over a point. It is a family in `F` with levels that
depend on the parameter in a locally constant way; at every parameter they form a cut set.

See more: bokstedt-madsen-cobordism-category-waldhausen p.3
Convention: the space is given by its continuous families, in place of an underlying set with a topology. -/
@[ext]
structure DiscreteCutFamily (F : TopCat.{0}ᵒᵖ ⥤ Type w)
    (Z : Set (F.obj (op (TopCat.of PUnit)) × (Fin k → ℝ))) (q : ℕ) (P : TopCat.{0}) where
  /-- The family of points. -/
  family : F.obj (op P)
  /-- The levels at the parameters. -/
  levels : LocallyConstant P (Fin (q + 1) → Fin k → ℝ)
  /-- At every parameter the levels form a cut set. -/
  mem_cutSets (p : P) :
    (F.map (TopCat.ofHom (.const PUnit p)).op family, levels p) ∈ cutSets Z q

/-- The **simplicial space of discrete cut sets**, for a space that is given by the presheaf `F` of
its continuous families, and for a set `Z` of critical levels in `ℝ^k` of its points. The space of
its `q`-simplices is given by the continuous families of discrete cut sets with `q + 1` levels. The
simplicial operators omit and repeat levels.

See more: bokstedt-madsen-cobordism-category-waldhausen p.3
Convention: spaces are given by their continuous families, in place of an underlying set with a topology. -/
def discreteCutFamilies (F : TopCat.{0}ᵒᵖ ⥤ Type w)
    (Z : Set (F.obj (op (TopCat.of PUnit)) × (Fin k → ℝ))) :
    SimplicialObject (TopCat.{0}ᵒᵖ ⥤ Type w) where
  obj n :=
    { obj := fun P => DiscreteCutFamily F Z n.unop.len P.unop
      map := fun f => ↾fun s =>
        { family := F.map f s.family
          levels := s.levels.comap f.unop.hom
          mem_cutSets := fun p => by
            have h := s.mem_cutSets (f.unop p)
            rw [← Functor.map_comp_apply]
            exact h }
      map_id := fun P => by
        ext s
        · exact F.map_id_apply _ s.family
        · rfl
      map_comp := fun f g => by
        ext s
        · exact F.map_comp_apply _ _ s.family
        · rfl }
  map g :=
    { app := fun P => ↾fun s =>
        { family := s.family
          levels := s.levels.map (· ∘ g.unop.toOrderHom)
          mem_cutSets := fun p => ⟨(s.mem_cutSets p).1.comp g.unop.toOrderHom.monotone,
            fun _ _ => (s.mem_cutSets p).2 _ _⟩ } }

end Published2.CutSets
