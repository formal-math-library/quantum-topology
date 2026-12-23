/-
Full subcomplexes of an ordered simplicial complex.
-/
import Canon.Topology.PiecewiseLinear.SimplicialManifold

/-!
# Full subcomplexes

A subcomplex is full when it contains every simplex all of whose vertices it contains.  It is then
determined by its vertices.  This file describes them by an injective map onto these vertices.

## Main definitions

* `Published2.fullSubcomplex K f`: the full subcomplex of `K` on the vertices `f v`.
-/

namespace Published2

variable {V W : Type*}

/-- The *full subcomplex* of an ordered simplicial complex `K` on the vertices `f v`, for an
injective map `f`.  Its vertices are named `v` instead of `f v`: a set of them is a simplex when its
image is a simplex of `K`, and they are ordered like their images.

See more: standard textbooks -/
def fullSubcomplex (K : OrderedSimplicialComplex W) (f : V ↪ W) : OrderedSimplicialComplex V where
  faces := {s | s.map f ∈ K.faces}
  isRelLowerSet_faces := fun _ hs => ⟨Finset.map_nonempty.1 (K.isRelLowerSet_faces hs).1,
    fun _ hts ht => (K.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hts) (ht.map)⟩
  lt v w := K.lt (f v) (f w)
  exists_mem_of_lt {v w} h := by
    classical
    obtain ⟨s, hs, hv, hw⟩ := K.exists_mem_of_lt h
    refine ⟨{v, w}, (K.isRelLowerSet_faces hs).2 ?_ ((Finset.insert_nonempty _ _).map),
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    rw [Finset.map_insert, Finset.map_singleton]
    exact Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)
  irrefl v := K.irrefl (f v)
  trans s hs u hu v hv w hw := K.trans _ hs _ (Finset.mem_map_of_mem f hu) _
    (Finset.mem_map_of_mem f hv) _ (Finset.mem_map_of_mem f hw)
  total s hs v hv w hw hvw := K.total _ hs _ (Finset.mem_map_of_mem f hv) _
    (Finset.mem_map_of_mem f hw) (f.injective.ne hvw)

end Published2
