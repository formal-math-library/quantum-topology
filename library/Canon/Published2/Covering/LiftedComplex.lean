/-
The triangulation of a covering space obtained by lifting the simplices of the base.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The lifted triangulation of a covering

Let `p : E → |K|` be a covering of the polyhedron of a simplicial complex `K`.  A closed simplex of
`K` is simply connected, so it lifts to `E`, once through each point above one of its vertices.  The
lifts are the simplices of a triangulation of `E`.

## Main definitions

* `Published2.Covering.liftedComplex K p`: the simplicial complex of the lifted simplices.
-/

namespace Published2.Covering

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {E : Type*} [TopologicalSpace E]

/-- The **lifted triangulation** of a covering `p : E → |K|` of the polyhedron of a simplicial
complex `K`, as an abstract simplicial complex.  Its vertices are the points of `E` above the
vertices of `K`.  A finite set of them is a simplex if it is the set of vertices of a lift of a
closed simplex of `K`: there are a simplex `s` of `K` and a continuous map `σ : |s| → E` with
`p (σ x) = x` that carries the vertices of `s` onto the set.

See more: neumann-yang-bloch-invariants-hyperbolic p.9
Convention: defined for any map `p` of a space into the polyhedron; the map of the source is a covering away from the ideal vertices, above which the lifts of a simplex share a vertex. -/
def liftedComplex (K : Geometry.SimplicialComplex ℝ V) (p : E → K.space) :
    AbstractSimplicialComplex {e : E // (p e : V) ∈ K.vertices} where
  faces := {t | ∃ s ∈ K.faces, ∃ σ : C(convexHull ℝ (s : Set V), E), (∀ x, (p (σ x) : V) = x) ∧
    ∀ e, e ∈ t ↔ ∃ x : convexHull ℝ (s : Set V), (x : V) ∈ s ∧ σ x = e}
  isRelLowerSet_faces := by
    classical
    rintro t ⟨s, hs, σ, hσ, ht⟩
    refine ⟨?_, fun u hut hu => ?_⟩
    · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
      have hx := hσ ⟨v, subset_convexHull ℝ _ hv⟩
      refine ⟨⟨_, Set.mem_of_eq_of_mem hx ?_⟩, (ht _).2 ⟨_, hv, rfl⟩⟩
      exact K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    · have hus : u.image (fun e => (p e.1 : V)) ⊆ s := by
        refine Finset.image_subset_iff.2 fun e he => ?_
        obtain ⟨x, hx, hxe⟩ := (ht e).1 (hut he)
        rwa [← hxe, hσ]
      refine ⟨_, K.down_closed hs hus (hu.image _),
        σ.comp ⟨Set.inclusion (convexHull_mono hus), continuous_inclusion _⟩, fun x => hσ _,
        fun e => ⟨fun he => ?_, ?_⟩⟩
      · obtain ⟨x, -, hxe⟩ := (ht e).1 (hut he)
        have hxv : (p e.1 : V) = x := hxe ▸ hσ x
        have hv := Finset.mem_image_of_mem (fun e => (p e.1 : V)) he
        refine ⟨⟨_, subset_convexHull ℝ _ hv⟩, hv, Eq.trans (congrArg σ (Subtype.ext hxv)) hxe⟩
      · rintro ⟨x, hx, hxe⟩
        obtain ⟨e', he', hex⟩ := Finset.mem_image.1 hx
        obtain ⟨y, -, hye⟩ := (ht e').1 (hut he')
        have hxy : (y : V) = x := (hσ y).symm.trans (hye ▸ hex)
        rwa [Subtype.ext (hxe.symm.trans ((congrArg σ (Subtype.ext hxy.symm)).trans hye))]
  singleton_mem e := by
    refine ⟨{(p e.1 : V)}, e.2, ContinuousMap.const _ e.1, fun x => ?_, fun e' => ?_⟩
    · exact (by simpa using x.2 : (x : V) = p e.1).symm
    · simp [Subtype.ext_iff, eq_comm]

end Published2.Covering
