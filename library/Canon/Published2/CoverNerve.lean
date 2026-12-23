import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.PartitionOfUnity

/-!
# The nerve of a covering

The nerve of a family of subsets `U i` of a set has a vertex for every nonempty set of the family
and a simplex for every finite number of these sets with a common point.

## Main definitions

* `Published2.coverNerve U`: the nerve, a simplicial complex on the indices.
* `Published2.coverNerve.realization U`: the nerve as a polyhedron whose vertices are unit vectors.
* `Published2.coverNerve.canonicalMap f hf`: the map into the nerve of a partition of unity.
-/

noncomputable section

namespace Published2

variable {ι X : Type*}

/-- The **nerve** of a family of subsets `U i` of a set: the simplicial complex whose simplices are
the nonempty finite sets of indices `i` for which the sets `U i` have a common point.

See more: segal-equivariant-k-theory p.18 -/
def coverNerve (U : ι → Set X) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ (⋂ i ∈ s, U i).Nonempty}
  isRelLowerSet_faces _ hs := ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.mono (Set.biInter_subset_biInter_left hts)⟩⟩

namespace coverNerve

open scoped Classical in
/-- The **geometric realisation** of the nerve of a family of subsets `U i` of a set, with the unit
vectors in the space of bounded families of numbers as its vertices.

See more: Gutev, Constructing selections stepwise over skeletons of nerves of covers, arXiv:1809.07745,
Section 2, (2.6); Gathmann, Algebraic Topology of Smooth Manifolds; Gallier, Notes on Convex Sets,
Polytopes, Polyhedra, arXiv:0805.0292
Convention: the unit vectors may lie in any space where they are linearly independent; the norm of this one makes the nerve a metric space. -/
def realization (U : ι → Set X) : Geometry.SimplicialComplex ℝ (lp (fun _ : ι => ℝ) ⊤) :=
  .ofAffineIndependent ((coverNerve U).map fun i => lp.single ⊤ i 1) <| by
    have h : LinearIndependent ℝ fun i : ι => (lp.single ⊤ i 1 : lp (fun _ : ι => ℝ) ⊤) :=
      .of_comp (LinearMap.pi fun i => lp.evalₗ (𝕜 := ℝ) (fun _ : ι => ℝ) ⊤ i)
        (Pi.linearIndependent_single_one ι ℝ)
    refine h.affineIndependent.range.mono (Set.iUnion₂_subset ?_)
    rintro _ ⟨s, -, rfl⟩
    simp

open scoped Classical in
/-- The combination of the unit vectors with the values of a partition of unity as weights lies in
the nerve. -/
theorem finsum_smul_mem [TopologicalSpace X] (f : PartitionOfUnity ι X) {U : ι → Set X}
    (hf : ∀ i, Function.support (f i) ⊆ U i) (x : X) :
    ∑ᶠ i, f i x • (lp.single ⊤ i 1 : lp (fun _ : ι => ℝ) ⊤) ∈ (realization U).space := by
  rw [← f.sum_finsupport_smul_eq_finsum fun i _ => lp.single ⊤ i 1]
  have hx := f.sum_finsupport (Set.mem_univ x)
  refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, ⟨f.finsupport x, ⟨?_, x, ?_⟩, rfl⟩, ?_⟩
  · exact Finset.nonempty_of_sum_ne_zero (hx.trans_ne one_ne_zero)
  · exact Set.mem_iInter₂.2 fun i hi => hf i ((f.mem_finsupport x).1 hi)
  · exact (convex_convexHull ℝ _).sum_mem (fun i _ => f.nonneg i x) hx fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hi)

open scoped Classical in
/-- The **canonical map** of a topological space into the nerve of a covering `U`, for a partition
of unity whose functions `f i` vanish outside of the sets `U i`: the point `x` goes to the
combination of the unit vectors with the weights `f i x`.

See more: Gutev, Constructing selections stepwise over skeletons of nerves of covers, arXiv:1809.07745,
Section 2, (2.6); Gathmann, Algebraic Topology of Smooth Manifolds; Gallier, Notes on Convex Sets,
Polytopes, Polyhedra, arXiv:0805.0292 -/
def canonicalMap [TopologicalSpace X] (f : PartitionOfUnity ι X) {U : ι → Set X}
    (hf : ∀ i, Function.support (f i) ⊆ U i) : C(X, (realization U).space) where
  toFun x := ⟨∑ᶠ i, f i x • lp.single ⊤ i 1, finsum_smul_mem f hf x⟩
  continuous_toFun := Continuous.subtype_mk
    (f.continuous_finsum_smul fun _ _ _ => continuousAt_const) _

end coverNerve

end Published2

end
