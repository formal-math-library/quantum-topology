/-
The interior of a manifold as its triangulated collapse without the vertices.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Ptolemy.Corners
import Canon.Topology.Triangulation.Ideal

/-!
# From a triangulation of the collapsed manifold into the manifold

Let a space glued from tetrahedra be the space got from a compact 3-manifold `M` by collapsing each
boundary component to a point. Off the cone points the collapse is a homeomorphism of the interior
of `M`. So if the vertices are exactly the cone points, the glued space less its vertices is the
interior of `M`. If vertices and cone points lie anywhere, there is still a map off them into `M`.

## Main definitions

* `TetrahedralGluing.toManifold`: the complement of the vertices as the interior of `M`.
* `TetrahedralGluing.excludedPoints`: the vertices and the points over cone points.
* `TetrahedralGluing.excludedMap`: the map from the complement of the excluded points to `M`.
-/

noncomputable section

open Set Topology
open scoped Manifold

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

namespace BoundaryCollapse

/-- The partial inverse of the collapse, defined off the cone points. -/
def interiorLift : BoundaryCollapse M → Option M :=
  open scoped Classical in
  Quot.lift (fun x => if x ∈ (𝓡∂ 3).boundary M then none else some x) fun x y h => by
    rw [if_pos h.1, if_pos (connectedComponentIn_subset _ _ h.2)]

lemma interiorLift_mk {x : M} (hx : x ∉ (𝓡∂ 3).boundary M) :
    interiorLift (Quot.mk _ x : BoundaryCollapse M) = some x :=
  if_neg hx

lemma preimage_conePoints :
    Quot.mk _ ⁻¹' conePoints M = (𝓡∂ 3).boundary M := by
  ext x
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨x, h, rfl⟩⟩
  by_contra hx
  have := congrArg interiorLift h
  rw [interiorLift_mk hx] at this
  simp [interiorLift, hy] at this

lemma isOpen_compl_conePoints : IsOpen (conePoints M)ᶜ := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage, preimage_compl, preimage_conePoints]
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  let Φ := chartAt (EuclideanHalfSpace 3) x
  have hx0 : (Φ x).1 0 ≠ 0 := fun e =>
    hx ((Brouwer.isBoundaryPoint_halfSpace_iff Φ (mem_chart_source _ x)).2 e)
  refine Filter.mem_of_superset ((Φ.isOpen_inter_preimage (isOpen_ne_fun
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val)
    continuous_const)).mem_nhds ⟨mem_chart_source _ x, hx0⟩) fun y hy hyb => ?_
  exact hy.2 ((Brouwer.isBoundaryPoint_halfSpace_iff Φ hy.1).1 hyb)

/-- Off the cone points the collapse is a homeomorphism from the interior. -/
def interiorHomeo (hopen : IsOpen (conePoints M)ᶜ) :
    ↥(Quot.mk _ ⁻¹' (conePoints M)ᶜ : Set M) ≃ₜ ↥(conePoints M)ᶜ :=
  let f := (conePoints M)ᶜ.restrictPreimage (Quot.mk _)
  have hq : IsQuotientMap f :=
    isQuotientMap_quot_mk.restrictPreimage_isOpen hopen
  have hinj : Function.Injective f := fun a b h => by
    have ha : a.1 ∉ (𝓡∂ 3).boundary M := fun h' => a.2 ⟨a.1, h', rfl⟩
    have hb : b.1 ∉ (𝓡∂ 3).boundary M := fun h' => b.2 ⟨b.1, h', rfl⟩
    have := congrArg interiorLift (congrArg Subtype.val h)
    simpa [f, interiorLift_mk ha, interiorLift_mk hb, Subtype.ext_iff] using this
  { toEquiv := Equiv.ofBijective f ⟨hinj, hq.surjective⟩
    continuous_toFun := hq.continuous
    continuous_invFun := hq.continuous_iff.2 <| by
      convert continuous_id using 1
      exact funext (Equiv.ofBijective f ⟨hinj, hq.surjective⟩).symm_apply_apply }

end BoundaryCollapse

lemma Supplements.BoundaryCollapse.isOpen_interior : IsOpen ((𝓡∂ 3).interior M) := by
  rw [← (𝓡∂ 3).compl_boundary, ← BoundaryCollapse.preimage_conePoints]
  exact BoundaryCollapse.isOpen_compl_conePoints.preimage continuous_quot_mk

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)

/-- The vertices and the points over cone points. -/
def excludedPoints : Set g.space :=
  g.idealVertices ∪ h ⁻¹' BoundaryCollapse.conePoints M

lemma notMem_conePoints_of_notMem_excludedPoints (z : ↥(g.excludedPoints h)ᶜ) :
    h z.1 ∉ BoundaryCollapse.conePoints M :=
  fun hz => z.2 (Or.inr hz)

lemma mk_symm_apply (z : ↥(g.excludedPoints h)ᶜ) :
    (Quot.mk _ ((BoundaryCollapse.interiorHomeo BoundaryCollapse.isOpen_compl_conePoints).symm
      ⟨h z.1, g.notMem_conePoints_of_notMem_excludedPoints h z⟩).1 : BoundaryCollapse M) = h z.1 :=
  congrArg Subtype.val ((BoundaryCollapse.interiorHomeo _).apply_symm_apply _)

/-- Off the vertices and the points over cone points the glued space is homeomorphic to the
interior of the manifold less the points over vertices: a point goes to the one interior point
over its image under `h`, and comes back by the collapse and `h⁻¹`. -/
def excludedComplementHomeo :
    ↥(g.excludedPoints h)ᶜ ≃ₜ ↥{x : M | x ∉ (𝓡∂ 3).boundary M ∧
      h.symm (Quot.mk _ x : BoundaryCollapse M) ∉ g.idealVertices} where
  toFun z := ⟨((BoundaryCollapse.interiorHomeo BoundaryCollapse.isOpen_compl_conePoints).symm
      ⟨h z.1, g.notMem_conePoints_of_notMem_excludedPoints h z⟩).1,
    fun hb => g.notMem_conePoints_of_notMem_excludedPoints h z ⟨_, hb, g.mk_symm_apply h z⟩,
    fun hx => z.2 (Or.inl (by rwa [g.mk_symm_apply h z, h.symm_apply_apply] at hx))⟩
  invFun x := ⟨h.symm (Quot.mk _ x.1), fun hm => hm.elim x.2.2 fun hc =>
    x.2.1 (BoundaryCollapse.preimage_conePoints.subset
      (show Quot.mk _ x.1 ∈ BoundaryCollapse.conePoints M from
        (h.apply_symm_apply (Quot.mk _ x.1)).subst (motive := (· ∈ _)) hc))⟩
  left_inv z := Subtype.ext <|
    (congrArg h.symm (g.mk_symm_apply h z)).trans (h.symm_apply_apply _)
  right_inv x := Subtype.ext <| by
    have hb : (Quot.mk _ x.1 : BoundaryCollapse M) ∉ BoundaryCollapse.conePoints M :=
      fun hc => x.2.1 (BoundaryCollapse.preimage_conePoints.subset hc)
    have e : (BoundaryCollapse.interiorHomeo BoundaryCollapse.isOpen_compl_conePoints).symm
        ⟨h (h.symm (Quot.mk _ x.1)), by rwa [h.apply_symm_apply]⟩ = ⟨x.1, hb⟩ :=
      (Homeomorph.symm_apply_eq _).2 (Subtype.ext (h.apply_symm_apply _))
    exact (congrArg Subtype.val e :)
  continuous_toFun := by fun_prop
  continuous_invFun :=
    (h.symm.continuous.comp (continuous_quot_mk.comp continuous_subtype_val)).subtype_mk _

/-- The map off the vertices and the points over cone points into the manifold. -/
def excludedMap : C(↥(g.excludedPoints h)ᶜ, M) :=
  ⟨fun z => (g.excludedComplementHomeo h z).1,
    continuous_subtype_val.comp (g.excludedComplementHomeo h).continuous⟩

/-- The glued space less its vertices is homeomorphic to the interior of the manifold, if under `h`
the vertices are exactly the cone points: off these the collapse, a homeomorphism of the interior,
is undone. -/
def complementHomeo (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) :
    ↥(g.idealVerticesᶜ) ≃ₜ ↥((𝓡∂ 3).interior M) :=
  (h.sets (by rw [← hv, preimage_compl, preimage_image_eq _ h.injective])).trans <|
    (BoundaryCollapse.interiorHomeo BoundaryCollapse.isOpen_compl_conePoints).symm.trans <|
      Homeomorph.setCongr (by
        rw [preimage_compl, BoundaryCollapse.preimage_conePoints, (𝓡∂ 3).compl_boundary])

/-- The triangulated `M̂` less its vertices as the interior of the compact 3-manifold `M`. Here `M̂`
is `M` with each boundary component collapsed to a point, `h` identifies it with the space `K` glued
from the tetrahedra, and the vertices of `K` are exactly the collapsed components. A point `z` of
`K` that is no vertex goes to the one point of `M` that the collapse takes to `h z`; this is a
homeomorphism onto the whole interior of `M`. The tetrahedra truncated at their vertices are then
glued to `M` itself, as `FurtherNotions.ToManifold.exists_homeomorph_eq_toManifold` shows.

See more: ghrs-1-efficient-triangulations p.7
See more: gtz-complex-volume-sl p.15
See more: gtz-complex-volume-sl p.5
Convention: corners deleted, as on ghrs p.7, not truncated, as on gtz p.15: K less vertices is M(K)'s interior. M is given by `h : K ≅ M̂` (gtz p.5); M ≅ M(K) is proved. Vertices must be exactly the cone points. Any gluing, any compact M charted in the half-space: finiteness, order, orientation don't enter. In full: K less vertices is the interior of M(K). M = M(K) is given by `h : K ≅ M̂` (gtz p.5). Cone points must be vertices, vertices cone points. -/
def toManifold [T2Space M] [CompactSpace M]
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) :
    {ι : C(↥(g.idealVerticesᶜ), M) // IsOpenEmbedding ι ∧ range ι = (𝓡∂ 3).interior M} :=
  ⟨⟨fun z => g.complementHomeo h hv z,
    continuous_subtype_val.comp (g.complementHomeo h hv).continuous⟩,
    Supplements.BoundaryCollapse.isOpen_interior.isOpenEmbedding_subtypeVal.comp
      (g.complementHomeo h hv).isOpenEmbedding,
    ((g.complementHomeo h hv).surjective.range_comp _).trans Subtype.range_coe⟩

end TetrahedralGluing

end
