/-
The action of the mapping class group on the curve graph.
-/
import Canon.Surface.CurveGraph
import Canon.Surface.Homeotopy
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The action of the mapping class group on the curve graph

The mapping class group of a surface `S` without boundary is `Surface.HomeoMod o ∅`, the group of
orientation-preserving homeomorphisms up to isotopy.  Isotopic homeomorphisms send a curve to
isotopic curves, so the action of the homeomorphisms on the curve graph descends to this group.

## Main definitions

* `Surface.curveGraphAction o`: the action of the mapping class group on the curve graph.
-/

open scoped Manifold

namespace Surface

/-- A homeomorphism isotopic to the identity fixes every class of curves. -/
theorem curveGraphMap_eq_one {S : Type*} [TopologicalSpace S] {G : Subgroup (S ≃ₜ S)}
    {g : S ≃ₜ S} (hg : Homeomorph.IsotopicThrough G g 1) :
    curveGraphMap S g = 1 := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hg.symm
  choose k _ hk using hF
  refine RelIso.ext fun a => ?_
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  refine Subtype.ext (Quot.sound ?_).symm
  refine ⟨fun p => F (p.1, p.2.1), by fun_prop, fun t => ?_, fun x => h0 x.1, ?_⟩
  · have he : (fun x : C => F (t, x.1)) = k t ∘ Subtype.val := funext fun x => (hk t x.1).symm
    show Topology.IsEmbedding fun x : C => F (t, x.1)
    rw [he]
    exact (k t).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, (h1 x.1).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, h1 x⟩

/-- Two members of a group of homeomorphisms in one class up to isotopy act equally. -/
theorem curveGraphMap_eq_of_mk_eq {S : Type*} [TopologicalSpace S] {G : Subgroup (S ≃ₜ S)}
    {φ ψ : G} (h : (φ : G ⧸ Homeomorph.isotopicToOne G) = (ψ : G ⧸ Homeomorph.isotopicToOne G)) :
    curveGraphMap S φ.1 = curveGraphMap S ψ.1 := by
  have h1 : curveGraphMap S (φ⁻¹ * ψ).1 = 1 :=
    curveGraphMap_eq_one (Homeomorph.mem_isotopicToOne.1 (QuotientGroup.eq.1 h))
  rwa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, inv_mul_eq_one] at h1

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S]

/-- The automorphism of the curve graph by a mapping class, computed with any representative `φ`:
it sends the class of a curve `C` to the class of `φ '' C`. -/
noncomputable def HomeoMod.curveGraphAut (o : Manifold.Orientation (𝓡 2) S)
    (f : HomeoMod o (∅ : Set S)) : curveGraph S ≃g curveGraph S :=
  Quotient.liftOn' f (fun φ => curveGraphMap S φ.1) fun _ _ h =>
    curveGraphMap_eq_of_mk_eq (Quotient.sound' h)

/-- The mapping class group of an oriented surface without boundary acts on the curve graph by
graph automorphisms: the class of a homeomorphism `φ` sends the class of a curve `C` to the class
of `φ '' C`.

See more: standard textbooks
Convention: S is a 2-manifold without boundary, punctures being no points of it; mapping classes are orientation-preserving homeomorphisms up to isotopy, free to permute the punctures. -/
noncomputable def curveGraphAction (o : Manifold.Orientation (𝓡 2) S) :
    HomeoMod o (∅ : Set S) →* (curveGraph S ≃g curveGraph S) where
  toFun := HomeoMod.curveGraphAut o
  map_one' := map_one (curveGraphMap S)
  map_mul' f g := Quotient.inductionOn₂' f g fun φ ψ => map_mul (curveGraphMap S) φ.1 ψ.1

end Surface
