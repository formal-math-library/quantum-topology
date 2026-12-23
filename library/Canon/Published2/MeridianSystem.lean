/-
Meridian disks and cut-systems of a handlebody.
-/
import Canon.Manifold3.WeakReducibility
import Canon.StandardForms.Blanchfield
import Canon.Surface.Basic
import Canon.Surface.MappingClassGroup

/-!
# Cut-systems of a handlebody

A handlebody of genus `g` is cut into a ball along `g` disjoint disks.  The boundary circles of
such disks are curves on the boundary surface, and a system of them with linearly independent
classes, taken up to isotopy of the surface, determines the handlebody.

## Main definitions

* `Published2.MeridianSystem.IsMeridianDisk B D α`: the disk `D` is a meridian disk of `B` with the
  meridian curve `α`.
* `Published2.MeridianSystem.CutSystem g B Δ`: the cut-systems of the handlebody `B` of genus `g`
  with the distinguished disks `Δ`.
-/

open Set Topology

namespace Published2.MeridianSystem

section Disk

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The subset `D` is a **meridian disk** of the handlebody `B` in the smooth three-manifold `M`,
and `α` is its **meridian curve**: `D` is a smoothly embedded disk contained in `B`, with boundary
circle `α`, and it meets the boundary surface of `B` exactly in `α`.

See more: jtz-naturality-mapping-class p.120
Convention: the handlebody is a subset of a manifold without boundary, and its boundary surface is its frontier there; the definition makes sense for any subset `B`; the disk may meet the surface at any angle. -/
def IsMeridianDisk (B D α : Set M) : Prop :=
  Manifold3.IsSmoothDisc D α ∧ D ⊆ B ∧ D ∩ frontier B = α

end Disk

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (g : ℕ)
  (B : Set M) (Δ : Set (frontier B))

/-- The unordered collection `s` consists of `g` disjoint meridian curves on the boundary surface of
`B`, a closed surface of genus `g`; they miss the distinguished disks, with union `Δ`, and their
classes in the first homology of the surface are linearly independent. -/
def IsCollection (s : Set (Set (frontier B))) : Prop :=
  Surface.IsOfType (frontier B) g 0 0 ∧ ∃ c : Fin g → C(Circle, frontier B),
    s = range (fun i => range (c i)) ∧
    (∀ i, IsEmbedding (c i) ∧ (∃ D, IsMeridianDisk B D ((↑) '' range (c i))) ∧
      Disjoint (range (c i)) Δ) ∧
    (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
    LinearIndependent ℤ fun i => StandardForms.Blanchfield.curveClass (c i)

/-- Two collections are isotopic when an isotopy of the surface, fixed on the distinguished disks,
carries the curves of the one to those of the other. -/
@[instance_reducible]
def isotopySetoid : Setoid {s // IsCollection g B Δ s} where
  r s t := ∃ h ∈ Homeomorph.isotopicToOne (Homeomorph.fixing Δ), (h.1 '' ·) '' s.1 = t.1
  iseqv := by
    refine ⟨fun s => ⟨1, one_mem _, ?_⟩, ?_, ?_⟩
    · exact (image_congr fun α _ => image_id α).trans (image_id s.1)
    · rintro s t ⟨h, hh, hst⟩
      refine ⟨h⁻¹, inv_mem hh, ?_⟩
      rw [← hst, image_image]
      exact (image_congr fun α _ => h.1.toEquiv.symm_image_image α).trans (image_id s.1)
    · rintro s t u ⟨h, hh, hst⟩ ⟨k, hk, htu⟩
      refine ⟨k * h, mul_mem hk hh, ?_⟩
      rw [← htu, ← hst, image_image]
      exact image_congr fun α _ => image_comp k.1 h.1 α

/-- The **cut-systems** of the handlebody `B` of genus `g`: the isotopy classes of unordered
collections of `g` disjoint meridian curves that are linearly independent in the first homology of
the boundary surface and miss the distinguished disks, whose union is `Δ`.  All isotopies of the
surface are fixed on these disks.

See more: jtz-naturality-mapping-class p.120
Convention: `B` is a subset of a manifold without boundary and its surface the frontier there, of genus `g`; that `B` is a handlebody is left to the context; `Δ` is any subset of the surface and may be empty; isotopies run through homeomorphisms. -/
def CutSystem : Type :=
  Quotient (isotopySetoid g B Δ)

end Published2.MeridianSystem
