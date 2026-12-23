import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Marked.ClopenPart
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.LinkSpan
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.FanModel
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.InteriorPart
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra

/-!
# Parts of marked surfaces that carry links

A link of a marked surface has its ends on boundary circles with marked points and otherwise runs
through the interior away from the marked points. So a link with its ends in an open part that
leaves out only interior marked points and whole boundary circles stays in the part through every
isotopy. If the part holds every marked point of the boundary, it holds the ends of every link.

## Main definitions

* `Canon.MarkedSurface.CarriesLinks`: the open part leaves out nothing else;
* `Canon.MarkedSurface.IsLinkIn`: the links with their ends in the part.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

variable (S : MarkedSurface) (U : Opens S.carrier)

/-- The open part leaves out only marked points of the interior and whole boundary circles. -/
def CarriesLinks : Prop :=
  ∀ x ∉ U, (x ∈ S.marked ∧ x ∉ S.boundary) ∨
    (x ∈ S.boundary ∧ ∀ y ∈ connectedComponentIn S.boundary x, y ∉ U)

/-- A link with its ends in the part. -/
def IsLinkIn (α : StatedTangle S.punctured) : Prop :=
  S.IsLink α ∧ ∀ p, (α.endPoint p).proj.1 ∈ S.puncturedPart U

variable {S U}

lemma isBoundaryPoint_punctured_iff {x : S.punctured} :
    (𝓡∂ 2).IsBoundaryPoint x ↔ (x : S.carrier) ∈ S.boundary :=
  ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val

lemma isInteriorPoint_punctured_iff {x : S.punctured} :
    (𝓡∂ 2).IsInteriorPoint x ↔ (x : S.carrier) ∉ S.boundary := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, isBoundaryPoint_punctured_iff]

/-- The ends of a link lie on circles with marked points. -/
lemma IsLink.hasMarkedCircle {α : StatedTangle S.punctured} (h : S.IsLink α) (p : α.End) :
    HasMarkedCircle (α.endPoint p).proj.1 :=
  h.2 p

/-- Plus signs everywhere make isotopic tangles isotopic stated tangles. -/
lemma isIsotopic_plus {T T' : Tangle S.punctured} (h : T.IsIsotopic T') :
    StatedTangle.IsIsotopic (⟨T, fun _ => 1⟩ : StatedTangle S.punctured) ⟨T', fun _ => 1⟩ :=
  (Tangle.IsIsotopic.exists_endEquiv_sameBoundaryEdge h).choose_spec.2 fun _ => 1

namespace CarriesLinks

variable (hU : S.CarriesLinks U)
include hU

/-- An interior point that is not marked lies in the part. -/
lemma mem_of_notMem_boundary {x : S.punctured} (hx : (x : S.carrier) ∉ S.boundary) :
    (x : S.carrier) ∈ U := by
  by_contra h
  rcases hU _ h with ⟨hm, -⟩ | ⟨hb, -⟩
  exacts [x.2 hm, hx hb]

/-- A boundary circle that meets the part lies in it. -/
lemma component_subset {x : S.carrier} (hx : x ∈ U) :
    connectedComponentIn S.boundary x ⊆ U := by
  intro y hy
  by_contra h
  rcases hU _ h with ⟨-, hb⟩ | ⟨-, hc⟩
  · exact hb (connectedComponentIn_subset _ _ hy)
  · exact hc x (connectedComponentIn_eq hy ▸ mem_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)) hx

/-- The unmarked points of the part contain every boundary edge that they meet. -/
lemma isEdgeSaturated : IsEdgeSaturated (S.puncturedPart U) := by
  intro x y h hx
  have hsub : Subtype.val '' connectedComponentIn ((𝓡∂ 2).boundary S.punctured) x ⊆ S.boundary :=
    image_subset_iff.2 fun z hz =>
      isBoundaryPoint_punctured_iff.1
        (connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) x hz)
  have hxy : (y : S.carrier) ∈ connectedComponentIn S.boundary (x : S.carrier) :=
    (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn h.mem_boundary)) hsub (mem_image_of_mem _ h)
  by_contra hy
  rcases hU _ hy with ⟨hm, -⟩ | ⟨-, hc⟩
  · exact y.2 hm
  · refine hc x (connectedComponentIn_eq hxy ▸ mem_connectedComponentIn ?_) hx
    exact isBoundaryPoint_punctured_iff.1 h.mem_boundary

/-- The unmarked points of the part contain the interior of the punctured surface. -/
lemma interior_subset : (𝓡∂ 2).interior S.punctured ⊆ S.puncturedPart U := fun _ hx =>
  hU.mem_of_notMem_boundary (isInteriorPoint_punctured_iff.1 hx)

/-- Where the part holds the marked points of the boundary, it holds the ends of every link. -/
lemma isLinkIn (hm : ∀ b ∈ S.marked, b ∈ S.boundary → b ∈ U) {α : StatedTangle S.punctured}
    (hα : S.IsLink α) : S.IsLinkIn U α := by
  refine ⟨hα, fun p => ?_⟩
  obtain ⟨b, hb, hbp⟩ := hα.hasMarkedCircle p
  refine hU.component_subset (hm b hb (connectedComponentIn_subset _ _ hbp)) ?_
  rw [← connectedComponentIn_eq hbp]
  exact mem_connectedComponentIn
    (isBoundaryPoint_punctured_iff.1 (α.isTangleBand.end_boundary p.1 p.2))

/-- Isotopy keeps the ends of a link in the part. -/
lemma isLinkIn_of_isIsotopic {α β : StatedTangle S.punctured} (hα : S.IsLinkIn U α)
    (h : α.IsIsotopic β) : S.IsLinkIn U β := by
  obtain ⟨f, hf, -⟩ := Tangle.IsIsotopic.exists_endEquiv_sameBoundaryEdge
    (T := α.toTangle) (T' := β.toTangle) h.toTangle
  refine ⟨hα.1.of_isIsotopic h, fun q => ?_⟩
  obtain ⟨p, rfl⟩ := f.surjective q
  exact hU.isEdgeSaturated (hf p) (hα.2 p)

/-- A positive plane chart of the punctured surface has its image in the part. -/
lemma mem_planeChart {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart S.puncturedOrientation ψ) (p : EuclideanSpace ℝ (Fin 2)) :
    ψ p ∈ S.puncturedPart U :=
  hU.mem_of_notMem_boundary (isInteriorPoint_punctured_iff.1
    ((hψ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (StatedCharacter.bijective_of_isPositiveFrame (hψ.2.2 p)).2
      BoundarylessManifold.isInteriorPoint))

end CarriesLinks

end Canon.MarkedSurface

end
