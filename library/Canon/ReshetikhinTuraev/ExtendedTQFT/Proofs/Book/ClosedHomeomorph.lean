/-
Closed 2-cells over homeomorphic 3-manifolds are equal.
-/
import Canon.Lemmas.Bordism.SignatureTwoHomSum
import Canon.Lemmas.BordismPresentation.Model.Proofs.HomeoEquiv

/-!
# Closed 2-cells and homeomorphisms

A connected closed 2-cell of the bordism bicategory is known by its 3-manifold up to
homeomorphism: it is enough that the homeomorphism is smooth and preserves the orientation at one
point.

## Main results

* `PlanarBook.mk_eq_mk_of_homeomorph`
-/

open Manifold BordismB BordismPresentation
open scoped Manifold ContDiff Topology

namespace FurtherProofs.PlanarBook

/-- **Closed 2-cells over homeomorphic connected 3-manifolds are equal**, if the homeomorphism is
smooth and preserves the orientation at one point. -/
theorem mk_eq_mk_of_homeomorph
    {W X : TwoBordism (BordismB.cylinder (.empty 1)) (BordismB.cylinder (.empty 1))}
    [ConnectedSpace W.carrier] (h : W.carrier ≃ₜ X.carrier) {x : W.carrier}
    (hx : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ h x)
    (ho : W.orientation.PreservesAt X.orientation h x) :
    TwoBordism.Class.mk W = TwoBordism.Class.mk X := by
  have : IsEmpty (ClosedOrientedManifold.empty 1).carrier := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (BordismB.cylinder (ClosedOrientedManifold.empty 1)).carrier :=
    isEmpty_cylinder_carrier _
  have hW := TwoBordism.boundarylessManifold_of_isEmpty W
  have hX := TwoBordism.boundarylessManifold_of_isEmpty X
  have hopen :
      {y | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 2)) ((𝓡∂ 1).prod (𝓡∂ 2)) ∞ h y} ∈ 𝓝 x := by
    obtain ⟨Φ, hΦx, hΦ⟩ := hx
    exact Filter.mem_of_superset (Φ.open_source.mem_nhds hΦx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨P, hP, hPc, hPs⟩ := exists_mem_nhds_isClosed_subset hopen
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eqOn_of_boundary (I := (𝓡∂ 1).prod (𝓡∂ 2)) (by simp) h
    (fun y => iff_of_true hW.isInteriorPoint hX.isInteriorPoint) hPc
    (fun y hy => absurd hW.isInteriorPoint hy) fun y hy => hPs hy
  have hΦx : W.orientation.PreservesAt X.orientation Φ x :=
    ho.congr_of_eventuallyEq (Filter.mem_of_superset hP fun y hy => (hΦ hy).symm)
  refine TwoBordism.Class.mk_eq_mk_iff.2 ⟨Φ, fun w => ?_, 1, one_pos, ?_, ?_, ?_, ?_⟩
  · exact hΦx.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun y _ => Φ.isLocalDiffeomorph y) (Set.mem_univ _) (Set.mem_univ _)
  all_goals exact fun p => isEmptyElim p.2

end FurtherProofs.PlanarBook
