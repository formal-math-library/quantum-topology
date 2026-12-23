import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Reduced
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Müller's basis from the components

Müller's basis of the reduced stated skein algebra of a disjoint union consists of the tensor
products of the bases of the parts. So Müller's basis theorem holds for all marked surfaces as soon
as it holds for the connected ones.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.signedMullerBasis_of_parts`;
* `Canon.Skein.ReducedStatedSkeinAlgebra.signedMullerBasis_of_connected`.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.ReducedStatedSkeinAlgebra

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- Müller's basis theorem holds for a marked surface if it holds for two complementary closed
and open parts. -/
theorem signedMullerBasis_of_parts (S : MarkedSurface) {W W' : Opens S.carrier}
    (hW : IsClosed (W : Set S.carrier)) (hW' : IsClosed (W' : Set S.carrier))
    (hWW' : IsCompl (W : Set S.carrier) W')
    (h : LinearIndepOn R id (signedMullerBasis (S.restrictClopen W hW) u) ∧
      Submodule.span R (signedMullerBasis (S.restrictClopen W hW) u) = ⊤)
    (h' : LinearIndepOn R id (signedMullerBasis (S.restrictClopen W' hW') u) ∧
      Submodule.span R (signedMullerBasis (S.restrictClopen W' hW') u) = ⊤) :
    LinearIndepOn R id (signedMullerBasis S u) ∧
      Submodule.span R (signedMullerBasis S u) = ⊤ := by
  obtain ⟨e, he, he'⟩ := exists_tensorEquiv S u (R := R) hW hW' hWW'
  let b := Module.Basis.mk h.1.linearIndependent (by
    simpa only [id_eq, Subtype.range_coe_subtype, ofPred_mem_eq] using h.2.ge)
  let b' := Module.Basis.mk h'.1.linearIndependent (by
    simpa only [id_eq, Subtype.range_coe_subtype, ofPred_mem_eq] using h'.2.ge)
  let T := (b.tensorProduct b').map e.symm.toLinearEquiv
  have hoff : ∀ {V V' : Opens S.carrier} {hV : IsClosed (V : Set S.carrier)},
      IsCompl (V : Set S.carrier) V' → ∀ (A : StatedTangle (S.restrictClopen V hV).punctured),
      ∀ z ∈ (A.pushPart hV).support, (z.proj.1 : S.carrier) ∉ V' := by
    intro V V' hV hVV' A z hz
    rw [Tangle.support_pushOpens
        (isEdgeReflecting_of_isClosed (MarkedSurface.isClosed_puncturedPart hV))] at hz
    obtain ⟨q, -, rfl⟩ := hz
    exact hVV'.disjoint.notMem_of_mem_left q.proj.1.2
  have hT : range T = signedMullerBasis S u := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨⟨x, A, hA, rfl⟩, ⟨y, B, hB, rfl⟩⟩, rfl⟩
      refine ⟨(A.pushPart hW).stack (B.pushPart hW'), ?_, ?_⟩
      · exact isMullerDiagram_union hWW'
          ((isMarkedPart_pushPart A).stack_left (hoff hWW'.symm B))
          ((isMarkedPart_pushPart B).stack_right (hoff hWW' A)) hA hB
      · simp only [T, b, b', Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
          Module.Basis.mk_apply, id_eq]
        exact he' A B
    · rintro _ ⟨α, hα, rfl⟩
      obtain ⟨A, σ, τ, hA, hA'⟩ := exists_isMarkedPart hW α
      obtain ⟨B, σ', τ', hB, hB'⟩ := exists_isMarkedPart hW' α
      refine ⟨(⟨mk _ u A, A, hA.isMullerDiagram hα, rfl⟩,
        ⟨mk _ u B, B, hB.isMullerDiagram hα, rfl⟩), ?_⟩
      simp only [T, b, b', Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
        Module.Basis.mk_apply, id_eq]
      exact e.symm_apply_eq.2 (he α A B hA' hB').symm
  rw [← hT]
  exact ⟨T.linearIndependent.linearIndepOn_id, T.span_eq⟩

/-- On a surface without points the reduced algebra is the ground ring. -/
theorem signedMullerBasis_of_isEmpty (S : MarkedSurface) [IsEmpty S.carrier] :
    LinearIndepOn R id (signedMullerBasis S u) ∧
      Submodule.span R (signedMullerBasis S u) = ⊤ := by
  have : IsEmpty S.punctured := ⟨fun x => isEmptyElim (x : S.carrier)⟩
  obtain ⟨χ, hχ, -⟩ := StatedSkeinAlgebra.existsUnique_algHom (o := S.puncturedOrientation)
    (u := u) (B := R) (fun _ => 1) (fun _ _ _ => rfl) rfl (fun _ _ => (one_mul _).symm)
    (fun _ _ _ ⟨f, _⟩ => isEmptyElim (f 0)) (fun _ _ ⟨f, _⟩ => isEmptyElim (f 0))
    (fun _ _ ⟨f, _⟩ => isEmptyElim (f (halfPlanePoint 0)))
    (fun _ _ _ ⟨f, _⟩ => isEmptyElim (f (halfPlanePoint 0)))
    fun _ _ _ ⟨f, _⟩ => isEmptyElim (f (halfPlanePoint 0))
  have hne : ∀ α : StatedTangle S.punctured, α.numLoops = 0 ∧ α.numArcs = 0 := fun α =>
    (Tangle.support_eq_empty_iff _).1 (eq_empty_of_forall_notMem fun z _ => isEmptyElim z.proj.1)
  have hmk : ∀ α : StatedTangle S.punctured, mk S u α = 1 := fun α => by
    rw [mk, ← map_one (quotientMap S u), ← StatedSkeinAlgebra.mk_empty]
    refine congrArg (quotientMap S u) (StatedSkeinAlgebra.mk_eq_of_isIsotopic
      (StatedTangle.isIsotopic_of_support_eq ?_ fun p => ?_))
    · rw [(Tangle.support_eq_empty_iff _).2 (hne α), (Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩]
    · exact absurd p.1.isLt (by have := (hne α).2; omega)
  obtain ⟨g, hg⟩ := exists_comp_quotientMap_eq (f := χ) fun α hα => by
    obtain ⟨⟨p, -⟩, -⟩ := hα
    exact isEmptyElim p
  have hM : (StatedTangle.empty S.punctured).IsMullerDiagram :=
    ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0⟩, fun p => p.1.elim0, fun i => i.elim0,
      fun p => isEmptyElim p⟩
  have hB : signedMullerBasis S u = {(1 : ReducedStatedSkeinAlgebra S u)} :=
    Subset.antisymm (by rintro _ ⟨α, -, rfl⟩; exact hmk α)
      (singleton_subset_iff.2 ⟨_, hM, (hmk _).symm⟩)
  rw [hB]
  refine ⟨?_, eq_top_iff.2 fun x _ => ?_⟩
  · refine linearIndepOn_iff.2 fun l hl hl0 => Finsupp.ext fun x => ?_
    have hs : l.support ⊆ {(1 : ReducedStatedSkeinAlgebra S u)} := by
      exact_mod_cast (Finsupp.mem_supported R l).1 hl
    rw [Finsupp.support_subset_singleton.1 hs] at hl0 ⊢
    have h1 : l 1 = 0 := by simpa using congrArg g hl0
    simp [h1]
  · obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
    refine StatedSkeinAlgebra.induction_mk (P := fun x => quotientMap S u x ∈
      Submodule.span R {(1 : ReducedStatedSkeinAlgebra S u)}) x (fun α => ?_)
      (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
      fun c x hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx
    exact Submodule.subset_span (hmk α)

/-- Müller's basis theorem holds for every marked surface that is punctured bordered or closed if
it holds for the connected ones. -/
theorem signedMullerBasis_of_connected
    (h : ∀ T : MarkedSurface, ConnectedSpace T.carrier →
      (T.IsPuncturedBordered ∨ T.boundary = ∅) →
        LinearIndepOn R id (signedMullerBasis T u) ∧
          Submodule.span R (signedMullerBasis T u) = ⊤)
    (S : MarkedSurface) (hS : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    LinearIndepOn R id (signedMullerBasis S u) ∧
      Submodule.span R (signedMullerBasis S u) = ⊤ := by
  induction hn : Nat.card (ConnectedComponents S.carrier) using Nat.strong_induction_on
    generalizing S with
  | _ n ih =>
  rcases isEmpty_or_nonempty S.carrier with hE | ⟨⟨x⟩⟩
  · exact signedMullerBasis_of_isEmpty u S
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.carrier
  have := finite_connectedComponents S.carrier
  let W : Opens S.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let W' : Opens S.carrier := ⟨(connectedComponent x)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hW : IsClosed (W : Set S.carrier) := isClosed_connectedComponent
  have hW' : IsClosed (W' : Set S.carrier) := isOpen_connectedComponent.isClosed_compl
  refine signedMullerBasis_of_parts u S hW hW' isCompl_compl
    (h _ (isConnected_iff_connectedSpace.1 isConnected_connectedComponent)
      (MarkedSurface.isPuncturedBordered_or_boundary_eq_empty_restrictClopen hW hS))
    (ih _ ?_ _ (MarkedSurface.isPuncturedBordered_or_boundary_eq_empty_restrictClopen hW' hS) rfl)
  let ι : ConnectedComponents W' → ConnectedComponents S.carrier :=
    continuous_subtype_val.connectedComponentsMap
  have hι : Function.Injective ι := by
    rintro ⟨a⟩ ⟨b⟩ h
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have hb : (a : S.carrier) ∈ connectedComponent (b : S.carrier) :=
      ConnectedComponents.coe_eq_coe'.1 h
    have hsub : connectedComponent (b : S.carrier) ⊆ (W' : Set S.carrier) :=
      IsClopen.connectedComponent_subset ⟨hW', W'.isOpen⟩ b.2
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponent (b : S.carrier) : Set W') := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      erw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hsub]
      exact isPreconnected_connectedComponent
    exact hpre.subset_connectedComponent mem_connectedComponent hb
  rw [← hn]
  refine (Nat.card_le_card_of_injective ι hι).lt_of_ne fun hc => ?_
  obtain ⟨⟨b⟩, hb⟩ := ((Nat.bijective_iff_injective_and_card ι).2 ⟨hι, hc⟩).2
    (x : ConnectedComponents S.carrier)
  exact b.2 (ConnectedComponents.coe_eq_coe'.1 hb)

end Canon.Skein.ReducedStatedSkeinAlgebra

end
