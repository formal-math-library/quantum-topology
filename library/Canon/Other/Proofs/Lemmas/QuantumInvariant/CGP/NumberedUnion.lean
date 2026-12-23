import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LinkImage
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.QuantumInvariant.CGP.Presentation

/-!
# A numbered link united with a graph

A framed link in space with numbered components and a closed graph off it make one closed graph,
coloured by the numbers on the link and by the colours of the graph elsewhere.

## Main definitions

* `Canon.SpatialFramedLink.numberedUnion`

## Main results

* `Canon.SpatialFramedLink.isUnionGraph_numberedUnion`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The link, each component coloured by its number, with the graph `T` off it. -/
def numberedUnion (L : SpatialFramedLink) {n : ℕ} (num : Fin L.numComponents → Fin n)
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (h : Disjoint L.toLink.image T.1.image) :
    ClosedEmbeddedRibbonGraph (Fin n ⊕ κ) (GraphCoupon n Coupon) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) :=
  ⟨(L.toFramedLink.toRibbonGraph fun i => (Sum.inl (num i) : Fin n ⊕ κ)).1.union
      (ClosedEmbeddedRibbonGraph.substitute (Sum.inr : κ → Fin n ⊕ κ)
        (fun {_ _} b => GraphCoupon.mk (n := n) b) T).1 (by
      refine disjoint_left.2 fun p hp => disjoint_left.1 h ?_
      rw [FramedLink.image_toRibbonGraph] at hp
      obtain ⟨_, hq, rfl⟩ := hp
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨i, t, rfl⟩), by
    show (L.toFramedLink.toRibbonGraph fun i => (Sum.inl (num i) : Fin n ⊕ κ)).1.numEnds +
      (ClosedEmbeddedRibbonGraph.substitute (Sum.inr : κ → Fin n ⊕ κ)
        (fun {_ _} b => GraphCoupon.mk (n := n) b) T).1.numEnds = 0
    rw [(L.toFramedLink.toRibbonGraph _).2, (ClosedEmbeddedRibbonGraph.substitute _ _ T).2]⟩

variable {r : ℕ} [r.AtLeastTwo]

/-- The numbered union is a union graph of the link and the graph for every diagram with as many
numbers. -/
theorem isUnionGraph_numberedUnion (D : SurgeryRibbonDiagram r) (L : SpatialFramedLink)
    (num : Fin L.numComponents ≃ Fin D.numSurgery)
    (T : ClosedEmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (h : Disjoint L.toLink.image T.1.image) :
    D.IsUnionGraph L num T.1 (L.numberedUnion num T h) := by
  set T' := ClosedEmbeddedRibbonGraph.substitute
    (Sum.inr : UnrolledWeightModule r → Fin D.numSurgery ⊕ UnrolledWeightModule r)
    (fun {_ _} b => GraphCoupon.mk (n := D.numSurgery) b) T
  set A := L.toFramedLink.toRibbonGraph
    (Coupon := GraphCoupon D.numSurgery (CouponColour (UnrolledWeightModule r)))
    (fun i => (Sum.inl (num i) : Fin D.numSurgery ⊕ UnrolledWeightModule r))
  refine ⟨finSumFinEquiv, (finCongr (Nat.zero_add _).symm).trans (Equiv.refl _),
    (finCongr (Nat.zero_add _).symm).trans (Equiv.refl _), ?_, fun i => ?_, fun c => ?_, ?_,
    fun i t _ => ?_, fun c p _ => ?_⟩
  · rintro (i | i)
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i
  · exact congrArg (Sum.elim A.1.edgeColour T'.1.edgeColour)
      ((congrArg finSumFinEquiv.symm (Fin.ext (Nat.zero_add _).symm)).trans
        (finSumFinEquiv_symm_apply_natAdd (m := 0) i))
  · exact congrArg (Sum.elim A.1.label T'.1.label)
      ((congrArg finSumFinEquiv.symm (Fin.ext (Nat.zero_add _).symm)).trans
        (finSumFinEquiv_symm_apply_natAdd (m := 0) c))
  · rintro (i | i) t
    · exact congrFun (Fin.append_left A.1.loop T'.1.loop i) t
    · exact congrFun (Fin.append_right A.1.loop T'.1.loop i) t
  · exact congrFun (congrArg (Sum.elim A.1.edge T'.1.edge)
      ((congrArg finSumFinEquiv.symm (Fin.ext (Nat.zero_add _).symm)).trans
        (finSumFinEquiv_symm_apply_natAdd (m := 0) i))) t
  · exact congrFun (congrArg (Sum.elim A.1.coupon T'.1.coupon)
      ((congrArg finSumFinEquiv.symm (Fin.ext (Nat.zero_add _).symm)).trans
        (finSumFinEquiv_symm_apply_natAdd (m := 0) c))) p

end Canon.SpatialFramedLink

end
