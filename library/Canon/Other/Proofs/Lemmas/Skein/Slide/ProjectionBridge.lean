import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge

/-!
# The coloured brackets of a given projection as threaded brackets

When a diagram is the projection of a link by given strands, every matching of its components
with those of the link that follows the strands carries its coloured brackets to the threaded
brackets of the link with its blackboard framing: the components that meet no crossing may be
matched in any order, as the brackets of the cables do not see which of them has which copies.

## Main results

* `Canon.LinkDiagram.coloredBracket_comp_eq`
* `Canon.LinkDiagram.IsProjectionVia.evalAt_coloredBracket_eq`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.LinkDiagram

open Skein.SpaceBracket Skein.WritheForm

variable {D : LinkDiagram}

/-- A permutation of the components that fixes those through the crossings keeps the brackets of
the cables. -/
theorem kauffmanBracket_cable_comp (π : Equiv.Perm D.Component)
    (hπ : ∀ v, π (D.componentAt v) = D.componentAt v) (j : D.Component → ℕ) :
    (D.cable (j ∘ π)).kauffmanBracket = (D.cable j).kauffmanBracket := by
  let s : Symmetry D D (fun _ => false) false :=
    { crossingEquiv := Equiv.refl _
      numFreeCircles_eq := rfl
      isPositive_eq := fun c => (Bool.xor_false _).symm
      nextVisit_eq := fun v => by simp }
  have hv : ∀ v, s.visitMap v = v := fun v => Prod.ext rfl (Bool.xor_false _)
  have hj : ∀ v, j (D.componentAt (s.visitMap v)) = (j ∘ π) (D.componentAt v) := fun v => by
    rw [hv, Function.comp_apply, hπ]
  refine ((s.cable (j ∘ π) j hj ?_).kauffmanBracket_eq (u := false)).symm
  refine Finset.sum_equiv π (fun a => ?_) fun a _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, crossedCopies, strandCopies,
    Function.comp_apply, hπ]
  refine Iff.trans ?_ (Finset.mem_filter_univ (π a)).symm
  refine forall_congr' fun v => imp_congr_left ?_
  conv_rhs => rw [← hπ v]
  exact π.apply_eq_iff_eq.symm

/-- A permutation of the components that fixes those through the crossings keeps the coloured
brackets. -/
theorem coloredBracket_comp_eq (π : Equiv.Perm D.Component)
    (hπ : ∀ v, π (D.componentAt v) = D.componentAt v) (c : D.Component → ℤ) :
    D.coloredBracket (c ∘ π) = D.coloredBracket c :=
  decoratedBracket_comp_eq (D := D) (D' := D) (e := π) (kauffmanBracket_cable_comp π hπ)
    fun i => Polynomial.Chebyshev.S ℤ (c i)

variable {R : Type*} [CommRing R] (A : Rˣ) {F : Link}
  {strand : Fin D.numCrossings × Bool → Fin F.numComponents × ℝ}

/-- A matching along the strands carries the doubled linking matrix to that of the blackboard
framing. -/
theorem IsProjectionVia.doubledLinkingMatrix_eq (h : D.IsProjectionVia F strand)
    (hF : F.IsGeneric) (e : D.Component ≃ Fin F.numComponents)
    (he : ∀ v, e (D.componentAt v) = (strand v).1) (x y : D.Component) :
    D.doubledLinkingMatrix x y = 2 * (F.blackboard hF.immersed).linkingMatrix (e x) (e y) :=
  (IsProjectionVia.visits hF h).doubledLinkingMatrix_eq e he x y

/-- A coloured bracket of a projection is the bracket of the link threaded with the colours, for
any matching of the components along the strands. -/
theorem IsProjectionVia.evalAt_coloredBracket_eq (h : D.IsProjectionVia F strand)
    (hF : F.IsGeneric) (e : D.Component ≃ Fin F.numComponents)
    (he : ∀ v, e (D.componentAt v) = (strand v).1) (c : Fin F.numComponents → ℤ) :
    evalAt A (D.coloredBracket (c ∘ e)) = threadValue A (F.blackboard hF.immersed).toFramedLink
      fun i : Fin F.numComponents => Polynomial.Chebyshev.S R (c i) := by
  let W : D.Drawing F :=
    ⟨IsProjectionVia.visits hF h,
        ((Finite.equivFin _).trans (finCongr (IsProjectionVia.visits hF h).free.symm)).symm⟩
  have hvia := (F.blackboard hF.immersed).isIsotopicVia_refl
  have hD : D.RepresentsFramed (F.blackboard hF.immersed) :=
    ⟨F, ⟨hF, strand, h⟩, Equiv.refl _, hvia⟩
  have hπ : ∀ v, (e.trans W.componentEquiv.symm) (D.componentAt v) = D.componentAt v := fun v => by
    rw [Equiv.trans_apply, he, W.componentAt_eq]
    rfl
  have hce : c ∘ e = (c ∘ W.componentEquiv) ∘ e.trans W.componentEquiv.symm := by
    ext x
    simp
  rw [hce, coloredBracket_comp_eq _ hπ]
  refine (evalAt_decoratedBracket_eq_threadValue A (F := F.blackboard hF.immersed) W.componentEquiv
    (fun j _ hP => hD.evalAt_cable_eq A W.componentEquiv
      (W.toVisits.doubledLinkingMatrix_eq W.componentEquiv W.componentEquiv_componentAt)
      (fun j => W.eventually_cable_represents hvia j) j hP)
    fun i => Polynomial.Chebyshev.S ℤ (c i)).trans ?_
  simp [Polynomial.Chebyshev.map_S]
  rfl

end Canon.LinkDiagram

end
