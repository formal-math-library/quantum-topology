import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyAbsolute
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ClosedManifold
import Canon.Other.Proofs.QuantumInvariant.CGP.RTwo
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# Closed decorated manifolds without graph

A closed oriented 3-manifold with a class that is not integral on some loop in every component is
a decorated cobordism between empty surfaces of any weight.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism.ClosedExample

open ClosedManifold

variable {r : ℕ} [r.AtLeastTwo] {M : ClosedOrientedManifold 3}

lemma exists_class
    (c : singularHomology 1 M.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ u : RelativeCohomologyOne
        ↥(emptyGraph r (collarModel 2) (closedBordism 2 M).carrier).imageᶜ
        (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (Subtype.val ⁻¹' ((closedBordism 2 M).inFace '' range (DecoratedSurface.empty r).basePoint ∪
          (closedBordism 2 M).outFace '' range (DecoratedSurface.empty r).basePoint)),
      RelativeCohomologyOne.toHomologyHom u = c.comp (singularHomologyMap 1 (pullMap M)) := by
  rw [show (Subtype.val ⁻¹' ((closedBordism 2 M).inFace '' range
      (DecoratedSurface.empty r).basePoint ∪
      (closedBordism 2 M).outFace '' range (DecoratedSurface.empty r).basePoint) :
        Set ↥(emptyGraph r (collarModel 2) (closedBordism 2 M).carrier).imageᶜ) = ∅ by
    simp [DecoratedSurface.empty]]
  exact RelativeCohomologyOne.bijective_toHomologyHom_empty.2 _

lemma eq_of_empty {s : Set (DecoratedSurface.empty r).Punctured}
    (a b : RelativeCohomologyOne (DecoratedSurface.empty r).Punctured
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) s) : a = b := by
  have h : ∀ c : RelativeCohomologyOne (DecoratedSurface.empty r).Punctured
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) s, c = 0 := fun c ↦ by
    obtain ⟨g, rfl⟩ := RelativeCohomologyOne.mk_surjective c
    rw [show g = 0 from Subtype.ext (funext fun σ ↦
      IsEmpty.false (α := Empty) (σ (stdSimplex.vertex 0)).1 |>.elim), map_zero]
  rw [h a, h b]

lemma class_pushLoop (c : singularHomology 1 M.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (γ : C(Circle, M.carrier)) :
    RelativeCohomologyOne.toHomologyHom (exists_class (r := r) c).choose
      (loopHomologyClass (pushLoop M γ)) = c (loopHomologyClass γ) := by
  refine (DFunLike.congr_fun (exists_class (r := r) c).choose_spec _).trans ?_
  show c (singularHomologyMap 1 (pullMap M) (loopHomologyClass (pushLoop M γ))) = _
  rw [singularHomologyMap_loopHomologyClass, pullMap_comp_pushLoop]

variable {c : singularHomology 1 M.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

variable (r) in
/-- The decorated cobordism of weight `w` between empty surfaces on the manifold, with a loop in
the component of each point on which the class is not integral. -/
def cobordismOfLoops (h : ∀ x : M.carrier, ∃ γ : C(Circle, M.carrier), γ 1 ∈ connectedComponent x ∧
      ∀ m : ℤ, c (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) (w : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) where
  bordism := closedBordism 2 M
  weight := w
  graph := emptyGraph r (collarModel 2) (closedBordism 2 M).carrier
  endEquiv := Equiv.equivOfIsEmpty (Fin 0) (Fin 0 ⊕ Fin 0)
  isMarkedEnd i := i.elim0
  image_inter_boundary := by
    rw [image_emptyGraph]
    simp [DecoratedSurface.points, DecoratedSurface.empty]
  omega := (exists_class c).choose
  omega_inFace f h _ := eq_of_empty _ _
  omega_outFace f h _ := eq_of_empty _ _
  omega_meridian e := e.elim Fin.elim0 Fin.elim0
  admissible x _ := by
    obtain ⟨γ, hx, hγ⟩ := h ((closedBordismDiffeomorph 2 M).symm x)
    refine Or.inr ⟨pushLoop M γ, ?_, fun m hm ↦ hγ m ?_⟩
    · have := (closedBordismDiffeomorph 2 M).continuous.image_connectedComponent_subset
        ((closedBordismDiffeomorph 2 M).symm x) ⟨γ 1, hx, rfl⟩
      rwa [(closedBordismDiffeomorph 2 M).apply_symm_apply] at this
    · exact (class_pushLoop c γ).symm.trans hm

variable [ConnectedSpace M.carrier]

variable (r) in
/-- The decorated cobordism of weight `w` between empty surfaces on a connected manifold. -/
def cobordism (h : ∃ γ : C(Circle, M.carrier),
      ∀ m : ℤ, c (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) (w : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
  cobordismOfLoops r (fun x ↦ let ⟨γ, hγ⟩ := h
    ⟨γ, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hγ⟩) w

variable (h : ∃ γ : C(Circle, M.carrier),
    ∀ m : ℤ, c (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) (w : ℤ)

/-- A map to the cobordism along the identification pulls the class back to that of the triple. -/
lemma omega_comp (j : C(↥(ColouredTriple.ofClosed (r := r) M c).graph.imageᶜ,
      (cobordism r h w).Complement))
    (hj : ∀ p, (j p).1 = closedBordismDiffeomorph 2 M p.1)
    (z : singularHomology 1 ↥(ColouredTriple.ofClosed (r := r) M c).graph.imageᶜ) :
    (ColouredTriple.ofClosed (r := r) M c).omega z =
      RelativeCohomologyOne.toHomologyHom (cobordism r h w).omega (singularHomologyMap 1 j z) := by
  refine Eq.trans ?_ (DFunLike.congr_fun (exists_class c).choose_spec.symm _)
  refine congrArg c ?_
  refine Eq.trans ?_ (singularHomologyMap_comp (pullMap M) j z)
  congr 2
  exact ContinuousMap.ext fun p ↦ ((congrArg (closedBordismDiffeomorph 2 M).symm (hj p)).trans
    ((closedBordismDiffeomorph 2 M).symm_apply_apply p.1)).symm

end Canon.DecoratedCobordism.ClosedExample

end
