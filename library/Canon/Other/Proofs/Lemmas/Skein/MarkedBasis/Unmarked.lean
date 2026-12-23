import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ClosedLinks
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Equiv
import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra.Reduced

/-!
# The reduced skein algebra without marked points on the boundary

Without marked points on the boundary a link of a marked surface has no arcs, so that nothing is
killed in the reduced algebra: it is the skein algebra of the surface without its marked points,
with the order of the product reversed.

## Main results

* `Canon.MarkedSurface.exists_algEquiv_reducedSkeinAlgebra_of_disjoint_boundary`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein MulOpposite

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Without marked points on the boundary a link has no arcs. -/
lemma IsLink.numArcs_eq_zero_of_disjoint_boundary
    (hS : Disjoint (S.marked : Set S.carrier) S.boundary) {α : StatedTangle S.punctured}
    (h : S.IsLink α) : α.numArcs = 0 := by
  by_contra h0
  obtain ⟨b, hb, hcomp⟩ := h.2 (⟨0, Nat.pos_of_ne_zero h0⟩, false)
  exact Set.disjoint_left.1 hS hb (connectedComponentIn_subset _ _ hcomp)

/-- Without marked points on the boundary every class in the monoid of links is that of a tangle
without arcs. -/
lemma exists_numArcs_eq_zero_of_disjoint_boundary
    (hS : Disjoint (S.marked : Set S.carrier) S.boundary) {x : TangleClass S.punctured}
    (hx : x ∈ S.linkClasses) : ∃ α, α.numArcs = 0 ∧ x = TangleClass.mk α := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    exact ⟨α, hα.numArcs_eq_zero_of_disjoint_boundary hS, rfl⟩
  | one => exact ⟨StatedTangle.empty S.punctured, rfl, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨α, hα, rfl⟩ := hx
    obtain ⟨β, hβ, rfl⟩ := hy
    exact ⟨α.stack β, show α.numArcs + β.numArcs = 0 by omega, rfl⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Without marked points on the boundary the skein algebra of a marked surface maps to that of the
surface, reversing products, by sending a tangle to the link of its loops. -/
theorem exists_toSkeinAlgebra_of_disjoint_boundary
    (hS : Disjoint (S.marked : Set S.carrier) S.boundary) :
    ∃ η : S.MarkedSkeinAlgebra R A →ₐ[R] (SkeinAlgebra S.puncturedOrientation R A)ᵐᵒᵖ,
      ∀ α (h : S.IsLink α), η (MarkedSkeinAlgebra.mk R A α h) =
        op (SkeinAlgebra.mk _ R A α.toTangle.loopsLink) := by
  classical
  let v : StatedTangle S.punctured → SkeinAlgebra S.puncturedOrientation R A :=
    fun α => SkeinAlgebra.mk _ R A α.toTangle.loopsLink
  have hv : ∀ α β : StatedTangle S.punctured, α.IsIsotopic β → v α = v β := by
    intro α β h
    induction h with
    | rel a b h => exact SkeinAlgebra.mk_eq_of_isIsotopic _ R A h.isIsotopic_loopsLink
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let q : TangleClass S.punctured → SkeinAlgebra S.puncturedOrientation R A :=
    Quotient.lift v hv
  let φ : (S.linkClasses)ᵐᵒᵖ →* (SkeinAlgebra S.puncturedOrientation R A)ᵐᵒᵖ :=
    MonoidHom.op
      { toFun := fun x => q x.1
        map_one' := (SkeinAlgebra.mk_eq_of_isIsotopic _ R A
          (Tangle.IsClosedLinkOf.isIsotopic_loopsLink (α := Tangle.empty S.punctured)
            (L := FramedLink.emptyLink _ _) ⟨rfl, Equiv.refl _, fun i => i.elim0⟩)).symm.trans
          (SkeinAlgebra.one_eq_mk _ R A).symm
        map_mul' := fun x y => by
          obtain ⟨α, hα, ex⟩ := exists_numArcs_eq_zero_of_disjoint_boundary hS x.2
          obtain ⟨β, hβ, ey⟩ := exists_numArcs_eq_zero_of_disjoint_boundary hS y.2
          rw [Submonoid.coe_mul, ex, ey]
          show v (α.stack β) = v α * v β
          rw [SkeinAlgebra.mk_mul_mk]
          exact (SkeinAlgebra.mk_eq_of_isIsotopic _ R A
            (StatedTangle.isClosedLinkOf_stack (Tangle.isClosedLinkOf_loopsLink hα)
              (Tangle.isClosedLinkOf_loopsLink hβ)).isIsotopic_loopsLink).symm }
  let g := MonoidAlgebra.lift R _ _ φ
  have hg : ∀ α h, g (S.linkVector R α h) = op (v α) := fun α h => by
    simp only [g, linkVector, MonoidAlgebra.lift_single, one_smul]
    rfl
  have hrel : ∀ ⦃a b⦄, S.skeinRelation R A a b → g a = g b := by
    rintro a b (⟨α, αA, αB, h, hA, hB, ht, rfl, rfl⟩ | ⟨β, α, h, h', ht, rfl, rfl⟩)
    · rw [map_add, map_smul, map_smul, hg, hg, hg, ← op_smul, ← op_smul, ← op_add]
      exact congrArg op (SkeinModule.mk_kauffmanTriple (ht.isKauffmanTriple_loopsLink _
        (h.numArcs_eq_zero_of_disjoint_boundary hS) (hA.numArcs_eq_zero_of_disjoint_boundary hS)
        (hB.numArcs_eq_zero_of_disjoint_boundary hS)))
    · rw [map_smul, hg, hg, ← op_smul]
      exact congrArg op (SkeinModule.mk_trivialCircleExtension
        (ht.isTrivialCircleExtension_loopsLink _ (h'.numArcs_eq_zero_of_disjoint_boundary hS)
          (h.numArcs_eq_zero_of_disjoint_boundary hS)))
  exact ⟨RingQuot.liftAlgHom R ⟨g, hrel⟩, fun α h =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R g hrel _).trans (hg α h)⟩

/-- **No marked points on the boundary.** The reduced skein algebra is the skein algebra of the
surface, with the order of the product reversed. -/
theorem exists_algEquiv_reducedSkeinAlgebra_of_disjoint_boundary
    (hS : Disjoint (S.marked : Set S.carrier) S.boundary) :
    Nonempty (S.ReducedSkeinAlgebra R A ≃ₐ[R]
      (SkeinAlgebra S.puncturedOrientation R A)ᵐᵒᵖ) := by
  obtain ⟨η, hη⟩ := exists_toSkeinAlgebra_of_disjoint_boundary R A hS
  obtain ⟨θ, hθ⟩ := exists_algHom_skeinAlgebra (S := S) R A
  have hrel : ∀ ⦃a b⦄, S.reducedRelation R A a b → η a = η b := by
    rintro a b ⟨α, h, ⟨T, i, -, hT, -⟩, rfl, rfl⟩
    exact absurd i.pos (by rw [← hT.numArcs_eq, h.numArcs_eq_zero_of_disjoint_boundary hS]; simp)
  let f : S.ReducedSkeinAlgebra R A →ₐ[R] (SkeinAlgebra S.puncturedOrientation R A)ᵐᵒᵖ :=
    RingQuot.liftAlgHom R ⟨η, hrel⟩
  have hf : ∀ x, f (S.toReducedSkeinAlgebra R A x) = η x :=
    RingQuot.liftAlgHom_mkAlgHom_apply R η hrel
  let g : (SkeinAlgebra S.puncturedOrientation R A)ᵐᵒᵖ →ₐ[R] S.ReducedSkeinAlgebra R A :=
    (S.toReducedSkeinAlgebra R A).comp (AlgHom.opComm θ)
  refine ⟨AlgEquiv.ofAlgHom f g (AlgHom.ext fun x => ?_) ?_⟩
  · induction x using MulOpposite.rec' with
    | h x =>
      induction x using SkeinAlgebra.induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [op_add, map_add, ha, hb]
      | hmk r L =>
        obtain ⟨L', hi, hL'⟩ := L.exists_isIsotopic_interior
        have hint := ModelWithCorners.interior_prod (I := 𝓡∂ 2) (J := 𝓘(ℝ)) (M := S.punctured)
          (N := openUnitInterval)
        obtain ⟨α, hα⟩ := Tangle.exists_isClosedLinkOf_of_interior L'
          fun i t => (hint.subset (hL' i t)).1
        simp only [op_smul, map_smul, AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply]
        refine congrArg (r • ·) ?_
        rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A hi]
        show f (S.toReducedSkeinAlgebra R A (θ (SkeinAlgebra.mk _ R A L')).unop) = _
        rw [hθ L' ⟨α, fun _ => 1⟩ hα, unop_op, hf, hη]
        exact congrArg op (SkeinAlgebra.mk_eq_of_isIsotopic _ R A hα.isIsotopic_loopsLink).symm
  · refine RingQuot.ringQuot_ext' R _ _ (RingQuot.ringQuot_ext' R _ _
      (MonoidAlgebra.algHom_ext (fun m => ?_)
        (AlgHom.ext fun r => (AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm)))
    obtain ⟨α, hα, e⟩ := exists_numArcs_eq_zero_of_disjoint_boundary hS m.unop.2
    have hlink : S.IsLink α := isLink_of_numArcs_eq_zero hα
    have hm : MonoidAlgebra.single m (1 : R) = S.linkVector R α hlink := by
      rw [linkVector]
      exact congrArg (MonoidAlgebra.single · 1) (congrArg op (Subtype.ext e))
    show g (f (S.toReducedSkeinAlgebra R A (RingQuot.mkAlgHom R _ (MonoidAlgebra.single m 1)))) =
      S.toReducedSkeinAlgebra R A (RingQuot.mkAlgHom R _ (MonoidAlgebra.single m 1))
    rw [hm]
    show g (f (S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A α hlink))) =
      S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A α hlink)
    rw [hf, hη]
    show S.toReducedSkeinAlgebra R A
      (θ (SkeinAlgebra.mk S.puncturedOrientation R A α.toTangle.loopsLink)).unop = _
    rw [hθ _ α (Tangle.isClosedLinkOf_loopsLink hα)]
    rfl

end Canon.MarkedSurface

end
