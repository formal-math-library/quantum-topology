import Canon.Other.Proofs.Lemmas.Skein.MarkedArcCount
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Relations
import Canon.Other.Proofs.Lemmas.Skein.Stated.HalfPlane
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EndOrder
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.Positioned
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcRemoval

/-!
# Simple diagrams in positive order span the stated skein algebra

When every boundary circle has a marked point, a stated tangle is moved to positive position and
resolved into embedded diagrams without trivial loops; from these the trivial arcs are removed one
by one. So the classes of simple diagrams in positive order span, with bounds on the ends.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.exists_positioned_mem_span_simpleClasses`
* `Canon.Skein.StatedSkeinAlgebra.mk_mem_span_simple`
* `Canon.Skein.StatedSkeinAlgebra.span_simple_eq_top`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

section Ends

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Isotopic tangles have as many ends on each boundary edge. -/
lemma Tangle.IsIsotopic.endsOn_eq {T T' : Tangle F} (h : T.IsIsotopic T') :
    T.endsOn = T'.endsOn := by
  obtain ⟨f, hf, -⟩ := h.exists_endEquiv_isAbove
  funext y
  refine Nat.card_congr (f.subtypeEquiv fun p => ?_)
  have e := connectedComponentIn_eq (hf p)
  refine ⟨fun hy => ?_, fun hy => ?_⟩ <;> unfold SameBoundaryEdge at hy ⊢ <;>
    rw [connectedComponentIn_eq hy]
  · rw [e]
    exact T'.sameBoundaryEdge_endPoint (f p)
  · rw [← e]
    exact T.sameBoundaryEdge_endPoint p

/-- A tangle whose signed ends are among those of another has no more ends on any edge. -/
lemma StatedTangle.endsOn_le_of_statedEnds_subset {α β : StatedTangle F}
    (h : β.statedEnds ⊆ α.statedEnds) (y : F) : β.endsOn y ≤ α.endsOn y := by
  classical
  have key : ∀ p : β.End, ∃ q : α.End, (α.endPoint q).proj = (β.endPoint p).proj := fun p => by
    obtain ⟨q, hq⟩ := h ⟨p, rfl⟩
    exact ⟨q, congrArg Prod.fst hq⟩
  choose e he using key
  refine Nat.card_le_card_of_injective
    (fun p : {p : β.End // SameBoundaryEdge y (β.endPoint p).proj.1} =>
      (⟨e p.1, by rw [he]; exact p.2⟩ : {q : α.End // SameBoundaryEdge y (α.endPoint q).proj.1}))
    fun p q hpq => ?_
  have e' : (β.endPoint p.1).proj = (β.endPoint q.1).proj := by
    rw [← he, ← he, show e p.1 = e q.1 from congrArg Subtype.val hpq]
  by_contra hne
  exact β.isTangleBand.heights_ne p.1 q.1 (fun h => hne (Subtype.ext h))
    (congrArg Prod.fst e' ▸ β.toTangle.sameBoundaryEdge_endPoint p.1) (congrArg Prod.snd e')

end Ends

namespace StatedSkeinAlgebra

variable {S : MarkedSurface} {R : Type*} [CommRing R] (u : Rˣ)

/-- The classes of the simple diagrams in positive order with signed ends among given ones. -/
def simpleClasses (E : Set ((S.punctured × ℝ) × ℤˣ)) :
    Set (StatedSkeinAlgebra S.puncturedOrientation u) :=
  {x | ∃ β : StatedTangle S.punctured, β.toTangle.IsSimple ∧ β.toTangle.IsPositivelyOrdered ∧
    β.statedEnds ⊆ E ∧ x = mk S.puncturedOrientation u β}

lemma simpleClasses_mono {E E' : Set ((S.punctured × ℝ) × ℤˣ)} (h : E ⊆ E') :
    (simpleClasses u E : Set (StatedSkeinAlgebra S.puncturedOrientation u)) ⊆
      simpleClasses u E' :=
  fun _ ⟨β, hs, hp, hE, he⟩ => ⟨β, hs, hp, hE.trans h, he⟩

/-- An embedded diagram in positive order is a combination of simple ones with ends among its
ends. -/
theorem mk_mem_span_simpleClasses
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    {α : StatedTangle S.punctured} (hd : α.toTangle.IsEmbeddedDiagram)
    (hp : α.toTangle.IsPositivelyOrdered) :
    mk S.puncturedOrientation u α ∈ Submodule.span R (simpleClasses u α.statedEnds) := by
  induction hn : α.numArcs using Nat.strong_induction_on generalizing α with
  | _ n ih =>
  refine Submodule.span_le.2 ?_ (mk_mem_span_loopFreeClasses_of_isEmbeddedDiagram u hd)
  rintro _ ⟨β, hβd, hβl, hE, rfl⟩
  have hβp := MarkedSurface.isPositivelyOrdered_of_statedEnds_eq hp hE
  have hβn : β.numArcs = n := by
    have h := MarkedSurface.ncard_statedEnds β
    rw [hE, MarkedSurface.ncard_statedEnds α] at h
    omega
  by_cases ht : ∀ i, ¬β.toTangle.IsTrivialArc i
  · exact Submodule.subset_span ⟨β, ⟨hβd, hβl, ht⟩, hβp, hE.le, rfl⟩
  push Not at ht
  obtain ⟨i, hi⟩ := ht
  obtain ⟨γ, c, hγd, hγp, hlt, hsub, heq⟩ :=
    exists_smul_of_isTrivialArc_of_isPositivelyOrdered (u := u) hb hβd hβp hi
  rw [SetLike.mem_coe, heq]
  exact Submodule.smul_mem _ _ (Submodule.span_mono
    (simpleClasses_mono u (hsub.trans hE.le)) (ih _ (hβn ▸ hlt) hγd hγp rfl))

/-- With a marked point on every boundary circle a stated tangle is a combination of simple
diagrams in positive order with ends among those of an isotopic positively ordered tangle. -/
theorem exists_positioned_mem_span_simpleClasses
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (α : StatedTangle S.punctured) :
    ∃ α₁, α.IsIsotopic α₁ ∧ α₁.toTangle.IsPositivelyOrdered ∧
      (Injective fun p : α₁.End => (α₁.endPoint p).proj.1) ∧
      mk S.puncturedOrientation u α ∈ Submodule.span R (simpleClasses u α₁.statedEnds) := by
  obtain ⟨α₁, hiso, hp, hinj, hmem⟩ := exists_positioned_mem_span_loopFreeClasses u hb α
  refine ⟨α₁, hiso, hp, hinj, Submodule.span_le.2 ?_ hmem⟩
  rintro _ ⟨β, hβd, -, hE, rfl⟩
  exact hE ▸ mk_mem_span_simpleClasses u hb hβd
    (MarkedSurface.isPositivelyOrdered_of_statedEnds_eq hp hE)

/-- With a marked point on every boundary circle a stated tangle is a combination of simple
diagrams in positive order with no more arcs and no more ends on any edge. -/
theorem mk_mem_span_simple
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (α : StatedTangle S.punctured) :
    mk S.puncturedOrientation u α ∈ Submodule.span R
      {x | ∃ β : StatedTangle S.punctured,
        (β.toTangle.IsSimple ∧ β.toTangle.IsPositivelyOrdered) ∧
        (∀ y, β.endsOn y ≤ α.endsOn y) ∧ β.numArcs ≤ α.numArcs ∧
        x = mk S.puncturedOrientation u β} := by
  obtain ⟨α₁, hiso, -, -, hmem⟩ := exists_positioned_mem_span_simpleClasses u hb α
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨β, hs, hp, hE, rfl⟩
  refine ⟨β, ⟨hs, hp⟩, fun y => ?_, ?_, rfl⟩
  · rw [(StatedTangle.IsIsotopic.toTangle hiso).endsOn_eq]
    exact StatedTangle.endsOn_le_of_statedEnds_subset hE y
  · have h := Set.ncard_le_ncard hE (Set.finite_range _)
    rw [MarkedSurface.ncard_statedEnds, MarkedSurface.ncard_statedEnds] at h
    rw [MarkedSurface.numArcs_eq hiso]
    omega

/-- With a marked point on every boundary circle the simple diagrams in positive order span the
stated skein algebra. -/
theorem span_simple_eq_top
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) :
    Submodule.span R {x : StatedSkeinAlgebra S.puncturedOrientation u |
      ∃ β : StatedTangle S.punctured, β.toTangle.IsSimple ∧ β.toTangle.IsPositivelyOrdered ∧
        x = mk S.puncturedOrientation u β} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ : ∃ y, (Ideal.Quotient.mkₐ R _ : TangleModule S.punctured R →ₐ[R]
      StatedSkeinAlgebra S.puncturedOrientation u) y = x := Ideal.Quotient.mk_surjective x
  induction y using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
  | single γ r =>
    induction γ using Quotient.inductionOn with
    | h α =>
      rw [show (MonoidAlgebra.single (Quotient.mk _ α) r : TangleModule S.punctured R) =
        r • freeClass R α by
          rw [freeClass, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]; rfl, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ (mk_mem_span_simple u hb α))
      rintro _ ⟨β, ⟨hs, hp⟩, -, -, rfl⟩
      exact ⟨β, hs, hp, rfl⟩

end StatedSkeinAlgebra

end Canon.Skein

end
