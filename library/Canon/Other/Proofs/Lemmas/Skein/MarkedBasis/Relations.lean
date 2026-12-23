import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Relations between classes of links of a marked surface

The class of a link in the skein algebra of a marked surface depends only on its isotopy class and
obeys the two Kauffman bracket relations. Being a link and being positively ordered are properties
of the signed ends alone.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {R : Type*} [CommRing R] {A : Rˣ}
  {α α' αA αB β : StatedTangle S.punctured}

/-- Being a link is read off the signed ends. -/
lemma IsLink.of_statedEnds_eq (h : S.IsLink α) (e : α'.statedEnds = α.statedEnds) :
    S.IsLink α' := by
  have key : ∀ p, ∃ q, ((α.endPoint q).proj, α.state q) = ((α'.endPoint p).proj, α'.state p) :=
    fun p => e.subset ⟨p, rfl⟩
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> obtain ⟨q, hq⟩ := key p
  · have e2 : α.state q = α'.state p := (Prod.ext_iff.1 hq).2
    exact e2 ▸ h.1 q
  · have e1 : (α.endPoint q).proj = (α'.endPoint p).proj := (Prod.ext_iff.1 hq).1
    exact e1 ▸ h.2 q

/-- Positive order is read off the signed ends. -/
lemma isPositivelyOrdered_of_statedEnds_eq (h : α.toTangle.IsPositivelyOrdered)
    (e : α'.statedEnds = α.statedEnds) : α'.toTangle.IsPositivelyOrdered := by
  intro p q hpq
  obtain ⟨p', hp⟩ := e.subset ⟨p, rfl⟩
  obtain ⟨q', hq⟩ := e.subset ⟨q, rfl⟩
  have hp1 : (α.endPoint p').proj = (α'.endPoint p).proj := (Prod.ext_iff.1 hp).1
  have hq1 : (α.endPoint q').proj = (α'.endPoint q).proj := (Prod.ext_iff.1 hq).1
  simp only [FramedPoint.height] at h ⊢
  rw [← hp1, ← hq1] at hpq ⊢
  exact h p' q' hpq

namespace MarkedSkeinAlgebra

/-- Isotopic links have one class. -/
lemma mk_eq_of_isIsotopic (h : S.IsLink α) (h' : S.IsLink α') (hiso : α.IsIsotopic α') :
    mk R A α h = mk R A α' h' := by
  have e : S.linkVector R α h = S.linkVector R α' h' :=
    congrArg (fun x => MonoidAlgebra.single x (1 : R))
      (congrArg MulOpposite.op (Subtype.ext (Quotient.sound hiso)))
  rw [mk, mk, e]

/-- A crossing is `A` times one smoothing plus `A⁻¹` times the other. -/
lemma mk_kauffman (ht : IsStatedKauffmanTriple S.puncturedOrientation α αA αB)
    (h : S.IsLink α) (hA : S.IsLink αA) (hB : S.IsLink αB) :
    mk R A α h = (A : R) • mk R A αA hA + (↑A⁻¹ : R) • mk R A αB hB := by
  have hr := RingQuot.mkAlgHom_rel R (s := S.skeinRelation R A)
    (x := S.linkVector R α h) (.inl ⟨α, αA, αB, h, hA, hB, ht, rfl, rfl⟩)
  rwa [map_add, map_smul, map_smul] at hr

/-- A trivial circle is the factor `-(A² + A⁻²)`. -/
lemma mk_trivialLoop (ht : IsStatedTrivialLoop S.puncturedOrientation β α)
    (h : S.IsLink α) (h' : S.IsLink β) :
    mk R A α h = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • mk R A β h' := by
  have hr := RingQuot.mkAlgHom_rel R (s := S.skeinRelation R A)
    (x := S.linkVector R α h) (.inr ⟨β, α, h, h', ht, rfl, rfl⟩)
  rwa [map_smul] at hr

end MarkedSkeinAlgebra

end Canon.MarkedSurface

end
