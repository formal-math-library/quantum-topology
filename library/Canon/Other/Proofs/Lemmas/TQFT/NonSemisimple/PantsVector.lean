import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphRefl
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsEdges
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionCongr

/-!
# Pants are unique

Any two pants with the same degrees are diffeomorphic, so composites with their unions with
identities have one vector.

## Main results

* `Canon.DecoratedCobordism.IsPants.isDiffeomorphic`
* `Canon.IsStatePairing.vector_eq_of_isPants`
-/

noncomputable section

open Set

namespace Canon.DecoratedCobordism

open RoundPants

variable {r : ℕ} [r.AtLeastTwo] {k l n : ℤ}

/-- Two pants with the same degrees are diffeomorphic. -/
theorem IsPants.isDiffeomorphic
    {M M' : DecoratedCobordism ((DecoratedSurface.gradingSphere r k).disjointUnion
      (DecoratedSurface.gradingSphere r l)) (DecoratedSurface.gradingSphere r n)}
    (h : M.IsPants k l) (h' : M'.IsPants k l) : M.IsDiffeomorphic M' := by
  obtain rfl : n = k + l := h.1
  obtain ⟨-, -, -, -, -, -, -, ι, hι, hl, hr, ho, a₁, a₂, a₃⟩ := id h
  obtain ⟨-, -, -, -, -, -, -, ι', hι', hl', hr', ho', a₁', a₂', a₃'⟩ := id h'
  obtain ⟨e, he⟩ := h.exists_edgeEquiv hι hl hr ho a₁ a₂ a₃
  obtain ⟨e', he'⟩ := h'.exists_edgeEquiv hι' hl' hr' ho' a₁' a₂' a₃'
  obtain ⟨_, _, _, hread⟩ := h.exists_isReading hι hl hr ho e (fun i ↦ (he i).1)
    (fun i b ↦ ((he i).2 b).1) fun i b ↦ ((he i).2 b).2
  obtain ⟨_, _, _, hread'⟩ := h'.exists_isReading hι' hl' hr' ho' e' (fun i ↦ (he' i).1)
    (fun i b ↦ ((he' i).2 b).1) fun i b ↦ ((he' i).2 b).2
  exact hread.isDiffeomorphic hread' h h' hι hl hr ho hι' hl' hr' ho'

end Canon.DecoratedCobordism

namespace Canon.IsStatePairing

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- Composites with unions of an identity and pants have one vector, whatever the identity and
the pants. -/
theorem vector_eq_of_isPants (hP : IsStatePairing P)
    (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
    {k l n : ℤ} {B : DecoratedSurface r} {I I' : DecoratedCobordism B B}
    {Q Q' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} {K K'} (hQ : Q.IsPants k l) (hQ' : Q'.IsPants k l)
    (hI : I.IsIdentity) (hI' : I'.IsIdentity) (hK : DecoratedCobordism.IsDisjointUnion I Q K)
    (hK' : DecoratedCobordism.IsDisjointUnion I' Q' K') {W X X'} (h : IsComposite W K X)
    (h' : IsComposite W K' X') :
    universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
      universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X' :=
  hP.vector_eq_of_isDiffeomorphic hZ ((h.of_isDiffeomorphic (isDiffeomorphic_refl W)
    (hK.isDiffeomorphic hK' (IsMappingCylinder.isDiffeomorphic hI hI') (hQ.isDiffeomorphic hQ'))
      (isDiffeomorphic_refl X)).isDiffeomorphic h')

end Canon.IsStatePairing

end
