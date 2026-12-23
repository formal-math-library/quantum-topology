import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Products
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.LeftUnit

/-!
# The pairing on disjoint unions

Closing the union of two states by the union of two tests gives the union of the two closed
pieces, and a union of closed pieces is their composite along the empty surface. So the pairing
multiplies on disjoint unions.

Existence, uniqueness and associativity of composites, existence and uniqueness of the values and
the invariance of the invariant under diffeomorphisms are hypotheses here.

## Main results

* `Canon.IsStatePairing.exists_test_disjointUnion`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')

include hC hU hA in
/-- The union of two closed pieces, followed by an empty cylinder, is their composite. -/
theorem DecoratedCobordism.isComposite_of_changeEmptyIn_disjointSum
    {C D K : DecoratedCobordism (empty r) (empty r)}
    (h : IsComposite (C.disjointSum D).changeEmptyIn
      ((empty r).identityCylinder.changeEmptyIn (B := (empty r).disjointUnion (empty r))) K) :
    IsComposite C D K := by
  set E := (empty r).identityCylinder.changeEmptyIn (B := (empty r).disjointUnion (empty r))
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  let L := Relabelling.ofEmptyLeft (empty r) (empty r)
  obtain ⟨G, hG⟩ := exists_leftFactor_union hC hU hA (empty r) D
  -- the factor is the second piece, leaving into two empty surfaces
  have hG' : G.IsDiffeomorphic (D.relabel L) :=
    (hU _ _ _ _ (isComposite_identityCylinder_left G) (hG _ _
      (isDisjointUnion_emptyLeft D (empty r).identityCylinder rfl))).trans
      (isDiffeomorphic_changeEmptyIn _)
  have hE : IsComposite ((empty r).identityCylinder.relabel L) E (empty r).identityCylinder :=
    have : IsEmpty ((empty r).identityCylinder.relabel L).Carrier := Prod.isEmpty_left
    (isComposite_changeEmptyIn _ rfl E).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDiffeomorphic_refl _) (isDiffeomorphic_changeEmptyIn _)
  obtain ⟨D', hD'⟩ := hC G E
  have hDD : D'.IsDiffeomorphic D :=
    hU _ _ _ _ ((isComposite_relabel_identityCylinder D L).assoc hC hA
      (hD'.of_isDiffeomorphic hG' (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)) hE)
      (isComposite_identityCylinder D)
  exact ((hG C _ (isDisjointUnion_disjointSum C D)).assoc hC hA h hD').of_isDiffeomorphic
    (isDiffeomorphic_refl _) hDD (isDiffeomorphic_refl _)

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hI : ∀ (X Y : ColouredTriple r) (x : ℂ), X.IsDiffeomorphic Y → X.IsExtendedCGPInvariant x →
    Y.IsExtendedCGPInvariant x)

include hC hU hA hP hZ hI in
/-- The pairing multiplies on disjoint unions. -/
theorem IsStatePairing.exists_test_disjointUnion {A B : DecoratedSurface r}
    (N : DecoratedCobordism A (empty r)) (N' : DecoratedCobordism B (empty r)) :
    ∃ N'' : DecoratedCobordism (A.disjointUnion B) (empty r),
      ∀ W W', P (A.disjointUnion B) N'' ((W.disjointSum W').changeEmptyIn (B := empty r)) =
        P A N W * P B N' W' := by
  obtain ⟨N'', hN''⟩ := hC (N.disjointSum N')
    ((empty r).identityCylinder.changeEmptyIn (B := (empty r).disjointUnion (empty r)))
  refine ⟨N'', fun W W' ↦ ?_⟩
  obtain ⟨⟨C, hCc⟩, hCv⟩ := hP A N W
  obtain ⟨⟨D, hDc⟩, hDv⟩ := hP B N' W'
  have hY := isComposite_changeEmptyIn_of_isComposite hC hU hA (isDiffeomorphic_refl _)
    (hCc.disjointUnion hDc (isDisjointUnion_disjointSum W W') (isDisjointUnion_disjointSum N N')
      (isDisjointUnion_disjointSum C D))
  obtain ⟨K, hK⟩ := hC ((C.disjointSum D).changeEmptyIn (B := empty r))
    ((empty r).identityCylinder.changeEmptyIn (B := (empty r).disjointUnion (empty r)))
  exact (hZ K).unique ((hP _ N'' _).2 K (hY.assoc hC hA hK hN''))
    (IsZValue.mul_of_isComposite hI (hCv C hCc) (hDv D hDc)
      (isComposite_of_changeEmptyIn_disjointSum hC hU hA hK))

end Canon

end
