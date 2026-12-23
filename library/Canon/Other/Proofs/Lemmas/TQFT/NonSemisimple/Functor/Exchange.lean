import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Natural
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelCalculus

/-!
# Exchanges of parts beside cobordisms

The cobordisms that make the products of states are disjoint sums entered through an exchange of
the middle parts, and composites of these are of the same form. So iterated products, and products
with the unit, come down to cobordisms of spheres beside an identity.

Existence, uniqueness and associativity of composites and the left unit are hypotheses here.

## Main results

* `Canon.DecoratedCobordism.isDiffeomorphic_relabel_identityCylinder`;
* `Canon.DecoratedCobordism.isComposite_exchange_left`,
  `Canon.DecoratedCobordism.isComposite_exchange_right`;
* `Canon.IsStatePairing.vector_eq_union_exchange`.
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
  (hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
    IsComposite S.identityCylinder M M)

namespace DecoratedCobordism

variable {R S T U X X' Y Y' A A' B B' C D E : DecoratedSurface r}

include hC hU hA hL in
/-- A relabelling of the incoming surface passes through composites. -/
theorem IsComposite.relabelIn {N : DecoratedCobordism S T} {N' : DecoratedCobordism T U}
    {K : DecoratedCobordism S U} (h : IsComposite N N' K) (L : Relabelling R S) :
    IsComposite (N.relabelIn L) N' (K.relabelIn L) := by
  obtain ⟨K', hK'⟩ := hC (N.relabelIn L) N'
  have h₀ := IsComposite.relabel_left L (hL (N.relabelIn L))
  exact hK'.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    (hU _ _ _ _ (h₀.assoc hC hA hK' h) (IsComposite.relabel_left L (hL (K.relabelIn L))))

include hC hU in
/-- A composite with the first factor reparametrised, read with the second reparametrised. -/
theorem IsComposite.relabelIn_middle {M : DecoratedCobordism R S} {N : DecoratedCobordism T U}
    {K : DecoratedCobordism R U} {L : Relabelling S T} (h : IsComposite (M.relabel L) N K) :
    IsComposite M (N.relabelIn L) K := by
  obtain ⟨K', hK'⟩ := hC M (N.relabelIn L)
  exact hK'.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    (hU _ _ _ _ (hK'.relabel_left L) h)

include hU hL in
/-- The cylinder of a relabelling is the same read from either of its ends. -/
theorem isDiffeomorphic_relabel_identityCylinder (L : Relabelling S T) :
    (S.identityCylinder.relabel L).IsDiffeomorphic (T.identityCylinder.relabelIn L) :=
  hU _ _ _ _ (isComposite_identityCylinder _)
    (IsComposite.relabel_left L (hL (T.identityCylinder.relabelIn L)))

include hC hU hA hL in
/-- A composite with four cobordisms side by side, entered through an exchange of the middle
two. -/
theorem IsComposite.exchange {M : DecoratedCobordism X X'} {N : DecoratedCobordism A A'}
    {M' : DecoratedCobordism Y Y'} {N' : DecoratedCobordism B B'}
    {K : DecoratedCobordism ((X'.disjointUnion Y').disjointUnion (A'.disjointUnion B')) D} {V}
    (h : IsComposite ((M.disjointSum M').disjointSum (N.disjointSum N')) K V) :
    IsComposite ((M.disjointSum N).disjointSum (M'.disjointSum N'))
      (K.relabelIn (Relabelling.sumFour X' Y' A' B'))
      (V.relabelIn (Relabelling.sumFour X Y A B)) :=
  IsComposite.relabelIn_middle hC hU ((h.relabelIn hC hU hA hL _).of_isDiffeomorphic
    (isDiffeomorphic_relabel_sumFour M N M' N').symm (isDiffeomorphic_refl _)
    (isDiffeomorphic_refl _))

include hC hU hA hL in
/-- Two exchanges one after the other, the first beside an identity on the right. -/
theorem isComposite_exchange_left {Q : DecoratedCobordism A A'}
    {Q' : DecoratedCobordism (A'.disjointUnion C) D}
    {Q'' : DecoratedCobordism (A.disjointUnion C) D}
    (h : IsComposite (Q.disjointSum C.identityCylinder) Q' Q'')
    (L : Relabelling E (X.disjointUnion A)) :
    IsComposite
      (((X.identityCylinder.disjointSum Q).relabelIn L).disjointSum
        (Y.disjointUnion C).identityCylinder)
      (((X.disjointUnion Y).identityCylinder.disjointSum Q').relabelIn
        (Relabelling.sumFour X Y A' C))
      (((X.disjointUnion Y).identityCylinder.disjointSum Q'').relabelIn
        ((L.sum (Relabelling.refl (Y.disjointUnion C))).trans (Relabelling.sumFour X Y A C))) := by
  have e₁ := (isDisjointUnion_identityCylinder X Y).isDiffeomorphic_disjointSum
  have e₂ := (isDisjointUnion_identityCylinder Y C).isDiffeomorphic_disjointSum
  have h₁ := ((isComposite_identityCylinder (X.disjointUnion Y).identityCylinder).disjointUnion h
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)).of_isDiffeomorphic
      (e₁.disjointSum (isDiffeomorphic_refl _)) (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
  have e₃ : (((X.identityCylinder.disjointSum Q).disjointSum
      (Y.identityCylinder.disjointSum C.identityCylinder)).relabelIn
        (L.sum (Relabelling.refl (Y.disjointUnion C)))).IsDiffeomorphic
      (((X.identityCylinder.disjointSum Q).relabelIn L).disjointSum
        (Y.disjointUnion C).identityCylinder) :=
    (isDiffeomorphic_disjointSum_relabelIn _ L _ _).symm.trans ((isDiffeomorphic_refl _).disjointSum
      ((isDiffeomorphic_relabelIn_refl _).trans e₂.symm))
  exact ((h₁.exchange hC hU hA hL).relabelIn hC hU hA hL _).of_isDiffeomorphic e₃
    (isDiffeomorphic_refl _) (isDiffeomorphic_relabelIn_relabelIn _ _ _)

include hC hU hA hL in
/-- Two exchanges one after the other, the first beside an identity on the left. -/
theorem isComposite_exchange_right {Q : DecoratedCobordism B B'}
    {Q' : DecoratedCobordism (A.disjointUnion B') D}
    {Q'' : DecoratedCobordism (A.disjointUnion B) D}
    (h : IsComposite (A.identityCylinder.disjointSum Q) Q' Q'')
    (L : Relabelling E (Y.disjointUnion B)) :
    IsComposite
      ((X.disjointUnion A).identityCylinder.disjointSum
        ((Y.identityCylinder.disjointSum Q).relabelIn L))
      (((X.disjointUnion Y).identityCylinder.disjointSum Q').relabelIn
        (Relabelling.sumFour X Y A B'))
      (((X.disjointUnion Y).identityCylinder.disjointSum Q'').relabelIn
        (((Relabelling.refl (X.disjointUnion A)).sum L).trans (Relabelling.sumFour X Y A B))) := by
  have e₁ := (isDisjointUnion_identityCylinder X Y).isDiffeomorphic_disjointSum
  have e₂ := (isDisjointUnion_identityCylinder X A).isDiffeomorphic_disjointSum
  have h₁ := ((isComposite_identityCylinder (X.disjointUnion Y).identityCylinder).disjointUnion h
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)).of_isDiffeomorphic
      (e₁.disjointSum (isDiffeomorphic_refl _)) (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
  have e₃ : (((X.identityCylinder.disjointSum A.identityCylinder).disjointSum
      (Y.identityCylinder.disjointSum Q)).relabelIn
        ((Relabelling.refl (X.disjointUnion A)).sum L)).IsDiffeomorphic
      ((X.disjointUnion A).identityCylinder.disjointSum
        ((Y.identityCylinder.disjointSum Q).relabelIn L)) :=
    (isDiffeomorphic_disjointSum_relabelIn _ _ _ L).symm.trans
      (((isDiffeomorphic_relabelIn_refl _).trans e₂.symm).disjointSum (isDiffeomorphic_refl _))
  exact ((h₁.exchange hC hU hA hL).relabelIn hC hU hA hL _).of_isDiffeomorphic e₃
    (isDiffeomorphic_refl _) (isDiffeomorphic_relabelIn_relabelIn _ _ _)

end DecoratedCobordism

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hQu : ∀ {k l n : ℤ} {B : DecoratedSurface r} {I I' : DecoratedCobordism B B}
    {Q Q' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} {K K'},
      Q.IsPants k l → Q'.IsPants k l → I.IsIdentity → I'.IsIdentity →
        DecoratedCobordism.IsDisjointUnion I Q K → DecoratedCobordism.IsDisjointUnion I' Q' K' →
          ∀ {W X X'}, IsComposite W K X → IsComposite W K' X' →
            universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
              universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X')

include hC hU hA hL hP hZ hQu in
/-- A product has the class of the disjoint sum entered from one empty surface, followed by the
exchange and any pants. -/
theorem IsStatePairing.vector_eq_union_exchange {S T : DecoratedSurface r} {m n : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r (-m)).disjointUnion (gradingSphere r (-n)))
      (gradingSphere r (-(m + n)))} (hQ : Q.IsPants (-m) (-n)) {W W' X}
    (h : IsProductState W W' X) {X₀}
    (h₀ : IsComposite (W.disjointSum W').changeEmptyIn
      (((S.disjointUnion T).identityCylinder.disjointSum Q).relabelIn
        (Relabelling.sumFour S T (gradingSphere r (-m)) (gradingSphere r (-n)))) X₀) :
    universalSpace.vector (P _) X = universalSpace.vector (P _) X₀ :=
  hP.vector_eq_exchange hC hU hA hZ hQu hQ (isDisjointUnion_disjointSum _ _)
    (IsComposite.relabel_left _ (hL _)) h (isDisjointUnion_disjointSum W W') h₀

end Canon

end
