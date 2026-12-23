import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Assoc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Associativity
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Natural
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.NormalFormExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.PantsBijective
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.UnitBijective
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.UnitValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Unitality
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.LeftUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsVector
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBallUnique

/-!
# The graded theory as a monoidal functor

For `r` not divisible by `4` closed cobordisms have one value each, so a pairing by it exists.
Composites exist, are unique and associate, identity cylinders are units, pants and the ball with
one arc exist and are unique, and the class of the ball is not zero. So for such a pairing the
graded spaces are a monoidal functor with coherence maps `Pᵗ` and `u₀` as soon as pants are
associative, unital and injective in the theory, values multiply on disjoint unions, the states of
single spheres are those of the ball and shift by their degrees, and spheres span the states of
connected surfaces.

## Main results

* `Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd`;
* `Canon.exists_isStatePairing_of_not_dvd`, `Canon.DecoratedCobordism.exists_isUnitBall`;
* `Canon.IsStatePairing.exists_isMonoidalFunctor`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

/-- For `r` not divisible by `4` every closed decorated cobordism has exactly one value. -/
theorem DecoratedCobordism.existsUnique_isZValue_of_not_dvd (hr : ¬ 4 ∣ r)
    (C : DecoratedCobordism (empty r) (empty r)) : ∃! z, C.IsZValue z :=
  existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant hr)
    (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr) C

/-- For `r` not divisible by `4` a pairing by the values of the closed composites exists. -/
theorem exists_isStatePairing_of_not_dvd (hr : ¬ 4 ∣ r) :
    ∃ P : StatePairing r, IsStatePairing P :=
  exists_isStatePairing (fun _ W N ↦ exists_isComposite W N)
    (fun _ _ _ _ _ h h' ↦ h.isDiffeomorphic h') (existsUnique_isZValue_of_not_dvd hr)
    fun _ _ _ h hz ↦ hz.of_isDiffeomorphic
      (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr) h

variable (r) in
/-- A ball of the unit exists. -/
theorem DecoratedCobordism.exists_isUnitBall :
    ∃ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall :=
  ⟨BallArc.cobordism r, rfl, rfl, rfl, rfl, rfl, BallArc.domain.val,
    ⟨BallArc.domain.contMDiff_val, BallArc.domain.val_injective,
      fun x ↦ (BallArc.domain.bijective_differential_val x).1,
      BallArc.domain.isOrientationPreserving_val, BallArc.domain.range_val,
      fun _ hx ↦ BallArc.val_image r hx, BallArc.band_planar r, BallArc.pathValue_eq_zero r⟩,
    BallArc.val_outFace, 0, BallArc.val_band_zero, BallArc.val_band_one⟩

variable {P : StatePairing r}

/-- The graded spaces of a pairing are a monoidal functor with coherence maps `Pᵗ` and `u₀`, given
the laws of pants, the states of spheres and their spanning of connected surfaces. -/
theorem IsStatePairing.exists_isMonoidalFunctor (hr : ¬ 4 ∣ r) (hP : IsStatePairing P)
    (hPA : ∀ {k l p kl lp n : ℤ} {B : DecoratedSurface r}
      {Q₁ : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r kl)}
      {Q₂ : DecoratedCobordism ((gradingSphere r kl).disjointUnion (gradingSphere r p))
        (gradingSphere r n)}
      {Q₁' : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r p))
        (gradingSphere r lp)}
      {Q₂' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r lp))
        (gradingSphere r n)} {R R'},
        Q₁.IsPants k l → Q₂.IsPants kl p → Q₁'.IsPants l p → Q₂'.IsPants k lp →
          IsComposite (Q₁.disjointSum (gradingSphere r p).identityCylinder) Q₂ R →
            IsComposite ((gradingSphere r k).identityCylinder.disjointSum Q₁') Q₂' R' →
              ∀ {W X X'}, IsComposite W (B.identityCylinder.disjointSum R) X →
                IsComposite W (B.identityCylinder.disjointSum
                    (R'.relabelIn (Relabelling.sumAssoc _ _ _))) X' →
                  universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
                    universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X')
    (hPuL : ∀ {k l : ℤ} {B : DecoratedSurface r}
      {Bu : DecoratedCobordism (empty r) (gradingSphere r k)}
      {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r l)} {R},
        Bu.IsUnitBall → Q.IsPants k l →
          IsComposite (Bu.disjointSum (gradingSphere r l).identityCylinder) Q R →
            ∀ {W X}, IsComposite W (B.identityCylinder.disjointSum
                (R.relabelIn (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l)))) X →
              universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) X =
                universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) W)
    (hPuR : ∀ {k l : ℤ} {B : DecoratedSurface r}
      {Bu : DecoratedCobordism (empty r) (gradingSphere r k)}
      {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r k))
        (gradingSphere r l)} {R},
        Bu.IsUnitBall → Q.IsPants l k →
          IsComposite ((gradingSphere r l).identityCylinder.disjointSum Bu) Q R →
            ∀ {W X}, IsComposite W (B.identityCylinder.disjointSum
                (R.relabelIn (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)) X →
              universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) X =
                universalSpace.vector (P (B.disjointUnion (gradingSphere r l))) W)
    (hM : ∀ {k l n : ℤ} {B : DecoratedSurface r}
      {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r n)}, Q.IsPants k l → ∀ f,
          IsStateSpaceMap P (B.identityCylinder.disjointSum Q) f → Injective f)
    (h0 : ∀ n : ℤ, n ≠ 0 → Subsingleton (decoratedStateSpace P (gradingSphere r n)))
    (h1 : ∀ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall →
      Submodule.span ℂ {universalSpace.vector (P (gradingSphere r (-0))) B} = ⊤)
    (hS : ∀ (B : DecoratedSurface r) (n : ℤ) (β : ℂ)
      (W : DecoratedCobordism (empty r) (B.disjointUnion (gradingSphere r n))),
        universalSpace.vector (P (B.disjointUnion (gradingSphere r n)))
            (W.degreeShift (Fin.append 0 fun _ ↦ QuotientAddGroup.mk β)) =
          qPow r (-2 * (halfOrder r : ℂ) * n * β) • universalSpace.vector (P _) W)
    (hX : ∀ {A B : DecoratedSurface r} (N : DecoratedCobordism A (empty r))
      (N' : DecoratedCobordism B (empty r)),
        ∃ N'' : DecoratedCobordism (A.disjointUnion B) (empty r), ∀ W W',
          P (A.disjointUnion B) N'' ((W.disjointSum W').changeEmptyIn (B := empty r)) =
            P A N W * P B N' W')
    (hconn : ∀ S : DecoratedSurface r, S.numComponents = 1 →
      ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ)
        (G : ∀ j, DecoratedCobordism (gradingSphere r (n j)) S), IsSpanningStateFamily P G) :
    ∃ (Pt : ∀ S T : DecoratedSurface r, gradedStateSpace P S ⊗[ℂ] gradedStateSpace P T →ₗ[ℂ]
        gradedStateSpace P (S.disjointUnion T))
      (u : ℂ →ₗ[ℂ] gradedStateSpace P (empty r)),
      (∀ S T, IsPantsProduct P S T (Pt S T)) ∧ IsUnitMap P u ∧
        ∃ _ : ∀ S : DecoratedSurface r, Module.Finite ℂ (gradedStateSpace P S),
        IsMonoidalFunctor (V := gradedStateSpace P) (gradedMultidegreePart P)
          (fun _ _ M F ↦ IsGradedStateSpaceMap P M F) Pt u := by
  have hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U), ∃ K, IsComposite M N K := exists_isComposite
  have hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) K K',
      IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K' :=
    fun _ _ _ _ h h' ↦ h.isDiffeomorphic h'
  have hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
      (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) MN NL K K',
      IsComposite M N MN → IsComposite MN L K → IsComposite N L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' :=
    fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  have hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
      IsComposite S.identityCylinder M M := isComposite_identityCylinder_left
  have hZ := existsUnique_isZValue_of_not_dvd hr
  have hQ := exists_isPants_degrees r
  have hB : ∃ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall :=
    exists_isUnitBall r
  have hQu : ∀ {k l n : ℤ} {B : DecoratedSurface r} {I I' : DecoratedCobordism B B}
      {Q Q' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r n)} {K K'},
        Q.IsPants k l → Q'.IsPants k l → I.IsIdentity → I'.IsIdentity →
          DecoratedCobordism.IsDisjointUnion I Q K → DecoratedCobordism.IsDisjointUnion I' Q' K' →
            ∀ {W X X'}, IsComposite W K X → IsComposite W K' X' →
              universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X =
                universalSpace.vector (P (B.disjointUnion (gradingSphere r n))) X' :=
    hP.vector_eq_of_isPants hZ
  have hN := fun S ↦ hP.exists_normalForm hZ hC hU hA hL hconn S
  have hu₀ : ∀ B : DecoratedCobordism (empty r) (gradingSphere r (-0)), B.IsUnitBall →
      universalSpace.vector (P (gradingSphere r (-0))) B ≠ 0 := fun B hB₀ h ↦ by
    let L := Relabelling.ofEmptyLeft (empty r) (gradingSphere r (-0))
    obtain ⟨e, he⟩ := hP.exists_linearEquiv_relabel hU hZ L
    refine hP.vector_ne_zero_of_isUnitState hZ hr (X := B.relabel L) ⟨B, _, hB₀,
      (isIdentity_identityCylinder _).relabel L, isComposite_relabel_identityCylinder B L⟩ ?_
    rw [← he, h, map_zero]
  choose Pt hPt using fun S T ↦ hP.exists_isPantsProduct hC hU hA hZ hQ hQu S T
  obtain ⟨u, hu⟩ := exists_isUnitMap hC hB fun _ _ _ _ _ hB hB' h h' ↦
    hP.vector_eq_of_isUnitBall hZ hB hB' h h'
  have hfin : ∀ S, Module.Finite ℂ (gradedStateSpace P S) := fun S ↦
    hP.finite_gradedStateSpace hC hU hA hZ hQ hM hB h0 h1 hS hN S
  exact ⟨Pt, u, hPt, hu, hfin,
    { isInternal := fun S ↦ hP.isInternal_gradedMultidegreePart hC hU hA hZ hQ hM hB h0 h1 hS hN S
      exists_map := fun _ _ M ↦ hP.exists_isGradedStateSpaceMap hZ hU hA M
      map_unique := fun _ _ _ _ _ _ h hF hF' ↦ isGradedStateSpaceMap_unique h hF hF'
      map_degree := fun _ _ _ _ k hF ↦
        hP.map_gradedMultidegreePart_le hC hU hA hZ hQ hM hB h0 h1 hS hN hF k
      map_id := fun _ _ _ hI hF ↦ hP.isGradedStateSpaceMap_id hZ hU hI hF
      map_comp := fun _ _ _ _ _ _ _ _ _ h hF hG hH ↦
        hP.isGradedStateSpaceMap_comp hZ hA h hF hG hH
      bijective_product := fun S T ↦
        hP.bijective_pantsProduct hC hU hA hL hZ hX hQ hQu hM hB h0 h1 hS hN (hPt S T)
      map_product_part := fun S T j ↦
        hP.map_pantsProduct_part hC hU hA hL hZ hX hQ hQu hM hB h0 h1 hS hN (hPt S T) j
      natural := fun S T S' T' _ _ _ _ _ _ hK hF hG hH ↦
        hP.pantsProduct_natural hC hU hA hL hZ hQ hQu hK hF hG hH (hPt S T) (hPt S' T')
      bijective_unit := hP.bijective_unitMap hU hZ h0 h1 hu₀ hu
      associativity := fun S T U _ a hM ha ↦
        hP.pantsProduct_assoc hC hU hA hL hZ hQ hQu hPA hM ha (hPt _ _) (hPt _ _) (hPt _ _)
          (hPt _ _)
      left_unitality := fun S _ _ hM ha ↦
        hP.pantsProduct_left_unitality hPuL hC hU hA hL hZ hQ hQu hM ha (hPt _ _) hu
      right_unitality := fun S _ _ hM hb ↦
        hP.pantsProduct_right_unitality hPuR hC hU hA hL hZ hQ hQu hM hb (hPt _ _) hu }⟩

end Canon

end
