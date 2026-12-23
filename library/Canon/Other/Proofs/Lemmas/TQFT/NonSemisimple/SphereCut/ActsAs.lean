import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Maps
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.TubeCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Beside
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Glued
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Value

/-!
# A cobordism acts as its cut along a sphere

When the values of closed cobordisms are `c` times those of their cuts along a sphere with given
pictures in the balls, a cobordism acts as `c` times its cut: beside an identity, after a state
and before a test the cut is again one of a closed cobordism. So if the cut of an identity is a test
followed by a state and the factor of the values is not zero, the identity acts as a non-zero
multiple of that composite.

## Main results

* `Canon.DecoratedCobordism.IsSphereCut.actsAs`
* `Canon.DecoratedCobordism.IsSphereCut.exists_actsAs_composite`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface
open Skein (RibbonPicture SpacePicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- **Acting as the cut.** A cobordism with adapted collars acts as `c` times its cut with
adapted collars when closed cobordisms have `c` times the values of their cuts with the same
pictures in the balls. -/
theorem DecoratedCobordism.IsSphereCut.actsAs (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) {c : ℂ}
    (hval : ∀ {C C' : DecoratedCobordism (empty r) (empty r)} {φ₁ φ₂ : E3 → C'.Carrier}
      {e : C'.Carrier → C.Carrier}, C.IsSphereCut C' φ₁ φ₂ e t x P₁ P₂ →
      ∀ z z', C.IsZValue z → C'.IsZValue z' → z = c * z')
    {S T : DecoratedSurface r} {K K' : DecoratedCobordism S T} {φ₁ φ₂ : E3 → K'.Carrier}
    {e : K'.Carrier → K.Carrier} (h : K.IsSphereCut K' φ₁ φ₂ e t x P₁ P₂)
    (hK : K.HasAdaptedCollar) (hKi : K.HasAdaptedInCollar) (hK' : K'.HasAdaptedCollar)
    (hK'i : K'.HasAdaptedInCollar) : ActsAs P c K K' := by
  intro B W X X' hX hX'
  refine universalSpace.ext_evaluate fun N ↦ ?_
  simp only [map_smul, universalSpace.evaluate_vector, smul_eq_mul]
  obtain ⟨N₀, hN, -, hN₀⟩ := N.exists_adaptedCollars
  obtain ⟨W₀, hW, hW₀, -⟩ := W.exists_adaptedCollars
  obtain ⟨L, L', χ₁, χ₂, E, hL, hcomp, hcomp', hLi, hLi'⟩ :=
    (h.disjointSum_left B.identityCylinder).exists_glued_left
      (B.hasAdaptedCollar_identityCylinder.disjointSum hK)
      (B.hasAdaptedCollar_identityCylinder.disjointSum hK') hN₀
  obtain ⟨C, C', _, _, _, hC, hcompC, hcompC'⟩ := hL.exists_glued_right hW₀
    (hLi (B.hasAdaptedInCollar_identityCylinder.disjointSum hKi))
    (hLi' (B.hasAdaptedInCollar_identityCylinder.disjointSum hK'i))
  have hval' : ∀ {J : DecoratedCobordism (B.disjointUnion S) (B.disjointUnion T)} {Y L C},
      IsComposite W J Y → IsComposite J N₀ L → IsComposite W₀ L C →
      C.IsZValue (P (B.disjointUnion T) N Y) := fun {J Y L C} hY hL hC ↦ by
    have hN' : IsComposite J N L :=
      hL.of_isDiffeomorphic (isDiffeomorphic_refl _) hN.symm (isDiffeomorphic_refl _)
    rw [IsStatePairing.apply_composite hP
      (existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant
        hr) (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr))
      (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦ IsComposite.isDiffeomorphic_assoc
        (fun h h' ↦ IsComposite.isDiffeomorphic h h') h₁ h₂ h₃ h₄) hY hN']
    exact (hP _ L W).2 C
      (hC.of_isDiffeomorphic hW.symm (isDiffeomorphic_refl _) (isDiffeomorphic_refl _))
  exact hval hC _ _ (hval' hX hcomp hcompC) (hval' hX' hcomp' hcompC')

/-- **Cutting an identity.** Suppose that the invariants of triples showing the two balls multiply
to `u` times that of a sum and are `η λ u` times that of a self-sum, with `u` not zero. If the cut
of an identity is the test `Bd` followed by the
state `Bu`, the identity acts as a non-zero multiple of the composite of test and state. -/
theorem DecoratedCobordism.IsSphereCut.exists_actsAs_composite (hr : ¬ 4 ∣ r)
    (hP : IsStatePairing P) {u : ℂ}
    (hsum : ∀ {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier}
      {ψ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
      {e₂ : Y₂.manifold.carrier → X.manifold.carrier}, X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x →
      (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ →
      (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂ →
      ∀ v v₁ v₂, X.IsExtendedCGPInvariant v → Y₁.IsExtendedCGPInvariant v₁ →
        Y₂.IsExtendedCGPInvariant v₂ → v₁ * v₂ = u * v)
    (hself : ∀ {X Y : ColouredTriple r} {ψ₁ ψ₂ : E3 → Y.manifold.carrier}
      {e : Y.manifold.carrier → X.manifold.carrier}, X.IsSelfSum Y ψ₁ ψ₂ e t x →
      (RibbonPicture.ofGraph Y.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ →
      (RibbonPicture.ofGraph Y.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂ →
      ∀ v w, X.IsExtendedCGPInvariant v → Y.IsExtendedCGPInvariant w →
        w = cgpEta r * cgpLambda r * u * v)
    {S : DecoratedSurface r} {Bu : DecoratedCobordism (empty r) S}
    {Bd : DecoratedCobordism S (empty r)} {N : DecoratedCobordism S S} {φ₁ φ₂ : E3 → N.Carrier}
    {e : N.Carrier → S.identityCylinder.Carrier}
    (h : IsSphereCut S.identityCylinder N φ₁ φ₂ e t x P₁ P₂) (hN : IsComposite Bd Bu N)
    (hNo : N.HasAdaptedCollar) (hNi : N.HasAdaptedInCollar)
    (hu : u ≠ 0) :
    ∃ (N : DecoratedCobordism S S) (c : ℂ), c ≠ 0 ∧ IsComposite Bd Bu N ∧
      ActsAs P c S.identityCylinder N := by
  have hs : (Real.sqrt (halfOrder r) : ℂ) ≠ 0 := by
    have : halfOrder r ≠ 0 := by
      have : 2 ≤ r := Nat.AtLeastTwo.prop
      rw [halfOrder]; split_ifs <;> omega
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  have hc : cgpEta r * u ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne r)) hs)) hu
  exact ⟨N, (cgpEta r * u)⁻¹, inv_ne_zero hc, hN, h.actsAs hr hP
    (fun hC z z' hz hz' ↦ by rw [hC.zValue_eq_mul hr hsum hself hz hz', inv_mul_cancel_left₀ hc])
    S.hasAdaptedCollar_identityCylinder S.hasAdaptedInCollar_identityCylinder hNo hNi⟩

end Canon

end
