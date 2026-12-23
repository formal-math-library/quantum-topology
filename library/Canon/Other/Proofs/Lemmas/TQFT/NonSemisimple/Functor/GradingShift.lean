import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.BundleShift
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Factor
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.FusionConstant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SelfShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SphereShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Components
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Cylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.GradingRow

/-!
# The shift above a grading sphere

The identity of the sphere of a row is cut into two balls with a coupon. On `Ŝ_n` every sum along
such a sphere has an invariant fixed by `q^(-2 r' n β)`, and every shifted self-sum has that
multiple of the invariant, as the circle round the ends changes by it with its degree. So the shift
by `β` above `Ŝ_n` multiplies the states by that factor.

## Main results

* `Canon.SphereRow.isCutByCoupons`
* `Canon.IsSelfShiftFactor.of_circle`
* `Canon.IsStatePairing.vector_degreeShift_gradingSphere_eq_smul`
-/

noncomputable section

open Set Function Metric
open scoped Real Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface UnrolledWeightModule
open Skein (RibbonPicture couponPicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- The identity of the sphere of a row is cut into two balls that show a coupon, the incoming
surface and the first ball on one side and the outgoing surface and the second on the other. -/
def SphereRow.IsCutByCoupons (R : SphereRow r) : Prop :=
  ∃ (f : CouponColour (UnrolledWeightModule r) R.ends [])
    (g : CouponColour (UnrolledWeightModule r) [] R.ends)
    (K : DecoratedCobordism R.sphere R.sphere) (φ₁ φ₂ : E3 → K.Carrier)
    (e : K.Carrier → R.sphere.identityCylinder.Carrier),
    IsSphereCut R.sphere.identityCylinder K φ₁ φ₂ e R.ends (Skein.radialPlace R.ends.length)
      (couponPicture ⟨R.ends, [], f⟩) (couponPicture ⟨[], R.ends, g⟩) ∧
    K.HasAdaptedCollar ∧ K.HasAdaptedInCollar ∧
    ∃ O : Set K.Carrier, IsClopen O ∧ (∀ y, K.bordism.inFace y ∈ O) ∧
      (∀ y, K.bordism.outFace y ∉ O) ∧ φ₁ '' closedBall 0 4 ⊆ O ∧
      Disjoint (φ₂ '' closedBall 0 4) O

/-- The identity of the sphere of a row with a projective end is cut by coupons. -/
theorem SphereRow.isCutByCoupons (R : SphereRow r)
    (hP : ∃ p ∈ R.ends, CategoryTheory.Projective p.1) : R.IsCutByCoupons := by
  obtain ⟨L, hL⟩ := R.exists_isRayShift
  obtain ⟨_, _, N, φ₁, φ₂, e, h, -, hN, hNi, hO, -⟩ :=
    exists_isSphereCut_identityCylinder hL hP 0 0
  exact ⟨0, 0, N, φ₁, φ₂, e, h, hN, hNi, hO⟩

/-- Every self-sum along a sphere crossed by the ends `t` with coupons in the balls, shifted along
its crossing function by `β`, has `q` times the invariant. -/
def IsSelfShiftFactor (t : List (TangleEnd (UnrolledWeightModule r))) (β q : ℂ) : Prop :=
  ∀ (f : CouponColour (UnrolledWeightModule r) t [])
    (g : CouponColour (UnrolledWeightModule r) [] t)
    {X Y : ColouredTriple r} {ψ₁ ψ₂ : E3 → Y.manifold.carrier}
    {e : Y.manifold.carrier → X.manifold.carrier},
    X.IsSelfSum Y ψ₁ ψ₂ e t (Skein.radialPlace t.length) →
    ConnectedSpace Y.manifold.carrier → Y.IsCompatible →
    (RibbonPicture.ofGraph Y.graph).restrict (ψ₁ '' closedBall 0 4) =
      (couponPicture ⟨t, [], f⟩).map ψ₁ →
    (RibbonPicture.ofGraph Y.graph).restrict (ψ₂ '' closedBall 0 4) =
      (couponPicture ⟨[], t, g⟩).map ψ₂ →
    ∀ (L : C(Y.manifold.carrier, ℝ)) (G : C(X.manifold.carrier, {z : ℂ // z ≠ 0})),
    (∀ y ∉ ψ₁ '' closedBall 0 1 ∪ ψ₂ '' closedBall 0 1,
      (G (e y) : ℂ) = Complex.exp (2 * π * Complex.I * L y)) →
    (∀ v ∈ closedBall (0 : E3) 4, L (ψ₁ v) = crossingStep ‖v‖ - 1) →
    (∀ w ∈ closedBall (0 : E3) 4, L (ψ₂ w) = crossingStep (4 / max ‖w‖ 1)) →
    (∀ y, y ∉ ψ₁ '' closedBall 0 4 → y ∉ ψ₂ '' closedBall 0 4 → L y = 0) →
    ∀ θ : singularHomology 1 ↥X.graph.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
    (∀ γ : C(Circle, ↥X.graph.imageᶜ), θ (loopHomologyClass γ) = X.omega (loopHomologyClass γ) +
      CircleWinding.turnDegree (-β)
        (CircleWinding.increment ((G.comp ⟨Subtype.val, continuous_subtype_val⟩).comp γ))) →
    ∀ v v', X.IsExtendedCGPInvariant v →
      ColouredTriple.IsExtendedCGPInvariant ⟨X.manifold, X.graph, X.isClosed, θ⟩ v' → v' = q * v

/-- Ends round which a change of the degree of a circle multiplies its value by a multiplicative
`q`, one of them projective, have shifted self-sums with that factor. -/
theorem IsSelfShiftFactor.of_circle {t : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∃ w ∈ t, CategoryTheory.Projective w.1) {q : ℂ → ℂ} (hq₀ : q 0 = 1)
    (hmul : ∀ a b, q (a + b) = q a * q b)
    (hq : ∀ a β : ℂ, (∀ n : ℤ, a ≠ n) → (∀ n : ℤ, a + β ≠ n) →
      ((kirbyColour r (a + β)).sum fun U z ↦ z • (SlicedTangle.encircling true t U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t).eval id
          fun _ _ g ↦ g) =
      q β • ((kirbyColour r a).sum fun U z ↦ z • (SlicedTangle.encircling true t U :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t).eval id
          fun _ _ g ↦ g))
    (β : ℂ) : IsSelfShiftFactor t β (q β) := by
  intro f g X Y ψ₁ ψ₂ e h hc hY hp₁ _ L G hG hL₁ hL₂ hL₀ θ hθ v v' hv hv'
  obtain ⟨w, hw, hwP⟩ := hP
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hw
  rw [ColouredTriple.eq_windShift G _ hθ] at hv'
  exact h.eq_mul_of_windShift hc hY (h.exists_strand_off_couponPicture hp₁ (.inl i) hwP)
    ⟨_, hw, hwP⟩ hG hL₁ hL₂ hL₀ hq₀ hmul hq hv hv'

/-- The factor of the sphere of the pair is one. -/
theorem isSelfShiftFactor_pair (β : ℂ) : IsSelfShiftFactor (SphereRow.pair r).ends β 1 :=
  IsSelfShiftFactor.of_circle (q := fun _ ↦ 1)
    ⟨_, List.mem_cons_self,
      projective_of_iso_typical zero_mem_typicalParameters (CategoryTheory.Iso.refl _)⟩
    rfl (fun _ _ ↦ (one_mul 1).symm) (fun a c ha hac ↦ by
      rw [one_smul, sum_kirbyColour_eval_encircling_pair_flip zero_mem_typicalParameters ha,
        sum_kirbyColour_eval_encircling_pair_flip zero_mem_typicalParameters hac]) β

/-- The factor of the sphere of the bundle is `q^(-2 r' n β)`. -/
theorem isSelfShiftFactor_bundle (n : ℤ) (β : ℂ) :
    IsSelfShiftFactor (SphereRow.bundle r n).ends β
      (qPow r (-2 * (halfOrder r : ℂ) * n * β)) :=
  IsSelfShiftFactor.of_circle (q := fun b ↦ qPow r (-2 * (halfOrder r : ℂ) * n * b))
    ⟨_, List.mem_cons_self,
      projective_of_iso_typical zero_mem_typicalParameters (CategoryTheory.Iso.refl _)⟩
    (by simp [qPow]) (fun a b ↦ by rw [mul_add, qPow_add]) (fun a c ha hac ↦ by
      obtain ⟨E⟩ := nonempty_endsObject_periodicity_down (r := r) 0 0 n
      rw [sum_eval_encircling_conj E, sum_eval_encircling_conj E,
        sum_encircle_periodicity_dualPair_shift zero_mem_typicalParameters ha hac,
        CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul,
        show 2 * (halfOrder r : ℂ) * ((-n : ℤ) : ℂ) * c = -2 * (halfOrder r : ℂ) * n * c by
          push_cast; ring]) β

/-- Where the identity of the sphere of a row is cut by coupons and both kinds of sums along the
sphere keep to the factor `q`, a shift by `β` above the sphere multiplies the states by `q`. -/
theorem SphereRow.IsCutByCoupons.vector_degreeShift_eq_smul {R : SphereRow r}
    (hR : R.IsCutByCoupons) (hr : ¬ 4 ∣ r) {P : StatePairing r} (hP : IsStatePairing P) {β q : ℂ}
    (hself : IsSelfShiftFactor R.ends β q)
    (hsum : ∀ (f : CouponColour (UnrolledWeightModule r) R.ends [])
      (g : CouponColour (UnrolledWeightModule r) [] R.ends)
      {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier}
      {ψ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
      {e₂ : Y₂.manifold.carrier → X.manifold.carrier},
      X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ R.ends (Skein.radialPlace R.ends.length) →
      ConnectedSpace Y₁.manifold.carrier → ConnectedSpace Y₂.manifold.carrier →
      Y₁.IsCompatible → Y₂.IsCompatible →
      (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) =
        (couponPicture ⟨R.ends, [], f⟩).map ψ₁ →
      (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) =
        (couponPicture ⟨[], R.ends, g⟩).map ψ₂ →
      ∀ v, X.IsExtendedCGPInvariant v → q * v = v)
    (B : DecoratedSurface r) (W : DecoratedCobordism (empty r) (B.disjointUnion R.sphere)) :
    universalSpace.vector (P (B.disjointUnion R.sphere))
        (W.degreeShift (Fin.append 0 fun _ ↦ QuotientAddGroup.mk β)) =
      q • universalSpace.vector (P (B.disjointUnion R.sphere)) W := by
  obtain ⟨f, g, K, φ₁, φ₂, e, h, hK, hKi, O, hO, hin, hout, h₁, h₂⟩ := hR
  refine h.vector_degreeShift_eq_smul (β := β) hr hP (fun {C C' ψ₁ ψ₂ e'} hC {L F} hF hL₁ hL₂ hL₀
      {hi ho ha} z z' hz hz' ↦ ?_) hK hKi hO hin h₁ h₂ (fun y ↦ ?_) W
  · refine hC.zValue_shiftAlong hr hF hL₁ hL₂ hL₀ (fun Y ι D ↦ ?_) (hsum f g) (hself f g) hz hz'
    obtain ⟨n, Z, κ, l₀, D', hdisj, hs⟩ := hC.exists_components D
    refine ⟨n, Z, κ, l₀, D', hs.imp ?_ ?_⟩
    · rintro ⟨l₁, l₂, χ₁, χ₂, hl, -, ⟨e₁, e₂, hs, -⟩, hχ₁, hχ₂, hp⟩
      exact ⟨l₁, l₂, χ₁, χ₂, hl, hχ₁, hχ₂, ⟨e₁, e₂, hs⟩, hp⟩
    · rintro ⟨l₁, χ₁, χ₂, -, hs, hχ₁, hχ₂, hp⟩
      exact ⟨l₁, χ₁, χ₂, hχ₁, hχ₂, hs, hdisj, hp⟩
  · rw [if_neg (hout y)]
    rfl

/-- **The shift above a grading sphere.** The shift by `β` above `Ŝ_n` acts by
`q^(-2 r' n β)`. -/
theorem IsStatePairing.vector_degreeShift_gradingSphere_eq_smul (hr : ¬ 4 ∣ r)
    {P : StatePairing r} (hP : IsStatePairing P)
    (B : DecoratedSurface r) (n : ℤ) (β : ℂ)
    (W : DecoratedCobordism (empty r) (B.disjointUnion (gradingSphere r n))) :
    universalSpace.vector (P (B.disjointUnion (gradingSphere r n)))
        (W.degreeShift (Fin.append 0 fun _ ↦ QuotientAddGroup.mk β)) =
      qPow r (-2 * (halfOrder r : ℂ) * n * β) • universalSpace.vector (P _) W := by
  have hZ := existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant hr)
    (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr)
  have hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) K K', IsComposite M N K → IsComposite M N K' →
        K.IsDiffeomorphic K' := fun _ _ _ _ h h' ↦ IsComposite.isDiffeomorphic h h'
  have hproj : CategoryTheory.Projective (highestWeightModule r 0) :=
    projective_of_iso_typical zero_mem_typicalParameters (CategoryTheory.Iso.refl _)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show qPow r (-2 * (halfOrder r : ℂ) * ((0 : ℤ) : ℂ) * β) = 1 by simp [qPow]]
    exact hP.vector_degreeShift_const_of_relabel hU hZ (SphereRow.pairRelabelling r)
      ((SphereRow.isCutByCoupons _ ⟨_, List.mem_cons_self, hproj⟩).vector_degreeShift_eq_smul hr hP
        (isSelfShiftFactor_pair β)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ one_mul _) B W
  obtain ⟨R⟩ := SphereRow.exists_bundleRelabelling r hn
  refine hP.vector_degreeShift_const_of_relabel hU hZ R ((SphereRow.isCutByCoupons _ ⟨_,
    List.mem_cons_self, hproj⟩).vector_degreeShift_eq_smul hr hP (isSelfShiftFactor_bundle n β)
      fun f g X Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ h hc₁ hc₂ hY₁ hY₂ hp₁ hp₂ v hv ↦ ?_) B W
  refine h.qPow_mul_eq_of_bundle zero_mem_typicalParameters hc₁ hc₂ hY₁ hY₂ ?_ ?_ hv β
  · obtain ⟨k, hk, hs⟩ := h.chart₁.exists_strand_off_couponPicture _ hp₁
      (.inl ⟨0, by simp⟩)
    exact ⟨k, by rw [hk]; exact hproj, hs⟩
  · obtain ⟨k, hk, hs⟩ := h.chart₂.exists_strand_off_couponPicture _ hp₂
      (.inr ⟨0, by simp⟩)
    exact ⟨k, by rw [hk]; exact hproj, hs⟩

end Canon

end
