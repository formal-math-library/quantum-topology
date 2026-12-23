import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveRecolouring
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedEquivalence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AdInvariant.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.Evaluation

/-!
# The evaluations of bottom tangles are invariants of their framed closures

Bottom tangles whose closures with framings draw one oriented framed link give one value to an
ad-invariant functional with these framings. For a family of functionals on which the ribbon
element is a scalar this is an identity between the sums over assignments of the functionals to
the components, weighted by the powers of the scalars.

## Main results

* `Canon.BottomTangleDiagram.lift_universalInvariant_eq_of_representsFramed`
* `Canon.BottomTangleDiagram.sum_prod_zpow_mul_lift_universalInvariant_eq`
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BottomTangleDiagram

open BeadCalculus SlicedTangle

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v)

/-- Bottom tangles whose closures with framings draw one oriented framed link have one value
under an ad-invariant functional with these framings. -/
theorem lift_universalInvariant_eq_of_representsFramed {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ)
    {n n' : ℕ} {T : BottomTangleDiagram n} {T' : BottomTangleDiagram n'} {f : Fin n → ℤ}
    {f' : Fin n' → ℤ} {F : SpatialFramedLink}
    (hF : (T.framedClosure f).linkDiagram.RepresentsFramed F)
    (hF' : (T'.framedClosure f').linkDiagram.RepresentsFramed F) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun i =>
        χ ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit ^ (-f i) : Hˣ) : H))
      (universalInvariant hv T) =
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n') k).compLinearMap fun i =>
        χ ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit ^ (-f' i) : Hˣ) : H))
      (universalInvariant hv T') := by
  have key : ∀ {m : ℕ} (U : BottomTangleDiagram m) {g : Fin m → ℤ},
      (U.framedClosure g).linkDiagram.RepresentsFramed F →
      ∃ d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] [],
        d.IsNumberedDiagram ∧
          (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
            U.framedClosure g := fun {m} U {g} hU => by
    obtain ⟨w, -, hrec, number⟩ := U.exists_isNumberedDiagram_framedClosure
    obtain ⟨σ, d, hd, hs⟩ := number hU
    refine ⟨d, hd, SlicedTangle.ext ?_⟩
    show d.slices.map _ = _
    rw [hs, List.map_append, colourStrands_colouredArcs, List.map_map]
    refine congrArg₂ (· ++ ·) (colouredArcs_unit g) (.trans ?_ hrec)
    exact List.map_congr_left fun x _ => Slice.colourStrands_colourStrands _ _ x
  obtain ⟨d, hd, he⟩ := key T hF
  obtain ⟨d', hd', he'⟩ := key T' hF'
  rw [← T.adInvariantEvaluation_framedClosure hv hχ f,
    ← T'.adInvariantEvaluation_framedClosure hv hχ f', ← he, ← he']
  exact adInvariantEvaluation_eq_of_equivalent hv hχ ((hd.equivalent hd').colourStrands _)

/-- A product of combinations of functionals is the sum over the choices of one in each factor. -/
theorem lift_mkPiAlgebra_compLinearMap_sum {S : Type*} [Fintype S] {n : ℕ}
    (c : Fin n → S → k) (χ : S → H →ₗ[k] k) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun i =>
        ∑ a, c i a • χ a) =
      ∑ g : Fin n → S, (∏ i, c i (g i)) •
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
          fun i => χ (g i)) :=
  PiTensorProduct.ext <| MultilinearMap.ext fun x => by
    classical
    simp [Fintype.prod_sum, Finset.prod_mul_distrib]

/-- A functional on which the ribbon element is a scalar turns its powers into those of the
scalar. -/
theorem map_ribbon_zpow_mul {χ : H →ₗ[k] k} (θ : kˣ) (hθ : ∀ x, χ (v * x) = θ * χ x) :
    ∀ (z : ℤ) (x : H),
      χ (((hv.isUnit.unit ^ z : Hˣ) : H) * x) = ((θ ^ z : kˣ) : k) * χ x := by
  intro z
  induction z with
  | zero => simp
  | succ m ih =>
    intro x
    rw [add_comm, zpow_one_add, zpow_one_add, Units.val_mul, Units.val_mul, mul_assoc,
      IsUnit.unit_spec, hθ, ih, mul_assoc]
  | pred m ih =>
    intro x
    have hinv : ∀ y, χ ((hv.isUnit.unit⁻¹ : Hˣ) * y) = (θ⁻¹ : kˣ) * χ y := fun y => by
      refine θ.isUnit.mul_left_cancel ?_
      rw [← hθ, ← mul_assoc v, IsUnit.mul_val_inv, one_mul, ← mul_assoc, Units.mul_inv, one_mul]
    rw [show (-(m : ℤ) - 1) = -1 + -(m : ℤ) by ring, zpow_add, zpow_add, zpow_neg_one,
      zpow_neg_one, Units.val_mul, Units.val_mul, mul_assoc, hinv, ih, mul_assoc]

/-- For ad-invariant functionals on which the ribbon element is a scalar, the sums over their
assignments to the components, weighted by the scalars to the framings, agree on bottom tangles
whose closures with the framings draw one oriented framed link. -/
theorem sum_prod_zpow_mul_lift_universalInvariant_eq {S : Type*} [Fintype S]
    {χ : S → H →ₗ[k] k} (hχ : ∀ a, IsAdInvariant (χ a)) (θ : S → kˣ)
    (hθ : ∀ a x, χ a (v * x) = θ a * χ a x) {n n' : ℕ} {T : BottomTangleDiagram n}
    {T' : BottomTangleDiagram n'} {f : Fin n → ℤ} {f' : Fin n' → ℤ} {F : SpatialFramedLink}
    (hF : (T.framedClosure f).linkDiagram.RepresentsFramed F)
    (hF' : (T'.framedClosure f').linkDiagram.RepresentsFramed F) :
    ∑ g : Fin n → S, (∏ i, ((θ (g i) ^ (-f i) : kˣ) : k)) *
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
          fun i => χ (g i)) (universalInvariant hv T) =
      ∑ g : Fin n' → S, (∏ i, ((θ (g i) ^ (-f' i) : kˣ) : k)) *
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n') k).compLinearMap
          fun i => χ (g i)) (universalInvariant hv T') := by
  have hsum : IsAdInvariant (∑ a, χ a) := fun h x => by
    simp [hχ _ h x, Finset.mul_sum]
  have hpow := fun (z : ℤ) a x => map_ribbon_zpow_mul hv (θ a) (hθ a) z x
  have hexp : ∀ {m : ℕ} (U : BottomTangleDiagram m) (g : Fin m → ℤ),
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap fun i =>
          (∑ a, χ a) ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit ^ (-g i) : Hˣ) : H))
        (universalInvariant hv U) =
      ∑ c : Fin m → S, (∏ i, ((θ (c i) ^ (-g i) : kˣ) : k)) *
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin m) k).compLinearMap
          fun i => χ (c i)) (universalInvariant hv U) := fun {m} U g => by
    rw [show (fun i => (∑ a, χ a) ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit ^ (-g i) : Hˣ) : H)) =
        fun i => ∑ a, ((θ a ^ (-g i) : kˣ) : k) • χ a from
      funext fun i => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul, hpow],
      lift_mkPiAlgebra_compLinearMap_sum]
    simp
  rw [← hexp T f, ← hexp T' f']
  exact lift_universalInvariant_eq_of_representsFramed hv hsum hF hF'

end Canon.BottomTangleDiagram

end
