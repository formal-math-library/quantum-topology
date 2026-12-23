import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.ClosedWord
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.LinkInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.TruncatedTrace

/-!
# Coloured traces and the universal invariant of a bottom tangle

For a braid word whose closure is the framed closure of a bottom tangle, the coloured traces over
formal series, combined by coefficients of the colours, are the quantum traces at the universal
invariant of the bottom tangle, combined by the same coefficients and by the powers of the twists
that the framings give. One functional closes all components, so the combinations are symmetrical
in the components.

## Main results

* `Canon.FormalQuantumGroup.sum_colourings_colouredTrace_eq_lift`: modulo `ℏ ^ N`.
* `Canon.FormalQuantumGroup.sum_colourings_colouredTrace`: over series in `√ℏ`.
-/

noncomputable section

open scoped TensorProduct
open PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} [IsSymmetrisedCartan D.a d]
  {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j)) (h : IsStandardData D d w)
  (hd : ∀ i, (d i : k) = D.d i) {n : ℕ} (T : BottomTangleDiagram n) {f : Fin n → ℤ}
  {F : SpatialFramedLink} {m : ℕ} {u : BraidWord (m + 1)}
  {l : Fin (m + 1) → Fin F.numComponents}

include hd in
/-- **The coloured traces modulo `ℏ ^ N`.** For twist scalars `θ` of the colours and coefficients
`c`, the coloured traces of the word on the colourings of the components and the quantum traces at
the universal invariant on the colourings of the slots have equal combinations. -/
theorem sum_colourings_colouredTrace_eq_lift {N : ℕ} (θ : J → (TruncScalar k N)ˣ)
    (hθ : ∀ j x, truncFunctional (N := N) ((Λ j).toMatrixRep.balancedTrace w)
        (truncRibbon N h * x) =
      θ j * truncFunctional (N := N) ((Λ j).toMatrixRep.balancedTrace w) x)
    (hF : (T.framedClosure f).linkDiagram.RepresentsFramed F)
    (hl : BraidGroup.IsLabelledClosure (BraidGroup.ofWord u) F l) (c : J → TruncScalar k N) :
    ∑ g : Fin F.numComponents → J, (∏ i, c (g i)) *
        Ideal.Quotient.mk _ (colouredTrace Λ h (g ∘ l) u.reverse) =
      ∑ g : Fin n → J, (∏ i, c (g i)) * (∏ i, ((θ (g i) ^ (-f i) : (TruncScalar k N)ˣ) :
          TruncScalar k N)) *
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (TruncScalar k N) (Fin n)
            (TruncScalar k N)).compLinearMap fun i =>
          truncFunctional (N := N) ((Λ (g i)).toMatrixRep.balancedTrace w))
        (Canon.universalInvariant (isRibbonElement_truncRibbon (N := N) h) T) := by
  set hv := isRibbonElement_truncRibbon (N := N) h
  have hG := balancedElement_truncRibbon (N := N) h
  set χ := fun j => truncFunctional (N := N) ((Λ j).toMatrixRep.balancedTrace w)
  have hχ : IsAdInvariant (∑ j, c j • χ j) := fun a x => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, χ,
      (Λ _).toMatrixRep.isAdInvariant_truncFunctional_balancedTrace h a x]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hplain : ∀ j x, χ j (truncBalanced D d w N (-1) * x) =
      (sumTruncRep Λ x * colourProjection (TruncScalar k N) j).trace := fun j x => by
    rw [trace_sumTruncRep_mul_colourProjection]
    have htwist : ∀ p, χ j p =
        truncFunctional (Λ j).toMatrixRep.plainTrace (truncBalanced D d w N 1 * p) := fun p => by
      obtain ⟨p, rfl⟩ := truncMk_surjective p
      simp only [χ, truncBalanced, ← map_mul, truncFunctional_truncMk]
      simp [MatrixRep.balancedTrace]
    rw [htwist, ← mul_assoc, truncBalanced_mul_neg, one_mul]
  have hμ : (∑ j, c j • χ j) ∘ₗ LinearMap.mulLeft (TruncScalar k N)
        (HopfAlgebra.antipode (TruncScalar k N) (balancedElement hv)) =
      ∑ j, c j • (Matrix.traceLinearMap _ (TruncScalar k N) (TruncScalar k N) ∘ₗ
        LinearMap.mulRight (TruncScalar k N) (colourProjection (TruncScalar k N) j) ∘ₗ
          (sumTruncRep Λ (N := N)).toLinearMap) := LinearMap.ext fun x => by
    rw [hG, antipode_truncBalanced]
    simp [hplain]
  have key := BottomTangleDiagram.lift_universalInvariant_eq_closedWordValue hv hχ T hF hl
  rw [hμ, BraidBeads.closedWordValue_sum_trace (sumTruncRep Λ) hv
    (fun j => colourProjection (TruncScalar k N) j) (fun j => colourProjection_mul_self _ j)
    (fun j x => commute_sumTruncRep_colourProjection Λ j x) c u hl.surjective
    (fun p q => (hl.apply_eq_iff p q).trans Equiv.Perm.sameCycle_inv.symm)] at key
  refine ((Finset.sum_congr rfl fun g _ => congrArg _
    (trace_beads_eq_colouredTrace Λ h hv hG hd (g ∘ l) u.reverse).symm).trans key.symm).trans ?_
  rw [show (fun i => (∑ j, c j • χ j) ∘ₗ
      LinearMap.mulLeft (TruncScalar k N) ((hv.isUnit.unit ^ (-f i) : (Truncation D.a d N)ˣ) :
        Truncation D.a d N)) =
      fun i => ∑ j, (c j * ((θ j ^ (-f i) : (TruncScalar k N)ˣ) : TruncScalar k N)) • χ j from
    funext fun i => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, mul_assoc]
      exact Finset.sum_congr rfl fun j _ => congrArg _
        (BottomTangleDiagram.map_ribbon_zpow_mul hv (θ j) (hθ j) (-f i) x),
    BottomTangleDiagram.lift_mkPiAlgebra_compLinearMap_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  rfl

include hd in
/-- **The coloured traces from the universal invariant.** The same combinations agree over series in
`t = √ℏ`, with `Φ g` the product of the quantum traces of the colours `g` on the slots. -/
theorem sum_colourings_colouredTrace (θ : J → (PowerSeries k)ˣ)
    (hθ : ∀ j N x, truncFunctional (N := N) ((Λ j).toMatrixRep.balancedTrace w)
        (truncRibbon N h * x) =
      Ideal.Quotient.mk _ (θ j : PowerSeries k) *
        truncFunctional (N := N) ((Λ j).toMatrixRep.balancedTrace w) x)
    (hF : (T.framedClosure f).linkDiagram.RepresentsFramed F)
    (hl : BraidGroup.IsLabelledClosure (BraidGroup.ofWord u) F l)
    {Φ : (Fin n → J) → (RootPower D.a d n →ₗ[PowerSeries k] PowerSeries k)}
    (hΦ : ∀ g (x : Fin n → FormalQuantumGroup D.a d),
      Φ g (List.ofFn fun i => rootLeg D.a d i (x i)).prod = HAdic.squareParameter (k := k)
        (List.ofFn fun i => (Λ (g i)).toMatrixRep.balancedTrace w (x i)).prod)
    (c : J → k) :
    ∑ g : Fin F.numComponents → J, PowerSeries.C (∏ i, c (g i)) *
        HAdic.squareParameter (k := k) (colouredTrace Λ h (g ∘ l) u.reverse) =
      ∑ g : Fin n → J, PowerSeries.C (∏ i, c (g i)) *
        (∏ i, HAdic.squareParameter (k := k)
          ((θ (g i) ^ (-f i) : (PowerSeries k)ˣ) : PowerSeries k)) *
        Φ g (rootUniversalInvariant D d w h T) := by
  let sq : PowerSeries k →ₐ[k] PowerSeries k := HAdic.squareParameter (k := k)
  have hC : ∀ a : k, sq (PowerSeries.C a) = PowerSeries.C a := fun a => sq.commutes a
  rw [← sub_eq_zero]
  refine PowerSeries.ext fun p => ?_
  rw [map_zero]
  set N := p + 1
  let q : PowerSeries k →+* TruncScalar k N := Ideal.Quotient.mk _
  choose P hP hPe using fun g : Fin n → J =>
    exists_value_universalInvariant_truncation h (isRibbonElement_truncRibbon (N := N) h)
      (balancedElement_truncRibbon h) T (fun i => (Λ (g i)).toMatrixRep.balancedTrace w) (hΦ g)
  have key := sum_colourings_colouredTrace_eq_lift Λ h hd T
    (fun j => Units.map q.toMonoidHom (θ j)) (fun j x => hθ j N x) hF hl
    fun j => q (PowerSeries.C (c j))
  simp only [← hPe, ← map_zpow, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    q, ← map_prod, ← map_mul, ← map_sum] at key
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at key
  obtain ⟨r, hr⟩ := key
  have h₁ : (X : PowerSeries k) ^ (2 * N) ∣
      sq (∑ g : Fin F.numComponents → J, PowerSeries.C (∏ i, c (g i)) *
          colouredTrace Λ h (g ∘ l) u.reverse -
        ∑ g : Fin n → J, PowerSeries.C (∏ i, c (g i)) *
          (∏ i, ((θ (g i) ^ (-f i) : (PowerSeries k)ˣ) : PowerSeries k)) * P g) :=
    ⟨sq r, by
      rw [← HAdic.squareParameter_X_pow (k := k), ← map_mul]
      exact congrArg sq hr⟩
  have h₂ : (X : PowerSeries k) ^ (2 * N) ∣ ∑ g : Fin n → J, PowerSeries.C (∏ i, c (g i)) *
      (∏ i, sq ((θ (g i) ^ (-f i) : (PowerSeries k)ˣ) : PowerSeries k)) *
        (Φ g (rootUniversalInvariant D d w h T) - sq (P g)) :=
    Finset.dvd_sum fun g _ => (hP g).mul_left _
  refine X_pow_dvd_iff.1 ?_ p (show p < 2 * N by omega)
  convert dvd_sub h₁ h₂ using 1
  simp only [map_sub, map_sum, map_mul, map_prod, hC, mul_sub, Finset.sum_sub_distrib, sq]
  abel

end Canon.FormalQuantumGroup

end
