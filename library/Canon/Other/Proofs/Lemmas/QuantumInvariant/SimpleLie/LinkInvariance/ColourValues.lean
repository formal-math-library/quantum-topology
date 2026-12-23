import Canon.Other.Proofs.Lemmas.Algebra.TupleSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Invariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.LinkInvariance
import Mathlib.RingTheory.LaurentSeries

/-!
# Link invariance of the values of colour functionals

Functionals on `U_ℏ` which on every truncation are ad-invariant, with the ribbon element acting by
distinct scalar series, take one value at the universal invariants of two bottom tangles whose
components correspond so that all their framed closures agree.

## Main statements

* `Canon.FormalQuantumGroup.rootCoordinate_universalInvariant_eq`: the invariance.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} [IsSymmetrisedCartan D.a d]
  (h : IsStandardData D d w) {v : ∀ N, Truncation D.a d N}
  (hv : ∀ N, IsRibbonElement (truncR N h) (v N))
  (hG : ∀ N, balancedElement (hv N) = truncBalanced D d w N 1)
  {S : Type*} [Fintype S] (f : S → (FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k))
  (θ : S → (PowerSeries k)ˣ)

include hv hG in
/-- **Colour functionals are invariants of the framed closure.** For functionals that are
ad-invariant on every truncation, with the ribbon element acting by pairwise distinct scalars, the
values of their products at two bottom tangles agree, when the tangles have framed closures drawing
one oriented link for all corresponding framings and the functionals correspond. -/
theorem rootCoordinate_universalInvariant_eq (hθ : Function.Injective θ)
    (had : ∀ a N, IsAdInvariant (truncFunctional (N := N) (f a)))
    (hscalar : ∀ a N x, truncFunctional (N := N) (f a) (v N * x) =
      Ideal.Quotient.mk _ (θ a : PowerSeries k) * truncFunctional (N := N) (f a) x)
    {n n' : ℕ} {T : BottomTangleDiagram n} {T' : BottomTangleDiagram n'} (π : Fin n ≃ Fin n')
    (hTT : ∀ g : Fin n → ℤ, ∃ F : SpatialFramedLink,
      (T.framedClosure g).linkDiagram.RepresentsFramed F ∧
        (T'.framedClosure (g ∘ π.symm)).linkDiagram.RepresentsFramed F)
    {Φ : (Fin n → S) → (RootPower D.a d n →ₗ[PowerSeries k] PowerSeries k)}
    (hΦ : ∀ x (u : Fin n → FormalQuantumGroup D.a d),
      Φ x (List.ofFn fun i ↦ rootLeg D.a d i (u i)).prod =
        HAdic.squareParameter (k := k) (List.ofFn fun i ↦ f (x i) (u i)).prod)
    {Φ' : (Fin n' → S) → (RootPower D.a d n' →ₗ[PowerSeries k] PowerSeries k)}
    (hΦ' : ∀ x (u : Fin n' → FormalQuantumGroup D.a d),
      Φ' x (List.ofFn fun i ↦ rootLeg D.a d i (u i)).prod =
        HAdic.squareParameter (k := k) (List.ofFn fun i ↦ f (x i) (u i)).prod)
    (x : Fin n → S) :
    Φ x (rootUniversalInvariant D d w h T) =
      Φ' (x ∘ π.symm) (rootUniversalInvariant D d w h T') := by
  let sq : PowerSeries k →ₐ[k] PowerSeries k := HAdic.squareParameter (k := k)
  have hinj : Function.Injective sq := fun u u' e ↦ PowerSeries.ext fun m ↦ by
    have := congrArg (coeff (2 * m)) e
    simpa [sq, HAdic.coeff_squareParameter] using this
  -- the weighted sums agree for all exponents
  have hsum : ∀ j : Fin n → ℕ,
      ∑ y, (∏ i, sq (θ (y i) : PowerSeries k) ^ j i) * Φ y (rootUniversalInvariant D d w h T) =
      ∑ y, (∏ i, sq (θ (y i) : PowerSeries k) ^ j (π.symm i)) *
        Φ' y (rootUniversalInvariant D d w h T') := fun j ↦ by
    rw [← sub_eq_zero]
    refine PowerSeries.ext fun m ↦ ?_
    set N := m + 1
    obtain ⟨F, hF, hF'⟩ := hTT fun i ↦ -(j i : ℤ)
    have key := BottomTangleDiagram.sum_prod_zpow_mul_lift_universalInvariant_eq (hv N)
      (χ := fun a ↦ truncFunctional (N := N) (f a)) (fun a ↦ had a N)
      (fun a ↦ Units.map (Ideal.Quotient.mk _).toMonoidHom (θ a)) (fun a y ↦ hscalar a N y) hF hF'
    choose p hp hpe using fun y ↦ exists_value_universalInvariant_truncation h (hv N) (hG N) T
      (fun i ↦ f (y i)) (hΦ y)
    choose p' hp' hpe' using fun y ↦ exists_value_universalInvariant_truncation h (hv N) (hG N) T'
      (fun i ↦ f (y i)) (hΦ' y)
    simp only [← hpe, ← hpe', Function.comp_apply, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ← map_pow, ← map_prod,
      ← map_mul, ← map_sum] at key
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at key
    obtain ⟨c, hc⟩ := key
    have h₁ : (X : PowerSeries k) ^ (2 * N) ∣
        sq (∑ y, (∏ i, (θ (y i) : PowerSeries k) ^ j i) * p y -
          ∑ y, (∏ i, (θ (y i) : PowerSeries k) ^ j (π.symm i)) * p' y) :=
      ⟨sq c, by rw [hc, map_mul, HAdic.squareParameter_X_pow]⟩
    have h₂ : (X : PowerSeries k) ^ (2 * N) ∣
        ∑ y, (∏ i, sq (θ (y i) : PowerSeries k) ^ j i) *
          (Φ y (rootUniversalInvariant D d w h T) - sq (p y)) :=
      Finset.dvd_sum fun y _ ↦ (hp y).mul_left _
    have h₃ : (X : PowerSeries k) ^ (2 * N) ∣
        ∑ y, (∏ i, sq (θ (y i) : PowerSeries k) ^ j (π.symm i)) *
          (Φ' y (rootUniversalInvariant D d w h T') - sq (p' y)) :=
      Finset.dvd_sum fun y _ ↦ (hp' y).mul_left _
    have hall := dvd_add h₁ (dvd_sub h₂ h₃)
    rw [map_zero]
    refine X_pow_dvd_iff.1 ?_ m (show m < 2 * N by omega)
    convert hall using 1
    simp only [map_sub, map_sum, map_mul, map_prod, map_pow, mul_sub, Finset.sum_sub_distrib]
    abel
  let L : PowerSeries k →+* LaurentSeries k := HahnSeries.ofPowerSeries ℤ k
  have hL : Function.Injective L := HahnSeries.ofPowerSeries_injective
  refine hL (eq_comp_of_sum_prod_pow_mul_eq (θ := fun a ↦ L (sq (θ a : PowerSeries k)))
    (hL.comp (hinj.comp (Units.val_injective.comp hθ))) π
    (P := fun y ↦ L (Φ y (rootUniversalInvariant D d w h T)))
    (P' := fun y ↦ L (Φ' y (rootUniversalInvariant D d w h T'))) (fun j ↦ ?_) x)
  have := congrArg L (hsum j)
  simpa only [map_pow, map_prod, map_mul, map_sum] using this

end Canon.FormalQuantumGroup

end
