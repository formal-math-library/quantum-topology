/-
The coloured Jones polynomials of a reduced alternating diagram are stable from an explicit place.
-/
import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.ColoredJones.Tail.NahmTail
import Canon.Lemmas.ColoredJones.Tail.ReducedTail
import Canon.Lemmas.ColoredJones.Tail.Stability
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.LinkPoly.ChebyshevCable
import Canon.Lemmas.StandardForms.JonesTail.CentredThreshold
import Canon.Lemmas.StandardForms.JonesTail.LinearBound

/-!
# An explicit threshold for the coloured Jones polynomials

The two normalised coloured Jones polynomials of a reduced alternating diagram are stable of
order `k` from a place that is an arithmetic function of `k`, of the number of crossings and of
the number of components without crossings.

## Main results

* `StandardForms.JonesTail.exists_normalisations_stableFrom`.
* `StandardForms.JonesTail.isLowestNormalisation_unique`.
-/

open scoped Manifold LaurentSeries
open Finset Diagram LaurentPolynomial ColoredJones.Tail

namespace StandardForms.JonesTail

/-- The place from which the coloured Jones polynomials of a reduced alternating diagram with `c`
crossings and `l` components without crossings are stable of order `k`. -/
def diagramThreshold (c l k : ℕ) : ℕ :=
  centredThreshold (2 * c) (Nat.factorial (2 * c)) (8 * c ^ 2) k + l

variable {D : PD} {τ : D.Dart → ℤ}

/-- The tail series of an adequate alternating code is stable from `diagramThreshold` on. -/
theorem stableFrom_vertexTail (h : D.IsAlternating) (hτ : D.IsCentredTurning τ)
    (hA : D.IsAAdequate) (k : ℕ) :
    StableFrom k (diagramThreshold D.numCrossings D.loops k)
      fun n => HahnSeries.ofPowerSeries ℤ ℤ (PD.vertexTail τ n) := by
  classical
  have hcard : Fintype.card (D.Crossing × Fin 2) = 2 * D.numCrossings := by simp [mul_comm]
  have hord : orderOf (PD.centredSucc h) ≤ (Nat.factorial (2 * D.numCrossings)) :=
    orderOf_le_card_univ.trans (le_of_eq (by rw [Fintype.card_perm, hcard]))
  have hsum : StableFrom k (centredThreshold (2 * D.numCrossings)
      (Nat.factorial (2 * D.numCrossings))
      (8 * D.numCrossings ^ 2) k) fun n => ∑ u ∈ Centred.box (PD.centredSucc h) n,
      (D.centredSign τ u : LaurentSeries ℤ) * qPow (D.centredWeight h τ u) *
        Centred.weightSeries n u := by
    refine stableFrom_centredSum (L := D.centredLinear τ) (PD.isAdequate_centredSucc h hA)
      (fun u hu => ?_) (PD.centredLinear_circleState h hτ) (fun z m => ?_) (fun u => ?_)
      hcard.le hord (fun u hu A hu' => neg_le_centredLinear h hτ hA hu hu') k
    · obtain ⟨w, hw⟩ := (PD.weight_dvd_and_load_le h hτ hA hu).1
      rw [PD.centredWeight, hw]
      omega
    · rw [PD.centredSign, PD.centredSign,
        Centred.map_addCycles _ (PD.centredLinear_circleState h hτ),
        show ∀ a b : ℤ, (a + 4 * b) / 2 = a / 2 + 2 * b from fun a b => by omega, zpow_add,
        zpow_mul]
      simp
    · rw [PD.centredSign]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (D.centredLinear τ u / 2)) with hs | hs <;> rw [hs]
      · simpa using vanishBelow_one le_rfl
      · simpa using (vanishBelow_one (d := 0) le_rfl).neg
  refine (hsum.mul (stableFrom_geometric_pow k D.loops)
    fun n => vanishBelow_ofPowerSeries _).congr fun n _ => ?_
  rw [PD.vertexTail_eq_centredSum h hτ hA, map_mul, map_sum]
  refine congrArg₂ _ (sum_congr rfl fun u hu => ?_) rfl
  rw [map_mul, map_mul, Centred.ofPowerSeries_weightPowerSeries, map_pow,
    HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow, mul_assoc]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)
  · exact map_intCast ((HahnSeries.ofPowerSeries ℤ ℤ).comp PowerSeries.C) _
  · rw [qPow, nsmul_one,
      Int.toNat_of_nonneg (PD.centredWeight_nonneg h hτ hA (Centred.mem_box.1 hu).1)]

/-- **The normalised coloured Jones polynomials of a reduced alternating diagram, with their
threshold.**  The lowest normalisations of both exist, the one with the value `[n + 1]` at the
unknot is read off the top of the decorated bracket, and both are stable from `diagramThreshold`
on. -/
theorem exists_normalisations_stableFrom (o : D.Orientation) (ha : D.IsAlternating)
    (hr : D.IsReduced) (hc : 0 < D.numCrossings ∨ 0 < D.loops) :
    ∃ J₀ J : ℕ → Polynomial ℤ,
      (∀ n : ℕ,
        LinkPoly.IsLowestNormalisation
            (LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) (J₀ n) ∧
          LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio D o (n + 1)) (J n)) ∧
      (∀ n : ℕ, J₀ n = (∑ i ∈ range (n + 1), Polynomial.X ^ i) * J n) ∧
      (∀ n i : ℕ, (J₀ n).coeff i =
        PowerSeries.coeff (4 * i) (LinkPoly.topNormalised (LinkPoly.decoratedBracket D n))) ∧
      ∀ k : ℕ,
        StableFrom k (diagramThreshold D.numCrossings D.loops k)
            (fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) ∧
          StableFrom k (diagramThreshold D.numCrossings D.loops k)
            (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) := by
  obtain ⟨τ, hτ⟩ := PD.exists_centredTurning ha
  have hA : D.IsAAdequate := (hr.isAdequate_of_isAlternating ha).1
  choose J hJ0 hJ using PD.exists_geom_mul_eq_vertexTail o hτ.1 hA hc
  set J₀ : ℕ → Polynomial ℤ := fun n => (∑ i ∈ range (n + 1), Polynomial.X ^ i) * J n with hJ₀
  have hcoe : ∀ n, (J₀ n : PowerSeries ℤ) = PD.vertexTail τ n := fun n => by
    rw [hJ₀, ← hJ n, Polynomial.coe_mul, ← Polynomial.coeToPowerSeries.ringHom_apply
      (φ := ∑ i ∈ range (n + 1), Polynomial.X ^ i), map_sum]
    simp only [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have htop : ∀ n, LinkPoly.topNormalised (LinkPoly.decoratedBracket D n) =
      PowerSeries.expand 4 (by norm_num) (J₀ n : PowerSeries ℤ) := fun n => by
    rw [hcoe, PD.topNormalised_decoratedBracket hτ.1 hA]
  have hlow : ∀ n, LinkPoly.IsLowestNormalisation
      (LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) (J₀ n) := fun n => by
    refine LinkPoly.isLowestNormalisation_of_topNormalised
      ((LinkPoly.topNormalised_coloredJones D o n).trans (htop n)) ?_
    rw [hJ₀, Polynomial.mul_coeff_zero, hJ0, mul_one, Polynomial.finsetSum_coeff,
      sum_range_succ', sum_eq_zero fun i _ => by simp]
    simp
  have hst : ∀ k, StableFrom k (diagramThreshold D.numCrossings D.loops k)
      fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩) := fun k =>
    (stableFrom_vertexTail ha hτ hA k).congr fun n _ => by rw [hcoe]
  refine ⟨J₀, J, fun n => ⟨hlow n,
    LinkPoly.isLowestNormalisation_coloredJonesRatio (hJ0 n) (hlow n)⟩, fun _ => rfl,
    fun n i => ?_, fun k => ⟨hst k, (hst k).changeNormalisation
      (fun n => vanishBelow_ofPowerSeries _) fun n => ?_⟩⟩
  · rw [htop, PowerSeries.coeff_expand_mul, Polynomial.coeff_coe]
  · rw [hcoe, ← hJ n, map_mul, ← mul_assoc, map_sum]
    refine congrArg (· * _) ?_
    simp only [map_pow, HahnSeries.ofPowerSeries_X]
    rw [show (HahnSeries.single 1 1 : ℤ⸨X⸩) = qPow 1 from rfl, mul_neg_geom_sum, qPow_pow]
    push_cast
    ring_nf

/-- A lowest normalisation is unique. -/
theorem isLowestNormalisation_unique {f : RatFunc ℚ} {J J' : Polynomial ℤ}
    (h : LinkPoly.IsLowestNormalisation f J) (h' : LinkPoly.IsLowestNormalisation f J') :
    J = J' := by
  have key : ∀ {J : Polynomial ℤ}, LinkPoly.IsLowestNormalisation f J →
      ∃ g : ℤ[T;T⁻¹], LinkPoly.toRatFunc g = f ∧ LinkPoly.topNormalised g =
        PowerSeries.expand 4 (by norm_num) (J : PowerSeries ℤ) := by
    rintro J ⟨h0, ε, m, hJ⟩
    refine ⟨LaurentPolynomial.C (ε : ℤ) * T m *
      J.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (T (-4)), ?_, ?_⟩
    · rw [hJ, map_mul, map_mul, LinkPoly.toRatFunc_C, LinkPoly.toRatFunc_T, Polynomial.hom_eval₂,
        LinkPoly.toRatFunc_T, RingHom.ext_int (LinkPoly.toRatFunc.comp (Int.castRingHom ℤ[T;T⁻¹]))
          (Int.castRingHom (RatFunc ℚ))]
    · rw [LinkPoly.topNormalised_C_mul_T_mul]
      refine LinkPoly.topNormalised_eq_of_coeff (M := 0) 1 ?_ fun i => ?_
      · rw [PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          Polynomial.coeff_coe, h0]
      · rw [zero_sub, LinkPoly.coeff_eval₂_T_neg_four, Units.val_one, one_mul]
  obtain ⟨g, hg, hg₁⟩ := key h
  obtain ⟨g', hg', hg₁'⟩ := key h'
  rw [LinkPoly.toRatFunc_inj.1 (hg'.trans hg.symm), hg₁] at hg₁'
  ext i
  simpa [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (4 * i)) hg₁'

end StandardForms.JonesTail
