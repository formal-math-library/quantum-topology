/-
Tests for the weight of `ν` in the universal enveloping algebra.
-/
import Canon.Lemmas.Links3.StrandChord.LieWeightSeries
import Canon.Lemmas.Links3.StrandChord.NuTerms
import Canon.Published3.StrandChord.LieWeight.Sanity
import Canon.Published3.StrandChord.NuLieWeight

/-!
# Tests for `Canon.Published3.StrandChord.NuLieWeight`

* `coeff_zero`: the constant term is `1`.
* `zigzag_mul`: for an associator the series is the inverse of the weight of the zigzag.
* `coeff_one`, `coeff_two`: the next two terms for the Knizhnik–Zamolodchikov associator.
* `slTwo`: for `sl₂` the series begins with `1 + h² c / 48`, where `c` is the Casimir element.
-/

noncomputable section

namespace Published3.NuLieWeightSanity

open StrandChord StrandChord.Diagram CompletedChordAlgebra

/-- The constant term is `1`. -/
theorem coeff_zero {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
    {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0} [Algebra ℚ K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (h : IsAssociator K Φ) :
    PowerSeries.coeff 0 (nuLieWeight B hB b hb Φ) = 1 := by
  rw [nuLieWeight, PowerSeries.coeff_mk, coeff_strandLieWeightSeries,
    component_zero_inverse_zigzag h, map_one, PiTensorProduct.one_def]
  exact PiTensorProduct.subsingletonEquiv_apply_tprod _ _

/-- For an associator the series is the inverse of the weight of the zigzag. -/
theorem zigzag_mul {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
    {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0} [Algebra ℚ K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (h : IsAssociator K Φ) :
    strandLieWeightSeries B hB b hb (Fin 1) (zigzag K Φ) *
      PowerSeries.map (PiTensorProduct.singleAlgHom (R := K) (A := fun _ : Fin 1 =>
        UniversalEnvelopingAlgebra K L) 0).toRingHom (nuLieWeight B hB b hb Φ) = 1 := by
  have h1 (x : PiTensorProduct K fun _ : Fin 1 => UniversalEnvelopingAlgebra K L) :
      PiTensorProduct.singleAlgHom 0 (PiTensorProduct.subsingletonEquiv (0 : Fin 1) x) = x := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [map_smul, map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod]
      refine congrArg (r • PiTensorProduct.tprod K ·) (funext fun i => ?_)
      rw [Subsingleton.elim i 0, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have h2 : PowerSeries.map (PiTensorProduct.singleAlgHom (R := K) (A := fun _ : Fin 1 =>
      UniversalEnvelopingAlgebra K L) 0).toRingHom (nuLieWeight B hB b hb Φ) =
      strandLieWeightSeries B hB b hb (Fin 1) (Ring.inverse (zigzag K Φ)) := by
    ext d
    rw [PowerSeries.coeff_map, nuLieWeight, PowerSeries.coeff_mk]
    exact h1 _
  rw [h2, ← map_mul, Ring.mul_inverse_cancel _ (isUnit_zigzag h), map_one]

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {B : LinearMap.BilinForm ℂ L} {hB : B.lieInvariant L} {b : Module.Basis κ ℂ L}
  {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}

/-- For the Knizhnik–Zamolodchikov associator there is no term of order one. -/
theorem coeff_one : PowerSeries.coeff 1 (nuLieWeight B hB b hb kzAssociator) = 0 := by
  rw [nuLieWeight, PowerSeries.coeff_mk, coeff_strandLieWeightSeries,
    component_inverse_zigzag_kzAssociator.1, map_zero, map_zero]

/-- The term of order two for the Knizhnik–Zamolodchikov associator: the difference of the weights
of two separate chords and of two crossed chords, divided by `24`. -/
theorem coeff_two : PowerSeries.coeff 2 (nuLieWeight B hB b hb kzAssociator) =
    (24⁻¹ : ℂ) • ((∑ k, UniversalEnvelopingAlgebra.ι ℂ (b k) *
      UniversalEnvelopingAlgebra.ι ℂ (b k)) ^ 2 - ∑ k, ∑ j, UniversalEnvelopingAlgebra.ι ℂ (b j) *
        UniversalEnvelopingAlgebra.ι ℂ (b k) * UniversalEnvelopingAlgebra.ι ℂ (b j) *
          UniversalEnvelopingAlgebra.ι ℂ (b k)) := by
  rw [nuLieWeight, PowerSeries.coeff_mk, coeff_strandLieWeightSeries,
    component_inverse_zigzag_kzAssociator.2, map_smul, map_smul, strandLieWeight_crossed]

open LieAlgebra.SpecialLinear ChordDiagram.LieWeightSystemSanity in
/-- **The source's case:** for `sl₂` with its Killing form and the Knizhnik–Zamolodchikov associator
the weight of `ν` is `1 + h² c / 48` up to terms of higher order, where `c` is the Casimir
element. -/
theorem slTwo :
    PowerSeries.coeff 2 (nuLieWeight (killingForm ℂ (sl (Fin 2) ℂ))
        (LieModule.traceForm_lieInvariant ℂ _ _) slTwoBasis killingForm_slTwoBasis kzAssociator) =
      (48⁻¹ : ℂ) • ∑ k, UniversalEnvelopingAlgebra.ι ℂ (slTwoBasis k) *
        UniversalEnvelopingAlgebra.ι ℂ (slTwoBasis k) := by
  have hs (a : UniversalEnvelopingAlgebra ℂ (sl (Fin 2) ℂ)) :
      PiTensorProduct.subsingletonEquiv (0 : Fin 1) (PiTensorProduct.singleAlgHom (R := ℂ)
        (A := fun _ => UniversalEnvelopingAlgebra ℂ (sl (Fin 2) ℂ)) 0 a) = a :=
    (PiTensorProduct.subsingletonEquiv_apply_tprod _ _).trans
      (by rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same])
  have hc := StrandLieWeightSanity.slTwo_crossed
  rw [StrandLieWeightSanity.crossedDiagram] at hc
  rw [nuLieWeight, PowerSeries.coeff_mk, coeff_strandLieWeightSeries,
    component_inverse_zigzag_kzAssociator.2, map_smul, map_sub, map_pow, hc, sub_sub_cancel,
    strandLieWeight_chord]
  simp only [← map_mul, ← map_sum]
  rw [map_smul, map_smul, hs, smul_smul]
  norm_num

end Published3.NuLieWeightSanity

end
