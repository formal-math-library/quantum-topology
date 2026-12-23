/-
Tests for the weight system of a Lie algebra on formal sums of chord diagrams on strands.
-/
import Canon.Lemmas.Links3.StrandChord.LieWeightSeries
import Canon.Published3.StrandChord.LieWeightSeries

/-!
# Tests for `Canon.Published3.StrandChord.LieWeightSeries`

* `ofDiagram`: a diagram with `d` chords goes to `h ^ d` times its value.
* `coeff_rMatrix`: the exponential of half a chord between two strands goes to `exp(h t / 2)`, where
  `t` is the Casimir tensor on the two strands.
* `doubleStrand`: doubling the strand of a sum on one strand becomes the coproduct.
-/

noncomputable section

namespace Published3.StrandLieWeightSeriesSanity

open StrandChord CompletedChordAlgebra
open scoped TensorProduct

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
  {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A diagram with `d` chords goes to `h ^ d` times its value. -/
theorem ofDiagram (D : Diagram ι) :
    strandLieWeightSeries B hB b hb ι (CompletedChordAlgebra.ofDiagram K D) =
      PowerSeries.monomial D.degree (strandLieWeight B hB b hb ι (ChordAlgebra.of K ι D)) := by
  ext d
  rw [coeff_strandLieWeightSeries, component_ofDiagram, PowerSeries.coeff_monomial]
  split_ifs <;> simp

/-- The exponential of half the chord from the strand `i` to the strand `j` goes to `exp(h t / 2)`,
for the Casimir tensor `t` on these two strands. -/
theorem coeff_rMatrix [Algebra ℚ K] {i j : ι} (d : ℕ) :
    PowerSeries.coeff d (strandLieWeightSeries B hB b hb ι (rMatrix K i j).val) =
      algebraMap ℚ K (2 ^ d * d.factorial)⁻¹ •
        (∑ k, PiTensorProduct.singleAlgHom i (UniversalEnvelopingAlgebra.ι K (b k)) *
          PiTensorProduct.singleAlgHom j (UniversalEnvelopingAlgebra.ι K (b k))) ^ d :=
  coeff_strandLieWeightSeries_rMatrix d

/-- Doubling the one strand of a formal sum becomes the coproduct of the enveloping algebra, the map
of algebras that sends an element `x` of the Lie algebra to `x ⊗ 1 + 1 ⊗ x`. -/
theorem doubleStrand (X : CompletedChordAlgebra K (Fin 1)) :
    ∃ Δ : (⨂[K] _ : Fin 1, UniversalEnvelopingAlgebra K L) →ₐ[K]
        ⨂[K] _ : Fin 2, UniversalEnvelopingAlgebra K L,
      (∀ x : L, Δ (⨂ₜ[K] _, UniversalEnvelopingAlgebra.ι K x) =
        (⨂ₜ[K] i : Fin 2, if i = 0 then UniversalEnvelopingAlgebra.ι K x else 1) +
          ⨂ₜ[K] i : Fin 2, if i = 1 then UniversalEnvelopingAlgebra.ι K x else 1) ∧
      strandLieWeightSeries B hB b hb (Fin 2) (double K 0 X) =
        PowerSeries.mapAlgHom Δ (strandLieWeightSeries B hB b hb (Fin 1) X) := by
  refine ⟨UniversalEnvelopingAlgebra.pull K L _, fun x => ?_, strandLieWeightSeries_pull _ X⟩
  have h (n : ℕ) (j : Fin n) : UniversalEnvelopingAlgebra.legAt K L (Fin n) j x =
      ⨂ₜ[K] i : Fin n, if i = j then UniversalEnvelopingAlgebra.ι K x else 1 := by
    rw [UniversalEnvelopingAlgebra.legAt_apply, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply]
    exact congrArg _ (funext fun i => Pi.mulSingle_apply _ _ _)
  have h1 : (⨂ₜ[K] _ : Fin 1, UniversalEnvelopingAlgebra.ι K x) =
      UniversalEnvelopingAlgebra.legAt K L (Fin 1) 0 x := by
    rw [h]
    exact congrArg _ (funext fun i => (if_pos (Subsingleton.elim i 0)).symm)
  rw [h1, UniversalEnvelopingAlgebra.pull_legAt, Finset.filter_true_of_mem fun i _ => by
    rw [Subsingleton.elim ((0 : Fin 1).predAbove i) 0], Fin.sum_univ_two, h, h]

end Published3.StrandLieWeightSeriesSanity

end
