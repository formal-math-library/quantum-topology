/-
Complex volume scales by `(n + 1).choose 3` under `σₙ`: proof.
-/
import Canon.Lemmas.FurtherNotions.ComplexVolume.ClassValue
import Canon.Lemmas.Ptolemy.SymPowerDerivative
import Canon.Lemmas.Ptolemy.SymPowerUnipotent
import Canon.Ptolemy.Statements

/-!
# Complex volume and the irreducible representations of `SL(2, ℂ)`: proof

* `Ptolemy.cheegerChernSimons_symPowerRep_proved`: complex volume is multiplied by
  `(n + 1).choose 3`.
-/

open scoped Manifold ContDiff Real Matrix.Norms.L2Operator

universe u

noncomputable section

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Scaling of the complex volume.**

Route: `σₙ ∘ ρ` is boundary-unipotent by `Ptolemy.isUnipotentOn_symPowerRep`. The value of the
Cheeger–Chern–Simons class on the fundamental class of a representation is that of a flat
connection unipotent on the boundary (`Gauge.isCheegerChernSimonsInvariant_iff`). There is one
(`Gauge.exists_isFlatConnectionValue_of_isUnipotentOn`), and all have the same value
(`Gauge.IsFlatConnectionValue.eq_of_compactSpace`). Departure: the source multiplies the element of
the extended Bloch group, by Ptolemy cochains, and reads the volume off it; here the connection is
pushed forward along `σₙ` (`Ptolemy.isFlatConnectionValue_symPowerRep`), which multiplies the cubic
form by the factor of the trace form (`Ptolemy.trace_pushLie_mul_pushLie`). -/
theorem cheegerChernSimons_symPowerRep_proved (o : Manifold.Orientation (𝓡∂ 3) M) (x₀ : M) {n : ℕ}
    (hn : 2 ≤ n) (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (hρ : FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ) :
    FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M)
      ((symPowerRep n).comp ρ) ∧
    (∃! v, Gauge.IsCheegerChernSimonsInvariant o ρ v) ∧
    (∃! v, Gauge.IsCheegerChernSimonsInvariant o ((symPowerRep n).comp ρ) v) ∧
    ∀ c c' : ℂ,
      Gauge.IsCheegerChernSimonsInvariant o ρ
        (c : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) →
      Gauge.IsCheegerChernSimonsInvariant o ((symPowerRep n).comp ρ)
        (c' : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) →
      (QuotientAddGroup.mk (-Complex.I * c') :
          ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2 * Complex.I)) =
        (n + 1).choose 3 • QuotientAddGroup.mk (-Complex.I * c) ∧
      (QuotientAddGroup.mk (-Complex.I * c') :
          ℂ ⧸ AddSubgroup.zmultiples (Complex.I * (π : ℂ) ^ 2)) =
        (n + 1).choose 3 • QuotientAddGroup.mk (-Complex.I * c) := by
  have hn' := isUnipotentOn_symPowerRep hρ n
  obtain ⟨v, hv⟩ := Gauge.exists_isFlatConnectionValue_of_isUnipotentOn o x₀ ρ hρ
  have hvn := isFlatConnectionValue_symPowerRep hv n hn'
  simp only [Gauge.isCheegerChernSimonsInvariant_iff]
  refine ⟨hn', ⟨v, hv, fun w hw => hw.eq_of_compactSpace hv⟩,
    ⟨_, hvn, fun w hw => hw.eq_of_compactSpace hvn⟩, fun c c' hc hc' => ?_⟩
  have he := hc'.eq_of_compactSpace (isFlatConnectionValue_symPowerRep hc n hn')
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff] at he
  obtain ⟨k, hk⟩ := he
  simp only [nsmul_eq_mul, zsmul_eq_mul] at hk
  simp only [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_iff_sub_mem,
    AddSubgroup.mem_zmultiples_iff, nsmul_eq_mul, zsmul_eq_mul]
  refine ⟨⟨-k, ?_⟩, ⟨-4 * k, ?_⟩⟩ <;>
  · push_cast
    linear_combination -Complex.I * hk

end Ptolemy

end
