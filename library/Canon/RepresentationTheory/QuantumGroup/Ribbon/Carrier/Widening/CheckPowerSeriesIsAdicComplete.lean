import Canon.RepresentationTheory.QuantumGroup.Ribbon.Carrier
import Mathlib.RingTheory.AdicCompletion.Basic

namespace UniversalEnvelopingAlgebra

/-- For every field `k` and Lie algebra `L` over `k`, the `k⟦h⟧`-module `U(𝔤)⟦h⟧`, with the module
structure of `powerSeriesAlgebra`, is complete and Hausdorff for the `h`-adic topology: the
`(h)`-adic filtration is the filtration by order, its intersection is `0`, and every Cauchy
sequence converges.
Catalogue: qt-con-drinfeld-jimbo-quantum-group-as-a-ribbon-hopf-algebra. -/
theorem powerSeries_isAdicComplete (k : Type*) [Field k] (L : Type*) [LieRing L]
    [LieAlgebra k L] :
    @IsAdicComplete (PowerSeries k) _ (Ideal.span {(PowerSeries.X : PowerSeries k)})
      (PowerSeries (UniversalEnvelopingAlgebra k L)) _ (powerSeriesAlgebra k L).toModule := by
  have hX : algebraMap (PowerSeries k) (PowerSeries (UniversalEnvelopingAlgebra k L))
      PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  have key : ∀ (n : ℕ) (x : PowerSeries (UniversalEnvelopingAlgebra k L)),
      x ∈ (Ideal.span {(PowerSeries.X : PowerSeries k)} ^ n • ⊤ :
        Submodule (PowerSeries k) (PowerSeries (UniversalEnvelopingAlgebra k L))) ↔
        ∀ m < n, PowerSeries.coeff m x = 0 := by
    intro n x
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, ← PowerSeries.X_pow_dvd_iff]
    constructor
    · rintro ⟨b, -, rfl⟩
      exact ⟨b, by rw [Algebra.smul_def, map_pow, hX]⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, Submodule.mem_top, by rw [Algebra.smul_def, map_pow, hX]⟩
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · ext m
    have h1 := (key (m + 1) x).1 (SModEq.zero.1 (hx (m + 1))) m (Nat.lt_succ_self m)
    simpa using h1
  · refine ⟨PowerSeries.mk fun m => PowerSeries.coeff m (f (m + 1)), fun n => ?_⟩
    rw [SModEq.sub_mem, key]
    intro m hm
    have h2 := (key (m + 1) _).1 (SModEq.sub_mem.1 (hf (Nat.succ_le_of_lt hm))) m
      (Nat.lt_succ_self m)
    rw [map_sub, sub_eq_zero] at h2
    rw [map_sub, PowerSeries.coeff_mk, h2, sub_self]

end UniversalEnvelopingAlgebra
