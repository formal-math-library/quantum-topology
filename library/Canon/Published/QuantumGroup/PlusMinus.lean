/-
The two embeddings of Lusztig's algebra `f` into the quantum group.
-/
import Canon.Lemmas.QuantumGroup.GabberKac.Main
import Canon.QuantumGroup.IntegralForm

/-!
# The maps `x ↦ x⁺` and `x ↦ x⁻`

Lusztig's algebra `f` of a Cartan datum is the quotient of the free algebra over `ℚ(q)` on symbols
`θ_i` by the radical of Lusztig's form.  A noncommutative polynomial in the `θ_i` that lies in the
radical vanishes at the generators `E_i` of the quantum group, and at the generators `F_i`.  This
gives two injective algebra maps from `f` to the quantum group.

## Main definitions

* `Published.QuantumGroup.plusHom`: the map `x ↦ x⁺`, with `θ_i ↦ E_i`.
* `Published.QuantumGroup.minusHom`: the map `x ↦ x⁻`, with `θ_i ↦ F_i`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- At the parameters `q` and `q⁻¹`, a noncommutative polynomial vanishes at the generators `E_i` of
the quantum group exactly when it lies in the radical of Lusztig's form. -/
theorem lift_E_eq_zero_iff {v : (RatFunc ℚ)ˣ}
    (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹) (R : LatticeDatum C Λ)
    (a : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) (Uq.E (RatFunc ℚ) v R) a = 0 ↔ a ∈ LusztigFree.formRadical C := by
  have hrel : Uq.SerreRel (RatFunc ℚ) v C = Uq.SerreRel (RatFunc ℚ) (genericParameter ℚ) C := by
    obtain rfl | rfl := hv
    · rfl
    · funext x y
      simp only [Uq.SerreRel, inv_pow, qSerre, qBinomial_inv]
  rw [Uq.lift_E_eq_zero_iff, hrel, ← LusztigAlgebraB.mk_eq_zero_iff_mkAlgHom_serreRel_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- At the parameters `q` and `q⁻¹`, a noncommutative polynomial vanishes at the generators `F_i` of
the quantum group exactly when it lies in the radical of Lusztig's form. -/
theorem lift_F_eq_zero_iff {v : (RatFunc ℚ)ˣ}
    (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹) (R : LatticeDatum C Λ)
    (a : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) (Uq.F (RatFunc ℚ) v R) a = 0 ↔ a ∈ LusztigFree.formRadical C := by
  rw [Uq.lift_F_eq_zero_iff, ← lift_E_eq_zero_iff hv R, Uq.lift_E_eq_zero_iff]

/-- The map `x ↦ x⁺` from Lusztig's algebra `f` to the quantum group `U` over `ℚ(q)`: the algebra
map with `θ_i ↦ E_i`, induced on the quotient `f` of the free algebra on the `θ_i` by the
evaluation of noncommutative polynomials at the `E_i`.

See more: khovanov-lauda-iii p.7
Convention: `f` is given over `ℚ(q)` by the form with `(θ_i, θ_i) = (1 - q_i²)⁻¹`, as in the source; the parameter `v` of `U` is `q`, as there, or `q⁻¹`, which is Lusztig's `v`; `U` may have any lattice datum, where the source has a root datum. -/
noncomputable def plusHom {v : (RatFunc ℚ)ˣ}
    (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹) (R : LatticeDatum C Λ) :
    LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) v R :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C)
    (FreeAlgebra.lift (RatFunc ℚ) (Uq.E (RatFunc ℚ) v R)) fun a =>
    (lift_E_eq_zero_iff hv R a).mpr

/-- The map `x ↦ x⁻` from Lusztig's algebra `f` to the quantum group `U` over `ℚ(q)`: the algebra
map with `θ_i ↦ F_i`, induced on the quotient `f` of the free algebra on the `θ_i` by the
evaluation of noncommutative polynomials at the `F_i`.

See more: khovanov-lauda-iii p.7
Convention: `f` is given over `ℚ(q)` by the form with `(θ_i, θ_i) = (1 - q_i²)⁻¹`, as in the source; the parameter `v` of `U` is `q`, as there, or `q⁻¹`, which is Lusztig's `v`; `U` may have any lattice datum, where the source has a root datum. -/
noncomputable def minusHom {v : (RatFunc ℚ)ˣ}
    (hv : v = genericParameter ℚ ∨ v = (genericParameter ℚ)⁻¹) (R : LatticeDatum C Λ) :
    LusztigAlgebraB C →ₐ[RatFunc ℚ] Uq (RatFunc ℚ) v R :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C)
    (FreeAlgebra.lift (RatFunc ℚ) (Uq.F (RatFunc ℚ) v R)) fun a =>
    (lift_F_eq_zero_iff hv R a).mpr

end Published.QuantumGroup
