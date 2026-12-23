import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Parity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.DimensionLaurent
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistDimension

/-!
# Quantum dimensions of root colours are series in `q`

For a highest weight in the root lattice the quantum dimension is the value at `ρ` of a character
on the root lattice, so it depends on `v` through `q = v ^ 2` alone. Its series is that of a
non-zero element of the Habiro ring in `q`.

## Main results

* `Canon.CartanDatum.IsFiniteType.exists_habiroSeries_eq_dimensionLaurent`
-/

noncomputable section

open LaurentPolynomial (T)

namespace Canon.CartanDatum

open LusztigSpecialisation FormalQuantumGroup

variable {I : Type*} {D : CartanDatum I}

/-- The series of the quantum dimension of a root colour comes from a non-zero element of the
Habiro ring in `q`. -/
theorem IsFiniteType.exists_habiroSeries_eq_dimensionLaurent [Fintype I] (h : D.IsFiniteType)
    {n : I → ℕ} (hn : (fun i ↦ (n i : ℤ)) ∈ LinearMap.range D.weightLattice.rootHom) :
    ∃ δ : HabiroRing ℤ, δ ≠ 0 ∧ habiroSeries δ = parameterHom (D.dimensionLaurent n) := by
  classical
  obtain ⟨l, hl⟩ := hn
  have hdom : D.weightLattice.IsDominant (D.weightLattice.rootHom l) := fun i ↦ by
    rw [hl]; exact Int.natCast_nonneg _
  set u : (HabiroRing ℤ)ˣ :=
    (IsUnit.of_mul_eq_one _ (HabiroRing.exists_q_mul_eq_one (R := ℤ)).choose_spec).unit
  set δ := D.weightValue u D.weylVector (D.rootCharacter (HabiroRing ℤ) l)
  have he : HabiroRing.expand 2 δ = HabiroRing.mapLaurent (D.dimensionLaurent n) := by
    refine HabiroRing.eq_of_eval_eq fun ω hω ↦ ?_
    lift ω to ℂˣ using hω.isUnit
    rw [h.eval_mapLaurent_dimensionLaurent hω, HabiroRing.eval_expand,
      h.map_weightValue_rootCharacter _ _ _ hdom,
      ← h.weightValue_rootCharacter_eq_quantumDimension ω hl]
    congr 2
    ext
    simp only [u, Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec, HabiroRing.q,
      Units.val_pow_eq_pow_val]
    rw [HabiroRing.eval_eq_aeval _ _ le_rfl (p := Polynomial.X) rfl, Polynomial.aeval_X]
  refine ⟨δ, fun e0 ↦ ?_, ?_⟩
  · have hone : IsOfFinOrder ((1 : ℂˣ) : ℂ) := by simp
    have e := congrArg (HabiroRing.eval ((1 : ℂˣ) : ℂ) hone) he
    rw [e0, map_zero, map_zero, h.eval_mapLaurent_dimensionLaurent hone] at e
    have := finiteDimensional_weylModule (k := ℂ) (ζ := (1 : ℂˣ)) (n := n) h
    have : Nontrivial (WeylModule D (1 : ℂˣ) n) :=
      ⟨⟨LusztigSpecialisation.weylVector D 1 n, 0, LusztigSpecialisation.weylVector_ne_zero D 1 n⟩⟩
    rw [quantumDimension_one] at e
    exact Module.finrank_pos.ne' (Nat.cast_eq_zero.1 e.symm)
  · rw [← FormalQuantumGroup.seriesValue_mapLaurent, ← he]
    exact (HabiroRing.seriesValue_expand _ _
      (by rw [← map_pow, LaurentPolynomial.T_pow]; norm_num) δ).symm

end Canon.CartanDatum

end
