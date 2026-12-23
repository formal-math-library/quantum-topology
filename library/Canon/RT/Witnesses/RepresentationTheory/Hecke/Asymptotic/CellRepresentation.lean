import Canon.RepresentationTheory.Hecke.Asymptotic.CellRepresentation
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Data.ZMod.Defs

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Hecke.Asymptotic.CellRepresentation

open MonoidAlgebra

section GroupAlgebra

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The standard trace of a group algebra: `τ(x) = ` the coefficient of `1` in `x`. -/
def groupAlgebraTrace : MonoidAlgebra k G →ₗ[k] k := (MonoidAlgebra.basis G k).coord 1

variable {k G}

theorem groupAlgebraTrace_apply (x : MonoidAlgebra k G) :
    groupAlgebraTrace k G x = x.coeff 1 := rfl

theorem groupAlgebraTrace_mul_single (x : MonoidAlgebra k G) (g : G) :
    groupAlgebraTrace k G (x * single g 1) = x.coeff g⁻¹ := by
  simp [groupAlgebraTrace_apply]

theorem groupAlgebraTrace_single_mul (x : MonoidAlgebra k G) (g : G) :
    groupAlgebraTrace k G (single g 1 * x) = x.coeff g⁻¹ := by
  simp [groupAlgebraTrace_apply]

variable (k G)

/-- The coefficient of `1` is a trace form on any group algebra `k[G]`: `τ(ab) = τ(ba)` and
`(a, b) = τ(ab)` is non-degenerate (`(x, g⁻¹) = x_g`). -/
theorem groupAlgebraTrace_isTraceForm : (groupAlgebraTrace k G).IsTraceForm := by
  refine ⟨⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩, fun a b ↦ ?_⟩
  · refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
    have := hx (single g⁻¹ 1)
    rw [LinearMap.compr₂_apply, LinearMap.mul_apply', groupAlgebraTrace_mul_single,
      inv_inv] at this
    simpa using this
  · refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
    have := hy (single g⁻¹ 1)
    rw [LinearMap.compr₂_apply, LinearMap.mul_apply', groupAlgebraTrace_single_mul,
      inv_inv] at this
    simpa using this
  · induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, add_mul, map_add, map_add, hb, hb']
    | single g r => simp [groupAlgebraTrace_apply, mul_comm]

end GroupAlgebra

/-- `S₂ = W(A₁)`, the cyclic group of order two (written multiplicatively). -/
abbrev S2 := Multiplicative (ZMod 2)

/-- The simple reflection `s` generating `S₂`. -/
abbrev sGen : S2 := Multiplicative.ofAdd 1

/-- The group algebra `ℚ[S₂]`. -/
abbrev QS2 := MonoidAlgebra ℚ S2

/-- The generator `s = (0 1)` of `S₂`, as an element of `ℚ[S₂]`. -/
def sElt : QS2 := single sGen 1

theorem S2_cases (g : S2) : g = 1 ∨ g = sGen := by
  revert g; decide

theorem sElt_mul_self : sElt * sElt = 1 := by
  rw [sElt, single_mul_single, one_mul, MonoidAlgebra.one_def]
  rfl

theorem QS2_decomp (b : QS2) :
    b = algebraMap ℚ QS2 (b.coeff 1) + b.coeff sGen • sElt := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  rcases S2_cases g with rfl | rfl <;> simp [sElt, MonoidAlgebra.coeff_single]

/-- In `ℚ[S₂]`, every element is congruent to a scalar modulo every maximal left ideal. -/
theorem QS2_exists_scalar (m : Submodule QS2 QS2) (hm : IsCoatom m) (b : QS2) :
    ∃ r : ℚ, b - algebraMap ℚ QS2 r ∈ m := by
  have hmax : Ideal.IsMaximal (m : Ideal QS2) := Ideal.isMaximal_def.2 hm
  have h0 : (1 + sElt) * (1 - sElt) ∈ (m : Ideal QS2) := by
    have : (1 + sElt) * (1 - sElt) = 0 := by
      rw [add_mul, one_mul, mul_sub, mul_one, sElt_mul_self]
      abel
    rw [this]
    exact m.zero_mem
  rcases hmax.isPrime.mem_or_mem h0 with h | h
  · refine ⟨b.coeff 1 - b.coeff sGen, ?_⟩
    have : b - algebraMap ℚ QS2 (b.coeff 1 - b.coeff sGen) =
        b.coeff sGen • (1 + sElt) := by
      nth_rewrite 1 [QS2_decomp b]
      rw [map_sub, smul_add, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      abel
    rw [this]
    exact m.smul_of_tower_mem _ h
  · refine ⟨b.coeff 1 + b.coeff sGen, ?_⟩
    have : b - algebraMap ℚ QS2 (b.coeff 1 + b.coeff sGen) =
        -(b.coeff sGen • (1 - sElt)) := by
      nth_rewrite 1 [QS2_decomp b]
      rw [map_add, smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      abel
    rw [this]
    exact m.neg_mem (m.smul_of_tower_mem _ h)

instance : NeZero (Nat.card S2 : ℚ) :=
  ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; norm_num⟩

/-- The trace `τ` of `ℚ[S₂]`, the coefficient of `1` (Lusztig's `τ(w) = δ_{w,1}`). -/
abbrev QS2Trace : QS2 →ₗ[ℚ] ℚ := groupAlgebraTrace ℚ S2

/-- `ℚ[S₂]` with `τ(w) = δ_{w,1}` carries a trace form (Lusztig §19.1, §20.1 at `W = S₂`).
Catalogue: rt-def-semisimple-split-algebra-trace-form. -/
theorem QS2_isTraceForm : QS2Trace.IsTraceForm := groupAlgebraTrace_isTraceForm ℚ S2

/-- `ℚ[S₂] ≅ ℚ × ℚ` is a finite-dimensional, semisimple, split `ℚ`-algebra (Lusztig §19.1):
both simple modules (trivial and sign) have endomorphism ring `ℚ`.
Catalogue: rt-def-semisimple-split-algebra-trace-form. -/
theorem QS2_isSplitSemisimple : Algebra.IsSplitSemisimple ℚ QS2 := by
  refine ⟨Module.Finite.of_basis (MonoidAlgebra.basis S2 ℚ), inferInstance,
    fun m hm f ↦ ?_⟩
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective m (f (Submodule.Quotient.mk 1))
  obtain ⟨r, hr⟩ := QS2_exists_scalar m hm b
  refine ⟨r, fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective m x
  have ha : (Submodule.Quotient.mk a : QS2 ⧸ m) = a • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [ha, map_smul, ← hb, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul, smul_eq_mul, mul_one,
    Algebra.smul_def, Algebra.commutes, ← mul_sub]
  exact m.smul_mem a hr

end RT.Witnesses.RepresentationTheory.Hecke.Asymptotic.CellRepresentation
