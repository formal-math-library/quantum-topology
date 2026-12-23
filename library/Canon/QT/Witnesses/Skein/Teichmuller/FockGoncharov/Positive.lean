import Canon.Skein.Teichmuller.FockGoncharov.Positive
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.Analysis.Normed.Field.Lemmas

noncomputable section
open Matrix Matrix.SpecialLinearGroup Filter Topology OnePoint
open scoped MatrixGroups

namespace QT.Witnesses.Skein.Teichmuller.FockGoncharov.Positive

/-- `!![x, -1; 1, 0]`, whose first column spans the line of `x ∈ P¹(ℝ)`. -/
def sec (x : ℝ) : SL(2, ℝ) := ⟨!![x, -1; 1, 0], by simp [det_fin_two]⟩

/-- `!![1, 0; y, 1]`, whose first column spans the line of `1 / y`. -/
def secInv (y : ℝ) : SL(2, ℝ) := ⟨!![1, 0; y, 1], by simp [det_fin_two]⟩

/-- A representative `g` of the flag of `x ∈ P¹(ℝ)`: `g • ∞ = x`. -/
def rep (x : OnePoint ℝ) : SL(2, ℝ) := x.elim 1 sec

/-- The tautological flag map `P¹(ℝ) → B(ℝ)` of `SL₂`, `x ↦ rep x • B⁺`. -/
def flagOf (x : OnePoint ℝ) : FlagVariety 1 ℝ := QuotientGroup.mk (rep x)

theorem toGL_apply (s : SL(2, ℝ)) (i j : Fin 2) :
    (toGL s : GL (Fin 2) ℝ) i j = (s : Matrix (Fin 2) (Fin 2) ℝ) i j :=
  rfl

theorem continuous_mk : Continuous (QuotientGroup.mk : SL(2, ℝ) → FlagVariety 1 ℝ) :=
  continuous_quotient_mk'

theorem mk_eq_of_smul_infty (a b : SL(2, ℝ))
    (h : (toGL a : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) = (toGL b : GL (Fin 2) ℝ) • ∞) :
    (QuotientGroup.mk a : FlagVariety 1 ℝ) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq]
  have e : (toGL (a⁻¹ * b) : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) = ∞ := by
    rw [map_mul, mul_smul, ← h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  rw [smul_infty_eq_self_iff] at e
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact e
  · exact absurd hij (by decide)

theorem rep_smul_infty (x : OnePoint ℝ) :
    (toGL (rep x) : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) = x := by
  induction x using OnePoint.rec with
  | infty => simp [rep]
  | coe x =>
    rw [smul_infty_eq_ite]
    simp only [rep, elim_some, toGL_apply]
    simp [sec]

theorem flagOf_smul (s : SL(2, ℝ)) (x : OnePoint ℝ) :
    flagOf ((toGL s : GL (Fin 2) ℝ) • x) = s • flagOf x := by
  show QuotientGroup.mk _ = QuotientGroup.mk (s * rep x)
  apply mk_eq_of_smul_infty
  rw [rep_smul_infty, map_mul, mul_smul, rep_smul_infty]

theorem continuous_sec : Continuous sec :=
  Continuous.subtype_mk (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_id']) _

theorem continuous_secInv : Continuous secInv :=
  Continuous.subtype_mk (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [continuous_const, continuous_id']) _

theorem flagOf_coe_eq (x : ℝ) (hx : x ≠ 0) :
    flagOf x = QuotientGroup.mk (secInv x⁻¹) := by
  apply mk_eq_of_smul_infty
  rw [rep_smul_infty, smul_infty_eq_ite]
  simp only [toGL_apply]
  simp [secInv, hx]

theorem continuous_flagOf : Continuous flagOf := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [continuousAt_infty', coclosedCompact_eq_cocompact]
    have h1 : secInv 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [secInv]
    have hinv : Tendsto (fun x : ℝ => x⁻¹) (cocompact ℝ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
    have ht : Tendsto (fun x : ℝ => (QuotientGroup.mk (secInv x⁻¹) : FlagVariety 1 ℝ))
        (cocompact ℝ) (𝓝 (flagOf ∞)) := by
      have := (continuous_mk.comp continuous_secInv).continuousAt.tendsto.comp hinv
      simpa [Function.comp_def, h1, flagOf, rep] using this
    refine ht.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
    exact (flagOf_coe_eq x hx).symm
  | coe x =>
    rw [continuousAt_coe]
    exact (continuous_mk.comp continuous_sec).continuousAt

/-- The tautological Fuchsian representation `𝒮ℒ → SL(2, ℝ)` of the modular group. -/
def fuchsianRep : 𝒮ℒ →* SL(1 + 1, ℝ) where
  toFun γ := ⟨((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ), by
    obtain ⟨g, hg⟩ := γ.2
    rw [← hg]
    exact (SpecialLinearGroup.map (Int.castRingHom ℝ) g).2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem toGL_fuchsianRep (γ : 𝒮ℒ) :
    (toGL (fuchsianRep γ : SL(2, ℝ)) : GL (Fin 2) ℝ) = γ :=
  Units.ext rfl

/-- `SL_{n+1}` acts on flags through `PGL_{n+1}`. -/
theorem toPGL_smul {n : ℕ} {K : Type*} [Field K] (s : SL(n + 1, K)) (F : FlagVariety n K) :
    toPGL s • F = s • F := by
  induction F using QuotientGroup.induction_on with | H t => ?_
  show (Quotient.mk'' (glMulRescale (toGL s) t) : FlagVariety n K) = QuotientGroup.mk (s * t)
  congr 1
  apply Subtype.ext
  simp only [glMulRescale, coe_GL_coe_matrix, coeToGL_det, inv_one, Units.val_one,
    Function.update_one, diagonal_one', mul_one, coe_mul]

/-- The Fuchsian `Ψ` for the modular group (`G = SL₂`, `ρ` the tautological representation,
`ψ` the cusp-to-flag map; `ρ` read in `PGL₂(ℝ)` through `toPGL`): the identification `P¹(ℝ) ≅ B(ℝ)` restricted to `G∞ ⊇ P¹(ℚ)`.
See more: fock-goncharov-moduli-local-systems, §1.11, map (1.17) (the case `G = PGL₂`, where
positive representations are Fuchsian). -/
def fuchsianExtendedEquivariantMap :
    ExtendedEquivariantMap 1 𝒮ℒ (toPGL.comp fuchsianRep) (fun c => flagOf c) where
  toFun c := flagOf c
  map_smul γ c := by
    rw [MonoidHom.comp_apply, toPGL_smul]
    show flagOf ((γ : GL (Fin 2) ℝ) • (c : OnePoint ℝ)) = _
    rw [← toGL_fuchsianRep γ, flagOf_smul]
  apply_cusp _ := rfl
  tendsto_attracting g _ _ c f h := by
    have e : ∀ k : ℕ, (toPGL.comp fuchsianRep) g ^ k • flagOf (f : OnePoint ℝ) =
        flagOf ((g ^ k) • (f : OnePoint ℝ)) := fun k => by
      rw [← map_pow, MonoidHom.comp_apply, toPGL_smul]
      show _ = flagOf (((g ^ k : 𝒮ℒ) : GL (Fin 2) ℝ) • (f : OnePoint ℝ))
      rw [← toGL_fuchsianRep (g ^ k), flagOf_smul]
    simp_rw [e]
    exact (continuous_flagOf.tendsto _).comp h

end QT.Witnesses.Skein.Teichmuller.FockGoncharov.Positive
