/-
Tests for harmonic spinors on families of super Euclidean manifolds of dimension 0|1.
-/
import Canon.Lemmas.Checks.Supergeometry.PointFamilies
import Canon.Lemmas.RefinedNotions.HarmonicSpinors.FromFunctions
import Canon.Supergeometry.EuclideanFieldTheory.Bordism.Spinors

/-!
# Tests for harmonic spinors in dimension `0|1`

The spinors are the odd functions on the family, up to functions that are constant along the fibres;
over the ordinary point they are the odd functions.  The reflection of the odd line changes their
sign, its translations by odd parameters do not change them, and over an open set with a frame of
`k` lines they are the `k`-tuples of even functions.
-/

noncomputable section

open TopologicalSpace

universe u

namespace RefinedNotions.SpinorSanity

open Supermanifold
open SuperCommAlgebra (OddIsometry)

variable {S : Supermanifold.{u}} {Y : OddFamily S} {U : Opens S.space} {k : ℕ}

theorem id_eq_lineIsometry (S : Supermanifold.{u}) :
    OddFamily.Isometry.id (.line S) = OddFamily.lineIsometry (.id S) 1 :=
  OddFamily.Isometry.ext (oddLineMap_id S).symm

/-- The reflection of the odd line changes the sign of a spinor. -/
theorem coeff_reflection : ∀ ψ : HarmonicSpinor (OddFamily.line pointSupermanifold) ⊤,
    (ψ.coeff (OddFamily.lineIsometry (.id _) (.reflection _)) le_rfl :
      pointSupermanifold.functions ⊤) = -ψ.coeff (OddFamily.Isometry.id _) le_rfl := by
  intro ψ
  refine (ψ.coeff_of_eq (φ := .id _) (r := .id _) (g := .reflection _) rfl rfl le_rfl le_rfl).trans
    ((congrArg (_ * ·) (Hom.onGlobal_id_apply _)).trans (neg_one_mul _))

/-- Over a supermanifold with an odd coordinate there is a spinor with the value one. -/
theorem exists_coeff_eq_one : ∃ ψ : HarmonicSpinor (OddFamily.line oddPoint) ⊤,
    (ψ.coeff (OddFamily.Isometry.id _) le_rfl : oddPoint.functions ⊤) = 1 := by
  obtain ⟨ψ, hψ⟩ := HarmonicSpinor.exists_coeff_eq_sign oddPoint
  exact ⟨ψ, id_eq_lineIsometry oddPoint ▸ hψ (.id _) 1⟩

/-- There is only one spinor over the empty set. -/
theorem subsingleton_bot :
    Subsingleton (HarmonicSpinor (OddFamily.line pointSupermanifold) ⊥) :=
  ⟨fun _ _ => HarmonicSpinor.ext fun _ h => Subtype.ext (eq_of_onGlobal_incl fun t =>
    (h (x := t) trivial).elim)⟩

/-- A spinor on the odd line is determined by its value in one spin frame. -/
theorem eq_of_coeff_eq : ∀ ψ ψ' : HarmonicSpinor (OddFamily.line pointSupermanifold) ⊤,
    ψ.coeff (OddFamily.Isometry.id _) le_rfl = ψ'.coeff (OddFamily.Isometry.id _) le_rfl →
      ψ = ψ' := by
  intro ψ ψ' e
  refine HarmonicSpinor.ext fun {T f} φ h => Subtype.ext ?_
  obtain ⟨g, rfl⟩ := OddFamily.exists_eq_lineIsometry φ
  refine (ψ.coeff_of_eq (φ := .id _) (r := f) (g := g) rfl rfl le_rfl h).trans
    (Eq.trans ?_ (ψ'.coeff_of_eq (φ := .id _) (r := f) (g := g) rfl rfl le_rfl h).symm)
  rw [e]

/-- **Spinors are odd functions up to functions that are constant along the fibres**: over an open
set with a frame every spinor is the coefficient of the odd coordinate in an odd function on the
family. -/
theorem surjective_ofFunction (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U) :
    Function.Surjective (HarmonicSpinor.ofFunction (Y := Y) (U := U)) :=
  HarmonicSpinor.surjective_ofFunction φ hφ

/-- The functions whose spinor is zero are those that are near each point a function of the
parameters. -/
theorem ofFunction_eq_zero_iff (a : (Y.total.functions (partOver Y U)).oddPart) :
    HarmonicSpinor.ofFunction a = 0 ↔ ∀ y ∈ partOver Y U, ∃ (V : Opens S.space)
      (W : Opens Y.total.space) (hW : W ≤ partOver Y U) (hV : W ≤ partOver Y V)
      (b : S.functions V), y ∈ W ∧
        Y.total.restrict hW a.1 = Y.total.restrict hV (Y.proj.pullback V b) :=
  HarmonicSpinor.ofFunction_eq_zero_iff a

/-- **Over the ordinary point the spinors are the odd functions.** -/
theorem bijective_ofFunction_point {Y : OddFamily pointSupermanifold}
    (hY : IsProperMap Y.proj.toContinuousMap) :
    Function.Bijective (HarmonicSpinor.ofFunction (Y := Y) (U := ⊤)) := by
  obtain ⟨V, k, φ, hV, hφ⟩ := OddFamily.exists_frame hY basePoint
  obtain rfl : V = ⊤ := top_le_iff.1 fun x _ => Subsingleton.elim basePoint x ▸ hV
  refine ⟨fun a a' e => ?_, HarmonicSpinor.surjective_ofFunction φ hφ⟩
  have h₀ : HarmonicSpinor.ofFunction (a - a') = 0 := HarmonicSpinor.ext fun {T f} ψ h => by
    have e' := congrArg (fun x : HarmonicSpinor Y ⊤ => (x.coeff ψ h).1) e
    refine Subtype.ext ((congrArg SuperCommAlgebra.ThetaPair.coeff
      (map_sub (ψ.map.pullTo _).toAlgHom a.1 a'.1)).trans ?_)
    exact sub_eq_zero.2 e'
  refine sub_eq_zero.1 (Subtype.ext (eq_of_locally_eq fun y hy => ?_))
  obtain ⟨V, W, hW, hWV, b, hyW, e⟩ := (HarmonicSpinor.ofFunction_eq_zero_iff _).1 h₀ y hy
  refine ⟨W, hW, hyW, Eq.trans ?_ (map_zero (Y.total.restrict hW).toAlgHom).symm⟩
  have h₁ := (congrArg (Y.total.restrict hW) (a - a').2).trans
    (map_neg (Y.total.restrict hW).toAlgHom _)
  have h₂ : Y.total.restrict hW ((Y.total.functions _).parity (a - a').1) =
      Y.total.restrict hW (a - a').1 := by
    rw [(Y.total.restrict hW).map_parity, e, ← (Y.total.restrict hWV).map_parity,
      ← (Y.proj.pullback V).map_parity, Checks.parity_function_point]
  refine (smul_eq_zero.1 ((two_smul ℝ _).trans ?_)).resolve_left two_ne_zero
  exact (congrArg (· + _) (h₂.symm.trans h₁)).trans (neg_add_cancel _)

/-- **Over an open set with a frame of `k` lines the spinors are the `k`-tuples of even
functions.** -/
theorem bijective_coords (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U) (h : φ.IsOver U) :
    Function.Bijective fun (ψ : HarmonicSpinor Y U) i => ψ.coeff (φ.map i) h :=
  HarmonicSpinor.bijective_coords φ hφ h

/-- The multiple of a spinor by an even function has the multiple of the value. -/
theorem coeff_smul (a : evenElements (S.functions ⊤)) (ψ : HarmonicSpinor (.line S) ⊤) :
    (a • ψ).coeff (OddFamily.Isometry.id _) le_rfl = a * ψ.coeff (OddFamily.Isometry.id _) le_rfl :=
  congrArg (· * _) (Subtype.ext (Hom.onGlobal_id_apply a.1))

end RefinedNotions.SpinorSanity

end
