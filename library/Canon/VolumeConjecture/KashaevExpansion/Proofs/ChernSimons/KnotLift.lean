/-
Lifts to `SL(2, ℂ)` of holonomies of knot diagrams with parabolic meridians.
-/
import Canon.Hyperbolic.SimplexSign
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.Dihedral
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeOfFiniteVolume

/-!
# The lift of the holonomy of a knot

The generators of the Wirtinger group of a knot diagram are conjugate, so if one is sent to a
parabolic all have lifts of trace two, and these satisfy the relations.

## Main results

* `VolumeConjecture.Expansion.exists_lift_of_meridian`
* `VolumeConjecture.Expansion.exists_isGauge_of_meridian`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- Two matrices of trace two with one Möbius transformation are equal. -/
theorem eq_of_moebius_eq_of_trace {A B : SL(2, ℂ)} (h : moebius A = moebius B)
    (hA : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = 2)
    (hB : (B : Matrix (Fin 2) (Fin 2) ℂ).trace = 2) :
    A = B := by
  rcases eq_or_eq_neg_of_moebius_eq h with e | e
  · exact e
  · exfalso
    have e' := congrArg (fun M : SL(2, ℂ) => (M : Matrix (Fin 2) (Fin 2) ℂ).trace) e
    simp only [SpecialLinearGroup.coe_neg, Matrix.trace_neg, hA, hB] at e'
    norm_num at e'

/-- Conjugate matrices of `SL(2, ℂ)` have one trace. -/
theorem trace_conj (A B : SL(2, ℂ)) :
    ((A * B * A⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (B : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  show ((A : Matrix (Fin 2) (Fin 2) ℂ) * B * (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) ℂ)).trace = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * A = 1 from
      congrArg Subtype.val (inv_mul_cancel A), Matrix.one_mul]

/-- **The lift**: an isomorphism of the Wirtinger group of a knot diagram onto an oriented group
that sends a generator to a parabolic gives a lift of the group to `SL(2, ℂ)`. -/
theorem exists_lift_of_meridian {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.IsOriented) {D : Canon.LinkDiagram} (hD : D.IsKnotDiagram)
    (ρ : D.WirtingerGroup →* S.Γ) (hρ : Function.Bijective ρ)
    (x₀ : Fin D.numCrossings × Fin 4) {a : SL(2, ℂ)} {c : ℂ}
    (hμ : (ρ (D.arcGen x₀)).1 = moebius a * translation c * (moebius a)⁻¹) :
    ∃ L : S.Γ →* SL(2, ℂ), ∀ γ, moebius (L γ) = γ := by
  have htr : ∀ x, ∃ P : SL(2, ℂ), (P : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∧
      moebius P = (ρ (D.arcGen x)).1 := by
    intro x
    obtain ⟨d, hd⟩ := isConj_iff.1 (D.isWirtingerLabelling_arcGen.isConj hD x₀ x)
    obtain ⟨B, hB⟩ := MonoidHom.mem_range.1 (hΓ (ρ d).2)
    refine ⟨B * a * translationMatrix c * (B * a)⁻¹, ?_, ?_⟩
    · rw [trace_conj]
      simp [translationMatrix, Matrix.trace_fin_two]
      norm_num
    · rw [← hd, map_mul, map_mul, map_inv, map_mul, moebius_translationMatrix, hB, map_mul,
        map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, hμ, InvMemClass.coe_inv]
      group
  choose P hP hPm using htr
  have hlab := D.isWirtingerLabelling_arcGen
  have hP' : D.IsWirtingerLabelling P := by
    refine ⟨fun x => eq_of_moebius_eq_of_trace ?_ (hP _) (hP _),
      fun k => eq_of_moebius_eq_of_trace ?_ (hP _) (hP _), fun k => ?_⟩
    · rw [hPm, hPm, hlab.edge]
    · rw [hPm, hPm, hlab.upper]
    · cases hk : D.isPositive k
      · rw [if_neg Bool.false_ne_true]
        refine eq_of_moebius_eq_of_trace ?_ (hP _) ?_
        · rw [map_mul, map_mul, map_inv, hPm, hPm, hPm, hlab.lower, hk, if_neg Bool.false_ne_true,
            map_mul, map_mul, map_inv]
          rfl
        · rw [← hP (k, 0), ← trace_conj (P (k, 1))⁻¹ (P (k, 0)), inv_inv]
      · rw [if_pos rfl]
        refine eq_of_moebius_eq_of_trace ?_ (hP _) ((trace_conj _ _).trans (hP _))
        rw [map_mul, map_mul, map_inv, hPm, hPm, hPm, hlab.lower, hk, if_pos rfl,
          map_mul, map_mul, map_inv]
        rfl
  have hfree : D.numFreeCircles = 0 := (Canon.LinkDiagram.rel_of_isKnotDiagram hD x₀ x₀).1
  have hσ : moebius.comp (hP'.hom fun _ => 1) = S.Γ.subtype.comp ρ :=
    Canon.LinkDiagram.WirtingerGroup.hom_ext (fun x => by simpa using hPm x)
      fun k => absurd k.2 (by omega)
  let e : D.WirtingerGroup ≃* S.Γ := MulEquiv.ofBijective ρ hρ
  refine ⟨(hP'.hom fun _ => 1).comp e.symm.toMonoidHom, fun γ => ?_⟩
  have := DFunLike.congr_fun hσ (e.symm γ)
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply] at this
  exact this.trans (congrArg Subtype.val (e.apply_symm_apply γ))

/-- **A gauge for a knot**: a structure of finite volume whose group is the Wirtinger group of a
knot diagram with a parabolic meridian has a gauge. -/
theorem exists_isGauge_of_meridian {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hΓ : S.IsOriented) (hS : S.volume < ⊤) {D : Canon.LinkDiagram} (hD : D.IsKnotDiagram)
    (ρ : D.WirtingerGroup →* S.Γ) (hρ : Function.Bijective ρ)
    (x₀ : Fin D.numCrossings × Fin 4) {a : SL(2, ℂ)} {c : ℂ}
    (hμ : (ρ (D.arcGen x₀)).1 = moebius a * translation c * (moebius a)⁻¹) :
    ∃ g, S.IsGauge g :=
  let ⟨L, hL⟩ := exists_lift_of_meridian hΓ hD ρ hρ x₀ hμ
  exists_isGauge_of_volume_lt_top hS L hL

end VolumeConjecture.Expansion
