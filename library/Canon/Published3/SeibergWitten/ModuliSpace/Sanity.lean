/-
Tests for the Seiberg-Witten moduli space of a three-manifold.
-/
import Canon.Published3.SeibergWitten.ModuliSpace
import Canon.SeibergWitten.MonopoleGaugeEquivalent.Sanity
import Canon.Lemmas.Manifold.FrameVolumeModel

/-!
# Tests for the Seiberg-Witten moduli space

On a closed three-manifold:

* gauge equivalence and monopoles are those of `SeibergWitten.monopoleGaugeEquivalence`, and the
  limits ask nothing;
* two monopoles give one point exactly when they are gauge equivalent.

On the flat three-torus:

* two constant gauge fields with spinor zero are gauge equivalent exactly when they differ by an
  element of `4 π ℤ³`;
* for the perturbation `(t² / 4) • θ⁰ ∧ θ¹`, `t ≠ 0`, the moduli space is a point;
* without perturbation it is infinite.

On `ℝ³`, which is not closed:

* the constant spinor `t` is a monopole for that perturbation with its own limits, and not with the
  limit zero.
-/

namespace Published3.Monopole

open scoped Manifold ContDiff Real
open Set Quaternion Manifold MeasureTheory SeibergWitten

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
  (hu0 : ∀ x, u x ≠ 0) {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {R c c' : SmoothConfiguration I M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- On a closed manifold gauge equivalence is that of the library. -/
theorem smoothGaugeEquivalent_iff :
    SmoothGaugeEquivalent he u c c' ↔ (monopoleGaugeEquivalence he u hu hu0 η).2 c c' :=
  Iff.rfl

/-- On a closed manifold the monopoles are those of the library, whatever the limits. -/
theorem isAsymptoticMonopole_iff :
    IsAsymptoticMonopole he u η R c ↔ (monopoleGaugeEquivalence he u hu hu0 η).1 c := by
  rw [monopoleGaugeEquivalence_fst_iff_seibergWittenAt]
  exact ⟨fun h => h.seibergWittenAt_eq_zero, fun h =>
    ⟨h, memFrameL2Sobolev_of_contMDiff he 1 (c.contMDiff.sub R.contMDiff)⟩⟩

include hu hu0 in
/-- On a closed manifold two monopoles give one point of the moduli space exactly when they are
gauge equivalent. -/
theorem mk_eq_mk_iff (h : IsAsymptoticMonopole he u η R c) (h' : IsAsymptoticMonopole he u η R c') :
    (Quot.mk _ ⟨c, h⟩ : ModuliSpace he u η R) = Quot.mk _ ⟨c', h'⟩ ↔
      SmoothGaugeEquivalent he u c c' := by
  have heq := monopoleGaugeEquivalence_snd_equivalence (he := he) (hu := hu) (hu0 := hu0) (η := η)
  exact Quot.eq.trans ((heq.comap Subtype.val).eqvGen_iff)

end Closed

section Torus

open Manifold.FlatTorus

/-- On the flat three-torus two constant gauge fields with spinor zero are gauge equivalent exactly
when they differ by an element of `4 π ℤ³`. -/
theorem smoothGaugeEquivalent_torus_iff (a a' : Fin 3 → ℝ) :
    SmoothGaugeEquivalent (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (ContMDiffMap.const (0, a)) (ContMDiffMap.const (0, a')) ↔
        ∀ j, ∃ m : ℤ, a' j - a j = 4 * π * m :=
  (monopoleGaugeEquivalence_torusFrame_reducible a a').2

variable (R : SmoothConfiguration (𝓡 3) (FlatTorus 3))

/-- **A moduli space with one point**: on the flat three-torus with the perturbation
`(t² / 4) • θ⁰ ∧ θ¹`, `t ≠ 0`. -/
theorem card_moduliSpace_torus {t : ℝ} (ht : t ≠ 0) :
    Nat.card (ModuliSpace (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) fun _ => ![0, 0, t ^ 2 / 4]) R) = 1 := by
  have h1 : IsAsymptoticMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) fun _ => ![0, 0, t ^ 2 / 4]) R
      (ContMDiffMap.const ((t : ℍ[ℝ]), 0)) :=
    (isAsymptoticMonopole_iff (contMDiff_torusFrame 2) (torusFrame_ne_zero 2)).2
      (monopoleGaugeEquivalence_torusFrame_const t).1
  have h2 : ∀ p : ModuliSpace (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      (frameTwoForm (isLocalFrameOn_torusFrame (d := 3)) fun _ => ![0, 0, t ^ 2 / 4]) R,
      p = Quot.mk _ ⟨_, h1⟩ := by
    rintro ⟨c, hc⟩
    exact Quot.sound (monopoleGaugeEquivalence_torusFrame_unique ht
      ((isAsymptoticMonopole_iff (contMDiff_torusFrame 2) (torusFrame_ne_zero 2)).1 hc))
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => (h2 p).trans (h2 q).symm⟩, ⟨Quot.mk _ ⟨_, h1⟩⟩⟩

/-- **A moduli space with infinitely many points**: on the flat three-torus without perturbation. -/
theorem infinite_moduliSpace_torus :
    Infinite (ModuliSpace (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0 R) := by
  have h1 (a : Fin 3 → ℝ) : IsAsymptoticMonopole (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2)
      0 R (ContMDiffMap.const (0, a)) :=
    (isAsymptoticMonopole_iff (contMDiff_torusFrame 2) (torusFrame_ne_zero 2)).2
      (monopoleGaugeEquivalence_torusFrame_reducible a 0).1
  have : Infinite (Icc (0 : ℝ) 1) := (Icc_infinite zero_lt_one).to_subtype
  refine Infinite.of_injective (fun r : Icc (0 : ℝ) 1 =>
    (Quot.mk _ ⟨_, h1 (Pi.single 0 r)⟩ :
      ModuliSpace (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) 0 R)) fun r s hrs => ?_
  have h2 := (mk_eq_mk_iff (contMDiff_torusFrame 2) (torusFrame_ne_zero 2) _ _).1 hrs
  obtain ⟨m, hm⟩ := (smoothGaugeEquivalent_torus_iff _ _).1 h2 0
  simp only [Pi.single_eq_same] at hm
  have h3 : |(m : ℝ)| < 1 := by
    have h4 : |4 * π * (m : ℝ)| ≤ 1 := by
      rw [← hm]
      exact abs_sub_le_iff.2 ⟨by linarith [s.2.2, r.2.1], by linarith [r.2.2, s.2.1]⟩
    rw [abs_mul, abs_of_pos (by positivity)] at h4
    nlinarith [Real.pi_gt_three, abs_nonneg (m : ℝ)]
  have h5 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h5, Int.cast_zero, mul_zero] at hm
  exact Subtype.ext (sub_eq_zero.1 hm).symm

end Torus

section Euclidean

/-- On `ℝ³` the constant spinor `t` is a monopole for the perturbation `(t² / 4) • θ⁰ ∧ θ¹`, with
the limits of the constant spinor `s` exactly when `s = t`. -/
theorem isAsymptoticMonopole_stdFrame_const_iff {s t : ℝ} :
    IsAsymptoticMonopole isLocalFrameOn_stdFrame (stdFrame 2)
      (frameTwoForm isLocalFrameOn_stdFrame fun _ => ![0, 0, t ^ 2 / 4])
      (ContMDiffMap.const ((s : ℍ[ℝ]), 0)) (ContMDiffMap.const ((t : ℍ[ℝ]), 0)) ↔ s = t := by
  constructor
  · intro h
    have h2 := h.memFrameL2Sobolev_sub.memLp
    have h3 : MemLp (fun _ : Fin 3 → ℝ => ((t : ℍ[ℝ]), (0 : Fin 3 → ℝ)) - ((s : ℍ[ℝ]), 0)) 2
        (frameVolume stdFrame) := h2
    rw [frameVolume_stdFrame, memLp_const_iff (by norm_num) (by norm_num)] at h3
    rcases h3 with h3 | h3
    · exact (Quaternion.coe_injective (congrArg Prod.fst (sub_eq_zero.1 h3))).symm
    · rw [measure_univ_of_isAddLeftInvariant] at h3
      exact absurd h3 (lt_irrefl _)
  · rintro rfl
    refine ⟨fun x => ?_, ?_⟩
    · have h := seibergWittenAt_stdFrame
        (frameTwoForm isLocalFrameOn_stdFrame fun _ => ![0, 0, s ^ 2 / 4]) x (s : ℍ[ℝ]) 0 0 0
      have h0 : (fun i => frameDeriv stdFrame i (ContMDiffMap.const ((s : ℍ[ℝ]), 0) :
          SmoothConfiguration 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)) x) = fun _ => 0 :=
        funext fun i => frameDeriv_fun_const stdFrame i _ x
      simp only [frameTwoForm_apply_succ] at h
      rw [h0]
      refine h.trans (Prod.ext ?_ (funext fun k => ?_))
      · ext <;> simp [clifford, spinorSMul, re_imQ, imI_imQ, imJ_imQ, imK_imQ]
      · fin_cases k <;> simp [imI_imQ, imJ_imQ, imK_imQ]
        ring
    · simp only [sub_self]
      exact memFrameL2Sobolev_stdFrame_of_contDiff 1 contDiff_const HasCompactSupport.zero

end Euclidean

end Published3.Monopole
