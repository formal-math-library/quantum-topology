/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/FormalGroup/Basic.lean
  Copyright (c) 2026 Wenrong Zou. Authors: Wenrong Zou
-/
import Canon.RingTheory.FormalGroup.Groupoid
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section

namespace FormalGroup.Sanity

open FormalGroup CategoryTheory

variable {R : Type*} [CommRing R]

/-- Test (Hopkins–Miller notes §3.1; Lurie (L1)–(L3)): `x + y + xy` satisfies the source's
identity axioms `F(x, 0) = x = F(0, x)` and commutativity. -/
theorem gm_axioms :
    MvPowerSeries.subst ![(PowerSeries.X : PowerSeries R), 0] (𝔾ₘ (R := R)).toPowerSeries =
        PowerSeries.X ∧
      MvPowerSeries.subst ![0, (PowerSeries.X : PowerSeries R)] (𝔾ₘ (R := R)).toPowerSeries =
        PowerSeries.X ∧ (𝔾ₘ (R := R)).IsComm :=
  ⟨Xzero_eq_X _, zeroX_eq_X _, inferInstance⟩

/-- Non-instance: the identity series `x` is not an isomorphism `𝔾ₐ → 𝔾ₘ` over `ℤ`, because
`x + y ≠ x + y + xy`. -/
theorem X_not_iso_Ga_Gm (e : Iso (𝔾ₐ (R := ℤ)) 𝔾ₘ) : e.hom ≠ PowerSeries.X := by
  intro he
  have h := e.map_hom
  rw [he, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero 𝔾ₐ.zero_constantCoeff)]
    at h
  simp_rw [PowerSeries.subst_X (PowerSeries.HasSubst.X _)] at h
  have h3 := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1))
    (h.trans (congrFun MvPowerSeries.subst_self _))
  simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial] at h3

/-- Degenerate case: over a zero ring every formal group law is `𝔾ₐ` (so `𝔾ₐ = 𝔾ₘ`). -/
theorem eq_Ga_of_subsingleton [Subsingleton R] (F : FormalGroup R) : F = 𝔾ₐ := by
  ext1
  exact MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _

/-- Converse comparison of the axioms: a power series with `P(x, 0) = x = P(0, x)` (the source's
identity axioms) has no constant term and linear coefficients `1` (Mathlib's axioms), so
Mathlib's `FormalGroup` is not narrower than the source's notion. -/
theorem axioms_of_identity (P : MvPowerSeries (Fin 2) R)
    (h0 : MvPowerSeries.subst ![(PowerSeries.X : PowerSeries R), 0] P = PowerSeries.X)
    (h1 : MvPowerSeries.subst ![0, (PowerSeries.X : PowerSeries R)] P = PowerSeries.X) :
    P.constantCoeff = 0 ∧ P.coeff (Finsupp.single 0 1) = 1 ∧
      P.coeff (Finsupp.single 1 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg PowerSeries.constantCoeff h0
    rw [PowerSeries.constantCoeff_X] at h
    rw [← h, PowerSeries.constantCoeff, MvPowerSeries.constantCoeff_subst, finsum_eq_single _ 0]
    · simp
    · intro d hd
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
        by_contra! hc
        exact hd (Finsupp.ext hc)
      have hX : MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries R) = 0 :=
        PowerSeries.constantCoeff_X
      fin_cases i <;> simp_all [Finsupp.prod_fintype, Fin.prod_univ_two]
    · exact MvPowerSeries.HasSubst.X_zero
  · have h := congrArg (PowerSeries.coeff 1) h0
    rw [PowerSeries.coeff_one_X] at h
    rw [← h, PowerSeries.coeff, MvPowerSeries.coeff_subst, finsum_eq_single _ (Finsupp.single 0 1)]
    · simp
    · intro d hd
      by_cases hd₁ : d 1 = 0
      · by_cases hd₀ : d 0 = 0
        · simp [hd₀, hd₁]
        simp [hd₁, PowerSeries.coeff_X_pow]
        grind
      simp [hd₁]
    · exact MvPowerSeries.HasSubst.X_zero
  · have h := congrArg (PowerSeries.coeff 1) h1
    rw [PowerSeries.coeff_one_X] at h
    rw [← h, PowerSeries.coeff, MvPowerSeries.coeff_subst, finsum_eq_single _ (Finsupp.single 1 1)]
    · simp
    · intro d hd
      by_cases hd₁ : d 0 = 0
      · by_cases hd₀ : d 1 = 0
        · simp [hd₀, hd₁]
        simp [hd₁, PowerSeries.coeff_X_pow]
        grind
      simp [hd₁]
    · exact MvPowerSeries.HasSubst.zero_X

/-- Degenerate case: over a zero ring, `fgl(R)` has exactly one object and exactly one morphism
between any two objects. -/
theorem fgl_subsingleton [Subsingleton R] :
    Nonempty (FGL R) ∧ Subsingleton (FGL R) ∧
      ∀ F G : FGL R, Nonempty (F ⟶ G) ∧ Subsingleton (F ⟶ G) := by
  have hobj : Subsingleton (FGL R) := ⟨fun F G ↦ by
    have h : F.toFormalGroup = G.toFormalGroup := by
      ext1; exact MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _
    cases F; cases G; cases h; rfl⟩
  refine ⟨⟨{ toFormalGroup := 𝔾ₐ }⟩, hobj, fun F G ↦ ⟨?_, ⟨fun e e' ↦ ?_⟩⟩⟩
  · obtain rfl := Subsingleton.elim F G
    exact ⟨𝟙 F⟩
  · exact Iso.ext (PowerSeries.ext fun _ ↦ Subsingleton.elim _ _)
      (PowerSeries.ext fun _ ↦ Subsingleton.elim _ _)

/-- The automorphism `[-1](x) = -x` of `𝔾ₐ` over `ℤ` (its own inverse) is a morphism of `fgl(ℤ)`
other than the identity, so `fgl(R)` is not thin. -/
theorem neg_Ga_ne_id :
    ∃ e : ({ toFormalGroup := 𝔾ₐ } : FGL ℤ) ⟶ { toFormalGroup := 𝔾ₐ },
      e.hom = -PowerSeries.X ∧ e.inv = -PowerSeries.X ∧ e ≠ 𝟙 _ := by
  have sneg {σ : Type} (a : MvPowerSeries σ ℤ) (ha : PowerSeries.HasSubst a)
      (f : PowerSeries ℤ) : (-f).subst a = -(f.subst a) := by
    rw [← PowerSeries.coe_substAlgHom ha, map_neg]
  have hs : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℤ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hn : (-PowerSeries.X : PowerSeries ℤ).subst (-PowerSeries.X : PowerSeries ℤ) =
      PowerSeries.X := by
    rw [sneg _ hs, PowerSeries.subst_X hs, neg_neg]
  have hm : (-PowerSeries.X : PowerSeries ℤ).subst (𝔾ₐ (R := ℤ)).toPowerSeries =
      (𝔾ₐ (R := ℤ)).toPowerSeries.subst fun i ↦
        (-PowerSeries.X : PowerSeries ℤ).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) := by
    have hX (i : Fin 2) : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      PowerSeries.HasSubst.X i
    have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (-PowerSeries.X : PowerSeries ℤ).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ (by simp)
    have hG := PowerSeries.HasSubst.of_constantCoeff_zero (𝔾ₐ (R := ℤ)).zero_constantCoeff
    simp only [𝔾ₐ_toPowerSeries] at hG ⊢
    rw [sneg _ hG, PowerSeries.subst_X hG, MvPowerSeries.subst_add hv,
      MvPowerSeries.subst_X hv, MvPowerSeries.subst_X hv, sneg _ (hX 0), sneg _ (hX 1),
      PowerSeries.subst_X (hX 0), PowerSeries.subst_X (hX 1), neg_add]
  refine ⟨Iso.mk (-PowerSeries.X) (-PowerSeries.X) (by simp) (by simp) hn hn hm hm, rfl, rfl, ?_⟩
  intro h
  have h1 := congrArg (fun e : Iso _ _ ↦ PowerSeries.coeff 1 e.hom) h
  change PowerSeries.coeff 1 (-PowerSeries.X : PowerSeries ℤ) = PowerSeries.coeff 1 PowerSeries.X
    at h1
  simp at h1

/-- Test (Hopkins–Miller notes §3.1): base change of `𝔾ₐ` along `ℤ → B` is `𝔾ₐ` over `B`. -/
theorem baseChange_Ga (B : Type*) [CommRing B] :
    ((FGL.baseChange (Int.castRingHom B)).obj { toFormalGroup := 𝔾ₐ }).toFormalGroup = 𝔾ₐ := by
  ext1
  show (MvPowerSeries.map (Int.castRingHom B)) (𝔾ₐ (R := ℤ)).toPowerSeries = _
  simp

/-- Base change of `𝔾ₘ` along `ℤ → B` is `𝔾ₘ` over `B` (coefficients are pushed, not replaced). -/
theorem baseChange_Gm (B : Type*) [CommRing B] :
    ((FGL.baseChange (Int.castRingHom B)).obj { toFormalGroup := 𝔾ₘ }).toFormalGroup = 𝔾ₘ := by
  ext1
  show (MvPowerSeries.map (Int.castRingHom B)) (𝔾ₘ (R := ℤ)).toPowerSeries = _
  simp

/-- Degenerate case: base change along `RingHom.id R` fixes every formal group law. -/
theorem baseChange_id (F : FGL R) :
    ((FGL.baseChange (RingHom.id R)).obj F).toFormalGroup = F.toFormalGroup := by
  ext1
  show MvPowerSeries.map (RingHom.id R) F.toFormalGroup.toPowerSeries = _
  rw [MvPowerSeries.map_id]
  rfl

/-- Base change on morphisms: the automorphism `[-1](x) = -x` of `𝔾ₐ` over `ℤ` is not the
identity, but its reduction along `ℤ → ℤ/2` is the identity morphism (`-x = x` mod 2). -/
theorem baseChange_neg_Ga_zmod_two :
    ∃ e : ({ toFormalGroup := 𝔾ₐ } : FGL ℤ) ⟶ { toFormalGroup := 𝔾ₐ },
      e.hom = -PowerSeries.X ∧ e ≠ 𝟙 _ ∧
        (FGL.baseChange (Int.castRingHom (ZMod 2))).map e = 𝟙 _ := by
  obtain ⟨e, he, he', hne⟩ := neg_Ga_ne_id
  have h2 : PowerSeries.map (Int.castRingHom (ZMod 2)) (-PowerSeries.X) = PowerSeries.X := by
    ext n
    rw [map_neg, PowerSeries.map_X, map_neg, PowerSeries.coeff_X]
    split_ifs <;> decide
  refine ⟨e, he, hne, Iso.ext ?_ ?_⟩
  · exact (congrArg _ he).trans h2
  · exact (congrArg _ he').trans h2

/-- Degenerate case: transport along the identity coordinate `x` does not change the law. -/
theorem transport_X (F : FGL R)
    (hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.X : PowerSeries R))) :
    (F.transport PowerSeries.X PowerSeries.constantCoeff_X hu).toFormalGroup = F.toFormalGroup := by
  have hg : PowerSeries.substInvOfIsUnit PowerSeries.X hu = PowerSeries.X := by
    have h := PowerSeries.subst_substInvOfIsUnit_right (PowerSeries.X : PowerSeries R)
      PowerSeries.constantCoeff_X hu
    rwa [PowerSeries.subst_X (PowerSeries.HasSubst.substInvOfIsUnit _ hu)] at h
  ext1
  show PowerSeries.subst (MvPowerSeries.subst (fun i ↦ PowerSeries.subst
    (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) (PowerSeries.substInvOfIsUnit PowerSeries.X hu))
      F.toFormalGroup.toPowerSeries) PowerSeries.X = _
  rw [hg]
  simp_rw [PowerSeries.subst_X (PowerSeries.HasSubst.X _)]
  rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero
    (MvPowerSeries.constantCoeff_subst_eq_zero MvPowerSeries.HasSubst.X
      (fun i ↦ MvPowerSeries.constantCoeff_X i) F.toFormalGroup.zero_constantCoeff))]
  exact congrFun MvPowerSeries.subst_self _

/-- Transport along `f(x) = 2x` over `ℚ`: `f⁻¹(x) = x/2`, and transporting `𝔾ₘ` gives
`2(x/2 + y/2 + xy/4) = x + y + xy/2` (transport along `f⁻¹` would give `x + y + 2xy`). -/
theorem transport_Gm_two (hf : (PowerSeries.C (2 : ℚ) * PowerSeries.X).constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.C (2 : ℚ) * PowerSeries.X))) :
    (FGL.transport { toFormalGroup := 𝔾ₘ } _ hf hu).toFormalGroup.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.C (1 / 2 : ℚ) * MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  have hg : PowerSeries.substInvOfIsUnit (PowerSeries.C (2 : ℚ) * PowerSeries.X) hu =
      PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X := by
    have hg' := PowerSeries.HasSubst.substInvOfIsUnit (PowerSeries.C (2 : ℚ) * PowerSeries.X) hu
    have h := PowerSeries.subst_substInvOfIsUnit_right _ hf hu
    rw [PowerSeries.subst_mul hg', PowerSeries.subst_C, PowerSeries.subst_X hg'] at h
    calc PowerSeries.substInvOfIsUnit _ hu
        = MvPowerSeries.C (1 / 2 : ℚ) * (MvPowerSeries.C 2 *
            PowerSeries.substInvOfIsUnit (PowerSeries.C (2 : ℚ) * PowerSeries.X) hu) := by
          rw [← mul_assoc, ← map_mul]; norm_num
      _ = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X :=
          (congrArg (MvPowerSeries.C (1 / 2 : ℚ) * ·) h).trans rfl
  have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
      (MvPowerSeries.C (1 / 2 : ℚ) * MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp
  have hout (P : MvPowerSeries (Fin 2) ℚ) (hP : P.constantCoeff = 0) :
      PowerSeries.subst P (PowerSeries.C (2 : ℚ) * PowerSeries.X) = MvPowerSeries.C 2 * P := by
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero hP),
      PowerSeries.subst_C, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hP)]
  show PowerSeries.subst (MvPowerSeries.subst (fun i ↦ PowerSeries.subst
    (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) (PowerSeries.substInvOfIsUnit _ hu))
      (𝔾ₘ (R := ℚ)).toPowerSeries) (PowerSeries.C (2 : ℚ) * PowerSeries.X) = _
  rw [hg]
  simp_rw [PowerSeries.subst_mul (PowerSeries.HasSubst.X _), PowerSeries.subst_C,
    PowerSeries.subst_X (PowerSeries.HasSubst.X _)]
  rw [hout _ (MvPowerSeries.constantCoeff_subst_eq_zero hv (fun i ↦ by simp)
    (𝔾ₘ (R := ℚ)).zero_constantCoeff), 𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hv,
    MvPowerSeries.subst_add hv, MvPowerSeries.subst_mul hv, MvPowerSeries.subst_X hv,
    MvPowerSeries.subst_X hv]
  have h2 : (MvPowerSeries.C (2 : ℚ) : MvPowerSeries (Fin 2) ℚ) * MvPowerSeries.C (1 / 2) = 1 := by
    rw [← map_mul]; norm_num
  linear_combination (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    MvPowerSeries.C (1 / 2 : ℚ) * MvPowerSeries.X 0 * MvPowerSeries.X 1) * h2

end FormalGroup.Sanity
