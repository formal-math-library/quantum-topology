/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.WindowQuotient
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.DeepBranch
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.Type

/-!
# Gluing maps in a frame

Let `J` be an ideal of colength `m` of a Weierstrass polynomial `W` of degree `n`, with a frame of
`J / x J` carrying `y` to an operator `a` and the top coefficient to a covector `η`.  The gluing
maps of order `t` on the branch `x = y ^ N` are, modulo `T ^ (n + t)`, those of the covectors `θ`
with `θ ∘ a ^ t = η`.

## Main definitions

* `SkeinStructure.PlaneCurve.Gluing.IsFrame`: a frame of `J / x J` in the window.
* `SkeinStructure.PlaneCurve.Gluing.covectorSeries`: the gluing map of a covector.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.IsFrame.isGluing`: covectors glue.
* `SkeinStructure.PlaneCurve.Gluing.IsFrame.exists_covector`: every gluing map is one of these.
* `SkeinStructure.PlaneCurve.Gluing.IsFrame.covector_unique`.
-/

open Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

variable {W : Polynomial (PowerSeries ℂ)} {m N t : ℕ}
  {M : Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ)}
  {G : (Fin (m + 1) × Fin W.natDegree → ℂ) →ₗ[ℂ] (Fin W.natDegree → ℂ)}
  {a : End ℂ (Fin W.natDegree → ℂ)} {η θ : Dual ℂ (Fin W.natDegree → ℂ)}

variable (W M G a η) in
/-- A linear map on the window whose restriction to the ideal `M` is the quotient by `x M`,
carrying `y` to `a` and the top coefficient to `η`. -/
structure IsFrame : Prop where
  monic : W.Monic
  map_eq : W.map PowerSeries.constantCoeff = X ^ W.natDegree
  mem : M ∈ idealSubspaces W m
  surjOn : ∀ c, ∃ u ∈ M, G u = c
  apply_eq_zero_iff : ∀ u ∈ M, G u = 0 ↔ u ∈ M.map (mulX (m + 1) W.natDegree)
  apply_mulY : ∀ u ∈ M, G (mulY W (m + 1) W.natDegree u) = a (G u)
  apply_topCoeff : ∀ u ∈ M, η (G u) = topCoeff (m + 1) W.natDegree u

/-- The series modulo `T ^ (n + t)` that a covector gives to a vector. -/
def covectorSeries {n : ℕ} (a : End ℂ (Fin n → ℂ)) (θ : Dual ℂ (Fin n → ℂ)) (t : ℕ) :
    (Fin n → ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun c := PowerSeries.mk fun s => if s < n + t then θ ((a ^ (n + t - 1 - s)) c) else 0
  map_add' c c' := by ext s; by_cases h : s < n + t <;> simp [h]
  map_smul' r c := by ext s; by_cases h : s < n + t <;> simp [h]

/-- The coefficients of the series of a vector below `T ^ (n + t)`. -/
theorem coeff_covectorSeries {n : ℕ} (a : End ℂ (Fin n → ℂ)) (θ : Dual ℂ (Fin n → ℂ)) (t : ℕ)
    (c : Fin n → ℂ) {s : ℕ} (hs : s < n + t) :
    PowerSeries.coeff s (covectorSeries a θ t c) = θ ((a ^ (n + t - 1 - s)) c) := by
  simp [covectorSeries, hs]

/-- The series of `a c` is `T` times that of `c` but for the term `θ c T ^ (n + t)`. -/
theorem X_mul_covectorSeries {n : ℕ} {a : End ℂ (Fin n → ℂ)} (ha : a ^ n = 0)
    (θ : Dual ℂ (Fin n → ℂ)) (t : ℕ) (c : Fin n → ℂ) :
    PowerSeries.X * covectorSeries a θ t c =
      covectorSeries a θ t (a c) + PowerSeries.C (θ c) * PowerSeries.X ^ (n + t) := by
  ext s
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rcases s with _ | s
  · rw [PowerSeries.coeff_zero_X_mul]
    rcases Nat.eq_zero_or_pos (n + t) with h | h
    · have hc : c = 0 := funext fun i => absurd i.isLt (by omega)
      simp [hc]
    · rw [if_neg h.ne, mul_zero, add_zero, coeff_covectorSeries a θ t (a c) h,
        ← Module.End.mul_apply, ← pow_succ, show n + t - 1 - 0 + 1 = n + t by omega, pow_add, ha,
        zero_mul, LinearMap.zero_apply, map_zero]
  · rw [PowerSeries.coeff_succ_X_mul]
    rcases lt_trichotomy (s + 1) (n + t) with h | h | h
    · rw [if_neg h.ne, mul_zero, add_zero, coeff_covectorSeries a θ t c (by omega),
        coeff_covectorSeries a θ t (a c) h, ← Module.End.mul_apply, ← pow_succ,
        show n + t - 1 - (s + 1) + 1 = n + t - 1 - s by omega]
    · rw [if_pos h, mul_one, coeff_covectorSeries a θ t c (by omega),
        show n + t - 1 - s = 0 by omega]
      simp [covectorSeries, h]
    · rw [if_neg h.ne', mul_zero, add_zero]
      simp [covectorSeries, show ¬s < n + t by omega, show ¬s + 1 < n + t by omega]

/-- The series of a covector is divisible by the power of `T` given. -/
theorem X_pow_dvd_covectorSeries {n : ℕ} {a : End ℂ (Fin n → ℂ)} (ha : a ^ n = 0)
    (θ : Dual ℂ (Fin n → ℂ)) (t : ℕ) (c : Fin n → ℂ) :
    PowerSeries.X ^ t ∣ covectorSeries a θ t c :=
  PowerSeries.X_pow_dvd_iff.2 fun s hs => by
    rw [coeff_covectorSeries a θ t c (by omega),
      show n + t - 1 - s = n + (t - 1 - s) by omega, pow_add, ha, zero_mul, LinearMap.zero_apply,
      map_zero]

namespace IsFrame

variable (h : IsFrame W M G a η) (hN : W.natDegree < N)

/-- The ideal of the frame. -/
def ideal : Ideal (Polynomial (PowerSeries ℂ)) :=
  windowIdeal h.monic h.mem.1 h.mem.2.1

/-- The polynomial `W` lies in the ideal of the frame. -/
theorem self_mem_ideal : W ∈ h.ideal :=
  (windowIdeal_spec h.monic h.mem).1

/-- The frame on the ideal. -/
def proj : h.ideal →ₗ[ℂ] (Fin W.natDegree → ℂ) :=
  G ∘ₗ toCoord W (m + 1) ∘ₗ h.ideal.subtype.restrictScalars ℂ

/-- The projection of the ideal to the frame is surjective. -/
theorem proj_surjective : Function.Surjective h.proj := fun c => by
  obtain ⟨u, hu, rfl⟩ := h.surjOn c
  obtain ⟨r, rfl⟩ := toCoord_surjective h.monic u
  exact ⟨⟨r, hu⟩, rfl⟩

/-- The projection carries `y` to `a`. -/
theorem proj_X_smul (r : h.ideal) :
    h.proj ((X : Polynomial (PowerSeries ℂ)) • r) = a (h.proj r) := by
  show G (toCoord W (m + 1) (X * (r : Polynomial (PowerSeries ℂ)))) = _
  rw [toCoord_X_mul h.monic]
  exact h.apply_mulY _ r.2

/-- The projection kills `x` times the ideal. -/
theorem proj_C_X_smul (r : h.ideal) : h.proj (C (PowerSeries.X : PowerSeries ℂ) • r) = 0 := by
  show G (toCoord W (m + 1) (C PowerSeries.X * (r : Polynomial (PowerSeries ℂ)))) = 0
  rw [toCoord_C_X_mul]
  exact (h.apply_eq_zero_iff _ (h.mem.1 r.2)).2 ⟨_, r.2, rfl⟩

/-- The projection carries powers of `y` to powers of `a`. -/
theorem proj_pow_smul (k : ℕ) (r : h.ideal) :
    h.proj ((X : Polynomial (PowerSeries ℂ)) ^ k • r) = (a ^ k) (h.proj r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ' X, mul_smul, h.proj_X_smul, ih, pow_succ', Module.End.mul_apply]

/-- The frame kills exactly `x J + (W)`. -/
theorem proj_eq_zero_iff (r : h.ideal) :
    h.proj r = 0 ↔ ∃ (j : h.ideal) (z : Polynomial (PowerSeries ℂ)),
      r = C (PowerSeries.X : PowerSeries ℂ) • j + z • ⟨W, h.self_mem_ideal⟩ := by
  constructor
  · intro hr
    obtain ⟨u, hu, hur⟩ := (h.apply_eq_zero_iff _ r.2).1 hr
    obtain ⟨b, rfl⟩ := toCoord_surjective h.monic u
    rw [← toCoord_C_X_mul, toCoord_eq_iff h.monic] at hur
    obtain ⟨z, c, hzc⟩ := Ideal.mem_span_pair.1 hur
    have hxm : C (PowerSeries.X ^ m) ∈ h.ideal := (windowIdeal_spec h.monic h.mem).2.1
    refine ⟨⟨b, hu⟩ - c • ⟨C (PowerSeries.X ^ m), hxm⟩, -z, Subtype.ext ?_⟩
    show (r : Polynomial (PowerSeries ℂ)) =
      C PowerSeries.X * (b - c * C (PowerSeries.X ^ m)) + -z * W
    rw [pow_succ', map_mul] at hzc
    linear_combination hzc
  · rintro ⟨j, z, rfl⟩
    rw [map_add, h.proj_C_X_smul, zero_add]
    show G (toCoord W (m + 1) (z * W)) = 0
    rw [(toCoord_eq_zero_iff h.monic _).2 (Ideal.mul_mem_left _ _ self_mem_truncIdeal), map_zero]

/-- `y ^ n J` lies in `x J + (W)`. -/
theorem exists_pow_smul_eq (r : h.ideal) : ∃ (j : h.ideal) (z : Polynomial (PowerSeries ℂ)),
    (X : Polynomial (PowerSeries ℂ)) ^ W.natDegree • r =
      C (PowerSeries.X : PowerSeries ℂ) • j + z • ⟨W, h.self_mem_ideal⟩ := by
  obtain ⟨W', hW'⟩ := pow_sub_mem h.map_eq
  refine ⟨(-W') • r, (r : Polynomial (PowerSeries ℂ)), Subtype.ext ?_⟩
  show (X : Polynomial (PowerSeries ℂ)) ^ W.natDegree * (r : Polynomial (PowerSeries ℂ)) =
    C PowerSeries.X * (-W' * (r : Polynomial (PowerSeries ℂ))) +
      (r : Polynomial (PowerSeries ℂ)) * W
  linear_combination -(r : Polynomial (PowerSeries ℂ)) * hW'

include h in
/-- The operator is nilpotent of order `n`. -/
theorem pow_natDegree_eq_zero : a ^ W.natDegree = 0 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨r, rfl⟩ := h.proj_surjective c
  rw [LinearMap.zero_apply, ← h.proj_pow_smul, h.proj_eq_zero_iff]
  exact h.exists_pow_smul_eq r

/-- The union of the germ of the frame with the branch `x = y ^ N`. -/
def branch : Branch ℂ (Polynomial (PowerSeries ℂ)) :=
  deepBranch N h.monic h.map_eq hN

/-- The gluing map of a covector. -/
def gluingMap (θ : Dual ℂ (Fin W.natDegree → ℂ)) (t : ℕ) : h.ideal →ₗ[ℂ] PowerSeries ℂ :=
  covectorSeries a θ t ∘ₗ h.proj

/-- The gluing map of a frame on an element of the ideal. -/
theorem gluingMap_apply (r : h.ideal) :
    h.gluingMap θ t r = covectorSeries a θ t (h.proj r) :=
  rfl

/-- A covector restricting to `η` gives a gluing map. -/
theorem isGluing (hθ : θ ∘ₗ (a ^ t) = η) :
    IsGluing (h.branch hN) h.ideal h.self_mem_ideal t (h.gluingMap θ t) := by
  have ha := h.pow_natDegree_eq_zero
  refine ⟨fun r => ?_, fun u => ?_, ?_⟩
  · show ∀ u : h.ideal, PowerSeries.X ^ (W.natDegree + t) ∣
      h.gluingMap θ t (r • u) - branchRes N (by omega) r * h.gluingMap θ t u
    induction r using Polynomial.induction_on with
    | C c =>
      intro u
      obtain ⟨c', hc'⟩ : (PowerSeries.X : PowerSeries ℂ) ∣
          c - PowerSeries.C (PowerSeries.constantCoeff c) :=
        PowerSeries.X_dvd_iff.2 (by simp)
      rw [sub_eq_iff_eq_add] at hc'
      have e1 : C c • u = C (PowerSeries.X : PowerSeries ℂ) • (C c' • u) +
          PowerSeries.constantCoeff c • u := Subtype.ext (by
        show C c * (u : Polynomial (PowerSeries ℂ)) =
          C PowerSeries.X * (C c' * (u : Polynomial (PowerSeries ℂ))) +
          PowerSeries.constantCoeff c • (u : Polynomial (PowerSeries ℂ))
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ)
          (Polynomial (PowerSeries ℂ))]
        conv_lhs => rw [hc', map_add, map_mul, add_mul, mul_assoc]
        rfl)
      have e2 : h.gluingMap θ t (C c • u) =
          PowerSeries.constantCoeff c • h.gluingMap θ t u := by
        rw [e1, map_add, gluingMap_apply, h.proj_C_X_smul, map_zero, zero_add, map_smul]
      obtain ⟨v, hv⟩ := X_pow_dvd_covectorSeries ha θ t (h.proj u)
      have e3 : PowerSeries.expand N (show N ≠ 0 by omega) c =
          PowerSeries.X ^ N * PowerSeries.expand N (show N ≠ 0 by omega) c' +
            PowerSeries.C (PowerSeries.constantCoeff c) := by
        conv_lhs => rw [hc']
        rw [map_add, map_mul, PowerSeries.expand_X, PowerSeries.expand_C]
      rw [e2, branchRes_C, e3, PowerSeries.smul_eq_C_mul, add_mul, sub_add_cancel_right,
        gluingMap_apply, hv, dvd_neg]
      exact (pow_dvd_pow _ (show W.natDegree + t ≤ N + t by omega)).trans
        ⟨PowerSeries.expand N _ c' * v, by rw [pow_add]; ring⟩
    | add r s hr hs =>
      intro u
      convert dvd_add (hr u) (hs u) using 1
      simp [add_smul, map_add]
      ring
    | monomial k c ih =>
      intro u
      have e : (C c * X ^ (k + 1)) • u =
          (C c * X ^ k) • ((X : Polynomial (PowerSeries ℂ)) • u) := by
        rw [← mul_smul, mul_assoc, ← pow_succ]
      rw [e, pow_succ, ← mul_assoc, map_mul _ (C c * X ^ k), branchRes_X]
      convert dvd_add (ih ((X : Polynomial (PowerSeries ℂ)) • u))
        ((dvd_mul_left (PowerSeries.X ^ (W.natDegree + t))
          (PowerSeries.C (θ (h.proj u)))).mul_left
            (-(branchRes N (show N ≠ 0 by omega) (C c * X ^ k)))) using 1
      simp only [gluingMap_apply, h.proj_X_smul]
      linear_combination (branchRes N (show N ≠ 0 by omega) (C c * X ^ k)) *
        -(X_mul_covectorSeries ha θ t (h.proj u))
  · refine PowerSeries.X_pow_dvd_iff.2 fun s (hs : s < W.natDegree) => ?_
    show PowerSeries.coeff s (h.gluingMap θ t u -
      branchRes N (by omega) (u : Polynomial (PowerSeries ℂ))) = 0
    set k := W.natDegree - 1 - s with hk
    have hres : PowerSeries.coeff (W.natDegree - 1)
        (branchRes N (show N ≠ 0 by omega) (X ^ k * (u : Polynomial (PowerSeries ℂ)))) =
        PowerSeries.coeff s (branchRes N (by omega) (u : Polynomial (PowerSeries ℂ))) := by
      rw [map_mul, map_pow, branchRes_X, show W.natDegree - 1 = s + k by omega,
        PowerSeries.coeff_X_pow_mul]
    rw [coeff_branchRes_eq h.monic h.map_eq hN _ (by omega)] at hres
    rw [map_sub, gluingMap_apply, coeff_covectorSeries a θ t _ (by omega), ← hres,
      show W.natDegree + t - 1 - s = t + k by omega, pow_add, Module.End.mul_apply,
      ← LinearMap.comp_apply θ, hθ, ← h.proj_pow_smul, proj]
    refine sub_eq_zero.2
      ((h.apply_topCoeff _ ((X ^ k : Polynomial (PowerSeries ℂ)) • u).2).trans ?_)
    rw [topCoeff, dif_pos ⟨Nat.succ_pos m, by omega⟩, LinearMap.proj_apply, toCoord_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  · have e : h.proj ⟨W, h.self_mem_ideal⟩ = 0 :=
      (h.proj_eq_zero_iff _).2 ⟨0, 1, by simp⟩
    show _ ∣ h.gluingMap θ t ⟨W, h.self_mem_ideal⟩
    rw [gluingMap_apply, e, map_zero]
    exact dvd_zero _

include hN in
/-- A gluing map is, modulo `T ^ (n + t)`, that of a covector restricting to `η`. -/
theorem exists_covector {Φ : h.ideal →ₗ[ℂ] PowerSeries ℂ}
    (hΦ : IsGluing (h.branch hN) h.ideal h.self_mem_ideal t Φ) :
    ∃ θ : Dual ℂ (Fin W.natDegree → ℂ), θ ∘ₗ (a ^ t) = η ∧
      ∀ u, PowerSeries.X ^ (W.natDegree + t) ∣ Φ u - h.gluingMap θ t u := by
  obtain ⟨lift, hlift⟩ := h.proj.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 h.proj_surjective)
  have hl : ∀ c, h.proj (lift c) = c := LinearMap.congr_fun hlift
  let θ : Dual ℂ (Fin W.natDegree → ℂ) :=
    PowerSeries.coeff (W.natDegree + t - 1) ∘ₗ Φ ∘ₗ lift
  have hpow : ∀ (u : h.ideal) s, s < W.natDegree + t → PowerSeries.coeff s (Φ u) =
      θ ((a ^ (W.natDegree + t - 1 - s)) (h.proj u)) := fun u s hs => by
    set k := W.natDegree + t - 1 - s with hk
    obtain ⟨j, z, e⟩ := (h.proj_eq_zero_iff
      ((X : Polynomial (PowerSeries ℂ)) ^ k • u +
        (-1 : ℂ) • lift ((a ^ k) (h.proj u)))).1 (by
        rw [map_add, h.proj_pow_smul, map_smul, hl, neg_one_smul, add_neg_cancel])
    have h1 : PowerSeries.X ^ (W.natDegree + t) ∣
        Φ ((X : Polynomial (PowerSeries ℂ)) ^ k • u) - Φ (lift ((a ^ k) (h.proj u))) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ (Φ (lift _)), ← map_smul, ← map_add, e, map_add]
      exact dvd_add (hΦ.dvd_apply_smul_x hN h.exists_pow_smul_eq j) (hΦ.mul_germ_dvd z)
    have h2 : PowerSeries.X ^ (W.natDegree + t) ∣
        Φ ((X : Polynomial (PowerSeries ℂ)) ^ k • u) - PowerSeries.X ^ k * Φ u := by
      have h3 := hΦ.smul_sub_dvd ((X : Polynomial (PowerSeries ℂ)) ^ k) u
      rwa [show (h.branch hN).res ((X : Polynomial (PowerSeries ℂ)) ^ k) =
        PowerSeries.X ^ k by rw [map_pow]; exact congrArg (· ^ k) branchRes_X] at h3
    have h4 := PowerSeries.X_pow_dvd_iff.1 (dvd_sub h1 h2) (W.natDegree + t - 1) (by omega)
    rw [sub_sub_sub_cancel_left, map_sub, show W.natDegree + t - 1 = s + k by omega,
      PowerSeries.coeff_X_pow_mul, sub_eq_zero] at h4
    rw [h4, show s + k = W.natDegree + t - 1 by omega]
    rfl
  refine ⟨θ, LinearMap.ext fun c => ?_, fun u => PowerSeries.X_pow_dvd_iff.2 fun s hs => ?_⟩
  · rcases Nat.eq_zero_or_pos W.natDegree with hn | hn
    · have hc : c = 0 := funext fun i => absurd i.isLt (by omega)
      simp [hc]
    · obtain ⟨u, rfl⟩ := h.proj_surjective c
      have h1 := hpow u (W.natDegree - 1) (by omega)
      rw [show W.natDegree + t - 1 - (W.natDegree - 1) = t by omega] at h1
      have h2 := PowerSeries.X_pow_dvd_iff.1 (hΦ.sub_res_dvd u) (W.natDegree - 1)
        (show W.natDegree - 1 < W.natDegree by omega)
      rw [map_sub, sub_eq_zero] at h2
      rw [LinearMap.comp_apply, ← h1, h2]
      show PowerSeries.coeff (W.natDegree - 1)
        (branchRes N (by omega) (u : Polynomial (PowerSeries ℂ))) = _
      rw [coeff_branchRes_eq h.monic h.map_eq hN _ (by omega), proj]
      refine Eq.trans ?_ (h.apply_topCoeff _ u.2).symm
      rw [topCoeff, dif_pos ⟨Nat.succ_pos m, hn⟩, LinearMap.proj_apply, toCoord_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [map_sub, gluingMap_apply, coeff_covectorSeries a θ t _ hs, hpow u s hs, sub_self]

/-- The covector is determined by the gluing map modulo `T ^ (n + t)`. -/
theorem covector_unique {θ' : Dual ℂ (Fin W.natDegree → ℂ)}
    (e : ∀ u, PowerSeries.X ^ (W.natDegree + t) ∣ h.gluingMap θ t u - h.gluingMap θ' t u) :
    θ = θ' := LinearMap.ext fun c => by
  rcases Nat.eq_zero_or_pos (W.natDegree + t) with hn | hn
  · have hc : c = 0 := funext fun i => absurd i.isLt (by omega)
    simp [hc]
  · obtain ⟨u, rfl⟩ := h.proj_surjective c
    have h1 := PowerSeries.X_pow_dvd_iff.1 (e u) (W.natDegree + t - 1) (by omega)
    rw [map_sub, sub_eq_zero, gluingMap_apply, gluingMap_apply,
      coeff_covectorSeries a θ t _ (by omega), coeff_covectorSeries a θ' t _ (by omega),
      Nat.sub_self, pow_zero, Module.End.one_apply] at h1
    exact h1

end IsFrame

end SkeinStructure.PlaneCurve.Gluing
