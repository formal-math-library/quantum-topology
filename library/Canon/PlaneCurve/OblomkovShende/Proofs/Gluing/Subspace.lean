/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.Frames

/-!
# Glued ideals in the window

The glued ideal of a frame and a covector, in the window of `W (y ^ N - x)`, is cut out by linear
equations: its reduction modulo `W` lies in the subspace of `J`, and the low coefficients of its
restriction to the branch are those of the series of the covector.  Every ideal of colength `l` of
the union arises so, from exactly one `J`, order `t` and covector.

## Main definitions

* `SkeinStructure.PlaneCurve.Gluing.windowRed`: reduction modulo `W` in the windows.
* `SkeinStructure.PlaneCurve.Gluing.gluedSubspace`: the glued ideal in the window.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.IsFrame.gluedSubspace_mem`.
* `SkeinStructure.PlaneCurve.Gluing.exists_gluedSubspace_eq`.
* `SkeinStructure.PlaneCurve.Gluing.IsFrame.covector_eq_of_gluedSubspace_eq`,
  `SkeinStructure.PlaneCurve.Gluing.IsFrame.order_eq_of_gluedSubspace_eq`.
-/

open Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

/-- The restriction to the branch of a window vector, below `T ^ d`. -/
def branchLow (f : Polynomial (PowerSeries ℂ)) (N l d : ℕ) (hN : N ≠ 0) :
    (Fin (l + 1) × Fin f.natDegree → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  LinearMap.pi fun s =>
    PowerSeries.coeff (s : ℕ) ∘ₗ (branchRes N hN).toLinearMap ∘ₗ ofCoord f (l + 1)

variable (W : Polynomial (PowerSeries ℂ)) (N : ℕ)

/-- Reduction modulo `W` from the window of the union. -/
def windowRed (l m : ℕ) :
    (Fin (l + 1) × Fin (W * branchEq N).natDegree → ℂ) →ₗ[ℂ]
      (Fin (m + 1) × Fin W.natDegree → ℂ) :=
  toCoord W (m + 1) ∘ₗ ofCoord (W * branchEq N) (l + 1)

/-- The glued ideal in the window of the union. -/
def gluedSubspace (hN : N ≠ 0) (l : ℕ) {m : ℕ}
    (M : Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ))
    (G : (Fin (m + 1) × Fin W.natDegree → ℂ) →ₗ[ℂ] (Fin W.natDegree → ℂ))
    (a : End ℂ (Fin W.natDegree → ℂ)) (t : ℕ) (θ : Dual ℂ (Fin W.natDegree → ℂ)) :
    Submodule ℂ (Fin (l + 1) × Fin (W * branchEq N).natDegree → ℂ) :=
  M.comap (windowRed W N l m) ⊓
    LinearMap.ker (branchLow (W * branchEq N) N l (W.natDegree + t) hN -
      (LinearMap.pi fun s : Fin (W.natDegree + t) => PowerSeries.coeff (s : ℕ)) ∘ₗ
        covectorSeries a θ t ∘ₗ G ∘ₗ windowRed W N l m)

variable {W} {N}

/-- The product with the branch is monic. -/
theorem monic_union (hW : W.Monic) (hN : N ≠ 0) : (W * branchEq N).Monic :=
  hW.mul (monic_branchEq hN)

/-- Reduction commutes with the coordinates. -/
theorem windowRed_toCoord (hW : W.Monic) (hN : N ≠ 0) {l m : ℕ} (hml : m ≤ l)
    (r : Polynomial (PowerSeries ℂ)) :
    windowRed W N l m (toCoord (W * branchEq N) (l + 1) r) = toCoord W (m + 1) r := by
  refine (toCoord_eq_iff hW _ _).2 ?_
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1
    ((toCoord_eq_iff (monic_union hW hN) _ _).1
      (toCoord_ofCoord (monic_union hW hN) (toCoord (W * branchEq N) (l + 1) r)))
  rw [← huv]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ self_mem_truncIdeal)) ?_
  rw [show l + 1 = (m + 1) + (l - m) by omega, pow_add, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ C_X_pow_mem_truncIdeal)

namespace IsFrame

variable {m t l : ℕ} {M : Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ)}
  {G : (Fin (m + 1) × Fin W.natDegree → ℂ) →ₗ[ℂ] (Fin W.natDegree → ℂ)}
  {a : End ℂ (Fin W.natDegree → ℂ)} {η θ : Dual ℂ (Fin W.natDegree → ℂ)}
  (h : IsFrame W M G a η) (hN : W.natDegree < N) (hθ : θ ∘ₗ (a ^ t) = η) (hl : m + t = l)

include h in
/-- The ideal of a frame has finite colength. -/
theorem finite_quotient_ideal :
    Module.Finite ℂ (Polynomial (PowerSeries ℂ) ⧸ h.ideal) ∧
      finrank ℂ (Polynomial (PowerSeries ℂ) ⧸ h.ideal) = m :=
  (windowIdeal_spec h.monic h.mem).2.2

include hl in
/-- The glued ideal of a covector has colength `l` and contains the union and `x ^ (l + 1)`. -/
theorem glued_spec :
    W * branchEq N ∈ glued (h.isGluing hN hθ) ∧
    C (PowerSeries.X ^ (l + 1)) ∈ glued (h.isGluing hN hθ) ∧
    Module.Finite ℂ (Polynomial (PowerSeries ℂ) ⧸ glued (h.isGluing hN hθ)) ∧
      finrank ℂ (Polynomial (PowerSeries ℂ) ⧸ glued (h.isGluing hN hθ)) = m + t := by
  have := h.finite_quotient_ideal.1
  obtain ⟨hfin, hrank⟩ := finrank_quotient_glued (h.isGluing hN hθ)
  rw [h.finite_quotient_ideal.2] at hrank
  exact ⟨union_mem_glued _, X_pow_mem_of_finrank_quotient_le (l := l + 1) (by omega), hfin, hrank⟩

include hl in
/-- The window of the glued ideal is the glued subspace. -/
theorem toCoord_mem_gluedSubspace_iff (r : Polynomial (PowerSeries ℂ)) :
    toCoord (W * branchEq N) (l + 1) r ∈ gluedSubspace W N (by omega) l M G a t θ ↔
      r ∈ glued (h.isGluing hN hθ) := by
  have hf := monic_union h.monic (show N ≠ 0 by omega)
  set v := toCoord (W * branchEq N) (l + 1) r with hv
  set r' := ofCoord (W * branchEq N) (l + 1) v with hr'
  have hdiff : r' - r ∈ glued (h.isGluing hN hθ) := by
    obtain ⟨u, w, e⟩ := Ideal.mem_span_pair.1 ((toCoord_eq_iff hf r' r).1 (toCoord_ofCoord hf v))
    rw [← e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (h.glued_spec hN hθ hl).1)
      (Ideal.mul_mem_left _ _ (h.glued_spec hN hθ hl).2.1)
  rw [show (r ∈ glued (h.isGluing hN hθ)) ↔ r' ∈ glued (h.isGluing hN hθ) by
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · simpa using Ideal.add_mem _ hr hdiff
    · simpa using Ideal.sub_mem _ hr hdiff]
  have hJ : r' ∈ h.ideal ↔ windowRed W N l m v ∈ M := Iff.rfl
  rw [gluedSubspace, Submodule.mem_inf, Submodule.mem_comap, ← hJ, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero]
  refine ⟨fun ⟨hr, he⟩ => ?_, fun hr => ?_⟩
  · lift r' to h.ideal using hr with r'' hr''
    refine (mem_glued (h.isGluing hN hθ) (a := r'')).2 ?_
    refine PowerSeries.X_pow_dvd_iff.2 fun s hs => ?_
    rw [map_sub, sub_eq_zero]
    have e := congrFun he ⟨s, hs⟩
    simp only [branchLow, LinearMap.pi_apply, LinearMap.comp_apply, ← hr'] at e
    refine e.trans ?_
    show _ = PowerSeries.coeff s
      (covectorSeries a θ t (G (toCoord W (m + 1) (r'' : Polynomial (PowerSeries ℂ)))))
    rw [hr'']
    rfl
  · have hr0 : r' ∈ h.ideal := glued_le _ hr
    refine ⟨hr0, funext fun s => ?_⟩
    have hdvd := PowerSeries.X_pow_dvd_iff.1
      ((mem_glued (h.isGluing hN hθ) (a := ⟨r', hr0⟩)).1 hr) s s.isLt
    rw [map_sub, sub_eq_zero] at hdvd
    exact hdvd

include h hN hθ hl in
/-- The glued subspace is an ideal of colength `l`. -/
theorem gluedSubspace_mem :
    gluedSubspace W N (by omega) l M G a t θ ∈ idealSubspaces (W * branchEq N) l := by
  have hf := monic_union h.monic (show N ≠ 0 by omega)
  obtain ⟨hu, -, hfin, hrank⟩ := h.glued_spec hN hθ hl
  obtain ⟨M', hM', e⟩ := exists_windowIdeal_eq hf hu (hrank.trans hl)
  convert hM' using 1
  ext v
  obtain ⟨r, rfl⟩ := toCoord_surjective hf v
  rw [h.toCoord_mem_gluedSubspace_iff hN hθ hl, ← e, mem_windowIdeal]

include h hN hθ hl in
/-- Reduction modulo `W` carries the glued subspace onto the subspace of `J`. -/
theorem map_windowRed_gluedSubspace :
    (gluedSubspace W N (by omega) l M G a t θ).map (windowRed W N l m) = M := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact hu.1
  · obtain ⟨r, rfl⟩ := toCoord_surjective h.monic v
    obtain ⟨z, hz⟩ := exists_sub_germ_mem_glued (h.isGluing hN hθ) ⟨r, hv⟩
    refine ⟨_, (h.toCoord_mem_gluedSubspace_iff hN hθ hl _).2 hz, ?_⟩
    rw [windowRed_toCoord h.monic (by omega) (by omega), toCoord_eq_iff h.monic]
    change r - W * z - r ∈ truncIdeal W (m + 1)
    rw [sub_sub_cancel_left]
    exact neg_mem (Ideal.mul_mem_right _ _ self_mem_truncIdeal)

/-- The covector is read off the glued subspace. -/
theorem covector_apply_of_mem (hn : 0 < W.natDegree + t)
    {u : Fin (l + 1) × Fin (W * branchEq N).natDegree → ℂ}
    (hu : u ∈ gluedSubspace W N (by omega : N ≠ 0) l M G a t θ) :
    θ (G (windowRed W N l m u)) =
      branchLow (W * branchEq N) N l (W.natDegree + t) (by omega) u
        ⟨W.natDegree + t - 1, by omega⟩ := by
  have e := congrFun (sub_eq_zero.1 (LinearMap.mem_ker.1 hu.2)) ⟨W.natDegree + t - 1, by omega⟩
  rw [e]
  simp [coeff_covectorSeries a θ t _ (show W.natDegree + t - 1 < W.natDegree + t by omega)]

include h hN hθ hl in
/-- The covector is determined by the glued subspace. -/
theorem covector_eq_of_gluedSubspace_eq {θ' : Dual ℂ (Fin W.natDegree → ℂ)}
    (hθ' : θ' ∘ₗ (a ^ t) = η)
    (e : gluedSubspace W N (by omega) l M G a t θ = gluedSubspace W N (by omega) l M G a t θ') :
    θ = θ' := by
  refine h.covector_unique ((glued_eq_iff (h.isGluing hN hθ) (h.isGluing hN hθ')).1 ?_)
  ext r
  rw [← h.toCoord_mem_gluedSubspace_iff hN hθ hl, ← h.toCoord_mem_gluedSubspace_iff hN hθ' hl, e]

include h hN hθ hl in
/-- The order on the branch is determined by the glued subspace. -/
theorem order_eq_of_gluedSubspace_eq {m' t' : ℕ}
    {M' : Submodule ℂ (Fin (m' + 1) × Fin W.natDegree → ℂ)}
    {G' : (Fin (m' + 1) × Fin W.natDegree → ℂ) →ₗ[ℂ] (Fin W.natDegree → ℂ)}
    {a' : End ℂ (Fin W.natDegree → ℂ)} {η' θ' : Dual ℂ (Fin W.natDegree → ℂ)}
    (h' : IsFrame W M' G' a' η') (hθ' : θ' ∘ₗ (a' ^ t') = η') (hl' : m' + t' = l)
    (e : gluedSubspace W N (by omega) l M G a t θ = gluedSubspace W N (by omega) l M' G' a' t' θ') :
    t = t' := by
  have key : ∀ z, PowerSeries.X ^ t ∣ (h.branch hN).res z ↔
      PowerSeries.X ^ t' ∣ (h'.branch hN).res z := fun z => by
    rw [← germ_mul_mem_glued_iff (h.isGluing hN hθ), ← germ_mul_mem_glued_iff (h'.isGluing hN hθ')]
    change W * z ∈ glued _ ↔ W * z ∈ glued _
    rw [← h.toCoord_mem_gluedSubspace_iff hN hθ hl, ← h'.toCoord_mem_gluedSubspace_iff hN hθ' hl',
      e]
  have hres : ∀ k, (h.branch hN).res (X ^ k) = PowerSeries.X ^ k := fun k => by
    rw [map_pow]
    exact congrArg (· ^ k) branchRes_X
  have h1 := (key (X ^ t')).2 (by rw [show (h'.branch hN).res (X ^ t') = _ from hres t'])
  have h2 := (key (X ^ t)).1 (by rw [hres])
  rw [hres] at h1
  rw [show (h'.branch hN).res (X ^ t) = _ from hres t] at h2
  have hX : ∀ {i j : ℕ}, (PowerSeries.X : PowerSeries ℂ) ^ i ∣ PowerSeries.X ^ j → i ≤ j :=
    (pow_dvd_pow_iff PowerSeries.X_ne_zero PowerSeries.X_irreducible.not_isUnit).1
  exact le_antisymm (hX h1) (hX h2)

end IsFrame

/-- Every ideal of colength `l` of the union is glued from a `J` of colength `m` and an order `t`
with `m + t = l`, by a covector in each frame of `J`. -/
theorem exists_gluedSubspace_eq (hW : W.Monic)
    (hW0 : W.map PowerSeries.constantCoeff = X ^ W.natDegree) (hN : W.natDegree < N) {l : ℕ}
    {U : Submodule ℂ (Fin (l + 1) × Fin (W * branchEq N).natDegree → ℂ)}
    (hU : U ∈ idealSubspaces (W * branchEq N) l) :
    ∃ (m t : ℕ) (M : Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ)),
      m + t = l ∧ M ∈ idealSubspaces W m ∧
      ∀ G a η, IsFrame W M G a η → ∃ θ : Dual ℂ (Fin W.natDegree → ℂ),
        θ ∘ₗ (a ^ t) = η ∧ U = gluedSubspace W N (by omega) l M G a t θ := by
  have hf := monic_union hW (show N ≠ 0 by omega)
  obtain ⟨hu, hxl, hfin, hrank⟩ := windowIdeal_spec hf hU
  set I := windowIdeal hf hU.1 hU.2.1 with hI
  let B := deepBranch N hW hW0 hN
  let Q : Ideal (Polynomial (PowerSeries ℂ)) :=
    Submodule.comap (LinearMap.mulLeft (Polynomial (PowerSeries ℂ)) W) I
  have hQ : ∀ z, z ∈ Q ↔ W * z ∈ I := fun _ => Iff.rfl
  have hbQ : branchEq N ∈ Q := hu
  have hne : Ideal.map B.res.toRingHom Q ≠ ⊥ := fun h0 => by
    have hx : B.res (C (PowerSeries.X ^ l)) ∈ Ideal.map B.res.toRingHom Q :=
      Ideal.mem_map_of_mem _ ((hQ _).2 (I.mul_mem_left W hxl))
    rw [h0, Ideal.mem_bot, map_pow C, map_pow] at hx
    exact pow_ne_zero _ (pow_ne_zero N PowerSeries.X_ne_zero)
      ((congrArg (· ^ l) (branchRes_C_X (hN := show N ≠ 0 by omega))).symm.trans hx)
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne
    (PowerSeries.X_irreducible (R := ℂ))
  have hcolon : ∀ z, B.p * z ∈ I ↔ PowerSeries.X ^ t ∣ B.res z := fun z => by
    rw [← Ideal.mem_span_singleton, ← ht]
    refine ⟨fun hz => Ideal.mem_map_of_mem _ ((hQ z).2 hz), fun hz => (hQ z).1 ?_⟩
    obtain ⟨c, hc, e⟩ := (Ideal.mem_map_iff_of_surjective _ B.res_surjective).1 hz
    obtain ⟨d, hd⟩ := (B.res_eq_zero (z - c)).1 (by rw [map_sub]; exact sub_eq_zero.2 e.symm)
    rw [eq_add_of_sub_eq' hd]
    exact Q.add_mem hc (Q.mul_mem_right _ hbQ)
  set J := I ⊔ Ideal.span {W} with hJ
  have hWJ : W ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self W)
  have hJfin : Module.Finite ℂ (Polynomial (PowerSeries ℂ) ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℂ (le_sup_left : I ≤ J)).toLinearMap
      (Ideal.Quotient.factor_surjective le_sup_left)
  obtain ⟨m, hm⟩ : ∃ m, finrank ℂ (Polynomial (PowerSeries ℂ) ⧸ J) = m := ⟨_, rfl⟩
  obtain ⟨M, hM, hMJ⟩ := exists_windowIdeal_eq hW hWJ hm
  obtain ⟨Φ₀, hΦ₀, hg₀⟩ := exists_isGluing (B := B) (J := J) (hp := hWJ) (t' := t) hJ.symm hcolon
  have hsum := (finrank_quotient_glued hΦ₀).2
  rw [hg₀, hrank, hm] at hsum
  refine ⟨m, t, M, hsum.symm, hM, fun G a η h => ?_⟩
  have hid : h.ideal = J := hMJ
  obtain ⟨Φ, hΦ, hg⟩ := exists_isGluing (B := h.branch hN) (J := h.ideal)
    (hp := h.self_mem_ideal) (t' := t) (by rw [hid]; exact hJ.symm) hcolon
  obtain ⟨θ, hθ, hθΦ⟩ := h.exists_covector hN hΦ
  refine ⟨θ, hθ, Submodule.ext fun v => ?_⟩
  obtain ⟨r, rfl⟩ := toCoord_surjective hf v
  rw [h.toCoord_mem_gluedSubspace_iff hN hθ hsum.symm, ← (glued_eq_iff hΦ (h.isGluing hN hθ)).2 hθΦ,
    hg, hI, mem_windowIdeal]

end SkeinStructure.PlaneCurve.Gluing

end
