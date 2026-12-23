/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.BlockProd
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.Subspace

/-!
# The Jordan type of a glued ideal

For `2 n ≤ N` a glued ideal `I` of a frame `(a, η)` and a covector `θ` has `I / x I`, with the
action of `y`, isomorphic to `ℂⁿ × ℂᴺ` with `(c, h) ↦ (a c, θ c e₀ + T h)`: it does not depend on
the germ beyond the frame.

## Main definitions

* `SkeinStructure.PlaneCurve.Gluing.extensionOp`: this operator.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.IsFrame.idealValue_gluedSubspace`.
-/

open Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

variable {n : ℕ}

/-- The operator `(c, h) ↦ (a c, θ c e₀ + T h)`. -/
def extensionOp (a : End ℂ (Fin n → ℂ)) (θ : Dual ℂ (Fin n → ℂ)) (N : ℕ) :
    End ℂ ((Fin n → ℂ) × (Fin N → ℂ)) :=
  (a ∘ₗ LinearMap.fst ℂ (Fin n → ℂ) (Fin N → ℂ)).prod
    (LinearMap.pi fun s => if h : 0 < (s : ℕ) then
      LinearMap.proj (⟨s - 1, by have := s.isLt; omega⟩ : Fin N) ∘ₗ
        LinearMap.snd ℂ (Fin n → ℂ) (Fin N → ℂ)
    else θ ∘ₗ LinearMap.fst ℂ (Fin n → ℂ) (Fin N → ℂ))

/-- A vector as a series below `T ^ N`. -/
def finSeries (N : ℕ) : (Fin N → ℂ) →ₗ[ℂ] PowerSeries ℂ where
  toFun h := PowerSeries.mk fun s => if hs : s < N then h ⟨s, hs⟩ else 0
  map_add' h h' := by ext s; by_cases hs : s < N <;> simp [hs]
  map_smul' c h := by ext s; by_cases hs : s < N <;> simp [hs]

/-- The second component of `extensionOp` is `θ c + T h` below `T ^ N`. -/
theorem X_pow_dvd_finSeries_extensionOp (a : End ℂ (Fin n → ℂ)) (θ : Dual ℂ (Fin n → ℂ)) (N : ℕ)
    (c : Fin n → ℂ) (h : Fin N → ℂ) :
    PowerSeries.X ^ N ∣ finSeries N (extensionOp a θ N (c, h)).2 -
      (PowerSeries.C (θ c) + PowerSeries.X * finSeries N h) :=
  PowerSeries.X_pow_dvd_iff.2 fun s hs => by
    rcases s with _ | s
    · simp [finSeries, extensionOp, hs]
    · simp [finSeries, extensionOp, hs, PowerSeries.coeff_succ_X_mul,
        show s < N by omega]

variable {W : Polynomial (PowerSeries ℂ)} {N m t l : ℕ}
  {M : Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ)}
  {G : (Fin (m + 1) × Fin W.natDegree → ℂ) →ₗ[ℂ] (Fin W.natDegree → ℂ)}
  {a : End ℂ (Fin W.natDegree → ℂ)} {η θ : Dual ℂ (Fin W.natDegree → ℂ)}

namespace IsFrame

variable (h : IsFrame W M G a η) (hN : 2 * W.natDegree < N) (hθ : θ ∘ₗ (a ^ t) = η)
  (hl : m + t = l)

include h hN hθ hl in
/-- The value of a function of the Jordan type on a glued ideal. -/
theorem idealValue_gluedSubspace {A : Type*} [CommMonoid A] [Zero A] (g : ℕ → A) :
    idealValue (fun _ b _ => blockProd g b) (W * branchEq N) (l + 1)
      (gluedSubspace W N (by omega) l M G a t θ) = blockProd g (extensionOp a θ N) := by
  have hN' : W.natDegree < N := by omega
  have hf := monic_union h.monic (show N ≠ 0 by omega)
  set f := W * branchEq N with hfdef
  set U := gluedSubspace W N (by omega : N ≠ 0) l M G a t θ with hUdef
  have hU : U ∈ idealSubspaces f l := h.gluedSubspace_mem hN' hθ hl
  have h₁ : (∀ v ∈ U, mulY f (l + 1) f.natDegree v ∈ U) ∧
      shifted (l + 1) f.natDegree U ≤
        LinearMap.ker ((topCoeff (l + 1) f.natDegree).comp U.subtype) :=
    ⟨fun _ hv => hU.2.1 hv, shifted_le_ker_topCoeff U⟩
  have h₂ := shifted_le_comap_mulY hf h₁.1
  rw [idealValue, dif_pos h₁, dif_pos h₂]
  set I := glued (h.isGluing hN' hθ) with hIdef
  have hmem : ∀ r : Polynomial (PowerSeries ℂ), toCoord f (l + 1) r ∈ U ↔ r ∈ I :=
    h.toCoord_mem_gluedSubspace_iff hN' hθ hl
  -- the quotient of the window as a quotient of the ideal
  let σ : I →ₗ[ℂ] U ⧸ shifted (l + 1) f.natDegree U := (shifted (l + 1) f.natDegree U).mkQ ∘ₗ
    (toCoord f (l + 1) ∘ₗ I.subtype.restrictScalars ℂ).codRestrict U fun r => (hmem _).2 r.2
  have hσ : Function.Surjective σ := fun q => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨r, rfl⟩ := toCoord_surjective hf v
    exact ⟨⟨r, (hmem r).1 hv⟩, rfl⟩
  have hσy : ∀ r : I, σ ((X : Polynomial (PowerSeries ℂ)) • r) =
      Submodule.mapQ _ _ ((mulY f (l + 1) f.natDegree).restrict h₁.1) h₂ (σ r) := fun r =>
    congrArg (shifted (l + 1) f.natDegree U).mkQ (Subtype.ext (toCoord_X_mul hf _))
  have hxl : C (PowerSeries.X ^ l) ∈ I :=
    have := (h.glued_spec hN' hθ hl).2.2.1
    X_pow_mem_of_finrank_quotient_le ((h.glued_spec hN' hθ hl).2.2.2.trans hl).le
  obtain ⟨Θ, hΘker, hΘy, hΘrange⟩ := exists_coordinates (h.isGluing hN' hθ) hN'
    (show 2 * W.natDegree ≤ N by omega) h.exists_pow_smul_eq h.proj h.proj_surjective
    h.proj_eq_zero_iff a h.proj_X_smul (covectorSeries a θ t)
    (fun u => by rw [gluingMap_apply, sub_self]; exact dvd_zero _)
  have hker : LinearMap.ker σ = LinearMap.ker Θ := by
    ext r
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hΘker]
    change Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, shifted, Submodule.mem_comap]
    constructor
    · rintro ⟨v, hv, e⟩
      obtain ⟨s, rfl⟩ := toCoord_surjective hf v
      change mulX (l + 1) f.natDegree (toCoord f (l + 1) s) =
        toCoord f (l + 1) (r : Polynomial (PowerSeries ℂ)) at e
      rw [← toCoord_C_X_mul, toCoord_eq_iff hf] at e
      obtain ⟨u, w, e⟩ := Ideal.mem_span_pair.1 e
      rw [pow_succ', map_mul] at e
      refine Submodule.mem_sup.2 ⟨C PowerSeries.X * (s - w * C (PowerSeries.X ^ l)),
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
          (I.sub_mem ((hmem s).1 hv) (I.mul_mem_left _ hxl)),
        -u * f, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f), ?_⟩
      linear_combination -e
    · intro hr
      obtain ⟨c, hc, d, hd, e⟩ := Submodule.mem_sup.1 hr
      obtain ⟨s, hs, rfl⟩ := Ideal.mem_span_singleton_mul.1 hc
      refine ⟨toCoord f (l + 1) s, (hmem s).2 hs, ?_⟩
      change _ = toCoord f (l + 1) (r : Polynomial (PowerSeries ℂ))
      rw [← toCoord_C_X_mul, toCoord_eq_iff hf, ← e]
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.1 hd
      change C PowerSeries.X * s - (C PowerSeries.X * s + f * u) ∈ _
      rw [sub_add_cancel_left]
      exact neg_mem (Ideal.mul_mem_right _ _ self_mem_truncIdeal)
  -- the model maps bijectively onto the range of `Θ`
  have ha := h.pow_natDegree_eq_zero
  let ι : (Fin W.natDegree → ℂ) × (Fin N → ℂ) →ₗ[ℂ] (Fin W.natDegree → ℂ) ×
      (PowerSeries ℂ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ (N + (W.natDegree + t))}) :=
    (LinearMap.fst ℂ _ _).prod ((Ideal.Quotient.mkₐ ℂ _).toLinearMap ∘ₗ
      (covectorSeries a θ t ∘ₗ LinearMap.fst ℂ _ _ +
        LinearMap.mulLeft ℂ (PowerSeries.X ^ (W.natDegree + t)) ∘ₗ finSeries N ∘ₗ
          LinearMap.snd ℂ _ _))
  have hι : ∀ c k, ι (c, k) = (c, Ideal.Quotient.mk _
      (covectorSeries a θ t c + PowerSeries.X ^ (W.natDegree + t) * finSeries N k)) :=
    fun _ _ => rfl
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, k⟩ h0
    rw [hι, Prod.mk_eq_zero] at h0
    obtain ⟨rfl, h0⟩ := h0
    rw [map_zero, zero_add, Ideal.Quotient.eq_zero_iff_dvd, add_comm N, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero _ PowerSeries.X_ne_zero)] at h0
    refine Prod.ext rfl (funext fun s => ?_)
    simpa [finSeries] using PowerSeries.X_pow_dvd_iff.1 h0 s s.isLt
  have hrange : LinearMap.range ι = LinearMap.range Θ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨c, k⟩, rfl⟩
      rw [hι]
      exact (hΘrange c _).2 (by
        rw [add_sub_cancel_left]
        exact dvd_mul_right _ _)
    · rintro ⟨c, q⟩ hq
      obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨r, hr⟩ : PowerSeries.X ^ (W.natDegree + t) ∣ g' - covectorSeries a θ t c :=
        (hΘrange c g').1 hq
      refine ⟨(c, fun s => PowerSeries.coeff (s : ℕ) r), ?_⟩
      rw [hι]
      refine Prod.ext rfl (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.2
        (Ideal.mem_span_singleton.2 ?_))
      rw [eq_add_of_sub_eq' hr, add_sub_add_left_eq_sub, ← mul_sub, add_comm N, pow_add]
      refine mul_dvd_mul_left _ (PowerSeries.X_pow_dvd_iff.2 fun s hs => ?_)
      simp [finSeries, hs]
  have hιy : ∀ c k, ι (extensionOp a θ N (c, k)) =
      (a c, Ideal.Quotient.mk _ PowerSeries.X * (ι (c, k)).2) := fun c k => by
    rw [← Prod.mk.eta (p := extensionOp a θ N (c, k)), hι, hι]
    refine Prod.ext rfl ?_
    change _ = Ideal.Quotient.mk _ PowerSeries.X * Ideal.Quotient.mk _ _
    rw [← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
    obtain ⟨r, hr⟩ := X_pow_dvd_finSeries_extensionOp a θ N c k
    refine ⟨r, ?_⟩
    rw [pow_add]
    have := X_mul_covectorSeries ha θ t c
    change covectorSeries a θ t (a c) + _ - _ = _
    linear_combination PowerSeries.X ^ (W.natDegree + t) * hr - this
  let κ : (Fin W.natDegree → ℂ) × (Fin N → ℂ) →ₗ[ℂ] LinearMap.range Θ :=
    LinearMap.codRestrict (LinearMap.range Θ) ι fun v => hrange.le ⟨v, rfl⟩
  have hκ : Function.Bijective κ :=
    ⟨fun v w hvw => hinj (congrArg Subtype.val hvw), fun ⟨q, hq⟩ => by
      obtain ⟨v, rfl⟩ := hrange.ge hq
      exact ⟨v, Subtype.ext rfl⟩⟩
  let e : (U ⧸ shifted (l + 1) f.natDegree U) ≃ₗ[ℂ] (Fin W.natDegree → ℂ) × (Fin N → ℂ) :=
    (σ.quotKerEquivOfSurjective hσ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
      Θ.quotKerEquivRange ≪≫ₗ (LinearEquiv.ofBijective κ hκ).symm
  have he : ∀ r, ι (e (σ r)) = Θ r := fun r => by
    have e1 : (σ.quotKerEquivOfSurjective hσ).symm (σ r) = Submodule.Quotient.mk r :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    simp only [e, LinearEquiv.trans_apply, e1, Submodule.quotEquivOfEq_mk]
    exact congrArg Subtype.val ((LinearEquiv.ofBijective κ hκ).apply_symm_apply _)
  have hconj : ∀ v : U ⧸ shifted (l + 1) f.natDegree U,
      (Module.finBasis ℂ _).equivFun
          (Submodule.mapQ _ _ ((mulY f (l + 1) f.natDegree).restrict h₁.1) h₂ v) =
        ((Module.finBasis ℂ _).equivFun.toLinearMap ∘ₗ
          Submodule.mapQ _ _ ((mulY f (l + 1) f.natDegree).restrict h₁.1) h₂ ∘ₗ
            (Module.finBasis ℂ _).equivFun.symm.toLinearMap)
          ((Module.finBasis ℂ (U ⧸ shifted (l + 1) f.natDegree U)).equivFun v) := fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact congrArg (fun z => (Module.finBasis ℂ _).equivFun
      (Submodule.mapQ _ _ ((mulY f (l + 1) f.natDegree).restrict h₁.1) h₂ z))
      ((Module.finBasis ℂ _).equivFun.symm_apply_apply v).symm
  refine (blockProd_of_linearEquiv g (Module.finBasis ℂ _).equivFun hconj).trans
    (blockProd_of_linearEquiv g e fun q => ?_).symm
  obtain ⟨r, rfl⟩ := hσ q
  refine hinj ?_
  rw [← hσy, he]
  refine (hΘy r).trans ?_
  rw [← he r, ← Prod.mk.eta (p := e (σ r)), hιy]
  rfl

end IsFrame

end SkeinStructure.PlaneCurve.Gluing

end
