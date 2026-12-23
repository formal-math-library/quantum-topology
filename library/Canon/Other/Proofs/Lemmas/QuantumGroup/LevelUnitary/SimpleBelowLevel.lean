import Canon.Other.Proofs.Lemmas.QuantumGroup.ClosedAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.DualCoxeterBound
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Path
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SimpleAtOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SingularSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Criterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Negligible

/-!
# Semisimplicity before the root of the level

Let `ℓ` be a multiple of the lacing number `m`. Before the root of the level `ζ` is one, or the
order `b` of `ζ²` is zero or exceeds `ℓ`. A weight `x` with `(x, θ) ≤ ℓ + m` is then in the closed
alcove of `b`: if `b < ℓ + m` the wall is that of the highest short root `φ`, and
`(x, θ - φ) ≥ m - 1`. So
for `n` in the alcove and `κ` a minuscule weight or the highest short root, `V(n) ⊗ V(κ)` is a
semisimple tilting module, and a singular vector of it survives a map to a Weyl module.

## Main statements

* `Canon.LusztigSpecialisation.IsTilting.isSemisimpleModule`
* `Canon.LusztigSpecialisation.isSimpleModule_weylModule_of_lt_orderOf`
* `Canon.LusztigSpecialisation.isSemisimpleModule_tensor_weylModule`
* `Canon.LusztigSpecialisation.exists_hom_weylModule_apply_eq`
* `Canon.CartanDatum.levelPath_pow_eq_one_or_lt_orderOf`
-/

noncomputable section

open Finsupp CategoryTheory MonoidalCategory Module

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I}

/-- The highest root exceeds the highest short root by at least `m - 1` on strictly dominant
weights. -/
theorem IsNormalisedSimple.lacingNumber_le_weightPairing_sub (h : D.IsNormalisedSimple)
    {θ φ : I →₀ ℤ} (hθ : D.IsHighestRoot θ) (hφ : D.IsHighestShortRoot φ) {x : I → ℤ}
    (hx : ∀ i, 0 < x i) :
    (D.lacingNumber : ℤ) ≤ D.weightPairing x θ - D.weightPairing x φ + 1 := by
  classical
  have hφ2 := h.2 φ hφ.1
  have hθ2 := h.1.form_highestRoot hθ hφ
  rw [hφ2] at hθ2
  have hθd := hθ.coroot_nonneg h.1.1
  rcases eq_or_ne φ θ with rfl | hne
  · rw [hφ2] at hθ2
    omega
  have hle : φ ≤ θ := hθ.2 φ hφ.mem_positiveRoots
  have hpos : 0 < D.weightPairing x (θ - φ) :=
    weightPairing_pos hx (sub_nonneg.2 hle) (sub_ne_zero.2 (Ne.symm hne))
  rw [map_sub] at hpos
  rcases le_or_gt D.lacingNumber 2 with hm | hm
  · omega
  have hm3 : D.lacingNumber = 3 := by
    have := h.1.lacingNumber_le_three
    omega
  by_contra hlt
  have h1 : D.weightPairing x (θ - φ) = 1 := by
    rw [map_sub]
    omega
  -- otherwise `θ - φ` is a simple root of symmetriser one
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (sub_ne_zero.2 (Ne.symm hne))
  have hc : ∀ j, 0 ≤ (θ - φ) j * ((D.d j : ℤ) * x j) := fun j =>
    mul_nonneg ((sub_nonneg.2 hle : (0 : I →₀ ℤ) ≤ θ - φ) j)
      (mul_nonneg (Int.natCast_nonneg _) (hx j).le)
  rw [weightPairing, linearCombination_apply, Finsupp.sum_fintype _ _ fun j => by simp] at h1
  simp only [smul_eq_mul] at h1
  have hpos' : ∀ j, (θ - φ) j ≠ 0 → 1 ≤ (θ - φ) j * ((D.d j : ℤ) * x j) := fun j hj => by
    refine (hc j).lt_of_ne' (mul_ne_zero hj ?_)
    exact mul_ne_zero (by exact_mod_cast (D.d_pos j).ne') (hx j).ne'
  have honly : ∀ j, j ≠ i → (θ - φ) j = 0 := fun j hji => by
    by_contra hj
    have := Finset.add_le_sum (f := fun j => (θ - φ) j * ((D.d j : ℤ) * x j)) (fun j _ => hc j)
      (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
    linarith [hpos' i hi, hpos' j hj]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [honly j hj, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h)] at h1
  have hci : 0 < (θ - φ) i :=
    lt_of_le_of_ne ((sub_nonneg.2 hle : (0 : I →₀ ℤ) ≤ θ - φ) i) (Ne.symm hi)
  obtain ⟨h1c, h1dx⟩ : (θ - φ) i = 1 ∧ (D.d i : ℤ) * x i = 1 :=
    ⟨Int.eq_one_of_mul_eq_one_right hci.le h1, Int.eq_one_of_mul_eq_one_left
      (mul_nonneg (Int.natCast_nonneg _) (hx i).le) h1⟩
  have hdi : (D.d i : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) h1dx
  have hdiff : θ - φ = single i 1 := Finsupp.ext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [h1c, single_eq_same]
    · rw [honly j hj, single_eq_of_ne hj]
  have h2 := (h.1.le_of_dominant hθ.1 hθd hφ.mem_positiveRoots (hφ.coroot_nonneg h.1.1)
    (by rw [hφ2, hθ2, hm3]; norm_num)).2 hne
  rw [hθ2, hm3] at h2
  have hθi : D.form (single i 1) θ = 3 := by
    rw [← hdiff, map_sub, LinearMap.sub_apply, hθ2, D.form_comm φ θ, hm3]
    omega
  have hii : D.form (single i 1) (single i 1) = 2 := by
    rw [form_single, dot_self, hdi]; ring
  -- the coefficient of that root in `θ` is at most two, but its string has length three
  have hθi2 : θ i ≤ 2 := by
    have hrest : 0 ≤ θ - θ i • single i 1 := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [single_eq_of_ne hj] using hθ.1.2 j
    have := form_nonneg_of_dominant (D := D) hrest hθd
    rw [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hθ2, hθi,
      hm3] at this
    omega
  rcases h.1.1.sub_smul_nonneg_or_nonpos (D.single_one_mem_positiveRoots i) hθ.1 (n := 3)
    (by rw [hθi, hii]; norm_num) with hs | hs
  · have := hs i
    simp at this
    omega
  · have hθsingle : θ = θ i • single i 1 := Finsupp.ext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · have h₁ := hs j
        have h₂ := hθ.1.2 j
        simp [single_eq_of_ne hj] at h₁ h₂ ⊢
        omega
    rw [hθsingle, map_zsmul, map_zsmul, LinearMap.smul_apply, hii, hm3, smul_eq_mul,
      smul_eq_mul] at hθ2
    have : 0 ≤ θ i := hθ.1.2 i
    interval_cases (θ i) <;> omega

/-- A weight of the alcove of level `ℓ` pairs, shifted by `ρ`, with the highest root at most
`ℓ - m`. -/
theorem IsNormalisedSimple.weightPairing_add_le_of_mem_fundamentalAlcove
    (h : D.IsNormalisedSimple) {ℓ : ℕ} (hℓ : D.lacingNumber ∣ ℓ) {μ : I → ℤ}
    (hμ : μ ∈ D.fundamentalAlcove ℓ) {θ : I →₀ ℤ} (hθ : D.IsHighestRoot θ) :
    D.weightPairing (μ + D.weylVector) θ + D.lacingNumber ≤ ℓ := by
  obtain ⟨φ, hφ⟩ := h.1.exists_isHighestShortRoot
  have hlt := hμ.2 φ θ hφ (by rw [IsAlcoveWallRoot, if_pos hℓ]; exact hθ)
  have hθ2 := h.1.form_highestRoot hθ hφ
  rw [h.2 φ hφ.1] at hlt hθ2
  obtain ⟨⟨g, hg, j, hj⟩, -⟩ := hθ.1
  have hd : (D.d j : ℤ) = D.lacingNumber := by
    rw [← hj, D.form_of_mem_weylGroup hg, form_single, dot_self] at hθ2
    linarith
  have hdvd := d_dvd_weightPairing hg j (μ + D.weylVector)
  rw [hj, hd] at hdvd
  obtain ⟨P, hP⟩ := hdvd
  obtain ⟨L, hL⟩ : (D.lacingNumber : ℤ) ∣ ℓ := Int.natCast_dvd_natCast.2 hℓ
  have hm : (0 : ℤ) < D.lacingNumber := by exact_mod_cast h.1.1.lacingNumber_mem.1
  have : P < L := lt_of_mul_lt_mul_left (by linarith : (D.lacingNumber : ℤ) * P < _ * L) hm.le
  nlinarith

/-- A strictly dominant weight with `(x, θ) ≤ ℓ + m` is in the closed alcove of every level
above `ℓ`. -/
theorem IsNormalisedSimple.weightPairing_le_of_lt (h : D.IsNormalisedSimple) {ℓ b : ℕ}
    (hℓ : D.lacingNumber ∣ ℓ) (hb : ℓ < b) {x : I → ℤ} (hx : ∀ i, 0 < x i)
    (hxθ : ∀ θ, D.IsHighestRoot θ → D.weightPairing x θ ≤ ℓ + D.lacingNumber) {φ ψ : I →₀ ℤ}
    (hφ : D.IsHighestShortRoot φ) (hψ : D.IsAlcoveWallRoot b ψ) :
    2 * D.weightPairing x ψ ≤ b * D.form φ φ := by
  obtain ⟨θ, hθ⟩ := h.1.exists_isHighestRoot
  have h1 := hxθ θ hθ
  rw [h.2 φ hφ.1]
  unfold IsAlcoveWallRoot at hψ
  split_ifs at hψ with hd
  · rw [IsHighestRoot.unique hψ hθ]
    obtain ⟨B, rfl⟩ := hd
    obtain ⟨L, rfl⟩ := hℓ
    have : L + 1 ≤ B := Nat.lt_of_mul_lt_mul_left hb
    push_cast at h1 ⊢
    nlinarith
  · rw [IsHighestShortRoot.unique hψ hφ]
    have := h.lacingNumber_le_weightPairing_sub hθ hφ hx
    have : (ℓ : ℤ) + 1 ≤ b := by exact_mod_cast hb
    linarith

/-- Zero is in the alcove of every level above one where it is. -/
theorem IsNormalisedSimple.zero_mem_fundamentalAlcove_of_lt (h : D.IsNormalisedSimple) {ℓ b : ℕ}
    (hℓ : D.lacingNumber ∣ ℓ) (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ) (hb : ℓ < b) :
    (0 : I → ℤ) ∈ D.fundamentalAlcove b := by
  obtain ⟨θ, hθ⟩ := h.1.exists_isHighestRoot
  refine ⟨fun i => by simp [weylVector], fun φ ψ hφ hψ => ?_⟩
  have h1 := h.weightPairing_add_le_of_mem_fundamentalAlcove hℓ h0 hθ
  rw [zero_add] at h1 ⊢
  rw [h.2 φ hφ.1]
  have hψmem : ψ ∈ D.positiveRoots := by
    unfold IsAlcoveWallRoot at hψ
    split_ifs at hψ
    exacts [hψ.1, IsHighestShortRoot.mem_positiveRoots hψ]
  have h2 := weightPairing_mono (D := D) (x := D.weylVector) (fun i => by simp [weylVector])
    (hθ.2 ψ hψmem)
  have : (ℓ : ℤ) < b := by exact_mod_cast hb
  linarith

/-- Before the root of the level the parameter is one, or its square is not a root of unity, or
the order of that exceeds the level. -/
theorem levelPath_pow_eq_one_or_lt_orderOf (D : CartanDatum I) {ℓ : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    D.levelPath ℓ t ^ D.weightDenominator = 1 ∨
      orderOf ((D.levelPath ℓ t ^ D.weightDenominator) ^ 2) = 0 ∨
      ℓ < orderOf ((D.levelPath ℓ t ^ D.weightDenominator) ^ 2) := by
  rcases ht0.eq_or_lt with rfl | ht
  · exact .inl (by rw [levelPath_zero, one_pow])
  refine .inr <| or_iff_not_imp_left.2 fun hb => ?_
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Nat.pos_of_ne_zero hb
  set b := orderOf ((D.levelPath ℓ t ^ D.weightDenominator) ^ 2)
  have hpow' : ((D.levelPath ℓ t ^ D.weightDenominator) ^ 2) ^ b = 1 := pow_orderOf_eq_one _
  clear_value b
  have hpow := congrArg (fun u : ℂˣ => (u : ℂ)) hpow' 
  simp only [Units.val_pow_eq_pow_val, levelPath, Units.val_mk0, Units.val_one,
    ← Complex.exp_nat_mul] at hpow
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 hpow
  have hL : (D.weightDenominator : ℂ) ≠ 0 := by exact_mod_cast D.weightDenominator_pos.ne'
  have hl : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have e : ((b : ℝ) * t : ℂ) = (z : ℂ) * (ℓ : ℂ) := by
    field_simp at hz
    linear_combination hz / 2
  have e' : (b : ℝ) * t = z * ℓ := by exact_mod_cast e
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  have hlpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hzpos : (0 : ℝ) < z := by
    by_contra hneg
    nlinarith [mul_pos hbpos ht]
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast Int.cast_pos.1 hzpos
  have : (ℓ : ℝ) < b := by nlinarith
  exact_mod_cast this

end CartanDatum

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I}

omit [Fintype I] in
/-- A tilting module is semisimple if the Weyl modules of its dominant weights are simple tilting
modules. -/
theorem IsTilting.isSemisimpleModule (hD : D.IsFiniteType) {V : Type} [AddCommGroup V]
    [Module k V] [Module (LusztigSpecialisation D ζ) V]
    [IsScalarTower k (LusztigSpecialisation D ζ) V] [FiniteDimensional k V]
    (hV : IsTypeOne D ζ V) (hT : IsTilting D ζ V)
    (hsimple : ∀ n : I → ℕ, weightSpace D ζ V (fun i => (n i : ℤ)) ≠ ⊥ →
      IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n) ∧
        IsHighestWeightTilting D ζ (WeylModule D ζ n) n) :
    IsSemisimpleModule (LusztigSpecialisation D ζ) V := by
  induction hN : finrank k V using Nat.strong_induction_on generalizing V with
  | _ N ih =>
  cases @nonempty_fintype I hD.1
  have := fun n => finiteDimensional_weylModule (ζ := ζ) (n := n) hD
  rcases subsingleton_or_nontrivial V with hs | hnt
  · exact IsSemisimpleModule.of_sSup_simples_eq_top (Subsingleton.elim _ _)
  obtain ⟨μ, hμ⟩ := hV.exists_weight_ne_bot
  obtain ⟨p, q, hpq, hind, hp⟩ := exists_isCompl_isIndecomposableModule (k := k) hμ
  have : FiniteDimensional k p :=
    Module.Finite.of_injective (p.subtype.restrictScalars k) p.injective_subtype
  have : FiniteDimensional k q :=
    Module.Finite.of_injective (q.subtype.restrictScalars k) q.injective_subtype
  have hsub : ∀ (r : Submodule (LusztigSpecialisation D ζ) V) (n : I → ℕ),
      weightSpace D ζ r (fun i => (n i : ℤ)) ≠ ⊥ →
      weightSpace D ζ V (fun i => (n i : ℤ)) ≠ ⊥ := fun r n hn => by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hn
    exact (Submodule.ne_bot_iff _).2
      ⟨x, (mem_weightSpace_submodule r).1 hx, fun h => hx0 (Subtype.ext h)⟩
  obtain ⟨l, hl, -⟩ := exists_isMaximalWeight hD hp
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, l = fun i => (n i : ℤ) :=
    ⟨fun i => (l i).toNat, funext fun i => (Int.toNat_of_nonneg (hl.isDominant i)).symm⟩
  obtain ⟨hW, hWn⟩ := hsimple n (hsub p n hl.1)
  obtain ⟨e⟩ := hWn.nonempty_linearEquiv_of_isMaximalWeight hD (isTypeOne_weylModule D ζ n)
    (hV.submodule p) (hT.of_isCompl hD hV hpq) hind hl
  have hps : IsSemisimpleModule (LusztigSpecialisation D ζ) p :=
    IsSemisimpleModule.congr e
  have hlt : finrank k q < N := by
    have : Nontrivial p := hind.1
    have h := Submodule.finrank_sup_add_finrank_inf_eq (p.restrictScalars k) (q.restrictScalars k)
    rw [← hN, ← (Submodule.prodEquivOfIsCompl p q hpq |>.restrictScalars k).finrank_eq,
      finrank_prod]
    exact Nat.lt_add_of_pos_left finrank_pos
  have hqs := ih _ hlt (hV.submodule q) (hT.of_isCompl hD hV hpq.symm)
    (fun n hn => hsimple n (hsub q n hn)) rfl
  have := IsSemisimpleModule.sup hps hqs
  rw [hpq.sup_eq_top] at this
  exact IsSemisimpleModule.congr Submodule.topEquiv.symm

omit [Fintype I] in
/-- A singular vector of a semisimple module whose weight has a simple Weyl module goes to the
highest weight vector under some map to that Weyl module. -/
theorem exists_hom_weylModule_apply_eq {V : Type} [AddCommGroup V] [Module k V]
    [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
    [IsSemisimpleModule (LusztigSpecialisation D ζ) V] [FiniteDimensional k V] {n : I → ℕ}
    (hn : IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n)) {v : V}
    (hv : v ∈ singularSpace D ζ V fun i => (n i : ℤ)) (hv0 : v ≠ 0) :
    ∃ f : V →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n, f v = weylVector D ζ n := by
  obtain ⟨hw, hE⟩ := mem_singularSpace.1 hv
  obtain ⟨σ, hσ⟩ := exists_weylModuleHom_of_highest hw hE
  have hinj : Function.Injective σ := (σ.injective_or_eq_zero).resolve_right fun h =>
    hv0 (by rw [← hσ, h, LinearMap.zero_apply])
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property σ hinj LinearMap.id
  exact ⟨r, by rw [← hσ, ← LinearMap.comp_apply, hr, LinearMap.id_apply]⟩

variable (hD : D.IsNormalisedSimple) (hs : s ^ D.weightDenominator = ζ)
  (hword : D.IsLongestWord word) {ℓ : ℕ} (hℓ : D.lacingNumber ∣ ℓ)
  (h0 : (0 : I → ℤ) ∈ D.fundamentalAlcove ℓ)
  (hζ : ζ = 1 ∨ orderOf (ζ ^ 2) = 0 ∨ ℓ < orderOf (ζ ^ 2))
include hD hs hword hℓ h0 hζ

/-- Before the root of the level the Weyl modules of the weights with `(n + ρ, θ) ≤ ℓ + m` are
simple, and the indecomposable tilting modules of their highest weights. -/
theorem isSimpleModule_weylModule_of_lt_orderOf {n : I → ℕ}
    (hn : ∀ θ, D.IsHighestRoot θ →
      D.weightPairing ((fun i => (n i : ℤ)) + D.weylVector) θ ≤ ℓ + D.lacingNumber) :
    IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n) ∧
      IsHighestWeightTilting D ζ (WeylModule D ζ n) n := by
  rcases hζ with rfl | hζ
  · exact ⟨isSimpleModule_weylModule_one hD.1.1 n,
      isHighestWeightTilting_weylModule_of_isSimpleModule hD.1.1 n
        (isSimpleModule_weylModule_one hD.1.1 n) fun m _ =>
        isSimpleModule_weylModule_one hD.1.1 m⟩
  have hg := hD.symmetriserGcd_eq_one
  rcases hζ with hζ | hζ
  · have hz : orderOf (ζ ^ D.symmetriserGcd) = 0 := by
      rw [hg, pow_one, orderOf_eq_zero_iff]
      exact fun h => orderOf_eq_zero_iff.1 hζ h.pow
    exact ⟨isSimpleModule_weylModule_of_orderOf_eq_zero hD.1.1 hs hword hz n,
      isHighestWeightTilting_weylModule_of_orderOf_eq_zero hD.1.1 hs hword hz n⟩
  have hr : CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd)) = orderOf (ζ ^ 2) := by
    rw [hg, pow_one]
    exact (orderOf_pow' ζ two_ne_zero).symm
  have hpos : ∀ i, 0 < ((fun i => (n i : ℤ)) + D.weylVector) i := fun i => by
    simp only [Pi.add_apply, CartanDatum.weylVector]
    omega
  have h0' : (0 : I → ℤ) ∈
      D.fundamentalAlcove (CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd))) :=
    hr ▸ hD.zero_mem_fundamentalAlcove_of_lt hℓ h0 hζ
  have hn' := fun φ ψ (hφ : D.IsHighestShortRoot φ)
      (hψ : D.IsAlcoveWallRoot (CartanDatum.reducedOrder (orderOf (ζ ^ D.symmetriserGcd))) ψ) =>
    hr ▸ hD.weightPairing_le_of_lt hℓ hζ hpos hn hφ (hr ▸ hψ)
  exact ⟨isSimpleModule_weylModule_of_weightPairing_le hD.1 hs hword h0' hn',
    isHighestWeightTilting_weylModule_of_weightPairing_le hD.1 hs hword h0' hn'⟩

/-- Before the root of the level the product of the Weyl modules of a weight of the alcove and of
a minuscule weight or the highest short root is semisimple. -/
theorem isSemisimpleModule_tensor_weylModule
    [∀ n, Module.Finite k (WeylModule D ζ n)] {n κ : I → ℕ}
    (hn : (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ)
    (hκ : ∀ φ, D.IsHighestShortRoot φ → D.weightPairing (fun i => (κ i : ℤ)) φ ≤ D.form φ φ) :
    IsSemisimpleModule (LusztigSpecialisation D ζ)
      (FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ n) ⊗
        FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ κ) :
        FinDimModule k (LusztigSpecialisation D ζ)) := by
  obtain ⟨θ, hθ⟩ := hD.1.exists_isHighestRoot
  obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
  have hnθ := hD.weightPairing_add_le_of_mem_fundamentalAlcove hℓ hn hθ
  have hκθ : D.weightPairing (fun i => (κ i : ℤ)) θ ≤ 2 * D.lacingNumber := by
    have h1 := CartanDatum.weightPairing_mono (D := D)
      (x := fun i => (κ i : ℤ)) (fun i => Int.natCast_nonneg _)
      (hD.1.highestRoot_le_lacingNumber_smul hθ hφ)
    rw [map_smul, smul_eq_mul] at h1
    have h2 := hκ φ hφ
    rw [hD.2 φ hφ.1] at h2
    nlinarith
  have hρ : D.weightPairing D.weylVector θ + D.lacingNumber ≤ ℓ := by
    simpa using hD.weightPairing_add_le_of_mem_fundamentalAlcove hℓ h0 hθ
  obtain ⟨-, hnT⟩ := isSimpleModule_weylModule_of_lt_orderOf hD hs hword hℓ h0 hζ (n := n)
    fun θ' hθ' => by
      rw [CartanDatum.IsHighestRoot.unique hθ' hθ]
      linarith [Int.natCast_nonneg D.lacingNumber]
  obtain ⟨-, hκT⟩ := isSimpleModule_weylModule_of_lt_orderOf hD hs hword hℓ h0 hζ (n := κ)
    fun θ' hθ' => by
      rw [CartanDatum.IsHighestRoot.unique hθ' hθ, CartanDatum.weightPairing_add_left]
      linarith
  have := tiltingModules_isMonoidal (k := k) (ζ := ζ) hD.1.1
  set X := FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ n)
  set Y := FinDimModule.of k (LusztigSpecialisation D ζ) (WeylModule D ζ κ)
  have hX : tiltingModules D ζ X := ⟨isTypeOne_weylModule D ζ n, hnT.1⟩
  have hY : tiltingModules D ζ Y := ⟨isTypeOne_weylModule D ζ κ, hκT.1⟩
  obtain ⟨hXY1, hXY⟩ := ObjectProperty.prop_tensor (Q := tiltingModules D ζ) hX hY
  refine IsTilting.isSemisimpleModule hD.1.1 hXY1 hXY fun ν hν => ?_
  refine isSimpleModule_weylModule_of_lt_orderOf hD hs hword hℓ h0 hζ fun θ' hθ' => ?_
  rw [CartanDatum.IsHighestRoot.unique hθ' hθ]
  obtain ⟨x, hx, ex⟩ := (isGreatestWeight_tensor hD.1.1 hX.1 hY.1 hnT.2.2 hκT.2.2).2.2 _ hν
  have h1 := hD.1.weightPairing_le_of_le (r := ℓ) hx ex
    (show D.IsAlcoveWallRoot ℓ θ by rw [CartanDatum.IsAlcoveWallRoot, if_pos hℓ]; exact hθ)
  simp only [CartanDatum.weightPairing_add_left] at h1 hnθ ⊢
  linarith

end LusztigSpecialisation

end Canon

end
