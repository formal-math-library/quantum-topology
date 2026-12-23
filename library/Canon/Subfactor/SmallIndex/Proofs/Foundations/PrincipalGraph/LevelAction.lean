import Canon.Lemmas.SmallIndexSubfactors.Foundations.PrincipalGraph.AlternatingProjection
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.TowerExpectation
import Canon.Lemmas.Subfactor.TensorPowerFrobenius
import Canon.Subfactor.RelativeCommutant
import Canon.Subfactor.Witnesses.GapGrowth

/-!
# Relative commutants as algebras of bimodule maps

For a Jones tower of `N ⊆ M`, with `a + r = n + 1` and `c, a ≤ 1`, Jones's map `θ` and right
multiplication by `W a r` carry the tensor power with `n + 1` factors onto the left ideal
`T (a + 2 r) F a r`. Left multiplication on this ideal identifies `(T c)' ∩ T (a + 2 r)` with the
algebra of maps of bimodules over `T c` and `T a` of that tensor power.

## Main definitions

* `SmallIndexSubfactors.idealMap`: the map from the tensor power onto the left ideal.

## Main results

* `SmallIndexSubfactors.exists_levelEquiv`: the identification of the relative commutant.
-/

namespace SmallIndexSubfactors

open Subfactor MulOpposite
open scoped TensorProduct

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The map `ξ ↦ θ ξ * W a r` from the tensor power with `n + 1` factors into the tower. -/
noncomputable def idealMap (hJ : IsJonesTower N M T e tr) (a r n : ℕ) :
    TensorPowerSucc (baseLevel T) n →ₗ[ℂ] B :=
  (LinearMap.mulRight ℂ (altWord e a r)) ∘ₗ (T (n + 1)).subtype.toAlgHom.toLinearMap ∘ₗ
    tensorPowerToTower hJ n

/-- The value of `idealMap`. -/
theorem idealMap_apply (hJ : IsJonesTower N M T e tr) (a r n : ℕ)
    (ξ : TensorPowerSucc (baseLevel T) n) :
    idealMap hJ a r n ξ = (tensorPowerToTower hJ n ξ : B) * altWord e a r :=
  rfl

/-- `idealMap` is injective when `a + r = n + 1`. -/
theorem idealMap_injective (hJ : IsJonesTower N M T e tr) {a r n : ℕ} (hn : a + r = n + 1) :
    Function.Injective (idealMap hJ a r n) := by
  refine (injective_iff_map_eq_zero (idealMap hJ a r n)).2 fun ξ h0 => ?_
  have h1 : (tensorPowerToTower hJ n ξ : B) = 0 :=
    eq_zero_of_mul_altWord hJ.isAlgebraic r
      ((congrArg (fun i => (tensorPowerToTower hJ n ξ : B) ∈ T i) hn).mpr
        (tensorPowerToTower hJ n ξ).2) h0
  exact (TensorPowerToTowerSanity.tensorPowerToTower_bijective hJ n).1
    (by rw [map_zero]; exact Subtype.ext h1)

/-- The values of `idealMap` lie in the level `T (a + 2 r)`. -/
theorem idealMap_mem (hJ : IsJonesTower N M T e tr) {a r n : ℕ} (hn : a + r = n + 1)
    (ξ : TensorPowerSucc (baseLevel T) n) : idealMap hJ a r n ξ ∈ T (a + 2 * r) :=
  mul_mem (hJ.isAlgebraic.mono_le (by omega) (tensorPowerToTower hJ n ξ).2)
    (altWord_mem hJ.isAlgebraic a r)

/-- The values of `idealMap` absorb the alternating product on the right. -/
theorem idealMap_mul_altProj (hJ : IsJonesTower N M T e tr) (a r n : ℕ)
    (ξ : TensorPowerSucc (baseLevel T) n) :
    idealMap hJ a r n ξ * altProj e a r = idealMap hJ a r n ξ := by
  rw [idealMap_apply, mul_assoc, altWord_mul_altProj hJ.isAlgebraic]

/-- The left ideal `T (a + 2 r) F a r` is the image of `idealMap`. -/
theorem exists_idealMap_eq (hJ : IsJonesTower N M T e tr) {a r n : ℕ} (hn : a + r = n + 1)
    {y : B} (hy : y ∈ T (a + 2 * r)) :
    ∃ ξ, idealMap hJ a r n ξ = y * altProj e a r := by
  obtain ⟨x, hx, hxy⟩ := exists_mul_altProj_eq hJ.isAlgebraic r hy
  rw [hn] at hx
  obtain ⟨ξ, hξ⟩ := (TensorPowerToTowerSanity.tensorPowerToTower_bijective hJ n).2 ⟨x, hx⟩
  exact ⟨ξ, by rw [idealMap_apply, hξ, hxy]⟩

/-- `idealMap` intertwines the left action of `T 1` and the right action of the part of `T 1`
inside `T a` with multiplication. -/
theorem idealMap_tmul_smul (hJ : IsJonesTower N M T e tr) {a r n : ℕ} (p q : T 1)
    (hq : (q : B) ∈ T a) (ξ : TensorPowerSucc (baseLevel T) n) :
    idealMap hJ a r n ((p ⊗ₜ[ℂ] op q) • ξ) = p * idealMap hJ a r n ξ * q := by
  rw [idealMap_apply, idealMap_apply, TensorPowerToTowerSanity.tensorPowerToTower_tmul_smul,
    mul_assoc _ (q : B), ← (altWord_commute hJ.isAlgebraic r le_rfl hq).eq]
  simp only [mul_assoc]

/-- An element of `T (a + 2 r)` that kills the values of `idealMap` is zero. -/
theorem eq_zero_of_forall_mul_idealMap (hJ : IsJonesTower N M T e tr) {a r n : ℕ}
    (hn : a + r = n + 1) {z : B} (h0 : ∀ ξ, z * idealMap hJ a r n ξ = 0) : z = 0 := by
  have key : ∀ u ∈ Submodule.span ℂ
      {u : B | ∃ x ∈ T (a + 2 * r), ∃ y ∈ T (a + 2 * r), u = x * altProj e a r * y}, z * u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, hx, y, -, rfl⟩ := hu
      obtain ⟨ξ, hξ⟩ := exists_idealMap_eq hJ hn hx
      rw [← mul_assoc, ← hξ, h0, zero_mul]
    | zero => rw [mul_zero]
    | add u v _ _ hu hv => rw [mul_add, hu, hv, add_zero]
    | smul s u _ hu => rw [mul_smul_comm, hu, smul_zero]
  simpa using key 1 (one_mem_span_altProj hJ.isAlgebraic a r)

/-- A map of `P`-`Q` bimodules of the tensor power followed by `idealMap` commutes with right
multiplication by the corner of the alternating product. -/
theorem idealMap_mul_corner (hJ : IsJonesTower N M T e tr) {a r n : ℕ} (ha : a ≤ 1)
    {P Q : Subalgebra ℂ (T 1)} (hQ : ∀ x : T 1, x ∈ Q ↔ (x : B) ∈ T a)
    (φ : TensorPowerSucc (baseLevel T) n →ₗ[↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ]
      TensorPowerSucc (baseLevel T) n)
    (ξ : TensorPowerSucc (baseLevel T) n) {q : B} (hq : q ∈ T a) :
    ∃ η, idealMap hJ a r n η = idealMap hJ a r n ξ * q ∧
      idealMap hJ a r n (φ η) = idealMap hJ a r n (φ ξ) * q := by
  let q₁ : T 1 := ⟨q, hJ.isAlgebraic.mono_le ha hq⟩
  let q₂ : Q := ⟨q₁, (hQ q₁).2 hq⟩
  refine ⟨((1 : ↥P) ⊗ₜ[ℂ] op q₂ : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) • ξ, ?_, ?_⟩
  · refine (idealMap_tmul_smul hJ (1 : T 1) q₁ hq ξ).trans ?_
    simp [q₁]
  · rw [map_smul]
    refine (idealMap_tmul_smul hJ (1 : T 1) q₁ hq (φ ξ)).trans ?_
    simp [q₁]

/-- **The relative commutant as an algebra of bimodule maps.** For `a + r = n + 1` and
`c, a ≤ 1`, left multiplication on the left ideal identifies `(T c)' ∩ T (a + 2 r)` with the
maps of `T c`-`T a` bimodules of the tensor power with `n + 1` factors. -/
theorem exists_levelEquiv (hJ : IsJonesTower N M T e tr) {a c r n : ℕ} (hn : a + r = n + 1)
    (ha : a ≤ 1) (hc : c ≤ 1) {P Q : Subalgebra ℂ (T 1)}
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hQ : ∀ x : T 1, x ∈ Q ↔ (x : B) ∈ T a) :
    ∃ Φ : relativeCommutant (T c) (T (a + 2 * r)) ≃ₐ[ℂ]
        Module.End (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (baseLevel T) n),
      ∀ z ξ, idealMap hJ a r n (Φ z ξ) = (z : B) * idealMap hJ a r n ξ := by
  classical
  have h := hJ.isAlgebraic
  set L := idealMap hJ a r n
  have hinj : Function.Injective L := idealMap_injective hJ hn
  -- left multiplication preserves the left ideal
  have hex : ∀ (z : relativeCommutant (T c) (T (a + 2 * r))) ξ, ∃ η, L η = (z : B) * L ξ := by
    intro z ξ
    obtain ⟨η, hη⟩ := exists_idealMap_eq hJ hn
      (mul_mem (Tower.mem_of_mem_relativeCommutant z.2) (idealMap_mem hJ hn ξ))
    exact ⟨η, by rw [hη, mul_assoc, idealMap_mul_altProj]⟩
  choose f hf using hex
  -- and commutes with both actions
  have hlin : ∀ (z : relativeCommutant (T c) (T (a + 2 * r))) (p : P) (q : Q) ξ,
      f z (((p : T 1) ⊗ₜ[ℂ] op (q : T 1)) • ξ) =
        ((p : T 1) ⊗ₜ[ℂ] op (q : T 1)) • f z ξ := by
    intro z p q ξ
    refine hinj ?_
    have hq : ((q : T 1) : B) ∈ T a := (hQ q).1 q.2
    have hzp : ((p : T 1) : B) * z = z * ((p : T 1) : B) :=
      (Tower.mem_relativeCommutant_iff.1 z.2).2 _ ((hP p).1 p.2)
    rw [hf, idealMap_tmul_smul hJ _ _ hq, idealMap_tmul_smul hJ _ _ hq, hf, ← mul_assoc _ (z : B),
      hzp]
    simp only [mul_assoc]
    rfl
  let Φ : relativeCommutant (T c) (T (a + 2 * r)) →
      Module.End (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (baseLevel T) n) := fun z =>
    TensorPowerSucc.linearMapOfTmul
      (AddMonoidHom.mk' (f z) fun ξ η => hinj (by rw [hf, map_add, map_add, hf, hf, mul_add]))
      fun p q ξ => by
        obtain ⟨q, rfl⟩ := MulOpposite.op_surjective q
        exact hlin z p q ξ
  have hΦ : ∀ z ξ, L (Φ z ξ) = (z : B) * L ξ := hf
  let Φ' : relativeCommutant (T c) (T (a + 2 * r)) →ₐ[ℂ]
      Module.End (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (baseLevel T) n) :=
    AlgHom.ofLinearMap
      { toFun := Φ
        map_add' := fun z w => LinearMap.ext fun ξ => hinj (by
          rw [LinearMap.add_apply, map_add L, hΦ, hΦ, hΦ, AddMemClass.coe_add, add_mul])
        map_smul' := fun s z => LinearMap.ext fun ξ => hinj (by
          rw [RingHom.id_apply, LinearMap.smul_apply, map_smul L, hΦ, hΦ, SetLike.val_smul,
            smul_mul_assoc]) }
      (LinearMap.ext fun ξ => hinj ((hΦ 1 ξ).trans (one_mul _)))
      (fun z w => LinearMap.ext fun ξ => hinj (by
        change L (Φ (z * w) ξ) = L (Φ z (Φ w ξ))
        rw [hΦ, hΦ, hΦ, MulMemClass.coe_mul, mul_assoc]))
  refine ⟨AlgEquiv.ofBijective Φ' ⟨?_, ?_⟩, hΦ⟩
  · refine (injective_iff_map_eq_zero Φ').2 fun z hz => Subtype.ext ?_
    refine eq_zero_of_forall_mul_idealMap hJ hn fun ξ => ?_
    rw [← hΦ z ξ, show Φ z ξ = Φ' z ξ from rfl, hz, LinearMap.zero_apply, map_zero]
  · intro φ
    -- the operator as an element of the level
    have key : ∀ u ∈ Submodule.span ℂ
        {u : B | ∃ x ∈ T (a + 2 * r), ∃ y ∈ T (a + 2 * r), u = x * altProj e a r * y},
        ∃ z ∈ T (a + 2 * r), ∀ ξ η, L η = u * L ξ → z * L ξ = L (φ η) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hu
        obtain ⟨η₀, hη₀⟩ := exists_idealMap_eq hJ hn hx
        refine ⟨L (φ η₀) * y, mul_mem (idealMap_mem hJ hn _) hy, fun ξ η hη => ?_⟩
        obtain ⟨q, hq, hqF⟩ := exists_altProj_mul_mul_altProj h a r
          (mul_mem hy (idealMap_mem hJ hn ξ))
        obtain ⟨ζ, hζ, hζφ⟩ := idealMap_mul_corner hJ (r := r) ha hQ φ η₀ hq
        have hcomm := (altProj_commute h r le_rfl hq).eq
        have hq1 : ∀ w, L w * (y * L ξ) = L w * q := fun w => by
          conv_lhs => rw [← idealMap_mul_altProj hJ a r n w, ← idealMap_mul_altProj hJ a r n ξ]
          change L w * altProj e a r * (y * (L ξ * altProj e a r)) = L w * q
          rw [mul_assoc, ← mul_assoc y, ← mul_assoc (altProj e a r), hqF, ← hcomm, ← mul_assoc,
            idealMap_mul_altProj]
        have hηζ : η = ζ := hinj (by
          rw [hη, hζ, ← hq1, hη₀]
          simp only [mul_assoc])
        rw [hηζ, hζφ, mul_assoc, hq1]
      | zero =>
        refine ⟨0, zero_mem _, fun ξ η hη => ?_⟩
        rw [zero_mul] at hη ⊢
        rw [hinj (hη.trans (map_zero L).symm), map_zero, map_zero]
      | add u v huS _ hu hv =>
        obtain ⟨z, hz, hzu⟩ := hu
        obtain ⟨w, hw, hwv⟩ := hv
        refine ⟨z + w, add_mem hz hw, fun ξ η hη => ?_⟩
        obtain ⟨η₁, hη₁⟩ := exists_idealMap_eq hJ hn
          (mul_mem (span_altProj_le h a r huS : u ∈ T (a + 2 * r)) (idealMap_mem hJ hn ξ))
        rw [mul_assoc, idealMap_mul_altProj] at hη₁
        have h2 : L (η - η₁) = v * L ξ := by
          rw [map_sub, hη, hη₁, add_mul, add_sub_cancel_left]
        rw [add_mul, hzu ξ η₁ hη₁, hwv ξ _ h2, map_sub, map_sub, add_sub_cancel]
      | smul s u _ hu =>
        obtain ⟨z, hz, hzu⟩ := hu
        refine ⟨s • z, (T _).smul_mem hz s, fun ξ η hη => ?_⟩
        rcases eq_or_ne s 0 with rfl | hs
        · rw [zero_smul, zero_mul] at hη ⊢
          rw [hinj (hη.trans (map_zero L).symm), map_zero, map_zero]
        · have h1 : L (s⁻¹ • η) = u * L ξ := by
            rw [map_smul, hη, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hs, one_smul]
          rw [smul_mul_assoc, hzu ξ _ h1, LinearMap.map_smul_of_tower φ, map_smul, smul_smul,
            mul_inv_cancel₀ hs, one_smul]
    obtain ⟨z, hz, hzφ⟩ := key 1 (one_mem_span_altProj h a r)
    have hzL : ∀ ξ, z * L ξ = L (φ ξ) := fun ξ => hzφ ξ ξ (one_mul _).symm
    have hzc : z ∈ relativeCommutant (T c) (T (a + 2 * r)) := by
      refine Tower.mem_relativeCommutant_iff.2 ⟨hz, fun p hp => sub_eq_zero.1 ?_⟩
      refine eq_zero_of_forall_mul_idealMap hJ hn fun ξ => ?_
      let p₁ : T 1 := ⟨p, h.mono_le hc hp⟩
      let p₂ : P := ⟨p₁, (hP p₁).2 hp⟩
      have h1 : ∀ η, L (((p₁ : T 1) ⊗ₜ[ℂ] op (1 : T 1)) • η) = p * L η := fun η => by
        rw [idealMap_tmul_smul hJ _ _ (one_mem (T a))]
        simp [p₁, L]
      have h2 : φ (((p₁ : T 1) ⊗ₜ[ℂ] op (1 : T 1)) • ξ) =
          ((p₁ : T 1) ⊗ₜ[ℂ] op (1 : T 1)) • φ ξ :=
        φ.map_smul (p₂ ⊗ₜ[ℂ] op (1 : ↥Q) : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) ξ
      rw [sub_mul, mul_assoc, mul_assoc, hzL, ← h1, ← h1, ← h2, hzL, sub_self]
    exact ⟨⟨z, hzc⟩, LinearMap.ext fun ξ => hinj ((hΦ _ ξ).trans (hzL ξ))⟩

end SmallIndexSubfactors
