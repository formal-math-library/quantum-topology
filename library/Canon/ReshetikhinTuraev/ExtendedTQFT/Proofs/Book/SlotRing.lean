/-
The pictures of the cylinder over the circle and of the disc, and the map which draws the twist.
-/
import Canon.Lemmas.Bordism.CircleTwistProfile
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPicture
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.HoleTurn

/-!
# The ring and the disc

The cylinder over the circle has one slot and the disc has none.  The positive Dehn twist of the
cylinder is drawn by one full turn about the slot.

## Main definitions

* `PlanarBook.ringSlots`: the slot of the cylinder.
* `PlanarBook.discSlots`: the disc without slots.

## Main results

* `PlanarBook.draws_twist`: the map which draws the twist.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model ReshetikhinTuraev.BookValue
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg)
open PlanarDomain
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.PlanarBook

/-- A picture of the cylinder over the circle with a smooth profile. -/
theorem exists_ringPicture {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ (κ : BordismB.carrier (𝟙 (CobBicat.of circle)) → ℂ) (ρ : ℝ → ℝ), ContDiff ℝ ∞ ρ ∧
      StrictMono ρ ∧ ρ 0 = δ / 20 ∧ ρ 1 = 1 ∧
      (∀ (u : Icc (0 : ℝ) 1) (w : Circle),
        κ ((cylinderDiffeomorph circle).symm (u, w)) = (ρ u : ℂ) * w) ∧
      IsPicture (𝟙 (CobBicat.of circle)) (fun _ => 0) id
        (cylinderReflection (CobBicat.of circle).as circleConj) δ κ := by
  obtain ⟨ρ, hρ, hd, hin, hout⟩ := exists_annulusProfile (ρ₀ := δ / 20) (by positivity)
    (by linarith)
  have hρ0 : ρ 0 = δ / 20 := by
    rw [hin 0 (by norm_num)]
    simp [collarProfileInv, kappa_zero]
  have hρ1 : ρ 1 = 1 := by
    rw [hout 1 (by norm_num)]
    simp [collarProfileInv, kappa_zero]
  have hpos : 0 < ρ 0 := by rw [hρ0]; positivity
  have hS := isCircleSystem_id
  have hval : ∀ c, annuliMap circle (fun _ => 0) id 1 ρ c =
      annulusMap ρ (cylinderDiffeomorph circle c) := fun c => by
    simp only [annuliMap, one_smul, zero_add]
    rfl
  have h₀ : ((δ * (0 : ℕ) : ℝ) : ℂ) = 0 := by simp
  refine ⟨annuliMap circle (fun _ => 0) id 1 ρ, ρ, hρ, strictMono_of_deriv_pos hd, hρ0, hρ1,
    fun u w => ?_, ⟨⟨hS.isPlanarEmbedding ρ hρ hd hpos hρ1, ?_, fun _ => ?_, fun _ => ?_,
      ⟨1 / 2, by norm_num, fun s x hs => ?_⟩, ⟨1 / 2, by norm_num, fun s w hs => ?_⟩⟩,
      fun c => ?_, fun q hq => ?_⟩⟩
  · rw [hval, Diffeomorph.apply_symm_apply]
    rfl
  · rw [hS.range_annuliMap hρ hd hpos hρ1, hρ0]
    ext z
    simp only [h₀, Set.mem_ofPred_eq, Set.mem_sdiff, mem_iUnion, Metric.mem_ball,
      Metric.mem_closedBall, dist_zero_right, sub_zero, one_mul, not_exists, not_lt]
    exact ⟨fun ⟨_, a, b⟩ => ⟨b, fun _ => a⟩, fun ⟨a, b⟩ => ⟨(1 : Circle), b (1 : Circle), a⟩⟩
  · rw [h₀, norm_zero]
    linarith
  · rw [h₀, map_zero]
  · rw [h₀, hval]
    exact annulusMap_cylinderInCollar hin (s, x) hs.le
  · rw [hval]
    exact annulusMap_cylinderOutCollar hout (s, w) hs.le
  · rw [hval, hval, cylinderDiffeomorph_cylinderReflection]
    change (ρ _ : ℂ) * ((Inv.inv : Circle → Circle) _ : ℂ) = conj ((ρ _ : ℂ) * _)
    rw [map_mul, Complex.conj_ofReal]
    exact congrArg (_ * ·) (Circle.coe_inv_eq_conj _)
  · rw [hval]
    exact annulusMap_cylinderOutCollar hout q hq

/-- **The cylinder over the circle has one slot.** -/
def ringSlots : Slotted (𝟙 (CobBicat.of circle)) circleConj where
  num := 1
  slot _ := 0
  dir := id
  refl := cylinderReflection (CobBicat.of circle).as circleConj
  slot_lt _ := one_pos
  isReflection := isReflection_id involutive_circleConj
  exists_picture := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
    obtain ⟨κ, -, -, -, -, -, -, hκ⟩ := exists_ringPicture hδ.1 hδ.2
    exact ⟨κ, hκ⟩

/-- One full turn about the slot `0`. -/
theorem holeTurn_single (p : ℂ) : holeTurn (fun _ : Fin 1 => 1) 1 p =
    (Circle.exp (2 * Real.pi * (1 - turnProfile ‖p‖)) : ℂ) * p := by
  have e : holeTurn (fun _ : Fin 1 => 1) 1 p = turnFactor (fun _ : Fin 1 => 1) 0 1 ‖p‖ * p := by
    simp [holeTurn, sub_mul]
  rw [e, turnFactor, mul_one_sub, sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul,
    Circle.coe_exp]
  simp

/-- **The twist is drawn by one full turn about the slot.** -/
theorem draws_twist {θ : 𝟙 (CobBicat.of circle) ⟶ 𝟙 (CobBicat.of circle)}
    (hθ : Class.IsDehnTwist (M := circle) θ) :
    Draws ringSlots ringSlots θ (holeTurn (fun _ : Fin 1 => 1) 1) := by
  refine Draws.of_eventually ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.1.ne'
  obtain ⟨κ, ρ, hρ, hm, hρ0, hρ1, hval, hκ⟩ := exists_ringPicture hδ.1 hδ.2
  have hg : ContDiff ℝ ∞ fun u => 1 - turnProfile (ρ u / δ) :=
    contDiff_const.sub (contDiff_turnProfile.comp (hρ.div_const δ))
  have hc : Continuous fun u => ρ u / δ := hρ.continuous.div_const δ
  obtain ⟨D, hD, hDt⟩ := exists_twist_of_profile hg
    (by
      filter_upwards [hc.continuousAt.eventually_lt (continuousAt_const (x := (0 : ℝ))
        (y := (1 / 15 : ℝ))) (by rw [hρ0, div_div, div_lt_div_iff₀] <;> nlinarith [hδ.1])] with u hu
      rw [turnProfile_of_le hu.le, sub_self])
    (by
      filter_upwards [(continuousAt_const (x := (1 : ℝ)) (y := (1 / 12 : ℝ))).eventually_lt
        hc.continuousAt (by rw [hρ1, div_lt_div_iff₀] <;> linarith [hδ.1, hδ.2])] with u hu
      rw [turnProfile_of_ge hu.le, sub_zero])
  refine ⟨κ, κ, hκ, hκ, D, hθ.unique hDt, fun x => ?_⟩
  obtain ⟨⟨u, w⟩, rfl⟩ : ∃ q : Icc (0 : ℝ) 1 × Circle, (cylinderDiffeomorph circle).symm q = x :=
    (cylinderDiffeomorph circle).symm.surjective x
  have hpos : 0 ≤ ρ u :=
    (hρ0 ▸ div_nonneg hδ.1.le (by norm_num) : 0 ≤ ρ 0).trans (hm.monotone u.2.1)
  have hn : ‖(ρ u : ℂ) * w / δ‖ = ρ u / δ := by
    rw [norm_div, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hpos, Real.norm_of_nonneg hδ.1.le]
  refine ((congrArg κ (hD u w)).trans (hval u _)).trans (Eq.trans ?_
    (congrArg (fun z => δ * holeTurn (fun _ : Fin 1 => 1) 1 (z / δ)) (hval u w)).symm)
  simp only [holeTurn_single, hn, Circle.coe_mul]
  field_simp

/-- **The disc has no slots.** -/
def discSlots {u : emptyObj 1 ⟶ CobBicat.of circle} {κ : BordismB.carrier u → ℂ}
    {τ : BordismB.carrier u → BordismB.carrier u} (h : IsStandardDisc u κ)
    (hτ : ∀ d, κ (τ d) = conj (κ d)) : Slotted u id where
  num := 0
  slot := isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier)
  dir := isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier)
  refl := τ
  slot_lt := isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier)
  isReflection :=
    { involutive := fun d => h.1.1 (by rw [hτ, hτ, Complex.conj_conj])
      inCollar_eq := fun _ => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier)
      outCollar_eq := fun t w => h.1.1 (by
        refine (hτ _).trans (((congrArg conj (h.outCollar_eq_polar (t, w))).trans ?_).trans
          (h.outCollar_eq_polar (t, (Inv.inv : Circle → Circle) w)).symm)
        simp only [polar, map_add, map_mul, Complex.conj_ofReal, map_zero]
        exact congrArg (0 + _ * ·) (Circle.coe_inv_eq_conj w).symm) }
  exists_picture := by
    filter_upwards with δ
    exact ⟨κ, h.isAxialModel _ _ _, hτ, fun p _ => h.outCollar_eq_polar p⟩

end FurtherProofs.PlanarBook
