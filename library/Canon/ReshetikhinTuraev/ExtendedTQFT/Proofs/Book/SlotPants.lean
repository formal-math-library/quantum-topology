/-
The pictures of the pair of pants.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPicture

/-!
# The slots of the pair of pants

The pair of pants has two slots.  Its pictures are chosen such that a half twist of the standard
model is a half twist in the coordinate in which the slots are the integers.

## Main definitions

* `PlanarBook.pantsSlots`: the slots of the pair of pants.

## Main results

* `PlanarBook.exists_pantsPlane`: the map of the plane from the standard model to the pictures.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg)
open PlanarDomain
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.PlanarBook

/-- A diffeomorphism of the plane conjugated by a real translation. -/
theorem exists_translated {D : ℂ ≃ₜ ℂ} (hD : PlaneDiffeo.IsOrientedDiffeo D)
    (hc : ∀ z, D (conj z) = conj (D z)) (a : ℝ) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧ (∀ z, F (conj z) = conj (F z)) ∧
      ∀ z, F (a + z) = a + D z := by
  let F := (PlaneDiffeo.affineHomeomorph (a : ℂ) 0 1 one_ne_zero).trans
    (D.trans (PlaneDiffeo.affineHomeomorph 0 (a : ℂ) 1 one_ne_zero))
  have e : ∀ z, F z = a + D (z - a) := fun z => by
    simp [F, PlaneDiffeo.affineHomeomorph_apply]
  refine ⟨F, (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph _ _ one_pos).trans
    (hD.trans (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph _ _ one_pos)), fun z => ?_,
    fun z => ?_⟩
  · rw [e, e, (starRingEnd ℂ).map_add, ← hc, (starRingEnd ℂ).map_sub, Complex.conj_ofReal]
  · rw [e, add_sub_cancel_left]

/-- Equal shrinkings about the two holes of the standard model commute with the half twists. -/
theorem exists_shrink : ∃ F : ℂ ≃ₜ ℂ, IsRealDiffeo (1 / 2) F ∧
    (∀ v : ℂ, ‖v‖ ≤ 1 / 10 → F (-1 / 4 + v) = -1 / 4 + (3 / 10 : ℝ) • v ∧
      F (1 / 4 + v) = 1 / 4 + (3 / 10 : ℝ) • v) ∧
    ∀ {h : ℂ → ℂ}, IsPlanarHalfTwist (-1) h → ∀ z, F (h z) = h (F z) := by
  obtain ⟨D, hD, hDs, hDf, hDc, -⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0
    (c := 3 / 10) (ρ := 1 / 10) (R := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at hDs hDf
  have hDb : ∀ v : ℂ, ‖v‖ ≤ 1 / 8 → ‖D v‖ ≤ 1 / 8 := fun v hv => by
    by_contra hcon
    rw [D.injective (hDf _ (not_le.1 hcon).le)] at hcon
    exact hcon hv
  obtain ⟨F, hF, hFc, hFD⟩ := exists_translated hD hDc (-1 / 4)
  obtain ⟨G, hG, hGc, hGD⟩ := exists_translated hD hDc (1 / 4)
  push_cast at hFD hGD
  have hFf : ∀ z : ℂ, 1 / 8 ≤ ‖z + 1 / 4‖ → F z = z := fun z hz => by
    have e := hFD (z + 1 / 4)
    rw [hDf _ hz] at e
    convert e using 2 <;> ring
  have hGf : ∀ z : ℂ, 1 / 8 ≤ ‖z - 1 / 4‖ → G z = z := fun z hz => by
    have e := hGD (z - 1 / 4)
    rw [hDf _ hz] at e
    convert e using 2 <;> ring
  have far : ∀ v : ℂ, ‖v‖ ≤ 1 / 8 → 1 / 8 ≤ ‖-1 / 4 + v - 1 / 4‖ ∧ 1 / 8 ≤ ‖1 / 4 + v + 1 / 4‖ :=
    fun v hv => by
      have h₁ := norm_sub_le v (-1 / 4 + v - 1 / 4)
      have h₂ := norm_sub_le (1 / 4 + v + 1 / 4) v
      rw [show v - (-1 / 4 + v - 1 / 4) = 1 / 2 by ring] at h₁
      rw [show 1 / 4 + v + 1 / 4 - v = 1 / 2 by ring] at h₂
      norm_num at h₁ h₂
      constructor <;> linarith
  have left : ∀ v : ℂ, ‖v‖ ≤ 1 / 8 → (F.trans G) (-1 / 4 + v) = -1 / 4 + D v := fun v hv => by
    rw [Homeomorph.trans_apply, hFD, hGf _ (far _ (hDb v hv)).1]
  have right : ∀ v : ℂ, ‖v‖ ≤ 1 / 8 → (F.trans G) (1 / 4 + v) = 1 / 4 + D v := fun v hv => by
    rw [Homeomorph.trans_apply, hFf _ (far v hv).2, hGD]
  have out : ∀ z : ℂ, 1 / 8 ≤ ‖z + 1 / 4‖ → 1 / 8 ≤ ‖z - 1 / 4‖ → (F.trans G) z = z :=
    fun z h₁ h₂ => by rw [Homeomorph.trans_apply, hFf z h₁, hGf z h₂]
  have out' : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → 1 / 8 ≤ ‖z + 1 / 4‖ ∧ 1 / 8 ≤ ‖z - 1 / 4‖ := fun z hz => by
    have h₁ := norm_sub_le (z + 1 / 4) (1 / 4)
    have h₂ := norm_add_le (z - 1 / 4) (1 / 4)
    rw [add_sub_cancel_right] at h₁
    rw [sub_add_cancel] at h₂
    norm_num at h₁ h₂
    constructor <;> linarith
  refine ⟨F.trans G, ⟨hF.trans hG, fun z => (congrArg G (hFc z)).trans (hGc _),
    fun z hz => out z (out' z hz).1 (out' z hz).2⟩, fun v hv => ?_, fun {h} hh z => ?_⟩
  · rw [left v (by linarith), right v (by linarith), hDs v hv]
    exact ⟨rfl, rfl⟩
  · rcases le_or_gt ‖z + 1 / 4‖ (1 / 8) with h₁ | h₁
    · obtain ⟨v, rfl⟩ : ∃ v, z = -1 / 4 + v := ⟨z + 1 / 4, by ring⟩
      rw [show -1 / 4 + v + 1 / 4 = v by ring] at h₁
      rw [(hh.apply_discs v h₁).1, right v h₁, left v h₁, (hh.apply_discs _ (hDb v h₁)).1]
    rcases le_or_gt ‖z - 1 / 4‖ (1 / 8) with h₂ | h₂
    · obtain ⟨v, rfl⟩ : ∃ v, z = 1 / 4 + v := ⟨z - 1 / 4, by ring⟩
      rw [add_sub_cancel_left] at h₂
      rw [(hh.apply_discs v h₂).2, right v h₂, left v h₂, (hh.apply_discs _ (hDb v h₂)).2]
    obtain ⟨H, -, hH⟩ := hh.exists_isOrientedDiffeo
    rw [out z h₁.le h₂.le]
    refine out _ (not_lt.1 fun h₃ => ?_) (not_lt.1 fun h₃ => ?_)
    · have e := (hh.apply_discs _ h₃.le).2
      rw [show -1 / 4 + (h z + 1 / 4) = h z by ring, ← hH (_ + _), ← hH z] at e
      rw [← H.injective e, add_sub_cancel_left, hH] at h₂
      linarith
    · have e := (hh.apply_discs _ h₃.le).1
      rw [add_sub_cancel, ← hH (_ + _), ← hH z] at e
      rw [← H.injective e, hH, show -1 / 4 + (h z - 1 / 4) + 1 / 4 = h z - 1 / 4 by ring] at h₁
      linarith

/-- The disc of radius `1 / 2` shrunk to the disc about the two slots. -/
theorem exists_spread {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 8) : ∃ F : ℂ ≃ₜ ℂ,
    IsRealDiffeo (3 / 4) F ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → F z = δ * (1 / 2 + 2 * z) := by
  obtain ⟨D, hD, hDs, hDf, hDc, -⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0
    (c := 2 * δ) (ρ := 1 / 2) (R := 3 / 4) (by linarith) (by norm_num) (by norm_num) (by linarith)
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at hDs hDf
  obtain ⟨F, hF, hFs, -, -⟩ := exists_slide 0 (δ / 2) (r := δ) (R := 2 * δ) (S := 3 / 4) h0
    (by linarith) (by rw [abs_zero]; linarith) (by rw [zero_add, abs_of_pos] <;> linarith)
  have hD' : IsRealDiffeo (3 / 4) D := ⟨hD, hDc, hDf⟩
  refine ⟨D.trans F, hD'.trans hF, fun z hz => ?_⟩
  rw [Homeomorph.trans_apply, hDs z hz, hFs]
  · rw [Complex.real_smul]
    push_cast
    ring
  · rw [Complex.ofReal_zero, sub_zero, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith

/-- **The map of the plane from the standard model of the pair of pants to its pictures.**  It
carries a half twist to a half twist about the slots. -/
theorem exists_pantsPlane {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 8) : ∃ F : ℂ ≃ₜ ℂ,
    IsRealDiffeo (3 / 4) F ∧
    (∀ v : ℂ, ‖v‖ ≤ 1 / 10 → F (-1 / 4 + v) = (3 / 5 * δ : ℝ) • v ∧
      F (1 / 4 + v) = δ + (3 / 5 * δ : ℝ) • v) ∧
    ∀ {h : ℂ → ℂ}, IsPlanarHalfTwist (-1) h →
      ∀ z, F (h z) = δ * (1 / 2 + 2 * h ((F z / δ - 1 / 2) / 2)) := by
  obtain ⟨G, hG, hGs, hGh⟩ := exists_shrink
  obtain ⟨A, hA, hAs⟩ := exists_spread h0 h1
  have hδ : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have small : ∀ c v : ℂ, ‖c‖ = 1 / 4 → ‖v‖ ≤ 1 / 10 → ‖c + (3 / 10 : ℝ) • v‖ ≤ 1 / 2 :=
    fun c v hc hv => (norm_add_le _ _).trans (by
      rw [hc, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith)
  refine ⟨G.trans A, IsRealDiffeo.trans ⟨hG.1, hG.2, fun z hz => hG.3 z (by linarith)⟩ hA,
    fun v hv => ⟨?_, ?_⟩, fun {h} hh z => ?_⟩
  · rw [Homeomorph.trans_apply, (hGs v hv).1, hAs _ (small _ v (by norm_num) hv), Complex.real_smul,
      Complex.real_smul]
    push_cast
    ring
  · rw [Homeomorph.trans_apply, (hGs v hv).2, hAs _ (small _ v (by norm_num) hv), Complex.real_smul,
      Complex.real_smul]
    push_cast
    ring
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hGh hh]
    generalize G z = w
    rcases le_or_gt ‖w‖ (1 / 2) with hw | hw
    · obtain ⟨H, -, hH⟩ := hh.exists_isOrientedDiffeo
      have hw' : ‖h w‖ ≤ 1 / 2 := by
        by_contra hcon
        have e := hh.apply_outside _ (not_le.1 hcon).le
        rw [← hH (h w), ← hH w] at e
        rw [← hH, H.injective e] at hcon
        exact hcon hw
      rw [hAs _ hw', hAs _ hw, mul_div_cancel_left₀ _ hδ]
      congr 4
      ring
    · rw [hh.apply_outside _ hw.le, hh.apply_outside]
      · field_simp
        ring
      · by_contra hcon
        have e := hAs _ (not_le.1 hcon).le
        rw [show (δ : ℂ) * (1 / 2 + 2 * ((A w / δ - 1 / 2) / 2)) = A w by field_simp; ring] at e
        rw [A.injective e] at hcon
        linarith

variable {m : CobBicat.sum (CobBicat.of circle) (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {σ : BordismB.carrier m → BordismB.carrier m}

/-- The map of the plane gives the pictures of the pair of pants. -/
theorem isPicture_pants (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p)) {δ : ℝ}
    (h0 : 0 < δ) {F : ℂ ≃ₜ ℂ} (hF : IsRealDiffeo (3 / 4) F)
    (hF' : ∀ v : ℂ, ‖v‖ ≤ 1 / 10 → F (-1 / 4 + v) = (3 / 5 * δ : ℝ) • v ∧
      F (1 / 4 + v) = δ + (3 / 5 * δ : ℝ) • v) :
    IsPicture m (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id id) σ δ (F ∘ ι) := by
  refine ⟨(congrArg (IsAxialModel _ _ _ _) ?_).mpr (isAxialModel_comp (s := 1 / 10)
    (k := 3 / 5 * δ) hs.isAxialModel (by norm_num) hF (by norm_num) (by norm_num) (by positivity)
    ?_), fun x => (congrArg F (hσ x)).trans (hF.conj_eq _), fun p hp => ?_⟩
  · ring
  · rintro (y | y) z hz
    · simp only [Sum.elim_inl] at hz ⊢
      have e := (hF' _ hz).1
      rw [add_sub_cancel] at e
      simp [e]
    · simp only [Sum.elim_inr] at hz ⊢
      have e := (hF' _ hz).2
      rw [add_sub_cancel] at e
      simp [e]
  · refine (congrArg F (hs.outCollar_eq_polar p)).trans (hF.eq_of_le _ ?_)
    rw [← sub_zero (polar 0 1 (-halfLineCoord p.1, p.2)), norm_polar_sub 0 one_pos, one_mul,
      kappa, Real.arctan_neg, neg_div]
    have h := Real.arctan_strictMono.monotone (hp.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))
    rw [Real.arctan_one] at h
    have h' : Real.arctan (halfLineCoord p.1) / Real.pi ≤ 1 / 4 :=
      (div_le_iff₀ Real.pi_pos).2 (by linarith)
    linarith

/-- **The pair of pants has two slots.** -/
def pantsSlots (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p)) :
    Slotted m (Sum.map circleConj circleConj) where
  num := 2
  slot := Sum.elim (fun _ => 0) fun _ => 1
  dir := Sum.elim id id
  refl := σ
  slot_lt y := by rcases y with y | y <;> norm_num
  isReflection := isReflection_pants hs hσ
  exists_picture := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
    obtain ⟨F, hF, hF', -⟩ := exists_pantsPlane hδ.1 hδ.2
    exact ⟨_, isPicture_pants hs hσ hδ.1 hF hF'⟩

end FurtherProofs.PlanarBook
