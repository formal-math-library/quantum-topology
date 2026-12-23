/-
The map which draws the braiding of the pair of pants.
-/
import Canon.Lemmas.BordismPresentation.Model.Balance
import Canon.Lemmas.BordismPresentation.Model.MotionClass
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.LetterIsotopy
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotMark
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPants

/-!
# The braiding in the pictures

The braiding of the circle exchanges the two circles at the legs of the pair of pants by a
clockwise half twist.  It is drawn by the map of the letter of a braid word.

## Main results

* `PlanarBook.draws_braid`: the map which draws the braiding.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model DefectTQFT.SurgeryHQFT.OpenBook
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg)
open PlanarDomain
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.PlanarBook

variable {m : CobBicat.sum (CobBicat.of circle) (CobBicat.of circle) ⟶ CobBicat.of circle}
  {ι : BordismB.carrier m → ℂ} {σ : BordismB.carrier m → BordismB.carrier m}

/-- The exchange of the two circles at the legs of the pair of pants. -/
def legMark : Marked (companion legSwap) (Sum.map circleConj circleConj)
    (Sum.map circleConj circleConj) :=
  Marked.ofTight legSwap (involutive_sumMap involutive_circleConj involutive_circleConj) fun x => by
    rcases x with x | x <;> rfl

/-- **The braiding is drawn by the letter of a braid word.** -/
theorem draws_braid (hs : IsStandardPants m ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    {β : m ⟶ companion legSwap ≫ m}
    (hβ : (BordismBicat.monoidalCells 1).IsCircleBraiding (A := CobBicat.of circle) m ι β) :
    Draws (pantsSlots hs hσ) ((pantsSlots hs hσ).behind legMark) β
      (letterTurn (n := 2) (0, true) 1) := by
  obtain ⟨h, hh, T, hT, rfl⟩ := exists_eq_halfTwist_of_isCircleBraiding hs hβ
  obtain ⟨K, K', hK, hK', hinv, hK0, hK1, hKf, hKd⟩ := exists_isotopy_letterTurn hh
  refine Draws.of_eventually ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with δ hδ
  have h0 : (0 : ℝ) < δ := hδ.1
  have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.1.ne'
  obtain ⟨F, hF, hF', hFh⟩ := exists_pantsPlane hδ.1 hδ.2
  have hκ := isPicture_pants hs hσ h0 hF hF'
  have hκ' := IsPicture.behind (t := pantsSlots hs hσ) legMark
    (p := CollarDiffeo.refl (companion legSwap)) (fun _ => rfl) hκ
  have hax := hκ'.isAxialModel
  rw [show (fun y => (pantsSlots hs hσ).dir (legMark.tight.1 y)) = Sum.elim id id from
    funext fun y => by rcases y with y | y <;> rfl] at hax
  let P := T.trans (absorbDiffeo legSwap m).symm
  let cen (y : (circle.sum circle).carrier) : ℂ :=
    ((δ * (Sum.elim (fun _ => 0) (fun _ => 1) y : ℕ) : ℝ) : ℂ)
  have scale : ∀ {A B : ℝ × ℂ → ℂ} (s : ℝ), (∀ z, A (s, B (s, z)) = z) → ∀ z,
      (δ : ℂ) * A (s, δ * B (s, z / δ) / δ) = z := fun s h z => by
    rw [mul_div_cancel_left₀ _ hδ', h, mul_div_cancel₀ _ hδ']
  have smooth : ∀ {A : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ A →
      ContDiff ℝ ∞ fun x : ℝ × ℂ => (δ : ℂ) * A (x.1, x.2 / δ) := fun h =>
    contDiff_const.mul (h.comp (contDiff_fst.prodMk (contDiff_snd.div_const _)))
  have hfix : ∀ s z, 1 / 2 ≤ ‖z‖ → (δ : ℂ) * K (s, z / δ) = z := fun s z hz => by
    rw [hKf, mul_div_cancel₀ _ hδ']
    have h₁ := norm_sub_le (z / δ - 1 / 2) (-(1 / 2))
    rw [sub_neg_eq_add, sub_add_cancel, norm_div, Complex.norm_real,
      Real.norm_of_nonneg h0.le] at h₁
    have h₂ : 4 ≤ ‖z‖ / δ := (le_div_iff₀ h0).2 (by linarith [hδ.2])
    norm_num at h₁ ⊢
    linarith
  have hdisc : ∀ y s v, ‖v‖ ≤ δ / 10 →
      (δ : ℂ) * K (s, (cen y + v) / δ) = cen (legSwap.1 y) + v := fun y s v hv => by
    have hv' : ‖v / δ‖ ≤ 1 / 10 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ h0]
      linarith
    have e₁ : ((δ * (0 : ℕ) : ℝ) : ℂ) = 0 := by simp
    have e₂ : ((δ * (1 : ℕ) : ℝ) : ℂ) = δ := by simp
    rcases y with y | y
    · refine Eq.trans ?_ (congrArg (· + v) e₂.symm)
      simp only [cen, Sum.elim_inl, e₁, zero_add, (hKd s _ hv').1]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hδ']
    · refine Eq.trans ?_ (congrArg (· + v) e₁.symm)
      simp only [cen, Sum.elim_inr, e₂, add_div, div_self hδ', (hKd s _ hv').2, zero_add]
      rw [mul_div_cancel₀ _ hδ']
  obtain ⟨L, hL, hLl⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy
    (smooth (A := fun x => turn (n := 2) [(0, true)] x.1 x.2)
      (contDiff_turn _ contDiff_fst contDiff_snd))
    (smooth (A := fun x => turnInv (n := 2) [(0, true)] x.1 x.2)
      (contDiff_turnInv _ contDiff_fst contDiff_snd))
    (fun s z => ⟨scale (A := fun x => turnInv (n := 2) [(0, true)] x.1 x.2)
        (B := fun x => turn (n := 2) [(0, true)] x.1 x.2) s (turnInv_turn _ s) z,
      scale (A := fun x => turn (n := 2) [(0, true)] x.1 x.2)
        (B := fun x => turnInv (n := 2) [(0, true)] x.1 x.2) s (turn_turnInv _ s) z⟩)
    fun z => by rw [turn_zero, mul_div_cancel₀ _ hδ']
  have hL' : ∀ z, L z = δ * K (0, z / δ) := fun z => by rw [hLl, hK0]; rfl
  obtain ⟨A, ψ, hA, hψ⟩ := hκ.isAxialModel.exists_isMappingCylinder hax (s := δ / 10)
    (k := 1) (by positivity) (by linarith) one_pos (one_mul _) hL
    (fun z hz => (hL' z).trans (hfix 0 z hz)) fun y z hz => by
      rw [hL', one_smul]
      have e := hdisc y 0 _ hz
      rw [add_sub_cancel] at e
      exact e
  obtain ⟨Q, hQ, -⟩ := hA.exists_eq_ofDiffeo
  refine ⟨_, _, hκ, hκ', Q, ?_, fun x => ?_⟩
  · refine BordismPresentation.Motion.ofDiffeo_eq_of_planeIsotopy (cen := cen) (ι := F ∘ ι)
      (a := δ / 10) (R := 1 / 2) hax (by positivity) (by linarith) (by norm_num) (smooth hK)
      (smooth hK')
      (fun s z => ⟨scale s (fun z => (hinv s z).1) z, scale s (fun z => (hinv s z).2) z⟩)
      hfix hdisc (p := Q) (q := P) (fun x => ?_) fun x => ?_
    · rw [hQ, hψ, hL']
    · exact (congrArg (F ∘ ι) (absorbMark_refl m (P x))).trans ((congrArg (F ∘ ι)
        ((absorbDiffeo legSwap m).apply_symm_apply (T x))).trans ((congrArg F (hT x)).trans
          ((hFh hh (ι x)).trans (congrArg ((δ : ℂ) * ·) (hK1 _).symm))))
  · rw [hQ, hψ, hL', hK0]

end FurtherProofs.PlanarBook
