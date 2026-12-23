/-
The page of a planar surface with slots.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPicture

/-!
# The page of a surface with slots

The pictures of a planar surface with slots are small, and the scale at which a map of the plane
draws a 2-cell depends on the 2-cell.  A diffeomorphism of the plane makes the small pictures large.
So one model of the surface, with the slots at the integers and the outer circle about `-9`, draws
all 2-cells.

## Main results

* `PlanarBook.exists_magnify`: the diffeomorphism of the plane.
* `PlanarBook.Slotted.exists_pageModel`: the model.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model
open scoped ComplexConjugate Topology

noncomputable section

namespace FurtherProofs.PlanarBook

/-- **Making the slots large**: a diffeomorphism which commutes with conjugation carries the slots
at the scale `δ` to the slots of the page, pressed into the unit disc. -/
theorem exists_magnify {N : ℕ} (h0 : 0 < N) {δ : ℝ} (hδ : 0 < δ) (hN : δ * (N + 9) ≤ 1) :
    ∃ F : ℂ ≃ₜ ℂ, IsRealDiffeo ((2 * N + 17) / (2 * N + 18)) F ∧
      ∀ p ∈ slotDisc N, F (δ * p) = (p + 9) / (N + 9) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h0
  have h9 : (0 : ℝ) < N + 9 := by linarith
  have hδN : δ * N ≤ N / (N + 9) := by
    rw [le_div_iff₀ h9]
    nlinarith
  set a : ℝ := (N + 17) / (2 * (N + 9)) with ha
  have ha0 : 0 < a := by positivity
  have haN : a + N / (N + 9) / 2 = (2 * N + 17) / (2 * N + 18) := by
    rw [ha]
    field_simp
    ring
  have hlt : (N / (N + 9) : ℝ) ≤ (2 * N + 17) / (2 * N + 18) := by
    rw [div_le_div_iff₀ h9 (by linarith)]
    nlinarith
  obtain ⟨F, hF, hFt, -, -⟩ := exists_slide (δ * ((N - 1) / 2)) (a - δ * ((N - 1) / 2))
    (r := δ * (N / 2 - 1 / 8)) (R := δ * (N / 2)) (by nlinarith) (by nlinarith)
    (S := (2 * N + 17) / (2 * N + 18))
    (by rw [abs_of_nonneg (by nlinarith)]; nlinarith)
    (by rw [add_sub_cancel, abs_of_pos ha0]; linarith)
  obtain ⟨G, hG, hGd, hGf, hGc, -⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real a
    (c := 1 / (δ * (N + 9))) (ρ := δ * (N / 2 - 1 / 8)) (R := N / (N + 9) / 2) (by positivity)
    (by nlinarith) (by linarith) (by
      rw [one_div, ← div_eq_inv_mul, mul_div_mul_left _ _ hδ.ne', div_div, mul_comm,
        ← div_div, div_lt_div_iff_of_pos_right h9]
      linarith)
  refine ⟨F.trans G, hF.trans ⟨hG, hGc, fun z hz => hGf z ?_⟩, fun p hp => ?_⟩
  · have h := norm_sub_norm_le z (a : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg ha0.le] at h
    linarith
  · have h : ‖δ * p - ((δ * ((N - 1) / 2) : ℝ) : ℂ)‖ ≤ δ * (N / 2 - 1 / 8) := by
      rw [Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact mul_le_mul_of_nonneg_left (mem_slotDisc.1 hp) hδ.le
    have e : δ * p + ((a - δ * ((N - 1) / 2) : ℝ) : ℂ) - a =
        δ * p - ((δ * ((N - 1) / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    have hN' : (N : ℂ) + 9 ≠ 0 := by exact_mod_cast h9.ne'
    have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    rw [Homeomorph.trans_apply, hFt _ h, hGd _ (e ▸ h), e, ha, Complex.real_smul]
    push_cast
    field_simp
    ring

/-- **The page of a surface with slots.** -/
theorem Slotted.exists_pageModel {X : CobBicat 1} {f : X ⟶ CobBicat.of circle}
    {ρ : X.as.carrier → X.as.carrier} (s : Slotted f ρ) {N : ℕ} (hN : s.num = N) (h0 : 0 < N) :
    ∃ κ : BordismB.carrier f → ℂ,
      IsAxialModel f κ (fun y => ((s.slot y : ℂ) + 9) / (N + 9)) s.dir (1 / (20 * (N + 9))) ∧
      ∀ {η : f ⟶ f} {G : ℂ → ℂ}, Draws s s η G → IsSlotMap N G →
        ∃ L : CollarDiffeo (M := X.as) (N := circle) f f, η = Class.ofDiffeo L ∧
          ∀ x, (N + 9) * κ (L x) - 9 = G ((N + 9) * κ x - 9) := by
  subst hN
  have h9 : (s.num : ℂ) + 9 ≠ 0 := by exact_mod_cast (by positivity : s.num + 9 ≠ 0)
  -- the large pictures
  have large : ∀ {δ : ℝ} {κ : BordismB.carrier f → ℂ}, 0 < δ → δ * (s.num + 9) ≤ 1 →
      s.IsPicture δ κ → ∃ F : ℂ ≃ₜ ℂ, (∀ p ∈ slotDisc s.num, F (δ * p) = (p + 9) / (s.num + 9)) ∧
        (∀ x, F (κ (s.refl x)) = conj (F (κ x))) ∧
        IsAxialModel f (F ∘ κ) (fun y => ((s.slot y : ℂ) + 9) / (s.num + 9)) s.dir
          (1 / (20 * (s.num + 9))) := fun {δ κ} hδ hδN hκ => by
    obtain ⟨F, hF, hFd⟩ := exists_magnify h0 hδ hδN
    refine ⟨F, hFd, fun x => by rw [hκ.conj_eq, hF.conj_eq], ?_⟩
    refine (congrArg (IsAxialModel _ _ _ _) ?_).mpr
      (isAxialModel_comp (s := δ / 10) (k := 1 / (δ * (s.num + 9))) hκ.isAxialModel (by positivity)
        hF ?_ ?_ (by positivity) fun y z hz => ?_)
    · field_simp
    · rw [div_lt_one (by positivity)]
      linarith
    · linarith
    · have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
      have hp : z / δ ∈ slotDisc s.num := mem_slotDisc_of_near (s.slot_lt y) (by
        rw [show z / δ - s.slot y = (z - ((δ * s.slot y : ℝ) : ℂ)) / δ by
          push_cast; field_simp, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le,
          div_le_iff₀ hδ]
        linarith)
      have e := hFd _ hp
      rw [mul_div_cancel₀ _ hδ'] at e
      rw [e, Complex.real_smul]
      push_cast
      field_simp
      ring
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ * (s.num + 9) ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / (s.num + 9) by positivity)] with δ hδ
    exact ⟨hδ.1, (le_div_iff₀ (by positivity)).1 hδ.2⟩
  obtain ⟨δ₀, ⟨κ₀, hκ₀⟩, hδ₀⟩ := (s.exists_picture.and small).exists
  obtain ⟨F₀, hF₀, hc₀, hA₀⟩ := large hδ₀.1 hδ₀.2 hκ₀
  refine ⟨F₀ ∘ κ₀, hA₀, fun {η G} hη hG => ?_⟩
  obtain ⟨δ, ⟨hη, κ, hκ⟩, hδ⟩ := ((hη.and s.exists_picture).and small).exists
  obtain ⟨F, hF, hc, hA⟩ := large hδ.1 hδ.2 hκ
  obtain ⟨P, rfl, hP⟩ := hη κ κ hκ hκ
  obtain ⟨a, ψ, hψ, hψF⟩ := hA₀.exists_isMappingCylinder hA (s := 1) (k := 1) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith [(s.num.cast_nonneg : (0 : ℝ) ≤ _)]) one_pos
    (one_mul _) PlaneDiffeo.IsOrientedDiffeo.refl (fun _ _ => rfl) fun y z _ => by simp
  obtain ⟨Q, hQ, -⟩ := hψ.exists_eq_ofDiffeo
  have hQF : ∀ x, F (κ (Q x)) = F₀ (κ₀ x) := fun x => by
    rw [hQ]
    exact hψF x
  have hQr : ∀ x, Q (s.refl x) = s.refl (Q x) := fun x => hA.isPlanarEmbedding.1
    ((hQF _).trans ((hc₀ x).trans ((congrArg conj (hQF x)).symm.trans (hc (Q x)).symm)))
  have hQ₁ := ofDiffeo_eq_id_of_reflection hA₀ hc₀ Q hQr
  have hQ₂ := ofDiffeo_eq_id_of_reflection hA hc Q.symm fun x => Q.toDiffeomorph.injective
    ((Q.apply_symm_apply _).trans
      ((hQr _).trans (congrArg s.refl (Q.apply_symm_apply x))).symm)
  refine ⟨(Q.trans P).trans Q.symm, ?_, fun x => ?_⟩
  · rw [← Class.vcomp_ofDiffeo, ← Class.vcomp_ofDiffeo, hQ₁, hQ₂, Class.id_vcomp, Class.vcomp_id]
  · have e := hQF (Q.symm (P (Q x)))
    rw [Q.apply_symm_apply] at e
    rw [Function.comp_apply, Function.comp_apply, CollarDiffeo.trans_apply,
      CollarDiffeo.trans_apply, ← e, ← hQF]
    generalize Q x = y
    have hδ' : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.1.ne'
    by_cases hy : κ y / δ ∈ slotDisc s.num
    · have e₁ := hF _ hy
      rw [mul_div_cancel₀ _ hδ'] at e₁
      rw [hP, hF _ (hG.mem hy), e₁, mul_div_cancel₀ _ h9, mul_div_cancel₀ _ h9,
        add_sub_cancel_right, add_sub_cancel_right]
    · rw [hP, hG.eq_of_notMem _ hy, mul_div_cancel₀ _ hδ', hG.eq_of_notMem]
      intro hp
      have e₁ := hF _ hp
      rw [sub_add_cancel, mul_div_cancel_left₀ _ h9] at e₁
      rw [← F.injective e₁, mul_div_cancel_left₀ _ hδ'] at hy
      exact hy hp

end FurtherProofs.PlanarBook
