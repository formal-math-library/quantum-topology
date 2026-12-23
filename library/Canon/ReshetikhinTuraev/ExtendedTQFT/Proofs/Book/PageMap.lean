/-
The page of the product of circles with a capped waist, and the monodromies of framed pure braids.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.AxisHole
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotAction
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPage

/-!
# The page and its monodromies

The product of `n + 2` circles with a capped waist is the page of an open book, and the 2-cells of
the framed pure braids are the monodromies of the page.

## Main results

* `PlanarBook.exists_homeomorph_page`: an axial model with its holes at the slots is a page.
* `PlanarBook.exists_pageMap`: the page of the product of circles with a capped waist.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold BordismB BordismB.TwoBordism DefectTQFT.SurgeryHQFT.OpenBook
open BordismPresentation.Model

noncomputable section

namespace FurtherProofs.PlanarBook

/-- An axial model with its holes at the slots is a page. -/
theorem exists_homeomorph_page {M : ClosedOrientedManifold 1} {W : BordismB M circle}
    {κ : W.carrier → ℂ} {slot : M.carrier → ℕ} {dir : M.carrier → Circle} {N : ℕ}
    (h : IsAxialModel W κ (fun y => ((slot y : ℂ) + 9) / (N + 9)) dir (1 / (20 * (N + 9))))
    (hs : ∀ y, slot y < N) (hs' : ∀ k < N, ∃ y, slot y = k) :
    ∃ χ : W.carrier ≃ₜ page N, (∀ x, (χ x : ℂ) = (N + 9) * κ x - 9) ∧
      W.IsPlanarEmbedding (fun x => (χ x : ℂ)) ∧
      (∀ w : Circle, (χ (W.outCollar (halfLineMk 0, w)) : ℂ) = ringPoint (N + 9) w) ∧
      ∀ x, (∃ k : Fin N, ‖(χ x : ℂ) - k.val‖ = 1 / 20) ↔ ∃ y, x = W.inCollar (halfLineMk 0, y) := by
  have h9 : (0 : ℝ) < N + 9 := by positivity
  have h9' : (N : ℂ) + 9 ≠ 0 := by exact_mod_cast h9.ne'
  set g : W.carrier → ℂ := fun x => (N + 9) * κ x - 9 with hg
  have hg' : g = PlaneDiffeo.affineHomeomorph (0 : ℂ) (-9) (N + 9) h9.ne' ∘ κ := by
    funext x
    rw [hg, Function.comp_apply, PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]
    push_cast
    ring
  have hp : W.IsPlanarEmbedding g :=
    hg' ▸ h.isPlanarEmbedding.comp_isOrientedDiffeo
      (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph 0 (-9) h9)
  have hslot : ∀ x y, g x - slot y = (N + 9) * (κ x - ((slot y : ℂ) + 9) / (N + 9)) := fun x y => by
    rw [hg]
    field_simp
    ring
  have hn : ∀ z : ℂ, ‖((N : ℂ) + 9) * z‖ = (N + 9) * ‖z‖ := fun z => by
    rw [norm_mul, show (N : ℂ) + 9 = ((N + 9 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg h9.le]
  have hu : ∀ z : ℂ, ‖z / (N + 9)‖ = ‖z‖ / (N + 9) := fun z => by
    rw [eq_div_iff h9.ne', mul_comm, ← hn, mul_div_cancel₀ _ h9']
  have hball : ∀ (z : ℂ) y, (z + 9) / (N + 9) ∈ Metric.ball (((slot y : ℂ) + 9) / (N + 9))
      (1 / (20 * (N + 9))) ↔ ‖z - slot y‖ < 1 / 20 := fun z y => by
    rw [mem_ball_iff_norm, ← sub_div, add_sub_add_right_eq_sub, hu, ← div_div,
      div_lt_div_iff_of_pos_right h9]
  have hr : range g = page N := by
    ext z
    have h₁ : z ∈ range g ↔ (z + 9) / (N + 9) ∈ range κ := exists_congr fun x => by
      rw [hg, eq_div_iff h9', sub_eq_iff_eq_add, mul_comm]
    rw [h₁, h.range_eq, mem_sdiff, mem_closedBall_zero_iff, hu, div_le_one h9, mem_iUnion,
      not_exists]
    refine and_congr_right' ⟨fun hz k => ?_, fun hz y => ?_⟩
    · obtain ⟨y, hy⟩ := hs' k k.isLt
      exact hy ▸ not_lt.1 fun h₂ => hz y ((hball z y).2 h₂)
    · exact fun h₂ => (hz ⟨slot y, hs y⟩).not_gt ((hball z y).1 h₂)
  have hout : ∀ w : Circle, g (W.outCollar (halfLineMk 0, w)) = ringPoint (N + 9) w := fun w => by
    obtain ⟨ε, hε, he⟩ := h.outCollar_eq
    have h0 : halfLineCoord (halfLineMk 0) = 0 := by simp
    have h₀ : κ (W.outCollar (halfLineMk 0, w)) = w := by
      rw [he _ w (h0.trans_lt hε), h0, neg_zero, PlanarDomain.polar_zero_right, zero_add,
        Complex.ofReal_one, one_mul]
    refine (congrArg (fun z : ℂ => (N + 9) * z - 9) h₀).trans ?_
    rw [ringPoint]
    push_cast
    ring
  let χ : W.carrier ≃ₜ page N :=
    (hp.2.1.continuous.isClosedEmbedding hp.1).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hr)
  refine ⟨χ, fun _ => rfl, hp, fun w => ?_, fun x => ⟨?_, ?_⟩⟩
  · exact hout w
  · rintro ⟨k, hk⟩
    have hb : x ∈ (𝓡∂ 2).boundary W.carrier := by
      by_contra hb
      have h₁ := mem_interior_range_of_notMem_boundary hp hb
      have h₂ : page N ⊆ (Metric.ball (k.val : ℂ) (1 / 20))ᶜ := fun p hp hp' =>
        (hp.2 k).not_gt (mem_ball_iff_norm.1 hp')
      have h₃ := interior_mono h₂ (hr ▸ h₁)
      rw [interior_compl, closure_ball _ (by norm_num)] at h₃
      exact h₃ (mem_closedBall_iff_norm.2 hk.le)
    rw [show (𝓡∂ 2).boundary W.carrier = _ from W.boundary_eq] at hb
    rcases hb with hb | hb
    · exact (mem_image_halfLine_zero_iff _ x).1 hb
    · obtain ⟨w, rfl⟩ := (mem_image_halfLine_zero_iff _ x).1 hb
      have h₁ := norm_add_nine_lt_of_near (hk.trans_le (by norm_num))
      exact absurd ((congrArg (‖· + 9‖) (hout w)).trans (norm_ringPoint_add h9.le w)) h₁.ne
  · rintro ⟨y, rfl⟩
    refine ⟨⟨slot y, hs y⟩, ?_⟩
    change ‖g _ - slot y‖ = _
    rw [hslot, hn, h.inCollar_zero, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp

section Product

open CategoryTheory Bicategory ReshetikhinTuraev.BookValue

variable {I : BuildInput}

/-- **The page of the product of circles with a capped waist.**  The actions of the framed pure
braids on the product are the monodromies of one page, whose outer circle is the new circle. -/
theorem exists_pageMap (hI : I.IsCircleInput) (n : ℕ) :
    ∃ χ : (glue (product I.data (n + 2)) I.data.counit).carrier → ℂ,
      Continuous χ ∧ Injective χ ∧ range χ = page (n + 1) ∧
      (∀ p, χ p ∈ pageInterior (n + 1) ↔
        ∀ x, (glue (product I.data (n + 2)) I.data.counit).inCollar (halfLineMk 0, x) ≠ p) ∧
      (∃ p ∉ range (glue (product I.data (n + 2)) I.data.counit).inCollar,
        (∀ k : Fin (n + 1), 1 / 12 < ‖χ p - k.val‖) ∧
        (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) ∞ χ q) ∧
        (glue (product I.data (n + 2)) I.data.counit).orientation.PreservesAt
          PlanarDomain.planeOrientation χ p) ∧
      (∀ k : Fin (n + 1), ∃ p, ‖χ p - k.val‖ ∈ Ioo (1 / 20 : ℝ) (1 / 2) ∧
        MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) χ p ∧
        (glue (product I.data (n + 2)) I.data.counit).orientation.PreservesAt
          PlanarDomain.planeOrientation χ p) ∧
      ∀ b : Monodromy n, ∃ L : CollarDiffeo (N := circle) (product I.data (n + 2))
          (product I.data (n + 2)),
        (lift I.data (b.cell I.data)).hom = Class.ofDiffeo L ∧
        ∀ p, χ (glueDiffeo L (CollarDiffeo.refl I.data.counit) p) =
          framedMonodromy b.word b.framing (χ p) := by
  obtain ⟨ρ, s, hs, hs', hb⟩ := exists_slotted_product hI n
  obtain ⟨κ, hκ, hL⟩ := s.exists_pageModel hs n.succ_pos
  obtain ⟨χ, hχκ, hp, hout, hin⟩ := exists_homeomorph_page (W := productSurface I (n + 1)) hκ
    (fun y => (s.slot_lt y).trans_eq hs) hs'
  obtain ⟨ξ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_page hI χ hout hin
  refine ⟨ξ, h₁, h₂, h₃, h₄, h₅, fun k => ?_, fun b => ?_⟩
  · have hk : ‖(k.val + 1 / 4 : ℂ) - k.val‖ = 1 / 4 := by
      rw [add_sub_cancel_left]
      norm_num
    have hlt : ‖(k.val + 1 / 4 : ℂ) + 9‖ < (n + 1 : ℕ) + 35 / 4 := not_le.1 fun h => by
      linarith [lt_norm_sub_slot h k]
    have hm : (k.val + 1 / 4 : ℂ) ∈ page (n + 1) := ⟨by linarith, fun j => by
      rcases eq_or_ne j.val k.val with hj | hj
      · rw [hj, hk]
        norm_num
      · exact le_trans (by norm_num) (norm_sub_slot_ge hk.le hj)⟩
    have hx : (χ (χ.symm ⟨_, hm⟩) : ℂ) = k.val + 1 / 4 := by rw [χ.apply_symm_apply]
    obtain ⟨p, hξ, hd, ho⟩ := h₆ (χ.symm ⟨_, hm⟩) (by rwa [hx])
      (hp.2.1.mdifferentiable (by simp) _) (hp.preserves _)
    refine ⟨p, ?_, hd, ho⟩
    rw [hξ, hx, hk]
    norm_num
  · obtain ⟨L, hbL, hL'⟩ := hL (hb b) (isSlotMap_framedMonodromy b.word b.framing)
    refine h₇ _ L _ _ hbL fun x => ?_
    rw [hχκ, hχκ, hL']

end Product

end FurtherProofs.PlanarBook
