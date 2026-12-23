import Canon.Other.Proofs.Knot.Framed.Blackboard
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.PathLift
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Traced
import Canon.Other.Proofs.Skein.RibbonDrawing
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A strand of a picture is a run of the link

When a link runs along the ribbons of a picture in their directions, a strand of the picture over
a range of heights is a run of one component, up or down as the end of the strand says, and where
the strand has no double point it is traced along the link.

## Main definitions

* `Canon.Skein.RunsOnRibbons`: a link with coloured components along the ribbons of a picture.

## Main results

* `Canon.Skein.RunsOnRibbons.dirLeads`
* `Canon.Skein.RunsOnRibbons.hasDerivAt_position`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The components of the link, in their colours and directions, are the ribbons of the picture:
they cover its points, and at each point some ribbon has the colour of the component and climbs as
it does. -/
structure RunsOnRibbons (L : Link) (c : Fin L.numComponents → κ) (P : SpacePicture κ Coupon) :
    Prop where
  image : P.ribbonSet = L.image
  point : ∀ i t, ∃ d ∈ P.ribbons, d.framed.proj = L.curve i t ∧ d.colour = c i ∧
    ∃ r > (0 : ℝ), coord 1 d.direction = r * deriv (L.curve i) t 1

lemma _root_.Canon.Link.hasDerivAt_curve_apply (L : Link) (i : Fin L.numComponents) (t : ℝ)
    (j : Fin 3) : HasDerivAt (fun s => L.curve i s j) (deriv (L.curve i) t j) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    ((L.smooth i).differentiable (by simp) t).hasDerivAt

/-- Over a double point of the projection another point of the link lies above or below it. -/
lemma _root_.Canon.Link.IsDoublePoint.exists_other {L : Link} {i : Fin L.numComponents} {u : ℝ}
    (h : L.IsDoublePoint (i, u)) : ∃ z ∈ L.image, z ≠ L.curve i u ∧ z 0 = L.curve i u 0 ∧
      z 1 = L.curve i u 1 := by
  obtain ⟨⟨j, w⟩, -, hne, he⟩ := h
  refine ⟨L.curve j w, mem_iUnion.2 ⟨j, w, rfl⟩, fun e => hne ?_, congrArg Prod.fst he,
    congrArg Prod.snd he⟩
  exact L.eq_imp _ _ _ _ e

namespace RunsOnRibbons

variable {L : Link} {c : Fin L.numComponents → κ} {P : SpacePicture κ Coupon} {U : Set E}
  {n : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ} {γ : Fin n → ℝ → E}
  (h : RunsOnRibbons L c P) (hs : IsStrands (P.restrict U) e lo hi γ) {k : Fin n}

include hs in
lemma mem_region {y : ℝ} (hy : y ∈ Icc (lo k) (hi k)) :
    γ k y ∈ P.ribbonSet ∧ γ k y ∈ U := by
  obtain ⟨d, hd, he⟩ : γ k y ∈ (P.restrict U).ribbonSet := by
    rw [hs.2.2.1]
    exact mem_iUnion.2 ⟨k, y, hy, rfl⟩
  exact ⟨⟨d, hd.1, he⟩, he ▸ hd.2⟩

include h hs

/-- A point of the link is a point of the strand only where their colours agree, and there the
component climbs as the strand's end says. -/
lemma colour_and_climb {y : ℝ} (hy : y ∈ Ioo (lo k) (hi k)) {i : Fin L.numComponents} {t : ℝ}
    (hit : L.curve i t = γ k y) : c i = (e k).1 ∧
      bif (e k).2 then 0 < deriv (L.curve i) t 1 else deriv (L.curve i) t 1 < 0 := by
  obtain ⟨d, hd, hp, hc, r, hr, hdir⟩ := h.point i t
  have hU : d.framed.proj ∈ U := by
    rw [hp, hit]
    exact (mem_region hs (Ioo_subset_Icc_self hy)).2
  obtain ⟨hcol, hsgn⟩ := (hs.2.2.2 d ⟨hd, hU⟩).2 k y hy (hp.trans hit)
  refine ⟨hc.symm.trans hcol, ?_⟩
  cases hb : (e k).2 <;> simp only [hb, cond_true, cond_false, hdir] at hsgn ⊢
  · exact neg_of_mul_neg_right hsgn hr.le
  · exact pos_of_mul_pos_right hsgn hr.le

/-- A piece of a strand has a monotone parameter on one component. -/
lemma exists_parameter {u v : ℝ} (huv : u < v) (hu : lo k ≤ u) (hv : v ≤ hi k) :
    ∃ (i : Fin L.numComponents) (τ : ℝ → ℝ), ContinuousOn τ (Icc u v) ∧
      (∀ y ∈ Icc u v, L.curve i (τ y) = γ k y) ∧
      bif (e k).2 then StrictMonoOn τ (Icc u v) else StrictAntiOn τ (Icc u v) := by
  have hsub : Icc u v ⊆ Icc (lo k) (hi k) := Icc_subset_Icc hu hv
  obtain ⟨i, τ, hτ, hγ⟩ := L.exists_continuousOn_lift huv ((hs.1 k).mono hsub) fun y hy =>
    h.image ▸ (mem_region hs (hsub hy)).1
  have hf : ∀ y ∈ Icc u v, L.curve i (τ y) 1 = y := fun y hy => by
    rw [hγ y hy, hs.2.1 k y (hsub hy)]
  have hinj : InjOn τ (Icc u v) := fun y hy y' hy' e => by
    rw [← hf y hy, ← hf y' hy', e]
  have hu' : u ∈ Icc u v := left_mem_Icc.2 huv.le
  have hv' : v ∈ Icc u v := right_mem_Icc.2 huv.le
  have climb : ∀ w ∈ τ '' Ioo u v,
      bif (e k).2 then 0 < deriv (L.curve i) w 1 else deriv (L.curve i) w 1 < 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (colour_and_climb h hs ⟨hu.trans_lt hy.1, hy.2.trans_le hv⟩
      (hγ y (Ioo_subset_Icc_self hy))).2
  have hcont : ∀ a b, ContinuousOn (fun s => L.curve i s 1) (Icc a b) := fun a b s _ =>
    (L.hasDerivAt_curve_apply i s 1).continuousAt.continuousWithinAt
  refine ⟨i, τ, hτ, hγ, ?_⟩
  rcases hτ.strictMonoOn_of_injOn_Icc' huv.le hinj with hm | hm
  · have hlt := hm hu' hv' huv
    obtain ⟨w, hw, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => L.curve i s 1) _ hlt
      (hcont _ _) fun s _ => L.hasDerivAt_curve_apply i s 1
    have := climb w (intermediate_value_Ioo huv.le hτ hw)
    rw [hf u hu', hf v hv'] at hslope
    have hpos : 0 < deriv (L.curve i) w 1 :=
      hslope ▸ div_pos (sub_pos.2 huv) (sub_pos.2 hlt)
    cases hb : (e k).2 <;> simp only [hb, cond_true, cond_false] at this ⊢
    exacts [absurd this hpos.not_gt, hm]
  · have hlt := hm hu' hv' huv
    obtain ⟨w, hw, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => L.curve i s 1) _ hlt
      (hcont _ _) fun s _ => L.hasDerivAt_curve_apply i s 1
    have := climb w (intermediate_value_Ioo' huv.le hτ hw)
    rw [hf u hu', hf v hv'] at hslope
    have hneg : deriv (L.curve i) w 1 < 0 :=
      hslope ▸ div_neg_of_neg_of_pos (sub_neg.2 huv) (sub_pos.2 hlt)
    cases hb : (e k).2 <;> simp only [hb, cond_true, cond_false] at this ⊢
    exacts [hm, absurd this hneg.not_gt]

/-- A piece of a strand without double point inside is a run of the link in the direction of its
end. -/
theorem dirLeads {u v : ℝ} (huv : u < v) (hu : lo k ≤ u) (hv : v ≤ hi k)
    (hfree : ∀ y ∈ Ioo u v, L.IsSimplePoint (γ k y)) :
    L.DirLeads (e k).2 (γ k u) (γ k v) := by
  obtain ⟨i, τ, hτ, hγ, hm⟩ := exists_parameter h hs huv hu hv
  have hu' : u ∈ Icc u v := left_mem_Icc.2 huv.le
  have hv' : v ∈ Icc u v := right_mem_Icc.2 huv.le
  cases hb : (e k).2 <;> simp only [hb, cond_true, cond_false] at hm
  · refine ⟨i, τ v, τ u, hm hu' hv' huv, hγ v hv', hγ u hu', fun w hw => ?_⟩
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo' huv.le hτ hw
    exact hfree y hy i _ (hγ y (Ioo_subset_Icc_self hy))
  · refine ⟨i, τ u, τ v, hm hu' hv' huv, hγ u hu', hγ v hv', fun w hw => ?_⟩
    obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo huv.le hτ hw
    exact hfree y hy i _ (hγ y (Ioo_subset_Icc_self hy))

/-- The position of a strand moves with the height by the slope of the component through it. -/
theorem hasDerivAt_position {y : ℝ} (hy : y ∈ Ioo (lo k) (hi k)) {i : Fin L.numComponents} {t : ℝ}
    (hit : L.curve i t = γ k y) :
    HasDerivAt (fun y => γ k y 0) (deriv (L.curve i) t 0 / deriv (L.curve i) t 1) y := by
  obtain ⟨j, τ, hτ, hγ, -⟩ := exists_parameter h hs (hy.1.trans hy.2) le_rfl le_rfl
  obtain ⟨rfl, m, rfl⟩ :=
    L.eq_imp _ _ _ _ ((hγ y (Ioo_subset_Icc_self hy)).trans hit.symm)
  have hsh := L.deriv_shadow_add_int j (τ y) m
  rw [L.deriv_shadow, L.deriv_shadow, Prod.mk.injEq] at hsh
  rw [hsh.1, hsh.2]
  have hne : deriv (L.curve j) (τ y) 1 ≠ 0 := by
    have := (colour_and_climb h hs hy (hγ y (Ioo_subset_Icc_self hy))).2
    cases hb : (e k).2 <;> rw [hb] at this
    exacts [ne_of_lt this, ne_of_gt this]
  have hev : ∀ᶠ z in 𝓝 y, z ∈ Icc (lo k) (hi k) := Icc_mem_nhds hy.1 hy.2
  have hτ' : HasDerivAt τ (deriv (L.curve j) (τ y) 1)⁻¹ y :=
    (L.hasDerivAt_curve_apply j (τ y) 1).of_local_left_inverse
      (hτ.continuousAt (Icc_mem_nhds hy.1 hy.2)) hne
      (hev.mono fun z hz => by rw [hγ z hz, hs.2.1 k z hz])
  rw [div_eq_mul_inv]
  exact ((L.hasDerivAt_curve_apply j (τ y) 0).comp y hτ').congr_of_eventuallyEq
    (hev.mono fun z hz => show γ k z 0 = L.curve j (τ z) 0 by rw [hγ z hz])

end RunsOnRibbons

end Canon.Skein
