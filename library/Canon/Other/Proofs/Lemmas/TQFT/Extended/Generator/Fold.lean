import Canon.Other.Proofs.Lemmas.TQFT.Extended.CurveShapeIso
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.CuspFlipCore
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.StrandGlue
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Zigzag

/-!
# Folds of three strands

A bordism of arcs from three points to one which joins the first to the target is, up to a sweep,
the arcs onto three points of a line followed by the cubic fold of the other two.

## Main results

* `MooreBordism.Linked.of_joins`: two ends in one component are linked.
* `Bord2.exists_isSweep_fold`.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε]

namespace MooreBordism

variable {X Y : BordismPoints ε} {M N : MooreBordism X Y}
  {z z' z₀ z₁ z₂ z₃ : BordismAmbient ⊕ BordismAmbient}

/-- Two different ends in one component are linked. -/
theorem Linked.of_joins (hz : M.IsEnd z) (hne : z ≠ z')
    (h : M.Joins (M.endPoint z) (M.endPoint z')) : M.Linked z z' := by
  obtain ⟨w, hw⟩ := M.exists_linked hz
  obtain ⟨δ, hδ, h₁, h₂⟩ := id hw
  obtain ⟨t, ht⟩ := (h₁.isEnd hδ).2.2
  have hr : M.endPoint z' ∈ range δ := by
    rw [hδ.range_eq_connectedComponentIn t, ht]
    exact h
  rcases hδ.endsAt_or hr with e | e
  · exact absurd (h₁.unique e) hne
  · rwa [← h₂.unique e]

/-- If one pair of four ends is linked, so is the other. -/
theorem Linked.other (h : M.Linked z₀ z₃) (h₁ : M.IsEnd z₁)
    (hall : ∀ z, M.IsEnd z → z = z₀ ∨ z = z₁ ∨ z = z₂ ∨ z = z₃)
    (h₁₀ : z₁ ≠ z₀) (h₁₃ : z₁ ≠ z₃) : M.Linked z₁ z₂ := by
  obtain ⟨w, hw⟩ := M.exists_linked h₁
  obtain ⟨δ, hδ, k, -⟩ := hw.symm
  rcases hall w (k.isEnd hδ).2.1 with rfl | rfl | rfl | rfl
  · exact absurd (h.right_unique hw.symm).symm h₁₃
  · exact absurd rfl hw.ne
  · exact hw
  · exact absurd (h.symm.right_unique hw.symm).symm h₁₀

/-- Two bordisms of arcs between four ends which each link one of two disjoint pairs are
diffeomorphic, keeping positions far out. -/
theorem exists_diffeo_of_linked (hM : M.IsArcs) (hN : N.IsArcs) (h₀ : M.IsEnd z₀) (h₁ : M.IsEnd z₁)
    (hall : ∀ z, M.IsEnd z → z = z₀ ∨ z = z₁ ∨ z = z₂ ∨ z = z₃)
    (hne : z₁ ≠ z₀ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₀) (h : M.Linked z₀ z₃) (h' : N.Linked z₁ z₂) :
    ∃ φ : M.Diffeo N, ∃ R, ∀ p ∈ M.toSubmanifold.carrier, R < |p.1| → (φ.toFun p).2 = p.2 := by
  have hM' := h.other h₁ hall hne.1 hne.2.1
  have hN' : N.Linked z₀ z₃ := h'.other h₀
    (fun z hz ↦ (hall z hz).elim (fun e ↦ Or.inr (Or.inl e))
      fun e ↦ e.elim Or.inl fun e ↦ e.elim (fun e ↦ Or.inr (Or.inr (Or.inr e)))
        fun e ↦ Or.inr (Or.inr (Or.inl e))) hne.1.symm hne.2.2.symm
  have : IsEmpty M.circles := isEmpty_coe_sort.2 (isArcs_iff_circles_eq_empty.1 hM)
  have : IsEmpty N.circles := isEmpty_coe_sort.2 (isArcs_iff_circles_eq_empty.1 hN)
  refine exists_diffeo_of_shape (fun z z' hz ↦ ?_) (Equiv.equivOfIsEmpty _ _) fun C ↦ isEmptyElim C
  obtain ⟨δ, hδ, k, -⟩ := id hz
  rcases hall z (k.isEnd hδ).2.1 with rfl | rfl | rfl | rfl
  · exact h.right_unique hz ▸ hN'
  · exact hM'.right_unique hz ▸ h'
  · exact hM'.symm.right_unique hz ▸ h'.symm
  · exact h.symm.right_unique hz ▸ hN'.symm

end MooreBordism

namespace Bord2

open Real (smoothTransition)
open SymmetricMonoidalBicategoryData

/-- A continuous inverse of the smooth transition. -/
theorem exists_transition_inv : ∃ g : ℝ → ℝ, Continuous g ∧
    ∀ v ∈ Icc (0 : ℝ) 1, g v ∈ Icc (0 : ℝ) 1 ∧ smoothTransition (g v) = v := by
  have himg : smoothTransition '' Icc 0 1 = Icc (0 : ℝ) 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩
    · have h := intermediate_value_Icc zero_le_one smoothTransition.continuous.continuousOn
      rwa [smoothTransition.zero, smoothTransition.one] at h
  let e := (smoothTransition_strictMonoOn.orderIso smoothTransition (Icc 0 1)).trans
    (OrderIso.setCongr _ _ himg)
  refine ⟨fun v ↦ (e.symm (projIcc 0 1 zero_le_one v) : ℝ),
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc), fun v hv ↦ ?_⟩
  refine ⟨(e.symm _).2, ?_⟩
  show ((e (e.symm (projIcc 0 1 zero_le_one v))) : ℝ) = v
  rw [OrderIso.apply_symm_apply, projIcc_of_mem zero_le_one hv]

theorem foldBand_eq (u : ℝ) (h : u ≤ 1) : foldBand.linTerm u = 1 ∧
    foldBand.constTerm u = -smoothTransition (2 * u - 1 / 2) / 2 := by
  simp only [foldBand, topLin, topConst]
  rw [ramp_of_le (u := 3) (by norm_num) (by linarith)]
  refine ⟨by ring, ?_⟩
  simp only [ramp]
  ring_nf

variable {ρ : ℝ} (hρ : ρ = 1 ∨ ρ = -1) (a : ε) (Γ : CubicBand 1 (-1))
  (hlin : Γ.linTerm = foldBand.linTerm) (hconst : ∀ u, Γ.constTerm u = ρ * foldBand.constTerm u)

/-- The cubic bordism from three points of a line to one. -/
abbrev foldHom : triplePoints a ⟶ BordismPoints.point a :=
  Γ.profile.bordism (isLineEnd_triple a) (isLineEnd_point_cubic a)

include hρ hlin hconst in
/-- The fold is made of arcs. -/
theorem isArcs_foldHom : MooreBordism.IsArcs (foldHom a Γ) := by
  refine CurveProfile.isArcs_bordism _ _ _ ?_
  have key : ∀ t y, Γ.fn (t, y) = 0 → fderiv ℝ Γ.fn (t, y) (0, 1) = 0 →
      0 < smoothTransition (2 * t - 1 / 2) ∧ smoothTransition (2 * t - 1 / 2) < 1 ∧
        3 * (ρ * y) ^ 2 = 1 ∧ smoothTransition (2 * t - 1 / 2) = 4 * (ρ * y) ^ 3 := by
    intro t y hx hd
    rw [(fderiv_cubicFn Γ.contDiff_linTerm Γ.contDiff_constTerm t y).2] at hd
    simp only [CubicBand.fn, cubicFn] at hx
    have hA : Γ.linTerm t = 3 * y ^ 2 := by linarith
    rw [hA, hconst] at hx
    have hK : foldBand.constTerm t = -2 * (ρ * y) ^ 3 := by
      rcases hρ with rfl | rfl <;> linarith
    rw [hlin] at hA
    have hρy : 3 * y ^ 2 = 3 * (ρ * y) ^ 2 := by rcases hρ with rfl | rfl <;> ring
    rw [hρy] at hA
    rcases le_or_gt (3 / 4) t with h | h
    · exfalso
      simp only [foldBand, topLin, topConst] at hA hK
      rw [ramp_of_ge (by norm_num) (show 11 / 4 ≤ t + 2 by linarith)] at hK
      refine fold_end_ne (ramp_mem 3 4 (t + 2)) (le_max_right _ _) (y := ρ * y) (by linarith)
        (by linarith) ?_
      by_contra! hh
      rw [hh.2] at hh
      norm_num at hh
    · obtain ⟨e₁, e₂⟩ := foldBand_eq t (by linarith)
      rw [e₁] at hA
      rw [e₂] at hK
      have hσ : smoothTransition (2 * t - 1 / 2) = 4 * (ρ * y) ^ 3 := by linarith
      refine ⟨?_, ?_, hA.symm, hσ⟩
      · refine lt_of_le_of_ne (smoothTransition.nonneg _) fun h0 ↦ ?_
        have : ρ * y = 0 := pow_eq_zero_iff (n := 3) three_ne_zero |>.1 (by linarith)
        rw [this] at hA
        norm_num at hA
      · rw [hσ]
        have hy : |ρ * y| ≤ 3 / 5 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
        nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans hy) (sq_nonneg (ρ * y))]
  rintro ⟨t, y⟩ ⟨h₁, h₂⟩ ⟨t', y'⟩ ⟨h₁', h₂'⟩
  obtain ⟨p₀, p₁, p₂, p₃⟩ := key t y h₁ h₂
  obtain ⟨q₀, q₁, q₂, q₃⟩ := key t' y' h₁' h₂'
  have hy : ρ * y = ρ * y' := by
    have : (ρ * y - ρ * y') * (ρ * y + ρ * y') = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exfalso
      rw [show ρ * y' = -(ρ * y) by linarith] at q₃
      rw [Odd.neg_pow (by decide : Odd 3)] at q₃
      linarith
  have hy' : y = y' := mul_left_cancel₀ (ne_zero_of_sign hρ) hy
  subst hy'
  have hmem : ∀ s, 0 < smoothTransition (2 * s - 1 / 2) → smoothTransition (2 * s - 1 / 2) < 1 →
      2 * s - 1 / 2 ∈ Icc (0 : ℝ) 1 := fun s h₀ h₁ ↦
    ⟨by by_contra! h; rw [smoothTransition.zero_of_nonpos h.le] at h₀; linarith,
      by by_contra! h; rw [smoothTransition.one_of_one_le h.le] at h₁; linarith⟩
  have := smoothTransition_strictMonoOn.injOn (hmem t p₀ p₁) (hmem t' q₀ q₁) (p₃.trans q₃.symm)
  exact Prod.ext (show t = t' by linarith) rfl

include hρ hlin hconst in
/-- The fold joins the middle point to the outer one on the side of `ρ`. -/
theorem joins_foldHom : MooreBordism.Joins (foldHom a Γ)
    ((0, (0 : ℝ) • firstAxis)) ((0, ρ • firstAxis)) := by
  obtain ⟨g, hg, hgv⟩ := exists_transition_inv
  have hρ2 : ρ * ρ = 1 := by rcases hρ with rfl | rfl <;> norm_num
  set C := (MooreBordism.toSubmanifold (foldHom a Γ)).carrier
  set Q := fun x : ℝ × ℝ ↦ (x.1, (ρ * x.2) • firstAxis)
  have hQ : Continuous Q := continuous_fst.prodMk
    ((continuous_const.mul continuous_snd).smul continuous_const)
  set c := fun w : ℝ ↦ (1 / 4 + g (2 * (w - w ^ 3)) / 2, w)
  set S := Icc (0 : ℝ) (1 / 4) ×ˢ {(0 : ℝ)} ∪ c '' Icc (0 : ℝ) 1 ∪
    ((fun r ↦ (r, (1 : ℝ))) '' uIcc 0 (c 1).1)
  have hval : ∀ w ∈ Icc (0 : ℝ) 1, 2 * (w - w ^ 3) ∈ Icc (0 : ℝ) 1 := fun w hw ↦
    ⟨by nlinarith [mul_nonneg hw.1 (sub_nonneg.2 hw.2), hw.1, hw.2],
      by nlinarith [sq_nonneg (w - 3 / 5), sq_nonneg (w - 1 / 2), hw.1, hw.2]⟩
  have hzero : ∀ u y, u ≤ 1 → y - y ^ 3 = smoothTransition (2 * u - 1 / 2) / 2 →
      Q (u, y) ∈ C := fun u y hu hy ↦ by
    obtain ⟨e₁, e₂⟩ := foldBand_eq u hu
    refine (mem_lineCurve _).2 ⟨?_, by simp [Q, firstCoord_firstAxis]⟩
    simp only [Q, firstCoord_smul, CubicBand.profile, CubicBand.fn, cubicFn, hlin, e₁, hconst, e₂]
    rcases hρ with rfl | rfl <;> linarith
  have hsub : Q '' S ⊆ C := by
    rintro _ ⟨⟨u, y⟩, ((⟨hu, hy⟩ | ⟨w, hw, hwe⟩) | ⟨r, hr, hre⟩), rfl⟩
    · simp only [mem_singleton_iff] at hy
      subst hy
      refine hzero u 0 (by linarith [hu.2]) ?_
      rw [smoothTransition.zero_of_nonpos (by linarith [hu.2])]
      norm_num
    · simp only [c, Prod.mk.injEq] at hwe
      obtain ⟨rfl, rfl⟩ := hwe
      obtain ⟨hm, he⟩ := hgv _ (hval w hw)
      refine hzero _ w (by linarith [hm.2]) ?_
      rw [show 2 * (1 / 4 + g (2 * (w - w ^ 3)) / 2) - 1 / 2 = g (2 * (w - w ^ 3)) by ring, he]
      ring
    · simp only [Prod.mk.injEq] at hre
      obtain ⟨rfl, rfl⟩ := hre
      obtain ⟨hm, he⟩ := hgv _ (hval 1 (right_mem_Icc.2 zero_le_one))
      have hg0 : g (2 * (1 - 1 ^ 3)) = 0 := by
        refine smoothTransition_strictMonoOn.injOn hm (left_mem_Icc.2 zero_le_one) ?_
        rw [he, smoothTransition.zero]
        norm_num
      have hc : (c 1).1 = 1 / 4 := by simp only [c, hg0, zero_div, add_zero]
      rw [hc, uIcc_of_le (by norm_num)] at hr
      refine hzero r 1 (by linarith [hr.2]) ?_
      rw [smoothTransition.zero_of_nonpos (by linarith [hr.2])]
      norm_num
  have hS : IsPreconnected S := by
    refine IsPreconnected.union (c 1) (Or.inr ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
      ⟨(c 1).1, right_mem_uIcc, rfl⟩ ?_
      (isPreconnected_uIcc.image _ (continuous_id.prodMk continuous_const).continuousOn)
    have h0 : g (2 * (0 - 0 ^ 3)) = 0 := by
      obtain ⟨hm, he⟩ := hgv _ (hval 0 (left_mem_Icc.2 zero_le_one))
      refine smoothTransition_strictMonoOn.injOn hm (left_mem_Icc.2 zero_le_one) ?_
      rw [he, smoothTransition.zero]
      norm_num
    refine IsPreconnected.union (c 0) ⟨?_, ?_⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      (isPreconnected_Icc.prod isPreconnected_singleton)
      (isPreconnected_Icc.image _ (by fun_prop : Continuous c).continuousOn)
    · simp only [c, h0]
      norm_num
    · simp [c]
  have h := (hS.image Q hQ.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem Q (show ((0 : ℝ), (0 : ℝ)) ∈ S from Or.inl (Or.inl ⟨by norm_num, rfl⟩))) hsub
    (mem_image_of_mem Q (show ((0 : ℝ), (1 : ℝ)) ∈ S from Or.inr ⟨0, left_mem_uIcc, rfl⟩))
  simpa [MooreBordism.Joins, Q, C] using h

include hρ hlin hconst in
/-- A bordism of arcs from three points to one which joins the first to the target has a sweep to
the arcs onto the line followed by the fold. -/
theorem exists_isSweep_fold
    (M : tensorObj (tensorObj (BordismPoints.point a) (BordismPoints.point (-a)))
      (BordismPoints.point a) ⟶ BordismPoints.point a) (hM : MooreBordism.IsArcs M)
    (hj : MooreBordism.Joins M (0, pointTags.left.toFun (pointTags.left.toFun 0))
      (MooreBordism.length M, 0)) :
    ∃ κ : M ⟶ strandArcs hρ a ≫ foldHom a Γ, TwoCell.IsSweep κ := by
  set x₀ := pointTags.left.toFun (pointTags.left.toFun 0)
  set x₁ := pointTags.left.toFun (pointTags.right.toFun 0)
  set x₂ := pointTags.right.toFun 0
  have hl : ∀ {u v : BordismAmbient}, pointTags.left.toFun u ≠ pointTags.right.toFun v :=
    fun {u v} h ↦ disjoint_left.1 pointTags.disjoint
      (pointTags.left.map_source u (pointTags.source_left.symm ▸ trivial))
      (h ▸ pointTags.right.map_source v (pointTags.source_right.symm ▸ trivial))
  have hne₁ : x₁ ≠ x₀ := fun h ↦ hl (u := 0) (v := 0) (by
    have := congrArg pointTags.left.invFun h
    simp only [x₀, x₁, pointTags.left.left_inv _ (pointTags.source_left.symm ▸ mem_univ _)] at this
    exact this.symm)
  have hall : ∀ z, MooreBordism.IsEnd M z →
      z = .inl x₀ ∨ z = .inl x₁ ∨ z = .inl x₂ ∨ z = .inr 0 := by
    rintro (x | y) hz
    · rcases hz with ⟨u, ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩, rfl⟩ | ⟨u, rfl, rfl⟩
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
    · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr hz)))
  have m₀ : MooreBordism.IsEnd M (.inl x₀) := Or.inl ⟨_, Or.inl ⟨0, rfl, rfl⟩, rfl⟩
  have m₁ : MooreBordism.IsEnd M (.inl x₁) := Or.inl ⟨_, Or.inr ⟨0, rfl, rfl⟩, rfl⟩
  have m₂ : MooreBordism.IsEnd M (.inl x₂) := Or.inr ⟨0, rfl, rfl⟩
  set N : tensorObj (tensorObj (BordismPoints.point a) (BordismPoints.point (-a)))
      (BordismPoints.point a) ⟶ BordismPoints.point a := strandArcs hρ a ≫ foldHom a Γ
  have e₁ : strandMap hρ x₁ = (0 : ℝ) • firstAxis := by
    simp only [x₁, strandMap, Tagging.desc_left, pushMap, Function.comp_apply]
    simp [lineTag, pointTags, coordTag_apply, lineMove_apply, firstCoord_firstAxis]
  have e₂ : strandMap hρ x₂ = ρ • firstAxis := by
    simp only [x₂, strandMap, Tagging.desc_right, pushMap, Function.comp_apply]
    simp [lineTag, lineMove_apply]
  have hN : MooreBordism.Joins N (0, x₁) (0, x₂) := by
    have j₁ := (MooreBordism.joins_arcs (strandEquiv hρ a) (u := x₁) m₁).comp_left
      (MooreBordism.length_nonneg _) le_rfl (foldHom a Γ)
    have j₂ := (MooreBordism.joins_arcs (strandEquiv hρ a) (u := x₂) m₂).comp_left
      (MooreBordism.length_nonneg _) le_rfl (foldHom a Γ)
    have j₃ := (joins_foldHom hρ a Γ hlin hconst).comp_right le_rfl le_rfl
      (MooreBordism.arcs (strandEquiv hρ a))
    simp only [zero_add] at j₃
    rw [← e₁, ← e₂] at j₃
    exact j₁.trans (j₃.trans j₂.symm)
  obtain ⟨φ, hφ⟩ := MooreBordism.exists_diffeo_of_linked (N := N) hM
    ((isArcs_foldHom hρ a Γ hlin hconst).arcs_comp _) m₀ m₁ hall
    ⟨fun h ↦ hne₁ (Sum.inl_injective h), Sum.inl_ne_inr,
      fun h ↦ hl (Sum.inl_injective h).symm⟩
    (.of_joins m₀ Sum.inl_ne_inr hj)
    (.of_joins m₁ (fun h ↦ hl (Sum.inl_injective h)) hN)
  exact ⟨_, TwoCell.isSweep_ofDiffeo φ hφ⟩

end Bord2

end Canon
