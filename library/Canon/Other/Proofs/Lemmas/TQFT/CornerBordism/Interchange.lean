import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Congr
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.EquivalentVia

/-!
# The interchange law

Four bordisms with corners in a square glue to the same bordism with corners in either order.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y Z : ClosedOrientedManifold d} {W W' W'' : Bordism X Y}
  {V V' V'' : Bordism Y Z} (M₁ : CornerBordism W W') (M₂ : CornerBordism W' W'')
  (N₁ : CornerBordism V V') (N₂ : CornerBordism V' V'')

/-- The gluing of the two vertical composites. -/
abbrev squareGluingH :=
  (M₁.vcomp M₂).hgluing (N₁.vcomp N₂)

/-- The gluing of the two horizontal composites. -/
abbrev squareGluingV :=
  (M₁.hcomp N₁).vgluing (M₂.hcomp N₂)

/-- The left column is well defined on the middle seam. -/
theorem square_seam_agree_left (w : W'.carrier) :
    (squareGluingV M₁ M₂ N₁ N₂).inl ((M₁.hgluing N₁).inl (M₁.topCollar (w, 0))) =
      (squareGluingV M₁ M₂ N₁ N₂).inr ((M₂.hgluing N₂).inl (M₂.botCollar (w, 0))) :=
  (squareGluingV M₁ M₂ N₁ N₂).inl_eq_inr_iff.2 ⟨(W'.gluing V').inl w,
    ((topFace M₁ N₁).collar_zero_inl w).symm, ((botFace M₂ N₂).collar_zero_inl w).symm⟩

/-- The right column is well defined on the middle seam. -/
theorem square_seam_agree_right (v : V'.carrier) :
    (squareGluingV M₁ M₂ N₁ N₂).inl ((M₁.hgluing N₁).inr (N₁.topCollar (v, 0))) =
      (squareGluingV M₁ M₂ N₁ N₂).inr ((M₂.hgluing N₂).inr (N₂.botCollar (v, 0))) :=
  (squareGluingV M₁ M₂ N₁ N₂).inl_eq_inr_iff.2 ⟨(W'.gluing V').inr v,
    ((topFace M₁ N₁).collar_zero_inr v).symm, ((botFace M₂ N₂).collar_zero_inr v).symm⟩

/-- The left column. -/
def squareLeft : (M₁.vgluing M₂).Space → (squareGluingV M₁ M₂ N₁ N₂).Space :=
  (M₁.vgluing M₂).desc (fun a ↦ (squareGluingV M₁ M₂ N₁ N₂).inl ((M₁.hgluing N₁).inl a))
    (fun b ↦ (squareGluingV M₁ M₂ N₁ N₂).inr ((M₂.hgluing N₂).inl b))
    (M₁.square_seam_agree_left M₂ N₁ N₂)

/-- The right column. -/
def squareRight : (N₁.vgluing N₂).Space → (squareGluingV M₁ M₂ N₁ N₂).Space :=
  (N₁.vgluing N₂).desc (fun a ↦ (squareGluingV M₁ M₂ N₁ N₂).inl ((M₁.hgluing N₁).inr a))
    (fun b ↦ (squareGluingV M₁ M₂ N₁ N₂).inr ((M₂.hgluing N₂).inr b))
    (M₁.square_seam_agree_right M₂ N₁ N₂)

/-- The map between the two orders of gluing a square. -/
def squareMap : (squareGluingH M₁ M₂ N₁ N₂).Space → (squareGluingV M₁ M₂ N₁ N₂).Space :=
  (squareGluingH M₁ M₂ N₁ N₂).desc (squareLeft M₁ M₂ N₁ N₂) (squareRight M₁ M₂ N₁ N₂) fun q ↦ by
    show squareLeft M₁ M₂ N₁ N₂ ((outFace M₁ M₂).collar (Y.cylinderDouble q, 0)) =
      squareRight M₁ M₂ N₁ N₂ ((inFace N₁ N₂).collar (Y.cylinderDouble q, 0))
    rcases Y.doubleGluing.exists_inl_or_inr (Y.cylinderDouble q) with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rw [← hu]
    · rw [(outFace M₁ M₂).collar_zero_inl, (inFace N₁ N₂).collar_zero_inl]
      exact congrArg (squareGluingV M₁ M₂ N₁ N₂).inl ((M₁.hgluing N₁).inl_collar_zero u)
    · rw [(outFace M₁ M₂).collar_zero_inr, (inFace N₁ N₂).collar_zero_inr]
      exact congrArg (squareGluingV M₁ M₂ N₁ N₂).inr ((M₂.hgluing N₂).inl_collar_zero u)

/-- An inner point of the lower left square is off the middle seam. -/
theorem inl_mem_squareGluingV_away₁ {a : M₁.carrier} (ha : a ∈ (M₁.hgluing N₁).away₁)
    (ha' : a ∈ (M₁.vgluing M₂).away₁) :
    (M₁.hgluing N₁).inl a ∈ (squareGluingV M₁ M₂ N₁ N₂).away₁ := by
  rintro ⟨q, hq⟩
  rcases (W'.gluing V').exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ha' ⟨w, (M₁.hgluing N₁).inl_injective (((topFace M₁ N₁).collar_zero_inl w).symm.trans hq)⟩
  · exact (M₁.hgluing N₁).inl_ne_inr ha (hq.symm.trans ((topFace M₁ N₁).collar_zero_inr w))

/-- An inner point of the lower right square is off the middle seam. -/
theorem inr_mem_squareGluingV_away₁ {c : N₁.carrier} (hc : c ∈ (M₁.hgluing N₁).away₂)
    (hc' : c ∈ (N₁.vgluing N₂).away₁) :
    (M₁.hgluing N₁).inr c ∈ (squareGluingV M₁ M₂ N₁ N₂).away₁ := by
  rintro ⟨q, hq⟩
  rcases (W'.gluing V').exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (M₁.hgluing N₁).inr_ne_inl hc (hq.symm.trans ((topFace M₁ N₁).collar_zero_inl w))
  · exact hc' ⟨w, (M₁.hgluing N₁).inr_injective (((topFace M₁ N₁).collar_zero_inr w).symm.trans hq)⟩

/-- An inner point of the upper left square is off the middle seam. -/
theorem inl_mem_squareGluingV_away₂ {b : M₂.carrier} (hb : b ∈ (M₂.hgluing N₂).away₁)
    (hb' : b ∈ (M₁.vgluing M₂).away₂) :
    (M₂.hgluing N₂).inl b ∈ (squareGluingV M₁ M₂ N₁ N₂).away₂ := by
  rintro ⟨q, hq⟩
  rcases (W'.gluing V').exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact hb' ⟨w, (M₂.hgluing N₂).inl_injective (((botFace M₂ N₂).collar_zero_inl w).symm.trans hq)⟩
  · exact (M₂.hgluing N₂).inl_ne_inr hb (hq.symm.trans ((botFace M₂ N₂).collar_zero_inr w))

/-- An inner point of the upper right square is off the middle seam. -/
theorem inr_mem_squareGluingV_away₂ {e : N₂.carrier} (he : e ∈ (M₂.hgluing N₂).away₂)
    (he' : e ∈ (N₁.vgluing N₂).away₂) :
    (M₂.hgluing N₂).inr e ∈ (squareGluingV M₁ M₂ N₁ N₂).away₂ := by
  rintro ⟨q, hq⟩
  rcases (W'.gluing V').exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact (M₂.hgluing N₂).inr_ne_inl he (hq.symm.trans ((botFace M₂ N₂).collar_zero_inl w))
  · exact he' ⟨w, (M₂.hgluing N₂).inr_injective (((botFace M₂ N₂).collar_zero_inr w).symm.trans hq)⟩

/-- A point of the lower left square whose image in the left column is off the common side is off
the common side of the lower squares. -/
theorem mem_away₁_of_vgluing_inl {a : M₁.carrier}
    (h : (M₁.vgluing M₂).inl a ∈ (squareGluingH M₁ M₂ N₁ N₂).away₁) :
    a ∈ (M₁.hgluing N₁).away₁ := by
  rintro ⟨u, rfl⟩
  refine h ⟨Y.cylinderDouble.symm (Y.doubleGluing.inl u), ?_⟩
  show (outFace M₁ M₂).collar (Y.cylinderDouble _, 0) = _
  rw [Diffeomorph.apply_symm_apply, (outFace M₁ M₂).collar_zero_inl]
  rfl

/-- The same for the upper left square. -/
theorem mem_away₁_of_vgluing_inr {b : M₂.carrier}
    (h : (M₁.vgluing M₂).inr b ∈ (squareGluingH M₁ M₂ N₁ N₂).away₁) :
    b ∈ (M₂.hgluing N₂).away₁ := by
  rintro ⟨u, rfl⟩
  refine h ⟨Y.cylinderDouble.symm (Y.doubleGluing.inr u), ?_⟩
  show (outFace M₁ M₂).collar (Y.cylinderDouble _, 0) = _
  rw [Diffeomorph.apply_symm_apply, (outFace M₁ M₂).collar_zero_inr]
  rfl

/-- The same for the lower right square. -/
theorem mem_away₂_of_vgluing_inl {c : N₁.carrier}
    (h : (N₁.vgluing N₂).inl c ∈ (squareGluingH M₁ M₂ N₁ N₂).away₂) :
    c ∈ (M₁.hgluing N₁).away₂ := by
  rintro ⟨u, rfl⟩
  refine h ⟨Y.cylinderDouble.symm (Y.doubleGluing.inl u), ?_⟩
  show (inFace N₁ N₂).collar (Y.cylinderDouble _, 0) = _
  rw [Diffeomorph.apply_symm_apply, (inFace N₁ N₂).collar_zero_inl]
  rfl

/-- The same for the upper right square. -/
theorem mem_away₂_of_vgluing_inr {e : N₂.carrier}
    (h : (N₁.vgluing N₂).inr e ∈ (squareGluingH M₁ M₂ N₁ N₂).away₂) :
    e ∈ (M₂.hgluing N₂).away₂ := by
  rintro ⟨u, rfl⟩
  refine h ⟨Y.cylinderDouble.symm (Y.doubleGluing.inr u), ?_⟩
  show (inFace N₁ N₂).collar (Y.cylinderDouble _, 0) = _
  rw [Diffeomorph.apply_symm_apply, (inFace N₁ N₂).collar_zero_inr]
  rfl

/-- A width below which the middle seam of a square is not shrunk. -/
def squareWidth : ℝ :=
  min ((topFace M₁ N₁).width / 8) ((botFace M₂ N₂).width / 8)

/-- The width of the middle seam is positive. -/
theorem squareWidth_pos : 0 < squareWidth M₁ M₂ N₁ N₂ :=
  lt_min (by linarith [(topFace M₁ N₁).width_pos]) (by linarith [(botFace M₂ N₂).width_pos])

/-- Near its middle the left column lands in the middle seam. -/
theorem squareLeft_seam {w : W'.carrier} {r : ℝ} (hr : |r| < squareWidth M₁ M₂ N₁ N₂) :
    squareLeft M₁ M₂ N₁ N₂ ((M₁.vgluing M₂).seam (w, r)) =
      (squareGluingV M₁ M₂ N₁ N₂).seam ((W'.gluing V').inl w, r) := by
  rw [squareWidth, lt_min_iff] at hr
  rcases le_total r 0 with h | h
  · rw [abs_of_nonpos h] at hr
    rw [(M₁.vgluing M₂).seam_of_nonpos (p := (w, r)) h]
    refine Eq.trans ?_ ((squareGluingV M₁ M₂ N₁ N₂).seam_of_nonpos (p := (_, r)) h).symm
    refine congrArg (squareGluingV M₁ M₂ N₁ N₂).inl ((topFace M₁ N₁).collar_inl_of_le ?_).symm
    rw [halfLineCoord_mk]
    exact max_le hr.1.le (by linarith [(topFace M₁ N₁).width_pos])
  · rw [abs_of_nonneg h] at hr
    rw [(M₁.vgluing M₂).seam_of_nonneg (p := (w, r)) h]
    refine Eq.trans ?_ ((squareGluingV M₁ M₂ N₁ N₂).seam_of_nonneg (p := (_, r)) h).symm
    refine congrArg (squareGluingV M₁ M₂ N₁ N₂).inr ((botFace M₂ N₂).collar_inl_of_le ?_).symm
    rw [halfLineCoord_mk]
    exact max_le hr.2.le (by linarith [(botFace M₂ N₂).width_pos])

/-- Near its middle the right column lands in the middle seam. -/
theorem squareRight_seam {v : V'.carrier} {r : ℝ} (hr : |r| < squareWidth M₁ M₂ N₁ N₂) :
    squareRight M₁ M₂ N₁ N₂ ((N₁.vgluing N₂).seam (v, r)) =
      (squareGluingV M₁ M₂ N₁ N₂).seam ((W'.gluing V').inr v, r) := by
  rw [squareWidth, lt_min_iff] at hr
  rcases le_total r 0 with h | h
  · rw [abs_of_nonpos h] at hr
    rw [(N₁.vgluing N₂).seam_of_nonpos (p := (v, r)) h]
    refine Eq.trans ?_ ((squareGluingV M₁ M₂ N₁ N₂).seam_of_nonpos (p := (_, r)) h).symm
    refine congrArg (squareGluingV M₁ M₂ N₁ N₂).inl ((topFace M₁ N₁).collar_inr_of_le ?_).symm
    rw [halfLineCoord_mk]
    exact max_le hr.1.le (by linarith [(topFace M₁ N₁).width_pos])
  · rw [abs_of_nonneg h] at hr
    rw [(N₁.vgluing N₂).seam_of_nonneg (p := (v, r)) h]
    refine Eq.trans ?_ ((squareGluingV M₁ M₂ N₁ N₂).seam_of_nonneg (p := (_, r)) h).symm
    refine congrArg (squareGluingV M₁ M₂ N₁ N₂).inr ((botFace M₂ N₂).collar_inr_of_le ?_).symm
    rw [halfLineCoord_mk]
    exact max_le hr.2.le (by linarith [(botFace M₂ N₂).width_pos])

/-- Near the zero section of `A × ℝ` the height is small. -/
theorem eventually_abs_lt {A : Type*} [TopologicalSpace A] (a : A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : A × ℝ in 𝓝 (a, 0), |p.2| < δ :=
  (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
    (show |(0 : ℝ)| < δ by rwa [abs_zero])

/-- The left column map is a local diffeomorphism off the common side. -/
theorem isLocalDiffeomorphAt_squareLeft {p : (M₁.vgluing M₂).Space}
    (hp : p ∈ (squareGluingH M₁ M₂ N₁ N₂).away₁) :
    IsLocalDiffeomorphAt (cornerModel d) (cornerModel d) ∞ (squareLeft M₁ M₂ N₁ N₂) p := by
  rcases (M₁.vgluing M₂).exists_away_or_zero p with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨w, rfl⟩
  · have h := M₁.mem_away₁_of_vgluing_inl M₂ N₁ N₂ hp
    exact ((M₁.vgluing M₂).isLocalDiffeomorphAt_inl ha).of_comp_right
      (IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
        ((M₁.hgluing N₁).isLocalDiffeomorphAt_inl h)
        ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inl
          (M₁.inl_mem_squareGluingV_away₁ M₂ N₁ N₂ h ha)))
  · have h := M₁.mem_away₁_of_vgluing_inr M₂ N₁ N₂ hp
    exact ((M₁.vgluing M₂).isLocalDiffeomorphAt_inr hb).of_comp_right
      (IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
        ((M₂.hgluing N₂).isLocalDiffeomorphAt_inl h)
        ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inr
          (M₁.inl_mem_squareGluingV_away₂ M₂ N₁ N₂ h hb)))
  · have hw : w ∈ (W'.gluing V').away₁ := by
      rintro ⟨y, rfl⟩
      refine M₁.mem_away₁_of_vgluing_inl M₂ N₁ N₂ (a := M₁.topCollar (W'.outCollar (y, 0), 0)) ?_
        ⟨(y, ⟨1, by norm_num⟩), (M₁.topCollar_outCollar_zero y).symm⟩
      rwa [(M₁.vgluing M₂).seam_of_nonpos (p := (_, (0 : ℝ))) le_rfl, neg_zero,
        halfLineMk_of_nonpos le_rfl] at hp
    refine ((M₁.vgluing M₂).isLocalDiffeomorph_seam (w, 0)).of_comp_right
      (IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_
        ((eventually_abs_lt w (squareWidth_pos M₁ M₂ N₁ N₂)).mono fun q hq ↦
          M₁.squareLeft_seam M₂ N₁ N₂ hq))
    exact IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
      (((W'.gluing V').isLocalDiffeomorphAt_inl hw).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0))
      ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorph_seam _)

/-- The right column map is a local diffeomorphism off the common side. -/
theorem isLocalDiffeomorphAt_squareRight {p : (N₁.vgluing N₂).Space}
    (hp : p ∈ (squareGluingH M₁ M₂ N₁ N₂).away₂) :
    IsLocalDiffeomorphAt (cornerModel d) (cornerModel d) ∞ (squareRight M₁ M₂ N₁ N₂) p := by
  rcases (N₁.vgluing N₂).exists_away_or_zero p with ⟨c, hc, rfl⟩ | ⟨e, he, rfl⟩ | ⟨v, rfl⟩
  · have h := M₁.mem_away₂_of_vgluing_inl M₂ N₁ N₂ hp
    exact ((N₁.vgluing N₂).isLocalDiffeomorphAt_inl hc).of_comp_right
      (IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
        ((M₁.hgluing N₁).isLocalDiffeomorphAt_inr h)
        ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inl
          (M₁.inr_mem_squareGluingV_away₁ M₂ N₁ N₂ h hc)))
  · have h := M₁.mem_away₂_of_vgluing_inr M₂ N₁ N₂ hp
    exact ((N₁.vgluing N₂).isLocalDiffeomorphAt_inr he).of_comp_right
      (IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
        ((M₂.hgluing N₂).isLocalDiffeomorphAt_inr h)
        ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inr
          (M₁.inr_mem_squareGluingV_away₂ M₂ N₁ N₂ h he)))
  · have hv : v ∈ (W'.gluing V').away₂ := by
      rintro ⟨y, rfl⟩
      refine M₁.mem_away₂_of_vgluing_inl M₂ N₁ N₂ (c := N₁.topCollar (V'.inCollar (y, 0), 0)) ?_
        ⟨(y, ⟨1, by norm_num⟩), (N₁.topCollar_inCollar_zero y).symm⟩
      rwa [(N₁.vgluing N₂).seam_of_nonpos (p := (_, (0 : ℝ))) le_rfl, neg_zero,
        halfLineMk_of_nonpos le_rfl] at hp
    refine ((N₁.vgluing N₂).isLocalDiffeomorph_seam (v, 0)).of_comp_right
      (IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_
        ((eventually_abs_lt v (squareWidth_pos M₁ M₂ N₁ N₂)).mono fun q hq ↦
          M₁.squareRight_seam M₂ N₁ N₂ hq))
    exact IsLocalDiffeomorphAt.comp (K := cornerModel d) (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
      (((W'.gluing V').isLocalDiffeomorphAt_inr hv).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0))
      ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorph_seam _)

/-- Points over the lower half of the common side land in the lower seam. -/
theorem squareMap_seam_inl {u : Y.carrier × Icc (0 : ℝ) 1} {r : ℝ}
    (hr : |r| < (outFace M₁ M₂).width / 8 ∧ |r| < (inFace N₁ N₂).width / 8) :
    squareMap M₁ M₂ N₁ N₂ ((squareGluingH M₁ M₂ N₁ N₂).seam
      (Y.cylinderDouble.symm (Y.doubleGluing.inl u), r)) =
      (squareGluingV M₁ M₂ N₁ N₂).inl ((M₁.hgluing N₁).seam (u, r)) := by
  rcases le_total r 0 with h | h
  · rw [(squareGluingH M₁ M₂ N₁ N₂).seam_of_nonpos (p := (_, r)) h,
      (M₁.hgluing N₁).seam_of_nonpos (p := (u, r)) h]
    show squareLeft M₁ M₂ N₁ N₂ ((outFace M₁ M₂).collar (Y.cylinderDouble _, halfLineMk (-r))) = _
    rw [Diffeomorph.apply_symm_apply, (outFace M₁ M₂).collar_inl_of_le]
    · rfl
    · rw [halfLineCoord_mk]
      exact max_le (by linarith [abs_of_nonpos h, hr.1]) (by linarith [(outFace M₁ M₂).width_pos])
  · rw [(squareGluingH M₁ M₂ N₁ N₂).seam_of_nonneg (p := (_, r)) h,
      (M₁.hgluing N₁).seam_of_nonneg (p := (u, r)) h]
    show squareRight M₁ M₂ N₁ N₂ ((inFace N₁ N₂).collar (Y.cylinderDouble _, halfLineMk r)) = _
    rw [Diffeomorph.apply_symm_apply, (inFace N₁ N₂).collar_inl_of_le]
    · rfl
    · rw [halfLineCoord_mk]
      exact max_le (by linarith [abs_of_nonneg h, hr.2]) (by linarith [(inFace N₁ N₂).width_pos])

/-- Points over the upper half of the common side land in the upper seam. -/
theorem squareMap_seam_inr {u : Y.carrier × Icc (0 : ℝ) 1} {r : ℝ}
    (hr : |r| < (outFace M₁ M₂).width / 8 ∧ |r| < (inFace N₁ N₂).width / 8) :
    squareMap M₁ M₂ N₁ N₂ ((squareGluingH M₁ M₂ N₁ N₂).seam
      (Y.cylinderDouble.symm (Y.doubleGluing.inr u), r)) =
      (squareGluingV M₁ M₂ N₁ N₂).inr ((M₂.hgluing N₂).seam (u, r)) := by
  rcases le_total r 0 with h | h
  · rw [(squareGluingH M₁ M₂ N₁ N₂).seam_of_nonpos (p := (_, r)) h,
      (M₂.hgluing N₂).seam_of_nonpos (p := (u, r)) h]
    show squareLeft M₁ M₂ N₁ N₂ ((outFace M₁ M₂).collar (Y.cylinderDouble _, halfLineMk (-r))) = _
    rw [Diffeomorph.apply_symm_apply, (outFace M₁ M₂).collar_inr_of_le]
    · rfl
    · rw [halfLineCoord_mk]
      exact max_le (by linarith [abs_of_nonpos h, hr.1]) (by linarith [(outFace M₁ M₂).width_pos])
  · rw [(squareGluingH M₁ M₂ N₁ N₂).seam_of_nonneg (p := (_, r)) h,
      (M₂.hgluing N₂).seam_of_nonneg (p := (u, r)) h]
    show squareRight M₁ M₂ N₁ N₂ ((inFace N₁ N₂).collar (Y.cylinderDouble _, halfLineMk r)) = _
    rw [Diffeomorph.apply_symm_apply, (inFace N₁ N₂).collar_inr_of_le]
    · rfl
    · rw [halfLineCoord_mk]
      exact max_le (by linarith [abs_of_nonneg h, hr.2]) (by linarith [(inFace N₁ N₂).width_pos])

/-- The centre of a square lands in the middle seam, the two coordinates exchanged. -/
theorem squareMap_seam_seam {y : Y.carrier} {s r : ℝ}
    (hr : |r| < (outFace M₁ M₂).width / 8 ∧ |r| < (inFace N₁ N₂).width / 8)
    (hs : |s| < squareWidth M₁ M₂ N₁ N₂)
    (hs' : |s| < (outFace M₁ M₂).width ∧ |s| < (inFace N₁ N₂).width) :
    squareMap M₁ M₂ N₁ N₂ ((squareGluingH M₁ M₂ N₁ N₂).seam
      (Y.cylinderDouble.symm (Y.doubleGluing.seam (y, s)), r)) =
      (squareGluingV M₁ M₂ N₁ N₂).seam ((W'.gluing V').seam (y, r), s) := by
  rcases le_total r 0 with h | h
  · rw [(squareGluingH M₁ M₂ N₁ N₂).seam_of_nonpos (p := (_, r)) h,
      (W'.gluing V').seam_of_nonpos (p := (y, r)) h]
    show squareLeft M₁ M₂ N₁ N₂ ((outFace M₁ M₂).collar (Y.cylinderDouble _, halfLineMk (-r))) = _
    rw [Diffeomorph.apply_symm_apply, (outFace M₁ M₂).collar_seam _ hs'.1,
      shrinkCoord_of_le (outFace M₁ M₂).width_pos]
    · exact M₁.squareLeft_seam M₂ N₁ N₂ hs
    · rw [halfLineCoord_mk]
      exact max_le (by linarith [abs_of_nonpos h, hr.1]) (by linarith [(outFace M₁ M₂).width_pos])
  · rw [(squareGluingH M₁ M₂ N₁ N₂).seam_of_nonneg (p := (_, r)) h,
      (W'.gluing V').seam_of_nonneg (p := (y, r)) h]
    show squareRight M₁ M₂ N₁ N₂ ((inFace N₁ N₂).collar (Y.cylinderDouble _, halfLineMk r)) = _
    rw [Diffeomorph.apply_symm_apply, (inFace N₁ N₂).collar_seam _ hs'.2,
      shrinkCoord_of_le (inFace N₁ N₂).width_pos]
    · exact M₁.squareRight_seam M₂ N₁ N₂ hs
    · rw [halfLineCoord_mk]
      exact max_le (by linarith [abs_of_nonneg h, hr.2]) (by linarith [(inFace N₁ N₂).width_pos])

/-- The map between the two orders of gluing is a local diffeomorphism. -/
theorem isLocalDiffeomorph_squareMap :
    IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ (squareMap M₁ M₂ N₁ N₂) := by
  intro p
  have hid : ∀ t : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) t := fun t ↦
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t
  have hw : 0 < min ((outFace M₁ M₂).width / 8) ((inFace N₁ N₂).width / 8) :=
    lt_min (by linarith [(outFace M₁ M₂).width_pos]) (by linarith [(inFace N₁ N₂).width_pos])
  rcases (squareGluingH M₁ M₂ N₁ N₂).exists_away_or_zero p with
    ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, rfl⟩
  · exact ((squareGluingH M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inl hq).of_comp_right
      (M₁.isLocalDiffeomorphAt_squareLeft M₂ N₁ N₂ hq)
  · exact ((squareGluingH M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inr hq).of_comp_right
      (M₁.isLocalDiffeomorphAt_squareRight M₂ N₁ N₂ hq)
  · obtain ⟨z, rfl⟩ : ∃ z, Y.cylinderDouble.symm z = q :=
      ⟨_, Y.cylinderDouble.symm_apply_apply q⟩
    rcases Y.doubleGluing.exists_away_or_zero z with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨y, rfl⟩
    · have hc := IsLocalDiffeomorphAt.comp (K := cornerModel d)
        (P := (squareGluingH M₁ M₂ N₁ N₂).Space)
        ((IsLocalDiffeomorphAt.comp (K := collarModel d) (P := Y.carrier × Icc (0 : ℝ) 1)
          (Y.doubleGluing.isLocalDiffeomorphAt_inl hu)
          (Y.cylinderDouble.symm.isLocalDiffeomorph _)).prodMap (hid 0))
        ((squareGluingH M₁ M₂ N₁ N₂).isLocalDiffeomorph_seam _)
      refine IsLocalDiffeomorphAt.of_comp_right (h := squareMap M₁ M₂ N₁ N₂) (x := (u, (0 : ℝ)))
        hc (IsLocalDiffeomorphAt.congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp (K := cornerModel d)
            (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
            ((M₁.hgluing N₁).isLocalDiffeomorph_seam (u, 0))
            ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inl ?_))
          ((eventually_abs_lt u hw).mono fun q hq ↦ M₁.squareMap_seam_inl M₂ N₁ N₂
            (lt_min_iff.1 hq)))
      rintro ⟨w', hw'⟩
      rw [(M₁.hgluing N₁).seam_of_nonpos (p := (u, (0 : ℝ))) le_rfl, neg_zero,
        halfLineMk_of_nonpos le_rfl] at hw'
      rcases (W'.gluing V').exists_inl_or_inr w' with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · have he :=
          (M₁.hgluing N₁).inl_injective (((topFace M₁ N₁).collar_zero_inl w).symm.trans hw')
        obtain ⟨h1, -⟩ := M₁.topCollar_eq_outSide he
        exact hu ⟨u.1, (cylinderCollarTop_zero u.1).trans (Prod.ext rfl (Subtype.ext h1.symm))⟩
      · obtain ⟨u', hu₁, hu₂⟩ := (M₁.hgluing N₁).inl_eq_inr_iff.1
          (hw'.symm.trans ((topFace M₁ N₁).collar_zero_inr w))
        obtain ⟨h1, -⟩ := N₁.topCollar_eq_inSide hu₂
        obtain rfl : u = u' := congrArg Prod.fst (M₁.isOpenEmbedding_outSide.injective hu₁)
        exact hu ⟨u.1, (cylinderCollarTop_zero u.1).trans (Prod.ext rfl (Subtype.ext h1.symm))⟩
    · have hc := IsLocalDiffeomorphAt.comp (K := cornerModel d)
        (P := (squareGluingH M₁ M₂ N₁ N₂).Space)
        ((IsLocalDiffeomorphAt.comp (K := collarModel d) (P := Y.carrier × Icc (0 : ℝ) 1)
          (Y.doubleGluing.isLocalDiffeomorphAt_inr hu)
          (Y.cylinderDouble.symm.isLocalDiffeomorph _)).prodMap (hid 0))
        ((squareGluingH M₁ M₂ N₁ N₂).isLocalDiffeomorph_seam _)
      refine IsLocalDiffeomorphAt.of_comp_right (h := squareMap M₁ M₂ N₁ N₂) (x := (u, (0 : ℝ)))
        hc (IsLocalDiffeomorphAt.congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp (K := cornerModel d)
            (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
            ((M₂.hgluing N₂).isLocalDiffeomorph_seam (u, 0))
            ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inr ?_))
          ((eventually_abs_lt u hw).mono fun q hq ↦ M₁.squareMap_seam_inr M₂ N₁ N₂
            (lt_min_iff.1 hq)))
      rintro ⟨w', hw'⟩
      rw [(M₂.hgluing N₂).seam_of_nonpos (p := (u, (0 : ℝ))) le_rfl, neg_zero,
        halfLineMk_of_nonpos le_rfl] at hw'
      rcases (W'.gluing V').exists_inl_or_inr w' with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · have he :=
          (M₂.hgluing N₂).inl_injective (((botFace M₂ N₂).collar_zero_inl w).symm.trans hw')
        obtain ⟨h1, -⟩ := M₂.botCollar_eq_outSide he
        exact hu ⟨u.1, (cylinderCollarBot_zero u.1).trans (Prod.ext rfl (Subtype.ext h1.symm))⟩
      · obtain ⟨u', hu₁, hu₂⟩ := (M₂.hgluing N₂).inl_eq_inr_iff.1
          (hw'.symm.trans ((botFace M₂ N₂).collar_zero_inr w))
        obtain ⟨h1, -⟩ := N₂.botCollar_eq_inSide hu₂
        obtain rfl : u = u' := congrArg Prod.fst (M₂.isOpenEmbedding_outSide.injective hu₁)
        exact hu ⟨u.1, (cylinderCollarBot_zero u.1).trans (Prod.ext rfl (Subtype.ext h1.symm))⟩
    · let S : ((Y.carrier × ℝ) × ℝ) ≃ₘ^∞⟮((𝓡 d).prod 𝓘(ℝ)).prod 𝓘(ℝ),
          ((𝓡 d).prod 𝓘(ℝ)).prod 𝓘(ℝ)⟯ ((Y.carrier × ℝ) × ℝ) :=
        { toFun := fun q ↦ ((q.1.1, q.2), q.1.2)
          invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          contMDiff_toFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
            (contMDiff_snd.comp contMDiff_fst)
          contMDiff_invFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
            (contMDiff_snd.comp contMDiff_fst) }
      have hc := IsLocalDiffeomorphAt.comp (K := cornerModel d)
        (P := (squareGluingH M₁ M₂ N₁ N₂).Space)
        ((IsLocalDiffeomorphAt.comp (K := collarModel d) (P := Y.carrier × Icc (0 : ℝ) 1)
          (Y.doubleGluing.isLocalDiffeomorph_seam (y, 0))
          (Y.cylinderDouble.symm.isLocalDiffeomorph _)).prodMap (hid 0))
        ((squareGluingH M₁ M₂ N₁ N₂).isLocalDiffeomorph_seam _)
      refine IsLocalDiffeomorphAt.of_comp_right (h := squareMap M₁ M₂ N₁ N₂)
        (x := ((y, (0 : ℝ)), (0 : ℝ))) hc (IsLocalDiffeomorphAt.congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp (K := cornerModel d)
            (P := (squareGluingV M₁ M₂ N₁ N₂).Space)
            (IsLocalDiffeomorphAt.comp (K := (collarModel d).prod 𝓘(ℝ))
              (P := (W'.gluing V').Space × ℝ) (S.isLocalDiffeomorph _)
              (((W'.gluing V').isLocalDiffeomorph_seam (y, 0)).prodMap (hid 0)))
            ((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorph_seam _)) ?_)
      have hw' : 0 < min (squareWidth M₁ M₂ N₁ N₂)
          (min (outFace M₁ M₂).width (inFace N₁ N₂).width) :=
        lt_min (squareWidth_pos M₁ M₂ N₁ N₂)
          (lt_min (outFace M₁ M₂).width_pos (inFace N₁ N₂).width_pos)
      filter_upwards [eventually_abs_lt (y, (0 : ℝ)) hw,
        (continuous_fst.tendsto' ((y, (0 : ℝ)), (0 : ℝ)) (y, 0) rfl).eventually
          (eventually_abs_lt y hw')] with q hq hq'
      rw [lt_min_iff] at hq hq'
      exact M₁.squareMap_seam_seam M₂ N₁ N₂ hq hq'.1 (lt_min_iff.1 hq'.2)

/-- The inverse is well defined on the lower half of the common side. -/
theorem square_inv_agree₁ (u : Y.carrier × Icc (0 : ℝ) 1) :
    (squareGluingH M₁ M₂ N₁ N₂).inl ((M₁.vgluing M₂).inl (M₁.outSide (u, 0))) =
      (squareGluingH M₁ M₂ N₁ N₂).inr ((N₁.vgluing N₂).inl (N₁.inSide (u, 0))) := by
  refine (squareGluingH M₁ M₂ N₁ N₂).inl_eq_inr_iff.2
    ⟨Y.cylinderDouble.symm (Y.doubleGluing.inl u), ?_, ?_⟩
  · show _ = (outFace M₁ M₂).collar (Y.cylinderDouble _, 0)
    rw [Diffeomorph.apply_symm_apply, (outFace M₁ M₂).collar_zero_inl]; rfl
  · show _ = (inFace N₁ N₂).collar (Y.cylinderDouble _, 0)
    rw [Diffeomorph.apply_symm_apply, (inFace N₁ N₂).collar_zero_inl]; rfl

/-- The inverse is well defined on the upper half of the common side. -/
theorem square_inv_agree₂ (u : Y.carrier × Icc (0 : ℝ) 1) :
    (squareGluingH M₁ M₂ N₁ N₂).inl ((M₁.vgluing M₂).inr (M₂.outSide (u, 0))) =
      (squareGluingH M₁ M₂ N₁ N₂).inr ((N₁.vgluing N₂).inr (N₂.inSide (u, 0))) := by
  refine (squareGluingH M₁ M₂ N₁ N₂).inl_eq_inr_iff.2
    ⟨Y.cylinderDouble.symm (Y.doubleGluing.inr u), ?_, ?_⟩
  · show _ = (outFace M₁ M₂).collar (Y.cylinderDouble _, 0)
    rw [Diffeomorph.apply_symm_apply, (outFace M₁ M₂).collar_zero_inr]; rfl
  · show _ = (inFace N₁ N₂).collar (Y.cylinderDouble _, 0)
    rw [Diffeomorph.apply_symm_apply, (inFace N₁ N₂).collar_zero_inr]; rfl

/-- The inverse of the map between the two orders of gluing a square. -/
def squareInv : (squareGluingV M₁ M₂ N₁ N₂).Space → (squareGluingH M₁ M₂ N₁ N₂).Space :=
  (squareGluingV M₁ M₂ N₁ N₂).desc
    ((M₁.hgluing N₁).desc (fun a ↦ (squareGluingH M₁ M₂ N₁ N₂).inl ((M₁.vgluing M₂).inl a))
      (fun c ↦ (squareGluingH M₁ M₂ N₁ N₂).inr ((N₁.vgluing N₂).inl c))
      (M₁.square_inv_agree₁ M₂ N₁ N₂))
    ((M₂.hgluing N₂).desc (fun b ↦ (squareGluingH M₁ M₂ N₁ N₂).inl ((M₁.vgluing M₂).inr b))
      (fun e ↦ (squareGluingH M₁ M₂ N₁ N₂).inr ((N₁.vgluing N₂).inr e))
      (M₁.square_inv_agree₂ M₂ N₁ N₂))
    fun q ↦ by
      show CollarGluing.desc _ _ _ _ ((topFace M₁ N₁).collar (q, 0)) =
        CollarGluing.desc _ _ _ _ ((botFace M₂ N₂).collar (q, 0))
      rcases (W'.gluing V').exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [(topFace M₁ N₁).collar_zero_inl, (botFace M₂ N₂).collar_zero_inl]
        exact congrArg (squareGluingH M₁ M₂ N₁ N₂).inl ((M₁.vgluing M₂).inl_collar_zero w)
      · rw [(topFace M₁ N₁).collar_zero_inr, (botFace M₂ N₂).collar_zero_inr]
        exact congrArg (squareGluingH M₁ M₂ N₁ N₂).inr ((N₁.vgluing N₂).inl_collar_zero w)

/-- The map between the two orders of gluing is bijective. -/
theorem bijective_squareMap : Bijective (squareMap M₁ M₂ N₁ N₂) := by
  refine ⟨LeftInverse.injective (g := squareInv M₁ M₂ N₁ N₂) fun p ↦ ?_,
    RightInverse.surjective (g := squareInv M₁ M₂ N₁ N₂) fun p ↦ ?_⟩
  · rcases (squareGluingH M₁ M₂ N₁ N₂).exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rcases (M₁.vgluing M₂).exists_inl_or_inr q with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rfl
    · rcases (N₁.vgluing N₂).exists_inl_or_inr q with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rfl
  · rcases (squareGluingV M₁ M₂ N₁ N₂).exists_inl_or_inr p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rcases (M₁.hgluing N₁).exists_inl_or_inr q with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rfl
    · rcases (M₂.hgluing N₂).exists_inl_or_inr q with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rfl

/-- The diffeomorphism between the two orders of gluing a square. -/
def squareDiffeomorph :
    (squareGluingH M₁ M₂ N₁ N₂).Space ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
      (squareGluingV M₁ M₂ N₁ N₂).Space :=
  (isLocalDiffeomorph_squareMap M₁ M₂ N₁ N₂).diffeomorphOfBijective
    (bijective_squareMap M₁ M₂ N₁ N₂)

/-- The left column map preserves orientations. -/
theorem preservesOrientationAt_squareLeft {p : (M₁.vgluing M₂).Space}
    (hp : p ∈ (squareGluingH M₁ M₂ N₁ N₂).away₁) :
    PreservesOrientationAt (M₁.vcompOrientation M₂) ((M₁.hcomp N₁).vcompOrientation (M₂.hcomp N₂))
      (squareLeft M₁ M₂ N₁ N₂) p := by
  have hd := fun q hq ↦ (M₁.isLocalDiffeomorphAt_squareLeft M₂ N₁ N₂ (p := q) hq)
  have : IsManifold (cornerModel d) 1 (M₁.hgluing N₁).Space := .of_le (n := ∞) (by simp)
  have : IsManifold (cornerModel d) 1 (M₂.hgluing N₂).Space := .of_le (n := ∞) (by simp)
  suffices key : ∀ q ∈ (M₁.vgluing M₂).inl '' (M₁.vgluing M₂).away₁ ∪
      (M₁.vgluing M₂).inr '' (M₁.vgluing M₂).away₂,
      q ∈ (squareGluingH M₁ M₂ N₁ N₂).away₁ →
      PreservesOrientationAt (M₁.vcompOrientation M₂)
        ((M₁.hcomp N₁).vcompOrientation (M₂.hcomp N₂)) (squareLeft M₁ M₂ N₁ N₂) q by
    rcases (M₁.vgluing M₂).exists_away_or_zero p with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨w, rfl⟩
    · exact key _ (Or.inl ⟨a, ha, rfl⟩) hp
    · exact key _ (Or.inr ⟨a, ha, rfl⟩) hp
    · refine PreservesOrientationAt.of_frequently ((hd _ hp).contMDiffAt.of_le (by simp))
        (bijective_differential (hd _ hp) (by simp)) ?_
      refine ((mem_closure_iff_frequently.1 ((M₁.vgluing M₂).mem_closure_inl_away w)).and_eventually
        ((squareGluingH M₁ M₂ N₁ N₂).away₁.isOpen.mem_nhds hp)).mono fun q hq ↦ ?_
      exact key q (Or.inl hq.1) hq.2
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) hq
  · have h := M₁.mem_away₁_of_vgluing_inl M₂ N₁ N₂ hq
    have h' := M₁.inl_mem_squareGluingV_away₁ M₂ N₁ N₂ h ha
    exact PreservesOrientationAt.of_comp_right ((M₁.vgluing M₂).preservesOrientationAt_inl ha)
      (PreservesOrientationAt.comp (J := cornerModel d) (f := (M₁.hgluing N₁).inl)
        (g := (squareGluingV M₁ M₂ N₁ N₂).inl)
        ((squareGluingV M₁ M₂ N₁ N₂).preservesOrientationAt_inl h')
        ((M₁.hgluing N₁).preservesOrientationAt_inl
          (hc₁ := M₁.isOrientationPreserving_outSide)
          (hc₂ := N₁.isOrientationReversing_inSide) h)
        (((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inl h').mdifferentiableAt (by simp))
        (((M₁.hgluing N₁).isLocalDiffeomorphAt_inl h).mdifferentiableAt (by simp)))
      ((hd _ hq).mdifferentiableAt (by simp))
      (((M₁.vgluing M₂).isLocalDiffeomorphAt_inl ha).mdifferentiableAt (by simp))
  · have h := M₁.mem_away₁_of_vgluing_inr M₂ N₁ N₂ hq
    have h' := M₁.inl_mem_squareGluingV_away₂ M₂ N₁ N₂ h ha
    exact PreservesOrientationAt.of_comp_right ((M₁.vgluing M₂).preservesOrientationAt_inr ha)
      (PreservesOrientationAt.comp (J := cornerModel d) (f := (M₂.hgluing N₂).inl)
        (g := (squareGluingV M₁ M₂ N₁ N₂).inr)
        ((squareGluingV M₁ M₂ N₁ N₂).preservesOrientationAt_inr h')
        ((M₂.hgluing N₂).preservesOrientationAt_inl
          (hc₁ := M₂.isOrientationPreserving_outSide)
          (hc₂ := N₂.isOrientationReversing_inSide) h)
        (((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inr h').mdifferentiableAt (by simp))
        (((M₂.hgluing N₂).isLocalDiffeomorphAt_inl h).mdifferentiableAt (by simp)))
      ((hd _ hq).mdifferentiableAt (by simp))
      (((M₁.vgluing M₂).isLocalDiffeomorphAt_inr ha).mdifferentiableAt (by simp))

/-- The right column map preserves orientations. -/
theorem preservesOrientationAt_squareRight {p : (N₁.vgluing N₂).Space}
    (hp : p ∈ (squareGluingH M₁ M₂ N₁ N₂).away₂) :
    PreservesOrientationAt (N₁.vcompOrientation N₂) ((M₁.hcomp N₁).vcompOrientation (M₂.hcomp N₂))
      (squareRight M₁ M₂ N₁ N₂) p := by
  have hd := fun q hq ↦ (M₁.isLocalDiffeomorphAt_squareRight M₂ N₁ N₂ (p := q) hq)
  have : IsManifold (cornerModel d) 1 (M₁.hgluing N₁).Space := .of_le (n := ∞) (by simp)
  have : IsManifold (cornerModel d) 1 (M₂.hgluing N₂).Space := .of_le (n := ∞) (by simp)
  suffices key : ∀ q ∈ (N₁.vgluing N₂).inl '' (N₁.vgluing N₂).away₁ ∪
      (N₁.vgluing N₂).inr '' (N₁.vgluing N₂).away₂,
      q ∈ (squareGluingH M₁ M₂ N₁ N₂).away₂ →
      PreservesOrientationAt (N₁.vcompOrientation N₂)
        ((M₁.hcomp N₁).vcompOrientation (M₂.hcomp N₂)) (squareRight M₁ M₂ N₁ N₂) q by
    rcases (N₁.vgluing N₂).exists_away_or_zero p with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨w, rfl⟩
    · exact key _ (Or.inl ⟨a, ha, rfl⟩) hp
    · exact key _ (Or.inr ⟨a, ha, rfl⟩) hp
    · refine PreservesOrientationAt.of_frequently ((hd _ hp).contMDiffAt.of_le (by simp))
        (bijective_differential (hd _ hp) (by simp)) ?_
      refine ((mem_closure_iff_frequently.1 ((N₁.vgluing N₂).mem_closure_inl_away w)).and_eventually
        ((squareGluingH M₁ M₂ N₁ N₂).away₂.isOpen.mem_nhds hp)).mono fun q hq ↦ ?_
      exact key q (Or.inl hq.1) hq.2
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) hq
  · have h := M₁.mem_away₂_of_vgluing_inl M₂ N₁ N₂ hq
    have h' := M₁.inr_mem_squareGluingV_away₁ M₂ N₁ N₂ h ha
    exact PreservesOrientationAt.of_comp_right ((N₁.vgluing N₂).preservesOrientationAt_inl ha)
      (PreservesOrientationAt.comp (J := cornerModel d) (f := (M₁.hgluing N₁).inr)
        (g := (squareGluingV M₁ M₂ N₁ N₂).inl)
        ((squareGluingV M₁ M₂ N₁ N₂).preservesOrientationAt_inl h')
        ((M₁.hgluing N₁).preservesOrientationAt_inr
          (hc₁ := M₁.isOrientationPreserving_outSide)
          (hc₂ := N₁.isOrientationReversing_inSide) h)
        (((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inl h').mdifferentiableAt (by simp))
        (((M₁.hgluing N₁).isLocalDiffeomorphAt_inr h).mdifferentiableAt (by simp)))
      ((hd _ hq).mdifferentiableAt (by simp))
      (((N₁.vgluing N₂).isLocalDiffeomorphAt_inl ha).mdifferentiableAt (by simp))
  · have h := M₁.mem_away₂_of_vgluing_inr M₂ N₁ N₂ hq
    have h' := M₁.inr_mem_squareGluingV_away₂ M₂ N₁ N₂ h ha
    exact PreservesOrientationAt.of_comp_right ((N₁.vgluing N₂).preservesOrientationAt_inr ha)
      (PreservesOrientationAt.comp (J := cornerModel d) (f := (M₂.hgluing N₂).inr)
        (g := (squareGluingV M₁ M₂ N₁ N₂).inr)
        ((squareGluingV M₁ M₂ N₁ N₂).preservesOrientationAt_inr h')
        ((M₂.hgluing N₂).preservesOrientationAt_inr
          (hc₁ := M₂.isOrientationPreserving_outSide)
          (hc₂ := N₂.isOrientationReversing_inSide) h)
        (((squareGluingV M₁ M₂ N₁ N₂).isLocalDiffeomorphAt_inr h').mdifferentiableAt (by simp))
        (((M₂.hgluing N₂).isLocalDiffeomorphAt_inr h).mdifferentiableAt (by simp)))
      ((hd _ hq).mdifferentiableAt (by simp))
      (((N₁.vgluing N₂).isLocalDiffeomorphAt_inr ha).mdifferentiableAt (by simp))

/-- A property holding below some height holds near the zero section. -/
theorem eventually_height {A : Type*} [TopologicalSpace A] (a : A) {δ : ℝ} (hδ : 0 < δ)
    {P : A × EuclideanHalfSpace 1 → Prop} (h : ∀ b s, halfLineCoord s < δ → P (b, s)) :
    ∀ᶠ p in 𝓝 (a, (0 : EuclideanHalfSpace 1)), P p := by
  filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_snd)
    continuous_const).mem_nhds (show halfLineCoord (0 : EuclideanHalfSpace 1) < δ by
      rwa [halfLineCoord_zero])] with p hp
  exact h p.1 p.2 hp

/-- The interchange law, with the map of components of the rearranged square. -/
theorem isEquivalentVia_interchange :
    IsEquivalentVia ((M₁.vcomp M₂).hcomp (N₁.vcomp N₂)) ((M₁.hcomp N₁).vcomp (M₂.hcomp N₂))
      (squareDiffeomorph M₁ M₂ N₁ N₂).continuous.connectedComponentsMap := by
  refine ⟨squareDiffeomorph M₁ M₂ N₁ N₂, ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_,
    fun _ ↦ rfl⟩
  · exact (squareGluingH M₁ M₂ N₁ N₂).isOrientationPreserving_of_away
      (hc₁ := (M₁.vcomp M₂).isOrientationPreserving_outSide)
      (hc₂ := (N₁.vcomp N₂).isOrientationReversing_inSide)
      (squareDiffeomorph M₁ M₂ N₁ N₂).isLocalDiffeomorph
      (fun _ hw ↦ M₁.preservesOrientationAt_squareLeft M₂ N₁ N₂ hw)
      (fun _ hw ↦ M₁.preservesOrientationAt_squareRight M₂ N₁ N₂ hw)
  · have h₁ := (botFace M₁ N₁).width_pos
    have h₂ := (botFace (M₁.vcomp M₂) (N₁.vcomp N₂)).width_pos
    refine eventually_height q (lt_min (div_pos h₁ (by norm_num : (0 : ℝ) < 8))
      (div_pos h₂ (by norm_num : (0 : ℝ) < 8))) fun b s hs ↦ ?_
    rw [lt_min_iff] at hs
    rcases (W.gluing V).exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (congrArg (squareMap M₁ M₂ N₁ N₂)
        ((botFace (M₁.vcomp M₂) (N₁.vcomp N₂)).collar_inl_of_le (a := w) hs.2.le)).trans
          (congrArg (squareGluingV M₁ M₂ N₁ N₂).inl ((botFace M₁ N₁).collar_inl_of_le hs.1.le).symm)
    · exact (congrArg (squareMap M₁ M₂ N₁ N₂)
        ((botFace (M₁.vcomp M₂) (N₁.vcomp N₂)).collar_inr_of_le (b := w) hs.2.le)).trans
          (congrArg (squareGluingV M₁ M₂ N₁ N₂).inl ((botFace M₁ N₁).collar_inr_of_le hs.1.le).symm)
  · have h₁ := (topFace M₂ N₂).width_pos
    have h₂ := (topFace (M₁.vcomp M₂) (N₁.vcomp N₂)).width_pos
    refine eventually_height q (lt_min (div_pos h₁ (by norm_num : (0 : ℝ) < 8))
      (div_pos h₂ (by norm_num : (0 : ℝ) < 8))) fun b s hs ↦ ?_
    rw [lt_min_iff] at hs
    rcases (W''.gluing V'').exists_inl_or_inr b with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (congrArg (squareMap M₁ M₂ N₁ N₂)
        ((topFace (M₁.vcomp M₂) (N₁.vcomp N₂)).collar_inl_of_le (a := w) hs.2.le)).trans
          (congrArg (squareGluingV M₁ M₂ N₁ N₂).inr ((topFace M₂ N₂).collar_inl_of_le hs.1.le).symm)
    · exact (congrArg (squareMap M₁ M₂ N₁ N₂)
        ((topFace (M₁.vcomp M₂) (N₁.vcomp N₂)).collar_inr_of_le (b := w) hs.2.le)).trans
          (congrArg (squareGluingV M₁ M₂ N₁ N₂).inr ((topFace M₂ N₂).collar_inr_of_le hs.1.le).symm)
  · have h₁ := (inFace M₁ M₂).width_pos
    have h₂ := (inFace (M₁.hcomp N₁) (M₂.hcomp N₂)).width_pos
    refine eventually_height q (lt_min (div_pos h₁ (by norm_num : (0 : ℝ) < 8))
      (div_pos h₂ (by norm_num : (0 : ℝ) < 8))) fun b s hs ↦ ?_
    rw [lt_min_iff] at hs
    show squareLeft M₁ M₂ N₁ N₂ ((inFace M₁ M₂).collar (X.cylinderDouble b, s)) =
      (inFace (M₁.hcomp N₁) (M₂.hcomp N₂)).collar (X.cylinderDouble b, s)
    rcases X.doubleGluing.exists_inl_or_inr (X.cylinderDouble b) with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rw [← hu]
    · rw [(inFace M₁ M₂).collar_inl_of_le hs.1.le,
        (inFace (M₁.hcomp N₁) (M₂.hcomp N₂)).collar_inl_of_le hs.2.le]
      rfl
    · rw [(inFace M₁ M₂).collar_inr_of_le hs.1.le,
        (inFace (M₁.hcomp N₁) (M₂.hcomp N₂)).collar_inr_of_le hs.2.le]
      rfl
  · have h₁ := (outFace N₁ N₂).width_pos
    have h₂ := (outFace (M₁.hcomp N₁) (M₂.hcomp N₂)).width_pos
    refine eventually_height q (lt_min (div_pos h₁ (by norm_num : (0 : ℝ) < 8))
      (div_pos h₂ (by norm_num : (0 : ℝ) < 8))) fun b s hs ↦ ?_
    rw [lt_min_iff] at hs
    show squareRight M₁ M₂ N₁ N₂ ((outFace N₁ N₂).collar (Z.cylinderDouble b, s)) =
      (outFace (M₁.hcomp N₁) (M₂.hcomp N₂)).collar (Z.cylinderDouble b, s)
    rcases Z.doubleGluing.exists_inl_or_inr (Z.cylinderDouble b) with ⟨u, hu⟩ | ⟨u, hu⟩ <;>
      rw [← hu]
    · rw [(outFace N₁ N₂).collar_inl_of_le hs.1.le,
        (outFace (M₁.hcomp N₁) (M₂.hcomp N₂)).collar_inl_of_le hs.2.le]
      rfl
    · rw [(outFace N₁ N₂).collar_inr_of_le hs.1.le,
        (outFace (M₁.hcomp N₁) (M₂.hcomp N₂)).collar_inr_of_le hs.2.le]
      rfl

/-- The interchange law. -/
theorem interchange :
    IsEquivalent ((M₁.vcomp M₂).hcomp (N₁.vcomp N₂)) ((M₁.hcomp N₁).vcomp (M₂.hcomp N₂)) :=
  (isEquivalentVia_interchange M₁ M₂ N₁ N₂).isEquivalent

end Canon.CornerBordism
