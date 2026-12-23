import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Drawing

/-!
# Drawings of closed graphs with coupons from any family

A closed graph in space shrinks into the open cube, where it is a tangle without free ends, and a
motion of such tangles is an isotopy of closed graphs. So every closed graph in space is isotopic
to a drawing of a closed sliced diagram, whatever the colours and the family of coupons.

## Main results

* `Canon.Skein.RibbonTangle.exists_isIsotopic_isDrawing`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Closed graphs that are isotopic as tangles in the cube are isotopic. -/
theorem isIsotopic_of_relIsotopic {G G' : Tangle κ Coupon} (h : RelIsotopic G G') :
    (G.numEnds = 0 ↔ G'.numEnds = 0) ∧ ∀ (hG : G.numEnds = 0) (hG' : G'.numEnds = 0),
      ClosedEmbeddedRibbonGraph.IsIsotopic
        (⟨G, hG⟩ : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) ⟨G', hG'⟩ := by
  induction h with
  | rel A B hAB =>
    obtain ⟨m⟩ := hAB
    refine ⟨by rw [m.numEnds_eq], fun hA hB => .rel _ _ ⟨m.loop, m.edge, m.coupon, m.smooth_loop,
      m.smooth_edge, m.smooth_coupon, fun s => ?_, m.loop_zero, m.edge_zero, m.coupon_zero,
      m.hasPieces_one⟩⟩
    obtain ⟨S, hn, hS⟩ := m.exists_tangle s
    exact ⟨⟨S, hn.trans hA⟩, hS⟩
  | refl A => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
  | symm A B _ ih => exact ⟨ih.1.symm, fun h h' => Relation.EqvGen.symm _ _ (ih.2 h' h)⟩
  | trans A B C _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h h' =>
      Relation.EqvGen.trans _ _ _ (ih.2 h (ih.1.1 h)) (ih'.2 (ih.1.1 h) h')⟩

/-- Every closed graph in space is isotopic to one in the open cube. -/
theorem exists_isIsotopic_mem_modelBox (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
      T.IsIsotopic T' ∧ T'.1.image ⊆ modelBox := by
  obtain ⟨R, hR⟩ := T.1.isCompact_image.isBounded.exists_norm_le
  set q : ℝ := 1 / (max R 0 + 1) with hq
  have hq0 : 0 < q := by positivity
  let σ := Real.smoothTransition
  let a : ℝ → ℝ := fun s => 1 - σ s + σ s * q
  have ha : ∀ s, 0 < a s := fun s => by
    have h0 : 0 ≤ σ s := Real.smoothTransition.nonneg s
    have h1 : σ s ≤ 1 := Real.smoothTransition.le_one s
    rcases h1.eq_or_lt with h1 | h1
    · simp [a, h1, hq0]
    · have := mul_nonneg h0 hq0.le
      simp only [a]
      linarith
  let g : ℝ → Space → Space := fun s z => a s • z
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => g p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine ContDiff.contMDiff ?_
    exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)).smul contDiff_snd
  have hinj : ∀ s, Injective (g s) := fun s x y h => smul_right_injective Space (ha s).ne' h
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (g s) x) := fun s x => by
    have hd : HasFDerivAt (g s) (a s • ContinuousLinearMap.id ℝ Space) x :=
      (hasFDerivAt_id x).const_smul (a s)
    rw [mfderiv_eq_fderiv]
    show Injective (fderiv ℝ (g s) x : Space → Space)
    rw [hd.fderiv]
    exact fun u v h => smul_right_injective Space (ha s).ne' h
  refine ⟨_, ClosedEmbeddedRibbonGraph.isIsotopic_map T hg hinj himm
    (fun x => by simp [g, a, σ, Real.smoothTransition.zero_of_nonpos]), ?_⟩
  intro w hw
  rw [ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  intro i
  have h1 : a 1 = q := by simp [a, σ, Real.smoothTransition.one_of_one_le]
  show |(a 1 • z) i| < 1
  rw [h1, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hq0, hq, one_div, inv_mul_lt_iff₀
    (by positivity), mul_one]
  calc |z i| = ‖z i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖z‖ := PiLp.norm_apply_le z i
    _ ≤ R := hR z hz
    _ ≤ max R 0 := le_max_left ..
    _ < max R 0 + 1 := lt_add_one _

/-- A closed graph in the open cube is a tangle in it. -/
theorem exists_isBoxed (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
    (hT : T.1.image ⊆ modelBox) :
    ∃ δ, IsBoxed T.1 δ ∧ ∀ z ∈ T.1.image, |z 1| < 1 - δ := by
  obtain ⟨m, hm, hle⟩ := T.1.isCompact_image.exists_forall_le' (f := fun z : Space => 1 - |z 1|)
    (a := 0) (continuousOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs
      |>.continuousOn)) fun z hz => sub_pos.2 (hT hz 1)
  have hsmall : ∀ z ∈ T.1.image, |z 1| < 1 - m / 2 := fun z hz => by linarith [hle z hz]
  have hedge : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.1.edge i t).proj ∈ T.1.image := fun i t ht =>
    .inl (mem_iUnion.2 ⟨.inr i, t, ht, rfl⟩)
  refine ⟨m / 2, ⟨by linarith, fun i t => ?_, fun c p hp => ?_, fun i t ht => ?_,
    fun i b hb => ?_, fun i t ht h => ?_⟩, hsmall⟩
  · have h : (T.1.loop i t).proj ∈ T.1.image := .inl (mem_iUnion.2 ⟨.inl i, t, mem_univ _, rfl⟩)
    exact ⟨hT h, hsmall _ h⟩
  · have h : T.1.coupon c p ∈ T.1.image := .inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩)
    exact ⟨hT h, hsmall _ h⟩
  · exact hT (hedge i t (Ioo_subset_Icc_self ht))
  · obtain ⟨k, -⟩ := hb
    exact (Fin.cast T.2 k).elim0
  · exact absurd h (not_le.2 (hsmall _ (hedge i t ht)))

/-- **Every closed graph in space is isotopic to a drawing of a closed sliced diagram**, framed to
the left in the plane, with generic projection and slices that meet at quiet heights. -/
theorem exists_isIsotopic_isDrawing_isGenericProjection
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) :
    ∃ (T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) (d : SlicedTangle κ Coupon [] []),
      T.IsIsotopic T' ∧ IsDrawing (RibbonPicture.ofGraph T'.1) d ∧
        HasFlatCoupons T'.1 ∧ IsQuietWordPicture T'.1 d.slices [] (-1) 1 ∧
        IsLeftFramed T'.1 ∧ IsGenericProjection T'.1 := by
  obtain ⟨T₁, hT₁, hbox⟩ := exists_isIsotopic_mem_modelBox T
  obtain ⟨δ, hδ, hsmall⟩ := exists_isBoxed T₁ hbox
  obtain ⟨G₁, δ₁, ρ, τ, r₁, b₁, f₁, l₁, c₁, g₁⟩ := hδ.exists_generalPosition
  obtain ⟨G', δ', r₂, b₂, f₂, l₂, g₂⟩ := exists_isGenericProjection b₁ f₁ l₁ c₁ g₁
  obtain ⟨w, s, t, hw, hpic, hs, ht⟩ := exists_word b₂ f₂ l₂ g₂ _ (-1) ⟨le_rfl, by norm_num⟩
    (isQuiet_face b₂ (by simp)) le_rfl
  have hrel : RelIsotopic T₁.1 G' := r₁.trans r₂
  have hempty : ∀ y : ℝ, |y| = 1 → levelSet T₁.1 y = ∅ := fun y hy =>
    eq_empty_iff_forall_notMem.2 fun w hw => by
      have h := hsmall w (by
        rw [← RibbonPicture.points_ofGraph]
        exact .inl hw.1)
      rw [hw.2, hy] at h
      linarith [hδ.pos]
  have hnil : ∀ (y : ℝ) {s : List (TangleEnd κ)}, |y| = 1 →
      HasEnds (RibbonPicture.ofGraph G') (levelSet G' y) s → s = [] := fun y s hy hs => by
    rw [hrel.levelSet_eq hy, hempty y hy] at hs
    exact hs.unique ⟨[], rfl, List.Pairwise.nil, fun z => by simp, Set.empty_subset _, by simp⟩
  obtain rfl := hnil (-1) (by simp) hs
  obtain rfl := hnil 1 abs_one ht
  obtain ⟨hiff, hiso⟩ := isIsotopic_of_relIsotopic hrel
  exact ⟨⟨G', hiff.1 T₁.2⟩, ⟨w, hw⟩, Relation.EqvGen.trans _ _ _ hT₁ (hiso T₁.2 _),
    ⟨points_mem b₂, hpic.isWordPicture, RibbonPicture.isOfArcs_ofGraph G'⟩, f₂, hpic, l₂, g₂⟩

/-- Every closed graph in space is isotopic to a drawing of a closed sliced diagram, with slices
that meet at quiet heights. -/
theorem exists_isIsotopic_isDrawing (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) :
    ∃ (T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) (d : SlicedTangle κ Coupon [] []),
      T.IsIsotopic T' ∧ IsDrawing (RibbonPicture.ofGraph T'.1) d ∧
        HasFlatCoupons T'.1 ∧ IsQuietWordPicture T'.1 d.slices [] (-1) 1 :=
  let ⟨T', d, h₁, h₂, h₃, h₄, _⟩ := exists_isIsotopic_isDrawing_isGenericProjection T
  ⟨T', d, h₁, h₂, h₃, h₄⟩

end Canon.Skein.RibbonTangle

end
