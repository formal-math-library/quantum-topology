/-
The collapses of a connected sum onto its summands.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopShrink
import Canon.TuraevViro.GromovNorm.Proofs.Superadditive.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The collapses of a connected sum

The spheres `‖x‖ = exp t` in the coordinates of a connected sum are a band along which the sum is
cut into the two summands without open balls.  A radial map of the coordinates gives a map onto
the first summand that sends the second side, and the band with it, to the centre and does not
move the points far from the ball.  So cell cocycles of the summands give one of the sum.

## Main results

* `TuraevViro.Superadditive.exists_collapse`: the collapse.
* `TuraevViro.Superadditive.hasCellCocycle_of_isSumBy`: the cocycle of a connected sum.
-/

open Set Topology Metric Function TopManifold
open Manifold3.Additivity KneserMilnor

noncomputable section

universe u

namespace TuraevViro.Superadditive

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Coords

variable {X : Type u} [TopologicalSpace X] [T2Space X] {i : E3 → X} (hi : IsOpenEmbedding i)
include hi

omit [T2Space X] in
/-- Coordinates magnified by a positive factor. -/
theorem isOpenEmbedding_magnified {R : ℝ} (hR : 0 < R) :
    IsOpenEmbedding fun x : E3 => i (R • x) :=
  hi.comp (Homeomorph.smulOfNeZero R hR.ne').isOpenEmbedding

/-- The complement of an open ball of coordinates is a retract of that of the centre. -/
theorem exists_retraction_ball {R : ℝ} (hR : 0 < R) :
    ∃ ρ : C(↥({i 0}ᶜ : Set X), ↥(i '' ball 0 R)ᶜ), ∀ (a : ↥({i 0}ᶜ : Set X))
      (ha : (a : X) ∉ i '' ball 0 R), ρ a = ⟨a, ha⟩ := by
  set i' : E3 → X := fun x => i (R • x) with hi'def
  have hi' : IsOpenEmbedding i' := isOpenEmbedding_magnified hi hR
  let g : E3 → E3 := fun x => max 1 ‖x‖⁻¹ • x
  have hg : ∀ x, 1 ≤ ‖x‖ → g x = x := fun x hx => by
    simp only [g, max_eq_left (inv_le_one_of_one_le₀ hx), one_smul]
  have hmem : ∀ a : ↥({i 0}ᶜ : Set X), inCoords i' g a ∈ (i '' ball 0 R)ᶜ := by
    rintro a ⟨y, hy, hya⟩
    by_cases h : (a : X) ∈ range i'
    · obtain ⟨x, hx⟩ := h
      rw [← hx, inCoords_apply hi'.injective] at hya
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact a.2 (by rw [mem_singleton_iff, ← hx, hi'def]; simp)
      rw [hi.injective hya, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le,
        norm_smul, Real.norm_of_nonneg (le_trans zero_le_one (le_max_left _ _))] at hy
      have : 1 ≤ max 1 ‖x‖⁻¹ * ‖x‖ := le_trans (le_of_eq (inv_mul_cancel₀
        (norm_pos_iff.2 hx0).ne').symm) (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (norm_nonneg x))
      nlinarith
    · rw [show inCoords i' g a = (a : X) from extend_apply' _ _ _ h] at hya
      exact h ⟨R⁻¹ • y, by
        rw [hi'def]; simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, hya]⟩
  have hcont : Continuous fun a : ↥({i 0}ᶜ : Set X) => inCoords i' g a := by
    refine continuous_iff_continuousAt.2 fun a => ?_
    refine (continuousAt_inCoords hi' hg ?_).comp continuous_subtype_val.continuousAt
    by_cases h : (a : X) ∈ range i'
    · obtain ⟨x, hx⟩ := h
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact a.2 (by rw [mem_singleton_iff, ← hx, hi'def]; simp)
      refine Or.inr ⟨x, hx, ?_⟩
      exact ((continuousAt_const.max (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx0))).smul
        continuousAt_id)
    · exact Or.inl fun ⟨x, _, hx⟩ => h ⟨x, hx⟩
  refine ⟨⟨fun a => ⟨_, hmem a⟩, hcont.subtype_mk _⟩, fun a ha => Subtype.ext ?_⟩
  by_cases h : (a : X) ∈ range i'
  · obtain ⟨x, hx⟩ := h
    show inCoords i' g a = a
    rw [← hx, inCoords_apply hi'.injective, hg]
    refine not_lt.1 fun h1 => ha ⟨R • x, ?_, hx⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR h1
  · exact extend_apply' _ _ _ h

/-- The complement of an open ball of coordinates in a connected space. -/
theorem compl_ball_properties [PreconnectedSpace X] [LocallyPathConnectedSpace X] {R : ℝ}
    (hR : 0 < R) : IsConnected (i '' ball 0 R)ᶜ ∧
      LocallyPathConnectedSpace ↥(i '' ball 0 R)ᶜ := by
  obtain ⟨ρ, hρ⟩ := exists_retraction_ball hi hR
  have : LocallyPathConnectedSpace ↥({i 0}ᶜ : Set X) :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  have hsub : ∀ a : ↥(i '' ball 0 R)ᶜ, (a : X) ∈ ({i 0}ᶜ : Set X) := fun a h =>
    a.2 ⟨0, mem_ball_self hR, (mem_singleton_iff.1 h).symm⟩
  have hsec : LeftInverse ρ fun a => ⟨a, hsub a⟩ := fun a =>
    (hρ ⟨(a : X), hsub a⟩ a.2).trans (Subtype.ext rfl)
  have hq : IsQuotientMap ρ :=
    IsQuotientMap.of_inverse (continuous_subtype_val.subtype_mk hsub) ρ.continuous hsec
  refine ⟨?_, hq.locallyPathConnectedSpace⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E3)
  have : Nonempty ↥({i 0}ᶜ : Set X) := ⟨⟨i x, fun h => hx (hi.injective h)⟩⟩
  have : PreconnectedSpace ↥({i 0}ᶜ : Set X) :=
    Subtype.preconnectedSpace (isPreconnected_compl_center hi)
  have : ConnectedSpace ↥({i 0}ᶜ : Set X) := { toNonempty := inferInstance }
  exact isConnected_iff_connectedSpace.2
    (hq.surjective.connectedSpace ρ.continuous)

end Coords

variable {A B P : OrientedManifold.{u} 3} {i₁ : E3 → A.carrier} {i₂ : E3 → B.carrier}
  {j₁ : A.carrier → P.carrier} {j₂ : B.carrier → P.carrier} (h : IsSumBy i₁ i₂ j₁ j₂)
include h

/-- The boundary of the sum seen in the first summand. -/
theorem apply_mem_boundary_iff {x : A.carrier} (hx : x ≠ i₁ 0) :
    j₁ x ∈ manifoldBoundary (2 + 1) P.carrier ↔ x ∈ manifoldBoundary (2 + 1) A.carrier :=
  have := A.isTopologicalManifold.t2Space
  (mem_boundary_iff_of_isOpenEmbedding h.piece₁ ⟨x, hx⟩).trans
    (mem_boundary_iff_of_isOpenEmbedding
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal ⟨x, hx⟩).symm

/-- **The collapse onto the first summand.** -/
theorem exists_collapse [CompactSpace A.carrier] :
    ∃ f : C(P.carrier, A.carrier),
      IsCollapse f (i₁ 0) (j₁ '' (i₁ '' closedBall 0 3)ᶜ)ᶜ := by
  classical
  have := A.isTopologicalManifold.t2Space
  have := P.isTopologicalManifold.t2Space
  set i : E3 → A.carrier := fun x => i₁ ((4 : ℝ) • x) with hidef
  have hi : IsOpenEmbedding i := isOpenEmbedding_magnified h.chart₁ (by norm_num)
  have hi0 : i 0 = i₁ 0 := by rw [hidef]; simp
  have hi4 : ∀ x, i₁ x = i ((4 : ℝ)⁻¹ • x) := fun x => by rw [hidef]; simp
  let φ : E3 → E3 := fun x => max 0 (min 1 (4 * ‖x‖ - 3)) • x
  have hφ : ∀ x, 1 ≤ ‖x‖ → φ x = x := fun x hx => by
    simp only [φ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
  have hφ0 : ∀ x, ‖x‖ ≤ 3 / 4 → φ x = 0 := fun x hx => by
    simp only [φ]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul]
  have hψc : Continuous (inCoords i φ) := continuous_iff_continuousAt.2 fun x => by
    refine continuousAt_inCoords hi hφ ?_
    by_cases hx : x ∈ range i
    · obtain ⟨y, hy⟩ := hx
      exact Or.inr ⟨y, hy, (by fun_prop : Continuous φ).continuousAt⟩
    · exact Or.inl fun hh => hx (image_subset_range _ _ hh)
  set J := ({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁ with hJ
  let f : P.carrier → A.carrier :=
    extend J (fun x : ↥({i₁ 0}ᶜ : Set A.carrier) => inCoords i φ x) fun _ => i₁ 0
  have hfJ : ∀ x : ↥({i₁ 0}ᶜ : Set A.carrier), f (J x) = inCoords i φ x := fun x =>
    h.piece₁.injective.extend_apply _ _ x
  have hf0 : ∀ y, y ∉ range J → f y = i₁ 0 := fun y hy => extend_apply' _ _ _ hy
  have hzero : ∀ x : ↥({i₁ 0}ᶜ : Set A.carrier), (x : A.carrier) ∈ i₁ '' closedBall 0 3 →
      f (J x) = i₁ 0 := by
    rintro x ⟨y, hy, hyx⟩
    rw [hfJ, ← hyx, hi4, inCoords_apply hi.injective, hφ0, hi0]
    rw [mem_closedBall_zero_iff] at hy
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  have hconst : ∀ y ∈ (j₁ '' (i₁ '' closedBall 0 3)ᶜ)ᶜ, f y = i₁ 0 := by
    intro y hy
    by_cases hyJ : y ∈ range J
    · obtain ⟨x, rfl⟩ := hyJ
      exact hzero x (not_not.1 fun hx => hy ⟨x, hx, rfl⟩)
    · exact hf0 y hyJ
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hyJ : y ∈ range J
    · obtain ⟨x, rfl⟩ := hyJ
      refine h.piece₁.continuousAt_iff.1 ?_
      rw [show f ∘ J = fun x : ↥({i₁ 0}ᶜ : Set A.carrier) => inCoords i φ x from funext hfJ]
      exact (hψc.comp continuous_subtype_val).continuousAt
    · have hK : IsClosed (j₁ '' (i₁ '' ball 0 2)ᶜ) :=
        ((h.chart₁.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
          ((continuousOn_iff_continuous_domRestrict.2 h.piece₁.continuous).mono
            fun x hx e => hx ⟨0, mem_ball_self two_pos, (mem_singleton_iff.1 e).symm⟩)).isClosed
      refine (continuousAt_const (y := i₁ 0)).congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds (show y ∈ (j₁ '' (i₁ '' ball 0 2)ᶜ)ᶜ from
        fun ⟨x, hx, hxy⟩ => hyJ ⟨⟨x, fun e => hx ⟨0, mem_ball_self two_pos,
          (mem_singleton_iff.1 e).symm⟩⟩, hxy⟩)] with y' hy'
      refine (hconst y' ?_).symm
      rintro ⟨x, hx, rfl⟩
      exact hy' ⟨x, fun ⟨v, hv, hvx⟩ => hx ⟨v, mem_closedBall_zero_iff.2
        ((mem_ball_zero_iff.1 hv).le.trans (by norm_num)), hvx⟩, rfl⟩
  have hne : ∀ x : E3, x ≠ 0 → i₁ x ≠ i₁ 0 := fun x hx e => hx (h.chart₁.injective e)
  refine ⟨⟨f, hfc⟩, hconst, fun hb => notMem_boundary_of_mem_source
    (h.chart₁.toOpenPartialHomeomorph i₁).symm (by simp) hb, fun y hy => ?_, ?_⟩
  · show f y ∈ _
    by_cases hyJ : y ∈ range J
    · obtain ⟨⟨x, hx⟩, rfl⟩ := hyJ
      have hxA := (apply_mem_boundary_iff h hx).1 hy
      refine Or.inr ?_
      rw [hfJ, show inCoords i φ x = x from extend_apply' _ _ _ fun ⟨v, hv⟩ => ?_]
      · exact hxA
      · exact notMem_boundary_of_mem_source (hi.toOpenPartialHomeomorph i).symm
          (x := x) (by simp [← hv]) hxA
    · exact Or.inl (hf0 y hyJ)
  -- the simple point
  set V : Set A.carrier := i₁ '' {x : E3 | 4 < ‖x‖} with hV
  have hVo : IsOpen V := h.chart₁.isOpenMap _ (isOpen_lt continuous_const continuous_norm)
  have hVne : ∀ v ∈ V, v ∈ ({i₁ 0}ᶜ : Set A.carrier) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hne x (norm_pos_iff.1 (lt_trans (by norm_num) hx))
  have hkey : ∀ x : E3, 4 < ‖x‖ → f (j₁ (i₁ x)) = i₁ x ∧
      ∀ y, f y = i₁ x → y = j₁ (i₁ x) := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hx)
    have hn : 1 < ‖(4 : ℝ)⁻¹ • x‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    refine ⟨?_, fun y hy => ?_⟩
    · rw [show j₁ (i₁ x) = J ⟨i₁ x, hne x hx0⟩ from rfl, hfJ]
      show inCoords i φ (i₁ x) = i₁ x
      rw [hi4, inCoords_apply hi.injective, hφ _ hn.le]
    · by_cases hyJ : y ∈ range J
      · obtain ⟨⟨v, hv⟩, rfl⟩ := hyJ
        rw [hfJ] at hy
        show j₁ v = _
        by_cases hr : v ∈ range i
        · obtain ⟨w, rfl⟩ := hr
          rw [inCoords_apply hi.injective, hi4] at hy
          have hw := hi.injective hy
          have hw1 : 1 ≤ ‖w‖ := by
            refine hn.le.trans ?_
            rw [← hw, norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
            exact mul_le_of_le_one_left (norm_nonneg w)
              (max_le zero_le_one (min_le_left _ _))
          rw [hφ w hw1] at hw
          rw [hw, ← hi4]
        · rw [show inCoords i φ v = v from extend_apply' _ _ _ hr] at hy
          exact absurd ⟨_, (hy.trans (hi4 x)).symm⟩ hr
      · exact absurd ((hf0 y hyJ).symm.trans hy).symm (hne x hx0)
  obtain ⟨x₀, hx₀⟩ : ∃ x : E3, 4 < ‖x‖ :=
    ⟨EuclideanSpace.single (0 : Fin 3) (5 : ℝ), by simp; norm_num⟩
  let g : V → P.carrier := fun v => j₁ v
  have hg : IsOpenEmbedding g := h.piece₁.comp (IsOpenEmbedding.of_comp
    (fun v : V => (⟨v, hVne v v.2⟩ : ↥({i₁ 0}ᶜ : Set A.carrier)))
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal hVo.isOpenEmbedding_subtypeVal)
  let eU : V ≃ₜ range g := hg.isEmbedding.toHomeomorph
  have hfU : (range g).domRestrict f = Subtype.val ∘ eU.symm := by
    funext y
    obtain ⟨v, rfl⟩ := eU.surjective y
    rw [comp_apply, eU.symm_apply_apply]
    obtain ⟨_, x, hx, rfl⟩ := v
    exact (hkey x hx).1
  refine ⟨range g, j₁ (i₁ x₀), hg.isOpen_range, ?_, ?_,
    ⟨⟨i₁ x₀, x₀, hx₀, rfl⟩, rfl⟩, fun y hy => ?_⟩
  · rintro _ ⟨⟨v, hv⟩, rfl⟩ hb
    have hvb := (apply_mem_boundary_iff h (hVne _ hv)).1 hb
    obtain ⟨x, -, rfl⟩ := hv
    exact notMem_boundary_of_mem_source (h.chart₁.toOpenPartialHomeomorph i₁).symm
      (x := i₁ x) (by simp) hvb
  · show IsOpenEmbedding ((range g).domRestrict f)
    rw [hfU]
    exact hVo.isOpenEmbedding_subtypeVal.comp eU.symm.isOpenEmbedding
  · exact (hkey x₀ hx₀).2 y ((show f y = f _ from hy).trans (hkey x₀ hx₀).1)

/-- **The cocycle of a connected sum.** -/
theorem hasCellCocycle_of_isSumBy [CompactSpace A.carrier] [ConnectedSpace A.carrier]
    [CompactSpace B.carrier] [ConnectedSpace B.carrier] [CompactSpace P.carrier]
    [ConnectedSpace P.carrier]
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) P.carrier)ᶜ)
    (νA : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) A.carrier)ᶜ)
    (νB : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) B.carrier)ᶜ) {tA tB : ℝ}
    (hA : HasCellCocycle A.carrier tA) (hB : HasCellCocycle B.carrier tB) :
    HasCellCocycle P.carrier (tA + tB) := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have := P.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.locallyPathConnectedSpace
  have := B.isTopologicalManifold.locallyPathConnectedSpace
  -- the band
  let pre : ↥({0}ᶜ : Set E3) → P.carrier := fun x => j₁ (i₁ x)
  have hpre : IsOpenEmbedding pre := h.piece₁.comp (IsOpenEmbedding.of_comp
    (fun x : ↥({0}ᶜ : Set E3) => (⟨i₁ x, fun e => x.2 (h.chart₁.injective e)⟩ :
      ↥({i₁ 0}ᶜ : Set A.carrier)))
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
    (h.chart₁.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal))
  let θ : sphere (0 : E3) 1 × ℝ ≃ₜ ↥({0}ᶜ : Set E3) :=
    ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd E3).symm
  have hθ : ∀ q, (θ q : E3) = Real.exp q.2 • (q.1 : E3) := fun q => rfl
  set κ : sphere (0 : E3) 1 × ℝ → P.carrier := pre ∘ θ with hκdef
  have hκ : IsOpenEmbedding κ := hpre.comp θ.isOpenEmbedding
  let ι : sphere (0 : E3) 1 → P.carrier := fun u => κ (u, 0)
  have hι : IsEmbedding ι := hκ.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let eS : sphere (0 : E3) 1 ≃ₜ range ι := hι.toHomeomorph
  set c : range ι × ℝ → P.carrier := fun q => κ (eS.symm q.1, q.2) with hcdef
  have hc : IsOpenEmbedding c :=
    hκ.comp (eS.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  have hc0 : ∀ s : range ι, c (s, 0) = s := by
    rintro ⟨_, u, rfl⟩
    show κ (eS.symm (eS u), 0) = _
    rw [eS.symm_apply_apply]
  have hcimage : ∀ J : Set ℝ, c '' {q | q.2 ∈ J} = κ '' {q | q.2 ∈ J} := fun J => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(eS q.1, q.2), hq, by rw [hcdef]; simp⟩
  have hS : IsCompact (range ι) := isCompact_range hι.continuous
  have hcl : IsClosed (c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) := by
    rw [hcimage, show {q : sphere (0 : E3) 1 × ℝ | q.2 ∈ Icc (-1 : ℝ) 1} =
      univ ×ˢ Icc (-1 : ℝ) 1 from Set.ext fun q => (by simp)]
    exact ((isCompact_univ.prod isCompact_Icc).image hκ.continuous).isClosed
  have hnorm : ∀ q : sphere (0 : E3) 1 × ℝ, ‖(θ q : E3)‖ = Real.exp q.2 := fun q => by
    rw [hθ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      mem_sphere_zero_iff_norm.1 q.1.2, mul_one]
  have hκ₂ : ∀ q, κ q = j₂ (i₂ (EuclideanGeometry.inversion 0 1 (θ q : E3))) ∧
      ‖EuclideanGeometry.inversion 0 1 (θ q : E3)‖ = Real.exp (-q.2) := fun q =>
    ⟨h.glue _ (θ q).2, by rw [KneserMilnor.norm_inversion, hnorm, one_div, Real.exp_neg]⟩
  have hband : Disjoint (manifoldBoundary (2 + 1) P.carrier) (range c) := by
    refine disjoint_left.2 ?_
    rintro _ hb ⟨q, rfl⟩
    exact notMem_boundary_of_mem_source (h.chart₁.toOpenPartialHomeomorph i₁).symm
      (x := i₁ _) (by simp) ((apply_mem_boundary_iff h fun e =>
        (θ _).2 (h.chart₁.injective e)).1 hb)
  -- the two pieces
  set R := Real.exp 1 with hRdef
  have hR : 0 < R := Real.exp_pos 1
  set KA : Set P.carrier := j₁ '' (i₁ '' ball 0 R)ᶜ with hKAdef
  set KB : Set P.carrier := j₂ '' (i₂ '' ball 0 R)ᶜ with hKBdef
  have hsubA : (i₁ '' ball 0 R)ᶜ ⊆ {i₁ 0}ᶜ := fun x hx e =>
    hx ⟨0, mem_ball_self hR, (mem_singleton_iff.1 e).symm⟩
  have hsubB : (i₂ '' ball 0 R)ᶜ ⊆ {i₂ 0}ᶜ := fun x hx e =>
    hx ⟨0, mem_ball_self hR, (mem_singleton_iff.1 e).symm⟩
  have hcA := (continuousOn_iff_continuous_domRestrict.2 h.piece₁.continuous).mono hsubA
  have hcB := (continuousOn_iff_continuous_domRestrict.2 h.piece₂.continuous).mono hsubB
  have hKA'c : IsCompact (i₁ '' ball 0 R)ᶜ :=
    (h.chart₁.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hKB'c : IsCompact (i₂ '' ball 0 R)ᶜ :=
    (h.chart₂.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hR1 : 1 < R := Real.one_lt_exp_iff.2 one_pos
  have hd : Disjoint KA KB := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq (hsubA hx) (hsubB hy) hxy.symm
    have h1 : R ≤ ‖v‖ := not_lt.1 fun e => hx ⟨v, mem_ball_zero_iff.2 e, rfl⟩
    have h2 : R ≤ ‖EuclideanGeometry.inversion 0 1 v‖ :=
      not_lt.1 fun e => hy ⟨_, mem_ball_zero_iff.2 e, rfl⟩
    rw [KneserMilnor.norm_inversion, le_div_iff₀ (norm_pos_iff.2 hv)] at h2
    nlinarith
  have hN : (c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = KA ∪ KB := by
    rw [hcimage]
    refine Subset.antisymm (fun y hy => ?_) ?_
    · have hover : ∀ x : E3, x ≠ 0 → ‖x‖ < R → y = j₁ (i₁ x) → y ∈ KB := by
        intro x hx hxR hyx
        let q := θ.symm ⟨x, hx⟩
        have hθq : (θ q : E3) = x := congrArg Subtype.val (θ.apply_symm_apply ⟨x, hx⟩)
        have hyq : y = κ q := hyx.trans (congrArg (fun v => j₁ (i₁ v)) hθq.symm)
        have hlt : q.2 < 1 := Real.exp_lt_exp.1 (by rw [← hnorm, hθq]; exact hxR)
        have hle : q.2 ≤ -1 := not_lt.1 fun hgt => hy ⟨q, ⟨hgt, hlt⟩, hyq.symm⟩
        refine ⟨_, fun ⟨v, hv, hvq⟩ => ?_, ((hκ₂ q).1.symm.trans hyq.symm)⟩
        rw [h.chart₂.injective hvq, mem_ball_zero_iff, (hκ₂ q).2, hRdef, Real.exp_lt_exp] at hv
        linarith
      rcases h.cover.ge (mem_univ y) with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
      · by_cases hxR : x ∈ i₁ '' ball 0 R
        · obtain ⟨v, hv, rfl⟩ := hxR
          exact Or.inr (hover v (fun e => hx (by rw [e]; rfl)) (mem_ball_zero_iff.1 hv) hxy.symm)
        · exact Or.inl ⟨x, hxR, hxy⟩
      · by_cases hxR : x ∈ i₂ '' ball 0 R
        · obtain ⟨v, hv, rfl⟩ := hxR
          have hv0 : v ≠ 0 := fun e => hx (by rw [e]; rfl)
          have hy₁ : y = j₁ (i₁ (EuclideanGeometry.inversion 0 1 v)) := by
            rw [h.glue _ (inversion_ne_zero hv0),
              EuclideanGeometry.inversion_inversion _ one_ne_zero, hxy]
          by_cases hiR : ‖EuclideanGeometry.inversion 0 1 v‖ < R
          · exact Or.inr (hover _ (inversion_ne_zero hv0) hiR hy₁)
          · exact Or.inl ⟨_, fun ⟨w, hw, hwv⟩ => hiR (h.chart₁.injective hwv ▸
              mem_ball_zero_iff.1 hw), hy₁.symm⟩
        · exact Or.inr ⟨x, hxR, hxy⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) ⟨q, hq, hqx⟩
      · have := h.injOn₁ (fun e => (θ q).2 (h.chart₁.injective e)) (hsubA hx) hqx
        refine hx ⟨_, mem_ball_zero_iff.2 ?_, this⟩
        rw [hnorm]
        exact Real.exp_lt_exp.2 hq.2
      · rw [(hκ₂ q).1] at hqx
        have := h.injOn₂ (fun e => inversion_ne_zero (θ q).2 (h.chart₂.injective e)) (hsubB hx) hqx
        refine hx ⟨_, mem_ball_zero_iff.2 ?_, this⟩
        rw [(hκ₂ q).2]
        exact Real.exp_lt_exp.2 (by linarith [hq.1])
  obtain ⟨hA₁, hA₂⟩ := compl_ball_properties h.chart₁ hR
  obtain ⟨hB₁, hB₂⟩ := compl_ball_properties h.chart₂ hR
  set N : Set P.carrier := (c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hNdef
  have : LocallyPathConnectedSpace ↥N := by
    have : CompactSpace ↥(i₁ '' ball 0 R)ᶜ := isCompact_iff_compactSpace.1 hKA'c
    have : CompactSpace ↥(i₂ '' ball 0 R)ᶜ := isCompact_iff_compactSpace.1 hKB'c
    let ξ : ↥(i₁ '' ball 0 R)ᶜ ⊕ ↥(i₂ '' ball 0 R)ᶜ → ↥N := Sum.elim
      (fun x => ⟨j₁ x, hN.ge (Or.inl ⟨x, x.2, rfl⟩)⟩)
      (fun x => ⟨j₂ x, hN.ge (Or.inr ⟨x, x.2, rfl⟩)⟩)
    have hξ : Continuous ξ :=
      ((continuousOn_iff_continuous_domRestrict.1 hcA).subtype_mk _).sumElim
        ((continuousOn_iff_continuous_domRestrict.1 hcB).subtype_mk _)
    refine (IsQuotientMap.of_surjective_continuous ?_ hξ).locallyPathConnectedSpace
    rintro ⟨y, hy⟩
    rcases hN.le hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    exacts [⟨.inl ⟨x, hx⟩, rfl⟩, ⟨.inr ⟨x, hx⟩, rfl⟩]
  obtain ⟨cA, hcAcol⟩ := exists_collapse h
  obtain ⟨cB, hcBcol⟩ := exists_collapse h.swap
  have h3 : R < 3 := Real.exp_one_lt_three
  have hslab : ∀ y ∈ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1},
      y ∉ j₁ '' (i₁ '' closedBall 0 3)ᶜ ∧ y ∉ j₂ '' (i₂ '' closedBall 0 3)ᶜ := by
    rw [hcimage]
    rintro _ ⟨q, hq, rfl⟩
    constructor
    · rintro ⟨x, hx, hxq⟩
      refine hx ⟨_, mem_closedBall_zero_iff.2 ?_,
        h.injOn₁ (fun e => (θ q).2 (h.chart₁.injective e))
          (fun e => hx ⟨0, mem_closedBall_self (by norm_num), (mem_singleton_iff.1 e).symm⟩)
          hxq.symm⟩
      rw [hnorm]
      exact (Real.exp_le_exp.2 hq.2).trans h3.le
    · rintro ⟨x, hx, hxq⟩
      rw [(hκ₂ q).1] at hxq
      refine hx ⟨_, mem_closedBall_zero_iff.2 ?_,
        h.injOn₂ (fun e => inversion_ne_zero (θ q).2 (h.chart₂.injective e))
          (fun e => hx ⟨0, mem_closedBall_self (by norm_num), (mem_singleton_iff.1 e).symm⟩)
          hxq.symm⟩
      rw [(hκ₂ q).2]
      exact (Real.exp_le_exp.2 (by linarith [hq.1])).trans h3.le
  have hKAs : j₁ '' (i₁ '' closedBall 0 3)ᶜ ⊆ KA := image_mono (compl_subset_compl.2 (image_mono
    fun x hx => mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hx).le.trans h3.le)))
  have hKBs : j₂ '' (i₂ '' closedBall 0 3)ᶜ ⊆ KB := image_mono (compl_subset_compl.2 (image_mono
    fun x hx => mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hx).le.trans h3.le)))
  refine hasCellCocycle_sum hc hc0 hcl hNdef hband P.isTopologicalManifold A.isTopologicalManifold
    B.isTopologicalManifold ⟨μ⟩ ⟨νA⟩ ⟨νB⟩ hS (hA₁.image _ hcA) (hB₁.image _ hcB)
    (hKA'c.image_of_continuousOn hcA).isClosed (hKB'c.image_of_continuousOn hcB).isClosed hd hN
    ⟨fun y hy => hcAcol.const y (hy.elim (fun hB' hA' => disjoint_left.1 hd (hKAs hA') hB')
      fun hs => (hslab y hs).1), hcAcol.notMem_boundary, hcAcol.boundary,
      hcAcol.exists_simple_point⟩
    ⟨fun y hy => hcBcol.const y (hy.elim (fun hA' hB' => disjoint_left.1 hd hA' (hKBs hB'))
      fun hs => (hslab y hs).2), hcBcol.notMem_boundary, hcBcol.boundary,
      hcBcol.exists_simple_point⟩ hA hB

end TuraevViro.Superadditive
