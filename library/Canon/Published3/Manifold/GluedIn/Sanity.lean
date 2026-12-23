import Canon.Lemmas.Links3.Manifold.OpenHandle
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Manifold.Surgery
import Canon.Published3.Manifold.GluedIn
import Mathlib.Analysis.Complex.Exponential

/-!
# Tests of removing a subset and gluing in a manifold

* Examples: a line without the origin, in which two half lines of two lines are glued in, gives two
  lines; a line in which the origin is removed and glued in again is the same line.
* Non-examples: a line that nothing is glued to is not part of the result; two lines are not folded
  onto one; the subset that is removed has to be closed.
* In the result, `Z` has taken the place of `K`.
* The gluing map is a local diffeomorphism outside `Z`, which is closed.
* The result is unique up to a diffeomorphism that respects the two maps.
* Surgery along a framed sphere is the case in which an open handle takes the place of the sphere.
-/

namespace Published3

open Set Function Filter Topology Manifold Metric
open scoped Manifold ContDiff

section Examples

/-- Example. **A line is cut into two lines**: the origin is removed, and two lines are glued in,
one along its positive half and one along its negative half. -/
theorem isGluedIn_cut_line :
    IsGluedIn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ({0} : Set ℝ)
      (Sum.inl '' Iic (0 : ℝ) ∪ Sum.inr '' Ici (0 : ℝ) : Set (ℝ ⊕ ℝ)) (Sum.elim id id)
      (fun x => if 0 < x then Sum.inl x else Sum.inr x) id where
  isClosed := isClosed_singleton
  isLocalDiffeomorphOn := by
    rintro ⟨x, hx⟩
    rcases lt_or_gt_of_ne hx with h | h
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_inr x) ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [if_neg (not_lt.2 (le_of_lt hy))]
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_inl x) ?_
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [if_pos (show 0 < y from hy)]
  injOn x _ y _ h := by
    dsimp only at h
    split_ifs at h
    · exact Sum.inl_injective h
    · exact Sum.inr_injective h
  isLocalDiffeomorph := (Diffeomorph.refl 𝓘(ℝ, ℝ) (ℝ ⊕ ℝ) ∞).isLocalDiffeomorph
  injective := injective_id
  union_eq_univ := by simp
  mapsTo := by
    rintro (z | z) hz h
    · exact hz (.inl ⟨z, le_of_eq h, rfl⟩)
    · exact hz (.inr ⟨z, ge_of_eq h, rfl⟩)
  apply_eq_iff x hx z := by
    have hx' : x ≠ 0 := hx
    rcases z with z | z
    · simp only [id, mem_union, mem_image, mem_Iic, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
        and_false, exists_false, or_false, Sum.elim_inl, not_le]
      split_ifs with h
      · exact ⟨fun e => ⟨Sum.inl_injective e ▸ h, (Sum.inl_injective e).symm⟩, fun e => e.2 ▸ rfl⟩
      · exact ⟨False.elim, fun e => absurd (e.2 ▸ e.1) h⟩
    · simp only [id, mem_union, mem_image, mem_Ici, Sum.inr.injEq, exists_eq_right, reduceCtorEq,
        and_false, exists_false, false_or, Sum.elim_inr, not_le]
      split_ifs with h
      · exact ⟨False.elim, fun e => absurd (e.2 ▸ e.1) h.not_gt⟩
      · exact ⟨fun e => ⟨Sum.inr_injective e ▸ lt_of_le_of_ne (not_lt.1 h) hx',
          (Sum.inr_injective e).symm⟩, fun e => e.2 ▸ rfl⟩

/-- Example. If the origin of a line is removed and glued in again, the result is the line.  The
values of the two maps at the origin play no role. -/
theorem isGluedIn_point :
    IsGluedIn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ({0} : Set ℝ) ({0} : Set ℝ) (update id 0 1) (update id 0 1)
      id where
  isClosed := isClosed_singleton
  isLocalDiffeomorphOn := by
    rintro ⟨x, hx⟩
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph x) ?_
    filter_upwards [isOpen_ne.mem_nhds (show x ≠ 0 from hx)] with y hy
    exact (update_of_ne hy _ _).symm
  injOn x hx y hy h := by
    rwa [update_of_ne (show x ≠ 0 from hx), update_of_ne (show y ≠ 0 from hy)] at h
  isLocalDiffeomorph := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  injective := injective_id
  union_eq_univ := by simp
  mapsTo z hz := by
    rw [update_of_ne (show z ≠ 0 from hz)]
    exact hz
  apply_eq_iff x hx z := by
    rw [update_of_ne (show x ≠ 0 from hx)]
    constructor
    · rintro rfl
      exact ⟨hx, update_of_ne hx _ _⟩
    · rintro ⟨hz, h⟩
      rw [update_of_ne (show z ≠ 0 from hz)] at h
      exact h.symm

/-- Non-example. The result has no other points: if a line is glued to a line along all of it, the
result is not the union of two lines. -/
theorem not_isGluedIn_extra_line :
    ¬ IsGluedIn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (∅ : Set ℝ) (∅ : Set ℝ) id (Sum.inl : ℝ → ℝ ⊕ ℝ) Sum.inl :=
  fun h => by
  have h1 : (Sum.inr 0 : ℝ ⊕ ℝ) ∈ Sum.inl '' (∅ : Set ℝ)ᶜ ∪ range Sum.inl :=
    h.union_eq_univ ▸ trivial
  simp at h1

/-- Non-example. The complement of the subset is embedded: two lines are not folded onto one. -/
theorem not_isGluedIn_fold :
    ¬ IsGluedIn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (∅ : Set (ℝ ⊕ ℝ)) (univ : Set ℝ) Sum.inl
      (Sum.elim Sum.inl Sum.inl : ℝ ⊕ ℝ → ℝ ⊕ ℝ) Sum.inr := fun h =>
  Sum.inl_ne_inr (h.injOn (show Sum.inl 0 ∈ (∅ : Set (ℝ ⊕ ℝ))ᶜ from id)
    (show Sum.inr 0 ∈ (∅ : Set (ℝ ⊕ ℝ))ᶜ from id) rfl)

/-- Non-example. The complement of the subset is an open part of the result as a manifold, not only
as a set: the map of the line that exchanges two points does not make the line such a result. -/
theorem not_isGluedIn_swap :
    ¬ IsGluedIn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (∅ : Set ℝ) (∅ : Set ℝ) (Equiv.swap 0 1) (Equiv.swap 0 1)
      id := fun h => by
  have h1 : ContinuousAt (Equiv.swap (0 : ℝ) 1) 0 :=
    (h.isLocalDiffeomorphOn ⟨0, id⟩).contMDiffAt.continuousAt
  rw [ContinuousAt, Equiv.swap_apply_left] at h1
  have h2 : Tendsto (Equiv.swap (0 : ℝ) 1) (𝓝[≠] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds
      (zero_ne_one (α := ℝ)))] with x h0 h1
    exact (Equiv.swap_apply_of_ne_of_ne h0 h1).symm
  exact zero_ne_one (tendsto_nhds_unique h2 (h1.mono_left nhdsWithin_le_nhds))

/-- Non-example. The subset that is removed has to be closed: an open half line cannot be removed
from a line. -/
theorem not_isGluedIn_halfLine :
    ¬ IsGluedIn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Iio (0 : ℝ)) (univ : Set ℝ) id id fun z => -Real.exp z :=
  fun h => by
  have h1 := h.isClosed.closure_eq
  rw [closure_Iio] at h1
  exact lt_irrefl (0 : ℝ) (h1 ▸ mem_Iic.2 le_rfl : (0 : ℝ) ∈ Iio 0)

end Examples

section Properties

variable {E H E' H' E'' H'' E₁ H₁ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {P C Q Q₁ : Type*} [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace C]
  [ChartedSpace H' C] [TopologicalSpace Q] [ChartedSpace H'' Q] [TopologicalSpace Q₁]
  [ChartedSpace H₁ Q₁] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {L : ModelWithCorners ℝ E'' H''} {L₁ : ModelWithCorners ℝ E₁ H₁} {K : Set P} {Z : Set C}
  {κ : C → P} {f : P → Q} {i : C → Q} (h : IsGluedIn I J L K Z κ f i)
include h

/-- Property. The gluing map identifies the points of the two parts outside `Z`. -/
theorem IsGluedIn.apply_apply {z : C} (hz : z ∉ Z) : f (κ z) = i z :=
  (h.apply_eq_iff _ (h.mapsTo hz) z).2 ⟨hz, rfl⟩

/-- Property. **The set `Z` takes the place of `K`**: its image is the complement of the image of
the complement of `K`. -/
theorem IsGluedIn.image_compl : f '' Kᶜ = (i '' Z)ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
    exact ((h.apply_eq_iff x hx z).1 he.symm).1 hz
  · intro hy
    rcases h.union_eq_univ.superset (mem_univ y) with hy' | ⟨z, rfl⟩
    · exact hy'
    · have hz : z ∉ Z := fun hz => hy ⟨z, hz, rfl⟩
      exact ⟨κ z, h.mapsTo hz, h.apply_apply hz⟩

/-- Property. The image of the complement of the subset is open. -/
theorem IsGluedIn.isOpen_image : IsOpen (f '' Kᶜ) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← (h.isLocalDiffeomorphOn ⟨x, hx⟩).map_nhds_eq']
  exact image_mem_map (h.isClosed.isOpen_compl.mem_nhds hx)

/-- Property. The set `Z` is closed. -/
theorem IsGluedIn.isClosed_right : IsClosed Z := by
  have h1 : Zᶜ = i ⁻¹' (f '' Kᶜ) := by
    rw [h.image_compl, preimage_compl, preimage_image_eq _ h.injective]
  rw [← isOpen_compl_iff, h1]
  exact h.isOpen_image.preimage h.isLocalDiffeomorph.contMDiff.continuous

/-- Property. The gluing map is a local diffeomorphism at the points outside `Z`. -/
theorem IsGluedIn.isLocalDiffeomorphAt {z : C} (hz : z ∉ Z) : IsLocalDiffeomorphAt J I ∞ κ z := by
  have hK := h.mapsTo hz
  have h1 := h.isLocalDiffeomorphOn ⟨_, hK⟩
  have h2 : IsLocalDiffeomorphAt J I ∞ (h1.localInverse ∘ i) z :=
    (h.isLocalDiffeomorph z).comp I P (by
      rw [← h.apply_apply hz]
      exact h1.localInverse_isLocalDiffeomorphAt)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h2 ?_
  have h3 : ∀ᶠ w in 𝓝 z, i w ∈ h1.localInverse.source :=
    (h.isLocalDiffeomorph z).contMDiffAt.continuousAt.preimage_mem_nhds
      (h1.localInverse_open_source.mem_nhds (h.apply_apply hz ▸ h1.localInverse_mem_source))
  have h4 : ∀ᶠ w in 𝓝 z, (h1.localInverse ∘ i) w ∈ Kᶜ :=
    h2.contMDiffAt.continuousAt.preimage_mem_nhds (h.isClosed.isOpen_compl.mem_nhds (by
      rw [comp_apply, ← h.apply_apply hz, h1.localInverse_left_inv h1.localInverse_mem_target]
      exact hK))
  filter_upwards [h3, h4, h.isClosed_right.isOpen_compl.mem_nhds hz] with w hw hwK hwZ
  exact h.injOn hwK (h.mapsTo hwZ) ((h1.localInverse_right_inv hw).trans (h.apply_apply hwZ).symm)

/-- Property. **The result is unique**: between two results there is a diffeomorphism that respects
the maps. -/
theorem IsGluedIn.exists_diffeomorph {f₁ : P → Q₁} {i₁ : C → Q₁}
    (h₁ : IsGluedIn I J L₁ K Z κ f₁ i₁) :
    ∃ g : Q ≃ₘ^∞⟮L, L₁⟯ Q₁, (∀ x ∉ K, g (f x) = f₁ x) ∧ ∀ z, g (i z) = i₁ z := by
  classical
  have hc : ∀ y : Q, (∃ z, i z = y) ∨ ∃ x, x ∉ K ∧ f x = y := fun y =>
    (h.union_eq_univ.superset (mem_univ y)).symm
  have hex : ∀ y : Q, ∃ y₁ : Q₁, (∀ z, i z = y → i₁ z = y₁) ∧ ∀ x ∉ K, f x = y → f₁ x = y₁ := by
    intro y
    rcases hc y with ⟨z, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨i₁ z, fun w hw => congrArg i₁ (h.injective hw), fun x hx e =>
        (h₁.apply_eq_iff x hx z).2 ((h.apply_eq_iff x hx z).1 e)⟩
    · exact ⟨f₁ x,
        fun z hz => ((h₁.apply_eq_iff x hx z).2 ((h.apply_eq_iff x hx z).1 hz.symm)).symm,
        fun x' hx' e => congrArg f₁ (h.injOn hx' hx e)⟩
  choose g hgi hgf using hex
  have hloc : IsLocalDiffeomorph L L₁ ∞ g := by
    intro y
    rcases hc y with ⟨z, rfl⟩ | ⟨x, hx, rfl⟩
    · exact isLocalDiffeomorphAt_of_eventually_comp_eq (h.isLocalDiffeomorph z)
        (h₁.isLocalDiffeomorph z) (.of_forall fun w => (hgi _ w rfl).symm)
    · refine isLocalDiffeomorphAt_of_eventually_comp_eq (h.isLocalDiffeomorphOn ⟨x, hx⟩)
        (h₁.isLocalDiffeomorphOn ⟨x, hx⟩) ?_
      filter_upwards [h.isClosed.isOpen_compl.mem_nhds hx] with w hw using (hgf _ w hw rfl).symm
  have hbij : Bijective g := by
    refine ⟨fun y y' e => ?_, fun y₁ => ?_⟩
    · rcases hc y with ⟨z, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hc y' with ⟨z', rfl⟩ | ⟨x', hx', rfl⟩
      · rw [← hgi _ z rfl, ← hgi _ z' rfl] at e
        exact congrArg i (h₁.injective e)
      · rw [← hgi _ z rfl, ← hgf _ x' hx' rfl] at e
        exact ((h.apply_eq_iff x' hx' z).2 ((h₁.apply_eq_iff x' hx' z).1 e.symm)).symm
      · rw [← hgf _ x hx rfl, ← hgi _ z' rfl] at e
        exact (h.apply_eq_iff x hx z').2 ((h₁.apply_eq_iff x hx z').1 e)
      · rw [← hgf _ x hx rfl, ← hgf _ x' hx' rfl] at e
        exact congrArg f (h₁.injOn hx hx' e)
    · rcases h₁.union_eq_univ.superset (mem_univ y₁) with ⟨x, hx, rfl⟩ | ⟨z, rfl⟩
      · exact ⟨f x, (hgf _ x hx rfl).symm⟩
      · exact ⟨i z, (hgi _ z rfl).symm⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, fun x hx => (hgf _ x hx rfl).symm,
    fun z => (hgi _ z rfl).symm⟩

end Properties

section Surgery

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {o : Orientation I M} {k m : ℕ}

/-- The core of a framed sphere is closed. -/
theorem isClosed_core (S : FramedSphere.Embedding o k (m + 1)) : IsClosed S.core := by
  obtain ⟨F, hF, hFS, -⟩ := S.exists_extension'
  refine (isCompact_range ?_).isClosed
  have h : (fun u => S.toFun (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = fun u => F (u, 0) :=
    funext fun u => (hFS (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  rw [h]
  exact hF.continuous.comp (by fun_prop)

/-- **Milnor's surgery**: the result of surgery along a framed sphere `S` is the manifold in which
the core of `S` is removed and the open handle is glued in along the map `κ (θ u, v) = S (u, θ v)`.
Its orientation agrees with the given one outside the core. -/
theorem isSurgery_iff_isGluedIn [FiniteDimensional ℝ E] (S : FramedSphere.Embedding o k (m + 1))
    (o' : Orientation I N) :
    S.IsSurgery o' ↔ ∃ (κ : openHandle k m → M) (f : M → N) (i : openHandle k m → N),
      (∀ z u w, ∀ θ > (0 : ℝ), z.1.1 = θ • u.1 → w.1 = θ • z.1.2.1 → κ z = S.toFun (u, w)) ∧
      IsGluedIn I ((𝓡 (k + 1)).prod (𝓡 m)) I S.core {z | z.1.1 = 0} κ f i ∧
      ∀ x ∉ S.core, o.PreservesAt o' f x := by
  have hK := isClosed_core S
  constructor
  · rintro ⟨i, B, ⟨g, hgi, hg, hgb, hB, hig⟩, hi, hinj, hpres, himg⟩
    have : Nonempty N := ⟨g (0, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
    have hBc : IsClosed B := by
      refine hB ▸ ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
        (hg.continuousOn.mono ?_)).isClosed
      exact prod_mono (singleton_subset_iff.2 (mem_ball_self one_pos)) subset_rfl
    have hcl : ∀ z : openHandle k m, z.1 ∈ closedBall 0 1 ×ˢ univ := fun z =>
      ⟨ball_subset_closedBall z.2.1, trivial⟩
    have hgB : ∀ z : openHandle k m, g z ∈ B ↔ z.1.1 = 0 := fun z => by
      rw [hB]
      constructor
      · rintro ⟨⟨x, v⟩, ⟨rfl, -⟩, he⟩
        rw [← hgi ⟨mem_closedBall_self zero_le_one, trivial⟩ (hcl z) he]
      · exact fun hz => ⟨z, ⟨hz, trivial⟩, rfl⟩
    have hfi : ∀ y ∉ B, invFunOn i Bᶜ (i y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
    have hsurj : ∀ x ∉ S.core, ∃ y, y ∉ B ∧ i y = x := fun x hx => himg.superset hx
    have hiB : ∀ y ∉ B, i y ∉ S.core := fun y hy => himg.subset ⟨y, hy, rfl⟩
    refine ⟨fun z => i (g z), invFunOn i Bᶜ, fun z => g z, ?_, ?_, ?_⟩
    · rintro ⟨⟨x, v⟩, hx⟩ u w θ hθ hxu hw
      obtain rfl : x = θ • u.1 := hxu
      have h1 := mem_ball_zero_iff.1 hx.1
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hθ.le] at h1
      exact hig u v w θ ⟨hθ, h1.le⟩ hw
    · exact
      { isClosed := hK
        isLocalDiffeomorphOn := by
          rintro ⟨x, hx⟩
          obtain ⟨y, hy, rfl⟩ := hsurj x hx
          exact isLocalDiffeomorphAt_invFunOn hBc.isOpen_compl hinj hy (hi ⟨y, hy⟩)
        injOn := by
          rintro x hx x' hx' he
          obtain ⟨y, hy, rfl⟩ := hsurj x hx
          obtain ⟨y', hy', rfl⟩ := hsurj x' hx'
          rw [hfi y hy, hfi y' hy'] at he
          rw [he]
        isLocalDiffeomorph := fun z => by
          have := FiniteDimensional.complete ℝ E
          refine (isLocalDiffeomorph_subtype_val (openHandle k m) z).comp _ _ ?_
          refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
            BoundarylessManifold.isInteriorPoint ?_ (hgb _ z.2)
          filter_upwards [(openHandle k m).2.mem_nhds z.2] with q hq
          exact hg.contMDiffAt ((openHandle k m).2.mem_nhds hq)
        injective := fun z z' he => Subtype.ext (hgi (hcl z) (hcl z') he)
        union_eq_univ := eq_univ_of_forall fun y => by
          by_cases hy : y ∈ B
          · obtain ⟨⟨x, v⟩, ⟨rfl, -⟩, rfl⟩ := hB ▸ hy
            exact .inr ⟨⟨(0, v), mem_ball_self one_pos, trivial⟩, rfl⟩
          · exact .inl ⟨i y, hiB y hy, hfi y hy⟩
        mapsTo := fun z hz => hiB _ (mt (hgB z).1 hz)
        apply_eq_iff := fun x hx z => by
          obtain ⟨y, hy, rfl⟩ := hsurj x hx
          rw [hfi y hy]
          constructor
          · rintro rfl
            exact ⟨mt (hgB z).2 hy, rfl⟩
          · rintro ⟨hz, he⟩
            exact (hinj (mt (hgB z).1 hz) hy he).symm }
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hsurj x hx
      exact preservesAt_invFunOn hBc.isOpen_compl hinj hy (hi ⟨y, hy⟩) (hpres y hy)
  · rintro ⟨κ, f, i, hκ, h, hpres⟩
    let e (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
        closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
      ⟨v, sphere_subset_closedBall v.2⟩
    have hSe : ∀ u v, S.toFun (u, e v) ∉ S.core := by
      rintro u v ⟨u', he⟩
      have h1 : (0 : EuclideanSpace ℝ (Fin (m + 1))) = v :=
        congrArg (fun p => p.2.1) (S.injective' he)
      exact ne_zero_of_mem_unit_sphere v h1.symm
    have : Nonempty M := ⟨S.toFun (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by simp⟩)⟩
    have hκ' : ∀ z : openHandle k m, z.1.1 ≠ 0 → ∃ (u : _) (w : _) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
        z.1.1 = θ • u.1 ∧ w.1 = θ • z.1.2.1 ∧ κ z = S.toFun (u, w) := fun z hz => by
      have h1 : ‖z.1.1‖ < 1 := mem_ball_zero_iff.1 z.2.1
      have h2 : z.1.1 = ‖z.1.1‖ • (‖z.1.1‖⁻¹ • z.1.1) := by
        rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hz)]
      have h3 : ‖z.1.1‖ • z.1.2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
        exact h1.le
      have h4 : ‖z.1.1‖⁻¹ • z.1.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
      exact ⟨⟨_, h4⟩, ⟨_, h3⟩, ‖z.1.1‖, norm_pos_iff.2 hz, h1, h2, rfl,
        hκ z _ _ _ (norm_pos_iff.2 hz) h2 rfl⟩
    classical
    let g : EuclideanSpace ℝ (Fin (k + 1)) × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → N :=
      fun q => if hq : q ∈ openHandle k m then i ⟨q, hq⟩ else
        f (if hu : q.1 ∈ sphere 0 1 then S.toFun (⟨q.1, hu⟩, e q.2) else Classical.arbitrary M)
    have hg1 : ∀ z : openHandle k m, g z = i z := fun z => dif_pos z.2
    have hu : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
        (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), (u.1, v) ∉ openHandle k m :=
      fun u v h1 => (mem_ball_zero_iff.1 h1.1).ne (norm_eq_of_mem_sphere u)
    have hg2 : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) v,
        g (u, v) = f (S.toFun (u, e v)) := fun u v =>
      (dif_neg (hu u v)).trans (congrArg f (dif_pos u.2))
    have hc : ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
        (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)),
        (∃ z : openHandle k m, z.1 = q) ∨
          ∃ (u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (v : _), (u.1, v) = q := by
      rintro ⟨x, v⟩ ⟨hx, -⟩
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h1 | h1
      · exact .inl ⟨⟨(x, v), mem_ball_zero_iff.2 h1, trivial⟩, rfl⟩
      · exact .inr ⟨⟨x, mem_sphere_zero_iff_norm.2 h1⟩, v, rfl⟩
    have hne : ∀ (z : openHandle k m) u v, i z ≠ f (S.toFun (u, e v)) := fun z u v he => by
      obtain ⟨hz, h1⟩ := (h.apply_eq_iff _ (hSe u v) z).1 he.symm
      obtain ⟨u', w, θ, hθ, hθ', -, hw, h2⟩ := hκ' z hz
      have h3 : w.1 = v := congrArg (fun p => p.2.1) (S.injective' (h2.symm.trans h1))
      have h4 := congrArg norm (hw.symm.trans h3)
      rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hθ.le] at h4
      exact hθ'.ne h4
    have hgl : ∀ z : openHandle k m, IsLocalDiffeomorphAt ((𝓡 (k + 1)).prod (𝓡 m)) I ∞ g z :=
      fun z => isLocalDiffeomorphAt_of_eventually_comp_eq
        (isLocalDiffeomorph_subtype_val (openHandle k m) z) (h.isLocalDiffeomorph z)
        (.of_forall hg1)
    have hfx : ∀ x ∉ S.core, invFunOn f S.coreᶜ (f x) = x := fun x hx =>
      h.injOn.leftInvOn_invFunOn hx
    have himg := h.image_compl
    have hsurj : ∀ y ∉ i '' {z | z.1.1 = 0}, ∃ x, x ∉ S.core ∧ f x = y := fun y hy =>
      himg.superset hy
    refine ⟨invFunOn f S.coreᶜ, i '' {z | z.1.1 = 0}, ⟨g, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro q hq q' hq' he
      rcases hc q hq with ⟨z, rfl⟩ | ⟨u, v, rfl⟩ <;> rcases hc q' hq' with ⟨z', rfl⟩ | ⟨u', v', rfl⟩
      · rw [hg1, hg1] at he
        rw [h.injective he]
      · rw [hg1, hg2] at he
        exact absurd he (hne _ _ _)
      · rw [hg1, hg2] at he
        exact absurd he.symm (hne _ _ _)
      · rw [hg2, hg2] at he
        have h1 := S.injective' (h.injOn (hSe u v) (hSe u' v') he)
        have h2 : u = u' := congrArg Prod.fst h1
        have h3 : v = v' := Subtype.ext (congrArg (fun p => p.2.1) h1)
        rw [h2, h3]
    · exact fun q hq => (hgl ⟨q, hq⟩).contMDiffAt.contMDiffWithinAt
    · exact fun q hq => ((hgl ⟨q, hq⟩).mfderivToContinuousLinearEquiv (by simp)).bijective
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨hz, trivial⟩, hg1 z⟩
      · rintro ⟨⟨x, v⟩, ⟨rfl, -⟩, rfl⟩
        exact ⟨⟨(0, v), mem_ball_self one_pos, trivial⟩, rfl, (hg1 _).symm⟩
    · intro u v w θ hθ hw
      rcases hθ.2.lt_or_eq with h1 | rfl
      · have hz : (θ • u.1, v) ∈ openHandle k m := by
          refine ⟨mem_ball_zero_iff.2 ?_, trivial⟩
          rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hθ.1.le]
        have h2 : κ ⟨_, hz⟩ = S.toFun (u, w) := hκ _ u w θ hθ.1 rfl hw
        have h3 : (⟨_, hz⟩ : openHandle k m) ∉ {z : openHandle k m | z.1.1 = 0} :=
          smul_ne_zero hθ.1.ne' (ne_zero_of_mem_unit_sphere u)
        have h4 := h.apply_apply h3
        rw [h2] at h4
        rw [hg1 ⟨_, hz⟩, ← h4, hfx]
        exact h2 ▸ h.mapsTo h3
      · obtain rfl : w = e v := Subtype.ext (hw.trans (one_smul _ _))
        rw [one_smul, hg2, hfx _ (hSe u v)]
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact isLocalDiffeomorphAt_invFunOn hK.isOpen_compl h.injOn hx
        (h.isLocalDiffeomorphOn ⟨x, hx⟩)
    · intro y hy y' hy' he
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      obtain ⟨x', hx', rfl⟩ := hsurj y' hy'
      rw [hfx x hx, hfx x' hx'] at he
      rw [he]
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      exact preservesAt_invFunOn hK.isOpen_compl h.injOn hx (h.isLocalDiffeomorphOn ⟨x, hx⟩)
        (hpres x hx)
    · rw [← himg, image_image]
      ext x
      constructor
      · rintro ⟨x', hx', rfl⟩
        exact (congrArg (· ∈ S.coreᶜ) (hfx x' hx')).mpr hx'
      · exact fun hx => ⟨x, hx, hfx x hx⟩

end Surgery

end Published3
