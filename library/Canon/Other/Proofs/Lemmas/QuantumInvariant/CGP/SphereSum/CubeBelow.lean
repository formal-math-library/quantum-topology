import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.EncircledCube
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.HeightChange

/-!
# A small cube below a cube with loops

Graphs that differ only in a small cube on the row below the closed cube count as their drawings
there followed by what the closed cube shows with its loops: a combination of them has value zero
as soon as the combination of the drawings is killed by every morphism out of the row.

## Main definitions

* `Canon.stackHeight`

## Main results

* `Canon.SpaceRibbonGraph.sum_valueWithLoops_eq_zero_of_cube_below`
-/

noncomputable section

open CategoryTheory Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

open UnrolledWeightModule Skein Skein.RibbonTangle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Heights that carry the small cube below the closed cube to the closed cube, this cube three
units up and the rows next to them far enough to reach from `-2` and to `5`. -/
def stackHeight (y : ℝ) : ℝ :=
  (1 - smoothTransition ((y + 1019 / 1000) * 60)) * (50 * (y + 26 / 25)) +
    smoothTransition ((y + 1019 / 1000) * 60) * (y + 3) +
    150 * (1 - smoothTransition ((y + 5303 / 5000) * 2000)) * (y + 53 / 50) +
    25 * smoothTransition ((y - 1001 / 1000) * 100) * (y - 1)

lemma contDiff_stackHeight : ContDiff ℝ ∞ stackHeight := by unfold stackHeight; fun_prop

/-- The derivative of a ramp is not negative, and vanishes off the ramp. -/
private lemma hasDerivAt_ramp (a : ℝ) {m : ℝ} (hm : 0 < m) (y : ℝ) :
    ∃ D, HasDerivAt (fun z => smoothTransition ((z + a) * m)) D y ∧ 0 ≤ D ∧
      (1 < (y + a) * m → D = 0) ∧ ((y + a) * m < 0 → D = 0) := by
  have hd : DifferentiableAt ℝ (fun z => smoothTransition ((z + a) * m)) y :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp) |>.differentiableAt.comp y
      (by fun_prop)
  refine ⟨_, hd.hasDerivAt, ?_, fun h => ?_, fun h => ?_⟩
  · exact Monotone.deriv_nonneg fun u v huv =>
      smoothTransition.monotone (mul_le_mul_of_nonneg_right (by linarith) hm.le)
  all_goals
    have hc : ContinuousAt (fun z => (z + a) * m) y := by fun_prop
  · rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
      ((hc.eventually (eventually_gt_nhds h)).mono fun z hz =>
        smoothTransition.one_of_one_le hz.le), deriv_const]
  · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ))
      ((hc.eventually (eventually_lt_nhds h)).mono fun z hz =>
        smoothTransition.zero_of_nonpos hz.le), deriv_const]

lemma deriv_stackHeight_pos (y : ℝ) : 0 < deriv stackHeight y := by
  obtain ⟨D₁, h₁, h₁0, h₁1, -⟩ := hasDerivAt_ramp (1019 / 1000) (by norm_num : (0 : ℝ) < 60) y
  obtain ⟨D₂, h₂, h₂0, h₂1, -⟩ := hasDerivAt_ramp (5303 / 5000) (by norm_num : (0 : ℝ) < 2000) y
  obtain ⟨D₃, h₃, h₃0, -, h₃0'⟩ :=
    hasDerivAt_ramp (-(1001 / 1000)) (by norm_num : (0 : ℝ) < 100) y
  simp only [← sub_eq_add_neg] at h₃ h₃0'
  set s := smoothTransition ((y + 1019 / 1000) * 60)
  set u := smoothTransition ((y + 5303 / 5000) * 2000)
  set w := smoothTransition ((y - 1001 / 1000) * 100)
  have hd : HasDerivAt stackHeight
      ((1 - s) * 50 + s + D₁ * (y + 3 - 50 * (y + 26 / 25)) + 150 * (1 - u) -
        150 * D₂ * (y + 53 / 50) + 25 * w + 25 * D₃ * (y - 1)) y := by
    refine (((((h₁.const_sub 1).mul (((hasDerivAt_id y).add_const (26 / 25)).const_mul 50)).add
      (h₁.mul ((hasDerivAt_id y).add_const 3))).add
      (((h₂.const_sub 1).const_mul 150).mul ((hasDerivAt_id y).add_const (53 / 50)))).add
      ((h₃.const_mul 25).mul ((hasDerivAt_id y).sub_const 1))).congr_deriv ?_
    simp only [id, s, u, w]
    ring
  rw [hd.deriv]
  have hs : 0 ≤ s ∧ s ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hu : 0 ≤ u ∧ u ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hw : 0 ≤ w := smoothTransition.nonneg _
  have e₁ : 0 ≤ D₁ * (y + 3 - 50 * (y + 26 / 25)) := by
    rcases le_or_gt y (-1) with h | h
    · exact mul_nonneg h₁0 (by linarith)
    · rw [h₁1 (by linarith), zero_mul]
  have e₂ : 150 * D₂ * (y + 53 / 50) ≤ 0 := by
    rcases le_or_gt y (-(53 / 50)) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    · rw [h₂1 (by linarith), mul_zero, zero_mul]
  have e₃ : 0 ≤ 25 * D₃ * (y - 1) := by
    rcases le_or_gt 1 y with h | h
    · exact mul_nonneg (by positivity) (by linarith)
    · rw [h₃0' (by linarith), mul_zero, zero_mul]
  linarith

/-- Round the small cube the heights are scaled. -/
lemma stackHeight_eventuallyEq_scale {y : ℝ} (hy : y ∈ Icc (-(53 / 50) : ℝ) (-(51 / 50))) :
    ∀ᶠ z in 𝓝 y, stackHeight z = 50 * (z + 26 / 25) := by
  filter_upwards [Ioo_mem_nhds (a := -(10601 / 10000)) (b := -(1019 / 1000))
    (by linarith [hy.1]) (by linarith [hy.2])] with z hz
  rw [stackHeight, smoothTransition.zero_of_nonpos (by linarith [hz.2]),
    smoothTransition.one_of_one_le (x := (z + 5303 / 5000) * 2000) (by linarith [hz.1]),
    smoothTransition.zero_of_nonpos (x := (z - 1001 / 1000) * 100) (by linarith [hz.2])]
  ring

/-- Round the closed cube the heights are moved up by three. -/
lemma stackHeight_eventuallyEq_shift {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    ∀ᶠ z in 𝓝 y, stackHeight z = z + 3 := by
  filter_upwards [Ioo_mem_nhds (a := -(10023 / 10000)) (b := 1001 / 1000)
    (by linarith [hy.1]) (by linarith [hy.2])] with z hz
  rw [stackHeight, smoothTransition.one_of_one_le (x :=
    (z + 1019 / 1000) * 60) (by linarith [hz.1]),
    smoothTransition.one_of_one_le (x := (z + 5303 / 5000) * 2000) (by linarith [hz.1]),
    smoothTransition.zero_of_nonpos (x := (z - 1001 / 1000) * 100) (by linarith [hz.2])]
  ring

lemma stackHeight_values : stackHeight (-(53 / 50)) = -1 ∧ stackHeight (-(51 / 50)) = 1 ∧
    stackHeight (-1) = 2 ∧ stackHeight 1 = 4 ∧ stackHeight (-(16 / 15)) ≤ -2 ∧
    5 ≤ stackHeight (21 / 20) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(stackHeight_eventuallyEq_scale ⟨le_rfl, by norm_num⟩).self_of_nhds]; norm_num
  · rw [(stackHeight_eventuallyEq_scale ⟨by norm_num, le_rfl⟩).self_of_nhds]; norm_num
  · rw [(stackHeight_eventuallyEq_shift ⟨le_rfl, by norm_num⟩).self_of_nhds]; norm_num
  · rw [(stackHeight_eventuallyEq_shift ⟨by norm_num, le_rfl⟩).self_of_nhds]; norm_num
  · rw [stackHeight, smoothTransition.zero_of_nonpos (by norm_num),
      smoothTransition.zero_of_nonpos (x := (-(16 / 15) + 5303 / 5000) * 2000) (by norm_num),
      smoothTransition.zero_of_nonpos (x := (-(16 / 15) - 1001 / 1000) * 100) (by norm_num)]
    norm_num
  · rw [stackHeight, smoothTransition.one_of_one_le (x := (21 / 20 + 1019 / 1000) * 60)
        (by norm_num),
      smoothTransition.one_of_one_le (x := (21 / 20 + 5303 / 5000) * 2000) (by norm_num),
      smoothTransition.one_of_one_le (x := (21 / 20 - 1001 / 1000) * 100) (by norm_num)]
    norm_num

/-- The small cube of width `c` below the closed cube. -/
private def lowCube (c : ℝ) : E3 → E3 := axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0]

private lemma lowCube_image {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) :
    lowCube c '' closedBox ⊆ columnBox (-(53 / 50)) (-(51 / 50)) := by
  rintro _ ⟨z, hz, rfl⟩
  have h1 := abs_le.1 (hz 1)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lowCube]
  · rw [abs_of_pos hc.1]; exact mul_le_one₀ hc.2 (abs_nonneg _) (hz 0)
  · rw [abs_of_pos hc.1]; exact mul_le_one₀ hc.2 (abs_nonneg _) (hz 2)
  all_goals linarith

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- **The cube below.** A combination of graphs that differ only in the small cube on the row of
`G₀` below the closed cube has value zero with loops in the closed cube and loops off the column,
if the combination of their drawings is killed by every morphism out of the row. -/
theorem sum_valueWithLoops_eq_zero_of_cube_below
    {t : List (TangleEnd (UnrolledWeightModule r))} (hP : ∃ e ∈ t, Projective e.1)
    {G₀ : SpaceRibbonGraph r} {δ₀ : ℝ} (hcol : IsCollared id G₀ δ₀) (hδ₀ : δ₀ ≤ 1 / 15)
    {x : Fin t.length → ℝ}
    (hrow : IsStraightRow (RibbonPicture.ofGraph G₀.1) t x (-(16 / 15)) (-1))
    (htop : IsStraightRow (RibbonPicture.ofGraph G₀.1) [] Fin.elim0 1 (21 / 20))
    {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) {x' : Fin t.length → ℝ} (hx : ∀ j, x j = c * x' j)
    {n : ℕ} (G : Fin n → SpaceRibbonGraph r)
    (d : Fin n → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t t)
    (P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    (hd : ∀ i, IsDrawing (P i) (d i))
    (hfaces : ∀ i, IsStraightRow (P i) t x' (-1) (-1) ∧ IsStraightRow (P i) t x' 1 1)
    (hin : ∀ i, (RibbonPicture.ofGraph (G i).1).restrict
      (axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0] '' closedBox) =
        (P i).map (axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0]))
    (hout : ∀ i, (RibbonPicture.ofGraph (G i).1).restrict
      (axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0] '' closedBox)ᶜ =
        (RibbonPicture.ofGraph G₀.1).restrict
          (axisAffine ![c, 1 / 50, c] !₂[0, -(26 / 25), 0] '' closedBox)ᶜ)
    (a : Fin n → ℂ)
    (hsum : ∀ f : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      (∑ i, a i • (d i).eval id fun _ _ f => f) ≫ f = 0)
    {L L₁ L₂ : FramedLink (𝓡 3) E3}
    (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents)
    (hb : ∀ i, L.band i = Sum.elim L₁.band L₂.band (e i))
    (hL₁ : Disjoint L₁.image (columnBox (-(16 / 15)) (21 / 20))) (hL₂ : L₂.image ⊆ modelBox)
    (hd₁ : Disjoint L₁.image G₀.1.image) (hd₂ : Disjoint L₂.image G₀.1.image)
    (Ω₁ : Fin L₁.numComponents → UnrolledWeightModule r →₀ ℂ)
    (Ω₂ : Fin L₂.numComponents → UnrolledWeightModule r →₀ ℂ) :
    ∑ i, a i * (G i).valueWithLoops L (fun k => Sum.elim Ω₁ Ω₂ (e k)) = 0 := by
  classical
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := stackHeight_values
  have hg := contDiff_stackHeight
  have hg' := deriv_stackHeight_pos
  have hmono := strictMono_of_deriv_pos hg'
  change ∀ i, _ = (P i).map (lowCube c) at hin
  change ∀ i, _ = (RibbonPicture.ofGraph G₀.1).restrict (lowCube c '' closedBox)ᶜ at hout
  set A := lowCube c with hAdef
  set K := A '' closedBox
  replace hout : ∀ i, (RibbonPicture.ofGraph (G i).1).restrict Kᶜ =
      (RibbonPicture.ofGraph G₀.1).restrict Kᶜ := hout
  replace hin : ∀ i, (RibbonPicture.ofGraph (G i).1).restrict K = (P i).map A := hin
  set V := columnBox (-(53 / 50)) (-(51 / 50))
  have hKV : K ⊆ V := lowCube_image hc
  have hGout : ∀ i {S : Set E3}, S ⊆ Kᶜ → (RibbonPicture.ofGraph (G i).1).restrict S =
      (RibbonPicture.ofGraph G₀.1).restrict S := fun i S hS => by
    rw [← RibbonPicture.restrict_restrict _ hS, hout i, RibbonPicture.restrict_restrict _ hS]
  have hVm : Disjoint V modelBox := disjoint_columnBox_modelBox (.inl (by norm_num))
  have hVbig : V ⊆ columnBox (-(16 / 15)) (21 / 20) :=
    columnBox_subset (by norm_num) (by norm_num)
  have hL₁K : Disjoint L₁.image K := hL₁.mono_right (hKV.trans hVbig)
  have hL₂V : Disjoint L₂.image V := hVm.symm.mono_left hL₂
  have hL₂K : Disjoint L₂.image K := hL₂V.mono_right hKV
  have hG₁ : ∀ i, Disjoint L₁.image (G i).1.image := fun i =>
    (disjoint_image_iff_of_restrict_eq hL₁K (hout i)).2 hd₁
  have hG₂ : ∀ i, Disjoint L₂.image (G i).1.image := fun i =>
    (disjoint_image_iff_of_restrict_eq hL₂K (hout i)).2 hd₂
  -- in the slab of the small cube a member is the picture
  have hV : ∀ i, (RibbonPicture.ofGraph (G i).1).restrict V = (P i).map A := fun i => by
    have hslab : ∀ z ∈ V, z ∈ (RibbonPicture.ofGraph G₀.1).ribbonSet → z ∈ K := fun z hz hz' => by
      obtain ⟨j, hj⟩ := hrow.exists_place hz'
        (columnBox_subset (by norm_num) (by norm_num) hz)
      have hy := hz.2.2
      refine ⟨!₂[x' j, 50 * (z 1 + 26 / 25), 0], fun k => ?_, ?_⟩
      · fin_cases k
        · simpa using ((hfaces i).1.abs_lt j).le
        · exact abs_le.2 ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩
        · simp
      · rw [hj]
        ext k
        fin_cases k <;> simp [A, lowCube, hx]
    rw [← hin i]
    refine Prod.ext (Set.ext fun q => ⟨fun ⟨hq, hqV⟩ => ⟨hq, ?_⟩, fun ⟨hq, hqK⟩ => ⟨hq, hKV hqK⟩⟩)
      (Set.ext fun q => ⟨fun ⟨hq, p, hp⟩ => ⟨hq, ?_⟩,
        fun ⟨hq, p, hp⟩ => ⟨hq, p, hKV hp⟩⟩)
    · exact by_contra fun hK => hK (hslab _ hqV
        ⟨q, ((congrArg RibbonPicture.ribbons (hout i)).subset ⟨hq, hK⟩).1, rfl⟩)
    · exact by_contra fun hK => hrow.coupons.subset
        ⟨((congrArg RibbonPicture.coupons (hout i)).subset
          ⟨hq, p, fun h => hK ⟨p, h⟩⟩).1, p, columnBox_subset (by norm_num) (by norm_num) hp⟩
  -- the rows of a member next to the small cube
  have hface : ∀ i y, y = 1 ∨ y = -1 → IsStraightRow ((P i).map A) t x
      (1 / 50 * y + -(26 / 25)) (1 / 50 * y + -(26 / 25)) := fun i y hy => by
    have h := (show IsStraightRow (P i) t x' y y by
      rcases hy with rfl | rfl
      exacts [(hfaces i).2, (hfaces i).1]).map_narrow
      (fun z hz => ⟨((hd i).1 z hz).1.le, ((hd i).1 z hz).2.2.le⟩) hc
      (by norm_num : (0 : ℝ) < 1 / 50) (-(26 / 25))
    rwa [show (fun j => c * x' j) = x from funext fun j => (hx j).symm] at h
  have hside : ∀ i {a' b' a b : ℝ}, IsStraightRow ((P i).map A) t x a b → -(16 / 15) ≤ a' →
      b' ≤ -1 → (∀ y ∈ Icc a' b', y ∈ Icc (-(53 / 50) : ℝ) (-(51 / 50)) → y ∈ Icc a b) →
      IsStraightRow (RibbonPicture.ofGraph (G i).1) t x a' b' := fun i {a' b' a b} hR ha hb' hy =>
    IsStraightRow.of_parts (hrow.mono ha hb') hR (hout i)
      ((hin i).trans (by
        rw [← hin i, RibbonPicture.restrict_restrict _ subset_rfl]))
      (fun z _ => (em (z ∈ K)).symm)
      fun z ⟨⟨z0, z2, z1⟩, hzK⟩ => ⟨z0, z2, hy _ z1 (hKV hzK).2.2⟩
  have hlow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (G i).1) t x (-(16 / 15)) (-(53 / 50)) :=
    fun i => hside i (hface i (-1) (.inr rfl)) le_rfl (by norm_num) fun y hy hy' => by
      constructor <;> linarith [hy.2, hy'.1]
  have hmid : ∀ i, IsStraightRow (RibbonPicture.ofGraph (G i).1) t x (-(51 / 50)) (-1) :=
    fun i => hside i (hface i 1 (.inl rfl)) (by norm_num) le_rfl fun y hy hy' => by
      constructor <;> linarith [hy.1, hy'.2]
  have hup : ∀ i, IsStraightRow (RibbonPicture.ofGraph (G i).1) [] Fin.elim0 1 (21 / 20) :=
    fun i => htop.of_restrict_eq (by
      have h : columnBox 1 (21 / 20) ⊆ Kᶜ := fun z hz hm => by
        linarith [(hKV hm).2.2.2, hz.2.2.1]
      exact (hGout i h).symm)
  -- one colouring of the loops
  simp only [valueWithLoops_eq_sum e hb (hG₁ _) (hG₂ _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c₁ _ => ?_
  simp only [mul_left_comm (a _)]
  rw [← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  have hh : ∀ i, Disjoint L₂.image ((G i).withLoops L₁ c₁ (hG₁ i)).1.image := fun i => by
    rw [image_withLoops]
    exact (FramedLink.disjoint_image_parts e hb).union_right (hG₂ i)
  simp only [valueWithLoops, dif_pos (hh _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c₂ _ => ?_
  simp only [mul_left_comm (a _)]
  rw [← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  -- one drawing in the closed cube
  obtain ⟨δ', hle, hcol'⟩ := exists_isCollared_withLoops hcol L₂ hL₂ c₂ hd₂
  obtain ⟨d₂, hd₂'⟩ := hcol'.exists_drawing_of_row (x := x) (by
    refine (hrow.restrict (U := columnBox (-(1 + δ')) (-1)) (by linarith) le_rfl
      subset_rfl).of_restrict_eq ?_
    rw [restrict_withLoops _ _ _ _
      ((disjoint_columnBox_modelBox (.inl le_rfl)).symm.mono_left hL₂),
      RibbonPicture.restrict_restrict _ subset_rfl])
  set T := fun i => ((G i).withLoops L₁ c₁ (hG₁ i)).withLoops L₂ c₂ (hh i) with hT
  have hKbox : closedBox ⊆ Kᶜ := fun z hz hm => by
    linarith [(abs_le.1 (hz 1)).1, (hKV hm).2.2.2]
  have hL₁box : Disjoint L₁.image closedBox := hL₁.mono_right (by
    rw [closedBox_eq_columnBox]; exact columnBox_subset (by norm_num) (by norm_num))
  have hTbox : ∀ i, (RibbonPicture.ofGraph (T i).1).restrict closedBox =
      (RibbonPicture.ofGraph (G₀.withLoops L₂ c₂ hd₂).1).restrict closedBox := fun i => by
    rw [hT, ofGraph_withLoops, ofGraph_withLoops G₀, RibbonPicture.restrict_union,
      RibbonPicture.restrict_union, restrict_withLoops _ _ _ _ hL₁box, hGout i hKbox]
  choose U hUiso hUdraw hUoff using fun i => hd₂' (T i) (hTbox i)
  have hUG : ∀ i {S : Set E3}, Disjoint S modelBox → S ⊆ columnBox (-(16 / 15)) (21 / 20) →
      (RibbonPicture.ofGraph (U i).1).restrict S = (RibbonPicture.ofGraph (G i).1).restrict S :=
    fun i S hS hS' => by
    rw [hUoff i S hS, hT, restrict_withLoops _ _ _ _ (hS.symm.mono_left hL₂),
      restrict_withLoops _ _ _ _ (hL₁.mono_right hS')]
  -- move the cubes apart and squeeze
  choose S hSiso hSpic using fun i => exists_isIsotopic_heightChange (U i) hg hg'
  choose W hWiso hWpic using fun i => exists_isIsotopic_squeezed (S i)
  have hval : ∀ i, (T i).value = (W i).value := fun i =>
    ((value_eq_value_of_isIsotopic (hUiso i)).trans
      (value_eq_value_of_isIsotopic (hSiso i))).trans (value_eq_value_of_isIsotopic (hWiso i))
  show ∑ i, a i * (T i).value = 0
  simp only [hval]
  have hpre : ∀ u v : ℝ,
      heightChange stackHeight ⁻¹' columnBox (stackHeight u) (stackHeight v) = columnBox u v :=
    heightChange_preimage_columnBox hg'
  have hSlow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (S i).1) t x (-2) (-1) := fun i => by
    have h := (hlow i).of_restrict_eq (hUG i (disjoint_columnBox_modelBox (.inl (by norm_num)))
      (columnBox_subset le_rfl (by norm_num))).symm
    have := h.map_heightChange (by norm_num) hg hg'
    rw [g0] at this
    rw [hSpic]
    exact this.mono g4 le_rfl
  have hSmid : ∀ i, IsStraightRow (RibbonPicture.ofGraph (S i).1) t x 1 2 := fun i => by
    have h := (hmid i).of_restrict_eq (hUG i (disjoint_columnBox_modelBox (.inl le_rfl))
      (columnBox_subset (by norm_num) (by norm_num))).symm
    have := h.map_heightChange (by norm_num) hg hg'
    rw [g1, g2] at this
    rwa [hSpic]
  have hStop : ∀ i, IsStraightRow (RibbonPicture.ofGraph (S i).1) [] Fin.elim0 4 5 := fun i => by
    have h := (hup i).of_restrict_eq (hUG i (disjoint_columnBox_modelBox (.inr le_rfl))
      (columnBox_subset (by norm_num) le_rfl)).symm
    have := h.map_heightChange (by norm_num) hg hg'
    rw [g3] at this
    rw [hSpic]
    exact this.mono le_rfl g5
  have hdir : ∀ (R : SpaceRibbonGraph r) (D : Set E3),
      ∀ q ∈ ((RibbonPicture.ofGraph R.1).restrict D).ribbons,
        q.direction.proj = q.framed.proj := fun R D q hq => RibbonPicture.direction_proj R.1 q hq.1
  have hMd := ((contDiff_heightChange hg).differentiable (by simp))
  have hS₁ : ∀ i, IsDrawing ((RibbonPicture.ofGraph (S i).1).restrict closedBox) (d i) :=
    fun i => by
    have hAd : Differentiable ℝ A := (contDiff_axisAffine _ _).differentiable (by simp)
    have e1 : heightChange stackHeight ⁻¹' closedBox = V := by
      rw [closedBox_eq_columnBox]; nth_rw 1 [← g0]; rw [← g1]; exact hpre _ _
    rw [hSpic, RibbonPicture.restrict_map, e1, hUG i hVm hVbig, hV i,
      RibbonPicture.map_map_of_eventuallyEq (f := heightChange stackHeight) (g := A)
        (k := axisAffine ![c, 1, c] 0)
        (fun q hq => by
          have hq' : (tangentMap (𝓡 3) (𝓡 3) A q.framed, tangentMap (𝓡 3) (𝓡 3) A q.direction,
              q.colour) ∈ ((RibbonPicture.ofGraph (G i).1).restrict K).ribbons :=
            hin i ▸ ⟨q, hq, rfl⟩
          have e := hdir (G i) K _ hq'
          ext k
          have ek := congrArg (fun p : E3 => p k) (show A q.direction.proj = A q.framed.proj from e)
          fin_cases k <;> simpa [A, lowCube, hc.1.ne'] using ek)
        (fun z hz => ?_) (fun z _ => (hAd z).mdifferentiableAt)
        (fun z _ => (hMd _).mdifferentiableAt)]
    · exact (hd i).map_narrow hc
    · have hy := abs_le.1 ((hd i).1 z hz).2.1
      have hA1 : ContinuousAt (fun w : E3 => A w 1) z :=
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp hAd.continuous).continuousAt
      filter_upwards [hA1.eventually (stackHeight_eventuallyEq_scale (y := A z 1)
        ⟨by simp [A, lowCube]; linarith, by simp [A, lowCube]; linarith⟩)] with w hw
      simp only [Function.comp_apply]
      ext k
      fin_cases k <;> simp [heightChange, A, lowCube] at hw ⊢
      rw [hw]
  have hS₂ : ∀ i, IsDrawing (((RibbonPicture.ofGraph (S i).1).restrict (columnBox 2 4)).map
      (heightShift (-3))) d₂ := fun i => by
    have e1 : heightChange stackHeight ⁻¹' columnBox 2 4 = closedBox := by
      rw [closedBox_eq_columnBox, ← g2, ← g3]; exact hpre _ _
    rw [hSpic, RibbonPicture.restrict_map, e1,
      RibbonPicture.map_map_of_eventuallyEq (f := heightShift (-3)) (g := heightChange stackHeight)
        (k := id) (hdir (U i) closedBox) (fun z hz => ?_) (fun z _ => (hMd z).mdifferentiableAt)
        (fun z _ =>
          (((contDiff_axisAffine _ _).differentiable (by simp)) _).mdifferentiableAt),
      RibbonPicture.map_id_self]
    · exact hUdraw i
    · have hy := abs_le.1 ((hUdraw i).1 z hz).2.1
      filter_upwards [((EuclideanSpace.proj (1 : Fin 3)).continuous.continuousAt (x :=
        z)).eventually
        (stackHeight_eventuallyEq_shift (y := z 1) hy)] with w hw
      have hw' : stackHeight (w 1) = w 1 + 3 := hw
      simp only [Function.comp_apply]
      ext k
      fin_cases k <;> simp [heightChange, heightShift, hw']
  have hcube : ({z | ∀ k, |z k| ≤ 1} : Set E3) = closedBox := rfl
  refine sum_mul_value_eq_zero_of_substitution W a (fun i => (d i).comp d₂) (fun i j => ?_)
    (fun i => ?_) (δ := 1 / 6) (by norm_num) (x := x) (x' := Fin.elim0) (fun i => ?_)
    (by simpa using hP) ?_
  · have hsub : (columnBox (-(3 / 2)) (9 / 2))ᶜ ⊆ (columnBox (-1) 4)ᶜ :=
      compl_subset_compl.2 (columnBox_subset (by norm_num) (by norm_num))
    rw [hcube, hWpic, hWpic, RibbonPicture.restrict_map, RibbonPicture.restrict_map,
      closedBox_eq_columnBox, preimage_compl, stackSqueeze_preimage_columnBox]
    refine congrArg (RibbonPicture.map stackSqueeze) ?_
    rw [show (3 : ℝ) * -1 + 3 / 2 = -(3 / 2) by norm_num,
      show (3 : ℝ) * 1 + 3 / 2 = 9 / 2 by norm_num,
      ← RibbonPicture.restrict_restrict _ hsub,
      ← RibbonPicture.restrict_restrict (RibbonPicture.ofGraph (S j).1) hsub]
    refine congrArg (fun R => RibbonPicture.restrict R (columnBox (-(3 / 2)) (9 / 2))ᶜ) ?_
    rw [hSpic, hSpic, RibbonPicture.restrict_map, RibbonPicture.restrict_map, preimage_compl,
      ← g0, ← g3, hpre]
    refine congrArg (RibbonPicture.map (heightChange stackHeight)) ?_
    set O := (columnBox (-(53 / 50) : ℝ) 1)ᶜ
    have hO : Disjoint O modelBox := disjoint_left.2 fun z hz hm => hz ⟨(hm 0).le, (hm 2).le,
      by linarith [(_root_.abs_lt.1 (hm 1)).1], by linarith [(_root_.abs_lt.1 (hm 1)).2]⟩
    have hOK : O ⊆ Kᶜ := compl_subset_compl.2
      (hKV.trans (columnBox_subset le_rfl (by norm_num)))
    have hR : ∀ i, (RibbonPicture.ofGraph (U i).1).restrict O =
        ((RibbonPicture.ofGraph (L₁.toRibbonGraph
          (Coupon := CouponColour (UnrolledWeightModule r)) c₁).1).restrict O).union
          ((RibbonPicture.ofGraph G₀.1).restrict O) := fun i => by
      rw [hUoff i O hO, hT, restrict_withLoops _ _ _ _ (hO.symm.mono_left hL₂), ofGraph_withLoops,
        RibbonPicture.restrict_union, hGout i hOK]
    rw [hR i, hR j]
  · rw [hcube, hWpic]
    exact isDrawing_squeeze_stacked (hSlow i) (hSmid i) (hStop i) (hS₁ i) (hS₂ i)
  · rw [hWpic]
    refine ⟨?_, ?_⟩
    · have := ((hSlow i).mono (a' := -2) (b' := -(3 / 2)) le_rfl (by norm_num)).map_vertical
        (k := 1 / 3) (by norm_num) (-(1 / 2))
      convert this using 1 <;> norm_num [stackSqueeze]
    · have := ((hStop i).mono (a' := 9 / 2) (b' := 5) (by norm_num) le_rfl).map_vertical
        (k := 1 / 3) (by norm_num) (-(1 / 2))
      convert this using 1 <;> norm_num [stackSqueeze]
  · simp only [SlicedTangle.eval_comp]
    rw [← hsum (d₂.eval id fun _ _ f => f)]
    simp only [Preadditive.sum_comp, Linear.smul_comp]

end SpaceRibbonGraph

end Canon

end
