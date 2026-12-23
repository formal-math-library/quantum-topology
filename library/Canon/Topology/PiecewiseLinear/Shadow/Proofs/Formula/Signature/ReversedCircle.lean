/-
Reversing bijections of blocks reverse the circles round triangles.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.JunctionCone
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ReversedGerm

/-!
# Reversed circles

Let a PL bijection of the block of a vertex or an edge of a flat polyhedron fix the polyhedron,
keep the cell of a triangle there and reverse the orientation.  Pushed from the cell a little way
into the block the circle round the triangle shrinks to a disc point, where the product of the
angle round the triangle with its composite by the bijection has a logarithm.  So on the cell a
closed function round the triangle and its composite add up to a difference.

## Main results

* `ShadowSignature.isExactOn_junction_of_sign`: the sum is exact.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (fullSet restrict chainSet_subset_space isCompact_chainSet fullSet_derived)
open HandleCalculus SimplicialCochain

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}
  {σ : Finset E} [FiniteDimensional ℝ E]

/-- **A reversed circle.**  A bijection of the block of a face in a triangle of the polyhedron
that fixes the polyhedron, keeps the cell of the two and reverses the orientation turns a closed
function round the triangle into its negative up to differences, on the cell off the polyhedron. -/
theorem isExactOn_junction_of_sign (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
    (h3 : ∀ r ∈ (restrict K X).faces, r.card ≤ 3) (hc₁ : IsCentreMap (derived K c hc) c₁)
    (ω : K.Orientation 4) {τ : Finset E} (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X) (hσ3 : σ.card = 3)
    (hτσ : τ ⊂ σ) (hτ : τ ∈ K.faces) {H : E → E}
    (hH : IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {c τ})
      (dualCell (derived K c hc) c₁ {c τ}))
    (hfix : EqOn H id (X ∩ dualCell (derived K c hc) c₁ {c τ}))
    (hsign : HasSign ω ω H (dualCell (derived K c hc) c₁ {c τ}) (-1))
    (hJ : H '' dualCell (derived K c hc) c₁ {c τ, c σ} = dualCell (derived K c hc) c₁ {c τ, c σ})
    {M : SimplicialComplex ℝ E} {r : E → E}
    (hM : IsOffSubdivision (derived (derived K c hc) c₁ hc₁) M r
      (dualCell (derived K c hc) c₁ {c τ, c σ}) X)
    (hMH : ∀ s ∈ M.faces, ↑s ⊆ dualCell (derived K c hc) c₁ {c τ, c σ} \ X →
      ∃ d ∈ (derived K c hc).faces, H '' convexHull ℝ (s : Set E) ⊆ convexHull ℝ (d : Set E))
    {u : E → E → ℝ} (hu : IsClosedOn (derived K c hc) (centresBeyond K c σ) u) :
    IsExactOn M (dualCell (derived K c hc) c₁ {c τ, c σ} \ X) fun p q =>
      u (c (upFace K c p)) (c (upFace K c q)) +
        u (c (upFace K c (H p))) (c (upFace K c (H q))) := by
  classical
  set B := dualCell (derived K c hc) c₁ {c τ} with hBdef
  set J := dualCell (derived K c hc) c₁ {c τ, c σ} with hJdef
  obtain ⟨hMS, hMX, -, hMt, -⟩ := hM
  have hK₂X : IsFullIn (derived (derived K c hc) c₁ hc₁) X :=
    isFullIn_of_fullSet (fullSet_derived hc₁ (fullSet_derived hc hfull))
  have hJB : J ⊆ B := dualCell_anti (by simp)
  have hBK : B ⊆ K.space := fun y hy => (isSubdivision_derived hc).space_eq ▸
    chainSet_subset_space hc₁ (dualCell_eq_chainSet.subset hy)
  have hBc : IsCompact B := by
    rw [hBdef, dualCell_eq_chainSet]; exact isCompact_chainSet (finite_derived (hc := hc) hK.1)
  have hJc : IsCompact J := by
    rw [hJdef, dualCell_eq_chainSet]; exact isCompact_chainSet (finite_derived (hc := hc) hK.1)
  have hXK : X ⊆ K.space := fun y hy => by
    obtain ⟨g, -, -, -, hg0, hgW, -, -⟩ := hX.2 y hy
    exact hg0 ▸ hgW (mem_image_of_mem g (by simp))
  have hHX : ∀ y ∈ B, y ∉ X → H y ∉ X := fun y hy hyX h =>
    hyX (hH.bijOn.injOn (hH.bijOn.mapsTo hy) hy (hfix ⟨h, hH.bijOn.mapsTo hy⟩) ▸ h)
  -- a short cone and the disc point on it
  obtain ⟨t, ht0, ht1, htube⟩ := exists_short_cone hc₁ hτ hσ hτσ hK.1 hH.isPiecewiseAffineOn.1
    hH.bijOn.mapsTo fun y hy => hJ.subset (mem_image_of_mem H hy)
  set p := c₁ {c τ, c σ}
  have hpJ : p ∈ J := centre_pair_mem_cell hτ hσ hτσ
  set p' := AffineMap.lineMap p (c τ) t
  obtain ⟨hdisc, hnearn, hBn⟩ := coneApex_mem hc₁ hτ hσ hτσ hK.1 hXK hfull h3 hσX hσ3 ht0 ht1
    (htube p hpJ t ⟨ht0.le, le_rfl⟩).1
  -- the angle round the triangle and the product
  obtain ⟨q, hq⟩ := exists_sphere_triangle hc hK.1 hX hfull hσ hσX hσ3
  obtain ⟨Φ, hΦc, hΦ0, hΦex⟩ := exists_angle hc hK.1 hq
  set Ψ : E → ℂ := fun y => Φ y * Φ (H y) with hΨdef
  set Y := {y ∈ B | y ∈ beyondSet K c σ ∧ H y ∈ beyondSet K c σ}
  have hΨc : ContinuousOn Ψ Y := (hΦc.mono fun y hy => hy.2.1).mul
    (hΦc.comp (hH.isPiecewiseAffineOn.1.mono fun y hy => hy.1) fun y hy => hy.2.2)
  have hΨ0 : ∀ y ∈ Y, Ψ y ≠ 0 := fun y hy => mul_ne_zero (hΦ0 _ hy.2.1) (hΦ0 _ hy.2.2)
  obtain ⟨O, hO, ℓ, hℓ, hℓe⟩ := exists_log_mul_of_reversed hK hX hdisc ω hBc hBK hBn hH hfix
    hsign hnearn (hΦc.mono fun y hy => mem_beyondSet_of_nearSet hc hfull hσX hy.1 hy.2)
    fun y hy => hΦ0 y (mem_beyondSet_of_nearSet hc hfull hσX hy.1 hy.2)
  obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhdsWithin_iff.1 hO
  obtain ⟨R, hR⟩ := hJc.isBounded.subset_closedBall p'
  have hR0 : 0 ≤ R := dist_nonneg.trans (hR hpJ)
  obtain ⟨ε, hε0, hε1, hεR⟩ : ∃ ε, 0 < ε ∧ ε < 1 ∧ ε * R < ρ := by
    refine ⟨min (1 / 2) (ρ / (R + 1) / 2), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (ρ / (R + 1) / 2)) hR0
    have h' : ρ / (R + 1) / 2 * R < ρ := by
      rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  let push : E → E := fun a => AffineMap.lineMap p' a ε
  have hpush : ∀ a ∈ J, push a ∈ Metric.ball p' ρ := fun a ha => by
    simp only [push, Metric.mem_ball, dist_lineMap_left, Real.norm_of_nonneg hε0.le]
    exact (mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hR ha) hε0.le).trans_lt hεR
  -- the angle and its composite add up to a difference
  have hmapY : ∀ a ∈ J, a ∉ X → a ∈ Y := fun a ha haX =>
    ⟨hJB ha, mem_beyondSet_of_nearSet hc hfull hσX (mem_nearSet_of_cell hc₁ hσ ha) haX,
      mem_beyondSet_of_nearSet hc hfull hσX (mem_nearSet_of_cell hc₁ hσ (hJ.subset (mem_image_of_mem H ha)))
        (hHX a (hJB ha) haX)⟩
  have hcell : ∀ s ∈ M.faces, ↑s ⊆ J \ X → convexHull ℝ (s : Set E) ⊆ J \ X := by
    intro s hs hsV z hz
    obtain ⟨s', hs's, hs', hzs'⟩ := exists_mem_openFace hz
    have hf := M.down_closed hs hs's hs'
    refine ⟨(hMS s' hf z hzs').2 fun y hy => (hsV (hs's hy)).1, fun hzX => ?_⟩
    obtain ⟨y, hy⟩ := hs'
    exact (hsV (hs's hy)).2 ((hMX s' hf z hzs').1 hzX (Finset.mem_coe.2 hy))
  have hprod : IsExactOn M (J \ X) (Complex.segTurn Ψ) := by
    refine ⟨fun a => -Complex.segTurn Ψ a (push a) + (ℓ (push a)).im, fun s hs hsV a ha b hb => ?_⟩
    obtain ⟨T₀, hT₀, hsT₀, -⟩ := hMt s hs
    obtain ⟨A, hA, hAJ, hpA, hTA, T, hT, hAT⟩ := exists_cone_simplex hc₁ hτ hσ hτσ hT₀
    have hsA : convexHull ℝ (s : Set E) ⊆ A := fun z hz => hTA ⟨hsT₀ hz, (hcell s hs hsV hz).1⟩
    set I := (fun q : E × ℝ => AffineMap.lineMap q.1 (c τ) q.2) '' (A ×ˢ Icc 0 t)
    have hI : Convex ℝ I := convex_image_lineMap hA _ ht1
    have hIT : I ⊆ convexHull ℝ (T : Set E) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hAT z.1 hz.1 z.2 ⟨hz.2.1, hz.2.2.trans ht1.le⟩
    have hU : Convex ℝ (I \ X) := by
      rw [← inter_eq_left.2 hIT, inter_sdiff_assoc]
      exact hI.inter (hK₂X.convex_sdiff hT)
    have hUY : I \ X ⊆ Y := by
      rintro _ ⟨⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩, hX'⟩
      obtain ⟨h₁, h₂⟩ := htube z (hAJ hz) w hw
      have hzB := lineMap_mem_block hc₁ hτ hσ hτσ (hAJ hz) ⟨hw.1, hw.2.trans ht1.le⟩
      exact ⟨hzB, mem_beyondSet_of_nearSet hc hfull hσX h₁ hX',
        mem_beyondSet_of_nearSet hc hfull hσX h₂ (hHX _ hzB hX')⟩
    have hmem : ∀ z ∈ s, z ∈ I \ X ∧ push z ∈ I \ X := fun z hz => by
      have hzI : z ∈ I := ⟨(z, 0), ⟨hsA (subset_convexHull ℝ _ hz), le_rfl, ht0.le⟩, by simp⟩
      have hp'I : p' ∈ I := ⟨(p, t), ⟨hpA, ht0.le, le_rfl⟩, rfl⟩
      refine ⟨⟨hzI, (hsV hz).2⟩, hI.lineMap_mem hp'I hzI ⟨hε0.le, hε1.le⟩, ?_⟩
      simp only [push, AffineMap.lineMap_apply_module, add_comm ((1 - ε) • p')]
      exact hK₂X.notMem_combination hT (hIT hzI) (hsV hz).2 (hIT hp'I) hε0 (by linarith) (by ring)
    obtain ⟨l, hl, hle, hlt⟩ := Complex.exists_log_segTurn hU (hΨc.mono hUY)
      fun z hz => hΨ0 z (hUY hz)
    have hseg : segment ℝ (push a) (push b) ⊆ O \ X := fun z hz => by
      have hzU := hU.segment_subset (hmem a ha).2 (hmem b hb).2 hz
      exact ⟨hρO ⟨(convex_ball p' ρ).segment_subset (hpush a (hsV ha).1) (hpush b (hsV hb).1) hz,
        hBK (hUY hzU).1⟩, hzU.2⟩
    have hnear := (Complex.segTurn_eq (F := Ψ) hseg hℓ fun z hz => hℓe z hz).symm.trans
      (hlt _ (hmem a ha).2 _ (hmem b hb).2)
    beta_reduce
    rw [hlt a (hmem a ha).1 b (hmem b hb).1, hlt a (hmem a ha).1 _ (hmem a ha).2,
      hlt b (hmem b hb).1 _ (hmem b hb).2]
    rw [Complex.sub_im] at hnear
    linarith
  -- read at the centres of the largest faces
  have hbody : ∀ s ∈ M.faces, ∃ d ∈ (derived K c hc).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (d : Set E) := fun s hs => by
    obtain ⟨T, hT, hsT, -⟩ := hMt s hs
    obtain ⟨d, hd, hTd⟩ := (isSubdivision_derived hc₁).exists_face T hT
    exact ⟨d, hd, hsT.trans (convexHull_min hTd (convex_convexHull ℝ _))⟩
  let π : E → E := fun z => c (upFace K c z)
  let Q : E → ℝ := fun z => Complex.segTurn Φ z (π z)
  obtain ⟨P₁, hP₁⟩ : IsExactOn M (J \ X) fun a b =>
      Complex.segTurn Φ (π a) (π b) + Complex.segTurn Φ (π (H a)) (π (H b)) := by
    refine (hprod.add ⟨fun a => Q a + Q (H a), fun _ _ _ a _ b _ => rfl⟩).congr
      fun s hs hsV a ha b hb => ?_
    obtain ⟨d, hd, hsd⟩ := hbody s hs
    obtain ⟨d', hd', hsd'⟩ := hMH s hs hsV
    have hab : segment ℝ a b ⊆ convexHull ℝ (s : Set E) := (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb)
    have hY : ∀ z ∈ segment ℝ a b, z ∈ Y := fun z hz => hmapY z (hcell s hs hsV (hab hz)).1 (hcell s hs hsV (hab hz)).2
    have hin : ∀ z ∈ segment ℝ a b, H z ∈ convexHull ℝ (d' : Set E) ∩ beyondSet K c σ := fun z hz =>
      ⟨hsd' (mem_image_of_mem H (hab hz)), (hY z hz).2.2⟩
    have hHc : ContinuousOn H (segment ℝ a b) :=
      hH.isPiecewiseAffineOn.1.mono fun z hz => (hY z hz).1
    have h₁ : Complex.segTurn Ψ a b =
        Complex.segTurn Φ a b + Complex.segTurn Φ (H a) (H b) := by
      rw [← Complex.segTurn_comp (convex_inter_beyondSet hc hd') (hΦc.mono inter_subset_right)
        (fun y hy => hΦ0 y hy.2) hHc hin]
      exact Complex.segTurn_mul (hΦc.mono fun z hz => (hY z hz).2.1)
        (hΦc.comp hHc fun z hz => (hY z hz).2.2) (fun z hz => hΦ0 z (hY z hz).2.1)
        fun z hz => hΦ0 _ (hY z hz).2.2
    have h₂ := segTurn_upFace hc hΦc hΦ0 hd
      ⟨hsd (subset_convexHull ℝ _ ha), (hY a (left_mem_segment ℝ a b)).2.1⟩
      ⟨hsd (subset_convexHull ℝ _ hb), (hY b (right_mem_segment ℝ a b)).2.1⟩
    have h₃ := segTurn_upFace hc hΦc hΦ0 hd' (hin a (left_mem_segment ℝ a b))
      (hin b (right_mem_segment ℝ a b))
    simp only [π, Q, h₂, h₃, h₁]
    ring
  -- every closed function round the triangle is a multiple of the angle
  obtain ⟨k, hk⟩ := exists_sub_mul_angle hc hK.1 hX hfull hσ hσX hσ3 hΦc hΦ0 hΦex hu
  have h₁ : IsExactOn M (J \ X) fun a b => u (π a) (π b) - k * Complex.segTurn Φ (π a) (π b) := by
    refine hk.comp fun s hs hsV => ?_
    obtain ⟨d, hd, hsd⟩ := hbody s hs
    obtain ⟨h₁, h₂, -⟩ := image_upFace_mem hc hd (σ := σ) (M.nonempty_of_mem_faces hs) fun z hz =>
      ⟨hsd (subset_convexHull ℝ _ hz), (hmapY z (hsV hz).1 (hsV hz).2).2.1⟩
    exact ⟨_, h₁, h₂, subset_rfl⟩
  have h₂ : IsExactOn M (J \ X) fun a b => u (π (H a)) (π (H b)) - k * Complex.segTurn Φ (π (H a)) (π (H b)) := by
    refine hk.comp (g := π ∘ H) fun s hs hsV => ?_
    obtain ⟨d, hd, hsd⟩ := hMH s hs hsV
    obtain ⟨h₁, h₂, -⟩ := image_upFace_mem hc hd (σ := σ) ((M.nonempty_of_mem_faces hs).image H) fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨hsd (mem_image_of_mem H (subset_convexHull ℝ _ hw)),
        (hmapY w (hsV hw).1 (hsV hw).2).2.2⟩
    exact ⟨_, h₁, h₂, by rw [Finset.image_image]⟩
  have hkangle : IsExactOn M (J \ X) fun a b => k * (Complex.segTurn Φ (π a) (π b) + Complex.segTurn Φ (π (H a)) (π (H b))) :=
    ⟨fun a => k * P₁ a, fun s hs hsV a ha b hb =>
      (congrArg (k * ·) (hP₁ s hs hsV a ha b hb)).trans (mul_sub k _ _)⟩
  refine ((h₁.add h₂).add hkangle).congr fun s _ _ a _ b _ => ?_
  simp only [π]
  ring

end ShadowSignature
