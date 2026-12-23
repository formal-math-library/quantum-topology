/-
The germs of the shadow of a diagram below its top.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.PlateCharts

/-!
# Charts on the shadow of a diagram

Below the top level the shadow of a diagram has a model germ at each of its points.

## Main results

* `HandleCalculus.Shadow.IsDiagram.hasModelGerm`: the germs of the shadow.
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Ends SpineModel

namespace HandleCalculus.Shadow

variable {σ ρ : ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)} {x : Fin 4 → ℝ}
  {p p' : (ℝ × ℝ) × ℝ}

/-- A change of basis commutes with all multiples. -/
theorem planeBasis_smul (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0) (c : ℝ) (q : ℝ × ℝ) :
    planeBasis u v h (c • q) = c • planeBasis u v h q := by
  simp only [planeBasis, Equiv.coe_fn_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
  ext <;> ring

/-- Exchanging the basis vectors exchanges the coordinates. -/
theorem planeBasis_comm (u v : ℝ × ℝ) (h : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (h' : v.1 * u.2 - v.2 * u.1 ≠ 0) (q : ℝ × ℝ) :
    planeBasis v u h' q = (planeBasis u v h q).swap := by
  apply (planeBasis v u h').symm.injective
  rw [Equiv.symm_apply_apply]
  conv_lhs => rw [← (planeBasis u v h).symm_apply_apply q]
  simp only [planeBasis, Equiv.coe_fn_symm_mk, Prod.fst_swap, Prod.snd_swap]
  ext <;> ring

/-- Two half lines in coordinates that put them on the first axis, pointing opposite ways. -/
theorem isStarChart_of_axis (c : (ℝ × ℝ) × ℝ) {δ δ' : (ℝ × ℝ) × ℝ} {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)}
    (hφ : IsPlaneAut φ) {r : ℝ} (hr : 0 < r) (h1 : φ δ.1 = (1, 0)) (h2 : φ δ'.1 = (-r, 0)) :
    IsStarChart c {δ, δ'} φ (fun u => δ.2 * max u.1 0 + δ'.2 / r * max (-1 * u.1) 0) lineGraph := by
  refine ⟨hφ, isPiecewiseAffineOn_add (isPiecewiseAffineOn_const_mul _
      (isPiecewiseAffineOn_fst.max (isPiecewiseAffineOn_const 0 _)))
    (isPiecewiseAffineOn_const_mul _ ((isPiecewiseAffineOn_const_mul (-1)
      isPiecewiseAffineOn_fst).max (isPiecewiseAffineOn_const 0 _))), by simp, fun q => ?_⟩
  rw [insert_eq, star_union, mem_union,
    mem_star_singleton_iff hφ h1 (κ := fun u => δ.2 * max u.1 0 + δ'.2 / r * max (-1 * u.1) 0)
      (fun t ht => by simp [ht]; ring),
    mem_star_singleton_iff hφ h2 (κ := fun u => δ.2 * max u.1 0 + δ'.2 / r * max (-1 * u.1) 0)
      (fun t ht => by
        have : 0 ≤ t * r := by positivity
        simp [this]; field_simp), ← or_and_right]
  refine and_congr_left' ?_
  obtain ⟨a, b⟩ := φ (q.1 - c.1)
  simp only [ray, lineGraph, mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq]
  constructor
  · rintro (⟨t, -, -, rfl⟩ | ⟨t, -, -, rfl⟩) <;> rfl
  · rintro rfl
    rcases le_total 0 a with ha | ha
    · exact Or.inl ⟨a, ha, by ring, rfl⟩
    · exact Or.inr ⟨-a / r, div_nonneg (by linarith) hr.le, by field_simp, rfl⟩

/-- A straight strand in the coordinates given by its direction and another. -/
theorem exists_isStarChart_axis (c : (ℝ × ℝ) × ℝ) {δ δ' : (ℝ × ℝ) × ℝ} {r : ℝ} (hr : 0 < r)
    (hδ' : δ'.1 = -r • δ.1) (v : ℝ × ℝ) (hv : δ.1.1 * v.2 - δ.1.2 * v.1 ≠ 0) :
    ∃ κ, IsStarChart c {δ, δ'} (planeBasis δ.1 v hv) κ lineGraph := by
  have h1 := (planeBasis_apply_self _ _ hv).1
  refine ⟨_, isStarChart_of_axis c (isPlaneAut_planeBasis _ _ hv) hr h1 ?_⟩
  rw [hδ', planeBasis_smul, h1]
  simp

/-- The pieces over the stars at the point `p` of the diagram. -/
def piecesAt (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)) (p : (ℝ × ℝ) × ℝ) :
    Set (Fin 4 → ℝ) :=
  {y | ∃ d ∈ dirsAt S p, y ∈ pieceOver (star p {d.1}) (edgeTop d.2)}

/-- The star has a normal form whose product with a line has a germ in `M`. -/
def HasStarIn (M : Set (Set (Fin 3 → ℝ))) (p : (ℝ × ℝ) × ℝ) (D : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  ∃ φ κ G, IsStarChart p D φ κ G ∧ HasGermIn M (sheet G) 0

/-- The star has a normal form whose product with a line has a model germ. -/
def HasModelStar (p : (ℝ × ℝ) × ℝ) (D : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  HasStarIn shadowModels p D

/-- The height over a star in a chart is continuous. -/
theorem IsStarChart.continuous_height {c : (ℝ × ℝ) × ℝ} {D : Set ((ℝ × ℝ) × ℝ)}
    {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ} {G : Set (ℝ × ℝ)} (h : IsStarChart c D φ κ G) :
    Continuous fun y : Fin 4 → ℝ => c.2 + κ (φ (planePos y - c.1)) :=
  continuous_const.add ((continuousOn_univ.1 h.height_pa.1).comp
    ((continuousOn_univ.1 h.isPlaneAut.toFun_pa.1).comp
      (((continuous_apply 0).prodMk (continuous_apply 1)).sub continuous_const)))

/-- Below the height of a collar a piece is a wall going up. -/
theorem piece_iff_of_lt {H a w : ℝ} (h₂ : a < H) :
    ((w = 0 ∧ IsBetweenZero H a) ∨ (a = H ∧ 0 ≤ w ∧ w ≤ 1)) ↔ w = 0 ∧ 0 ≤ a := by
  constructor
  · rintro (⟨hw, ⟨ha, -⟩ | ⟨ha, hb⟩⟩ | ⟨ha, -⟩)
    · exact ⟨hw, ha⟩
    · linarith
    · linarith
  · exact fun ⟨hw, ha⟩ => Or.inl ⟨hw, Or.inl ⟨ha, h₂.le⟩⟩

/-- Above the height of a collar below the plane a piece is a wall going down. -/
theorem piece_iff_of_gt {H a w : ℝ} (h₂ : H < a) :
    ((w = 0 ∧ IsBetweenZero H a) ∨ (a = H ∧ 0 ≤ w ∧ w ≤ 1)) ↔ w = 0 ∧ a ≤ 0 := by
  constructor
  · rintro (⟨hw, ⟨ha, hb⟩ | ⟨-, hb⟩⟩ | ⟨ha, -⟩)
    · linarith
    · exact ⟨hw, hb⟩
    · linarith
  · exact fun ⟨hw, ha⟩ => Or.inl ⟨hw, Or.inr ⟨h₂.le, ha⟩⟩

/-- A point is in the star iff it is on one of its half lines. -/
theorem mem_star_iff {D : Set ((ℝ × ℝ) × ℝ)} {r : (ℝ × ℝ) × ℝ} :
    r ∈ star p D ↔ ∃ δ ∈ D, r ∈ star p {δ} := by
  simp [star]

/-- Over its vertex a half line has only the vertex. -/
theorem eq_of_mem_star {δ : (ℝ × ℝ) × ℝ} (hδ : δ.1 ≠ 0) {h : ℝ}
    (hm : (p.1, h) ∈ star p {δ}) : h = p.2 := by
  obtain ⟨_, rfl, t, -, he⟩ := hm
  have ht : t = 0 := by
    simpa [hδ] using congrArg Prod.fst he
  simpa [ht] using (congrArg Prod.snd he).symm

/-- Over nearby points the heights of a half line are near that of its vertex. -/
theorem eventually_height_mem (hp : p.1 = planePos x) {δ : (ℝ × ℝ) × ℝ} (hδ : δ.1 ≠ 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 p.2) :
    ∀ᶠ y in 𝓝 x, ∀ h, (planePos y, h) ∈ star p {δ} → h ∈ U := by
  have hc : Continuous fun y : Fin 4 → ℝ => p.2 + ‖planePos y - p.1‖ / ‖δ.1‖ * δ.2 :=
    continuous_const.add ((((((continuous_apply 0).prodMk (continuous_apply 1)).sub
      continuous_const).norm).div_const _).mul continuous_const)
  filter_upwards [(hc.tendsto' x p.2 (by simp [hp])).eventually hU] with y hy h hm
  obtain ⟨δ', hδ', t, ht, he⟩ := hm
  rw [mem_singleton_iff] at hδ'
  subst δ'
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  have hn : ‖planePos y - p.1‖ / ‖δ.1‖ = t := by
    rw [← e1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hδ)]
  rw [hn, e2] at hy
  exact hy

/-- There are finitely many directions at a point. -/
theorem finite_dirsAt (S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool))
    (p : (ℝ × ℝ) × ℝ) : (dirsAt S p).Finite := by
  refine ((S.finite_toSet.image fun e => (e.1.1 - p, e.2)).union
    (S.finite_toSet.image fun e => (e.1.2 - p, e.2))).subset ?_
  rintro ⟨δ, f⟩ ⟨e, he, hf, -, hδ | hδ, -⟩
  · exact Or.inl ⟨e, he, Prod.ext hδ.symm hf.symm⟩
  · exact Or.inr ⟨e, he, Prod.ext hδ.symm hf.symm⟩

/-- A point with a direction is one of the three shapes. -/
theorem IsDiagram.shape_of_dir (h : IsDiagram σ ρ S) (hne : (dirsAt S p).Nonempty) :
    IsRimPoint σ ρ S p ∨ IsPathPoint σ ρ S p ∨ IsForkPoint σ ρ S p := by
  obtain ⟨d, e, he, -, hp, -⟩ := hne
  exact (h.shape he hp).1

/-- Two points over one have heights of opposite signs, are straight and are the only ones. -/
theorem IsDiagram.double_point (h : IsDiagram σ ρ S) (hne : (dirsAt S p).Nonempty)
    (hne' : (dirsAt S p').Nonempty) (hpp : p.1 = p'.1) (hdiff : p ≠ p') :
    p.2 * p'.2 < 0 ∧ IsStraightPoint S p ∧
      ∀ p'', (dirsAt S p'').Nonempty → p''.1 = p.1 → p'' = p ∨ p'' = p' := by
  obtain ⟨d, e, he, -, hp, -⟩ := hne
  obtain ⟨d', e', he', -, hp', -⟩ := hne'
  have hee : e ≠ e' := by
    rintro rfl
    exact hdiff (h.eq_of_fst_eq he hp hp' hpp)
  obtain ⟨h1, h2, h3⟩ := h.double e he e' he' p (h.mem_ends he he' hee hp hp' hpp) p'
    (h.mem_ends he' he hee.symm hp' hp hpp.symm) hdiff hpp
  refine ⟨h1, h2, fun p'' ⟨d'', e'', he'', _, hp'', _⟩ hq => ?_⟩
  by_cases hee' : e'' = e
  · subst hee'
    exact Or.inl (h.eq_of_fst_eq he hp'' hp hq)
  · exact h3 e'' he'' p'' (h.mem_ends he'' he hee' hp'' hp hq) hq

/-- When all but one of the points over the projection are out of sight, near the point the
shadow is the rectangle with the pieces at that point. -/
theorem IsDiagram.eventually_mem_iff_piecesAt (h : IsDiagram σ ρ S) (hp : p.1 = planePos x)
    (hne : (dirsAt S p).Nonempty)
    (hout : ∀ p' : (ℝ × ℝ) × ℝ, p'.1 = planePos x → p' ≠ p → (dirsAt S p').Nonempty →
      ∀ᶠ y in 𝓝 x, y ∉ piecesAt S p') :
    ∀ᶠ y in 𝓝 x, y ∈ diagramSpace σ ρ S ↔ y ∈ plate σ ρ ∨ y ∈ piecesAt S p := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ p' : (ℝ × ℝ) × ℝ, p'.1 = planePos x → p' ≠ p →
      y ∉ piecesAt S p' := by
    by_cases hex : ∃ p' : (ℝ × ℝ) × ℝ, p'.1 = planePos x ∧ p' ≠ p ∧ (dirsAt S p').Nonempty
    · obtain ⟨p', hq, hd, hne'⟩ := hex
      filter_upwards [hout p' hq hd hne'] with y hy p'' hq' hd' hm
      obtain ⟨d, hd'', -⟩ := id hm
      rcases (h.double_point hne hne' (hp.trans hq.symm) hd.symm).2.2 p'' ⟨d, hd''⟩
        (hq'.trans hp.symm) with rfl | rfl
      · exact hd' rfl
      · exact hy hm
    · refine Eventually.of_forall fun y p' hq hd hm => ?_
      obtain ⟨d, hd', -⟩ := hm
      exact hex ⟨p', hq, hd, d, hd'⟩
  filter_upwards [h.eventually_mem_space_iff x, hev] with y hy hy'
  rw [hy]
  refine or_congr_right ⟨?_, fun hm => ⟨p, hp, hm⟩⟩
  rintro ⟨p', hq, hm⟩
  by_cases hd : p' = p
  · exact hd ▸ hm
  · exact absurd hm (hy' p' hq hd)

/-- Below the level `1 / 2` the pieces at a point make up one piece over the star there. -/
theorem eventually_piecesAt_iff (hx3 : x 3 = 0) (p : (ℝ × ℝ) × ℝ) :
    ∀ᶠ y in 𝓝 x, y ∈ piecesAt S p ↔ y ∈ pieceOver (star p (Prod.fst '' dirsAt S p)) 1 := by
  filter_upwards [(continuous_apply 3).continuousAt.eventually
    (gt_mem_nhds (show x 3 < (1 / 2 : ℝ) by linarith))] with y hy
  have htop : ∀ f : Bool, y 3 ≤ edgeTop f ∧ y 3 ≤ 1 := fun f =>
    ⟨by cases f <;> simp [edgeTop] <;> linarith, by linarith⟩
  constructor
  · rintro ⟨d, hd, k, hk, hy'⟩
    exact ⟨k, mem_star_iff.2 ⟨_, mem_image_of_mem _ hd, hk⟩,
      hy'.imp_right fun hc => ⟨hc.1, hc.2.1, (htop d.2).2⟩⟩
  · rintro ⟨k, hk, hy'⟩
    obtain ⟨_, ⟨d, hd, rfl⟩, hk⟩ := mem_star_iff.1 hk
    exact ⟨d, hd, k, hk, hy'.imp_right fun hc => ⟨hc.1, hc.2.1, (htop d.2).1⟩⟩

/-- Above the rectangle pieces of another height are out of sight. -/
theorem IsDiagram.eventually_notMem_collar (h : IsDiagram σ ρ S) (hp : p.1 = planePos x)
    (hx3 : 0 < x 3) (hne : p.2 ≠ x 2) : ∀ᶠ y in 𝓝 x, y ∉ piecesAt S p := by
  obtain ⟨U, hU, V, hV, hUV⟩ : ∃ U ∈ 𝓝 p.2, ∃ V ∈ 𝓝 (x 2), Disjoint U V := by
    obtain ⟨U, V, hU, hV, hpU, hxV, hd⟩ := t2_separation hne
    exact ⟨U, hU.mem_nhds hpU, V, hV.mem_nhds hxV, hd⟩
  filter_upwards [(finite_dirsAt S p).eventually_all.2 fun d hd =>
      eventually_height_mem hp (h.dir_ne hd) hU,
    (continuous_apply 2).continuousAt.eventually hV,
    (continuous_apply 3).continuousAt.eventually (lt_mem_nhds hx3)] with y hy h2 h3
  rintro ⟨d, hd, k, hk, ⟨h0, -⟩ | ⟨hk2, -⟩⟩
  · exact h3.ne' h0
  · exact Set.disjoint_left.1 hUV (hy d hd k hk) (hk2 ▸ h2)

/-- Pieces on the other side of the plane are out of sight. -/
theorem IsDiagram.eventually_notMem_opposite (h : IsDiagram σ ρ S) (hp : p.1 = planePos x)
    (hne : p.2 * x 2 < 0) : ∀ᶠ y in 𝓝 x, y ∉ piecesAt S p := by
  obtain ⟨U, hU, V, hV, hUV⟩ : ∃ U ∈ 𝓝 p.2, ∃ V ∈ 𝓝 (x 2), ∀ a ∈ U, ∀ b ∈ V, a * b < 0 := by
    rcases mul_neg_iff.1 hne with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨Ioi 0, Ioi_mem_nhds a, Iio 0, Iio_mem_nhds b,
        fun _ ha _ hb => mul_neg_of_pos_of_neg ha hb⟩
    · exact ⟨Iio 0, Iio_mem_nhds a, Ioi 0, Ioi_mem_nhds b,
        fun _ ha _ hb => mul_neg_of_neg_of_pos ha hb⟩
  filter_upwards [(finite_dirsAt S p).eventually_all.2 fun d hd =>
      eventually_height_mem hp (h.dir_ne hd) hU,
    (continuous_apply 2).continuousAt.eventually hV] with y hy h2
  rintro ⟨d, hd, k, hk, hy'⟩
  have hlt := hUV k (hy d hd k hk) (y 2) h2
  rcases hy' with ⟨-, hb | hb⟩ | ⟨hk2, -⟩
  · nlinarith
  · nlinarith
  · rw [hk2] at hlt
    nlinarith [mul_self_nonneg k]

/-- The stars of the diagram have normal forms. -/
theorem IsDiagram.hasStarIn (h : IsDiagram σ ρ S) (hne : (dirsAt S p).Nonempty)
    {M : Set (Set (Fin 3 → ℝ))} (hM : closedModels ⊆ M)
    (hrim : IsRimPoint σ ρ S p → shadowModels ⊆ M) :
    HasStarIn M p (Prod.fst '' dirsAt S p) := by
  rcases h.shape_of_dir hne with hr | ⟨-, δ, δ', f, f', hne', hd⟩ |
      ⟨-, δ, δ', δ'', hd, hne₁, hne₂, hne₃⟩
  · obtain ⟨-, -, δ, hd, -⟩ := id hr
    rw [hd, image_singleton]
    obtain ⟨φ, κ, hc⟩ := exists_isStarChart_half p
      (h.dir_ne (p := p) (d := (δ, false)) (by simp [hd]))
    obtain ⟨C, m, hm, hC, hG⟩ := hasModelGerm_of_halfDisc hasGerm_sheet_half
    exact ⟨φ, κ, _, hc, C, m, hrim hr hm, hC, hG⟩
  · have h1 : (δ, f) ∈ dirsAt S p := by simp [hd]
    have h2 : (δ', f') ∈ dirsAt S p := by simp [hd]
    rw [hd, image_pair]
    obtain ⟨φ, κ, hc, -⟩ := exists_isStarChart_line p (h.dir_ne h1) (h.dir_ne h2)
      (h.notSameRay rfl h1 h2 (Or.inr (by simp [hne'])))
    exact ⟨φ, κ, _, hc, hasGermIn_of_disc hM hasGerm_sheet_line⟩
  · have h1 : (δ, true) ∈ dirsAt S p := by simp [hd]
    have h2 : (δ', true) ∈ dirsAt S p := by simp [hd]
    have h3 : (δ'', true) ∈ dirsAt S p := by simp [hd]
    rw [hd, image_insert_eq, image_pair]
    obtain ⟨φ, κ, hc⟩ := exists_isStarChart_triple p (h.dir_ne h1) (h.dir_ne h2) (h.dir_ne h3)
      (h.notSameRay rfl h1 h2 (Or.inr (by simp [hne₁])))
      (h.notSameRay rfl h1 h3 (Or.inr (by simp [hne₂])))
      (h.notSameRay rfl h2 h3 (Or.inr (by simp [hne₃])))
    exact ⟨φ, κ, _, hc, hasGermIn_of_tripleLine hM hasGerm_sheet_triple⟩

/-- The stars of the diagram have normal forms. -/
theorem IsDiagram.hasModelStar (h : IsDiagram σ ρ S) (hne : (dirsAt S p).Nonempty) :
    HasModelStar p (Prod.fst '' dirsAt S p) :=
  h.hasStarIn hne closedModels_subset fun _ => Subset.rfl

/-- Between the levels of the collars, the directions that go on. -/
theorem IsDiagram.hasModelStar_high (h : IsDiagram σ ρ S) {d : ((ℝ × ℝ) × ℝ) × Bool}
    (hd : d ∈ dirsAt S p) {s : ℝ} (hs : s < edgeTop d.2) :
    HasModelStar p (Prod.fst '' {a ∈ dirsAt S p | s < edgeTop a.2}) := by
  by_cases hall : ∀ a ∈ dirsAt S p, s < edgeTop a.2
  · rw [sep_eq_self_iff_mem_true.2 hall]
    exact h.hasModelStar ⟨d, hd⟩
  · push Not at hall
    obtain ⟨a, ha, hsa⟩ := hall
    have hone : {a ∈ dirsAt S p | s < edgeTop a.2} = {d} := by
      refine Subset.antisymm (fun b ⟨hb, hsb⟩ => ?_) (singleton_subset_iff.2 ⟨hd, hs⟩)
      rcases h.shape_of_dir ⟨d, hd⟩ with ⟨-, -, δ, hS, -⟩ | ⟨-, δ, δ', f, f', -, hS⟩ |
          ⟨-, δ, δ', δ'', hS, -⟩
      · simp only [hS, mem_singleton_iff] at hd hb
        simp [hd, hb]
      · simp only [hS, mem_insert_iff, mem_singleton_iff] at hd hb ha ⊢
        rcases hd with rfl | rfl <;> rcases hb with rfl | rfl <;>
          rcases ha with rfl | rfl <;> first
            | rfl
            | exact absurd hsa (not_le.2 hs)
            | exact absurd hsa (not_le.2 hsb)
      · simp only [hS, mem_insert_iff, mem_singleton_iff] at hd ha
        have e1 : d.2 = true := by rcases hd with rfl | rfl | rfl <;> rfl
        have e2 : a.2 = true := by rcases ha with rfl | rfl | rfl <;> rfl
        rw [e1] at hs
        rw [e2] at hsa
        exact absurd hsa (not_le.2 hs)
    rw [hone, image_singleton]
    obtain ⟨φ, κ, hc⟩ := exists_isStarChart_half p (h.dir_ne hd)
    exact ⟨φ, κ, _, hc, hasModelGerm_of_halfDisc hasGerm_sheet_half⟩

/-- The chart over a star, at a point of its collar. -/
theorem IsStarChart.graphChart_collar {D : Set ((ℝ × ℝ) × ℝ)} {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)}
    {κ : ℝ × ℝ → ℝ} {G : Set (ℝ × ℝ)} (hc : IsStarChart p D φ κ G) (hp : p.1 = planePos x)
    (hx2 : x 2 = p.2) (y : Fin 4 → ℝ) :
    (planePos y, y 2) ∈ star p D ↔ graphChart x φ κ y ∈ sheet G := by
  rw [hc.mem_iff, graphChart_apply, ← hp, hx2]
  simp only [sheet, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩

/-- Above the rectangle the shadow consists of the collars over the star at one point. -/
theorem IsDiagram.exists_collar_point (h : IsDiagram σ ρ S) (hx3 : 0 < x 3)
    (hx : x ∈ diagramSpace σ ρ S) :
    ∃ p : (ℝ × ℝ) × ℝ, p.1 = planePos x ∧ x 2 = p.2 ∧ (∃ d ∈ dirsAt S p, x 3 ≤ edgeTop d.2) ∧
      ∀ᶠ y in 𝓝 x, y ∈ diagramSpace σ ρ S ↔
        ∃ a ∈ dirsAt S p, (planePos y, y 2) ∈ star p {a.1} ∧ y 3 ≤ edgeTop a.2 := by
  obtain ⟨p, hp, d, hd, k, hk, hk'⟩ :=
    ((h.eventually_mem_space_iff x).self_of_nhds.1 hx).resolve_left
    fun hpl => hx3.ne' hpl.2.2.2
  rw [← hp] at hk
  obtain rfl := eq_of_mem_star (h.dir_ne hd) hk
  obtain ⟨hx2, -, htop⟩ := hk'.resolve_left fun hw => hx3.ne' hw.1
  refine ⟨p, hp, hx2, ⟨d, hd, htop⟩, ?_⟩
  filter_upwards [h.eventually_mem_iff_piecesAt hp ⟨d, hd⟩ fun p' hp' hd' _ =>
      h.eventually_notMem_collar hp' hx3 fun e => hd' (Prod.ext (hp'.trans hp.symm)
        (e.trans hx2)),
    (continuous_apply 3).continuousAt.eventually (lt_mem_nhds hx3)] with y hy h3
  rw [hy, or_iff_right fun hpl => h3.ne' hpl.2.2.2]
  refine exists_congr fun a => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨k, hk, ⟨h0, -⟩ | ⟨hk2, -, hk3⟩⟩
    · exact absurd h0 h3.ne'
    · exact ⟨hk2 ▸ hk, hk3⟩
  · rintro ⟨hk, hk3⟩
    exact ⟨y 2, hk, Or.inr ⟨rfl, h3.le, hk3⟩⟩

/-- The germ on collars none of which ends at the level of the point. -/
theorem hasGermIn_collar_of_ne (hp : p.1 = planePos x) (hx2 : x 2 = p.2)
    (hiff : ∀ᶠ y in 𝓝 x, y ∈ diagramSpace σ ρ S ↔
      ∃ a ∈ dirsAt S p, (planePos y, y 2) ∈ star p {a.1} ∧ y 3 ≤ edgeTop a.2)
    (hlev : ∀ a ∈ dirsAt S p, x 3 ≠ edgeTop a.2) {M : Set (Set (Fin 3 → ℝ))}
    (hstar : HasStarIn M p (Prod.fst '' {a ∈ dirsAt S p | x 3 < edgeTop a.2})) :
    HasGermIn M (diagramSpace σ ρ S) x := by
  obtain ⟨φ, κ, G, hc, hG⟩ := hstar
  refine HasGermIn.comap (isPLAut_graphChart x hc.isPlaneAut hc.height_pa)
    (by rwa [graphChart_self x hc.isPlaneAut hc.height_zero]) ?_
  have hlev' : ∀ᶠ y in 𝓝 x, ∀ a ∈ dirsAt S p, (y 3 ≤ edgeTop a.2 ↔ x 3 < edgeTop a.2) := by
    refine (finite_dirsAt S p).eventually_all.2 fun a ha => ?_
    rcases (hlev a ha).lt_or_gt with hlt | hlt
    · filter_upwards [(continuous_apply 3).continuousAt.eventually (gt_mem_nhds hlt)]
        with y hy using iff_of_true hy.le hlt
    · filter_upwards [(continuous_apply 3).continuousAt.eventually (lt_mem_nhds hlt)]
        with y hy using iff_of_false (not_le.2 hy) hlt.not_gt
  filter_upwards [hiff, hlev'] with y hy hy'
  rw [hy, ← hc.graphChart_collar hp hx2, mem_star_iff (D := Prod.fst '' _)]
  constructor
  · rintro ⟨a, ha, hm, h3⟩
    exact ⟨_, ⟨a, ⟨ha, (hy' a ha).1 h3⟩, rfl⟩, hm⟩
  · rintro ⟨_, ⟨a, ⟨ha, h3⟩, rfl⟩, hm⟩
    exact ⟨a, ha, hm, (hy' a ha).2 h3⟩

/-- The germs on the collars above the rectangle. -/
theorem IsDiagram.hasModelGerm_collar (h : IsDiagram σ ρ S) (hx3 : 0 < x 3) (hx31 : x 3 < 1)
    (hx : x ∈ diagramSpace σ ρ S) : HasModelGerm (diagramSpace σ ρ S) x := by
  obtain ⟨p, hp, hx2, ⟨d, hd, htop⟩, hiff⟩ := h.exists_collar_point hx3 hx
  by_cases hlev : ∀ a ∈ dirsAt S p, x 3 ≠ edgeTop a.2
  · exact hasGermIn_collar_of_ne hp hx2 hiff hlev
      (h.hasModelStar_high hd (htop.lt_of_ne (hlev d hd)))
  push Not at hlev
  obtain ⟨a, ha, hxa⟩ := hlev
  have hx : x 3 = 1 / 2 := by
    rcases a with ⟨_, _ | _⟩
    · simpa [edgeTop] using hxa
    · exact absurd (by simpa [edgeTop] using hxa) hx31.ne
  have hy1 : ∀ᶠ y in 𝓝 x, y 3 < 1 :=
    (continuous_apply 3).continuousAt.eventually (gt_mem_nhds hx31)
  rcases h.shape_of_dir ⟨d, hd⟩ with ⟨-, -, δ, hS, -⟩ | ⟨-, δ, δ', f, f', hne, hS⟩ |
      ⟨-, δ, δ', δ'', hS, -⟩
  · obtain ⟨φ, κ, hc⟩ := exists_isStarChart_half p
      (h.dir_ne (p := p) (d := (δ, false)) (by simp [hS]))
    refine hasModelGerm_of_halfDisc (HasGerm.comap (isPLAut_graphChart x hc.isPlaneAut hc.height_pa)
      (by rw [graphChart_self x hc.isPlaneAut hc.height_zero]; exact hasGerm_quarter) ?_)
    filter_upwards [hiff] with y hy
    rw [hy, hS]
    simp only [mem_singleton_iff, exists_eq_left, hc.graphChart_collar hp hx2, edgeTop,
      Bool.false_eq_true, if_false]
    simp [sheet, halfGraph, graphChart_apply, hx]
    grind
  · have hd1 : (δ, f) ∈ dirsAt S p := by simp [hS]
    have hd2 : (δ', f') ∈ dirsAt S p := by simp [hS]
    clear hd htop
    -- the low direction first
    wlog hf : f = false generalizing δ δ' f f'
    · refine this δ' δ f' f hne.symm (by rw [hS, pair_comm]) hd2 hd1 ?_
      simp only [hS, mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · rw [Bool.eq_true_of_not_eq_false hf] at hxa
        exact absurd (by simpa [edgeTop] using hxa) hx31.ne
      · rw [hx] at hxa
        cases f'
        · rfl
        · norm_num [edgeTop] at hxa
    subst hf
    obtain ⟨φ, κ, hc, hφ1, r, hr, hφ2⟩ := exists_isStarChart_line p (h.dir_ne hd1) (h.dir_ne hd2)
      (h.notSameRay rfl hd1 hd2 (Or.inr (by simp [hne])))
    have he := isPLAut_graphChart x hc.isPlaneAut hc.height_pa
    have he0 := graphChart_self x hc.isPlaneAut hc.height_zero
    rcases Bool.eq_false_or_eq_true f' with hf' | hf'
    · subst hf'
      refine hasModelGerm_of_halfDisc
        (HasGerm.comap he (by rw [he0]; exact hasGerm_notch) ?_)
      filter_upwards [hiff, hy1] with y hy h1
      have hstar : (planePos y, y 2) ∈ star p {δ, δ'} ↔
          (planePos y, y 2) ∈ star p {δ} ∨ (planePos y, y 2) ∈ star p {δ'} := by
        rw [insert_eq, star_union, mem_union]
      -- which half line, by the sign of the first coordinate
      have hside : ∀ {v : (ℝ × ℝ) × ℝ} {u : ℝ}, φ v.1 = (u, 0) → (planePos y, y 2) ∈ star p {v} →
          ∃ t : ℝ, 0 ≤ t ∧ (φ (planePos y - p.1)).1 = t * u := by
        rintro v u hv ⟨_, rfl, t, ht, he⟩
        refine ⟨t, ht, ?_⟩
        rw [show planePos y - p.1 = t • _ from sub_eq_iff_eq_add'.2 (congrArg Prod.fst he).symm,
          hc.isPlaneAut.map_smul t ht, hv]
        simp
      have key : ((planePos y, y 2) ∈ star p {δ} ∧ y 3 ≤ 1 / 2 ∨
          (planePos y, y 2) ∈ star p {δ'}) ↔ (planePos y, y 2) ∈ star p {δ, δ'} ∧
            ((φ (planePos y - p.1)).1 ≤ 0 ∨ y 3 ≤ 1 / 2) := by
        rw [hstar]
        constructor
        · rintro (⟨hm, h2⟩ | hm)
          · exact ⟨Or.inl hm, Or.inr h2⟩
          · obtain ⟨t, ht, e⟩ := hside hφ2 hm
            exact ⟨Or.inr hm, Or.inl (by rw [e]; nlinarith)⟩
        · rintro ⟨hm | hm, h2⟩
          · rcases h2 with h2 | h2
            · obtain ⟨_, rfl, t, ht, he⟩ := id hm
              obtain ⟨t', ht', e⟩ := hside hφ1 hm
              rw [show planePos y - p.1 = t • _ from
                sub_eq_iff_eq_add'.2 (congrArg Prod.fst he).symm,
                hc.isPlaneAut.map_smul t ht, hφ1] at h2
              have ht0 : t = 0 := le_antisymm (by simpa using h2) ht
              exact Or.inr ⟨δ', rfl, 0, le_rfl, by simpa [ht0] using he⟩
            · exact Or.inl ⟨hm, h2⟩
          · exact Or.inr hm
      rw [hy, hS]
      simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, edgeTop,
        Bool.false_eq_true, if_false, if_true, h1.le, and_true]
      rw [key, hc.graphChart_collar hp hx2]
      simp [sheet, lineGraph, graphChart_apply, ← hp, hx]
      grind
    · subst hf'
      refine hasModelGerm_of_halfDisc
        (HasGerm.comap he (by rw [he0]; exact hasGerm_cutSheet) ?_)
      filter_upwards [hiff] with y hy
      rw [hy, hS]
      simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, edgeTop,
        Bool.false_eq_true, if_false, ← or_and_right, ← mem_union, ← star_union, ← insert_eq,
        hc.graphChart_collar hp hx2]
      simp [sheet, lineGraph, graphChart_apply, hx]
      grind
  · exfalso
    simp only [hS, mem_insert_iff, mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> exact hx31.ne (by simpa [edgeTop] using hxa)

/-- The germs on the walls and at their upper corners. -/
theorem IsDiagram.hasGermIn_wall (h : IsDiagram σ ρ S) (hx3 : x 3 = 0) (hx2 : x 2 ≠ 0)
    (hx : x ∈ diagramSpace σ ρ S) {M : Set (Set (Fin 3 → ℝ))} (hM : closedModels ⊆ M)
    (hrim : ∀ q : (ℝ × ℝ) × ℝ, IsRimPoint σ ρ S q → shadowModels ⊆ M) :
    HasGermIn M (diagramSpace σ ρ S) x := by
  obtain ⟨p, hp, d, hd, k, hk, hk'⟩ :=
    ((h.eventually_mem_space_iff x).self_of_nhds.1 hx).resolve_left
    fun hpl => hx2 hpl.2.2.1
  rw [← hp] at hk
  obtain rfl := eq_of_mem_star (h.dir_ne hd) hk
  have hbet : IsBetweenZero p.2 (x 2) := by
    rcases hk' with ⟨-, hb⟩ | ⟨hk2, -⟩
    · exact hb
    · rcases le_total 0 p.2 with h0 | h0 <;> simp [IsBetweenZero, hk2, h0]
  have hsign : 0 < p.2 * x 2 := by
    rcases hbet with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases lt_or_gt_of_ne hx2 with c | c <;> nlinarith
  obtain ⟨φ, κ, G, hc, hG⟩ := h.hasStarIn ⟨d, hd⟩ hM (hrim p)
  set H : (Fin 4 → ℝ) → ℝ := fun y => p.2 + κ (φ (planePos y - p.1)) with hH
  have hHx : H x = p.2 := by simp [H, ← hp, hc.isPlaneAut.map_zero, hc.height_zero]
  have hiff : ∀ᶠ y in 𝓝 x, y ∈ diagramSpace σ ρ S ↔ φ (planePos y - p.1) ∈ G ∧
      ((y 3 = 0 ∧ IsBetweenZero (H y) (y 2)) ∨ (y 2 = H y ∧ 0 ≤ y 3)) := by
    filter_upwards [h.eventually_mem_iff_piecesAt hp ⟨d, hd⟩ fun p' hp' hd' hne' =>
        h.eventually_notMem_opposite hp' (by
          have := (h.double_point hne' ⟨d, hd⟩ (hp'.trans hp.symm) hd').1
          nlinarith [mul_neg_of_neg_of_pos this hsign, mul_self_nonneg p.2]),
      eventually_piecesAt_iff (S := S) hx3 p,
      (continuous_apply 2).continuousAt.eventually (isOpen_ne.mem_nhds hx2),
      (continuous_apply 3).continuousAt.eventually
        (gt_mem_nhds (show x 3 < 1 by linarith))] with y hy hy' h2 h3
    rw [hy, or_iff_right fun hpl => h2 hpl.2.2.1, hy', hc.mem_pieceOver_iff]
    simp [H, h3.le]
  obtain ⟨C, m, hm, hC, hG⟩ := hG
  by_cases htop : x 2 = p.2
  · have he := isPLAut_graphChart x hc.isPlaneAut hc.height_pa
    have he0 := graphChart_self x hc.isPlaneAut hc.height_zero
    have hY : ∀ y, graphChart x φ κ y 2 = y 2 - H y ∧ graphChart x φ κ y 3 = y 3 := fun y => by
      simp [graphChart_apply, H, ← hp, htop, hx3, sub_sub]
    rcases lt_or_gt_of_ne hx2 with hneg | hpos
    · refine ⟨C, m, hm, hC, HasGerm.comap he (by rw [he0]; exact hG.cornerUp) ?_⟩
      filter_upwards [hiff, (continuous_apply 2).continuousAt.eventually (gt_mem_nhds hneg),
        hc.continuous_height.continuousAt.eventually
          (gt_mem_nhds (show H x < 0 by rw [hHx, ← htop]; exact hneg))] with y hy a b
      rw [hy]
      simp only [(hY y).1, (hY y).2, IsBetweenZero]
      simp only [graphChart_apply, ← hp, Matrix.cons_val_zero, Matrix.cons_val_one]
      change H y < 0 at b
      refine and_congr_right fun _ => or_congr (and_congr_right fun _ =>
        ⟨fun c => ?_, fun c => Or.inr ⟨by linarith, a.le⟩⟩) (and_congr_left' sub_eq_zero.symm)
      rcases c with ⟨c₁, -⟩ | ⟨c₁, -⟩ <;> linarith
    · refine ⟨C, m, hm, hC, HasGerm.comap he (by rw [he0]; exact hG.corner) ?_⟩
      filter_upwards [hiff, (continuous_apply 2).continuousAt.eventually (lt_mem_nhds hpos),
        hc.continuous_height.continuousAt.eventually
          (lt_mem_nhds (show 0 < H x by rw [hHx, ← htop]; exact hpos))] with y hy a b
      rw [hy]
      simp only [(hY y).1, (hY y).2, IsBetweenZero]
      simp only [graphChart_apply, ← hp, Matrix.cons_val_zero, Matrix.cons_val_one]
      change 0 < H y at b
      refine and_congr_right fun _ => or_congr (and_congr_right fun _ =>
        ⟨fun c => ?_, fun c => Or.inl ⟨a.le, by linarith⟩⟩) (and_congr_left' sub_eq_zero.symm)
      rcases c with ⟨-, c₂⟩ | ⟨-, c₂⟩ <;> linarith
  · have h0 : IsPiecewiseAffineOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
      isPiecewiseAffineOn_const 0 _
    refine ⟨C, m, hm, hC, HasGerm.comap (isPLAut_graphChart x hc.isPlaneAut h0)
      (by rw [graphChart_self x hc.isPlaneAut (κ := fun _ => 0) rfl]; exact hG.wall) ?_⟩
    have hd : ∀ᶠ y in 𝓝 x, IsBetweenZero (H y) (y 2) ∧ y 2 ≠ H y := by
      have hcd : Continuous fun y => (H y, y 2) := hc.continuous_height.prodMk (continuous_apply 2)
      have hopen : IsOpen {a : ℝ × ℝ | (0 < a.2 ∧ a.2 < a.1) ∨ (a.1 < a.2 ∧ a.2 < 0)} :=
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_fst)).union
          ((isOpen_lt continuous_fst continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const))
      filter_upwards [hcd.continuousAt.eventually (hopen.mem_nhds (x := (H x, x 2)) (by
        rw [hHx]
        rcases hbet with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨a.lt_of_ne (Ne.symm hx2), b.lt_of_ne htop⟩
        · exact Or.inr ⟨a.lt_of_ne (Ne.symm htop), b.lt_of_ne hx2⟩))] with y hy
      rcases hy with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨Or.inl ⟨a.le, b.le⟩, b.ne⟩
      · exact ⟨Or.inr ⟨a.le, b.le⟩, a.ne'⟩
    filter_upwards [hiff, hd] with y hy hy'
    rw [hy]
    simp [graphChart_apply, ← hp, hx3, hy'.1, hy'.2]

/-- The germs on the walls and at their upper corners, of the five models. -/
theorem IsDiagram.hasModelGerm_wall (h : IsDiagram σ ρ S) (hx3 : x 3 = 0) (hx2 : x 2 ≠ 0)
    (hx : x ∈ diagramSpace σ ρ S) : HasModelGerm (diagramSpace σ ρ S) x :=
  h.hasGermIn_wall hx3 hx2 hx closedModels_subset fun _ _ => Subset.rfl

/-- Near a point of the rectangle over a strand of height not zero, in coordinates `φ` centred
there, the shadow is the part of the rectangle with a wing in the direction of `s`. -/
theorem IsDiagram.eventually_mem_iff_wing (h : IsDiagram σ ρ S) (hx2 : x 2 = 0) (hx3 : x 3 = 0)
    (hp : p.1 = planePos x) (hne : (dirsAt S p).Nonempty)
    (huniq : ∀ p' : (ℝ × ℝ) × ℝ, p'.1 = planePos x → (dirsAt S p').Nonempty → p' = p)
    {s : ℝ} (hs : 0 < s * p.2) {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ} {G : Set (ℝ × ℝ)}
    (hc : IsStarChart p (Prod.fst '' dirsAt S p) φ κ G) :
    ∀ᶠ y in 𝓝 x, y ∈ diagramSpace σ ρ S ↔
      y ∈ plate σ ρ ∨ (y 3 = 0 ∧ φ (planePos y - p.1) ∈ G ∧ 0 ≤ s * y 2) := by
  have hcH := hc.continuous_height
  have hHx : p.2 + κ (φ (planePos x - p.1)) = p.2 := by
    simp [← hp, hc.isPlaneAut.map_zero, hc.height_zero]
  have hev : ∀ᶠ y in 𝓝 x, s * y 2 < s * (p.2 + κ (φ (planePos y - p.1))) :=
    ((continuous_const.mul (continuous_apply 2)).continuousAt.eventually_lt
      (continuous_const.mul hcH).continuousAt (by simpa [Pi.mul_apply, hHx, hx2] using hs))
  have hevH : ∀ᶠ y in 𝓝 x, 0 < s * (p.2 + κ (φ (planePos y - p.1))) :=
    (continuous_const.mul hcH).continuousAt.eventually
      (lt_mem_nhds (by simpa [Pi.mul_apply, hHx] using hs))
  filter_upwards [h.eventually_mem_iff_piecesAt hp hne fun p' hp' hd' hne' =>
      absurd (huniq p' hp' hne') hd', eventually_piecesAt_iff (S := S) hx3 p, hev, hevH]
    with y hy hy' hlt hpos
  rw [hy, hy', hc.mem_pieceOver_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨hG, ⟨h3, hb⟩ | ⟨e, -⟩⟩
    · refine ⟨h3, hG, ?_⟩
      rcases lt_trichotomy s 0 with c | rfl | c
      · rcases hb with ⟨a, b⟩ | ⟨a, b⟩
        · nlinarith
        · nlinarith
      · simp
      · rcases hb with ⟨a, b⟩ | ⟨a, b⟩
        · nlinarith
        · nlinarith
    · exact absurd hlt (by rw [e]; exact lt_irrefl _)
  · rintro ⟨h3, hG, hsy⟩
    refine ⟨hG, Or.inl ⟨h3, ?_⟩⟩
    rcases lt_trichotomy s 0 with c | rfl | c
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · simp at hpos
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩

/-- The germ where a strand crosses the plane. -/
theorem IsDiagram.hasGerm_zero (h : IsDiagram σ ρ S) (hx2 : x 2 = 0) (hx3 : x 3 = 0)
    (hp : p.1 = planePos x) (hne : (dirsAt S p).Nonempty) (hp0 : p.2 = 0)
    (hplate : ∀ᶠ y in 𝓝 x, y ∈ plate σ ρ ↔ y 2 = 0 ∧ y 3 = 0) :
    HasGerm (diagramSpace σ ρ S) x tripleLineCone := by
  obtain ⟨d₀, e, he, -, hpe, -⟩ := id hne
  obtain ⟨δ, δ', f, r, hr, rfl, hS⟩ := ((h.shape he hpe).2 hp0).2
  have hd1 : (δ, f) ∈ dirsAt S p := by simp [hS]
  have hd10 := h.dir_ne hd1
  have hk : δ.2 ≠ 0 := by
    obtain ⟨e', he', -, -, hδ, -⟩ := hd1
    rcases hδ with hδ | hδ <;> simp only at hδ <;> rw [hδ] <;> simp [hp0]
    exacts [(h.height_ne e' he').1, (h.height_ne e' he').2]
  have hdet : δ.1.1 * δ.1.1 - δ.1.2 * -δ.1.2 ≠ 0 := by
    intro h0
    refine hd10 (Prod.ext ?_ ?_) <;> simp <;> nlinarith [sq_nonneg δ.1.1, sq_nonneg δ.1.2]
  set φ := planeBasis δ.1 (-δ.1.2, δ.1.1) hdet
  have hφ : IsPlaneAut φ := isPlaneAut_planeBasis _ _ hdet
  have h1 : φ δ.1 = (1, 0) := (planeBasis_apply_self _ _ hdet).1
  have h2 : φ (-r • δ).1 = (-r, 0) := by
    rw [Prod.smul_fst, planeBasis_smul, h1]
    simp
  have hstar : ∀ (u : ℝ × ℝ) (k : ℝ), (u, k) ∈ star p {δ, -r • δ} ↔
      (φ (u - p.1)).2 = 0 ∧ k = δ.2 * (φ (u - p.1)).1 := by
    intro u k
    rw [insert_eq, star_union, mem_union,
      mem_star_singleton_iff hφ h1 (κ := fun w => δ.2 * w.1) (fun t _ => by simp; ring),
      mem_star_singleton_iff hφ h2 (κ := fun w => δ.2 * w.1) (fun t _ => by simp; ring),
      ← or_and_right]
    simp only [hp0, zero_add]
    refine and_congr_left' ?_
    obtain ⟨a, b⟩ := φ (u - p.1)
    simp only [ray, mem_ofPred_eq, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq]
    constructor
    · rintro (⟨t, -, -, rfl⟩ | ⟨t, -, -, rfl⟩) <;> rfl
    · rintro rfl
      rcases le_total 0 a with ha | ha
      · exact Or.inl ⟨a, ha, by ring, rfl⟩
      · exact Or.inr ⟨-a / r, div_nonneg (by linarith) hr.le, by field_simp, rfl⟩
  refine HasGerm.comap (isPLAut_graphChart x hφ
    (isPiecewiseAffineOn_const 0 _)) (by
      rw [graphChart_self x hφ (κ := fun _ => 0) rfl]
      exact hasGerm_switch hk) ?_
  filter_upwards [h.eventually_mem_iff_piecesAt hp hne fun p' hp' hd' hne' => by
      have := (h.double_point hne hne' (hp.trans hp'.symm) hd'.symm).1
      simp [hp0] at this,
    eventually_piecesAt_iff (S := S) hx3 p, hplate,
    (continuous_apply 3).continuousAt.eventually (gt_mem_nhds (show x 3 < 1 by linarith))]
    with y hy hy' hpl h31
  rw [hy, hpl, hy', hS, image_pair]
  simp only [pieceOver, mem_ofPred_eq, hstar, and_assoc, exists_and_left, exists_eq_left]
  simp [graphChart_apply, ← hp, hx2, hx3, IsBetweenZero, h31.le]

/-- Near a crossing the shadow is the rectangle with a wing upwards on one line and one downwards
on the other. -/
theorem IsDiagram.eventually_mem_iff_crossing (h : IsDiagram σ ρ S) (hx2 : x 2 = 0)
    (hx3 : x 3 = 0) (hp : p.1 = planePos x) (hp' : p'.1 = planePos x) (hpos : 0 < p.2)
    (hneg : p'.2 < 0)
    (honly : ∀ q : (ℝ × ℝ) × ℝ, (dirsAt S q).Nonempty → q.1 = p.1 → q = p ∨ q = p')
    {φ ψ : (ℝ × ℝ) ≃ (ℝ × ℝ)} {κ κ' : ℝ × ℝ → ℝ}
    (hc : IsStarChart p (Prod.fst '' dirsAt S p) φ κ lineGraph)
    (hc' : IsStarChart p' (Prod.fst '' dirsAt S p') ψ κ' lineGraph)
    (hswap : ∀ q, ψ q = (φ q).swap) :
    ∀ᶠ y in 𝓝 x, y ∈ diagramSpace σ ρ S ↔ y ∈ plate σ ρ ∨ (y 3 = 0 ∧
      (((φ (planePos y - p.1)).2 = 0 ∧ 0 ≤ y 2) ∨
        ((φ (planePos y - p.1)).1 = 0 ∧ y 2 ≤ 0))) := by
  have hHp : Tendsto (fun y : Fin 4 → ℝ => p.2 + κ (φ (planePos y - p.1)) - y 2) (𝓝 x) (𝓝 p.2) :=
    (hc.continuous_height.sub (continuous_apply 2)).tendsto' _ _ (by
      simp [← hp, hc.isPlaneAut.map_zero, hc.height_zero, hx2])
  have hHn : Tendsto (fun y : Fin 4 → ℝ => p'.2 + κ' (ψ (planePos y - p'.1)) - y 2) (𝓝 x)
      (𝓝 p'.2) := (hc'.continuous_height.sub (continuous_apply 2)).tendsto' _ _ (by
      simp [← hp', hc'.isPlaneAut.map_zero, hc'.height_zero, hx2])
  filter_upwards [h.eventually_mem_space_iff x, eventually_piecesAt_iff (S := S) hx3 p,
    eventually_piecesAt_iff (S := S) hx3 p', hHp.eventually (lt_mem_nhds hpos),
    hHn.eventually (gt_mem_nhds hneg)]
    with y hy hy1 hy2 b1 b2
  have hpieces : (∃ q : (ℝ × ℝ) × ℝ, q.1 = planePos x ∧ y ∈ piecesAt S q) ↔
      y ∈ piecesAt S p ∨ y ∈ piecesAt S p' := by
    constructor
    · rintro ⟨q, hq, hm⟩
      obtain ⟨d, hd, -⟩ := id hm
      rcases honly q ⟨d, hd⟩ (hq.trans hp.symm) with rfl | rfl
      exacts [Or.inl hm, Or.inr hm]
    · rintro (hm | hm)
      exacts [⟨p, hp, hm⟩, ⟨p', hp', hm⟩]
  rw [hy]
  change (_ ∨ ∃ q : (ℝ × ℝ) × ℝ, q.1 = planePos x ∧ y ∈ piecesAt S q) ↔ _
  rw [hpieces, hy1, hy2, hc.mem_pieceOver_iff, hc'.mem_pieceOver_iff]
  rw [piece_iff_of_lt (by linarith), piece_iff_of_gt (by linarith)]
  simp only [hp'.trans hp.symm, lineGraph, hswap, mem_ofPred_eq, Prod.snd_swap]
  tauto

/-- The germ at a crossing. -/
theorem IsDiagram.hasGerm_crossingPoint (h : IsDiagram σ ρ S) (hx2 : x 2 = 0) (hx3 : x 3 = 0)
    (hp : p.1 = planePos x) (hp' : p'.1 = planePos x) (hne : (dirsAt S p).Nonempty)
    (hne' : (dirsAt S p').Nonempty) (hpos : 0 < p.2) (hneg : p'.2 < 0)
    (hplate : ∀ᶠ y in 𝓝 x, y ∈ plate σ ρ ↔ y 2 = 0 ∧ y 3 = 0) :
    HasGerm (diagramSpace σ ρ S) x vertexConeCone := by
  have hdiff : p ≠ p' := fun e => by subst e; linarith
  obtain ⟨-, ⟨δ, δ', f, f', r, hr, hδ', hS⟩, honly⟩ :=
    h.double_point hne hne' (hp.trans hp'.symm) hdiff
  obtain ⟨-, ⟨η, η', g, g', s, hs, hη', hS'⟩, -⟩ :=
    h.double_point hne' hne (hp'.trans hp.symm) hdiff.symm
  have hd1 : (δ, f) ∈ dirsAt S p := by simp [hS]
  have hd2 : (δ', f') ∈ dirsAt S p := by simp [hS]
  have he1 : (η, g) ∈ dirsAt S p' := by simp [hS']
  have hdet : δ.1.1 * η.1.2 - δ.1.2 * η.1.1 ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ : ∃ t : ℝ, η.1 = t • δ.1 := by
      have hd := h.dir_ne hd1
      obtain ⟨⟨a, b⟩, c⟩ := δ
      obtain ⟨⟨a', b'⟩, c'⟩ := η
      simp only [ne_eq, Prod.mk_eq_zero, not_and] at hd
      simp only at h0 ⊢
      by_cases ha : a = 0
      · subst ha
        have hb := hd rfl
        refine ⟨b' / b, Prod.ext ?_ ?_⟩ <;> simp_all
      · refine ⟨a' / a, Prod.ext ?_ ?_⟩ <;> simp <;> field_simp
        linarith
    rcases lt_trichotomy t 0 with c | c | c
    · refine h.notSameRay (hp.trans hp'.symm) hd2 he1 (Or.inl hdiff) (-t / r)
        (div_pos (by linarith) hr) ?_
      rw [ht, hδ', smul_smul]
      field_simp
    · exact h.dir_ne he1 (by simp [ht, c])
    · exact h.notSameRay (hp.trans hp'.symm) hd1 he1 (Or.inl hdiff) t c ht
  have hdet' : η.1.1 * δ.1.2 - η.1.2 * δ.1.1 ≠ 0 := fun h0 => hdet (by linarith)
  obtain ⟨κ, hc⟩ := exists_isStarChart_axis p hr hδ' η.1 hdet
  obtain ⟨κ', hc'⟩ := exists_isStarChart_axis p' hs hη' δ.1 hdet'
  rw [← image_pair (f := Prod.fst) (a := (δ, f)) (b := (δ', f')), ← hS] at hc
  rw [← image_pair (f := Prod.fst) (a := (η, g)) (b := (η', g')), ← hS'] at hc'
  have hswap := planeBasis_comm δ.1 η.1 hdet hdet'
  set φ := planeBasis δ.1 η.1 hdet
  set ψ := planeBasis η.1 δ.1 hdet'
  have hφ : IsPlaneAut φ := hc.isPlaneAut
  refine HasGerm.comap (isPLAut_graphChart x hφ
    (isPiecewiseAffineOn_const 0 _)) (by
      rw [graphChart_self x hφ (κ := fun _ => 0) rfl]
      exact hasGerm_crossing)
    ?_
  filter_upwards [h.eventually_mem_iff_crossing hx2 hx3 hp hp' hpos hneg honly hc hc' hswap, hplate]
    with y hy hpl
  rw [hy, hpl]
  simp [graphChart_apply, ← hp, hx2, hx3]
  tauto

/-- The germs on the rectangle. -/
theorem IsDiagram.hasGermIn_base (h : IsDiagram σ ρ S) (hx2 : x 2 = 0) (hx3 : x 3 = 0)
    (hx : x ∈ diagramSpace σ ρ S) {M : Set (Set (Fin 3 → ℝ))} (hM : closedModels ⊆ M)
    (hedge : ¬ IsInside σ ρ (planePos x) → shadowModels ⊆ M) :
    HasGermIn M (diagramSpace σ ρ S) x := by
  by_cases hex : ∃ p : (ℝ × ℝ) × ℝ, p.1 = planePos x ∧ (dirsAt S p).Nonempty
  swap
  · have hiff : ∀ᶠ y in 𝓝 x, y ∈ diagramSpace σ ρ S ↔ y ∈ plate σ ρ := by
      filter_upwards [h.eventually_mem_space_iff x] with y hy
      rw [hy, or_iff_left_iff_imp]
      rintro ⟨p, hp, d, hd, -⟩
      exact absurd ⟨p, hp, d, hd⟩ hex
    by_cases hi : IsInside σ ρ (planePos x)
    · refine hasGermIn_of_disc hM (hasGerm_plane.of_translate ?_)
      filter_upwards [hiff, ((continuous_apply 0).abs.continuousAt (x := x)).eventually
        (gt_mem_nhds hi.1), ((continuous_apply 1).abs.continuousAt (x := x)).eventually
        (gt_mem_nhds hi.2)] with y hy h0 h1
      simp [hy, plate, h0.le, h1.le, hx2, hx3]
    obtain ⟨C, m, hm, hC, e, he, he0, hX⟩ :=
      hasModelGerm_plate h.σ_pos h.ρ_pos (hiff.self_of_nhds.1 hx)
    refine ⟨C, m, hedge hi hm, hC, e, he, he0, ?_⟩
    filter_upwards [hiff, hX] with y hy hy'
    rw [hy, hy']
  obtain ⟨p, hp, hne⟩ := hex
  have hint : IsInside σ ρ p.1 → ∀ᶠ y in 𝓝 x, y ∈ plate σ ρ ↔ y 2 = 0 ∧ y 3 = 0 := by
    rintro ⟨a, b⟩
    rw [hp] at a b
    filter_upwards [((continuous_apply 0).abs.continuousAt (x := x)).eventually (gt_mem_nhds a),
      ((continuous_apply 1).abs.continuousAt (x := x)).eventually (gt_mem_nhds b)] with y h0 h1
    simp [plate, h0.le, h1.le]
  by_cases hp0 : p.2 = 0
  · obtain ⟨d, e, he, -, hpe, -⟩ := id hne
    exact hasGermIn_of_tripleLine hM (h.hasGerm_zero hx2 hx3 hp hne hp0 (hint ((h.shape he hpe).2 hp0).1.1))
  by_cases hsnd : ∃ p' : (ℝ × ℝ) × ℝ, p'.1 = planePos x ∧ (dirsAt S p').Nonempty ∧ p' ≠ p
  · obtain ⟨p', hp', hne', hd⟩ := hsnd
    obtain ⟨hlt, ⟨δ, δ', f, f', r, hr, hδ', hS⟩, -⟩ :=
      h.double_point hne hne' (hp.trans hp'.symm) hd.symm
    have hin : IsInside σ ρ p.1 := by
      rcases h.shape_of_dir hne with ⟨-, -, η, hS', -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩
      · have e1 : (δ, f) = (η, false) := by
          have : (δ, f) ∈ dirsAt S p := by simp [hS]
          simpa [hS'] using this
        have e2 : (δ', f') = (η, false) := by
          have : (δ', f') ∈ dirsAt S p := by simp [hS]
          simpa [hS'] using this
        have h0 := h.dir_ne (p := p) (d := (η, false)) (by simp [hS'])
        simp only [Prod.mk.injEq] at e1 e2
        rw [e1.1, e2.1] at hδ'
        exact absurd (smul_left_injective ℝ h0 ((one_smul ℝ η.1).trans hδ')) (by linarith)
      · exact hi
      · exact hi
    rcases mul_neg_iff.1 hlt with ⟨a, b⟩ | ⟨a, b⟩
    · exact hasGermIn_of_vertexCone hM (h.hasGerm_crossingPoint hx2 hx3 hp hp' hne hne' a b (hint hin))
    · exact hasGermIn_of_vertexCone hM (h.hasGerm_crossingPoint hx2 hx3 hp' hp hne' hne b a (hint hin))
  have huniq : ∀ p' : (ℝ × ℝ) × ℝ, p'.1 = planePos x → (dirsAt S p').Nonempty → p' = p :=
    fun p' hp' hne' => by_contra fun hd => hsnd ⟨p', hp', hne', hd⟩
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, s ≠ 0 ∧ 0 < s * p.2 :=
    ⟨p.2, hp0, mul_self_pos.2 hp0⟩
  have hscale := isPLAut_scaleCoord 2 s hs0
  rcases h.shape_of_dir hne with ⟨hσ', hρ', δ, hS, hδ⟩ | ⟨hi, δ, δ', f, f', hne'', hS⟩ |
      ⟨hi, δ, δ', δ'', hS, hne₁, hne₂, hne₃⟩
  · have hdet : δ.1.1 * ((1 : ℝ), (0 : ℝ)).2 - δ.1.2 * ((1 : ℝ), (0 : ℝ)).1 ≠ 0 := by
      simpa using hδ.ne'
    set φ := planeBasis δ.1 (1, 0) hdet
    have hφ : IsPlaneAut φ := isPlaneAut_planeBasis _ _ hdet
    have h1 : φ δ.1 = (1, 0) := (planeBasis_apply_self _ _ hdet).1
    have hc : IsStarChart p (Prod.fst '' dirsAt S p) φ (fun u => δ.2 * u.1) halfGraph := by
      refine ⟨hφ, isPiecewiseAffineOn_const_mul _ isPiecewiseAffineOn_fst, by simp, fun q => ?_⟩
      rw [hS, image_singleton,
        mem_star_singleton_iff hφ h1 (κ := fun u => δ.2 * u.1) (fun t _ => by simp; ring),
        ray_one_zero]
    refine HasGermIn.mono (M := shadowModels) ?_ (hedge fun hi => by
      have e : (planePos x).2 = -ρ := hp ▸ hρ'
      have := hi.2
      rw [e, abs_neg, abs_of_pos h.ρ_pos] at this
      exact this.false)
    refine hasModelGerm_of_tripleLineEnd (HasGerm.comap
      ((isPLAut_graphChart x hφ (isPiecewiseAffineOn_const 0 _)).trans hscale)
      (Y := {y | y 3 = 0 ∧ 0 ≤ y 0 ∧ (y 2 = 0 ∨ (y 1 = 0 ∧ 0 ≤ y 2))}) ?_ ?_)
    · convert hasGerm_rim using 1
      simp [graphChart_self x hφ (κ := fun _ => 0) rfl]
    rw [hp] at hσ' hρ'
    filter_upwards [h.eventually_mem_iff_wing hx2 hx3 hp hne huniq hs hc,
      ((continuous_apply 0).abs.continuousAt (x := x)).eventually (gt_mem_nhds hσ'),
      (continuous_apply 1).continuousAt.eventually
        (gt_mem_nhds (show x 1 < ρ by linarith [h.ρ_pos, show x 1 = -ρ from hρ']))]
      with y hy h0 h1
    have e0 : (φ (planePos y - p.1)).1 = (y 1 + ρ) / δ.1.2 := by
      have e : p.1.2 = -ρ := (congrArg Prod.snd hp).trans hρ'
      simp [φ, planeBasis, planePos, e]
      field_simp
    rw [hy]
    simp [plate, graphChart_apply, ← hp, hx2, hx3, halfGraph, abs_le, h1.le, e0, hs0,
      div_nonneg_iff, hδ.le, not_le.2 hδ]
    grind
  · obtain ⟨φ, κ, hc, -⟩ := exists_isStarChart_line p
      (h.dir_ne (p := p) (d := (δ, f)) (by simp [hS]))
      (h.dir_ne (p := p) (d := (δ', f')) (by simp [hS]))
      (h.notSameRay (p := p) (p' := p) rfl (d := (δ, f)) (by simp [hS])
        (d' := (δ', f')) (by simp [hS])
        (Or.inr (by simp [hne''])))
    rw [← image_pair (f := Prod.fst) (a := (δ, f)) (b := (δ', f')), ← hS] at hc
    refine hasGermIn_of_tripleLine hM (HasGerm.comap
      ((isPLAut_graphChart x hc.isPlaneAut (isPiecewiseAffineOn_const 0 _)).trans hscale)
      (Y := {y | y 3 = 0 ∧ (y 2 = 0 ∨ (y 1 = 0 ∧ 0 ≤ y 2))}) ?_ ?_)
    · convert hasGerm_wing using 1
      simp [graphChart_self x hc.isPlaneAut (κ := fun _ => 0) rfl]
    filter_upwards [h.eventually_mem_iff_wing hx2 hx3 hp hne huniq hs hc, hint hi] with y hy hpl
    rw [hy, hpl]
    simp [graphChart_apply, ← hp, hx2, hx3, lineGraph, hs0]
    grind
  · have h1 : (δ, true) ∈ dirsAt S p := by simp [hS]
    have h2 : (δ', true) ∈ dirsAt S p := by simp [hS]
    have h3 : (δ'', true) ∈ dirsAt S p := by simp [hS]
    obtain ⟨φ, κ, hc⟩ := exists_isStarChart_triple p (h.dir_ne h1) (h.dir_ne h2) (h.dir_ne h3)
      (h.notSameRay rfl h1 h2 (Or.inr (by simp [hne₁])))
      (h.notSameRay rfl h1 h3 (Or.inr (by simp [hne₂])))
      (h.notSameRay rfl h2 h3 (Or.inr (by simp [hne₃])))
    have heq : Prod.fst '' dirsAt S p = {δ, δ', δ''} := by rw [hS, image_insert_eq, image_pair]
    rw [← heq] at hc
    refine hasGermIn_of_vertexCone hM (HasGerm.comap
      ((isPLAut_graphChart x hc.isPlaneAut (isPiecewiseAffineOn_const 0 _)).trans hscale)
      (Y := {y | y 3 = 0 ∧ (y 2 = 0 ∨ ((y 0, y 1) ∈ tripleGraph ∧ 0 ≤ y 2))}) ?_ ?_)
    · convert hasGerm_node using 1
      simp [graphChart_self x hc.isPlaneAut (κ := fun _ => 0) rfl]
    filter_upwards [h.eventually_mem_iff_wing hx2 hx3 hp hne huniq hs hc, hint hi] with y hy hpl
    rw [hy, hpl]
    simp [graphChart_apply, ← hp, hx2, hx3, hs0]
    grind

/-- The germs on the rectangle, of the five models. -/
theorem IsDiagram.hasModelGerm_base (h : IsDiagram σ ρ S) (hx2 : x 2 = 0) (hx3 : x 3 = 0)
    (hx : x ∈ diagramSpace σ ρ S) : HasModelGerm (diagramSpace σ ρ S) x :=
  h.hasGermIn_base hx2 hx3 hx closedModels_subset fun _ => Subset.rfl

/-- Below the top level the shadow of a diagram has model germs. -/
theorem IsDiagram.hasModelGerm (h : IsDiagram σ ρ S) (hx : x ∈ diagramSpace σ ρ S)
    (hx3 : x 3 < 1) : HasModelGerm (diagramSpace σ ρ S) x := by
  have h0 : 0 ≤ x 3 := by
    rcases mem_diagramSpace_iff.1 hx with hp | ⟨e, -, k, -, ⟨hk, -⟩ | ⟨-, hk, -⟩⟩
    exacts [hp.2.2.2.ge, hk.ge, hk]
  rcases h0.lt_or_eq with h3 | h3
  · exact h.hasModelGerm_collar h3 hx3 hx
  by_cases h2 : x 2 = 0
  · exact h.hasModelGerm_base h2 h3.symm hx
  · exact h.hasModelGerm_wall h3.symm h2 hx

end HandleCalculus.Shadow
