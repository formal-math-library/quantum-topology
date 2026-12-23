/-
Germs of the shadow of a diagram inside a loop.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopCells
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopGerms
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.DiagramCharts

/-!
# Germs of a shadow inside a loop

Below the top the shadow of a diagram inside a loop has a germ of a closed model at each point.
Off the plane and over the interior of the region it agrees with the shadow over the rectangle; on
the border the region is, in suitable coordinates, a half plane with one strand on its edge, or
three quarters of the plane with two crossing strands on the lines of the quarters.

* `HandleCalculus.Shadow.IsLoopDiagram.hasClosedGerm`: the germs.
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Ends
open Canon.Link (planeCross)

namespace HandleCalculus.Shadow

/-- The crease that opens the quadrant to a half plane. -/
def quadrantBend : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (p.1 - p.2, min p.1 p.2)
  invFun p := (p.2 + max p.1 0, p.2 + max (-1 * p.1) 0)
  left_inv p := by
    obtain ⟨a, b⟩ := p
    rcases le_total a b with h | h <;> simp [h]
  right_inv p := by
    obtain ⟨a, b⟩ := p
    rcases le_total a 0 with h | h <;> simp [h]

/-- The crease is a PL homeomorphism of the plane. -/
theorem isPlaneAut_quadrantBend : IsPlaneAut quadrantBend where
  toFun_pa := (isPiecewiseAffineOn_sub isPiecewiseAffineOn_fst isPiecewiseAffineOn_snd).prodMk
    (isPiecewiseAffineOn_fst.min isPiecewiseAffineOn_snd)
  invFun_pa :=
    (isPiecewiseAffineOn_add isPiecewiseAffineOn_snd
      (isPiecewiseAffineOn_fst.max (isPiecewiseAffineOn_const 0 _))).prodMk
    (isPiecewiseAffineOn_add isPiecewiseAffineOn_snd
      ((isPiecewiseAffineOn_const_mul (-1) isPiecewiseAffineOn_fst).max
        (isPiecewiseAffineOn_const 0 _)))
  map_smul t ht p := by
    simp only [quadrantBend, Equiv.coe_fn_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.smul_mk, mul_min_of_nonneg _ _ ht]
    ext <;> ring

/-- The map that stretches the two halves of the first axis by `a` and `b`. -/
def axisScale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun p := (a * max p.1 0 - b * max (-1 * p.1) 0, p.2)
  invFun p := (a⁻¹ * max p.1 0 - b⁻¹ * max (-1 * p.1) 0, p.2)
  left_inv p := by
    obtain ⟨x, y⟩ := p
    rcases le_total x 0 with h | h
    · have : b * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le h
      simp [h, this, hb.ne']
    · have : 0 ≤ a * x := mul_nonneg ha.le h
      simp [h, this, ha.ne']
  right_inv p := by
    obtain ⟨x, y⟩ := p
    rcases le_total x 0 with h | h
    · have : b⁻¹ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hb.le) h
      simp [h, this, hb.ne']
    · have : 0 ≤ a⁻¹ * x := mul_nonneg (inv_nonneg.2 ha.le) h
      simp [h, this, ha.ne']

/-- The stretch is a PL homeomorphism of the plane. -/
theorem isPlaneAut_axisScale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPlaneAut (axisScale ha hb) := by
  have key : ∀ k l : ℝ, IsPiecewiseAffineOn
      (fun p : ℝ × ℝ => (k * max p.1 0 - l * max (-1 * p.1) 0, p.2)) univ := fun k l =>
    (isPiecewiseAffineOn_sub
      (isPiecewiseAffineOn_const_mul k
        (isPiecewiseAffineOn_fst.max (isPiecewiseAffineOn_const 0 _)))
      (isPiecewiseAffineOn_const_mul l ((isPiecewiseAffineOn_const_mul (-1)
        isPiecewiseAffineOn_fst).max (isPiecewiseAffineOn_const 0 _)))).prodMk
      isPiecewiseAffineOn_snd
  refine ⟨key a b, key _ _, fun t ht p => ?_⟩
  simp only [axisScale, Equiv.coe_fn_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
  rw [show (-1 : ℝ) * (t * p.1) = t * (-1 * p.1) by ring, ← mul_zero t,
    ← mul_max_of_nonneg _ _ ht, ← mul_max_of_nonneg _ _ ht, mul_zero]
  ext <;> ring

variable {σ ρ : ℝ} {c : Fin 7 → ℝ × ℝ} {S : Finset ((((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ)) × Bool)}
  {x : Fin 4 → ℝ}

/-- All segments being high, none starts on the rim. -/
theorem IsLoopDiagram.not_isRimPoint (h : IsLoopDiagram σ ρ c S) (p : (ℝ × ℝ) × ℝ) :
    ¬ IsRimPoint σ ρ S p := by
  rintro ⟨-, -, δ, hS, -⟩
  obtain ⟨e, he, hf, -⟩ : (δ, false) ∈ dirsAt S p := hS ▸ rfl
  simp [h.high e he] at hf

/-- The region lies inside the rectangle. -/
theorem IsLoopDiagram.isInside (h : IsLoopDiagram σ ρ c S) {q : ℝ × ℝ} (hq : q ∈ loopRegion c) :
    IsInside σ ρ q :=
  ⟨(h.shape.abs_lt hq).1.trans_le h.le_σ, (h.shape.abs_lt hq).2.trans_le h.le_ρ⟩

/-- The shadow lies in that over the rectangle, and off the plane it is that. -/
theorem IsLoopDiagram.mem_iff_of_off (h : IsLoopDiagram σ ρ c S) (y : Fin 4 → ℝ) :
    (y ∈ loopSpace c S → y ∈ diagramSpace σ ρ S) ∧
      (y ∈ diagramSpace σ ρ S → y ∈ loopSpace c S ∨ (y 2 = 0 ∧ y 3 = 0)) := by
  rw [mem_loopSpace_iff, mem_diagramSpace_iff]
  refine ⟨Or.imp_left fun ⟨hy, h2, h3⟩ => ?_, ?_⟩
  · exact ⟨(h.isInside hy).1.le, (h.isInside hy).2.le, h2, h3⟩
  · rintro (⟨-, -, h2, h3⟩ | hy)
    exacts [Or.inr ⟨h2, h3⟩, Or.inl (Or.inr hy)]

/-- A point of the shadow on the plane lies over the region. -/
theorem IsLoopDiagram.mem_loopSpace_iff_of_plane (h : IsLoopDiagram σ ρ c S) {y : Fin 4 → ℝ}
    (h2 : y 2 = 0) (h3 : y 3 = 0) : y ∈ loopSpace c S ↔ planePos y ∈ loopRegion c := by
  rw [mem_loopSpace_iff]
  refine ⟨?_, fun hy => Or.inl ⟨hy, h2, h3⟩⟩
  rintro (hy | ⟨e, he, k, hk, -⟩)
  exacts [hy.1, h.segment_subset he (mem_planeSegment_iff.2 ⟨_, hk, rfl⟩)]

/-- The directions at a border point run along the loop. -/
theorem IsLoopDiagram.dir_mem_segment (h : IsLoopDiagram σ ρ c S) {p : (ℝ × ℝ) × ℝ}
    (hp : p.1 ∉ interior (loopRegion c)) {d : ((ℝ × ℝ) × ℝ) × Bool} (hd : d ∈ dirsAt S p) :
    ∃ k : Fin 6, k ≠ 0 ∧ p.1 ∈ segment ℝ (c k.castSucc) (c k.succ) ∧
      p.1 + d.1.1 ∈ segment ℝ (c k.castSucc) (c k.succ) := by
  obtain ⟨e, he, -, hpe, hd, -⟩ := hd
  have hq : p.1 ∈ segment ℝ e.1.1.1 e.1.2.1 := mem_planeSegment_iff.2 ⟨p, hpe, rfl⟩
  obtain ⟨k, hk, hsub⟩ := (h.cover e he).resolve_right fun hi => hp (hi hq)
  refine ⟨k, hk, hsub hq, ?_⟩
  rcases hd with hd | hd <;> rw [hd]
  · simpa using hsub (left_mem_segment ℝ _ _)
  · simpa using hsub (right_mem_segment ℝ _ _)

/-- A border point is under a strand. -/
theorem IsLoopDiagram.exists_strand (h : IsLoopDiagram σ ρ c S) {q : ℝ × ℝ}
    (hq : q ∈ loopRegion c) (hq' : q ∉ interior (loopRegion c)) :
    ∃ p : (ℝ × ℝ) × ℝ, p.1 = q ∧ (dirsAt S p).Nonempty := by
  obtain ⟨k, hk, hqk⟩ := h.shape.mem_segment_of_notMem_interior hq hq'
  obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 (h.border k hk hqk)
  obtain ⟨p, hp, rfl⟩ := mem_planeSegment_iff.1 hqe
  refine ⟨p, rfl, ?_⟩
  by_cases hd : e.1.1 - p = 0
  · refine ⟨(e.1.2 - p, e.2), e, he, rfl, hp, Or.inr rfl, fun h0 => ?_⟩
    exact h.diagram.fst_ne e he (by
      rw [sub_eq_zero.1 hd, sub_eq_zero.1 h0])
  · exact ⟨(e.1.1 - p, e.2), e, he, rfl, hp, Or.inl rfl, hd⟩

/-- The germ where, in coordinates of the plane, the region is a half plane and the loop runs on
its edge. -/
theorem IsLoopDiagram.hasClosedGerm_border (h : IsLoopDiagram σ ρ c S) (hx2 : x 2 = 0)
    (hx3 : x 3 = 0) (hq : planePos x ∈ loopRegion c) (hq' : planePos x ∉ interior (loopRegion c))
    {φ : (ℝ × ℝ) ≃ (ℝ × ℝ)} (hφ : IsPlaneAut φ)
    (hreg : ∀ᶠ r in 𝓝 (planePos x), r ∈ loopRegion c ↔ 0 ≤ (φ (r - planePos x)).2)
    (hline : ∀ k : Fin 6, k ≠ 0 → planePos x ∈ segment ℝ (c k.castSucc) (c k.succ) →
      ∀ r ∈ segment ℝ (c k.castSucc) (c k.succ), (φ (r - planePos x)).2 = 0) :
    HasGermIn closedModels (loopSpace c S) x := by
  have hD := h.diagram
  obtain ⟨p, hp, hne⟩ := h.exists_strand hq hq'
  -- the directions lie on the axis, no two on one side
  have haxis : ∀ p' : (ℝ × ℝ) × ℝ, p'.1 = planePos x → ∀ d ∈ dirsAt S p',
      (φ d.1.1).2 = 0 ∧ (φ d.1.1).1 ≠ 0 := by
    intro p' hp' d hd
    obtain ⟨k, hk, hk1, hk2⟩ := h.dir_mem_segment (hp'.symm ▸ hq') hd
    rw [hp'] at hk1 hk2
    have e := hline k hk hk1 _ hk2
    rw [add_sub_cancel_left] at e
    refine ⟨e, fun e1 => hD.dir_ne hd (φ.injective ?_)⟩
    rw [hφ.map_zero]
    exact Prod.ext e1 e
  have hsign : ∀ p₁ p₂ : (ℝ × ℝ) × ℝ, p₁.1 = planePos x → p₂.1 = planePos x →
      ∀ d₁ ∈ dirsAt S p₁, ∀ d₂ ∈ dirsAt S p₂, (p₁ ≠ p₂ ∨ d₁ ≠ d₂) →
        (φ d₁.1.1).1 * (φ d₂.1.1).1 < 0 := by
    intro p₁ p₂ e₁ e₂ d₁ hd₁ d₂ hd₂ hne'
    obtain ⟨a2, a1⟩ := haxis p₁ e₁ d₁ hd₁
    obtain ⟨b2, b1⟩ := haxis p₂ e₂ d₂ hd₂
    by_contra! hle
    have hpos := hle.lt_of_ne' (mul_ne_zero a1 b1)
    have ht : 0 < (φ d₂.1.1).1 / (φ d₁.1.1).1 := by
      rcases mul_pos_iff.1 hpos with ⟨u, v⟩ | ⟨u, v⟩
      exacts [div_pos v u, div_pos_of_neg_of_neg v u]
    refine hD.notSameRay (e₁.trans e₂.symm) hd₁ hd₂ hne' _ ht (φ.injective ?_)
    rw [hφ.map_smul _ ht.le]
    refine Prod.ext ?_ (by simp [a2, b2])
    simp [a1]
  have hthree : ∀ p₁ p₂ p₃ : (ℝ × ℝ) × ℝ, p₁.1 = planePos x → p₂.1 = planePos x →
      p₃.1 = planePos x → ∀ d₁ ∈ dirsAt S p₁, ∀ d₂ ∈ dirsAt S p₂, ∀ d₃ ∈ dirsAt S p₃,
        (p₁ ≠ p₂ ∨ d₁ ≠ d₂) → (p₁ ≠ p₃ ∨ d₁ ≠ d₃) → (p₂ ≠ p₃ ∨ d₂ ≠ d₃) → False := by
    intro p₁ p₂ p₃ e₁ e₂ e₃ d₁ hd₁ d₂ hd₂ d₃ hd₃ n₁ n₂ n₃
    nlinarith [hsign _ _ e₁ e₂ _ hd₁ _ hd₂ n₁, hsign _ _ e₁ e₃ _ hd₁ _ hd₃ n₂,
      hsign _ _ e₂ e₃ _ hd₂ _ hd₃ n₃, mul_self_nonneg ((φ d₁.1.1).1 * (φ d₂.1.1).1 * (φ d₃.1.1).1),
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (hsign _ _ e₁ e₂ _ hd₁ _ hd₂ n₁)
        (mul_pos_of_neg_of_neg (hsign _ _ e₁ e₃ _ hd₁ _ hd₃ n₂)
          (hsign _ _ e₂ e₃ _ hd₂ _ hd₃ n₃))) (show (-1 : ℝ) < 0 by norm_num)]
  -- one strand, through it
  have huniq : ∀ p' : (ℝ × ℝ) × ℝ, p'.1 = planePos x → (dirsAt S p').Nonempty → p' = p := by
    intro p' hp' hne'
    by_contra hd
    obtain ⟨-, ⟨δ, δ', f, f', r, hr, hδ', hS⟩, -⟩ :=
      hD.double_point hne hne' (hp.trans hp'.symm) (Ne.symm hd)
    obtain ⟨d, hd'⟩ := hne'
    have h0 := hD.dir_ne (p := p) (d := (δ, f)) (by simp [hS])
    refine hthree p p p' hp hp hp' (δ, f) (by simp [hS]) (δ', f') (by simp [hS]) d hd'
      (Or.inr fun e => ?_) (Or.inl (Ne.symm hd)) (Or.inl (Ne.symm hd))
    have e1 : δ = δ' := congrArg Prod.fst e
    rw [← e1] at hδ'
    linarith [smul_left_injective ℝ h0 ((one_smul ℝ δ.1).trans hδ')]
  obtain ⟨δ, δ', f, f', hS, hpos, hneg⟩ : ∃ δ δ' f f', dirsAt S p = {(δ, f), (δ', f')} ∧
      0 < (φ δ.1).1 ∧ (φ δ'.1).1 < 0 := by
    rcases hD.shape_of_dir hne with hr | ⟨-, δ, δ', f, f', hne', hS⟩ |
      ⟨-, δ, δ', δ'', hS, hne₁, hne₂, hne₃⟩
    · exact absurd hr (h.not_isRimPoint p)
    · have hlt := hsign p p hp hp (δ, f) (by simp [hS]) (δ', f') (by simp [hS])
        (Or.inr (by simp [hne']))
      rcases mul_neg_iff.1 hlt with ⟨u, v⟩ | ⟨u, v⟩
      · exact ⟨δ, δ', f, f', hS, u, v⟩
      · exact ⟨δ', δ, f', f, by rw [hS, pair_comm], v, u⟩
    · exact (hthree p p p hp hp hp (δ, true) (by simp [hS]) (δ', true) (by simp [hS]) (δ'', true)
        (by simp [hS]) (Or.inr (by simp [hne₁])) (Or.inr (by simp [hne₂]))
        (Or.inr (by simp [hne₃]))).elim
  have hd1 : (δ, f) ∈ dirsAt S p := by simp [hS]
  obtain ⟨r, hr, hzero⟩ : ∃ r : ℝ, 0 < r ∧ (p.2 = 0 → δ' = -r • δ ∧ δ.2 ≠ 0) := by
    by_cases hp0 : p.2 = 0
    · obtain ⟨d₀, e, he, -, hpe, -⟩ := id hne
      obtain ⟨η, η', f₀, t, ht, rfl, hS'⟩ := ((hD.shape he hpe).2 hp0).2
      have hk : δ.2 ≠ 0 := by
        obtain ⟨e', he', -, -, hδ, -⟩ := hd1
        rcases hδ with hδ | hδ <;> simp only at hδ <;> rw [hδ] <;> simp [hp0]
        exacts [(hD.height_ne e' he').1, (hD.height_ne e' he').2]
      have h1 : (δ, f) ∈ ({(η, f₀), (-t • η, f₀)} : Set _) := hS' ▸ hd1
      have h2 : (δ', f') ∈ ({(η, f₀), (-t • η, f₀)} : Set _) := hS' ▸ (by simp [hS])
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h2 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · linarith
      · exact ⟨t, ht, fun _ => ⟨rfl, hk⟩⟩
      · refine ⟨t⁻¹, inv_pos.2 ht, fun _ => ⟨?_, hk⟩⟩
        rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ ht.ne', one_smul]
      · linarith
    · exact ⟨1, one_pos, fun h0 => absurd h0 hp0⟩
  set a := (φ δ.1).1 with ha
  set b := -(φ δ'.1).1 with hb
  have hb0 : 0 < b := neg_pos.2 hneg
  set ψ := φ.trans (axisScale (inv_pos.2 hpos) (div_pos hr hb0))
  have hψ : IsPlaneAut ψ := hφ.trans (isPlaneAut_axisScale _ _)
  have hψ2 : ∀ w, (ψ w).2 = (φ w).2 := fun w => rfl
  have h1 : ψ δ.1 = (1, 0) := by
    refine Prod.ext ?_ ((hψ2 _).trans (haxis p hp _ hd1).1)
    simp [ψ, axisScale, hpos.le, ← ha, hpos.ne']
  have h2 : ψ δ'.1 = (-r, 0) := by
    refine Prod.ext ?_ ((hψ2 _).trans (haxis p hp (δ', f') (by simp [hS])).1)
    simp [ψ, axisScale, hneg.le, ← hb, hb0.le]
    field_simp
  have hc := isStarChart_of_axis p hψ hr h1 h2
  rw [← image_pair (f := Prod.fst) (a := (δ, f)) (b := (δ', f')), ← hS] at hc
  have hplate : ∀ᶠ y in 𝓝 x, y ∈ plate σ ρ ↔ y 2 = 0 ∧ y 3 = 0 := by
    filter_upwards [((continuous_apply 0).abs.continuousAt (x := x)).eventually
      (gt_mem_nhds (h.isInside hq).1), ((continuous_apply 1).abs.continuousAt (x := x)).eventually
      (gt_mem_nhds (h.isInside hq).2)] with y h0 h1
    simp [plate, h0.le, h1.le]
  have hpos' : ContinuousAt planePos x :=
    ((continuous_apply 0).prodMk (continuous_apply 1)).continuousAt
  have hbase : ∀ᶠ y in 𝓝 x, y ∈ loopSpace c S ↔ (y 2 = 0 ∧ y 3 = 0 ∧
      0 ≤ (ψ (planePos y - planePos x)).2) ∨
        (y ∈ diagramSpace σ ρ S ∧ ¬ (y 2 = 0 ∧ y 3 = 0)) := by
    filter_upwards [hpos'.eventually hreg] with y hy
    rw [hψ2]
    by_cases h0 : y 2 = 0 ∧ y 3 = 0
    · rw [h.mem_loopSpace_iff_of_plane h0.1 h0.2, hy]
      simp [h0]
    · refine ⟨fun hm => Or.inr ⟨(h.mem_iff_of_off y).1 hm, h0⟩, ?_⟩
      rintro (⟨u, v, -⟩ | ⟨hm, -⟩)
      exacts [absurd ⟨u, v⟩ h0, ((h.mem_iff_of_off y).2 hm).resolve_right h0]
  by_cases hp0 : p.2 = 0
  · obtain ⟨hδ', hk⟩ := hzero hp0
    refine hasGermIn_of_disc Subset.rfl (HasGerm.comap (isPLAut_graphChart x hψ
      (isPiecewiseAffineOn_const 0 _)) (by
        rw [graphChart_self x hψ (κ := fun _ => 0) rfl]
        exact hasGerm_borderSwitch hk) ?_)
    filter_upwards [hbase, hD.eventually_mem_iff_piecesAt hp hne fun p' hp' hd' hne' =>
        absurd (huniq p' hp' hne') hd', eventually_piecesAt_iff (S := S) hx3 p, hplate,
      (continuous_apply 3).continuousAt.eventually (gt_mem_nhds (show x 3 < 1 by linarith))]
      with y hy hy' hy'' hpl h31
    rw [hy, hy', hy'', hc.mem_pieceOver_iff, hpl]
    have hκ : ∀ u : ℝ, δ.2 * max u 0 + δ'.2 / r * max (-1 * u) 0 = δ.2 * u := fun u => by
      rw [hδ']
      rcases le_total u 0 with hu | hu
      · simp [hu]
        field_simp
      · simp [hu]
    simp only [graphChart_apply, ← hp, hx2, hx3, hp0, zero_add, sub_zero, hκ, lineGraph,
      IsBetweenZero, mem_ofPred_eq, h31.le, and_true, Matrix.cons_val]
    generalize (ψ (planePos y - p.1)).1 = u, (ψ (planePos y - p.1)).2 = v
    by_cases h0 : y 2 = 0 ∧ y 3 = 0
    · simp only [h0.1, h0.2, true_and, le_refl, and_true, not_true, and_false, or_false]
      exact ⟨Or.inl, fun hh => hh.elim id fun hh => hh.1.ge⟩
    · simp only [h0, not_false_iff, and_true, false_or, ← and_assoc, false_and]
  · obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, s ≠ 0 ∧ 0 < s * p.2 := ⟨p.2, hp0, mul_self_pos.2 hp0⟩
    refine hasGermIn_of_disc Subset.rfl (HasGerm.comap
      ((isPLAut_graphChart x hψ (isPiecewiseAffineOn_const 0 _)).trans
        (isPLAut_scaleCoord 2 s hs0))
      (Y := {y | y 3 = 0 ∧ ((y 2 = 0 ∧ 0 ≤ y 1) ∨ (y 1 = 0 ∧ 0 ≤ y 2))}) ?_ ?_)
    · convert hasGerm_bentPlane using 1
      simp [graphChart_self x hψ (κ := fun _ => 0) rfl]
    filter_upwards [hbase, hD.eventually_mem_iff_wing hx2 hx3 hp hne huniq hs hc, hplate]
      with y hy hy' hpl
    rw [hy, hy', hpl]
    simp [graphChart_apply, ← hp, hx2, hx3, lineGraph, hs0]
    generalize (ψ (planePos y - p.1)).2 = v
    constructor
    · rintro (⟨u2, u3, hv⟩ | ⟨⟨u2, u3⟩ | ⟨u3, hv, u2⟩, hn⟩)
      exacts [⟨u3, Or.inl ⟨u2, hv⟩⟩, absurd u3 (hn u2), ⟨u3, Or.inr ⟨hv, u2⟩⟩]
    · rintro ⟨u3, ⟨u2, hv⟩ | ⟨hv, u2⟩⟩
      · exact Or.inl ⟨u2, u3, hv⟩
      · by_cases h0 : y 2 = 0
        · exact Or.inl ⟨h0, u3, hv.ge⟩
        · exact Or.inr ⟨Or.inr ⟨u3, hv, u2⟩, fun e => absurd e h0⟩

/-- The crossing lies on both crossing segments. -/
theorem IsLoopShape.mem_of_crossing (hc : IsLoopShape c) {q : ℝ × ℝ} (h3 : loopSide c 3 q = 0)
    (h4 : loopSide c 4 q = 0) :
    q ∈ segment ℝ (c 1) (c 2) ∧ q ∈ segment ℝ (c 5) (c 6) := by
  obtain ⟨-, -, -, e3, e4⟩ := loopSide_eq c
  have i4 := hc.inner 4 (by decide)
  have h42 := hc.corner.2.2.1
  have h35 := hc.corner.2.2.2.2.2.2.2.2.2.2
  have h36 := (hc.square_subset
    (p := c 6) ⟨(hc.foot 6 (by decide)).1.le, (hc.foot 6 (by decide)).2.le⟩).1 3 (by decide)
  obtain ⟨t, rfl⟩ := exists_param (show c 1 ≠ c 2 from hc.corner_ne (k := 1) (by decide))
    (e3 ▸ h3 : leftOf (c 1) (c 2) q = 0)
  obtain ⟨u, hu⟩ := exists_param (show c 5 ≠ c 6 from hc.corner_ne (k := 5) (by decide))
    (e4 ▸ h4 : leftOf (c 5) (c 6) (c 1 + t • (c 2 - c 1)) = 0)
  have k3 : loopSide c 3 (c 5 + u • (c 6 - c 5)) = 0 := hu ▸ h3
  rw [apply_add_smul] at h4 k3
  refine ⟨?_, ?_⟩
  · rw [segment_eq_image']
    exact ⟨t, ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rw [hu, segment_eq_image']
    exact ⟨u, ⟨by nlinarith, by nlinarith⟩, rfl⟩

/-- The germ at the crossing. -/
theorem IsLoopDiagram.hasClosedGerm_crossing (h : IsLoopDiagram σ ρ c S) (hx2 : x 2 = 0)
    (hx3 : x 3 = 0) (hq : planePos x ∈ loopRegion c) (hq' : planePos x ∉ interior (loopRegion c))
    (h3 : loopSide c 3 (planePos x) = 0) (h4 : loopSide c 4 (planePos x) = 0)
    (p0 : 0 < loopSide c 0 (planePos x)) (p1 : 0 < loopSide c 1 (planePos x))
    (p2 : 0 < loopSide c 2 (planePos x)) : HasGermIn closedModels (loopSpace c S) x := by
  have hD := h.diagram
  set q := planePos x
  obtain ⟨-, -, -, e3, e4⟩ := loopSide_eq c
  obtain ⟨hq12, hq56⟩ := h.shape.mem_of_crossing h3 h4
  set A : ℝ × ℝ → ℝ := fun w => planeCross (c 2 - c 1) w with hA
  set B : ℝ × ℝ → ℝ := fun w => planeCross (c 6 - c 5) w with hB
  have hAL : ∀ r, loopSide c 3 r = A (r - q) := fun r => by
    rw [← sub_zero (loopSide c 3 r), ← h3, e3]
    simp [A, leftOf_apply, planeCross]
    ring
  have hBL : ∀ r, loopSide c 4 r = B (r - q) := fun r => by
    rw [← sub_zero (loopSide c 4 r), ← h4, e4]
    simp [B, leftOf_apply, planeCross]
    ring
  -- every direction is on one of the two lines, and no vector on both
  have hlines : ∀ p : (ℝ × ℝ) × ℝ, p.1 = q → ∀ d ∈ dirsAt S p, A d.1.1 = 0 ∨ B d.1.1 = 0 := by
    intro p hp d hd
    obtain ⟨k, hk, hk1, hk2⟩ := h.dir_mem_segment (hp.symm ▸ hq') hd
    rw [hp] at hk1 hk2
    rw [segment_eq_image'] at hk1 hk2
    obtain ⟨t, -, ht⟩ := hk1
    obtain ⟨u, -, hu⟩ := hk2
    have hself : leftOf (c k.castSucc) (c k.succ) q = 0 := by rw [← ht]; exact leftOf_self _ _ _
    have hself' : leftOf (c k.castSucc) (c k.succ) (q + d.1.1) = 0 := by
      rw [← hu]; exact leftOf_self _ _ _
    fin_cases k
    · exact absurd rfl hk
    · exact Or.inl (by rw [show d.1.1 = q + d.1.1 - q by abel, ← hAL, e3]; exact hself')
    · exact absurd hself p0.ne'
    · exact absurd hself p1.ne'
    · exact absurd hself p2.ne'
    · exact Or.inr (by rw [show d.1.1 = q + d.1.1 - q by abel, ← hBL, e4]; exact hself')
  have hD0 : planeCross (c 2 - c 1) (c 6 - c 5) ≠ 0 := by
    intro h0
    refine (h.shape.corner.2.2.1.trans (h.shape.inner 4 (by decide))).ne' ?_
    rw [e4, leftOf_apply, leftOf_apply]
    simp [planeCross] at h0 ⊢
    linarith
  have hboth : ∀ w, A w = 0 → B w = 0 → w = 0 := fun w ha hb => by
    have k1 : planeCross (c 2 - c 1) (c 6 - c 5) * w.1 = 0 := by
      rw [show planeCross (c 2 - c 1) (c 6 - c 5) * w.1 =
        A w * (c 6 - c 5).1 + B w * -(c 2 - c 1).1 by simp [A, B, planeCross]; ring, ha, hb]
      simp
    have k2 : planeCross (c 2 - c 1) (c 6 - c 5) * w.2 = 0 := by
      rw [show planeCross (c 2 - c 1) (c 6 - c 5) * w.2 =
        A w * (c 6 - c 5).2 + B w * -(c 2 - c 1).2 by simp [A, B, planeCross]; ring, ha, hb]
      simp
    exact Prod.ext ((mul_eq_zero.1 k1).resolve_left hD0) ((mul_eq_zero.1 k2).resolve_left hD0)
  obtain ⟨p, p', hdiff, hp, hp', hne, hne'⟩ := h.crossing q hq12 hq56
  wlog hpos : 0 < p.2 generalizing p p'
  · have hlt := (hD.double_point hne hne' (hp.trans hp'.symm) hdiff).1
    exact this p' p hdiff.symm hp' hp hne' hne (by nlinarith)
  obtain ⟨hlt, hst, honly⟩ := hD.double_point hne hne' (hp.trans hp'.symm) hdiff
  obtain ⟨-, hst', -⟩ := hD.double_point hne' hne (hp'.trans hp.symm) hdiff.symm
  have hneg : p'.2 < 0 := by nlinarith
  -- a straight strand, its first direction on the negative side of the other line
  have hnorm : ∀ p₁ : (ℝ × ℝ) × ℝ, p₁.1 = q → IsStraightPoint S p₁ →
      ∃ δ δ' f f', ∃ r : ℝ, 0 < r ∧ δ'.1 = -r • δ.1 ∧ dirsAt S p₁ = {(δ, f), (δ', f')} ∧
        ((A δ.1 = 0 ∧ B δ.1 < 0) ∨ (B δ.1 = 0 ∧ A δ.1 < 0)) := by
    rintro p₁ e₁ ⟨δ, δ', f, f', r, hr, hδ', hS⟩
    have hd : (δ, f) ∈ dirsAt S p₁ := by simp [hS]
    have hδ : δ.1 = -r⁻¹ • δ'.1 := by
      rw [hδ', smul_smul, neg_mul_neg, inv_mul_cancel₀ hr.ne', one_smul]
    have hs : A δ'.1 = -r * A δ.1 ∧ B δ'.1 = -r * B δ.1 := by
      constructor <;> simp [A, B, hδ', planeCross] <;> ring
    rcases hlines p₁ e₁ _ hd with hl | hl
    · rcases (show B δ.1 ≠ 0 from fun e => hD.dir_ne hd (hboth _ hl e)).lt_or_gt with hs' | hs'
      · exact ⟨δ, δ', f, f', r, hr, hδ', hS, Or.inl ⟨hl, hs'⟩⟩
      · refine ⟨δ', δ, f', f, r⁻¹, inv_pos.2 hr, hδ, by rw [hS, pair_comm],
          Or.inl ⟨by simp [hs.1, hl], ?_⟩⟩
        rw [hs.2]
        nlinarith
    · rcases (show A δ.1 ≠ 0 from fun e => hD.dir_ne hd (hboth _ e hl)).lt_or_gt with hs' | hs'
      · exact ⟨δ, δ', f, f', r, hr, hδ', hS, Or.inr ⟨hl, hs'⟩⟩
      · refine ⟨δ', δ, f', f, r⁻¹, inv_pos.2 hr, hδ, by rw [hS, pair_comm],
          Or.inr ⟨by simp [hs.2, hl], ?_⟩⟩
        rw [hs.1]
        nlinarith
  obtain ⟨δ, δ', f, f', r, hr, hδ', hS, hcase⟩ := hnorm p hp hst
  obtain ⟨η, η', g, g', s, hs, hη', hS', hcase'⟩ := hnorm p' hp' hst'
  have hd1 : (δ, f) ∈ dirsAt S p := by simp [hS]
  have he1 : (η, g) ∈ dirsAt S p' := by simp [hS']
  have hdet : δ.1.1 * η.1.2 - δ.1.2 * η.1.1 ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := exists_smul_of_planeCross_eq_zero (hD.dir_ne hd1) (v := η.1)
      (by simpa [planeCross] using h0)
    have hAt : A η.1 = t * A δ.1 ∧ B η.1 = t * B δ.1 := by
      constructor <;> simp [A, B, ht, planeCross] <;> ring
    rcases lt_trichotomy t 0 with c' | c' | c'
    · refine hD.notSameRay (hp.trans hp'.symm) (d := (δ', f')) (by simp [hS]) he1 (Or.inl hdiff)
        (-t / r) (div_pos (by linarith) hr) ?_
      rw [ht, hδ', smul_smul]
      field_simp
    · exact hD.dir_ne he1 (by simp [ht, c'])
    · exact hD.notSameRay (hp.trans hp'.symm) hd1 he1 (Or.inl hdiff) t c' ht
  have hdet' : η.1.1 * δ.1.2 - η.1.2 * δ.1.1 ≠ 0 := fun h0 => hdet (by linarith)
  obtain ⟨κ, hc⟩ := exists_isStarChart_axis p hr hδ' η.1 hdet
  obtain ⟨κ', hc'⟩ := exists_isStarChart_axis p' hs hη' δ.1 hdet'
  rw [← image_pair (f := Prod.fst) (a := (δ, f)) (b := (δ', f')), ← hS] at hc
  rw [← image_pair (f := Prod.fst) (a := (η, g)) (b := (η', g')), ← hS'] at hc'
  set φ := planeBasis δ.1 η.1 hdet with hφdef
  -- in these coordinates the region is three quarters
  have hexp : ∀ w, A w = (φ w).1 * A δ.1 + (φ w).2 * A η.1 ∧
      B w = (φ w).1 * B δ.1 + (φ w).2 * B η.1 := fun w => by
    constructor <;> simp [A, B, φ, planeBasis, planeCross] <;> field_simp <;> ring
  have hquad : ∀ w, (0 ≤ A w ∨ 0 ≤ B w) ↔ ((φ w).1 ≤ 0 ∨ (φ w).2 ≤ 0) := by
    intro w
    obtain ⟨k1, k2⟩ := hexp w
    rcases hcase with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hcase' with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exfalso
      exact hdet (by
        simp [A, planeCross] at a1 b1
        rcases eq_or_ne (c 2 - c 1).1 0 with z | z
        · have z2 : (c 2 - c 1).2 ≠ 0 := fun z2 => (h.shape.corner_ne (k := 1) (by decide))
            (sub_eq_zero.1 (Prod.ext z z2)).symm
          simp at z z2
          apply mul_left_cancel₀ z2
          linear_combination δ.1.2 * b1 - η.1.2 * a1
        · simp at z
          apply mul_left_cancel₀ z
          linear_combination δ.1.1 * b1 - η.1.1 * a1)
    · rw [k1, k2, a1, b1]
      constructor <;> rintro (hh | hh)
      · right; nlinarith
      · left; nlinarith
      · right; nlinarith
      · left; nlinarith
    · rw [k1, k2, a1, b1]
      constructor <;> rintro (hh | hh)
      · left; nlinarith
      · right; nlinarith
      · left; nlinarith
      · right; nlinarith
    · exfalso
      exact hdet (by
        simp [B, planeCross] at a1 b1
        rcases eq_or_ne (c 6 - c 5).1 0 with z | z
        · have z2 : (c 6 - c 5).2 ≠ 0 := fun z2 => (h.shape.corner_ne (k := 5) (by decide))
            (sub_eq_zero.1 (Prod.ext z z2)).symm
          simp at z z2
          apply mul_left_cancel₀ z2
          linear_combination δ.1.2 * b1 - η.1.2 * a1
        · simp at z
          apply mul_left_cancel₀ z
          linear_combination δ.1.1 * b1 - η.1.1 * a1)
  refine hasGermIn_of_tripleLine Subset.rfl (HasGerm.comap (isPLAut_graphChart x hc.isPlaneAut
    (isPiecewiseAffineOn_const 0 _)) (by
      rw [graphChart_self x hc.isPlaneAut (κ := fun _ => 0) rfl]
      exact hasGerm_borderCrossing) ?_)
  filter_upwards [hD.eventually_mem_iff_crossing hx2 hx3 hp hp' hpos hneg honly hc hc'
      (planeBasis_comm δ.1 η.1 hdet hdet'),
    ((continuous_apply 0).abs.continuousAt (x := x)).eventually (gt_mem_nhds (h.isInside hq).1),
    ((continuous_apply 1).abs.continuousAt (x := x)).eventually (gt_mem_nhds (h.isInside hq).2),
    (((continuous_apply 0).prodMk (continuous_apply 1)).continuousAt (x := x)).eventually
      (eventually_mem_loopRegion_iff p0 p1 p2)] with y hy hi0 hi1 hreg
  have hreg' : planePos y ∈ loopRegion c ↔
      (φ (planePos y - q)).1 ≤ 0 ∨ (φ (planePos y - q)).2 ≤ 0 := by
    rw [show planePos y ∈ loopRegion c ↔ _ from hreg, hAL, hBL]
    exact hquad _
  rw [hp] at hy
  simp only [graphChart_apply, hx2, hx3, sub_zero, Matrix.cons_val]
  change y ∈ loopSpace c S ↔ y 3 = 0 ∧ (y 2 = 0 ∧ ((φ (planePos y - q)).1 ≤ 0 ∨
    (φ (planePos y - q)).2 ≤ 0) ∨ (φ (planePos y - q)).2 = 0 ∧ 0 ≤ y 2 ∨
      (φ (planePos y - q)).1 = 0 ∧ y 2 ≤ 0)
  generalize (φ (planePos y - q)).1 = u, (φ (planePos y - q)).2 = v at hy hreg' ⊢
  by_cases h0 : y 2 = 0 ∧ y 3 = 0
  · rw [h.mem_loopSpace_iff_of_plane h0.1 h0.2, hreg']
    simp only [h0.1, h0.2, true_and, le_refl, and_true]
    exact ⟨Or.inl, fun hh => hh.elim id fun hh => hh.elim (fun e => Or.inr e.le)
      fun e => Or.inl e.le⟩
  · rw [show y ∈ loopSpace c S ↔ y ∈ diagramSpace σ ρ S from
      ⟨(h.mem_iff_of_off y).1, fun hm => ((h.mem_iff_of_off y).2 hm).resolve_right h0⟩, hy,
      or_iff_right fun hpl => h0 ⟨hpl.2.2.1, hpl.2.2.2⟩]
    exact and_congr_right fun u3 => (or_iff_right fun e => h0 ⟨e.1, u3⟩).symm

/-- The germ at a corner of the region. -/
theorem IsLoopDiagram.hasClosedGerm_corner (h : IsLoopDiagram σ ρ c S) (hx2 : x 2 = 0)
    (hx3 : x 3 = 0) (hq : planePos x ∈ loopRegion c) (hq' : planePos x ∉ interior (loopRegion c))
    {k : Fin 7} (hk : k ∈ ({2, 3, 4, 5} : Finset (Fin 7))) (hqk : planePos x = c k) :
    HasGermIn closedModels (loopSpace c S) x := by
  obtain ⟨h12, h22, h42, h23, h33, h04, h34, h44, h05, h15, h35⟩ := h.shape.corner
  obtain ⟨e0, e1, e2, e3, e4⟩ := loopSide_eq c
  have h26 := (h.shape.square_subset
    (p := c 6) ⟨(h.shape.foot 6 (by decide)).1.le, (h.shape.foot 6 (by decide)).2.le⟩).1 2
    (by decide)
  have hcross : ∀ a b d : ℝ × ℝ, planeCross (b - a) (d - b) = leftOf a b d := fun a b d => by
    simp [leftOf_apply, planeCross]
    ring
  have hD : 0 < planeCross (c k - c (k - 1)) (c (k + 1) - c k) := by
    rw [hcross]
    fin_cases hk
    exacts [(e3 ▸ h33 :), (e0 ▸ h04 :), (e1 ▸ h15 :), (e2 ▸ h26 :)]
  set u := c (k + 1) - c k with hu
  set v := c (k - 1) - c k with hv
  have hdet : u.1 * v.2 - u.2 * v.1 ≠ 0 := by
    refine ne_of_gt ?_
    simp [planeCross, u, v] at hD ⊢
    linarith
  set φ := (planeBasis u v hdet).trans quadrantBend with hφdef
  have hφ : IsPlaneAut φ := (isPlaneAut_planeBasis u v hdet).trans isPlaneAut_quadrantBend
  have hDuv : u.1 * v.2 - u.2 * v.1 = planeCross (c k - c (k - 1)) (c (k + 1) - c k) := by
    simp [planeCross, u, v]
    ring
  have hwedge : ∀ r, (0 ≤ leftOf (c (k - 1)) (c k) r ∧ 0 ≤ leftOf (c k) (c (k + 1)) r) ↔
      0 ≤ (φ (r - c k)).2 := by
    intro r
    simp only [φ, Equiv.trans_apply, quadrantBend, Equiv.coe_fn_mk, planeBasis, le_min_iff, hDuv,
      leftOf_apply]
    rw [mul_nonneg_iff_of_pos_left (inv_pos.2 hD), mul_nonneg_iff_of_pos_left (inv_pos.2 hD),
      and_comm]
    simp [planeCross, u, v]
    constructor <;> intro <;> constructor <;> linarith
  have hax : ∀ t : ℝ, 0 ≤ t → (φ (t • u)).2 = 0 ∧ (φ (t • v)).2 = 0 := fun t ht => by
    simp only [φ, Equiv.trans_apply, planeBasis_smul, (planeBasis_apply_self u v hdet).1,
      (planeBasis_apply_self u v hdet).2]
    simp [quadrantBend, ht]
  refine h.hasClosedGerm_border hx2 hx3 hq hq' hφ ?_ ?_
  · filter_upwards [(h.shape.corners hk).filter_mono (le_of_eq (by rw [hqk]))] with r hr
    rw [hr, hqk]
    exact hwedge r
  · intro j hj hqj r hr
    rw [hqk] at hqj ⊢
    rw [segment_eq_image'] at hqj hr
    obtain ⟨t, ht, htk⟩ := hqj
    obtain ⟨s, hs, rfl⟩ := hr
    simp only at htk
    set d := c j.succ - c j.castSucc
    have hd0 : d ≠ 0 := sub_ne_zero.2 (h.shape.corner_ne hj).symm
    have hev := h.shape.corners hk
    -- the corner is an end of the segment
    have hend : t = 0 ∨ t = 1 := by
      by_contra! hnot
      have hpt : ∀ᶠ e in 𝓝 (0 : ℝ), c j.castSucc + (t + e) • d ∈ loopRegion c ↔
          0 ≤ leftOf (c (k - 1)) (c k) (c j.castSucc + (t + e) • d) ∧
            0 ≤ leftOf (c k) (c (k + 1)) (c j.castSucc + (t + e) • d) :=
        ((show Continuous fun e : ℝ => c j.castSucc + (t + e) • d by fun_prop).tendsto' 0 _
          (by simpa using htk)).eventually hev
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpt
      obtain ⟨e, he0, he1⟩ : ∃ e : ℝ, 0 < e ∧ e < min ε (min t (1 - t)) :=
        exists_between (lt_min hε (lt_min (ht.1.lt_of_ne' hnot.1) (by
          linarith [ht.2.lt_of_ne hnot.2])))
      simp only [lt_min_iff] at he1
      have hin : ∀ e', |e'| = e → c j.castSucc + (t + e') • d ∈ loopRegion c := fun e' he' =>
        h.shape.segment_subset hj (by
          rw [segment_eq_image']
          obtain ⟨u1, u2⟩ := abs_le.1 he'.le
          exact ⟨t + e', ⟨by linarith, by linarith⟩, rfl⟩)
      have ha := (hball (show dist e 0 < ε by simpa [abs_of_pos he0] using he1.1)).1
        (hin e (abs_of_pos he0))
      have hb := (hball (show dist (-e) 0 < ε by simpa [abs_of_pos he0] using he1.1)).1
        (hin (-e) (by rw [abs_neg, abs_of_pos he0]))
      have key : ∀ e' : ℝ, leftOf (c (k - 1)) (c k) (c j.castSucc + (t + e') • d) =
          e' * planeCross (c k - c (k - 1)) d ∧
          leftOf (c k) (c (k + 1)) (c j.castSucc + (t + e') • d) =
            e' * planeCross (c (k + 1) - c k) d := fun e' => by
        rw [show c j.castSucc + (t + e') • d = c k + e' • d by rw [← htk]; module]
        constructor <;> simp [leftOf_apply, planeCross] <;> ring
      rw [(key e).1, (key e).2] at ha
      rw [(key (-e)).1, (key (-e)).2] at hb
      have z1 : planeCross (c k - c (k - 1)) d = 0 := by nlinarith
      have z2 : planeCross (c (k + 1) - c k) d = 0 := by nlinarith
      refine hd0 (Prod.ext ?_ ?_) <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
        refine (mul_eq_zero.1 ?_).resolve_left hD.ne'
      · simp only [planeCross, u, Prod.fst_sub, Prod.snd_sub] at z1 z2 ⊢
        linear_combination ((c (k + 1)).1 - (c k).1) * z1 - ((c k).1 - (c (k - 1)).1) * z2
      · simp only [planeCross, u, Prod.fst_sub, Prod.snd_sub] at z1 z2 ⊢
        linear_combination ((c (k + 1)).2 - (c k).2) * z1 - ((c k).2 - (c (k - 1)).2) * z2
    -- so it is one of the two segments there
    have h56 := (h.shape.square_subset
      (p := c 6) ⟨(h.shape.foot 6 (by decide)).1.le, (h.shape.foot 6 (by decide)).2.le⟩).2
    have h11 := h.shape.mem_interior_first (p := c 1) (right_mem_segment ℝ _ _)
    have hne : ∀ i : Fin 7, i ≠ 0 → c i = c k → i = k := by
      intro i hi e
      have z : ∀ (a b : ℝ × ℝ), leftOf a b a = 0 ∧ leftOf a b b = 0 := fun a b =>
        ⟨by simpa using leftOf_self a b 0, by simpa using leftOf_self a b 1⟩
      have z2 : loopSide c 0 (c 2) = 0 := e0 ▸ (z _ _).1
      have z3 : loopSide c 0 (c 3) = 0 := e0 ▸ (z _ _).2
      have w3 : loopSide c 1 (c 3) = 0 := e1 ▸ (z _ _).1
      have w4 : loopSide c 1 (c 4) = 0 := e1 ▸ (z _ _).2
      fin_cases i
      · exact absurd rfl hi
      · exact absurd ((hqk.trans e.symm) ▸ h11) hq'
      iterate 4 (fin_cases hk <;> first
        | rfl
        | exact absurd (congrArg (loopSide c 0) e) (by simp [z2, z3]; linarith)
        | exact absurd (congrArg (loopSide c 1) e) (by simp [w3, w4]; linarith))
      exact absurd ((hqk.trans e.symm) ▸ h56) hq'
    rcases hend with rfl | rfl
    · have e : j.castSucc = k := hne _ (by simpa using hj) (by simpa using htk)
      have : c j.castSucc + s • d - c k = s • u := by
        subst e
        rw [hu, Fin.coeSucc_eq_succ]
        simp [d]
      rw [this]
      exact (hax s hs.1).1
    · have e : j.succ = k := hne _ (Fin.succ_ne_zero j) (by simpa [d] using htk)
      have : c j.castSucc + s • d - c k = (1 - s) • v := by
        subst e
        rw [hv, show j.succ - 1 = j.castSucc by rw [← Fin.coeSucc_eq_succ, add_sub_cancel_right]]
        simp only [d]
        module
      rw [this]
      exact (hax (1 - s) (sub_nonneg.2 hs.2)).2

/-- The germ on an open segment of the border off the crossing. -/
theorem IsLoopDiagram.hasClosedGerm_side (h : IsLoopDiagram σ ρ c S) (hx2 : x 2 = 0)
    (hx3 : x 3 = 0) (hq : planePos x ∈ loopRegion c) (hq' : planePos x ∉ interior (loopRegion c))
    (hcorner : ∀ k ∈ ({2, 3, 4, 5} : Finset (Fin 7)), planePos x ≠ c k) {k : Fin 6} (hk : k ≠ 0)
    (hqk : planePos x ∈ segment ℝ (c k.castSucc) (c k.succ))
    (hreg : ∀ᶠ r in 𝓝 (planePos x),
      r ∈ loopRegion c ↔ 0 ≤ leftOf (c k.castSucc) (c k.succ) r) :
    HasGermIn closedModels (loopSpace c S) x := by
  set q := planePos x
  set d := c k.succ - c k.castSucc with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 (h.shape.corner_ne hk).symm
  have hdet : d.1 * d.1 - d.2 * -d.2 ≠ 0 := by
    intro h0
    refine hd0 (Prod.ext ?_ ?_) <;> simp <;> nlinarith [sq_nonneg d.1, sq_nonneg d.2]
  set φ := planeBasis d (-d.2, d.1) hdet
  have hφ2 : ∀ w, (φ w).2 = (d.1 * d.1 - d.2 * -d.2)⁻¹ * planeCross d w := fun w => by
    simp [φ, planeBasis, planeCross]
  have hself : leftOf (c k.castSucc) (c k.succ) q = 0 := by
    rw [segment_eq_image'] at hqk
    obtain ⟨t, -, e⟩ := hqk
    rw [← e]
    exact leftOf_self _ _ t
  have hL : ∀ r, leftOf (c k.castSucc) (c k.succ) r = planeCross d (r - q) := fun r => by
    rw [← sub_zero (leftOf (c k.castSucc) (c k.succ) r), ← hself]
    simp [leftOf_apply, planeCross, d]
    ring
  have hpos : 0 < (d.1 * d.1 - d.2 * -d.2)⁻¹ := inv_pos.2 (lt_of_le_of_ne
    (by nlinarith [sq_nonneg d.1, sq_nonneg d.2]) (Ne.symm hdet))
  refine h.hasClosedGerm_border hx2 hx3 hq hq' (φ := φ) (isPlaneAut_planeBasis _ _ hdet) ?_ ?_
  · filter_upwards [hreg] with r hr
    rw [hr, hφ2, mul_nonneg_iff_of_pos_left hpos, hL]
  · intro j hj hqj r hr
    change q ∈ _ at hqj
    rw [hφ2, mul_eq_zero]
    right
    have hend : q ≠ c j.castSucc ∧ q ≠ c j.succ := by
      have h56 := (h.shape.square_subset
        (p := c 6) ⟨(h.shape.foot 6 (by decide)).1.le, (h.shape.foot 6 (by decide)).2.le⟩).2
      have h11 := h.shape.mem_interior_first (p := c 1) (right_mem_segment ℝ _ _)
      have : ∀ i : Fin 7, i ≠ 0 → q ≠ c i := fun i hi e => by
        fin_cases i
        · exact hi rfl
        · exact hq' (e ▸ h11)
        all_goals first
          | exact hq' (e ▸ h56)
          | exact hcorner _ (by decide) e
      exact ⟨this _ (by simpa using hj), this _ (Fin.succ_ne_zero j)⟩
    rw [segment_eq_image'] at hqj hr
    obtain ⟨t, ht, htq⟩ := hqj
    obtain ⟨s, -, rfl⟩ := hr
    simp only at htq
    have ht0 : 0 < t := ht.1.lt_of_ne fun e => hend.1 (by rw [← htq, ← e]; simp)
    have ht1 : t < 1 := ht.2.lt_of_ne fun e => hend.2 (by rw [← htq, e]; simp)
    set d' := c j.succ - c j.castSucc
    have hpt : ∀ᶠ e in 𝓝 (0 : ℝ), q + e • d' ∈ loopRegion c ↔
        0 ≤ leftOf (c k.castSucc) (c k.succ) (q + e • d') :=
      ((show Continuous fun e : ℝ => q + e • d' by fun_prop).tendsto' 0 _ (by simp)).eventually hreg
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpt
    obtain ⟨e, he0, he1⟩ : ∃ e : ℝ, 0 < e ∧ e < min ε (min t (1 - t)) :=
      exists_between (lt_min hε (lt_min ht0 (by linarith)))
    simp only [lt_min_iff] at he1
    have hin : ∀ e', |e'| = e → q + e' • d' ∈ loopRegion c := fun e' he' =>
      h.shape.segment_subset hj (by
        rw [segment_eq_image']
        obtain ⟨u1, u2⟩ := abs_le.1 he'.le
        exact ⟨t + e', ⟨by linarith, by linarith⟩, by rw [← htq]; module⟩)
    have ha := (hball (show dist e 0 < ε by simpa [abs_of_pos he0] using he1.1)).1
      (hin e (abs_of_pos he0))
    have hb := (hball (show dist (-e) 0 < ε by simpa [abs_of_pos he0] using he1.1)).1
      (hin (-e) (by rw [abs_neg, abs_of_pos he0]))
    have key : ∀ e' : ℝ, planeCross d (q + e' • d' - q) = e' * planeCross d d' := fun e' => by
      simp [planeCross]
      ring
    rw [hL, key] at ha hb
    have z : planeCross d d' = 0 := by nlinarith
    rw [show c j.castSucc + s • d' - q = (s - t) • d' by rw [← htq]; module]
    simp [planeCross] at z ⊢
    linear_combination (s - t) * z

/-- Below the top the shadow has germs of closed models. -/
theorem IsLoopDiagram.hasClosedGerm (h : IsLoopDiagram σ ρ c S) (hx : x ∈ loopSpace c S)
    (hx3 : x 3 < 1) : HasGermIn closedModels (loopSpace c S) x := by
  have hD := h.diagram
  have hxd : x ∈ diagramSpace σ ρ S := (h.mem_iff_of_off x).1 hx
  have hsame : ∀ {P : (Fin 4 → ℝ) → Prop}, (∀ᶠ y in 𝓝 x, P y) →
      (∀ y, P y → (y ∈ loopSpace c S ↔ y ∈ diagramSpace σ ρ S)) →
      HasGermIn closedModels (diagramSpace σ ρ S) x → HasGermIn closedModels (loopSpace c S) x :=
    fun hP hiff hg => HasGermIn.comap (e := Equiv.refl _) IsPLAut.refl hg (hP.mono hiff)
  have hoff : ∀ y : Fin 4 → ℝ, ¬ (y 2 = 0 ∧ y 3 = 0) →
      (y ∈ loopSpace c S ↔ y ∈ diagramSpace σ ρ S) := fun y h0 =>
    ⟨(h.mem_iff_of_off y).1, fun hm => ((h.mem_iff_of_off y).2 hm).resolve_right h0⟩
  have h0 : 0 ≤ x 3 := by
    rcases mem_loopSpace_iff.1 hx with hp | ⟨e, -, k, -, ⟨hk, -⟩ | ⟨-, hk, -⟩⟩
    exacts [hp.2.2.ge, hk.ge, hk]
  rcases h0.lt_or_eq with h3 | h3
  · -- on a collar
    refine hsame ((continuous_apply 3).continuousAt.eventually (lt_mem_nhds h3))
      (fun y hy => hoff y fun hh => hy.ne' hh.2) ?_
    obtain ⟨p, hp, hx2, ⟨d, hd, -⟩, hiff⟩ := hD.exists_collar_point h3 hxd
    have htop : ∀ a ∈ dirsAt S p, x 3 < edgeTop a.2 := by
      rintro a ⟨e, he, hf, -⟩
      simpa [edgeTop, hf, h.high e he] using hx3
    refine hasGermIn_collar_of_ne hp hx2 hiff (fun a ha => (htop a ha).ne) ?_
    rw [sep_eq_self_iff_mem_true.2 htop]
    exact hD.hasStarIn ⟨d, hd⟩ Subset.rfl fun hr => absurd hr (h.not_isRimPoint p)
  by_cases h2 : x 2 = 0
  swap
  · refine hsame ((continuous_apply 2).continuousAt.eventually (isOpen_ne.mem_nhds h2))
      (fun y hy => hoff y fun hh => hy hh.1) ?_
    exact hD.hasGermIn_wall h3.symm h2 hxd Subset.rfl fun q hr => absurd hr (h.not_isRimPoint q)
  have hq : planePos x ∈ loopRegion c := (h.mem_loopSpace_iff_of_plane h2 h3.symm).1 hx
  by_cases hq' : planePos x ∈ interior (loopRegion c)
  · have hpos : ContinuousAt planePos x :=
      ((continuous_apply 0).prodMk (continuous_apply 1)).continuousAt
    refine hsame (hpos.eventually (isOpen_interior.mem_nhds hq')) (fun y hy => ?_)
      (hD.hasGermIn_base h2 h3.symm hxd Subset.rfl fun hi => absurd (h.isInside hq) hi)
    by_cases h0 : y 2 = 0 ∧ y 3 = 0
    · rw [h.mem_loopSpace_iff_of_plane h0.1 h0.2]
      exact iff_of_true (interior_subset hy) (mem_diagramSpace_iff.2 (Or.inl
        ⟨(h.isInside (interior_subset hy : planePos y ∈ _)).1.le,
          (h.isInside (interior_subset hy : planePos y ∈ _)).2.le, h0.1, h0.2⟩))
    · exact hoff y h0
  by_cases hcorner : ∃ k ∈ ({2, 3, 4, 5} : Finset (Fin 7)), planePos x = c k
  · obtain ⟨k, hk, hqk⟩ := hcorner
    exact h.hasClosedGerm_corner h2 h3.symm hq hq' hk hqk
  push Not at hcorner
  obtain ⟨k, hk, hqk⟩ := h.shape.mem_segment_of_notMem_interior hq hq'
  have hopen : planePos x ∈ openSegment ℝ (c k.castSucc) (c k.succ) := by
    have h56 := (h.shape.square_subset
      (p := c 6) ⟨(h.shape.foot 6 (by decide)).1.le, (h.shape.foot 6 (by decide)).2.le⟩).2
    have h11 := h.shape.mem_interior_first (p := c 1) (right_mem_segment ℝ _ _)
    have : ∀ i : Fin 7, i ≠ 0 → planePos x ≠ c i := fun i hi e => by
      fin_cases i
      · exact hi rfl
      · exact hq' (e ▸ h11)
      all_goals first
        | exact hq' (e ▸ h56)
        | exact hcorner _ (by decide) e
    exact mem_openSegment_of_ne_left_right (this _ (by simpa using hk)).symm
      (this _ (Fin.succ_ne_zero k)).symm hqk
  rcases (h.shape.border hk hopen).2 with hi | ⟨-, s3, s4, p0, p1, p2⟩ | hev
  · exact absurd hi hq'
  · exact h.hasClosedGerm_crossing h2 h3.symm hq hq' s3 s4 p0 p1 p2
  · exact h.hasClosedGerm_side h2 h3.symm hq hq' hcorner hk hqk hev

end HandleCalculus.Shadow
