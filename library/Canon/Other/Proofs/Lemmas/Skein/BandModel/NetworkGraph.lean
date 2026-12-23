import Canon.Other.Proofs.Lemmas.Skein.BandModel.NetworkBands

/-!
# The band graph of a network

Small squares at the crossings and thin bands along the pieces between them form a band graph, and
a path that runs along a segment from one crossing to another follows its edges.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

/-- The convex interval of parameters is simply connected. -/
theorem simplyConnectedSpace_Icc {a b : ℝ} (h : a ≤ b) : SimplyConnectedSpace (Icc a b) :=
  have := (convex_Icc a b).contractibleSpace ⟨a, left_mem_Icc.2 h⟩
  inferInstance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F}

/-- A path that is homotopic to one following the edges follows them. -/
theorem BandData.Follows.of_homotopic {G : BandData F} {v w : Fin G.numVertices}
    {γ δ : Path (G.center v) (G.center w)} (h : G.Follows γ) (hh : δ.Homotopic γ) : G.Follows δ :=
  .trans h (.refl (Path.refl _) (Path.Homotopic.refl _))
    (hh.trans ⟨(Path.Homotopy.transRefl γ).symm⟩)

/-- The affine path from `a` to `b` in an interval. -/
def linePath {l h : ℝ} (a b : Icc l h) : Path a b where
  toFun τ := ⟨a + τ * (b - a),
    by nlinarith [a.2.1, b.2.1, τ.2.1, τ.2.2, mul_nonneg τ.2.1 (sub_nonneg.2 b.2.1),
      mul_nonneg (sub_nonneg.2 τ.2.2) (sub_nonneg.2 a.2.1)],
    by nlinarith [a.2.2, b.2.2, τ.2.1, τ.2.2, mul_nonneg τ.2.1 (sub_nonneg.2 b.2.2),
      mul_nonneg (sub_nonneg.2 τ.2.2) (sub_nonneg.2 a.2.2)]⟩
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

namespace Network

variable (N : Network o)

/-- A network has a band graph with its crossings as middle points, along whose edges run all
paths along segments from crossing to crossing. -/
theorem exists_bandGraph [T2Space F] :
    ∃ (G : BandData F) (v : N.crossings → Fin G.numVertices), IsBandGraph o G ∧
      (∀ q, G.center (v q) = q.1) ∧
      ∀ (k : Fin N.size) (q q' : N.crossings) (s s' : ℝ), N.Passes k q s → N.Passes k q' s' →
        ∀ γ : Path (G.center (v q)) (G.center (v q')),
          (∀ τ : unitInterval, γ τ = (N.seg k).point (s + τ * (s' - s))) → G.Follows γ := by
  classical
  choose ψ ρ side hρ hψ hψ0 haxis using fun q : N.crossings => N.exists_patch q.2
  obtain ⟨c, ⟨hc3, hdisj, hsq, h5⟩, hc : (0 : ℝ) < c⟩ :=
    ((N.eventually_scale hρ hψ hψ0 haxis).and self_mem_nhdsWithin).exists
  let D : N.crossings → Plane → F := fun q p => ψ q (c • p)
  have hD : ∀ q, IsPositivePatch o vertexBox (D q) := fun q => by
    have hsub : vertexBox ⊆ affineFrame 0 (c • axisVec) (c • crossVec) ⁻¹' openSquare (ρ q) :=
      fun p hp i => by
        rw [affineFrame_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
        nlinarith [hp i, hc3 q, abs_nonneg (p i)]
    have h := (hψ q).comp_affineFrame (isOpen_openSquare _) 0 (c • axisVec) (c • crossVec)
      (by simp [area, axisVec, crossVec]; positivity)
    rw [show ψ q ∘ affineFrame 0 (c • axisVec) (c • crossVec) = D q from
      funext fun p => congrArg (ψ q) (affineFrame_smul c p)] at h
    exact ⟨h.smooth.mono hsub, h.injOn.mono hsub, h.mapsTo.mono_left hsub,
      fun p hp => h.positive p (hsub hp)⟩
  have hD0 : ∀ q, D q 0 = q.1 := fun q => by simp [D, hψ0]
  have hDax : ∀ (q : N.crossings) k s, N.Passes k q s → ∀ x : ℝ, |x| < 3 →
      D q (x • sideVec (side q k)) = (N.seg k).point (s + c * x) := fun q k s h x hx => by
    rw [haxis q k s h (c * x) (by rw [abs_mul, abs_of_pos hc]; nlinarith [hc3 q, abs_nonneg x]),
      mul_smul]
  -- enumerate crossings and pieces
  have : Finite N.crossings := N.finite_crossings.to_subtype
  have : Finite {x | N.IsEdge x} := N.finite_isEdge.to_subtype
  obtain ⟨nV, ⟨qV⟩⟩ := Finite.exists_equiv_fin N.crossings
  obtain ⟨nE, ⟨eE⟩⟩ := Finite.exists_equiv_fin {x | N.IsEdge x}
  let ed : Fin nE → Fin N.size × F × F := fun e => (eE.symm e).1
  have hed : ∀ e, N.IsEdge (ed e) := fun e => (eE.symm e).2
  let a : Fin nE → N.crossings := fun e => ⟨(ed e).2.1, (hed e).1⟩
  let b : Fin nE → N.crossings := fun e => ⟨(ed e).2.2, (hed e).2.1⟩
  let k : Fin nE → Fin N.size := fun e => (ed e).1
  let s₀ : Fin nE → ℝ := fun e => N.param (k e) (a e)
  let s₁ : Fin nE → ℝ := fun e => N.param (k e) (b e)
  have ha : ∀ e, N.Passes (k e) (a e) (s₀ e) := fun e => (hed e).2.2.1
  have hb : ∀ e, N.Passes (k e) (b e) (s₁ e) := fun e => (hed e).2.2.2.1
  let L : Fin nE → ℝ := fun e => (s₁ e - s₀ e) / c - 2
  have hlen : ∀ e, c * (L e + 2) = s₁ e - s₀ e := fun e => by simp only [L]; field_simp; ring
  have hL : ∀ e, 3 ≤ L e := fun e => by
    have : 5 ≤ (s₁ e - s₀ e) / c := (le_div_iff₀ hc).2 (h5 _ (hed e))
    simp only [L]; linarith
  choose B V hVo hBsm hBinj hBdet hBax hB0 hB1 using fun e =>
    N.exists_pieceStrip (k e) hc (h5 _ (hed e)) (ha e).1.1 (hb e).1.2 (hD (a e)) (hD (b e))
      (k₀ := side (a e) (k e)) (k₁ := side (b e) (k e) + 2) (hDax (a e) (k e) _ (ha e))
      (fun x hx => by
        rw [sideVec_add_two, smul_neg, ← neg_smul, hDax (b e) (k e) _ (hb e) (-x)
            (by rwa [abs_neg])]
        congr 1; ring)
  -- the pieces of the middle lines
  have hmid : ∀ e, ∀ t ∈ Icc (-(1 / 2) : ℝ) (L e + 1 / 2),
      (s₀ e < s₀ e + c * (1 + t) ∧ s₀ e + c * (1 + t) < s₁ e) ∧
        s₀ e + c * (1 + t) ∈ Icc (N.seg (k e)).lo (N.seg (k e)).hi := fun e t ht => by
    have h1 : s₀ e < s₀ e + c * (1 + t) ∧ s₀ e + c * (1 + t) < s₁ e := by
      constructor <;> nlinarith [hlen e, ht.1, ht.2]
    exact ⟨h1, (ha e).1.1.trans h1.1.le, h1.2.le.trans (hb e).1.2⟩
  let K : Fin nE → Set F := fun e =>
    (fun t => (N.seg (k e)).point (s₀ e + c * (1 + t))) '' Icc (-(1 / 2) : ℝ) (L e + 1 / 2)
  obtain ⟨O, hO, hOd⟩ := exists_pairwise_disjoint_open (K := K) (fun e =>
    isCompact_Icc.image_of_continuousOn ((N.seg (k e)).continuousOn_point.comp (by fun_prop)
      fun t ht => (hmid e t ht).2)) (fun e e' hne => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
      exact hne (eE.symm.injective (Subtype.ext
        (N.edge_unique (hed e) (hed e') (hmid e t ht).1 (hmid e' t' ht').1 heq.symm))))
  -- the squares
  have hsquares : IsClosed (⋃ q : N.crossings, D q '' vertexSquare) := isClosed_iUnion_of_finite
    fun q => (isCompact_vertexSquare.image_of_continuousOn
      ((hD q).smooth.continuousOn.mono fun p hp i => (hp i).trans_lt (by norm_num))).isClosed
  set Sq := ⋃ q : N.crossings, D q '' vertexSquare
  let φ : Fin nE → OpenPartialHomeomorph Plane F := fun e => (N.seg (k e)).chart
  let Wd : Fin nE → Set Plane := fun e => (φ e).source ∩ φ e ⁻¹' O e
  let Wd' : Fin nE → Set Plane := fun e => (φ e).source ∩ φ e ⁻¹' (O e ∩ Sqᶜ)
  let V' : Fin nE → Set Plane := fun e =>
    (V e ∩ B e ⁻¹' Wd e) ∩ ({p | p 0 < 1 / 2} ∪ {p | L e - 1 / 2 < p 0} ∪ (V e ∩ B e ⁻¹' Wd' e))
  have hV'o : ∀ e, IsOpen (V' e) := fun e =>
    ((hBsm e).continuousOn.isOpen_inter_preimage (hVo e)
      ((φ e).isOpen_inter_preimage (hO e).1)).inter
      (((isOpen_lt (f := fun p : Plane => p 0) (g := fun _ => (1 / 2 : ℝ)) (by fun_prop)
          continuous_const).union
        (isOpen_lt (f := fun _ => L e - 1 / 2) (g := fun p : Plane => p 0) continuous_const
          (by fun_prop))).union
        ((hBsm e).continuousOn.isOpen_inter_preimage (hVo e)
          ((φ e).isOpen_inter_preimage ((hO e).1.inter hsquares.isOpen_compl))))
  have hV'ax : ∀ e, ∀ t ∈ Icc (-(1 / 2) : ℝ) (L e + 1 / 2), axisPoint t ∈ V' e := by
    intro e t ht
    obtain ⟨hmemV, hval⟩ := hBax e t ht
    have hsrc : B e (axisPoint t) ∈ (φ e).source := hval ▸ (N.seg (k e)).line_mem _ (hmid e t ht).2
    have hpt : φ e (B e (axisPoint t)) = (N.seg (k e)).point (s₀ e + c * (1 + t)) := by
      rw [hval]; rfl
    have hOe : φ e (B e (axisPoint t)) ∈ O e := hpt ▸ (hO e).2 ⟨t, ht, rfl⟩
    refine ⟨⟨hmemV, hsrc, hOe⟩, ?_⟩
    by_cases hlow : t < 1 / 2
    · exact Or.inl (Or.inl (by simpa using hlow))
    by_cases hhigh : L e - 1 / 2 < t
    · exact Or.inl (Or.inr (by simpa using hhigh))
    rw [not_lt] at hlow hhigh
    refine Or.inr ⟨hmemV, hsrc, hOe, fun hin => ?_⟩
    obtain ⟨q, p, hp, hpq⟩ := mem_iUnion.1 hin
    obtain ⟨hq, hqc⟩ := hsq q (k e) _ (hmid e t ht).2 p hp (hpt.symm.trans hpq.symm)
    refine (hed e).2.2.2.2.2 q q.2 _ hq ?_
    obtain ⟨h1, h2⟩ := abs_le.1 hqc
    change s₀ e < N.param (k e) q ∧ N.param (k e) q < s₁ e
    constructor <;> nlinarith [hlen e]
  -- one width for all bands
  have hwidth : ∀ e, ∀ᶠ w in 𝓝 (0 : ℝ), ∀ x ∈ Icc (-(1 / 2) : ℝ) (L e + 1 / 2) ×ˢ Icc (-1 : ℝ) 1,
      !₂[x.1, w * x.2] ∈ V' e := fun e =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x hx => by
      refine (Continuous.continuousAt (f := fun z : ℝ × ℝ × ℝ =>
        !₂[z.2.1, z.1 * z.2.2]) (by fun_prop)).preimage_mem_nhds ((hV'o e).mem_nhds ?_)
      simpa using hV'ax e x.1 hx.1
  obtain ⟨w, ⟨hw, hw2⟩, hw0 : (0 : ℝ) < w⟩ := (((eventually_nhdsWithin_of_eventually_nhds
    ((eventually_all.2 hwidth).and (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))) :
      ∀ᶠ w in 𝓝[>] (0 : ℝ), _)).and self_mem_nhdsWithin).exists
  let G : BandData F :=
    { numVertices := nV
      numEdges := nE
      disc := fun v => D (qV.symm v)
      band := fun e => φ e ∘ B e ∘ affineFrame 0 axisVec (w • crossVec)
      src := fun e => qV (a e)
      tgt := fun e => qV (b e)
      srcSide := fun e => side (a e) (k e)
      tgtSide := fun e => side (b e) (k e) + 2
      width := w
      length := L }
  have hA : ∀ p : Plane, affineFrame 0 axisVec (w • crossVec) p = !₂[p 0, w * p 1] := fun p => by
    ext i; fin_cases i <;> simp [affineFrame, axisVec, crossVec, mul_comm]
  have hband : ∀ e, ∀ p ∈ bandBox (L e), affineFrame 0 axisVec (w • crossVec) p ∈ V' e := by
    intro e p hp
    rw [hA]
    exact hw e (p 0, p 1) ⟨⟨hp.1.le, hp.2.1.le⟩, (abs_lt.1 hp.2.2).1.le, (abs_lt.1 hp.2.2).2.le⟩
  have hbox : ∀ l, IsOpen (bandBox l) := fun l =>
    (isOpen_lt (f := fun _ => -(1 / 2 : ℝ)) (g := fun p : Plane => p 0) continuous_const
      (by fun_prop)).inter ((isOpen_lt (f := fun p : Plane => p 0) (g := fun _ => l + 1 / 2)
        (by fun_prop) continuous_const).inter (isOpen_lt (f := fun p : Plane => |p 1|)
          (g := fun _ => (1 : ℝ)) (by fun_prop) continuous_const))
  have hstart : ∀ e, ∀ p ∈ bandBox (L e), p 0 < 1 / 2 →
      G.band e p = D (a e) (outPort (side (a e) (k e)) w p) := fun e p hp h => by
    rw [outPort_eq]
    have := hB0 e _ (hband e p hp).1.1 (by rw [hA]; simpa using h)
    rw [hA] at this
    simpa [G, hA] using this
  have hend : ∀ e, ∀ p ∈ bandBox (L e), L e - 1 / 2 < p 0 →
      G.band e p = D (b e) (inPort (side (b e) (k e) + 2) w (L e) p) := fun e p hp h => by
    rw [inPort_eq]
    have := hB1 e _ (hband e p hp).1.1 (by rw [hA]; simpa [L] using h)
    rw [hA] at this
    simpa [G, hA, L] using this
  have hport : ∀ (σ : Fin 4) (x y : ℝ), |x| < 3 / 2 → |y| < 1 →
      (1 + x) • sideVec σ + (w * y) • sideVec (σ + 1) ∈ vertexBox := fun σ x y hx hy i => by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hw0]
    have h1 := abs_sideVec_le σ i
    have h2 := abs_sideVec_le (σ + 1) i
    have h3 : |1 + x| ≤ 1 + |x| := (abs_add_le _ _).trans (by simp)
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (1 + x)),
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hw0.le (abs_nonneg y)),
      mul_le_mul_of_nonneg_left hy.le hw0.le]
  have hG : IsBandGraph o G := by
    refine ⟨hw0, hw2.le, fun e => by linarith [hL e], fun v => hD _, fun v v' hvv => ?_,
      fun e => ?_, fun e e' hne => ?_, fun e p hp h => (hstart e p hp h).trans ?_,
      fun e p hp h => (hend e p hp h).trans ?_, fun e v p hp hin => ?_⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', heq⟩
      exact hdisj _ _ (qV.symm.injective.ne hvv) p hp p' hp' heq.symm
    · refine ((N.seg (k e)).isPlaneChart.isPositivePatch.comp (φ e).open_source
        (hbox (L e)) ((hBsm e).comp (contDiff_affineFrame _ _ _).contDiffOn
          fun p hp => (hband e p hp).1.1) (fun p hp => (hband e p hp).1.2.1)
        ((hBinj e).comp (injective_affineFrame (by simp [area, axisVec, crossVec, hw0.ne'])).injOn
          fun p hp => (hband e p hp).1.1) fun p hp => ?_)
      rw [det_fderiv_comp (((hBsm e).contDiffAt ((hVo e).mem_nhds (hband e p hp).1.1))
          |>.differentiableAt (by simp))
        ((contDiff_affineFrame _ _ _).differentiable (by simp) p), det_fderiv_affineFrame]
      exact mul_pos (hBdet e _ (hband e p hp).1.1) (by simpa [area, axisVec, crossVec] using hw0)
    · refine (hOd hne).mono ?_ ?_ <;> rintro _ ⟨p, hp, rfl⟩ <;> exact (hband _ p hp).1.2.2
    · show _ = D (qV.symm (qV (a e))) _
      rw [qV.symm_apply_apply]
    · show _ = D (qV.symm (qV (b e))) _
      rw [qV.symm_apply_apply]
    · obtain ⟨q, hq, hpq⟩ := hin
      change D (qV.symm v) q = G.band e p at hpq
      have hqbox : q ∈ vertexBox := fun i => (hq i).trans_lt (by norm_num)
      by_cases hlow : p 0 < 1 / 2
      · rw [hstart e p hp hlow] at hpq
        have hpb : outPort (side (a e) (k e)) w p ∈ vertexBox := by
          rw [outPort_eq]; exact hport _ _ _ (abs_lt.2 ⟨by linarith [hp.1], by linarith⟩) hp.2.2
        have hv : qV.symm v = a e := by
          by_contra hne
          exact hdisj _ _ hne q hqbox _ hpb hpq
        rw [hv] at hpq
        refine Or.inl ⟨?_, (qV.symm_apply_eq.1 hv)⟩
        have hmem := (hD (a e)).injOn hqbox hpb hpq ▸ hq
        rw [outPort_eq] at hmem
        linarith [(abs_le.1 (abs_le_of_mem_vertexSquare hmem)).2]
      by_cases hhigh : L e - 1 / 2 < p 0
      · rw [hend e p hp hhigh] at hpq
        have hpb : inPort (side (b e) (k e) + 2) w (L e) p ∈ vertexBox := by
          rw [inPort_eq, ← mul_neg]
          exact hport _ _ _ (abs_lt.2 ⟨by linarith [hp.2.1], by linarith⟩) (by simpa using hp.2.2)
        have hv : qV.symm v = b e := by
          by_contra hne
          exact hdisj _ _ hne q hqbox _ hpb hpq
        rw [hv] at hpq
        refine Or.inr ⟨?_, (qV.symm_apply_eq.1 hv)⟩
        have hmem := (hD (b e)).injOn hqbox hpb hpq ▸ hq
        rw [inPort_eq] at hmem
        linarith [(abs_le.1 (abs_le_of_mem_vertexSquare hmem)).2]
      rcases (hband e p hp).2 with (h | h) | h
      · exact absurd (by simpa [hA] using h) hlow
      · exact absurd (by simpa [hA] using h) hhigh
      · exact absurd (show _ ∈ Sq from mem_iUnion.2 ⟨qV.symm v, q, hq, hpq⟩) h.2.2.2
  have hcenter : ∀ q, G.center (qV q) = q.1 := fun q => by
    show D (qV.symm (qV q)) 0 = _
    rw [qV.symm_apply_apply, hD0]
  refine ⟨G, qV, hG, hcenter, ?_⟩
  -- one edge follows itself
  have hedge : ∀ e (γ : Path (G.center (G.src e)) (G.center (G.tgt e))),
      (∀ τ : unitInterval, γ τ = (N.seg (k e)).point (s₀ e + τ * (s₁ e - s₀ e))) →
      G.Follows γ := by
    intro e γ h
    refine .edge e γ fun τ => ?_
    rw [h τ]
    show _ = G.edgePoint e (-1 + (L e + 2) * τ)
    set t := -1 + (L e + 2) * (τ : ℝ) with ht
    have hs : s₀ e + τ * (s₁ e - s₀ e) = s₀ e + c * (1 + t) := by
      rw [ht]; linear_combination -(τ : ℝ) * hlen e
    have hbnd : -1 ≤ t ∧ t ≤ L e + 1 := by
      constructor <;> nlinarith [τ.2.1, τ.2.2, hL e]
    rw [hs, BandData.edgePoint]
    split_ifs with h1 h2
    · show _ = D (qV.symm (qV (a e))) (quarterTurn (side (a e) (k e)) !₂[1 + t, 0])
      rw [qV.symm_apply_apply, quarterTurn_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
      exact (hDax _ _ _ (ha e) _ (abs_lt.2 ⟨by linarith, by linarith⟩)).symm
    · have hmemI : t ∈ Icc (-(1 / 2) : ℝ) (L e + 1 / 2) :=
        ⟨by linarith, by change t ≤ L e at h2; linarith⟩
      show _ = φ e (B e (affineFrame 0 axisVec (w • crossVec) !₂[t, 0]))
      rw [show affineFrame 0 axisVec (w • crossVec) !₂[t, 0] = axisPoint t by rw [hA]; simp,
        (hBax e t hmemI).2]
      rfl
    · change ¬t ≤ L e at h2
      show _ = D (qV.symm (qV (b e))) (quarterTurn (side (b e) (k e) + 2) !₂[1 + (L e - t), 0])
      rw [qV.symm_apply_apply, quarterTurn_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, sideVec_add_two,
        smul_neg, ← neg_smul]
      rw [hDax _ _ _ (hb e) _ (abs_lt.2 ⟨by linarith, by linarith⟩)]
      congr 1; linear_combination hlen e
  have : Fintype N.crossings := Fintype.ofFinite _
  intro j q q' s s' hqs hqs'
  -- forwards along a segment, by induction on the crossings between
  have main : ∀ n : ℕ, ∀ (q q' : N.crossings) (s s' : ℝ), s < s' → N.Passes j q s →
      N.Passes j q' s' →
      (Finset.univ.filter fun r : N.crossings =>
        N.Passes j r (N.param j r) ∧ s < N.param j r ∧ N.param j r < s').card ≤ n →
      ∀ γ : Path (G.center (qV q)) (G.center (qV q')),
        (∀ τ : unitInterval, γ τ = (N.seg j).point (s + τ * (s' - s))) → G.Follows γ := by
    intro n
    induction n with
    | zero =>
      intro q q' s s' hlt hq hq' hcard γ h
      have he : N.IsEdge (j, q.1, q'.1) := by
        refine ⟨q.2, q'.2, N.passes_param hq, N.passes_param hq', ?_, fun r hr t ht hbt => ?_⟩
        · rwa [N.param_eq hq, N.param_eq hq']
        · refine (Finset.card_pos.2 ⟨⟨r, hr⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            N.passes_param ht, ?_⟩⟩).ne' (Nat.le_zero.1 hcard)
          rw [N.param_eq hq, N.param_eq hq'] at hbt
          rw [N.param_eq ht]
          exact hbt
      obtain ⟨e, he'⟩ : ∃ e, ed e = (j, q.1, q'.1) :=
        ⟨eE ⟨_, he⟩, by simp [ed]⟩
      have hk : k e = j := congrArg Prod.fst he'
      have hae : q = a e := Subtype.ext (congrArg (fun x => x.2.1) he').symm
      have hbe : q' = b e := Subtype.ext (congrArg (fun x => x.2.2) he').symm
      subst hae hbe
      refine hedge e γ fun τ => ?_
      rw [h τ]
      simp only [s₀, s₁, hk, N.param_eq hq, N.param_eq hq']
    | succ n ih =>
      intro q q' s s' hlt hq hq' hcard γ h
      by_cases hnone : (Finset.univ.filter fun r : N.crossings =>
          N.Passes j r (N.param j r) ∧ s < N.param j r ∧ N.param j r < s').card ≤ n
      · exact ih q q' s s' hlt hq hq' hnone γ h
      obtain ⟨r, hr⟩ := Finset.card_pos.1 (Nat.lt_of_le_of_lt (Nat.zero_le n) (not_le.1 hnone))
      obtain ⟨-, hrp, hr1, hr2⟩ := Finset.mem_filter.1 hr
      set u := N.param j r
      have hcont : Continuous fun x : Icc (N.seg j).lo (N.seg j).hi => (N.seg j).point x :=
        continuousOn_iff_continuous_domRestrict.1 (N.seg j).continuousOn_point
      set zs : Icc (N.seg j).lo (N.seg j).hi := ⟨s, hq.1⟩
      set zs' : Icc (N.seg j).lo (N.seg j).hi := ⟨s', hq'.1⟩
      set zu : Icc (N.seg j).lo (N.seg j).hi := ⟨u, hrp.1⟩
      have es : G.center (qV q) = (N.seg j).point zs := (hcenter q).trans hq.2.symm
      have es' : G.center (qV q') = (N.seg j).point zs' := (hcenter q').trans hq'.2.symm
      have eu : G.center (qV r) = (N.seg j).point zu := (hcenter r).trans hrp.2.symm
      let γ₁ : Path (G.center (qV q)) (G.center (qV r)) :=
        ((linePath zs zu).map hcont).cast es eu
      let γ₂ : Path (G.center (qV r)) (G.center (qV q')) :=
        ((linePath zu zs').map hcont).cast eu es'
      have hsub : ∀ a' b' : ℝ, s ≤ a' → b' ≤ s' →
          ((a' = s ∧ b' = u) ∨ (a' = u ∧ b' = s')) →
          (Finset.univ.filter fun r' : N.crossings =>
            N.Passes j r' (N.param j r') ∧ a' < N.param j r' ∧ N.param j r' < b').card ≤ n := by
        intro a' b' h1 h2 hor
        refine Nat.le_of_lt_succ ((Finset.card_lt_card ?_).trans_le hcard)
        refine Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2 ⟨r, hr, fun hx => ?_⟩
        · obtain ⟨-, hx1, hx2, hx3⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx1, by linarith, by linarith⟩
        · obtain ⟨-, -, hx2, hx3⟩ := Finset.mem_filter.1 hx
          rcases hor with ⟨-, rfl⟩ | ⟨rfl, -⟩ <;> exact lt_irrefl _ (by assumption)
      refine BandData.Follows.trans
          (ih q r s u hr1 hq hrp (hsub s u le_rfl hr2.le (.inl ⟨rfl, rfl⟩))
        γ₁ fun τ => rfl) (ih r q' u s' hr2 hrp hq' (hsub u s' hr1.le le_rfl (.inr ⟨rfl, rfl⟩))
        γ₂ fun τ => rfl) ?_
      have := simplyConnectedSpace_Icc (hq.1.1.trans hq.1.2)
      have hh := (SimplyConnectedSpace.paths_homotopic (linePath zs zs')
        ((linePath zs zu).trans (linePath zu zs'))).map ⟨_, hcont⟩
      have e1 : γ = ((linePath zs zs').map hcont).cast es es' := Path.ext (funext h)
      have e2 : γ₁.trans γ₂ = (((linePath zs zu).trans (linePath zu zs')).map hcont).cast es es' :=
          by
        rw [Path.map_trans]; rfl
      rw [e1, e2]
      exact hh.pathCast es es'
  intro γ h
  rcases lt_trichotomy s s' with hlt | rfl | hgt
  · exact main _ q q' s s' hlt hqs hqs' le_rfl γ h
  · obtain rfl : q = q' := Subtype.ext (hqs.2.symm.trans hqs'.2)
    refine .refl γ ?_
    have : γ = Path.refl _ := Path.ext (funext fun τ => by
      rw [h τ]; simp [hcenter, hqs.2])
    rw [this]
  · have hsymm := main _ q' q s' s hgt hqs' hqs le_rfl γ.symm fun τ => by
      rw [Path.symm_apply, comp_apply, h]
      simp [unitInterval.coe_symm_eq]
      ring_nf
    simpa using hsymm.symm

end Network

end Canon.Skein.BandModel
