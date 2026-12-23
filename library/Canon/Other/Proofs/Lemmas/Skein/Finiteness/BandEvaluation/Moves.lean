import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece

/-!
# Squeezing and sliding split tangles

A link that carries a split tangle in a box is moved so that the tangle stays within any band
round the middle of the row that contains the strands' places. A link whose points in a box are
level and near the axis, and miss a level, slides along the axis so that its points avoid the
middle part.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Encircling

open LineKink (Space framed)

/-- The axes turned cyclically: the first axis becomes the second. -/
def axisTurn (p : Space) : Space := !₂[p 1, p 2, p 0]

/-- The turn of the axes is smooth. -/
theorem contDiff_axisTurn : ContDiff ℝ ∞ axisTurn := contDiff_euclidean.2 fun i => by
  fin_cases i
  exacts [contDiff_euclidean.1 contDiff_id 1, contDiff_euclidean.1 contDiff_id 2,
    contDiff_euclidean.1 contDiff_id 0]

/-- The turn of the axes is linear. -/
theorem fderiv_axisTurn (q v : Space) : fderiv ℝ axisTurn q v = axisTurn v := by
  let L : Space →L[ℝ] Space := LinearMap.toContinuousLinearMap
    { toFun := axisTurn
      map_add' := fun a b => by ext i; fin_cases i <;> simp [axisTurn]
      map_smul' := fun a b => by ext i; fin_cases i <;> simp [axisTurn] }
  exact DFunLike.congr_fun (L.hasFDerivAt (x := q)).fderiv v

/-- A split tangle is compact, misses the middle level and comes to the outer levels only at the
places of its row. -/
theorem SplitTangle.shape {n : ℕ} {x : Fin n → ℝ} (T : SplitTangle x) :
    IsCompact (T.lower ∪ T.upper) ∧ (∀ p ∈ T.lower ∪ T.upper, |p.2| ≤ 1 ∧ p.2 ≠ 0) ∧
      ∀ p ∈ T.lower ∪ T.upper, |p.2| = 1 → ∃ i, p.1 = x i := by
  obtain ⟨K, O, hT, hK, hO, -⟩ := T.isPlanarTangle_lower.exists_pieces
  obtain ⟨K', O', hT', hK', hO', -⟩ := T.isPlanarTangle_upper.exists_pieces
  have hlow : ∀ p ∈ T.lower, p.2 ∈ Ico (-1 : ℝ) 0 ∧ (p.2 = -1 → ∃ i, p.1 = x i) := by
    intro p hp
    rw [hT] at hp
    rcases hp with hp | hp <;> obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    · obtain ⟨hmem, hend⟩ := (hK z).2.2.2.2 p hz
      have key : p.2 = -1 ∨ p.2 = 0 → p.2 = -1 ∧ ∃ i, p.1 = x i := fun h => by
        have aux : ∀ w, p = stripEnd x Fin.elim0 (-1) 0 w → p.2 = -1 ∧ ∃ i, p.1 = x i := by
          rintro (i | i) rfl
          · exact ⟨rfl, i, rfl⟩
          · exact i.elim0
        exact (hend h).elim (aux _) (aux _)
      exact ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 fun h => by linarith [(key (.inr h)).1]⟩,
        fun h => (key (.inl h)).2⟩
    · have := (hO z).2.2 p hz
      exact ⟨⟨this.1.le, this.2⟩, fun h => absurd h this.1.ne'⟩
  have hup : ∀ p ∈ T.upper, p.2 ∈ Ioc (0 : ℝ) 1 ∧ (p.2 = 1 → ∃ i, p.1 = x i) := by
    intro p hp
    rw [hT'] at hp
    rcases hp with hp | hp <;> obtain ⟨z, hz⟩ := mem_iUnion.1 hp
    · obtain ⟨hmem, hend⟩ := (hK' z).2.2.2.2 p hz
      have key : p.2 = 0 ∨ p.2 = 1 → p.2 = 1 ∧ ∃ i, p.1 = x i := fun h => by
        have aux : ∀ w, p = stripEnd Fin.elim0 x 0 1 w → p.2 = 1 ∧ ∃ i, p.1 = x i := by
          rintro (i | i) rfl
          · exact i.elim0
          · exact ⟨rfl, i, rfl⟩
        exact (hend h).elim (aux _) (aux _)
      exact ⟨⟨lt_of_le_of_ne hmem.1 fun h => by linarith [(key (.inl h.symm)).1], hmem.2⟩,
        fun h => (key (.inr h)).2⟩
    · have := (hO' z).2.2 p hz
      exact ⟨⟨this.1, this.2.le⟩, fun h => absurd h this.2.ne⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hT, hT']
    exact (((isCompact_iUnion fun z => (hK z).1).union (isCompact_iUnion fun i => (hO i).1))).union
      ((isCompact_iUnion fun z => (hK' z).1).union (isCompact_iUnion fun i => (hO' i).1))
  · rintro p (hp | hp)
    · obtain ⟨⟨h1, h2⟩, -⟩ := hlow p hp
      exact ⟨abs_le.2 ⟨h1, by linarith⟩, h2.ne⟩
    · obtain ⟨⟨h1, h2⟩, -⟩ := hup p hp
      exact ⟨abs_le.2 ⟨by linarith, h2⟩, h1.ne'⟩
  · rintro p (hp | hp) habs
    · obtain ⟨⟨h1, h2⟩, he⟩ := hlow p hp
      rw [abs_of_neg h2] at habs
      exact he (by linarith)
    · obtain ⟨⟨h1, h2⟩, he⟩ := hup p hp
      rw [abs_of_pos h1] at habs
      exact he habs

/-- A number under which a real function stays on a compact set. -/
theorem exists_lt_one_of_isCompact {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {f : X → ℝ} (hf : Continuous f) (h : ∀ p ∈ S, f p < 1) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∀ p ∈ S, f p ≤ r := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ⟨le_rfl, one_pos⟩, fun p hp => hp.elim⟩
  · obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn hne hf.continuousOn
    exact ⟨max (f p) 0, ⟨le_max_right _ _, max_lt (h p hp) one_pos⟩,
      fun q hq => (hmax hq).trans (le_max_left _ _)⟩

/-- An increasing change of the line, the identity from three quarters on, that brings
`[-5/8, 5/8]` within `ρ`. -/
theorem exists_compression {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) (3 / 4)) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, 0 < deriv G t) ∧ (∀ t, 3 / 4 ≤ |t| → G t = t) ∧
      ∀ t, |t| ≤ 5 / 8 → |G t| ≤ ρ := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_move_point (p := 0) (q := 3 / 4) (x := 5 / 8) (y := ρ)
    ⟨by norm_num, by norm_num⟩ ⟨hρ0, hρ1⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_move_point (p := -(3 / 4)) (q := 0) (x := -(5 / 8))
    (y := -ρ) ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
  refine ⟨f ∘ g, f1.comp g1, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [((f1.differentiable (by simp) _).hasDerivAt.comp t
      (g1.differentiable (by simp) t).hasDerivAt).deriv]
    exact mul_pos (f2 _) (g2 t)
  · rw [comp_apply, g3 t fun h => ?_, f3 t fun h => ?_] <;>
      · rw [le_abs] at ht
        rcases ht with ht | ht <;> linarith [h.1, h.2]
  · have hm : Monotone (f ∘ g) :=
      (strictMono_of_deriv_pos f2).monotone.comp (strictMono_of_deriv_pos g2).monotone
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    refine abs_le.2 ⟨le_trans ?_ (hm h1), (hm h2).trans ?_⟩
    · rw [comp_apply, g4, f3 (-ρ) fun h => by linarith [h.1]]
    · rw [comp_apply, g3 (5 / 8) fun h => by linarith [h.2], f4]

/-- An increasing change of the levels, the identity from three quarters on, that opens a gap at
`5/13` to the middle part up to `23/39`. -/
theorem exists_opening {η : ℝ} (hη : 0 < η) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, 3 / 4 ≤ |t| → ψ t = t) ∧
      ∀ t, |t| < 1 → η ≤ |t - 5 / 13| → 23 / 39 ≤ |ψ t| ∧ |ψ t| < 1 := by
  set d := min η (1 / 13)
  have hd : 0 < d := lt_min hη (by norm_num)
  have hd1 : d ≤ 1 / 13 := min_le_right _ _
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_move_point (p := 5 / 13) (q := 3 / 4) (x := 5 / 13 + d)
    (y := 23 / 39) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_move_point (p := -(3 / 4)) (q := 5 / 13) (x := 5 / 13 - d)
    (y := -(23 / 39)) ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
  have hfm := strictMono_of_deriv_pos f2
  have hgm := strictMono_of_deriv_pos g2
  have hout : ∀ t, 3 / 4 ≤ |t| → f (g t) = t := fun t ht => by
    rw [g3 t fun h => ?_, f3 t fun h => ?_] <;>
      · rw [le_abs] at ht
        rcases ht with ht | ht <;> linarith [h.1, h.2]
  refine ⟨f ∘ g, f1.comp g1, fun t => ?_, hout, fun t ht hgap => ?_⟩
  · rw [((f1.differentiable (by simp) _).hasDerivAt.comp t
      (g1.differentiable (by simp) t).hasDerivAt).deriv]
    exact mul_pos (f2 _) (g2 t)
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have hlt : |f (g t)| < 1 := by
    have h1 := (hfm.comp hgm) ht1
    have h2 := (hfm.comp hgm) ht2
    simp only [comp_apply] at h1 h2
    rw [hout 1 (by norm_num)] at h2
    rw [hout (-1) (by norm_num)] at h1
    exact abs_lt.2 ⟨h1, h2⟩
  refine ⟨?_, hlt⟩
  rw [comp_apply, le_abs]
  have hgap' : d ≤ |t - 5 / 13| := (min_le_left _ _).trans hgap
  rcases le_abs.1 hgap' with h | h
  · left
    rw [g3 t fun hh => by linarith [hh.2]]
    exact f4 ▸ hfm.monotone (by linarith)
  · right
    have : g t ≤ -(23 / 39) := g4 ▸ hgm.monotone (by linarith)
    rw [f3 (g t) fun hh => by linarith [hh.1]]
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M} {φ : Space → M}

/-- Turning the axes of a positive embedding keeps it positive. -/
theorem isPositiveEmbedding_comp_axisTurn (hφ : IsPositiveEmbedding o φ) :
    IsPositiveEmbedding o (φ ∘ axisTurn) := by
  refine hφ.comp_of_det_pos contDiff_axisTurn (fun p q h => ?_) fun q => ?_
  · have h0 := congrArg (fun r : Space => r 2) h
    have h1 := congrArg (fun r : Space => r 0) h
    have h2 := congrArg (fun r : Space => r 1) h
    simp only [axisTurn] at h0 h1 h2
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  · rw [Matrix.det_fin_three]
    simp [Matrix.of_apply, fderiv_axisTurn]
    simp [axisTurn]

/-- A framed point of turned axes, as one of the axes before. -/
theorem framed_comp_axisTurn (hφ : IsPositiveEmbedding o φ) (q : Space × Space) :
    framed I (φ ∘ axisTurn) q = framed I φ (axisTurn q.1, axisTurn q.2) := by
  rw [framed, framed, tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
    (contDiff_axisTurn.contMDiff.mdifferentiableAt (by simp))]
  refine congrArg (tangentMap (𝓡 3) I φ) (TotalSpace.ext rfl (heq_of_eq ?_))
  rw [tangentMap, mfderiv_eq_fderiv]
  exact fderiv_axisTurn q.1 q.2

/-- Every framed point over the image of a positive embedding comes from space. -/
theorem exists_framed_eq (hφ : IsPositiveEmbedding o φ) {z : TangentBundle I M} {p : Space}
    (hp : z.proj = φ p) : ∃ v, z = framed I φ (p, v) := by
  obtain ⟨y, x⟩ := z
  obtain rfl : y = φ p := hp
  obtain ⟨v, hv⟩ := (hφ.bijective_mfderiv p).surjective x
  exact ⟨v, TotalSpace.ext rfl (heq_of_eq hv.symm)⟩

/-- A link holds in any box the framed points of space that go to it. -/
theorem holdsInBox_preimage (hφ : IsPositiveEmbedding o φ) (L : FramedLink I M) :
    HoldsInBox φ {z ∈ L.support | z.proj ∉ φ '' modelBox}
      {q | q.1 ∈ modelBox ∧ framed I φ q ∈ L.support} L := by
  refine ⟨Set.disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ hb
    exact hz.2 hb
  · ext z
    constructor
    · intro hz
      by_cases hb : z.proj ∈ φ '' modelBox
      · obtain ⟨p, hp, hpz⟩ := hb
        obtain ⟨v, rfl⟩ := exists_framed_eq hφ hpz.symm
        exact .inr ⟨(p, v), ⟨⟨hp, hz⟩, hp⟩, rfl⟩
      · exact .inl ⟨hz, hb⟩
    · rintro (hz | ⟨q, ⟨⟨-, hq⟩, -⟩, rfl⟩)
      exacts [hz.1, hq]

variable [T2Space M]

/-- **Squeeze.** A link whose points in a box belong to a split tangle moves within the box so
that they lie within `ρ` of the middle of the row, vertically framed in the middle plane and
away from the middle level. -/
theorem exists_squeezeTangle (hφ : IsPositiveEmbedding o φ) (L : FramedLink I M) {n : ℕ}
    {x : Fin n → ℝ} (T : SplitTangle x) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) (3 / 4))
    (hx : ∀ i, |x i| < ρ)
    (hQ : ∀ q : Space × Space, q.1 ∈ modelBox → framed I φ q ∈ L.support → q ∈ T.framedPoints) :
    ∃ η > 0, ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ ∀ z ∈ L'.support,
      (z ∈ L.support ∧ z.proj ∉ φ '' modelBox) ∨
        ∃ u τ, |u| ≤ ρ ∧ η ≤ |τ| ∧ |τ| < 1 ∧ z = framed I φ (!₂[u, τ, 0], vertical) := by
  obtain ⟨hcpt, hlev, hends⟩ := T.shape
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_lt_one_of_isCompact
    (hcpt.inter_right (isClosed_le continuous_const continuous_fst.abs) :
      IsCompact ((T.lower ∪ T.upper) ∩ {p : ℝ × ℝ | ρ ≤ |p.1|}))
    continuous_snd.abs fun p hp => lt_of_le_of_ne (hlev p hp.1).1 fun h => by
      obtain ⟨i, hi⟩ := hends p hp.1 h
      have := hp.2
      simp only [mem_ofPred_eq, hi] at this
      linarith [hx i]
  obtain ⟨s, ⟨-, hs1⟩, hs⟩ := exists_lt_one_of_isCompact hcpt
    (f := fun p : ℝ × ℝ => 1 - |p.2|) (by fun_prop) fun p hp => by
      have := abs_pos.2 (hlev p hp).2
      linarith
  obtain ⟨G, hG, hG', hGout, hGρ⟩ := exists_compression hρ
  set c := r ^ 2 with hc
  have hc1 : c < 1 := by rw [hc]; nlinarith
  set g := levelShift (-1) 0 c G with hg
  set R := max (3 / 4) (((c + 2) / 3 + 1) / 2)
  have hφ' := isPositiveEmbedding_comp_axisTurn hφ
  obtain ⟨L', hiso, hL'⟩ := (holdsInBox_preimage hφ' L).exists_move hφ' (g := g)
    (contDiff_levelShift _ _ _ hG) (isCompact_closedCube R)
    (fun p hp i => (hp i).trans_lt (max_lt (by norm_num) (by linarith)))
    (fun t q hq => levelShift_eq_self hc1 hGout t hq)
    (injective_levelShift hG hG') (injective_fderiv_levelShift hG hG')
    (fun q => by ext i; fin_cases i <;> simp [g, levelShift, Real.smoothTransition.zero])
  refine ⟨1 - s, sub_pos.2 hs1, L', hiso, fun z hz => ?_⟩
  rcases hL'.2.subset hz with ⟨hzL, hzb⟩ | ⟨q', ⟨⟨q, ⟨⟨hqb, hqL⟩, -⟩, rfl⟩, -⟩, rfl⟩
  · refine .inl ⟨hzL, fun h => hzb ?_⟩
    obtain ⟨p, hp, hpz⟩ := h
    refine ⟨!₂[p 2, p 0, p 1], fun i => by fin_cases i <;> simpa using hp _, hpz ▸ ?_⟩
    show φ _ = φ p
    congr 1
    ext i
    fin_cases i <;> simp [axisTurn]
  -- a point of the tangle
  rw [framed_comp_axisTurn hφ] at hqL ⊢
  obtain ⟨⟨htan, h2, hv⟩, -⟩ : (axisTurn q.1, axisTurn q.2) ∈ T.framedPoints ∧ True :=
    ⟨hQ _ (fun i => by fin_cases i <;> simpa [axisTurn] using hqb _) hqL, trivial⟩
  simp only [axisTurn] at htan h2 hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at htan h2
  set u := q.1 1
  set τ := q.1 2
  set κ := Real.smoothTransition 1 * tubeCutoff (-1) 0 c q.1 with hκ
  have hv' : q.2 = !₂[1, 0, 0] := by
    have e := fun i => congrArg (fun y : Space => y i) hv
    ext i
    fin_cases i
    · simpa [vertical] using e 2
    · simpa [vertical] using e 0
    · simpa [vertical] using e 1
  have hpt : g 1 q.1 = !₂[0, u + κ * (G u - u), τ] := by
    ext i
    fin_cases i <;> simp [g, levelShift, h2, u, τ, hκ]
  have hder : fderiv ℝ (g 1) q.1 q.2 = q.2 := by
    have hd := (((contDiff_levelShift (-1) 0 c hG).comp
      ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).differentiable
        (by simp) q.1).hasFDerivAt
    refine (hd.hasLineDerivAt q.2).unique ?_
    set F : ℝ → ℝ := fun y => Real.smoothTransition 1 *
      (Real.smoothTransition ((y - -1) / ((0 - -1) / 2)) *
        Real.smoothTransition (((c + 2) / 3 - y) / ((1 - c) / 3))) * (G u - u)
    have hF : Differentiable ℝ F := by
      have := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      fun_prop
    have hsq : HasDerivAt (fun h : ℝ => h ^ 2 + τ ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).add_const (τ ^ 2)
    have e : (fun h : ℝ => g 1 (q.1 + h • q.2)) = fun h => !₂[0, u, τ] +
        h • (!₂[1, 0, 0] : Space) + F (h ^ 2 + τ ^ 2) • (!₂[0, 1, 0] : Space) := by
      funext h
      ext i
      fin_cases i <;> simp [g, levelShift, tubeCutoff, axisRadiusSq, hv', h2, u, τ, F]
    show HasDerivAt (fun h : ℝ => g 1 (q.1 + h • q.2)) q.2 0
    rw [e, hv']
    refine ((((hasDerivAt_id (0 : ℝ)).smul_const (!₂[1, 0, 0] : Space)).const_add
      (!₂[0, u, τ] : Space)).add
        (((hF _).hasDerivAt.comp 0 hsq).smul_const (!₂[0, 1, 0] : Space))).congr_deriv ?_
    simp
  have hτ : |τ| < 1 := hqb 2
  refine .inr ⟨u + κ * (G u - u), τ, ?_, ?_, hτ, ?_⟩
  · have hκ' : κ ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (tubeCutoff_mem _ _ _ _).1,
        mul_le_one₀ (Real.smoothTransition.le_one _) (tubeCutoff_mem _ _ _ _).1
          (tubeCutoff_mem _ _ _ _).2⟩
    obtain ⟨hG1, hG2⟩ := abs_le.1 (hGρ u (T.abs_fst_le _ htan))
    by_cases hu : |u| ≤ ρ
    · obtain ⟨hu1, hu2⟩ := abs_le.1 hu
      rw [abs_le]
      constructor <;> nlinarith [hκ'.1, hκ'.2]
    · have hτr : |τ| ≤ r := hr _ ⟨htan, (not_le.1 hu).le⟩
      have : κ = 1 := by
        have hrad : axisRadiusSq q.1 ≤ c := by
          simp only [axisRadiusSq, h2, hc]
          nlinarith [sq_abs τ, abs_nonneg τ]
        have h0 : 0 ≤ axisRadiusSq q.1 := add_nonneg (sq_nonneg _) (sq_nonneg _)
        rw [hκ, tubeCutoff, Real.smoothTransition.one, Real.smoothTransition.one_of_one_le,
          Real.smoothTransition.one_of_one_le, one_mul, one_mul]
        · rw [one_le_div (by linarith)]; linarith
        · rw [one_le_div (by norm_num)]; linarith
      rw [this, one_mul, add_sub_cancel]
      exact abs_le.2 ⟨hG1, hG2⟩
  · linarith [hs _ htan]
  · show framed I φ (axisTurn (g 1 q.1), axisTurn (fderiv ℝ (g 1) q.1 q.2)) = _
    rw [hpt, hder, hv']
    refine congrArg (framed I φ) (Prod.ext ?_ ?_)
    · ext i
      fin_cases i <;> simp [axisTurn]
    · ext i
      fin_cases i <;> simp [axisTurn, vertical]

/-- **Slide.** A link whose points in a box are level, near the axis and off the level `5/13`
moves within the box so that they keep their places across the axis and leave the middle part. -/
theorem exists_slideApart (hφ : IsPositiveEmbedding o φ) (L : FramedLink I M) {η : ℝ} (hη : 0 < η)
    (hQ : ∀ q : Space × Space, q.1 ∈ modelBox → framed I φ q ∈ L.support →
      axisRadiusSq q.1 ≤ 1 / 2 ∧ q.2 1 = 0 ∧ η ≤ |q.1 1 - 5 / 13|) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ ∀ z ∈ L'.support,
      (z ∈ L.support ∧ z.proj ∉ φ '' modelBox) ∨
        ∃ (q : Space × Space) (τ : ℝ), q.1 ∈ modelBox ∧ framed I φ q ∈ L.support ∧
          23 / 39 ≤ |τ| ∧ |τ| < 1 ∧ z = framed I φ (!₂[q.1 0, τ, q.1 2], q.2) := by
  obtain ⟨ψ, hψ, hψ', hout, hgap⟩ := exists_opening hη
  obtain ⟨L', hiso, hL'⟩ := (holdsInBox_preimage hφ L).exists_moveLevels_all hφ
    (c := 1 / 2) (by norm_num) (fun q hq => ⟨(hQ q hq.1 hq.2).1, (hQ q hq.1 hq.2).2.1⟩)
    hψ hψ' hout
  refine ⟨L', hiso, fun z hz => ?_⟩
  rcases hL'.2.subset hz with hC | ⟨q', ⟨⟨q, ⟨hqb, hqL⟩, rfl⟩, -⟩, rfl⟩
  · exact .inl hC
  · obtain ⟨h1, h2⟩ := hgap (q.1 1) (hqb 1) (hQ q hqb hqL).2.2
    exact .inr ⟨q, ψ (q.1 1), hqb, hqL, h1, h2, rfl⟩

end Canon.Skein.Encircling
