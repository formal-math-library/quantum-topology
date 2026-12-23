import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Innermost
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Push
import Canon.Other.Proofs.Lemmas.Skein.TangleMap

/-!
# Removing an empty back piece

An empty back piece on an interior edge is pushed across the edge by a motion of the surface that
is fixed near the boundary. The diagram stays transverse, and its shadow meets the skeleton in
fewer points.

## Main results

* `Canon.IdealTriangulation.IsEmptyBackPiece.exists_family_fewer`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- The strands of a moved tangle are the moved strands. -/
lemma Skein.Tangle.strandShadow_map (α : Tangle S.punctured)
    (ψ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured) (c : Fin α.numLoops ⊕ Fin α.numArcs) :
    (α.map ψ).strandShadow c = fun t => (ψ (strandPos α c t) : S.carrier) := by
  rcases c with i | i <;> rfl

namespace IdealTriangulation

variable {T : IdealTriangulation S} {α : Tangle S.punctured}
  {c : Fin α.numLoops ⊕ Fin α.numArcs} {a b : ℝ} {p : Fin T.numFaces × Fin 3}
  {z : ℝ → EuclideanPlane}

/-- A back piece, on the surface, runs through no point twice. -/
lemma IsBackPiece.injOn_strandPos (h : T.IsTransverseTangle α) (hα : α.IsEmbeddedDiagram)
    (hz : T.IsBackPiece α c a b p z) : InjOn (strandPos α c) (Icc a b) := by
  intro x hx y hy e
  have e' : T.face p.1 (z x) = T.face p.1 (z y) := by
    rw [hz.face_eq x hx, hz.face_eq y hy]
    exact congrArg Subtype.val e
  refine h.injOn_piece hα hz.toIsPiece hx hy ?_
  have hcase : ∀ {t}, t ∈ Icc a b →
      z t ∈ stdTriangleInterior ∨ z t ∈ stdTriangleSide p.2 := fun {t} ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    exacts [.inr hz.left_side, .inr hz.right_side, .inl (hz.mapsTo ht')]
  rcases hcase hx with h₁ | h₁
  · exact ((T.eq_of_face_eq_interior (hz.mem_stdTriangle hy) h₁ e'.symm).2).symm
  · rcases hcase hy with h₂ | h₂
    · exact (T.eq_of_face_eq_interior (hz.mem_stdTriangle hx) h₂ e').2
    · exact (T.face_side p.1 p.2).injOn h₁ h₂ e'

/-- **An empty back piece on an interior edge is pushed across it.** -/
theorem IsEmptyBackPiece.exists_family_fewer (hz : T.IsEmptyBackPiece α c a b p z)
    (h : T.IsTransverseTangle α) (hα : α.IsEmbeddedDiagram)
    (hloop : ∀ l, ∃ t, α.strandShadow (.inl l) t ∈ T.skeleton)
    (hi : (T.edge (T.side p.1 p.2)).IsInterior) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      T.IsTransverseTangle (α.map (Φ 1)) ∧
      ((α.map (Φ 1)).surfaceShadow ∩ T.skeleton).ncard < (α.surfaceShadow ∩ T.skeleton).ncard := by
  classical
  obtain ⟨hz, hempty⟩ := hz
  set E := T.side p.1 p.2
  obtain ⟨B, -⟩ := T.exists_sideBand hi isOpen_univ (subset_univ _)
  obtain ⟨hEa, hEb⟩ := hz.left_mem_inner
  have hline : ∀ {x}, x ∈ (T.edge E).inner → x = B.toFun ((B.coord x).1, 0) := fun {x} hx => by
    rw [← B.range_line] at hx
    obtain ⟨s, rfl⟩ := hx
    rw [B.coord_toFun]
  set sP := (B.coord (α.strandShadow c a)).1
  set sQ := (B.coord (α.strandShadow c b)).1
  have hP : α.strandShadow c a = B.toFun (sP, 0) := hline hEa
  have hQ : α.strandShadow c b = B.toFun (sQ, 0) := hline hEb
  have hab := hz.lt
  have hsub := hz.subset_times
  -- the piece
  set γ : ∀ d : Fin α.numLoops ⊕ Fin α.numArcs, ℝ → S.punctured := fun d => strandPos α d
  have hγ : ∀ d, ContinuousOn (γ d) (times d) := fun d => (contMDiffOn_strandPos d).continuousOn
  set π : ℝ → S.punctured := fun r => γ c (a + r * (b - a))
  have haff : MapsTo (fun r => a + r * (b - a)) (Icc (0 : ℝ) 1) (Icc a b) := fun r hr => by
    constructor <;> nlinarith [hr.1, hr.2]
  have haff' : MapsTo (fun r => a + r * (b - a)) (Ioo (0 : ℝ) 1) (Ioo a b) := fun r hr => by
    constructor <;> nlinarith [hr.1, hr.2]
  have hπc : ContinuousOn π (Icc 0 1) := (hγ c).comp (by fun_prop) (haff.mono_right hsub)
  have hπi : InjOn π (Icc 0 1) := fun r hr r' hr' e => by
    have := hz.injOn_strandPos h hα (haff hr) (haff hr') e
    exact mul_right_cancel₀ (sub_pos.2 hab).ne' (by linarith)
  have hπ0 : π 0 = B.toPunctured (sP, 0) := Subtype.ext (by
    show α.strandShadow c (a + 0 * (b - a)) = B.toFun (sP, 0)
    rw [zero_mul, add_zero, hP])
  have hπ1 : π 1 = B.toPunctured (sQ, 0) := Subtype.ext (by
    show α.strandShadow c (a + 1 * (b - a)) = B.toFun (sQ, 0)
    rw [one_mul, add_sub_cancel, hQ])
  obtain ⟨k, l, hk, hl, hga, hgb⟩ := hz.exists_sides
  obtain rfl : k = p.2 := by_contra fun hne => (disjoint_stdTriangleSide hne
    ).notMem_of_mem_left hk hz.left_side
  obtain rfl : l = p.2 := by_contra fun hne => (disjoint_stdTriangleSide hne
    ).notMem_of_mem_left hl hz.right_side
  have hina : a ∈ innerTimes c := mem_innerTimes_of_isInterior hz.left_mem hi hEa
  have hinb : b ∈ innerTimes c := mem_innerTimes_of_isInterior hz.right_mem hi hEb
  have hγc : ∀ {t}, t ∈ innerTimes c → ContinuousAt (α.strandShadow c) t := fun ht =>
    (contMDiffAt_strandShadow ht).continuousAt
  have hpush : ∀ {t₀ : ℝ} {L : Filter ℝ}, L ≤ 𝓝 t₀ → t₀ ∈ innerTimes c →
      α.strandShadow c t₀ ∈ range B.toFun →
      (∀ᶠ u in L, α.strandShadow c u ∈ T.face p.1 '' stdTriangleSector p.2) →
      ∀ᶠ u in L, ∃ w : ℝ × ℝ, 0 < w.2 ∧ γ c u = B.toPunctured w := by
    intro t₀ L hL ht₀ hr hs
    filter_upwards [hs, (B.eventually_toFun_coord (hγc ht₀) hr).filter_mono hL] with u hu e
    exact ⟨_, B.zero_lt_snd_of_mem_sector (e.symm ▸ hu), Subtype.ext e.symm⟩
  -- the rest of the shadow
  let K : Fin α.numLoops ⊕ Fin α.numArcs → Set ℝ := fun d =>
    if d = c then Sum.elim (fun _ => Icc b (a + 1)) (fun _ => Icc 0 a ∪ Icc b 1) d else Icc 0 1
  have hK : ∀ d, IsCompact (K d) ∧ K d ⊆ times d := fun d => by
    simp only [K]
    split_ifs with e
    · subst e
      rcases d with i | i
      · exact ⟨isCompact_Icc, subset_univ _⟩
      · exact ⟨isCompact_Icc.union isCompact_Icc, union_subset
          (Icc_subset_Icc le_rfl hz.left_mem.2) (Icc_subset_Icc hz.right_mem.1 le_rfl)⟩
    · refine ⟨isCompact_Icc, ?_⟩
      rcases d with i | i
      exacts [subset_univ _, subset_rfl]
  set X : Set S.punctured := ⋃ d, γ d '' K d
  have hXc : IsClosed X := (isCompact_iUnion fun d =>
    (hK d).1.image_of_continuousOn ((hγ d).mono (hK d).2)).isClosed
  have hmemX : ∀ {d u}, u ∈ K d → γ d u ∈ X := fun {d u} hu =>
    mem_iUnion.2 ⟨d, mem_image_of_mem _ hu⟩
  have hsame : ∀ {d u v}, u ∈ times d → v ∈ times c → γ d u = γ c v →
      d = c ∧ ∃ m : ℤ, u = v + m ∧ (c.isRight → m = 0) := by
    intro d u v hu hv e
    have hsupp : ∀ {j : Fin α.numLoops ⊕ Fin α.numArcs} {t}, t ∈ times j →
        α.strands j t ∈ α.support := fun {j t} ht => by
      rcases j with i | i
      exacts [.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩),
        .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)]
    obtain ⟨he, m, hm, hmr⟩ := α.isTangle_strands.sameTime_of_proj_eq hv hu
      (hα.injOn_fst (mem_image_of_mem _ (hsupp hv)) (mem_image_of_mem _ (hsupp hu)) e.symm)
    exact ⟨he.symm, m, hm, hmr⟩
  have hXa : Disjoint X (π '' Ioo 0 1) := by
    rw [disjoint_left]
    rintro _ hx ⟨r, hr, rfl⟩
    obtain ⟨d, u, hu, e⟩ := mem_iUnion.1 hx
    obtain ⟨rfl, m, hum, hm⟩ := hsame ((hK d).2 hu) (hsub (haff (Ioo_subset_Icc_self hr))) e
    obtain ⟨h₁, h₂⟩ := haff' hr
    simp only [K, if_true] at hu
    rcases d with i | i
    · simp only [Sum.elim_inl] at hu
      have hm₀ : (0 : ℝ) < m := by linarith [hu.1]
      have hm₁ : (m : ℝ) < 1 := by linarith [hu.2]
      norm_cast at hm₀ hm₁
      omega
    · rw [hm rfl, Int.cast_zero, add_zero] at hum
      simp only [Sum.elim_inr] at hu
      rcases hu with hu | hu
      · linarith [hu.2]
      · linarith [hu.1]
  have hcover : ∀ d, ∀ u ∈ times d, γ d u ∈ π '' Icc 0 1 ∪ X := by
    intro d u hu
    have hπ : ∀ {v}, v ∈ Icc a b → γ c v ∈ π '' Icc 0 1 := fun {v} hv =>
      ⟨(v - a) / (b - a), ⟨div_nonneg (by linarith [hv.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hv.2])⟩, by
        show γ c _ = γ c v
        rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel]⟩
    by_cases hd : d = c
    · subst hd
      rcases d with i | i
      · set v := toIcoMod (zero_lt_one' ℝ) a u
        have hv : v ∈ Ico a (a + 1) := toIcoMod_mem_Ico _ _ _
        have he : γ (.inl i) u = γ (.inl i) v := by
          refine Subtype.ext ?_
          show α.strandShadow (.inl i) u = α.strandShadow (.inl i) v
          rw [← α.strandShadow_add_intCast (c := .inl i) (m := toIcoDiv (zero_lt_one' ℝ) a u)
            (by simp) v]
          simp [v, toIcoMod]
        rw [he]
        rcases le_or_gt v b with hvb | hvb
        · exact .inl (hπ ⟨hv.1, hvb⟩)
        · exact .inr (hmemX (by simp only [K, if_true, Sum.elim_inl]; exact ⟨hvb.le, hv.2.le⟩))
      · rcases le_or_gt u a with hua | hua
        · exact .inr (hmemX (by simp only [K, if_true, Sum.elim_inr]; exact .inl ⟨hu.1, hua⟩))
        rcases le_or_gt u b with hub | hub
        · exact .inl (hπ ⟨hua.le, hub⟩)
        · exact .inr (hmemX (by simp only [K, if_true, Sum.elim_inr]; exact .inr ⟨hub.le, hu.2⟩))
    · rcases d with i | i
      · refine .inr ?_
        have he : γ (.inl i) u = γ (.inl i) (Int.fract u) := by
          refine Subtype.ext ?_
          show α.strandShadow (.inl i) u = α.strandShadow (.inl i) (Int.fract u)
          rw [← α.strandShadow_add_intCast (c := .inl i) (m := ⌊u⌋) (by simp) (Int.fract u),
            Int.fract_add_floor]
        rw [he]
        exact hmemX (by
          simp only [K, if_neg hd]
          exact ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)
      · exact .inr (hmemX (by simp only [K, if_neg hd]; exact hu))
  -- nothing of it lies between the ends
  have hseg : ∀ s ∈ uIcc sP sQ, B.toPunctured (s, 0) ∈ X → s = sP ∨ s = sQ := by
    intro s hs hx
    by_contra! hne
    obtain ⟨θ, -, hθm, hθr, hθ⟩ := B.toHalfBand.exists_lift_line
    have hsides : ∀ {y : EuclideanPlane} {u : ℝ}, y ∈ stdTriangleSide p.2 →
        T.face p.1 y = B.toFun (u, 0) → y = sidePath p.2 (θ u) := fun {y u} hy e => by
      rw [← hθ u]
      exact (T.face_side p.1 p.2).injOn hy (B.toHalfBand.lift_mem_side u)
        (e.trans (B.toHalfBand.face_lift (z := (u, 0)) le_rfl).symm)
    have hza : z a = sidePath p.2 (θ sP) :=
      hsides hz.left_side ((hz.face_eq a (left_mem_Icc.2 hab.le)).trans hP)
    have hzb : z b = sidePath p.2 (θ sQ) :=
      hsides hz.right_side ((hz.face_eq b (right_mem_Icc.2 hab.le)).trans hQ)
    refine hempty (sidePath p.2 (θ s)) ?_ ?_
    · have hs' : θ s ∈ openSegment ℝ (θ sP) (θ sQ) := by
        have h₁ : sP ≠ sQ := fun e => hne.1 (by rwa [e, uIcc_self, ← e] at hs)
        rw [openSegment_eq_Ioo' (hθm.injective.ne h₁), ← hθm.monotone.map_min,
          ← hθm.monotone.map_max]
        refine ⟨hθm (hs.1.lt_of_ne fun e => ?_), hθm (hs.2.lt_of_ne fun e => ?_)⟩
        · rcases min_choice sP sQ with hc | hc <;> rw [hc] at e
          exacts [hne.1 e.symm, hne.2 e.symm]
        · rcases max_choice sP sQ with hc | hc <;> rw [hc] at e
          exacts [hne.1 e, hne.2 e]
      rw [openSegment_eq_image] at hs' ⊢
      obtain ⟨r, hr, e⟩ := hs'
      refine ⟨r, hr, ?_⟩
      simp only [hza, hzb, sidePath_combination]
      rw [← e]
      rfl
    · obtain ⟨d, u, hu, e⟩ := mem_iUnion.1 hx
      rw [← hθ s, show T.face p.1 (B.toHalfBand.lift (s, 0)) = B.toFun (s, 0) from
        B.toHalfBand.face_lift (z := (s, 0)) le_rfl]
      exact mem_surfaceShadow_iff.2 ⟨d, u, (hK d).2 hu, congrArg Subtype.val e⟩
  -- at the ends the rest comes from below
  have hends : ∀ s ∈ ({sP, sQ} : Set ℝ), ∀ᶠ w in 𝓝 (s, (0 : ℝ)),
      B.toPunctured w ∈ X → w = (s, 0) ∨ w.2 < 0 := by
    intro s hs
    obtain ⟨τ, hτ, hτs, hτi, hgerm⟩ : ∃ τ, τ ∈ Icc a b ∧ α.strandShadow c τ = B.toFun (s, 0) ∧
        τ ∈ innerTimes c ∧ ∀ᶠ u in 𝓝 τ, u ∈ Ioo a b ∨ u = τ ∨
          ∃ q ≠ p, α.strandShadow c u ∈ T.face q.1 '' stdTriangleSector q.2 := by
      rcases hs with rfl | hs
      · obtain ⟨q₁, q₂, hne, -, -, hl', hr'⟩ := h.crossesAt hz.left_mem hi hEa
        have hq : q₁ ≠ p := fun e => by
          obtain ⟨u, hu, hu'⟩ := (hr'.and hga).exists
          exact hne (e.trans (T.eq_of_mem_image_sector (p := q₂) (q := p) hu hu').symm)
        refine ⟨a, left_mem_Icc.2 hab.le, hP, hina, ?_⟩
        filter_upwards [eventually_nhdsWithin_iff.1 hl', eventually_lt_nhds hab] with u hu hub
        rcases lt_trichotomy u a with h₁ | h₁ | h₁
        exacts [.inr (.inr ⟨q₁, hq, hu h₁⟩), .inr (.inl h₁), .inl ⟨h₁, hub⟩]
      · obtain rfl := mem_singleton_iff.1 hs
        obtain ⟨q₁, q₂, hne, -, -, hl', hr'⟩ := h.crossesAt hz.right_mem hi hEb
        have hq : q₂ ≠ p := fun e => by
          obtain ⟨u, hu, hu'⟩ := (hl'.and hgb).exists
          exact hne ((T.eq_of_mem_image_sector (p := q₁) (q := p) hu hu').trans e.symm)
        refine ⟨b, right_mem_Icc.2 hab.le, hQ, hinb, ?_⟩
        filter_upwards [eventually_nhdsWithin_iff.1 hr', eventually_gt_nhds hab] with u hu hau
        rcases lt_trichotomy u b with h₁ | h₁ | h₁
        exacts [.inl ⟨hau, h₁⟩, .inr (.inl h₁), .inr (.inr ⟨q₂, hq, hu h₁⟩)]
    have hτt : τ ∈ times c := hsub hτ
    obtain ⟨ε₀, hε₀, hε⟩ := Metric.eventually_nhds_iff.1
      ((hgerm.and ((isOpen_innerTimes c).eventually_mem hτi)))
    set ε := min (ε₀ / 2) (1 / 4)
    have hε' : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
    have hnear : ∀ u ∈ Icc (τ - ε) (τ + ε), (u ∈ Ioo a b ∨ u = τ ∨
        ∃ q ≠ p, α.strandShadow c u ∈ T.face q.1 '' stdTriangleSector q.2) ∧ u ∈ times c :=
      fun u hu => (hε (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1, hu.2, min_le_left (ε₀ / 2) (1 / 4 : ℝ)])).imp_right
          (fun h => innerTimes_subset_times c h)
    -- away from the time the rest misses the point
    let K' : Fin α.numLoops ⊕ Fin α.numArcs → Set ℝ := fun d =>
      if d = c then Sum.elim (fun _ => Icc (τ + ε) (τ + 1 - ε))
        (fun _ => Icc 0 1 \ Ioo (τ - ε) (τ + ε)) d
      else Icc 0 1
    have hK' : ∀ d, IsCompact (K' d) ∧ K' d ⊆ times d := fun d => by
      simp only [K']
      split_ifs
      · rcases d with i | i
        exacts [⟨isCompact_Icc, subset_univ _⟩, ⟨isCompact_Icc.diff isOpen_Ioo, sdiff_subset⟩]
      · refine ⟨isCompact_Icc, ?_⟩
        rcases d with i | i
        exacts [subset_univ _, subset_rfl]
    have hfar : γ c τ ∉ ⋃ d, γ d '' K' d := fun hx => by
      obtain ⟨d, u, hu, e⟩ := mem_iUnion.1 hx
      obtain ⟨rfl, m, hum, hm⟩ := hsame ((hK' d).2 hu) hτt e
      simp only [K', if_true] at hu
      rcases d with i | i
      · simp only [Sum.elim_inl] at hu
        have hm₀ : (0 : ℝ) < m := by linarith [hu.1]
        have hm₁ : (m : ℝ) < 1 := by linarith [hu.2]
        norm_cast at hm₀ hm₁
        omega
      · rw [hm rfl, Int.cast_zero, add_zero] at hum
        simp only [Sum.elim_inr] at hu
        exact hu.2 ⟨by linarith, by linarith⟩
    have hclosed : IsClosed (⋃ d, γ d '' K' d) := (isCompact_iUnion fun d =>
      (hK' d).1.image_of_continuousOn ((hγ d).mono (hK' d).2)).isClosed
    have hpt : B.toPunctured (s, 0) = γ c τ := Subtype.ext hτs.symm
    filter_upwards [(B.contMDiff_toPunctured.continuous.continuousAt).eventually_mem
      (hclosed.isOpen_compl.mem_nhds (by rw [hpt]; exact hfar))] with w hw hwX
    obtain ⟨d, u, hu, e⟩ := mem_iUnion.1 hwX
    obtain ⟨u', hu', e'⟩ : ∃ u' ∈ Icc (τ - ε) (τ + ε), γ c u' = B.toPunctured w := by
      by_cases hd : d = c
      · subst hd
        rcases d with i | i
        · set v := toIcoMod (zero_lt_one' ℝ) (τ - ε) u
          have hv : v ∈ Ico (τ - ε) (τ - ε + 1) := toIcoMod_mem_Ico _ _ _
          have he : γ (.inl i) v = γ (.inl i) u := by
            refine Subtype.ext ?_
            show α.strandShadow (.inl i) v = α.strandShadow (.inl i) u
            rw [← α.strandShadow_add_intCast (c := .inl i)
              (m := toIcoDiv (zero_lt_one' ℝ) (τ - ε) u) (by simp) v]
            simp [v, toIcoMod]
          refine ⟨v, ⟨hv.1, le_of_not_gt fun hlt => hw (mem_iUnion.2 ⟨.inl i, v, ?_, he.trans e⟩)⟩,
            he.trans e⟩
          simp only [K', if_true, Sum.elim_inl]
          exact ⟨hlt.le, by linarith [hv.2]⟩
        · refine ⟨u, by_contra fun hnot => hw (mem_iUnion.2 ⟨.inr i, u, ?_, e⟩), e⟩
          simp only [K', if_true, Sum.elim_inr]
          exact ⟨(hK _).2 hu, fun h => hnot (Ioo_subset_Icc_self h)⟩
      · refine (hw (mem_iUnion.2 ⟨d, u, ?_, e⟩)).elim
        simp only [K', K, if_neg hd] at hu ⊢
        exact hu
    rcases (hnear u' hu').1 with hin | rfl | ⟨q, hq, hmem⟩
    · refine absurd ?_ (disjoint_left.1 hXa hwX)
      refine ⟨(u' - a) / (b - a), ⟨div_pos (by linarith [hin.1]) (by linarith),
        (div_lt_one (by linarith)).2 (by linarith [hin.2])⟩, ?_⟩
      show γ c _ = _
      rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel, e']
    · exact .inl (B.isOpenEmbedding.injective
        ((congrArg Subtype.val e').symm.trans hτs))
    · refine .inr (B.snd_neg_of_mem_sector hq ?_)
      rw [show B.toFun w = α.strandShadow c u' from (congrArg Subtype.val e').symm]
      exact hmem
  -- it reaches the frontier of the face
  have hreach : ∀ x ∈ X, (x : S.carrier) ∈ T.openFace p.1 → ∃ π' : ℝ → S.punctured,
      ContinuousOn π' (Icc 0 1) ∧ MapsTo π' (Icc 0 1) X ∧ π' 0 = x ∧
        (π' 1 : S.carrier) ∉ T.openFace p.1 := by
    intro x hx _
    obtain ⟨d, u, hu, rfl⟩ := mem_iUnion.1 hx
    have hout : ∀ {r}, α.strandShadow d r ∈ T.skeleton → (γ d r : S.carrier) ∉ T.openFace p.1 :=
      fun hr hf => (T.disjoint_openFace_skeleton p.1).notMem_of_mem_left hf hr
    have hgo : ∀ {r}, uIcc u r ⊆ times d → MapsTo (γ d) (uIcc u r) X →
        α.strandShadow d r ∈ T.skeleton →
        ∃ π' : ℝ → S.punctured, ContinuousOn π' (Icc 0 1) ∧ MapsTo π' (Icc 0 1) X ∧
          π' 0 = γ d u ∧ (π' 1 : S.carrier) ∉ T.openFace p.1 := by
      intro r hsub' hX' hr
      have hm : MapsTo (fun x => u + x * (r - u)) (Icc (0 : ℝ) 1) (uIcc u r) := fun x hx => by
        rcases le_total u r with hle | hle
        · rw [uIcc_of_le hle]
          constructor <;> nlinarith [hx.1, hx.2]
        · rw [uIcc_of_ge hle]
          constructor <;> nlinarith [hx.1, hx.2]
      exact ⟨fun x => γ d (u + x * (r - u)), (hγ d).comp (by fun_prop) (hm.mono_right hsub'),
        fun x hx => hX' (hm hx), by simp, by simpa using hout hr⟩
    have hup : ∀ {r}, uIcc u r ⊆ K d → α.strandShadow d r ∈ T.skeleton →
        ∃ π' : ℝ → S.punctured, ContinuousOn π' (Icc 0 1) ∧ MapsTo π' (Icc 0 1) X ∧
          π' 0 = γ d u ∧ (π' 1 : S.carrier) ∉ T.openFace p.1 := fun hs hr =>
      hgo (hs.trans (hK d).2) (fun x hx => hmemX (hs hx)) hr
    by_cases hd : d = c
    · subst hd
      rcases d with i | i
      · simp only [K, if_true, Sum.elim_inl] at hu
        refine hup (r := b) ?_ hz.right_mem_skeleton
        simp only [K, if_true, Sum.elim_inl]
        rw [uIcc_of_ge hu.1]
        exact Icc_subset_Icc le_rfl hu.2
      · simp only [K, if_true, Sum.elim_inr] at hu
        rcases hu with hu | hu
        · refine hup (r := a) ?_ hz.left_mem_skeleton
          simp only [K, if_true, Sum.elim_inr]
          rw [uIcc_of_le hu.2]
          exact (Icc_subset_Icc hu.1 le_rfl).trans subset_union_left
        · refine hup (r := b) ?_ hz.right_mem_skeleton
          simp only [K, if_true, Sum.elim_inr]
          rw [uIcc_of_ge hu.1]
          exact (Icc_subset_Icc le_rfl hu.2).trans subset_union_right
    · rcases d with i | i
      · obtain ⟨t, ht⟩ := hloop i
        refine hgo (r := t) (subset_univ _) (fun x _ => ?_) ht
        rcases hcover (.inl i) x (mem_univ _) with ⟨r, hr, e⟩ | hX'
        · exact absurd (hsame (mem_univ x) (hsub (haff hr)) e.symm).1 hd
        · exact hX'
      · simp only [K, if_neg hd] at hu
        refine hup (r := 0) ?_ (arcEnd_mem_skeleton i false)
        simp only [K, if_neg hd]
        rw [uIcc_of_ge hu.1]
        exact Icc_subset_Icc le_rfl hu.2
  -- the motion
  obtain ⟨Φ, hΦ, hΦ0, hΦout, hΦe⟩ := exists_family_move_across B hπc hπi hπ0 hπ1
    (fun r hr => hz.mem_openFace (haff' hr))
    (((Continuous.tendsto' (by fun_prop) 0 a (by simp)).inf
      (tendsto_principal_principal.2 fun r (hr : 0 < r) => show a < a + r * (b - a) by nlinarith)
      ).eventually (hpush nhdsWithin_le_nhds hina ⟨_, hP.symm⟩ hga))
    (((Continuous.tendsto' (by fun_prop) 1 b (by simp)).inf
      (tendsto_principal_principal.2 fun r (hr : r < 1) => show a + r * (b - a) < b by nlinarith)
      ).eventually (hpush nhdsWithin_le_nhds hinb ⟨_, hQ.symm⟩ hgb))
    hXc hXa hseg hends hreach
  -- where the moved shadow meets the edges nothing moves
  have hkey : ∀ d, ∀ t ∈ times d, ∀ e, (Φ 1 (γ d t) : S.carrier) ∈ (T.edge e).inner →
      (∀ᶠ y in 𝓝 (γ d t), Φ 1 y = y) ∧ (γ d t ≠ π 0) := by
    intro d t ht e he
    by_cases hE : e = E
    · subst hE
      obtain ⟨-, h₁, -, h₂⟩ := hΦe _ (hcover d t ht) he
      exact ⟨h₂, h₁⟩
    · have hout : (Φ 1 (γ d t) : S.carrier) ∉ T.openFace p.1 ∪ range B.toFun := by
        rintro (hf | ⟨w, hw⟩)
        · exact disjoint_left.1 (T.edge_face_disjoint _ _) he hf
        · exact hE (B.eq_of_mem_inner (hw ▸ he))
      have hfix := hΦout _ hout
      have hx : Φ 1 (γ d t) = γ d t := (Φ 1).injective (hfix.self_of_nhds 1)
      rw [hx] at hfix he
      refine ⟨hfix.mono fun y hy => hy 1, fun h' => ?_⟩
      rw [h', hπ0] at he
      exact hE (B.eq_of_mem_inner he)
  refine ⟨Φ, hΦ, hΦ0, fun x hx => hΦout x ?_, ?_, ?_⟩
  · rintro (⟨w, hw, e⟩ | ⟨w, hw⟩)
    · exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (e ▸ T.face_mem_interior p.1 hw) hx
    · exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (hw ▸ B.mem_interior w) hx
  · intro d t ht e he hm
    rw [Tangle.strandShadow_map α (Φ 1) d] at hm ⊢
    have hfix := (hkey d t ht e hm).1
    have hin : t ∈ innerTimes d := mem_innerTimes_of_isInterior (α := α) ht he (by
      show (γ d t : S.carrier) ∈ _
      rwa [← hfix.self_of_nhds])
    have heq : (fun u => (Φ 1 (γ d u) : S.carrier)) =ᶠ[𝓝 t] α.strandShadow d := by
      have hc : ContinuousAt (γ d) t :=
        ((hγ d).mono (innerTimes_subset_times d)).continuousAt ((isOpen_innerTimes d).mem_nhds hin)
      filter_upwards [hc.eventually hfix] with u hu
      rw [hu]
      rfl
    have hm' : α.strandShadow d t ∈ (T.edge e).inner := heq.eq_of_nhds ▸ hm
    obtain ⟨s, hs, hse, hli⟩ := h d t ht e he hm'
    refine ⟨s, hs, hse.trans heq.eq_of_nhds.symm, ?_⟩
    have hv : (curveVelocity (𝓡∂ 2) (fun u => (Φ 1 (strandPos α d u) : S.carrier)) t :
        EuclideanSpace ℝ (Fin 2)) = curveVelocity (𝓡∂ 2) (α.strandShadow d) t := by
      rw [curveVelocity, curveVelocity, heq.mfderiv_eq]
      rfl
    rwa [hv]
  · have hfin := h.finite_shadow_skeleton
    refine ncard_lt_ncard ((ssubset_iff_of_subset ?_).2 ⟨α.strandShadow c a,
      ⟨mem_surfaceShadow_iff.2 ⟨c, a, hz.left_mem, rfl⟩, hz.left_mem_skeleton⟩, ?_⟩) hfin
    · rintro x ⟨hx, hxs⟩
      obtain ⟨d, t, ht, rfl⟩ := mem_surfaceShadow_iff.1 hx
      rw [Tangle.strandShadow_map α (Φ 1) d] at hxs ⊢
      obtain ⟨e, he⟩ := mem_iUnion.1 (hxs.resolve_left (Φ 1 (strandPos α d t)).2)
      have hfix := (hkey d t ht e he).1.self_of_nhds
      exact ⟨mem_surfaceShadow_iff.2 ⟨d, t, ht, (congrArg Subtype.val hfix).symm⟩, hxs⟩
    · rintro ⟨hx, -⟩
      obtain ⟨d, t, ht, e⟩ := mem_surfaceShadow_iff.1 hx
      rw [Tangle.strandShadow_map α (Φ 1) d] at e
      change (Φ 1 (γ d t) : S.carrier) = α.strandShadow c a at e
      obtain ⟨hfix, hne⟩ := hkey d t ht E (e.symm ▸ hEa)
      refine hne (Subtype.ext ?_)
      show (γ d t : S.carrier) = α.strandShadow c (a + 0 * (b - a))
      rw [zero_mul, add_zero, ← e, hfix.self_of_nhds]

end IdealTriangulation

end Canon

end
