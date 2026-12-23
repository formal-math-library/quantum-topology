/-
Tests for the thickened fat graph dual to an ideal triangulation.
-/
import Canon.Lemmas.Published5.StripRetraction
import Canon.Lemmas.Published5.TriangulatedTorus
import Canon.Models.Published5.ThickenedDual
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests for the thickened dual fat graph

There is exactly one identification of the thickened dual fat graph with a triangulated surface
without boundary.  The surface retracts to the graph.  The vertices of the graph are the centres of
the triangles, its edges run straight from centre to centre and meet the triangulation only in the
middle of an edge, and the strips run into the punctures.  The homeomorphism preserves the
orientation.
-/

namespace Published5

namespace ThickenedDualSanity

open Surface Surface.IdealRealization unitInterval Set Filter Topology

variable {S : Type*} [TopologicalSpace S] {F : Type} {E : Type*} (T : IdealTriangulation S F E)
  {Φ : (dualFatGraph T).surface ≃ₜ S}

/-- On a surface without boundary there is **exactly one such homeomorphism**. -/
theorem existsUnique (hT : ∀ e, T.IsInteriorEdge e) : ∃! Φ, IsTriangulationHomeomorph T Φ :=
  ⟨_, isTriangulationHomeomorph T hT, fun _ hΦ => hΦ.eq T hT⟩

/-- If an edge has a triangle on one side alone, no homeomorphism at all takes the strips as
described: across that edge a half-edge would run forth and back. -/
theorem exists_apply_ne {e : E} (he : ¬ T.IsInteriorEdge e) (Φ : (dualFatGraph T).surface ≃ₜ S) :
    ∃ h x y, Φ ((dualFatGraph T).stripPoint (.inl h) x y) ≠ dualFatGraph.strip T h x y := by
  by_contra! hΦ
  refine he ?_
  rintro ⟨h, rfl, hb⟩
  have hp : partner T.side h.1 h.2 = h :=
    dif_neg fun ⟨p, hp, he⟩ => hp (hb p he)
  let x : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have h1 : dualFatGraph.strip T h x 0 = dualFatGraph.strip T h (σ x) 0 := by
    have h2 : ¬ ((σ x : I) : ℝ) ≤ 1 / 2 := by norm_num [x]
    rw [dualFatGraph.strip_of_le T (by norm_num [x]), dualFatGraph.strip, if_neg h2, hp,
      coe_symm_eq, sub_sub_cancel]
    exact congrArg _ (dualFatGraph.spokePoint_zero_right ..)
  rw [← hΦ, ← hΦ] at h1
  rcases eq_or_of_stripPoint_eq (by norm_num [x]) (Φ.injective h1) with h2 | h2
  · exact absurd (congrArg Subtype.val h2.2) (by norm_num [x])
  · exact (dualFatGraph T).opp_ne _ h2.1.symm

/-- The once-punctured torus is the thickened dual fat graph of its triangulation. -/
theorem exists_torus : ∃ Φ, IsTriangulationHomeomorph triangulatedTorus Φ :=
  ⟨_, isTriangulationHomeomorph _ triangulatedTorus_isInteriorEdge⟩

/-- The dual fat graph is a **spine**: the triangulated surface retracts to it by a deformation that
fixes its points. -/
theorem isSpine (hΦ : IsTriangulationHomeomorph T Φ) : ∃ H : C(I × S, S), (∀ s, H (0, s) = s) ∧
    (∀ s, ∃ h x, H (1, s) = dualFatGraph.strip T h x 0) ∧
    ∀ t h x, H (t, dualFatGraph.strip T h x 0) = dualFatGraph.strip T h x 0 := by
  refine ⟨⟨fun p => Φ (squeeze _ (p.1, Φ.symm p.2)), by fun_prop⟩, fun s => ?_, fun s => ?_,
    fun t h x => ?_⟩
  · exact (congrArg Φ (squeeze_zero _ _)).trans (Φ.apply_symm_apply s)
  · obtain ⟨h | h, x, hx⟩ := squeeze_one _ (Φ.symm s)
    · exact ⟨h, x, (congrArg Φ hx).trans (hΦ.2 h x 0)⟩
    · exact (not_isBoundarySide T hΦ.1 _ _ h.2).elim
  · rw [← hΦ.2]
    refine congrArg Φ ((congrArg (fun z => squeeze _ (t, z)) ?_).trans (squeeze_edge _ t _ x))
    exact Φ.symm_apply_apply _

/-- Up to its middle an edge of the dual fat graph runs in the triangle where it starts, straight
from the centre to the middle of the side. -/
theorem apply_half_edge (hΦ : IsTriangulationHomeomorph T Φ) (h : F × Fin 3) (x : I)
    (hx : (x : ℝ) ≤ 1 / 2) :
    ∃ p : idealTriangle, T.faceMap h.1 p = Φ ((dualFatGraph T).stripPoint (.inl h) x 0) ∧
      (p : Fin 3 → ℝ) h.2 = (1 + x) / 3 ∧ (p : Fin 3 → ℝ) (h.2 + 1) = (1 + x) / 3 := by
  refine ⟨_, ((hΦ.2 h x 0).trans (dualFatGraph.strip_of_le T hx)).symm, ?_, ?_⟩ <;>
  · rw [projIcc_of_mem zero_le_one ⟨by linarith [x.2.1], by linarith⟩]
    simp [spokePoint]
    ring

/-- The vertices of the dual fat graph are the centres of the triangles. -/
theorem apply_vertex (hΦ : IsTriangulationHomeomorph T Φ) (h : F × Fin 3) :
    Φ ((dualFatGraph T).stripPoint (.inl h) 0 0) = T.faceMap h.1 centre := by
  obtain ⟨p, hp, h0, h1⟩ := apply_half_edge T hΦ h 0 (by norm_num)
  have h2 := idealTriangle_sum p.2 h.2
  rw [← hp]
  congr 1
  refine Subtype.ext (fin3_ext_cyclic h.2 ?_ ?_ ?_) <;> simp [centre] at * <;> linarith

/-- An edge of the dual fat graph crosses the edge of the triangulation in the middle. -/
theorem apply_middle (hΦ : IsTriangulationHomeomorph T Φ) (h : F × Fin 3) (x : I)
    (hx : (x : ℝ) = 1 / 2) :
    T.IsSidePoint h.1 h.2 (1 / 2) (Φ ((dualFatGraph T).stripPoint (.inl h) x 0)) := by
  obtain ⟨p, hp, h0, h1⟩ := apply_half_edge T hΦ h x hx.le
  have h2 := idealTriangle_sum p.2 h.2
  exact ⟨p, by linarith, by linarith, hp⟩

/-- An edge of the dual fat graph meets the edges of the triangulation only once. -/
theorem apply_mem_edgeSet_iff (hΦ : IsTriangulationHomeomorph T Φ) (h : F × Fin 3) (x : I)
    (e : E) : Φ ((dualFatGraph T).stripPoint (.inl h) x 0) ∈ T.edgeSet e ↔
      (x : ℝ) = 1 / 2 ∧ T.side h.1 h.2 = e := by
  have key (h : F × Fin 3) (x : I) (hx : (x : ℝ) ≤ 1 / 2) :
      Φ ((dualFatGraph T).stripPoint (.inl h) x 0) ∈ T.edgeSet e → (x : ℝ) = 1 / 2 := by
    obtain ⟨p, hp, h0, h1⟩ := apply_half_edge T hΦ h x hx
    have h2 := idealTriangle_sum p.2 h.2
    have hx0 := x.2.1
    rw [← hp]
    intro he
    by_contra hx2
    have hx3 : (x : ℝ) < 1 / 2 := lt_of_le_of_ne hx hx2
    refine T.faceMap_notMem_edgeSet_of_pos (x := p) (fun i => ?_) e he
    obtain rfl | rfl | rfl : i = h.2 ∨ i = h.2 + 1 ∨ i = h.2 + 2 := by
      generalize h.2 = k
      fin_cases i <;> fin_cases k <;> simp
    all_goals linarith
  have mid (hx : (x : ℝ) = 1 / 2) :
      Φ ((dualFatGraph T).stripPoint (.inl h) x 0) ∈ T.edgeSet (T.side h.1 h.2) :=
    IdealTriangulation.mem_edgeSet_iff_isSidePoint.2
      ⟨h.1, h.2, 1 / 2, rfl, apply_middle T hΦ h x hx⟩
  refine ⟨fun he => ?_, fun hx => hx.2 ▸ mid hx.1⟩
  have hx : (x : ℝ) = 1 / 2 := by
    rcases le_total (x : ℝ) (1 / 2) with hx | hx
    · exact key h x hx he
    · rw [dualFatGraph.stripPoint_edge T hΦ.1] at he
      have := key _ (σ x) (by rw [coe_symm_eq]; linarith) he
      rw [coe_symm_eq] at this
      linarith
  refine ⟨hx, ?_⟩
  by_contra hne
  exact (T.edgeSet_disjoint hne).le_bot ⟨mid hx, he⟩

/-- The strips run into the punctures: away from the graph they leave every compact set. -/
theorem tendsto_cocompact (hΦ : IsTriangulationHomeomorph T Φ) (h : F × Fin 3) (x : I) :
    Tendsto (fun y => Φ ((dualFatGraph T).stripPoint (.inl h) x y))
      (comap Subtype.val (𝓝 1)) (cocompact S) := by
  have key (f : F) (k j : Fin 3) (s : I) :
      Tendsto (fun y => T.faceMap f (spokePoint k j s y)) (comap Subtype.val (𝓝 1))
        (cocompact S) := by
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    have hf : IsProperMap (T.faceMap f) := isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨T.continuous_faceMap f, T.isClosedMap_faceMap f,
        fun s => (T.finite_preimage_faceMap f s).isCompact⟩
    have hj : Continuous fun p : idealTriangle => (p : Fin 3 → ℝ) j :=
      (continuous_apply j).comp continuous_subtype_val
    obtain ⟨c, hc, hcK⟩ : ∃ c < 1, ∀ p ∈ T.faceMap f ⁻¹' K, (p : Fin 3 → ℝ) j ≤ c := by
      rcases (T.faceMap f ⁻¹' K).eq_empty_or_nonempty with h0 | h0
      · exact ⟨0, one_pos, by simp [h0]⟩
      · obtain ⟨p, hp, hm⟩ := (hf.isCompact_preimage hK).exists_isMaxOn h0 hj.continuousOn
        exact ⟨_, idealTriangle_lt_one p.2 j, fun q hq => hm hq⟩
    filter_upwards [preimage_mem_comap (Ioi_mem_nhds hc)] with y hy hyK
    refine (hcK _ hyK).not_gt (hy.trans_le ?_)
    have h0 : 0 ≤ (1 - (s : ℝ)) * (1 / 3) + s * (if j = k + 2 then 0 else 1 / 2) :=
      add_nonneg (mul_nonneg (by linarith [s.2.2]) (by norm_num))
        (mul_nonneg s.2.1 (by split_ifs <;> norm_num))
    have h1 := mul_nonneg (sub_nonneg.2 y.2.2.le) h0
    simpa [spokePoint] using h1
  rcases le_total (x : ℝ) (1 / 2) with hx | hx
  · refine (key h.1 h.2 (h.2 + 1) (projIcc 0 1 zero_le_one (2 * x))).congr fun y => ?_
    exact ((hΦ.2 h x y).trans (dualFatGraph.strip_of_le T hx)).symm
  · refine (key (partner T.side h.1 h.2).1 (partner T.side h.1 h.2).2 (partner T.side h.1 h.2).2
      (projIcc 0 1 zero_le_one (2 * (1 - x)))).congr fun y => ?_
    exact ((hΦ.2 h x y).trans (dualFatGraph.strip_of_ge T hΦ.1 hx)).symm

/-! ### The orientation -/

/-- Two points in the interior of a strip of a thickened fat graph are different. -/
theorem stripPoint_injective (Γ : CombinatorialMap) {h : Γ.H} {x x' : I} {y y' : Ico (0 : ℝ) 1}
    (hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1) (hy : 0 < (y : ℝ))
    (he : Γ.stripPoint h x y = Γ.stripPoint h x' y') : x = x' ∧ y = y' := by
  classical
  have key := congrArg (Quot.lift (fun p : Σ _ : Γ.H, I × Ico (0 : ℝ) 1 =>
    if (p.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ 0 < (p.2.2 : ℝ) then some p.2 else none) (by
      rintro _ _ (⟨h, x⟩ | ⟨h, y⟩) <;> simp)) he
  change (if (x : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ 0 < (y : ℝ) then some (x, y) else none) =
    if (x' : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ 0 < (y' : ℝ) then some (x', y') else none at key
  rw [if_pos ⟨hx, hy⟩] at key
  split_ifs at key
  simpa using key

/-- The small square in the ideal triangle which is spanned, from the vertex `0`, by the directions
of the vertices `1` and `2`: it is read counterclockwise. -/
noncomputable def triangleDisc : C(I × I, idealTriangle) where
  toFun p := ⟨![(4 - p.1 - p.2) / 6, (1 + p.1) / 6, (1 + p.2) / 6], by
    have h1 := p.1.2
    have h2 := p.2.2
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · fin_cases i <;> simp <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · simp; ring
    · fin_cases i <;> simp <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop

/-- A straight-line homotopy of injective maps of the square into the interior of a face does not
change the orientation. -/
theorem line_mem_discs (o : DiscOrientation S) (f : F) {A B : C(I × I, idealTriangle)}
    (hA : ∀ p i, 0 < (A p : Fin 3 → ℝ) i) (hB : ∀ p i, 0 < (B p : Fin 3 → ℝ) i)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q, (∀ i, (1 - t) * (A p : Fin 3 → ℝ) i +
      t * (B p : Fin 3 → ℝ) i = (1 - t) * (A q : Fin 3 → ℝ) i + t * (B q : Fin 3 → ℝ) i) → p = q)
    (h : (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp A ∈ o.discs) :
    (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp B ∈ o.discs := by
  have := T.t2Space
  have hpos (z : I × (I × I)) (i : Fin 3) : 0 < (1 - (z.1 : ℝ)) * (A z.2 : Fin 3 → ℝ) i +
      z.1 * (B z.2 : Fin 3 → ℝ) i := by
    have h1 := hA z.2 i
    have h2 := hB z.2 i
    rcases z.1.2.1.eq_or_lt with h0 | h0
    · simpa [← h0] using h1
    · nlinarith [z.1.2.2, mul_pos h0 h2, mul_nonneg (sub_nonneg.2 z.1.2.2) h1.le]
  have hmem (z : I × (I × I)) : (fun i => (1 - (z.1 : ℝ)) * (A z.2 : Fin 3 → ℝ) i +
      z.1 * (B z.2 : Fin 3 → ℝ) i) ∈ idealTriangle := by
    have h1 := idealTriangle_sum (A z.2).2 0
    have h2 := idealTriangle_sum (B z.2).2 0
    have hs : (1 - (z.1 : ℝ)) * (A z.2 : Fin 3 → ℝ) 0 + z.1 * (B z.2 : Fin 3 → ℝ) 0 +
        ((1 - (z.1 : ℝ)) * (A z.2 : Fin 3 → ℝ) 1 + z.1 * (B z.2 : Fin 3 → ℝ) 1) +
        ((1 - (z.1 : ℝ)) * (A z.2 : Fin 3 → ℝ) 2 + z.1 * (B z.2 : Fin 3 → ℝ) 2) = 1 := by
      simp only [zero_add] at h1 h2
      linear_combination (1 - (z.1 : ℝ)) * h1 + z.1 * h2
    refine mem_idealTriangle_iff.2 ⟨fun i => (hpos z i).le, hs, fun i => ?_⟩
    fin_cases i <;> simp <;> linarith [hpos z 0, hpos z 1, hpos z 2]
  have hc (f : I × (I × I) → idealTriangle) (hf : Continuous f) (i : Fin 3) :
      Continuous fun z => (f z : Fin 3 → ℝ) i :=
    (continuous_apply i).comp (continuous_subtype_val.comp hf)
  let G : C(I × (I × I), idealTriangle) := ⟨fun z => ⟨_, hmem z⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have h1 := hc (fun z => A z.2) (by fun_prop) i
    have h2 := hc (fun z => B z.2) (by fun_prop) i
    have h3 : Continuous fun z : I × (I × I) => (z.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)⟩
  let H : C(I × (I × I), S) :=
    ⟨fun z => T.faceMap f (G z), (T.continuous_faceMap f).comp G.continuous⟩
  have h0 : H.curry 0 = (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp A := by
    ext p
    refine congrArg (T.faceMap f) (Subtype.ext (funext fun i => ?_))
    simp [G]
  have h1 : H.curry 1 = (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp B := by
    ext p
    refine congrArg (T.faceMap f) (Subtype.ext (funext fun i => ?_))
    simp [G]
  rw [← h1]
  refine o.isotopy_mem H (fun t => ?_) (h0 ▸ h)
  refine ((H.curry t).continuous.isClosedEmbedding fun p q hpq => ?_).isEmbedding
  have hG := (T.eq_of_faceMap_eq_of_pos (x := G (t, p)) (hpos (t, p)) hpq).2
  exact hinj t t.2 p q fun i => congrFun (congrArg Subtype.val hG) i

/-- The affine square in the sector of the side `k` which is spanned, from near the centre, by the
directions of the middle of the side and of its end `k + 1`. -/
noncomputable def sectorDisc (k : Fin 3) : C(I × I, idealTriangle) where
  toFun p := ⟨fun i => (1 - (1 + p.1) / 9 - (1 + p.2) / 3) / 3 +
      (1 + p.1) / 9 * (if i = k + 2 then 0 else 1 / 2) +
      (1 + p.2) / 3 * (if i = k + 1 then 1 else 0), by
    have h1 := p.1.2
    have h2 := p.2.2
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · fin_cases k <;> simp <;> ring
    · split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    split_ifs <;> fun_prop

/-- The small square in the middle of a strip. -/
noncomputable def stripSquare : C(I × I, I × Ico (0 : ℝ) 1) where
  toFun p := (⟨(1 + p.1) / 3, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩,
    ⟨(1 + p.2) / 3, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

/-- The square of the strip on the left of the half-edge `(f, k)`, over its first half. -/
noncomputable def halfStripDisc (k : Fin 3) : C(I × I, idealTriangle) :=
  (⟨_, dualFatGraph.continuous_spokePoint k (k + 1)⟩ :
    C(I × Ico (0 : ℝ) 1, idealTriangle)).comp stripSquare

/-- When the triangle is read counterclockwise, its sectors are, too. -/
theorem sectorDisc_mem (o : DiscOrientation S) (f : F) (k : Fin 3)
    (h : (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp triangleDisc ∈
      o.discs) :
    (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp (sectorDisc k) ∈
      o.discs := by
  refine line_mem_discs T o f (fun p i => ?_) (fun p i => ?_) (fun t ht p q hpq => ?_) h
  · have h1 := p.1.2
    have h2 := p.2.2
    fin_cases i <;> simp [triangleDisc] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := p.1.2
    have h2 := p.2.2
    simp only [sectorDisc, ContinuousMap.coe_mk]
    split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have key {α β γ δ : ℝ} (h1 : α * (p.1 - q.1) + β * (p.2 - q.2) = 0)
        (h2 : γ * (p.1 - q.1) + δ * (p.2 - q.2) = 0) (hd : 0 < α * δ - β * γ) : p = q := by
      have e1 : (α * δ - β * γ) * ((p.1 : ℝ) - q.1) = 0 := by linear_combination δ * h1 - β * h2
      have e2 : (α * δ - β * γ) * ((p.2 : ℝ) - q.2) = 0 := by linear_combination α * h2 - γ * h1
      exact Prod.ext (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hd.ne')))
        (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hd.ne')))
    have h1 := hpq 1
    have h2 := hpq 2
    fin_cases k
    · refine key (α := (1 - t) / 6 + t / 54) (β := 2 * t / 9) (γ := -t / 27)
        (δ := (1 - t) / 6 - t / 9) ?_ ?_ (by nlinarith [sq_nonneg (t - 1 / 2), ht.1, ht.2])
      · simp [triangleDisc, sectorDisc] at h1
        linarith
      · simp [triangleDisc, sectorDisc] at h2
        linarith
    · refine key (α := (1 - t) / 6 + t / 54) (β := -t / 9) (γ := t / 54)
        (δ := (1 - t) / 6 + 2 * t / 9) ?_ ?_ (by nlinarith [sq_nonneg (t - 1 / 2), ht.1, ht.2])
      · simp [triangleDisc, sectorDisc] at h1
        linarith
      · simp [triangleDisc, sectorDisc] at h2
        linarith
    · refine key (α := (1 - t) / 6 - t / 27) (β := -t / 9) (γ := t / 54)
        (δ := (1 - t) / 6 - t / 9) ?_ ?_ (by nlinarith [sq_nonneg (t - 2 / 3), ht.1, ht.2])
      · simp [triangleDisc, sectorDisc] at h1
        linarith
      · simp [triangleDisc, sectorDisc] at h2
        linarith

/-- When the triangle is read counterclockwise, the first halves of the strips are, too. -/
theorem halfStripDisc_mem (o : DiscOrientation S) (f : F) (k : Fin 3)
    (h : (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp triangleDisc ∈
      o.discs) :
    (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp (halfStripDisc k) ∈
      o.discs := by
  refine line_mem_discs T o f (fun p i => ?_) (fun p i => ?_) (fun t ht p q hpq => ?_)
    (sectorDisc_mem T o f k h)
  · have h1 := p.1.2
    have h2 := p.2.2
    simp only [sectorDisc, ContinuousMap.coe_mk]
    split_ifs <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := p.1.2
    have h2 := p.2.2
    simp only [halfStripDisc, stripSquare, spokePoint, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    split_ifs <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · have h0 := hpq k
    have h1 := hpq (k + 1)
    have h2 := hpq (k + 2)
    have hv : (p.2 : ℝ) = q.2 := by
      fin_cases k <;> simp [sectorDisc, halfStripDisc, stripSquare, spokePoint] at h0 h1 h2 <;>
        linarith
    have hu : (p.1 : ℝ) = q.1 := by
      have hc : 0 < (1 - t) / 9 + t * (1 - (1 + (q.2 : ℝ)) / 3) / 3 := by
        nlinarith [ht.1, ht.2, q.2.2.2]
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hc.ne')
      fin_cases k <;> simp [sectorDisc, halfStripDisc, stripSquare, spokePoint, hv] at h0 h2 <;>
        linarith
    exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)

/-- **The homeomorphism preserves the orientation**: when the triangles are read counterclockwise,
the strips on the left of the half-edges are, too. -/
theorem isOrientedEmbedding (hΦ : IsTriangulationHomeomorph T Φ) (o : DiscOrientation S)
    (ho : ∀ f, (⟨T.faceMap f, T.continuous_faceMap f⟩ : C(idealTriangle, S)).comp triangleDisc ∈
      o.discs) : (dualFatGraph T).IsOrientedEmbedding o Φ := by
  have := T.t2Space
  rintro (h | h)
  swap
  · exact (not_isBoundarySide T hΦ.1 _ _ h.2).elim
  let w : C(I × (I × I), I × Ico (0 : ℝ) 1) := ⟨fun z =>
    (⟨(1 + z.2.1) * (1 + z.1) / 6, by
      constructor <;> nlinarith [z.1.2.1, z.1.2.2, z.2.1.2.1, z.2.1.2.2]⟩,
    ⟨(1 + z.2.2) / 3, by linarith [z.2.2.2.1], by linarith [z.2.2.2.2]⟩), by fun_prop⟩
  let H : C(I × (I × I), S) := ⟨fun z => Φ ((dualFatGraph T).stripPoint (.inl h) (w z).1 (w z).2),
    Φ.continuous.comp ((continuous_stripPoint (Γ := dualFatGraph T) (.inl h)).comp w.continuous)⟩
  have h0 : H.curry 0 =
      (⟨T.faceMap h.1, T.continuous_faceMap h.1⟩ : C(idealTriangle, S)).comp
        (halfStripDisc h.2) := by
    ext p
    have hp : ((w (0, p)).1 : ℝ) = (1 + p.1) / 6 := by simp [w]
    refine (hΦ.2 h _ _).trans ((dualFatGraph.strip_of_le T (by linarith [p.1.2.2])).trans ?_)
    rw [hp]
    refine congrArg (fun s => T.faceMap h.1 (spokePoint h.2 (h.2 + 1) s _)) ?_
    refine (projIcc_of_mem zero_le_one ⟨?_, ?_⟩).trans (Subtype.ext ?_)
    · linarith [p.1.2.1]
    · linarith [p.1.2.2]
    · simp [stripSquare]
      ring
  have h1 := o.isotopy_mem H (fun t => ?_) (h0 ▸ halfStripDisc_mem T o h.1 h.2 (ho h.1))
  · convert h1 using 1
    ext p
    change Φ ((dualFatGraph T).stripPoint (.inl h) _ _) =
      Φ ((dualFatGraph T).stripPoint (.inl h) (w (1, p)).1 (w (1, p)).2)
    congr 2
    refine Subtype.ext ?_
    simp [w]
    ring
  · refine ((H.curry t).continuous.isClosedEmbedding fun p q hpq => ?_).isEmbedding
    have hw := stripPoint_injective (dualFatGraph T) ?_ ?_ (Φ.injective hpq)
    · have e1 := congrArg Subtype.val hw.1
      have e2 := congrArg Subtype.val hw.2
      have ht : 0 < 1 + (t : ℝ) := by linarith [t.2.1]
      have e3 : (1 + (t : ℝ)) * (p.1 - q.1) = 0 := by
        simp only [w, ContinuousMap.coe_mk] at e1
        linarith
      refine Prod.ext (Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left ht.ne')))
        (Subtype.ext ?_)
      simp only [w, ContinuousMap.coe_mk] at e2
      linarith
    · simp only [w, ContinuousMap.coe_mk]
      constructor <;> nlinarith [t.2.1, t.2.2, p.1.2.1, p.1.2.2]
    · simp only [w, ContinuousMap.coe_mk]
      linarith [p.2.2.1]

end ThickenedDualSanity

end Published5
