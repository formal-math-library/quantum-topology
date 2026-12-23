import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningFrame
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningRows
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.UnitFraming
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Collar

/-!
# A graph in normal form in the cubes of a frame

A closed ribbon graph in normal form with lanes thin enough is collared in the cube of every
vertex and, after the half turn, in every cube across an edge, and lies in these cubes, its
coupons in those of the vertices. When its framings have unit length it shows rows of vertical
strands at the top faces of the cubes across the edges.

## Main statements

* `Canon.Skein.GraphModel.SpanningFrame.isCollared_star`, `isCollared_mid`: collaredness.
* `Canon.Skein.GraphModel.SpanningFrame.image_subset_cubes`: the cover by the cubes.
* `Canon.Skein.GraphModel.SpanningFrame.exists_bottom_collar`: the collars of the vertices.
* `Canon.Skein.GraphModel.SpanningFrame.exists_rows`: the rows at the top faces.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.GraphModel

open RibbonTangle (Space IsCollared)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {Γ : GraphModel o}
  {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M} {n : Γ.Edge → ℕ} {ρ' : ℝ}

/-- Where coordinates of space agree with those of a slab after an affine map, so do their
derivatives after its linear part. -/
lemma mfderiv_eq_of_affine {φ : Space → M} {e : Γ.Edge} {z p₀ : Space} {D : Space →L[ℝ] Space}
    (h : φ =ᶠ[𝓝 z] fun y => Γ.tube e (p₀ + D y)) (u : Space) :
    mfderiv (𝓡 3) (𝓡 3) φ z u = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) (p₀ + D z) (D u) := by
  have hd : HasFDerivAt (fun y => p₀ + D y) D z := D.hasFDerivAt.const_add p₀
  have h1 := (((Γ.isPositiveEmbedding_tube e).2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    hd.hasMFDerivAt).mfderiv
  rw [h.mfderiv_eq]
  exact DFunLike.congr_fun h1 u

/-- A point of a slab on the axis side of an end, with a coordinate, in a segment of levels. -/
lemma IsNormalForm.exists_place_of_mem (h : Γ.IsNormalForm T n ρ') {e : Γ.Edge} {a : T.Strand}
    {t : ℝ} (ht : t ∈ T.domain a) {p : Space} (hp : p ∈ openSlab) (hp0 : |p 0| ≤ 5 / 3)
    (he : T.curve a t = Γ.tube e p) :
    p 2 = 0 ∧ |p 1| ≤ |ρ'| ∧ ∃ u b : ℝ, 0 < u * b ∧
      T.velocity a t = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) p (u • EuclideanSpace.single 0 1) ∧
      (T.band a t).2 = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) p (b • EuclideanSpace.single 1 1) := by
  obtain ⟨h2, ⟨j, h1⟩, hvel⟩ := (h.isStraightOver e).exists_place a t ht p
    ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩ (abs_le.1 hp0) he
  refine ⟨h2, ?_, hvel⟩
  rw [h1, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_lanePlace_lt _ j).le.trans (by norm_num))

/-- No coupon of a graph in normal form meets the slabs up to `5 / 3`. -/
lemma IsNormalForm.coupon_ne_tube (h : Γ.IsNormalForm T n ρ') {e : Γ.Edge} {c : Fin T.numCoupons}
    {r : ℝ × ℝ} (hr : r ∈ Icc (0 : ℝ × ℝ) 1) {p : Space} (hp : p ∈ openSlab)
    (hp0 : |p 0| ≤ 5 / 3) : T.coupon c r ≠ Γ.tube e p :=
  (h.isStraightOver e).coupon_notMem c r hr p ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩ (abs_le.1 hp0)

/-- A point of a graph in normal form in a slab up to `5 / 3` is on a lane. -/
lemma IsNormalForm.lane_of_mem (h : Γ.IsNormalForm T n ρ') {e : Γ.Edge} {p : Space}
    (hp : p ∈ openSlab) (hp0 : |p 0| ≤ 5 / 3) (hT : Γ.tube e p ∈ T.image) :
    p 2 = 0 ∧ |p 1| ≤ |ρ'| := by
  rcases hT with hs | hc
  · obtain ⟨a, t, ht, he⟩ := mem_iUnion.1 hs
    obtain ⟨h2, h1, -⟩ := h.exists_place_of_mem ht hp hp0 he
    exact ⟨h2, h1⟩
  · obtain ⟨c, r, hr, he⟩ := mem_iUnion.1 hc
    exact absurd he (h.coupon_ne_tube hr hp hp0)

/-- A point of a graph in normal form in the ball of radius three at a vertex is in the ball of
radius `12 / 5` or in a slab up to `5 / 3`, past its middle towards the vertex. -/
lemma IsNormalForm.ball_cases (h : Γ.IsNormalForm T n ρ') {v : Γ.Vertex} {q : Space}
    (hq : q ∈ Metric.ball (0 : Space) 3) (hT : Γ.ball v q ∈ T.image) :
    q ∈ Metric.ball (0 : Space) (12 / 5) ∨ ∃ e s, Γ.endPoint (e, s) = v ∧ ∃ p ∈ openSlab,
      |p 0| ≤ 5 / 3 ∧ 1 / 2 ≤ endSign s * p 0 ∧ Γ.ball v q = Γ.tube e p := by
  rcases h.image_subset hT with hb | hs
  · obtain ⟨v', q', hq', he⟩ := mem_iUnion.1 hb
    obtain rfl : v' = v := by
      by_contra hne
      exact (Γ.disjoint_ball v' v hne).le_bot
        ⟨⟨q', ball_subset_closedBall (ball_subset_ball (by norm_num) hq'), he⟩, q,
          ball_subset_closedBall hq, rfl⟩
    exact .inl ((Γ.isPositiveEmbedding_ball v').1.injective he ▸ hq')
  · obtain ⟨e, p, ⟨hp, hp0⟩, he⟩ := mem_iUnion.1 hs
    obtain ⟨s, hs', hv, -⟩ := Γ.eq_portMap_of_ball_eq_tube v e q (ball_subset_closedBall hq) p
      ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩ he.symm
    exact .inr ⟨e, s, hv, p, hp, hp0, hs', he.symm⟩

/-- Where coordinates of space are those of a slab turned a quarter, scaled and moved, a strand
along the axis of the slab, framed across it to its left, is upright and framed to the left. -/
lemma exists_upright {φ : Space → M} {e : Γ.Edge} {z p : Space} {a b c S : ℝ} (hc : c ≠ 0)
    (hS : S ≠ 0)
    (hev : φ =ᶠ[𝓝 z] fun y => Γ.tube e !₂[a + c * y 1, b - c * y 0, S * y 2])
    (hzp : φ z = Γ.tube e p) (hp2 : p 2 = 0) {u w : ℝ} (huw : 0 < u * w) :
    z 2 = 0 ∧ ∃ v' w' : Space,
      mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) p (u • EuclideanSpace.single 0 1) =
        mfderiv (𝓡 3) (𝓡 3) φ z v' ∧
      mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) p (w • EuclideanSpace.single 1 1) =
        mfderiv (𝓡 3) (𝓡 3) φ z w' ∧
      v' 1 ≠ 0 ∧ w' 2 = 0 ∧ 0 < v' 0 * w' 1 - v' 1 * w' 0 := by
  set p₀ : Space := !₂[a, b, 0]
  set D : Space →L[ℝ] Space :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (!₂[c, 0, 0] : Space) +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (!₂[0, -c, 0] : Space) +
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (!₂[0, 0, S] : Space)
  have hA : ∀ y : Space, p₀ + D y = !₂[a + c * y 1, b - c * y 0, S * y 2] := fun y => by
    ext i
    fin_cases i <;> simp [p₀, D] <;> ring
  have hev' : φ =ᶠ[𝓝 z] fun y => Γ.tube e (p₀ + D y) :=
    hev.trans (Eventually.of_forall fun y => congrArg (Γ.tube e) (hA y).symm)
  have hpz : p₀ + D z = p :=
    (Γ.isPositiveEmbedding_tube e).1.injective (hev'.self_of_nhds.symm.trans hzp)
  have hz2 : z 2 = 0 := by
    have h2 := congrArg (fun y : Space => y 2) ((hA z).symm.trans hpz)
    simpa [hp2, hS] using h2
  refine ⟨hz2, !₂[0, u / c, 0], !₂[-(w / c), 0, 0], ?_, ?_, ?_, ?_, ?_⟩
  · rw [mfderiv_eq_of_affine hev', hpz]
    congr 1
    show (u • EuclideanSpace.single 0 1 : Space) = D !₂[0, u / c, 0]
    ext i
    fin_cases i <;> simp [D]
    field_simp
  · rw [mfderiv_eq_of_affine hev', hpz]
    congr 1
    show (w • EuclideanSpace.single 1 1 : Space) = D !₂[-(w / c), 0, 0]
    ext i
    fin_cases i <;> simp [D]
    field_simp
  · simp [hc, left_ne_zero_of_mul huw.ne']
  · simp
  · simp
    rw [div_mul_div_comm]
    exact div_pos huw (mul_self_pos.2 hc)

/-- The number of the lane at a place of a row at the end `s` of an edge, counted from the left. -/
def rowLane {n : ℕ} (s : Bool) (j : Fin n) : Fin n := bif s then Fin.rev j else j

/-- The numbering of the lanes at an end is an involution. -/
lemma rowLane_rowLane {n : ℕ} (s : Bool) (j : Fin n) : rowLane s (rowLane s j) = j := by
  cases s <;> simp [rowLane]

/-- The place of the lane numbered from the left. -/
lemma lanePlace_rowLane {n : ℕ} (s : Bool) (j : Fin n) :
    lanePlace n (rowLane s j) = -(endSign s * lanePlace n j) := by
  cases s
  · simp [rowLane, endSign]
  · have hj : ((j : ℕ) + 1 : ℕ) ≤ n := j.2
    simp only [rowLane, endSign, lanePlace, cond_true, if_true, one_mul, Fin.val_rev,
      Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Close to a point of a lane within the window of a slab the strands of a unit framed closed
graph have one colour, one framing and directions of one sign. -/
lemma IsUnitFramed.eventually_lane [T2Space M]
    {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M} {ρ : ℝ} (h : Γ.IsUnitFramed T.1 n ρ)
    (hρ : |ρ| ≤ 1) {e : Γ.Edge} (j : Fin (n e)) {r₀ : ℝ} (hr₀ : |r₀| < 3 / 2 + 1 / 30) :
    ∃ a₀ : T.1.Strand, ∃ ε₀ : ℝ, |ε₀| = 1 ∧ ∀ᶠ r in 𝓝 r₀, ∀ a, ∀ t ∈ T.1.domain a,
      T.1.curve a t = Γ.tube e !₂[r, ρ * lanePlace (n e) j, 0] →
        T.1.strandColour a = T.1.strandColour a₀ ∧ ∃ v : ℝ, 0 < v * ε₀ ∧
          T.1.velocity a t = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) !₂[r, ρ * lanePlace (n e) j, 0]
            (v • EuclideanSpace.single 0 1) ∧
          (T.1.band a t).2 = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) !₂[r, ρ * lanePlace (n e) j, 0]
            (ε₀ • EuclideanSpace.single 1 1) := by
  have hφ := Γ.isPositiveEmbedding_tube e
  set P : ℝ → Space := fun r => !₂[r, ρ * lanePlace (n e) j, 0]
  have hP : Continuous P := by fun_prop
  have hslab : ∀ r, |r| ≤ 2 → P r ∈ closedSlab := fun r hr => by
    refine ⟨by simpa [P] using hr, ?_, by simp [P]⟩
    simpa [P, abs_mul] using mul_le_one₀ hρ (abs_nonneg _)
      ((abs_lanePlace_lt _ j).le.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  have hdata : ∀ a, ∀ t ∈ T.1.domain a, ∀ r, |r| ≤ 3 / 2 + 1 / 30 →
      T.1.curve a t = Γ.tube e (P r) → ∃ v ε : ℝ, |ε| = 1 ∧ 0 < v * ε ∧
        T.1.velocity a t = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) (P r)
          (v • EuclideanSpace.single 0 1) ∧
        (T.1.band a t).2 = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) (P r)
          (ε • EuclideanSpace.single 1 1) :=
    fun a t ht r hr he => h.exists_band e a t ht (P r) (hslab r (hr.trans (by norm_num)))
      (by simpa [P] using hr) he
  let β : T.1.Strand → ℝ → ℝ := fun a t => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    (tangentMap (𝓡 3) (𝓡 3) (invFun (Γ.tube e)) (T.1.band a t)).2
  have hβ : ∀ a t r (ε : ℝ), T.1.curve a t = Γ.tube e (P r) →
      (T.1.band a t).2 = mfderiv (𝓡 3) (𝓡 3) (Γ.tube e) (P r)
        (ε • EuclideanSpace.single 1 1) → β a t = ε := fun a t r ε he hb => by
    have hband : T.1.band a t = tangentMap (𝓡 3) (𝓡 3) (Γ.tube e)
        ⟨P r, ε • EuclideanSpace.single 1 1⟩ := Bundle.TotalSpace.ext he (heq_of_eq hb)
    show EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) (tangentMap _ _ _ (T.1.band a t)).2 = ε
    rw [hband, tangentMap_invFun_left hφ.2.1 hφ.1 hφ.bijective_mfderiv]
    show (ε • EuclideanSpace.single 1 1 : Space) 1 = ε
    simp
  obtain ⟨a₀, t₀, ht₀, he₀⟩ := (h.isNormalForm.isStraightOver e).exists_param j r₀
    (abs_le.1 (hr₀.le.trans (by norm_num)))
  obtain ⟨v₀, ε₀, hε₀, -, -, hb₀⟩ := hdata a₀ t₀ ht₀ r₀ hr₀.le he₀
  refine ⟨a₀, ε₀, hε₀, ?_⟩
  set η := 3 / 2 + 1 / 30 - |r₀|
  have hη : 0 < η := sub_pos.2 hr₀
  have hseg : ∀ r ∈ Icc (r₀ - η) (r₀ + η), |r| ≤ 3 / 2 + 1 / 30 := fun r hr => by
    have : |r - r₀| ≤ η := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    linarith [abs_sub_abs_le_abs_sub r r₀, show η = 3 / 2 + 1 / 30 - |r₀| from rfl]
  set N : Set M := Γ.tube e '' (P '' Icc (r₀ - η) (r₀ + η))
  have hN : IsClosed N :=
    ((isCompact_Icc.image hP).image hφ.1.continuous).isClosed
  let bad : T.1.Strand → Set ℝ := fun a =>
    {t ∈ Icc (0 : ℝ) 1 ∩ T.1.curve a ⁻¹' N |
      T.1.strandColour a = T.1.strandColour a₀ → β a t * ε₀ ≤ 0}
  have hbad : ∀ a, IsCompact (bad a) := fun a => by
    have hsub : Icc (0 : ℝ) 1 ⊆ T.1.domain a := by
      rcases a with i | i
      exacts [subset_univ _, subset_rfl]
    have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ T.1.curve a ⁻¹' N) :=
      ((T.1.contMDiffOn_curve a).continuousOn.mono hsub).preimage_isClosed_of_isClosed
        isClosed_Icc hN
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1.1
    by_cases hk : T.1.strandColour a = T.1.strandColour a₀
    · simp only [bad, hk, true_implies]
      refine (((continuous_id.mul continuous_const).comp_continuousOn ?_ :
        ContinuousOn (fun t => β a t * ε₀) _)).preimage_isClosed_of_isClosed hcl isClosed_Iic
      intro t ht
      obtain ⟨_, -, hr⟩ : T.1.curve a t ∈ N := ht.2
      have h1 := (contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ) (n := ∞)
        Space (𝓡 3)).continuous
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp h1).continuousAt
        |>.comp_continuousWithinAt ((contMDiffAt_tangentMap_invFun hφ.2.1 hφ.1
          hφ.bijective_mfderiv ⟨_, hr⟩).continuousAt.comp_continuousWithinAt
          (((T.1.contMDiffOn_band a).continuousOn.mono fun _ h => hsub h.1) t ht))
    · simp only [bad, hk, false_implies, and_true, ofPred_mem_eq]
      exact hcl
  have hgood : ∀ a, Γ.tube e (P r₀) ∉ T.1.curve a '' bad a := by
    rintro a ⟨t, ⟨⟨ht, -⟩, hb⟩, he⟩
    have ht' : t ∈ T.1.domain a := by
      rcases a with i | i
      exacts [mem_univ t, ht]
    obtain ⟨rfl, -, -, -, hband⟩ := T.1.exists_shift_of_curve_eq ht₀ ht' (he₀.trans he.symm)
    have hnonpos := hb rfl
    rw [hβ a₀ t r₀ ε₀ he (by rw [hband]; exact hb₀)] at hnonpos
    nlinarith [abs_mul_abs_self ε₀]
  have hclosed : IsClosed (⋃ a, T.1.curve a '' bad a) :=
    isClosed_iUnion_of_finite fun a => ((hbad a).image_of_continuousOn
      ((T.1.contMDiffOn_curve a).continuousOn.mono fun t ht => by
        rcases a with i | i
        exacts [mem_univ t, ht.1.1])).isClosed
  filter_upwards [(hφ.1.continuous.comp hP).continuousAt.preimage_mem_nhds
      (hclosed.isOpen_compl.mem_nhds fun hm => by
        obtain ⟨a, ha⟩ := mem_iUnion.1 hm
        exact hgood a ha),
    Icc_mem_nhds (show r₀ - η < r₀ by linarith) (show r₀ < r₀ + η by linarith)] with r hr hrI
  intro a t ht he
  obtain ⟨k, hk⟩ : ∃ u ∈ Icc (0 : ℝ) 1, T.1.band a u = T.1.band a t := by
    rcases a with i | i
    · exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        by rw [← T.1.band_inl_add_int i (Int.fract t) ⌊t⌋, Int.fract_add_floor]⟩
    · exact ⟨t, ht, rfl⟩
  obtain ⟨v, ε, hε, hvε, hv, hb⟩ := hdata a t ht r (hseg r hrI) he
  have hcurve : T.1.curve a k = Γ.tube e (P r) :=
    (congrArg Bundle.TotalSpace.proj hk.2).trans he
  have hmem : k ∈ Icc (0 : ℝ) 1 ∩ T.1.curve a ⁻¹' N :=
    ⟨hk.1, show T.1.curve a k ∈ N from hcurve ▸ mem_image_of_mem _ (mem_image_of_mem P hrI)⟩
  have hn : ¬(T.1.strandColour a = T.1.strandColour a₀ → β a k * ε₀ ≤ 0) := fun hh =>
    hr (mem_iUnion.2 ⟨a, k, ⟨hmem, hh⟩, hcurve⟩)
  rw [Classical.not_imp, not_le, hβ a k r ε hcurve (by rw [hk.2]; exact hb)] at hn
  obtain rfl : ε = ε₀ := by
    rcases (abs_eq one_pos.le).1 hε with rfl | rfl <;>
      rcases (abs_eq one_pos.le).1 hε₀ with rfl | rfl <;>
        first | rfl | (norm_num at hn)
  exact ⟨hn.1, v, hvε, hv, hb⟩

namespace SpanningFrame

variable (F : Γ.SpanningFrame)

/-- The lanes end before the windows do. -/
lemma end_lt_window : 3 / 2 + F.scale * F.band < 3 / 2 + 1 / 30 := by
  nlinarith [F.scale_mul_le, mul_pos F.scale_pos F.size_pos]

/-- The coordinates of a point of a lane in the collar of the cube of a vertex. -/
lemma eq_of_star_eq_tube {e : Γ.Edge} {s : Bool} {z p : Space}
    (h0 : |z 0 - F.exit (e, s)| ≤ F.size) (h1 : |z 1 + 1| ≤ F.size) (h2 : |z 2| ≤ F.size)
    (he : F.star (Γ.endPoint (e, s)) z = Γ.tube e p) :
    p = !₂[endSign s * (3 / 2 + F.scale * (z 1 + 1)),
      -(endSign s * F.scale * (z 0 - F.exit (e, s))), F.scale * z 2] :=
  (Γ.isPositiveEmbedding_tube e).1.injective (he.symm.trans (F.star_eq e s z h0 h1 h2))

/-- The coordinates of a point of a lane in the collar of the top face of a cube across an edge. -/
lemma eq_of_mid_eq_tube {e : Γ.Edge} {s : Bool} {z p : Space}
    (h0 : |z 0 - F.top (e, s)| ≤ F.size) (h1 : |z 1 - 1| ≤ F.size) (h2 : |z 2| ≤ F.size)
    (he : F.mid e z = Γ.tube e p) :
    p = !₂[endSign s * (3 / 2 + F.scale * F.band + F.scale * (z 1 - 1)),
      -(endSign s * F.scale * (z 0 - F.top (e, s))), F.scale * z 2] :=
  (Γ.isPositiveEmbedding_tube e).1.injective (he.symm.trans (F.mid_eq e s z h0 h1 h2))

/-- A point of a graph in normal form in the cube of a vertex is above the collar or on a lane
towards the vertex. -/
lemma star_cases (h : Γ.IsNormalForm T n ρ') (hρ : |ρ'| ≤ F.lane) {v : Γ.Vertex} {z : Space}
    (hz : F.star v z ∈ T.image) :
    (z ∈ modelBox ∧ -1 + F.collar < z 1 ∧ F.star v z ∈ Γ.ball v '' Metric.ball 0 (12 / 5)) ∨
      ∃ e s, Γ.endPoint (e, s) = v ∧ ∃ p ∈ openSlab, |p 0| ≤ 5 / 3 ∧ 1 / 2 ≤ endSign s * p 0 ∧
        |p 1| ≤ F.lane ∧ p 2 = 0 ∧ F.star v z = Γ.tube e p := by
  obtain ⟨q, hq, he⟩ := F.range_star v (mem_range_self z)
  rw [← he] at hz
  rcases h.ball_cases hq hz with hq' | ⟨e, s, hv, p, hp, hp0, hs, hpe⟩
  · obtain ⟨z', hz', he'⟩ := F.star_ball v ⟨q, ball_subset_closedBall hq', rfl⟩
    obtain rfl := (F.isPositiveEmbedding_star v).1.injective (he'.trans he)
    exact .inl ⟨hz'.1, hz'.2, q, hq', he⟩
  · obtain ⟨hp2, hp1⟩ := h.lane_of_mem hp hp0 (hpe ▸ hz)
    exact .inr ⟨e, s, hv, p, hp, hp0, hs, hp1.trans hρ, hp2, he.symm.trans hpe⟩

/-- A graph in normal form with thin lanes is collared in the cube of every vertex. -/
theorem isCollared_star {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M}
    (h : Γ.IsNormalForm T.1 n ρ') (hρ : |ρ'| ≤ F.lane) (v : Γ.Vertex) :
    IsCollared (F.star v) T F.collar := by
  have himg : ∀ a, ∀ t ∈ T.1.domain a, T.1.curve a t ∈ T.1.image := fun a t ht =>
    .inl (mem_iUnion.2 ⟨a, t, ht, rfl⟩)
  refine ⟨F.collar_pos, fun a t ht z hz he => ?_, fun a t ht z hz he hlow => ?_,
    fun c r hr z _ he => ?_⟩
  · rcases F.star_cases h hρ (he ▸ himg a t ht) with
      ⟨hbox, -, -⟩ | ⟨e, s, rfl, p, hp, hp0, hs, hp1, hp2, hzp⟩
    · exact ⟨hbox 0, hbox 2, (abs_lt.1 (hbox 1)).2⟩
    · exact ((F.star_lane e s p hp hs hp0 hp1 hp2).2 z hz hzp).1
  · rcases F.star_cases h hρ (he ▸ himg a t ht) with
      ⟨-, hlow', -⟩ | ⟨e, s, rfl, p, hp, hp0, hs, hp1, hp2, hzp⟩
    · exact absurd hlow hlow'.not_ge
    obtain ⟨hb0, hb1, hb2⟩ := ((F.star_lane e s p hp hs hp0 hp1 hp2).2 z hz hzp).2 hlow
    obtain ⟨-, -, u, w, huw, hu, hw⟩ := h.exists_place_of_mem ht hp hp0 (he.trans hzp)
    have hev : F.star (Γ.endPoint (e, s)) =ᶠ[𝓝 z] fun y => Γ.tube e
        !₂[endSign s * (3 / 2 + F.scale) + endSign s * F.scale * y 1,
          endSign s * F.scale * F.exit (e, s) - endSign s * F.scale * y 0, F.scale * y 2] := by
      have c0 : ContinuousAt (fun y : Space => |y 0 - F.exit (e, s)|) z := by fun_prop
      have c1 : ContinuousAt (fun y : Space => |y 1 + 1|) z := by fun_prop
      have c2 : ContinuousAt (fun y : Space => |y 2|) z := by fun_prop
      filter_upwards [c0.eventually_lt_const hb0, c1.eventually_lt_const hb1,
        c2.eventually_lt_const hb2] with y y0 y1 y2
      rw [F.star_eq e s y y0.le y1.le y2.le]
      refine congrArg _ ?_
      ext i
      fin_cases i <;> simp <;> ring
    have hσ : endSign s ≠ 0 := by cases s <;> simp [endSign]
    obtain ⟨hz2, v', w', hv', hw', hrest⟩ :=
      exists_upright (mul_ne_zero hσ F.scale_pos.ne') F.scale_pos.ne' hev hzp hp2 huw
    exact ⟨hz2, v', w', hu.trans hv', hw.trans hw', hrest⟩
  · rcases F.star_cases h hρ (he ▸ (.inr (mem_iUnion.2 ⟨c, r, hr, rfl⟩) :
        T.1.coupon c r ∈ T.1.image)) with
      ⟨hbox, hlow, -⟩ | ⟨e, s, -, p, hp, hp0, -, -, -, hzp⟩
    · exact ⟨hbox, hlow⟩
    · exact absurd (he.trans hzp) (h.coupon_ne_tube hr hp hp0)

/-- A graph in normal form has no coupons in the cubes across the edges. -/
theorem coupon_notMem_mid (h : Γ.IsNormalForm T n ρ') (e : Γ.Edge) {c : Fin T.numCoupons}
    {r : ℝ × ℝ} (hr : r ∈ Icc (0 : ℝ × ℝ) 1) : T.coupon c r ∉ range (F.mid e) := fun hm => by
  obtain ⟨p, ⟨hp, hp0⟩, he⟩ := F.range_mid e hm
  exact h.coupon_ne_tube hr hp hp0.le he.symm

/-- A graph in normal form has no coupons in its part in the cube across an edge. -/
theorem coupons_restrict_mid (h : Γ.IsNormalForm T n ρ') (e : Γ.Edge) :
    ((RibbonPicture.ofGraph T).restrict (F.mid e '' closedBox)).coupons = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨⟨c, rfl⟩, q, z, -, he⟩
  exact F.coupon_notMem_mid h e q.2 ⟨z, he⟩

/-- A graph in normal form with thin lanes is collared in every turned cube across an edge. -/
theorem isCollared_mid {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M}
    (h : Γ.IsNormalForm T.1 n ρ') (hρ : |ρ'| ≤ F.lane) (e : Γ.Edge) :
    IsCollared (F.mid e ∘ halfTurnCube) T F.collar := by
  have hlanes : ∀ a, ∀ t ∈ T.1.domain a, ∀ z ∈ closedBox,
      T.1.curve a t = F.mid e (halfTurnCube z) → ∃ p ∈ openSlab, |p 0| ≤ 5 / 3 ∧ p 2 = 0 ∧
        F.mid e (halfTurnCube z) = Γ.tube e p ∧ (|z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1) ∧
        (z 1 ≤ -1 + F.collar → ∀ s, 0 ≤ endSign s * p 0 →
          |-z 0 - F.top (e, s)| < F.size ∧ |-z 1 - 1| < F.size ∧ |z 2| < F.size) := by
    intro a t ht z hz he
    obtain ⟨p, ⟨hp, hp0⟩, hzp⟩ := F.range_mid e (mem_range_self (halfTurnCube z))
    obtain ⟨hp2, hp1, -⟩ := h.exists_place_of_mem ht hp hp0.le (he.trans hzp.symm)
    have hz' : halfTurnCube z ∈ closedBox := fun j => by
      fin_cases j <;> simpa [halfTurnCube] using hz _
    obtain ⟨⟨s0, s2, s1⟩, hcol⟩ :=
      (F.mid_lane e p hp hp0.le (hp1.trans hρ) hp2).2 _ hz' hzp.symm
    simp only [halfTurnCube, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      abs_neg] at s0 s1 s2 hcol
    refine ⟨p, hp, hp0.le, hp2, hzp.symm, ⟨by simpa using s0, by simpa using s2, by simpa using s1⟩,
      fun hlow s hs => ?_⟩
    simpa using hcol (by simp; linarith) s hs
  refine ⟨F.collar_pos, fun a t ht z hz he => ?_, fun a t ht z hz he hlow => ?_,
    fun c r hr z _ he => absurd ⟨_, he.symm⟩ (F.coupon_notMem_mid h e hr)⟩
  · obtain ⟨_, _, _, _, _, hside, -⟩ := hlanes a t ht z hz he
    exact hside
  · obtain ⟨p, hp, hp0, hp2, hzp, -, hcol⟩ := hlanes a t ht z hz he
    obtain ⟨s, hs⟩ : ∃ s, 0 ≤ endSign s * p 0 := by
      rcases le_total 0 (p 0) with h' | h'
      · exact ⟨true, by simpa [endSign] using h'⟩
      · exact ⟨false, by simpa [endSign] using h'⟩
    obtain ⟨hb0, hb1, hb2⟩ := hcol hlow s hs
    obtain ⟨-, -, u, w, huw, hu, hw⟩ := h.exists_place_of_mem ht hp hp0 (he.trans hzp)
    have hev : F.mid e ∘ halfTurnCube =ᶠ[𝓝 z] fun y => Γ.tube e
        !₂[endSign s * (3 / 2 + F.scale * F.band - F.scale) + -(endSign s * F.scale) * y 1,
          endSign s * F.scale * F.top (e, s) - -(endSign s * F.scale) * y 0, F.scale * y 2] := by
      have c0 : ContinuousAt (fun y : Space => |-y 0 - F.top (e, s)|) z := by fun_prop
      have c1 : ContinuousAt (fun y : Space => |-y 1 - 1|) z := by fun_prop
      have c2 : ContinuousAt (fun y : Space => |y 2|) z := by fun_prop
      filter_upwards [c0.eventually_lt_const hb0, c1.eventually_lt_const hb1,
        c2.eventually_lt_const hb2] with y y0 y1 y2
      rw [comp_apply, F.mid_eq e s (halfTurnCube y) (by simpa [halfTurnCube] using y0.le)
        (by simpa [halfTurnCube] using y1.le) (by simpa [halfTurnCube] using y2.le)]
      refine congrArg _ ?_
      ext i
      fin_cases i <;> simp [halfTurnCube] <;> ring
    have hσ : endSign s ≠ 0 := by cases s <;> simp [endSign]
    obtain ⟨hz2, v', w', hv', hw', hrest⟩ := exists_upright
      (neg_ne_zero.2 (mul_ne_zero hσ F.scale_pos.ne')) F.scale_pos.ne' hev hzp hp2 huw
    exact ⟨hz2, v', w', hu.trans hv', hw.trans hw', hrest⟩

/-- A graph in normal form with thin lanes lies in the cubes of the frame. -/
theorem image_subset_cubes (h : Γ.IsNormalForm T n ρ') (hρ : |ρ'| ≤ F.lane) :
    T.image ⊆ (⋃ v, F.star v '' closedBox) ∪ ⋃ e, F.mid e '' closedBox := by
  intro y hy
  rcases h.image_subset hy with hb | hs
  · obtain ⟨v, q, hq, rfl⟩ := mem_iUnion.1 hb
    obtain ⟨z, hz, he⟩ := F.star_ball v ⟨q, ball_subset_closedBall hq, rfl⟩
    exact .inl (mem_iUnion.2 ⟨v, z, RibbonTangle.modelBox_subset_closedBox hz.1, he⟩)
  · obtain ⟨e, p, ⟨hp, hp0⟩, rfl⟩ := mem_iUnion.1 hs
    obtain ⟨hp2, hp1⟩ := h.lane_of_mem hp hp0 hy
    rcases le_or_gt |p 0| (3 / 2 + F.scale * F.band) with hle | hgt
    · exact .inr (mem_iUnion.2 ⟨e, (F.mid_lane e p hp hp0 (hp1.trans hρ) hp2).1 hle⟩)
    · obtain ⟨s, hs⟩ : ∃ s, endSign s * p 0 = |p 0| := by
        rcases le_total 0 (p 0) with h' | h'
        · exact ⟨true, by simp [endSign, abs_of_nonneg h']⟩
        · exact ⟨false, by simp [endSign, abs_of_nonpos h']⟩
      have := mul_pos F.scale_pos F.band_pos
      exact .inl (mem_iUnion.2 ⟨_, (F.star_lane e s p hp (by linarith) hp0
        (hp1.trans hρ) hp2).1 (by linarith)⟩)

/-- Near the bottom face of the cube of a vertex a graph in normal form with thin lanes lies in
cubes across edges. -/
theorem exists_bottom_collar {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M}
    (h : Γ.IsNormalForm T.1 n ρ') (hρ : |ρ'| ≤ F.lane) (v : Γ.Vertex) :
    ∃ δ, IsCollared (F.star v) T δ ∧ ∀ z ∈ bottomSlab δ, F.star v z ∈ T.1.image →
      F.star v z ∈ ⋃ e, F.mid e '' closedBox := by
  have hmono : ∀ δ, 0 < δ → δ ≤ F.collar → IsCollared (F.star v) T δ := fun δ hδ hle => by
    have hc := F.isCollared_star h hρ v
    exact ⟨hδ, hc.strand_mem, fun a t ht z hz he hlow => hc.collar a t ht z hz he (by linarith),
      fun c p hp z hz he => ⟨(hc.coupon_mem c p hp z hz he).1,
        lt_of_le_of_lt (by linarith) (hc.coupon_mem c p hp z hz he).2⟩⟩
  refine ⟨min F.collar F.band, hmono _ (lt_min F.collar_pos F.band_pos) (min_le_left ..),
    fun z hz hT => ?_⟩
  have hlow : z 1 ≤ -1 + F.collar := hz.2.trans (by linarith [min_le_left F.collar F.band])
  rcases F.star_cases h hρ hT with
    ⟨-, hlow', -⟩ | ⟨e, s, rfl, p, hp, hp0, hs, hp1, hp2, hzp⟩
  · exact absurd hlow hlow'.not_ge
  obtain ⟨hb0, hb1, hb2⟩ := ((F.star_lane e s p hp hs hp0 hp1 hp2).2 z hz.1 hzp).2 hlow
  have hp' := congrArg (fun y : Space => y 0) (F.eq_of_star_eq_tube hb0.le hb1.le hb2.le hzp)
  have hnonneg : 0 ≤ z 1 + 1 := by linarith [(abs_le.1 (hz.1 1)).1]
  have hle : z 1 + 1 ≤ F.band := by linarith [hz.2, min_le_right F.collar F.band]
  have hp0' : |p 0| ≤ 3 / 2 + F.scale * F.band := by
    simp at hp'
    rw [hp', abs_mul, (endSign_sq s).2, one_mul, abs_of_nonneg (by nlinarith [F.scale_pos])]
    nlinarith [F.scale_pos]
  exact hzp ▸ mem_iUnion.2 ⟨e, (F.mid_lane e p hp hp0 hp1 hp2).1 hp0'⟩

/-- The place in the row at the top face of the cube across an edge of a lane at one end. -/
def topLanePlace (ρ : ℝ) (e : Γ.Edge) (s : Bool) {m : ℕ} (j : Fin m) : ℝ :=
  F.top (e, s) + ρ / F.scale * lanePlace m j

/-- The places of the lanes at an end are in their order. -/
lemma topLanePlace_strictMono {ρ : ℝ} (hρ : 0 < ρ) (e : Γ.Edge) (s : Bool) (m : ℕ) :
    StrictMono (F.topLanePlace ρ e s (m := m)) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_left (lanePlace_strictMono m h) (div_pos hρ F.scale_pos)) _

/-- The places of thin lanes are near the exit of their end. -/
lemma abs_topLanePlace_sub {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ F.lane) (e : Γ.Edge) (s : Bool) {m : ℕ}
    (j : Fin m) : |F.topLanePlace ρ e s j - F.top (e, s)| < F.size := by
  rw [topLanePlace, add_sub_cancel_left, abs_mul, abs_of_pos (div_pos hρ0 F.scale_pos)]
  have h1 : ρ / F.scale ≤ F.size :=
    (div_le_iff₀ F.scale_pos).2 (by linarith [F.lane_le, mul_comm F.scale F.size])
  nlinarith [abs_lanePlace_lt m j, abs_nonneg (lanePlace m j), F.size_pos]

/-- At the top face of the cube across an edge a unit framed graph with thin lanes shows a row of
vertical strands at the places of its lanes, those of the true end on the left. -/
theorem exists_rows [T2Space M] {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) M} {ρ : ℝ}
    (h : Γ.IsUnitFramed T.1 n ρ) (hρ0 : 0 < ρ) (hρ : ρ ≤ F.lane) (e : Γ.Edge) :
    ∃ (l r : List (TangleEnd κ)) (pl : Fin l.length → ℝ) (pr : Fin r.length → ℝ) (ε : ℝ),
      0 < ε ∧ l.length = n e ∧ r.length = n e ∧ StrictMono pl ∧ StrictMono pr ∧
      (∀ i, |pl i - F.top (e, true)| < F.size) ∧ (∀ i, |pr i - F.top (e, false)| < F.size) ∧
      (∀ x ∈ l ++ r, ∃ a, T.1.strandColour a = x.1) ∧
      (RibbonPicture.ofGraph T.1).restrict (F.mid e '' topSlab ε) =
        ((rowPicture (Coupon := Coupon) (l ++ r) F.unit_pos
          (Fin.append pl pr ∘ Fin.cast List.length_append)).restrict (topSlab ε)).map
            (F.mid e) := by
  have hρ1 : |ρ| ≤ 1 := by rw [abs_of_pos hρ0]; exact hρ.trans F.lane_le_one
  have hρl : |ρ| ≤ F.lane := by rwa [abs_of_pos hρ0]
  have hS := F.scale_pos
  have hwin : ∀ s, |endSign s * (3 / 2 + F.scale * F.band)| < 3 / 2 + 1 / 30 := fun s => by
    rw [abs_mul, (endSign_sq s).2, one_mul, abs_of_pos (by nlinarith [F.band_pos])]
    exact F.end_lt_window
  choose a₀ ε₀ hε₀ hev using fun (q : Bool × Fin (n e)) =>
    h.eventually_lane hρ1 (e := e) (rowLane q.1 q.2) (hwin q.1)
  let lvl : Bool → ℝ → ℝ := fun s y =>
    endSign s * (3 / 2 + F.scale * F.band + F.scale * (y - 1))
  have hnear := eventually_all.2 fun q : Bool × Fin (n e) =>
    ((show Continuous (lvl q.1) by fun_prop).tendsto' 1
      (endSign q.1 * (3 / 2 + F.scale * F.band)) (by simp [lvl])).eventually (hev q)
  obtain ⟨η, hη, hnear⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  set ε := min (min η F.collar) (F.size / 2) with hεdef
  have hεη : ε ≤ η := (min_le_left ..).trans (min_le_left ..)
  have hεc : ε ≤ F.collar := (min_le_left ..).trans (min_le_right ..)
  have hεs : ε ≤ F.size / 2 := min_le_right ..
  let tip : Bool → Fin (n e) → TangleEnd κ := fun s j =>
    (T.1.strandColour (a₀ (s, j)), decide (0 < endSign s * ε₀ (s, j)))
  set l := List.ofFn (tip true) with hl
  set r := List.ofFn (tip false) with hr
  have hll : l.length = n e := List.length_ofFn
  have hrl : r.length = n e := List.length_ofFn
  refine ⟨l, r, fun i => F.topLanePlace ρ e true (Fin.cast hll i),
    fun i => F.topLanePlace ρ e false (Fin.cast hrl i), ε,
    lt_min (lt_min hη F.collar_pos) (half_pos F.size_pos), hll, hrl,
    fun i i' hii => F.topLanePlace_strictMono hρ0 e true _ hii,
    fun i i' hii => F.topLanePlace_strictMono hρ0 e false _ hii,
    fun i => F.abs_topLanePlace_sub hρ0 hρ e true _,
    fun i => F.abs_topLanePlace_sub hρ0 hρ e false _,
    fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx <;>
      exact ⟨_, rfl⟩
  -- the strands of the row, by end and lane
  let V : Bool × Fin (n e) → StepStrand κ := fun q => StepStrand.vertical (tip q.1 q.2) F.unit_pos
    (F.topLanePlace ρ e q.1 q.2) (lo := -2) (hi := 2) (by norm_num)
  obtain ⟨idx, hidx, hsurj⟩ : ∃ idx : Fin (l ++ r).length → Bool × Fin (n e),
      (∀ i, StepStrand.vertical ((l ++ r).get i) F.unit_pos
        ((Fin.append (fun i => F.topLanePlace ρ e true (Fin.cast hll i))
          (fun i => F.topLanePlace ρ e false (Fin.cast hrl i)) ∘ Fin.cast List.length_append) i)
        (lo := -2) (hi := 2) (by norm_num) = V (idx i)) ∧ Surjective idx := by
    refine ⟨Fin.append (fun i => (true, Fin.cast hll i)) (fun i => (false, Fin.cast hrl i)) ∘
      Fin.cast List.length_append, fun i => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, Fin.cast List.length_append.symm k = i :=
        ⟨Fin.cast List.length_append i, rfl⟩
      revert k
      refine Fin.addCases (fun k => ?_) (fun k => ?_)
      · have hget : (l ++ r).get (Fin.cast List.length_append.symm (Fin.castAdd r.length k)) =
            tip true (Fin.cast hll k) :=
          (List.getElem_append_left k.2).trans ((List.getElem_ofFn _).trans rfl)
        simp only [comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_left, hget]
        rfl
      · have hget : (l ++ r).get (Fin.cast List.length_append.symm (Fin.natAdd l.length k)) =
            tip false (Fin.cast hrl k) := by
          simp [hr, List.getElem_append_right]
          rfl
        simp only [comp_apply, Fin.cast_cast, Fin.cast_eq_self, Fin.append_right, hget]
        rfl
    · rintro ⟨s, j⟩
      cases s
      · exact ⟨Fin.cast List.length_append.symm (Fin.natAdd _ (Fin.cast hrl.symm j)), by simp⟩
      · exact ⟨Fin.cast List.length_append.symm (Fin.castAdd _ (Fin.cast hll.symm j)), by simp⟩
  -- the decorated points of the graph over the place of a strand are those of the strand
  have key : ∀ q t, (V q).height t ∈ Icc (1 - ε) 1 → t ∈ Icc (0 : ℝ) 1 → ∀ a,
      ∀ u ∈ T.1.domain a, T.1.curve a u = F.mid e ((V q).point ((V q).height t)) →
      ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, (tangentMap (𝓡 3) (𝓡 3) (F.mid e) ((V q).band t),
        tangentMap (𝓡 3) (𝓡 3) (F.mid e) (RibbonExamples.framedPoint
          ((V q).point ((V q).height t)) (r • (V q).rate • (V q).slope ((V q).height t))),
        (V q).colour) =
        (T.1.band a u, (⟨T.1.curve a u, (c * r) • T.1.velocity a u⟩ : TangentBundle (𝓡 3) M),
          T.1.strandColour a) := by
    rintro ⟨s, j⟩ t hy _ a u hu he
    set y := (V (s, j)).height t
    set z := (V (s, j)).point y with hzdef
    have hz0 : z 0 = F.topLanePlace ρ e s j := rfl
    have hz1 : z 1 = y := rfl
    have hz2 : z 2 = 0 := rfl
    set σ := endSign s with hσdef
    set p₀ : Space := !₂[σ * (3 / 2 + F.scale * F.band - F.scale), σ * F.scale * F.top (e, s), 0]
    set D : Space →L[ℝ] Space :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (!₂[σ * F.scale, 0, 0] : Space) +
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
          (!₂[0, -(σ * F.scale), 0] : Space) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (!₂[0, 0, F.scale] : Space)
    have hA : ∀ w : Space, p₀ + D w = !₂[σ * (3 / 2 + F.scale * F.band + F.scale * (w 1 - 1)),
        -(σ * F.scale * (w 0 - F.top (e, s))), F.scale * w 2] := fun w => by
      ext i
      fin_cases i <;> simp [p₀, D] <;> ring
    have hb0 : |z 0 - F.top (e, s)| < F.size := F.abs_topLanePlace_sub hρ0 hρ e s j
    have hb1 : |z 1 - 1| < F.size := by
      rw [hz1, abs_lt]
      constructor <;> linarith [hy.1, hy.2, F.size_pos]
    have hev' : F.mid e =ᶠ[𝓝 z] fun w => Γ.tube e (p₀ + D w) := by
      have c0 : ContinuousAt (fun w : Space => |w 0 - F.top (e, s)|) z := by fun_prop
      have c1 : ContinuousAt (fun w : Space => |w 1 - 1|) z := by fun_prop
      have c2 : ContinuousAt (fun w : Space => |w 2|) z := by fun_prop
      filter_upwards [c0.eventually_lt_const hb0, c1.eventually_lt_const hb1,
        c2.eventually_lt_const (show |z 2| < F.size by rw [hz2, abs_zero]; exact F.size_pos)]
        with w w0 w1 w2
      rw [hA w]
      exact F.mid_eq e s w w0.le w1.le w2.le
    have hq : p₀ + D z = !₂[lvl s y, ρ * lanePlace (n e) (rowLane s j), 0] := by
      rw [hA z, lanePlace_rowLane, hz0, hz1, hz2, topLanePlace]
      ext i
      fin_cases i <;> simp [lvl, hσdef]
      field_simp
    have hmid : F.mid e z = Γ.tube e !₂[lvl s y, ρ * lanePlace (n e) (rowLane s j), 0] :=
      hev'.self_of_nhds.trans (congrArg _ hq)
    have hball : y ∈ Metric.closedBall (1 : ℝ) η := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    obtain ⟨hcol, v, hv0, hv, hb⟩ := hnear hball (s, j) a u hu (he.trans hmid)
    dsimp only at hv hb
    have hup : (V (s, j)).up = decide (0 < σ * ε₀ (s, j)) := rfl
    have hσ : σ = 1 ∨ σ = -1 := by cases s <;> simp [hσdef, endSign]
    have hε := (abs_eq one_pos.le).1 (hε₀ (s, j))
    have hfr : D (V (s, j)).framing = ε₀ (s, j) • EuclideanSpace.single 1 1 := by
      have hw : (V (s, j)).width = F.scale⁻¹ := rfl
      ext i
      fin_cases i <;> simp [D, StepStrand.framing, hw]
      rw [hup]
      rcases hσ with hσ | hσ <;> rcases hε with hε | hε <;> norm_num [hσ, hε, hS.ne']
    have hsl : D ((V (s, j)).slope y) = (σ * F.scale) • EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [D, StepStrand.slope, V, StepStrand.vertical]
    refine ⟨σ * F.scale * (V (s, j)).rate / v, ?_, fun r => ?_⟩
    · have hrate := (V (s, j)).rate_pos
      rw [hup] at hrate
      rcases hσ with hσ | hσ <;> rcases hε with hε | hε <;>
        norm_num [hσ, hε] at hrate hv0 ⊢ <;>
        first
          | exact div_pos (mul_pos hS hrate) hv0
          | exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hS hrate) hv0
          | exact div_pos_of_neg_of_neg (neg_neg_of_pos (mul_pos hS hrate)) hv0
          | exact div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hS hrate)) hv0
    refine Prod.ext (Bundle.TotalSpace.ext he.symm (heq_of_eq ?_))
      (Prod.ext (Bundle.TotalSpace.ext he.symm (heq_of_eq ?_)) hcol.symm)
    · show mfderiv (𝓡 3) (𝓡 3) (F.mid e) z (V (s, j)).framing = _
      rw [mfderiv_eq_of_affine hev', hfr, hq, hb]
      rfl
    · show mfderiv (𝓡 3) (𝓡 3) (F.mid e) z (r • (V (s, j)).rate • (V (s, j)).slope y : Space) =
        (σ * F.scale * (V (s, j)).rate / v * r) • (T.1.velocity a u : Space)
      have hD : D (r • (V (s, j)).rate • (V (s, j)).slope y) =
          (σ * F.scale * (V (s, j)).rate / v * r) • (v • EuclideanSpace.single 0 1) := by
        rw [map_smul, map_smul, hsl, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp [left_ne_zero_of_mul hv0.ne']
      rw [mfderiv_eq_of_affine hev', hD, hq, hv]
      exact map_smul _ _ _
  have hsub : topSlab ε ⊆ closedBox := fun z hz => hz.1
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_
  · rintro ⟨⟨a, u, hu, r, hr, rfl⟩, z, hz, he⟩
    change F.mid e z = T.1.curve a u at he
    obtain ⟨p, ⟨hp, hp0⟩, hzp⟩ := F.range_mid e (mem_range_self z)
    obtain ⟨hp2, ⟨k, hk⟩, -⟩ := (h.isNormalForm.isStraightOver e).exists_place a u hu p
      ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩ (abs_le.1 hp0.le) (he.symm.trans hzp.symm)
    have himg : Γ.tube e p ∈ T.1.image := by
      rw [hzp, he]
      exact .inl (mem_iUnion.2 ⟨a, u, hu, rfl⟩)
    obtain ⟨-, hp1⟩ := h.isNormalForm.lane_of_mem hp hp0.le himg
    obtain ⟨s, hs⟩ : ∃ s, 0 ≤ endSign s * p 0 := by
      rcases le_total 0 (p 0) with h' | h'
      · exact ⟨true, by simpa [endSign] using h'⟩
      · exact ⟨false, by simpa [endSign] using h'⟩
    obtain ⟨hb0, hb1, hb2⟩ := ((F.mid_lane e p hp hp0.le (hp1.trans hρl) hp2).2 z (hsub hz)
      hzp.symm).2 (by linarith [hz.2]) s hs
    have hp' := F.eq_of_mid_eq_tube hb0.le hb1.le hb2.le hzp.symm
    have hσ : endSign s ≠ 0 := by cases s <;> simp [endSign]
    have hz2 : z 2 = 0 := by
      have := congrArg (fun y : Space => y 2) hp'
      simpa [hp2, hS.ne'] using this
    set j := rowLane s k with hj
    have hz0 : z 0 = F.topLanePlace ρ e s j := by
      have h1 := congrArg (fun y : Space => y 1) hp'
      have hσ2 := (endSign_sq s).1
      simp [hk] at h1
      rw [← rowLane_rowLane s k, ← hj, lanePlace_rowLane] at h1
      rw [topLanePlace]
      field_simp
      refine mul_left_cancel₀ hσ ?_
      linear_combination h1
    have hyV : z 1 ∈ Icc (V (s, j)).lo (V (s, j)).hi := by
      show z 1 ∈ Icc (-2 : ℝ) 2
      have := abs_le.1 (hz.1 1)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    obtain ⟨t, ht, hty⟩ := (V (s, j)).bijOn_height.surjOn hyV
    have hpoint : (V (s, j)).point ((V (s, j)).height t) = z := by
      rw [hty]
      ext i
      fin_cases i
      exacts [hz0.symm, rfl, hz2.symm]
    obtain ⟨c, hc, hdec⟩ := key (s, j) t
      (hty ▸ ⟨hz.2, (abs_le.1 (hz.1 1)).2⟩) ht a u hu (hpoint.symm ▸ he.symm)
    obtain ⟨i, hi⟩ := hsurj (s, j)
    refine ⟨_, ⟨(mem_ribbons_stepPicture _ _).2 ⟨i, t, ht, r / c, div_pos hr hc, rfl⟩, ?_⟩, ?_⟩
    · simp only [hidx, hi]
      show (V (s, j)).point _ ∈ topSlab ε
      exact hpoint ▸ hz
    · simp only [hidx, hi]
      refine (hdec (r / c)).trans ?_
      rw [mul_div_cancel₀ _ hc.ne']
  · rintro ⟨_, ⟨hd, hz⟩, rfl⟩
    obtain ⟨i, t, ht, r, hr, rfl⟩ := (mem_ribbons_stepPicture _ _).1 hd
    simp only [hidx] at hz ⊢
    change (V (idx i)).point ((V (idx i)).height t) ∈ topSlab ε at hz
    have hy : (V (idx i)).height t ∈ Icc (1 - ε) 1 := ⟨hz.2, (abs_le.1 (hz.1 1)).2⟩
    obtain ⟨p, ⟨hp, hp0⟩, hzp⟩ :=
      F.range_mid e (mem_range_self ((V (idx i)).point ((V (idx i)).height t)))
    have hb0 := F.abs_topLanePlace_sub hρ0 hρ e (idx i).1 (idx i).2
    have hp' := F.eq_of_mid_eq_tube (s := (idx i).1)
      (z := (V (idx i)).point ((V (idx i)).height t)) hb0.le
      (by
        rw [StepStrand.point_apply_one, abs_le]
        constructor <;> linarith [hy.1, hy.2, F.size_pos])
      (by simp [V, StepStrand.vertical, F.size_pos.le]) hzp.symm
    obtain ⟨a, u, hu, hau⟩ := (h.isNormalForm.isStraightOver e).exists_param
      (rowLane (idx i).1 (idx i).2) (p 0) (abs_le.1 hp0.le)
    have he : T.1.curve a u = F.mid e ((V (idx i)).point ((V (idx i)).height t)) := by
      rw [hau, ← hzp]
      refine congrArg _ ?_
      rw [hp', lanePlace_rowLane]
      ext k
      fin_cases k <;> simp [V, StepStrand.vertical, topLanePlace]
      field_simp
    obtain ⟨c, hc, hdec⟩ := key (idx i) t hy ht a u hu he
    exact ⟨⟨a, u, hu, c * r, mul_pos hc hr, hdec r⟩, mem_image_of_mem _ hz⟩
  · refine (eq_empty_iff_forall_notMem.2 ?_).trans (eq_empty_iff_forall_notMem.2 ?_).symm
    · rintro _ ⟨⟨c, rfl⟩, q, z, -, he⟩
      exact F.coupon_notMem_mid h.isNormalForm e q.2 ⟨z, he⟩
    · rintro _ ⟨_, ⟨⟨c, -⟩, -⟩, -⟩
      exact c.elim

end SpanningFrame

end Canon.Skein.GraphModel

end
