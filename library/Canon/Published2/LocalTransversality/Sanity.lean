/-
Tests for local transversality.
-/
import Canon.Export.Waldhausen.PinchedCrossing
import Canon.Lemmas.Links2.LocalTransversality
import Canon.Published2.LocalTransversality
import Canon.TopManifold.FramedSurface
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for local transversality

* Links with `TopManifold.MeetOnceTransversely` and `Export.SurfaceCrossing`.
* Examples: perpendicular planes, parallel lines, a cylinder and a plane across it.
* Non-examples: a hypersurface and itself, a parabola and its tangent, a line and a half-line that
  starts on it, two lines of 3-space that meet, taken with codimension one, and two hypersurfaces
  whose common part is no manifold.
-/

namespace Published2.LocalTransversalitySanity

open Topology Set Metric

variable {X : Type*} [TopologicalSpace X] {k l : ℕ} {S T : Set X}

/-! ### Links with the library -/

/-- Four-space as the product of a point and two planes, the last two coordinates first. -/
noncomputable def fourSpace : EuclideanSpace ℝ (Fin 4) ≃ₜ
    EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) where
  toFun y := (0, !₂[y 2, y 3], !₂[y 0, y 1])
  invFun q := !₂[q.2.2 0, q.2.2 1, q.2.1 0, q.2.1 1]
  left_inv y := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_) <;>
    · ext i
      fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates of a point of four-space that vanish together with the first plane
coordinate. -/
theorem fourSpace_fst_eq_zero (y : EuclideanSpace ℝ (Fin 4)) :
    (fourSpace y).2.1 = 0 ↔ y 2 = 0 ∧ y 3 = 0 := by
  refine ⟨fun h => ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩, fun h => ?_⟩
  ext i
  fin_cases i
  exacts [h.1, h.2]

/-- The coordinates of a point of four-space that vanish together with the second plane
coordinate. -/
theorem fourSpace_snd_eq_zero (y : EuclideanSpace ℝ (Fin 4)) :
    (fourSpace y).2.2 = 0 ↔ y 0 = 0 ∧ y 1 = 0 := by
  refine ⟨fun h => ⟨congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩, fun h => ?_⟩
  ext i
  fin_cases i
  exacts [h.1, h.2]

/-- A chart carries a subset to a given set exactly when its points are those with values in the
set. -/
theorem image_inter_eq_iff {Y : Type*} [TopologicalSpace Y] (Φ : OpenPartialHomeomorph X Y)
    (A : Set X) (B : Set Y) :
    Φ '' (Φ.source ∩ A) = Φ.target ∩ B ↔ ∀ q ∈ Φ.source, q ∈ A ↔ Φ q ∈ B := by
  constructor
  · refine fun h q hq => ⟨fun hA => (h.subset ⟨q, ⟨hq, hA⟩, rfl⟩).2, fun hB => ?_⟩
    obtain ⟨x, hx, hxq⟩ := h.superset ⟨Φ.map_source hq, hB⟩
    exact Φ.injOn hx.1 hq hxq ▸ hx.2
  · intro h
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨q, ⟨hq, hA⟩, rfl⟩
      exact ⟨Φ.map_source hq, (h q hq).1 hA⟩
    · refine ⟨Φ.symm y, ⟨Φ.map_target hy.1, (h _ (Φ.map_target hy.1)).2 ?_⟩, Φ.right_inv hy.1⟩
      rw [Φ.right_inv hy.1]
      exact hy.2

/-- Link with `TopManifold.MeetOnceTransversely`: two subsets of a 4-manifold meet transversely in
one point when they have one common point and are locally transverse, both of codimension two. -/
theorem meetOnceTransversely_iff :
    TopManifold.MeetOnceTransversely S T ↔ (∃ p, S ∩ T = {p}) ∧ IsLocallyTransverse 2 2 S T := by
  constructor
  · rintro ⟨p, hp, Φ, hΦ, hS, hT⟩
    refine ⟨⟨p, hp⟩, fun q hq => ?_⟩
    obtain rfl : q = p := by
      rw [hp] at hq
      exact hq
    refine ⟨0, Φ.transHomeomorph fourSpace, hΦ, fun x hx => ?_⟩
    rw [(image_inter_eq_iff Φ S _).1 hS x hx, (image_inter_eq_iff Φ T _).1 hT x hx]
    exact ⟨(fourSpace_fst_eq_zero _).symm, (fourSpace_snd_eq_zero _).symm⟩
  · rintro ⟨⟨p, hp⟩, h⟩
    have hpST : p ∈ S ∩ T := hp ▸ mem_singleton p
    obtain ⟨m, φ, hφ, h⟩ := h p hpST
    -- the common part is a point, so it has dimension zero
    obtain rfl : m = 0 := by
      by_contra hm
      have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      refine (Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin m)) (φ p).1).ne
        ((isOpen_singleton_iff_punctured_nhds _).1 ?_)
      convert φ.open_target.preimage (f := fun x : EuclideanSpace ℝ (Fin m) => (x,
        (0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))))
        (continuous_id.prodMk continuous_const) using 1
      refine subset_antisymm ?_ fun x hx => ?_
      · rintro _ rfl
        rw [mem_preimage, show ((φ p).1, (0 : EuclideanSpace ℝ (Fin 2)),
          (0 : EuclideanSpace ℝ (Fin 2))) = φ p from
          Prod.ext rfl (Prod.ext ((h p hφ).1.1 hpST.1).symm ((h p hφ).2.1 hpST.2).symm)]
        exact φ.map_source hφ
      · have h1 : φ.symm (x, 0, 0) ∈ S ∩ T := by
          have h1 := h _ (φ.map_target hx)
          rw [φ.right_inv hx] at h1
          exact ⟨h1.1.2 rfl, h1.2.2 rfl⟩
        rw [hp] at h1
        rw [mem_singleton_iff, ← h1, φ.right_inv hx]
    refine ⟨p, hp, φ.transHomeomorph fourSpace.symm, hφ,
      (image_inter_eq_iff _ _ _).2 fun q hq => ?_, (image_inter_eq_iff _ _ _).2 fun q hq => ?_⟩
    · refine (h q hq).1.trans ?_
      conv_lhs => rw [← fourSpace.apply_symm_apply (φ q)]
      exact fourSpace_fst_eq_zero _
    · refine (h q hq).2.trans ?_
      conv_lhs => rw [← fourSpace.apply_symm_apply (φ q)]
      exact fourSpace_snd_eq_zero _

/-- Link with `Export.SurfaceCrossing`: surfaces that cross in `O` in that sense, along curves, are
locally transverse in `O`. -/
theorem isLocallyTransverse_of_surfaceCrossing {O : Set X} (C : Export.SurfaceCrossing S T O)
    (h : ∀ p : (S ∩ T ∩ O : Set X),
      ∃ ψ : OpenPartialHomeomorph (S ∩ T ∩ O : Set X) (EuclideanSpace ℝ (Fin 1)), p ∈ ψ.source) :
    IsLocallyTransverse 1 1 (S ∩ O) (T ∩ O) := by
  refine isLocallyTransverse_one_one_iff.2 fun p hp => ⟨1, ?_⟩
  obtain ⟨ψ, hψ⟩ := h ⟨p, ⟨hp.1.1, hp.2.1⟩, hp.1.2⟩
  have h1 := exists_chart_of_product (S := S ∩ O) (T := T ∩ O) C.isOpenEmbedding_tube
    (fun w a b => ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩) ψ hψ
  · rwa [C.tube_zero] at h1
  · obtain ⟨h', h1⟩ := C.left_tube w a b
    exact (congrArg Prod.snd (C.left.isOpenEmbedding.injective
      ((C.left.zero ⟨_, h⟩).trans h1.symm))).symm
  · rintro rfl
    exact (C.left_tube _ 0 b).elim fun h _ => h
  · obtain ⟨h', h1⟩ := C.right_tube w a b
    exact (congrArg Prod.snd (C.right.isOpenEmbedding.injective
      ((C.right.zero ⟨_, h⟩).trans h1.symm))).symm
  · rintro rfl
    exact (C.right_tube _ a 0).elim fun h _ => h

/-! ### Examples and non-examples -/

/-- Example: perpendicular planes are locally transverse. -/
theorem isLocallyTransverse_planes (m k l : ℕ) :
    IsLocallyTransverse k l
      {q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l) |
        q.2.1 = 0}
      {q | q.2.2 = 0} :=
  fun _ _ => ⟨m, OpenPartialHomeomorph.refl _, mem_univ _, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

/-- Example: parallel lines of the plane are locally transverse, as they do not meet. -/
theorem isLocallyTransverse_parallel :
    IsLocallyTransverse 1 1 {q : ℝ × ℝ | q.2 = 0} {q | q.2 = 1} :=
  fun _ hp => (zero_ne_one (hp.1.symm.trans hp.2)).elim

/-- Property: local transversality is symmetric. -/
theorem isLocallyTransverse_comm : IsLocallyTransverse k l S T ↔ IsLocallyTransverse l k T S := by
  suffices h : ∀ (k l : ℕ) (S T : Set X),
      IsLocallyTransverse k l S T → IsLocallyTransverse l k T S from ⟨h _ _ _ _, h _ _ _ _⟩
  intro k l S T h p hp
  obtain ⟨m, φ, hφ, h⟩ := h p hp.symm
  exact ⟨m, φ.transHomeomorph ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)), hφ,
    fun q hq => (h q hq).symm⟩

/-- Non-example: a non-empty hypersurface is not locally transverse to itself. -/
theorem not_isLocallyTransverse_self (h : S.Nonempty) : ¬ IsLocallyTransverse 1 1 S S := by
  intro hS
  obtain ⟨p, hp⟩ := h
  obtain ⟨m, φ, hφ, h⟩ := isLocallyTransverse_one_one_iff.1 hS p ⟨hp, hp⟩
  have hc : Continuous fun t : ℝ => ((φ p).1, t, (φ p).2.2) := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => ((φ p).1, t, (φ p).2.2)) ⁻¹' φ.target := by
    rw [mem_preimage, ← (h p hφ).1.1 hp]
    exact φ.map_source hφ
  obtain ⟨t, ht, ht0⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds ((φ.open_target.preimage hc).mem_nhds h0))
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] 0))
  have h1 := h _ (φ.map_target ht)
  rw [φ.right_inv ht] at h1
  exact ht0 (h1.1.1 (h1.2.2 ((h p hφ).2.1 hp)))

/-- Property: a line of the plane is not locally transverse to a subset that meets it and stays on
one side of it. -/
theorem not_isLocallyTransverse_of_nonneg {T : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ T) (hp0 : p.2 = 0)
    (hT : ∀ q ∈ T, 0 ≤ q.2) : ¬ IsLocallyTransverse 1 1 {q : ℝ × ℝ | q.2 = 0} T := by
  intro h
  obtain ⟨m, φ, hφ, h⟩ := isLocallyTransverse_one_one_iff.1 h p ⟨hp0, hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hφ)
  -- a point near `p` on the other side of the line
  obtain ⟨δ, hδ, hclose⟩ := Metric.isOpen_iff.1 (φ.isOpen_inter_preimage isOpen_ball) p
    ⟨hφ, mem_ball_self hr⟩
  obtain ⟨hq, hqr⟩ : (p.1, -(δ / 2)) ∈ φ.source ∩ φ ⁻¹' ball (φ p) r := hclose (by
    rw [mem_ball, Prod.dist_eq, dist_self, hp0, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (half_pos hδ)]
    exact max_lt hδ (half_lt_self hδ))
  have hneg : -(δ / 2) < 0 := neg_neg_of_pos (half_pos hδ)
  have hb : (φ p).2.2 = 0 := (h p hφ).2.1 hp
  -- the segment from its chart value to the plane of `T`
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ((φ (p.1, -(δ / 2))).1, (φ (p.1, -(δ / 2))).2.1,
      t * (φ (p.1, -(δ / 2))).2.2) ∈ φ.target := fun t ht => hball (by
    have h1 := hqr
    rw [mem_preimage, mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, hb,
      Real.dist_eq _ (0 : ℝ), sub_zero] at h1
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, hb, Real.dist_eq _ (0 : ℝ),
      sub_zero, abs_mul, abs_of_nonneg ht.1]
    exact ⟨h1.1, h1.2.1, (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt h1.2.2⟩)
  have hc : ContinuousOn (fun t : ℝ => (φ.symm ((φ (p.1, -(δ / 2))).1, (φ (p.1, -(δ / 2))).2.1,
      t * (φ (p.1, -(δ / 2))).2.2)).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn (φ.continuousOn_symm.comp (by fun_prop) hseg)
  have h0 : 0 ≤ (φ.symm ((φ (p.1, -(δ / 2))).1, (φ (p.1, -(δ / 2))).2.1,
      0 * (φ (p.1, -(δ / 2))).2.2)).2 := hT _ ((h _ (φ.map_target (hseg 0 (by simp)))).2.2 (by
    rw [φ.right_inv (hseg 0 (by simp)), zero_mul]))
  have h1 : (φ.symm ((φ (p.1, -(δ / 2))).1, (φ (p.1, -(δ / 2))).2.1,
      1 * (φ (p.1, -(δ / 2))).2.2)).2 ≤ 0 := by
    rw [one_mul, φ.left_inv hq]
    exact hneg.le
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hc ⟨h1, h0⟩
  have ha := (h _ (φ.map_target (hseg t ht))).1.1 ht0
  rw [φ.right_inv (hseg t ht)] at ha
  exact hneg.ne ((h _ hq).1.2 ha)

/-- Non-example: a line is not locally transverse to a half-line that starts on it. -/
theorem not_isLocallyTransverse_halfLine :
    ¬ IsLocallyTransverse 1 1 {q : ℝ × ℝ | q.2 = 0} {q | q.1 = 0 ∧ 0 ≤ q.2} :=
  not_isLocallyTransverse_of_nonneg (p := 0) ⟨rfl, le_rfl⟩ rfl fun _ hq => hq.2

/-- Non-example: the parabola is not locally transverse to its tangent at the vertex. -/
theorem not_isLocallyTransverse_parabola :
    ¬ IsLocallyTransverse 1 1 {q : ℝ × ℝ | q.2 = 0} {q | q.2 = q.1 ^ 2} :=
  not_isLocallyTransverse_of_nonneg (p := 0) (by simp) rfl fun q hq => by
    rw [show q.2 = q.1 ^ 2 from hq]
    positivity

/-- Non-example: two lines of 3-space that meet are not locally transverse as subsets of codimension
one. -/
theorem not_isLocallyTransverse_lines :
    ¬ IsLocallyTransverse 1 1 {q : ℝ × ℝ × ℝ | q.2.1 = 0 ∧ q.2.2 = 0}
      {q | q.1 = 0 ∧ q.2.2 = 0} := by
  intro h
  set S : Set (ℝ × ℝ × ℝ) := {q | q.2.1 = 0 ∧ q.2.2 = 0}
  set T : Set (ℝ × ℝ × ℝ) := {q | q.1 = 0 ∧ q.2.2 = 0}
  obtain ⟨m, φ, hφ, h⟩ := isLocallyTransverse_one_one_iff.1 h 0 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  -- the first normal coordinate near the common point
  let g : ℝ × ℝ × ℝ → ℝ := fun q => (φ q).2.1
  have hg : ContinuousOn g φ.source :=
    continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn φ.continuousOn)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_source 0 hφ
  -- on the second line the coordinate has the sign that it has at `z`
  let z : ℝ × ℝ × ℝ := (0, 0, r / 2)
  have hz : z ∈ ball (0 : ℝ × ℝ × ℝ) r := by
    simp [z, abs_of_pos hr, hr]
  have key : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) r, x ∈ T → x ∉ S → 0 < g x * g z := by
    intro x hx hxT hxS
    by_contra hcon
    have hline : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x z t ∈ φ.source := fun t ht =>
      hball ((convex_ball 0 r).lineMap_mem hx hz ht)
    have hc : ContinuousOn (fun t : ℝ => g (AffineMap.lineMap x z t)) (Icc 0 1) :=
      hg.comp AffineMap.lineMap_continuous.continuousOn hline
    obtain ⟨t, ht, h0⟩ : ∃ t ∈ Icc (0 : ℝ) 1, g (AffineMap.lineMap x z t) = 0 := by
      rcases mul_nonpos_iff.1 (not_lt.1 hcon) with h | h
      · exact intermediate_value_Icc' zero_le_one hc (by simpa using h.symm)
      · exact intermediate_value_Icc zero_le_one hc (by simpa using h)
    obtain ⟨h1, h2⟩ := (h _ (hline t ht)).1.2 h0
    rw [AffineMap.lineMap_apply_module] at h1 h2
    have h3 : (1 - t) * x.2.1 + t * 0 = 0 := h1
    have h4 : (1 - t) * x.2.2 + t * (r / 2) = 0 := h2
    rw [hxT.2, mul_zero, zero_add, mul_eq_zero, or_iff_left (half_pos hr).ne'] at h4
    rw [h4, sub_zero, one_mul, zero_mul, add_zero] at h3
    exact hxS ⟨h3, hxT.2⟩
  -- but the second line has points with both signs
  have h0 : φ 0 = ((φ 0).1, 0, 0) := Prod.ext rfl (Prod.ext ((h 0 hφ).1.1 ⟨rfl, rfl⟩)
    ((h 0 hφ).2.1 ⟨rfl, rfl⟩))
  have hmem : ((φ 0).1, (0 : ℝ), (0 : ℝ)) ∈ φ.target ∩ φ.symm ⁻¹' ball 0 r := by
    rw [← h0]
    refine ⟨φ.map_source hφ, ?_⟩
    rw [mem_preimage, φ.left_inv hφ]
    exact mem_ball_self hr
  have hc : Continuous fun a : ℝ => ((φ 0).1, a, (0 : ℝ)) := by fun_prop
  obtain ⟨δ, hδ, hclose⟩ := Metric.isOpen_iff.1
    ((φ.symm.isOpen_inter_preimage isOpen_ball).preimage hc) 0 hmem
  have hsign : ∀ a : ℝ, a ≠ 0 → |a| < δ → 0 < a * g z := fun a ha ha' => by
    obtain ⟨h1, h2⟩ : ((φ 0).1, a, (0 : ℝ)) ∈ φ.target ∩ φ.symm ⁻¹' ball 0 r :=
      hclose (by rwa [mem_ball, Real.dist_eq, sub_zero])
    have h3 := h _ (φ.map_target h1)
    rw [φ.right_inv h1] at h3
    have h4 := key _ h2 (h3.2.2 rfl) fun h => ha (h3.1.1 h)
    have h5 : g (φ.symm ((φ 0).1, a, 0)) = a := congrArg (fun q => q.2.1) (φ.right_inv h1)
    rwa [h5] at h4
  have h1 := hsign (δ / 2) (half_pos hδ).ne' (by
    rw [abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  have h2 := hsign (-(δ / 2)) (neg_ne_zero.2 (half_pos hδ).ne') (by
    rw [abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  linarith

/-- Non-example: two hypersurfaces whose common part is no manifold are not locally transverse, even
if they are the planes `ℚ × 0 × ℝ` and `ℚ × ℝ × 0` of a product. -/
theorem not_isLocallyTransverse_rat :
    ¬ IsLocallyTransverse 1 1 {q : ℚ × ℝ × ℝ | q.2.1 = 0} {q | q.2.2 = 0} := by
  intro h
  obtain ⟨m, φ, hφ, -⟩ := h 0 ⟨rfl, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hφ)
  -- a connected neighbourhood of the origin, whose first coordinates are connected in `ℚ`
  have hV : φ.symm '' ball (φ 0) r ∈ 𝓝 (0 : ℚ × ℝ × ℝ) :=
    (φ.symm.isOpen_image_of_subset_source isOpen_ball hball).mem_nhds
      ⟨φ 0, mem_ball_self hr, φ.left_inv hφ⟩
  have hs : (Prod.fst '' (φ.symm '' ball (φ 0) r)).Subsingleton :=
    countable_univ.isTotallyDisconnected _ (subset_univ _)
      (((convex_ball _ _).isPreconnected.image _ (φ.continuousOn_symm.mono hball)).image _
        continuous_fst.continuousOn)
  exact infinite_of_mem_nhds (0 : ℚ) (isOpenMap_fst.image_mem_nhds hV) hs.finite

/-- Example: in 3-space the round cylinder is locally transverse to the plane through a circle on
it. -/
theorem isLocallyTransverse_cylinder_plane :
    IsLocallyTransverse 1 1 {q : ℂ × ℝ | ‖q.1‖ = 1} {q | q.2 = 0} := by
  rw [isLocallyTransverse_one_one_iff]
  intro p hp
  let V : Set (ℂ × ℝ) := {q | q.1 ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun continuous_fst continuous_const
  have hV' : ∀ q : V, ‖(q : ℂ × ℝ).1‖ ≠ 0 := fun q => norm_ne_zero_iff.2 q.2
  have hn : ∀ (w : Circle) (a : ℝ), ‖(Real.exp a : ℂ) * w‖ = Real.exp a := fun w a => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  let e : Circle × ℝ × ℝ ≃ₜ V :=
    { toFun := fun q => ⟨((Real.exp q.2.1 : ℂ) * q.1, q.2.2), norm_ne_zero_iff.1 (by
        rw [hn]
        exact (Real.exp_pos _).ne')⟩
      invFun := fun q => (⟨(‖(q : ℂ × ℝ).1‖ : ℂ)⁻¹ * (q : ℂ × ℝ).1, mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (hV' q)])⟩,
        Real.log ‖(q : ℂ × ℝ).1‖, (q : ℂ × ℝ).2)
      left_inv := fun q => by
        refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ rfl)
        · change (‖(Real.exp q.2.1 : ℂ) * (q.1 : ℂ)‖ : ℂ)⁻¹ *
            ((Real.exp q.2.1 : ℂ) * (q.1 : ℂ)) = (q.1 : ℂ)
          rw [hn, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
        · change Real.log ‖(Real.exp q.2.1 : ℂ) * (q.1 : ℂ)‖ = q.2.1
          rw [hn, Real.log_exp]
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext ?_ rfl)
        change (Real.exp (Real.log ‖(q : ℂ × ℝ).1‖) : ℂ) *
          ((‖(q : ℂ × ℝ).1‖ : ℂ)⁻¹ * (q : ℂ × ℝ).1) = (q : ℂ × ℝ).1
        rw [Real.exp_log ((norm_nonneg _).lt_of_ne' (hV' q)),
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hV' q))]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have h1 : Continuous fun q : V => ‖(q : ℂ × ℝ).1‖ := by fun_prop
        have h2 : Continuous fun q : V => (‖(q : ℂ × ℝ).1‖ : ℂ)⁻¹ :=
          (Complex.continuous_ofReal.comp h1).inv₀ fun q => Complex.ofReal_ne_zero.2 (hV' q)
        have h3 := h1.log hV'
        fun_prop }
  let w : Circle := ⟨p.1, mem_sphere_zero_iff_norm.2 hp.1⟩
  have h1 := exists_chart_of_product (S := {q : ℂ × ℝ | ‖q.1‖ = 1}) (T := {q | q.2 = 0})
    (hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding) (fun w a b => ⟨?_, Iff.rfl⟩)
    (chartAt (EuclideanSpace ℝ (Fin 1)) w) (mem_chart_source _ w)
  · refine ⟨1, ?_⟩
    convert h1 using 4
    refine Prod.ext ?_ hp.2
    change p.1 = (Real.exp 0 : ℂ) * p.1
    simp
  · change ‖(Real.exp a : ℂ) * (w : ℂ)‖ = 1 ↔ a = 0
    rw [hn, Real.exp_eq_one_iff]

end Published2.LocalTransversalitySanity
