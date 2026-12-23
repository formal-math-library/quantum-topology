/-
Positive fans at the vertices of a triangulated space as charts and vertex maps.
-/
import Canon.Bridge.Proofs.SimplicialComplex.SphereFan.Realisation
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights

/-!
# Fans at vertices

If the triangles opposite a vertex are realised by a positive fan that covers space once, the map
linear in the weights with the vertex at the origin is a homeomorphism of the open star onto an
open star shaped region.  Fans at all vertices therefore give charts and vertex maps.

## Main definitions

* `Manifold3.Weights.fanValue`: the values of the vertex map of a fan.
* `Manifold3.Weights.IsFanAt`: fans realising the closed star of a vertex.

## Main results

* `Manifold3.Weights.IsFanAt.injOn`, `Manifold3.Weights.IsFanAt.exists_chart`
* `Manifold3.Weights.exists_vertexMaps_of_fans`
-/

noncomputable section

open Set Filter Topology Function
open Canon.TriangleSurface

namespace Manifold3.Weights

/-- The values of the vertex map of a fan: the vertex at the origin, the others at their vectors. -/
def fanValue {V : Type*} [DecidableEq V] (P : V → Fin 3 → ℝ) (v k : V) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Function.update P v 0 k)

theorem fanValue_self {V : Type*} [DecidableEq V] (P : V → Fin 3 → ℝ) (v : V) :
    fanValue P v v = 0 := by
  simp [fanValue]

theorem fanValue_of_ne {V : Type*} [DecidableEq V] (P : V → Fin 3 → ℝ) {v k : V} (hk : k ≠ v) :
    fanValue P v k = WithLp.toLp 2 (P k) := by
  simp [fanValue, hk]

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V] (W : Weights M V)

/-- A positive fan covering space once on the triangles opposite the vertex `v`. -/
structure IsFanAt (v : V) (T : Finset (Finset V)) (pos : V → V → V → Prop) (P : V → Fin 3 → ℝ) :
    Prop where
  sphere : IsOrientedSphere T pos
  fan : IsPositiveFan T pos P
  one : ∃ y, IsOffRays T P y ∧ ∑ t ∈ T, coverWeight P t y = 2
  notMem : ∀ u ∈ T, v ∉ u
  insert_mem : ∀ u ∈ T, insert v u ∈ W.faces
  exists_superset : ∀ s ∈ W.faces, v ∈ s → ∃ u ∈ T, s ⊆ insert v u

variable {W} {v : V} {T : Finset (Finset V)} {pos : V → V → V → Prop} {P : V → Fin 3 → ℝ}
  (h : W.IsFanAt v T pos P)
include h

/-- A point of the open star lies in the cone over a triangle. -/
theorem IsFanAt.exists_cone {p : M} (hp : p ∈ W.openStar {v}) :
    ∃ u ∈ T, W.carrier p ⊆ insert v u :=
  h.exists_superset _ (W.carrier_mem p) (hp (Finset.mem_singleton_self v))

/-- On the cone over a triangle the map of the fan combines its three vectors. -/
theorem IsFanAt.linearMapAt_eq_sum {u : Finset V} (hu : u ∈ T) {p : M}
    (hp : W.carrier p ⊆ insert v u) :
    W.linearMapAt (fanValue P v) v p =
      WithLp.toLp 2 (∑ k ∈ u, W.weight k p • P k) := by
  rw [linearMapAt_eq _ (h.insert_mem u hu) (Finset.mem_insert_self v u) hp,
    Finset.sum_insert (h.notMem u hu), fanValue_self, smul_zero, zero_add, WithLp.toLp_sum]
  exact Finset.sum_congr rfl fun k hk => by
    rw [fanValue_of_ne P fun (e : k = v) => h.notMem u hu (e ▸ hk), WithLp.toLp_smul]

/-- The map of a fan is injective on the open star of its vertex. -/
theorem IsFanAt.injOn :
    InjOn (W.linearMapAt (fanValue P v) v) (W.openStar {v}) := by
  classical
  intro p hp q hq he
  obtain ⟨u, hu, hpu⟩ := h.exists_cone hp
  obtain ⟨u', hu', hqu⟩ := h.exists_cone hq
  rw [h.linearMapAt_eq_sum hu hpu, h.linearMapAt_eq_sum hu' hqu] at he
  have hsum : ∀ (r : M) (x : Finset V), ∑ k ∈ x, (if k ∈ x then W.weight k r else 0) • P k =
      ∑ k ∈ x, W.weight k r • P k := fun r x =>
    Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
  have hww := IsPositiveFan.combination_unique h.sphere h.fan h.one hu hu'
    (w := fun k => if k ∈ u then W.weight k p else 0)
    (w' := fun k => if k ∈ u' then W.weight k q else 0)
    (fun k hk => if_neg hk) (fun k hk => if_neg hk)
    (fun k hk => by simp [hk, W.weight_nonneg]) (fun k hk => by simp [hk, W.weight_nonneg])
    (by rw [hsum, hsum]; exact WithLp.toLp_injective 2 he)
  have hzero : ∀ {r : M} {x : Finset V}, W.carrier r ⊆ insert v x → ∀ k, k ≠ v →
      W.weight k r = if k ∈ x then W.weight k r else 0 := fun {r x} hr k hk => by
    split_ifs with hkx
    · rfl
    · refine weight_eq_zero fun hkr => hkx ?_
      simpa [hk] using hr hkr
  have hne : ∀ k, k ≠ v → W.weight k p = W.weight k q := fun k hk => by
    rw [hzero hpu k hk, hzero hqu k hk]
    exact congrFun hww k
  refine W.eq_of_weight p q fun k => ?_
  by_cases hk : k = v
  · subst hk
    have h1 := W.sum_eq_one (hpu.trans (Finset.insert_subset_insert k (Finset.subset_union_left (s₂ := u'))))
    have h2 := W.sum_eq_one (hqu.trans (Finset.insert_subset_insert k (Finset.subset_union_right (s₁ := u))))
    have hkn : k ∉ u ∪ u' := by simp [h.notMem u hu, h.notMem u' hu']
    rw [Finset.sum_insert hkn] at h1 h2
    rw [Finset.sum_congr rfl fun j hj => hne j fun e => hkn (e ▸ hj)] at h1
    linarith
  · exact hne k hk

/-- The map of a fan is a chart on the open star of its vertex. -/
theorem IsFanAt.exists_chart [T2Space M] [Nonempty M] :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      e.source = W.openStar {v} ∧ ⇑e = W.linearMapAt (fanValue P v) v := by
  classical
  choose t ht hnn using IsPositiveFan.exists_nonneg_combination h.sphere h.fan h.one
  let c : (Fin 3 → ℝ) → V → ℝ := fun z => coneCoord P (t z) z
  have hspec := fun u (hu : u ∈ T) z => IsPositiveFan.coneCoord_spec h.sphere h.fan hu z
  have hc : ∀ u ∈ T, ∀ z, (∀ k ∈ u, 0 ≤ coneCoord P u z k) → c z = coneCoord P u z :=
    fun u hu z hz => IsPositiveFan.combination_unique h.sphere h.fan h.one (ht z) hu
      (hspec _ (ht z) z).1 (hspec u hu z).1 (hnn z) hz
      ((hspec _ (ht z) z).2.trans (hspec u hu z).2.symm)
  let s : (Fin 3 → ℝ) → ℝ := fun z => ∑ k ∈ vertices T, c z k
  have hs : Continuous s := by
    refine continuous_finsetSum _ fun k _ => ?_
    refine (locallyFinite_of_finite fun u : T => {z | ∀ j ∈ u.1, 0 ≤ coneCoord P u.1 z j}).continuous
      (eq_univ_of_forall fun z => mem_iUnion.2 ⟨⟨t z, ht z⟩, hnn z⟩) (fun u => ?_) fun u => ?_
    · simp only [ofPred_forall]
      exact isClosed_biInter fun j _ => isClosed_le continuous_const
        (IsPositiveFan.continuous_coneCoord h.sphere h.fan u.2 j)
    · exact (IsPositiveFan.continuous_coneCoord h.sphere h.fan u.2 k).continuousOn.congr
        fun z hz => congrFun (hc u.1 u.2 z hz) k
  have hvT : ∀ u ∈ T, u ⊆ vertices T := fun u hu k hk => mem_vertices.2 ⟨u, hu, hk⟩
  set φ := W.linearMapAt (fanValue P v) v
  -- the sum of the coordinates on the image
  have hval : ∀ p ∈ W.openStar {v}, s (WithLp.ofLp (φ p)) = 1 - W.weight v p := by
    intro p hp
    obtain ⟨u, hu, hpu⟩ := h.exists_cone hp
    simp only [φ, h.linearMapAt_eq_sum hu hpu, WithLp.ofLp_toLp, s]
    have he := IsPositiveFan.eq_coneCoord h.sphere h.fan hu
      (w := fun k => if k ∈ u then W.weight k p else 0) (fun k hk => if_neg hk)
      (y := ∑ k ∈ u, W.weight k p • P k)
      (Finset.sum_congr rfl fun k hk => by rw [if_pos hk])
    rw [hc u hu _ fun k hk => by
      rw [← congrFun he k, if_pos hk]
      exact W.weight_nonneg k p, ← he, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (hvT u hu)]
    have h1 := W.sum_eq_one hpu
    rw [Finset.sum_insert (h.notMem u hu)] at h1
    linarith
  have hsurj : ∀ z : EuclideanSpace ℝ (Fin 3), s (WithLp.ofLp z) < 1 →
      ∃ p ∈ W.openStar {v}, φ p = z := by
    intro z hz
    set y := WithLp.ofLp z
    set u := t y
    have hu : u ∈ T := ht y
    have hsu : ∑ k ∈ u, c y k = s y :=
      Finset.sum_subset (hvT u hu) fun k _ hk => (hspec u hu y).1 k hk
    let w : V → ℝ := fun k => if k = v then 1 - s y else c y k
    have hwu : ∀ k ∈ u, w k = c y k := fun k hk => if_neg fun (e : k = v) => h.notMem u hu (e ▸ hk)
    obtain ⟨p, hp⟩ := W.exists_point _ (h.insert_mem u hu) w (fun k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · simp only [w, if_true]
          linarith
        · rw [hwu k hk]
          exact hnn y k hk)
      (by rw [Finset.sum_insert (h.notMem u hu), Finset.sum_congr rfl hwu, hsu]; simp [w])
    have hpu : W.carrier p ⊆ insert v u := fun k hk => by
      by_contra hku
      have h0 := W.mem_carrier.1 hk
      rw [hp k, indicator_of_notMem fun h => hku (Finset.mem_coe.1 h)] at h0
      exact lt_irrefl _ h0
    refine ⟨p, mem_openStar_singleton.2 ?_, ?_⟩
    · rw [hp v, indicator_of_mem (Finset.mem_coe.2 (Finset.mem_insert_self v u))]
      simp only [w, if_true]
      linarith
    · simp only [φ, h.linearMapAt_eq_sum hu hpu]
      refine (congrArg (WithLp.toLp 2) (Eq.trans (Finset.sum_congr rfl fun k hk => ?_)
        (hspec u hu y).2)).trans (WithLp.toLp_ofLp 2 z)
      rw [hp k, indicator_of_mem (Finset.mem_coe.2 (Finset.mem_insert_of_mem hk)), hwu k hk]
  have hcont : Continuous φ := continuous_linearMapAt _ _
  have hopen : ∀ U : Set M, IsOpen U → U ⊆ W.openStar {v} → IsOpen (φ '' U) := by
    intro U hU hUv
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    have hr : 0 < W.weight v p := mem_openStar_singleton.1 (hUv hp)
    let K : Set M := {q | W.weight v p / 2 ≤ W.weight v q}
    have hK : IsCompact K := by
      refine (T.isCompact_biUnion fun u hu => W.isCompact_face _ (h.insert_mem u hu)).of_isClosed_subset
        (isClosed_le continuous_const (W.continuous_weight v)) fun q hq => ?_
      obtain ⟨u, hu, hqu⟩ := h.exists_cone
        (mem_openStar_singleton.2 (lt_of_lt_of_le (half_pos hr) hq))
      exact mem_biUnion hu hqu
    refine ⟨{z | s (WithLp.ofLp z) < 1 - W.weight v p / 2} \ φ '' (K \ U), fun z hz => ?_,
      (isOpen_lt (hs.comp (PiLp.continuous_ofLp 2 _)) continuous_const).sdiff
        ((hK.diff hU).image hcont).isClosed, ?_, ?_⟩
    · have hz1 : s (WithLp.ofLp z) < 1 - W.weight v p / 2 := hz.1
      obtain ⟨q, hq, rfl⟩ := hsurj z (by linarith)
      rw [hval q hq] at hz1
      refine mem_image_of_mem _ (by_contra fun hqU => hz.2 (mem_image_of_mem _ ⟨?_, hqU⟩))
      show W.weight v p / 2 ≤ W.weight v q
      linarith
    · show s _ < _
      rw [hval p (hUv hp)]
      linarith
    · rintro ⟨q, ⟨hq, hqU⟩, he⟩
      exact hqU ((h.injOn (mem_openStar_singleton.2 (lt_of_lt_of_le (half_pos hr) hq)) (hUv hp) he).symm
        ▸ hp)
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (h.injOn.toPartialEquiv φ _)
    hcont.continuousOn (fun U hU => ?_) (isOpen_openStar _), rfl, rfl⟩
  rw [domRestrict_eq, image_comp]
  exact hopen _ ((isOpen_openStar _).isOpenMap_subtype_val U hU) (Subtype.coe_image_subset _ U)

omit h in
/-- Fans at all vertices give charts in space and vertex maps. -/
theorem exists_vertexMaps_of_fans [T2Space M] (T : V → Finset (Finset V))
    (pos : V → V → V → V → Prop)
    (hfan : ∀ v, {v} ∈ W.faces → ∃ P, W.IsFanAt v (T v) (pos v) P) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (F : VertexMaps W),
      ∀ v, {v} ∈ W.faces → ∃ P, W.IsFanAt v (T v) (pos v) P ∧
        F.pos v = fanValue P v := by
  classical
  choose! P hP using hfan
  have hvert : ∀ {v : V} {p : M}, p ∈ W.openStar {v} → {v} ∈ W.faces := fun {v p} hp =>
    W.mono _ (W.carrier_mem p) _ hp (Finset.singleton_nonempty v)
  have hstar : ∀ p : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      p ∈ e.source := fun p => by
    have : Nonempty M := ⟨p⟩
    obtain ⟨v, hv⟩ := W.carrier_nonempty p
    have hp : p ∈ W.openStar {v} := Finset.singleton_subset_iff.2 hv
    obtain ⟨e, he, -⟩ := (hP v (hvert hp)).exists_chart
    exact ⟨e, he ▸ hp⟩
  choose ch hch using hstar
  refine ⟨{ atlas := range ch, chartAt := ch, mem_chart_source := hch,
            chart_mem_atlas := mem_range_self },
    ⟨fun v => fanValue (P v) v, fun v p hp q hq e =>
      (hP v (hvert hp)).injOn hp hq e⟩, fun v hv => ⟨P v, hP v hv, rfl⟩⟩

end Manifold3.Weights
