/-
Derived neighbourhoods of labelled sets of vertices as regions where one function is largest.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Levels

/-!
# Labelled dual cells

Let finitely or infinitely many functions, affine on the faces, and a labelling of the vertices by
them be given.  If at the centre of each face the functions of the labels of its vertices are
largest and the others are smaller, then the cells dual to the vertices of one label make up the
region where its function is largest.  So two complexes whose vertices carry the same labels have
their regions carried onto each other by a change of centres.

With two functions `a`, `b`, never equal at a vertex of a full subcomplex, and a third one `o`
vanishing there only, scaled by `ε⁻¹`, such centres exist for every small `ε`.

## Main results

* `HandleCalculus.IsLabelledCentre`: the condition on a centre.
* `HandleCalculus.derivedNhd_eq_maximisers`: the regions.
* `HandleCalculus.exists_labelledCentres`: centres for two classes and the rest.
* `HandleCalculus.image_dualCell_of_derivedNhd`: a bijection carrying the neighbourhood of pairwise
  non-adjacent vertices to another carries the cells to each other.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Filter Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {J : Type*} {T : SimplicialComplex ℝ E} {c : Finset E → E} {P : J → E → ℝ} {ℓ : E → J}

/-- At the point `x` of the face `r` the functions of the labels of its vertices are largest, and
those of the other labels are smaller. -/
def IsLabelledCentre (T : SimplicialComplex ℝ E) (P : J → E → ℝ) (ℓ : E → J) (r : Finset E)
    (x : E) : Prop :=
  (∀ v ∈ r, ∀ i, vertexMap T (P i) x ≤ vertexMap T (P (ℓ v)) x) ∧
    ∀ i, (∀ v ∈ r, ℓ v ≠ i) → ∀ v ∈ r, vertexMap T (P i) x < vertexMap T (P (ℓ v)) x

/-- With labelled centres the cells dual to the vertices of a label fill the region where its
function is largest. -/
theorem derivedNhd_eq_maximisers [FiniteDimensional ℝ E] (hc : IsCentreMap T c)
    (h : ∀ r ∈ T.faces, IsLabelledCentre T P ℓ r (c r)) (j : J) :
    derivedNhd T c {v | ℓ v = j} =
      {y ∈ T.space | ∀ i, vertexMap T (P i) y ≤ vertexMap T (P j) y} := by
  ext y
  constructor
  · intro hy
    refine ⟨derivedNhd_subset_space hc hy, fun i ↦ ?_⟩
    obtain ⟨C, hC, hCne, ⟨v, rfl, hCv⟩, hyC⟩ := mem_derivedNhd.1 hy
    obtain ⟨l, hl, -, hl1, rfl⟩ := hc.exists_weights hC.1 hyC
    rw [vertexMap_centre_sum hc hC hCne (fun r _ ↦ hl r) hl1,
      vertexMap_centre_sum hc hC hCne (fun r _ ↦ hl r) hl1]
    exact Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_left ((h r (hC.1 r hr)).1 v (hCv r hr) i) (hl r)
  · rintro ⟨hy, hmax⟩
    obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T hy
    obtain ⟨C, hC, hCne, -, hyC⟩ := exists_chain_mem_convexHull hc ht hyt
    obtain ⟨l, hl, hl0, hl1, rfl⟩ := hc.exists_weights hC.1 hyC
    set C' := C.filter (0 < l ·)
    have hsum : ∀ f : Finset E → ℝ, ∑ r ∈ C', l r * f r = ∑ r ∈ C, l r * f r := fun f ↦
      Finset.sum_subset (Finset.filter_subset _ _) fun r hr hr' ↦ by
        rw [le_antisymm (not_lt.1 fun h ↦ hr' (Finset.mem_filter.2 ⟨hr, h⟩)) (hl r), zero_mul]
    have hsmul : ∑ r ∈ C', l r • c r = ∑ r ∈ C, l r • c r :=
      Finset.sum_subset (Finset.filter_subset _ _) fun r hr hr' ↦ by
        rw [le_antisymm (not_lt.1 fun h ↦ hr' (Finset.mem_filter.2 ⟨hr, h⟩)) (hl r), zero_smul]
    have hl1' : ∑ r ∈ C', l r = 1 := by simpa [hl1] using hsum 1
    have hne' : C'.Nonempty := Finset.nonempty_of_sum_ne_zero (hl1' ▸ one_ne_zero)
    have hC' : IsFaceChain T C' := hC.mono (Finset.filter_subset _ _)
    obtain ⟨m, hm, hmin⟩ := C'.exists_min_image Finset.card hne'
    have hmle : ∀ r ∈ C', m ⊆ r := fun r hr ↦ (hC'.2 m hm r hr).elim id fun h ↦
      (Finset.eq_of_subset_of_card_le h (hmin r hr)).ge
    obtain ⟨v, hvm, hv⟩ : ∃ v ∈ m, ℓ v = j := by
      by_contra! hj
      obtain ⟨a, ha⟩ := T.nonempty_of_mem_faces (hC'.1 m hm)
      have hlt : ∑ r ∈ C', l r * vertexMap T (P j) (c r) <
          ∑ r ∈ C', l r * vertexMap T (P (ℓ a)) (c r) :=
        Finset.sum_lt_sum (fun r hr ↦ mul_le_mul_of_nonneg_left
            ((h r (hC'.1 r hr)).1 a (hmle r hr ha) j) (hl r))
          ⟨m, hm, mul_lt_mul_of_pos_left ((h m (hC'.1 m hm)).2 j hj a ha)
            (Finset.mem_filter.1 hm).2⟩
      rw [hsum, hsum] at hlt
      have := hmax (ℓ a)
      rw [vertexMap_centre_sum hc hC hCne (fun r _ ↦ hl r) hl1,
        vertexMap_centre_sum hc hC hCne (fun r _ ↦ hl r) hl1] at this
      exact this.not_gt hlt
    refine mem_derivedNhd.2 ⟨C', hC', hne', ⟨v, hv, fun r hr ↦ hmle r hr hvm⟩, ?_⟩
    rw [← hsmul]
    exact (convex_convexHull ℝ _).sum_mem (fun r _ ↦ hl r) hl1' fun r hr ↦
      subset_convexHull ℝ _ (Finset.mem_image_of_mem c hr)

/-- A small solution of the linear equation that puts a point on the graph of the third
function. -/
theorem eventually_exists_small {a₀ A O Λ : ℝ} (ha : 0 < a₀) (hO : 0 < O) (hΛ : 0 < Λ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ l, 0 < l ∧ l < Λ ∧ a₀ + l * A = ε⁻¹ * (l * O) := by
  have h : Tendsto (fun ε : ℝ ↦ ε⁻¹ * O - A) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_inv_nhdsGT_zero.atTop_mul_const hO)
  filter_upwards [h.eventually_gt_atTop (a₀ / Λ)] with ε hε
  have hpos : 0 < ε⁻¹ * O - A := lt_trans (div_pos ha hΛ) hε
  refine ⟨a₀ / (ε⁻¹ * O - A), div_pos ha hpos, ?_, ?_⟩
  · rw [div_lt_iff₀ hpos, ← div_lt_iff₀' hΛ]
    exact hε
  · linear_combination -(div_mul_cancel₀ a₀ hpos.ne')

omit [DecidableEq E] in
/-- Near a point `y₀` of a face, on the way to a point of its open face, there is a point at which
the first function is the scaled third one and the difference of the first two is as small as
prescribed. -/
theorem eventually_exists_mem_openFace {r : Finset E} {y₀ p z : E}
    (hy₀ : y₀ ∈ convexHull ℝ (r : Set E)) (hp : p ∈ convexHull ℝ (r : Set E))
    (hz : z ∈ openFace r) (ga gb go : E →ᴬ[ℝ] ℝ) (ho : go y₀ = 0) (hop : go p = 0)
    (hoz : 0 < go z) (ha : 0 < ga y₀) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ x ∈ openFace r, ga x = ε⁻¹ * go x ∧
      ∃ l : ℝ, 0 < l ∧ (gb y₀ < ga y₀ → gb x < ga x) ∧
        ga x - gb x = ga y₀ - gb y₀ +
          l * (ga z - gb z - (ga y₀ - gb y₀) + s * (ga p - gb p - (ga y₀ - gb y₀))) := by
  set d₁ := ga z - gb z - (ga y₀ - gb y₀) + s * (ga p - gb p - (ga y₀ - gb y₀)) with hd₁
  set M := 1 + s + |d₁| / (if gb y₀ < ga y₀ then ga y₀ - gb y₀ else 1) with hMdef
  have hden : 0 < if gb y₀ < ga y₀ then ga y₀ - gb y₀ else 1 := by
    split_ifs with h
    · linarith
    · exact one_pos
  have hM : 0 < M := by
    have := div_nonneg (abs_nonneg d₁) hden.le
    linarith
  filter_upwards [eventually_exists_small (A := ga z - ga y₀ + s * (ga p - ga y₀)) ha hoz
    (one_div_pos.2 hM)] with ε hε
  obtain ⟨l, hl, hlM, he⟩ := hε
  rw [lt_div_iff₀ hM] at hlM
  have hls : 0 < 1 - l - l * s := by
    have := mul_nonneg hl.le (div_nonneg (abs_nonneg d₁) hden.le)
    rw [hMdef, mul_add, mul_add] at hlM
    linarith
  have hl1 : 0 < 1 - l := by nlinarith
  set u := ((1 - l - l * s) / (1 - l)) • y₀ + (l * s / (1 - l)) • p with hu
  have hsum : (1 - l - l * s) / (1 - l) + l * s / (1 - l) = 1 := by
    field_simp
    ring
  have hur : u ∈ convexHull ℝ (r : Set E) := convex_convexHull ℝ _ hy₀ hp (by positivity)
    (div_nonneg (mul_nonneg hl.le hs) hl1.le) hsum
  have hval : ∀ g : E →ᴬ[ℝ] ℝ, g ((1 - l) • u + l • z) =
      g y₀ + l * (g z - g y₀ + s * (g p - g y₀)) := fun g ↦ by
    have h₁ := Convex.combo_affine_apply (f := (g : E →ᵃ[ℝ] ℝ)) (x := u) (y := z)
      (show 1 - l + l = 1 by ring)
    have h₂ := Convex.combo_affine_apply (f := (g : E →ᵃ[ℝ] ℝ)) (x := y₀) (y := p) hsum
    simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at h₁ h₂
    rw [h₁, hu, h₂]
    field_simp
    ring
  refine ⟨_, combo_mem_openFace hur hz hl (by linarith), ?_, l, hl, fun hlt ↦ ?_, ?_⟩
  · rw [hval, hval, he, ho, hop]
    ring
  · rw [hMdef, if_pos hlt, mul_add, mul_add] at hlM
    have hd : l * |d₁| < ga y₀ - gb y₀ := by
      have hlt' : l * (|d₁| / (ga y₀ - gb y₀)) < 1 := by nlinarith
      rwa [← mul_div_assoc, div_lt_one (by linarith)] at hlt'
    rw [hval, hval]
    nlinarith [neg_abs_le d₁]
  · rw [hval, hval, hd₁]
    ring

/-- A dual cell is star-shaped from its centre. -/
theorem starConvex_dualCell {s : Finset E} (hs : s ∈ T.faces) :
    StarConvex ℝ (c s) (dualCell T c s) := by
  intro y hy u w hu hw huw
  obtain ⟨C, hC, -, hCs, hyC⟩ := mem_dualCell.1 hy
  refine convexHull_subset_dualCell (C := insert s C)
    ⟨(Finset.forall_mem_insert _ _ _).2 ⟨hs, hC.1⟩, fun p hp q hq ↦ ?_⟩
    (Finset.insert_nonempty s C) ((Finset.forall_mem_insert _ _ _).2 ⟨subset_rfl, hCs⟩) ?_
  · rcases Finset.mem_insert.1 hp with hp' | hp' <;> rcases Finset.mem_insert.1 hq with hq' | hq'
    · exact .inl (hp'.trans hq'.symm).le
    · exact .inl (hp'.le.trans (hCs q hq'))
    · exact .inr (hq'.le.trans (hCs p hp'))
    · exact hC.2 p hp' q hq'
  · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image (Finset.subset_insert _ _)))
        hyC) hu hw huw

/-- The cells of two vertices that are not adjacent do not meet. -/
theorem disjoint_dualCell (hc : IsCentreMap T c) {v w : E} (h : ({v, w} : Finset E) ∉ T.faces) :
    Disjoint (dualCell T c {v}) (dualCell T c {w}) :=
  disjoint_left.2 fun _ hy hy' ↦ h <| by
    simpa using (dualCell_inter_subset hc (Finset.singleton_nonempty v) ⟨hy, hy'⟩).1

/-- A bijection that carries the neighbourhood of pairwise non-adjacent vertices to that of
pairwise non-adjacent vertices, and vertices to vertices, carries each cell to the cell of the
image vertex. -/
theorem image_dualCell_of_derivedNhd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [DecidableEq F] {T' : SimplicialComplex ℝ F} {c' : Finset F → F} {h : E → F} {V : Set E}
    (hT' : T'.faces.Finite) (hc : IsCentreMap T c) (hc' : IsCentreMap T' c')
    (hV : ∀ v ∈ V, {v} ∈ T.faces) (hV' : ∀ v ∈ V, {h v} ∈ T'.faces)
    (hcont : ContinuousOn h T.space) (hN : h '' derivedNhd T c V = derivedNhd T' c' (h '' V))
    (hsep' : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → ({h v, h w} : Finset F) ∉ T'.faces) {v : E} (hv : v ∈ V) :
    h '' dualCell T c {v} = dualCell T' c' {h v} := by
  have hmem : ∀ u ∈ V, h u ∈ h '' dualCell T c {u} := fun u hu ↦
    mem_image_of_mem h (by
      simpa only [hc.apply_singleton (hV u hu)] using centre_mem_dualCell (c := c) (hV u hu))
  have hmem' : ∀ u ∈ V, h u ∈ dualCell T' c' {h u} := fun u hu ↦
    by simpa only [hc'.apply_singleton (hV' u hu)] using centre_mem_dualCell (c := c') (hV' u hu)
  have hsub : ∀ u ∈ V, h '' dualCell T c {u} ⊆ dualCell T' c' {h u} := fun u hu ↦ by
    have hpre : IsPreconnected (h '' dualCell T c {u}) :=
      ((starConvex_dualCell (c := c) (hV u hu)).isPathConnected
        (centre_mem_dualCell (hV u hu)) |>.isConnected.isPreconnected).image h (hcont.mono (dualCell_subset_space hc))
    set R := ⋃ w ∈ {w | {w} ∈ T'.faces ∧ w ∈ h '' V ∧ w ≠ h u}, dualCell T' c' {w}
    have hR : IsClosed R := by
      have hfin : {w | {w} ∈ T'.faces ∧ w ∈ h '' V ∧ w ≠ h u}.Finite :=
        (hT'.preimage Finset.singleton_injective.injOn).subset fun w hw ↦ hw.1
      exact hfin.isClosed_biUnion fun w _ ↦
        (GluingSpines.isCompact_of_isCompactPolyhedron (isCompactPolyhedron_dualCell hT')).isClosed
    have hcov : h '' dualCell T c {u} ⊆ dualCell T' c' {h u} ∪ R := by
      refine (image_mono (subset_biUnion_of_mem hu)).trans (hN.subset.trans ?_)
      refine iUnion₂_subset fun w hw ↦ ?_
      by_cases hwu : w = h u
      · exact hwu ▸ subset_union_left
      · obtain ⟨u', hu', rfl⟩ := hw
        exact (subset_biUnion_of_mem (u := fun w ↦ dualCell T' c' {w})
          (show h u' ∈ {w | {w} ∈ T'.faces ∧ w ∈ h '' V ∧ w ≠ h u} from
            ⟨hV' u' hu', mem_image_of_mem h hu', hwu⟩)).trans subset_union_right
    have hdisj : Disjoint (dualCell T' c' {h u}) R :=
      disjoint_iUnion₂_right.2 fun _ ⟨_, ⟨u', hu', he⟩, hne⟩ ↦ he ▸ disjoint_dualCell hc'
        (hsep' u hu u' hu' fun e ↦ hne (by rw [← he, e]))
    refine ((isPreconnected_iff_subset_of_disjoint_closed.1 hpre) _ _
      (GluingSpines.isCompact_of_isCompactPolyhedron (isCompactPolyhedron_dualCell hT')).isClosed hR hcov
      (by rw [hdisj.inter_eq, inter_empty])).resolve_right fun hle ↦ ?_
    exact disjoint_left.1 hdisj (hmem' u hu) (hle (hmem u hu))
  refine (hsub v hv).antisymm fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hN.ge (mem_biUnion (mem_image_of_mem h hv) hy)
  obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
  by_contra hne
  refine disjoint_left.1 (disjoint_dualCell hc' (hsep' v hv w hw ?_)) hy
    (hsub w hw (mem_image_of_mem h hxw))
  rintro rfl
  exact hne (mem_image_of_mem h hxw)

variable (a b o : E → ℝ)

/-- The label of a vertex: `2` off the subcomplex, `0` or `1` in it by the larger function. -/
def classLabel (v : E) : Fin 3 := if 0 < o v then 2 else if b v < a v then 0 else 1

/-- The three functions at the scale `ε`. -/
def classValues (ε : ℝ) : Fin 3 → E → ℝ := ![a, b, fun v ↦ ε⁻¹ * o v]

variable {a b o}

section Classes

variable [FiniteDimensional ℝ E] (hc : IsCentreMap T c)
  (hnn : ∀ v, {v} ∈ T.faces → 0 ≤ a v ∧ 0 ≤ b v ∧ 0 ≤ o v)
  (hne : ∀ v, {v} ∈ T.faces → o v = 0 → a v ≠ b v)
  (htie : ∀ r ∈ T.faces, (∀ v ∈ r, o v = 0) → (∃ v ∈ r, b v < a v) → (∃ v ∈ r, a v < b v) →
    vertexMap T a (c r) = vertexMap T b (c r))

include hc hnn hne htie

omit [DecidableEq E] in
/-- For small scales every face has a labelled centre, the given one inside the subcomplex. -/
theorem eventually_exists_labelledCentre {r : Finset E} (hr : r ∈ T.faces) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ x ∈ openFace r, ((∀ v ∈ r, o v = 0) → x = c r) ∧
      IsLabelledCentre T (classValues a b o ε) (classLabel a b o) r x := by
  have hvr : ∀ v ∈ r, {v} ∈ T.faces := fun v hv ↦
    T.down_closed hr (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨ga, hga⟩ := exists_affine_interpolation (T.indep hr) a
  obtain ⟨gb, hgb⟩ := exists_affine_interpolation (T.indep hr) b
  obtain ⟨go, hgo⟩ := exists_affine_interpolation (T.indep hr) o
  have hval : ∀ ε, ∀ x ∈ convexHull ℝ (r : Set E), vertexMap T (classValues a b o ε 0) x = ga x ∧
      vertexMap T (classValues a b o ε 1) x = gb x ∧
        vertexMap T (classValues a b o ε 2) x = ε⁻¹ * go x := fun ε x hx ↦
    ⟨vertexMap_eq_affine hr hx hga, vertexMap_eq_affine hr hx hgb, by
      have := vertexMap_eq_affine hr hx (P := classValues a b o ε 2) (g := ε⁻¹ • go)
        fun v hv ↦ by simp [classValues, hgo v hv]
      simpa using this⟩
  have hz := hc r hr
  have hzr := openFace_subset_convexHull r hz
  have hlab : ∀ ε, ∀ x ∈ openFace r, (∀ v ∈ r, classLabel a b o v = 0 →
        gb x ≤ ga x ∧ ε⁻¹ * go x ≤ ga x) →
      (∀ v ∈ r, classLabel a b o v = 1 → ga x ≤ gb x ∧ ε⁻¹ * go x ≤ gb x) →
      (∀ v ∈ r, classLabel a b o v = 2 → ga x ≤ ε⁻¹ * go x ∧ gb x ≤ ε⁻¹ * go x) →
      ((∀ v ∈ r, classLabel a b o v ≠ 0) → ∀ v ∈ r,
        ga x < vertexMap T (classValues a b o ε (classLabel a b o v)) x) →
      ((∀ v ∈ r, classLabel a b o v ≠ 1) → ∀ v ∈ r,
        gb x < vertexMap T (classValues a b o ε (classLabel a b o v)) x) →
      ((∀ v ∈ r, classLabel a b o v ≠ 2) → ∀ v ∈ r,
        ε⁻¹ * go x < vertexMap T (classValues a b o ε (classLabel a b o v)) x) →
      IsLabelledCentre T (classValues a b o ε) (classLabel a b o) r x := by
    intro ε x hx h0 h1 h2 s0 s1 s2
    obtain ⟨e0, e1, e2⟩ := hval ε x (openFace_subset_convexHull r hx)
    refine ⟨fun v hv i ↦ ?_, fun i hi v hv ↦ ?_⟩
    · have h3 : classLabel a b o v = 0 ∨ classLabel a b o v = 1 ∨ classLabel a b o v = 2 := by
        unfold classLabel
        split_ifs <;> simp
      rcases h3 with h | h | h <;> rw [h] <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, le_refl]
      exacts [(h0 v hv h).1, (h0 v hv h).2, (h1 v hv h).1, (h1 v hv h).2, (h2 v hv h).1,
        (h2 v hv h).2]
    · fin_cases i
      · simpa only [Fin.zero_eta, e0] using s0 hi v hv
      · simpa only [Fin.mk_one, e1] using s1 hi v hv
      · simpa only [Fin.reduceFinMk, e2] using s2 hi v hv
  have hl2 : ∀ v ∈ r, 0 < o v → classLabel a b o v = 2 := fun v _ h ↦ if_pos h
  have hl0 : ∀ v ∈ r, o v = 0 → b v < a v → classLabel a b o v = 0 := fun v _ h h' ↦ by
    simp [classLabel, h, h']
  have hl1 : ∀ v ∈ r, o v = 0 → a v < b v → classLabel a b o v = 1 := fun v _ h h' ↦ by
    simp [classLabel, h, h'.le.not_gt]
  have hcase : ∀ v ∈ r, (0 < o v) ∨ (o v = 0 ∧ b v < a v) ∨ (o v = 0 ∧ a v < b v) :=
    fun v hv ↦ by
      rcases (hnn v (hvr v hv)).2.2.eq_or_lt with h | h
      · rcases (hne v (hvr v hv) h.symm).lt_or_gt with h' | h'
        · exact .inr (.inr ⟨h.symm, h'⟩)
        · exact .inr (.inl ⟨h.symm, h'⟩)
      · exact .inl h
  have hgpos : ∀ (g : E →ᴬ[ℝ] ℝ) (q : Finset E), q ⊆ r → ∀ y ∈ openFace q,
      (∀ v ∈ q, 0 ≤ g v) → (∃ v ∈ q, 0 < g v) → 0 < g y := by
    rintro g q - y ⟨w, hw, hw1, rfl⟩ h ⟨v, hv, hpos⟩
    rw [affine_sum_smul g hw1]
    exact Finset.sum_pos' (fun u hu ↦ mul_nonneg (hw u hu).le (h u hu))
      ⟨v, hv, mul_pos (hw v hv) hpos⟩
  have hgzero : ∀ (g : E →ᴬ[ℝ] ℝ) (q : Finset E), ∀ y ∈ openFace q,
      (∀ v ∈ q, g v = 0) → g y = 0 := by
    rintro g q y ⟨w, -, hw1, rfl⟩ h
    rw [affine_sum_smul g hw1]
    exact Finset.sum_eq_zero fun u hu ↦ by simp [h u hu]
  set q := r.filter (o · = 0) with hq
  have hqr : q ⊆ r := Finset.filter_subset _ _
  by_cases hall : ∀ v ∈ r, o v = 0
  · -- a face of the subcomplex keeps its centre
    refine Eventually.of_forall fun ε ↦ ⟨c r, hz, fun _ ↦ rfl, ?_⟩
    have ho : go (c r) = 0 := hgzero go r _ hz fun v hv ↦ by rw [hgo v hv, hall v hv]
    have hposA : (∃ v ∈ r, b v < a v) → 0 < ga (c r) := fun ⟨v, hv, hlt⟩ ↦
      hgpos ga r subset_rfl _ hz (fun u hu ↦ (hga u hu).symm ▸ (hnn u (hvr u hu)).1)
        ⟨v, hv, by rw [hga v hv]; exact (hnn v (hvr v hv)).2.1.trans_lt hlt⟩
    have hposB : (∃ v ∈ r, a v < b v) → 0 < gb (c r) := fun ⟨v, hv, hlt⟩ ↦
      hgpos gb r subset_rfl _ hz (fun u hu ↦ (hgb u hu).symm ▸ (hnn u (hvr u hu)).2.1)
        ⟨v, hv, by rw [hgb v hv]; exact (hnn v (hvr v hv)).1.trans_lt hlt⟩
    obtain ⟨e0, e1, -⟩ := hval 0 (c r) hzr
    have hd : ∀ (g g' : E →ᴬ[ℝ] ℝ), (∀ v ∈ r, g v < g' v) → g (c r) < g' (c r) :=
      fun g g' h ↦ by
        obtain ⟨w, hw, hw1, he⟩ := hz
        rw [← he, affine_sum_smul g hw1, affine_sum_smul g' hw1]
        exact Finset.sum_lt_sum_of_nonempty (T.nonempty_of_mem_faces hr) fun u hu ↦
          smul_lt_smul_of_pos_left (h u hu) (hw u hu)
    have hAB : (∃ v ∈ r, b v < a v) → gb (c r) ≤ ga (c r) ∧
        ((∀ v ∈ r, classLabel a b o v ≠ 1) → gb (c r) < ga (c r)) := fun hA ↦ by
      by_cases hB : ∃ v ∈ r, a v < b v
      · refine ⟨le_of_eq ?_, fun h ↦ ?_⟩
        · rw [← e0, ← e1]
          exact (htie r hr hall hA hB).symm
        · obtain ⟨v, hv, hlt⟩ := hB
          exact absurd (hl1 v hv (hall v hv) hlt) (h v hv)
      · push Not at hB
        have := hd gb ga fun v hv ↦ by
          rw [hga v hv, hgb v hv]
          exact (hB v hv).lt_of_ne fun he ↦ hne v (hvr v hv) (hall v hv) he.symm
        exact ⟨this.le, fun _ ↦ this⟩
    have hBA : (∃ v ∈ r, a v < b v) → ga (c r) ≤ gb (c r) ∧
        ((∀ v ∈ r, classLabel a b o v ≠ 0) → ga (c r) < gb (c r)) := fun hB ↦ by
      by_cases hA : ∃ v ∈ r, b v < a v
      · refine ⟨le_of_eq ?_, fun h ↦ ?_⟩
        · rw [← e0, ← e1]
          exact htie r hr hall hA hB
        · obtain ⟨v, hv, hlt⟩ := hA
          exact absurd (hl0 v hv (hall v hv) hlt) (h v hv)
      · push Not at hA
        have := hd ga gb fun v hv ↦ by
          rw [hga v hv, hgb v hv]
          exact (hA v hv).lt_of_ne (hne v (hvr v hv) (hall v hv))
        exact ⟨this.le, fun _ ↦ this⟩
    obtain ⟨f0, f1, f2⟩ := hval ε (c r) hzr
    have hex0 : ∀ v ∈ r, classLabel a b o v = 0 → ∃ v ∈ r, b v < a v := fun v hv h ↦ by
      rcases hcase v hv with h' | ⟨-, h'⟩ | ⟨h'', h'⟩
      · exact absurd (h.symm.trans (hl2 v hv h')) (by decide)
      · exact ⟨v, hv, h'⟩
      · exact absurd (h.symm.trans (hl1 v hv h'' h')) (by decide)
    have hex1 : ∀ v ∈ r, classLabel a b o v = 1 → ∃ v ∈ r, a v < b v := fun v hv h ↦ by
      rcases hcase v hv with h' | ⟨h'', h'⟩ | ⟨-, h'⟩
      · exact absurd (h.symm.trans (hl2 v hv h')) (by decide)
      · exact absurd (h.symm.trans (hl0 v hv h'' h')) (by decide)
      · exact ⟨v, hv, h'⟩
    refine hlab ε _ hz
      (fun v hv h ↦ ⟨(hAB (hex0 v hv h)).1, by rw [ho, mul_zero]; exact (hposA (hex0 v hv h)).le⟩)
      (fun v hv h ↦ ⟨(hBA (hex1 v hv h)).1, by rw [ho, mul_zero]; exact (hposB (hex1 v hv h)).le⟩)
      (fun v hv h ↦ absurd h (by simp [classLabel, hall v hv]; split_ifs <;> decide))
      (fun h v hv ↦ ?_) (fun h v hv ↦ ?_) (fun h v hv ↦ ?_)
    all_goals rcases hcase v hv with h' | ⟨h'', h'⟩ | ⟨h'', h'⟩
    all_goals first | exact absurd (hall v hv) h'.ne' | skip
    · exact absurd (hl0 v hv h'' h') (h v hv)
    · rw [hl1 v hv h'' h', f1]
      exact (hBA ⟨v, hv, h'⟩).2 h
    · rw [hl0 v hv h'' h', f0]
      exact (hAB ⟨v, hv, h'⟩).2 h
    · exact absurd (hl1 v hv h'' h') (h v hv)
    · rw [hl0 v hv h'' h', f0, ho, mul_zero]
      exact hposA ⟨v, hv, h'⟩
    · rw [hl1 v hv h'' h', f1, ho, mul_zero]
      exact hposB ⟨v, hv, h'⟩
  -- some vertex is off the subcomplex
  push Not at hall
  obtain ⟨w₀, hw₀, hw₀o⟩ := hall
  have hw₀p : 0 < o w₀ := (hnn w₀ (hvr w₀ hw₀)).2.2.lt_of_ne hw₀o.symm
  have hoz : 0 < go (c r) := hgpos go r subset_rfl _ hz
    (fun u hu ↦ (hgo u hu).symm ▸ (hnn u (hvr u hu)).2.2) ⟨w₀, hw₀, by rwa [hgo w₀ hw₀]⟩
  have hnot : ¬∀ v ∈ r, o v = 0 := fun h ↦ hw₀o (h w₀ hw₀)
  rcases q.eq_empty_or_nonempty with hq0 | hqne
  · -- no vertex in the subcomplex
    have htend : Tendsto (fun ε : ℝ ↦ ε⁻¹ * go (c r)) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.atTop_mul_const hoz
    filter_upwards [htend.eventually_gt_atTop (ga (c r)),
      htend.eventually_gt_atTop (gb (c r))] with ε h0 h1
    refine ⟨c r, hz, fun _ ↦ rfl, ?_⟩
    have h2 : ∀ v ∈ r, classLabel a b o v = 2 := fun v hv ↦ hl2 v hv <|
      (hnn v (hvr v hv)).2.2.lt_of_ne fun h ↦
        (Finset.eq_empty_iff_forall_notMem.1 hq0 v) (Finset.mem_filter.2 ⟨hv, h.symm⟩)
    refine hlab ε _ hz (fun v hv h ↦ absurd (h.symm.trans (h2 v hv)) (by decide))
      (fun v hv h ↦ absurd (h.symm.trans (h2 v hv)) (by decide))
      (fun _ _ _ ↦ ⟨h0.le, h1.le⟩) (fun _ v hv ↦ ?_) (fun _ v hv ↦ ?_)
      fun h v hv ↦ absurd (h2 v hv) (h v hv)
    · rwa [h2 v hv, (hval ε (c r) hzr).2.2]
    · rwa [h2 v hv, (hval ε (c r) hzr).2.2]
  -- faces with vertices of both kinds
  have hqf : q ∈ T.faces := T.down_closed hr hqr hqne
  have hy := hc q hqf
  have hyr := convexHull_mono (Finset.coe_subset.2 hqr) (openFace_subset_convexHull q hy)
  have hoy : go (c q) = 0 := hgzero go q _ hy fun v hv ↦ by
    rw [hgo v (hqr hv), (Finset.mem_filter.1 hv).2]
  have hcq : ∀ v ∈ q, (b v < a v ∨ a v < b v) := fun v hv ↦
    (hne v (hvr v (hqr hv)) (Finset.mem_filter.1 hv).2).lt_or_gt.symm
  by_cases hA : ∃ v ∈ q, b v < a v
  swap
  · -- all of the subcomplex part below
    push Not at hA
    have hB : ∀ v ∈ q, a v < b v := fun v hv ↦ (hcq v hv).resolve_left (hA v hv).not_gt
    obtain ⟨v₁, hv₁⟩ := hqne
    have hpos : 0 < gb (c q) := hgpos gb q hqr _ hy
      (fun u hu ↦ (hgb u (hqr hu)).symm ▸ (hnn u (hvr u (hqr hu))).2.1)
      ⟨v₁, hv₁, by rw [hgb v₁ (hqr hv₁)]
                   exact (hnn v₁ (hvr v₁ (hqr hv₁))).1.trans_lt (hB v₁ hv₁)⟩
    have hlt : ga (c q) < gb (c q) := by
      obtain ⟨w, hw, hw1, he⟩ := hy
      rw [← he, affine_sum_smul ga hw1, affine_sum_smul gb hw1]
      exact Finset.sum_lt_sum_of_nonempty ⟨v₁, hv₁⟩ fun u hu ↦
        smul_lt_smul_of_pos_left (by rw [hga u (hqr hu), hgb u (hqr hu)]; exact hB u hu) (hw u hu)
    filter_upwards [eventually_exists_mem_openFace hyr hyr hz gb ga go hoy hoy hoz hpos
      le_rfl] with ε hε
    obtain ⟨x, hx, he, l, -, hstrict, -⟩ := hε
    have hlx := hstrict hlt
    refine ⟨x, hx, fun h ↦ absurd h hnot, ?_⟩
    obtain ⟨f0, f1, f2⟩ := hval ε x (openFace_subset_convexHull r hx)
    have h12 : ∀ v ∈ r, classLabel a b o v = 1 ∨ classLabel a b o v = 2 := fun v hv ↦ by
      rcases hcase v hv with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inr (hl2 v hv h)
      · exact absurd h' (hB v (Finset.mem_filter.2 ⟨hv, h⟩)).le.not_gt
      · exact .inl (hl1 v hv h h')
    refine hlab ε x hx (fun v hv h ↦ ((h12 v hv).elim (fun e ↦ absurd (h.symm.trans e) (by decide))
        fun e ↦ absurd (h.symm.trans e) (by decide)))
      (fun _ _ _ ↦ ⟨hlx.le, he.ge⟩) (fun _ _ _ ↦ ⟨he ▸ hlx.le, he.le⟩) (fun _ v hv ↦ ?_)
      (fun h ↦ absurd (hl1 v₁ (hqr hv₁) (Finset.mem_filter.1 hv₁).2 (hB v₁ hv₁)) (h v₁ (hqr hv₁)))
      (fun h ↦ absurd (hl2 w₀ hw₀ hw₀p) (h w₀ hw₀))
    rcases h12 v hv with e | e
    · rwa [e, f1]
    · rw [e, f2, ← he]; exact hlx
  obtain ⟨va, hva, hva'⟩ := hA
  have hpos : 0 < ga (c q) := hgpos ga q hqr _ hy
    (fun u hu ↦ (hga u (hqr hu)).symm ▸ (hnn u (hvr u (hqr hu))).1)
    ⟨va, hva, by rw [hga va (hqr hva)]; exact (hnn va (hvr va (hqr hva))).2.1.trans_lt hva'⟩
  by_cases hB : ∃ v ∈ q, a v < b v
  swap
  · -- all of the subcomplex part above
    push Not at hB
    have hA' : ∀ v ∈ q, b v < a v := fun v hv ↦ (hcq v hv).resolve_right (hB v hv).not_gt
    have hlt : gb (c q) < ga (c q) := by
      obtain ⟨w, hw, hw1, he⟩ := hy
      rw [← he, affine_sum_smul ga hw1, affine_sum_smul gb hw1]
      exact Finset.sum_lt_sum_of_nonempty ⟨va, hva⟩ fun u hu ↦
        smul_lt_smul_of_pos_left (by rw [hga u (hqr hu), hgb u (hqr hu)]; exact hA' u hu) (hw u hu)
    filter_upwards [eventually_exists_mem_openFace hyr hyr hz ga gb go hoy hoy hoz hpos
      le_rfl] with ε hε
    obtain ⟨x, hx, he, l, -, hstrict, -⟩ := hε
    have hlx := hstrict hlt
    refine ⟨x, hx, fun h ↦ absurd h hnot, ?_⟩
    obtain ⟨f0, f1, f2⟩ := hval ε x (openFace_subset_convexHull r hx)
    have h02 : ∀ v ∈ r, classLabel a b o v = 0 ∨ classLabel a b o v = 2 := fun v hv ↦ by
      rcases hcase v hv with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inr (hl2 v hv h)
      · exact .inl (hl0 v hv h h')
      · exact absurd h' (hA' v (Finset.mem_filter.2 ⟨hv, h⟩)).le.not_gt
    refine hlab ε x hx (fun _ _ _ ↦ ⟨hlx.le, he.ge⟩)
      (fun v hv h ↦ ((h02 v hv).elim (fun e ↦ absurd (h.symm.trans e) (by decide))
        fun e ↦ absurd (h.symm.trans e) (by decide)))
      (fun _ _ _ ↦ ⟨he.le, he ▸ hlx.le⟩)
      (fun h ↦ absurd (hl0 va (hqr hva) (Finset.mem_filter.1 hva).2 hva') (h va (hqr hva)))
      (fun _ v hv ↦ ?_)
      (fun h ↦ absurd (hl2 w₀ hw₀ hw₀p) (h w₀ hw₀))
    rcases h02 v hv with e | e
    · rwa [e, f0]
    · rw [e, f2, ← he]; exact hlx
  -- both classes and the rest
  obtain ⟨vb, hvb, hvb'⟩ := hB
  have hq0 : ∀ v ∈ q, o v = 0 := fun v hv ↦ (Finset.mem_filter.1 hv).2
  have htq : ga (c q) = gb (c q) := by
    rw [← (hval 0 _ hyr).1, ← (hval 0 _ hyr).2.1]
    exact htie q hqf hq0 ⟨va, hva, hva'⟩ ⟨vb, hvb, hvb'⟩
  obtain ⟨p, hpq, s, hs, hps⟩ : ∃ p ∈ q, ∃ s : ℝ, 0 ≤ s ∧
      ga (c r) - gb (c r) + s * (ga p - gb p) = 0 := by
    rcases le_or_gt 0 (ga (c r) - gb (c r)) with h | h
    · have hd : ga vb - gb vb < 0 := by rw [hga vb (hqr hvb), hgb vb (hqr hvb)]; linarith
      exact ⟨vb, hvb, _, div_nonneg h (neg_nonneg.2 hd.le), by rw [div_neg, neg_mul, div_mul_cancel₀ _ hd.ne]; ring⟩
    · have hd : 0 < ga va - gb va := by rw [hga va (hqr hva), hgb va (hqr hva)]; linarith
      exact ⟨va, hva, _, div_nonneg (neg_nonneg.2 h.le) hd.le, by rw [div_mul_cancel₀ _ hd.ne']; ring⟩
  filter_upwards [eventually_exists_mem_openFace hyr
    (subset_convexHull ℝ _ (hqr hpq)) hz ga gb go hoy (by rw [hgo p (hqr hpq), hq0 p hpq]) hoz hpos
      hs] with ε hε
  obtain ⟨x, hx, he, l, -, -, hd⟩ := hε
  have heq : ga x = gb x := by
    rw [htq] at hd
    simp only [sub_self, sub_zero, hps, mul_zero, add_zero] at hd
    linarith
  refine ⟨x, hx, fun h ↦ absurd h hnot, hlab ε x hx (fun _ _ _ ↦ ⟨heq.ge, he.ge⟩)
    (fun _ _ _ ↦ ⟨heq.le, by rw [← heq]; exact he.ge⟩)
    (fun _ _ _ ↦ ⟨he.le, by rw [← heq]; exact he.le⟩)
    (fun h ↦ absurd (hl0 va (hqr hva) (hq0 va hva) hva') (h va (hqr hva)))
    (fun h ↦ absurd (hl1 vb (hqr hvb) (hq0 vb hvb) hvb') (h vb (hqr hvb)))
    (fun h ↦ absurd (hl2 w₀ hw₀ hw₀p) (h w₀ hw₀))⟩

omit [DecidableEq E] in
/-- For small scales there are labelled centres: the given ones wherever these serve, so in
particular on the subcomplex. -/
theorem exists_labelledCentres (hT : T.faces.Finite) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ c', IsCentreMap T c' ∧
      (∀ r ∈ T.faces, IsLabelledCentre T (classValues a b o ε) (classLabel a b o) r (c' r)) ∧
      (∀ r ∈ T.faces, (∀ v ∈ r, o v = 0) → c' r = c r) ∧
      ∀ r, IsLabelledCentre T (classValues a b o ε) (classLabel a b o) r (c r) → c' r = c r := by
  filter_upwards [(eventually_all_finite hT).2 fun r hr ↦
    eventually_exists_labelledCentre hc hnn hne htie hr] with ε hε
  classical
  choose! x hx hx0 hxl using hε
  refine ⟨fun r ↦ if IsLabelledCentre T (classValues a b o ε) (classLabel a b o) r (c r) then c r
    else x r, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr h ↦ ?_, fun r h ↦ if_pos h⟩
  · dsimp only
    split_ifs
    exacts [hc r hr, hx r hr]
  · dsimp only
    split_ifs with h
    exacts [h, hxl r hr]
  · dsimp only
    split_ifs
    exacts [rfl, hx0 r hr h]

end Classes

end HandleCalculus
