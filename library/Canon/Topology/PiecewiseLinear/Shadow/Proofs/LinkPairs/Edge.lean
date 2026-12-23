/-
Local pairs at the edges of a flat simple polyhedron.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.Vertex
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.SpherePoints
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut

/-!
# Local pairs at edges

The link of an edge of a flat simple polyhedron is, in the manifold, a piecewise-linear 2-sphere,
and at most three of its points lie in the polyhedron.  So every bijection of these points extends
to the spheres and there is a reflection fixed on them.  With a derived subdivision the same holds
of the upper links.

## Main results

* `HandleCalculus.exists_bijOn_link_edge`, `HandleCalculus.ncard_link_edge_le`: the local pairs.
* `HandleCalculus.exists_extension_points`, `HandleCalculus.exists_reflection_points`: at most
  three points of spheres.
* `HandleCalculus.exists_upperLink_edge`, `HandleCalculus.exists_upperLink_extension`: upper links.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]

/-- Three points through at most three given points. -/
theorem exists_three_cover {α : Type*} {S P : Set α} (hS : S.Infinite) (hP : P ⊆ S)
    (hfin : P.Finite) (hcard : P.ncard ≤ 3) :
    ∃ g : Fin 3 → α, Function.Injective g ∧ (∀ i, g i ∈ S) ∧ P ⊆ range g := by
  classical
  obtain ⟨t, htS, ht⟩ := (hS.sdiff hfin).exists_subset_card_eq (3 - P.ncard)
  have hdis : Disjoint hfin.toFinset t :=
    Finset.disjoint_left.2 fun y hy hyt ↦ (htS hyt).2 (hfin.mem_toFinset.1 hy)
  have hs : (hfin.toFinset ∪ t).card = 3 := by
    rw [Finset.card_union_of_disjoint hdis, ← ncard_eq_toFinset_card P hfin, ht]
    omega
  let e := (hfin.toFinset ∪ t).equivFinOfCardEq hs
  refine ⟨fun i ↦ e.symm i, fun i j h ↦ e.symm.injective (Subtype.ext h), fun i ↦ ?_, fun y hy ↦
    ⟨e ⟨y, Finset.mem_union_left _ (hfin.mem_toFinset.2 hy)⟩, by simp⟩⟩
  rcases Finset.mem_union.1 (e.symm i).2 with h | h
  exacts [hP (hfin.mem_toFinset.1 h), (htS h).1]

/-- The boundary of the cube of `ℝ³` has infinitely many points. -/
theorem infinite_sphere : (Metric.sphere (0 : Fin 3 → ℝ) 1).Infinite := by
  refine infinite_of_injOn_mapsTo (s := Icc (0 : ℝ) 1) (f := fun t ↦ (![1, t, 0] : Fin 3 → ℝ))
    (fun a _ b _ h ↦ by simpa using congrFun h 1) (fun t ht ↦ ?_) (Icc_infinite zero_lt_one)
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
    (le_trans (le_of_eq (by simp)) (norm_le_pi_norm _ 0))
  fin_cases i <;> simp [abs_of_nonneg ht.1, ht.2]

variable {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F} {P : Set E}

omit [DecidableEq E] [DecidableEq F] in
/-- A bijection between at most three points of two piecewise-linear 2-spheres extends to them. -/
theorem exists_extension_points [FiniteDimensional ℝ F] (hT' : T'.faces.Finite)
    {f : E → Fin 3 → ℝ} (hf : IsPiecewiseAffineBijOn f T.space (Metric.sphere 0 1))
    {f' : F → Fin 3 → ℝ} (hf' : IsPiecewiseAffineBijOn f' T'.space (Metric.sphere 0 1))
    (hP : P ⊆ T.space) (hfin : P.Finite) (hcard : P.ncard ≤ 3) {φ : E → F}
    (hφ : InjOn φ P) (hφT : MapsTo φ P T'.space) :
    ∃ Φ : E → F, IsPiecewiseAffineBijOn Φ T.space T'.space ∧ EqOn Φ φ P := by
  classical
  obtain ⟨k', hk', hik'⟩ := exists_symm_space hT' hf'
  obtain ⟨g, hg, hgS, hgP⟩ := exists_three_cover infinite_sphere
    (hf.bijOn.mapsTo.mono_left hP).image_subset (hfin.image f)
    ((ncard_image_le hfin).trans hcard)
  -- the wanted images of the three points, completed outside those in use
  have hQ : (φ '' P).ncard ≤ 3 := (ncard_image_le hfin).trans hcard
  have hinj : InjOn (f' ∘ φ) P := hf'.bijOn.injOn.comp hφ hφT
  let I := Finset.univ.filter fun i ↦ g i ∈ f '' P
  let a : Fin 3 → Fin 3 → ℝ := fun i ↦
    if h : g i ∈ f '' P then f' (φ h.choose) else 0
  have ha : ∀ x ∈ P, ∀ i, g i = f x → a i = f' (φ x) := fun x hx i hi ↦ by
    have h : g i ∈ f '' P := ⟨x, hx, hi.symm⟩
    simp only [a, dif_pos h]
    rw [show h.choose = x from hf.bijOn.injOn (hP h.choose_spec.1) (hP hx)
      (h.choose_spec.2.trans hi)]
  obtain ⟨b, hb, hbS, hbP⟩ := exists_three_cover infinite_sphere
    (show (f' ∘ φ) '' P ⊆ Metric.sphere 0 1 from (hf'.bijOn.mapsTo.comp hφT).image_subset)
    (hfin.image _) ((ncard_image_le hfin).trans hcard)
  have hbij : ∀ i : {i // g i ∈ f '' P}, ∃ j, b j = a i := fun ⟨i, x, hx, hi⟩ ↦ by
    rw [ha x hx i hi.symm]
    exact hbP (mem_image_of_mem _ hx)
  choose σ hσ using hbij
  have hσi : Function.Injective σ := fun ⟨i, x, hx, hi⟩ ⟨j, y, hy, hj⟩ h ↦ by
    have he := (hσ ⟨i, x, hx, hi⟩).symm.trans ((congrArg b h).trans (hσ ⟨j, y, hy, hj⟩))
    rw [ha x hx i hi.symm, ha y hy j hj.symm] at he
    exact Subtype.ext (hg (by rw [← hi, ← hj, hinj hx hy he]))
  let τ := Equiv.extendSubtype (Equiv.ofInjective σ hσi)
  obtain ⟨h, hh, hhg⟩ := exists_sphere_three hg hgS (hb.comp τ.injective) fun i ↦ hbS (τ i)
  refine ⟨k' ∘ h ∘ f, hk'.comp (hh.comp hf), fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hgP (mem_image_of_mem f hx)
  have hτ : τ i = σ ⟨i, x, hx, hi.symm⟩ := Equiv.extendSubtype_apply_of_mem _ _ _
  simp only [Function.comp, ← hi, hhg, hτ, hσ, ha x hx i hi]
  exact hik'.1 (hφT hx)

omit [DecidableEq E] in
/-- A piecewise-linear 2-sphere has a reflection fixed at any given three or fewer of its points. -/
theorem exists_reflection_points [FiniteDimensional ℝ E] (hT : T.faces.Finite)
    {f : E → Fin 3 → ℝ} (hf : IsPiecewiseAffineBijOn f T.space (Metric.sphere 0 1))
    (hP : P ⊆ T.space) (hfin : P.Finite) (hcard : P.ncard ≤ 3) :
    ∃ (q : E → Fin 3 → ℝ) (ρ : E → E), IsPiecewiseAffineBijOn q T.space (Metric.sphere 0 1) ∧
      IsPiecewiseAffineBijOn ρ T.space T.space ∧ EqOn ρ id P ∧
      ∀ y ∈ T.space, q (ρ y) = Function.update (q y) 2 (-(q y 2)) := by
  classical
  obtain ⟨g, hg, hgS, hgP⟩ := exists_three_cover infinite_sphere
    (hf.bijOn.mapsTo.mono_left hP).image_subset (hfin.image f)
    ((ncard_image_le hfin).trans hcard)
  obtain ⟨h, hh, hhg⟩ := exists_sphere_three hg hgS
    (g := ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0]]) (fun i j he ↦ by
      have h0 := congrFun he 0
      fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h0))
    (fun i ↦ by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
      · fin_cases i
        · exact le_trans (le_of_eq (by simp)) (norm_le_pi_norm _ 0)
        · exact le_trans (le_of_eq (by simp)) (norm_le_pi_norm _ 0)
        · exact le_trans (le_of_eq (by simp)) (norm_le_pi_norm _ 1))
  set q := h ∘ f with hq_def
  have hq : IsPiecewiseAffineBijOn q T.space (Metric.sphere 0 1) := hh.comp hf
  obtain ⟨k, hk, hik⟩ := exists_symm_space hT hq
  let r : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) := (ContinuousLinearMap.pi fun j : Fin 3 ↦
    if j = 2 then -ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j
    else ContinuousLinearMap.proj j).toContinuousAffineMap
  have hr : ∀ p, r p = Function.update p 2 (-(p 2)) := fun p ↦ by
    ext j
    rcases eq_or_ne j 2 with rfl | h <;> simp [r, *]
  have hrr : ∀ p, r (r p) = p := fun p ↦ by simp [hr]
  have hnorm : ∀ p, ‖r p‖ = ‖p‖ := by
    have hle : ∀ p, ‖r p‖ ≤ ‖p‖ := fun p ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2 fun j ↦ by
        rcases eq_or_ne j 2 with rfl | h <;> simpa [hr, *] using norm_le_pi_norm p _
    exact fun p ↦ le_antisymm (hle p) (by simpa [hrr] using hle (r p))
  have hrb : BijOn r (Metric.sphere 0 1) (Metric.sphere 0 1) := by
    refine ⟨fun p hp ↦ ?_, fun p _ p' _ h ↦ by rw [← hrr p, h, hrr], fun p hp ↦
      ⟨r p, ?_, hrr p⟩⟩ <;> simpa [hnorm] using hp
  refine ⟨q, k ∘ r ∘ q, hq, hk.comp ((IsPiecewiseAffineBijOn.of_affine r hrb).comp hq),
    fun y hy ↦ ?_, fun y hy ↦ (hik.2 (hrb.mapsTo (hq.bijOn.mapsTo hy))).trans (hr (q y))⟩
  obtain ⟨i, hi⟩ := hgP (mem_image_of_mem f hy)
  have hqy : r (q y) = q y := by
    rw [hr, Function.update_eq_self_iff, hq_def, Function.comp_apply, ← hi, hhg]
    fin_cases i <;> simp
  show k (r (q y)) = y
  rw [hqy, hik.1 (hP hy)]

/-- The link of an edge is a link in the link of one of its ends. -/
theorem link_pair_eq {K : SimplicialComplex ℝ E} {v u : E} (huv : u ≠ v) :
    K.link {v, u} = (K.link {v}).link {u} := by
  refine SimplicialComplex.ext (Set.ext fun t ↦ ?_)
  show (t ∈ K.faces ∧ Disjoint {v, u} t ∧ {v, u} ∪ t ∈ K.faces) ↔
    (t ∈ K.faces ∧ Disjoint {v} t ∧ {v} ∪ t ∈ K.faces) ∧ Disjoint {u} t ∧
      ({u} ∪ t ∈ K.faces ∧ Disjoint {v} ({u} ∪ t) ∧ {v} ∪ ({u} ∪ t) ∈ K.faces)
  rw [show ({v} : Finset E) ∪ ({u} ∪ t) = {v, u} ∪ t by
      rw [← Finset.union_assoc, ← Finset.insert_eq],
    Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.disjoint_singleton_left,
    Finset.disjoint_union_right, Finset.disjoint_singleton_left, Finset.disjoint_singleton_left,
    Finset.mem_singleton]
  constructor
  · rintro ⟨ht, ⟨hv, hu⟩, h⟩
    exact ⟨⟨ht, hv, K.down_closed h (Finset.union_subset_union_left (by simp)) ⟨v, by simp⟩⟩, hu,
      K.down_closed h (Finset.union_subset_union_left (by simp)) ⟨u, by simp⟩,
      ⟨Ne.symm huv, hv⟩, h⟩
  · rintro ⟨⟨ht, hv, -⟩, hu, -, -, h⟩
    exact ⟨ht, ⟨hv, hu⟩, h⟩

/-- In a derived subdivision the link of a vertex has the space of its upper link. -/
theorem space_link_derived {L : SimplicialComplex ℝ E} {c : Finset E → E} (hc : IsCentreMap L c)
    {w : E} (hw : {w} ∈ L.faces) :
    ((derived L c hc).link {w}).space = (upperLink L c hc {w}).space := by
  simp only [SimplicialComplex.space, link_derived_singleton hc hw]

/-- The derived subdivision of a subcomplex is a subcomplex. -/
theorem derived_faces_mono {L L' : SimplicialComplex ℝ E} {c : Finset E → E}
    (hc : IsCentreMap L c) (hc' : IsCentreMap L' c) (h : L.faces ⊆ L'.faces) :
    (derived L c hc).faces ⊆ (derived L' c hc').faces :=
  fun _ ⟨C, hC, hne, hx⟩ ↦ ⟨C, ⟨fun s hs ↦ h (hC.1 s hs), hC.2⟩, hne, hx⟩

variable [FiniteDimensional ℝ E] {W X : Set E} {M K : SimplicialComplex ℝ E} {v u : E}

/-- **The sphere at an edge.**  The link in the manifold of an edge of a flat simple polyhedron is
carried onto the boundary of the cube of `ℝ³`. -/
theorem exists_bijOn_link_edge (hX : IsFlatSimpleSubpolyhedron X W) (hv : v ∈ X)
    (hK : K.faces.Finite) (hM : M.faces ⊆ K.faces) (huv : u ≠ v) (he : {v, u} ∈ M.faces)
    (hKW : ∀ᶠ y in 𝓝 v, y ∈ K.space ↔ y ∈ W) (hMX : ∀ᶠ y in 𝓝 v, y ∈ M.space ↔ y ∈ X) :
    ∃ q : E → Fin 3 → ℝ,
      IsPiecewiseAffineBijOn q (K.link {v, u}).space (Metric.sphere 0 1) := by
  classical
  obtain ⟨-, -, q, hq, -⟩ := exists_linkPair_flat hX hv hK hM
    (M.down_closed he (by simp) (Finset.singleton_nonempty v)) hKW hMX
  rw [link_pair_eq huv]
  set L := K.link {v} with hLdef
  have hL : L.faces.Finite := finite_link hK {v}
  have huL : {u} ∈ L.faces := ⟨K.down_closed (hM he) (by simp) (Finset.singleton_nonempty u),
    by simpa using huv.symm, by rw [← Finset.insert_eq]; exact hM he⟩
  have hu : q u ∈ Metric.sphere (0 : Fin 4 → ℝ) 1 :=
    hq.bijOn.mapsTo (L.convexHull_subset_space huL (subset_convexHull ℝ _ (by simp)))
  -- move it to the middle of the top facet
  let i : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) := (wallPoint 2).comp
    ((ContinuousAffineMap.id ℝ (Fin 3 → ℝ)).prod
      (ContinuousAffineMap.const ℝ (Fin 3 → ℝ) (1 / 2 : ℝ)))
  have hi : ∀ w, i w = Fin.snoc w 1 := fun w ↦ by
    show wallPoint 2 (w, 1 / 2) = _
    rw [wallPoint_apply]; norm_num
  have hii : Function.Injective i := fun a b h ↦ by
    rw [hi, hi] at h; exact (Fin.snoc_injective2 h).1
  have hnorm : ∀ w, ‖w‖ ≤ 1 → i w ∈ Metric.sphere (0 : Fin 4 → ℝ) 1 := fun w hw ↦ by
    rw [mem_sphere_zero_iff_norm, hi]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_) ?_
    · induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; simp
      | cast j => simpa using (norm_le_pi_norm w j).trans hw
    · exact le_trans (le_of_eq (by rw [Fin.snoc_last]; simp)) (norm_le_pi_norm _ (Fin.last 3))
  obtain ⟨mv, hmv, hmu⟩ := exists_sphere_move hu (hnorm 0 (by simp))
  obtain ⟨S, hS, hSs⟩ : IsCompactPolyhedron (Metric.sphere (0 : Fin 4 → ℝ) 1) := by
    obtain ⟨p, hp⟩ := exists_bijOn_sphereModel 3
    exact hp.bijOn.image_eq ▸ GluingSpines.isCompactPolyhedron_image
      ⟨_, finite_properFaceComplex, rfl⟩ hp.isPiecewiseAffineOn
  obtain ⟨C₀, hC₀, hC₀s⟩ := isCompactPolyhedron_Icc (-1 : Fin 3 → ℝ) 1
  obtain ⟨C, hC, hCs, h0C⟩ := exists_subdivision_vertex hC₀ (x := (0 : Fin 3 → ℝ))
    (by rw [hC₀s]; simp)
  have hCcube : C.space = Icc (-1) 1 := hCs.trans hC₀s
  have hiC : IsPiecewiseAffineBijOn i C.space (i '' C.space) := .of_affine i hii.injOn.bijOn_image
  obtain ⟨B₀, hB₀, hB₀s⟩ := GluingSpines.isCompactPolyhedron_image (f := i) ⟨C, hC, rfl⟩
    hiC.isPiecewiseAffineOn
  obtain ⟨B, hB, hBs, hBv⟩ := exists_subdivision_vertex hB₀ (x := i 0)
    (hB₀s.symm ▸ mem_image_of_mem i (C.convexHull_subset_space h0C (subset_convexHull ℝ _ (by simp))))
  -- the sphere is the facet near its middle
  have hgerm : ∀ᶠ z in 𝓝 (i 0), z ∈ B.space ↔ z ∈ S.space := by
    rw [hBs, hB₀s, hSs, hCcube]
    have hlast : ∀ᶠ z in 𝓝 (i 0), 0 < z (Fin.last 3) ∧ ∀ j : Fin 3, |z j.castSucc| < 1 := by
      refine ((continuous_apply _).continuousAt.eventually (isOpen_Ioi.mem_nhds ?_)).and
        (eventually_all.2 fun j ↦ ((continuous_apply j.castSucc).abs).continuousAt.eventually
          (isOpen_Iio.mem_nhds ?_))
      · show (0 : ℝ) < i 0 (Fin.last 3)
        rw [hi, Fin.snoc_last]
        exact zero_lt_one
      · show |i 0 j.castSucc| < 1
        simp [hi]
    filter_upwards [hlast] with z ⟨hz, hz'⟩
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hnorm w ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ abs_le.2 ⟨hw.1 j, hw.2 j⟩)
    · intro hzs
      rw [mem_sphere_zero_iff_norm] at hzs
      obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ |z j|
      have hj1 : |z j| = 1 := le_antisymm (hzs ▸ norm_le_pi_norm z j)
        (hzs ▸ (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hj)
      induction j using Fin.lastCases with
      | cast j => exact absurd hj1 (hz' j).ne
      | last =>
        rw [abs_of_pos hz] at hj1
        refine ⟨Fin.init z, ⟨fun k ↦ (abs_lt.1 (hz' k)).1.le, fun k ↦ (abs_lt.1 (hz' k)).2.le⟩, ?_⟩
        rw [hi, ← hj1, Fin.snoc_init_self]
  obtain ⟨q₁, hq₁⟩ := exists_link_bijOn_of_germ hL hS hL hB
    (f := mv ∘ q) (by rw [hSs]; exact hmv.comp hq) huL (by rw [Function.comp_apply, hmu]; exact hBv)
    (.of_forall fun _ ↦ Iff.rfl) (by rw [Function.comp_apply, hmu]; exact hgerm)
  rw [Function.comp_apply, hmu] at hq₁
  obtain ⟨q₂, hq₂⟩ := exists_link_bijOn_of_germ hC hB hC hB (f := (i : (Fin 3 → ℝ) → Fin 4 → ℝ))
    (by rw [hBs, hB₀s]; exact hiC) h0C hBv (.of_forall fun _ ↦ Iff.rfl)
    (.of_forall fun _ ↦ Iff.rfl)
  obtain ⟨k₂, hk₂, -⟩ := exists_symm_space (finite_link hC {0}) hq₂
  obtain ⟨q₃, hq₃⟩ := exists_bijOn_link_cone (R := univ) convex_univ (fun _ _ _ _ ↦ mem_univ _)
    hC h0C (by
      rw [hCcube]
      filter_upwards [mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 3)] with z hz
      exact iff_of_true hz trivial)
  rw [univ_inter] at hq₃
  exact ⟨_, hq₃.comp (hk₂.comp hq₁)⟩

/-- **The points at an edge.**  The link in the polyhedron of an edge has at most three points. -/
theorem ncard_link_edge_le (hX : IsFlatSimpleSubpolyhedron X W) (hv : v ∈ X)
    (hK : K.faces.Finite) (hM : M.faces ⊆ K.faces) (huv : u ≠ v) (he : {v, u} ∈ M.faces)
    (hKW : ∀ᶠ y in 𝓝 v, y ∈ K.space ↔ y ∈ W) (hMX : ∀ᶠ y in 𝓝 v, y ∈ M.space ↔ y ∈ X) :
    (M.link {v, u}).space.Finite ∧ (M.link {v, u}).space.ncard ≤ 3 := by
  classical
  obtain ⟨C, hC, q, hq, hqM⟩ := exists_linkPair_flat hX hv hK hM
    (M.down_closed he (by simp) (Finset.singleton_nonempty v)) hKW hMX
  obtain ⟨hGp, hG⟩ := exists_isStarAt_flat hC
  rw [link_pair_eq huv]
  set L := M.link {v} with hLdef
  have hL : L.faces.Finite := (finite_link hK {v}).subset (faces_link_subset hM {v})
  have hsub : L.space ⊆ (K.link {v}).space := space_mono (faces_link_subset hM {v})
  have hqL : IsPiecewiseAffineBijOn q L.space (Shadow.flat C ∩ Metric.sphere 0 1) :=
    ⟨hq.isPiecewiseAffineOn.mono hsub, hqM ▸ (hq.bijOn.injOn.mono hsub).bijOn_image⟩
  obtain ⟨k, hk, hik⟩ := exists_symm_space hL hqL
  have hstar : ∀ y ∈ L.space, ∃ D : Finset E, Shadow.IsStarAt L.space y D ∧ D.card ≤ 3 :=
    fun y hy ↦ by
    obtain ⟨D, hD, hc⟩ := hG _ (hqL.bijOn.mapsTo hy)
    obtain ⟨D', hD', hc'⟩ := hD.image (hqL.bijOn.mapsTo hy) hGp hk.isPiecewiseAffineOn hk.bijOn.injOn
    rw [hk.bijOn.image_eq, hik.1 hy] at hD'
    exact ⟨D', hD', hc' ▸ hc⟩
  have huL : u ∈ L.space := L.convexHull_subset_space
    (show {u} ∈ L.faces from ⟨M.down_closed he (by simp) (Finset.singleton_nonempty u),
      by simpa using huv.symm, by rw [← Finset.insert_eq]; exact he⟩)
    (subset_convexHull ℝ _ (by simp))
  -- the link is one-dimensional
  have hdim : ∀ s ∈ L.faces, s.card ≤ 2 := fun s hs ↦ by
    by_contra! hlt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hlt
    have hpt : ({a, b, c} : Finset E) ⊆ s := by simp [Finset.insert_subset_iff, ha, hb, hc]
    have hind : AffineIndependent ℝ ((↑) : ({a, b, c} : Finset E) → E) :=
      L.indep (L.down_closed hs hpt (by simp))
    have hli : ∀ α β : ℝ, α • (b - a) + β • (c - a) = 0 → α = 0 ∧ β = 0 := fun α β h ↦ by
      rw [affineIndependent_iff] at hind
      have h' := hind Finset.univ
        (fun x ↦ if (x : E) = a then -α - β else if (x : E) = b then α else β)
        (by
          rw [Finset.sum_coe_sort ({a, b, c} : Finset E)
            (fun x ↦ if x = a then -α - β else if x = b then α else β)]
          simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm])
        (by
          rw [Finset.sum_coe_sort ({a, b, c} : Finset E)
            (fun x ↦ (if x = a then -α - β else if x = b then α else β) • x)]
          simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
          rw [← h]
          module)
      exact ⟨by simpa [hab.symm] using h' ⟨b, by simp⟩ (Finset.mem_univ _),
        by simpa [hac.symm, hbc.symm] using h' ⟨c, by simp⟩ (Finset.mem_univ _)⟩
    set x := (3⁻¹ : ℝ) • a + (3⁻¹ : ℝ) • b + (3⁻¹ : ℝ) • c with hx
    let δ : Fin 4 → E := ![b - a, a - b, c - a, a - c]
    have hδ : ∀ j, ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • δ j ∈ L.space := fun j ↦ by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3⁻¹ by norm_num)] with t ht
      refine L.convexHull_subset_space hs (convexHull_mono (Finset.coe_subset.2 hpt) ?_)
      have hmem : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → p + q + r = 1 →
          p • a + q • b + r • c ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) :=
        fun p q r hp hq hr h1 ↦ Finset.mem_convexHull'.2
          ⟨fun y ↦ if y = a then p else if y = b then q else r,
            fun y _ ↦ by dsimp only; split_ifs <;> assumption,
            by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]; linarith,
            by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]; abel⟩
      obtain ⟨t0, t1⟩ := ht
      fin_cases j
      · convert hmem (3⁻¹ - t) (3⁻¹ + t) 3⁻¹ (by linarith) (by linarith) (by norm_num)
          (by ring) using 1
        simp [x, δ]; module
      · convert hmem (3⁻¹ + t) (3⁻¹ - t) 3⁻¹ (by linarith) (by linarith) (by norm_num)
          (by ring) using 1
        simp [x, δ]; module
      · convert hmem (3⁻¹ - t) 3⁻¹ (3⁻¹ + t) (by linarith) (by norm_num) (by linarith)
          (by ring) using 1
        simp [x, δ]; module
      · convert hmem (3⁻¹ + t) 3⁻¹ (3⁻¹ - t) (by linarith) (by norm_num) (by linarith)
          (by ring) using 1
        simp [x, δ]; module
    have hcoef : ∀ j, δ j = (![1, -1, 0, 0] j : ℝ) • (b - a) + (![0, 0, 1, -1] j : ℝ) • (c - a) :=
      fun j ↦ by fin_cases j <;> simp [δ]
    have hδeq : ∀ j l : Fin 4, ∀ t : ℝ, 0 < t → δ l = t • δ j → l = j := fun j l t ht h ↦ by
      rw [hcoef, hcoef] at h
      obtain ⟨h1, h2⟩ := hli ((![1, -1, 0, 0] l : ℝ) - t * ![1, -1, 0, 0] j)
        ((![0, 0, 1, -1] l : ℝ) - t * ![0, 0, 1, -1] j) (by
          rw [← sub_eq_zero] at h
          rw [← h]
          module)
      fin_cases j <;> fin_cases l <;> simp at h1 h2 <;> first | rfl | linarith
    have hδ0 : ∀ j, δ j ≠ 0 := fun j h ↦ by
      rw [hcoef] at h
      obtain ⟨h1, h2⟩ := hli _ _ h
      fin_cases j <;> simp at h1 h2
    obtain ⟨D, hD, hDc⟩ := hstar x (L.convexHull_subset_space hs (convexHull_mono
      (Finset.coe_subset.2 hpt) (Finset.mem_convexHull'.2 ⟨fun _ ↦ 3⁻¹, fun _ _ ↦ by norm_num,
        by simp [hab, hac, hbc], by simp [x, hab, hac, hbc, add_assoc]⟩)))
    have h4 := hD.le_card (D := Finset.univ.image δ) ?_ (fun _ h ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact hδ j)
    · rw [Finset.card_image_of_injective _ fun j l h ↦
        (hδeq j l 1 one_pos (by rw [one_smul]; exact h.symm)).symm, Finset.card_univ,
        Fintype.card_fin] at h4
      omega
    · rw [Finset.coe_image]
      refine ⟨fun ⟨j, _, h⟩ ↦ hδ0 j h, ?_⟩
      rintro _ ⟨j, -, rfl⟩ _ ⟨l, -, rfl⟩ t ht h
      rw [sub_zero, sub_zero] at h
      rw [hδeq j l t ht h]
  -- so its link at the vertex is at most three neighbours
  have hNfin : {w : E | w ≠ u ∧ {u, w} ∈ L.faces}.Finite :=
    (hL.biUnion fun s _ ↦ s.finite_toSet).subset fun w hw ↦
      mem_iUnion₂.2 ⟨_, hw.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩
  have hspace : (L.link {u}).space ⊆ {w : E | w ≠ u ∧ {u, w} ∈ L.faces} := fun y hy ↦ by
    obtain ⟨s, ⟨hs, hd, hus⟩, hys⟩ := mem_space_iff.1 hy
    have hus' : u ∉ s := Finset.disjoint_singleton_left.1 hd
    have hc := hdim _ hus
    rw [Finset.card_union_of_disjoint hd, Finset.card_singleton] at hc
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (by omega) (L.nonempty_of_mem_faces hs).card_pos)
    simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hys
    exact hys ▸ ⟨fun h ↦ hus' (h ▸ Finset.mem_singleton_self w), Finset.insert_eq u {w} ▸ hus⟩
  refine ⟨hNfin.subset hspace, (ncard_le_ncard hspace hNfin).trans ?_⟩
  obtain ⟨D, hD, hDc⟩ := hstar u huL
  have hdir : ∀ a b : E, a ≠ u → {u, a} ∈ L.faces → {u, b} ∈ L.faces → ∀ t : ℝ, 0 < t → t ≤ 1 →
      a - u = t • (b - u) → a = b := fun a b hau ha hb t ht ht1 h ↦ by
    have hmem : a ∈ convexHull ℝ (({u, b} : Finset E) : Set E) := by
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image']
      exact ⟨t, ⟨ht.le, ht1⟩, by show u + t • (b - u) = a; rw [← h]; abel⟩
    have := L.inter_subset_convexHull (L.down_closed ha (by simp) (Finset.singleton_nonempty a)) hb
      ⟨subset_convexHull ℝ _ (by simp), hmem⟩
    by_contra hab
    rw [show ((({a} : Finset E) : Set E) ∩ (({u, b} : Finset E) : Set E)) = ∅ by
      simp [hau, hab]] at this
    simp at this
  have hle := hD.le_card (D := hNfin.toFinset.image (· - u)) ?_ ?_
  · rw [Finset.card_image_of_injective _ (sub_left_injective), ← ncard_eq_toFinset_card _ hNfin]
      at hle
    exact hle.trans hDc
  · rw [Finset.coe_image, Finite.coe_toFinset]
    refine ⟨fun ⟨w, hw, h⟩ ↦ hw.1 (sub_eq_zero.1 h), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ t ht h
    simp only [sub_zero] at h
    rcases le_total t 1 with ht1 | ht1
    · rw [hdir b a hb.1 hb.2 ha.2 t ht ht1 h]
    · rw [hdir a b ha.1 ha.2 hb.2 t⁻¹ (inv_pos.2 ht) (inv_le_one_of_one_le₀ ht1)
        (by rw [h, inv_smul_smul₀ ht.ne'])]
  · intro δ hδ
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hδ
    rw [Finite.mem_toFinset] at hw
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    refine L.convexHull_subset_space hw.2 ?_
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image']
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩

/-- **Upper links at a vertex.**  A bijection of the upper links of vertices in two flat simple
polyhedra extends to the upper links around them. -/
theorem exists_upperLink_extension [FiniteDimensional ℝ F] {W' X' : Set F} {v' : F}
    {M' K' : SimplicialComplex ℝ F} (hX : IsFlatSimpleSubpolyhedron X W) (hv : v ∈ X)
    (hX' : IsFlatSimpleSubpolyhedron X' W') (hv' : v' ∈ X') (hK : K.faces.Finite)
    (hM : M.faces ⊆ K.faces) (hvM : {v} ∈ M.faces) {c : Finset E → E} (hc : IsCentreMap K c)
    (hcM : IsCentreMap M c)
    (hKW : ∀ᶠ y in 𝓝 v, y ∈ K.space ↔ y ∈ W) (hMX : ∀ᶠ y in 𝓝 v, y ∈ M.space ↔ y ∈ X)
    (hK' : K'.faces.Finite) (hM' : M'.faces ⊆ K'.faces) (hvM' : {v'} ∈ M'.faces)
    {c' : Finset F → F} (hc' : IsCentreMap K' c') (hcM' : IsCentreMap M' c')
    (hKW' : ∀ᶠ y in 𝓝 v', y ∈ K'.space ↔ y ∈ W') (hMX' : ∀ᶠ y in 𝓝 v', y ∈ M'.space ↔ y ∈ X')
    {φ : E → F} (hφ : IsPiecewiseAffineBijOn φ (upperLink M c hcM {v}).space
      (upperLink M' c' hcM' {v'}).space) :
    ∃ Φ : E → F, IsPiecewiseAffineBijOn Φ (upperLink K c hc {v}).space
      (upperLink K' c' hc' {v'}).space ∧ EqOn Φ φ (upperLink M c hcM {v}).space := by
  rw [← space_link_derived hc (hM hvM), ← space_link_derived hc' (hM' hvM'),
    ← space_link_derived hcM hvM]
  rw [← space_link_derived hcM hvM, ← space_link_derived hcM' hvM'] at hφ
  exact exists_linkPair_extension hX hv hX' hv' (finite_derived hK) (derived_faces_mono hcM hc hM)
    (singleton_mem_derived.2 ⟨{v}, hvM, hcM.apply_singleton hvM⟩)
    (by rw [(isSubdivision_derived hc).space_eq]; exact hKW)
    (by rw [(isSubdivision_derived hcM).space_eq]; exact hMX) (finite_derived hK') (derived_faces_mono hcM' hc' hM')
    (singleton_mem_derived.2 ⟨{v'}, hvM', hcM'.apply_singleton hvM'⟩)
    (by rw [(isSubdivision_derived hc').space_eq]; exact hKW')
    (by rw [(isSubdivision_derived hcM').space_eq]; exact hMX') hφ

/-- **Upper links at an edge.**  The upper link of an edge in the manifold is a piecewise-linear
2-sphere, with at most three points in the polyhedron. -/
theorem exists_upperLink_edge (hX : IsFlatSimpleSubpolyhedron X W) (hv : v ∈ X)
    (hK : K.faces.Finite) (hM : M.faces ⊆ K.faces) (huv : u ≠ v) (he : {v, u} ∈ M.faces)
    {c : Finset E → E} (hc : IsCentreMap K c) (hcM : IsCentreMap M c)
    (hKW : ∀ᶠ y in 𝓝 v, y ∈ K.space ↔ y ∈ W) (hMX : ∀ᶠ y in 𝓝 v, y ∈ M.space ↔ y ∈ X) :
    (∃ q : E → Fin 3 → ℝ,
      IsPiecewiseAffineBijOn q (upperLink K c hc {v, u}).space (Metric.sphere 0 1)) ∧
    (upperLink M c hcM {v, u}).space ⊆ (upperLink K c hc {v, u}).space ∧
    (upperLink M c hcM {v, u}).space.Finite ∧ (upperLink M c hcM {v, u}).space.ncard ≤ 3 := by
  obtain ⟨q, hq⟩ := exists_bijOn_link_edge hX hv hK hM huv he hKW hMX
  obtain ⟨f, hf⟩ := exists_bijOn_upperLink (c := c) (hc := hc) (s := {v, u}) hK
  obtain ⟨g, hg⟩ := exists_bijOn_upperLink (c := c) (hc := hcM) (s := {v, u}) (hK.subset hM)
  obtain ⟨hfin, hle⟩ := ncard_link_edge_le hX hv hK hM huv he hKW hMX
  have hfin' : (upperLink M c hcM {v, u}).space.Finite :=
    Set.Finite.of_finite_image (hg.bijOn.image_eq.symm ▸ hfin) hg.bijOn.injOn
  refine ⟨⟨q ∘ f, hq.comp hf⟩, space_mono fun x hx ↦ ?_, hfin', ?_⟩
  · obtain ⟨C, hC, hne, hall, rfl⟩ := mem_upperLink.1 hx
    exact mem_upperLink.2 ⟨C, ⟨fun s hs ↦ hM (hC.1 s hs), hC.2⟩, hne, hall, rfl⟩
  · rw [← InjOn.ncard_image hg.bijOn.injOn, hg.bijOn.image_eq]
    exact hle

end HandleCalculus
