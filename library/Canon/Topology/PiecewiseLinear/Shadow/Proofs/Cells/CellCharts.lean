/-
Dual cells of a combinatorial four-manifold with boundary as cubes.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DualCells
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.CubeMove

/-!
# Dual cells as cubes

In a combinatorial four-manifold with boundary the cell dual to a face with `j` vertices is a cube
of dimension `5 - j`, its base going into the boundary.  The cells of the edges from a vertex,
their ends being in a given set which spans no tetrahedra, do not fill the boundary of the
four-cell at that vertex, so they may be moved into one open facet.

## Main results

* `HandleCalculus.exists_cellChart`: the cube of a cell.
* `HandleCalculus.exists_vertexCellChart`: with the neighbouring cells in an open facet.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Metric

namespace HandleCalculus

/-- The cube is the closed ball of the maximum norm. -/
theorem Icc_eq_closedBall (n : ℕ) : Icc (-1 : Fin n → ℝ) 1 = closedBall 0 1 := by
  ext p
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs,
    abs_le, mem_Icc, Pi.le_def, Pi.neg_apply, Pi.one_apply]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- A point of the unit sphere has a coordinate of absolute value one. -/
theorem exists_abs_eq_one {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ sphere (0 : Fin n → ℝ) 1) :
    ∃ i, |p i| = 1 := by
  rw [mem_sphere_zero_iff_norm] at hp
  by_contra! h
  have hlt : ‖p‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i ↦ lt_of_le_of_ne
    (hp ▸ norm_le_pi_norm p i) (by rw [Real.norm_eq_abs]; exact h i)
  exact hlt.ne hp

/-- Three distinct points of a parabola are not on a line. -/
theorem eq_of_mem_line {b d : Fin 4 → ℝ} {t₁ t₂ t₃ a₁ a₂ a₃ : ℝ}
    (h₁ : ![1, t₁, t₁ * t₁, 0] = b + a₁ • d) (h₂ : ![1, t₂, t₂ * t₂, 0] = b + a₂ • d)
    (h₃ : ![1, t₃, t₃ * t₃, 0] = b + a₃ • d) : t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  have h : ∀ {t a : ℝ}, ![1, t, t * t, 0] = b + a • d → t = b 1 + a * d 1 ∧
      t * t = b 2 + a * d 2 := fun {t a} h ↦
    ⟨by simpa using congrFun h 1, by simpa using congrFun h 2⟩
  obtain ⟨x₁, y₁⟩ := h h₁
  obtain ⟨x₂, y₂⟩ := h h₂
  obtain ⟨x₃, y₃⟩ := h h₃
  have hzero : (t₁ - t₂) * ((t₁ - t₃) * (t₂ - t₃)) = 0 := by
    have h1 : (t₁ * t₁ - t₂ * t₂) * (t₁ - t₃) = (t₁ * t₁ - t₃ * t₃) * (t₁ - t₂) := by
      rw [y₁, y₂, y₃, x₁, x₂, x₃]
      ring
    linear_combination h1
  rcases mul_eq_zero.1 hzero with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr ((mul_eq_zero.1 h).imp sub_eq_zero.1 sub_eq_zero.1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

omit [DecidableEq E] in
/-- No complex of dimension at most one is carried onto the boundary of the four-cube. -/
theorem not_bijOn_sphere_of_card_le_two {T : SimplicialComplex ℝ E} (hT : T.faces.Finite)
    (h2 : ∀ s ∈ T.faces, s.card ≤ 2) {f : E → Fin 4 → ℝ}
    (hf : IsPiecewiseAffineBijOn f T.space (sphere 0 1)) : False := by
  classical
  obtain ⟨T', hT', hsub, haff⟩ := exists_subdivision_affineOn hT hf.isPiecewiseAffineOn
  have := hT'.to_subtype
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s : T'.faces,
      ![1, t, t * t, 0] ∈ f '' convexHull ℝ ((s : Finset E) : Set E) := fun t ht ↦ by
    have hmem : ![1, t, t * t, 0] ∈ sphere (0 : Fin 4 → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_le]
        fin_cases i <;> constructor <;> simp <;> nlinarith [ht.1, ht.2]
      · simpa using norm_le_pi_norm ![1, t, t * t, 0] 0
    obtain ⟨x, hx, hfx⟩ := hf.bijOn.surjOn hmem
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hsub.space_eq.symm ▸ hx : x ∈ T'.space)
    exact ⟨⟨s, hs⟩, x, hxs, hfx⟩
  have : Nonempty T'.faces := ⟨(hpt 0 (by simp)).choose⟩
  choose! F hF using hpt
  obtain ⟨s, hs⟩ : ∃ s : T'.faces, {t ∈ Icc (0 : ℝ) 1 | F t = s}.Infinite := by
    by_contra! hall
    refine (Icc_infinite (zero_lt_one : (0 : ℝ) < 1)) ((finite_iUnion hall).subset fun t ht ↦ ?_)
    exact mem_iUnion.2 ⟨F t, ht, rfl⟩
  obtain ⟨t₁, h₁⟩ := hs.nonempty
  obtain ⟨t₂, h₂, hn₂⟩ := hs.exists_notMem_finite (finite_singleton t₁)
  obtain ⟨t₃, h₃, hn₃⟩ := hs.exists_notMem_finite (Set.toFinite {t₁, t₂})
  obtain ⟨g, hg⟩ := haff s s.2
  obtain ⟨σ, hσ, hsσ⟩ := hsub.exists_openFace_subset s.2
  have hcard : (s : Finset E).card ≤ 2 :=
    (Canon.card_le_of_openFace_subset (T'.indep s.2) hsσ).trans (h2 σ hσ)
  obtain ⟨u, u', hs'⟩ : ∃ u u', ((s : Finset E) : Set E) ⊆ {u, u'} := by
    obtain ⟨u, hu⟩ := T'.nonempty_of_mem_faces s.2
    rcases ((s : Finset E).erase u).eq_empty_or_nonempty with he | ⟨u', hu'⟩
    · refine ⟨u, u, fun z hz ↦ .inl ?_⟩
      by_contra hzu
      exact Finset.notMem_empty z (he ▸ Finset.mem_erase.2 ⟨hzu, hz⟩)
    · refine ⟨u, u', fun z hz ↦ ?_⟩
      by_contra hz'
      rw [mem_insert_iff, mem_singleton_iff, not_or] at hz'
      have : ({u, u', z} : Finset E) ⊆ (s : Finset E) := by
        simp [Finset.insert_subset_iff, hu, Finset.mem_of_mem_erase hu', Finset.mem_coe.1 hz]
      have hc := (Finset.card_le_card this).trans hcard
      rw [Finset.card_insert_of_notMem (by
          simp [(Finset.ne_of_mem_erase hu').symm, Ne.symm hz'.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hz'.2]), Finset.card_singleton] at hc
      omega
  have hline : ∀ t ∈ {t ∈ Icc (0 : ℝ) 1 | F t = s}, ∃ a : ℝ,
      ![1, t, t * t, 0] = g u + a • (g u' - g u) := fun t ht ↦ by
    obtain ⟨x, hx, he⟩ := ht.2 ▸ hF t ht.1
    obtain ⟨a, -, rfl⟩ := (segment_eq_image' ℝ u u').subset
      (convexHull_pair (𝕜 := ℝ) u u' ▸ convexHull_mono hs' hx)
    refine ⟨a, he.symm.trans ((hg hx).trans ?_)⟩
    show (g : E →ᵃ[ℝ] Fin 4 → ℝ) (u + a • (u' - u)) = _
    rw [add_comm u, ← vadd_eq_add, AffineMap.map_vadd, map_smul, vadd_eq_add, add_comm,
      ← vsub_eq_sub u' u, AffineMap.linearMap_vsub]
    rfl
  obtain ⟨a₁, ha₁⟩ := hline t₁ h₁
  obtain ⟨a₂, ha₂⟩ := hline t₂ h₂
  obtain ⟨a₃, ha₃⟩ := hline t₃ h₃
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hn₂ hn₃
  rcases eq_of_mem_line ha₁ ha₂ ha₃ with h | h | h
  exacts [hn₂ h.symm, hn₃.1 h.symm, hn₃.2 h.symm]

variable {W : SimplicialComplex ℝ E} {c : Finset E → E} {hc : IsCentreMap W c} {s : Finset E}

omit [FiniteDimensional ℝ E] in
/-- Only the cells of faces of `r` contain the centre of `r`. -/
theorem subset_of_centre_mem_dualCell (hc : IsCentreMap W c) {r : Finset E} (hr : r ∈ W.faces)
    (h : c r ∈ dualCell W c s) : s ⊆ r := by
  obtain ⟨C, hC, hne, hCs, hm⟩ := mem_dualCell.1 h
  have hsing : ({c r} : Finset E) ∈ (derived W c hc).faces := singleton_mem_derived.2 ⟨r, hr, rfl⟩
  have := face_subset_of_mem hsing (mem_derived.2 ⟨C, hC, hne, rfl⟩)
    (openFace_singleton (c r) ▸ mem_singleton (c r)) hm
  obtain ⟨q, hq, he⟩ := Finset.mem_image.1 (Finset.singleton_subset_iff.1 this)
  exact hc.injOn (hC.1 q hq) hr he ▸ hCs q hq

/-- The cell dual to a face is carried onto a cube, its base into the boundary, and either the
base covers the boundary or the centre goes there. -/
theorem exists_cellChart (hW : W.IsCombinatorialManifoldWithBoundary 4) (hs : s ∈ W.faces)
    {k : ℕ} (hk : s.card + k = 4) :
    ∃ ψ : E → Fin (k + 1) → ℝ,
      IsPiecewiseAffineBijOn ψ (dualCell W c s) (closedBall 0 1) ∧
      MapsTo ψ (upperLink W c hc s).space (sphere 0 1) ∧
      (IsPiecewiseAffineBijOn ψ (upperLink W c hc s).space (sphere 0 1) ∨
        ψ (c s) ∈ sphere (0 : Fin (k + 1) → ℝ) 1) := by
  classical
  obtain ⟨q, hq⟩ := exists_bijOn_upperLink (c := c) (hc := hc) (s := s) hW.1
  have hlk := finite_link hW.1 s
  obtain ⟨R, hR, φ, hφ⟩ : ∃ R : Set (Fin (k + 1) → ℝ), (R = univ ∨ R = orthant (k + 1)) ∧
      ∃ φ, IsPiecewiseAffineBijOn φ (upperLink W c hc s).space (R ∩ sphere 0 1) := by
    rcases isCombinatorialSphere_or_ball_link_face (n := 3) hW hs hk with h | h
    · obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff hlk).1 h
      obtain ⟨p, hp⟩ := exists_bijOn_sphereModel k
      exact ⟨univ, .inl rfl, p ∘ f ∘ q, (univ_inter (sphere (0 : Fin (k + 1) → ℝ) 1)).symm ▸
        hp.comp (hf.comp hq)⟩
    · obtain ⟨f, hf⟩ := (isCombinatorialBall_iff hlk).1 h
      obtain ⟨p, hp⟩ := exists_bijOn_ballModel k
      exact ⟨orthant (k + 1), .inr rfl, p ∘ f ∘ q, hp.comp (hf.comp hq)⟩
  have hRs : ∀ y ∈ R, ∀ t : ℝ, 0 ≤ t → t • y ∈ R := by
    rcases hR with rfl | rfl
    exacts [fun _ _ _ _ ↦ trivial, fun y hy t ht i ↦ mul_nonneg ht (hy i)]
  have hne := inter_sphere_nonempty hR
  obtain ⟨y₀, hy₀, -⟩ := hφ.bijOn.surjOn hne.choose_spec
  obtain ⟨Φ, hΦ, hval⟩ := exists_bijOn_coneOver (finite_upperLink hW.1)
    (isRadialBase_upperLink hs) (isRadialBase_of_subset_sphere inter_subset_right) hφ
  rw [← dualCell_eq_coneOver hs ⟨y₀, hy₀⟩, coneOver_inter_sphere hRs hne] at hΦ
  have hbase : EqOn Φ φ (upperLink W c hc s).space := fun y hy ↦ by
    simpa using hval y hy 1 (by simp)
  have hapex : Φ (c s) = 0 := by simpa using hval y₀ hy₀ 0 (by simp)
  rcases hR with rfl | rfl
  · rw [univ_inter] at hΦ hφ
    exact ⟨Φ, hΦ, fun y hy ↦ hbase hy ▸ hφ.bijOn.mapsTo hy, .inl (hφ.congr hbase)⟩
  · let a : (Fin (k + 1) → ℝ) →ᴬ[ℝ] (Fin (k + 1) → ℝ) :=
      (2 : ℝ) • ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ _ 1
    have ha : ∀ p j, a p j = 2 * p j - 1 := fun p j ↦ by simp [a]
    have hab : BijOn a (orthant (k + 1) ∩ closedBall 0 1) (closedBall 0 1) := by
      refine ⟨fun p hp ↦ ?_, fun p _ p' _ he ↦ funext fun j ↦ ?_, fun p hp ↦ ?_⟩
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        have h1 : p j ≤ 1 := (le_abs_self _).trans
          ((norm_le_pi_norm p j).trans (mem_closedBall_zero_iff.1 hp.2))
        rw [Real.norm_eq_abs, ha, abs_le]
        constructor <;> linarith [hp.1 j]
      · have := congrFun he j
        rw [ha, ha] at this
        linarith
      · have h1 : ∀ j, |p j| ≤ 1 := fun j ↦
          (norm_le_pi_norm p j).trans (mem_closedBall_zero_iff.1 hp)
        refine ⟨fun j ↦ (p j + 1) / 2, ⟨fun j ↦ by linarith [(abs_le.1 (h1 j)).1], ?_⟩,
          funext fun j ↦ by rw [ha]; ring⟩
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        intro j
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(abs_le.1 (h1 j)).1, (abs_le.1 (h1 j)).2]
    have hψ : IsPiecewiseAffineBijOn (a ∘ Φ) (dualCell W c s) (closedBall 0 1) :=
      (IsPiecewiseAffineBijOn.of_affine a hab).comp hΦ
    have hone : ∀ p : Fin (k + 1) → ℝ, p ∈ closedBall 0 1 → ∀ i, |p i| = 1 →
        p ∈ sphere (0 : Fin (k + 1) → ℝ) 1 := fun p hp i hi ↦
      mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hp).antisymm
        (hi ▸ norm_le_pi_norm p i))
    refine ⟨a ∘ Φ, hψ, fun y hy ↦ ?_, .inr ?_⟩
    · obtain ⟨hy₁, hy₂⟩ := hφ.bijOn.mapsTo hy
      obtain ⟨i, hi⟩ := exists_abs_eq_one hy₂
      rw [abs_of_nonneg (hy₁ i)] at hi
      refine hone _ (hψ.bijOn.mapsTo (space_upperLink_subset hy)) i ?_
      rw [Function.comp_apply, hbase hy, ha, hi]
      norm_num
    · refine hone _ (hψ.bijOn.mapsTo (centre_mem_dualCell hs)) 0 ?_
      rw [Function.comp_apply, hapex, ha]
      norm_num

/-- The four-cell at a vertex is carried onto the cube with the cells of the edges to vertices of
a set spanning no tetrahedra inside the open top facet. -/
theorem exists_vertexCellChart (hW : W.IsCombinatorialManifoldWithBoundary 4) {V : Set E}
    (hV : ∀ r ∈ W.faces, ↑r ⊆ V → r.card ≤ 3) {v : E} (hv : {v} ∈ W.faces) (hvV : v ∈ V) :
    ∃ ψ : E → Fin 4 → ℝ, IsPiecewiseAffineBijOn ψ (dualCell W c {v}) (closedBall 0 1) ∧
      MapsTo ψ (upperLink W c hc {v}).space (sphere 0 1) ∧
      ∀ t ∈ W.faces, ↑t ⊆ V → ({v} : Finset E) ⊂ t →
        MapsTo ψ (dualCell W c t) {p | p 3 = 1 ∧ ∀ i, i ≠ 3 → |p i| < 1} := by
  classical
  obtain ⟨ψ, hψ, hψG, hcase⟩ := exists_cellChart (c := c) (hc := hc) (k := 3) hW hv (by simp)
  set N := ⋃ t ∈ {t : Finset E | t ∈ W.faces ∧ ↑t ⊆ V ∧ {v} ⊂ t}, dualCell W c t with hN
  have hNG : N ⊆ (upperLink W c hc {v}).space :=
    iUnion₂_subset fun t ht ↦ dualCell_subset_upperLink ht.2.2
  have hNc : IsCompact N := (hW.1.subset fun t ht ↦ ht.1).isCompact_biUnion fun t _ ↦
    GluingSpines.isCompact_of_isCompactPolyhedron (isCompactPolyhedron_dualCell hW.1)
  have hsub : N ⊆ dualCell W c {v} := hNG.trans space_upperLink_subset
  have hA : IsCompact (ψ '' N) :=
    hNc.image_of_continuousOn (hψ.isPiecewiseAffineOn.1.mono hsub)
  have hAs : ψ '' N ⊆ sphere 0 1 := (image_mono hNG).trans hψG.image_subset
  obtain ⟨y, hy, hyN, hys⟩ : ∃ y ∈ dualCell W c {v}, y ∉ N ∧
      ψ y ∈ sphere (0 : Fin 4 → ℝ) 1 := by
    rcases hcase with hG | hcv
    · by_cases hu : ∃ u, u ∉ V ∧ ({v, u} : Finset E) ∈ W.faces
      · obtain ⟨u, huV, hr⟩ := hu
        have hvu : ({v} : Finset E) ⊂ {v, u} := by
          have hne : v ≠ u := fun h ↦ huV (h ▸ hvV)
          exact Finset.ssubset_iff_of_subset (by simp) |>.2 ⟨u, by simp, by simp [hne.symm]⟩
        have hmem := dualCell_subset_upperLink (hc := hc) hvu (centre_mem_dualCell (c := c) hr)
        refine ⟨c {v, u}, space_upperLink_subset hmem, fun hN' ↦ ?_, hψG hmem⟩
        obtain ⟨t, ⟨-, htV, hvt⟩, hm⟩ := mem_iUnion₂.1 hN'
        obtain ⟨w, hwt, hwv⟩ := Finset.exists_of_ssubset hvt
        have := subset_of_centre_mem_dualCell hc hr hm hwt
        simp only [Finset.mem_singleton] at hwv
        simp only [Finset.mem_insert, hwv, Finset.mem_singleton, false_or] at this
        exact huV (this ▸ htV hwt)
      · push Not at hu
        obtain ⟨q, hq⟩ := exists_bijOn_upperLink (c := c) (hc := hc) (s := {v}) hW.1
        obtain ⟨p, hp, -⟩ := exists_symm_space (finite_upperLink hW.1) hq
        refine absurd (hG.comp hp) fun h ↦
          not_bijOn_sphere_of_card_le_two (finite_link hW.1 {v}) (fun r hr ↦ ?_) h
        have hrV : ↑({v} ∪ r) ⊆ V := fun u hur ↦ by
          by_contra huV
          exact hu u huV (W.down_closed hr.2.2
            (Finset.insert_subset (by simp) (Finset.singleton_subset_iff.2 hur))
            (Finset.insert_nonempty _ _))
        have := hV _ hr.2.2 hrV
        rw [Finset.card_union_of_disjoint hr.2.1, Finset.card_singleton] at this
        omega
    · refine ⟨c {v}, centre_mem_dualCell hv, fun hN' ↦ ?_, hcv⟩
      obtain ⟨t, ⟨-, -, hvt⟩, hm⟩ := mem_iUnion₂.1 hN'
      exact hvt.not_subset (subset_of_centre_mem_dualCell hc hv hm)
  obtain ⟨f, hf, hfs, hfA⟩ := exists_cube_move hA hAs hys
    fun ⟨y', hy', he⟩ ↦ hyN (hψ.bijOn.injOn (hsub hy') hy he ▸ hy')
  exact ⟨f ∘ ψ, hf.comp hψ, hfs.comp hψG, fun t ht htV hvt z hz ↦
    hfA (mem_image_of_mem ψ (mem_biUnion (show t ∈ {t : Finset E | t ∈ W.faces ∧ ↑t ⊆ V ∧ {v} ⊂ t}
      from ⟨ht, htV, hvt⟩) hz))⟩

end HandleCalculus
