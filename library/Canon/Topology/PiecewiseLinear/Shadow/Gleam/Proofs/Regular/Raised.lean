/-
A triangulated collar outside a manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Collar
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.HandleCalculus.Collapse.Staircase
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereNhd

/-!
# A collar outside a manifold

The boundary of a triangulated manifold is a union of faces.  Raised by a constant over it, the
manifold at height zero becomes a subcomplex inside a triangulated manifold, and the sets raised by
small constants are derived neighbourhoods of it.

## Main results

* `HandleCalculus.exists_face_subset_plBoundary`: the boundary is a union of faces.
* `HandleCalculus.exists_raised_complex`: the triangulated collar.
* `HandleCalculus.exists_derivedNhd_eq_raised`: the small collars.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {S : SimplicialComplex ℝ E} {m : ℕ}

/-- A boundary point of a triangulated manifold lies in a face which lies in the boundary. -/
theorem exists_face_subset_plBoundary {n : ℕ} [NeZero n] (hS : S.faces.Finite)
    (hM : IsPLManifoldSet n S.space) {x : E} (hx : x ∈ plBoundary n S.space) :
    ∃ t ∈ S.faces, x ∈ convexHull ℝ (t : Set E) ∧
      convexHull ℝ (t : Set E) ⊆ plBoundary n S.space := by
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace S hx.1
  obtain ⟨U, f, hf, hxU⟩ := hM x hx.1
  obtain ⟨t, ht, hst, hcard, hw⟩ := (mem_plBoundary_iff_exists_face hS hf hs hxs hxU).1 hx
  refine ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hst) (openFace_subset_convexHull s hxs),
    fun y hy ↦ ?_⟩
  obtain ⟨u, hut, hune, hyu⟩ := exists_mem_openFace hy
  obtain ⟨V, g, hg, hyV⟩ := hM y (S.convexHull_subset_space ht hy)
  exact (mem_plBoundary_iff_exists_face hS hg (S.down_closed ht hut hune) hyu hyV).2
    ⟨t, ht, hut, hcard, hw⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The inclusion at height zero. -/
theorem inl_injOn (A : Set E) : InjOn (LinearMap.inl ℝ E ℝ) A :=
  fun _ _ _ _ h ↦ (Prod.ext_iff.1 h).1

/-- The copy of a complex at height zero. -/
def atZero (S : SimplicialComplex ℝ E) : SimplicialComplex ℝ (E × ℝ) :=
  S.imageOfInjOn (LinearMap.inl ℝ E ℝ) (inl_injOn _)

omit [FiniteDimensional ℝ E] in
/-- The space of the copy at height zero. -/
theorem space_atZero : (atZero S).space = (fun x ↦ (x, (0 : ℝ))) '' S.space :=
  SimplicialComplex.space_imageOfInjOn ..

omit [FiniteDimensional ℝ E] in
/-- The faces of the copy at height zero. -/
theorem mem_atZero {r : Finset (E × ℝ)} :
    r ∈ (atZero S).faces ↔ ∃ s ∈ S.faces, s.image (fun x ↦ (x, (0 : ℝ))) = r := by
  classical
  rw [atZero, SimplicialComplex.mem_faces_imageOfInjOn]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [show (⇑(LinearMap.inl ℝ E ℝ)) = fun x ↦ (x, (0 : ℝ)) from rfl]

/-- Raised by a constant over its boundary, a triangulated manifold has a triangulation in which
the copy at height zero is a subcomplex and every other face lies over the boundary. -/
theorem exists_raised_complex (hS : S.IsCombinatorialManifoldWithBoundary (m + 1)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ T : SimplicialComplex ℝ (E × ℝ), T.faces.Finite ∧
      T.space = raised S.space ((plBoundary (m + 1) S.space).indicator fun _ ↦ ε) ∧
      (atZero S).faces ⊆ T.faces ∧
      ∀ r ∈ T.faces, r ∈ (atZero S).faces ∨
        ∀ p ∈ convexHull ℝ (r : Set (E × ℝ)), p.1 ∈ plBoundary (m + 1) S.space := by
  classical
  set A := plBoundary (m + 1) S.space
  have hM := isPLManifoldSet_space hS
  set H := atZero S
  have hH : H.faces.Finite := SimplicialComplex.finite_faces_imageOfInjOn _ _ _ hS.1
  let p : Finset (E × ℝ) → Prop := fun r ↦ ∀ q ∈ convexHull ℝ (r : Set (E × ℝ)), q.1 ∈ A
  let Kb := restrictFaces H p fun s t hts hs q hq ↦
    hs q (convexHull_mono (Finset.coe_subset.2 hts) hq)
  have hKb : Kb.faces ⊆ H.faces := fun r hr ↦ hr.1
  have hKbs : Kb.space = (fun x ↦ (x, (0 : ℝ))) '' A := by
    ext q
    constructor
    · intro hq
      obtain ⟨r, ⟨hr, hp⟩, hqr⟩ := mem_space_iff.1 hq
      have := H.convexHull_subset_space hr hqr
      rw [space_atZero] at this
      obtain ⟨x, -, rfl⟩ := this
      exact ⟨x, hp _ hqr, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, ht, hxt, htA⟩ := exists_face_subset_plBoundary hS.1 hM hx
      have himg : convexHull ℝ ((t.image fun y ↦ (y, (0 : ℝ))) : Set (E × ℝ)) =
          (fun y ↦ (y, (0 : ℝ))) '' convexHull ℝ (t : Set E) := by
        rw [Finset.coe_image]
        exact ((LinearMap.inl ℝ E ℝ).image_convexHull _).symm
      refine mem_space_iff.2 ⟨t.image fun y ↦ (y, (0 : ℝ)), ⟨mem_atZero.2 ⟨t, ht, rfl⟩, ?_⟩,
        himg ▸ mem_image_of_mem _ hxt⟩
      intro q hq
      rw [himg] at hq
      obtain ⟨y, hy, rfl⟩ := hq
      exact htA hy
  have haff : ∀ e : ℝ, ∀ c ∈ H.faces,
      ∃ g : E × ℝ →ᵃ[ℝ] ℝ, EqOn (fun _ ↦ e) g (convexHull ℝ (c : Set (E × ℝ))) :=
    fun e _ _ ↦ ⟨AffineMap.const ℝ (E × ℝ) e, fun _ _ ↦ rfl⟩
  obtain ⟨S', B, hS', -, hBs, hlo, -, hBcl, -, hred⟩ := exists_staircase H Kb hH hKb ((0 : E), (1 : ℝ))
    (fun _ ↦ 0) (fun _ ↦ ε) (haff 0) (haff ε) (fun _ _ ↦ hε) fun x hx x' hx' t he ↦ by
      rw [space_atZero] at hx hx'
      obtain ⟨y, -, rfl⟩ := hx
      obtain ⟨y', -, rfl⟩ := hx'
      simpa using congrArg Prod.snd he
  refine ⟨B, finite_of_reflTransGen hred hS', ?_, fun r hr ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hBs, hKbs, space_atZero]
    ext ⟨x, t⟩
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, s, ⟨hs0, hsε⟩, hcase, he⟩
      obtain ⟨rfl, rfl⟩ : x = y ∧ t = s := by simpa [Prod.ext_iff] using he
      rcases hcase with rfl | ⟨z, hz, hze⟩
      · exact ⟨hy, le_rfl, indicator_nonneg (fun _ _ ↦ hε) _⟩
      · obtain rfl : z = x := congrArg Prod.fst hze
        exact ⟨hy, hs0, by rw [indicator_of_mem hz]; exact hsε⟩
    · rintro ⟨hx, h0, hle⟩
      refine ⟨(x, 0), mem_image_of_mem _ hx, t, ⟨h0, ?_⟩, ?_, by simp⟩
      · exact hle.trans (indicator_le_self' (fun _ _ ↦ hε) x)
      · by_cases hxA : x ∈ A
        · exact .inr (mem_image_of_mem _ hxA)
        · rw [indicator_of_notMem hxA] at hle
          exact .inl (le_antisymm hle h0)
  · obtain ⟨u, hu, hue⟩ := hlo r hr
    rwa [show r = u from Finset.coe_injective (by rw [hue]; simp)]
  · rcases hBcl u hu with ⟨c, hc, hue⟩ | ⟨c, hc, hsub⟩
    · exact .inl (by rwa [show u = c from Finset.coe_injective (by rw [hue]; simp)])
    · refine .inr fun q hq ↦ ?_
      obtain ⟨x, hx, t, -, rfl⟩ := hsub hq
      simpa using hc.2 x hx

omit [DecidableEq E] in
/-- In a complex above height zero the sets below a small height are derived neighbourhoods of the
vertices at height zero. -/
theorem exists_derivedNhd_eq_raised {D : SimplicialComplex ℝ (E × ℝ)} [DecidableEq (E × ℝ)]
    (hD : D.faces.Finite) (hnn : ∀ p ∈ D.space, 0 ≤ p.2) :
    ∃ θ₀ > 0, ∀ θ, 0 < θ → θ ≤ θ₀ → ∃ e, IsCentreMap D e ∧
      derivedNhd D e {v | v.2 = 0} = {p ∈ D.space | p.2 ≤ θ} := by
  classical
  obtain ⟨e₀, he₀⟩ := GluingSpines.exists_isCentreMap D
  let H : Finset ℝ := insert 1 (((hD.toFinset.biUnion id).image Prod.snd).filter (0 < ·))
  have hH : 0 < H.min' (Finset.insert_nonempty _ _) := (Finset.lt_min'_iff _ _).2 fun b hb ↦ by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact one_pos
    · exact (Finset.mem_filter.1 hb).2
  refine ⟨H.min' (Finset.insert_nonempty _ _) / 2, half_pos hH, fun θ hθ hle ↦ ?_⟩
  have hvert : ∀ v, {v} ∈ D.faces → v.2 = 0 ∨ θ < v.2 := fun v hv ↦ by
    rcases (hnn v (D.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp)))).eq_or_lt with
      h | h
    · exact .inl h.symm
    · have := H.min'_le v.2 (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_image.2
        ⟨v, Finset.mem_biUnion.2 ⟨{v}, hD.mem_toFinset.2 hv, Finset.mem_singleton_self v⟩, rfl⟩, h⟩))
      exact .inr (by linarith)
  obtain ⟨e, he, hlev, -⟩ := exists_levelCentres he₀ (fun v ↦ -v.2) (-θ)
  have hval : ∀ p ∈ D.space, vertexMap D (fun v ↦ -v.2) p = -p.2 := fun p hp ↦ by
    obtain ⟨t, ht, hpt⟩ := mem_space_iff.1 hp
    rw [vertexMap_eq_affine ht hpt (P := fun v ↦ -v.2)
      (g := (-ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap) fun _ _ ↦ rfl]
    rfl
  refine ⟨e, he, ?_⟩
  have key := derivedNhd_eq_superlevel (P := fun v ↦ -v.2) (θ := -θ) he (fun v hv h ↦ by
    rcases hvert v hv with h' | h' <;> linarith) hlev
  rw [derivedNhd_congr (V := {v : E × ℝ | -θ < -v.2}) (V' := {v : E × ℝ | v.2 = 0}) fun v hv ↦ by
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> rcases hvert v hv with h' | h' <;> linarith] at key
  rw [key]
  ext p
  exact and_congr_right fun hp ↦ by rw [hval p hp, neg_le_neg_iff]

end HandleCalculus
