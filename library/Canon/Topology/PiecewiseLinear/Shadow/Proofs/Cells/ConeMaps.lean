/-
Maps of cones with radial bases and of complexes with the same scheme.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.CubeModels
import Canon.Other.Proofs.Lemmas.Manifold.PL.ConeExtension

/-!
# Maps of cones

A piecewise-affine bijection of radial bases extends to their cones, linearly along the segments.
The star of a vertex is the cone over its link, and a cube with centre at the apex of a cone of
`ℝⁿ` is, within the cone, the cone over a part of its boundary.

## Main results

* `HandleCalculus.isPiecewiseAffineBijOn_vertexMap`: an isomorphism of complexes.
* `HandleCalculus.exists_bijOn_coneOver`: the extension to the cones.
* `HandleCalculus.space_starComplex_eq_coneOver`, `HandleCalculus.coneOver_inter_sphere`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] [DecidableEq F]

/-- A map of vertices which carries the faces one to one onto those of another complex gives a
piecewise-affine bijection. -/
theorem isPiecewiseAffineBijOn_vertexMap {A : SimplicialComplex ℝ E} {B : SimplicialComplex ℝ F}
    (hA : A.faces.Finite) {P : E → F} (hP : InjOn P A.vertices)
    (himg : B.faces = Finset.image P '' A.faces) :
    IsPiecewiseAffineBijOn (vertexMap A P) A.space B.space := by
  classical
  have hvert : ∀ s ∈ A.faces, (s : Set E) ⊆ A.vertices := fun s hs v hv ↦
    A.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have key : ∀ s ∈ A.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      vertexMap A P x ∈ convexHull ℝ ((s.image P : Finset F) : Set F) ∧
        ∀ v ∈ s, bary B (P v) (vertexMap A P x) = bary A v x := fun s hs x hx ↦ by
    obtain ⟨hnn, -, hsum, -⟩ := bary_spec hs hx
    have hi : InjOn P s := hP.mono (hvert s hs)
    have hsB : s.image P ∈ B.faces := himg.symm ▸ mem_image_of_mem _ hs
    let w : F → ℝ := fun z ↦ ∑ v ∈ s, if P v = z then bary A v x else 0
    have hw : ∀ v ∈ s, w (P v) = bary A v x := fun v hv ↦
      (Finset.sum_eq_single v (fun u hu hne ↦ if_neg fun h ↦ hne (hi hu hv h))
        fun h ↦ absurd hv h).trans (if_pos rfl)
    have hwn : ∀ z ∈ s.image P, 0 ≤ w z := fun z _ ↦
      Finset.sum_nonneg fun v _ ↦ by split_ifs <;> simp [hnn v]
    have hw1 : ∑ z ∈ s.image P, w z = 1 := by
      rw [Finset.sum_image hi, ← hsum]
      exact Finset.sum_congr rfl hw
    have hval : vertexMap A P x = ∑ z ∈ s.image P, w z • z := by
      rw [vertexMap_eq_sum hs hx, Finset.sum_image hi]
      exact Finset.sum_congr rfl fun v hv ↦ by rw [hw v hv]
    refine ⟨Finset.mem_convexHull'.2 ⟨w, hwn, hw1, hval.symm⟩, fun v hv ↦ ?_⟩
    rw [hval, bary_eq hsB hwn hw1, if_pos (Finset.mem_image_of_mem P hv), hw v hv]
  refine ⟨isPiecewiseAffineOn_vertexMap hA P, fun x hx ↦ ?_, fun x hx y hy he ↦ ?_,
    fun z hz ↦ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact B.convexHull_subset_space (himg.symm ▸ mem_image_of_mem _ hs) (key s hs x hxs).1
  · obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
    obtain ⟨hyB, hyb⟩ := key t ht y hyt
    obtain ⟨hxB, hxb⟩ := key s hs x hxs
    obtain ⟨-, hx0, -, hxe⟩ := bary_spec hs hxs
    obtain ⟨-, hy0, -, hye⟩ := bary_spec ht hyt
    have hB0 : ∀ r ∈ A.faces, vertexMap A P x ∈ convexHull ℝ ((r.image P : Finset F) : Set F) →
        ∀ v ∈ A.vertices, v ∉ r → bary B (P v) (vertexMap A P x) = 0 := fun r hr hmem v hv hvr ↦
      (bary_spec (himg.symm ▸ mem_image_of_mem _ hr) hmem).2.1 _ fun h ↦ by
        obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 h
        exact hvr (hP (hvert r hr hu) hv hue ▸ hu)
    have heq : ∀ v ∈ s ∪ t, bary A v x = bary A v y := fun v hv ↦ by
      by_cases hvs : v ∈ s <;> by_cases hvt : v ∈ t
      · rw [← hxb v hvs, ← hyb v hvt, he]
      · rw [← hxb v hvs, hy0 v hvt, hB0 t ht (he ▸ hyB) v (hvert s hs hvs) hvt]
      · rw [← hyb v hvt, hx0 v hvs, ← he, hB0 s hs hxB v (hvert t ht hvt) hvs]
      · exact absurd hv (by simp [hvs, hvt])
    rw [← hxe, ← hye,
      Finset.sum_subset (s₁ := s) Finset.subset_union_left fun v _ h ↦ by
        rw [hx0 v h, zero_smul],
      Finset.sum_subset (s₁ := t) Finset.subset_union_right fun v _ h ↦ by
        rw [hy0 v h, zero_smul]]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [heq v hv]
  · obtain ⟨r, hr, hzr⟩ := mem_space_iff.1 hz
    obtain ⟨s, hs, rfl⟩ := himg.subset hr
    obtain ⟨g, hg⟩ := exists_affine_interpolation (A.indep hs) P
    have h : z ∈ g '' convexHull ℝ (s : Set E) := by
      refine (((g : E →ᵃ[ℝ] F).image_convexHull _).trans ?_).symm.subset hzr
      rw [Finset.coe_image]
      exact congrArg _ (image_congr fun v hv ↦ hg v hv)
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, A.convexHull_subset_space hs hx, vertexMap_eq_affine hs hx hg⟩

omit [DecidableEq F]

omit [FiniteDimensional ℝ E] in
/-- The apex is affinely independent of the simplices of a radial base. -/
theorem affineIndependent_insert_of_isRadialBase [DecidableEq E] {T : SimplicialComplex ℝ E}
    {v : E} (hv : IsRadialBase v T.space) {s : Finset E} (hs : s ∈ T.faces) :
    AffineIndependent ℝ ((↑) : ↥(insert v s : Finset E) → E) := by
  have hne := T.nonempty_of_mem_faces hs
  have hvs : v ∉ affineSpan ℝ (s : Set E) := fun h ↦ by
    obtain ⟨u, w, hu, hw, hwv⟩ := eq_affineCombination_of_mem_affineSpan_image
      (k := ℝ) (p := id) (s := (s : Set E)) (by simpa using h)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hwv
    let b : E → ℝ := fun z ↦ if z ∈ u then w z else 0
    have hus : u ⊆ s := Finset.coe_subset.1 hu
    have hb1 : ∑ z ∈ s, b z = 1 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hus, hw]
    have hbv : ∑ z ∈ s, b z • z = v := by
      simp only [b, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hus]
      simpa using hwv.symm
    have hn : (0 : ℝ) < s.card := Nat.cast_pos.2 hne.card_pos
    set x := ∑ z ∈ s, (s.card : ℝ)⁻¹ • z with hx
    set D := ∑ z ∈ s, |b z| with hD
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun z _ ↦ abs_nonneg _
    set ε := (s.card : ℝ)⁻¹ / (D + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hxs : x ∈ convexHull ℝ (s : Set E) := Finset.mem_convexHull'.2
      ⟨fun _ ↦ _, fun _ _ ↦ by positivity, by simp [hn.ne'], rfl⟩
    have hx's : v + (1 + ε) • (x - v) ∈ convexHull ℝ (s : Set E) := by
      refine Finset.mem_convexHull'.2 ⟨fun z ↦ (1 + ε) * (s.card : ℝ)⁻¹ - ε * b z,
        fun z hz ↦ ?_, ?_, ?_⟩
      · have h1 : ε * b z ≤ ε * D := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
          (Finset.single_le_sum (f := fun z ↦ |b z|) (fun z _ ↦ abs_nonneg _) hz)) hε0.le
        have h2 : ε * D ≤ (s.card : ℝ)⁻¹ := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : 0 ≤ ε * (s.card : ℝ)⁻¹ := by positivity
        linarith [h1.trans h2]
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb1]
        simp [hn.ne']
      · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hx, hbv]
        module
    have he := hv.2 x (T.convexHull_subset_space hs hxs) _ (T.convexHull_subset_space hs hx's)
      (1 + ε) (by positivity) (by simp)
    have : ε • (x - v) = 0 := by
      rw [add_smul, one_smul, ← add_assoc, add_sub_cancel, add_eq_left] at he
      exact he
    exact hv.1 (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hε0.ne') ▸
      T.convexHull_subset_space hs hxs)
  have hvs' : v ∉ s := fun h ↦ hvs (subset_affineSpan ℝ _ h)
  have hind := T.indep hs
  let i : (insert v s : Finset E) := ⟨v, Finset.mem_insert_self v s⟩
  let f : {z : (insert v s : Finset E) // z ≠ i} ↪ s :=
    ⟨fun z ↦ ⟨z.1.1, (Finset.mem_insert.1 z.1.2).resolve_left fun h ↦ z.2 (Subtype.ext h)⟩,
      fun z z' h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val (p := (· ∈ s))) h))⟩
  refine AffineIndependent.affineIndependent_of_notMem_span (i := i)
    (hind.comp_embedding f) fun h ↦ hvs ?_
  refine affineSpan_mono ℝ ?_ h
  rintro _ ⟨z, hz, rfl⟩
  exact (Finset.mem_insert.1 z.2).resolve_left fun he ↦ hz (Subtype.ext he)

omit [FiniteDimensional ℝ E] in
/-- A point off the apex of a cone over a radial base is on one segment only, at one place. -/
theorem eq_of_radial_eq {p : E} {S : Set E} (hp : IsRadialBase p S) : ∀ y ∈ S, ∀ z ∈ S,
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
    p + s • (y - p) = p + t • (z - p) → y = z ∧ s = t := by
  intro y hy z hz s hs t ht he
  rw [add_right_inj] at he
  have hzy : z = y := hp.2 y hy z hz (s / t) (div_pos hs.1 ht.1) (by
    rw [div_eq_inv_mul, mul_smul, he, inv_smul_smul₀ ht.1.ne'])
  subst hzy
  refine ⟨rfl, ?_⟩
  by_contra hst
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at he
  exact hp.1 (sub_eq_zero.1 (he.resolve_left hst) ▸ hy)

/-- A bijection of radial bases extends to their cones, linearly along the segments. -/
theorem exists_bijOn_coneOver {T : SimplicialComplex ℝ E} (hT : T.faces.Finite) {v : E}
    (hv : IsRadialBase v T.space) {B : Set F} {a : F} (ha : IsRadialBase a B) {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ T.space B) :
    ∃ Φ : E → F, IsPiecewiseAffineBijOn Φ (coneOver v T.space) (coneOver a B) ∧
      ∀ y ∈ T.space, ∀ t ∈ Icc (0 : ℝ) 1, Φ (v + t • (y - v)) = a + t • (φ y - a) := by
  classical
  choose ℓ hℓ using fun s : T.faces ↦ exists_affine_interpolation
    (affineIndependent_insert_of_isRadialBase hv s.2) fun z ↦ if z = v then (0 : ℝ) else 1
  have := hT.to_subtype
  have hℓ1 : ∀ (s : T.faces), ∀ y ∈ convexHull ℝ ((s : Finset E) : Set E), ℓ s y = 1 :=
    fun s y hy ↦ by
      obtain ⟨w, -, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
      rw [affine_sum_smul (ℓ s) hw1, ← hw1]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzv : z ≠ v := fun h ↦ hv.1 (h ▸
        T.convexHull_subset_space s.2 (subset_convexHull ℝ _ hz))
      rw [hℓ s z (Finset.mem_insert_of_mem hz), if_neg hzv, smul_eq_mul, mul_one]
  have hc : IsCompact T.space := hT.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨Φ, hΦ, hval⟩ := exists_isPiecewiseAffineOn_coneOver hc hφ.isPiecewiseAffineOn v a
    (finite_range ℓ) (fun y hy ↦ by
      obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
      exact ⟨_, mem_range_self ⟨s, hs⟩, (hℓ ⟨s, hs⟩ v (Finset.mem_insert_self _ _)).trans
        (if_pos rfl), hℓ1 ⟨s, hs⟩ y hys⟩) (eq_of_radial_eq hv)
  refine ⟨Φ, ⟨hΦ, ?_, ?_, ?_⟩, hval⟩
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    exact hval y hy t ht ▸ add_smul_mem_coneOver (hφ.bijOn.mapsTo hy) ht
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ _ ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩ he
    have he' : a + t • (φ y - a) = a + u • (φ z - a) :=
      (hval y hy t ht).symm.trans (he.trans (hval z hz u hu))
    have hzero : ∀ {b : E} {r : ℝ}, b ∈ T.space → a + r • (φ b - a) = a → r = 0 := fun hb h ↦ by
      rw [add_eq_left, smul_eq_zero, sub_eq_zero] at h
      exact h.resolve_right fun h ↦ ha.1 (h ▸ hφ.bijOn.mapsTo hb)
    dsimp only at *
    rcases ht.1.eq_or_lt with rfl | ht0
    · obtain rfl : u = 0 := hzero hz (by simpa using he'.symm)
      simp
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact absurd (hzero hy (by simpa using he')) ht0.ne'
    obtain ⟨h1, rfl⟩ := eq_of_radial_eq ha _ (hφ.bijOn.mapsTo hy) _ (hφ.bijOn.mapsTo hz) t ⟨ht0, ht.2⟩ u
      ⟨hu0, hu.2⟩ he'
    rw [hφ.bijOn.injOn hy hz h1]
  · rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hφ.bijOn.surjOn hb
    exact ⟨_, add_smul_mem_coneOver hy ht, hval y hy t ht⟩

omit [FiniteDimensional ℝ E] in
/-- The star of a vertex is the cone over the link. -/
theorem space_starComplex_eq_coneOver [DecidableEq E] {K : SimplicialComplex ℝ E} {v : E}
    (hne : (K.link {v}).space.Nonempty) :
    (starComplex K v).space = coneOver v (K.link {v}).space := by
  rw [GluingSpines.space_link_eq_baseSet] at hne ⊢
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · rcases (bary_le_one (v := v) (starComplex_space_subset hx)).eq_or_lt with h1 | h1
    · obtain ⟨b, hb⟩ := hne
      rw [eq_of_bary_eq_one (starComplex_space_subset hx) h1]
      simpa using add_smul_mem_coneOver (v := v) hb (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    · have hb := exists_base_of_bary hx h1
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
      have h0 : 0 ≤ bary K v x := (bary_spec hs.1 hxs).1 v
      have h := add_smul_mem_coneOver (v := v) hb (t := 1 - bary K v x)
        ⟨by linarith, by linarith⟩
      rwa [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (sub_pos.2 h1).ne', one_smul,
        add_sub_cancel] at h
  · rintro _ ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩
    exact (add_smul_mem_starComplex hb ht).1

omit [FiniteDimensional ℝ E] in
/-- A part of the unit sphere is a radial base about the origin. -/
theorem isRadialBase_of_subset_sphere {B : Set E} (hB : B ⊆ Metric.sphere 0 1) :
    IsRadialBase 0 B := by
  refine ⟨fun h ↦ by simpa using hB h, fun b hb b' hb' t ht he ↦ ?_⟩
  simp only [sub_zero] at he
  have h1 := mem_sphere_zero_iff_norm.1 (hB hb')
  rw [he, norm_smul, mem_sphere_zero_iff_norm.1 (hB hb), mul_one,
    Real.norm_of_nonneg ht.le] at h1
  rw [he, h1, one_smul]

/-- In a cone, the cube is the cone over its part of the boundary. -/
theorem coneOver_inter_sphere {n : ℕ} {R : Set (Fin n → ℝ)}
    (hR : ∀ y ∈ R, ∀ t : ℝ, 0 ≤ t → t • y ∈ R) (hne : (R ∩ Metric.sphere 0 1).Nonempty) :
    coneOver 0 (R ∩ Metric.sphere 0 1) = R ∩ Metric.closedBall 0 1 := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨⟨b, t⟩, ⟨⟨hbR, hb⟩, ht⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hb
    simp only [sub_zero, zero_add]
    exact ⟨hR b hbR t ht.1, mem_closedBall_zero_iff.2 (by
      rw [norm_smul, hb, mul_one, Real.norm_of_nonneg ht.1]; exact ht.2)⟩
  · rcases eq_or_ne y 0 with rfl | hy0
    · obtain ⟨b, hb⟩ := hne
      simpa using add_smul_mem_coneOver (v := (0 : Fin n → ℝ)) hb
        (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    · have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hb : ‖y‖⁻¹ • y ∈ R ∩ Metric.sphere 0 1 :=
        ⟨hR y hy.1 _ (inv_nonneg.2 hpos.le), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩
      have h := add_smul_mem_coneOver (v := (0 : Fin n → ℝ)) hb (t := ‖y‖)
        ⟨hpos.le, mem_closedBall_zero_iff.1 hy.2⟩
      rwa [sub_zero, zero_add, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h

end HandleCalculus
