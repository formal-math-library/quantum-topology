/-
The boundary of a cube and of a corner of a cube as models of spheres and balls.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.SimplexModel

/-!
# Cubical models

The part of the boundary of the unit cube in a closed cone `R` with apex at the centre is carried
piecewise affinely from the space of any complex which meets each ray of `R` once.  So the boundary
of the cube is a sphere, and the part of it in the orthant is a ball.

## Main results

* `HandleCalculus.exists_bijOn_cone_inter_sphere`: the general form.
* `HandleCalculus.exists_bijOn_sphereModel`, `HandleCalculus.exists_bijOn_ballModel`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open StandardSimplex (verts affineIndependent_verts)

namespace HandleCalculus

/-- The closed orthant. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) :=
  {y | ∀ i, 0 ≤ y i}

/-- The difference of a signed coordinate and another one. -/
def coordinateSum (n : ℕ) (σ : Bool) (i j : Fin n) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) +
    (if σ then (1 : ℝ) else -1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).toContinuousAffineMap

/-- The value of a sum of coordinates. -/
theorem coordinateSum_apply {n : ℕ} (σ : Bool) (i j : Fin n) (x : Fin n → ℝ) :
    coordinateSum n σ i j x = x i + (if σ then (1 : ℝ) else -1) * x j := by
  cases σ <;> simp [coordinateSum]

/-- A complex that meets each ray of a closed convex cone once is carried onto the part of the
boundary of the cube in the cone, a point going to the ray of a point of its own open face. -/
theorem exists_bijOn_cone_inter_sphere_ray {n : ℕ} {R : Set (Fin n → ℝ)} (hRc : Convex ℝ R)
    (hR : ∀ y ∈ R, ∀ t : ℝ, 0 ≤ t → t • y ∈ R) {T : SimplicialComplex ℝ (Fin n → ℝ)}
    (hT : T.faces.Finite) (hTr : IsRadialBase 0 T.space) (hTR : T.space ⊆ R)
    (hout : ∀ y ∈ R, y ≠ 0 → ∃ t : ℝ, 0 < t ∧ t • y ∈ T.space) :
    ∃ q : (Fin n → ℝ) → Fin n → ℝ,
      IsPiecewiseAffineBijOn q T.space (R ∩ Metric.sphere 0 1) ∧
        ∀ s ∈ T.faces, ∀ x ∈ openFace s, ∃ x' ∈ openFace s, ∃ t : ℝ, 0 < t ∧ q x = t • x' := by
  classical
  let Φ : Finset ((Fin n → ℝ) →ᴬ[ℝ] ℝ) :=
    Finset.univ.image fun p : Bool × Fin n × Fin n ↦ coordinateSum n p.1 p.2.1 p.2.2
  obtain ⟨T', hT', hsub, hsign, -⟩ := exists_subdivision hT Φ (S := ∅) finite_empty
  suffices h : ∃ q : (Fin n → ℝ) → Fin n → ℝ,
      IsPiecewiseAffineBijOn q T'.space (R ∩ Metric.sphere 0 1) ∧
        ∀ s ∈ T'.faces, ∀ x ∈ openFace s,
          ∃ x' ∈ openFace s, ∃ t : ℝ, 0 < t ∧ q x - 0 = t • (x' - 0) by
    obtain ⟨q, hq, hray⟩ := h
    refine ⟨q, hsub.space_eq ▸ hq, fun s hs x hx ↦ ?_⟩
    obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace T'
      (hsub.space_eq.symm ▸ openFace_subset_space hs hx)
    obtain ⟨ρ, hρ, hrρ⟩ := hsub.exists_openFace_subset hr
    obtain rfl := face_eq_of_mem_openFace hρ hs (hrρ hxr) hx
    obtain ⟨x', hx', t, ht, hxt⟩ := hray r hr x hxr
    exact ⟨x', hrρ hx', t, ht, by simpa using hxt⟩
  refine exists_radial_bijOn_ray hT' (hsub.space_eq.symm ▸ hTr) ⟨fun h ↦ by simp at h, ?_⟩ ?_ ?_
  · intro b hb b' hb' t ht he
    simp only [sub_zero] at he
    have h1 := mem_sphere_zero_iff_norm.1 hb'.2
    rw [he, norm_smul, mem_sphere_zero_iff_norm.1 hb.2, mul_one,
      Real.norm_of_nonneg ht.le] at h1
    rw [he, h1, one_smul]
  · intro s hs
    obtain ⟨z, hz⟩ := openFace_nonempty (T'.nonempty_of_mem_faces hs)
    have hzT : z ∈ T.space := hsub.space_eq ▸ openFace_subset_space hs hz
    have hz0 : z ≠ 0 := fun h ↦ hTr.1 (h ▸ hzT)
    have : Nonempty (Fin n) := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hz0 (funext fun i ↦ isEmptyElim i)
    obtain ⟨i, hi⟩ := Finite.exists_max fun j ↦ |z j|
    -- the chosen coordinate with its sign dominates on the closed face
    let δ : ℝ := if 0 ≤ z i then 1 else -1
    have hδ : δ = 1 ∨ δ = -1 := by by_cases h : 0 ≤ z i <;> simp [δ, h]
    have hsq : δ * δ = 1 := by rcases hδ with h | h <;> norm_num [h]
    have hzi : δ * z i = |z i| := by
      by_cases h : 0 ≤ z i
      · simp [δ, h, abs_of_nonneg h]
      · simp [δ, h, abs_of_neg (not_le.1 h)]
    let H : Set (Fin n → ℝ) := {x | ∀ (σ : Bool) j, 0 ≤ δ * coordinateSum n σ i j x}
    have hHz : z ∈ H := fun σ j ↦ by
      rw [coordinateSum_apply, mul_add, hzi]
      have h1 : |δ * ((if σ then (1 : ℝ) else -1) * z j)| = |z j| := by
        rcases hδ with h | h <;> cases σ <;> simp [h]
      linarith [hi j, neg_abs_le (δ * ((if σ then (1 : ℝ) else -1) * z j))]
    have hHo : openFace s ⊆ H := fun x hx σ j ↦ by
      have hs' := hsign s hs (coordinateSum n σ i j)
        (Finset.mem_image.2 ⟨(σ, i, j), Finset.mem_univ _, rfl⟩) x hx z hz
      have h0 := hHz σ j
      rcases hδ with h | h <;> rw [h] at h0 ⊢
      · simp only [one_mul] at h0 ⊢
        by_contra hlt
        rw [sign_neg (not_le.1 hlt)] at hs'
        exact absurd (sign_eq_neg_one_iff.1 hs'.symm) h0.not_gt
      · simp only [neg_mul, one_mul, Left.nonneg_neg_iff] at h0 ⊢
        by_contra hlt
        rw [sign_pos (not_le.1 hlt)] at hs'
        exact absurd (sign_eq_one_iff.1 hs'.symm) h0.not_gt
    have hHc : IsClosed H := by
      simp only [H, ofPred_forall]
      exact isClosed_iInter fun σ ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (continuous_const.mul (coordinateSum n σ i j).continuous)
    have hHs : convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ H := fun x hx ↦ by
      have hseg : ∀ t ∈ Ioc (0 : ℝ) 1, x + t • (z - x) ∈ openFace s := fun t ht ↦ by
        obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hx
        obtain ⟨w', hw', hw₁', rfl⟩ := hz
        refine ⟨fun u ↦ (1 - t) * w u + t * w' u, fun u hu ↦ by
          nlinarith [hw u hu, hw' u hu, ht.1, ht.2], ?_, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw₁, hw₁']
          ring
        · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
          module
      have hcl : x ∈ closure ((fun t : ℝ ↦ x + t • (z - x)) '' Ioc 0 1) := by
        refine image_closure_subset_closure_image (by fun_prop) ⟨0, ?_, by simp⟩
        rw [closure_Ioc zero_ne_one]
        simp
      exact hHc.closure_subset
        (closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hHo (hseg t ht)) hcl)
    have hcmp : ∀ x ∈ H, ∀ j, |x j| ≤ δ * x i := fun x hx j ↦ by
      have h1 := hx true j
      have h2 := hx false j
      rw [coordinateSum_apply, mul_add] at h1 h2
      rw [abs_le]
      rcases hδ with h | h <;> rw [h] at h1 h2 ⊢ <;> constructor <;> simp at h1 h2 <;> linarith
    refine ⟨{y | y ∈ R ∧ δ * y i = 1 ∧ ∀ j, -1 ≤ y j ∧ y j ≤ 1}, fun y hy ↦ ⟨hy.1, ?_⟩, ?_,
      fun u hu ↦ ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦
        abs_le.2 (hy.2.2 j)) ?_
      have h1 : |δ * y i| = 1 := by rw [hy.2.1, abs_one]
      rw [abs_mul, show |δ| = 1 by rcases hδ with h | h <;> simp [h], one_mul] at h1
      exact h1.symm.le.trans (norm_le_pi_norm y i)
    · refine fun y hy y' hy' a b ha hb hab ↦ ⟨hRc hy.1 hy'.1 ha hb hab, ?_, fun j ↦ ⟨?_, ?_⟩⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination a * hy.2.1 + b * hy'.2.1 + hab
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [(hy.2.2 j).1, (hy'.2.2 j).1]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [(hy.2.2 j).2, (hy'.2.2 j).2]
    · have huT : u ∈ T.space := hsub.space_eq ▸
        T'.convexHull_subset_space hs (subset_convexHull ℝ _ hu)
      have hu0 : u ≠ 0 := fun h ↦ hTr.1 (h ▸ huT)
      have hpos : 0 < δ * u i := by
        by_contra! hle
        exact hu0 (funext fun j ↦ abs_nonpos_iff.1
          ((hcmp u (hHs (subset_convexHull ℝ _ hu)) j).trans hle))
      refine ⟨(δ * u i)⁻¹, inv_pos.2 hpos, ?_⟩
      rw [sub_zero, zero_add]
      refine ⟨hR u (hTR huT) _ (inv_nonneg.2 hpos.le), ?_, fun j ↦ ?_⟩
      · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, inv_mul_cancel₀ hpos.ne']
      · have h := hcmp u (hHs (subset_convexHull ℝ _ hu)) j
        rw [Pi.smul_apply, smul_eq_mul, ← abs_le, abs_mul, abs_of_pos (inv_pos.2 hpos),
          inv_mul_le_one₀ hpos]
        exact h
  · intro b hb
    have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
    obtain ⟨t, ht, htT⟩ := hout b hb.1 hb0
    exact ⟨t, ht, by rw [sub_zero, zero_add]; exact hsub.space_eq.symm ▸ htT⟩

/-- A complex that meets each ray of a closed convex cone once is carried onto the part of the
boundary of the cube in the cone. -/
theorem exists_bijOn_cone_inter_sphere {n : ℕ} {R : Set (Fin n → ℝ)} (hRc : Convex ℝ R)
    (hR : ∀ y ∈ R, ∀ t : ℝ, 0 ≤ t → t • y ∈ R) {T : SimplicialComplex ℝ (Fin n → ℝ)}
    (hT : T.faces.Finite) (hTr : IsRadialBase 0 T.space) (hTR : T.space ⊆ R)
    (hout : ∀ y ∈ R, y ≠ 0 → ∃ t : ℝ, 0 < t ∧ t • y ∈ T.space) :
    ∃ q : (Fin n → ℝ) → Fin n → ℝ,
      IsPiecewiseAffineBijOn q T.space (R ∩ Metric.sphere 0 1) :=
  let ⟨q, hq, _⟩ := exists_bijOn_cone_inter_sphere_ray hRc hR hT hTr hTR hout
  ⟨q, hq⟩

/-- The coordinate vectors and minus their sum. -/
def sphereVerts (n : ℕ) : Finset (Fin (n + 1) → ℝ) :=
  open scoped Classical in insert (-1) (verts n)

/-- These points are affinely independent and one more than the coordinates. -/
theorem sphereVerts_spec (n : ℕ) :
    AffineIndependent ℝ ((↑) : sphereVerts n → Fin (n + 1) → ℝ) ∧
      (sphereVerts n).card = n + 2 := by
  classical
  have hnot : (-1 : Fin (n + 1) → ℝ) ∉ verts n := fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    have := congrFun hi i
    simp at this
    linarith
  refine ⟨?_, by rw [sphereVerts, Finset.card_insert_of_notMem hnot, card_verts]⟩
  rw [affineIndependent_iff]
  intro u w hw hwz x hx
  let c : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ if h : z ∈ sphereVerts n then
    (if (⟨z, h⟩ : sphereVerts n) ∈ u then w ⟨z, h⟩ else 0) else 0
  have hc1 : ∑ z ∈ sphereVerts n, c z = 0 := by
    rw [← Finset.sum_coe_sort (sphereVerts n)]
    refine (Eq.trans ?_ hw)
    rw [← Finset.sum_subset (Finset.subset_univ u) fun i _ hi ↦ by simp [c, hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]
  have hc2 : ∑ z ∈ sphereVerts n, c z • z = 0 := by
    rw [← Finset.sum_coe_sort (sphereVerts n)]
    refine (Eq.trans ?_ hwz)
    rw [← Finset.sum_subset (Finset.subset_univ u) fun i _ hi ↦ by simp [c, hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [c, hi]
  rw [sphereVerts, Finset.sum_insert hnot, verts,
    Finset.sum_image (injective_single _).injOn] at hc1 hc2
  have hcoord : ∀ j, c (Pi.single j 1) = c (-1) := fun j ↦ by
    have := congrFun hc2 j
    simp [Finset.sum_apply, Pi.single_apply] at this
    linarith
  rw [Finset.sum_congr rfl fun j _ ↦ hcoord j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hc1
  have h0 : c (-1) = 0 := by
    have : ((n + 1 : ℕ) + 1 : ℝ) * c (-1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have hall : c x.1 = 0 := by
    rcases Finset.mem_insert.1 x.2 with h | h
    · rw [h, h0]
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      rw [← hj, hcoord, h0]
  simpa [c, x.2, hx] using hall

/-- The space of the proper faces of that simplex: the points `w - c` with `w` in the orthant,
`0 ≤ c`, total weight one and some weight zero. -/
theorem mem_space_sphereVerts {n : ℕ} {y : Fin (n + 1) → ℝ} :
    y ∈ (properFaceComplex (sphereVerts n) (sphereVerts_spec n).1).space ↔
      ∃ c : ℝ, 0 ≤ c ∧ (∀ i, 0 ≤ y i + c) ∧ (c = 0 ∨ ∃ i, y i + c = 0) ∧
        c + ∑ i, (y i + c) = 1 := by
  classical
  have hi := injective_single (n + 1)
  have hnot : (-1 : Fin (n + 1) → ℝ) ∉ verts n := fun h ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    have := congrFun hi i
    simp at this
    linarith
  have hsplit {M : Type} [AddCommMonoid M] (g : (Fin (n + 1) → ℝ) → M) :
      ∑ z ∈ sphereVerts n, g z = g (-1) + ∑ i, g (Pi.single i 1) := by
    rw [sphereVerts, Finset.sum_insert hnot, verts, Finset.sum_image hi.injOn]
  rw [mem_space_properFaceComplex]
  constructor
  · rintro ⟨v, hv, hy⟩
    obtain ⟨hnn, hzero, hsum, hrep⟩ := bary_spec
      (K := faceComplex (sphereVerts n) (sphereVerts_spec n).1)
      ⟨Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hy⟩), Finset.erase_subset v _⟩ hy
    set β := fun z ↦ bary (faceComplex (sphereVerts n) (sphereVerts_spec n).1) z y
    have hsum' : β (-1) + ∑ i, β (Pi.single i 1) = 1 := by
      refine Eq.trans ?_ hsum
      rw [Finset.sum_subset (Finset.erase_subset v _) fun z _ hz ↦ hzero z hz, hsplit]
    have hrep' : β (-1) • (-1 : Fin (n + 1) → ℝ) + ∑ i, β (Pi.single i 1) • Pi.single i 1 = y := by
      conv_rhs => rw [← hrep, Finset.sum_subset (Finset.erase_subset v _) fun z _ hz ↦ by
        rw [hzero z hz, zero_smul]]
      rw [hsplit]
    have hc : ∀ j, y j + β (-1) = β (Pi.single j 1) := fun j ↦ by
      have h := congrFun hrep' j
      simp [Finset.sum_apply, Pi.single_apply] at h
      linarith
    refine ⟨β (-1), hnn _, fun j ↦ (hc j).symm ▸ hnn _, ?_, ?_⟩
    · rcases Finset.mem_insert.1 hv with h | h
      · exact .inl (hzero _ (h ▸ Finset.notMem_erase v _))
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact .inr ⟨j, (hc j).trans (hj ▸ hzero v (Finset.notMem_erase v _))⟩
    · simpa [hc] using hsum'
  · rintro ⟨c, hc, hy, hz, hsum⟩
    let w : (Fin (n + 1) → ℝ) → ℝ := fun z ↦
      if z = -1 then c else ∑ i, if z = Pi.single i 1 then y i + c else 0
    have hw1 : w (-1) = c := if_pos rfl
    have hwi : ∀ i, w (Pi.single i 1) = y i + c := fun i ↦ by
      have hne : (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) ≠ -1 := fun h ↦ hnot (by
        rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp [w, hne, hi.eq_iff]
    obtain ⟨v, hv, hwv⟩ : ∃ v ∈ sphereVerts n, w v = 0 := by
      rcases hz with h | ⟨i, h⟩
      · exact ⟨-1, Finset.mem_insert_self _ _, hw1.trans h⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          (hwi i).trans h⟩
    have hsum' : ∑ z ∈ (sphereVerts n).erase v, w z = 1 := by
      rw [Finset.sum_erase _ hwv, hsplit, hw1]
      simp only [hwi]
      exact hsum
    refine ⟨v, hv, Finset.mem_convexHull'.2 ⟨w, fun z hz ↦ ?_, hsum', ?_⟩⟩
    · rcases Finset.mem_insert.1 (Finset.mem_of_mem_erase hz) with h | h
      · rw [h, hw1]; exact hc
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
        rw [hwi]; exact hy i
    · rw [Finset.sum_erase (f := fun u ↦ w u • u) _ (by simp [hwv]), hsplit, hw1]
      ext j
      simp [hwi, Finset.sum_apply, Pi.single_apply]

/-- The boundary of a simplex is carried onto the boundary of the cube. -/
theorem exists_bijOn_sphereModel (n : ℕ) : ∃ q : (Fin (n + 2) → ℝ) → Fin (n + 1) → ℝ,
    IsPiecewiseAffineBijOn q
      (properFaceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))).space
      (Metric.sphere 0 1) := by
  classical
  obtain ⟨f, -, hf⟩ := exists_bijOn_faceComplex
    (s := verts (n + 1)) (hs := affineIndependent_verts (n + 1)) (t := sphereVerts n)
    (ht := (sphereVerts_spec n).1) ((card_verts _).trans (sphereVerts_spec n).2.symm)
  suffices h : ∃ q, IsPiecewiseAffineBijOn q
      (properFaceComplex (sphereVerts n) (sphereVerts_spec n).1).space
      (univ ∩ Metric.sphere (0 : Fin (n + 1) → ℝ) 1) by
    obtain ⟨q, hq⟩ := h
    exact ⟨q ∘ f, univ_inter (Metric.sphere (0 : Fin (n + 1) → ℝ) 1) ▸ hq.comp hf⟩
  refine exists_bijOn_cone_inter_sphere convex_univ (fun _ _ _ _ ↦ trivial)
    (finite_properFaceComplex (hs := (sphereVerts_spec n).1)) ?_ (subset_univ _) ?_
  · refine ⟨fun h ↦ ?_, fun b hb b' hb' t ht he ↦ ?_⟩
    · obtain ⟨c, hc, -, hz, hsum⟩ := mem_space_sphereVerts.1 h
      rcases hz with hz | ⟨i, hz⟩
      · simp [hz] at hsum
      · simp at hz
        simp [hz] at hsum
    · simp only [sub_zero] at he
      obtain ⟨c, hc, hy, hz, hsum⟩ := mem_space_sphereVerts.1 hb
      obtain ⟨d, hd, hy', hz', hsum'⟩ := mem_space_sphereVerts.1 hb'
      simp only [he, Pi.smul_apply, smul_eq_mul] at hy' hz' hsum'
      have hdc : d = t * c := by
        refine le_antisymm ?_ ?_
        · rcases hz' with h | ⟨i, h⟩
          · rw [h]; positivity
          · nlinarith [hy i]
        · rcases hz with h | ⟨i, h⟩
          · rw [h, mul_zero]; exact hd
          · nlinarith [hy' i]
      rw [hdc, ← mul_one (∑ i, _), mul_one,
        Finset.sum_congr rfl fun i _ ↦ (mul_add t (b i) c).symm, ← Finset.mul_sum, ← mul_add,
        hsum, mul_one] at hsum'
      rw [he, hsum', one_smul]
  · intro y _ hy
    let c := max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ -y i)
    have hci : ∀ i, 0 ≤ y i + c := fun i ↦ by
      have h := Finset.le_sup' (fun i ↦ -y i) (Finset.mem_univ i)
      linarith [h.trans (le_max_right 0 _)]
    have hz : c = 0 ∨ ∃ i, y i + c = 0 := by
      rcases max_choice 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ -y i) with h | h
      · exact .inl h
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ -y i
        exact .inr ⟨i, by simp only [c, h, hi]; ring⟩
    have hS : 0 < c + ∑ i, (y i + c) := by
      have hc0 : 0 ≤ c := le_max_left _ _
      by_contra! hle
      have hs : ∑ i, (y i + c) = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hci i)
      refine hy (funext fun i ↦ ?_)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hci i).1 hs i (Finset.mem_univ i)
      rw [Pi.zero_apply]
      linarith
    set t := (c + ∑ i, (y i + c))⁻¹ with ht
    refine ⟨t, inv_pos.2 hS, mem_space_sphereVerts.2 ⟨t * c, by positivity, fun i ↦ ?_, ?_, ?_⟩⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← mul_add]
      exact mul_nonneg (inv_nonneg.2 hS.le) (hci i)
    · exact hz.imp (fun h ↦ by rw [h, mul_zero]) fun ⟨i, h⟩ ↦
        ⟨i, by rw [Pi.smul_apply, smul_eq_mul, ← mul_add, h, mul_zero]⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS.ne'

/-- The orthant is convex. -/
theorem convex_orthant (n : ℕ) : Convex ℝ (orthant n) := fun x hx y hy a b ha hb _ i ↦ by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- A simplex is carried onto the part of the boundary of the cube in the orthant. -/
theorem exists_bijOn_ballModel (n : ℕ) : ∃ q : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ,
    IsPiecewiseAffineBijOn q (faceComplex (verts n) (affineIndependent_verts n)).space
      (orthant (n + 1) ∩ Metric.sphere 0 1) := by
  classical
  have hsp : (faceComplex (verts n) (affineIndependent_verts n)).space =
      {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} := by
    rw [space_faceComplex, verts, Finset.coe_image, Finset.coe_univ, image_univ]
    refine Eq.trans ?_ (convexHull_basis_eq_stdSimplex ℝ (Fin (n + 1)))
    congr 1
    ext x
    simp [Pi.single_apply, funext_iff, eq_comm]
  refine exists_bijOn_cone_inter_sphere (convex_orthant _)
    (fun y hy t ht i ↦ mul_nonneg ht (hy i)) finite_faceComplex ?_ ?_ ?_
  · rw [hsp]
    refine ⟨fun h ↦ by simpa using h.2, fun b hb b' hb' t ht he ↦ ?_⟩
    simp only [sub_zero] at he
    have h1 := hb'.2
    simp only [he, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hb.2, mul_one] at h1
    rw [he, h1, one_smul]
  · rw [hsp]
    exact fun y hy ↦ hy.1
  · intro y hy hy0
    have hS : 0 < ∑ i, y i := by
      by_contra! hle
      exact hy0 (funext fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hy i).1
        (le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hy i)) i (Finset.mem_univ i))
    refine ⟨(∑ i, y i)⁻¹, inv_pos.2 hS, hsp.symm ▸ ⟨fun i ↦ ?_, ?_⟩⟩
    · exact mul_nonneg (inv_nonneg.2 hS.le) (hy i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS.ne'

end HandleCalculus
