import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Approximation
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Topology.ThreeManifold.Moise.Proofs.LocallyFiniteSubdivision
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Triangulations from piecewise affine partitions of unity

A locally finite family of finite complexes mapped onto a set, with a partition of unity of
compact supports which separates the points of the set and is piecewise affine on every complex,
maps the set onto a union of finitely many simplices over each face of the nerve of the partition.
The nerve is subdivided so that this union is a subcomplex, which triangulates the set.

## Main definitions

* `Canon.nerveComplex`: the nerve of a family of functions on a set, spanned by unit vectors.

## Main results

* `Canon.exists_triangulation_of_weights`
-/

noncomputable section

open Set Filter Function Geometry
open scoped Topology ENNReal

namespace Canon

/-- An affine function of one weak sign on a simplex has at every point the sign, or zero, that
it has at an inner point. -/
theorem sign_eq_of_weakSign_openFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Finset E} {y : E} (hy : y ∈ openFace σ) {ℓ : E →ᵃ[ℝ] ℝ}
    (h : (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨ (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0))
    {z : E} (hz : z ∈ convexHull ℝ (σ : Set E)) :
    SignType.sign (ℓ z) = 0 ∨ SignType.sign (ℓ z) = SignType.sign (ℓ y) := by
  have hyσ := openFace_subset_convexHull σ hy
  rcases lt_trichotomy (ℓ y) 0 with hy0 | hy0 | hy0
  · rcases (h.resolve_left fun h => (h y hyσ).not_gt hy0) z hz |>.lt_or_eq with hz0 | hz0
    · exact .inr (by rw [sign_neg hz0, sign_neg hy0])
    · exact .inl (by rw [hz0, sign_zero])
  · obtain ⟨c, hc, hc₁, rfl⟩ := hy
    rw [Geometry.SimplicialComplex.affineMap_apply_sum_smul ℓ σ c hc₁] at hy0
    have hzero : ∀ v ∈ σ, ℓ v = 0 := fun v hv => by
      have hterm : c v * ℓ v = 0 := by
        rcases h with h | h
        · exact (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
            mul_nonneg (hc u hu).le (h u (subset_convexHull ℝ _ hu))).1 hy0 v hv
        · exact (Finset.sum_eq_zero_iff_of_nonpos fun u hu =>
            mul_nonpos_of_nonneg_of_nonpos (hc u hu).le (h u (subset_convexHull ℝ _ hu))).1 hy0 v hv
      exact (mul_eq_zero.1 hterm).resolve_left (hc v hv).ne'
    obtain ⟨d, -, hd₁, rfl⟩ := Finset.mem_convexHull'.1 hz
    refine .inl ?_
    rw [Geometry.SimplicialComplex.affineMap_apply_sum_smul ℓ σ d hd₁,
      Finset.sum_eq_zero fun v hv => by simp [hzero v hv], sign_zero]
  · rcases (h.resolve_right fun h => (h y hyσ).not_gt hy0) z hz |>.lt_or_eq with hz0 | hz0
    · exact .inr (by rw [sign_pos hz0, sign_pos hy0])
    · exact .inl (by rw [← hz0, sign_zero])

variable {ι : Type}

namespace WeightNerve

/-- The bounded families of reals, the space in which nerves are spanned. -/
abbrev NerveSpace (ι : Type) : Type :=
  lp (fun _ : ι => ℝ) ∞

open Classical in
/-- The unit vector of an index. -/
def unitVector (i : ι) : NerveSpace ι :=
  lp.single ∞ i (1 : ℝ)

/-- The coordinate at an index. -/
def nerveCoord (i : ι) : NerveSpace ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => (f : ι → ℝ) i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun f => by
      rw [one_mul]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero f i

/-- The coordinates of a combination of unit vectors are the coefficients. -/
theorem nerveCoord_sum (S : Finset ι) (c : ι → ℝ) (i : ι) [Decidable (i ∈ S)] :
    nerveCoord i (∑ j ∈ S, c j • unitVector j) = if i ∈ S then c i else 0 := by
  classical
  simp only [map_sum, map_smul, smul_eq_mul]
  have h : ∀ j, nerveCoord i (unitVector j) = if i = j then 1 else 0 := fun j => by
    change (lp.single ∞ j (1 : ℝ) : ι → ℝ) i = _
    rw [lp.single_apply, Pi.single_apply]
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs <;> rfl

/-- Different indices have different unit vectors. -/
theorem injective_unitVector : Injective (unitVector : ι → NerveSpace ι) := by
  classical
  intro i j h
  by_contra hne
  have h' := congrArg (nerveCoord i) h
  have hi := nerveCoord_sum {i} (fun _ => 1) i
  have hj := nerveCoord_sum {j} (fun _ => 1) i
  simp only [Finset.sum_singleton, one_smul, Finset.mem_singleton, if_true, if_neg hne] at hi hj
  rw [hi, hj] at h'
  exact one_ne_zero h'

variable {X : Type*} (D : Set X) (w : ι → X → ℝ)

/-- A point of the hull of unit vectors is the combination of them by its coordinates. -/
theorem eq_sum_nerveCoord [DecidableEq (NerveSpace ι)] {S : Finset ι} {y : NerveSpace ι}
    (hy : y ∈ convexHull ℝ ((S.image unitVector : Finset (NerveSpace ι)) : Set (NerveSpace ι))) :
    (∀ i, 0 ≤ nerveCoord i y) ∧ (∀ i, i ∉ S → nerveCoord i y = 0) ∧
      ∑ i ∈ S, nerveCoord i y = 1 ∧ ∑ i ∈ S, nerveCoord i y • unitVector i = y := by
  classical
  obtain ⟨c, hc, hc₁, rfl⟩ := Finset.mem_convexHull'.1 hy
  rw [Finset.sum_image injective_unitVector.injOn] at hc₁
  simp only [Finset.sum_image injective_unitVector.injOn]
  have h := fun i => nerveCoord_sum S (fun j => c (unitVector j)) i
  refine ⟨fun i => ?_, fun i hi => by rw [h, if_neg hi],
    (Finset.sum_congr rfl fun i hi => by rw [h, if_pos hi]).trans hc₁,
    Finset.sum_congr rfl fun i hi => by rw [h, if_pos hi]⟩
  rw [h]
  split_ifs with hi
  · exact hc _ (Finset.mem_image_of_mem _ hi)
  · exact le_rfl

open Classical in
/-- The nerve of a family of functions on a set: the finite sets of indices whose functions are
non-zero at one point of the set, each index standing for its unit vector. -/
def nerveComplex : SimplicialComplex ℝ (NerveSpace ι) where
  faces := {s | ∃ S : Finset ι, S.Nonempty ∧ S.image unitVector = s ∧
    ∃ x ∈ D, ∀ i ∈ S, w i x ≠ 0}
  isRelLowerSet_faces := by
    rintro _ ⟨S, hS, rfl, x, hx, hne⟩
    refine ⟨hS.image _, fun u hu hune =>
      ⟨S.filter (unitVector · ∈ u), ?_, ?_, x, hx, fun i hi => hne i (Finset.mem_filter.1 hi).1⟩⟩
    · obtain ⟨v, hv⟩ := hune
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hu hv)
      exact ⟨i, Finset.mem_filter.2 ⟨hi, hv⟩⟩
    · ext v
      simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨i, ⟨_, hi⟩, hiv⟩ => hiv ▸ hi, fun hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hu hv)
      exact ⟨i, ⟨hi, hv⟩, rfl⟩
  indep := by
    rintro _ ⟨S, -, rfl, -⟩
    refine affineIndependent_iff.2 fun t c hc₀ hcsum v hv => ?_
    obtain ⟨i, -, hiv⟩ := Finset.mem_image.1 v.2
    have h := congrArg (nerveCoord i) hcsum
    simp only [map_sum, map_smul, map_zero] at h
    rw [Finset.sum_eq_single v] at h
    · have hone := nerveCoord_sum {i} (fun _ => 1) i
      simp only [Finset.sum_singleton, one_smul, Finset.mem_singleton, if_true, hiv] at hone
      simpa [hone] using h
    · intro u _ huv
      obtain ⟨j, -, hju⟩ := Finset.mem_image.1 u.2
      have hij : i ≠ j := fun h => huv (Subtype.ext (by rw [← hju, ← h, hiv]))
      have hzero := nerveCoord_sum {j} (fun _ => 1) i
      simp only [Finset.sum_singleton, one_smul, Finset.mem_singleton, hju, if_neg hij] at hzero
      simp [hzero]
    · exact fun h => absurd hv h
  inter_subset_convexHull := by
    rintro _ _ ⟨S, -, rfl, -⟩ ⟨T, -, rfl, -⟩ y ⟨hyS, hyT⟩
    obtain ⟨h0, -, h1, hy⟩ := eq_sum_nerveCoord hyS
    obtain ⟨-, hout, -, -⟩ := eq_sum_nerveCoord hyT
    rw [← Finset.coe_inter, ← Finset.image_inter _ _ injective_unitVector, ← hy,
      ← Finset.sum_subset Finset.inter_subset_left fun i hi hi' => by
        rw [hout i fun h => hi' (Finset.mem_inter.2 ⟨hi, h⟩), zero_smul]]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) ?_ fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
    rwa [Finset.sum_subset Finset.inter_subset_left fun i hi hi' =>
      hout i fun h => hi' (Finset.mem_inter.2 ⟨hi, h⟩)]

/-- The point with the values of the functions as coordinates. -/
def nerveMap (x : X) : NerveSpace ι :=
  ∑ᶠ i, w i x • unitVector i

variable {D w} [TopologicalSpace X]

omit [TopologicalSpace X] in
/-- Over a finite set of indices containing those of the functions which are non-zero at the
point, the point of the nerve is the sum. -/
theorem nerveMap_eq_sum {x : X} {S : Finset ι} (hS : ∀ i, w i x ≠ 0 → i ∈ S) :
    nerveMap w x = ∑ i ∈ S, w i x • unitVector i :=
  finsum_eq_sum_of_support_subset _ fun i hi => hS i fun h => hi (by simp [h])

/-- The coordinates of a point of the nerve are the values of the functions. -/
theorem nerveCoord_nerveMap (hfin : LocallyFinite fun i => support (w i)) (x : X) (i : ι) :
    nerveCoord i (nerveMap w x) = w i x := by
  classical
  rw [nerveMap_eq_sum (S := (hfin.point_finite x).toFinset) fun j hj => by simpa using hj,
    nerveCoord_sum]
  split_ifs with h
  · rfl
  · simpa [eq_comm] using h

/-- A point goes to a point of the nerve. -/
theorem nerveMap_mem_space (hfin : LocallyFinite fun i => support (w i)) {x : X} (hx : x ∈ D)
    (h0 : ∀ i, 0 ≤ w i x) (h1 : ∑ᶠ i, w i x = 1) :
    nerveMap w x ∈ (nerveComplex D w).space := by
  classical
  set S := (hfin.point_finite x).toFinset
  have hS : ∀ i, w i x ≠ 0 → i ∈ S := fun i hi => by simpa [S] using hi
  have hsum : ∑ i ∈ S, w i x = 1 := by
    rw [← h1, finsum_eq_sum_of_support_subset _ fun i hi => hS i hi]
  refine SimplicialComplex.mem_space_iff.2 ⟨S.image unitVector, ⟨S,
    Finset.nonempty_of_sum_ne_zero (hsum ▸ one_ne_zero), rfl, x, hx,
    fun i hi => by simpa [S] using hi⟩, ?_⟩
  rw [nerveMap_eq_sum hS]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) hsum fun i hi =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))

end WeightNerve

open WeightNerve

variable {X : Type*} {D : Set X} {w : ι → X → ℝ} [TopologicalSpace X] [T2Space X] {κ : Type}
  {m : κ → ℕ}

/-- A locally finite family of finite complexes of dimension at most three mapped onto a set, with
a partition of unity of compact supports on the set which separates its points and is piecewise
affine on each complex, gives a triangulation of the set by a countable, locally finite complex of
dimension at most three. -/
theorem exists_triangulation_of_weights [Countable ι]
    (P : ∀ j, SimplicialComplex ℝ (Fin (m j) → ℝ)) (h : ∀ j, (Fin (m j) → ℝ) → X)
    (hP : ∀ j, (P j).faces.Finite) (hcard : ∀ j, ∀ t ∈ (P j).faces, t.card ≤ 4)
    (hh : ∀ j, ContinuousOn (h j) (P j).space)
    (hPfin : LocallyFinite fun j => h j '' (P j).space) (hcov : ⋃ j, h j '' (P j).space = D)
    (hw : ∀ i, Continuous (w i)) (hfin : LocallyFinite fun i => support (w i))
    (hsupp : ∀ i, IsCompact (closure (support (w i))))
    (h0 : ∀ i, ∀ x ∈ D, 0 ≤ w i x) (h1 : ∀ x ∈ D, ∑ᶠ i, w i x = 1)
    (hinj : InjOn (fun x i => w i x) D)
    (hPA : ∀ j i, IsPiecewiseAffineOn (w i ∘ h j) (P j).space) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (K : SimplicialComplex ℝ E),
      K.faces.Countable ∧ K.IsStarFinite ∧ (∀ s ∈ K.faces, s.card ≤ 4) ∧
        Nonempty (K.Polyhedron ≃ₜ D) := by
  classical
  set Φ := nerveMap w
  have hcoord := nerveCoord_nerveMap hfin
  have hPhic : Continuous Φ :=
    continuous_finsum (fun i => (hw i).smul continuous_const)
      (hfin.subset fun i x hx h => hx (by simp [h]))
  have hcpt : ∀ j, IsCompact (h j '' (P j).space) := fun j =>
    (by
      rw [SimplicialComplex.space]
      exact (hP j).isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ) :
      IsCompact (P j).space).image_of_continuousOn (hh j)
  have hhD : ∀ j, h j '' (P j).space ⊆ D := fun j =>
    (subset_iUnion (fun j => h j '' (P j).space) j).trans hcov.subset
  -- the finitely many indices over each piece and pieces over each index
  have hidx : ∀ j, {i | (support (w i) ∩ h j '' (P j).space).Nonempty}.Finite := fun j =>
    hfin.finite_nonempty_inter_compact (hcpt j)
  have hpc : ∀ i, {j | (h j '' (P j).space ∩ closure (support (w i))).Nonempty}.Finite := fun i =>
    hPfin.finite_nonempty_inter_compact (hsupp i)
  -- the nerve
  set N := nerveComplex D w
  have hNstar : N.IsStarFinite := by
    rintro v ⟨S, -, hSv, -⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hSv.symm ▸ Finset.mem_singleton_self v)
    refine ((hfin.finite_nonempty_inter_compact (hsupp i)).toFinset.image
      unitVector).powerset.finite_toSet.subset ?_
    rintro _ ⟨⟨T, -, rfl, x, -, hne⟩, hiT⟩
    obtain ⟨i', hi', hii⟩ := Finset.mem_image.1 hiT
    obtain rfl := injective_unitVector hii
    refine Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.image_subset_image fun k hk => ?_))
    exact (Finite.mem_toFinset _).2
      (show (support (w k) ∩ closure (support (w i'))).Nonempty from
        ⟨x, hne k hk, subset_closure (hne i' hi')⟩)
  have hNcount : N.faces.Countable :=
    (countable_range fun S : Finset ι => S.image unitVector).mono
      fun s hs => by
        obtain ⟨S, -, hS, -⟩ := hs
        exact ⟨S, hS⟩
  -- the image of each piece is made of finitely many simplices
  have hsimp : ∀ j, ∃ G : Finset (Finset (NerveSpace ι)), (∀ v ∈ G, v.card ≤ 4) ∧
      Φ '' (h j '' (P j).space) = ⋃ v ∈ G, convexHull ℝ (v : Set (NerveSpace ι)) := by
    intro j
    set S := (hidx j).toFinset
    let J : (S → ℝ) →L[ℝ] NerveSpace ι := ∑ i : S, (ContinuousLinearMap.proj i).smulRight
      (unitVector (i : ι))
    let f : (Fin (m j) → ℝ) → S → ℝ := fun z i => w i (h j z)
    have hJ : ∀ z ∈ (P j).space, J (f z) = Φ (h j z) := fun z hz => by
      rw [show Φ (h j z) = ∑ i ∈ S, w i (h j z) • unitVector i from nerveMap_eq_sum fun i hi =>
        (Finite.mem_toFinset _).2 ⟨h j z, hi, mem_image_of_mem _ hz⟩, ← Finset.sum_coe_sort S]
      simp [J, f]
    obtain ⟨K', hK', hsub, haff⟩ := exists_isSubdivision_eqOn_vertexMap (hP j)
      (f := f) (isPiecewiseAffineOn_pi fun i => hPA j i)
    have himg : ∀ u ∈ K'.faces, Φ '' (h j '' convexHull ℝ (u : Set (Fin (m j) → ℝ))) =
        convexHull ℝ ((u.image fun z => J (f z) : Finset (NerveSpace ι)) : Set (NerveSpace ι)) := by
      intro u hu
      obtain ⟨a, ha⟩ := exists_affine_interpolation (K'.indep hu) f
      have heq : EqOn (fun z => J (f z)) (J.toContinuousAffineMap.comp a)
          (convexHull ℝ (u : Set (Fin (m j) → ℝ))) := fun z hz => by
        simp only [ContinuousAffineMap.comp_apply]
        rw [← haff (hsub.space_eq ▸ K'.convexHull_subset_space hu hz), vertexMap_eq_affine hu hz ha]
        rfl
      rw [image_image, image_congr fun z hz => (hJ z (hsub.space_eq ▸
        K'.convexHull_subset_space hu hz)).symm, heq.image_eq, Finset.coe_image,
        image_congr fun v hv => heq (subset_convexHull ℝ _ hv)]
      exact ((J.toContinuousAffineMap.comp a : (Fin (m j) → ℝ) →ᴬ[ℝ] NerveSpace ι) :
        (Fin (m j) → ℝ) →ᵃ[ℝ] NerveSpace ι).image_convexHull _
    have hcard' : ∀ u ∈ K'.faces, u.card ≤ 4 := fun u hu => by
      obtain ⟨t, ht, hut⟩ := hsub.exists_face u hu
      exact ((K'.indep hu).card_le_card_of_subset_affineSpan
        ((hut.trans (convexHull_subset_affineSpan _)))).trans (hcard j t ht)
    refine ⟨hK'.toFinset.image fun u => u.image fun z => J (f z), fun v hv => ?_, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.card_image_le.trans (hcard' u (hK'.mem_toFinset.1 hu))
    · rw [← hsub.space_eq, SimplicialComplex.space, image_iUnion₂, image_iUnion₂,
        Finset.set_biUnion_finset_image]
      simp only [Finite.mem_toFinset]
      exact iUnion₂_congr himg
  choose G hG4 hGimg using hsimp
  -- the simplices of the image which meet a face of the nerve
  have hGs : ∀ s ∈ N.faces, {v : Finset (NerveSpace ι) | ∃ j, v ∈ G j ∧
      (convexHull ℝ (v : Set (NerveSpace ι)) ∩
        convexHull ℝ (s : Set (NerveSpace ι))).Nonempty}.Finite := by
    rintro _ ⟨S, -, rfl, -⟩
    refine ((S.finite_toSet.biUnion fun i _ => hpc i).biUnion fun j _ => (G j).finite_toSet).subset
      ?_
    rintro v ⟨j, hv, y, hyv, hyS⟩
    obtain ⟨x, hx, rfl⟩ : y ∈ Φ '' (h j '' (P j).space) := hGimg j ▸ mem_biUnion hv hyv
    obtain ⟨-, -, hsum, -⟩ := eq_sum_nerveCoord hyS
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    rw [hcoord] at hne
    refine mem_biUnion (x := j) (mem_biUnion (Finset.mem_coe.2 hi) ?_) hv
    exact ⟨x, hx, subset_closure hne⟩
  have hcut : ∀ s ∈ N.faces, ∃ H : Set (NerveSpace ι →ᵃ[ℝ] ℝ), H.Finite ∧
      ∀ σ : Finset (NerveSpace ι),
        convexHull ℝ (σ : Set (NerveSpace ι)) ⊆ convexHull ℝ (s : Set (NerveSpace ι)) →
        (∀ ℓ ∈ H, (∀ z ∈ convexHull ℝ (σ : Set (NerveSpace ι)), 0 ≤ ℓ z) ∨
          (∀ z ∈ convexHull ℝ (σ : Set (NerveSpace ι)), ℓ z ≤ 0)) →
        ∀ j, ∀ v ∈ G j, ∀ y ∈ openFace σ, y ∈ convexHull ℝ (v : Set (NerveSpace ι)) →
          convexHull ℝ (σ : Set (NerveSpace ι)) ⊆ convexHull ℝ (v : Set (NerveSpace ι)) := by
    intro s hs
    -- a finite set of indices which carries the face and the simplices meeting it
    set V : Set (Finset (NerveSpace ι)) := insert s {v | ∃ j, v ∈ G j ∧
      (convexHull ℝ (v : Set (NerveSpace ι)) ∩ convexHull ℝ (s : Set (NerveSpace ι))).Nonempty}
    have hV : V.Finite := (hGs s hs).insert _
    have hsuppfin : ∀ v ∈ V, ∀ p ∈ v, ∃ S : Finset ι,
        ∑ i ∈ S, nerveCoord i p • unitVector i = p ∧ ∀ i, i ∉ S → nerveCoord i p = 0 := by
      rintro v (rfl | ⟨j, hv, -⟩) p hp
      · obtain ⟨S, -, rfl, -⟩ := hs
        obtain ⟨-, hout, -, hp'⟩ := eq_sum_nerveCoord (subset_convexHull ℝ _ hp)
        exact ⟨S, hp', hout⟩
      · obtain ⟨x, hx, rfl⟩ : p ∈ Φ '' (h j '' (P j).space) :=
          hGimg j ▸ mem_biUnion hv (subset_convexHull ℝ _ hp)
        have hS : ∀ i, w i x ≠ 0 → i ∈ (hidx j).toFinset := fun i hi =>
          (Finite.mem_toFinset _).2 ⟨x, hi, hx⟩
        refine ⟨_, ?_, fun i hi => (hcoord x i).trans (by_contra fun h => hi (hS i h))⟩
        exact (Finset.sum_congr rfl fun i _ => congrArg (· • unitVector i) (hcoord x i)).trans
          (nerveMap_eq_sum hS).symm
    choose! Sp hSp hSp' using hsuppfin
    let U : Finset ι := hV.toFinset.biUnion fun v => v.biUnion fun p => Sp v p
    let R : NerveSpace ι →L[ℝ] (U → ℝ) := ContinuousLinearMap.pi fun i => nerveCoord (i : ι)
    -- on the span of these simplices the coordinates in `U` determine the point
    let back : (U → ℝ) →L[ℝ] NerveSpace ι := ∑ i : U, (ContinuousLinearMap.proj i).smulRight
      (unitVector (i : ι))
    have hback : ∀ v ∈ V, ∀ p ∈ convexHull ℝ (v : Set (NerveSpace ι)), back (R p) = p := by
      intro v hv
      refine fun p hp => convexHull_min (fun q hq => ?_)
        (LinearMap.eqLocus ((back.comp R : NerveSpace ι →L[ℝ] NerveSpace ι) :
          NerveSpace ι →ₗ[ℝ] NerveSpace ι) LinearMap.id).convex hp
      have hsub : Sp v q ⊆ U := fun i hi => Finset.mem_biUnion.2
        ⟨v, hV.mem_toFinset.2 hv, Finset.mem_biUnion.2 ⟨q, hq, hi⟩⟩
      change back (R q) = q
      conv_rhs => rw [← hSp v hv q hq]
      rw [Finset.sum_subset hsub fun i _ hi => by rw [hSp' v hv q hq i hi, zero_smul],
        ← Finset.sum_coe_sort U]
      simp [back, R]
    obtain ⟨W, hW⟩ := exists_isSignClosed_convexHull (hV.image fun v => v.image R)
    refine ⟨(fun ℓ : (U → ℝ) →ᴬ[ℝ] ℝ => ((ℓ.comp R.toContinuousAffineMap :
        NerveSpace ι →ᴬ[ℝ] ℝ) : NerveSpace ι →ᵃ[ℝ] ℝ)) '' W,
      W.finite_toSet.image _, fun σ hσs hsign j v hv y hy hyv z hz => ?_⟩
    have hys := hσs (openFace_subset_convexHull σ hy)
    have hvV : v ∈ V := .inr ⟨j, hv, y, hyv, hys⟩
    have hR : ∀ p ∈ convexHull ℝ (v : Set (NerveSpace ι)),
        R p ∈ convexHull ℝ ((v.image R : Finset (U → ℝ)) : Set (U → ℝ)) := fun p hp => by
      rw [Finset.coe_image]
      exact ((R : NerveSpace ι →ₗ[ℝ] (U → ℝ)).image_convexHull _).subset (mem_image_of_mem _ hp)
    have hRz : R z ∈ convexHull ℝ ((v.image R : Finset (U → ℝ)) : Set (U → ℝ)) := by
      refine hW _ ⟨v, hvV, rfl⟩ (R y) (hR y hyv) (R z) fun ⟨ℓ, hℓ⟩ => ?_
      exact sign_eq_of_weakSign_openFace (ℓ := ((ℓ.comp R.toContinuousAffineMap :
        NerveSpace ι →ᴬ[ℝ] ℝ) : NerveSpace ι →ᵃ[ℝ] ℝ)) hy (hsign _ ⟨ℓ, hℓ, rfl⟩) hz
    rw [Finset.coe_image] at hRz
    obtain ⟨p, hp, hpz⟩ :=
      ((R : NerveSpace ι →ₗ[ℝ] (U → ℝ)).image_convexHull (v : Set (NerveSpace ι))).superset hRz
    have hzs := hback s (mem_insert _ _) z (hσs hz)
    rwa [← hzs, ← show R p = R z from hpz, hback v hvV p hp]
  choose! H hH hHcut using hcut
  obtain ⟨T, hTs, hT, hTsign⟩ :=
    Geometry.SimplicialComplex.exists_subdivision_sign_locallyFinite N hNstar hNcount H hH
  set Y := Φ '' D
  have hYG : ∀ y, y ∈ Y ↔ ∃ j, ∃ v ∈ G j, y ∈ convexHull ℝ (v : Set (NerveSpace ι)) := fun y => by
    simp only [Y, ← hcov, image_iUnion, mem_iUnion, hGimg, exists_prop]
  -- a face with an inner point in the image lies in one of its simplices
  have hfull : ∀ σ ∈ T.faces, ∀ y ∈ openFace σ, y ∈ Y → ∃ j, ∃ v ∈ G j,
      convexHull ℝ (σ : Set (NerveSpace ι)) ⊆ convexHull ℝ (v : Set (NerveSpace ι)) := by
    intro σ hσ y hy hyY
    obtain ⟨s, hs, hσs⟩ := hT.2.1 σ hσ
    obtain ⟨j, v, hv, hyv⟩ := (hYG y).1 hyY
    exact ⟨j, v, hv, hHcut s hs σ hσs (fun ℓ hℓ => hTsign σ hσ s hs hσs ℓ hℓ) j v hv y hy hyv⟩
  let K : SimplicialComplex ℝ (NerveSpace ι) :=
    { faces := {σ ∈ T.faces | convexHull ℝ (σ : Set (NerveSpace ι)) ⊆ Y}
      isRelLowerSet_faces := fun σ hσ => ⟨T.nonempty_of_mem_faces hσ.1, fun u hu hne =>
        ⟨T.down_closed hσ.1 hu hne, (convexHull_mono (Finset.coe_subset.2 hu)).trans hσ.2⟩⟩
      indep := fun hσ => T.indep hσ.1
      inter_subset_convexHull := fun hσ hτ => T.inter_subset_convexHull hσ.1 hτ.1 }
  have hKY : K.space = Y := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨σ, hσ, hyσ⟩ := SimplicialComplex.mem_space_iff.1 hy
      exact hσ.2 hyσ
    · obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace T
        (hT.1.symm ▸ nerveMap_mem_space hfin hx (fun i => h0 i x hx) (h1 x hx))
      obtain ⟨j, v, hv, hσv⟩ := hfull σ hσ _ hxσ (mem_image_of_mem Φ hx)
      exact SimplicialComplex.mem_space_iff.2 ⟨σ, ⟨hσ, fun z hz => (hYG z).2 ⟨j, v, hv, hσv hz⟩⟩,
        openFace_subset_convexHull σ hxσ⟩
  have hKs : K.IsStarFinite := fun v hv => (hTs v hv.1).subset fun σ hσ => ⟨hσ.1.1, hσ.2⟩
  refine ⟨NerveSpace ι, inferInstance, inferInstance, K, ?_, hKs, fun σ hσ => ?_, ?_⟩
  · refine (hNcount.biUnion fun s hs => (hT.2.2 s hs).countable).mono fun σ hσ => ?_
    obtain ⟨s, hs, hσs⟩ := hT.2.1 σ hσ.1
    exact mem_biUnion hs ⟨hσ.1, hσs⟩
  · obtain ⟨y, hy⟩ := openFace_nonempty (T.nonempty_of_mem_faces hσ.1)
    obtain ⟨j, v, hv, hσv⟩ := hfull σ hσ.1 y hy (hσ.2 (openFace_subset_convexHull σ hy))
    exact ((T.indep hσ.1).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans (hσv.trans (convexHull_subset_affineSpan _)))).trans
        (hG4 j v hv)
  -- the homeomorphism
  have hΦinj : InjOn Φ D := fun x hx y hy hxy => hinj hx hy (funext fun i => by
    show w i x = w i y
    rw [← hcoord x i, ← hcoord y i]
    exact congrArg (nerveCoord i) hxy)
  let f : D → K.Polyhedron := fun x => ⟨Φ x, hKY.symm ▸ mem_image_of_mem Φ x.2⟩
  have hfb : Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (hΦinj x.2 y.2 (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := (hKY ▸ y.2 : y.1 ∈ Y)
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hfc : Continuous f := by
    refine (hPfin.preimage_continuous
      continuous_subtype_val).continuous (iUnion_eq_univ_iff.2 fun x => ?_) (fun j => ?_)
      fun j => ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm.subset x.2)
      exact ⟨j, hj⟩
    · exact (hcpt j).isClosed.preimage continuous_subtype_val
    -- a piece meets finitely many faces
    set A : Set (Finset (NerveSpace ι)) :=
      {σ ∈ K.faces | (convexHull ℝ (σ : Set (NerveSpace ι)) ∩ Φ '' (h j '' (P j).space)).Nonempty}
    have hA : A.Finite := by
      have hstar : ∀ i, {s ∈ N.faces | unitVector i ∈ s}.Finite := fun i => by
        by_cases hi : ({unitVector i} : Finset (NerveSpace ι)) ∈ N.faces
        · exact hNstar _ hi
        · exact finite_empty.subset fun s hs => hi (N.down_closed hs.1
            (Finset.singleton_subset_iff.2 hs.2) (Finset.singleton_nonempty _))
      refine (((hidx j).biUnion fun i _ => hstar i).biUnion fun s hs => hT.2.2 s ?_).subset
        ?_
      · obtain ⟨i, -, hs⟩ := mem_iUnion₂.1 hs
        exact hs.1
      rintro σ ⟨hσ, y, hyσ, x, hx, rfl⟩
      obtain ⟨s, hs, hσs⟩ := hT.2.1 σ hσ.1
      obtain ⟨S, -, rfl, -⟩ := id hs
      obtain ⟨-, -, hsum, -⟩ := eq_sum_nerveCoord (hσs hyσ)
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
      rw [hcoord] at hne
      exact mem_biUnion (mem_biUnion (x := i) ⟨x, hne, hx⟩ ⟨hs, Finset.mem_image_of_mem _ hi⟩)
        ⟨hσ.1, hσs⟩
    have := hA.to_subtype
    set Q : A → Set D := fun σ => {x : D | (x : X) ∈ h j '' (P j).space ∧
      Φ x ∈ convexHull ℝ ((σ : Finset (NerveSpace ι)) : Set (NerveSpace ι))}
    have hQc : ∀ σ, IsClosed (Q σ) := fun σ =>
      ((hcpt j).isClosed.preimage continuous_subtype_val).inter
        ((σ.1.finite_toSet.isClosed_convexHull ℝ).preimage (hPhic.comp continuous_subtype_val))
    refine ((locallyFinite_of_finite Q).continuousOn_iUnion hQc fun σ => ?_).mono fun x hx => ?_
    · rw [continuousOn_iff_continuous_domRestrict]
      let g : Q σ → convexHull ℝ ((σ : Finset (NerveSpace ι)) : Set (NerveSpace ι)) := fun x =>
        ⟨Φ x.1, x.2.2⟩
      have hg : Continuous g := ((hPhic.comp continuous_subtype_val).comp
        continuous_subtype_val).subtype_mk _
      let ιf : convexHull ℝ ((σ : Finset (NerveSpace ι)) : Set (NerveSpace ι)) → K.Polyhedron :=
        fun z => ⟨z.1, K.convexHull_subset_space σ.2.1 z.2⟩
      have hι : Continuous ιf :=
        continuous_iSup_rng (i := (⟨σ.1, σ.2.1⟩ : K.faces)) continuous_coinduced_rng
      exact hι.comp hg
    · obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1
        (hKY.symm ▸ mem_image_of_mem Φ x.2 : Φ x ∈ K.space)
      exact mem_iUnion.2 ⟨⟨σ, hσ, Φ x, hxσ, mem_image_of_mem Φ hx⟩, hx, hxσ⟩
  let e := Equiv.ofBijective f hfb
  have hec : Continuous e.symm := by
    refine continuous_iSup_dom.2 fun σ => continuous_coinduced_dom.2 ?_
    obtain ⟨y, hy⟩ := openFace_nonempty (T.nonempty_of_mem_faces σ.2.1)
    obtain ⟨j, v, hv, hσv⟩ := hfull σ σ.2.1 y hy (σ.2.2 (openFace_subset_convexHull _ hy))
    have hmem : ∀ z : convexHull ℝ ((σ : Finset (NerveSpace ι)) : Set (NerveSpace ι)),
        (z : NerveSpace ι) ∈ Φ '' (h j '' (P j).space) := fun z =>
      hGimg j ▸ mem_biUnion hv (hσv z.2)
    have : Nonempty X := ⟨(hmem ⟨y, openFace_subset_convexHull _ hy⟩).choose⟩
    have hcont := (continuousOn_invFunOn (hcpt j) hPhic.continuousOn
      (hΦinj.mono (hhD j))).comp_continuous continuous_subtype_val hmem
    refine continuous_induced_rng.2 (hcont.congr fun z => ?_)
    obtain ⟨x, hx, hxz⟩ := hmem z
    change invFunOn Φ (h j '' (P j).space) (z : NerveSpace ι) = (e.symm _ : D).1
    rw [← hxz, (hΦinj.mono (hhD j)).leftInvOn_invFunOn hx,
      show e.symm _ = (⟨x, hhD j hx⟩ : D) from e.symm_apply_eq.2 (Subtype.ext hxz.symm)]
  exact ⟨⟨e.symm, hec, hfc⟩⟩

end Canon
