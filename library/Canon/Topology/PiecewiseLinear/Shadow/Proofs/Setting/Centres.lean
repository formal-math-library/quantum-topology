/-
Signs of changes of centres and of maps fixing a point of each component.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Dichotomy
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.PreservedBy
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.DerivedIso
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.Topology.PiecewiseLinear.EuclideanOrientation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.SimplexModel

/-!
# Two criteria for the sign one

A change of centres of the simplices keeps the orientation: the centres move along segments inside
the open simplices, so the simplices of the derived complex stay independent.  The triangulation
of the centres need not fit the oriented one: it is enough that it covers a part of its space.  A piecewise affine
bijection of a manifold into itself which is the identity near one point of each component keeps
the orientation.

## Main results

* `HandleCalculus.hasSign_centres`, `HandleCalculus.exists_bijOn_centres_hasSign`.
* `HandleCalculus.hasSign_one_of_germ`, `HandleCalculus.hasSign_one_of_eventuallyEq`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon
  Canon.Ends Canon.GluingSpines Matrix Filter Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {n : ℕ} {T K : SimplicialComplex ℝ E} {c d : Finset E → E}

/-- The vertices `0, e₁, …, eₙ` of a simplex of `ℝⁿ` are independent. -/
theorem affineIndependent_zero_single :
    AffineIndependent ℝ (Fin.cons 0 fun i ↦ Pi.single i 1 : Fin (n + 1) → Fin n → ℝ) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_succ] at hsum
  have hsucc : ∀ i : Fin n, w i.succ = 0 := fun i ↦ by
    simpa [Finset.sum_apply, Pi.single_apply] using congrFun hsum i
  intro i
  refine Fin.cases ?_ hsucc i
  simpa [Fin.sum_univ_succ, hsucc] using hw

variable {m : ℕ}

/-- On a simplex of the top dimension inside an oriented complex the signed volume is one sign
times the determinant of the barycentric coordinates. -/
theorem exists_sign_coords (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (ω : K.Orientation (m + 1)) {q : Fin (m + 2) → E} (hq : AffineIndependent ℝ q)
    (hqK : convexHull ℝ (Set.range q) ⊆ K.space) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (p : Fin (m + 2) → E)
      (c : ℝ), (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ i, p i = ∑ j, A i j • q j) →
        ω.HasSignedVolume p c → 0 ≤ ε * (A.det * c) := by
  classical
  set P : Fin (m + 2) → Fin (m + 1) → ℝ := Fin.cons 0 fun i ↦ Pi.single i 1
  have hP : AffineIndependent ℝ P := affineIndependent_zero_single
  set u : Finset (Fin (m + 1) → ℝ) := Finset.univ.image P
  have hu : AffineIndependent ℝ ((↑) : u → Fin (m + 1) → ℝ) := by
    have := hP.range
    rwa [show Set.range P = (u : Set (Fin (m + 1) → ℝ)) by simp [u]] at this
  have huc : u.card = m + 2 := by simp [u, Finset.card_image_of_injective _ hP.injective]
  set R := faceComplex u hu
  have hRf : R.faces.Finite := finite_faceComplex
  have hRm : R.IsCombinatorialManifoldWithBoundary (m + 1) :=
    isCombinatorialManifoldWithBoundary_sphere_or_ball hRf
      (.inr (isCombinatorialBall_faceComplex hu huc))
  have hPR : ∀ i, P i ∈ convexHull ℝ (u : Set (Fin (m + 1) → ℝ)) := fun i ↦
    subset_convexHull ℝ _ (by simp [u])
  have hRc : IsConnected R.space := by
    rw [space_faceComplex]
    exact (convex_convexHull ℝ _).isConnected ⟨_, hPR 0⟩
  have hface : R.IsOrderedFace P := ⟨hP.injective, Finset.univ_nonempty.image P, subset_rfl⟩
  obtain ⟨v, hv⟩ := exists_hasSignedVolume (euclideanOrientation R) hface.2 huc hPR
  have hv0 : v ≠ 0 := hv.ne_zero_iff.2 hP
  obtain ⟨a, ha⟩ := exists_affine_interpolation hu (fun z ↦ q (Function.invFun P z))
  have haP : ∀ i, a (P i) = q i := fun i ↦ by
    rw [ha _ (Finset.mem_image_of_mem P (Finset.mem_univ i)),
      Function.leftInverse_invFun hP.injective i]
  have haff : ∀ (p : Fin (m + 2) → Fin (m + 1) → ℝ), ∀ w ∈ _root_.stdSimplex ℝ (Fin (m + 2)),
      a (∑ i, w i • p i) = ∑ i, w i • a (p i) := fun p ↦
    affineOn_of_eqOn convex_univ (fun _ ↦ trivial) (fun _ _ ↦ rfl)
  have hcomb : ∀ w ∈ _root_.stdSimplex ℝ (Fin (m + 2)),
      a (∑ i, w i • P i) = ∑ i, w i • q i := fun w hw ↦ by
    simp only [haff P w hw, haP]
  have hinj : InjOn a R.space := by
    rw [space_faceComplex]
    intro x hx y hy hxy
    obtain ⟨w, hw, rfl⟩ := exists_stdSimplex_of_mem_convexHull (p := P)
      (by simpa [u] using hx)
    obtain ⟨w', hw', rfl⟩ := exists_stdSimplex_of_mem_convexHull (p := P)
      (by simpa [u] using hy)
    rw [hcomb w hw, hcomb w' hw'] at hxy
    rw [weights_eq hq (w := w) (v := w') (hw.2.trans hw'.2.symm) hxy]
  obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_image ⟨R, hRf, rfl⟩
    (isPiecewiseAffineOn_continuousAffineMap a R.space)
  have himg : a '' R.space ⊆ convexHull ℝ (Set.range q) := by
    rw [space_faceComplex, ← ContinuousAffineMap.coe_toAffineMap, AffineMap.image_convexHull]
    refine convexHull_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨i, (haP i).symm⟩
  have haR : IsPiecewiseAffineBijOn a R.space Q.space :=
    ⟨isPiecewiseAffineOn_continuousAffineMap a _, hQs ▸ hinj.bijOn_image⟩
  obtain ⟨ε, hε, hsign, -⟩ := exists_hasSign hRf hK
    (fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hRm hs) hKc
    (euclideanOrientation R) ω hRm hRc subset_rfl hQ (hQs ▸ himg.trans hqK) haR
  refine ⟨ε * SignType.sign v, ?_, fun A p c hA0 hA1 hp hc ↦ ?_⟩
  · rcases hε with rfl | rfl <;> rcases lt_or_gt_of_ne hv0 with h | h <;> simp [h]
  let p' : Fin (m + 2) → Fin (m + 1) → ℝ := fun i ↦ ∑ j, A i j • P j
  have hap : a ∘ p' = p := funext fun i ↦ by
    rw [Function.comp_apply, hcomb _ ⟨hA0 i, hA1 i⟩, hp i]
  have h := hsign p' _ c (by
    refine convexHull_min (range_subset_iff.2 fun i ↦ ?_) ?_ <;> rw [space_faceComplex]
    · exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hA0 i j) (hA1 i) fun j _ ↦ hPR j
    · exact convex_convexHull ℝ _)
    (haff p')
    (hasSignedVolume_combination hv hA0 hA1 fun _ ↦ rfl) (hap.symm ▸ hc)
  rcases lt_or_gt_of_ne hv0 with h' | h' <;> simp only [h', sign_neg, sign_pos, SignType.coe_neg,
    SignType.coe_one, mul_neg, mul_one, neg_mul]
  · nlinarith [mul_pos_of_neg_of_neg h' h']
  · nlinarith [mul_pos h' h']

/-- **A change of centres keeps the orientation.** -/
theorem hasSign_centres (ω : K.Orientation (m + 1)) (hT : T.faces.Finite) (hK : K.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (hTK : T.space ⊆ K.space) (hc : IsCentreMap T c)
    (hd : IsCentreMap T d) {h : E → E}
    (haff : ∀ (g : E →ᴬ[ℝ] E) (C : Finset (Finset E)), IsFaceChain T C → C.Nonempty →
      (∀ r ∈ C, g (c r) = d r) →
        EqOn h g (convexHull ℝ ((C.image c : Finset E) : Set E))) :
    HasSign ω ω h T.space 1 := by
  classical
  have hTc : ∀ s ∈ T.faces, s.card ≤ m + 2 := fun s hs ↦ by
    refine card_le_of_cover hK hKc (T.indep hs) ?_
    exact (T.convexHull_subset_space hs).trans hTK
  have hsd := isSubdivision_derived hc
  refine hasSign_of_cover (C := (derived T c hc).faces) (finite_derived hT) (fun s hs ↦ ?_)
    (fun x hx ↦ ?_) fun s hs hsc ↦ ?_
  · obtain ⟨t, ht, hst⟩ := hsd.exists_face s hs
    exact card_le_of_cover (finite_singleton t) (by simpa using hTc t ht)
      ((derived T c hc).indep hs) (by simpa using convexHull_min hst (convex_convexHull ℝ _))
  · exact (hsd.space_eq.symm ▸ hx : x ∈ (derived T c hc).space)
  obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hs
  have hCc : C.card = m + 2 := by
    rw [← hsc, Finset.card_image_of_injOn (hc.injOn.mono fun r hr ↦ hC.1 r hr)]
  let r : Fin (m + 2) → Finset E := fun i ↦ ((C.equivFinOfCardEq hCc).symm i : Finset E)
  have hr : ∀ i, r i ∈ C := fun i ↦ ((C.equivFinOfCardEq hCc).symm i).2
  have hrinj : Function.Injective r :=
    Subtype.val_injective.comp (C.equivFinOfCardEq hCc).symm.injective
  set u : Fin (m + 2) → E := fun i ↦ c (r i)
  have himg : Finset.univ.image u = C.image c := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun i _ ↦ Finset.mem_image_of_mem c (hr i)) ?_
    rw [Finset.card_image_of_injective _ fun i j e ↦
      hrinj (hc.injOn (hC.1 _ (hr i)) (hC.1 _ (hr j)) e)]
    simp [hsc]
  obtain ⟨t, htC, hle⟩ := hC.exists_top hne
  have ht := hC.1 t htC
  have hrt : ∀ i, openFace (r i) ⊆ convexHull ℝ (t : Set E) := fun i ↦
    (openFace_subset_convexHull (r i)).trans (convexHull_mono (Finset.coe_subset.2 (hle _ (hr i))))
  have htc : t.card = m + 2 := by
    refine le_antisymm (hTc t ht) ?_
    rw [← hsc]
    refine card_le_of_cover (finite_singleton t) (by simp) ((derived T c hc).indep hs) ?_
    rw [← himg]
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_singleton_iff,
      iUnion_iUnion_eq_left]
    exact convexHull_min (range_subset_iff.2 fun i ↦ hrt i (hc _ (hC.1 _ (hr i))))
      (convex_convexHull ℝ _)
  let e := t.equivFinOfCardEq htc
  let q : Fin (m + 2) → E := fun i ↦ (e.symm i : E)
  have hqt : Set.range q = (t : Set E) := by
    ext z
    exact ⟨by rintro ⟨i, rfl⟩; exact (e.symm i).2, fun hz ↦ ⟨e ⟨z, hz⟩, by simp [q]⟩⟩
  have hq : Finset.univ.image q = t := Finset.coe_injective (by simpa using hqt)
  obtain ⟨M, hM0, hM1, hMc⟩ := exists_coords q (p := u)
    fun i ↦ hq.symm ▸ hrt i (hc _ (hC.1 _ (hr i)))
  obtain ⟨N, hN0, hN1, hNd⟩ := exists_coords q (p := fun i ↦ d (r i))
    fun i ↦ hq.symm ▸ hrt i (hd _ (hC.1 _ (hr i)))
  -- along the segments of centres the determinant does not vanish
  have hne0 : ∀ a ∈ Icc (0 : ℝ) 1, ((1 - a) • M + a • N).det ≠ 0 := fun a ha ↦ by
    let ca : Finset E → E := fun v ↦ (1 - a) • c v + a • d v
    have hca : IsCentreMap T ca := fun v hv ↦
      convex_openFace v (hc v hv) (hd v hv) (by linarith [ha.2]) ha.1 (by ring)
    have hA : AffineIndependent ℝ fun i ↦ ca (r i) := by
      have hs' : C.image ca ∈ (derived T ca hca).faces := mem_derived.2 ⟨C, hC, hne, rfl⟩
      exact ((derived T ca hca).indep hs').comp_embedding
        ⟨fun i ↦ ⟨ca (r i), Finset.mem_image_of_mem ca (hr i)⟩, fun i j h ↦
          hrinj (hca.injOn (hC.1 _ (hr i)) (hC.1 _ (hr j)) (congrArg Subtype.val h))⟩
    refine det_ne_zero (p := q) (fun i ↦ ?_) (fun i ↦ ?_) hA
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hM1, hN1]
    · simp only [ca, hNd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
        mul_smul, Finset.sum_add_distrib]
      rw [show c (r i) = _ from hMc i]
      simp only [Finset.smul_sum]
  have hpos : 0 < M.det * N.det := by
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn (fun a : ℝ ↦ ((1 - a) • M + a • N).det) (Icc 0 1) := by
      refine (Continuous.matrix_det ?_).continuousOn
      fun_prop
    have hmem : (0 : ℝ) ∈ uIcc ((1 - (0 : ℝ)) • M + (0 : ℝ) • N).det
        ((1 - (1 : ℝ)) • M + (1 : ℝ) • N).det := by
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
      rcases mul_nonpos_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc_of_ge h2 h1
      · exact mem_uIcc_of_le h1 h2
    obtain ⟨a, ha, h0⟩ := intermediate_value_uIcc
      (f := fun a : ℝ ↦ ((1 - a) • M + a • N).det) (uIcc_of_le (zero_le_one' ℝ) ▸ hcont) hmem
    exact hne0 a (uIcc_of_le (zero_le_one' ℝ) ▸ ha) h0
  have hqi : AffineIndependent ℝ q := (T.indep ht).comp_embedding ⟨e.symm, e.symm.injective⟩
  obtain ⟨ε, hε, hvol⟩ := exists_sign_coords hK hKc ω (q := q) hqi
    (hqt ▸ (T.convexHull_subset_space ht).trans hTK)
  obtain ⟨g, hg⟩ := exists_affine_interpolation ((derived T c hc).indep hs)
    (fun z ↦ d (Function.invFunOn c T.faces z))
  have hgr : ∀ v ∈ C, g (c v) = d v := fun v hv ↦ by
    rw [hg _ (Finset.mem_image_of_mem c hv), hc.injOn.leftInvOn_invFunOn (hC.1 v hv)]
  have hhg := haff g C hC hne hgr
  intro p x y hp _ hx hy
  by_cases hind : AffineIndependent ℝ p
  swap
  · simp [not_not.1 fun h0 ↦ hind (hx.ne_zero_iff.1 h0)]
  obtain ⟨B, hB0, hB1, hBp⟩ := exists_coords u (p := p)
    fun i ↦ himg.symm ▸ hp (subset_convexHull ℝ _ (mem_range_self i))
  have hB : B.det ≠ 0 := det_ne_zero hB1 hBp hind
  have hmul : ∀ (D : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ), (∀ i j, 0 ≤ D i j) →
      (∀ i, ∑ j, D i j = 1) → (∀ i j, 0 ≤ (B * D) i j) ∧ (∀ i, ∑ j, (B * D) i j = 1) ∧
        ∀ i, ∑ j, (B * D) i j • q j = ∑ k, B i k • ∑ j, D k j • q j := fun D hD0 hD1 ↦
    ⟨fun i j ↦ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB0 i k) (hD0 k j)).trans_eq
      Matrix.mul_apply.symm, fun i ↦ by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, hD1, hB1],
      fun i ↦ by
        simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm⟩
  obtain ⟨a0, a1, a2⟩ := hmul M hM0 hM1
  obtain ⟨b0, b1, b2⟩ := hmul N hN0 hN1
  have hgp : ∀ i, h (p i) = ∑ k, B i k • d (r k) := fun i ↦ by
    rw [hhg (himg ▸ hp (subset_convexHull ℝ _ (mem_range_self i))), hBp i,
      affineOn_of_eqOn (g := g) convex_univ (fun _ ↦ trivial) (fun _ _ ↦ rfl) _ ⟨hB0 i, hB1 i⟩]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hgr _ (hr k)]
  have h₁ := hvol _ p x a0 a1 (fun i ↦ by rw [a2, hBp i]; simp only [hMc]) hx
  have h₂ := hvol _ (h ∘ p) y b0 b1 (fun i ↦ by
    rw [b2, Function.comp_apply, hgp i]; simp only [hNd]) hy
  rw [Matrix.det_mul] at h₁ h₂
  have hε1 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have key : 0 ≤ B.det ^ 2 * (M.det * N.det) * (x * y) := by
    linarith [mul_nonneg h₁ h₂, show ε * (B.det * M.det * x) * (ε * (B.det * N.det * y)) =
      ε * ε * (B.det ^ 2 * (M.det * N.det) * (x * y)) by ring,
      show ε * ε * (B.det ^ 2 * (M.det * N.det) * (x * y)) =
        B.det ^ 2 * (M.det * N.det) * (x * y) by rw [hε1, one_mul]]
  rw [one_mul]
  exact nonneg_of_mul_nonneg_right key (mul_pos (sq_pos_of_ne_zero hB) hpos)

/-- The bijection of the space for two systems of centres, with its sign. -/
theorem exists_bijOn_centres_hasSign (ω : K.Orientation (m + 1)) (hT : T.faces.Finite)
    (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (hTK : T.space ⊆ K.space)
    (hc : IsCentreMap T c) (hd : IsCentreMap T d) :
    ∃ h : E → E, IsPiecewiseAffineBijOn h T.space T.space ∧ HasSign ω ω h T.space 1 ∧
      (∀ r ∈ T.faces, h (c r) = d r) ∧
      (∀ s ∈ T.faces, h '' dualCell T c s = dualCell T d s) ∧
      (∀ V, h '' derivedNhd T c V = derivedNhd T d V) ∧
      ∀ t ∈ T.faces, (∀ r ∈ T.faces, r ⊆ t → c r = d r) →
        EqOn h id (convexHull ℝ (t : Set E)) := by
  obtain ⟨h, hh, hval, hcell, haff⟩ := exists_bijOn_chains (i := id) hT hc hd
    (p := fun _ ↦ True) (A := derived T c hc) (fun x ↦ by
      simp only [mem_derived, imp_true_iff, true_and, eq_comm]) (by simpa using bijOn_id T.faces)
    fun _ _ _ _ _ _ ↦ Iff.rfl
  rw [(isSubdivision_derived hc).space_eq] at hh
  have hcell' : ∀ s ∈ T.faces, h '' dualCell T c s = dualCell T d s := fun s hs ↦
    hcell s hs trivial fun _ _ _ ↦ trivial
  refine ⟨h, hh, hasSign_centres ω hT hK hKc hTK hc hd fun g C hC hne hg ↦
    haff g C hC hne (fun _ _ ↦ trivial) hg, fun r hr ↦ hval r hr trivial, hcell', fun V ↦ ?_,
    fun t ht he y hy ↦ ?_⟩
  · simp only [derivedNhd, image_iUnion₂]
    refine iUnion₂_congr fun v _ ↦ ?_
    by_cases hv : {v} ∈ T.faces
    · exact hcell' _ hv
    · have hemp : ∀ e : Finset E → E, dualCell T e {v} = ∅ := fun e ↦ eq_empty_of_forall_notMem
        fun z hz ↦ by
          obtain ⟨C, hC, ⟨u, hu⟩, hCv, -⟩ := mem_dualCell.1 hz
          exact hv (T.down_closed (hC.1 u hu) (hCv u hu) (Finset.singleton_nonempty v))
      rw [hemp, hemp, image_empty]
  · obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace T (T.convexHull_subset_space ht hy)
    obtain ⟨C, hC, hne, hCu, hyC⟩ := exists_chain_mem_convexHull hc hu hyu
    have hut := face_subset_of_mem hu ht hyu hy
    simpa using haff (ContinuousAffineMap.id ℝ E) C hC hne (fun _ _ ↦ trivial)
      (fun r hr ↦ by simpa using he r (hC.1 r hr) ((hCu r hr).trans hut)) hyC

omit [FiniteDimensional ℝ E] in
/-- A component of the space of a manifold is a manifold. -/
theorem isCombinatorialManifoldWithBoundary_component
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) (x : E) :
    (restrict K (connectedComponentIn K.space x)).IsCombinatorialManifoldWithBoundary (m + 1) ∧
      (restrict K (connectedComponentIn K.space x)).space = connectedComponentIn K.space x := by
  set S := connectedComponentIn K.space x with hS
  have hcl : ∀ s ∈ K.faces, ∀ z ∈ convexHull ℝ (s : Set E), z ∈ S →
      convexHull ℝ (s : Set E) ⊆ S := fun s hs z hz hzS ↦ by
    rw [hS, connectedComponentIn_eq (F := K.space) hzS]
    exact (convex_convexHull ℝ (s : Set E)).isPreconnected.subset_connectedComponentIn hz
      (K.convexHull_subset_space hs)
  refine ⟨⟨hK.1.subset fun s hs ↦ hs.1, fun v hv ↦ ?_⟩, Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_⟩
  · have hvS : v ∈ S := hv.2 (Finset.mem_coe.2 (Finset.mem_singleton_self v))
    have he : (restrict K S).link {v} = K.link {v} := by
      ext u
      refine ⟨fun h ↦ ⟨h.1.1, h.2.1, h.2.2.1⟩, fun h ↦ ?_⟩
      have hall : ((({v} : Finset E) ∪ u : Finset E) : Set E) ⊆ S := (subset_convexHull ℝ _).trans
        (hcl _ h.2.2 v (subset_convexHull ℝ _ (by simp)) hvS)
      exact ⟨⟨h.1, (Finset.coe_subset.2 Finset.subset_union_right).trans hall⟩, h.2.1,
        ⟨h.2.2, hall⟩⟩
    exact he ▸ hK.2 v hv.1
  · obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
    exact hcl s hs.1 v (subset_convexHull ℝ _ hv) (hs.2 hv) hzs
  · obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 (connectedComponentIn_subset _ _ hz)
    exact mem_space_iff.2 ⟨s, ⟨hs, (subset_convexHull ℝ _).trans (hcl s hs z hzs hz)⟩, hzs⟩

/-- The sign near one point decides on a connected piece. -/
theorem hasSign_one_of_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [DecidableEq F] {K' : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (hK'c : ∀ s ∈ K'.faces, s.card ≤ m + 2)
    (ω : K.Orientation (m + 1)) (ω' : K'.Orientation (m + 1)) {P : SimplicialComplex ℝ E}
    (hP : P.IsCombinatorialManifoldWithBoundary (m + 1)) (hconn : IsConnected P.space)
    (hPK : P.space ⊆ K.space) {Q : SimplicialComplex ℝ F} (hQ : Q.faces.Finite)
    (hQK' : Q.space ⊆ K'.space) {g : E → F} (hg : IsPiecewiseAffineBijOn g P.space Q.space)
    {y : E} (hy : y ∈ P.space) {S : Set E} (hS : S ∈ 𝓝[P.space] y)
    (hs : HasSign ω ω' g S 1) : HasSign ω ω' g P.space 1 := by
  classical
  obtain ⟨ε, hε, hsign, -⟩ := exists_hasSign hK hK' hKc hK'c ω ω' hP hconn hPK hQ hQK' hg
  suffices h : ε = 1 by rwa [h] at hsign
  -- a small simplex at the point
  obtain ⟨s, hsP, hys⟩ := mem_space_iff.1 hy
  obtain ⟨t, ht, hst, htc⟩ := exists_topFace hP hsP
  have hyt : y ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.2 hst) hys
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hS
  obtain ⟨R, hR⟩ := (t.finite_toSet.image fun z ↦ ‖z - y‖).bddAbove
  let a : ℝ := min 1 (δ / (|R| + 1))
  have ha : 0 < a := lt_min one_pos (by positivity)
  let e := t.equivFinOfCardEq htc
  let q : Fin (m + 2) → E := fun i ↦ AffineMap.homothety y a (e.symm i : E)
  have hqi : AffineIndependent ℝ q :=
    ((P.indep ht).comp_embedding ⟨e.symm, e.symm.injective⟩).map'
      (AffineMap.homothety y a) fun u w h ↦ by
        simpa [AffineMap.homothety_apply, ha.ne'] using h
  set u : Finset E := Finset.univ.image q
  have hu : AffineIndependent ℝ ((↑) : u → E) := by
    have := hqi.range
    rwa [show Set.range q = (u : Set E) by simp [u]] at this
  have huc : u.card = m + 2 := by simp [u, Finset.card_image_of_injective _ hqi.injective]
  have hsub : convexHull ℝ (u : Set E) ⊆ P.space ∩ S := by
    have h : convexHull ℝ (u : Set E) ⊆ convexHull ℝ (t : Set E) ∩ Metric.ball y δ := by
      refine convexHull_min ?_ ((convex_convexHull ℝ _).inter (convex_ball y δ))
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      refine ⟨?_, ?_⟩
      · have : q i = (1 - a) • y + a • (e.symm i : E) := by
          simp only [q, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
          module
        rw [this]
        exact convex_convexHull ℝ _ hyt (subset_convexHull ℝ _ (e.symm i).2)
          (by linarith [min_le_left 1 (δ / (|R| + 1))]) ha.le (by ring)
      · have hle : ‖(e.symm i : E) - y‖ ≤ |R| :=
          (hR (mem_image_of_mem _ (e.symm i).2)).trans (le_abs_self R)
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [q, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        calc a * ‖(e.symm i : E) - y‖ ≤ δ / (|R| + 1) * |R| :=
              mul_le_mul (min_le_right _ _) hle (norm_nonneg _) (by positivity)
          _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    exact fun z hz ↦ ⟨P.convexHull_subset_space ht (h hz).1,
      hball ⟨(h hz).2, P.convexHull_subset_space ht (h hz).1⟩⟩
  set Δ := faceComplex u hu
  have hΔ : Δ.space ⊆ P.space ∩ S := space_faceComplex (s := u) (hs := hu) ▸ hsub
  have hΔP : Δ.space ⊆ P.space := hΔ.trans inter_subset_left
  have hΔf : Δ.faces.Finite := finite_faceComplex
  obtain ⟨J, hJ, hJs⟩ := isCompactPolyhedron_image ⟨Δ, hΔf, rfl⟩ (hg.1.mono hΔP)
  have hgΔ : IsPiecewiseAffineBijOn g Δ.space J.space :=
    ⟨hg.1.mono hΔP, hJs ▸ (hg.bijOn.injOn.mono hΔP).bijOn_image⟩
  obtain ⟨ε', -, -, p, c, c', hp, haff, hc, hc', hcc⟩ := exists_hasSign hK hK' hKc hK'c ω ω'
    (isCombinatorialManifoldWithBoundary_sphere_or_ball hΔf
      (.inr (isCombinatorialBall_faceComplex hu huc)))
    (space_faceComplex (s := u) (hs := hu) ▸ (convex_convexHull ℝ (u : Set E)).isConnected
      ⟨q 0, subset_convexHull ℝ _ (by simp [u])⟩)
    (hΔP.trans hPK) hJ (hJs ▸ (image_mono hΔP).trans (hg.bijOn.image_eq.trans_subset hQK')) hgΔ
  have h₁ := hs p c c' (hp.trans (hΔ.trans inter_subset_right)) haff hc hc'
  have hε' := hsign p c c' (hp.trans hΔP) haff hc hc'
  rcases hε with h | h
  · exact h
  have hne : c * c' ≠ 0 := fun e0 ↦ hcc.ne' (by rw [e0, mul_zero])
  rw [h] at hε'
  exact absurd (le_antisymm (by linarith) (by linarith)) hne

/-- **A bijection of a manifold into itself that fixes a neighbourhood of a point of each
component keeps the orientation.** -/
theorem hasSign_one_of_eventuallyEq (hK : K.IsCombinatorialManifoldWithBoundary (m + 1))
    (ω : K.Orientation (m + 1)) {g : E → E} {Y : Set E} (hY : Y ⊆ K.space)
    (hg : IsPiecewiseAffineBijOn g K.space Y)
    (hfix : ∀ x ∈ K.space, ∃ y ∈ connectedComponentIn K.space x,
      ∀ᶠ z in 𝓝[K.space] y, g z = z) : HasSign ω ω g K.space 1 := by
  have hKc : ∀ s ∈ K.faces, s.card ≤ m + 2 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary hK hs
  have hcomp : ∀ x ∈ K.space,
      HasSign ω ω g (restrict K (connectedComponentIn K.space x)).space 1 := by
    intro x hx
    obtain ⟨hP, hPs⟩ := isCombinatorialManifoldWithBoundary_component hK x
    set P := restrict K (connectedComponentIn K.space x)
    have hPK : P.space ⊆ K.space := hPs ▸ connectedComponentIn_subset _ _
    obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_image ⟨P, hP.1, rfl⟩ (hg.1.mono hPK)
    have hQK : Q.space ⊆ K.space :=
      hQs ▸ (image_mono hPK).trans (hg.bijOn.image_eq.trans_subset hY)
    have hgP : IsPiecewiseAffineBijOn g P.space Q.space :=
      ⟨hg.1.mono hPK, hQs ▸ (hg.bijOn.injOn.mono hPK).bijOn_image⟩
    obtain ⟨y, hy, hev⟩ := hfix x hx
    refine hasSign_one_of_germ hK.1 hK.1 hKc hKc ω ω hP
      (hPs ▸ isConnected_connectedComponentIn_iff.2 hx) hPK hQ hQK hgP
      (hPs.symm ▸ hy : y ∈ P.space) (S := P.space ∩ {z | g z = z})
      (inter_mem self_mem_nhdsWithin (nhdsWithin_mono y hPK hev)) fun p c c' hp _ hc hc' ↦ ?_
    have hgp : g ∘ p = p := funext fun i ↦ (hp (subset_convexHull ℝ _ (mem_range_self i))).2
    rw [hgp] at hc'
    rw [hc'.unique hc, one_mul]
    exact mul_self_nonneg c
  have : Finite K.faces := hK.1.to_subtype
  have hv : ∀ s : K.faces, (K.nonempty_of_mem_faces s.2).choose ∈ K.space := fun s ↦
    K.convexHull_subset_space s.2 (subset_convexHull ℝ _ (K.nonempty_of_mem_faces s.2).choose_spec)
  refine (HasSign.of_iUnion hK.1 hKc
    (fun s : K.faces ↦ restrict K (connectedComponentIn K.space
      (K.nonempty_of_mem_faces s.2).choose))
    (fun s ↦ hK.1.subset fun u hu ↦ hu.1)
    (fun s ↦ by
      rw [(isCombinatorialManifoldWithBoundary_component hK _).2]
      exact connectedComponentIn_subset _ _)
    fun s ↦ hcomp _ (hv s)).mono fun z hz ↦ ?_
  obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
  refine mem_iUnion.2 ⟨⟨s, hs⟩, ?_⟩
  rw [(isCombinatorialManifoldWithBoundary_component hK _).2]
  exact (convex_convexHull ℝ (s : Set E)).isPreconnected.subset_connectedComponentIn
    (subset_convexHull ℝ _ (K.nonempty_of_mem_faces hs).choose_spec)
    (K.convexHull_subset_space hs) hzs

end HandleCalculus
