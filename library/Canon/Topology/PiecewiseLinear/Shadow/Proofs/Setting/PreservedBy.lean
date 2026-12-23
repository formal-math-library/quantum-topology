/-
Criteria for preserving an orientation.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Dichotomy

/-!
# Criteria for preserving an orientation

Signs on pieces give a sign on their union; on the whole space the sign `1` says that a piecewise
linear homeomorphism carries one orientation to the other.  On a piece with boundary the sign of
a bijection is determined by its restriction to the boundary, so a cone on a boundary bijection
has the sign of any other extension.

## Main results

* `HandleCalculus.isPreservedBy_iff_hasSign`, `HandleCalculus.exists_plEquiv_isPreservedBy`.
* `HandleCalculus.HasSign.of_iUnion`: unions of pieces.
* `HandleCalculus.hasSign_one_of_eqOn_boundary`, `HandleCalculus.HasSign.eq_of_eqOn_boundary`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation
open Canon Canon.Ends Canon.GluingSpines Filter Topology Matrix

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F] {n : ℕ}
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F}

/-- Between complexes filled by their `n`-simplices a piecewise linear homeomorphism preserves
orientations exactly when it has the sign `1`. -/
theorem isPreservedBy_iff_hasSign (ω : K.Orientation n) (ω' : K'.Orientation n) (e : PLEquiv K K')
    (hU : simplexUnion K n = K.space) (hU' : simplexUnion K' n = K'.space)
    {f : E → F} (hf : ∀ x : K.space, f x = e.toEquiv x) :
    ω.IsPreservedBy ω' e ↔ HasSign ω ω' f K.space 1 := by
  constructor
  · intro h p c c' hp haff hc hc'
    rw [one_mul]
    replace h := h.2
    let q : Fin (n + 1) → K.space := fun i ↦ ⟨p i, hp (subset_convexHull ℝ _ (mem_range_self i))⟩
    refine h q c c' (fun w hw x hx ↦ ?_) hc ?_
    · rw [← hf x, hx, haff w hw]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hf (q i)]
    · rwa [show (fun i ↦ (e.toEquiv (q i) : F)) = f ∘ p from funext fun i ↦ (hf (q i)).symm]
  · intro h
    refine ⟨fun x ↦ ⟨fun _ ↦ hU'.symm ▸ (e.toEquiv x).2, fun _ ↦ hU.symm ▸ x.2⟩, ?_⟩
    intro p c c' haff hc hc'
    have hp : convexHull ℝ (Set.range fun i ↦ (p i : E)) ⊆ K.space := by
      obtain ⟨u, M, hu, hM0, hM1, hpM, -⟩ := hc
      refine (convexHull_min (range_subset_iff.2 fun i ↦ ?_) (convex_convexHull ℝ _)).trans
        (K.convexHull_subset_space hu.2)
      show (p i : E) ∈ _
      rw [show (p i : E) = ∑ j, M i j • u j from hpM i]
      exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ hM0 i k) (hM1 i)
        fun k _ ↦ subset_convexHull ℝ _ (by simp)
    refine one_mul (c * c') ▸ h _ c c' hp (fun w hw ↦ ?_) hc ?_
    · have hx := hp (combination_mem_convexHull hw _)
      rw [hf ⟨_, hx⟩, haff w hw ⟨_, hx⟩ rfl]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hf]
    · rwa [show (f ∘ fun i ↦ (p i : E)) = fun i ↦ (e.toEquiv (p i) : F) from
        funext fun i ↦ hf (p i)]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A piecewise affine bijection with sign `1` gives a piecewise linear homeomorphism that
preserves the orientations and has the same values. -/
theorem exists_plEquiv_isPreservedBy (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (ω : K.Orientation n) (ω' : K'.Orientation n) (hU : simplexUnion K n = K.space)
    (hU' : simplexUnion K' n = K'.space) {f : E → F}
    (hf : IsPiecewiseAffineBijOn f K.space K'.space) (hsign : HasSign ω ω' f K.space 1) :
    ∃ Φ : PLEquiv K K', ω.IsPreservedBy ω' Φ ∧ ∀ x : K.space, (Φ.toEquiv x : F) = f x := by
  obtain ⟨g, hg, hgf⟩ := exists_symm_space hK hf
  obtain ⟨L, hL, hsL, haL⟩ := exists_subdivision_affineOn hK hf.isPiecewiseAffineOn
  obtain ⟨L', hL', hsL', haL'⟩ := exists_subdivision_affineOn hK' hg.isPiecewiseAffineOn
  let Φ : PLEquiv K K' :=
    { toFun := fun x ↦ ⟨f x, hf.bijOn.mapsTo x.2⟩
      invFun := fun y ↦ ⟨g y, hg.bijOn.mapsTo y.2⟩
      left_inv := fun x ↦ Subtype.ext (hgf.1 x.2)
      right_inv := fun y ↦ Subtype.ext (hgf.2 y.2)
      isPLMap_toFun := ⟨hK, L, hL, hsL.space_eq, fun s hs ↦
        (haL s hs).elim fun a ha ↦ ⟨a, fun _ hx ↦ ha hx⟩⟩
      isPLMap_invFun := ⟨hK', L', hL', hsL'.space_eq, fun s hs ↦
        (haL' s hs).elim fun a ha ↦ ⟨a, fun _ hx ↦ ha hx⟩⟩ }
  exact ⟨Φ, (isPreservedBy_iff_hasSign ω ω' Φ hU hU' fun _ ↦ rfl).2 hsign, fun _ ↦ rfl⟩

omit [FiniteDimensional ℝ F] in
/-- A sign on finitely many polyhedral pieces is one on their union. -/
theorem HasSign.of_iUnion {ω : K.Orientation n} {ω' : K'.Orientation n} {g : E → F} {ε : ℝ}
    {ι : Type*} [Finite ι] (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ n + 1)
    (P : ι → SimplicialComplex ℝ E) (hP : ∀ i, (P i).faces.Finite)
    (hPK : ∀ i, (P i).space ⊆ K.space) (h : ∀ i, HasSign ω ω' g (P i).space ε) :
    HasSign ω ω' g (⋃ i, (P i).space) ε := by
  choose L hL hsub hfull _ using fun i ↦ exists_subdivision_restrict hK (hP i) (hPK i)
  have hcard : ∀ i, ∀ s ∈ (L i).faces, s.card ≤ n + 1 := fun i s hs ↦ by
    obtain ⟨t, ht, hst⟩ := (hsub i).exists_face s hs
    exact card_le_of_cover (finite_singleton t) (by simpa using hKc t ht) ((L i).indep hs)
      (by simpa using convexHull_min hst (convex_convexHull ℝ _))
  refine hasSign_of_cover (C := ⋃ i, (restrict (L i) (P i).space).faces)
    (finite_iUnion fun i ↦ (hL i).subset fun s hs ↦ hs.1) (fun s hs ↦ ?_) (fun x hx ↦ ?_)
    fun s hs _ ↦ ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    exact hcard i s hi.1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have hsp : (restrict (L i) (P i).space).space = (P i).space := space_restrict.trans (hfull i)
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 (hsp.symm ▸ hi : x ∈ (restrict (L i) (P i).space).space)
    exact mem_iUnion₂.2 ⟨s, mem_iUnion.2 ⟨i, hs⟩, hxs⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    exact (h i).mono (((restrict (L i) (P i).space).convexHull_subset_space hi).trans
      (space_restrict.trans (hfull i)).subset)

variable {m : ℕ}

omit [FiniteDimensional ℝ F] in
/-- The top simplices fill a combinatorial manifold with boundary. -/
theorem simplexUnion_eq_space_of_manifold
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) :
    simplexUnion K (m + 1) = K.space :=
  simplexUnion_eq_space fun s hs ↦ by
    obtain ⟨t, ht, hst, htc⟩ := exists_topFace hK hs
    obtain ⟨k, hk, hkimg⟩ := exists_listing htc
    refine ⟨k, ⟨hk, hkimg.symm ▸ ht⟩, fun x hx ↦ ?_⟩
    simpa [← hkimg] using hst hx

omit [FiniteDimensional ℝ F] in
/-- **A bijection of a piece fixed on the boundary keeps orientation.** -/
theorem hasSign_one_of_eqOn_boundary (hK : K.faces.Finite) (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2)
    (ω : K.Orientation (m + 1)) {P₀ : SimplicialComplex ℝ E}
    (hP₀ : P₀.IsCombinatorialManifoldWithBoundary (m + 1)) (hconn : IsConnected P₀.space)
    (hPK : P₀.space ⊆ K.space) (hne : (P₀.boundary (m + 1)).space.Nonempty) {g : E → E}
    (hg : IsPiecewiseAffineBijOn g P₀.space P₀.space)
    (hfix : EqOn g id (P₀.boundary (m + 1)).space) : HasSign ω ω g P₀.space 1 := by
  obtain ⟨K₀, hK₀, hsub₀, hfull₀, -⟩ := exists_subdivision_restrict hK hP₀.1 hPK
  have hfin : (restrict K₀ P₀.space).faces.Finite := hK₀.subset fun s hs ↦ hs.1
  obtain ⟨T, T', hT, hT', hsubT, hsubT', hfaces, haff⟩ := exists_common_subdivisions hfin hfin
    (show IsPiecewiseAffineBijOn g (restrict K₀ P₀.space).space (restrict K₀ P₀.space).space by
      rwa [space_restrict, hfull₀])
  have hsp : T.space = P₀.space := hsubT.space_eq.trans (space_restrict.trans hfull₀)
  have hsp' : T'.space = P₀.space := hsubT'.space_eq.trans (space_restrict.trans hfull₀)
  have hTm : T.IsCombinatorialManifoldWithBoundary (m + 1) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hP₀ hT (f := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, hsp ▸ bijOn_id _⟩
  have hTK : ∀ {U : SimplicialComplex ℝ E}, IsSubdivision U (restrict K₀ P₀.space) →
      ∀ s ∈ U.faces, ∃ t ∈ K.faces, (s : Set E) ⊆ convexHull ℝ (t : Set E) := fun hU s hs ↦ by
    obtain ⟨t, ht, hst⟩ := hU.exists_face s hs
    obtain ⟨r, hr, htr⟩ := hsub₀.exists_face t ht.1
    exact ⟨r, hr, hst.trans (convexHull_min htr (convex_convexHull ℝ _))⟩
  -- a free facet of the fine triangulation
  have hbd : g '' (T.boundary (m + 1)).space = (P₀.boundary (m + 1)).space ∧
      (T.boundary (m + 1)).space = (P₀.boundary (m + 1)).space := by
    have hid := image_space_boundary hTm hP₀ (g := id)
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, hsp ▸ bijOn_id _⟩
    rw [image_id] at hid
    exact ⟨image_space_boundary hTm hP₀ (hsp.symm ▸ hg), hid⟩
  obtain ⟨x, hx⟩ := hbd.2.symm ▸ hne
  obtain ⟨-, ⟨-, h, hh, -, hhc, w, ⟨hw, hhw, hwc⟩, huniq⟩, -⟩ := mem_space_iff.1 hx
  obtain ⟨k, hk, hkimg⟩ := exists_listing hhc
  have hkmem : ∀ i, k i ∈ h := fun i ↦ hkimg ▸ Finset.mem_image_of_mem k (Finset.mem_univ i)
  have hgk : ∀ i, g (k i) = k i := fun i ↦ hfix <| hbd.2 ▸ mem_space_iff.2
    ⟨h, ⟨hh, h, hh, subset_rfl, hhc, w, ⟨hw, hhw, hwc⟩, huniq⟩,
      subset_convexHull ℝ _ (hkmem i)⟩
  obtain ⟨a, haw, hah⟩ := Finset.exists_mem_notMem_of_card_lt_card (show h.card < w.card by omega)
  set u : Fin (m + 2) → E := Fin.cons a k with hu
  have hinj : InjOn g T.space := hsp.symm ▸ hg.bijOn.injOn
  have huinj : Function.Injective u := Fin.cons_injective_iff.2
    ⟨by rintro ⟨i, rfl⟩; exact hah (hkmem i), hk⟩
  have humem : ∀ i, u i ∈ w := Fin.cases (by simpa [hu] using haw) fun i ↦ by
    simpa [hu] using hhw (hkmem i)
  have huimg : Finset.univ.image u = w := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun i _ ↦ humem i)
    (by rw [Finset.card_image_of_injective _ huinj, Finset.card_fin]; omega)
  have huT : T.IsOrderedFace u := ⟨huinj, huimg.symm ▸ hw⟩
  have hgu : g ∘ u = Fin.cons (g a) k := by
    rw [hu, Fin.comp_cons, show g ∘ k = k from funext hgk]
  have hguT : T'.IsOrderedFace (g ∘ u) := by
    refine ⟨fun i j e ↦ huinj (hinj ?_ ?_ e), ?_⟩
    · exact T.convexHull_subset_space hw (subset_convexHull ℝ _ (humem i))
    · exact T.convexHull_subset_space hw (subset_convexHull ℝ _ (humem j))
    · rw [hfaces, ← Finset.image_image, huimg]
      exact ⟨w, hw, rfl⟩
  -- its two volumes
  obtain ⟨t, ht, htc, htu⟩ := exists_coarse_top hKc (T.indep hw) hwc (hTK hsubT w hw)
  obtain ⟨t', ht', ht'c, htu'⟩ := exists_coarse_top hKc (T'.indep hguT.2)
    (by rw [Finset.card_image_of_injective _ hguT.1, Finset.card_fin]) (hTK hsubT' _ hguT.2)
  obtain ⟨d, hd⟩ := exists_hasSignedVolume ω ht htc fun i ↦ htu _ (humem i)
  obtain ⟨d', hd'⟩ := exists_hasSignedVolume ω ht' ht'c fun i ↦
    htu' _ (Finset.mem_image_of_mem (g ∘ u) (Finset.mem_univ i))
  have hui := affineIndependent_of_isOrderedFace' huT
  have hgui := affineIndependent_of_isOrderedFace' hguT
  -- a point of both simplices near the middle of the facet
  obtain ⟨z, hz⟩ := openFace_nonempty (T.nonempty_of_mem_faces hh)
  obtain ⟨U, hU, hzU, hUw⟩ := exists_nhds_free hTm hh hhc hz hhw
    fun s hs hhs hsc ↦ huniq s ⟨hs, hhs, hsc⟩
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hτU⟩ : ∃ τ : ℝ, τ ∈ Ioo (0 : ℝ) 1 ∧ (1 - τ) • z + τ • g a ∈ U := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (1 - τ) • z + τ • g a) 0 := by fun_prop
    exact (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
      (nhdsWithin_le_nhds (hc.eventually_mem (hU.mem_nhds (by simpa using hzU))))).exists
  obtain ⟨q, hq0, hq1, hqz⟩ : ∃ q : Fin (m + 1) → ℝ,
      (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∑ i, q i • k i = z := by
    obtain ⟨p, hp, hp1, hpz⟩ := hz
    rw [← hkimg, Finset.sum_image hk.injOn] at hp1 hpz
    exact ⟨fun i ↦ p (k i), fun i ↦ (hp _ (hkmem i)).le, hp1, hpz⟩
  set y := (1 - τ) • z + τ • g a with hy
  let row : Fin (m + 2) → ℝ := Fin.cons τ fun i ↦ (1 - τ) * q i
  let one : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.of (Fin.cons row fun i ↦ Fin.cons 0 (one i))
  have hone0 : ∀ i j, 0 ≤ one i j := fun i j ↦ by
    simp only [one, Matrix.one_apply]; split_ifs <;> norm_num
  have hB0 : ∀ i j, 0 ≤ B i j := Fin.cases (Fin.cases (by simpa [B, row] using hτ0.le)
    fun j ↦ by simpa [B, row] using mul_nonneg (sub_nonneg.2 hτ1.le) (hq0 j))
    fun i ↦ Fin.cases (by simp [B]) fun j ↦ by simpa [B] using hone0 i j
  have hB1 : ∀ i, ∑ j, B i j = 1 := Fin.cases
    (by simp [B, row, Fin.sum_univ_succ (n := m + 1), ← Finset.mul_sum, hq1])
    fun i ↦ by simp [B, one, Fin.sum_univ_succ (n := m + 1), Matrix.one_apply]
  have hr : ∀ i, (Fin.cons y k : Fin (m + 2) → E) i = ∑ j, B i j • (g ∘ u) j := by
    rw [hgu]
    refine Fin.cases ?_ fun i ↦ ?_
    · simp [B, row, Fin.sum_univ_succ (n := m + 1), mul_smul, ← Finset.smul_sum, hqz, hy, add_comm]
    · simp [B, one, Fin.sum_univ_succ (n := m + 1), Matrix.one_apply]
  have hBdet : B.det = τ := by simp [B, one, det_cons_zero, row]
  have hyw : y ∈ convexHull ℝ (w : Set E) := by
    refine hUw ⟨hsp ▸ hsp' ▸ ?_, hτU⟩
    refine T'.convexHull_subset_space hguT.2 ?_
    have h0 : y = ∑ j, B 0 j • (g ∘ u) j := by simpa using hr 0
    rw [h0]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hB0 0 j) (hB1 0)
      fun j _ ↦ subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  obtain ⟨A, hA0, hA1, hA⟩ := exists_coords u (p := (Fin.cons y k : Fin (m + 2) → E)) <| by
    refine Fin.cases ?_ fun i ↦ ?_ <;> rw [huimg]
    · simpa using hyw
    · simpa using subset_convexHull ℝ (w : Set E) (hhw (hkmem i))
  have hAdet : A.det = A 0 0 := by
    have : A = Matrix.of (Fin.cons (A 0) fun i ↦ Fin.cons 0 (one i)) := by
      refine funext (Fin.cases rfl fun i ↦ ?_)
      refine weights_eq hui ?_ ?_
      · simp [hA1, one, Fin.sum_univ_succ (n := m + 1), Matrix.one_apply]
      · rw [← hA, Fin.cons_succ]
        simp [hu, one, Fin.sum_univ_succ (n := m + 1), Matrix.one_apply]
    rw [this, det_cons_zero]
    simp [one]
  have hind : AffineIndependent ℝ (Fin.cons y k : Fin (m + 2) → E) :=
    affineIndependent_combination hgui (hBdet ▸ hτ0.ne') hB1 hr
  have he : A.det * d = B.det * d' := Orientation.HasSignedVolume.unique
    (hasSignedVolume_combination hd hA0 hA1 hA) (hasSignedVolume_combination hd' hB0 hB1 hr)
  obtain ⟨f, hf⟩ := haff w hw
  refine hasSign_one_of_witness hK hK hKc hKc ω ω hP₀ hconn hPK hP₀.1 hPK hg (p := u)
    ?_ (affineOn_of_eqOn (convex_convexHull ℝ _)
      (fun i ↦ subset_convexHull ℝ _ (humem i)) hf) hd hd' ?_
  · exact hsp ▸ (convexHull_mono (range_subset_iff.2 humem)).trans (T.convexHull_subset_space hw)
  · have hA00 : 0 < A.det := lt_of_le_of_ne (hAdet ▸ hA0 0 0) (det_ne_zero hA1 hA hind).symm
    have hdne : d ≠ 0 := (hd).ne_zero_iff.2 hui
    have hd'ne : d' ≠ 0 := (hd').ne_zero_iff.2 hgui
    rw [hBdet] at he
    rcases lt_or_gt_of_ne hdne with hl | hl <;> rcases lt_or_gt_of_ne hd'ne with hl' | hl' <;>
      nlinarith

/-- **Bijections that agree on the boundary have the same sign.** -/
theorem HasSign.eq_of_eqOn_boundary (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ m + 2) (hK'c : ∀ s ∈ K'.faces, s.card ≤ m + 2)
    (ω : K.Orientation (m + 1)) (ω' : K'.Orientation (m + 1)) {P₀ : SimplicialComplex ℝ E}
    (hP₀ : P₀.IsCombinatorialManifoldWithBoundary (m + 1)) (hconn : IsConnected P₀.space)
    (hPK : P₀.space ⊆ K.space) (hne : (P₀.boundary (m + 1)).space.Nonempty)
    {P₁ : SimplicialComplex ℝ F} (hP₁ : P₁.faces.Finite) (hP₁K' : P₁.space ⊆ K'.space)
    {g g' : E → F} (hg : IsPiecewiseAffineBijOn g P₀.space P₁.space)
    (hg' : IsPiecewiseAffineBijOn g' P₀.space P₁.space)
    (heq : EqOn g g' (P₀.boundary (m + 1)).space) {ε ε' : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (h : HasSign ω ω' g P₀.space ε)
    (h' : HasSign ω ω' g' P₀.space ε') : ε = ε' := by
  obtain ⟨q, hq, hqg⟩ := exists_symm_space hP₀.1 hg'
  have hcomp : IsPiecewiseAffineBijOn (q ∘ g) P₀.space P₀.space := hq.comp hg
  have hsub : (P₀.boundary (m + 1)).space ⊆ P₀.space := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact P₀.convexHull_subset_space hs.1 hxs
  have hone := hasSign_one_of_eqOn_boundary hK hKc ω hP₀ hconn hPK hne hcomp fun x hx ↦ by
    simp only [Function.comp_apply, id_eq]
    rw [heq hx]
    exact hqg.1 (hsub hx)
  have hg2 := (hone.comp_bijOn hK hK hKc hKc hP₀.1 hP₀.1 hPK hPK hcomp
    hg'.isPiecewiseAffineOn h').congr (g' := g) fun x hx ↦ (hqg.2 (hg.bijOn.mapsTo hx)).symm
  rw [one_mul] at hg2
  obtain ⟨δ, hδ, -, p, c, c', hp, haff, hc, hc', hpos⟩ :=
    exists_hasSign hK hK' hKc hK'c ω ω' hP₀ hconn hPK hP₁ hP₁K' hg
  rw [h.eq_of_ne_zero hε hδ hp haff hc hc' hpos, hg2.eq_of_ne_zero hε' hδ hp haff hc hc' hpos]

end HandleCalculus
