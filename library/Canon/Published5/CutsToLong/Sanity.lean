import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Published5.CutsToLong
import Canon.Published5.ManifoldContinuity
import Canon.Published5.ManifoldCuts.Sanity

/-!
# Tests of the map that forgets the cuts

* A continuous family of long manifolds with cuts goes to the family of the manifolds.
* Each long manifold has cuts, by the theorem of Morse and Sard, so the map is onto on vertices. It
  is not injective there, because the empty manifold may be cut everywhere.
* A cut of a manifold is a cut of the manifolds near it, and the cuts of one manifold are joined by
  edges. So the map is a bijection on components.
-/

namespace Published5.CutsToLongSanity

open Bundle CategoryTheory HigherBord ManifoldCutsSanity MeasureTheory Opposite Set
open scoped ContDiff Topology

variable {X F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d q p : ℕ}

/-! ### Regular levels -/

/-- Almost all levels of a long manifold are regular, by the theorem of Morse and Sard. -/
theorem volume_not_isRegularLevel (M : longManifolds F E d (1 + q) 1) :
    volume {a | ¬ IsRegularLevel M a} = 0 := by
  let S := M.1.manifold.1
  let l : EuclideanSpace ℝ (Fin (1 + q)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h : ∀ x ∈ S, ∃ O ∈ 𝓝[S] x, volume (l '' {y ∈ O | ∀ v ∈ tangentSpace S y, l v = 0}) = 0 := by
    intro x hx
    obtain ⟨A, s, O, T, hO, hT, hxO, hs, hA, hsT⟩ := exists_flatChart M.1.manifold.2.2.2 hx
    refine ⟨S ∩ O, inter_mem_nhdsWithin S (hO.mem_nhds hxO),
      measure_mono_null ?_
        (FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero volume (r := d + 1)
          (by omega) (by simp; omega) hT ((l.contDiff.comp_contDiffOn hs).of_le
            (by exact_mod_cast le_top)))⟩
    rintro _ ⟨y, ⟨hy, hv⟩, rfl⟩
    obtain ⟨hyT, hsy⟩ := hA y hy
    refine ⟨A y, ⟨hyT, fun hsurj => ?_⟩, congrArg l hsy⟩
    obtain ⟨w, hw⟩ := hsurj 1
    have hd : HasFDerivAt s (fderiv ℝ s (A y)) (A y) :=
      ((hs.contDiffAt (hT.mem_nhds hyT)).differentiableAt (by simp)).hasFDerivAt
    rw [(l.hasFDerivAt.comp _ hd).fderiv] at hw
    have hc : HasDerivAt (fun t : ℝ => A y + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (A y)
    refine one_ne_zero (hw.symm.trans (hv _ (mem_tangentSpace_of_hasDerivAt
      (γ := fun t : ℝ => s (A y + t • w)) ?_ ?_ ?_)))
    · exact HasFDerivAt.comp_hasDerivAt (l := s) 0 (by simpa using hd) hc
    · simp [hsy]
    · filter_upwards [hc.continuousAt.eventually (hT.mem_nhds (by simpa using hyT))] with t ht
      exact (hsT _ ht).1.1
  choose! O hO hO0 using h
  obtain ⟨t, ht, htc, hSt⟩ := TopologicalSpace.countable_cover_nhdsWithin hO
  refine measure_mono_null ?_ ((measure_biUnion_null_iff htc).2 fun x hx => hO0 x (ht hx))
  intro a ha
  obtain ⟨x, hx, hxa, hv⟩ : ∃ x ∈ S, x 0 = a ∧ ∀ v ∈ tangentSpace S x, v 0 = 0 := by
    simpa [IsRegularLevel] using ha
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hSt hx)
  exact mem_iUnion₂.2 ⟨y, hy, x, ⟨hxy, hv⟩, hxa⟩

/-- Each long manifold can be cut. -/
theorem exists_isRegularLevel (M : longManifolds F E d (1 + q) 1) : ∃ a, IsRegularLevel M a := by
  by_contra! h
  have := volume_not_isRegularLevel M
  simp [h] at this

/-- A regular level of a long manifold is one of the manifolds near it. -/
theorem isOpen_setOf_isRegularLevel (a : ℝ) :
    IsOpen {M : longManifolds F E d (1 + q) 1 | IsRegularLevel M a} := by
  let V := EuclideanSpace ℝ (Fin (1 + q))
  let T : Set (longManifolds F E d (1 + q) 1 × (V × V)) :=
    {z | z.2 ∈ tangentVectors z.1.1.manifold.1}
  have hT : IsClosed T :=
    isClosed_setOf_mem_tangentVectors (ManifoldSpace.continuous_forget.comp continuous_subtype_val)
  -- the points on the level with an orthonormal frame of the tangent space that lies in the level
  let Z : Set (longManifolds F E d (1 + q) 1 × (V × (Fin d → V))) :=
    {z | (z.1, z.2.1, 0) ∈ T ∧ z.2.1 0 = a ∧ Orthonormal ℝ z.2.2 ∧
      ∀ i, (z.1, z.2.1, z.2.2 i) ∈ T ∧ z.2.2 i 0 = 0}
  have hZ : IsClosed Z := by
    have h0 : Continuous fun x : V => x 0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    simp only [Z, orthonormal_iff_ite, ofPred_and, ofPred_forall]
    exact (hT.preimage (by fun_prop)).inter
      ((isClosed_eq (h0.comp (by fun_prop)) continuous_const).inter
        ((isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_eq (by fun_prop) continuous_const).inter
            (isClosed_iInter fun i => (hT.preimage (by fun_prop)).inter
              (isClosed_eq (h0.comp (by fun_prop)) continuous_const))))
  have hK : IsCompact ((WithLp.toLp 2 '' Metric.closedBall 0 (max 1 |a|)) ×ˢ
      univ.pi fun _ => Metric.closedBall 0 1 : Set (V × (Fin d → V))) :=
    ((isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  refine isOpen_iff_eventually.2 fun M hM => ?_
  have h := hK.eventually_forall_of_forall_eventually (x₀ := M) (P := fun N z => (N, z) ∉ Z)
    fun z _ => hZ.isOpen_compl.mem_nhds ?_
  · filter_upwards [h] with N hN x hx hxa
    by_contra! hv
    let b := (stdOrthonormalBasis ℝ (tangentSpace N.1.manifold.1 x)).reindex
      (finCongr (finrank_tangentSpace N.1.manifold.2.2.2 hx))
    have hb : Orthonormal ℝ fun i => (b i : V) :=
      b.orthonormal.comp_linearIsometry (tangentSpace N.1.manifold.1 x).subtypeₗᵢ
    refine hN (x, fun i => b i) ⟨⟨WithLp.ofLp x, ?_, rfl⟩, fun i _ => ?_⟩
      ⟨⟨hx, zero_mem _⟩, hxa, hb, fun i => ⟨⟨hx, (b i).2⟩, hv _ (b i).2⟩⟩
    · refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
      obtain rfl | hi := eq_or_ne i 0
      · exact (congrArg _ hxa).trans_le (le_max_right _ _)
      · exact (N.2 x hx i (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hi))).le.trans
          (le_max_left _ _)
    · exact mem_closedBall_zero_iff.2 (hb.1 i).le
  · rintro ⟨hx, hxa, hb, hz⟩
    obtain ⟨v, hv, hv0⟩ := hM z.1 hx.1 hxa
    have hle : Submodule.span ℝ (range z.2) = tangentSpace M.1.manifold.1 z.1 := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.2 (range_subset_iff.2 fun i => (hz i).1.2)) ?_
      rw [finrank_span_eq_card hb.linearIndependent, Fintype.card_fin,
        finrank_tangentSpace M.1.manifold.2.2.2 hx.1]
    have hker : Submodule.span ℝ (range z.2) ≤
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (1 + q))).toLinearMap :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => (hz i).2)
    exact hv0 (hker (hle ▸ hv))

/-! ### The map -/

open scoped Simplicial

/-- A continuous family of long manifolds with cuts goes to the family of the manifolds. -/
theorem simplexEquiv_app (x : ((cutsSeq F E d).obj q) _⦋p⦌) (t : stdSimplex ℝ (Fin (p + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (longManifolds F E d (1 + q) 1)) (op ⦋p⦌)
      (((cutsToLongSeq F E d).app q).app _ x) t = (simplexEquiv x t).manifold :=
  rfl

/-- The cut of a manifold with one cut is a regular level of its image. -/
theorem isRegularLevel_app (x : ((cutsSeq F E d).obj q) _⦋0⦌) :
    IsRegularLevel (TopCat.toSSetObj₀Equiv (((cutsToLongSeq F E d).app q).app (op ⦋0⦌) x))
      ((TopCat.toSSetObj₀Equiv (X := TopCat.of (CutManifold F E d q 0)) x).level 0) :=
  (TopCat.toSSetObj₀Equiv (X := TopCat.of (CutManifold F E d q 0)) x).isRegularLevel_level 0

/-- The vertex given by a long manifold and a regular level. -/
noncomputable def cut (M : longManifolds F E d (1 + q) 1) {a : ℝ} (h : IsRegularLevel M a) :
    ((cutsSeq F E d).obj q) _⦋0⦌ :=
  (constCut a).app _ (TopCat.toSSetObj₀Equiv.symm ⟨M, h⟩)

/-- Each vertex is given by a long manifold and a regular level. -/
theorem exists_cut_eq (x : ((cutsSeq F E d).obj q) _⦋0⦌) :
    ∃ (M : longManifolds F E d (1 + q) 1) (a : ℝ) (h : IsRegularLevel M a), cut M h = x :=
  ⟨_, _, (simplexEquiv x (stdSimplex.vertex 0)).isRegularLevel_level 0,
    simplexEquiv.injective (ContinuousMap.ext fun t => by
      rw [Subsingleton.elim t (stdSimplex.vertex 0)]
      exact CutManifold.ext rfl (funext (Fin.forall_fin_one.2 rfl)))⟩

/-- Each long manifold comes from one with cuts. -/
theorem surjective_app :
    Function.Surjective (((cutsToLongSeq F E d).app q).app (op ⦋0⦌)) := fun y =>
  have ⟨_, h⟩ := exists_isRegularLevel (TopCat.toSSetObj₀Equiv y)
  ⟨cut _ h, TopCat.toSSetObj₀Equiv.injective rfl⟩

/-- The empty manifold has many cuts. -/
theorem not_injective_app :
    ¬ Function.Injective (((cutsToLongSeq F E d).app q).app (op ⦋0⦌)) := fun h => by
  let M : longManifolds F E d (1 + q) 1 := ⟨.empty, fun x hx => hx.elim⟩
  have hM (a : ℝ) : IsRegularLevel M a := fun x hx => hx.elim
  have := congrArg (fun x => (simplexEquiv x (stdSimplex.vertex 0)).level 0)
    (@h (cut M (hM 0)) (cut M (hM 1)) rfl)
  exact zero_ne_one this

/-- The cuts of a long manifold lie in one component. -/
theorem mk_cut_eq (M : longManifolds F E d (1 + q) 1) {a b : ℝ} (ha : IsRegularLevel M a)
    (hb : IsRegularLevel M b) : SSet.π₀.mk (cut M ha) = SSet.π₀.mk (cut M hb) := by
  wlog hab : a ≤ b
  · exact (this M hb ha (le_of_not_ge hab)).symm
  let e : ((cutsSeq F E d).obj q) _⦋1⦌ := simplexEquiv.symm (.const _
    ⟨M, ![a, b], Fin.monotone_iff_le_succ.2 fun i => by rwa [Subsingleton.elim i 0],
      Fin.forall_fin_two.2 ⟨ha, hb⟩⟩)
  have h1 : ((cutsSeq F E d).obj q).δ 1 e = cut M ha := simplexEquiv.injective
    (ContinuousMap.ext fun t => CutManifold.ext rfl (funext (Fin.forall_fin_one.2 rfl)))
  have h0 : ((cutsSeq F E d).obj q).δ 0 e = cut M hb := simplexEquiv.injective
    (ContinuousMap.ext fun t => CutManifold.ext rfl (funext (Fin.forall_fin_one.2 rfl)))
  exact h1 ▸ h0 ▸ SSet.π₀.sound (SSet.Edge.mk' e)

/-- The map is a bijection on components. -/
theorem bijective_mapπ₀ : Function.Bijective (SSet.mapπ₀ ((cutsToLongSeq F E d).app q)) := by
  choose a ha using exists_isRegularLevel (F := F) (E := E) (d := d) (q := q)
  -- the component of the cuts of a manifold is constant along paths
  let c (M : longManifolds F E d (1 + q) 1) := SSet.π₀.mk (cut M (ha M))
  have hc (M N) (γ : Path M N) : c M = c N := by
    have : IsLocallyConstant (c ∘ γ.extend) := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      let b := a (γ.extend t)
      have hU : IsOpen (γ.extend ⁻¹' {M | IsRegularLevel M b}) :=
        (isOpen_setOf_isRegularLevel b).preimage γ.continuous_extend
      filter_upwards [(hU.pathComponentIn t).mem_nhds (mem_pathComponentIn_self (ha _))]
        with s ⟨δ, hδ⟩
      let f : Path (X := TopCat.of {M : longManifolds F E d (1 + q) 1 // IsRegularLevel M b})
          ⟨γ.extend t, δ.source ▸ hδ 0⟩ ⟨γ.extend s, δ.target ▸ hδ 1⟩ :=
        { toFun := fun u => ⟨γ.extend (δ u), hδ u⟩
          continuous_toFun := (γ.continuous_extend.comp δ.continuous).subtype_mk _
          source' := by simp
          target' := by simp }
      have := congrArg (SSet.mapπ₀ (constCut b)) (SSet.π₀.sound
        (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm f)))
      exact (mk_cut_eq _ _ _).trans (this.symm.trans (mk_cut_eq _ _ _))
    simpa using this.apply_eq_of_preconnectedSpace 0 1
  refine Function.bijective_iff_has_inverse.2
    ⟨ZerothHomotopy.lift c hc ∘ TopCat.zerothHomotopyEquiv.symm, fun x => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨M, b, h, rfl⟩ := exists_cut_eq x
    exact mk_cut_eq M _ _
  · obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    obtain ⟨M, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective y
    rfl

end Published5.CutsToLongSanity
