import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyPoints
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.RoundRegion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# The class of a planar cobordism in a round region

In a ball less smaller balls a loop off the graph is pushed into the interior, where the meridians
generate, and two base points in the lower half are joined there. So the class of a decorated
cobordism that lies planar in such a region is the only one that gives the meridians the degrees
of the colours and vanishes on paths between base points in the lower half.

## Main results

* `Canon.DecoratedCobordism.IsPlanarIn.hom_ext`
* `Canon.DecoratedCobordism.IsPlanarIn.eq_omega`
* `Canon.DecoratedCobordism.IsPants.eq_omega`
* `Canon.DecoratedCobordism.IsPants.map_omega_eq`
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff unitInterval

namespace Canon.DecoratedCobordism.IsPlanarIn

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
  {R : RoundRegion} {ι : M.Carrier → E3}

variable (hι : M.IsPlanarIn R.closed ι)
include hι

/-- The map into space is a local diffeomorphism at inner points. -/
lemma isLocalDiffeomorphAt {x : M.Carrier} (hx : (collarModel 2).IsInteriorPoint x) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ ι x := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint hx Filter.univ_mem
    hι.1.contMDiffOn ⟨hι.2.2.1 x, ?_⟩
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = finrank ℝ E3 := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (collarModel 2) (𝓡 3) ι x : _ →L[ℝ] E3).toLinearMap) hfin).1 (hι.2.2.1 x)

/-- A point off the boundary goes into the open region. -/
lemma mem_inner {x : M.Carrier} (hx : x ∉ (collarModel 2).boundary M.Carrier) :
    ι x ∈ R.inner := by
  have hl := hι.isLocalDiffeomorphAt
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx)
  rw [← R.interior_closed, mem_interior_iff_mem_nhds]
  obtain ⟨Φ, hxΦ, hΦ⟩ := hl
  refine Filter.mem_of_superset (Φ.open_target.mem_nhds (hΦ hxΦ ▸ Φ.map_source hxΦ)) ?_
  intro y hy
  rw [← hι.2.2.2.2.1]
  exact ⟨_, (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)⟩

/-- The coupons go into the open region. -/
lemma coupon_mem_inner (c : Fin M.graph.numCoupons) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    ι (M.graph.coupon c p) ∈ R.inner := by
  refine hι.mem_inner fun hb => ?_
  have hend : ∀ f, ∀ q, Sum.elim (fun i => M.bordism.inFace (S.point i).proj)
      (fun i => M.bordism.outFace (T.point i).proj) (M.endEquiv f) = q →
      q ≠ M.graph.coupon c p := by
    rintro f q rfl he
    obtain ⟨⟨i, b⟩, hib⟩ := M.graph.endpoint.surjective (Sum.inr f)
    refine M.graph.end_notMem_coupon i b f hib c ⟨p, hp, ?_⟩
    have hm := M.isMarkedEnd i b f hib
    rcases hf : M.endEquiv f with j | j <;> rw [hf] at hm he
    · exact (hm.1.2.1.trans he).symm
    · exact (hm.1.2.1.trans he).symm
  rcases M.image_inter_boundary.le ⟨.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩), hb⟩ with
    ⟨_, ⟨j, rfl⟩, e⟩ | ⟨_, ⟨j, rfl⟩, e⟩
  · exact hend (M.endEquiv.symm (.inl j)) _ rfl (by simpa using e)
  · exact hend (M.endEquiv.symm (.inr j)) _ rfl (by simpa using e)

/-- What lies in the open region off the image of a set, in space. -/
private abbrev innerPart (ι : M.Carrier → E3) (R : RoundRegion) (G : Set M.Carrier) : Set E3 :=
  (ι '' G ∪ R.innerᶜ)ᶜ

/-- The map back from the closed region. -/
lemma exists_back : ∃ back : C(↥R.closed, M.Carrier), ∀ y, ι (back y) = y := by
  set Φ := (hι.1.continuous.isClosedEmbedding hι.2.1).isEmbedding.toHomeomorph
  have hmem : ∀ y : ↥R.closed, y.1 ∈ range ι := fun y => hι.2.2.2.2.1.ge y.2
  exact ⟨⟨fun y => Φ.symm ⟨y.1, hmem y⟩,
    Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
    fun y => congrArg Subtype.val (Φ.apply_symm_apply ⟨y.1, hmem y⟩)⟩

/-- What lies in the open region off the image of a set goes back off the set. -/
lemma exists_backComplement (G : Set M.Carrier) :
    ∃ g : C(↥(ι '' G ∪ R.innerᶜ)ᶜ, ↥Gᶜ), ∀ y, ι (g y).1 = y.1 := by
  obtain ⟨back, hback⟩ := hι.exists_back
  have hc : ∀ y : ↥(innerPart ι R G), y.1 ∈ R.closed := fun y =>
    R.inner_subset_closed (not_not.1 fun h => y.2 (.inr h))
  exact ⟨⟨fun y => ⟨back ⟨y, hc y⟩, fun hy => y.2 (.inl ⟨_, hy, hback _⟩)⟩,
    (back.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩,
    fun y => hback _⟩

/-- A compact family off a compact set is moved into the open region off that set. -/
private lemma exists_pushed {G : Set M.Carrier} (hG : IsCompact G) {Y : Type} [TopologicalSpace Y]
    [CompactSpace Y] (f : C(Y, ↥Gᶜ)) :
    ∃ t₀ > 0, t₀ ≤ R.margin ∧ ∀ t ∈ Ioc 0 t₀,
      ∃ H : C(I × Y, ↥Gᶜ), ∀ s y, ι (H (s, y)).1 = R.retract (s * t) (ι (f y).1) := by
  obtain ⟨back, hback⟩ := hι.exists_back
  have hclosed : IsClosed (ι '' G) := (hG.image hι.1.continuous).isClosed
  obtain ⟨t₀, h0, htm, hoff, -⟩ := R.exists_push (A := range fun y => ι (f y).1)
    (isCompact_range (hι.1.continuous.comp (continuous_subtype_val.comp f.continuous)))
    (by rintro _ ⟨y, rfl⟩; exact hι.2.2.2.2.1.le ⟨_, rfl⟩) hclosed
    (disjoint_left.2 <| by
      rintro _ ⟨y, rfl⟩ hy
      exact (f y).2 (hι.2.1.mem_set_image.1 hy))
  refine ⟨t₀, h0, htm, fun t ht => ?_⟩
  have hu : ∀ q : I × Y, (q.1 : ℝ) * t ∈ Icc 0 t₀ := fun q =>
    ⟨mul_nonneg q.1.2.1 ht.1.le, (mul_le_of_le_one_left ht.1.le q.1.2.2).trans ht.2⟩
  have hm : ∀ q : I × Y, R.retract (q.1 * t) (ι (f q.2).1) ∈ R.closed \ ι '' G :=
    fun q => hoff _ (hu q) _ ⟨q.2, rfl⟩
  have hc : Continuous fun q : I × Y => R.retract (q.1 * t) (ι (f q.2).1) :=
    R.continuousOn_retract.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
        (hι.1.continuous.comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))))
      fun q => ⟨⟨(hu q).1, (hu q).2.trans htm⟩, R.ne_holeCentre (hι.2.2.2.2.1.le ⟨_, rfl⟩)⟩
  exact ⟨⟨fun q => ⟨back ⟨_, (hm q).1⟩, fun hy => (hm q).2 ⟨_, hy, hback _⟩⟩,
    (back.continuous.comp (hc.subtype_mk _)).subtype_mk _⟩, fun s y => hback _⟩

/-- The end of a push lies in the open region off the set. -/
private lemma pushed_mem {G : Set M.Carrier} {t : ℝ} (ht : 0 < t) (htm : t ≤ R.margin)
    {z w : ↥Gᶜ} (hw : ι w.1 = R.retract t (ι z.1)) : ι w.1 ∈ innerPart ι R G := by
  rintro (h | h)
  · exact w.2 (hι.2.1.mem_set_image.1 h)
  · exact h (hw ▸ R.retract_mem_inner ht htm (R.ne_holeCentre (hι.2.2.2.2.1.le ⟨_, rfl⟩)))

/-- The first homology off a compact set comes from the open region, when that part is path
connected. -/
lemma surjective_backComplement {K : Set M.Carrier} (hKc : IsCompact K)
    [PathConnectedSpace ↥(ι '' K ∪ R.innerᶜ)ᶜ] (G : C(↥(ι '' K ∪ R.innerᶜ)ᶜ, ↥Kᶜ))
    (hG : ∀ y, ι (G y).1 = y.1) :
    Surjective (singularHomologyMap 1 G) := by
  have hrange := hι.2.2.2.2.1
  have hinj : Injective ι := hι.2.1
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(innerPart ι R K))
  have hjoin : ∀ z : ↥Kᶜ, ∃ y, Joined z (G y) := fun z => by
    obtain ⟨t, ht, htm, hH⟩ := hι.exists_pushed hKc (ContinuousMap.const PUnit.{1} z)
    obtain ⟨H, hH⟩ := hH t ⟨ht, le_rfl⟩
    have h1 : ι (H (1, PUnit.unit)).1 = R.retract t (ι z.1) := by simpa using hH 1 PUnit.unit
    refine ⟨⟨_, hι.pushed_mem ht htm h1⟩, ⟨(⟨⟨fun s => H (s, PUnit.unit), by fun_prop⟩,
      Subtype.ext (hinj ?_), Subtype.ext (hinj ?_)⟩ : Path z (G ⟨_, hι.pushed_mem ht htm h1⟩))⟩⟩
    · show ι (H (0, PUnit.unit)).1 = _
      rw [hH]
      simpa using R.retract_zero (hrange.le ⟨z.1, rfl⟩)
    · rw [hG]
  have : PathConnectedSpace ↥Kᶜ :=
    { nonempty := ⟨G y₀⟩
      joined := fun z z' => by
        obtain ⟨y, hy⟩ := hjoin z
        obtain ⟨y', hy'⟩ := hjoin z'
        exact hy.trans (((PathConnectedSpace.joined y y').map G.continuous).trans hy'.symm) }
  intro c
  obtain ⟨a, rfl⟩ := (EulerSpider.bijective_hurewiczHom (x := G y₀)).2 c
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.toMul
  obtain rfl : abelianizedClass g = a := congrArg Additive.ofMul hg
  obtain ⟨l, rfl⟩ : ∃ l, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) = g :=
    Quotient.inductionOn g fun p => ⟨p, rfl⟩
  obtain ⟨t₀, ht₀, htm, hH⟩ := hι.exists_pushed hKc l.toContinuousMap
  have hy₀ : y₀.1 ∈ R.inner := not_not.1 fun h => y₀.2 (.inr h)
  obtain ⟨t₁, ht₁, ht₁m, hfix, -⟩ := R.exists_fix (isCompact_singleton (x := y₀.1))
    (singleton_subset_iff.2 hy₀)
  set τ := min t₀ t₁
  have hτ : 0 < τ := lt_min ht₀ ht₁
  have hτm : τ ≤ R.margin := (min_le_left _ _).trans htm
  obtain ⟨H, hH⟩ := hH τ ⟨hτ, min_le_left _ _⟩
  have hfix' : ∀ u, 0 ≤ u → u ≤ τ → R.retract u y₀.1 = y₀.1 := fun u hu hu' =>
    R.retract_eq_self hu (hu'.trans (min_le_right _ _)) ht₁m
      (R.ne_holeCentre (R.inner_subset_closed hy₀)) (hfix _ rfl)
  have hP : ∀ v, ι (H (1, v)).1 ∈ innerPart ι R K := fun v =>
    hι.pushed_mem hτ hτm (z := l v) (by simpa using hH 1 v)
  have hbase : ∀ (s : I) v, v = 0 ∨ v = 1 → ι (H (s, v)).1 = y₀.1 := fun s v hv => by
    have : l v = G y₀ := by rcases hv with rfl | rfl; exacts [l.source, l.target]
    rw [hH, show ι (l.toContinuousMap v).1 = y₀.1 from
      (congrArg (fun z : ↥Kᶜ => ι z.1) this).trans (hG y₀)]
    exact hfix' _ (mul_nonneg s.2.1 hτ.le) (mul_le_of_le_one_left hτ.le s.2.2)
  let p : Path y₀ y₀ :=
    { toFun := fun v => ⟨ι (H (1, v)).1, hP v⟩
      continuous_toFun := (hι.1.continuous.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _
      source' := Subtype.ext (hbase 1 0 (.inl rfl))
      target' := Subtype.ext (hbase 1 1 (.inr rfl)) }
  refine ⟨hurewiczHom y₀ (abelianizedClass (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk p))), ?_⟩
  rw [singularHomologyMap_hurewiczHom_loop]
  congr 3
  refine Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.symm
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun v => Subtype.ext (hinj ?_)
      map_one_left := fun v => Subtype.ext (hinj ?_)
      prop' := fun u v hv => Subtype.ext (hinj ?_) }⟩
  · rw [hH]
    simpa using R.retract_zero (hrange.le ⟨(l v).1, rfl⟩)
  · exact (hG (p v)).symm
  · have hv' : v = 0 ∨ v = 1 := by simpa using hv
    have : l v = G y₀ := by rcases hv' with rfl | rfl; exacts [l.source, l.target]
    exact (hbase u v hv').trans
      ((congrArg (fun z : ↥Kᶜ => ι z.1) this).trans (hG y₀)).symm

/-- An inner point of a strand goes into the open region. -/
private lemma curve_mem_inner (e : M.graph.Strand) {t : ℝ}
    (ht : t ∈ interior (M.graph.domain e)) : ι (M.graph.curve e t) ∈ R.inner := by
  refine hι.mem_inner fun hb => ?_
  have hend : ∀ q, ∃ i b, (M.graph.edge i ((b : Fin 2) : ℕ)).proj =
      Sum.elim (fun j => M.bordism.inFace (S.point j).proj)
        (fun j => M.bordism.outFace (T.point j).proj) q := fun q => by
    obtain ⟨⟨i, b⟩, hib⟩ := M.graph.endpoint.surjective (.inr (M.endEquiv.symm q))
    have hm := M.isMarkedEnd i b _ hib
    rw [Equiv.apply_symm_apply] at hm
    rcases q with j | j <;> exact ⟨i, b, hm.1.2.1⟩
  have hne : ∀ i (b : Fin 2), M.graph.curve e t ≠ (M.graph.edge i ((b : ℕ) : ℝ)).proj := by
    intro i b he
    rcases e with j | j
    · exact M.graph.loop_ne_edge j i t ((b : ℕ) : ℝ) (by fin_cases b <;> simp) he
    · have hio : t ∈ Ioo (0 : ℝ) 1 := interior_Icc.le ht
      have h2 := congrArg Prod.snd (M.graph.injOn_edge (x₁ := (j, t))
        (x₂ := (i, ((b : ℕ) : ℝ))) (Ioo_subset_Icc_self hio) (by fin_cases b <;> simp) he)
      simp only at h2
      fin_cases b <;> simp at h2 <;> linarith [hio.1, hio.2]
  rcases M.image_inter_boundary.le
    ⟨.inl (mem_iUnion.2 ⟨e, t, interior_subset ht, rfl⟩), hb⟩ with
    ⟨_, ⟨j, rfl⟩, e'⟩ | ⟨_, ⟨j, rfl⟩, e'⟩
  · obtain ⟨i, b, hib⟩ := hend (.inl j)
    exact hne i b (e'.symm.trans hib.symm)
  · obtain ⟨i, b, hib⟩ := hend (.inr j)
    exact hne i b (e'.symm.trans hib.symm)

variable (hb : ∀ x ∈ (collarModel 2).boundary M.Carrier, ι x ∉ R.inner)
include hb

/-- A meridian in space of the image of a strand is a meridian of the strand. -/
lemma isMeridianLoop_back (e : M.graph.Strand) {D : Set ℝ} (hD : D ⊆ M.graph.domain e)
    {X : Set M.Carrier} {K : Set E3} (hKeq : ι '' X = K) (G : C(↥(K ∪ R.innerᶜ)ᶜ, ↥Xᶜ))
    (hG : ∀ y, ι (G y).1 = y.1) {γ : C(Circle, ↥(K ∪ R.innerᶜ)ᶜ)}
    (hγ : IsMeridianLoop (standardOrientation 3) (K ∪ R.innerᶜ)
      (fun t => ι (M.graph.curve e t)) D γ) :
    IsMeridianLoop M.bordism.orientation X (M.graph.curve e) D (G.comp γ) := by
  subst hKeq
  obtain ⟨back, hback⟩ := hι.exists_back
  have hinj : Injective ι := hι.2.1
  obtain ⟨φ, hloc, hφi, hφo, hK, ⟨s, hs, hsc, hax⟩, hw⟩ := hγ
  have hφin : ∀ x, φ x ∈ R.inner := fun x => by
    by_contra hx
    obtain ⟨h0, h1⟩ := (hK x).1 (.inr hx)
    have hx' : x = !₂[0, 0, x 2] := by ext i; fin_cases i <;> simp [h0, h1]
    rw [hx', (hax _).2] at hx
    refine hx (hι.curve_mem_inner e ?_)
    rcases e with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · show s (x 2) ∈ interior (Icc (0 : ℝ) 1)
      rw [interior_Icc]
      exact ⟨lt_of_le_of_lt (hD (hax (x 2 - 1)).1).1 (hs (by linarith)),
        lt_of_lt_of_le (hs (show x 2 < x 2 + 1 by linarith)) (hD (hax _).1).2⟩
  have hφc : Continuous φ := (IsLocalDiffeomorph.contMDiff hloc).continuous
  let φ' : E3 → M.Carrier := fun x => back ⟨φ x, R.inner_subset_closed (hφin x)⟩
  have hφ' : ∀ x, ι (φ' x) = φ x := fun x => hback _
  have hφ'c : Continuous φ' := back.continuous.comp (hφc.subtype_mk _)
  have hint : ∀ x, (collarModel 2).IsInteriorPoint (φ' x) := fun x =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hx =>
      hb _ hx ((hφ' x).symm ▸ hφin x)
  have hcomp : ι ∘ φ' = φ := funext hφ'
  have hloc' : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ φ' x := fun x =>
    (hι.isLocalDiffeomorphAt (hint x)).of_comp hφ'c.continuousAt (hcomp ▸ hloc x)
  refine ⟨φ', hloc', fun a b hab => hφi (by rw [← hφ' a, hab, hφ']),
    fun x => ?_, fun x => ?_, ⟨s, hs, hsc, fun z => ⟨(hax z).1, hinj ?_⟩⟩, fun w => hinj ?_⟩
  · refine PreservesOrientationAt.of_comp_left (g := ι) (f := φ') (hι.2.2.2.1 _) ?_
      ((hι.isLocalDiffeomorphAt (hint x)).mdifferentiableAt (by simp))
      ((hloc' x).mdifferentiableAt (by simp))
    rw [hcomp]
    exact hφo x
  · rw [← hK, ← hφ' x]
    exact ⟨fun hx => .inl ⟨_, hx, rfl⟩, fun hx => hinj.mem_set_image.1
      (hx.resolve_right (not_not.2 ((hφ' x).symm ▸ hφin x)))⟩
  · rw [hφ', (hax z).2]
  · show ι (G (γ w)).1 = ι (φ' _)
    rw [hG, hφ', hw]

/-- A homomorphism on the first homology of the complement is determined by its values on the
meridians. -/
theorem hom_ext {A : Type*} [AddCommGroup A] {χ χ' : singularHomology 1 M.Complement →+ A}
    (h : ∀ (e : M.graph.Strand) (γ : C(Circle, M.Complement)),
      IsMeridianLoop M.bordism.orientation M.graph.image (M.graph.curve e) (M.graph.domain e) γ →
        χ (loopHomologyClass γ) = χ' (loopHomologyClass γ)) : χ = χ' := by
  obtain ⟨T', hT'⟩ : ∃ T', M.graph.map hι.1 hι.2.1 hι.2.2.1 = T' := ⟨_, rfl⟩
  have himg : T'.image = ι '' M.graph.image := hT' ▸ M.graph.image_map _ _ _
  have hcp : T'.couponImage ⊆ R.inner := by
    subst hT'
    rintro _ hx
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hι.coupon_mem_inner c hp
  have hsc := fun Z (hZ : Set.Finite Z) (hZi : Z ⊆ R.inner) =>
    R.isSimplyConnected_inner_diff hZ hZi
  have : PathConnectedSpace ↥(innerPart ι R M.graph.image) :=
    isPathConnected_iff_pathConnectedSpace.1
    (show IsPathConnected (ι '' M.graph.image ∪ R.innerᶜ)ᶜ from
      himg ▸ T'.isPathConnected_compl_image_union R.isOpen_inner hsc hcp)
  obtain ⟨G, hG⟩ := hι.exists_backComplement M.graph.image
  have key : ∀ K, ι '' M.graph.image = K → ∀ G : C(↥(K ∪ R.innerᶜ)ᶜ, M.Complement),
      (∀ y, ι (G y).1 = y.1) →
        χ.comp (singularHomologyMap 1 G) = χ'.comp (singularHomologyMap 1 G) := by
    intro K hK G hG
    obtain rfl : K = T'.image := hK.symm.trans himg.symm
    refine T'.hom_ext_meridians_region R.isOpen_inner hsc hcp ?_ fun e γ hγ => ?_
    · subst hT'
      intro i b f hf
      refine hb (M.graph.edge i ((b : ℕ) : ℝ)).proj ?_
      have hm := M.isMarkedEnd i b f hf
      rcases hq : M.endEquiv f with j | j <;> rw [hq] at hm <;> rw [hm.1.2.1]
      exacts [M.bordism.inFace_mem_boundary _, M.bordism.outFace_mem_boundary _]
    · rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        singularHomologyMap_loopHomologyClass]
      obtain ⟨e', hdom, hcurve⟩ : ∃ e' : M.graph.Strand, T'.domain e = M.graph.domain e' ∧
          T'.curve e = fun t => ι (M.graph.curve e' t) := by
        subst hT'
        exact ⟨e, rfl, funext fun t => M.graph.curve_map _ _ _ e t⟩
      rw [hdom, hcurve] at hγ
      exact h e' _ (isMeridianLoop_back hι hb e' Subset.rfl hK G hG hγ)
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := hι.surjective_backComplement M.graph.isCompact_image G hG z
  exact DFunLike.congr_fun (key _ rfl G hG) w

/-- The class is the only one with the degrees of the colours on the meridians and no value on
paths between base points in the lower half, when the base points are there. -/
theorem eq_omega (h0 : R.centre 2 = 0) (hh : ∀ i, R.holeCentre i 2 = 0)
    (hbase : ∀ p ∈ M.basePoints, ι p 2 ≤ 0)
    (hcol : ∀ e g g', UnrolledWeightModule.weightDegree g (M.graph.strandColour e) →
      UnrolledWeightModule.weightDegree g' (M.graph.strandColour e) → g = g')
    {ω' : RelativeCohomologyOne M.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' M.basePoints)}
    (hm : ∀ (e : M.graph.Strand) (γ : C(Circle, M.Complement)),
      IsMeridianLoop M.bordism.orientation M.graph.image (M.graph.curve e) (M.graph.domain e) γ →
        UnrolledWeightModule.weightDegree
          (RelativeCohomologyOne.toHomologyHom ω' (loopHomologyClass γ))
          (M.graph.strandColour e))
    (hl : ∀ (p q : M.Complement) (γ : Path p q) (hp : p.1 ∈ M.basePoints)
      (hq : q.1 ∈ M.basePoints), (∀ t, ι (γ t).1 2 ≤ 0) →
        RelativeCohomologyOne.pathValue γ hp hq ω' = 0) :
    ω' = M.omega := by
  have hhom : RelativeCohomologyOne.toHomologyHom ω' =
      RelativeCohomologyOne.toHomologyHom M.omega :=
    hι.hom_ext hb fun e γ hγ => hcol e _ _ (hm e γ hγ) (M.omega_meridian e γ hγ)
  refine sub_eq_zero.1 (RelativeCohomologyOne.eq_zero_of_joined _
    (by rw [map_sub, hhom, sub_self]) fun p hp q hq _ => ?_)
  have hι' := hι
  obtain ⟨-, -, -, -, hrange, himage, -, hzero⟩ := hι
  obtain ⟨P, hP⟩ := (R.isPathConnected_lowerHalf h0 hh).joinedIn (ι p.1)
    ⟨hrange.le ⟨_, rfl⟩, hbase _ hp⟩ (ι q.1) ⟨hrange.le ⟨_, rfl⟩, hbase _ hq⟩
  set Φ := (hι'.1.continuous.isClosedEmbedding hι'.2.1).isEmbedding.toHomeomorph
  have hPr : ∀ t, P t ∈ range ι := fun t => hrange.ge (hP t).1
  have hPι : ∀ t, ι (Φ.symm ⟨P t, hPr t⟩) = P t := fun t =>
    congrArg Subtype.val (Φ.apply_symm_apply ⟨P t, hPr t⟩)
  let γ : Path p q :=
    { toFun := fun t => ⟨Φ.symm ⟨P t, hPr t⟩, fun hx => by
        have := (himage _ hx).2
        rw [hPι] at this
        exact not_le.2 this (hP t).2⟩
      continuous_toFun := (Φ.symm.continuous.comp (P.continuous.subtype_mk _)).subtype_mk _
      source' := Subtype.ext (hι'.2.1 ((hPι 0).trans P.source))
      target' := Subtype.ext (hι'.2.1 ((hPι 1).trans P.target)) }
  have hlow : ∀ t, ι (γ t).1 2 ≤ 0 := fun t => (hPι t).symm ▸ (hP t).2
  exact ⟨γ, by rw [map_sub, hl p q γ hp hq hlow, hzero p q γ hp hq hlow, sub_self]⟩

end Canon.DecoratedCobordism.IsPlanarIn

namespace Canon

/-- A non-zero weight module has one degree only. -/
lemma UnrolledWeightModule.weightDegree_inj {r : ℕ} [r.AtLeastTwo] {X : UnrolledWeightModule r}
    [Nontrivial X.obj] {g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : weightDegree g X)
    (h' : weightDegree g' X) : g = g' := by
  obtain ⟨μ, hμ⟩ : ∃ μ, UnrolledQuantumGroup.weightSpace X.obj μ ≠ ⊥ := by
    by_contra! hall
    exact bot_ne_top ((iSup_eq_bot.2 hall).symm.trans X.property.1)
  exact (h μ hμ).symm.trans (h' μ hμ)

/-- The ball of radius four without the unit balls about `(∓2, 0, 0)`. -/
def RoundRegion.pants : RoundRegion where
  numHoles := 2
  centre := 0
  radius := 4
  holeCentre := ![!₂[-2, 0, 0], !₂[2, 0, 0]]
  holeRadius _ := 1
  radius_pos := by norm_num
  holeRadius_pos _ := one_pos
  inside i := by
    fin_cases i <;>
      norm_num [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two,
        show √(4 : ℝ) = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  apart i j hij := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | norm_num [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Matrix.cons_val_two,
          Real.lt_sqrt]

lemma RoundRegion.closed_pants : RoundRegion.pants.closed =
    Metric.closedBall 0 4 \ (Metric.ball !₂[-2, 0, 0] 1 ∪ Metric.ball !₂[2, 0, 0] 1) := by
  ext x
  simp [RoundRegion.closed, RoundRegion.pants]

namespace DecoratedCobordism

open DecoratedSurface (gradingSphere gradingColour)

variable {r : ℕ} [r.AtLeastTwo]

private lemma nontrivial_gradingColour (k : ℤ) (j : Fin 3) :
    Nontrivial (gradingColour r k j).obj := by
  fin_cases j
  · exact inferInstanceAs (Nontrivial (Fin r → ℂ))
  · exact inferInstanceAs (Nontrivial ℂ)
  · exact inferInstanceAs (Nontrivial (Fin r → ℂ))

/-- With one end of every edge free, the edges of pants have colours of grading spheres. -/
theorem exists_edgeColour {k l n : ℤ}
    {M : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)}
    (hfree : ∀ i b c, M.graph.endpoint (i, b) = Sum.inl c →
      ∃ e, M.graph.endpoint (i, Equiv.swap 0 1 b) = Sum.inr e) (i : Fin M.graph.numEdges) :
    ∃ k' j, M.graph.edgeColour i = gradingColour r k' j := by
  obtain ⟨b, f, hf⟩ : ∃ b f, M.graph.endpoint (i, b) = Sum.inr f := by
    rcases hb : M.graph.endpoint (i, 0) with c | f
    · exact ⟨_, hfree i 0 c hb⟩
    · exact ⟨0, f, hb⟩
  have hm := M.isMarkedEnd i b f hf
  rcases hq : M.endEquiv f with a | a <;> rw [hq] at hm
  · rw [hm.1.1]
    show ∃ k' j, Sum.elim (gradingSphere r k).colour (gradingSphere r l).colour
      (finSumFinEquiv.symm a) = _
    rcases finSumFinEquiv.symm a with b | b <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, hm.1.1⟩

/-- The class of pants lying in space is the only one with the degrees of the colours on the
meridians and no value on paths between base points in the lower half. -/
theorem IsPants.eq_omega {k l n : ℤ}
    {M : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} (hM : M.IsPants k l) {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hι : M.IsPlanarIn (Metric.closedBall 0 4 \
      (Metric.ball !₂[-2, 0, 0] 1 ∪ Metric.ball !₂[2, 0, 0] 1)) ι)
    (hl₁ : ∀ x, ι (M.bordism.inFace (Sum.inl x)) = !₂[-2, 0, 0] + Subtype.val x)
    (hr₁ : ∀ x, ι (M.bordism.inFace (Sum.inr x)) = !₂[2, 0, 0] + Subtype.val x)
    (ho : ∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    {ω' : RelativeCohomologyOne M.Complement (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Subtype.val ⁻¹' M.basePoints)}
    (hm : ∀ (e : M.graph.Strand) (γ : C(Circle, M.Complement)),
      IsMeridianLoop M.bordism.orientation M.graph.image (M.graph.curve e) (M.graph.domain e) γ →
        UnrolledWeightModule.weightDegree
          (RelativeCohomologyOne.toHomologyHom ω' (loopHomologyClass γ))
          (M.graph.strandColour e))
    (hl : ∀ (p q : M.Complement) (γ : Path p q) (hp : p.1 ∈ M.basePoints)
      (hq : q.1 ∈ M.basePoints), (∀ t, ι (γ t).1 2 ≤ 0) →
        RelativeCohomologyOne.pathValue γ hp hq ω' = 0) :
    ω' = M.omega := by
  obtain ⟨-, -, hloops, -, -, -, hfree, -⟩ := hM
  rw [← RoundRegion.closed_pants] at hι
  refine hι.eq_omega ?_ rfl (fun i => by fin_cases i <;> rfl) ?_ ?_ hm hl
  · intro x hx
    rw [M.bordism.boundary_eq] at hx
    have hn : ∀ v : UnitSphere 2, ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 := fun v =>
      mem_sphere_zero_iff_norm.1 v.2
    rcases hx with ⟨⟨y, u⟩, rfl : u = 0, rfl⟩ | ⟨⟨y, u⟩, rfl : u = 0, rfl⟩
    · rcases y with y | y <;> intro h <;> have h' := (RoundRegion.pants.mem_inner.1 h).2
      · have := h' ⟨0, two_pos⟩
        rw [show ι (M.bordism.inCollar (Sum.inl y, 0)) = _ from hl₁ y] at this
        simp [RoundRegion.pants, dist_eq_norm] at this
        exact this.ne' (hn y)
      · have := h' ⟨1, one_lt_two⟩
        rw [show ι (M.bordism.inCollar (Sum.inr y, 0)) = _ from hr₁ y] at this
        simp [RoundRegion.pants, dist_eq_norm] at this
        exact this.ne' (hn y)
    · intro h
      have := (RoundRegion.pants.mem_inner.1 h).1
      rw [show ι (M.bordism.outCollar (y, 0)) = _ from ho y] at this
      simp [RoundRegion.pants, dist_eq_norm, norm_smul] at this
      exact this.ne (hn y)
  · rintro p (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · show ι (M.bordism.inFace (Sum.map _ _ (finSumFinEquiv.symm i))) 2 ≤ 0
      rcases finSumFinEquiv.symm i with a | a
      · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hl₁ _)).trans_le
          (by simp [gradingSphere, SphereCurves.southPole])
      · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hr₁ _)).trans_le
          (by simp [gradingSphere, SphereCurves.southPole])
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (ho _)).trans_le
        (by simp [gradingSphere, SphereCurves.southPole])
  · rintro (i | i)
    · exact (Fin.cast hloops i).elim0
    obtain ⟨k', j, hj⟩ := exists_edgeColour hfree i
    have : Nontrivial (M.graph.edgeColour i).obj := hj.symm ▸ nontrivial_gradingColour k' j
    exact fun g g' h h' => UnrolledWeightModule.weightDegree_inj
      (X := M.graph.edgeColour i) h h'

/-- A diffeomorphism that carries the graph of pants to a planar graph and takes the lower half
into the lower half pulls the class of the second cobordism back to that of the pants. -/
theorem IsPants.map_omega_eq {k l n : ℤ}
    {M : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} (hM : M.IsPants k l) {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hι : M.IsPlanarIn (Metric.closedBall 0 4 \
      (Metric.ball !₂[-2, 0, 0] 1 ∪ Metric.ball !₂[2, 0, 0] 1)) ι)
    (hl₁ : ∀ x, ι (M.bordism.inFace (Sum.inl x)) = !₂[-2, 0, 0] + Subtype.val x)
    (hr₁ : ∀ x, ι (M.bordism.inFace (Sum.inr x)) = !₂[2, 0, 0] + Subtype.val x)
    (ho : ∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    {S' T' : DecoratedSurface r} {N : DecoratedCobordism S' T'}
    {D : Set (EuclideanSpace ℝ (Fin 3))} {ι' : N.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hι' : N.IsPlanarIn D ι') (φ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N.Carrier)
    (hφ : IsOrientationPreserving M.bordism.orientation N.bordism.orientation φ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy φ M.graph N.graph)
    (hlow : ∀ x, ι x 2 ≤ 0 → ι' (φ x) 2 ≤ 0) (f : C(M.Complement, N.Complement))
    (h : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' N.basePoints))
    (hf : ∀ p, (f p : N.Carrier) = φ p) :
    RelativeCohomologyOne.map f h N.omega = M.omega := by
  refine hM.eq_omega hι hl₁ hr₁ ho (fun e γ hγ => ?_) fun p q γ hp hq hγ => ?_
  · obtain ⟨e', ρ, hρ, hρc, hD, hcol, hcurve⟩ := hc.exists_strand e
    rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass, ← hcol]
    refine N.omega_meridian e' _ (hγ.map_isLocalDiffeomorph φ.isLocalDiffeomorph φ.injective hφ
      (fun x => ?_) hρ hρc hD hcurve fun w => hf (γ w))
    rw [← hc.image_eq]
    exact φ.injective.mem_set_image
  · rw [RelativeCohomologyOne.pathValue_map]
    exact hι'.2.2.2.2.2.2.2 _ _ _ _ _ fun t => (hf (γ t)).symm ▸ hlow _ (hγ t)

end DecoratedCobordism

end Canon

end
