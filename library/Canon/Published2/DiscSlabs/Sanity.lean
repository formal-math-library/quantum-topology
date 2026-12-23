/-
Tests for `Canon.Published2.DiscSlabs`: cutting a 3-manifold along properly embedded discs.
-/
import Canon.Lemmas.FurtherTheory.CutAlongSurface.TwoSided
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Unique
import Canon.Lemmas.Links2.DiscSlabs.MeridianSystem
import Canon.Lemmas.Manifold3.CutAlongSurface
import Canon.Manifold3.CutAlong
import Canon.Manifold3.CutAlongSurface.Sanity
import Canon.Manifold3.Hierarchy.Sanity
import Canon.Published2.DiscSlabs

/-!
# Tests for cutting a 3-manifold along discs

* The middle levels of the slabs are disjoint properly embedded discs, and in a 3-manifold the open
  slabs are open.
* If the slabs extend a little beyond their ends, then what is left on removing them is the manifold
  cut along the union of the discs in the sense of `Manifold3.IsCutAlong`.
* If slabs cut the manifold into balls, then some of their discs are a complete system.
* Examples: a slab around the meridian disc of the solid torus leaves a ball; a ball needs no disc.
* Non-examples: there are no slabs in `ℝ³`; the cylinder `D² × [0, 1]` is no slab of itself, as its
  ends lie on the boundary; a slab may not be used twice; without a disc the solid torus is not cut
  into balls; the middle disc cuts the cylinder into balls, but is no meridian disc.
* The solid torus is a ball with two discs of its boundary glued, and a ball is one with nothing
  glued. The discs do not separate such a manifold, so the equatorial disc of the ball is excluded.
-/

namespace Published2.DiscSlabsTests

open Set Topology Metric Manifold3 TopManifold DiscSlabs

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
  {h : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X}

/-- The middle level. -/
def middle : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- The disc in the middle of the slab `i`. -/
def core (h : ι → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) (i : ι) : Set X :=
  range fun z => h i (z, middle)

/-- The discs in the middle of the slabs are properly embedded. -/
theorem isProperDisc_core (hs : IsSlabSystem h) (i : ι) : IsProperDisc (core h i) := by
  refine ⟨fun z => h i (z, middle), (hs.isEmbedding i).comp
    ((IsEmbedding.of_leftInverse (f := Prod.fst) (fun _ => rfl) continuous_fst (by fun_prop))),
    rfl, ?_⟩
  ext z
  exact (Set.ext_iff.1 (hs.preimage_boundary i) (z, middle))

/-- The discs in the middle of different slabs are disjoint. -/
theorem disjoint_core (hs : IsSlabSystem h) {i j : ι} (hij : i ≠ j) :
    Disjoint (core h i) (core h j) :=
  (hs.disjoint hij).mono (range_subset_iff.2 fun _ => mem_range_self _)
    (range_subset_iff.2 fun _ => mem_range_self _)

/-- The two ends of each slab belong to the cut manifold. -/
theorem end_mem_cut (hs : IsSlabSystem h) (i : ι) (z : closedBall (0 : ℂ) 1) {t : Icc (-1 : ℝ) 1}
    (ht : (t : ℝ) = -1 ∨ (t : ℝ) = 1) : h i (z, t) ∈ cut h := by
  simp only [cut, mem_compl_iff, mem_iUnion]
  rintro ⟨j, p, hp, hpt⟩
  obtain rfl : j = i := by
    by_contra hij
    exact disjoint_left.1 (hs.disjoint hij) (mem_range_self p) (hpt ▸ mem_range_self (z, t))
  obtain rfl := (hs.isEmbedding j).injective hpt
  change |(t : ℝ)| < 1 at hp
  rcases ht with ht | ht <;> norm_num [ht] at hp

/-- In a 3-manifold the open slabs are open. -/
theorem isOpen_openSlab (hX : IsTopologicalManifold 3 X) (hs : IsSlabSystem h) (i : ι) :
    IsOpen (h i '' {p | |(p.2 : ℝ)| < 1}) :=
  DiscSlabs.isOpen_openSlab hX hs i

/-- Slabs that cut a compact 3-manifold into balls contain a complete system of meridian discs: the
other discs can be left out. -/
theorem exists_isComplete [CompactSpace X] (hX : IsTopologicalManifold 3 X) (hs : IsSlabSystem h)
    (hb : ∀ x ∈ cut h, Nonempty
      (connectedComponentIn (cut h) x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ s : Set ι, IsComplete fun i : s => h i :=
  DiscSlabs.exists_isComplete hX hs hb

/-- If the slabs extend beyond their ends to disjoint open cylinders, then taking the open slabs
away cuts the manifold along the union of the discs in the middle. -/
theorem isCutAlong_cut [T2Space X] [Finite ι] {c : ι → closedBall (0 : ℂ) 1 × ℝ → X}
    (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hh : ∀ i p, h i p = c i (p.1, p.2)) : IsCutAlong (⋃ i, core h i) (cut h) := by
  let G : (Σ _ : ι, closedBall (0 : ℂ) 1 × ℝ) → X := fun p => c p.1 p.2
  have hG : IsOpenEmbedding G := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_sigma fun i => (hc i).continuous) ?_ (isOpenMap_sigma.2 fun i => (hc i).isOpenMap)
    rintro ⟨i, p⟩ ⟨j, q⟩ hpq
    change c i p = c j q at hpq
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self p) (hpq ▸ mem_range_self q)
    exact congrArg _ ((hc i).injective hpq)
  let g : (Σ _ : ι, closedBall (0 : ℂ) 1) × ℝ → X := G ∘ Homeomorph.sigmaProdDistrib
  have hg : IsOpenEmbedding g := hG.comp Homeomorph.sigmaProdDistrib.isOpenEmbedding
  have hgh : ∀ i (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1), g (⟨i, p.1⟩, p.2) = h i p :=
    fun i p => (hh i p).symm
  have hF : IsClosedEmbedding fun p => g (p, 0) :=
    Continuous.isClosedEmbedding (hg.continuous.comp (by fun_prop))
      fun p q hpq => (Prod.ext_iff.1 (hg.injective hpq)).1
  have hS : range (fun p => g (p, 0)) = ⋃ i, core h i := by
    ext x
    simp only [mem_iUnion, core, mem_range, Sigma.exists]
    exact exists_congr fun i => exists_congr fun z => by rw [← hgh i (z, middle)]; rfl
  let e : (⋃ i, core h i : Set X) ≃ₜ Σ _ : ι, closedBall (0 : ℂ) 1 :=
    (hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS)).symm
  have himage : ∀ A ⊆ Icc (-1 : ℝ) 1, (fun p : (⋃ i, core h i : Set X) × ℝ => g (e p.1, p.2)) ''
      {p | p.2 ∈ A} = ⋃ i, h i '' {p | (p.2 : ℝ) ∈ A} := fun A hA => by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨y, t⟩, ht, rfl⟩
      exact ⟨(e y).1, ((e y).2, ⟨t, hA ht⟩), ht, (hgh _ _).symm⟩
    · rintro ⟨i, p, hp, rfl⟩
      exact ⟨(e.symm ⟨i, p.1⟩, p.2), hp, (congrArg (fun q => g (q, (p.2 : ℝ)))
        (e.apply_symm_apply _)).trans (hgh i p)⟩
  refine ⟨fun p => g (e p.1, p.2), hg.comp (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
    fun x => congrArg Subtype.val (e.symm_apply_apply x), ?_, ?_⟩
  · rw [himage _ subset_rfl]
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    rw [show h i = fun p => c i (p.1, p.2) from funext (hh i),
      show {p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 | (p.2 : ℝ) ∈ Icc (-1 : ℝ) 1} = univ from
        eq_univ_of_forall fun p => p.2.2]
    exact isCompact_univ.image ((hc i).continuous.comp (by fun_prop))
  · rw [himage _ Ioo_subset_Icc_self]
    simp only [cut, abs_lt, mem_Ioo]

/-- A finite union of disjoint properly embedded discs is a surface. -/
theorem isTopologicalManifold_core [T2Space X] (hs : IsSlabSystem h) :
    IsTopologicalManifold 2 (⋃ i, core h i : Set X) := by
  have := hs.finite
  let F : (Σ _ : ι, closedBall (0 : ℂ) 1) → X := fun p => h p.1 (p.2, middle)
  have hF : IsClosedEmbedding F := by
    refine Continuous.isClosedEmbedding (continuous_sigma fun i =>
      (hs.isEmbedding i).continuous.comp (by fun_prop)) ?_
    rintro ⟨i, z⟩ ⟨j, w⟩ hzw
    change h i (z, middle) = h j (w, middle) at hzw
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hs.disjoint hij) (mem_range_self (z, middle))
        (hzw ▸ mem_range_self (w, middle))
    exact congrArg _ (Prod.ext_iff.1 ((hs.isEmbedding i).injective hzw)).1
  have hS : range F = ⋃ i, core h i := by
    ext x
    simp [F, core]
  have hm : IsTopologicalManifold 2 (Σ _ : ι, closedBall (0 : ℂ) 1) := by
    refine isTopologicalManifold_of_forall_exists_chart fun ⟨i, z⟩ => ?_
    obtain ⟨Φ, hΦ⟩ := exists_complexClosedBall_chart z
    have : Nonempty (closedBall (0 : ℂ) 1) := ⟨z⟩
    have hi : IsOpenEmbedding fun z : closedBall (0 : ℂ) 1 =>
        (⟨i, z⟩ : Σ _ : ι, closedBall (0 : ℂ) 1) :=
      IsOpenEmbedding.sigmaMk (σ := fun _ => closedBall (0 : ℂ) 1)
    refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨⟨z, trivial, rfl⟩, ?_⟩
    rw [mem_preimage]
    convert hΦ
    exact (hi.toOpenPartialHomeomorph _).left_inv (mem_univ z)
  exact hm.of_homeomorph (hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS))

/-- If the slabs extend beyond their ends and what is left on taking them away is one ball, then
the manifold is this ball with discs of its boundary glued. -/
theorem exists_isCutBall_core [CompactSpace X] (hX : IsTopologicalManifold 3 X)
    (hs : IsSlabSystem h) {c : ι → closedBall (0 : ℂ) 1 × ℝ → X}
    (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hh : ∀ i p, h i p = c i (p.1, p.2))
    (e : cut h ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    have := hs.finite
    ∃ π, IsCutBall (core h) π := by
  have := hs.finite
  have := hX.t2Space
  obtain ⟨π, hπ⟩ := FurtherTheory.exists_isCutAlongSurface hX (isTopologicalManifold_core hs)
    (isCutAlong_cut hc hd hh)
  exact ⟨π ∘ e.symm, isProperDisc_core hs, fun i j hij => disjoint_core hs hij,
    hπ.of_homeomorph_over e.symm fun _ => rfl⟩

/-! ### Examples -/

/-- The slab around the meridian disc of the solid torus. -/
noncomputable def torusSlab (_ : Unit) (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) :
    closedBall (0 : ℂ) 1 × Circle :=
  (p.1, Circle.exp (Real.pi / 2 * p.2))

/-- The slab runs halfway around the circle. -/
theorem arg_torusSlab (t : Icc (-1 : ℝ) 1) :
    Complex.arg (Circle.exp (Real.pi / 2 * t) : Circle) = Real.pi / 2 * t :=
  Circle.arg_exp (by nlinarith [Real.pi_pos, t.2.1]) (by nlinarith [Real.pi_pos, t.2.2])

/-- It is a product neighbourhood of a properly embedded disc. -/
theorem isSlabSystem_torusSlab : IsSlabSystem torusSlab := by
  refine ⟨inferInstance, fun _ => (Continuous.isClosedEmbedding ?_ fun p q h => ?_).isEmbedding,
    fun i j hij => (hij (Subsingleton.elim i j)).elim, fun _ => ?_⟩
  · unfold torusSlab
    fun_prop
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : Real.pi / 2 * (p.2 : ℝ) = Real.pi / 2 * q.2 :=
      (arg_torusSlab p.2).symm.trans
        ((congrArg (fun z : Circle => Complex.arg z) h2).trans (arg_torusSlab q.2))
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel₀ (by positivity) h3))
  · rw [boundary_solidTorus]
    rfl

/-- The solid torus cut along its meridian disc. -/
theorem cut_torusSlab : cut torusSlab = HierarchySanity.halfTorus := by
  ext ⟨z, w⟩
  simp only [cut, mem_compl_iff, mem_iUnion]
  change ¬ _ ↔ (w : ℂ).re ≤ 0
  have hw : |Complex.arg w| < Real.pi / 2 ↔ 0 < (w : ℂ).re := by
    simp [Complex.abs_arg_lt_pi_div_two_iff]
  rw [← not_lt, not_iff_not, ← hw]
  have hpi : 0 < Real.pi / 2 := by positivity
  constructor
  · rintro ⟨i, p, ht, hp⟩
    rw [← show Circle.exp (Real.pi / 2 * p.2) = w from (Prod.ext_iff.1 hp).2, arg_torusSlab,
      abs_mul, abs_of_pos hpi]
    exact mul_lt_of_lt_one_right hpi ht
  · intro hlt
    have ht : |Complex.arg w / (Real.pi / 2)| < 1 := by
      rwa [abs_div, abs_of_pos hpi, div_lt_one hpi]
    refine ⟨(), (z, ⟨_, abs_le.1 ht.le⟩), ht, Prod.ext rfl ?_⟩
    change Circle.exp (Real.pi / 2 * (Complex.arg w / (Real.pi / 2))) = w
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]

/-- The centre of the slab is taken away. -/
theorem centre_notMem_cut :
    ((⟨0, mem_closedBall_self zero_le_one⟩, 1) : closedBall (0 : ℂ) 1 × Circle) ∉
      cut torusSlab := by
  rw [cut_torusSlab]
  exact fun h => absurd (show (1 : ℝ) ≤ 0 from h) (by norm_num)

/-- The end of the slab is left. -/
theorem end_mem_cut_torusSlab : torusSlab () (⟨0, mem_closedBall_self zero_le_one⟩,
    ⟨1, by norm_num, le_rfl⟩) ∈ cut torusSlab :=
  end_mem_cut isSlabSystem_torusSlab () _ (Or.inr rfl)

/-- The disc in the middle of the slab is the meridian disc. -/
theorem torusSlab_image (i : Unit) :
    torusSlab i '' {p | (p.2 : ℝ) = 0} = SolidTorus.spanningDisc := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨p, hp, h⟩
    have hp0 : (p.2 : ℝ) = 0 := hp
    exact (Prod.ext_iff.1 h).2.symm.trans (by simp [torusSlab, hp0])
  · rintro rfl
    exact ⟨(z, middle), rfl, Prod.ext rfl (by simp [torusSlab, middle])⟩

/-- A single meridian disc cuts the solid torus into a ball. -/
theorem isComplete_torusSlab : IsComplete torusSlab := by
  refine ⟨isSlabSystem_torusSlab, fun i => ?_, fun x hx => ?_⟩
  · rw [torusSlab_image]
    exact SolidTorus.isEssentialDisc_spanningDisc
  rw [cut_torusSlab] at hx ⊢
  obtain ⟨e⟩ := HierarchySanity.nonempty_halfTorus_homeomorph_ball
  rw [HierarchySanity.connectedComponentIn_eq HierarchySanity.isClosed_halfTorus isClosed_empty
    (by simp) (by simp) (HierarchySanity.isPreconnected_of_homeomorph_ball e) hx]
  exact ⟨e⟩

/-- A ball needs no disc. -/
theorem isComplete_ball (k : Empty → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 →
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) : IsComplete k := by
  refine ⟨⟨inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, fun i => i.elim,
    fun x _ => ?_⟩
  have hk : cut k = univ := by simp [cut]
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  rw [hk, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact ⟨Homeomorph.Set.univ _⟩

/-! ### Non-examples -/

/-- There is no slab in Euclidean space, which has no boundary. -/
theorem not_isSlabSystem_euclideanSpace
    (k : Unit → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsSlabSystem k := fun hk => by
  have h : k () (⟨1, by simp⟩, middle) ∈ boundary 3 (EuclideanSpace ℝ (Fin 3)) :=
    (Set.ext_iff.1 (hk.preimage_boundary ()) (⟨1, by simp⟩, middle)).2 (by simp)
  rwa [boundary_euclideanSpace] at h

/-- The cylinder `D² × [0, 1]` is no slab of itself: its ends lie on its boundary. -/
theorem not_isSlabSystem_cylinder
    (e : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 ≃ₜ closedBall (0 : ℂ) 1 × unitInterval) :
    ¬ IsSlabSystem fun _ : Unit => e := fun hk => by
  let g := (Homeomorph.refl (closedBall (0 : ℂ) 1)).prodCongr (iccHomeoI (-1 : ℝ) 1 (by norm_num))
  have h := hk.preimage_boundary ()
  rw [preimage_boundary e, ← preimage_boundary g, boundary_closedBall_prod_unitInterval] at h
  have h0 := (Set.ext_iff.1 h (⟨0, by simp⟩, ⟨-1, by norm_num, by norm_num⟩)).1
    (Or.inr (Or.inl (Subtype.ext (by simp [g]))))
  simp at h0

/-- A slab may not close up: its ends are disjoint. -/
theorem not_isSlabSystem_closed :
    ¬ IsSlabSystem fun (_ : Unit) (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) =>
      (p.1, Circle.exp (Real.pi * p.2)) := fun hk => by
  have h := (hk.isEmbedding ()).injective
    (a₁ := (⟨0, by simp⟩, ⟨-1, by norm_num, by norm_num⟩))
    (a₂ := (⟨0, by simp⟩, ⟨1, by norm_num, by norm_num⟩))
    (Prod.ext rfl (Circle.ext (by simp [Circle.coe_exp])))
  have h1 := congrArg Subtype.val (Prod.ext_iff.1 h).2
  norm_num at h1

/-- There are finitely many slabs. -/
theorem not_isSlabSystem_nat (k : ℕ → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) :
    ¬ IsSlabSystem k := fun hk =>
  have := hk.finite
  not_finite ℕ

/-- A slab may not be used twice. -/
theorem not_isSlabSystem_twice (k : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X) :
    ¬ IsSlabSystem fun _ : Bool => k := fun hk =>
  disjoint_left.1 (hk.disjoint Bool.false_ne_true) (mem_range_self (⟨0, by simp⟩, middle))
    (mem_range_self _)

/-- Without a disc the solid torus is not cut into balls. -/
theorem not_isComplete_solidTorus (k : Empty → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 →
    closedBall (0 : ℂ) 1 × Circle) : ¬ IsComplete k := by
  rintro ⟨-, -, h⟩
  have hk : cut k = univ := by simp [cut]
  obtain ⟨e⟩ := h (⟨0, mem_closedBall_self zero_le_one⟩, 1) (hk ▸ mem_univ _)
  have : ConnectedSpace Circle := Circle.connectedSpace
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  refine HierarchySanity.not_nonempty_solidTorus_homeomorph_ball
    ⟨((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr ?_)).trans e⟩
  rw [hk, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- The slab around the middle disc of the cylinder `D² × [0, 1]`. -/
noncomputable def midSlab (_ : Unit) (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) :
    closedBall (0 : ℂ) 1 × unitInterval :=
  (p.1, ⟨1 / 2 + p.2 / 4, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

/-- It leaves two slices of the cylinder, which are balls. -/
theorem cut_midSlab : cut midSlab = HierarchySanity.cylinderSlabs := by
  ext ⟨z, t⟩
  simp only [cut, mem_compl_iff, mem_iUnion]
  change ¬ _ ↔ (t : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (t : ℝ)
  rw [← not_lt, ← not_lt, ← not_and_or, not_iff_not]
  constructor
  · rintro ⟨i, p, hp, h⟩
    have ht : 1 / 2 + (p.2 : ℝ) / 4 = t := congrArg Subtype.val (Prod.ext_iff.1 h).2
    obtain ⟨h1, h2⟩ := abs_lt.1 (mem_ofPred.1 hp)
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(), (z, ⟨4 * t - 2, by linarith, by linarith⟩),
      show |4 * (t : ℝ) - 2| < 1 from abs_lt.2 ⟨by linarith, by linarith⟩,
      Prod.ext rfl (Subtype.ext (show 1 / 2 + (4 * (t : ℝ) - 2) / 4 = t by ring))⟩

/-- The middle disc of the cylinder is no meridian disc: its circle bounds the top of the cylinder
with the upper half of the side. -/
theorem not_isComplete_midSlab : ¬ IsComplete midSlab := by
  rintro ⟨-, h, -⟩
  have hz (z : closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hm (z : closedBall (0 : ℂ) 1) : 0 < max (1 / 2) ‖(z : ℂ)‖ := lt_max_of_lt_left one_half_pos
  have hn (z : closedBall (0 : ℂ) 1) :
      ‖(max (1 / 2) ‖(z : ℂ)‖)⁻¹ • (z : ℂ)‖ = (max (1 / 2) ‖(z : ℂ)‖)⁻¹ * ‖(z : ℂ)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hm z).le)]
  have hn1 (z : closedBall (0 : ℂ) 1) (hz : 1 / 2 ≤ ‖(z : ℂ)‖) :
      ‖(max (1 / 2) ‖(z : ℂ)‖)⁻¹ • (z : ℂ)‖ = 1 := by
    rw [hn, max_eq_right hz, inv_mul_cancel₀ (by linarith)]
  let f (z : closedBall (0 : ℂ) 1) : boundary 3 (closedBall (0 : ℂ) 1 × unitInterval) :=
    ⟨(⟨(max (1 / 2) ‖(z : ℂ)‖)⁻¹ • (z : ℂ), by
        rw [mem_closedBall_zero_iff, hn, inv_mul_le_one₀ (hm z)]
        exact le_max_right _ _⟩,
      ⟨min 1 (3 / 2 - ‖(z : ℂ)‖), le_min zero_le_one (by linarith [hz z]), min_le_left _ _⟩), by
      rw [boundary_closedBall_prod_unitInterval]
      rcases le_total (1 / 2) ‖(z : ℂ)‖ with h | h
      · exact Or.inl (hn1 z h)
      · exact Or.inr (Or.inr (Subtype.ext (min_eq_left (by linarith))))⟩
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 => (max (1 / 2) ‖(z : ℂ)‖)⁻¹ • (z : ℂ) :=
    ((continuous_const.max continuous_subtype_val.norm).inv₀ fun z => (hm z).ne').smul
      continuous_subtype_val
  refine (h ()).2 ⟨f, (Continuous.isClosedEmbedding ?_ fun z w hzw => ?_).isEmbedding, ?_⟩
  · exact ((hc.subtype_mk _).prodMk (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _
  · have h1 := congrArg (fun p => (p.1.1 : ℂ)) hzw
    have h2 := congrArg (fun p => (p.1.2 : ℝ)) hzw
    simp only [f] at h1 h2
    have key : max (1 / 2) ‖(z : ℂ)‖ = max (1 / 2) ‖(w : ℂ)‖ := by
      have (r : ℝ) : max (1 / 2) r = 3 / 2 - min 1 (3 / 2 - r) := by
        rcases le_total (1 / 2) r with h | h
        · rw [max_eq_right h, min_eq_right (by linarith)]; ring
        · rw [max_eq_left h, min_eq_left (by linarith)]; ring
      rw [this, this, h2]
    rw [key] at h1
    exact Subtype.ext (smul_right_injective ℂ (inv_ne_zero (hm w).ne') h1)
  · have h1 (z : closedBall (0 : ℂ) 1) (t : Icc (-1 : ℝ) 1) (hz : ‖(z : ℂ)‖ = 1)
        (ht : (t : ℝ) = 0) : midSlab () (z, t) = f z := by
      have hm1 : max (1 / 2) ‖(z : ℂ)‖ = 1 := by rw [hz]; norm_num
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change (z : ℂ) = (max (1 / 2) ‖(z : ℂ)‖)⁻¹ • (z : ℂ)
        rw [hm1, inv_one, one_smul]
      · simp [f, midSlab, hz, ht]
        norm_num
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, ⟨0, by norm_num⟩), rfl, h1 z _ hz rfl⟩
    · rintro ⟨⟨z, t⟩, ht, hp⟩
      have hb : midSlab () (z, t) ∈ boundary 3 (closedBall (0 : ℂ) 1 × unitInterval) := hp ▸ p.2
      have ht : (t : ℝ) = 0 := ht
      rw [boundary_closedBall_prod_unitInterval] at hb
      have hz : ‖(z : ℂ)‖ = 1 := hb.resolve_right fun h => h.elim
        (fun h => by norm_num [midSlab, ht] at h; norm_num [Subtype.ext_iff] at h)
        fun h => by norm_num [midSlab, ht] at h; norm_num [Subtype.ext_iff] at h
      exact ⟨z, hz, Subtype.ext ((h1 z t hz ht).symm.trans hp)⟩

/-! ### Balls with discs glued -/

/-- The solid torus is a ball with two discs of its boundary glued. -/
theorem exists_isCutBall_solidTorus :
    ∃ π, IsCutBall (fun _ : Unit => {p : closedBall (0 : ℂ) 1 × Circle | p.2 = 1}) π := by
  obtain ⟨e⟩ := HierarchySanity.nonempty_cylinder_homeomorph_ball zero_lt_one
  let f := e.symm.trans (Homeomorph.Set.prod _ _)
  refine ⟨CutAlongSurfaceSanity.closeUp ∘ f, fun _ => SolidTorus.isProperDisc_spanningDisc,
    fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
  rw [iUnion_const]
  exact CutAlongSurfaceSanity.isCutAlongSurface_meridianDisc.of_homeomorph_over f fun _ => rfl

/-- A ball is one with no discs glued. -/
theorem isCutBall_id : IsCutBall (fun i : Empty => i.elim)
    (id : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → _) := by
  refine ⟨fun i => i.elim, fun i => i.elim, ?_⟩
  rw [iUnion_of_empty]
  exact ⟨inferInstance, isTopologicalManifold_closedBall, continuous_id, Function.surjective_id,
    Function.injective_id.injOn, by simp, by simp, fun x => ⟨univ, Filter.univ_mem, injOn_id _⟩⟩

/-- The empty set is no disc. -/
theorem not_isCutBall_empty {π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} :
    ¬ IsCutBall (fun _ : Unit => (∅ : Set X)) π := by
  rintro ⟨hD, -, -⟩
  obtain ⟨f, -, hf, -⟩ := hD ()
  exact (hf ▸ mem_range_self (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1) :
    f _ ∈ (∅ : Set X))

/-- A disc may not be used twice. -/
theorem not_isCutBall_twice {D : Set X} {π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} :
    ¬ IsCutBall (fun _ : Bool => D) π := by
  rintro ⟨hD, hd, -⟩
  obtain ⟨f, -, hf, -⟩ := hD true
  have hx : f ⟨0, mem_closedBall_self zero_le_one⟩ ∈ D :=
    (show range f = D from hf) ▸ mem_range_self _
  exact disjoint_left.1 (hd Bool.false_ne_true) hx hx

/-- The discs do not separate. -/
theorem isPreconnected_compl [Finite ι] {D : ι → Set X}
    {π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (h : IsCutBall D π) :
    IsPreconnected (⋃ i, D i)ᶜ := by
  obtain ⟨-, -, -, -, hc, hs, -, hb, -, -⟩ := h
  have hO : IsPreconnected (boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, boundary_closedBall]
    convert! (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isPreconnected
    ext x
    simp only [mem_image, mem_compl_iff, mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, mem_closedBall_zero_iff, mem_ball_zero_iff]
    exact ⟨fun ⟨h, h'⟩ => lt_of_le_of_ne h h', fun h => ⟨h.le, h.ne⟩⟩
  rw [← image_preimage_eq (⋃ i, D i)ᶜ hs]
  exact (hO.subset_closure (compl_subset_compl.2 hb) fun x _ =>
    dense_compl_boundary_of_forall_exists_chart (fun x =>
      isTopologicalManifold_closedBall.exists_halfSpace_chart x) x).image π hc.continuousOn

/-- Over each disc lie two discs of the boundary sphere, which the map glues to each other. -/
theorem exists_two_discs [T2Space X] [Finite ι] {D : ι → Set X}
    {π : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (h : IsCutBall D π) (i : ι) :
    ∃ s t : closedBall (0 : ℂ) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsEmbedding s ∧ IsEmbedding t ∧ Disjoint (range s) (range t) ∧
        range s ∪ range t = π ⁻¹' D i ∧ (∀ z, π (s z) = π (t z)) ∧
          ∀ z, ‖(s z).1‖ = 1 ∧ ‖(t z).1‖ = 1 := by
  obtain ⟨hD, -, hπ⟩ := h
  have hsub : D i ⊆ ⋃ i, D i := subset_iUnion D i
  have hb : ∀ x, π x ∈ D i → ‖x.1‖ = 1 := fun x hx => by
    have h := hπ.2.2.2.2.2.1 (hsub hx)
    rwa [boundary_closedBall] at h
  have cov := hπ.isCoveringMap_preimage hπ.isClosed
  obtain ⟨f, hf, hr, -⟩ := hD i
  have hfS : ∀ z, f z ∈ ⋃ i, D i := fun z => hsub (hr ▸ mem_range_self z)
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  let g : C(closedBall (0 : ℂ) 1, (⋃ i, D i : Set X)) :=
    ⟨fun z => ⟨f z, hfS z⟩, hf.continuous.subtype_mk _⟩
  let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨a, b, hab, hfib⟩ := ncard_eq_two.1 (hπ.2.2.2.2.2.2.1 _ (hfS z₀))
  have hlift : ∀ c, π c = f z₀ → ∃ s : closedBall (0 : ℂ) 1 → _, IsEmbedding s ∧ s z₀ = c ∧
      ∃ hs : ∀ z, π (s z) = f z, Continuous fun z => (⟨s z, by rw [mem_preimage, hs]; exact hfS z⟩ :
        π ⁻¹' ⋃ i, D i) := fun c hc => by
    obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := cov.existsUnique_continuousMap_lifts g z₀
      ⟨c, by rw [mem_preimage, hc]; exact hfS z₀⟩ (Subtype.ext hc)
    have hs' : ∀ z, π (s z).1 = f z := fun z => congrArg Subtype.val (congrFun hs z)
    refine ⟨fun z => (s z).1, ?_, congrArg Subtype.val hs₀, hs', s.continuous⟩
    exact ((continuous_subtype_val.comp s.continuous).isClosedEmbedding fun z w hzw =>
      hf.injective ((hs' z).symm.trans ((congrArg π hzw).trans (hs' w)))).isEmbedding
  obtain ⟨s, hse, hs₀, hs, hsc⟩ := hlift a ((Set.ext_iff.1 hfib a).2 (Or.inl rfl))
  obtain ⟨t, hte, ht₀, ht, htc⟩ := hlift b ((Set.ext_iff.1 hfib b).2 (Or.inr rfl))
  have hne : ∀ z, s z ≠ t z := fun z hz => hab (by
    have h := cov.eq_of_comp_eq hsc htc (funext fun w => Subtype.ext ((hs w).trans (ht w).symm)) z
      (Subtype.ext hz)
    rw [← hs₀, ← ht₀]
    exact congrArg Subtype.val (congrFun h z₀))
  have hfD : ∀ z, f z ∈ D i := fun z => hr ▸ mem_range_self z
  refine ⟨s, t, hse, hte, ?_, ?_, fun z => (hs z).trans (ht z).symm, fun z =>
    ⟨hb _ ((hs z).symm ▸ hfD z), hb _ ((ht z).symm ▸ hfD z)⟩⟩
  · rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    obtain rfl : w = z := hf.injective ((ht w).symm.trans ((congrArg π hw).trans (hs z)))
    exact hne w hw.symm
  · ext x
    constructor
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · rw [mem_preimage, hs, ← hr]; exact mem_range_self z
      · rw [mem_preimage, ht, ← hr]; exact mem_range_self z
    · intro hx
      obtain ⟨z, hz⟩ : π x ∈ range f := hr ▸ hx
      obtain ⟨c, d, hcd, hfib⟩ := ncard_eq_two.1 (hπ.2.2.2.2.2.2.1 _ (hfS z))
      have hmem : ∀ y, π y = f z → y = c ∨ y = d := fun y hy => (Set.ext_iff.1 hfib y).1 hy
      have hx' : x = s z ∨ x = t z := by
        rcases hmem (s z) (hs z) with h | h <;> rcases hmem (t z) (ht z) with h' | h'
        · exact absurd (h.trans h'.symm) (hne z)
        · rw [h, h']
          exact hmem x hz.symm
        · rw [h, h']
          exact (hmem x hz.symm).symm
        · exact absurd (h.trans h'.symm) (hne z)
      exact hx'.imp (fun h => ⟨z, h.symm⟩) fun h => ⟨z, h.symm⟩

end Published2.DiscSlabsTests
