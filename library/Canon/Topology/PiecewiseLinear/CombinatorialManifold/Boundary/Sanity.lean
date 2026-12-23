import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Sanity
import Canon.Lemmas.FurtherNotions.LinkInvariance.BoundaryRule
import Canon.Lemmas.SimplicialComplex.Discs

/-!
# Tests for the boundary of a complex

The boundary is a subcomplex whose simplices have dimension below `n`. In every combinatorial
`n`-manifold with boundary it follows the rule of links: a simplex of dimension below `n` lies on
the boundary when its link is a combinatorial ball, and off it when its link is a combinatorial
sphere, and one of the two holds but never both. So a combinatorial manifold has no boundary. In
codimension one the rule holds for every complex: an `(n - 1)`-simplex lies on the boundary exactly
when its link is a point, a combinatorial `0`-ball.

Examples: the boundary of the standard `n`-simplex is the complex of its proper faces, the
boundary of the boundary of a simplex is empty, and the boundary of a path consists of its two
ends. Two combinatorial `2`-manifolds with boundary are computed: a square made of two
triangles, whose boundary consists of the four sides although the ends of the diagonal lie in
both triangles, and the cone over the boundary of a triangle, whose apex is interior. On the
standard simplex and on both discs the boundary is the set of the simplices whose link is a
combinatorial ball of the complementary dimension; the link of the interior vertex of the cone
is a circle, which is no combinatorial `1`-ball.
-/

namespace Geometry.SimplicialComplex.BoundarySanity

open Set BasicSanity

/-! ### The subcomplex, its dimension and the rule of links in codimension one -/

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The boundary is a subcomplex. -/
theorem faces_boundary_subset (K : SimplicialComplex ℝ E) (n : ℕ) :
    (K.boundary n).faces ⊆ K.faces :=
  fun _ ht => ht.1

/-- The simplices of the boundary have at most `n` vertices, that is, dimension below `n`. -/
theorem card_le_of_mem_faces_boundary {K : SimplicialComplex ℝ E} {n : ℕ} {t : Finset E}
    (ht : t ∈ (K.boundary n).faces) : t.card ≤ n := by
  obtain ⟨-, u, -, htu, hcard, -⟩ := ht
  exact hcard ▸ Finset.card_le_card htu

/-- A complex has no boundary as a complex of dimension `0`. -/
theorem faces_boundary_zero (K : SimplicialComplex ℝ E) :
    (K.boundary 0).faces = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_
  obtain ⟨-, u, hu, -, hcard, -⟩ := ht
  rw [Finset.card_eq_zero] at hcard
  exact (K.nonempty_of_mem_faces hu).ne_empty hcard

variable [DecidableEq E]

/-- For every complex and every `n` the boundary follows the rule of links on the simplices of
dimension `n - 1`: a face with `n` vertices belongs to the boundary exactly when its link is a
combinatorial `0`-ball, a single point. -/
theorem mem_faces_boundary_iff_isCombinatorialBall_link (K : SimplicialComplex ℝ E) {n : ℕ}
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = n) :
    s ∈ (K.boundary n).faces ↔ (K.link s).IsCombinatorialBall 0 := by
  rw [isCombinatorialBall_zero_iff]
  have hinsert : ∀ x, s ∪ {x} = insert x s := fun x => by
    rw [Finset.union_comm, ← Finset.insert_eq]
  constructor
  · rintro ⟨-, u, hu, hsu, hucard, w, ⟨hw, huw, hwcard⟩, huniq⟩
    obtain rfl : s = u := Finset.eq_of_subset_of_card_le hsu (by rw [hucard, hcard])
    obtain ⟨a, has, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨huw, by rw [hwcard, hcard]⟩
    refine ⟨a, Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · have hta : ∀ x ∈ t, x = a := by
        intro x hx
        have hxs : x ∉ s := fun h => Finset.disjoint_left.1 ht.2.1 h hx
        have hface : insert x s ∈ K.faces :=
          K.down_closed ht.2.2 (Finset.insert_subset (Finset.mem_union_right _ hx)
            Finset.subset_union_left) (Finset.insert_nonempty _ _)
        have heq := huniq (insert x s) ⟨hface, Finset.subset_insert _ _, by
          rw [Finset.card_insert_of_notMem hxs, hcard]⟩
        have hxmem : x ∈ insert a s := heq ▸ Finset.mem_insert_self x s
        exact (Finset.mem_insert.1 hxmem).resolve_right hxs
      obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces ht.1
      exact Set.mem_singleton_iff.2
        (Finset.eq_singleton_iff_unique_mem.2 ⟨hta x hx ▸ hx, hta⟩)
    · rw [Set.mem_singleton_iff.1 ht]
      refine ⟨K.down_closed hw (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a s))
        (Finset.singleton_nonempty a), Finset.disjoint_singleton_right.2 has, ?_⟩
      rw [hinsert]
      exact hw
  · rintro ⟨a, ha⟩
    have hamem : ({a} : Finset E) ∈ (K.link s).faces := ha ▸ Set.mem_singleton _
    refine ⟨hs, s, hs, Finset.Subset.refl _, hcard, s ∪ {a},
      ⟨hamem.2.2, Finset.subset_union_left, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hamem.2.1, Finset.card_singleton, hcard]
    · rintro w ⟨hw, hsw, hwcard⟩
      obtain ⟨x, hx, rfl⟩ := Finset.exists_eq_insert_iff.2 ⟨hsw, by rw [hwcard, hcard]⟩
      have hxmem : ({x} : Finset E) ∈ (K.link s).faces :=
        ⟨K.down_closed hw (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x s))
          (Finset.singleton_nonempty x), Finset.disjoint_singleton_right.2 hx, by
          rw [hinsert]
          exact hw⟩
      rw [ha] at hxmem
      rw [Finset.singleton_injective (Set.mem_singleton_iff.1 hxmem), hinsert]

/-- In dimension `1` the boundary of any complex follows the rule of links: a simplex belongs
to the boundary exactly when it is a vertex whose link is a combinatorial `0`-ball, that is, a
vertex with exactly one neighbour. -/
theorem mem_faces_boundary_one_iff (K : SimplicialComplex ℝ E) (s : Finset E) :
    s ∈ (K.boundary 1).faces ↔
      s ∈ K.faces ∧ s.card ≤ 1 ∧ (K.link s).IsCombinatorialBall (1 - s.card) := by
  constructor
  · intro h
    have hs := faces_boundary_subset K 1 h
    have hcard : s.card = 1 :=
      le_antisymm (card_le_of_mem_faces_boundary h) (Finset.card_pos.2 (K.nonempty_of_mem_faces hs))
    refine ⟨hs, hcard.le, ?_⟩
    rw [hcard]
    exact (mem_faces_boundary_iff_isCombinatorialBall_link K hs hcard).1 h
  · rintro ⟨hs, hle, hball⟩
    have hcard : s.card = 1 :=
      le_antisymm hle (Finset.card_pos.2 (K.nonempty_of_mem_faces hs))
    rw [hcard] at hball
    exact (mem_faces_boundary_iff_isCombinatorialBall_link K hs hcard).2 hball

end General

/-! ### The rule of links in every dimension -/

section Rule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}
  {n : ℕ}

/-- **The rule of links.** In every combinatorial `n`-manifold with boundary a simplex belongs to
the boundary exactly when it has at most `n` vertices, that is, dimension below `n`, and its link
is a combinatorial ball of dimension `n` minus the number of its vertices. -/
theorem mem_faces_boundary_iff_of_isCombinatorialManifoldWithBoundary
    (hK : K.IsCombinatorialManifoldWithBoundary n) {s : Finset E} (hs : s ∈ K.faces) :
    s ∈ (K.boundary n).faces ↔ s.card ≤ n ∧ (K.link s).IsCombinatorialBall (n - s.card) :=
  (and_iff_right hs).trans
    (FurtherNotions.LinkInvariance.exists_free_iff_isCombinatorialBall_link hK hs)

/-- A simplex of dimension below `n` of a combinatorial `n`-manifold with boundary is interior,
that is, not on the boundary, exactly when its link is a combinatorial sphere. -/
theorem notMem_faces_boundary_iff_of_isCombinatorialManifoldWithBoundary
    (hK : K.IsCombinatorialManifoldWithBoundary n) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card ≤ n) :
    s ∉ (K.boundary n).faces ↔ (K.link s).IsCombinatorialSphere (n - s.card) := by
  rw [mem_faces_boundary_iff_of_isCombinatorialManifoldWithBoundary hK hs, and_iff_right hcard]
  exact ⟨((FurtherNotions.LinkInvariance.card_le_and_link_face hK hs).2 hcard).resolve_right,
    fun h h' => FurtherNotions.LinkInvariance.not_isCombinatorialSphere_of_isCombinatorialBall h' h⟩

/-- A combinatorial manifold, all of whose vertex links are spheres, has no boundary. -/
theorem faces_boundary_of_isCombinatorialManifold (hK : K.IsCombinatorialManifold n) :
    (K.boundary n).faces = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun s hs => ?_
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
  have hmem := (K.boundary n).down_closed hs (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)
  obtain ⟨hle, hball⟩ := (mem_faces_boundary_iff_of_isCombinatorialManifoldWithBoundary
    (isCombinatorialManifoldWithBoundary_of_isCombinatorialManifold hK) hmem.1).1 hmem
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hle
  exact FurtherNotions.LinkInvariance.not_isCombinatorialSphere_of_isCombinatorialBall hball
    (hK.2 v (mem_vertices.2 hmem.1))

end Rule

/-! ### The boundary of a standard realisation -/

section Realisation

variable {ι : Type*} [DecidableEq ι]

/-- In the standard realisation of an abstract complex `P`, a set of basis vectors is a face of
the boundary exactly when its index set is a face of `P` that lies in a face with `n` vertices
contained in exactly one face with `n + 1` vertices. -/
theorem image_single_mem_faces_boundary_onFinsupp (P : PreAbstractSimplicialComplex ι) (n : ℕ)
    (a : Finset ι) :
    (a.image fun i => Finsupp.single i (1 : ℝ)) ∈ ((onFinsupp (𝕜 := ℝ) P).boundary n).faces ↔
      a ∈ P.faces ∧ ∃ b ∈ P.faces, a ⊆ b ∧ b.card = n ∧
        ∃! c, c ∈ P.faces ∧ b ⊆ c ∧ c.card = n + 1 := by
  constructor
  · rintro ⟨ha, u, hu, hau, hcard, w, ⟨hw, huw, hwcard⟩, huniq⟩
    obtain ⟨b, hb, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hu
    obtain ⟨c, hc, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hw
    rw [Finset.card_image_of_injective _ single_one_injective] at hcard hwcard
    rw [Finset.image_subset_image_iff single_one_injective] at hau huw
    refine ⟨(image_single_mem_faces_onFinsupp P a).1 ha, b, hb, hau, hcard, c, ⟨hc, huw, hwcard⟩,
      fun c' hc' => ?_⟩
    refine Finset.image_injective single_one_injective (huniq _ ⟨?_, ?_, ?_⟩)
    · exact (image_single_mem_faces_onFinsupp P c').2 hc'.1
    · exact Finset.image_subset_image hc'.2.1
    · rw [Finset.card_image_of_injective _ single_one_injective]
      exact hc'.2.2
  · rintro ⟨ha, b, hb, hab, hcard, c, ⟨hc, hbc, hccard⟩, huniq⟩
    refine ⟨(image_single_mem_faces_onFinsupp P a).2 ha, b.image fun i => Finsupp.single i (1 : ℝ),
      (image_single_mem_faces_onFinsupp P b).2 hb, Finset.image_subset_image hab, ?_,
      c.image fun i => Finsupp.single i (1 : ℝ),
      ⟨(image_single_mem_faces_onFinsupp P c).2 hc, Finset.image_subset_image hbc, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ single_one_injective]
      exact hcard
    · rw [Finset.card_image_of_injective _ single_one_injective]
      exact hccard
    · rintro w ⟨hw, hbw, hwcard⟩
      obtain ⟨c', hc', rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hw
      rw [Finset.card_image_of_injective _ single_one_injective] at hwcard
      rw [Finset.image_subset_image_iff single_one_injective] at hbw
      rw [huniq c' ⟨hc', hbw, hwcard⟩]

end Realisation

/-! ### Examples -/

section Examples

/-- The boundary of the standard `n`-simplex, of dimension `n`, is the complex of its proper
faces. -/
theorem boundary_stdSimplex (n : ℕ) : (stdSimplex n).boundary n = stdSimplexBoundary n := by
  refine SimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩)
  · obtain ⟨a, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    obtain ⟨ha, b, -, hab, hcard, -⟩ := (image_single_mem_faces_boundary_onFinsupp _ n a).1 ht
    refine (image_single_mem_faces_stdSimplexBoundary n a).2 ⟨ha, fun hu => ?_⟩
    have h := Finset.card_le_card hab
    rw [hu, Finset.card_univ, Fintype.card_fin, hcard] at h
    omega
  · obtain ⟨a, ⟨ha, hne⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    obtain ⟨k, hk⟩ : ∃ k, k ∉ a := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_univ_iff_forall.2 h)
    have hsub : a ⊆ Finset.univ.erase k := fun j hj =>
      Finset.mem_erase.2 ⟨fun h => hk (h ▸ hj), Finset.mem_univ j⟩
    refine (image_single_mem_faces_boundary_onFinsupp _ n a).2 ⟨ha, Finset.univ.erase k,
      ha.mono hsub, hsub, ?_, Finset.univ, ⟨Finset.univ_nonempty, Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      rfl
    · rw [Finset.card_univ, Fintype.card_fin]
    · rintro c ⟨-, -, hc⟩
      exact Finset.eq_univ_of_card c (by rw [hc, Fintype.card_fin])

/-- The boundary of the boundary of the standard `(n + 1)`-simplex, a combinatorial `n`-manifold
without boundary, has no faces: every face with `n` vertices lies in two faces with `n + 1`
vertices. -/
theorem faces_boundary_stdSimplexBoundary (n : ℕ) :
    ((stdSimplexBoundary (n + 1)).boundary n).faces = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun t ht => ?_
  obtain ⟨a, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
  obtain ⟨-, b, -, -, hcard, c, -, huniq⟩ :=
    (image_single_mem_faces_boundary_onFinsupp _ n a).1 ht
  have hcompl : (Finset.univ \ b).card = 2 := by
    rw [Finset.card_univ_sdiff, Fintype.card_fin, hcard]
    omega
  obtain ⟨x, y, hxy, hb⟩ := Finset.card_eq_two.1 hcompl
  have hx : x ∉ b := fun h => by
    have : x ∈ Finset.univ \ b := hb ▸ Finset.mem_insert_self x _
    exact (Finset.mem_sdiff.1 this).2 h
  have hy : y ∉ b := fun h => by
    have : y ∈ Finset.univ \ b := hb ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    exact (Finset.mem_sdiff.1 this).2 h
  have hface : ∀ z, z ∉ b → insert z b ∈ (properFaces (n + 1)).faces ∧ b ⊆ insert z b ∧
      (insert z b).card = n + 1 := by
    intro z hz
    have hc : (insert z b).card = n + 1 := by rw [Finset.card_insert_of_notMem hz, hcard]
    refine ⟨⟨Finset.insert_nonempty z b, fun h => ?_⟩, Finset.subset_insert z b, hc⟩
    rw [h, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have h := (huniq _ (hface x hx)).trans (huniq _ (hface y hy)).symm
  have hxmem : x ∈ insert y b := h ▸ Finset.mem_insert_self x b
  rcases Finset.mem_insert.1 hxmem with hxy' | hxb
  · exact hxy hxy'
  · exact hx hxb

/-- The boundary of the path with two edges consists of its two ends. -/
theorem faces_boundary_onFinsupp_twoEdges :
    ((onFinsupp (𝕜 := ℝ) twoEdges).boundary 1).faces =
      {{Finsupp.single 0 1}, {Finsupp.single 2 1}} := by
  have key : ∀ a : Finset (Fin 3), (a ∈ twoEdges.faces ∧ ∃ b ∈ twoEdges.faces, a ⊆ b ∧
      b.card = 1 ∧ ∃! c, c ∈ twoEdges.faces ∧ b ⊆ c ∧ c.card = 1 + 1) ↔ a = {0} ∨ a = {2} := by
    simp only [twoEdges, Set.mem_ofPred_eq, ExistsUnique]
    decide
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro ht
    obtain ⟨a, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    rcases (key a).1 ((image_single_mem_faces_boundary_onFinsupp _ 1 a).1 ht) with rfl | rfl
    · exact Or.inl (Finset.image_singleton _ _)
    · exact Or.inr (Finset.image_singleton _ _)
  · rintro (rfl | rfl)
    · rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 0]
      exact (image_single_mem_faces_boundary_onFinsupp _ 1 _).2 ((key _).2 (Or.inl rfl))
    · rw [← Finset.image_singleton (fun i : Fin 3 => Finsupp.single i (1 : ℝ)) 2]
      exact (image_single_mem_faces_boundary_onFinsupp _ 1 _).2 ((key _).2 (Or.inr rfl))

end Examples

/-! ### Combinatorial balls among the links -/

section Balls

variable {κ : Type*} [Finite κ] [DecidableEq κ]

/-- A simplex spanned by `m + 1` of the basis vectors is a combinatorial `m`-ball. -/
theorem isCombinatorialBall_onFinsupp_top_map {m : ℕ} {f : Fin (m + 1) → κ}
    (hf : Function.Injective f) :
    IsCombinatorialBall
      (onFinsupp (𝕜 := ℝ) ((⊤ : PreAbstractSimplicialComplex (Fin (m + 1))).map f)) m := by
  obtain ⟨e, -⟩ := exists_plEquiv_onFinsupp_map (⊤ : PreAbstractSimplicialComplex (Fin (m + 1))) hf
  obtain ⟨e', -⟩ := exists_plEquiv_symm e
  exact ⟨e'⟩

/-- A path with two edges along three of the basis vectors is a combinatorial `1`-ball. -/
theorem isCombinatorialBall_onFinsupp_twoEdges_map {f : Fin 3 → κ} (hf : Function.Injective f) :
    (onFinsupp (𝕜 := ℝ) (twoEdges.map f)).IsCombinatorialBall 1 := by
  have hleft : ∀ x : Fin 3 →₀ ℝ,
      Finsupp.lmapDomain ℝ ℝ (Function.invFun f) (Finsupp.lmapDomain ℝ ℝ f x) = x := fun x => by
    rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp,
      (Function.leftInverse_invFun hf).comp_eq_id, Finsupp.mapDomain_id]
  have hinj : InjOn (foldTwoEdges ∘ₗ Finsupp.lmapDomain ℝ ℝ (Function.invFun f))
      (onFinsupp (𝕜 := ℝ) (twoEdges.map f)).space := by
    rw [← image_lmapDomain_space_onFinsupp]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [LinearMap.comp_apply, hleft] at hxy
    rw [injOn_foldTwoEdges hx hy hxy]
  have himg : (foldTwoEdges ∘ₗ Finsupp.lmapDomain ℝ ℝ (Function.invFun f)) ''
      (onFinsupp (𝕜 := ℝ) (twoEdges.map f)).space = (stdSimplex 1).space := by
    rw [← image_lmapDomain_space_onFinsupp, Set.image_image]
    simp only [LinearMap.comp_apply, hleft]
    exact image_foldTwoEdges
  obtain ⟨e, -⟩ := exists_plEquiv_of_linearMap (finite_faces_onFinsupp (twoEdges.map f))
    (finite_faces_stdSimplex_and_boundary 1).1 _ hinj himg
  exact ⟨e⟩

end Balls

section Circle

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [DecidableEq E]

/-- A complex that contains the three sides of a triangle is no combinatorial `1`-ball: under a
piecewise linear homeomorphism to the standard segment the first coordinate would be a
continuous injective function on the triangle, while one of the three corners has its value
between those of the other two, a value that is taken again on the opposite side. -/
theorem not_isCombinatorialBall_one_of_triangle (K : SimplicialComplex ℝ E) {a b c : E}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h1 : {a, b} ∈ K.faces) (h2 : {b, c} ∈ K.faces)
    (h3 : {a, c} ∈ K.faces) : ¬ K.IsCombinatorialBall 1 := by
  rintro ⟨e⟩
  set h : K.space → ℝ := fun x => (e.toFun x : Fin 2 →₀ ℝ) 0 with hh
  have hcont : Continuous h :=
    continuous_of_isPLMap (isPLMap_affineMap_comp e.isPLMap_toFun
      (Finsupp.lapply 0 : (Fin 2 →₀ ℝ) →ₗ[ℝ] ℝ).toAffineMap)
  have hinj : Function.Injective h := by
    intro x y hxy
    refine e.toEquiv.injective (Subtype.ext ?_)
    have hx := ((mem_space_stdSimplex 1 _).1 (e.toFun x).2).2
    have hy := ((mem_space_stdSimplex 1 _).1 (e.toFun y).2).2
    rw [Fin.sum_univ_two] at hx hy
    have h0 : (e.toFun x : Fin 2 →₀ ℝ) 0 = (e.toFun y : Fin 2 →₀ ℝ) 0 := hxy
    ext i
    fin_cases i
    · exact h0
    · show (e.toFun x : Fin 2 →₀ ℝ) 1 = (e.toFun y : Fin 2 →₀ ℝ) 1
      linarith
  have key : ∀ p q r : K.space, ({(p : E), (r : E)} : Finset E) ∈ K.faces →
      ({(q : E)} : Finset E) ∈ K.faces → (q : E) ≠ p → (q : E) ≠ r → h p < h q → h q < h r →
      False := by
    intro p q r hpr hq hqp hqr hlt1 hlt2
    have hseg : ∀ t : unitInterval, AffineMap.lineMap (p : E) (r : E) (t : ℝ) ∈
        convexHull ℝ (({(p : E), (r : E)} : Finset E) : Set E) := by
      intro t
      rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
      exact mem_image_of_mem _ t.2
    let γ : unitInterval → K.space := fun t => ⟨_, K.convexHull_subset_space hpr (hseg t)⟩
    have hγ : Continuous γ :=
      Continuous.subtype_mk (AffineMap.lineMap_continuous.comp continuous_subtype_val) _
    have h0 : γ 0 = p := Subtype.ext (by simp [γ])
    have h1 : γ 1 = r := Subtype.ext (by simp [γ])
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 (hcont.comp hγ)
      (show h q ∈ Icc ((h ∘ γ) 0) ((h ∘ γ) 1) from
        ⟨by simp only [Function.comp_apply, h0]; exact hlt1.le,
          by simp only [Function.comp_apply, h1]; exact hlt2.le⟩)
    have hqt : γ t = q := hinj ht
    have hmem : (q : E) ∈ convexHull ℝ (({(p : E), (r : E)} : Finset E) : Set E) ∩
        convexHull ℝ (({(q : E)} : Finset E) : Set E) :=
      ⟨by rw [← hqt]; exact hseg t, subset_convexHull ℝ _ (by simp)⟩
    have hsub := K.inter_subset_convexHull hpr hq hmem
    have hempty : ((({(p : E), (r : E)} : Finset E) : Set E) ∩ (({(q : E)} : Finset E) : Set E)) =
        ∅ := by
      ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
        mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) hx
      · exact hqp hx.symm
      · exact hqr hx.symm
    rw [hempty, convexHull_empty] at hsub
    exact hsub
  have hface : ∀ {x y : E}, ({x, y} : Finset E) ∈ K.faces → ({x} : Finset E) ∈ K.faces :=
    fun hxy => K.down_closed hxy (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty _)
  have hspace : ∀ {x : E}, ({x} : Finset E) ∈ K.faces → x ∈ K.space := fun hx =>
    K.convexHull_subset_space hx (subset_convexHull ℝ _ (by simp))
  have ha : ({a} : Finset E) ∈ K.faces := hface h1
  have hb : ({b} : Finset E) ∈ K.faces := hface h2
  have hc : ({c} : Finset E) ∈ K.faces := hface (Finset.pair_comm a c ▸ h3)
  set A : K.space := ⟨a, hspace ha⟩
  set B : K.space := ⟨b, hspace hb⟩
  set C : K.space := ⟨c, hspace hc⟩
  have hAB : h A ≠ h B := fun hAB => hab (congrArg Subtype.val (hinj hAB))
  have hBC : h B ≠ h C := fun hBC => hbc (congrArg Subtype.val (hinj hBC))
  have hAC : h A ≠ h C := fun hAC => hac (congrArg Subtype.val (hinj hAC))
  rcases lt_or_gt_of_ne hAB with hAB | hAB <;> rcases lt_or_gt_of_ne hBC with hBC | hBC <;>
    rcases lt_or_gt_of_ne hAC with hAC | hAC
  · exact key A B C h3 hb hab.symm hbc hAB hBC
  · exact absurd (hAB.trans hBC) (not_lt.2 hAC.le)
  · exact key A C B h1 hc hac.symm hbc.symm hAC hBC
  · exact key C A B (Finset.pair_comm b c ▸ h2) ha hac hab hAC hAB
  · exact key B A C h2 ha hab hac hAB hAC
  · exact key B C A (Finset.pair_comm a b ▸ h1) hc hbc.symm hac.symm hBC hAC
  · exact absurd (hBC.trans hAB) (not_lt.2 hAC.le)
  · exact key C B A (Finset.pair_comm a c ▸ h3) hb hbc hab.symm hBC hAB

end Circle

/-- The standard realisation of a complex on a finite vertex type that contains the three sides
of a triangle is no combinatorial `1`-ball. -/
theorem not_isCombinatorialBall_one_onFinsupp_of_triangle {ι : Type*} [Finite ι] [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : {i, j} ∈ P.faces) (h2 : {j, k} ∈ P.faces) (h3 : {i, k} ∈ P.faces) :
    ¬ (onFinsupp (𝕜 := ℝ) P).IsCombinatorialBall 1 := by
  classical
  let φ : (ι →₀ ℝ) ≃ₗ[ℝ] (ι → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ ι
  let _ : TopologicalSpace (ι →₀ ℝ) := TopologicalSpace.induced φ inferInstance
  have hind : Topology.IsInducing φ := ⟨rfl⟩
  have : IsTopologicalAddGroup (ι →₀ ℝ) := topologicalAddGroup_induced φ
  have : ContinuousSMul ℝ (ι →₀ ℝ) :=
    hind.continuousSMul continuous_id fun {c x} => map_smul φ c x
  have : T2Space (ι →₀ ℝ) := Topology.IsEmbedding.t2Space ⟨hind, φ.injective⟩
  have hpair : ∀ x y : ι, (({x, y} : Finset ι).image fun i => Finsupp.single i (1 : ℝ)) =
      {Finsupp.single x 1, Finsupp.single y 1} := fun x y => by
    rw [Finset.image_insert, Finset.image_singleton]
  have hface : ∀ x y : ι, {x, y} ∈ P.faces →
      ({Finsupp.single x 1, Finsupp.single y 1} : Finset (ι →₀ ℝ)) ∈
        (onFinsupp (𝕜 := ℝ) P).faces := fun x y hxy => by
    rw [← hpair]
    exact (image_single_mem_faces_onFinsupp P _).2 hxy
  exact not_isCombinatorialBall_one_of_triangle _ (fun h => hij (single_one_injective h))
    (fun h => hjk (single_one_injective h)) (fun h => hik (single_one_injective h))
    (hface i j h1) (hface j k h2) (hface i k h3)


/-! ### The rule of links on the standard simplex -/

section Links

/-- For the standard `n`-simplex the boundary follows the rule of links: a face belongs to the
boundary exactly when it has at most `n` vertices, that is, dimension below `n`, and its link is
a combinatorial ball of dimension `n` minus the number of its vertices. -/
theorem mem_faces_boundary_stdSimplex_iff (n : ℕ) {s : Finset (Fin (n + 1) →₀ ℝ)}
    (hs : s ∈ (stdSimplex n).faces) :
    s ∈ ((stdSimplex n).boundary n).faces ↔
      s.card ≤ n ∧ ((stdSimplex n).link s).IsCombinatorialBall (n - s.card) := by
  obtain ⟨a, ha, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
  rw [boundary_stdSimplex, image_single_mem_faces_stdSimplexBoundary,
    Finset.card_image_of_injective _ single_one_injective]
  constructor
  · rintro ⟨-, hne⟩
    have hlt : a.card < n + 1 := by
      have h := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)
      rwa [Finset.card_univ, Fintype.card_fin] at h
    have hcompl : aᶜ.card = n - a.card + 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    refine ⟨Nat.lt_succ_iff.1 hlt, ?_⟩
    have hlink : (stdSimplex n).link (a.image fun i => Finsupp.single i (1 : ℝ)) =
        onFinsupp ((⊤ : PreAbstractSimplicialComplex (Fin (n - a.card + 1))).map
          (aᶜ.orderEmbOfFin hcompl)) := by
      rw [show stdSimplex n = onFinsupp ⊤ from rfl, link_onFinsupp]
      refine congrArg _ (PreAbstractSimplicialComplex.ext ?_)
      refine Eq.trans ?_ (image_image_setOf_nonempty (aᶜ.orderEmbOfFin hcompl).injective).symm
      ext t
      rw [Finset.range_orderEmbOfFin]
      constructor
      · rintro ⟨ht, hd, -⟩
        exact ⟨ht, fun x hx => Finset.mem_compl.2 (Finset.disjoint_left.1 hd hx)⟩
      · rintro ⟨ht, hsub⟩
        exact ⟨ht, Finset.disjoint_left.2 fun x hx => Finset.mem_compl.1 (hsub hx),
          ht.mono Finset.subset_union_left⟩
    rw [hlink]
    exact isCombinatorialBall_onFinsupp_top_map (aᶜ.orderEmbOfFin hcompl).injective
  · rintro ⟨hcard, -⟩
    refine ⟨ha, fun hu => ?_⟩
    rw [hu, Finset.card_univ, Fintype.card_fin] at hcard
    omega

end Links

/-! ### A square made of two triangles -/

section Square

set_option synthInstance.maxSize 4096 in
/-- The boundary of the square made of two triangles consists of its four sides and four
corners: the diagonal, which lies in both triangles, is not on the boundary, while its two ends,
which also lie in both triangles, are. -/
theorem image_single_mem_faces_boundary_onFinsupp_twoTriangles (a : Finset (Fin 4)) :
    (a.image fun i => Finsupp.single i (1 : ℝ)) ∈
        ((onFinsupp (𝕜 := ℝ) twoTriangles).boundary 2).faces ↔
      a.Nonempty ∧ (a ⊆ {0, 1} ∨ a ⊆ {0, 2} ∨ a ⊆ {1, 3} ∨ a ⊆ {2, 3}) := by
  rw [image_single_mem_faces_boundary_onFinsupp]
  revert a
  simp only [twoTriangles, Set.mem_ofPred_eq, ExistsUnique]
  decide

/-- The links of the four corners of the square: an edge at the two corners off the diagonal, a
path with two edges at the two ends of the diagonal. -/
theorem link_twoTriangles :
    twoTriangles.link {0} = (⊤ : PreAbstractSimplicialComplex (Fin 2)).map ![1, 2] ∧
      twoTriangles.link {3} = (⊤ : PreAbstractSimplicialComplex (Fin 2)).map ![1, 2] ∧
      twoTriangles.link {1} = twoEdges.map ![0, 2, 3] ∧
      twoTriangles.link {2} = twoEdges.map ![0, 1, 3] := by
  have htop : ∀ x : Finset (Fin 2),
      x ∈ (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces ↔ x.Nonempty := fun x => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_) <;>
    revert t <;>
    simp only [PreAbstractSimplicialComplex.link, PreAbstractSimplicialComplex.map, twoTriangles,
      twoEdges, Set.mem_ofPred_eq, Set.mem_image, htop] <;>
    decide

/-- The square made of two triangles follows the rule of links: a simplex belongs to the
boundary exactly when it has at most two vertices and its link is a combinatorial ball of
dimension `2` minus the number of its vertices. The links of the four corners are an edge or a
path, those of the four sides a point, and the link of the diagonal consists of two points. -/
theorem mem_faces_boundary_onFinsupp_twoTriangles_iff {s : Finset (Fin 4 →₀ ℝ)}
    (hs : s ∈ (onFinsupp (𝕜 := ℝ) twoTriangles).faces) :
    s ∈ ((onFinsupp (𝕜 := ℝ) twoTriangles).boundary 2).faces ↔
      s.card ≤ 2 ∧
        ((onFinsupp (𝕜 := ℝ) twoTriangles).link s).IsCombinatorialBall (2 - s.card) := by
  obtain ⟨a, ha, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
  have hcard : (a.image fun i => Finsupp.single i (1 : ℝ)).card = a.card :=
    Finset.card_image_of_injective _ single_one_injective
  rcases lt_trichotomy a.card 2 with h | h | h
  · have h1 : a.card = 1 := le_antisymm (Nat.lt_succ_iff.1 h) (Finset.card_pos.2 ha.1)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [hcard, h1]
    refine iff_of_true ((image_single_mem_faces_boundary_onFinsupp_twoTriangles {i}).2
      ⟨Finset.singleton_nonempty i, (by decide : ∀ j : Fin 4, ({j} : Finset (Fin 4)) ⊆ {0, 1} ∨
        ({j} : Finset (Fin 4)) ⊆ {0, 2} ∨ ({j} : Finset (Fin 4)) ⊆ {1, 3} ∨
        ({j} : Finset (Fin 4)) ⊆ {2, 3}) i⟩) ⟨one_le_two, ?_⟩
    rw [link_onFinsupp]
    obtain ⟨h0, h3, h1', h2⟩ := link_twoTriangles
    have hi := (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases hi with rfl | rfl | rfl | rfl
    · rw [h0]
      exact isCombinatorialBall_onFinsupp_top_map (by decide)
    · rw [h1']
      exact isCombinatorialBall_onFinsupp_twoEdges_map (by decide)
    · rw [h2]
      exact isCombinatorialBall_onFinsupp_twoEdges_map (by decide)
    · rw [h3]
      exact isCombinatorialBall_onFinsupp_top_map (by decide)
  · rw [hcard, h]
    exact (mem_faces_boundary_iff_isCombinatorialBall_link _ hs (hcard.trans h)).trans
      ⟨fun hb => ⟨le_rfl, hb⟩, fun hb => hb.2⟩
  · refine iff_of_false (fun hb => ?_) (fun hb => ?_)
    · have hle := card_le_of_mem_faces_boundary hb
      rw [hcard] at hle
      omega
    · rw [hcard] at hb
      omega

/-- The square made of two triangles is a combinatorial `2`-manifold with boundary: the link of
each of its four corners is a combinatorial `1`-ball. -/
theorem isCombinatorialManifoldWithBoundary_onFinsupp_twoTriangles :
    (onFinsupp (𝕜 := ℝ) twoTriangles).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => Or.inr ?_⟩
  obtain ⟨i, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  have hmem := (image_single_mem_faces_boundary_onFinsupp_twoTriangles {i}).2
    ⟨Finset.singleton_nonempty i, (by decide : ∀ j : Fin 4, ({j} : Finset (Fin 4)) ⊆ {0, 1} ∨
      ({j} : Finset (Fin 4)) ⊆ {0, 2} ∨ ({j} : Finset (Fin 4)) ⊆ {1, 3} ∨
      ({j} : Finset (Fin 4)) ⊆ {2, 3}) i⟩
  rw [Finset.image_singleton] at hmem
  exact ((mem_faces_boundary_onFinsupp_twoTriangles_iff (mem_vertices.1 hv)).1 hmem).2

end Square

/-! ### A disc with an interior vertex -/

section Cone

set_option synthInstance.maxSize 4096 in
/-- The boundary of the cone over the boundary of a triangle is the boundary of the triangle:
the apex and the three edges at the apex are interior, while the three corners of the base, each
of which lies in two triangles, are on the boundary. -/
theorem image_single_mem_faces_boundary_onFinsupp_conedTriangle (a : Finset (Fin 4)) :
    (a.image fun i => Finsupp.single i (1 : ℝ)) ∈
        ((onFinsupp (𝕜 := ℝ) conedTriangle).boundary 2).faces ↔
      a.Nonempty ∧ a ⊆ {0, 1, 2} ∧ a ≠ {0, 1, 2} := by
  rw [image_single_mem_faces_boundary_onFinsupp]
  revert a
  simp only [conedTriangle, Set.mem_ofPred_eq, ExistsUnique]
  decide

/-- The links of the vertices of the cone: a path with two edges through the apex at the three
corners of the base, and the boundary of the base triangle at the apex. -/
theorem link_conedTriangle :
    conedTriangle.link {0} = twoEdges.map ![1, 3, 2] ∧
      conedTriangle.link {1} = twoEdges.map ![0, 3, 2] ∧
      conedTriangle.link {2} = twoEdges.map ![0, 3, 1] ∧
      conedTriangle.link {3} = (properFaces 2).map ![0, 1, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_) <;>
    revert t <;>
    simp only [PreAbstractSimplicialComplex.link, PreAbstractSimplicialComplex.map, conedTriangle,
      twoEdges, properFaces, Set.mem_ofPred_eq, Set.mem_image] <;>
    decide

/-- The link of the apex of the cone, an interior vertex, is a combinatorial `1`-sphere and no
combinatorial `1`-ball. -/
theorem isCombinatorialSphere_link_apex_conedTriangle :
    ((onFinsupp (𝕜 := ℝ) conedTriangle).link {Finsupp.single 3 1}).IsCombinatorialSphere 1 ∧
      ¬ ((onFinsupp (𝕜 := ℝ) conedTriangle).link {Finsupp.single 3 1}).IsCombinatorialBall 1 := by
  rw [← Finset.image_singleton (fun i : Fin 4 => Finsupp.single i (1 : ℝ)) 3, link_onFinsupp,
    link_conedTriangle.2.2.2]
  constructor
  · obtain ⟨e, -⟩ := exists_plEquiv_onFinsupp_map (properFaces 2) (f := ![(0 : Fin 4), 1, 2])
      (by decide)
    obtain ⟨e', -⟩ := exists_plEquiv_symm e
    rw [IsCombinatorialSphere, stdSimplexBoundary_eq_onFinsupp_properFaces]
    exact ⟨e'⟩
  · have hface : ∀ u : Finset (Fin 3), u.Nonempty ∧ u ≠ Finset.univ →
        u.image ![(0 : Fin 4), 1, 2] ∈ ((properFaces 2).map ![(0 : Fin 4), 1, 2]).faces :=
      fun u hu => ⟨u, hu, rfl⟩
    exact not_isCombinatorialBall_one_onFinsupp_of_triangle _ (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (hface {0, 1} (by decide)) (hface {1, 2} (by decide))
      (hface {0, 2} (by decide))

/-- The cone over the boundary of a triangle follows the rule of links: a simplex belongs to the
boundary exactly when it has at most two vertices and its link is a combinatorial ball of
dimension `2` minus the number of its vertices. The apex, whose link is a circle, and the edges
at the apex, whose links consist of two points, are interior. -/
theorem mem_faces_boundary_onFinsupp_conedTriangle_iff {s : Finset (Fin 4 →₀ ℝ)}
    (hs : s ∈ (onFinsupp (𝕜 := ℝ) conedTriangle).faces) :
    s ∈ ((onFinsupp (𝕜 := ℝ) conedTriangle).boundary 2).faces ↔
      s.card ≤ 2 ∧
        ((onFinsupp (𝕜 := ℝ) conedTriangle).link s).IsCombinatorialBall (2 - s.card) := by
  obtain ⟨a, ha, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
  have hcard : (a.image fun i => Finsupp.single i (1 : ℝ)).card = a.card :=
    Finset.card_image_of_injective _ single_one_injective
  rcases lt_trichotomy a.card 2 with h | h | h
  · have h1 : a.card = 1 := le_antisymm (Nat.lt_succ_iff.1 h) (Finset.card_pos.2 ha.1)
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    rw [hcard, h1]
    obtain ⟨h0, h1', h2, -⟩ := link_conedTriangle
    have hi := (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
    rcases hi with rfl | rfl | rfl | rfl
    · refine iff_of_true ((image_single_mem_faces_boundary_onFinsupp_conedTriangle _).2
        (by decide)) ⟨one_le_two, ?_⟩
      rw [link_onFinsupp, h0]
      exact isCombinatorialBall_onFinsupp_twoEdges_map (by decide)
    · refine iff_of_true ((image_single_mem_faces_boundary_onFinsupp_conedTriangle _).2
        (by decide)) ⟨one_le_two, ?_⟩
      rw [link_onFinsupp, h1']
      exact isCombinatorialBall_onFinsupp_twoEdges_map (by decide)
    · refine iff_of_true ((image_single_mem_faces_boundary_onFinsupp_conedTriangle _).2
        (by decide)) ⟨one_le_two, ?_⟩
      rw [link_onFinsupp, h2]
      exact isCombinatorialBall_onFinsupp_twoEdges_map (by decide)
    · refine iff_of_false (fun hb => ?_) (fun hb => ?_)
      · exact absurd ((image_single_mem_faces_boundary_onFinsupp_conedTriangle _).1 hb)
          (by decide)
      · rw [Finset.image_singleton] at hb
        exact isCombinatorialSphere_link_apex_conedTriangle.2 hb.2
  · rw [hcard, h]
    exact (mem_faces_boundary_iff_isCombinatorialBall_link _ hs (hcard.trans h)).trans
      ⟨fun hb => ⟨le_rfl, hb⟩, fun hb => hb.2⟩
  · refine iff_of_false (fun hb => ?_) (fun hb => ?_)
    · have hle := card_le_of_mem_faces_boundary hb
      rw [hcard] at hle
      omega
    · rw [hcard] at hb
      omega

/-- The cone over the boundary of a triangle is a combinatorial `2`-manifold with boundary: the
link of the apex is a combinatorial `1`-sphere and the links of the three corners of the base
are combinatorial `1`-balls. -/
theorem isCombinatorialManifoldWithBoundary_onFinsupp_conedTriangle :
    (onFinsupp (𝕜 := ℝ) conedTriangle).IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨i, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  by_cases h3 : i = 3
  · subst h3
    exact Or.inl isCombinatorialSphere_link_apex_conedTriangle.1
  · have hmem := (image_single_mem_faces_boundary_onFinsupp_conedTriangle {i}).2
      ⟨Finset.singleton_nonempty i, (by decide : ∀ j : Fin 4, j ≠ 3 →
        ({j} : Finset (Fin 4)) ⊆ {0, 1, 2} ∧ ({j} : Finset (Fin 4)) ≠ {0, 1, 2}) i h3⟩
    rw [Finset.image_singleton] at hmem
    exact Or.inr ((mem_faces_boundary_onFinsupp_conedTriangle_iff (mem_vertices.1 hv)).1 hmem).2

end Cone

end Geometry.SimplicialComplex.BoundarySanity
