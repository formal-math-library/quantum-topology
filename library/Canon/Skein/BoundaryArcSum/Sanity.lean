/-
Tests for the disjoint unions of marked surfaces with boundary arcs and of their embeddings.
-/
import Canon.Skein.BoundaryArcSum
import Canon.Skein.BoundaryArcCategory
import Canon.Skein.BoundaryArcSurface.Sanity

/-!
# Tests for disjoint unions of marked surfaces with boundary arcs

The marked annuli and discs and the embeddings between them are those of the tests of
`Canon.Skein.BoundaryArcSurface`.

* Disjoint unions of marked surfaces: the boundary arcs of a disjoint union are those of the two
  surfaces, so the union of surfaces with `m` and `n` boundary arcs has `m + n` of them, the
  union of the bigon and the triangle has five, the union of a surface and the triangle three
  more than the surface, and the unions of two and of three triangles six and nine; some
  disjoint union has a boundary arc in its second surface; the two inclusions preserve
  orientation; the boundary is the union of the two boundaries; a disjoint union of two marked
  surfaces with a point is not connected.
* Disjoint unions of embeddings: the map is the disjoint union of the two maps; an arc of a
  summand is sent into an arc of the same summand, as by the embedding of this summand, and
  into no arc of the other summand; the order is that of each summand, and arcs of different
  summands are not comparable; the disjoint union is compatible with composites.
* The two embeddings of the punctured bigon into the punctured monogon, which put its two arcs
  in the two different orders: their disjoint union keeps the order of each summand, and the
  disjoint union of the first with itself is a different embedding with the same map.
* Associativity, unit and identities: the re-bracketing of a disjoint union of three marked
  surfaces and its inverse are embeddings, and re-bracketing carries the disjoint union
  `(f ⊔ g) ⊔ h` of three embeddings to `f ⊔ (g ⊔ h)`, orders included; a marked surface
  without points is a unit for the disjoint union; the disjoint union of two identity
  embeddings is the identity embedding.
-/

namespace Skein.BoundaryArcSumSanity

universe u

open scoped Manifold ContDiff Topology

open Set Manifold MarkedDisc BoundaryArcSurface Surface.CutExamples BoundaryArcSurfaceSanity

/-! ### Disjoint unions of marked surfaces -/

/-- The boundary arcs of a disjoint union are the boundary arcs of the two surfaces: a map into
the disjoint union is a boundary arc exactly when it is a boundary arc of one of the two
surfaces, followed by the inclusion of this surface. -/
theorem mem_arcs_sum_iff (M N : BoundaryArcSurface.{u}) (c : unitInterval → M ⊕ N) :
    c ∈ (M.sum N).arcs ↔ (∃ a ∈ M.arcs, c = Sum.inl ∘ a) ∨ ∃ a ∈ N.arcs, c = Sum.inr ∘ a := by
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

/-- A disjoint union of marked surfaces with `m` and `n` boundary arcs has `m + n` boundary
arcs. -/
theorem ncard_arcs_sum (M N : BoundaryArcSurface.{u}) :
    (M.sum N).arcs.ncard = M.arcs.ncard + N.arcs.ncard := by
  have h₁ : Function.Injective
      fun a : unitInterval → M => (Sum.inl ∘ a : unitInterval → M ⊕ N) :=
    Sum.inl_injective.comp_left
  have h₂ : Function.Injective
      fun a : unitInterval → N => (Sum.inr ∘ a : unitInterval → M ⊕ N) :=
    Sum.inr_injective.comp_left
  have hd : Disjoint
      ((fun a : unitInterval → M => (Sum.inl ∘ a : unitInterval → M ⊕ N)) '' M.arcs)
      ((fun a : unitInterval → N => (Sum.inr ∘ a : unitInterval → M ⊕ N)) '' N.arcs) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
    exact inl_comp_ne_inr_comp e.symm
  exact (Set.ncard_union_eq hd (M.finite_arcs.image _) (N.finite_arcs.image _)).trans
    (by rw [Set.ncard_image_of_injective _ h₁, Set.ncard_image_of_injective _ h₂])

/-- The disjoint union of the bigon and the triangle has five boundary arcs. -/
theorem ncard_arcs_bigon_sum_triangle : (bigon.sum triangle).arcs.ncard = 5 := by
  rw [ncard_arcs_sum, ncard_arcs.2.1, ncard_arcs.2.2]

/-- The disjoint union of a marked surface with the triangle, the surface of which a fusion is
a quotient, has three boundary arcs more than the surface. -/
theorem ncard_arcs_sum_triangle (M : BoundaryArcSurface.{0}) :
    (M.sum triangle).arcs.ncard = M.arcs.ncard + 3 := by
  rw [ncard_arcs_sum, ncard_arcs.2.2]

/-- A disjoint union of two triangles, the surface of which a triangulated surface with two
triangles is a quotient, has six boundary arcs, and one of three triangles has nine. -/
theorem ncard_arcs_triangle_sum_triangle :
    (triangle.sum triangle).arcs.ncard = 6 ∧
      ((triangle.sum triangle).sum triangle).arcs.ncard = 9 := by
  have h : (triangle.sum triangle).arcs.ncard = 6 := by
    rw [ncard_arcs_sum_triangle, ncard_arcs.2.2]
  exact ⟨h, by rw [ncard_arcs_sum_triangle, h]⟩

/-- Some disjoint union of marked surfaces has a boundary arc in its second surface: a boundary
arc of the second surface, followed by the inclusion of this surface. -/
theorem exists_inr_comp_mem_arcs_sum :
    ∃ (M N : BoundaryArcSurface.{0}) (a : unitInterval → N),
      a ∈ N.arcs ∧ (Sum.inr ∘ a : unitInterval → M ⊕ N) ∈ (M.sum N).arcs :=
  ⟨bigon, triangle, edgeParam 0 1, ⟨(0, 1), Or.inl rfl, rfl⟩,
    Or.inr ⟨_, ⟨(0, 1), Or.inl rfl, rfl⟩, rfl⟩⟩

/-- The inclusions of the two surfaces into their disjoint union preserve orientation. -/
theorem preserves_inl_inr (M N : BoundaryArcSurface.{u}) :
    M.orientation.Preserves (M.sum N).orientation Sum.inl ∧
      N.orientation.Preserves (M.sum N).orientation Sum.inr :=
  ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩

/-- The boundary of a disjoint union is the union of the boundaries of the two surfaces. -/
theorem boundary_sum (M N : BoundaryArcSurface.{u}) :
    (𝓡∂ 2).boundary (M.sum N) =
      Sum.inl '' (𝓡∂ 2).boundary M ∪ Sum.inr '' (𝓡∂ 2).boundary N :=
  ModelWithCorners.boundary_disjointUnion

/-- A disjoint union of two marked surfaces with a point is not connected: the first surface
is a subset of the union that is open and closed, and neither empty nor everything. -/
theorem not_preconnectedSpace_sum (M N : BoundaryArcSurface.{u}) (hM : Nonempty M)
    (hN : Nonempty N) : ¬ PreconnectedSpace (M.sum N) := by
  intro h
  have : PreconnectedSpace (M ⊕ N) := h
  have hc : IsClopen (range (Sum.inl : M → M ⊕ N)) := isClopen_range_inl
  rcases isClopen_iff.1 hc with h' | h'
  · exact hM.elim fun x => (h' ▸ mem_range_self x : Sum.inl x ∈ (∅ : Set (M ⊕ N)))
  · exact hN.elim fun y => by
      have : (Sum.inr y : M ⊕ N) ∈ range (Sum.inl : M → M ⊕ N) := h' ▸ mem_univ _
      obtain ⟨x, hx⟩ := this
      exact Sum.inl_ne_inr hx

/-! ### Disjoint unions of embeddings -/

/-- The map of a disjoint union of embeddings is the disjoint union of the two maps. -/
theorem sumMap_toFun {M N M' N' : BoundaryArcSurface.{u}} (f : Embedding M N)
    (g : Embedding M' N') : (f.sumMap g).toFun = Sum.map f.toFun g.toFun :=
  rfl

/-- A disjoint union of embeddings sends an arc of a summand into an arc of the same summand
exactly when the embedding of this summand does, and into no arc of the other summand. -/
theorem sendsInto_sumMap_iff {M N M' N' : BoundaryArcSurface.{u}} (f : Embedding M N)
    (g : Embedding M' N') (a : unitInterval → M) (b : unitInterval → N)
    (a' : unitInterval → M') (b' : unitInterval → N') :
    (SendsInto (f.sumMap g).toFun (Sum.inl ∘ a) (Sum.inl ∘ b) ↔ SendsInto f.toFun a b) ∧
      (SendsInto (f.sumMap g).toFun (Sum.inr ∘ a') (Sum.inr ∘ b') ↔ SendsInto g.toFun a' b') ∧
        ¬ SendsInto (f.sumMap g).toFun (Sum.inl ∘ a) (Sum.inr ∘ b') ∧
          ¬ SendsInto (f.sumMap g).toFun (Sum.inr ∘ a') (Sum.inl ∘ b) :=
  ⟨sendsInto_sumMap_inl_iff, sendsInto_sumMap_inr_iff, not_sendsInto_sumMap_inl_inr,
    not_sendsInto_sumMap_inr_inl⟩

/-- The order of a disjoint union of embeddings: two arcs of the first summand are in the order
of the first embedding, two arcs of the second summand are in the order of the second
embedding, and an arc of one summand is not comparable with an arc of the other. -/
theorem sumMap_le_iff {M N M' N' : BoundaryArcSurface.{u}} (f : Embedding M N)
    (g : Embedding M' N') (a₁ a₂ : unitInterval → M) (b₁ b₂ : unitInterval → M') :
    ((f.sumMap g).le (Sum.inl ∘ a₁) (Sum.inl ∘ a₂) ↔ f.le a₁ a₂) ∧
      ((f.sumMap g).le (Sum.inr ∘ b₁) (Sum.inr ∘ b₂) ↔ g.le b₁ b₂) ∧
        ¬ (f.sumMap g).le (Sum.inl ∘ a₁) (Sum.inr ∘ b₁) ∧
          ¬ (f.sumMap g).le (Sum.inr ∘ b₁) (Sum.inl ∘ a₁) :=
  ⟨Embedding.sumMap_le_inl_inl f g, Embedding.sumMap_le_inr_inr f g,
    Embedding.not_sumMap_le_inl_inr f g, Embedding.not_sumMap_le_inr_inl f g⟩

/-- The disjoint union of embeddings is compatible with composites: the composite of two
disjoint unions is the disjoint union of the composites, orders included. -/
theorem sumMap_comp_sumMap {M N P M' N' P' : BoundaryArcSurface.{u}} (f₁ : Embedding M N)
    (f₂ : Embedding M' N') (g₁ : Embedding N P) (g₂ : Embedding N' P') :
    (f₁.sumMap f₂).comp (g₁.sumMap g₂) = (f₁.comp g₁).sumMap (f₂.comp g₂) :=
  Embedding.sumMap_comp_sumMap f₁ f₂ g₁ g₂

/-! ### The embeddings of the punctured bigon into the punctured monogon -/

/-- The disjoint union of the embeddings `inclusion` and `inclusionRev` of the punctured bigon
into the punctured monogon, which have the same map and put the arcs `[0, 1]` and `[2, 3]` in
the two different orders. -/
noncomputable def inclusionSum :
    Embedding (puncturedBigon.sum puncturedBigon) (puncturedMonogon.sum puncturedMonogon) :=
  inclusion.sumMap inclusionRev

/-- A disjoint union of embeddings keeps the order of each summand.  In the disjoint union of
`inclusion` and `inclusionRev` the arc `[0, 1]` of the first punctured bigon is below its arc
`[2, 3]`, while in the second punctured bigon the arc `[2, 3]` is below the arc `[0, 1]` and
not above it. -/
theorem inclusionSum_le :
    inclusionSum.le (Sum.inl ∘ annulusEdgeParam 0 1) (Sum.inl ∘ annulusEdgeParam 2 3) ∧
      inclusionSum.le (Sum.inr ∘ annulusEdgeParam 2 3) (Sum.inr ∘ annulusEdgeParam 0 1) ∧
      ¬ inclusionSum.le (Sum.inr ∘ annulusEdgeParam 0 1) (Sum.inr ∘ annulusEdgeParam 2 3) := by
  have hq : ∃ q ∈ ({((0 : ℝ), (3 : ℝ))} : Set (ℝ × ℝ)),
      (q.1 ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).2 ≤ q.2) ∧
        q.1 ≤ ((2 : ℝ), (3 : ℝ)).1 ∧ ((2 : ℝ), (3 : ℝ)).2 ≤ q.2 :=
    ⟨(0, 3), rfl, ⟨le_rfl, by norm_num⟩, by norm_num, le_rfl⟩
  have hq' : ∃ q ∈ ({((0 : ℝ), (3 : ℝ))} : Set (ℝ × ℝ)),
      (q.1 ≤ ((2 : ℝ), (3 : ℝ)).1 ∧ ((2 : ℝ), (3 : ℝ)).2 ≤ q.2) ∧
        q.1 ≤ ((0 : ℝ), (1 : ℝ)).1 ∧ ((0 : ℝ), (1 : ℝ)).2 ≤ q.2 :=
    ⟨(0, 3), rfl, ⟨by norm_num, le_rfl⟩, le_rfl, by norm_num⟩
  refine ⟨(Embedding.sumMap_le_inl_inl _ _).2 ?_, (Embedding.sumMap_le_inr_inr _ _).2 ?_,
    fun h => ?_⟩
  · exact (annulusHom_le_iff _ _ _ _ _ (p₁ := (0, 1)) (p₂ := (2, 3)) (Or.inl rfl)
      (Or.inr rfl)).2 ⟨hq, by norm_num⟩
  · exact (annulusHom_le_iff _ _ _ _ _ (p₁ := (2, 3)) (p₂ := (0, 1)) (Or.inr rfl)
      (Or.inl rfl)).2 ⟨hq', by norm_num⟩
  · have h' := ((annulusHom_le_iff _ _ _ _ _ (p₁ := (0, 1)) (p₂ := (2, 3)) (Or.inl rfl)
      (Or.inr rfl)).1 ((Embedding.sumMap_le_inr_inr _ _).1 h)).2
    norm_num at h'

/-- A disjoint union of embeddings is more than its map: the disjoint union of `inclusion` with
itself and the disjoint union of `inclusion` and `inclusionRev` have the same map and are
different embeddings. -/
theorem sumMap_inclusion_ne :
    inclusion.sumMap inclusion ≠ inclusion.sumMap inclusionRev ∧
      (inclusion.sumMap inclusion).toFun = (inclusion.sumMap inclusionRev).toFun := by
  refine ⟨fun e => ?_, rfl⟩
  have h : (inclusion.sumMap inclusion).le (Sum.inr ∘ annulusEdgeParam 0 1)
      (Sum.inr ∘ annulusEdgeParam 2 3) :=
    (Embedding.sumMap_le_inr_inr _ _).2 ((Embedding.sumMap_le_inl_inl inclusion inclusionRev).1
      inclusionSum_le.1)
  rw [e] at h
  exact inclusionSum_le.2.2 h

/-- Some disjoint union of embeddings orders two different arcs of its second summand, and it
orders them as the second embedding does. -/
theorem exists_ne_and_sumMap_le_inr_inr :
    ∃ (M N M' N' : BoundaryArcSurface.{0}) (f : Embedding M N) (g : Embedding M' N')
      (b₁ b₂ : unitInterval → M'), b₁ ≠ b₂ ∧ g.le b₁ b₂ ∧
        (f.sumMap g).le (Sum.inr ∘ b₁) (Sum.inr ∘ b₂) := by
  have h := inclusionSum_le.2.1
  refine ⟨_, _, _, _, inclusion, inclusionRev, annulusEdgeParam 2 3, annulusEdgeParam 0 1,
    fun e => annulusEdgeParam_zero_one_ne e.symm, (Embedding.sumMap_le_inr_inr _ _).1 h, h⟩

/-! ### Associativity, unit and identities -/

/-- The disjoint union of marked surfaces is associative: the re-bracketing of a disjoint union
of three marked surfaces and its inverse are embeddings of marked surfaces. -/
theorem exists_toFun_eq_sumAssoc (M N P : BoundaryArcSurface.{u}) :
    (∃ e : Embedding ((M.sum N).sum P) (M.sum (N.sum P)), e.toFun = Equiv.sumAssoc M N P) ∧
      ∃ e : Embedding (M.sum (N.sum P)) ((M.sum N).sum P),
        e.toFun = (Equiv.sumAssoc M N P).symm :=
  ⟨⟨Embedding.sumAssoc M N P, rfl⟩, ⟨Embedding.sumAssocSymm M N P, rfl⟩⟩

/-- The disjoint union of embeddings is associative: re-bracketing carries the disjoint union
`(f ⊔ g) ⊔ h` of three embeddings to the disjoint union `f ⊔ (g ⊔ h)`, orders included. -/
theorem sumMap_sumMap_comp {M N P M' N' P' : BoundaryArcSurface.{u}} (f : Embedding M M')
    (g : Embedding N N') (h : Embedding P P')
    (e : Embedding ((M.sum N).sum P) (M.sum (N.sum P)))
    (e' : Embedding ((M'.sum N').sum P') (M'.sum (N'.sum P')))
    (he : e.toFun = Equiv.sumAssoc M N P) (he' : e'.toFun = Equiv.sumAssoc M' N' P') :
    ((f.sumMap g).sumMap h).comp e' = e.comp (f.sumMap (g.sumMap h)) := by
  have h₁ : Embedding.sumAssoc M N P = e :=
    Embedding.ext_of_comp_mem he.symm (Embedding.sumAssoc_comp_mem_arcs M N P)
  have h₂ : Embedding.sumAssoc M' N' P' = e' :=
    Embedding.ext_of_comp_mem he'.symm (Embedding.sumAssoc_comp_mem_arcs M' N' P')
  rw [← h₁, ← h₂]
  exact Embedding.sumMap_comp_sumAssoc f g h

/-- The disjoint union of marked surfaces has a unit, the empty marked surface: there is a
marked surface `E` without points such that, for every marked surface `M`, the inclusions of
`M` into `E ⊔ M` and into `M ⊔ E` are embeddings of marked surfaces, and so are their
inverses. -/
theorem exists_isEmpty_and_toFun_eq :
    ∃ E : BoundaryArcSurface.{u}, IsEmpty E ∧ ∀ M : BoundaryArcSurface.{u},
      (∃ e : Embedding M (E.sum M), e.toFun = Sum.inr) ∧
        (∃ e : Embedding (E.sum M) M, ∀ x, e.toFun (Sum.inr x) = x) ∧
          (∃ e : Embedding M (M.sum E), e.toFun = Sum.inl) ∧
            ∃ e : Embedding (M.sum E) M, ∀ x, e.toFun (Sum.inl x) = x :=
  ⟨BoundaryArcSurface.empty, inferInstance, fun M =>
    ⟨⟨Embedding.emptySumSymm M, rfl⟩, ⟨Embedding.emptySum M, fun _ => rfl⟩,
      ⟨Embedding.sumEmptySymm M, rfl⟩, ⟨Embedding.sumEmpty M, fun _ => rfl⟩⟩⟩

/-- The disjoint union of two identity embeddings is the identity embedding: if the maps of
`f` and `g` are identity maps, then the map of their disjoint union is the identity map, and
it relates every boundary arc of the disjoint union to itself only. -/
theorem sumMap_of_toFun_eq_id {M N : BoundaryArcSurface.{u}} (f : Embedding M M)
    (g : Embedding N N) (hf : f.toFun = id) (hg : g.toFun = id) :
    (f.sumMap g).toFun = id ∧ ∀ c₁ c₂ : unitInterval → M ⊕ N,
      (f.sumMap g).le c₁ c₂ ↔ c₁ ∈ (M.sum N).arcs ∧ c₁ = c₂ := by
  have h : (f.sumMap g).toFun = id := by
    change Sum.map f.toFun g.toFun = id
    rw [hf, hg, Sum.map_id_id]
  exact ⟨h, fun c₁ c₂ => Embedding.le_iff_of_toFun_eq_id _ h⟩

end Skein.BoundaryArcSumSanity
