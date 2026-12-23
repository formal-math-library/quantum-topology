/-
Tests of characteristic systems, trivialized X-manifolds and their colourings.
-/
import Canon.DefectTQFT.HQFT.StateSumTheory.Sanity
import Canon.Lemmas.Links3.HQFT.CharacteristicSystem
import Canon.Lemmas.Links3.HQFT.LoopedSphere
import Canon.Published3.HQFT.EdgeHolonomy.Sanity
import Canon.Published3.HQFT.Trivialization

/-!
# Trivialized X-manifolds, tested

* The characteristic systems of a map are the holonomies of its edges for paths from the images of
  the vertices to the base point that are constant at the base points.  The product round a triangle
  is one.  Two of them differ by a function on the vertices that is one at the base points.
* An interval that runs `k` times round the circle has the characteristic system `k` only, if both
  ends are base points, and all systems, if only one is.
* If `X` is path connected, the triangulations of trivializations are those of class `C¹` with the
  base points among their vertices.
* The sphere, as the boundary of a tetrahedron with a map to a point of the circle, is trivialized
  by loops at its vertices.  For the loops that run `0`, `1`, `2`, `3` times round the circle the
  edges have the holonomies `1`, `1`, `1`, `2`, `2`, `3`.
* The number of colourings of the edges is the product of the numbers of simple objects of their
  degrees.
* The number of colourings is the dimension of the state space.  For the lines of a finite group
  every trivialized surface has exactly one.
-/

namespace Published3.XTrivializationSanity

universe u v w w' v₁ u₁

open CategoryTheory MonoidalCategory TensorCat DefectTQFT LoopedSphere Winding
open BVBFV.IntervalEdge (edge)
open scoped Manifold

section Map

variable {X : Type*} [TopologicalSpace X] {x : X} {M : Type*} [TopologicalSpace M]
  {T : TriangulationB M} {f : C(M, X)} {B : Set M}
  {g : T.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat X x}

/-- Property. If the base points are vertices, the characteristic systems are the holonomies of the
edges for paths from the images of the vertices to the base point that are constant at the base
points. -/
theorem isCharacteristicSystem_iff (hB : B ⊆ Set.range T.vertex) :
    IsCharacteristicSystem T f B g ↔
      ∃ δ : ∀ v, Path (f (T.vertex v)) x, (∀ v, T.vertex v ∈ B → ∀ t, δ v t = x) ∧
        edgeHolonomy (MulEquiv.refl _) T f δ = g :=
  Published3.isCharacteristicSystem_iff hB

/-- Example. Over a path connected space there is a characteristic system if the base points are
vertices that are sent to the base point. -/
theorem exists_isCharacteristicSystem [PathConnectedSpace X] (hB : B ⊆ Set.range T.vertex)
    (hf : ∀ p ∈ B, f p = x) :
    ∃ g : T.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat X x,
      IsCharacteristicSystem T f B g :=
  Published3.exists_isCharacteristicSystem hB hf

/-- Property. Along a triangle `i < j < l` the elements of `ij` and of `jl` multiply to that of
`il`. -/
theorem isCharacteristicSystem_mul (h : IsCharacteristicSystem T f B g)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    g t.edge2 * g t.edge0 = g t.edge1 := by
  obtain ⟨f', -, h⟩ := h
  obtain ⟨δ, -, rfl⟩ := (isCharacteristicSystem_iff (Set.empty_subset _)).1 ⟨f', .refl f', h⟩
  exact EdgeHolonomySanity.edgeHolonomy_mul t

/-- Property. The characteristic systems of a map form one class: two of them differ by a function
on the vertices that is one at the base points. -/
theorem isCharacteristicSystem_iff_exists (hB : B ⊆ Set.range T.vertex)
    (h : IsCharacteristicSystem T f B g)
    {g' : T.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat X x} :
    IsCharacteristicSystem T f B g' ↔ ∃ γ : Fin T.numVertices → FundamentalGroup.Concat X x,
      (∀ v, T.vertex v ∈ B → γ v = 1) ∧ ∀ e, g' e = γ e.1.1 * g e * (γ e.1.2)⁻¹ :=
  Published3.isCharacteristicSystem_iff_exists hB h

/-- Value. An interval that runs `k` times round the circle has the characteristic system `k` and no
other one if both ends are base points. -/
theorem isCharacteristicSystem_winding (k : ℤ)
    (g : edge.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat Circle 1) :
    IsCharacteristicSystem edge (winding k) (Set.range edge.vertex) g ↔
      ∀ e, circleEquiv 1 (g e) = Multiplicative.ofAdd k := by
  rw [isCharacteristicSystem_iff le_rfl]
  constructor
  · rintro ⟨δ, hδ, rfl⟩ e
    exact EdgeHolonomySanity.edgeHolonomy_winding k δ (fun v => hδ v ⟨v, rfl⟩) e
  · intro h
    obtain ⟨δ, hδ⟩ := exists_const k
    exact ⟨δ, fun v _ => hδ v, funext fun e => (circleEquiv 1).injective
      ((EdgeHolonomySanity.edgeHolonomy_winding k δ hδ e).trans (h e).symm)⟩

/-- Value. If only the start of the interval is a base point, all elements are characteristic
systems. -/
theorem isCharacteristicSystem_winding_start (k : ℤ)
    (g : edge.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat Circle 1) :
    IsCharacteristicSystem edge (winding k) {edge.vertex (0 : Fin 2)} g := by
  let e : edge.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨((0 : Fin 2), (1 : Fin 2)), Fin.zero_lt_one, Finset.insert_nonempty _ _⟩
  let c : FundamentalGroup.Concat Circle 1 := (circleEquiv 1).symm (Multiplicative.ofAdd k)
  have hB : {edge.vertex (0 : Fin 2)} ⊆ Set.range edge.vertex :=
    Set.singleton_subset_iff.2 ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ := exists_const k
  have h : IsCharacteristicSystem edge (winding k) {edge.vertex (0 : Fin 2)} fun _ => c :=
    (isCharacteristicSystem_iff hB).2 ⟨δ, fun v _ => hδ v, funext fun e =>
      (circleEquiv 1).injective ((EdgeHolonomySanity.edgeHolonomy_winding k δ hδ e).trans
        ((circleEquiv 1).apply_symm_apply _).symm)⟩
  refine (isCharacteristicSystem_iff_exists hB h).2
    ⟨fun v : Fin 2 => if v = 0 then 1 else (g e)⁻¹ * c,
      fun v hv => if_pos (TriangulationB.vertex_injective _ hv), fun d => ?_⟩
  obtain rfl : d = e :=
    Subtype.ext (Prod.ext (eq_zero_one d.2.1).1 (eq_zero_one d.2.1).2)
  simp [e]

end Map

section General

variable {X : Type v} [TopologicalSpace X] {x : X} {d : ℕ} {M : HQFT.XManifold.{u} X x d}
  (τ : XTrivialization M) {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- Example. Over a path connected space a triangulation belongs to a trivialization if and only if
it is of class `C¹` and has the base points among its vertices. -/
theorem exists_trivialization_iff [PathConnectedSpace X] (T : TriangulationB M.M) :
    (∃ τ : XTrivialization M, τ.T = T) ↔
      T.IsOfClass (𝓡 d) 1 ∧ M.basepoints ⊆ Set.range T.vertex := by
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ.isOfClass, τ.basepoints_subset⟩
  · rintro ⟨hT, hB⟩
    obtain ⟨g, hg⟩ := exists_isCharacteristicSystem (f := M.charMap) hB M.charMap_basepoint
    exact ⟨⟨T, hT, hB, g, hg⟩, rfl⟩

open PreAbstractSimplicialComplex StateSumTheorySanity in
/-- Property. The holonomies of a trivialization are labels in the sense of the state sum theories,
for paths that are constant at the base points. -/
theorem exists_hasLabelling : ∃ δ : ∀ v, Path (M.charMap (τ.T.vertex v)) x,
    (∀ v, τ.T.vertex v ∈ M.basepoints → ∀ t, δ v t = x) ∧
      edgeLabel (φ : FundamentalGroup.Concat X x →* G) τ.T M.charMap δ = τ.holonomy φ := by
  obtain ⟨δ, hδ, h⟩ := τ.exists_paths
  exact ⟨δ, hδ, funext fun e => (congrArg φ (congrFun h e) :)⟩

/-- Property. The number of colourings of the edges is the product of the numbers of simple objects
whose degree is the inverse of the holonomy. -/
theorem card_edgeColouring (n : G → ℕ) :
    Nat.card (τ.EdgeColouring φ n) = ∏ᶠ e, n (τ.holonomy φ e)⁻¹ := by
  have : Finite τ.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have := Fintype.ofFinite τ.T.complex.toPreAbstractSimplicialComplex.OrdEdge
  rw [Nat.card_pi, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, allowed, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : G → ℕ}

/-- Property. The number of colourings is the dimension of the state space: the sum over the
colourings of the edges of the products of the dimensions of the spaces `Hom(b, a ⊗ c)` of the
triangles. -/
theorem card_colouring (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}) :
    Nat.card (τ.Colouring φ S) = ∑ᶠ ℓ : τ.EdgeColouring φ n,
      ∏ᶠ t : τ.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        Module.finrank k ((S _ (ℓ t.edge1).1.2 : C) ⟶ (S _ (ℓ t.edge0).1.2 : C) ⊗
          (S _ (ℓ t.edge2).1.2 : C)) := by
  have : Finite τ.T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite τ.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have := Fintype.ofFinite τ.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have := Fintype.ofFinite (τ.EdgeColouring φ n)
  rw [finsum_eq_sum_of_fintype]
  refine Nat.card_sigma.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [Nat.card_pi, finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun t _ => Nat.card_fin _

end General

section Sphere

/-- The sphere over a point of the circle, with the loop at the vertex `v` that runs `v` times round
the circle. -/
noncomputable abbrev sphereTrivialization : XTrivialization (sphere origin (Circle.exp 0)) :=
  ⟨Manifold.sphereTriangulation 2, SphereModel.isOfClass_sphereTriangulation 2,
    Set.singleton_subset_iff.2 ⟨_, rfl⟩, system, exists_hasEdgeHolonomy⟩

/-- Example. The boundary of a tetrahedron trivializes the sphere if the base point is a vertex, and
not otherwise. -/
theorem exists_trivialization_sphere_iff (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ τ : XTrivialization (sphere p (Circle.exp 0)), τ.T = Manifold.sphereTriangulation 2) ↔
      p ∈ Set.range (Manifold.sphereTriangulation 2).vertex :=
  (exists_trivialization_iff _).trans ((and_iff_right
    (SphereModel.isOfClass_sphereTriangulation 2)).trans Set.singleton_subset_iff)

/-- Value. The holonomy of the edge `i < j` of the sphere is `j - i`. -/
theorem holonomy_sphere (e) : sphereTrivialization.holonomy (circleEquiv _) e =
    Multiplicative.ofAdd ((e.1.2 : ℕ) - (e.1.1 : ℕ) : ℤ) :=
  circleEquiv_system e

/-- The boundary of a tetrahedron has six edges. -/
theorem card_ordEdge_sphere : Nat.card
    (Manifold.sphereTriangulation 2).complex.toPreAbstractSimplicialComplex.OrdEdge = 6 := by
  have h : ∀ p : Fin 4 × Fin 4, p.1 < p.2 →
      {p.1, p.2} ∈ (Manifold.sphereTriangulation 2).complex.faces := fun p _ =>
    ⟨Finset.insert_nonempty _ _, fun e => absurd
      ((Finset.card_fin 4).symm.trans_le (e ▸ Finset.card_le_two)) (by decide)⟩
  refine (Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun p : Fin 4 × Fin 4 => p.1 < p.2) fun p =>
      ⟨fun hp => hp.1, fun hp => ⟨hp, h p hp⟩⟩)).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide

/-- Value. With two simple objects in every negative degree and none in the others the edges of the
sphere have `2 ^ 6` colourings: the degrees are the inverses of the holonomies. -/
theorem card_edgeColouring_sphere :
    Nat.card ((⟨Manifold.sphereTriangulation 2, SphereModel.isOfClass_sphereTriangulation 2,
      Set.singleton_subset_iff.2 ⟨_, rfl⟩, system, exists_hasEdgeHolonomy⟩ :
        XTrivialization (sphere origin (Circle.exp 0))).EdgeColouring (circleEquiv _)
        fun a : Multiplicative ℤ => if a.toAdd < 0 then 2 else 0) = 64 := by
  rw [card_edgeColouring]
  have : Finite sphereTrivialization.T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    Subtype.finite
  have := Fintype.ofFinite sphereTrivialization.T.complex.toPreAbstractSimplicialComplex.OrdEdge
  rw [finprod_eq_prod_of_fintype, Finset.prod_congr rfl (g := fun _ => 2) fun e _ => if_pos ?_,
    Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  · exact congrArg (2 ^ ·) card_ordEdge_sphere
  · rw [holonomy_sphere, toAdd_inv, toAdd_ofAdd, neg_sub, sub_neg]
    exact_mod_cast e.2.1

/-- The line of degree `g` is a summand of its square only for `g = 1`. -/
theorem finrank_line (g : Multiplicative (ZMod 2)) : Module.finrank ℚ
    (VecG.single ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) g ⟶
      VecG.single ℚ 1 g ⊗ VecG.single ℚ 1 g) = if g = 1 then 1 else 0 := by
  obtain ⟨e⟩ := VecG.nonempty_single_tensor_single_iso (k := ℚ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ)) g g
  rw [(Linear.homCongr ℚ (Iso.refl _) e).finrank_eq, VecG.finrank_single_hom_single]
  exact if_congr (by simp) rfl rfl

/-- Value. With one simple object in every negative degree, the line of degree `g` of the vector
spaces graded by a group of order two, the sphere has one colouring for `g = 1`.  For the other line
it has none: the triangles have the spaces `Hom(b, a ⊗ c)`, which vanish when `a`, `b`, `c` are this
line. -/
theorem card_colouring_sphere (g : Multiplicative (ZMod 2)) :
    Nat.card ((⟨Manifold.sphereTriangulation 2, SphereModel.isOfClass_sphereTriangulation 2,
      Set.singleton_subset_iff.2 ⟨_, rfl⟩, system, exists_hasEdgeHolonomy⟩ :
        XTrivialization (sphere origin (Circle.exp 0))).Colouring (circleEquiv _)
        (n := fun a : Multiplicative ℤ => if a.toAdd < 0 then 1 else 0)
        fun _ _ => ⟨VecG.single ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℚˣ) g,
          VecG.isSimpleObject_single g⟩) = if g = 1 then 1 else 0 := by
  have hr := finrank_line g
  have : Finite sphereTrivialization.T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Subtype.finite
  have := Fintype.ofFinite sphereTrivialization.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have : Finite sphereTrivialization.T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    Subtype.finite
  rw [card_colouring]
  simp only [hr, finprod_eq_prod_of_fintype, Finset.prod_const]
  split_ifs with hg
  · have := Fintype.ofFinite (sphereTrivialization.EdgeColouring (circleEquiv _)
      fun a : Multiplicative ℤ => if a.toAdd < 0 then 1 else 0)
    have h1 := card_edgeColouring sphereTrivialization (circleEquiv _)
      fun a : Multiplicative ℤ => if a.toAdd < 0 then 1 else 0
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun _ _ => one_pow _, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_one, h1]
    exact finprod_eq_one_of_forall_eq_one fun e => if_pos (by
      rw [holonomy_sphere, toAdd_inv, toAdd_ofAdd, neg_sub, sub_neg]
      exact_mod_cast e.2.1)
  · have ht : Nonempty sphereTrivialization.T.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
      ⟨⟨((0 : Fin 4), (1 : Fin 4), (2 : Fin 4)), (by decide : (0 : Fin 4) < 1),
        (by decide : (1 : Fin 4) < 2), Finset.insert_nonempty _ _, fun e => absurd
          ((Finset.card_fin 4).symm.trans_le (e ▸ Finset.card_le_three)) (by decide)⟩⟩
    simp [Finset.card_univ, Fintype.card_ne_zero]

end Sphere

section Lines

variable {X : Type v} [TopologicalSpace X] {x : X} {M : HQFT.XManifold.{u} X x 2}
  (τ : XTrivialization M) {G : Type w'} [Group G] [Finite G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- Value. For the vector spaces graded by a finite group a trivialized surface has one colouring.
-/
theorem card_colouring_lines (k : Type w) [Field k] :
    Nat.card (τ.Colouring φ (StateSumTheorySanity.lines k G)) = 1 := by
  obtain ⟨δ, -, h⟩ := exists_hasLabelling τ φ
  have hm (t : τ.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
      τ.holonomy φ t.edge2 * τ.holonomy φ t.edge0 = τ.holonomy φ t.edge1 :=
    (map_mul φ _ _).symm.trans
      (congrArg φ (isCharacteristicSystem_mul τ.isCharacteristicSystem t))
  have hu : Nonempty (Unique (τ.Colouring φ (StateSumTheorySanity.lines k G))) := by
    first
    | exact StateSumTheorySanity.nonempty_unique_colouring_lines h
    | exact StateSumTheorySanity.nonempty_unique_colouring_lines (congrFun h)
    | exact StateSumTheorySanity.nonempty_unique_colouring_lines hm
    | exact StateSumTheorySanity.nonempty_unique_colouring_lines fun t => (hm t).symm
    | (unfold XTrivialization.Colouring
       rw [← h]
       apply StateSumTheorySanity.nonempty_unique_colouring_lines)
  obtain ⟨hu⟩ := hu
  exact Nat.card_unique

end Lines

end Published3.XTrivializationSanity
