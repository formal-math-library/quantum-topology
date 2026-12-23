/-
Tests of the modular groupoid of the modular complex: the rules of equivariant arrows, the
faces, simple connectivity, the combinatorial types, the modular groupoid of Chekhov and Fock,
the square, the pentagon, the hexagon, the sphere with three punctures and the torus with one
puncture.
-/
import Canon.QuantumTeichmuller.ModularComplex
import Canon.Lemmas.QuantumTeichmuller.ModularComplex
import Canon.Lemmas.QuantumTeichmuller.SquareHalfTurn
import Canon.Lemmas.QuantumTeichmuller.ModularCurve
import Canon.Lemmas.QuantumTeichmuller.FareyRigidity
import Canon.Lemmas.QuantumTeichmuller.EllipticInvolution
import Canon.Lemmas.QuantumTeichmuller.EmbeddedGraphs
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.FlipCommute
import Canon.Lemmas.FareySet.Hexagon

/-!
# Tests of the modular groupoid of the modular complex

The first section gives the rules of the source: every morphism is a pair of a mapping class and
an edge path between the representative vertices, with the composition rule
`(h, q) ∘ (g, p) = (h g, q · (h · p))`; the graph automorphisms give the morphisms
`(g, constant path)` and the edge paths the morphisms `(1, path)`; the lifts of one mapping
class give one morphism; an edge traversed forth and back, and the boundaries of the squares and
of the pentagons, are homotopic to constant paths.

The second section is about a surface with finitely many edges.  There the modular complex is
connected and simply connected, so that a morphism is determined by its mapping class, every
mapping class occurs between any two objects, and the automorphisms of every object form the
mapping class group.

The third section links the groupoid to the notions of Chekhov and Fock: its objects are the
combinatorial types `FareySet.GraphType`, and it is equivalent to `FareySet.modularGroupoid`.  On
the sphere with three punctures every object has six automorphisms.  On the torus with one puncture
the elliptic involution fixes every vertex and gives an automorphism other than the identity.
-/

namespace FareySet

namespace ModularComplexSanity

open CategoryTheory IdealTriangulation ModularVertex modularComplexGroupoid

/-! ### Rules -/

section Rules

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
variable {O O' O'' : modularComplexGroupoid G p cusp ι}

/-- Property. Every morphism of the modular groupoid is an equivariant arrow between the
representative vertices of its objects: the class of a pair of a symmetry `φ` of the Farey set
and an edge path from the image of the first representative under `φ` to the second. -/
theorem hom_eq_homMk (f : O ⟶ O') :
    ∃ (φ : orderNormalizer G C) (ℓ : List (ModularVertex G p cusp ι))
      (h : IsWalk (φ • vertex O) ℓ (vertex O')), f = homMk φ ℓ h :=
  modularComplexGroupoid.exists_eq_homMk f

/-- Property. The composition rule of the source, `(h, q) ∘ (g, p) = (h g, q · (h · p))`: the
pair `(φ, ℓ)` followed by the pair `(ψ, m)` is the pair of `ψ * φ` and of the path that runs
through the translate of `ℓ` by `ψ` first and through `m` afterwards. -/
theorem homMk_comp_homMk (φ ψ : orderNormalizer G C) (ℓ m : List (ModularVertex G p cusp ι))
    (h : IsWalk (φ • vertex O) ℓ (vertex O')) (h' : IsWalk (ψ • vertex O') m (vertex O'')) :
    homMk φ ℓ h ≫ homMk ψ m h' =
      homMk (ψ * φ) ((ℓ.map fun a => ψ • a) ++ m) (h.smul_append h') :=
  rfl

/-- Property. The identity of an object is the pair of the trivial mapping class and the
constant path at its representative vertex. -/
theorem id_eq_homMk (O : modularComplexGroupoid G p cusp ι) :
    𝟙 O = homMk 1 [] (isWalk_nil.2 (one_smul _ _)) :=
  rfl

/-- Property. A graph automorphism of the representative vertex of an object, a symmetry that
fixes it, gives the automorphism `(g, constant path)` of the object, and these automorphisms
compose as the symmetries do. -/
theorem homMk_nil_comp_homMk_nil {φ ψ : orderNormalizer G C} (hφ : φ • vertex O = vertex O)
    (hψ : ψ • vertex O = vertex O) :
    homMk φ [] (isWalk_nil.2 hφ) ≫ homMk ψ [] (isWalk_nil.2 hψ) =
      homMk (ψ * φ) [] (isWalk_nil.2 (by rw [mul_smul, hφ, hψ])) :=
  rfl

/-- Property. An edge path between the representative vertices of two objects gives the
morphism `(1, path)`, and the morphism of a path followed by a path is the composite of their
morphisms. -/
theorem homMk_one_comp_homMk_one {ℓ m : List (ModularVertex G p cusp ι)}
    (h : IsWalk ((1 : orderNormalizer G C) • vertex O) ℓ (vertex O'))
    (h' : IsWalk ((1 : orderNormalizer G C) • vertex O') m (vertex O'')) :
    ∃ h'' : IsWalk ((1 : orderNormalizer G C) • vertex O) (ℓ ++ m) (vertex O''),
      homMk 1 ℓ h ≫ homMk 1 m h' = homMk 1 (ℓ ++ m) h'' := by
  have h₁ : IsWalk (vertex O') m (vertex O'') := by rwa [one_smul] at h'
  refine ⟨h.append h₁, (homMk_comp_homMk 1 1 ℓ m h h').trans (homMk_congr (mul_one 1) ?_ _ _)⟩
  simp

/-- Property. The first component of an equivariant arrow is a mapping class and not one of its
lifts: two symmetries of the Farey set that differ by the action of an element of the
fundamental group give the same morphism. -/
theorem homMk_eq_of_forall_apply_eq_smul {φ φ' : orderNormalizer G C} {g : G}
    (hg : ∀ c : C, (φ' : Equiv.Perm C) c = g • (φ : Equiv.Perm C) c)
    {ℓ : List (ModularVertex G p cusp ι)} (h : IsWalk (φ • vertex O) ℓ (vertex O')) :
    ∃ h' : IsWalk (φ' • vertex O) ℓ (vertex O'), homMk φ' ℓ h' = homMk φ ℓ h := by
  have e := ModularVertex.smul_eq_smul_of_forall_apply_eq_smul hg (vertex O)
  refine ⟨e ▸ h, homMk_eq_homMk_iff.2 ⟨⟨g⁻¹, fun c => by rw [hg, inv_smul_smul]⟩, ?_⟩⟩
  rw [e]
  exact Homotopic.refl _

/-- Property. The elements of the fundamental group fix every vertex of the modular complex,
and with the constant paths they give the identities. -/
theorem homMk_smulPerm [IsFareyAction G C] (g : G) :
    ∃ h : IsWalk ((smulPerm g : orderNormalizer G C) • vertex O) [] (vertex O),
      homMk (smulPerm g) [] h = 𝟙 O := by
  have hfix : (smulPerm g : orderNormalizer G C) • vertex O = vertex O := by
    obtain ⟨T, hT⟩ := (vertex O).exists_eq
    rw [← hT, smul_modularVertex, IdealTriangulation.smulPerm_smul]
  refine ⟨isWalk_nil.2 hfix, homMk_eq_homMk_iff.2 ⟨⟨g⁻¹, fun c => (inv_smul_smul g c).symm⟩, ?_⟩⟩
  rw [hfix, one_smul]
  exact Homotopic.refl _

/-- Property. Homotopy in the one-skeleton: an edge path followed by an edge traversed forth
and back gives the same morphism as the path itself. -/
theorem homMk_append_backtrack {φ : orderNormalizer G C} {ℓ : List (ModularVertex G p cusp ι)}
    {b : ModularVertex G p cusp ι} (h : IsWalk (φ • vertex O) ℓ (vertex O'))
    (hb : (vertex O').Adj b) :
    homMk φ (ℓ ++ [b, vertex O'])
      (h.append (isWalk_cons.2 ⟨hb, isWalk_singleton hb.symm⟩)) = homMk φ ℓ h := by
  refine homMk_eq_homMk_iff.2 ⟨⟨1, fun _ => (one_smul G _).symm⟩, ?_⟩
  obtain ⟨A, hA⟩ := h.exists_eq_append
  rw [← List.cons_append, hA]
  have key := Homotopic.of_isMove (Or.inl ⟨vertex O', b, hb, rfl, rfl⟩) A []
  simpa using key

/-- Property. Homotopy across a square: the two edge paths around a square of the modular
complex, from a vertex to the opposite one, give the same morphism. -/
theorem homMk_square {φ : orderNormalizer G C} {b d : ModularVertex G p cusp ι}
    (hs : IsSquare (φ • vertex O) b (vertex O') d) :
    ∃ (h : IsWalk (φ • vertex O) [b, vertex O'] (vertex O'))
      (h' : IsWalk (φ • vertex O) [d, vertex O'] (vertex O')),
      homMk φ [b, vertex O'] h = homMk φ [d, vertex O'] h' := by
  obtain ⟨T, Tα, Tβ, Tαβ, α, β, -, -, -, hα, hβ, hαβ, hβα, e1, e2, e3, e4⟩ := id hs
  exact ⟨isWalk_cons.2 ⟨⟨T, Tα, α, hα, e1, e2⟩, isWalk_singleton ⟨Tα, Tαβ, β, hαβ, e2, e3⟩⟩,
    isWalk_cons.2 ⟨⟨T, Tβ, β, hβ, e1, e4⟩, isWalk_singleton ⟨Tβ, Tαβ, α, hβα, e4, e3⟩⟩,
    homMk_eq_homMk_iff.2 ⟨⟨1, fun _ => (one_smul G _).symm⟩,
      Homotopic.of_isMove (Or.inr (Or.inl ⟨_, _, _, _, hs, rfl, rfl⟩)) [] []⟩⟩

/-- Property. Homotopy across a pentagon: the edge path along three sides of a pentagon of the
modular complex and the edge path along the other two sides give the same morphism. -/
theorem homMk_pentagon {φ : orderNormalizer G C} {b c e : ModularVertex G p cusp ι}
    (hp : IsPentagon (φ • vertex O) b c (vertex O') e) :
    ∃ (h : IsWalk (φ • vertex O) [b, c, vertex O'] (vertex O'))
      (h' : IsWalk (φ • vertex O) [e, vertex O'] (vertex O')),
      homMk φ [b, c, vertex O'] h = homMk φ [e, vertex O'] h' := by
  obtain ⟨T, Tα, Tβ, Tβα, Tαβ, α, β, π, -, -, hα, hβ, hβα, hαβ, h5, e1, e2, e3, e4, e5⟩ := id hp
  exact ⟨isWalk_cons.2 ⟨⟨T, Tα, α, hα, e1, e2⟩, isWalk_cons.2 ⟨⟨Tα, Tβα, β, hβα, e2, e3⟩,
      isWalk_singleton ⟨Tβα, Tαβ.reindex π, α, h5, e3, (modularVertex_reindex Tαβ π).trans e4⟩⟩⟩,
    isWalk_cons.2 ⟨⟨T, Tβ, β, hβ, e1, e5⟩, isWalk_singleton ⟨Tβ, Tαβ, α, hαβ, e5, e4⟩⟩,
    homMk_eq_homMk_iff.2 ⟨⟨1, fun _ => (one_smul G _).symm⟩,
      Homotopic.of_isMove (Or.inr (Or.inr ⟨_, _, _, _, _, hp, rfl, rfl⟩)) [] []⟩⟩

/-- Property (faces). The squares of the modular complex are those of the source: at the
representative vertex of an object, given by a triangulation `T`, the diagonal exchanges in two
distinct edges of `T` with no corner of a face between them span a square. -/
theorem exists_isSquare {T Tα Tβ : IdealTriangulation G p cusp ι} {α β : ι}
    (hT : T.modularVertex = vertex O) (hα : T.IsFlip Tα α) (hβ : T.IsFlip Tβ β) (hne : α ≠ β)
    (h0 : T.cornerCount α β = 0) (h0' : T.cornerCount β α = 0) :
    ∃ c : ModularVertex G p cusp ι,
      IsSquare (vertex O) Tα.modularVertex c Tβ.modularVertex := by
  have := T.isFareyAction
  obtain ⟨Tαβ, h1, h2⟩ := hα.exists_isFlip_of_cornerCount_eq_zero
    (fun U k v₁ v₂ v₃ v₄ hq hk k1 k2 k3 k4 =>
      (hq.exists_isFlip hk k1 k2 k3 k4).imp fun _ hU => hU.1) hβ hne h0 h0'
  exact ⟨Tαβ.modularVertex, T, Tα, Tβ, Tαβ, α, β, hne, h0, h0', hα, hβ, h2, h1, hT, rfl, rfl,
    rfl⟩

/-- Property (faces). The pentagons of the modular complex are those of the source: at the
representative vertex of an object, given by a triangulation `T`, the diagonal exchanges in two
distinct edges of `T` with exactly one corner of a face between them span a pentagon. -/
theorem exists_isPentagon {T Tα Tβ : IdealTriangulation G p cusp ι} {α β : ι}
    (hT : T.modularVertex = vertex O) (hα : T.IsFlip Tα α) (hβ : T.IsFlip Tβ β) (hne : α ≠ β)
    (h1 : T.cornerCount α β + T.cornerCount β α = 1) :
    ∃ c d : ModularVertex G p cusp ι,
      IsPentagon (vertex O) Tα.modularVertex c d Tβ.modularVertex := by
  classical
  have := T.isFareyAction
  obtain ⟨Tβα, Tαβ, k1, k2, k3⟩ := hα.exists_isFlip_of_cornerCount_add_eq_one
    (fun U k v₁ v₂ v₃ v₄ hq hk k1 k2 k3 k4 =>
      (hq.exists_isFlip hk k1 k2 k3 k4).imp fun _ hU => hU.1) hβ hne h1
  exact ⟨Tβα.modularVertex, Tαβ.modularVertex, T, Tα, Tβ, Tβα, Tαβ, α, β, Equiv.swap α β, hne,
    h1, hα, hβ, k1, k2, k3, hT, rfl, rfl, rfl, rfl⟩

/-- Non-example. An edge of the modular complex joins two different vertices: a vertex followed
by itself is not an edge path. -/
theorem not_isWalk_singleton_self (O : modularComplexGroupoid G p cusp ι) :
    ¬ IsWalk ((1 : orderNormalizer G C) • vertex O) [vertex O] (vertex O) := by
  intro h
  rw [one_smul] at h
  exact (isWalk_cons.1 h).1.ne rfl

/-! ### Objects -/

/-- Property. Every object of the modular groupoid is the orbit of its representative
vertex. -/
theorem objMk_vertex_eq (O : modularComplexGroupoid G p cusp ι) : objMk (vertex O) = O :=
  objMk_vertex O

/-- Property. The objects are the isomorphism classes of the ribbon graphs of the surface: two
ideal triangulations give the same object exactly when a symmetry of the Farey set carries one
to the other, up to the indexing of the edges. -/
theorem objMk_modularVertex_eq_iff {T T' : IdealTriangulation G p cusp ι} :
    (objMk T.modularVertex : modularComplexGroupoid G p cusp ι) = objMk T'.modularVertex ↔
      ∃ (φ : orderNormalizer G C) (π : Equiv.Perm ι), φ • T = T'.reindex π := by
  rw [objMk_eq_objMk_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    rw [smul_modularVertex, eq_comm, modularVertex_eq_iff] at hφ
    obtain ⟨π, hπ⟩ := hφ
    exact ⟨φ, π, hπ⟩
  · rintro ⟨φ, π, h⟩
    exact ⟨φ, by rw [smul_modularVertex, h, modularVertex_reindex]⟩

/-- Property. Every object of the modular groupoid is the object of an ideal triangulation. -/
theorem exists_objMk_modularVertex_eq (O : modularComplexGroupoid G p cusp ι) :
    ∃ T : IdealTriangulation G p cusp ι, objMk T.modularVertex = O := by
  obtain ⟨T, hT⟩ := (vertex O).exists_eq
  exact ⟨T, by rw [hT, objMk_vertex]⟩

/-! ### The choice of the representatives -/

/-- Property. The choice of the representative vertices is harmless: the modular groupoid is
equivalent, by the inclusion, to the groupoid of the equivariant arrows between all the vertices
of the modular complex. -/
theorem isEquivalence_inducedFunctor_vertex :
    (inducedFunctor (vertex (G := G) (p := p) (cusp := cusp) (ι := ι))).IsEquivalence := by
  have : (inducedFunctor (vertex (G := G) (p := p) (cusp := cusp) (ι := ι))).EssSurj := by
    refine ⟨fun v => ⟨objMk v, ?_⟩⟩
    obtain ⟨φ, hφ⟩ := exists_smul_eq_vertex v
    exact ⟨((Groupoid.isoEquivHom _ _).symm (Arrow.mk φ [] (isWalk_nil.2 hφ))).symm⟩
  exact { }

/-- Property. Another choice of a representative vertex in every orbit gives an equivalent
groupoid. -/
theorem nonempty_equivalence_of_forall_objMk_eq
    (r : modularComplexGroupoid G p cusp ι → ModularVertex G p cusp ι)
    (hr : ∀ O, objMk (r O) = O) :
    Nonempty (modularComplexGroupoid G p cusp ι ≌
      InducedCategory (ModularVertex G p cusp ι) r) := by
  have := isEquivalence_inducedFunctor_vertex (G := G) (p := p) (cusp := cusp) (ι := ι)
  have : (inducedFunctor r).EssSurj := by
    refine ⟨fun v => ⟨objMk v, ?_⟩⟩
    obtain ⟨φ, hφ⟩ := objMk_eq_objMk_iff.1 (hr (objMk v)).symm
    exact ⟨((Groupoid.isoEquivHom _ _).symm (Arrow.mk φ [] (isWalk_nil.2 hφ))).symm⟩
  have : (inducedFunctor r).IsEquivalence := { }
  exact ⟨(inducedFunctor vertex).asEquivalence.trans (inducedFunctor r).asEquivalence.symm⟩

end Rules

/-! ### Surfaces with finitely many edges -/

section Finite

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Finite ι]
variable {O O' : modularComplexGroupoid G p cusp ι}

/-- Property. On a surface with finitely many edges the modular complex is simply connected,
as the source's is: two edge paths with the same ends are homotopic, so that the morphism of a
pair of a mapping class and an edge path does not depend on the path. -/
theorem homMk_eq_homMk_of_isWalk (φ : orderNormalizer G C) {ℓ ℓ' : List (ModularVertex G p cusp ι)}
    (h : IsWalk (φ • vertex O) ℓ (vertex O')) (h' : IsWalk (φ • vertex O) ℓ' (vertex O')) :
    homMk φ ℓ h = homMk φ ℓ' h' :=
  homMk_eq_homMk_iff_of_finite.2 ⟨1, fun _ => (one_smul G _).symm⟩

/-- Property. On a surface with finitely many edges a morphism of the modular groupoid is
determined by its mapping class, and different mapping classes give different morphisms: two
pairs give the same morphism exactly when their symmetries differ by the action of an element
of the fundamental group. -/
theorem homMk_eq_homMk_iff_exists {φ φ' : orderNormalizer G C}
    {ℓ ℓ' : List (ModularVertex G p cusp ι)} {h : IsWalk (φ • vertex O) ℓ (vertex O')}
    {h' : IsWalk (φ' • vertex O) ℓ' (vertex O')} :
    homMk φ ℓ h = homMk φ' ℓ' h' ↔
      ∃ g : G, ∀ c : C, (φ' : Equiv.Perm C) c = g • (φ : Equiv.Perm C) c :=
  homMk_eq_homMk_iff_of_finite

/-- Property. On a surface with finitely many edges the modular complex is connected: every
mapping class is the first component of a morphism between any two objects. -/
theorem exists_isWalk_smul_vertex (O O' : modularComplexGroupoid G p cusp ι)
    (φ : orderNormalizer G C) :
    ∃ ℓ : List (ModularVertex G p cusp ι), IsWalk (φ • vertex O) ℓ (vertex O') :=
  exists_isWalk _ _

/-- Property. The modular groupoid of a surface with finitely many edges is connected: any two
objects are joined by a morphism. -/
theorem nonempty_hom (O O' : modularComplexGroupoid G p cusp ι) : Nonempty (O ⟶ O') := by
  obtain ⟨ℓ, h⟩ := exists_isWalk_smul_vertex O O' 1
  exact ⟨homMk 1 ℓ h⟩

/-- Property. On a surface with finitely many edges every object of the modular groupoid has
the mapping class group as its group of automorphisms, the claim of the source: the symmetries
of the Farey set map onto the automorphisms of the object, products going to composites, and
the symmetries that give the identity are exactly the actions of the elements of the
fundamental group. -/
theorem exists_monoidHom_end (O : modularComplexGroupoid G p cusp ι) :
    ∃ F : orderNormalizer G C →* End O, Function.Surjective F ∧
      ∀ φ : orderNormalizer G C, F φ = 1 ↔ ∃ g : G, ∀ c : C, (φ : Equiv.Perm C) c = g • c := by
  choose L hL using fun φ : orderNormalizer G C => exists_isWalk_smul_vertex O O φ
  refine ⟨{ toFun := fun φ => homMk φ (L φ) (hL φ), map_one' := ?_, map_mul' := ?_ }, ?_, ?_⟩
  · exact homMk_eq_homMk_iff_of_finite.2 ⟨1, fun _ => (one_smul G _).symm⟩
  · intro φ ψ
    exact homMk_eq_homMk_iff_of_finite.2 ⟨1, fun _ => (one_smul G _).symm⟩
  · intro f
    obtain ⟨φ, ℓ, h, rfl⟩ := hom_eq_homMk f
    exact ⟨φ, homMk_eq_homMk_of_isWalk φ _ _⟩
  · intro φ
    refine (homMk_eq_homMk_iff_of_finite (h' := isWalk_nil.2 (one_smul _ _))).trans ?_
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, fun c => by rw [eq_inv_smul_iff]; exact (hg c).symm⟩
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, fun c => by rw [hg c, inv_smul_smul]; rfl⟩

end Finite

/-! ### The modular groupoid of Chekhov and Fock -/

section Link

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Link. The objects of the modular groupoid are the isomorphism classes of the ribbon graphs
of the surface, the combinatorial types `FareySet.GraphType` of Chekhov and Fock: a bijection
sends the object of the vertex of every ideal triangulation to the combinatorial type of the
triangulation. -/
theorem exists_equiv_graphType :
    ∃ e : modularComplexGroupoid G p cusp ι ≃ GraphType G p cusp ι,
      ∀ T : IdealTriangulation G p cusp ι, e (objMk T.modularVertex) = T.graphType := by
  choose τ hτ using exists_objMk_modularVertex_eq (G := G) (p := p) (cusp := cusp) (ι := ι)
  have key : ∀ T : IdealTriangulation G p cusp ι,
      (τ (objMk T.modularVertex)).graphType = T.graphType := fun T =>
    graphType_eq_iff_exists_reindex.2 (objMk_modularVertex_eq_iff.1 (hτ _))
  refine ⟨Equiv.ofBijective (fun O => (τ O).graphType) ⟨fun O O' h => ?_, fun t => ?_⟩, key⟩
  · rw [← hτ O, ← hτ O']
    exact objMk_modularVertex_eq_iff.2 (graphType_eq_iff_exists_reindex.1 h)
  · obtain ⟨T, rfl⟩ := exists_graphType_eq t
    exact ⟨objMk T.modularVertex, key T⟩

/-- Property. The modular groupoid of a surface with finitely many edges has finitely many
objects. -/
theorem finite_modularComplexGroupoid [Finite ι] :
    Finite (modularComplexGroupoid G p cusp ι) := by
  obtain ⟨e, -⟩ := exists_equiv_graphType (G := G) (p := p) (cusp := cusp) (ι := ι)
  have := finite_graphType (G := G) (p := p) (cusp := cusp) (ι := ι)
  exact Finite.of_equiv _ e.symm

/-- Link. On a surface with finitely many edges, the modular groupoid of the modular complex is
equivalent to the modular groupoid `FareySet.modularGroupoid` of Chekhov and Fock, whose objects are
the types of the triangulations with indexed edges and whose morphisms are the classes of the pairs
of marked embeddings.  For every object `O` choose a marked embedding `e O` whose image is the
representative graph of `O` with an indexing of its edges.  Then there is an equivalence that sends
`O` to the type of this marked graph, and the class of a pair `(φ, ℓ)` from `O` to `O'` to the class
of the pair of marked embeddings `(φ • e O, e O')`. -/
theorem exists_isEquivalence_modularGroupoid [Finite ι] :
    ∃ (F : modularComplexGroupoid G p cusp ι ⥤ modularGroupoid G p cusp ι)
      (e : ∀ O, MarkedEmbedding (F.obj O)),
      (∀ O, (e O).image.modularVertex = vertex O) ∧
      (∀ (O O' : modularComplexGroupoid G p cusp ι) (φ : orderNormalizer G C)
        (ℓ : List (ModularVertex G p cusp ι)) (h : IsWalk (φ • vertex O) ℓ (vertex O')),
        F.map (homMk φ ℓ h) = ((φ : MappingClassGroup G C) • e O).hom (e O')) ∧
      F.IsEquivalence := by
  choose τ hτ using fun O : modularComplexGroupoid G p cusp ι => (vertex O).exists_eq
  choose e he using fun O => MarkedEmbedding.exists_image_eq (a := (τ O).modularClass) rfl
  choose Φ L hL hΦ using fun (O O' : modularComplexGroupoid G p cusp ι) (f : O ⟶ O') =>
    hom_eq_homMk f
  have key : ∀ (O O' : modularComplexGroupoid G p cusp ι) (φ : orderNormalizer G C)
      (ℓ : List (ModularVertex G p cusp ι)) (h : IsWalk (φ • vertex O) ℓ (vertex O')),
      (Φ O O' (homMk φ ℓ h) : MappingClassGroup G C) = φ := fun O O' φ ℓ h =>
    mappingClass_eq_iff.2 (homMk_eq_homMk_iff_of_finite.1 (hΦ O O' (homMk φ ℓ h)))
  let F : modularComplexGroupoid G p cusp ι ⥤ modularGroupoid G p cusp ι :=
    { obj := fun O => (τ O).modularClass
      map := fun {O O'} f => ((Φ O O' f : MappingClassGroup G C) • e O).hom (e O')
      map_id := fun O => by
        have h1 : (Φ O O (𝟙 O) : MappingClassGroup G C) = 1 :=
          key O O 1 [] (isWalk_nil.2 (one_smul _ _))
        rw [h1, one_smul]
        exact (e O).hom_self
      map_comp := fun {O O' O''} f g => by
        obtain ⟨φ, ℓ, h, rfl⟩ := hom_eq_homMk f
        obtain ⟨ψ, m, h', rfl⟩ := hom_eq_homMk g
        rw [homMk_comp_homMk φ ψ ℓ m h h', key, key, key, QuotientGroup.mk_mul, mul_smul,
          ← MarkedEmbedding.smul_hom_smul ψ _ (e O')]
        exact (MarkedEmbedding.hom_comp_hom _ _ _).symm }
  have hF : ∀ (O O' : modularComplexGroupoid G p cusp ι) (φ : orderNormalizer G C)
      (ℓ : List (ModularVertex G p cusp ι)) (h : IsWalk (φ • vertex O) ℓ (vertex O')),
      F.map (homMk φ ℓ h) = ((φ : MappingClassGroup G C) • e O).hom (e O') :=
    fun O O' φ ℓ h => by rw [← key O O' φ ℓ h]
  have hfaith : F.Faithful := ⟨fun {O O' f g} h => by
    obtain ⟨φ, ℓ, k, rfl⟩ := hom_eq_homMk f
    obtain ⟨ψ, m, k', rfl⟩ := hom_eq_homMk g
    rw [hF, hF] at h
    obtain ⟨χ, h1, h2⟩ := MarkedEmbedding.hom_eq_hom_iff.1 h
    rw [MarkedEmbedding.smul_left_injective (h2.trans (one_smul _ _).symm), one_smul] at h1
    exact homMk_eq_homMk_iff_of_finite.2
      (mappingClass_eq_iff.1 (MarkedEmbedding.smul_left_injective h1).symm)⟩
  have hfull : F.Full := ⟨fun {O O'} g => by
    obtain ⟨x, rfl⟩ := (e O).exists_eq_hom g
    obtain ⟨φ, rfl⟩ := (e O').exists_smul_eq x
    induction φ using QuotientGroup.induction_on with
    | _ φ =>
      obtain ⟨ℓ, h⟩ := exists_isWalk (φ⁻¹ • vertex O) (vertex O')
      refine ⟨homMk φ⁻¹ ℓ h, ?_⟩
      rw [hF, ← MarkedEmbedding.smul_hom_smul (φ : MappingClassGroup G C) _ (e O'),
        QuotientGroup.mk_inv, smul_inv_smul]⟩
  have hsurj : F.EssSurj := ⟨fun a => by
    obtain ⟨T, rfl⟩ := exists_modularClass_eq a
    obtain ⟨g, -⟩ := exists_isModularHom (τ (objMk T.modularVertex)) T
    exact ⟨objMk T.modularVertex, ⟨(Groupoid.isoEquivHom _ _).symm g⟩⟩⟩
  exact ⟨F, e, fun O => by rw [he, hτ], hF, { }⟩

end Link

/-! ### The square -/

section Square

open Polygon

/-- Example. The two triangulations of the square give two different vertices of its modular
complex, which are joined by an edge. -/
theorem square_adj : (square true).modularVertex.Adj (square false).modularVertex :=
  ⟨_, _, 4, square_isFlip, rfl, rfl⟩

/-- Example. The modular groupoid of the square has one object: the rotation by one vertex
carries each of the two triangulations to the other, so that the two vertices of the modular
complex form one orbit. -/
theorem objMk_square_true_eq :
    objMk (square true).modularVertex = objMk (square false).modularVertex :=
  objMk_modularVertex_eq_iff.2
    ⟨⟨finRotate 4, finRotate_mem_orderNormalizer⟩, _, finRotate_smul_square true _⟩

/-- Example. The half-turn of the square is a graph automorphism of every vertex of the modular
complex of the square: it carries every triangulation to a triangulation with the same
edges. -/
theorem squareRotation_sq_smul_vertex
    (O : modularComplexGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5)) :
    (squareRotation * squareRotation) • vertex O = vertex O := by
  obtain ⟨T, hT⟩ := (vertex O).exists_eq
  rw [← hT, smul_modularVertex]
  exact Subtype.ext (Set.ext fun s => isEdge_squareRotation_sq_smul_iff T s)

/-- Example. The automorphism `(g, constant path)` of the half-turn `g` of the square, a graph
automorphism other than the identity, is not an identity of the modular groupoid: the
stabilisers of the vertices are kept. -/
theorem homMk_squareRotation_sq_ne_id
    (O : modularComplexGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5)) :
    ∃ h : IsWalk ((squareRotation * squareRotation) • vertex O) [] (vertex O),
      homMk (squareRotation * squareRotation) [] h ≠ 𝟙 O := by
  refine ⟨isWalk_nil.2 (squareRotation_sq_smul_vertex O), fun e => ?_⟩
  obtain ⟨⟨g, hg⟩, -⟩ := homMk_eq_homMk_iff.1 e
  have h0 := hg 0
  rw [bot_smul_eq] at h0
  revert h0
  decide

/-- Non-example. In the modular complex of the square a vertex followed by itself is not an
edge path: an edge joins the two different triangulations of a diagonal exchange. -/
theorem not_isWalk_singleton_self_square
    (O : modularComplexGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5)) :
    ¬ IsWalk ((1 : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) • vertex O)
      [vertex O] (vertex O) :=
  not_isWalk_singleton_self O

end Square

/-! ### The pentagon and the hexagon -/

section Faces

open Polygon

attribute [local instance] sbtwDecidable

/-- Example. The modular complex of the pentagon has a pentagonal face: at the representative
vertex of the object of the pentagon cut from the vertex `0`, the diagonal exchanges in the two
diagonals, which have one corner between them, span a pentagon. -/
theorem exists_isPentagon_pentagon :
    ∃ (O : modularComplexGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 5)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7))
      (b c d e : ModularVertex (⊥ : Subgroup (Equiv.Perm (Fin 5)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7)),
      IsPentagon (vertex O) b c d e := by
  obtain ⟨φ, hφ⟩ := exists_smul_eq_vertex (pentagon 0 true).modularVertex
  obtain ⟨c, d, h⟩ := exists_isPentagon (T := φ • pentagon 0 true) hφ
    ((pentagon_isFlip 0 true).smul φ) ((pentagon_isFlip 2 false).symm.smul φ) (by decide) (by
      rw [cornerCount_smul, cornerCount_smul, cornerCount_eq_card, cornerCount_eq_card]
      decide)
  exact ⟨_, _, c, d, _, h⟩

/-- Example. The modular complex of the hexagon has a square face: at the representative vertex
of the object of the hexagon cut by the three diagonals from the vertex `0`, the diagonal
exchanges in the first and in the last diagonal, which are not sides of one face, span a
square. -/
theorem exists_isSquare_hexagon :
    ∃ (O : modularComplexGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 6)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9)) (Fin 9))
      (b c d : ModularVertex (⊥ : Subgroup (Equiv.Perm (Fin 6)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9)) (Fin 9)),
      IsSquare (vertex O) b c d := by
  have hq : (hexagon true).IsLiftedSquare 1 2 3 0 := by
    refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [IsEdge, hexagon_label]
      decide
  have hq' : (hexagon true).IsLiftedSquare 3 4 5 0 := by
    refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [IsEdge, hexagon_label]
      decide
  obtain ⟨T₆, h₆, -⟩ := hq.exists_isFlip (k := 6) (by rw [hexagon_label]; decide)
    (by rw [hexagon_label]; decide) (by rw [hexagon_label]; decide)
    (by rw [hexagon_label]; decide) (by rw [hexagon_label]; decide)
  obtain ⟨T₈, h₈, -⟩ := hq'.exists_isFlip (k := 8) (by rw [hexagon_label]; decide)
    (by rw [hexagon_label]; decide) (by rw [hexagon_label]; decide)
    (by rw [hexagon_label]; decide) (by rw [hexagon_label]; decide)
  obtain ⟨φ, hφ⟩ := exists_smul_eq_vertex (hexagon true).modularVertex
  obtain ⟨c, h⟩ := exists_isSquare (T := φ • hexagon true) hφ (h₆.smul φ) (h₈.smul φ)
    (by decide) (by rw [cornerCount_smul, cornerCount_eq_card]; decide)
    (by rw [cornerCount_smul, cornerCount_eq_card]; decide)
  exact ⟨_, _, c, _, h⟩

end Faces

/-! ### The sphere with three punctures -/

section Sphere

open Modular

/-- Example. On the sphere with three punctures, the translation by `2`, an element of the
fundamental group that moves cusps, gives the identity of every object: the first component of
a morphism is a mapping class. -/
theorem homMk_smulPerm_translation
    (O : modularComplexGroupoid sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) (Fin 3)) :
    ∃ h : IsWalk ((smulPerm (⟨translation, translation_mem⟩ : sanov) :
        orderNormalizer sanov Cusp) • vertex O) [] (vertex O),
      homMk (smulPerm (⟨translation, translation_mem⟩ : sanov)) [] h = 𝟙 O :=
  homMk_smulPerm _

/-- Value. Every object of the modular groupoid of the sphere with three punctures has exactly
six automorphisms: they form the mapping class group of the sphere, which permutes the three
punctures in all ways. -/
theorem card_end_of_sphere
    (O : modularComplexGroupoid sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) (Fin 3)) :
    Nat.card (O ⟶ O) = 6 := by
  choose L hL using fun φ : orderNormalizer sanov Cusp => exists_isWalk_smul_vertex O O φ
  choose ψ hψ using exists_smul_thricePuncturedSphere_eq_reindex
  have hiff : ∀ φ φ' : orderNormalizer sanov Cusp, homMk φ (L φ) (hL φ) = homMk φ' (L φ') (hL φ') ↔
      φ' • thricePuncturedSphere = φ • thricePuncturedSphere := by
    intro φ φ'
    rw [homMk_eq_homMk_iff_exists]
    constructor
    · rintro ⟨g, hg⟩
      exact IdealTriangulation.smul_eq_smul_of_forall_apply_eq_smul hg _
    · intro h
      have h1 : (φ⁻¹ * φ') • thricePuncturedSphere = thricePuncturedSphere := by
        rw [mul_smul, h, inv_smul_smul]
      obtain ⟨g₀, hg₀⟩ := exists_eq_smulPerm_of_smul_thricePuncturedSphere _ h1
      obtain ⟨g₁, hg₁⟩ := φ.2.2.1 g₀
      refine ⟨g₁, fun c => ?_⟩
      have h2 : φ' = φ * smulPerm g₀ := by rw [← hg₀, mul_inv_cancel_left]
      rw [h2, ← hg₁]
      rfl
  have hbij : Function.Bijective fun σ : Equiv.Perm (Fin 3) =>
      homMk (ψ σ) (L (ψ σ)) (hL (ψ σ)) := by
    refine ⟨fun σ σ' h => ?_, fun f => ?_⟩
    · have h1 := (hiff _ _).1 h
      rw [hψ, hψ] at h1
      exact (reindex_left_injective _ h1).symm
    · obtain ⟨φ, ℓ, h, rfl⟩ := hom_eq_homMk f
      obtain ⟨σ, hσ⟩ := exists_smul_thricePuncturedSphere_eq_reindex_of_mem φ
      refine ⟨σ, ((hiff _ _).2 ?_).trans (homMk_eq_homMk_of_isWalk φ _ _)⟩
      rw [hσ, hψ]
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  rfl

end Sphere

/-! ### The torus with one puncture -/

section Torus

open Modular

/-- Example. On the torus with one puncture the elliptic involution, through its lift `x ↦ -1 / x`
to the cusps, is a graph automorphism of every vertex of the modular complex. -/
theorem rotation_smul_vertex
    (O : modularComplexGroupoid torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3)) :
    (⟨MulAction.toPerm rotation, toPerm_mem_orderNormalizer_of_normal torusGroup rotation⟩ :
      orderNormalizer torusGroup Cusp) • vertex O = vertex O := by
  obtain ⟨T, hT⟩ := (vertex O).exists_eq
  rw [← hT, smul_modularVertex]
  exact congrArg modularVertex ((smul_eq_iff_smul_eq puncturedTorus T ⟨_, _⟩).mp
    (map_rotation_puncturedTorus _))

/-- Example. On the torus with one puncture the automorphism `(g, constant path)` of the
elliptic involution `g`, a graph automorphism of the representative vertex of every object, is
not the identity of the object. -/
theorem homMk_rotation_ne_id
    (O : modularComplexGroupoid torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3)) :
    ∃ h : IsWalk ((⟨MulAction.toPerm rotation,
        toPerm_mem_orderNormalizer_of_normal torusGroup rotation⟩ :
        orderNormalizer torusGroup Cusp) • vertex O) [] (vertex O),
      homMk _ [] h ≠ 𝟙 O := by
  refine ⟨isWalk_nil.2 (rotation_smul_vertex O), fun e => ?_⟩
  obtain ⟨⟨g, hg⟩, -⟩ := homMk_eq_homMk_iff.1 e
  refine not_exists_torusGroup_smul_eq_rotation ⟨g⁻¹, fun x => ?_⟩
  rw [eq_inv_smul_iff]
  exact (hg x).symm

end Torus

end ModularComplexSanity

end FareySet
