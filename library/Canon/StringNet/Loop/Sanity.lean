import Canon.StringNet.Loop
import Canon.StringNet.Basic.Sanity
import Canon.Lemmas.StringNet.CrossRelationsPointed
import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.EdgeMoveClosed
import Canon.Lemmas.StringNet.LoopsRebase
import Canon.Lemmas.StringNet.LoopsReorient
import Canon.Lemmas.StringNet.PointedSkelLoop
import Canon.Lemmas.StringNet.VecGWeights
import Canon.Lemmas.StringNet.VertexMoveClosed
import Canon.Lemmas.TensorCat.PointedSkelPivotal

/-!
# Tests for the string-net space of a closed surface

* The relation. In the closed surface the graph with a loop around the vertex of a dart, joined
  to the strand across the dart by an endomorphism `φ`, is the graph with the partial trace of
  `φ` on that strand. When the base darts are sides of their faces this holds at every dart. For
  `φ` the cap and the cup of the colour of the loop it is the picture of Lemma 3.7 of the
  source: the strand of a bundle that runs around the vertex on the other side is the bundle
  itself. For `φ` the identity a closed loop around a vertex is removed for the right trace of
  the identity of its colour. The partial trace of the identity is that trace next to the
  strand, and the partial trace of the cap and the cup is the identity.
* The quotient. The map to the closed surface is surjective, its kernel is spanned by the
  relations, and a linear map factors through it, in one way only, exactly when it respects
  the relations. Another orientation of the edges or other base darts of the faces give an
  isomorphic space, compatibly with the maps from the surface without the vertices.
* Spherical fusion categories over an algebraically closed field of characteristic zero: the
  relations are spanned by the removals of closed loops around the vertices for the dimensions
  of their colours, and the string-net space of the sphere with one vertex and one edge is
  one-dimensional, Corollary 3.8 of the source. The plaquette operators do not change the
  class in the closed surface, and the vectors that they all fix form a copy of its string-net
  space, Theorem 3.9 (3) of the source. The composite (5.2) from the state space is surjective,
  and it is bijective on the range of the state sum of the cylinder (Lemma 5.4, Theorem 5.1).
* Values, for the pointed category `TensorCat.PointedSkel k A` of a group `A` with a pivotal
  structure, a character `t` of `A`. On the sphere with one vertex a loop around the vertex is
  contractible in the complement of the vertex, where it is the dimension `t(a)⁻¹` of its
  colour, and across the vertex, where it is `t(a)`. So the string-net space of the sphere is
  one-dimensional when the pivotal structure is spherical, as in Corollary 3.8, and zero when
  it is not. The same holds for the sphere with the theta graph, where a loop around
  the annulus is contracted across either of the two vertices; there the map from the annulus
  to the sphere is not injective when the group is not trivial.
  On the torus with the theta graph a loop around a vertex is contractible on the side of the
  vertex only, and no condition on the pivotal structure appears: a coloured graph with the
  labels `x₀`, `x₁`, `x₂` is a multiple of the graph with the labels `x₀ x₂⁻¹`, `x₁ x₂⁻¹`, `1`,
  and for a finite commutative group `A` the string-net space of the torus has dimension
  `|A|²`, which is `4` for the group with two elements, and the kernel of the map from the
  torus without the two vertices has dimension `|A|³ - |A|²`.
* Constructed categories and decompositions. The moves M1 and M2 of the source give isomorphic
  spaces; `Vec_G^ω` and the pointed category of `ℤˣ` with the pivotal structure of the sign
  give values on spheres and on the torus.
-/

namespace StringNet

namespace LoopSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB Autonomous
  BasicSanity

universe w v u t

/-! ### The relation -/

section Relation

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The relation of the closed surface: the graph with a loop coloured `A` around the vertex of
the dart `d₀`, joined to the strand across `d₀` by an endomorphism `φ`, and the graph with the
partial trace of `φ` on that strand have the same class in the closed surface. -/
theorem toClosed_couponMk {d₀ : D} (hd₀ : d₀ ∈ walk M (base (M.face d₀))) (A : C)
    (G : Graph C M o base)
    (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀) :
    toClosed k C M o base (couponMk k o base (loopAt (M.vert d₀) A)
        (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
        (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ)) =
      toClosed k C M o base (mk k M o base G.1 fun f =>
        G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))) :=
  (Submodule.Quotient.eq _).2 (couponMk_sub_mk_mem_crossRelations k o base A G d₀ φ hd₀)

omit [Preadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- When the base dart of every face is a side of that face, every dart is on the walk around
its face: the relation of the closed surface holds at every dart. -/
theorem mem_walk_base_face (hbase : ∀ f, M.face (base f) = f) (d : D) :
    d ∈ walk M (base (M.face d)) :=
  (mem_walk_base_iff M hbase _ _).2 rfl

omit [Field k] [Preadditive C] [Linear k C] in
/-- The partial trace of the identity is the right trace of the identity of the colour of the
loop, next to the strand. -/
theorem traceLeft_id (A Z : C) :
    traceLeft A Z (𝟙 _) = (λ_ Z).inv ≫ rightTrace (𝟙 A) ▷ Z ≫ (λ_ Z).hom := by
  rw [StringNet.traceLeft_id, rightTrace, Category.id_comp]
  rfl

omit [Field k] [Preadditive C] [Linear k C] in
/-- The partial trace of the cap and the cup of `A` on `Aᘁ ⊗ (A ⊗ Z)` is the identity: the
strand `A` that runs around the vertex, pulled across it, is the strand itself. -/
theorem traceLeft_cap_cup (A Z : C) :
    traceLeft A (A ⊗ Z) ((α_ (Aᘁ : C) A Z).inv ≫
      (ε_ A (Aᘁ : C) ≫ pivotalCoevaluation A) ▷ Z ≫ (α_ (Aᘁ : C) A Z).hom) = 𝟙 (A ⊗ Z) :=
  traceLeft_cupCap A Z

/-- Lemma 3.7 of the source, in the normal form of graphs dual to the cell decomposition: let
the strand across the dart `d₀` be a bundle of a strand coloured by the colour of the loop and
a strand `Z`. The graph in which the first strand of the bundle runs around the vertex of `d₀`
on the other side, which is the graph with a loop around the vertex joined to the bundle by
the cap and the cup, has the class of the graph itself in the closed surface. -/
theorem toClosed_couponMk_cap_cup {d₀ : D} (hd₀ : d₀ ∈ walk M (base (M.face d₀))) (A Z : C)
    (G : Graph C M o base) (e : leg M o G.1 d₀ ≅ loopAt (M.vert d₀) A (M.vert d₀) ⊗ Z) :
    toClosed k C M o base (couponMk k o base (loopAt (M.vert d₀) A)
        (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
        (couponAt o (loopAt (M.vert d₀) A) G.1 d₀
          (_ ◁ e.hom ≫ (α_ _ _ Z).inv ≫ (ε_ _ _ ≫ pivotalCoevaluation _) ▷ Z ≫
            (α_ _ _ Z).hom ≫ _ ◁ e.inv))) =
      toClosed k C M o base (mk k M o base G.1 G.2) := by
  classical
  have h := traceLeft_cupCap_conj e
  rw [cupCap, Category.assoc, Category.assoc] at h
  rw [toClosed_couponMk k M o base hd₀, h, legAt_id]
  simp only [listMap_id, Category.comp_id]

end Relation

/-! ### The quotient -/

section Quotient

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- Every class of the closed surface comes from the surface without the vertices. -/
theorem toClosed_surjective : Function.Surjective (toClosed k C M o base) :=
  Submodule.mkQ_surjective _

/-- The elements of the string-net space of the surface without the vertices that vanish in the
closed surface are the combinations of the relations that pull a strand across a vertex. -/
theorem ker_toClosed :
    LinearMap.ker (toClosed k C M o base) = crossRelations k C M o base :=
  Submodule.ker_mkQ _

/-- Two elements of the string-net space of the surface without the vertices have the same
class in the closed surface exactly when they differ by a combination of the relations that
pull a strand across a vertex. -/
theorem toClosed_eq_iff (x y : space k C M o base) :
    toClosed k C M o base x = toClosed k C M o base y ↔
      x - y ∈ crossRelations k C M o base :=
  Submodule.Quotient.eq _

/-- The relations of the closed surface are those of Lemma 3.7 of the source and no more: the
elements that vanish in the closed surface are the combinations of the differences of two
graphs that differ by moving a strand across a vertex. In the second graph the strand across
the dart `d₀` is split into a strand coloured like the loop and strands `Z` by `u` and put
together again by `v`; in the first the first strand runs around the vertex of `d₀` on the
other side, as a loop joined to the bundle by the cap and the cup. -/
theorem ker_toClosed_eq_span_cap_cup (hbase : ∀ f, M.face (base f) = f) :
    LinearMap.ker (toClosed k C M o base) = Submodule.span k
      {x | ∃ (A : C) (G : Graph C M o base) (d₀ : D) (Z : C)
          (u : leg M o G.1 d₀ ⟶ loopAt (M.vert d₀) A (M.vert d₀) ⊗ Z)
          (v : loopAt (M.vert d₀) A (M.vert d₀) ⊗ Z ⟶ leg M o G.1 d₀),
          d₀ ∈ walk M (base (M.face d₀)) ∧
          x = couponMk k o base (loopAt (M.vert d₀) A)
                (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
                (couponAt o (loopAt (M.vert d₀) A) G.1 d₀
                  (_ ◁ u ≫ (α_ _ _ Z).inv ≫ (ε_ _ _ ≫ pivotalCoevaluation _) ▷ Z ≫
                    (α_ _ _ Z).hom ≫ _ ◁ v)) -
              mk k M o base G.1 (fun f => G.2 f ≫
                listMap (legAt o G.1 d₀ (u ≫ v)) (walk M (base f)))} := by
  rw [ker_toClosed, crossRelations_eq_span_cupCap k o base hbase]
  simp only [cupCap, Category.assoc]

/-- The classes of the coloured graphs span the string-net space of the closed surface. -/
theorem span_range_toClosed_mk :
    Submodule.span k (Set.range fun G : Graph C M o base =>
      toClosed k C M o base (mk k M o base G.1 G.2)) = ⊤ := by
  have h := congrArg (Submodule.map (toClosed k C M o base))
    (span_range_mk (k := k) (M := M) (o := o) (base := base))
  rw [Submodule.map_span, Submodule.map_top,
    LinearMap.range_eq_top.2 (toClosed_surjective k M o base), ← Set.range_comp] at h
  exact h

/-- The universal property of the string-net space of the closed surface: a linear map on the
string-net space of the surface without the vertices that takes the same value on the graph
with a loop around a vertex joined to a strand by an endomorphism and on the graph with the
partial trace of the endomorphism on that strand factors through the closed surface in exactly
one way. -/
theorem existsUnique_comp_toClosed (hbase : ∀ f, M.face (base f) = f)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : space k C M o base →ₗ[k] W)
    (hf : ∀ (A : C) (G : Graph C M o base) (d₀ : D)
      (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
        ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀),
      d₀ ∈ walk M (base (M.face d₀)) →
      f (couponMk k o base (loopAt (M.vert d₀) A)
          (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
          (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ)) =
        f (mk k M o base G.1 fun f =>
          G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f)))) :
    ∃! g : closedSpace k C M o base →ₗ[k] W, g ∘ₗ toClosed k C M o base = f := by
  have hker : crossRelations k C M o base ≤ LinearMap.ker f := by
    rw [crossRelations_eq_span_contract k o base hbase]
    refine Submodule.span_le.2 ?_
    rintro x ⟨A, G, d₀, φ, hd₀, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hf A G d₀ φ hd₀, sub_self]
  let g₀ : closedSpace k C M o base →ₗ[k] W := (crossRelations k C M o base).liftQ f hker
  have hg₀ : g₀ ∘ₗ toClosed k C M o base = f := Submodule.liftQ_mkQ _ f hker
  refine ⟨g₀, hg₀, fun g hg => LinearMap.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := toClosed_surjective k M o base x
  exact (LinearMap.congr_fun hg y).trans (LinearMap.congr_fun hg₀ y).symm

/-- The string-net space of the empty surface is one-dimensional, the unit for the product of
Theorem 3.4 (4) of the source: there is no vertex, so there is nothing to pull across. -/
theorem finrank_closedSpace_of_isEmpty [IsEmpty D] :
    Module.finrank k (closedSpace k C M o base) = 1 := by
  have hbot : crossRelations k C M o base = ⊥ := by
    rw [crossRelations, Submodule.span_eq_bot]
    rintro x ⟨_, d₀, _⟩
    exact isEmptyElim d₀
  exact ((Submodule.quotEquivOfEqBot _ hbot).finrank_eq).trans
    finrank_space_of_isEmpty

/-- In the closed surface a closed loop around a vertex is removed for the trace of the
identity of its colour, closed on the side of the vertex: if that trace is the scalar `c`, the
graph with a loop coloured `A` around the vertex `p` is `c` times the graph. -/
theorem toClosed_mk_cornerVertex_loopAt (hbase : ∀ f, M.face (base f) = f) (p : V) (A : C)
    (c : k) (hc : rightTrace (𝟙 A) = c • 𝟙 (𝟙_ C)) (G : Graph C M o base) :
    toClosed k C M o base (mk k M o base (loopColour o (loopAt p A) G.1) fun f =>
        cornerVertex o base (loopAt p A)
          (fun d => η_ (loopAt p A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 f (G.2 f)) =
      c • toClosed k C M o base (mk k M o base G.1 G.2) := by
  rw [rightTrace, Category.id_comp] at hc
  have h := loops_apply_sub_smul_mem_crossRelations k M o base hbase p A c hc
    (mk k M o base G.1 G.2)
  rw [loops, cornerLoops_mk] at h
  rw [← map_smul]
  exact (Submodule.Quotient.eq _).2 h

/-- The choice of the orientation of the edges is harmless: the string-net spaces of the closed
surface for two orientations are isomorphic, by an isomorphism that carries the class of an
element of the string-net space of the surface without the vertices to the class of its image
under the change of orientation, which puts the dual colours on the strands across the edges
whose orientation changes. -/
theorem exists_linearEquiv_closedSpace_reorient (o' : Orientation M) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M o' base,
      ∀ x, T (toClosed k C M o base x) = toClosed k C M o' base (reorient k M o o' base x) :=
  ⟨Submodule.Quotient.equiv _ _ (reorient k M o o' base)
    (map_reorient_crossRelations o o' base), fun _ => rfl⟩

/-- The choice of the base darts of the faces is harmless: the string-net spaces of the closed
surface for two choices of the base dart of every face are isomorphic, by an isomorphism that
carries the class of an element of the string-net space of the surface without the vertices to
the class of its image under the change of the base darts, which turns the vertex of every
face. -/
theorem exists_linearEquiv_closedSpace_rebase {base' : F → D}
    (h : ∀ f, M.face (base f) = M.face (base' f)) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M o base',
      ∀ x, T (toClosed k C M o base x) = toClosed k C M o base' (rebase k o h x) :=
  ⟨Submodule.Quotient.equiv _ _ (rebase k o h) (map_rebase_crossRelations k o h),
    fun _ => rfl⟩

end Quotient

/-! ### Spherical fusion categories -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- For a spherical fusion category over an algebraically closed field of characteristic zero
the relations of the closed surface are spanned by the removals of closed loops around the
vertices: the graph with a loop coloured `A` around a vertex is the dimension of `A` times the
graph. A strand slides over the loop coloured by the simple objects weighted by their
dimensions, so nothing else is needed. -/
theorem crossRelations_eq_span_loops (hbase : ∀ f, M.face (base f) = f) :
    crossRelations k C M o base = Submodule.span k
      {x | ∃ (p : V) (A : C) (G : Graph C M o base),
        x = mk k M o base (loopColour o (loopAt p A) G.1) (fun f =>
              cornerVertex o base (loopAt p A)
                (fun d => η_ (loopAt p A (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 f (G.2 f)) -
            scalarDim k A • mk k M o base G.1 G.2} :=
  crossRelations_eq_loopRelations k C M o base hbase

/-- A plaquette operator does not change the class in the closed surface: the loops that it
adds are pulled across their vertex and leave the sum of the squares of the dimensions, which
is divided out. -/
theorem toClosed_plaquette (hbase : ∀ f, M.face (base f) = f) (p : V)
    (x : space k C M o base) :
    toClosed k C M o base (plaquette k M o base p x) = toClosed k C M o base x :=
  LinearMap.congr_fun (StringNet.toClosed_comp_plaquette k C M o base hbase p) x

/-- Theorem 3.9 (3) of the source: the map to the closed surface restricts to an isomorphism
of the space of the vectors that every plaquette operator fixes with the string-net space of
the closed surface. -/
theorem exists_linearEquiv_plaquette_fixed (hbase : ∀ f, M.face (base f) = f) :
    ∃ T : (⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1) :
        Submodule k (space k C M o base)) ≃ₗ[k] closedSpace k C M o base,
      ∀ x, T x = toClosed k C M o base x :=
  ⟨LinearEquiv.ofBijective _ (bijective_toClosed_comp_subtype_plaquette k C M o base hbase),
    fun _ => rfl⟩

/-- Corollary 3.8 of the source: for every spherical fusion category over an algebraically
closed field of characteristic zero the string-net space of the sphere, for the cell
decomposition with one vertex and one edge, is one-dimensional. -/
theorem finrank_closedSpace_loopSphere_of_isFusion (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f) :
    Module.finrank k (closedSpace k C loopSphere o base) = 1 := by
  have : IsSphericalFusion k C := {}
  have h1 := finrank_space_loopSphere_of_isSphericalFusion k (C := C) o ho base hbase
  obtain rfl := orientation_loopSphere_eq o ho
  obtain rfl := base_loopSphere_eq base hbase
  have hbot : crossRelations k C loopSphere loopSphereOrientation id = ⊥ := by
    rw [crossRelations_eq_loopRelations k C loopSphere loopSphereOrientation id hbase,
      loopRelations_loopSphere_eq_bot]
  exact ((Submodule.quotEquivOfEqBot _ hbot).finrank_eq).trans h1

/-- The composite (5.2) of the source: with square roots of the dimensions as weights, the map
from the state space to the surface without the vertices, followed by the map to the closed
surface, reaches every class. -/
theorem surjective_toClosed_comp_weightedDualGraphMap (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Function.Surjective (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1) :=
  (toClosed_surjective k M o base).comp
    (bijective_weightedDualGraphMap k M o base hbase r.1
      fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)).2

/-- Lemma 5.4 of the source, seen in the closed surface: the state sum of the cylinder becomes
the product of the operators of the vertices, so it does not change the image of a state, and
the composite (5.2) restricts to a bijection from its range, Theorem 5.1. -/
theorem toClosed_cylinderStateSum_and_bijOn (hbase : ∀ f, M.face (base f) = f)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1 ∘ₗ
        weightedCylinderSum k M o base r.1 =
      toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1 ∧
      Set.BijOn (toClosed k C M o base ∘ₗ weightedDualGraphMap k M o base r.1)
        (LinearMap.range (weightedCylinderSum k M o base r.1)) Set.univ :=
  ⟨toClosed_comp_weightedDualGraphMap_comp_weightedCylinderSum k M o base hbase r.1
      fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i),
    bijOn_toClosed_comp_weightedDualGraphMap k M o base hbase r⟩

end Fusion

/-! ### The pointed category of a group -/

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

omit [PivotalCategoryB (PointedSkel k A)] in
/-- Adding loops is a gauge transformation of the labels: the label `x` of an edge, read along
its positive dart `d`, becomes `a(u)⁻¹ x a(v)`, where the dart starts at the vertex `u` and ends
at the vertex `v`. -/
theorem loopColour_edge_as (a : V → PointedSkel k A) (X : E → PointedSkel k A) {d : D}
    (hd : o.1 d = true) :
    (loopColour o a X (M.edge d)).as =
      (a (M.vert d)).as⁻¹ * (X (M.edge d)).as * (a (M.vert (M.flip d))).as := by
  rw [loopColour_as, posDart_edge_of_pos M o hd, ← vert_flip_eq_vert_next]

/-- Loops coloured by the unit object do not change the class of a coloured graph. -/
theorem mk_cornerVertex_unit [Fintype D] [Fintype F] (hbase : ∀ f, M.face (base f) = f)
    (G : Graph (PointedSkel k A) M o base) :
    mk k M o base (loopColour o (fun _ => 𝟙_ (PointedSkel k A)) G.1) (fun f =>
        cornerVertex o base (fun _ => 𝟙_ (PointedSkel k A)) (fun _ => η_ _ _) G.1 f (G.2 f)) =
      mk k M o base G.1 G.2 := by
  have h1 : (pivotalIso (𝟙_ (PointedSkel k A))).hom.1 = 1 := PointedSkel.pivotalIso_hom_val_unit
  have h2 : (pivotalIso (𝟙_ (PointedSkel k A))).inv.1 = 1 := PointedSkel.pivotalIso_inv_val_unit
  refine mk_pointed_eq_mk hbase (fun e => ?_) (Finset.prod_congr rfl fun f _ => ?_)
  · rw [loopColour_as]
    simp
  · rw [show cornerVertex o base (fun _ => 𝟙_ (PointedSkel k A)) (fun _ => η_ _ _) G.1 f (G.2 f) =
      (graphWithLoops (PointedSkel k A) o base (fun _ => 𝟙_ (PointedSkel k A)) G).2 f from rfl,
      graphWithLoops_snd_val, h2, h1]
    simp

end Pointed

/-! ### The sphere with one vertex -/

section LoopSphere

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {o : Orientation loopSphere} {base : Fin 2 → Fin 2}

/-- On the sphere with one vertex, a loop around the vertex can be contracted in the
complement of the vertex: the class of a coloured graph with a loop coloured `a` around the
vertex is the dimension of `a` times the class of the graph. -/
theorem mk_graphWithLoops_loopSphere (hbase : ∀ f, loopSphere.face (base f) = f) (p : Fin 1)
    (a : PointedSkel k A) (G : Graph (PointedSkel k A) loopSphere o base) :
    mk k loopSphere o base (graphWithLoops (PointedSkel k A) o base (loopAt p a) G).1
        (graphWithLoops (PointedSkel k A) o base (loopAt p a) G).2 =
      scalarDim k a • mk k loopSphere o base G.1 G.2 := by
  have hla : ∀ v : Fin 1, loopAt p a v = a := fun v => if_pos (Subsingleton.elim v p)
  have hflip : loopSphere.flip 0 = 1 := by decide
  have ho : o.1 1 = !o.1 0 := by rw [← hflip, o.2]
  have hprod : ∏ f, ((graphWithLoops (PointedSkel k A) o base (loopAt p a) G).2 f).1 =
      scalarDim k a * ∏ f, (G.2 f).1 := by
    rw [Fin.prod_univ_two, Fin.prod_univ_two, graphWithLoops_snd_val, graphWithLoops_snd_val,
      base_loopSphere hbase, base_loopSphere hbase, walk_loopSphere, walk_loopSphere,
      PointedSkel.scalarDim_eq]
    have hinv : ∀ v, (pivotalIso (loopAt p a v)).inv.1 = (pivotalIso a).inv.1 := fun v => by
      rw [hla v]
    have hhom : ∀ v, (pivotalIso (loopAt p a v)).hom.1 = (pivotalIso a).hom.1 := fun v => by
      rw [hla v]
    simp only [hinv, hhom, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ho]
    have h := PointedSkel.pivotalIso_hom_val_mul_inv_val a
    cases o.1 0
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
      linear_combination ((pivotalIso a).inv.1 * (G.2 0).1 * (G.2 1).1) * h
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true]
      linear_combination ((pivotalIso a).inv.1 * (G.2 0).1 * (G.2 1).1) * h
  apply pointedCoeff_injective hbase
  rw [pointedCoeff_mk, map_smul, pointedCoeff_mk, Finsupp.smul_single, smul_eq_mul, hprod]
  by_cases hX : (G.1 0).as = 1
  · congr 1
    funext e
    change (loopColour o (loopAt p a) G.1 e).as = _
    rw [loopColour_as, hla, hla, Subsingleton.elim e 0, hX]
    simp
  · have h0 : ∏ f, (G.2 f).1 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) (val_eq_zero_of_loopSphere hbase G.1 (G.2 0) hX)
    rw [h0, mul_zero, Finsupp.single_zero, Finsupp.single_zero]

/-- On the sphere with one vertex, a loop around the vertex contracted in the complement of
the vertex is the dimension of its colour times the graph, as an operator. -/
theorem loops_loopAt_mk_loopSphere (hbase : ∀ f, loopSphere.face (base f) = f) (p : Fin 1)
    (a : PointedSkel k A) (G : Graph (PointedSkel k A) loopSphere o base) :
    loops k loopSphere o base (loopAt p a) (mk k loopSphere o base G.1 G.2) =
      (pivotalIso a).inv.1 • mk k loopSphere o base G.1 G.2 := by
  rw [loops, cornerLoops_mk, ← PointedSkel.scalarDim_eq]
  exact mk_graphWithLoops_loopSphere hbase p a G

/-- On the sphere with one vertex and a spherical pivotal structure the relations of the
closed surface already hold in the string-net space of the complement of the vertex. -/
theorem crossRelations_loopSphere [IsSpherical (PointedSkel k A)]
    (hbase : ∀ f, loopSphere.face (base f) = f) :
    crossRelations k (PointedSkel k A) loopSphere o base = ⊥ := by
  refine crossRelations_pointedSkel_eq_bot o base hbase fun p a G => ?_
  rw [loops_loopAt_mk_loopSphere hbase]
  congr 1
  have h1 := PointedSkel.isSpherical_iff.1 (inferInstance : IsSpherical (PointedSkel k A)) a
  have h2 := PointedSkel.pivotalIso_hom_val_mul_inv_val a
  calc (pivotalIso a).inv.1
      = (pivotalIso a).hom.1 * (pivotalIso a).hom.1 * (pivotalIso a).inv.1 := by
        rw [h1, one_mul]
    _ = (pivotalIso a).hom.1 := by rw [mul_assoc, h2, mul_one]

/-- Corollary 3.8 of the source for the sphere with one vertex: for a spherical pivotal
structure the string-net space of the sphere is one-dimensional. -/
theorem finrank_closedSpace_loopSphere [IsSpherical (PointedSkel k A)]
    (hbase : ∀ f, loopSphere.face (base f) = f) :
    Module.finrank k (closedSpace k (PointedSkel k A) loopSphere o base) = 1 := by
  have h : LinearMap.ker (toClosed k (PointedSkel k A) loopSphere o base) = ⊥ := by
    rw [ker_toClosed, crossRelations_loopSphere hbase]
  have e : space k (PointedSkel k A) loopSphere o base ≃ₗ[k]
      closedSpace k (PointedSkel k A) loopSphere o base :=
    LinearEquiv.ofBijective (toClosed k (PointedSkel k A) loopSphere o base)
      ⟨LinearMap.ker_eq_bot.1 h, toClosed_surjective k loopSphere o base⟩
  rw [← e.finrank_eq, finrank_space_loopSphere hbase]

/-- The string-net space of the sphere with one vertex vanishes when the pivotal structure is
not spherical: a loop whose two dimensions differ is one of them in the complement of the
vertex and the other one across the vertex. This is why Corollary 3.8 of the source needs a
spherical category. -/
theorem finrank_closedSpace_loopSphere_of_not_isSpherical
    (h : ¬ IsSpherical (PointedSkel k A)) (hbase : ∀ f, loopSphere.face (base f) = f) :
    Module.finrank k (closedSpace k (PointedSkel k A) loopSphere o base) = 0 := by
  rw [PointedSkel.isSpherical_iff] at h
  obtain ⟨a, ha⟩ := not_forall.1 h
  have hne : (pivotalIso a).inv.1 ≠ (pivotalIso a).hom.1 := fun hc => ha (by
    have h2 := PointedSkel.pivotalIso_hom_val_mul_inv_val a
    rwa [hc] at h2)
  have htop := crossRelations_pointedSkel_eq_top o base hbase (0 : Fin 1) a _ hne
    fun G => loops_loopAt_mk_loopSphere hbase 0 a G
  have hsub : Subsingleton (closedSpace k (PointedSkel k A) loopSphere o base) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', rfl⟩ := toClosed_surjective k loopSphere o base x
    obtain ⟨y', rfl⟩ := toClosed_surjective k loopSphere o base y
    refine (Submodule.Quotient.eq _).2 ?_
    rw [htop]
    exact Submodule.mem_top
  exact Module.finrank_zero_of_subsingleton

end LoopSphere

/-! ### The theta graph on the sphere -/

section ThetaSphere

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- In the closed surface, for the pointed category of a group, a loop coloured `a` around a
vertex is removed for the scalar of the pivotal isomorphism of `a`. -/
theorem toClosed_mk_graphWithLoops_loopAt {D V E F : Type t} [Finite D]
    {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}
    (hbase : ∀ f, M.face (base f) = f) (p : V) (a : PointedSkel k A)
    (G : Graph (PointedSkel k A) M o base) :
    toClosed k (PointedSkel k A) M o base
        (mk k M o base (graphWithLoops (PointedSkel k A) o base (loopAt p a) G).1
          (graphWithLoops (PointedSkel k A) o base (loopAt p a) G).2) =
      (pivotalIso a).hom.1 • toClosed k (PointedSkel k A) M o base (mk k M o base G.1 G.2) :=
  toClosed_mk_cornerVertex_loopAt k M o base hbase p a _
    (PointedSkel.hom_ext (by rw [PointedSkel.rightTrace_val]; simp)) G

/-- On the theta graph with its edges directed from the vertex `0` to the vertex `1`, loops
around the vertices do not change the scalars at the vertices of a coloured graph. -/
theorem graphWithLoops_snd_val_theta (a : Fin 2 → PointedSkel k A)
    (G : Graph (PointedSkel k A) thetaSphere thetaOrient thetaBase) (f : Fin 3) :
    ((graphWithLoops (PointedSkel k A) thetaOrient thetaBase a G).2 f).1 = (G.2 f).1 := by
  have h1 : thetaSphere.vert (thetaBase f) = 0 := by revert f; decide
  have h2 : thetaSphere.vert ((thetaSphere.rot⁻¹ * thetaSphere.flip) (thetaNext f)) = 0 := by
    revert f; decide
  have h3 : thetaOrient.1 (thetaBase f) = true := by revert f; decide
  have h4 : thetaOrient.1 (thetaNext f) = false := by revert f; decide
  have h := PointedSkel.pivotalIso_hom_val_mul_inv_val (a 0)
  rw [graphWithLoops_snd_val, walk_thetaBase, h1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h3, h4, if_true,
    Bool.false_eq_true, if_false, mul_one, one_mul]
  rw [h2]
  linear_combination (G.2 f).1 * h

/-- On the theta graph with its edges directed from the vertex `0` to the vertex `1`, loops
coloured `a 0` and `a 1` around the two vertices change the label `x` of every edge into
`(a 0)⁻¹ x (a 1)`. -/
theorem graphWithLoops_fst_as_theta (a : Fin 2 → PointedSkel k A)
    (G : Graph (PointedSkel k A) thetaSphere thetaOrient thetaBase) (e : Fin 3) :
    ((graphWithLoops (PointedSkel k A) thetaOrient thetaBase a G).1 e).as =
      (a 0).as⁻¹ * (G.1 e).as * (a 1).as := by
  have h1 : thetaSphere.edge (thetaBase e) = e := by revert e; decide
  have h2 : thetaSphere.vert (thetaBase e) = 0 := by revert e; decide
  have h3 : thetaSphere.vert (thetaSphere.flip (thetaBase e)) = 1 := by revert e; decide
  have h := loopColour_edge_as (k := k) (o := thetaOrient) a G.1 (d := thetaBase e)
    (by revert e; decide)
  rwa [h1, h2, h3] at h

/-- A loop around the vertex `0` of the theta graph, added to the empty graph, is the graph with
all edges coloured by the dual of its colour; in the closed surface it is the scalar of the
pivotal isomorphism of its colour times the empty graph. -/
theorem toClosed_mk_thetaGraph (g : A) :
    toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
        (mk k thetaSphere thetaOrient thetaBase (thetaGraph k g).1 (thetaGraph k g).2) =
      (pivotalIso (⟨g⁻¹⟩ : PointedSkel k A)).hom.1 •
        toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
          (mk k thetaSphere thetaOrient thetaBase (thetaGraph k (1 : A)).1
            (thetaGraph k (1 : A)).2) := by
  rw [← toClosed_mk_graphWithLoops_loopAt thetaBase_face 0 ⟨g⁻¹⟩ (thetaGraph k 1)]
  congr 1
  refine mk_pointed_eq_mk thetaBase_face (fun e => ?_) (Finset.prod_congr rfl fun f _ => ?_)
  · rw [graphWithLoops_fst_as_theta]
    have h0 : loopAt (0 : Fin 2) (⟨g⁻¹⟩ : PointedSkel k A) 0 = ⟨g⁻¹⟩ := if_pos rfl
    have h1 : loopAt (0 : Fin 2) (⟨g⁻¹⟩ : PointedSkel k A) 1 = 𝟙_ (PointedSkel k A) :=
      if_neg (by decide)
    rw [h0, h1]
    simp [thetaGraph]
  · rw [graphWithLoops_snd_val_theta, thetaGraph_snd_val, thetaGraph_snd_val]

/-- A loop around the vertex `1` of the theta graph, added to the empty graph, is the graph with
all edges coloured by its colour; in the closed surface it is the scalar of the pivotal
isomorphism of its colour times the empty graph. -/
theorem toClosed_mk_thetaGraph' (g : A) :
    toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
        (mk k thetaSphere thetaOrient thetaBase (thetaGraph k g).1 (thetaGraph k g).2) =
      (pivotalIso (⟨g⟩ : PointedSkel k A)).hom.1 •
        toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
          (mk k thetaSphere thetaOrient thetaBase (thetaGraph k (1 : A)).1
            (thetaGraph k (1 : A)).2) := by
  rw [← toClosed_mk_graphWithLoops_loopAt thetaBase_face 1 ⟨g⟩ (thetaGraph k 1)]
  congr 1
  refine mk_pointed_eq_mk thetaBase_face (fun e => ?_) (Finset.prod_congr rfl fun f _ => ?_)
  · rw [graphWithLoops_fst_as_theta]
    have h0 : loopAt (1 : Fin 2) (⟨g⟩ : PointedSkel k A) 0 = 𝟙_ (PointedSkel k A) :=
      if_neg (by decide)
    have h1 : loopAt (1 : Fin 2) (⟨g⟩ : PointedSkel k A) 1 = ⟨g⟩ := if_pos rfl
    rw [h0, h1]
    simp [thetaGraph]
  · rw [graphWithLoops_snd_val_theta, thetaGraph_snd_val, thetaGraph_snd_val]

/-- The string-net space of the sphere of the theta graph is spanned by the class of the empty
graph. -/
theorem exists_smul_toClosed_thetaGraph_one
    (w : closedSpace k (PointedSkel k A) thetaSphere thetaOrient thetaBase) :
    ∃ c : k, c • toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
      (mk k thetaSphere thetaOrient thetaBase (thetaGraph k (1 : A)).1
        (thetaGraph k (1 : A)).2) = w := by
  have hw : w ∈ Submodule.span k (Set.range fun G : Graph (PointedSkel k A) thetaSphere
      thetaOrient thetaBase => toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
        (mk k thetaSphere thetaOrient thetaBase G.1 G.2)) := by
    rw [span_range_toClosed_mk]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨G, rfl⟩ := hx
    refine ⟨(∏ f, (G.2 f).1) * (pivotalIso (⟨(G.1 0).as⁻¹⟩ : PointedSkel k A)).hom.1, ?_⟩
    change _ = toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
      (mk k thetaSphere thetaOrient thetaBase G.1 G.2)
    rw [mk_eq_smul_mk_thetaGraph G.1 G.2, map_smul, toClosed_mk_thetaGraph (G.1 0).as, smul_smul]
  | zero => exact ⟨0, zero_smul _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', add_smul _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨c', rfl⟩ := hx
    exact ⟨c * c', mul_smul _ _ _⟩

/-- The map from the string-net space of the annulus to that of the sphere is not injective when
the group is not trivial: the loop around the annulus coloured by an element `g ≠ 1` and a
multiple of the empty graph have the same class in the sphere. -/
theorem not_injective_toClosed_thetaSphere [Nontrivial A] :
    ¬ Function.Injective (toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase) := by
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : A)
  intro hinj
  have h := hinj ((toClosed_mk_thetaGraph (k := k) g).trans (map_smul _ _ _).symm)
  have h' := congrArg (pointedCoeff k thetaSphere thetaOrient thetaBase thetaBase_face) h
  rw [map_smul, pointedCoeff_mk, pointedCoeff_mk, Finsupp.smul_single] at h'
  have h1 := DFunLike.congr_fun h' fun _ => g
  have hne : (fun e => ((thetaGraph k (1 : A)).1 e).as) ≠ fun _ : Fin 3 => g :=
    fun hc => hg (congrFun hc 0).symm
  have heq : (fun e => ((thetaGraph k g).1 e).as) = fun _ : Fin 3 => g := rfl
  rw [heq, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne,
    Finset.prod_congr rfl fun f _ => thetaGraph_snd_val (k := k) g f, Finset.prod_const_one] at h1
  exact one_ne_zero h1

/-- The string-net space of the sphere, computed from the theta graph, is one-dimensional when
the pivotal structure is spherical: a loop may be contracted on either side. -/
theorem finrank_closedSpace_thetaSphere [IsSpherical (PointedSkel k A)] :
    Module.finrank k (closedSpace k (PointedSkel k A) thetaSphere thetaOrient thetaBase) = 1 := by
  classical
  let Λ₀ : space k (PointedSkel k A) thetaSphere thetaOrient thetaBase →ₗ[k] k :=
    Finsupp.linearCombination k (fun x : Fin 3 → A => PointedSkel.pivotalChar k A (x 0)) ∘ₗ
      pointedCoeff k thetaSphere thetaOrient thetaBase thetaBase_face
  have hΛ₀ : ∀ G : Graph (PointedSkel k A) thetaSphere thetaOrient thetaBase,
      Λ₀ (mk k thetaSphere thetaOrient thetaBase G.1 G.2) =
        (∏ f, (G.2 f).1) * PointedSkel.pivotalChar k A (G.1 0).as := by
    intro G
    simp [Λ₀, pointedCoeff_mk]
  have hker : crossRelations k (PointedSkel k A) thetaSphere thetaOrient thetaBase ≤
      LinearMap.ker Λ₀ := by
    rw [crossRelations_pointedSkel thetaOrient thetaBase thetaBase_face]
    refine Submodule.span_le.2 ?_
    rintro x ⟨p, a, G, rfl⟩
    have hχ := PointedSkel.pivotalChar_mul_self (k := k) a.as
    have hne := PointedSkel.pivotalChar_ne_zero (k := k) a.as
    rw [loops, cornerLoops_mk]
    change Λ₀ (mk k thetaSphere thetaOrient thetaBase
        (graphWithLoops (PointedSkel k A) thetaOrient thetaBase (loopAt p a) G).1
        (graphWithLoops (PointedSkel k A) thetaOrient thetaBase (loopAt p a) G).2 -
      (pivotalIso a).hom.1 • mk k thetaSphere thetaOrient thetaBase G.1 G.2) = 0
    rw [map_sub, map_smul, hΛ₀, hΛ₀, graphWithLoops_fst_as_theta,
      Finset.prod_congr rfl fun f _ => graphWithLoops_snd_val_theta (loopAt p a) G f,
      PointedSkel.pivotalIso_hom_val_eq, map_mul, map_mul, map_inv, smul_eq_mul]
    fin_cases p
    · have h0 : loopAt (0 : Fin 2) a 0 = a := if_pos rfl
      have h1 : loopAt (0 : Fin 2) a 1 = 𝟙_ (PointedSkel k A) := if_neg (by decide)
      change _ * ((PointedSkel.pivotalChar k A (loopAt (0 : Fin 2) a 0).as)⁻¹ * _ *
        PointedSkel.pivotalChar k A (loopAt (0 : Fin 2) a 1).as) - _ = 0
      rw [h0, h1]
      change _ * (_ * _ * PointedSkel.pivotalChar k A 1) - _ = 0
      rw [map_one, inv_eq_of_mul_eq_one_left hχ]
      ring
    · have h0 : loopAt (1 : Fin 2) a 0 = 𝟙_ (PointedSkel k A) := if_neg (by decide)
      have h1 : loopAt (1 : Fin 2) a 1 = a := if_pos rfl
      change _ * ((PointedSkel.pivotalChar k A (loopAt (1 : Fin 2) a 0).as)⁻¹ * _ *
        PointedSkel.pivotalChar k A (loopAt (1 : Fin 2) a 1).as) - _ = 0
      rw [h0, h1]
      change _ * ((PointedSkel.pivotalChar k A 1)⁻¹ * _ * _) - _ = 0
      rw [map_one]
      ring
  let Λ : closedSpace k (PointedSkel k A) thetaSphere thetaOrient thetaBase →ₗ[k] k :=
    (crossRelations k (PointedSkel k A) thetaSphere thetaOrient thetaBase).liftQ Λ₀ hker
  refine finrank_eq_one_iff'.2 ⟨toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
    (mk k thetaSphere thetaOrient thetaBase (thetaGraph k (1 : A)).1 (thetaGraph k (1 : A)).2),
    fun h0 => ?_, fun w => exists_smul_toClosed_thetaGraph_one w⟩
  have h1 : Λ (toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
      (mk k thetaSphere thetaOrient thetaBase (thetaGraph k (1 : A)).1
        (thetaGraph k (1 : A)).2)) = 1 := by
    change Λ₀ _ = 1
    rw [hΛ₀, Finset.prod_congr rfl fun f _ => thetaGraph_snd_val (k := k) (1 : A) f,
      Finset.prod_const_one, one_mul]
    exact map_one _
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The string-net space of the sphere, computed from the theta graph, vanishes when the pivotal
structure is not spherical: a loop around the annulus whose two dimensions differ is contracted
across one vertex with one of them and across the other vertex with the other. -/
theorem finrank_closedSpace_thetaSphere_of_not_isSpherical
    (h : ¬ IsSpherical (PointedSkel k A)) :
    Module.finrank k (closedSpace k (PointedSkel k A) thetaSphere thetaOrient thetaBase) = 0 := by
  rw [PointedSkel.isSpherical_iff] at h
  obtain ⟨X, hX⟩ := not_forall.1 h
  have hne := PointedSkel.pivotalChar_ne_zero (k := k) X.as
  have h1 := toClosed_mk_thetaGraph (k := k) X.as
  rw [toClosed_mk_thetaGraph' (k := k) X.as, PointedSkel.pivotalIso_hom_val_eq,
    PointedSkel.pivotalIso_hom_val_eq, map_inv, ← sub_eq_zero, ← sub_smul] at h1
  have hv : toClosed k (PointedSkel k A) thetaSphere thetaOrient thetaBase
      (mk k thetaSphere thetaOrient thetaBase (thetaGraph k (1 : A)).1
        (thetaGraph k (1 : A)).2) = 0 := by
    refine (smul_eq_zero.1 h1).resolve_left fun hc => hX ?_
    rw [PointedSkel.pivotalIso_hom_val_eq]
    field_simp at hc
    linear_combination hc
  have hsub : Subsingleton (closedSpace k (PointedSkel k A) thetaSphere thetaOrient thetaBase) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨c, rfl⟩ := exists_smul_toClosed_thetaGraph_one x
    obtain ⟨c', rfl⟩ := exists_smul_toClosed_thetaGraph_one y
    rw [hv, smul_zero, smul_zero]
  exact Module.finrank_zero_of_subsingleton

end ThetaSphere

/-! ### The torus -/

section ThetaTorus

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- On the theta graph on the torus with its edges directed from the vertex `0` to the vertex
`1`, loops coloured `a 0` and `a 1` around the two vertices change the label `x` of every edge
into `(a 0)⁻¹ x (a 1)`. -/
theorem graphWithLoops_fst_as_torus (a : Fin 2 → PointedSkel k A)
    (G : Graph (PointedSkel k A) thetaTorus torusOrient torusBase) (e : Fin 3) :
    ((graphWithLoops (PointedSkel k A) torusOrient torusBase a G).1 e).as =
      (a 0).as⁻¹ * (G.1 e).as * (a 1).as := by
  have h1 : thetaTorus.edge (thetaBase e) = e := by revert e; decide
  have h2 : thetaTorus.vert (thetaBase e) = 0 := by revert e; decide
  have h3 : thetaTorus.vert (thetaTorus.flip (thetaBase e)) = 1 := by revert e; decide
  have h := loopColour_edge_as (k := k) (o := torusOrient) a G.1 (d := thetaBase e)
    (by revert e; decide)
  rwa [h1, h2, h3] at h

/-- On the theta graph on the torus, loops around the vertices multiply the scalar at the
vertex of a coloured graph by the square of the scalar of the pivotal isomorphism of the colour
of the loop around the vertex `0`. -/
theorem graphWithLoops_snd_val_torus (a : Fin 2 → PointedSkel k A)
    (G : Graph (PointedSkel k A) thetaTorus torusOrient torusBase) (f : Fin 1) :
    ((graphWithLoops (PointedSkel k A) torusOrient torusBase a G).2 f).1 =
      PointedSkel.pivotalChar k A (a 0).as ^ 2 * (G.2 f).1 := by
  have h1 : thetaTorus.vert (torusBase f) = 0 := by revert f; decide
  have h5 : thetaTorus.vert ((thetaTorus.rot⁻¹ * thetaTorus.flip) 5) = 0 := by decide
  have h3 : thetaTorus.vert ((thetaTorus.rot⁻¹ * thetaTorus.flip) 3) = 0 := by decide
  have h4 : thetaTorus.vert ((thetaTorus.rot⁻¹ * thetaTorus.flip) 4) = 0 := by decide
  have o0 : torusOrient.1 0 = true := by decide
  have o1 : torusOrient.1 1 = true := by decide
  have o2 : torusOrient.1 2 = true := by decide
  have o3 : torusOrient.1 3 = false := by decide
  have o4 : torusOrient.1 4 = false := by decide
  have o5 : torusOrient.1 5 = false := by decide
  have h := PointedSkel.pivotalIso_hom_val_mul_inv_val (a 0)
  rw [graphWithLoops_snd_val, walk_torusBase, h1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, o0, o1, o2, o3, o4, o5,
    if_true, Bool.false_eq_true, if_false, mul_one, one_mul]
  rw [h5, h3, h4, ← PointedSkel.pivotalIso_hom_val_eq]
  linear_combination (G.2 f).1 * (pivotalIso (a 0)).hom.1 ^ 2 * h

end ThetaTorus

section ThetaTorusComm

variable {k : Type w} [Field k] {A : Type u} [CommGroup A] [PivotalCategoryB (PointedSkel k A)]

omit [PivotalCategoryB (PointedSkel k A)] in
/-- For a commutative group every labelling of the edges of the theta graph on the torus has
product `1` around the face. -/
theorem torus_word_eq_one (x : Fin 3 → A) :
    x 0 * (x 2)⁻¹ * x 1 * (x 0)⁻¹ * x 2 * (x 1)⁻¹ = 1 :=
  calc x 0 * (x 2)⁻¹ * x 1 * (x 0)⁻¹ * x 2 * (x 1)⁻¹
      = x 0 * (x 0)⁻¹ * ((x 2)⁻¹ * x 2) * (x 1 * (x 1)⁻¹) := by ac_rfl
    _ = 1 := by simp

/-- In the closed torus a coloured graph with the labels `x₀`, `x₁`, `x₂` on the three edges is
the graph with the labels `x₀ x₂⁻¹`, `x₁ x₂⁻¹`, `1` with a loop coloured `x₂` around the vertex
`1`, which is pulled across the vertex for the scalar of the pivotal isomorphism of `x₂`. -/
theorem toClosed_mk_torusGraph (x : Fin 3 → A) :
    toClosed k (PointedSkel k A) thetaTorus torusOrient torusBase
        (mk k thetaTorus torusOrient torusBase (torusGraph k x).1 (torusGraph k x).2) =
      PointedSkel.pivotalChar k A (x 2) •
        toClosed k (PointedSkel k A) thetaTorus torusOrient torusBase
          (mk k thetaTorus torusOrient torusBase (torusGraph k ![x 0 / x 2, x 1 / x 2, 1]).1
            (torusGraph k ![x 0 / x 2, x 1 / x 2, 1]).2) := by
  have h0 : loopAt (1 : Fin 2) (⟨x 2⟩ : PointedSkel k A) 0 = 𝟙_ (PointedSkel k A) :=
    if_neg (by decide)
  have h1 : loopAt (1 : Fin 2) (⟨x 2⟩ : PointedSkel k A) 1 = ⟨x 2⟩ := if_pos rfl
  rw [← PointedSkel.pivotalIso_hom_val_eq (⟨x 2⟩ : PointedSkel k A),
    ← toClosed_mk_graphWithLoops_loopAt torusBase_face 1 ⟨x 2⟩
      (torusGraph k ![x 0 / x 2, x 1 / x 2, 1])]
  congr 1
  refine mk_pointed_eq_mk torusBase_face (fun e => ?_) (Finset.prod_congr rfl fun f _ => ?_)
  · rw [graphWithLoops_fst_as_torus, h0, h1]
    fin_cases e <;> simp [torusGraph]
  · rw [graphWithLoops_snd_val_torus, torusGraph_snd_val (torus_word_eq_one _),
      torusGraph_snd_val (torus_word_eq_one _), h0]
    simp

/-- **The string-net space of the torus**, computed from the theta graph for the pointed
category of a finite commutative group `A`, has dimension `|A|²`, the number of simple objects
of the centre of the category, whatever the pivotal structure: a basis is given by the graphs
with the labels `u`, `v`, `1` on the three edges. For the group with two elements this is the
four-dimensional ground space of the toric code on the torus. -/
theorem finrank_closedSpace_thetaTorus [Fintype A] :
    Module.finrank k (closedSpace k (PointedSkel k A) thetaTorus torusOrient torusBase) =
      Fintype.card A ^ 2 := by
  classical
  let Φ : ((Fin 3 → A) →₀ k) →ₗ[k] (A × A →₀ k) :=
    Finsupp.lift _ k _ fun x =>
      Finsupp.single (x 0 / x 2, x 1 / x 2) (PointedSkel.pivotalChar k A (x 2))
  let Λ₀ : space k (PointedSkel k A) thetaTorus torusOrient torusBase →ₗ[k] (A × A →₀ k) :=
    Φ ∘ₗ pointedCoeff k thetaTorus torusOrient torusBase torusBase_face
  have hΛ₀ : ∀ (X : Fin 3 → PointedSkel k A)
      (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord thetaTorus torusOrient torusBase X f),
      Λ₀ (mk k thetaTorus torusOrient torusBase X ψ) =
        Finsupp.single ((X 0).as / (X 2).as, (X 1).as / (X 2).as)
          ((∏ f, (ψ f).1) * PointedSkel.pivotalChar k A (X 2).as) := by
    intro X ψ
    simp [Λ₀, Φ, pointedCoeff_mk]
  have hker : crossRelations k (PointedSkel k A) thetaTorus torusOrient torusBase ≤
      LinearMap.ker Λ₀ := by
    rw [crossRelations_pointedSkel torusOrient torusBase torusBase_face]
    refine Submodule.span_le.2 ?_
    rintro x ⟨p, a, G, rfl⟩
    have hne := PointedSkel.pivotalChar_ne_zero (k := k) a.as
    rw [loops, cornerLoops_mk]
    change Λ₀ (mk k thetaTorus torusOrient torusBase
        (graphWithLoops (PointedSkel k A) torusOrient torusBase (loopAt p a) G).1
        (graphWithLoops (PointedSkel k A) torusOrient torusBase (loopAt p a) G).2 -
      (pivotalIso a).hom.1 • mk k thetaTorus torusOrient torusBase G.1 G.2) = 0
    rw [map_sub, map_smul, hΛ₀, hΛ₀, Finsupp.smul_single, sub_eq_zero,
      Finset.prod_congr rfl fun f _ => graphWithLoops_snd_val_torus (loopAt p a) G f,
      graphWithLoops_fst_as_torus, graphWithLoops_fst_as_torus, graphWithLoops_fst_as_torus,
      PointedSkel.pivotalIso_hom_val_eq, smul_eq_mul]
    have hunit : (𝟙_ (PointedSkel k A)).as = 1 := rfl
    have hp : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
    rcases hp p with rfl | rfl
    · have h0 : loopAt (0 : Fin 2) a 0 = a := if_pos rfl
      have h1 : loopAt (0 : Fin 2) a 1 = 𝟙_ (PointedSkel k A) := if_neg (by decide)
      rw [h0, h1, hunit]
      congr 1
      · simp
      · rw [Fin.prod_univ_one, Fin.prod_univ_one, map_mul, map_mul, map_inv, map_one]
        field_simp
    · have h0 : loopAt (1 : Fin 2) a 0 = 𝟙_ (PointedSkel k A) := if_neg (by decide)
      have h1 : loopAt (1 : Fin 2) a 1 = a := if_pos rfl
      rw [h0, h1, hunit]
      congr 1
      · simp
      · rw [Fin.prod_univ_one, Fin.prod_univ_one, map_mul, map_mul, map_inv, map_one]
        ring
  let Λ : closedSpace k (PointedSkel k A) thetaTorus torusOrient torusBase →ₗ[k] (A × A →₀ k) :=
    (crossRelations k (PointedSkel k A) thetaTorus torusOrient torusBase).liftQ Λ₀ hker
  let S : (A × A →₀ k) →ₗ[k] closedSpace k (PointedSkel k A) thetaTorus torusOrient torusBase :=
    Finsupp.lift _ k _ fun p => toClosed k (PointedSkel k A) thetaTorus torusOrient torusBase
      (mk k thetaTorus torusOrient torusBase (torusGraph k ![p.1, p.2, 1]).1
        (torusGraph k ![p.1, p.2, 1]).2)
  have h1 : Λ ∘ₗ S = LinearMap.id := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, S,
      Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    change Λ₀ _ = _
    rw [hΛ₀, Finset.prod_congr rfl fun f _ => torusGraph_snd_val (torus_word_eq_one _) f,
      Finset.prod_const_one]
    simp [torusGraph]
  have h2 : S ∘ₗ Λ = LinearMap.id := by
    refine Submodule.linearMap_qext _ (hom_ext fun X ψ => ?_)
    change S (Λ₀ (mk k thetaTorus torusOrient torusBase X ψ)) =
      toClosed k (PointedSkel k A) thetaTorus torusOrient torusBase
        (mk k thetaTorus torusOrient torusBase X ψ)
    rw [hΛ₀, mk_pointed_eq_smul X ψ, map_smul]
    change _ = _ • toClosed k (PointedSkel k A) thetaTorus torusOrient torusBase
      (mk k thetaTorus torusOrient torusBase (torusGraph k fun e => (X e).as).1
        (torusGraph k fun e => (X e).as).2)
    rw [toClosed_mk_torusGraph, smul_smul]
    simp [S]
  rw [(LinearEquiv.ofLinearMap Λ S h1 h2).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_prod, sq]

/-- The kernel of the map from the string-net space of the torus without the two vertices of
the theta graph to the string-net space of the torus, for a finite commutative group `A`: its
dimension is `|A|³ - |A|²`. -/
theorem finrank_ker_toClosed_thetaTorus [Fintype A] :
    Module.finrank k (LinearMap.ker
        (toClosed k (PointedSkel k A) thetaTorus torusOrient torusBase)) + Fintype.card A ^ 2 =
      Fintype.card A ^ 3 := by
  have hpos : 0 < Module.finrank k
      (space k (PointedSkel k A) thetaTorus torusOrient torusBase) := by
    rw [finrank_space_thetaTorus_of_comm]
    exact pow_pos Fintype.card_pos 3
  have hfin : Module.Finite k (space k (PointedSkel k A) thetaTorus torusOrient torusBase) :=
    Module.finite_of_finrank_pos hpos
  have h := LinearMap.finrank_range_add_finrank_ker
    (toClosed k (PointedSkel k A) thetaTorus torusOrient torusBase)
  rw [LinearMap.range_eq_top.2 (toClosed_surjective k thetaTorus torusOrient torusBase),
    finrank_top, finrank_space_thetaTorus_of_comm] at h
  have h2 := finrank_closedSpace_thetaTorus (k := k) (A := A)
  omega

/-- For the group with two elements the string-net space of the torus is four-dimensional, for
every pivotal structure. -/
theorem finrank_closedSpace_thetaTorus_zmod_two
    [PivotalCategoryB (PointedSkel k (Multiplicative (ZMod 2)))] :
    Module.finrank k (closedSpace k (PointedSkel k (Multiplicative (ZMod 2))) thetaTorus
      torusOrient torusBase) = 4 := by
  rw [finrank_closedSpace_thetaTorus]
  rfl

end ThetaTorusComm

/-! ### The surface, not the decomposition -/

section Moves

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- Erasing an edge between two faces, the move M2 of the source, keeps the surface and the
vertices, and does not change the string-net space of the closed surface: the map that reads a
graph in the new decomposition induces an isomorphism. -/
theorem exists_linearEquiv_closedSpace_eraseEdge (h : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbaseM : ∀ f, M.face (base f) = f)
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base', ∀ x,
      T (toClosed k C M o base x) =
        toClosed k C M' o' base' (eraseEdgeNet k C h ho hd hd' hbase hbase' x) := by
  choose r hr using fun i : SimpleClass C =>
    IsAlgClosed.exists_pow_nat_eq (PivotalCategoryB.scalarDim k i.out) two_pos
  obtain ⟨T, hT, -⟩ :=
    exists_linearEquiv_eraseEdge k h ho hbaseM hd hd' hbase hbase' r hr (1 : k)
  exact ⟨T, hT⟩

/-- Erasing a vertex of valency two, the move M1 of the source, keeps the closed surface and
fills in one of the removed points. It does not change the string-net space of the closed
surface, although the space of the surface without the vertices becomes smaller. -/
theorem exists_linearEquiv_closedSpace_eraseVertex (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbaseM : ∀ f, M.face (base f) = f)
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base', ∀ x,
      T (toClosed k C M o base x) =
        toClosed k C M' o' base' (eraseVertexNetOfCompatible k h ho hbase hbase' x) := by
  choose r hr using fun i : SimpleClass C =>
    IsAlgClosed.exists_pow_nat_eq (PivotalCategoryB.scalarDim k i.out) two_pos
  obtain ⟨Dg, hD⟩ := IsAlgClosed.exists_pow_nat_eq
    (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) two_pos
  obtain ⟨T, hT, -⟩ := exists_linearEquiv_eraseVertex k h ho hbaseM hbase hbase' r hr Dg hD
  exact ⟨T, hT⟩

end Moves

/-! ### Constructed categories -/

section Constructed

/-- Graded vector spaces of a finite group, twisted by a 3-cocycle, are a spherical fusion
category. The string-net space of the sphere with one vertex is one-dimensional for them:
Corollary 3.8 of the source with nothing assumed. -/
theorem finrank_closedSpace_loopSphere_vecG {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G ℂˣ) :
    Module.finrank ℂ (closedSpace ℂ (VecG ℂ ω) loopSphere loopSphereOrientation id) = 1 := by
  have := isSphericalFusion_vecG ω
  exact finrank_closedSpace_loopSphere_of_isFusion ℂ loopSphereOrientation (by decide) id
    (by decide)

/-- For graded vector spaces the sphere with two vertices and two edges gives a one-dimensional
space as well, while without the two vertices the space has a basis indexed by the group: the
closed surface keeps one dimension of it, whatever the decomposition. -/
theorem finrank_closedSpace_bigonSphere_vecG {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G ℂˣ) (o : Orientation bigonSphere) (ho0 : o.1 0 = true)
    (ho3 : o.1 3 = true) :
    Module.finrank ℂ (closedSpace ℂ (VecG ℂ ω) bigonSphere o ![0, 1]) = 1 ∧
      Module.finrank ℂ (space ℂ (VecG ℂ ω) bigonSphere o ![0, 1]) = Nat.card G := by
  refine ⟨?_, finrank_space_bigonSphere_vecG ω o ho0 ho3⟩
  have := isSphericalFusion_vecG ω
  let o' : Orientation loopSphere := ⟨fun x => decide (x = 0), by decide⟩
  have ho : ∀ x, o'.1 x = o.1 (![0, 1] x) := by
    have h1 : bigonSphere.flip 3 = 1 := by decide
    have h2 : o.1 1 = false := by rw [← h1, o.2, ho3]; rfl
    intro x
    fin_cases x <;> simp [o', ho0, h2]
  obtain ⟨T, -⟩ := exists_linearEquiv_closedSpace_eraseVertex ℂ (C := VecG ℂ ω)
    bigonSphere_isVertexErasure_loopSphere (o := o) (o' := o') (base := ![0, 1])
    (base' := ![0, 1]) ho (by decide) (by decide) (by decide)
  rw [T.finrank_eq]
  exact finrank_closedSpace_loopSphere_of_isFusion ℂ o' (by decide) ![0, 1] (by decide)

/-- The character of the group `ℤˣ` of order two with values in the complex numbers that sends
`-1` to `-1`: the pivotal structure of super vector spaces. -/
def signChar : ℤˣ →* ℂˣ :=
  Units.map (Int.castRingHom ℂ : ℤ →* ℂ)

/-- The pivotal structure of the sign is spherical. -/
theorem isSpherical_signChar :
    letI := PointedSkel.charPivotal (k := ℂ) signChar
    IsSpherical (PointedSkel ℂ ℤˣ) := by
  let _ := PointedSkel.charPivotal (k := ℂ) signChar
  refine PointedSkel.isSpherical_iff.2 fun X => ?_
  rw [PointedSkel.charPivotal_hom_val, ← Units.val_mul, ← map_mul, Int.units_mul_self, map_one,
    Units.val_one]

/-- For the pointed category of `ℤˣ` with the pivotal structure of the sign, whose object `-1`
has dimension `-1`, the sphere gives dimension `1` from either decomposition and the torus gives
dimension `4`. -/
theorem finrank_closedSpace_signChar :
    letI := PointedSkel.charPivotal (k := ℂ) signChar
    Module.finrank ℂ
        (closedSpace ℂ (PointedSkel ℂ ℤˣ) loopSphere loopSphereOrientation id) = 1 ∧
      Module.finrank ℂ
        (closedSpace ℂ (PointedSkel ℂ ℤˣ) thetaSphere thetaOrient thetaBase) = 1 ∧
      Module.finrank ℂ
        (closedSpace ℂ (PointedSkel ℂ ℤˣ) thetaTorus torusOrient torusBase) = 4 := by
  let _ := PointedSkel.charPivotal (k := ℂ) signChar
  have := isSpherical_signChar
  refine ⟨finrank_closedSpace_loopSphere (by decide), finrank_closedSpace_thetaSphere, ?_⟩
  rw [finrank_closedSpace_thetaTorus]
  rfl

/-- For the sign the map to the sphere is not zero: the empty graph is not sent to zero, and
the loop coloured `-1` around a vertex of the theta graph is sent to minus the empty graph,
minus one being the dimension of its colour. So the map is not injective and is surjective. -/
theorem toClosed_thetaGraph_signChar :
    letI := PointedSkel.charPivotal (k := ℂ) signChar
    toClosed ℂ (PointedSkel ℂ ℤˣ) thetaSphere thetaOrient thetaBase
        (mk ℂ thetaSphere thetaOrient thetaBase (thetaGraph ℂ (1 : ℤˣ)).1
          (thetaGraph ℂ (1 : ℤˣ)).2) ≠ 0 ∧
      toClosed ℂ (PointedSkel ℂ ℤˣ) thetaSphere thetaOrient thetaBase
        (mk ℂ thetaSphere thetaOrient thetaBase (thetaGraph ℂ (-1 : ℤˣ)).1
          (thetaGraph ℂ (-1 : ℤˣ)).2) =
        -toClosed ℂ (PointedSkel ℂ ℤˣ) thetaSphere thetaOrient thetaBase
          (mk ℂ thetaSphere thetaOrient thetaBase (thetaGraph ℂ (1 : ℤˣ)).1
            (thetaGraph ℂ (1 : ℤˣ)).2) ∧
      Function.Surjective (toClosed ℂ (PointedSkel ℂ ℤˣ) thetaSphere thetaOrient thetaBase) ∧
      ¬ Function.Injective (toClosed ℂ (PointedSkel ℂ ℤˣ) thetaSphere thetaOrient thetaBase) := by
  let _ := PointedSkel.charPivotal (k := ℂ) signChar
  have := isSpherical_signChar
  have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  refine ⟨fun h0 => ?_, ?_, toClosed_surjective _ _ _ _, not_injective_toClosed_thetaSphere⟩
  · have h := finrank_closedSpace_thetaSphere (k := ℂ) (A := ℤˣ)
    have : Subsingleton
        (closedSpace ℂ (PointedSkel ℂ ℤˣ) thetaSphere thetaOrient thetaBase) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨c, rfl⟩ := exists_smul_toClosed_thetaGraph_one x
      obtain ⟨c', rfl⟩ := exists_smul_toClosed_thetaGraph_one y
      rw [h0, smul_zero, smul_zero]
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  · rw [toClosed_mk_thetaGraph, PointedSkel.charPivotal_hom_val]
    simp [signChar]

/-- A pivotal category that is not spherical gives the zero space: the pointed category of the
integers with the pivotal structure of the character `n ↦ 2 ^ n`. -/
theorem finrank_closedSpace_loopSphere_two_zpow :
    letI := PointedSkel.charPivotal (k := ℂ) (zpowersHom ℂˣ (Units.mk0 2 two_ne_zero))
    Module.finrank ℂ (closedSpace ℂ (PointedSkel ℂ (Multiplicative ℤ)) loopSphere
      loopSphereOrientation id) = 0 := by
  let _ := PointedSkel.charPivotal (k := ℂ) (zpowersHom ℂˣ (Units.mk0 2 two_ne_zero))
  refine finrank_closedSpace_loopSphere_of_not_isSpherical (fun h => ?_) (by decide)
  have h2 := PointedSkel.isSpherical_iff.1 h ⟨Multiplicative.ofAdd 1⟩
  rw [PointedSkel.charPivotal_hom_val] at h2
  simp [zpowersHom_apply] at h2
  norm_num at h2

end Constructed

end LoopSanity

end StringNet
