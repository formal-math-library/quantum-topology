import Canon.Lemmas.BordismPresentation.StringNet.Marked.ClosedEquiv
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Directions
import Canon.Lemmas.Center.BinaryBiproduct
import Canon.Lemmas.StringNet.ExtendedAdditive
import Canon.Lemmas.StringNet.ExtendedCharacterSphere
import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.ExtendedForgetUnit
import Canon.Lemmas.StringNet.ExtendedFunctorial
import Canon.Lemmas.StringNet.ExtendedGroundStates
import Canon.Lemmas.StringNet.ExtendedMoveClosed
import Canon.Lemmas.StringNet.ExtendedPairSphere
import Canon.Lemmas.StringNet.ExtendedRebase
import Canon.Lemmas.StringNet.ExtendedReorient
import Canon.Lemmas.StringNet.ExtendedScalarDisc
import Canon.Lemmas.StringNet.ExtendedTwistDisc
import Canon.Lemmas.StringNet.SphereFinrank
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.VecG.CharacterTwist
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.StringNet.ExtendedClosedSpace
import Canon.StringNet.Loop.Sanity

/-!
# Tests for the string-net space of an extended surface

Throughout, the field `k` is algebraically closed of characteristic zero, and `C` is a
spherical fusion category over it.

* Without the vertices the space is the Turaev–Viro state space for the dual colours; strands
  slide through the edges, and half-braidings do not enter.
* The space is the one that is drawn on a surface with the cell decomposition: all coloured graphs
  from which an edge leaves every marked point into its disc, modulo the local relations in the
  discs without marked points and the relation of Figure 18. So is the space without the vertices,
  where the graphs and the discs miss all vertices. The string nets in normal form are the graphs
  drawn dual to the decomposition.
* Without marked points the string-net space of the extended surface is the string-net space
  of the closed surface, with the same classes of coloured graphs.
* A null combination in a disc around a vertex, marked or not, has class zero.
* The space is the quotient of the string-net space of the surface without the vertices by
  the extra relation: a strand that runs around a vertex is pulled across it, and at a marked
  point crosses the edge that starts there. The vectors fixed by all operators `B_p` of step
  (1) of the proof of Theorem 7.3 map bijectively onto it, the product of these operators
  kills exactly the relations, and it is isomorphic to the Turaev–Viro space for the dual
  colours, as Theorem 7.3 says.
* Marked points coloured by the unit object of the Drinfeld centre may be forgotten: when
  every face is an embedded disc coloured by it, the string-net space is that of the closed
  surface, with the same classes of coloured graphs. So the sphere with two such marked points
  has a one-dimensional string-net space. One such marked point may be forgotten as well: the
  space in which a face is an embedded disc coloured by the unit object of the centre is
  linearly equivalent to the space in which that face is an ordinary 2-cell.
* The space is a contravariant functor of the colours of the marked points: a morphism of the
  Drinfeld centre acts on the vertices in the discs, and isomorphic colours give linearly
  equivalent spaces.
* The space is additive in the colour of a marked point: when the colour is a direct sum of
  two objects of the Drinfeld centre, the space is linearly equivalent to the product of the
  spaces for the two summands, and every two objects of the centre have a direct sum.
* Without marked points the space does not depend on the cell decomposition: two decompositions
  of one surface give linearly equivalent spaces, and so does a decomposition all whose 2-cells
  are discs coloured by the unit object of the centre with one that has no marked points.
* With marked points the space depends on the surface, on the marked points and on their directions
  and colours only: two decompositions of the surface in which these are the same give linearly
  equivalent spaces.
* With marked points the space does not change when an edge between two ordinary 2-cells of
  the decomposition is erased, nor when a vertex of the finer decomposition that is no marked
  point is erased.
* The orientation of the edges is a harmless choice: the spaces for two orientations are
  identified by a linear equivalence that re-reads the class of every coloured graph.
* The first side of an ordinary 2-cell is a harmless choice: two choices that agree on the
  embedded discs give spaces identified by a linear equivalence that turns the vertices in the
  ordinary 2-cells.
* A strand crosses the edge from a marked point by the half-braiding: on the sphere with two
  marked points coloured by the unit object with half-braidings that are scalars on the dual
  of an object of nonzero dimension, the string-net space is zero when the two scalars do not
  cancel. For graded vector spaces of a finite group the two marked points may be coloured by
  the objects of the centre of two characters, and the space is zero when the product of the
  characters is not trivial, and one-dimensional when it is trivial: a loop around the marked
  point of both discs crosses both edges by half-braidings that cancel. When the first marked
  point is coloured by a direct sum of the objects of two characters, whose underlying object
  is not the unit object, the dimension of the space is the number of the summands whose
  character cancels the character of the second marked point. With one marked point, coloured
  by the object of a character, and an ordinary 2-cell, the space is one-dimensional when the
  character is trivial and zero otherwise. For two marked points coloured by an object of the
  centre and by its dual, over any underlying object, the strand that is pulled across the
  marked points slides off the coevaluation of the pair: the space has a linear form with the
  dimension of the object as a value, so it is not zero when this dimension is not zero.

The sphere of these tests has one vertex, one edge and two faces. When both of its faces are
embedded discs, the marked points of the two discs are that one vertex, with the directions
into the two faces, whereas the marked points of the source are distinct. The sphere with one
marked point, whose other face is an ordinary 2-cell, is an extended surface of the source's
kind.
-/

namespace StringNet

namespace ExtendedClosedSpaceSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB Autonomous

universe w s v u t

/-- A coloured graph with a zero vertex vanishes on the surface without the vertices: the local
relations inside a 2-cell or an embedded disc hold there. -/
theorem extendedMk_eq_zero_of_vertex_eq_zero {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] {D V E F : Type t}
    [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}
    {Y : F → Option (Center C)} {X : E → C}
    {ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f} (f : F) (hf : ψ f = 0) :
    extendedMk k M o base Y X ψ = 0 := by
  have h := extendedMk_smul (k := k) (ψ := ψ) (ψ₁ := ψ) f 0 (fun _ _ => rfl)
    (by rw [hf, zero_smul])
  rwa [zero_smul] at h

/-- The object `y` of the Drinfeld centre is a direct sum of `y₁` and `y₂`: there are inclusions
`i₁`, `i₂` and projections `p₁`, `p₂` of the summands, morphisms of the centre, such that
`i₁ ≫ p₁ = 𝟙`, `i₂ ≫ p₂ = 𝟙` and `p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙` on the underlying objects. -/
def IsDirectSum {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    (y₁ y₂ y : Center C) : Prop :=
  ∃ (i₁ : y₁ ⟶ y) (i₂ : y₂ ⟶ y) (p₁ : y ⟶ y₁) (p₂ : y ⟶ y₂),
    i₁.f ≫ p₁.f = 𝟙 y₁.1 ∧ i₂.f ≫ p₂.f = 𝟙 y₂.1 ∧ p₁.f ≫ i₁.f + p₂.f ≫ i₂.f = 𝟙 y.1

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-! ### The surface without the vertices -/

section Punctured

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

omit [CharZero k] [IsSpherical C] in
/-- Step (2) of the proof of Theorem 7.3: the string-net space of the extended surface without
the vertices is the Turaev–Viro state space for the dual colours. -/
theorem nonempty_linearEquiv_extendedStateSpace_extendedSpace
    (Y : F → Option (DrinfeldCenter C)) :
    Nonempty (extendedStateSpace k C M o base
        (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C)) ≃ₗ[k]
      extendedSpace k C M o base.1 Y) :=
  ⟨LinearEquiv.ofBijective _
    (bijective_extendedWeightedDualGraphMap k M o base Y (fun _ => 1) fun _ => one_ne_zero)⟩

omit [IsSpherical C] in
/-- On the sphere without its one vertex, the string-net space for two marked points with
colours over the unit object is a line, whatever the half-braidings: no strand crosses a
marked point there, whereas the space of the closed surface can be zero. -/
theorem finrank_extendedSpace_loopSphere_unit (β : Fin 2 → HalfBraiding (𝟙_ C)) :
    Module.finrank k (extendedSpace k C loopSphere loopSphereOrientation id
      fun f => some ⟨𝟙_ C, β f⟩) = 1 := by
  have hbase : ∀ f, loopSphere.face ((id : Fin 2 → Fin 2) f) = f := by decide
  change Module.finrank k (space k C loopSphere loopSphereOrientation id) = 1
  rw [← (LinearEquiv.ofBijective _ (bijective_weightedDualGraphMap k (C := C) loopSphere
    loopSphereOrientation id hbase (fun _ => 1) fun _ => one_ne_zero)).finrank_eq]
  exact finrank_stateSpace_loopSphere k

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] in
/-- A morphism on the strand across an edge may be absorbed in the vertex at either end of the
strand, also at the vertex that a strand from a marked point reaches. -/
theorem extendedMk_absorb (Y : F → Option (Center C)) {X X' : E → C} (g : ∀ e, X e ⟶ X' e)
    (ψ : ∀ f : F, discSource (Y f) ⟶
      Autonomous.listObj (fun d => mixed (o.1 d) (X (M.edge d)) (X' (M.edge d)))
        (walk M (base.1 f))) :
    extendedMk k M o base.1 Y X
        (fun f => ψ f ≫ Autonomous.listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
      extendedMk k M o base.1 Y X'
        fun f => ψ f ≫ Autonomous.listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _ :=
  extendedMk_slide g ψ

end Punctured

/-! ### Drawn string nets -/

section Drawn

open Set
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

variable {k C} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  (Δ : CellDecomposition σ M base)

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] in
/-- The string-net space of the surface `S` without the vertices of a cell decomposition `Δ`, as it
is drawn: all coloured graphs on `S` which leave the marked points into their discs and miss the
other vertices, modulo the local relations in the discs without vertices, are the string nets in
normal form. A string net in normal form is the graph drawn dual to `Δ`. -/
theorem exists_linearEquiv_markedSpace
    (hY : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) :
    ∃ e : StringNet.extendedSpace k C M o base.1 Y ≃ₗ[k]
        MarkedSpace k σ (range Δ.point) (markedArc Δ) (discColour Y),
      ∀ X ψ, e (extendedMk k M o base.1 Y X ψ) = markedDualMk k Δ o hY X (centreColour ψ) :=
  ⟨LinearEquiv.ofBijective _ (markedRealise_bijective hY
    (isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective)),
    markedRealise_mk Δ hY⟩

omit [T2Space S] in
/-- The marked points are vertices of the cell decomposition. -/
theorem range_markedArc_subset {Φ : Set F} :
    (range fun f : Φ => markedArc Δ f 0) ⊆ range Δ.point :=
  range_subset_iff.2 fun f => ⟨_, (markedArc_zero Δ f).symm⟩

/-- The string-net space `VGraph′/N` of display (7.4), as it is drawn: all coloured graphs on `S`
from which an edge coloured by `Y_a` leaves every marked point `p_a` into its disc, modulo the null
combinations in the discs without marked points and the relation of Figure 18, are the string nets
in normal form. A string net in normal form is the graph drawn dual to `Δ`. -/
theorem exists_linearEquiv_extendedSpace
    (hY : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f)) :
    ∃ e : extendedClosedSpace k C M o base Y ≃ₗ[k]
        ExtendedSpace k σ (markedArc Δ) fun f : {f | (Y f).isSome} => (Y f).get f.2,
      ∀ X ψ, e (Submodule.Quotient.mk (extendedMk k M o base.1 Y X ψ)) =
        Submodule.Quotient.mk (markedInclusion k σ (markedArc Δ) (discColour Y)
          (range_markedArc_subset Δ) (markedDualMk k Δ o hY X (centreColour ψ))) := by
  obtain ⟨e, he⟩ := exists_extendedClosedEquiv (k := k) (o := o) Δ hY
    (isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective)
  exact ⟨e, fun X ψ => (he X ψ ⟨_, (isMarkedGraph_markedDualData Δ o X (discColour Y)
    (centreColour ψ)).mono (range_markedArc_subset Δ)⟩ rfl).trans
      (congrArg _ (markedInclusion_markedMk _ _).symm)⟩

/-- The string-net space depends on the surface, on the marked points and on their directions and
colours only. Let `Δ'` be another cell decomposition of `S`, with the same marked points, from which
the edges with the same colours leave in the same directions. It gives a linearly equivalent space,
whatever the other vertices, edges and 2-cells are. -/
theorem nonempty_linearEquiv_extendedClosedSpace_of_sameStart {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} (o' : Orientation M')
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y' : F' → Option (Center C)}
    (Δ' : CellDecomposition σ M' base')
    (hY : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (hY' : Function.Injective fun f : {f | (Y' f).isSome} => M'.vert (base'.1 f))
    (ι : {f | (Y f).isSome} ≃ {f | (Y' f).isSome})
    (hι : ∀ f, SameStart (markedArc Δ f) (markedArc Δ' (ι f)) ∧
      (Y' (ι f)).get (ι f).2 = (Y f).get f.2) :
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k] extendedClosedSpace k C M' o' base' Y') := by
  obtain ⟨e, -⟩ := exists_linearEquiv_extendedSpace (k := k) o Δ hY
  obtain ⟨e', -⟩ := exists_linearEquiv_extendedSpace (k := k) o' Δ' hY'
  obtain ⟨g⟩ := nonempty_linearEquiv_of_sameStart (k := k) (σ := σ) (v := markedArc Δ)
    (v' := markedArc Δ') (Y := fun f : {f | (Y f).isSome} => (Y f).get f.2)
    (Y' := fun f : {f | (Y' f).isSome} => (Y' f).get f.2) (fun f => ⟨ι f, hι f⟩) fun f =>
      ⟨ι.symm f, by simpa using hι (ι.symm f)⟩
  exact ⟨e.trans (g.trans e'.symm)⟩

end Drawn

/-! ### No marked points -/

section None

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

omit [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C] in
/-- Without marked points the relations that fill the vertices in are those of the closed
surface: the null graphs in the discs around the vertices are spanned by the contractions of
single loops. -/
theorem extendedCrossRelations_none :
    extendedCrossRelations k C M o base.1 (fun _ => none) = crossRelations k C M o base.1 :=
  (extendedCrossRelations_eq_span k C M o base.1 fun _ => none).trans
    (crossRelations_eq_span_contract k o base.1 base.2).symm

/-- Without marked points the string-net space of the extended surface is the string-net space
of the closed surface. -/
theorem extendedClosedSpace_none :
    extendedClosedSpace k C M o base (fun _ => none) = closedSpace k C M o base.1 :=
  congrArg (fun S : Submodule k (space k C M o base.1) =>
      ModuleCat.of k (space k C M o base.1 ⧸ S))
    (extendedCrossRelations_none k C M o base)

/-- Without marked points the string-net space of the extended surface is identified with the
string-net space of the closed surface by a linear equivalence that carries the class of a
coloured graph to the class of the same graph. -/
theorem exists_linearEquiv_extendedClosedSpace_none :
    ∃ e : extendedClosedSpace k C M o base (fun _ => none) ≃ₗ[k] closedSpace k C M o base.1,
      ∀ (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base.1 X f),
        e (Submodule.Quotient.mk (extendedMk k M o base.1 (fun _ => none) X ψ)) =
          toClosed k C M o base.1 (mk k M o base.1 X ψ) :=
  ⟨Submodule.quotEquivOfEq _ _ (extendedCrossRelations_none k C M o base), fun _ _ => rfl⟩

/-- Without marked points the space is independent of the cell decomposition: two decompositions
of one surface, with any orientations and first sides, give linearly equivalent spaces. -/
theorem nonempty_linearEquiv_extendedClosedSpace_none {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} (d : D) (h : M.HaveHomeomorphicSurfaces M')
    (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    Nonempty (extendedClosedSpace k C M o base (fun _ => none) ≃ₗ[k]
      extendedClosedSpace k C M' o' base' (fun _ => none)) := by
  obtain ⟨e, -⟩ := exists_linearEquiv_extendedClosedSpace_none k C M o base
  obtain ⟨g⟩ := nonempty_linearEquiv_closedSpace k (C := C) d h o o' base base'
  obtain ⟨e', -⟩ := exists_linearEquiv_extendedClosedSpace_none k C M' o' base'
  exact ⟨e.trans (g.trans e'.symm)⟩

end None

/-! ### The vertices filled in -/

section Vertices

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

/-- The relation of Figure 18. For every dart `d₀`, a loop around the vertex where `d₀` starts,
which crosses the edges of the marked points at that vertex by their half-braidings, joined to
the strand across `d₀` by an endomorphism `φ`, has in the string-net space the class of the
graph with the partial trace of `φ` on that strand and no loop. -/
theorem mk_loopCoupon_eq_mk_traceLeft (A : C) (G : ExtendedGraph C M o base.1 Y) (d₀ : D)
    (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀) :
    @Eq (extendedClosedSpace k C M o base Y)
      (Submodule.Quotient.mk (extendedMk k M o base.1 Y (loopColour o (loopAt (M.vert d₀) A) G.1)
        fun f => discCornerDress o base.1 (loopAt (M.vert d₀) A)
            (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _)
            G.1 f (Y f) (G.2 f) ≫
          listMap (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) (walk M (base.1 f)) ≫
          listMap (loopConv o (loopAt (M.vert d₀) A) G.1) (walk M (base.1 f))))
      (Submodule.Quotient.mk (extendedMk k M o base.1 Y G.1 fun f =>
        G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base.1 f)))) :=
  (Submodule.Quotient.eq _).2 (loopContraction_mem_extendedCrossRelations k C M o base.1 Y A G d₀ φ
    ((mem_walk_base_iff M base.2 _ _).2 rfl))

/-- A null combination in a disc around a vertex is zero. If loops around the vertex where `d₀`
starts, joined to the strand across `d₀` by morphisms `φ i`, are combined with coefficients for
which the partial traces of the `φ i` cancel, the combination has class zero. -/
theorem sum_smul_mk_loopCoupon_eq_zero (G : ExtendedGraph C M o base.1 Y) (d₀ : D) (n : ℕ)
    (c : Fin n → k) (A : Fin n → C)
    (φ : ∀ i, ((loopAt (M.vert d₀) (A i) (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) (A i) (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀)
    (h : ∑ i, c i • traceLeft _ _ (φ i) = 0) :
    @Eq (extendedClosedSpace k C M o base Y) (∑ i, c i • Submodule.Quotient.mk
      (extendedMk k M o base.1 Y (loopColour o (loopAt (M.vert d₀) (A i)) G.1)
        fun f => discCornerDress o base.1 (loopAt (M.vert d₀) (A i))
            (fun d => η_ (loopAt (M.vert d₀) (A i) (M.vert ((M.rot⁻¹ * M.flip) d))) _)
            G.1 f (Y f) (G.2 f) ≫
          listMap (couponAt o (loopAt (M.vert d₀) (A i)) G.1 d₀ (φ i)) (walk M (base.1 f)) ≫
          listMap (loopConv o (loopAt (M.vert d₀) (A i)) G.1) (walk M (base.1 f)))) 0 := by
  classical
  have hne : ∀ (f : F) (χ χ' : leg M o G.1 d₀ ⟶ leg M o G.1 d₀), f ≠ M.face d₀ →
      G.2 f ≫ listMap (legAt o G.1 d₀ χ) (walk M (base.1 f)) =
        G.2 f ≫ listMap (legAt o G.1 d₀ χ') (walk M (base.1 f)) := fun f χ χ' hf => by
    have hd : d₀ ∉ walk M (base.1 f) := fun hd =>
      hf ((mem_walk_base_iff M base.2 _ _).1 hd).symm
    simp only [legAt, listMap_update_of_notMem _ _ hd]
  have hd : d₀ ∈ walk M (base.1 (M.face d₀)) := (mem_walk_base_iff M base.2 _ _).2 rfl
  let L : (leg M o G.1 d₀ ⟶ leg M o G.1 d₀) →ₗ[k] extendedSpace k C M o base.1 Y :=
    { toFun := fun χ => extendedMk k M o base.1 Y G.1 fun f =>
        G.2 f ≫ listMap (legAt o G.1 d₀ χ) (walk M (base.1 f))
      map_add' := fun χ χ' => extendedMk_add (M.face d₀)
        (fun f hf => ⟨hne f _ _ hf, hne f _ _ hf⟩)
        (by simp only [legAt, listMap_update_add _ _ _ _ (nodup_walk M _) hd, Preadditive.comp_add])
      map_smul' := fun r χ => extendedMk_smul (M.face d₀) r (fun f hf => hne f _ _ hf)
        (by simp only [legAt, listMap_update_smul _ _ _ _ (nodup_walk M _) hd,
          Linear.comp_smul]) }
  refine Eq.trans (b := (extendedCrossRelations k C M o base.1 Y).mkQ
    (∑ i, c i • L (traceLeft _ _ (φ i)))) ?_ ?_
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    exact congrArg (c i • ·) (mk_loopCoupon_eq_mk_traceLeft k C M o base Y (A i) G d₀ (φ i))
  · simp only [← map_smul, ← map_sum, h, map_zero]
    rfl

/-- Step (1) of the proof of Theorem 7.3: on the surface without the vertices the operators
`B_p`, which add a loop around the vertex `p` that crosses the edge of a marked point by the
half-braiding, are commuting projectors, and the relations that fill the vertices in are what
their product kills. -/
theorem isIdempotentElem_commute_ker_extendedPlaquette [Fintype V] [DecidableEq V] :
    (∀ p, IsIdempotentElem (extendedPlaquette k (C := C) M o base.1 Y p)) ∧
      (∀ p q, Commute (extendedPlaquette k (C := C) M o base.1 Y p)
        (extendedPlaquette k (C := C) M o base.1 Y q)) ∧
      LinearMap.ker (Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base.1 Y)
          (fun p _ q _ _ => commute_extendedPlaquette k M o base.1 Y p q)) =
        extendedCrossRelations k C M o base.1 Y :=
  ⟨isIdempotentElem_extendedPlaquette k M o base.1 Y base.2,
    fun p q => commute_extendedPlaquette k M o base.1 Y p q,
    ker_noncommProd_extendedPlaquette k o base.1 Y base.2⟩

/-- Step (1) of the proof of Theorem 7.3: the string nets on the surface without the vertices
that are fixed by the operator `B_p` of every vertex `p`, with the crossing of Figure 21 at a
marked point, map bijectively onto the string-net space of the extended surface. -/
theorem bijective_mkQ_comp_subtype_fixed_extendedPlaquette :
    Function.Bijective (((extendedCrossRelations k C M o base.1 Y).mkQ :
        extendedSpace k C M o base.1 Y →ₗ[k] extendedClosedSpace k C M o base Y) ∘ₗ
      (⨅ p, LinearMap.ker (extendedPlaquette k (C := C) M o base.1 Y p - 1)).subtype) :=
  bijective_mkQ_extendedCrossRelations_comp_subtype k o base.1 Y base.2

/-- Independence of the cell decomposition with marked points: erasing an edge between two
ordinary 2-cells gives a linearly equivalent space, the discs of the coarser decomposition and
their colours being pulled back to the finer one. -/
theorem nonempty_linearEquiv_eraseEdge {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} (h : M.IsEdgeErasure M' ι d)
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) (Y' : F' → Option (Center C))
    (hY : Y' (h.faceMap (M.face d)) = none) :
    Nonempty (extendedClosedSpace k C M o
        ⟨splitFirstSide h base'.1, face_splitFirstSide h base'.2⟩ (fun f => Y' (h.faceMap f))
          ≃ₗ[k] extendedClosedSpace k C M' (restrictOrientation h o) base' Y') :=
  nonempty_linearEquiv_extendedClosedSpace_eraseEdge k h o base' Y' hY

/-- The second elementary move: erasing a vertex of the finer decomposition `M` that is no marked
point gives a linearly equivalent space, the marked points keeping their colours. -/
theorem nonempty_linearEquiv_eraseVertex {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} (h : M.IsVertexErasure M' ι d)
    (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
    (Y' : F' → Option (Center C)) :
    Nonempty (extendedClosedSpace k C M (liftOrientation h o')
        ⟨liftBase h base'.2, face_liftBase h base'.2⟩
        (fun f => Y' ((firstSideFace h base'.2).symm f)) ≃ₗ[k]
      extendedClosedSpace k C M' o' base' Y') :=
  nonempty_linearEquiv_extendedClosedSpace_eraseVertex k h o' base' Y'

/-- Theorem 7.3: the string-net space of the extended surface is isomorphic to its Turaev–Viro
space, the range of the cylinder operator, with every colour replaced by its dual. -/
theorem nonempty_linearEquiv_extendedTuraevViroSpace_dual
    (Y : F → Option (DrinfeldCenter C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}) :
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k]
      extendedTuraevViroSpace k M o base (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C))
        r) :=
  nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace k M o base Y r

end Vertices

/-! ### Marked points coloured by the unit object of the centre -/

section Unit

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- Marked points coloured by the unit object of the Drinfeld centre may be forgotten: when
every face is an embedded disc coloured by the unit object of the centre, whose half-braiding
is given by the unitors, the string-net space of the extended surface is the string-net space
of the closed surface. A strand crosses the edge from such a marked point as if it were not
there. -/
theorem extendedClosedSpace_unit :
    extendedClosedSpace k C M o base (fun _ => some (𝟙_ (Center C))) =
      closedSpace k C M o base.1 :=
  congrArg (fun S : Submodule k (space k C M o base.1) =>
      ModuleCat.of k (space k C M o base.1 ⧸ S))
    (extendedCrossRelations_some_unit k C M o base.1 base.2)

/-- When every face is an embedded disc coloured by the unit object of the Drinfeld centre,
the string-net space of the extended surface is identified with the string-net space of the
closed surface by a linear equivalence that carries the class of a coloured graph, whose
vertices are morphisms from the unit object, to the class of the same graph. -/
theorem exists_linearEquiv_extendedClosedSpace_unit :
    ∃ e : extendedClosedSpace k C M o base (fun _ => some (𝟙_ (Center C))) ≃ₗ[k]
        closedSpace k C M o base.1,
      ∀ (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base.1 X f),
        e (Submodule.Quotient.mk
            (extendedMk k M o base.1 (fun _ => some (𝟙_ (Center C))) X ψ)) =
          toClosed k C M o base.1 (mk k M o base.1 X ψ) :=
  ⟨Submodule.quotEquivOfEq _ _ (extendedCrossRelations_some_unit k C M o base.1 base.2),
    fun _ _ => rfl⟩

/-- A decomposition in discs coloured by the unit object of the centre gives the space of any
other decomposition of the same surface without marked points. -/
theorem nonempty_linearEquiv_extendedClosedSpace_unit_none {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} (d : D) (h : M.HaveHomeomorphicSurfaces M')
    (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) :
    Nonempty (extendedClosedSpace k C M o base (fun _ => some (𝟙_ (Center C))) ≃ₗ[k]
      extendedClosedSpace k C M' o' base' (fun _ => none)) := by
  obtain ⟨e, -⟩ := exists_linearEquiv_extendedClosedSpace_unit k C M o base
  obtain ⟨g⟩ := nonempty_linearEquiv_closedSpace k (C := C) d h o o' base base'
  obtain ⟨e', -⟩ := exists_linearEquiv_extendedClosedSpace_none k C M' o' base'
  exact ⟨e.trans (g.trans e'.symm)⟩

/-- A marked point coloured by the unit object of the Drinfeld centre may be forgotten disc by
disc: the string-net space in which the face `f₀` is an embedded disc coloured by the unit
object of the centre is linearly equivalent to the string-net space in which `f₀` is an
ordinary 2-cell; the other faces are as given by `Y`. -/
theorem nonempty_linearEquiv_extendedClosedSpace_update_none [DecidableEq F]
    (Y : F → Option (Center C)) (f₀ : F) :
    Nonempty (extendedClosedSpace k C M o base
        (Function.update Y f₀ (some (𝟙_ (Center C)))) ≃ₗ[k]
      extendedClosedSpace k C M o base (Function.update Y f₀ none)) :=
  nonempty_extendedClosed_equiv_update_none k M o base.1 Y f₀

end Unit

/-! ### Morphisms of the colours of the marked points -/

section Functorial

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The string-net space of an extended surface is a contravariant functor of the colours of
the marked points: morphisms `h f : y' f ⟶ y f` of the Drinfeld centre induce a linear map from
the space with the colours `y` to the space with the colours `y'`, which composes the vertex in
every disc with the morphism under `h f`. The relation at the marked points is respected
because a morphism of the centre commutes with the half-braidings. -/
theorem exists_linearMap_extendedClosedSpace_of_hom {y y' : F → Center C}
    (h : ∀ f, y' f ⟶ y f) :
    ∃ T : extendedClosedSpace k C M o base (fun f => some (y f)) →ₗ[k]
        extendedClosedSpace k C M o base (fun f => some (y' f)),
      ∀ (X : E → C) (ψ : ∀ f : F, (y f).1 ⟶ boundaryWord M o base.1 X f),
        T (Submodule.Quotient.mk (extendedMk k M o base.1 (fun f => some (y f)) X ψ)) =
          Submodule.Quotient.mk
            (extendedMk k M o base.1 (fun f => some (y' f)) X fun f => (h f).f ≫ ψ f) :=
  exists_extendedClosed_map_of_hom k M o base.1 h

/-- Isomorphic colours of the marked points give linearly equivalent string-net spaces, by an
equivalence that composes the vertex in every disc with the isomorphism. -/
theorem exists_linearEquiv_extendedClosedSpace_of_iso {y y' : F → Center C}
    (h : ∀ f, y' f ≅ y f) :
    ∃ T : extendedClosedSpace k C M o base (fun f => some (y f)) ≃ₗ[k]
        extendedClosedSpace k C M o base (fun f => some (y' f)),
      ∀ (X : E → C) (ψ : ∀ f : F, (y f).1 ⟶ boundaryWord M o base.1 X f),
        T (Submodule.Quotient.mk (extendedMk k M o base.1 (fun f => some (y f)) X ψ)) =
          Submodule.Quotient.mk
            (extendedMk k M o base.1 (fun f => some (y' f)) X fun f => (h f).hom.f ≫ ψ f) :=
  exists_extendedClosed_equiv_of_iso k M o base.1 h

/-- The string-net space depends on the colours of the marked points only up to isomorphism in
the Drinfeld centre: two assignments with marked points in the same faces and isomorphic
colours give linearly equivalent spaces. -/
theorem nonempty_linearEquiv_extendedClosedSpace_of_rel {Y Y' : F → Option (Center C)}
    (h : ∀ f, Option.Rel (fun y y' => Nonempty (y ≅ y')) (Y f) (Y' f)) :
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k] extendedClosedSpace k C M o base Y') :=
  nonempty_extendedClosed_equiv_of_rel k M o base.1 h

end Functorial

/-! ### Direct sums of the colours of the marked points -/

section Additive

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The string-net space is additive in the colour of a marked point. Let `y` be a direct sum
of `y₁` and `y₂` in the Drinfeld centre. Then the string-net space in which the marked point of
the face `f₀` is coloured by `y` is linearly equivalent to the product of the string-net spaces
in which it is coloured by `y₁` and by `y₂`; the other faces are as given by `Y`. -/
theorem nonempty_linearEquiv_extendedClosedSpace_update_prod [DecidableEq F]
    (Y : F → Option (Center C)) (f₀ : F) {y y₁ y₂ : Center C} (hy : IsDirectSum y₁ y₂ y) :
    Nonempty (extendedClosedSpace k C M o base (Function.update Y f₀ (some y)) ≃ₗ[k]
      extendedClosedSpace k C M o base (Function.update Y f₀ (some y₁)) ×
        extendedClosedSpace k C M o base (Function.update Y f₀ (some y₂))) := by
  obtain ⟨i₁, i₂, p₁, p₂, h₁, h₂, hsum⟩ := hy
  exact nonempty_extendedClosed_equiv_prod_update Y f₀ i₁ i₂ p₁ p₂ h₁ h₂ hsum

/-- The direct sums of the last test exist: every two objects `y₁`, `y₂` of the Drinfeld centre
have a direct sum `y` in the centre, and the string-net space in which the marked point of the
face `f₀` is coloured by `y` is linearly equivalent to the product of the string-net spaces in
which it is coloured by `y₁` and by `y₂`. -/
theorem exists_biprod_nonempty_linearEquiv_extendedClosedSpace_update [DecidableEq F]
    (Y : F → Option (Center C)) (f₀ : F) (y₁ y₂ : Center C) :
    ∃ y : Center C, IsDirectSum y₁ y₂ y ∧
      Nonempty (extendedClosedSpace k C M o base (Function.update Y f₀ (some y)) ≃ₗ[k]
        extendedClosedSpace k C M o base (Function.update Y f₀ (some y₁)) ×
          extendedClosedSpace k C M o base (Function.update Y f₀ (some y₂))) := by
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  obtain ⟨y, i₁, i₂, p₁, p₂, h₁, h₂, hsum⟩ := CenterBiproduct.exists_center_biprod y₁ y₂
  have hy : IsDirectSum y₁ y₂ y := ⟨i₁, i₂, p₁, p₂, h₁, h₂, hsum⟩
  exact ⟨y, hy, nonempty_linearEquiv_extendedClosedSpace_update_prod k C M o base Y f₀ hy⟩

end Additive

/-! ### The orientation of the edges -/

section Reorient

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

/-- The orientation of the edges is a harmless choice: the string-net spaces of the extended
surface for two orientations `o`, `o'` of the edges of the cell decomposition are identified
by a linear equivalence that carries the class of a coloured graph to the class of the same
graph read for the other orientation, with the dual colour on every strand on whose edge the
two orientations differ. The strands from the marked points keep their colours. -/
theorem exists_linearEquiv_extendedClosedSpace_reorient :
    ∃ T : extendedClosedSpace k C M o base Y ≃ₗ[k] extendedClosedSpace k C M o' base Y,
      ∀ (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base.1 X f),
        T (Submodule.Quotient.mk (extendedMk k M o base.1 Y X ψ)) =
          Submodule.Quotient.mk (extendedMk k M o' base.1 Y (reverseColour M o o' X) fun f =>
            ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base.1 f))) :=
  exists_extendedClosed_equiv_reorient o o' base.1 Y

end Reorient

/-! ### The first sides of the ordinary 2-cells -/

section Rebase

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base base' : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

/-- The first side of an ordinary 2-cell is a harmless choice. For two choices `base`, `base'`
of first sides of the faces that agree on the embedded discs, whose first side is given by
the marked point, the string-net spaces of the extended surface are identified by a linear
equivalence that carries the class of a coloured graph to the class of the graph with the same
colours of the strands, the colour of the vertex in every ordinary 2-cell turned around the
vertex so that it is read from the other first side, and the same vertices in the embedded
discs. -/
theorem exists_linearEquiv_extendedClosedSpace_rebase
    (hY : ∀ f, Y f ≠ none → base.1 f = base'.1 f) :
    ∃ T : extendedClosedSpace k C M o base Y ≃ₗ[k] extendedClosedSpace k C M o base' Y,
      ∀ (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base.1 X f),
        T (Submodule.Quotient.mk (extendedMk k M o base.1 Y X ψ)) =
          Submodule.Quotient.mk (extendedMk k M o base'.1 Y X fun f =>
            discTurn M (leg M o X) ((base.2 f).trans (base'.2 f).symm) (Y f) (hY f) (ψ f)) :=
  exists_extendedClosed_equiv_rebase k o (fun f => (base.2 f).trans (base'.2 f).symm) hY

end Rebase

/-! ### The sphere -/

section Sphere

/-- The sphere with one vertex and one edge whose two faces are embedded discs coloured by the
unit object of the Drinfeld centre has a one-dimensional string-net space: the space of
morphisms from the unit object to the product of the two colours in the centre. -/
theorem finrank_extendedClosedSpace_loopSphere_unit (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f}) :
    Module.finrank k (extendedClosedSpace k C loopSphere o base
      fun _ => some (𝟙_ (Center C))) = 1 := by
  rw [extendedClosedSpace_unit]
  exact LoopSanity.finrank_closedSpace_loopSphere_of_isFusion k o ho base.1 base.2

/-- A strand that is pulled across a marked point crosses the edge that starts there by the
half-braiding. Let both faces of the sphere with one vertex and one edge be embedded discs
coloured by the unit object of `C` with half-braidings `β 0` and `β 1`, which on the dual of
an object `A` of nonzero dimension are `r 0` and `r 1` times the unitors. A loop coloured `A`
around the vertex, the marked point of both discs, crosses both edges from the marked point:
it is `r 0 * r 1` times the dimension of `A` where it lies, and the dimension of `A` once it
is pulled across the marked point. So the string-net space is zero when `r 0 * r 1 ≠ 1`. -/
theorem finrank_extendedClosedSpace_loopSphere_of_smul (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    (β : Fin 2 → HalfBraiding (𝟙_ C)) (A : C) (r : Fin 2 → k)
    (hβ : ∀ f, ((β f).β (Aᘁ : C)).hom = r f • ((λ_ (Aᘁ : C)).hom ≫ (ρ_ (Aᘁ : C)).inv))
    (hA : scalarDim k A ≠ 0) (hr : r 0 * r 1 ≠ 1) :
    Module.finrank k (extendedClosedSpace k C loopSphere o base
      fun f => some ⟨𝟙_ C, β f⟩) = 0 :=
  finrank_extendedSpace_quotient_loopSphere_of_smul k o ho base.1 base.2 β A r hβ hA hr

/-- Half-braidings that cancel. Let both faces of the sphere with one vertex and one edge be
embedded discs coloured by the unit object of `C` with half-braidings `β 0` and `β 1` that
cancel: on every object `Z`, crossing by `β 0` and then by `β 1` is crossing by the unitors.
A loop around the vertex, the marked point of both discs, crosses both edges from the marked
point, so it is pulled across the vertex as on the sphere without marked points, and the
string-net space is one-dimensional. -/
theorem finrank_extendedClosedSpace_loopSphere_of_comp_eq (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    (β : Fin 2 → HalfBraiding (𝟙_ C))
    (hβ : ∀ Z : C, ((β 0).β Z).hom ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ ((β 1).β Z).hom =
      (λ_ Z).hom ≫ (ρ_ Z).inv) :
    Module.finrank k (extendedClosedSpace k C loopSphere o base
      fun f => some ⟨𝟙_ C, β f⟩) = 1 := by
  have h : extendedClosedSpace k C loopSphere o base (fun f => some ⟨𝟙_ C, β f⟩) =
      closedSpace k C loopSphere o base.1 :=
    congrArg (fun S : Submodule k (space k C loopSphere o base.1) =>
        ModuleCat.of k (space k C loopSphere o base.1 ⧸ S))
      (extendedCrossRelations_loopSphere_eq_crossRelations k o ho base.1 base.2 β hβ)
  rw [h]
  exact LoopSanity.finrank_closedSpace_loopSphere_of_isFusion k o ho base.1 base.2

/-- A marked point and its dual, over any underlying object. Let the two faces of the sphere with
one vertex and one edge be embedded discs coloured by the dual of an object `y` of the Drinfeld
centre and by `y`. A strand that is pulled across the marked points crosses both edges from
them, by the half-braidings of `y` and of its dual, and so slides off the coevaluation of the
pair: closing a coloured graph with the coevaluation gives a linear map out of the string-net
space, and the dimension of `y` is one of its values. -/
theorem exists_linearMap_extendedClosedSpace_loopSphere_dualPair (y : DrinfeldCenter C) :
    ∃ (Φ : extendedClosedSpace k C loopSphere loopSphereOrientation ⟨id, by decide⟩
        (fun f => some ((![(yᘁ : DrinfeldCenter C), y] : Fin 2 → Center C) f)) →ₗ[k]
          (𝟙_ C ⟶ 𝟙_ C))
      (x : extendedClosedSpace k C loopSphere loopSphereOrientation ⟨id, by decide⟩
        (fun f => some ((![(yᘁ : DrinfeldCenter C), y] : Fin 2 → Center C) f))),
      Φ x = dim ((DrinfeldCenter.forget C).obj y) :=
  exists_extendedClosed_dualPair_eq_dim k y

/-- The sphere with two marked points coloured by an object of the Drinfeld centre of nonzero
dimension and by its dual has a nonzero string-net space, whatever the underlying object and
the half-braiding of the object are: the identity of the object is a morphism of the centre. -/
theorem nontrivial_extendedClosedSpace_loopSphere_dualPair (y : DrinfeldCenter C)
    (hy : dim ((DrinfeldCenter.forget C).obj y) ≠ 0) :
    Nontrivial (extendedClosedSpace k C loopSphere loopSphereOrientation ⟨id, by decide⟩
      (fun f => some ((![(yᘁ : DrinfeldCenter C), y] : Fin 2 → Center C) f))) := by
  obtain ⟨Φ, x, hx⟩ := exists_linearMap_extendedClosedSpace_loopSphere_dualPair k C y
  exact nontrivial_of_ne x 0 fun h => hy (by rw [← hx, h, map_zero])

end Sphere

/-! ### Graded vector spaces -/

section VecG

variable {k} {G : Type t} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The sphere with two marked points, for the category of graded vector spaces of a finite
group `G`. A character `χ` of `G` gives an object of the Drinfeld centre: the unit object with
the half-braiding that is `χ g` times the unitors on the one-dimensional object of degree `g`.
Let both faces of the sphere with one vertex and one edge be embedded discs, coloured by the
objects of two characters `χ 0` and `χ 1`. When `χ 0 * χ 1 ≠ 1` the string-net space is zero,
as there is no nonzero morphism from the unit object of the centre to the product of the two
colours. -/
theorem finrank_extendedClosedSpace_loopSphere_vecG (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    (χ : Fin 2 → G →* kˣ) (β : Fin 2 → HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ f g, ((β f).β (VecG.single k ω g)).hom =
      ((χ f g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (hχ : χ 0 * χ 1 ≠ 1) :
    Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base
      fun f => some ⟨𝟙_ (VecG k ω), β f⟩) = 0 := by
  have : Subsingleton (extendedClosedSpace k (VecG k ω) loopSphere o base
      fun f => some ⟨𝟙_ (VecG k ω), β f⟩) :=
    subsingleton_extendedSpace_quotient_loopSphere_vecG ω o ho base.1 base.2 χ β hβ hχ
  exact Module.finrank_zero_of_subsingleton

/-- The half-braidings of the last test exist: every pair of characters of `G` whose product
is not trivial colours the two marked points of the sphere so that the string-net space is
zero, while it is one-dimensional for the trivial characters. -/
theorem exists_halfBraiding_finrank_extendedClosedSpace_loopSphere_vecG
    (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f}) (χ : Fin 2 → G →* kˣ)
    (hχ : χ 0 * χ 1 ≠ 1) :
    ∃ β : Fin 2 → HalfBraiding (𝟙_ (VecG k ω)),
      (∀ f g, ((β f).β (VecG.single k ω g)).hom = ((χ f g : kˣ) : k) •
        ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv)) ∧
      Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base
        fun f => some ⟨𝟙_ (VecG k ω), β f⟩) = 0 ∧
      Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base
        fun _ => some (𝟙_ (Center (VecG k ω)))) = 1 := by
  choose β hβ using fun f => VecG.exists_halfBraiding_unit (k := k) (ω := ω) (χ f)
  exact ⟨β, hβ, finrank_extendedClosedSpace_loopSphere_vecG ω o ho base χ β hβ hχ,
    finrank_extendedClosedSpace_loopSphere_unit k (VecG k ω) o ho base⟩

/-- The sphere with two marked points coloured by the objects of the Drinfeld centre of two
characters `χ 0` and `χ 1` of a finite group `G`, as in the last two tests. When
`χ 0 * χ 1 = 1` the string-net space is one-dimensional. So for all characters its dimension
is that of the space of morphisms from the unit object of the centre to the product of the
two colours: one when the product of the characters is trivial, and zero otherwise. -/
theorem finrank_extendedClosedSpace_loopSphere_vecG_of_mul_eq_one (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    (χ : Fin 2 → G →* kˣ) (β : Fin 2 → HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ f g, ((β f).β (VecG.single k ω g)).hom =
      ((χ f g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (hχ : χ 0 * χ 1 = 1) :
    Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base
      fun f => some ⟨𝟙_ (VecG k ω), β f⟩) = 1 :=
  finrank_extendedClosedSpace_loopSphere_of_comp_eq k (VecG k ω) o ho base β
    (VecG.halfBraiding_unit_hom_comp_of_mul_eq_one (β 0) (β 1) (hβ 0) (hβ 1) hχ)

/-- The half-braidings of the last test exist: every pair of characters of `G` whose product
is trivial colours the two marked points of the sphere, by the objects of the Drinfeld centre
of the two characters, so that the string-net space is one-dimensional. -/
theorem exists_halfBraiding_finrank_extendedClosedSpace_loopSphere_vecG_of_mul_eq_one
    (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f}) (χ : Fin 2 → G →* kˣ)
    (hχ : χ 0 * χ 1 = 1) :
    ∃ β : Fin 2 → HalfBraiding (𝟙_ (VecG k ω)),
      (∀ f g, ((β f).β (VecG.single k ω g)).hom = ((χ f g : kˣ) : k) •
        ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv)) ∧
      Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base
        fun f => some ⟨𝟙_ (VecG k ω), β f⟩) = 1 := by
  choose β hβ using fun f => VecG.exists_halfBraiding_unit (k := k) (ω := ω) (χ f)
  exact ⟨β, hβ, finrank_extendedClosedSpace_loopSphere_vecG_of_mul_eq_one ω o ho base χ β hβ hχ⟩

/-- The object `y` of the Drinfeld centre of the graded vector spaces of `G` is given by the
character `χ`: it is the unit object with a half-braiding that is `χ g` times the unitors on
the one-dimensional object of degree `g`, as in the last four tests. -/
def IsCharacterObject (χ : G →* kˣ) (y : Center (VecG k ω)) : Prop :=
  ∃ β : HalfBraiding (𝟙_ (VecG k ω)), y = ⟨𝟙_ (VecG k ω), β⟩ ∧
    ∀ g, (β.β (VecG.single k ω g)).hom =
      ((χ g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv)

/-- On the sphere with two marked points coloured by the
objects `y₀` and `y₁` of the Drinfeld centre given by two characters `χ₀` and `χ₁` of `G`, the
string-net space is finite-dimensional, of dimension one when `χ₀ * χ₁ = 1` and zero
otherwise. -/
theorem finrank_extendedClosedSpace_loopSphere_vecG_of_isCharacterObject
    [DecidableEq (G →* kˣ)] (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    {χ₀ χ₁ : G →* kˣ} {y₀ y₁ : Center (VecG k ω)}
    (h₀ : IsCharacterObject ω χ₀ y₀) (h₁ : IsCharacterObject ω χ₁ y₁) :
    Module.Finite k (extendedClosedSpace k (VecG k ω) loopSphere o base ![some y₀, some y₁]) ∧
      Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base
        ![some y₀, some y₁]) = if χ₀ * χ₁ = 1 then 1 else 0 := by
  obtain ⟨β₀, rfl, hβ₀⟩ := h₀
  obtain ⟨β₁, rfl, hβ₁⟩ := h₁
  have hY : (![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] :
      Fin 2 → Option (Center (VecG k ω))) = fun f => some ⟨𝟙_ (VecG k ω), ![β₀, β₁] f⟩ := by
    funext f
    fin_cases f <;> rfl
  rw [hY]
  have hβ : ∀ f g, ((![β₀, β₁] f).β (VecG.single k ω g)).hom = ((![χ₀, χ₁] f g : kˣ) : k) •
      ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv) := by
    intro f
    fin_cases f
    · exact hβ₀
    · exact hβ₁
  by_cases h : χ₀ * χ₁ = 1
  · have h1 := finrank_extendedClosedSpace_loopSphere_vecG_of_mul_eq_one ω o ho base
      ![χ₀, χ₁] ![β₀, β₁] hβ h
    exact ⟨Module.finite_of_finrank_eq_succ h1, by rw [if_pos h, h1]⟩
  · have : Subsingleton (extendedClosedSpace k (VecG k ω) loopSphere o base
        fun f => some ⟨𝟙_ (VecG k ω), ![β₀, β₁] f⟩) :=
      subsingleton_extendedSpace_quotient_loopSphere_vecG ω o ho base.1 base.2 ![χ₀, χ₁]
        ![β₀, β₁] hβ h
    exact ⟨inferInstance, by rw [if_neg h, Module.finrank_zero_of_subsingleton]⟩

/-- One marked point. On the sphere let the first face be an embedded disc coloured by the
object `y` of the Drinfeld centre given by a character `χ` of `G`, and the second an ordinary
2-cell. The string-net space is one-dimensional when `χ` is trivial and zero otherwise: the
dimension of the space of morphisms from the unit object of the centre to `y`. -/
theorem finrank_extendedClosedSpace_loopSphere_vecG_of_none [DecidableEq (G →* kˣ)]
    (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    {χ : G →* kˣ} {y : Center (VecG k ω)} (h : IsCharacterObject ω χ y) :
    Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base ![some y, none]) =
      if χ = 1 then 1 else 0 := by
  obtain ⟨T⟩ := nonempty_linearEquiv_extendedClosedSpace_update_none k (VecG k ω) loopSphere o
    base ![some y, none] 1
  have e : ∀ z : Option (Center (VecG k ω)), Function.update
      (![some y, none] : Fin 2 → Option (Center (VecG k ω))) 1 z = ![some y, z] := by
    intro z
    funext f
    fin_cases f <;> rfl
  rw [e, e] at T
  have h₁ : IsCharacterObject ω 1 (𝟙_ (Center (VecG k ω))) :=
    ⟨(𝟙_ (Center (VecG k ω))).2, rfl, fun g => by
      rw [MonoidHom.one_apply, Units.val_one, one_smul]
      rfl⟩
  rw [← T.finrank_eq,
    (finrank_extendedClosedSpace_loopSphere_vecG_of_isCharacterObject ω o ho base h h₁).2,
    mul_one χ]

/-- A marked point whose colour is not the unit object with a half-braiding. On the sphere with
two marked points, for graded vector spaces of a finite group `G`, let the second marked point
be coloured by the object `y₁` of the Drinfeld centre given by a character `χ₁`, and the first
by a direct sum `y` in the centre of the objects `y₀` and `y'` given by two characters `χ₀`
and `χ'`. The dimension of the string-net space is the number of the summands whose character
cancels `χ₁`: the dimension of the space of morphisms from the unit object of the centre to
the product of the two colours. -/
theorem finrank_extendedClosedSpace_loopSphere_vecG_of_biprod [DecidableEq (G →* kˣ)]
    (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    {χ₀ χ₁ χ' : G →* kˣ} {y₀ y₁ y' y : Center (VecG k ω)}
    (h₀ : IsCharacterObject ω χ₀ y₀) (h₁ : IsCharacterObject ω χ₁ y₁)
    (h' : IsCharacterObject ω χ' y') (hy : IsDirectSum y₀ y' y) :
    Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base ![some y, some y₁]) =
      (if χ₀ * χ₁ = 1 then 1 else 0) + (if χ' * χ₁ = 1 then 1 else 0) := by
  obtain ⟨T⟩ := nonempty_linearEquiv_extendedClosedSpace_update_prod k (VecG k ω) loopSphere o
    base ![some y, some y₁] 0 hy
  have e : ∀ z : Center (VecG k ω), Function.update
      (![some y, some y₁] : Fin 2 → Option (Center (VecG k ω))) 0 (some z) =
      ![some z, some y₁] := by
    intro z
    funext f
    fin_cases f <;> rfl
  rw [e, e, e] at T
  obtain ⟨hf₁, hr₁⟩ :=
    finrank_extendedClosedSpace_loopSphere_vecG_of_isCharacterObject ω o ho base h₀ h₁
  obtain ⟨hf₂, hr₂⟩ :=
    finrank_extendedClosedSpace_loopSphere_vecG_of_isCharacterObject ω o ho base h' h₁
  rw [T.finrank_eq, Module.finrank_prod, hr₁, hr₂]

/-- The colours of the last test exist: for all characters `χ₀`, `χ₁` and `χ'` of `G` there are
objects `y₀`, `y₁` and `y'` of the Drinfeld centre given by them and a direct sum `y` of `y₀`
and `y'` in the centre, and the string-net space of the sphere with the two marked points
coloured by `y` and by `y₁` has the dimension of the last test. -/
theorem exists_biprod_finrank_extendedClosedSpace_loopSphere_vecG [DecidableEq (G →* kˣ)]
    (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f}) (χ₀ χ₁ χ' : G →* kˣ) :
    ∃ y₀ y₁ y' y : Center (VecG k ω), IsCharacterObject ω χ₀ y₀ ∧ IsCharacterObject ω χ₁ y₁ ∧
      IsCharacterObject ω χ' y' ∧ IsDirectSum y₀ y' y ∧
      Module.finrank k (extendedClosedSpace k (VecG k ω) loopSphere o base
        ![some y, some y₁]) = (if χ₀ * χ₁ = 1 then 1 else 0) + (if χ' * χ₁ = 1 then 1 else 0) := by
  obtain ⟨β₀, hβ₀⟩ := VecG.exists_halfBraiding_unit (k := k) (ω := ω) χ₀
  obtain ⟨β₁, hβ₁⟩ := VecG.exists_halfBraiding_unit (k := k) (ω := ω) χ₁
  obtain ⟨β', hβ'⟩ := VecG.exists_halfBraiding_unit (k := k) (ω := ω) χ'
  obtain ⟨y, i, i', p, p', h₁, h₂, hsum⟩ := CenterBiproduct.exists_center_biprod
    (⟨𝟙_ (VecG k ω), β₀⟩ : Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β'⟩
  have hy : IsDirectSum (⟨𝟙_ (VecG k ω), β₀⟩ : Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β'⟩ y :=
    ⟨i, i', p, p', h₁, h₂, hsum⟩
  exact ⟨_, _, _, y, ⟨β₀, rfl, hβ₀⟩, ⟨β₁, rfl, hβ₁⟩, ⟨β', rfl, hβ'⟩, hy,
    finrank_extendedClosedSpace_loopSphere_vecG_of_biprod ω o ho base ⟨β₀, rfl, hβ₀⟩
      ⟨β₁, rfl, hβ₁⟩ ⟨β', rfl, hβ'⟩ hy⟩

end VecG

end ExtendedClosedSpaceSanity

end StringNet
