import Canon.StringNet.VertexNet
import Canon.Lemmas.StringNet.VertexNet
import Canon.Lemmas.StringNet.VertexMoveClosed
import Canon.Lemmas.StringNet.VertexNetFill
import Canon.Lemmas.StringNet.VertexNetSurjective
import Canon.Lemmas.StringNet.PointedSkelFill
import Canon.Lemmas.CombinatorialMap.MoveExamples

/-!
# Tests for the map of string-net spaces that fills in an erased vertex

The map is defined for every orientation of the edges and every choice of first sides of the
faces of the two decompositions. When these agree it sends a coloured graph to the graph in
which the two strands at the erased vertex are one strand; the compatible data exist and are
unique for every choice on the new decomposition.

For every pivotal category it is onto, commutes with loops around the other vertices and turns a
loop around the puncture into its dimension. For a spherical fusion category its kernel is the
kernel of the operator `B_p` of the puncture `p`, and it is a bijection on the vectors fixed by
`B_p`: Lemma 3.7 and Theorem 3.9 of Kirillov for one puncture. It induces the isomorphism of
the string-net spaces of the closed surfaces in the triangle of his Lemma 5.2 for this move.

The other tests use the pointed category `TensorCat.PointedSkel k A` of a group `A`, with pivotal
isomorphisms of scalar `1`: a coloured graph is a labelling of the edges by elements of `A` with
a scalar at every face.

* The strand across the merged edge carries the product of the labels of the legs across its
  two halves, whatever their directions, with the same product of scalars; so the map does not
  vanish on a class that is not zero, and it does not depend on how the graph is written.
* The sphere with two vertices joined by two edges becomes the sphere with one vertex and a loop
  when a vertex is erased. When both edges leave the same vertex the loop gets `g₀ * g₁⁻¹` or
  its inverse, by its direction. The surface without the two vertices is an annulus, and the
  surface without one vertex is a disc. The map from the string-net space of the annulus to that
  of the disc is surjective, and it sends the classes of all labellings `(g, g⁻¹)`, the loops
  around the annulus, to the same class: it is not injective unless the group is trivial.
-/

namespace StringNet

namespace VertexNetSanity

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB Autonomous

universe w v u t

/-! ### Any category -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- For all data on the new decomposition there is exactly one orientation and exactly one choice
of first sides of the old one that agree with them. -/
theorem existsUnique_compatible (h : M.IsVertexErasure M' ι d)
    (hbase' : ∀ f, M'.face (base' f) = f) :
    (∃! o₁ : Orientation M, ∀ x, o'.1 x = o₁.1 (ι x)) ∧
      ∃! base₁ : F → D, ∀ f, base₁ (M.face (ι (base' f))) = ι (base' f) :=
  ⟨⟨_, liftOrientation_apply h o', fun _ ho => (liftOrientation_eq h ho).symm⟩,
    ⟨_, liftBase_face h hbase', fun _ hb => (liftBase_eq h hbase' hb).symm⟩⟩

/-- With agreeing data the map sends the class of a coloured graph dual to the old map to the
class of the graph dual to the new map in which the two strands at the erased vertex are one
strand. -/
theorem eraseVertexNet_mk_graph (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hM : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)
    (G : Graph C M o base) :
    eraseVertexNet k h hM hbase' (mk k M o base G.1 G.2) =
      mk k M' o' base' (erasedVertexGraph C h ho hbase G).1
        (erasedVertexGraph C h ho hbase G).2 := by
  rw [eraseVertexNet_eq_ofCompatible k h ho hbase]
  exact eraseVertexNetOfCompatible_mk k h ho hbase hbase' G.1 G.2

/-- The map is surjective for every decomposition, every orientation and all first sides: a
coloured graph dual to the new decomposition is the image of the graph in which the strand
across the merged edge is two parallel strands, one of them coloured by the unit object. -/
theorem eraseVertexNet_surjective (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) :
    Function.Surjective (eraseVertexNet (C := C) k (o := o) (o' := o') h hbase hbase') :=
  StringNet.eraseVertexNet_surjective k h hbase hbase'

/-- A small loop around a vertex that is kept stays a small loop around it. -/
theorem eraseVertexNet_comp_loops_vertMap (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) (p' : V') (X : C) :
    eraseVertexNet k (o' := o') h hbase hbase' ∘ₗ loops k M o base (loopAt (h.vertMap p') X) =
      loops k M' o' base' (loopAt p' X) ∘ₗ eraseVertexNet k h hbase hbase' :=
  StringNet.eraseVertexNet_comp_loops_vertMap k h hbase hbase' p' X

/-- A small loop around the puncture bounds a disc once the puncture is filled in: it becomes
the dimension of its colour. -/
theorem eraseVertexNet_comp_loops_vert [IsSpherical C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) (X : C) :
    eraseVertexNet k (o' := o') h hbase hbase' ∘ₗ loops k M o base (loopAt (M.vert d) X) =
      PivotalCategoryB.scalarDim k X • eraseVertexNet k h hbase hbase' :=
  StringNet.eraseVertexNet_comp_loops_vert k h hbase hbase' hunit X

end General

/-! ### Spherical fusion categories -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The operator `B_p` of the puncture is invisible once the puncture is filled in. -/
theorem eraseVertexNet_comp_plaquette (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) :
    eraseVertexNet k (o' := o') h hbase hbase' ∘ₗ plaquette k (C := C) M o base (M.vert d) =
      eraseVertexNet k h hbase hbase' :=
  eraseVertexNet_comp_plaquette_vert k h hbase hbase'

/-- **Lemma 3.7 of Kirillov.** Two string nets become equal when the puncture `p` is filled in
exactly when their difference is killed by `B_p`, through whose loop a strand passes. -/
theorem ker_eraseVertexNet (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) :
    LinearMap.ker (eraseVertexNet k (C := C) (o := o) (o' := o') h hbase hbase') =
      LinearMap.ker (plaquette k M o base (M.vert d)) :=
  StringNet.ker_eraseVertexNet k h hbase hbase'

/-- **Theorem 3.9 of Kirillov for one puncture.** The vectors fixed by `B_p` map bijectively to
the string-net space of the surface with the puncture filled in. -/
theorem bijective_eraseVertexNet_on_fixed (h : M.IsVertexErasure M' ι d)
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f) :
    Function.Bijective (eraseVertexNet k (C := C) (o' := o') h hbase hbase' ∘ₗ
      (LinearMap.ker (plaquette k M o base (M.vert d) - 1)).subtype) :=
  bijective_eraseVertexNet_comp_subtype k h hbase hbase'

/-- **The triangle of Lemma 5.2 of Kirillov for the erasure of a vertex.** For square roots `r i`
of the dimensions of the simple objects and `Dg` of the sum of their squares, the map induces a
linear equivalence `T` of the string-net spaces of the closed surfaces, and `T` intertwines the
maps `Dg⁻¹ ^ |V| • toClosed ∘ π` from the state spaces with the state sum of the cylinder
between the two decompositions. -/
theorem exists_linearEquiv_closedSpace_comp_stateSum (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hM : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M'.face (base' f) = f)
    (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
    (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) :
    ∃ T : closedSpace k C M o base ≃ₗ[k] closedSpace k C M' o' base',
      (∀ x, T (toClosed k C M o base x) =
        toClosed k C M' o' base' (eraseVertexNet k h hM hbase' x)) ∧
      (Dg⁻¹ ^ Nat.card V' • toClosed k C M' o' base' ∘ₗ weightedDualGraphMap k M' o' base' r) ∘ₗ
          weightedEraseVertex k h ho hbase hbase' r Dg ∘ₗ weightedCylinderSum k M o base r =
        T.toLinearMap ∘ₗ (Dg⁻¹ ^ Nat.card V • toClosed k C M o base ∘ₗ
          weightedDualGraphMap k M o base r) := by
  rw [eraseVertexNet_eq_ofCompatible k h ho hbase]
  obtain ⟨T, hT, hG, -⟩ := exists_linearEquiv_eraseVertex k h ho hM hbase hbase' r hr Dg hD
  exact ⟨T, hT, hG⟩

end Fusion

/-! ### The pointed category of a group -/

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A]
  {D V E F D' V' E' F' : Type t} [Fintype D] [Fintype D'] [Fintype F] [Fintype F']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

omit [Fintype F] [Fintype F'] in
/-- The strand across the merged edge is labelled by the product of the labels of the two
edges at the erased vertex: first the label of the edge at the positive end `x` of the merged
edge, then the label of the edge that follows it along the face. -/
theorem eraseVertexColour_as_of_pos (X : E → PointedSkel k A) {x : D'}
    (hx : ι x = M.flip d ∨ ι x = M.flip (M.rot d)) (hb : o'.1 x = true) :
    (eraseVertexColour M ι d o' X (M'.edge x)).as =
      (X (M.edge (ι x))).as * (X (M.edge ((M.rot⁻¹ * M.flip) (ι x)))).as := by
  rw [eraseVertexColour_edge_of_pos X ((isMerged_eq_true_iff x).2 hx) hb]
  rfl

omit [Fintype F] [Fintype F'] in
/-- The strand across an edge away from the erased vertex keeps its label. -/
theorem eraseVertexColour_as_of_ne (h : M.IsVertexErasure M' ι d) (X : E → PointedSkel k A)
    {x : D'} (hx : ι x ≠ M.flip d) (hx' : ι x ≠ M.flip (M.rot d)) :
    (eraseVertexColour M ι d o' X (M'.edge x)).as = (X (M.edge (ι x))).as := by
  have h1 : isMerged M ι d x = false := by
    rw [← Bool.not_eq_true, isMerged_eq_true_iff]
    exact fun h2 => h2.elim hx hx'
  rw [eraseVertexColour_edge_of_isMerged_eq_false h X h1]

variable [PivotalCategoryB (PointedSkel k A)]

open Classical in
/-- The coefficients of the image of the class of a labelling with scalars `ψ f` at the faces,
for any orientations and first sides: the product of the scalars, at the labelling in which an
edge seen from its positive dart `x` has the label of the leg across `x` in the old map, times
that of the leg after it when the edge is the merged one. -/
theorem pointedCoeff_eraseVertexNet
    (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)
    (h : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) :
    pointedCoeff k M' o' base' hbase' (eraseVertexNet k h hbase hbase' (mk k M o base X ψ)) =
      Finsupp.single
        (fun e =>
          if ι (posDart M' o' e) = M.flip d ∨ ι (posDart M' o' e) = M.flip (M.rot d) then
            (leg M o X (ι (posDart M' o' e))).as *
              (leg M o X ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))).as
          else (leg M o X (ι (posDart M' o' e))).as)
        (∏ f, (ψ f).1) :=
  pointedCoeff_eraseVertexNet_mk hp h hbase hbase' X ψ

/-- The image of the class of a graph whose scalars are not zero is not zero: filling in a
puncture does not kill a graph. -/
theorem eraseVertexNet_mk_ne_zero
    (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)
    (h : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → PointedSkel k A)
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base X f) (hψ : ∀ f, (ψ f).1 ≠ 0) :
    eraseVertexNet k (o' := o') h hbase hbase' (mk k M o base X ψ) ≠ 0 := by
  intro h0
  have h1 := congrArg (pointedCoeff k M' o' base' hbase') h0
  rw [pointedCoeff_eraseVertexNet hp, map_zero, Finsupp.single_eq_zero] at h1
  exact Finset.prod_ne_zero_iff.2 (fun f _ => hψ f) h1

/-- Writing the graph with another orientation and other first sides does not change its
image. -/
theorem eraseVertexNet_comp_reorientRebase
    (hp : ∀ Z : PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1)
    (h : M.IsVertexErasure M' ι d) (hbase : ∀ f, M.face (base f) = f)
    {o₂ : Orientation M} {base₂ : F → D} (hbase₂ : ∀ f, M.face (base₂ f) = f)
    (hbase' : ∀ f, M'.face (base' f) = f) :
    eraseVertexNet k (o' := o') h hbase₂ hbase' ∘ₗ
        (reorientRebase k (C := PointedSkel k A) o o₂
          fun f => (hbase f).trans (hbase₂ f).symm).toLinearMap =
      eraseVertexNet k h hbase hbase' := by
  classical
  refine hom_ext fun X ψ => ?_
  apply pointedCoeff_injective hbase'
  rw [pointedCoeff_eraseVertexNet hp, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hX := pointedCoeff_reorientRebase_mk hp (o₁ := o₂)
    (fun f => (hbase f).trans (hbase₂ f).symm) hbase₂ X ψ
  by_cases h0 : ∏ f, (ψ f).1 = 0
  · have hz : reorientRebase k o o₂ (fun f => (hbase f).trans (hbase₂ f).symm)
        (mk k M o base X ψ) = 0 := by
      apply pointedCoeff_injective hbase₂
      rw [hX, h0, Finsupp.single_zero, map_zero]
    rw [hz, map_zero, map_zero, h0, Finsupp.single_zero]
  · rw [reorientRebase, LinearEquiv.trans_apply, reorient_mk]
    refine (congrArg (fun z => pointedCoeff k M' o' base' hbase'
      (eraseVertexNet k h hbase₂ hbase' z)) (rebaseHom_mk k o₂ _ _ _)).trans ?_
    rw [pointedCoeff_eraseVertexNet hp]
    simp only [leg_reverseColour_as]
    congr 1
    refine Finset.prod_congr rfl fun f _ => ?_
    refine (turnList_val hp _ _ _ _ _ _).trans ?_
    rw [PointedSkel.comp_val, listMap_val, List.prod_eq_one ?_, mul_one]
    intro a ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    exact reverseLeg_hom_val hp _ _ _ _ _

end Pointed

/-! ### The sphere with two vertices and two edges -/

section Bigon

/-- The pivotal structure of the trivial character: every pivotal isomorphism has scalar `1`. -/
@[reducible] def trivialPivotal (k : Type w) [Field k] (A : Type u) [Group A] :
    PivotalCategoryB (PointedSkel k A) :=
  PointedSkel.charPivotal 1

attribute [local instance] trivialPivotal

/-- Every pivotal isomorphism of the trivial structure has scalar `1`. -/
theorem trivialPivotal_val {k : Type w} [Field k] {A : Type u} [Group A] (Z : PointedSkel k A) :
    (PivotalCategoryB.pivotalIso Z).hom.1 = 1 :=
  rfl

variable (k : Type w) [Field k] (A : Type u) [Group A]

/-- The orientation of the two edges between two vertices of the sphere in which the first edge
leaves the vertex `0` and the second edge arrives there. -/
def bigonOrientation : Orientation bigonSphere :=
  ⟨fun x => decide (x = 0 ∨ x = 3), by decide⟩

/-- The orientation of the two edges between two vertices of the sphere in which both edges
have the same direction: they leave vertices in the same way, so they are not the two halves
of one oriented edge. -/
def parallelOrientation : Orientation bigonSphere :=
  ⟨fun x => decide (x = 0 ∨ x = 1), by decide⟩

/-- The orientation of the loop on the sphere with positive dart `1`. -/
def loopOrientationBack : Orientation loopSphere :=
  ⟨fun x => decide (x = 1), by decide⟩

/-- The orientation of the loop on the sphere with positive dart `0`. -/
def loopOrientation : Orientation loopSphere :=
  ⟨fun x => decide (x = 0), by decide⟩

/-- The map from the string-net space of the sphere without two points to the string-net space
of the sphere without one point that fills in the second point: the vertex `1` of the map with
two vertices and two edges is erased. -/
noncomputable def fillBigon :
    space k (PointedSkel k A) bigonSphere bigonOrientation ![0, 1] →ₗ[k]
      space k (PointedSkel k A) loopSphere loopOrientation ![0, 1] :=
  eraseVertexNet k bigonSphere_isVertexErasure_loopSphere (o := bigonOrientation)
    (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1]) (by decide) (by decide)

variable {k A}

/-- The first sides of the faces of the map with two vertices and two edges. -/
theorem bigon_base : ∀ f, bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) f) = f := by decide

/-- The first sides of the faces of the loop on the sphere. -/
theorem loop_base : ∀ f, loopSphere.face ((![0, 1] : Fin 2 → Fin 2) f) = f := by decide

/-- Filling in the second point sends the labelling `(g₀, g₁)` of the two edges to the labelling
of the loop by `g₀ * g₁`, with the same product of scalars. -/
theorem pointedCoeff_fillBigon_mk (X : Fin 2 → PointedSkel k A)
    (ψ : ∀ f : Fin 2, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord bigonSphere bigonOrientation ![0, 1] X f) :
    pointedCoeff k loopSphere loopOrientation ![0, 1] loop_base
        (fillBigon k A (mk k bigonSphere bigonOrientation ![0, 1] X ψ)) =
      Finsupp.single (fun _ => (X 0).as * (X 1).as) ((ψ 0).1 * (ψ 1).1) := by
  rw [fillBigon, pointedCoeff_eraseVertexNet trivialPivotal_val, Fin.prod_univ_two]
  congr 1
  funext e
  have he : e = loopSphere.edge 0 := Subsingleton.elim _ _
  have h0 : loopOrientation.1 0 = true := by decide
  rw [he, posDart_edge_of_pos loopSphere loopOrientation h0,
    if_pos (Or.inl (by decide)), signed_as, signed_as,
    show bigonOrientation.1 ((![0, 1] : Fin 2 → Fin 4) 0) = true by decide,
    show bigonOrientation.1 ((bigonSphere.rot⁻¹ * bigonSphere.flip)
      ((![0, 1] : Fin 2 → Fin 4) 0)) = true by decide,
    show bigonSphere.edge ((![0, 1] : Fin 2 → Fin 4) 0) = 0 by decide,
    show bigonSphere.edge ((bigonSphere.rot⁻¹ * bigonSphere.flip)
      ((![0, 1] : Fin 2 → Fin 4) 0)) = 1 by decide]
  rfl

/-- When the two edges at the erased vertex have opposite directions along the new edge, and the
vertices start at other sides, the loop gets the label of the first edge times the inverse of the
label of the second. -/
theorem pointedCoeff_eraseVertexNet_parallel (X : Fin 2 → PointedSkel k A)
    (ψ : ∀ f : Fin 2, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord bigonSphere parallelOrientation ![3, 2] X f) :
    pointedCoeff k loopSphere loopOrientation ![0, 1] loop_base
        (eraseVertexNet k bigonSphere_isVertexErasure_loopSphere (o := parallelOrientation)
          (base := ![3, 2]) (by decide) loop_base
          (mk k bigonSphere parallelOrientation ![3, 2] X ψ)) =
      Finsupp.single (fun _ => (X 0).as * (X 1).as⁻¹) ((ψ 0).1 * (ψ 1).1) := by
  rw [pointedCoeff_eraseVertexNet trivialPivotal_val, Fin.prod_univ_two]
  congr 1
  funext e
  have he : e = loopSphere.edge 0 := Subsingleton.elim _ _
  have h0 : loopOrientation.1 0 = true := by decide
  rw [he, posDart_edge_of_pos loopSphere loopOrientation h0,
    if_pos (Or.inl (by decide)), signed_as, signed_as,
    show parallelOrientation.1 ((![0, 1] : Fin 2 → Fin 4) 0) = true by decide,
    show parallelOrientation.1 ((bigonSphere.rot⁻¹ * bigonSphere.flip)
      ((![0, 1] : Fin 2 → Fin 4) 0)) = false by decide,
    show bigonSphere.edge ((![0, 1] : Fin 2 → Fin 4) 0) = 0 by decide,
    show bigonSphere.edge ((bigonSphere.rot⁻¹ * bigonSphere.flip)
      ((![0, 1] : Fin 2 → Fin 4) 0)) = 1 by decide]
  rfl

/-- For the loop of the other direction the label is the inverse one. -/
theorem pointedCoeff_eraseVertexNet_parallel_back (X : Fin 2 → PointedSkel k A)
    (ψ : ∀ f : Fin 2, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord bigonSphere parallelOrientation ![3, 2] X f) :
    pointedCoeff k loopSphere loopOrientationBack ![0, 1] loop_base
        (eraseVertexNet k bigonSphere_isVertexErasure_loopSphere (o := parallelOrientation)
          (base := ![3, 2]) (by decide) loop_base
          (mk k bigonSphere parallelOrientation ![3, 2] X ψ)) =
      Finsupp.single (fun _ => (X 1).as * (X 0).as⁻¹) ((ψ 0).1 * (ψ 1).1) := by
  rw [pointedCoeff_eraseVertexNet trivialPivotal_val, Fin.prod_univ_two]
  congr 1
  funext e
  have he : e = loopSphere.edge 1 := Subsingleton.elim _ _
  have h1 : loopOrientationBack.1 1 = true := by decide
  rw [he, posDart_edge_of_pos loopSphere loopOrientationBack h1,
    if_pos (Or.inr (by decide)), signed_as, signed_as,
    show parallelOrientation.1 ((![0, 1] : Fin 2 → Fin 4) 1) = true by decide,
    show parallelOrientation.1 ((bigonSphere.rot⁻¹ * bigonSphere.flip)
      ((![0, 1] : Fin 2 → Fin 4) 1)) = false by decide,
    show bigonSphere.edge ((![0, 1] : Fin 2 → Fin 4) 1) = 1 by decide,
    show bigonSphere.edge ((bigonSphere.rot⁻¹ * bigonSphere.flip)
      ((![0, 1] : Fin 2 → Fin 4) 1)) = 0 by decide]
  rfl

/-- Every face of the loop on the sphere has one side. -/
theorem walk_loopSphere (x : Fin 2) : walk loopSphere x = [x] := by
  have h : (loopSphere.rot⁻¹ * loopSphere.flip) x = x := by
    revert x
    decide
  have h1 : Function.minimalPeriod (⇑(loopSphere.rot⁻¹ * loopSphere.flip)) x = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 h
  rw [walk, h1]
  rfl

/-- Every face of the map with two vertices and two edges has two sides. -/
theorem walk_bigonSphere (x : Fin 4) :
    walk bigonSphere x = [x, (bigonSphere.rot⁻¹ * bigonSphere.flip) x] := by
  have h1 : Function.minimalPeriod (⇑(bigonSphere.rot⁻¹ * bigonSphere.flip)) x = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine Function.minimalPeriod_eq_prime ?_ ?_
    · revert x
      decide
    · revert x
      decide
  rw [walk, h1]
  rfl

/-- The labelling `(g, g⁻¹)` of the two edges: the loop labelled `g` around the annulus. -/
def annulusLoop (g : A) : Fin 2 → PointedSkel k A :=
  ![⟨g⟩, ⟨g⁻¹⟩]

/-- The product of the labels around each face of the loop labelled `g` is `1`. -/
theorem boundaryWord_annulusLoop_as (g : A) (f : Fin 2) :
    (boundaryWord bigonSphere bigonOrientation ![0, 1] (annulusLoop (k := k) g) f).as = 1 := by
  have e0 : bigonSphere.edge 0 = 0 := by decide
  have e1 : bigonSphere.edge 1 = 1 := by decide
  have e2 : bigonSphere.edge 2 = 0 := by decide
  have e3 : bigonSphere.edge 3 = 1 := by decide
  have o0 : bigonOrientation.1 0 = true := by decide
  have o1 : bigonOrientation.1 1 = false := by decide
  have o2 : bigonOrientation.1 2 = false := by decide
  have o3 : bigonOrientation.1 3 = true := by decide
  have s0 : (Equiv.symm bigonSphere.rot) (bigonSphere.flip 0) = 3 := by decide
  have s1 : (Equiv.symm bigonSphere.rot) (bigonSphere.flip 1) = 2 := by decide
  rw [boundaryWord, walk_bigonSphere, listObj_as]
  fin_cases f
  · simp [signed_as, s0, e0, e3, o0, o3, annulusLoop]
  · simp [signed_as, s1, e1, e2, o1, o2, annulusLoop]

/-- The class of the loop labelled `g` around the annulus, with scalars `1` at the two faces. -/
noncomputable def annulusClass (g : A) :
    space k (PointedSkel k A) bigonSphere bigonOrientation ![0, 1] :=
  mk k bigonSphere bigonOrientation ![0, 1] (annulusLoop g)
    (unitVertex bigonSphere bigonOrientation ![0, 1] (annulusLoop g))

/-- The coefficients of the class of the loop labelled `g`. -/
theorem pointedCoeff_annulusClass (g : A) :
    pointedCoeff k bigonSphere bigonOrientation ![0, 1] bigon_base (annulusClass g) =
      Finsupp.single (fun e => (annulusLoop (k := k) g e).as) 1 := by
  rw [annulusClass, pointedCoeff_mk, Fin.prod_univ_two,
    unitVertex_val (boundaryWord_annulusLoop_as g 0),
    unitVertex_val (boundaryWord_annulusLoop_as g 1), mul_one]

/-- The classes of the loops around the annulus with different labels are different: the
string-net space of the annulus sees the label of the loop. -/
theorem annulusClass_injective : Function.Injective (annulusClass (k := k) (A := A)) := by
  intro g g' h
  have h1 := congrArg (pointedCoeff k bigonSphere bigonOrientation ![0, 1] bigon_base) h
  rw [pointedCoeff_annulusClass, pointedCoeff_annulusClass] at h1
  have h2 := congrFun (Finsupp.single_left_injective one_ne_zero h1) 0
  exact h2

/-- In the disc the loop is contracted: filling in the second point sends the class of the loop
labelled `g` to the class of the empty graph, whatever `g` is. -/
theorem fillBigon_annulusClass (g : A) :
    fillBigon k A (annulusClass g) = fillBigon k A (annulusClass 1) := by
  apply pointedCoeff_injective loop_base
  rw [annulusClass, annulusClass, pointedCoeff_fillBigon_mk, pointedCoeff_fillBigon_mk,
    unitVertex_val (boundaryWord_annulusLoop_as g 0),
    unitVertex_val (boundaryWord_annulusLoop_as g 1),
    unitVertex_val (boundaryWord_annulusLoop_as 1 0),
    unitVertex_val (boundaryWord_annulusLoop_as 1 1)]
  congr 1
  funext _
  simp [annulusLoop]

/-- Filling in a point is not injective when the group is not trivial: the loop around the
point and the empty graph have different classes in the annulus and the same class in the
disc. -/
theorem not_injective_fillBigon {g : A} (hg : g ≠ 1) :
    ¬ Function.Injective (fillBigon k A) := fun h =>
  hg (annulusClass_injective (h (fillBigon_annulusClass g)))

/-- The class of the empty graph in the disc is not zero, and it is the image of the class of
the empty graph in the annulus. -/
theorem fillBigon_annulusClass_ne_zero (g : A) : fillBigon k A (annulusClass g) ≠ 0 := by
  intro h0
  have h1 := congrArg (pointedCoeff k loopSphere loopOrientation ![0, 1] loop_base) h0
  rw [annulusClass, pointedCoeff_fillBigon_mk, map_zero, Finsupp.single_eq_zero,
    unitVertex_val (boundaryWord_annulusLoop_as g 0),
    unitVertex_val (boundaryWord_annulusLoop_as g 1)] at h1
  exact one_ne_zero ((one_mul (1 : k)).symm.trans h1)

/-- Filling in a point is surjective: every class of the disc is a multiple of the class of the
empty graph, which comes from the annulus. -/
theorem fillBigon_surjective : Function.Surjective (fillBigon k A) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← span_range_mk (k := k) (M := loopSphere) (o := loopOrientation) (base := ![0, 1]),
    Submodule.span_le]
  rintro _ ⟨G, rfl⟩
  refine ⟨((G.2 0).1 * (G.2 1).1) • annulusClass 1, pointedCoeff_injective loop_base ?_⟩
  rw [map_smul, map_smul, annulusClass, pointedCoeff_fillBigon_mk, pointedCoeff_mk,
    Fin.prod_univ_two, unitVertex_val (boundaryWord_annulusLoop_as 1 0),
    unitVertex_val (boundaryWord_annulusLoop_as 1 1), Finsupp.smul_single, smul_eq_mul]
  by_cases hX : (G.1 0).as = 1
  · congr 1
    · funext e
      rw [Subsingleton.elim e 0, hX]
      simp [annulusLoop]
    · ring
  · have h0 : (G.2 0).1 = 0 := by
      refine PointedSkel.val_eq_zero (G.2 0) ?_
      have he : loopSphere.edge ((![0, 1] : Fin 2 → Fin 2) 0) = 0 := by decide
      have hb : loopOrientation.1 ((![0, 1] : Fin 2 → Fin 2) 0) = true := by decide
      rw [boundaryWord, walk_loopSphere, listObj_as]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, signed_as,
        he, hb, if_true, PointedSkel.tensorUnit_as]
      exact fun h => hX h.symm
    rw [h0, zero_mul, zero_mul, Finsupp.single_zero, Finsupp.single_zero]

end Bigon

end VertexNetSanity

end StringNet
