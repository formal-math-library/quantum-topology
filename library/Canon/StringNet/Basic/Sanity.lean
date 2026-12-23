import Canon.StringNet.Basic
import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.PointedSkel
import Canon.Lemmas.StringNet.SpaceIndependent
import Canon.Lemmas.StringNet.VecGFlat
import Canon.Lemmas.CombinatorialMap.SmallMaps
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.TensorCat.TracePairing
import Canon.StringNet.Loop
import Canon.Lemmas.StringNet.VecGWeights
import Canon.TensorCat.SphericalFusion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests for the string-net space of a cell decomposition

* For any category: the class of a coloured graph is linear in the colour of each vertex, a
  family of morphisms on the strands may be moved from the vertices at one end of the strands to
  the vertices at the other end, the classes of the coloured graphs span the space, and a
  function on coloured graphs with these properties is a linear map on the space in exactly one
  way. The string-net space of the empty surface is one-dimensional.
* Theorem 3.4 (1) and (3) of the source: isomorphic colourings of the dual graph have the same
  class, and the class is additive in the colour of a strand: if the identity of the colour
  splits as a sum of morphisms through other colours, the graph is the sum of the graphs with
  these colours.
* The natural map to the string-net space of the closed surface is surjective.
* For a pivotal category the two auxiliary choices are harmless: the string-net spaces for two
  orientations of the edges are isomorphic, by the isomorphism that puts the dual colour on the
  strands across the edges whose orientation changes, and the spaces for two choices of the
  first sides of the faces are isomorphic, by the isomorphism that turns the colour of every
  vertex around the vertex.
* For the pointed category `TensorCat.PointedSkel k A` of a group `A`, whose objects are the
  elements of `A` and whose morphisms are scalars, a coloured graph is a labelling of the edges
  by elements of `A` with a scalar in every face, which vanishes unless the product of the
  labels around the face is `1`.
  On the sphere with one vertex and one edge the complement of the vertex is a disc: the class
  of a coloured graph is the product of its scalars, its evaluation, times the class of the
  empty graph, and the string-net space is one-dimensional.
  On the sphere with the theta graph the complement of the two vertices is an annulus: a
  coloured graph with a non-zero class has the same label on its three edges, and the
  string-net space has one basis vector for every element of the group, the loop around the
  annulus coloured by that element.
  On the torus with the theta graph the single face lies on both sides of every edge, and the
  complement of the two vertices is a torus without two points: a coloured graph with a non-zero
  class has labels `x₀`, `x₁`, `x₂` on the three edges for which `x₀ x₂⁻¹` and `x₁ x₂⁻¹`
  commute, and the string-net space has one basis vector for every such labelling, `|A|³` of
  them for a commutative group.
* For spherical fusion categories over an algebraically closed field, the categories of the
  source: the string-net space is isomorphic to the state space of the decomposition, by an
  isomorphism that carries the state sum of the cylinder to the product of the operators of the
  vertices (Lemmas 5.3 and 5.4), and that of the disc is one-dimensional. The graded vector
  spaces of a finite group `G` twisted by a
  3-cocycle are such a category: the string-net space of any cell decomposition without its
  vertices has one basis vector for every labelling of the edges by elements of `G` whose product
  around every face is `1`, so `|G|` for the annulus and, for the symmetric group on three
  letters, `18` for the torus without one point.
-/

namespace StringNet

namespace BasicSanity

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB Autonomous

universe w v u t

/-! ### Any category -/

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}

/-- The class of a coloured graph is additive in the colour of each vertex. -/
theorem mk_update_add [DecidableEq F] (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F)
    (a b : 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base X (Function.update ψ f (a + b)) =
      mk k M o base X (Function.update ψ f a) + mk k M o base X (Function.update ψ f b) :=
  mk_add f (fun f' hf' => by simp [Function.update_of_ne hf']) (by simp)

/-- The class of a coloured graph is homogeneous in the colour of each vertex. -/
theorem mk_update_smul [DecidableEq F] (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F) (c : k)
    (a : 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base X (Function.update ψ f (c • a)) = c • mk k M o base X (Function.update ψ f a) :=
  mk_smul f c (fun f' hf' => by simp [Function.update_of_ne hf']) (by simp)

/-- The class of a coloured graph with a zero vertex is zero. -/
theorem mk_eq_zero_of_vertex_eq_zero {X : E → C}
    {ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f} (f : F) (hf : ψ f = 0) :
    mk k M o base X ψ = 0 :=
  mk_eq_zero f hf

/-- A vertex may be moved through an edge: morphisms `g e : X e ⟶ Y e` on the strands, absorbed
in the vertices at one end of the strands, give the same class as when they are absorbed in the
vertices at the other end. -/
theorem mk_comp_toSource_eq_mk_comp_toTarget {X Y : E → C} (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d))) (walk M (base f))) :
    mk k M o base X (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
      mk k M o base Y (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) :=
  mk_slide g ψ

/-- The classes of the coloured graphs span the string-net space. -/
theorem span_range_mk_eq_top :
    Submodule.span k (Set.range fun G : Graph C M o base => mk k M o base G.1 G.2) = ⊤ :=
  span_range_mk

/-- The universal property of the string-net space: a function on coloured graphs that is
additive and homogeneous in the colour of each vertex and does not change when a vertex is
moved through an edge is the restriction of exactly one linear map on the string-net space. -/
theorem existsUnique_linearMap_apply_mk {W : Type*} [AddCommGroup W] [Module k W]
    (φ : ∀ X : E → C, (∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) → W)
    (hadd : ∀ (X : E → C) (ψ ψ₁ ψ₂ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F),
      (∀ f', f' ≠ f → ψ₁ f' = ψ f' ∧ ψ₂ f' = ψ f') → ψ f = ψ₁ f + ψ₂ f →
      φ X ψ = φ X ψ₁ + φ X ψ₂)
    (hsmul : ∀ (X : E → C) (ψ ψ₁ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F) (c : k),
      (∀ f', f' ≠ f → ψ₁ f' = ψ f') → ψ f = c • ψ₁ f → φ X ψ = c • φ X ψ₁)
    (hslide : ∀ (X Y : E → C) (g : ∀ e, X e ⟶ Y e)
      (ψ : ∀ f : F, 𝟙_ C ⟶
        listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d))) (walk M (base f))),
      φ X (fun f => ψ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) =
        φ Y (fun f => ψ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _)) :
    ∃! L : space k C M o base →ₗ[k] W, ∀ X ψ, L (mk k M o base X ψ) = φ X ψ :=
  ⟨lift φ hadd hsmul hslide, fun X ψ => lift_mk φ hadd hsmul hslide X ψ,
    fun L hL => hom_ext fun X ψ => by rw [hL, lift_mk]⟩

/-- The string-net space of the empty surface is one-dimensional: the only coloured graph is
the empty graph, and its class is not zero. -/
theorem finrank_space_of_isEmpty [IsEmpty D] : Module.finrank k (space k C M o base) = 1 := by
  have hE : IsEmpty E := ⟨fun e => (M.edge_surjective e).elim fun d _ => isEmptyElim d⟩
  have hF : IsEmpty F := ⟨fun f => (M.face_surjective f).elim fun d _ => isEmptyElim d⟩
  have hG : ∀ G G' : Graph C M o base, G = G' := by
    rintro ⟨X, ψ⟩ ⟨X', ψ'⟩
    obtain rfl : X = X' := funext fun e => isEmptyElim e
    obtain rfl : ψ = ψ' := funext fun f => isEmptyElim f
    rfl
  let G₀ : Graph C M o base := ⟨fun e => isEmptyElim e, fun f => isEmptyElim f⟩
  let L : space k C M o base →ₗ[k] k := lift (fun _ _ => (1 : k))
    (fun _ _ _ _ f => isEmptyElim f) (fun _ _ _ f => isEmptyElim f) (fun _ _ _ _ => rfl)
  rw [finrank_eq_one_iff']
  refine ⟨mk k M o base G₀.1 G₀.2, fun h0 => ?_,
    exists_smul_eq_of_forall_mk fun G => ⟨1, by rw [one_smul, hG G G₀]⟩⟩
  have h1 := congrArg L h0
  rw [lift_mk, map_zero] at h1
  exact one_ne_zero h1

/-- Morphisms `p : X ⟶ Y` and `q : Y ⟶ X` on a signed strand: `p` when the strand is directed
with the edge, the dual of `q` when it is directed against it. -/
def carried : ∀ (b : Bool) {X Y : C} (_ : X ⟶ Y) (_ : Y ⟶ X), signed b X ⟶ signed b Y
  | true, _, _, p, _ => p
  | false, _, _, _, q => qᘁ

omit [Preadditive C] [Linear k C] [PivotalCategoryB C] in
/-- Morphisms on a signed strand are the action on the two ends of the strand of the slide
relation. -/
theorem signedToMixed_comp_mixedMap_comp_toSource (b : Bool) {X Y : C} (p : X ⟶ Y) (q : Y ⟶ X) :
    signedToMixed b X ≫ mixedMap b p q ≫ toSource b (𝟙 Y) = carried b p q := by
  cases b
  · change 𝟙 (Xᘁ) ≫ qᘁ ≫ (𝟙 Y)ᘁ = qᘁ
    rw [rightAdjointMate_id, Category.comp_id, Category.id_comp]
  · change 𝟙 X ≫ p ≫ 𝟙 Y = p
    rw [Category.comp_id, Category.id_comp]

/-- Theorem 3.4 (1) of the source: isomorphic colourings of the dual graph have the same class.
The isomorphisms act on a strand against its direction by the dual of the inverse. -/
theorem mk_eq_mk_of_iso {X Y : E → C} (e : ∀ x, X x ≅ Y x)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base X ψ = mk k M o base Y fun f => ψ f ≫
      listMap (fun d => carried (o.1 d) (e (M.edge d)).hom (e (M.edge d)).inv)
        (walk M (base f)) := by
  refine (mk_comp_signedHom o base e ψ).trans (congrArg _ (funext fun f => ?_))
  congr 2
  funext d
  generalize o.1 d = b
  cases b <;> rfl

/-- The slide relation for pure tensors of vertex colours: a family of morphisms on the strands
may act on the tensor from either end before the class is taken. -/
theorem graphClass_mixedSpaceMap_slide {X Y : E → C} (p : ∀ x, X x ⟶ Y x)
    (ω : MixedSpace k M o base Y X) :
    graphClass k M o base Y (mixedSpaceMap k M o base (fun x => 𝟙 (Y x)) p ω) =
      graphClass k M o base X (mixedSpaceMap k M o base p (fun x => 𝟙 (X x)) ω) := by
  suffices h : graphClass k M o base Y ∘ₗ mixedSpaceMap k M o base (fun x => 𝟙 (Y x)) p =
      graphClass k M o base X ∘ₗ mixedSpaceMap k M o base p (fun x => 𝟙 (X x)) from
    LinearMap.congr_fun h ω
  refine PiTensorProduct.ext (MultilinearMap.ext fun φ => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, mixedSpaceMap_tprod,
    graphClass_tprod]
  refine Eq.trans ?_ ((mk_slide p φ).symm.trans ?_)
  · congr 1
    funext f
    rw [Category.assoc, ← listMap_comp]
    congr 2
    funext d
    exact mixedMap_comp_toSource' (o.1 d) (p (M.edge d))
  · congr 1
    funext f
    rw [Category.assoc, ← listMap_comp]
    congr 2
    funext d
    exact (mixedMap_comp_toSource (o.1 d) (p (M.edge d))).symm

open scoped Classical in
/-- Theorem 3.4 (3) of the source, linearity in the colours of the edges: if the morphisms
`p i x ≫ q i x` through colours `Y i x` are the identity of `X x` for every edge `x` other than
`e₀` and add up to the identity of `X e₀`, the class of a graph coloured by `X` is the sum of
the classes of the graphs coloured by `Y i`. -/
theorem mk_eq_sum_of_split [MonoidalPreadditive C] [MonoidalLinear k C] {ι : Type*} [Fintype ι]
    (hbase : ∀ f, M.face (base f) = f) (e₀ : E) {X : E → C} {Y : ι → E → C}
    (p : ∀ i x, X x ⟶ Y i x) (q : ∀ i x, Y i x ⟶ X x)
    (hne : ∀ i x, x ≠ e₀ → p i x ≫ q i x = 𝟙 (X x)) (hsum : ∑ i, p i e₀ ≫ q i e₀ = 𝟙 (X e₀))
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base X ψ = ∑ i, mk k M o base (Y i) fun f => ψ f ≫
      listMap (fun d => carried (o.1 d) (p i (M.edge d)) (q i (M.edge d))) (walk M (base f)) := by
  set Ψ : MixedSpace k M o base X X := PiTensorProduct.tprod k fun f =>
    ψ f ≫ listMap (fun d => signedToMixed (o.1 d) (X (M.edge d))) (walk M (base f)) with hΨ
  have hterm : ∀ i, (mk k M o base (Y i) fun f => ψ f ≫
      listMap (fun d => carried (o.1 d) (p i (M.edge d)) (q i (M.edge d))) (walk M (base f))) =
      graphClass k M o base X (mixedSpaceMap k M o base
        (Function.update (fun x => 𝟙 (X x)) e₀ (p i e₀ ≫ q i e₀)) (fun x => 𝟙 (X x)) Ψ) := by
    intro i
    have hg : Function.update (fun x => 𝟙 (X x)) e₀ (p i e₀ ≫ q i e₀) =
        fun x => p i x ≫ q i x := by
      funext x
      by_cases hx : x = e₀
      · subst hx
        rw [Function.update_self]
      · rw [Function.update_of_ne hx, hne i x hx]
    rw [hg]
    have h := graphClass_mixedSpaceMap_slide (k := k) (p i)
      (mixedSpaceMap k M o base (q i) (fun x => 𝟙 (X x)) Ψ)
    simp only [← LinearMap.comp_apply, mixedSpaceMap_comp, Category.comp_id,
      Category.id_comp] at h
    simp only [LinearMap.comp_apply] at h
    rw [← h, hΨ, mixedSpaceMap_tprod, graphClass_tprod]
    congr 1
    funext f
    simp only [Category.assoc, ← listMap_comp]
    congr 2
    funext d
    exact (signedToMixed_comp_mixedMap_comp_toSource _ _ _).symm
  let A : (X e₀ ⟶ X e₀) →+ (MixedSpace k M o base X X →ₗ[k] MixedSpace k M o base X X) :=
    AddMonoidHom.mk' (fun a => mixedSpaceMap k M o base
      (Function.update (fun x => 𝟙 (X x)) e₀ a) (fun x => 𝟙 (X x))) fun a b =>
      mixedSpaceMap_add_left k M o base hbase _ e₀
        (fun x hx => by simp [Function.update_of_ne hx]) (by simp)
  have hA : ∑ i, A (p i e₀ ≫ q i e₀) = LinearMap.id := by
    rw [← map_sum, hsum]
    change mixedSpaceMap k M o base (Function.update (fun x => 𝟙 (X x)) e₀ (𝟙 (X e₀))) _ = _
    rw [Function.update_eq_self, mixedSpaceMap_id]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← map_sum, mk_eq_graphClass, ← hΨ]
  have h := LinearMap.congr_fun hA Ψ
  rw [LinearMap.sum_apply] at h
  exact congrArg _ h.symm

/-- The natural map to the string-net space of the closed surface, which fills in the vertices,
is surjective. -/
theorem surjective_toClosed : Function.Surjective (toClosed k C M o base) :=
  Submodule.mkQ_surjective _

end General

/-! ### The choices of the orientation and of the first sides -/

section Choices

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  {base base' : F → D}

/-- The choice of the orientation of the edges is harmless: for a pivotal category the
string-net spaces for two orientations are isomorphic, by an isomorphism that sends the class
of a coloured graph to the class of the graph with the dual colours on the strands across the
edges on which the orientations differ, and the same colours of the vertices. -/
theorem exists_linearEquiv_space_reorient (base : F → D) :
    ∃ e : space k C M o base ≃ₗ[k] space k C M o' base,
      ∀ (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f),
        e (mk k M o base X ψ) = mk k M o' base (reverseColour M o o' X) fun f =>
          ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)) :=
  ⟨reorient k M o o' base, reorient_mk k M o o' base⟩

/-- The choice of the first sides of the faces is harmless: for a pivotal category the
string-net spaces for two choices of a first side of every face are isomorphic, by an
isomorphism that sends the class of a coloured graph to the class of the graph with the same
colours of the strands and the colour of every vertex turned around the vertex, from the one
first side to the other. -/
theorem exists_linearEquiv_space_rebase (h : ∀ f, M.face (base f) = M.face (base' f)) :
    ∃ e : space k C M o base ≃ₗ[k] space k C M o base',
      ∀ (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f),
        e (mk k M o base X ψ) = mk k M o base' X fun f => turnWalk M (leg M o X) (h f) (ψ f) :=
  ⟨rebase k o h, rebase_mk k o h⟩

/-- The string-net spaces of a cell decomposition for any two orientations of the edges and any
two choices of a side of every face are isomorphic. -/
theorem nonempty_linearEquiv_space (hbase : ∀ f, M.face (base f) = f)
    (hbase' : ∀ f, M.face (base' f) = f) :
    Nonempty (space k C M o base ≃ₗ[k] space k C M o' base') :=
  nonempty_space_linearEquiv k o o' hbase hbase'

end Choices

/-! ### The pointed category of a group: the disc -/

section LoopSphere

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {o : Orientation loopSphere} {base : Fin 2 → Fin 2}

/-- On the sphere with one vertex and one edge, every face has one side. -/
theorem walk_loopSphere (d : Fin 2) : walk loopSphere d = [d] := by
  have h : (loopSphere.rot⁻¹ * loopSphere.flip) d = d := by
    revert d
    decide
  have h1 : Function.minimalPeriod (⇑(loopSphere.rot⁻¹ * loopSphere.flip)) d = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 h
  rw [walk, h1]
  rfl

/-- On the sphere with one vertex, the first side of a face is its only side. -/
theorem base_loopSphere (hbase : ∀ f, loopSphere.face (base f) = f) (f : Fin 2) : base f = f := by
  have h : ∀ d : Fin 2, loopSphere.face d = d := by decide
  rw [← h (base f), hbase]

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The scalar of a vertex of a graph on the sphere with one vertex vanishes unless the edge is
labelled by the unit element. -/
theorem val_eq_zero_of_loopSphere (hbase : ∀ f, loopSphere.face (base f) = f)
    (X : Fin 1 → PointedSkel k A) (ψ : 𝟙_ (PointedSkel k A) ⟶ boundaryWord loopSphere o base X 0)
    (hX : (X 0).as ≠ 1) : ψ.1 = 0 := by
  refine PointedSkel.val_eq_zero ψ ?_
  have h0 : loopSphere.edge 0 = 0 := by decide
  rw [boundaryWord, base_loopSphere hbase, walk_loopSphere, listObj_as]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, signed_as, h0,
    PointedSkel.tensorUnit_as]
  split_ifs
  · exact fun h => hX h.symm
  · exact fun h => hX (inv_eq_one.1 h.symm)

/-- The coloured graph on the sphere with one vertex whose edge is coloured by the unit object
and whose vertices are coloured by the scalar `1`. -/
noncomputable def unitGraph (o : Orientation loopSphere) (base : Fin 2 → Fin 2) :
    Graph (PointedSkel k A) loopSphere o base :=
  ⟨fun _ => 𝟙_ (PointedSkel k A), unitVertex loopSphere o base _⟩

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The vertices of the unit graph have scalar `1`. -/
theorem unitGraph_snd_val (hbase : ∀ f, loopSphere.face (base f) = f) (f : Fin 2) :
    ((unitGraph (k := k) (A := A) o base).2 f).1 = 1 := by
  refine unitVertex_val ?_
  rw [boundaryWord, base_loopSphere hbase, walk_loopSphere, listObj_as]
  simp [signed_as]

/-- In the disc, the class of a coloured graph is the product of the scalars at its vertices,
the evaluation of the graph, times the class of the empty graph. -/
theorem mk_eq_smul_mk_unitGraph (hbase : ∀ f, loopSphere.face (base f) = f)
    (G : Graph (PointedSkel k A) loopSphere o base) :
    mk k loopSphere o base G.1 G.2 =
      (∏ f, (G.2 f).1) • mk k loopSphere o base (unitGraph (k := k) (A := A) o base).1
        (unitGraph o base).2 := by
  apply pointedCoeff_injective hbase
  rw [map_smul, pointedCoeff_mk, pointedCoeff_mk, Finsupp.smul_single, smul_eq_mul,
    Finset.prod_congr rfl fun f _ => unitGraph_snd_val hbase f, Finset.prod_const_one, mul_one]
  by_cases hX : (G.1 0).as = 1
  · congr 1
    funext e
    rw [Subsingleton.elim e 0, hX]
    rfl
  · rw [Finset.prod_eq_zero (Finset.mem_univ 0)
      (val_eq_zero_of_loopSphere hbase G.1 (G.2 0) hX), Finsupp.single_zero,
      Finsupp.single_zero]

/-- Example 3.3 of the source for the sphere with one vertex: the string-net space of the
complement of the vertex, a disc, is one-dimensional. -/
theorem finrank_space_loopSphere (hbase : ∀ f, loopSphere.face (base f) = f) :
    Module.finrank k (space k (PointedSkel k A) loopSphere o base) = 1 := by
  rw [finrank_eq_one_iff']
  exact ⟨mk k loopSphere o base (unitGraph o base).1 (unitGraph o base).2,
    mk_pointed_ne_zero hbase fun f => by rw [unitGraph_snd_val hbase]; exact one_ne_zero,
    exists_smul_eq_of_forall_mk fun G => ⟨_, (mk_eq_smul_mk_unitGraph hbase G).symm⟩⟩

end LoopSphere

/-! ### The pointed category of a group: the annulus -/

section ThetaSphere

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- The orientation of the theta graph on the sphere for which the darts at the vertex `0` are
positive: every edge is directed from the vertex `0` to the vertex `1`. -/
def thetaOrient : Orientation thetaSphere :=
  ⟨fun d => decide (d.val < 3), by decide⟩

/-- The first sides of the three faces of the theta graph: the darts at the vertex `0`. -/
def thetaBase : Fin 3 → Fin 6 :=
  ![0, 1, 2]

/-- The second sides of the three faces of the theta graph. -/
def thetaNext : Fin 3 → Fin 6 :=
  ![4, 5, 3]

/-- The first side of a face of the theta graph is a side of that face. -/
theorem thetaBase_face (f : Fin 3) : thetaSphere.face (thetaBase f) = f := by
  revert f
  decide

/-- Every face of the theta graph on the sphere has two sides. -/
theorem walk_thetaBase (f : Fin 3) :
    walk thetaSphere (thetaBase f) = [thetaBase f, thetaNext f] := by
  have h : Function.minimalPeriod (⇑(thetaSphere.rot⁻¹ * thetaSphere.flip)) (thetaBase f) = 2 :=
    CombinatorialMapB.minimalPeriod_eq_of_nodup_iterate (by norm_num) (by revert f; decide)
      (by revert f; decide)
  have key : ∀ f : Fin 3, List.iterate (⇑(thetaSphere.rot⁻¹ * thetaSphere.flip)) (thetaBase f) 2 =
      [thetaBase f, thetaNext f] := by decide
  change List.iterate _ _ (Function.minimalPeriod _ _) = _
  rw [h]
  exact key f

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The product of the labels around the face `f` of the theta graph: the label of the edge `f`
times the inverse of the label of the next edge. -/
theorem boundaryWord_theta_as (X : Fin 3 → PointedSkel k A) (f : Fin 3) :
    (boundaryWord thetaSphere thetaOrient thetaBase X f).as = (X f).as * (X (f + 1)).as⁻¹ := by
  have h1 : thetaSphere.edge (thetaBase f) = f := by revert f; decide
  have h2 : thetaSphere.edge (thetaNext f) = f + 1 := by revert f; decide
  have h3 : thetaOrient.1 (thetaBase f) = true := by revert f; decide
  have h4 : thetaOrient.1 (thetaNext f) = false := by revert f; decide
  rw [boundaryWord, walk_thetaBase, listObj_as]
  simp [signed_as, h1, h2, h3, h4]

variable (k) in
/-- The coloured graph on the theta graph with all edges coloured by the object `g` and all
vertices by the scalar `1`: a loop coloured `g` around the vertex `0`, cut into three strands. -/
noncomputable def thetaGraph (g : A) :
    Graph (PointedSkel k A) thetaSphere thetaOrient thetaBase :=
  ⟨fun _ => ⟨g⟩, unitVertex thetaSphere thetaOrient thetaBase _⟩

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The vertices of the graph with all edges coloured by `g` have scalar `1`. -/
theorem thetaGraph_snd_val (g : A) (f : Fin 3) : ((thetaGraph k g).2 f).1 = 1 := by
  refine unitVertex_val ?_
  rw [boundaryWord_theta_as]
  exact mul_inv_cancel g

/-- The class of a coloured graph on the theta graph is the product of the scalars at its
vertices times the class of the graph with all edges coloured by the label of the first edge:
the product of the scalars vanishes unless the three edges have the same label. -/
theorem mk_eq_smul_mk_thetaGraph (X : Fin 3 → PointedSkel k A)
    (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord thetaSphere thetaOrient thetaBase X f) :
    mk k thetaSphere thetaOrient thetaBase X ψ =
      (∏ f, (ψ f).1) • mk k thetaSphere thetaOrient thetaBase (thetaGraph k (X 0).as).1
        (thetaGraph k (X 0).as).2 := by
  apply pointedCoeff_injective thetaBase_face
  rw [map_smul, pointedCoeff_mk, pointedCoeff_mk, Finsupp.smul_single, smul_eq_mul,
    Finset.prod_congr rfl fun f _ => thetaGraph_snd_val (k := k) (X 0).as f,
    Finset.prod_const_one, mul_one]
  by_cases h0 : ∏ f, (ψ f).1 = 0
  · rw [h0, Finsupp.single_zero, Finsupp.single_zero]
  · congr 1
    have hflat : ∀ f : Fin 3, (X f).as * (X (f + 1)).as⁻¹ = 1 := by
      intro f
      by_contra hf
      refine h0 (Finset.prod_eq_zero (Finset.mem_univ f) (PointedSkel.val_eq_zero (ψ f) ?_))
      rw [boundaryWord_theta_as]
      exact fun h => hf h.symm
    have h01 := mul_inv_eq_one.1 (hflat 0)
    have h12 := mul_inv_eq_one.1 (hflat 1)
    funext e
    fin_cases e
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm

/-- The string-net space of the sphere without the two vertices of the theta graph, an annulus,
has one basis vector for every element of the group: the loop around the annulus coloured by
that element. -/
theorem finrank_space_thetaSphere [Fintype A] :
    Module.finrank k (space k (PointedSkel k A) thetaSphere thetaOrient thetaBase) =
      Fintype.card A := by
  classical
  let c : space k (PointedSkel k A) thetaSphere thetaOrient thetaBase →ₗ[k] (A →₀ k) :=
    Finsupp.lmapDomain k k (fun x : Fin 3 → A => x 0) ∘ₗ
      pointedCoeff k thetaSphere thetaOrient thetaBase thetaBase_face
  let s : (A →₀ k) →ₗ[k] space k (PointedSkel k A) thetaSphere thetaOrient thetaBase :=
    Finsupp.lift _ k A fun g =>
      mk k thetaSphere thetaOrient thetaBase (thetaGraph k g).1 (thetaGraph k g).2
  have hc : ∀ (X : Fin 3 → PointedSkel k A)
      (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord thetaSphere thetaOrient thetaBase X f),
      c (mk k thetaSphere thetaOrient thetaBase X ψ) = Finsupp.single (X 0).as (∏ f, (ψ f).1) := by
    intro X ψ
    simp [c]
  have h1 : s ∘ₗ c = LinearMap.id := by
    refine hom_ext fun X ψ => ?_
    rw [LinearMap.comp_apply, hc, LinearMap.id_apply, mk_eq_smul_mk_thetaGraph X ψ]
    simp [s]
  have h2 : c ∘ₗ s = LinearMap.id := by
    refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, s,
      Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    rw [hc, Finset.prod_congr rfl fun f _ => thetaGraph_snd_val g f, Finset.prod_const_one]
    rfl
  rw [(LinearEquiv.ofLinearMap c s h2 h1).finrank_eq, Module.finrank_finsupp_self]

/-- The theta graph cuts the sphere in three faces with two sides each, read counterclockwise from
the side at the vertex `0`; with these words at the vertices, the string-net space of the annulus
has one basis vector for every element of the group. -/
theorem walk_and_finrank_space_thetaSphere :
    (∀ f : Fin 3, walk thetaSphere (thetaBase f) = [thetaBase f, thetaNext f]) ∧
      ∀ {k : Type} [Field k] {A : Type} [Group A] [PivotalCategoryB (PointedSkel k A)]
        [Fintype A], Module.finrank k
          (space k (PointedSkel k A) thetaSphere thetaOrient thetaBase) = Fintype.card A :=
  ⟨walk_thetaBase, finrank_space_thetaSphere⟩

end ThetaSphere

/-! ### The pointed category of a group: the torus without two points -/

section ThetaTorus

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]

/-- The orientation of the theta graph on the torus for which the darts at the vertex `0` are
positive: every edge is directed from the vertex `0` to the vertex `1`. -/
def torusOrient : Orientation thetaTorus :=
  ⟨fun d => decide (d.val < 3), by decide⟩

/-- The first side of the face of the theta graph on the torus: the dart `0`. -/
def torusBase : Fin 1 → Fin 6 :=
  fun _ => 0

/-- The first side of the face of the theta graph on the torus is a side of that face. -/
theorem torusBase_face (f : Fin 1) : thetaTorus.face (torusBase f) = f := by
  revert f
  decide

/-- The face of the theta graph on the torus has six sides: it meets the darts `0`, `5`, `1`,
`3`, `2`, `4` in this order, so it lies on both sides of every edge. -/
theorem walk_torusBase (f : Fin 1) : walk thetaTorus (torusBase f) = [0, 5, 1, 3, 2, 4] := by
  have h : Function.minimalPeriod (⇑(thetaTorus.rot⁻¹ * thetaTorus.flip)) (torusBase f) = 6 :=
    CombinatorialMapB.minimalPeriod_eq_of_nodup_iterate (by norm_num) (by revert f; decide)
      (by revert f; decide)
  have key : ∀ f : Fin 1, List.iterate (⇑(thetaTorus.rot⁻¹ * thetaTorus.flip)) (torusBase f) 6 =
      [0, 5, 1, 3, 2, 4] := by decide
  change List.iterate _ _ (Function.minimalPeriod _ _) = _
  rw [h]
  exact key f

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The product of the labels around the face of the theta graph on the torus, for the labels
`x₀`, `x₁`, `x₂` of the three edges: the commutator of `x₀ x₂⁻¹` and `x₁ x₂⁻¹`. -/
theorem boundaryWord_torus_as (X : Fin 3 → PointedSkel k A) (f : Fin 1) :
    (boundaryWord thetaTorus torusOrient torusBase X f).as =
      (X 0).as * ((X 2).as⁻¹ * ((X 1).as * ((X 0).as⁻¹ * ((X 2).as * (X 1).as⁻¹)))) := by
  have h0 : thetaTorus.edge 0 = 0 := by decide
  have h1 : thetaTorus.edge 1 = 1 := by decide
  have h2 : thetaTorus.edge 2 = 2 := by decide
  have h3 : thetaTorus.edge 3 = 0 := by decide
  have h4 : thetaTorus.edge 4 = 1 := by decide
  have h5 : thetaTorus.edge 5 = 2 := by decide
  have o0 : torusOrient.1 0 = true := by decide
  have o1 : torusOrient.1 1 = true := by decide
  have o2 : torusOrient.1 2 = true := by decide
  have o3 : torusOrient.1 3 = false := by decide
  have o4 : torusOrient.1 4 = false := by decide
  have o5 : torusOrient.1 5 = false := by decide
  rw [boundaryWord, walk_torusBase, listObj_as]
  simp [signed_as, leg, h0, h1, h2, h3, h4, h5, o0, o1, o2, o3, o4, o5]

variable (k) in
/-- The coloured graph on the theta graph on the torus with the edges coloured by the objects
`x 0`, `x 1`, `x 2` and the vertex by the scalar `1`, which is `0` unless the product of the
labels around the face is `1`. -/
noncomputable def torusGraph (x : Fin 3 → A) :
    Graph (PointedSkel k A) thetaTorus torusOrient torusBase :=
  ⟨fun e => ⟨x e⟩, unitVertex thetaTorus torusOrient torusBase _⟩

omit [PivotalCategoryB (PointedSkel k A)] in
/-- The vertex of the graph with the edges coloured by `x` has scalar `1` when the product of
the labels around the face is `1`. -/
theorem torusGraph_snd_val {x : Fin 3 → A}
    (hx : x 0 * (x 2)⁻¹ * x 1 * (x 0)⁻¹ * x 2 * (x 1)⁻¹ = 1) (f : Fin 1) :
    ((torusGraph k x).2 f).1 = 1 := by
  refine unitVertex_val ?_
  rw [boundaryWord_torus_as]
  simpa [mul_assoc] using hx

/-- The string-net space of the torus without the two vertices of the theta graph has one basis
vector for every labelling `x` of the three edges by elements of the group with product `1`
around the face: the elements `x₀ x₂⁻¹` and `x₁ x₂⁻¹` commute. -/
theorem finrank_space_thetaTorus [Fintype A] [DecidableEq A] :
    Module.finrank k (space k (PointedSkel k A) thetaTorus torusOrient torusBase) =
      Fintype.card {x : Fin 3 → A // x 0 * (x 2)⁻¹ * x 1 * (x 0)⁻¹ * x 2 * (x 1)⁻¹ = 1} := by
  classical
  let P : (Fin 3 → A) → Prop := fun x => x 0 * (x 2)⁻¹ * x 1 * (x 0)⁻¹ * x 2 * (x 1)⁻¹ = 1
  let Φ : ((Fin 3 → A) →₀ k) →ₗ[k] (Subtype P →₀ k) :=
    Finsupp.lift _ k _ fun x => if h : P x then Finsupp.single ⟨x, h⟩ 1 else 0
  let c : space k (PointedSkel k A) thetaTorus torusOrient torusBase →ₗ[k] (Subtype P →₀ k) :=
    Φ ∘ₗ pointedCoeff k thetaTorus torusOrient torusBase torusBase_face
  let s : (Subtype P →₀ k) →ₗ[k] space k (PointedSkel k A) thetaTorus torusOrient torusBase :=
    Finsupp.lift _ k _ fun x =>
      mk k thetaTorus torusOrient torusBase (torusGraph k x.1).1 (torusGraph k x.1).2
  have hc : ∀ (X : Fin 3 → PointedSkel k A)
      (ψ : ∀ f, 𝟙_ (PointedSkel k A) ⟶ boundaryWord thetaTorus torusOrient torusBase X f),
      c (mk k thetaTorus torusOrient torusBase X ψ) =
        (∏ f, (ψ f).1) • if h : P fun e => (X e).as then
          Finsupp.single (⟨fun e => (X e).as, h⟩ : Subtype P) 1 else 0 := by
    intro X ψ
    simp [c, Φ]
  have h1 : s ∘ₗ c = LinearMap.id := by
    refine hom_ext fun X ψ => ?_
    rw [LinearMap.comp_apply, hc, LinearMap.id_apply, map_smul, mk_pointed_eq_smul X ψ]
    by_cases h : P fun e => (X e).as
    · rw [dif_pos h]
      simp [s, torusGraph]
    · have h0 : (ψ 0).1 = 0 := by
        refine PointedSkel.val_eq_zero (ψ 0) fun h' => h ?_
        rw [boundaryWord_torus_as] at h'
        simpa [P, mul_assoc] using h'.symm
      simp [h0]
  have h2 : c ∘ₗ s = LinearMap.id := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply, s,
      Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
    rw [hc, Finset.prod_congr rfl fun f _ => torusGraph_snd_val x.2 f, Finset.prod_const_one,
      one_smul]
    exact dif_pos x.2
  rw [(LinearEquiv.ofLinearMap c s h2 h1).finrank_eq, Module.finrank_finsupp_self]

/-- For a commutative group the string-net space of the torus without the two vertices of the
theta graph has one basis vector for every labelling of the three edges. -/
theorem finrank_space_thetaTorus_of_comm {A : Type u} [CommGroup A] [Fintype A]
    [PivotalCategoryB (PointedSkel k A)] :
    Module.finrank k (space k (PointedSkel k A) thetaTorus torusOrient torusBase) =
      Fintype.card A ^ 3 := by
  classical
  rw [finrank_space_thetaTorus, ← Fintype.card_pi_const A 3]
  refine Fintype.card_congr (Equiv.subtypeUnivEquiv fun x => ?_)
  calc x 0 * (x 2)⁻¹ * x 1 * (x 0)⁻¹ * x 2 * (x 1)⁻¹
      = x 0 * (x 0)⁻¹ * ((x 2)⁻¹ * x 2) * (x 1 * (x 1)⁻¹) := by ac_rfl
    _ = 1 := by simp

end ThetaTorus

/-! ### Spherical fusion categories, the categories of the source -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]

/-- Lemma 5.3 of the source: for a spherical fusion category the string-net space of the surface
without the vertices of a cell decomposition is isomorphic to the state space of the
decomposition, in which every strand carries a simple object. -/
theorem nonempty_linearEquiv_stateSpace {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D)
    (hbase : ∀ f, M.face (base f) = f) :
    Nonempty (stateSpace k C M o ⟨base, hbase⟩ ≃ₗ[k] space k C M o base) :=
  ⟨LinearEquiv.ofBijective _ (bijective_weightedDualGraphMap k (C := C) M o base hbase
    (fun _ => 1) fun _ => one_ne_zero)⟩

/-- Lemmas 5.3 and 5.4 of the source: with square roots `r` of the dimensions as weights, the
map from the state space to the string-net space of the surface without the vertices is
bijective and carries the state sum of the cylinder to the product of the operators of all the
vertices. -/
theorem bijective_and_comp_weightedCylinderSum [CharZero k] {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M) (base : F → D)
    (hbase : ∀ f, M.face (base f) = f) (r : SimpleClass C → k)
    (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (L : List V) (hL : L.Nodup)
    (hmem : ∀ p, p ∈ L) :
    Function.Bijective (weightedDualGraphMap k (C := C) M o base r) ∧
      weightedDualGraphMap k M o base r ∘ₗ weightedCylinderSum k M o base r =
        (L.map (plaquette k (C := C) M o base)).prod ∘ₗ weightedDualGraphMap k M o base r :=
  ⟨bijective_weightedDualGraphMap k M o base hbase r fun i h => by
      have h2 := hr i
      rw [h, zero_pow two_ne_zero] at h2
      exact scalarDim_ne_zero_of_simple k inferInstance i.out h2.symm,
    weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base hbase r
      hr L hL hmem⟩

/-- Example 3.3 of the source: for every spherical fusion category over an algebraically closed
field the string-net space of the disc, the sphere with one vertex and one edge without the
vertex, is one-dimensional. -/
theorem finrank_space_loopSphere_of_isSphericalFusion (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f) :
    Module.finrank k (space k C loopSphere o base) = 1 := by
  obtain rfl := orientation_loopSphere_eq o ho
  obtain rfl := base_loopSphere_eq base hbase
  obtain ⟨e⟩ := nonempty_linearEquiv_stateSpace k (C := C) loopSphere loopSphereOrientation id
    hbase
  rw [← e.finrank_eq]
  exact finrank_stateSpace_loopSphere k

end Fusion

section VecG

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

omit [IsAlgClosed k] in
/-- The graded vector spaces of a finite group, twisted by a 3-cocycle, form a spherical fusion
category with their pivotal structure: they are a category of the kind that the source uses. -/
theorem isSphericalFusion_vecG : IsSphericalFusion k (VecG k ω) :=
  { }

/-- For the graded vector spaces of a finite group `G`, twisted by a 3-cocycle, the string-net
space of the surface of a cell decomposition without its vertices has one basis vector for every
flat labelling: a labelling of the edges by elements of `G` whose product around every face,
inverted on the sides that are not positive, is `1`. -/
theorem finrank_space_vecG {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : F → D) (hbase : ∀ f, M.face (base f) = f) :
    Module.finrank k (space k (VecG k ω) M o base) =
      Nat.card {c : E → G // ∀ f, ((walk M (base f)).map fun d =>
        if o.1 d = true then c (M.edge d) else (c (M.edge d))⁻¹).prod = 1} := by
  have := isSphericalFusion_vecG ω
  obtain ⟨e⟩ := nonempty_linearEquiv_stateSpace k (C := VecG k ω) M o base hbase
  rw [← e.finrank_eq]
  exact StringNet.finrank_stateSpace_vecG ω M o base

/-- For graded vector spaces of `G` the string-net space of the sphere without two points, an
annulus, has one basis vector for every element of `G`: a strand is not pulled across a
puncture, so the space is not that of the closed sphere, which is one-dimensional. -/
theorem finrank_space_bigonSphere_vecG (o : Orientation bigonSphere) (ho0 : o.1 0 = true)
    (ho3 : o.1 3 = true) :
    Module.finrank k (space k (VecG k ω) bigonSphere o ![0, 1]) = Nat.card G := by
  have := isSphericalFusion_vecG ω
  obtain ⟨e⟩ := nonempty_linearEquiv_stateSpace k (C := VecG k ω) bigonSphere o ![0, 1]
    (by decide)
  rw [← e.finrank_eq]
  exact finrank_stateSpace_bigonSphere_vecG ω o ho0 ho3

/-- The torus glued from a square, without its vertex: the labellings of its two edges with
trivial commutator. For the symmetric group on three letters these are the 18 commuting pairs,
more than the 8 simple objects of the centre that the closed torus would give. -/
theorem finrank_space_oneSquareTorus_perm3 {k : Type u} [Field k] [IsAlgClosed k]
    (ω : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) :
    Module.finrank k (space k (VecG k ω) oneSquareTorus oneSquareTorusOrientation fun _ => 0) =
      18 := by
  rw [finrank_space_vecG ω oneSquareTorus oneSquareTorusOrientation (fun _ => 0) (by decide)]
  have h : ∀ c : Fin 2 → Equiv.Perm (Fin 3), ((walk oneSquareTorus 0).map fun d =>
      if oneSquareTorusOrientation.1 d = true then c (oneSquareTorus.edge d)
      else (c (oneSquareTorus.edge d))⁻¹).prod =
        c 0 * (c 1 * ((c 0)⁻¹ * ((c 1)⁻¹ * 1))) := by
    intro c
    rw [walk_oneSquareTorus]
    rfl
  simp only [h, forall_const]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

end VecG

end BasicSanity

end StringNet
