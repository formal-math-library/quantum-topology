import Canon.CombinatorialMap.Surface
import Canon.StringNet.Transition
import Canon.StringNet.VertexMove.Sanity
import Canon.StringNet.VertexNet.Sanity
import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.StringNet.BigonReverse
import Canon.Lemmas.StringNet.CylinderLoops
import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.ThetaBigonFlip
import Canon.Lemmas.StringNet.ThetaChain
import Canon.Lemmas.StringNet.Transition
import Canon.Lemmas.StringNet.TransitionChoices
import Canon.Lemmas.StringNet.TransitionCompose
import Canon.Lemmas.StringNet.TrigonSphere

/-!
# Tests for the state sum of the cylinder between two cell decompositions

Tests of `StringNet.IsTransition`, the sequences of elementary moves between two cell
decompositions of a surface with the state sum `f` of the cylinder cut along the sequence and
the relation `R` between the string nets dual to the two decompositions.

* Values: the empty sequence gives the state sum of the cylinder over the decomposition and
  equality of classes in the string-net space of the closed surface; a single move gives the
  state sum of the cylinder of the move and the graph on classes of the map of string nets of
  the move, or its converse; erasing a vertex and adding it again gives the composite of the two
  state sums and the relation that the images have one class.
* Properties: `f` absorbs the state sums of the cylinders over the first and over the last
  decomposition; `R` is total, onto, additive and homogeneous, determines the class of the
  related string net in the string-net space of the closed surface and depends on the two string
  nets through their classes alone; the two decompositions
  have the same Euler characteristic; and Lemma 5.2 of Kirillov: the maps `ρ`, `ρ'` to the
  string-net spaces of the closed surface correspond along `f` under the linear equivalence
  that `R` induces, and `R` is the whole graph of that equivalence.
* The cylinder: sequences of moves compose and can be undone, the state sums composing as
  cylinders glued along a decomposition; `f` is a bijection between the Turaev–Viro spaces of
  the two decompositions; `f` is determined by `R`, so the way in which the sequence cuts the
  cylinder plays no role (Balsam and Kirillov, Theorem 4.4); and a sequence from a
  decomposition to itself that fixes the string nets gives the cylinder over it, which the map
  to the string-net space carries to the product of the plaquette operators (Lemma 5.4).
* The auxiliary choices: moves lead from any orientation and first sides of a decomposition to
  any others, so the four moves apply to any choices of the two decompositions.
* Examples: erasing two of the three vertices of a circle on the sphere, one after the other;
  erasing an edge of the theta graph on the sphere and then a vertex.
* One decomposition with two choices of first sides or of orientations: on the sphere with two
  vertices and two edges, two moves change the first side of a face, and four moves turn an
  edge around.
* What fails: the zero map is not the state sum of a sequence of moves that starts at the
  sphere with one vertex and a loop, and no sequence of moves joins that sphere to two spheres.
-/

namespace StringNet

namespace TransitionSanity

universe w v u t

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB
open VertexMoveSanity (GlobalDimRoot)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : GlobalDimRoot k C)

/-! ### Values -/

section Values

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- The empty sequence of moves: the state sum of the cylinder over the decomposition, and
equality of classes in the string-net space of the closed surface. -/
theorem isTransition_cylinderStateSum :
    IsTransition k r Dg M o base M o base (cylinderStateSum k M o base r)
      fun a b => toClosed k C M o base.1 a = toClosed k C M o base.1 b :=
  .refl

/-- The move M1: the state sum of the cylinder that erases a vertex of valency two, and the
graph on classes of the map of string nets that fills in the erased vertex. -/
theorem isTransition_eraseVertexStateSum
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M o base M' o' base' (eraseVertexStateSum k h ho hb base'.2 r Dg)
      fun a c => toClosed k C M' o' base'.1 (eraseVertexNet k h base.2 base'.2 a) =
        toClosed k C M' o' base'.1 c :=
  StringNet.isTransition_eraseVertexStateSum h ho hb

/-- The inverse of the move M1: the state sum of the cylinder that adds a vertex on an edge,
and the converse of the graph on classes of the map of string nets that fills in the new
vertex. -/
theorem isTransition_addVertexStateSum
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M' o' base' M o base (addVertexStateSum k h ho hb base'.2 r Dg)
      fun a c => toClosed k C M' o' base'.1 a =
        toClosed k C M' o' base'.1 (eraseVertexNet k h base.2 base'.2 c) :=
  StringNet.isTransition_addVertexStateSum h ho hb

/-- The move M2: the state sum of the cylinder that erases an edge between two different
faces, and the graph on classes of the map of string nets of the move. -/
theorem isTransition_eraseEdgeStateSum
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = d) (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M o base M' o' base' (eraseEdgeStateSum k h ho hd hd' hb base'.2 r)
      fun a c => toClosed k C M' o' base'.1 (eraseEdgeNet k C h ho hd hd' hb base'.2 a) =
        toClosed k C M' o' base'.1 c :=
  StringNet.isTransition_eraseEdgeStateSum hd hd' h ho hb

/-- The inverse of the move M2: the state sum of the cylinder that adds an edge across a face,
and the converse of the graph on classes of the map of string nets of the move. -/
theorem isTransition_addEdgeStateSum
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = d) (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M' o' base' M o base (addEdgeStateSum k h ho hd hd' hb base'.2 r)
      fun a c => toClosed k C M' o' base'.1 a =
        toClosed k C M' o' base'.1 (eraseEdgeNet k C h ho hd hd' hb base'.2 c) :=
  StringNet.isTransition_addEdgeStateSum hd hd' h ho hb

/-- Two moves: erasing a vertex of valency two and adding it again gives the composite of the
two state sums, and relates two string nets when filling in the vertex gives string nets of one
class in the closed surface. -/
theorem isTransition_addVertexStateSum_comp_eraseVertexStateSum
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    IsTransition k r Dg M o base M o base
      (addVertexStateSum k h ho hb base'.2 r Dg ∘ₗ eraseVertexStateSum k h ho hb base'.2
          r Dg)
      fun a c => toClosed k C M' o' base'.1 (eraseVertexNet k h base.2 base'.2 a) =
        toClosed k C M' o' base'.1 (eraseVertexNet k h base.2 base'.2 c) :=
  .addVertex h ho hb (StringNet.isTransition_eraseVertexStateSum h ho hb)

end Values

/-! ### Properties -/

section Properties

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
  {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}

/-- The state sum of the cylinder between two decompositions absorbs the state sum of the
cylinder over the first one. -/
theorem comp_cylinderStateSum
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    f ∘ₗ cylinderStateSum k M o base r = f :=
  h.comp_cylinderStateSum k r Dg M o base

/-- Every string net dual to the first decomposition is related to a string net dual to the
second one. -/
theorem exists_rel (h : IsTransition k r Dg M o base M' o' base' f R)
    (a : space k C M o base.1) : ∃ b, R a b :=
  h.exists_rel k r Dg M o base a

/-- Every string net dual to the second decomposition is related to a string net dual to the
first one. -/
theorem exists_rel_left
    (h : IsTransition k r Dg M o base M' o' base' f R) (b : space k C M' o' base'.1) :
    ∃ a, R a b := by
  obtain ⟨g, hg, -, -⟩ := h.exists_symm k r Dg M o base
  exact hg.exists_rel k r Dg M' o' base' b

/-- The relation between the string nets is additive. -/
theorem rel_add (h : IsTransition k r Dg M o base M' o' base' f R) {a a' : space k C M o base.1}
    {b b' : space k C M' o' base'.1} (hab : R a b) (hab' : R a' b') : R (a + a') (b + b') :=
  h.rel_add k r Dg M o base hab hab'

/-- The relation between the string nets is homogeneous. -/
theorem rel_smul (h : IsTransition k r Dg M o base M' o' base' f R) (c : k)
    {a : space k C M o base.1} {b : space k C M' o' base'.1} (hab : R a b) : R (c • a) (c • b) :=
  h.rel_smul k r Dg M o base c hab

/-- The relation determines the related string net in the string-net space of the closed
surface. -/
theorem toClosed_eq_of_rel
    (h : IsTransition k r Dg M o base M' o' base' f R) {a : space k C M o base.1}
    {b b' : space k C M' o' base'.1} (hb : R a b) (hb' : R a b') :
    toClosed k C M' o' base'.1 b = toClosed k C M' o' base'.1 b' :=
  h.toClosed_eq_of_rel k r Dg M o base hb hb'

/-- Two string nets with a common related string net are equal in the string-net space of the
closed surface. -/
theorem toClosed_eq_of_rel_left
    (h : IsTransition k r Dg M o base M' o' base' f R) {a a' : space k C M o base.1}
    {b : space k C M' o' base'.1} (ha : R a b) (ha' : R a' b) :
    toClosed k C M o base.1 a = toClosed k C M o base.1 a' :=
  h.toClosed_eq_of_rel_left k r Dg M o base ha ha'

/-- The relation depends on the two string nets through their classes in the string-net space
of the closed surface alone. -/
theorem rel_of_toClosed_eq
    (h : IsTransition k r Dg M o base M' o' base' f R) {a : space k C M o base.1}
    {b b' : space k C M' o' base'.1} (hab : R a b)
    (hbb : toClosed k C M' o' base'.1 b = toClosed k C M' o' base'.1 b') : R a b' :=
  h.rel_of_toClosed_eq k r Dg M o base hab hbb

/-- The relation is the graph on classes of a linear equivalence of the string-net spaces of
the closed surface: it holds exactly when the equivalence takes the class of the first string
net to the class of the second. -/
theorem exists_linearEquiv_rel_iff (h : IsTransition k r Dg M o base M' o' base' f R) :
    ∃ T : closedSpace k C M o base.1 ≃ₗ[k] closedSpace k C M' o' base'.1,
      ∀ a b, R a b ↔ T (toClosed k C M o base.1 a) = toClosed k C M' o' base'.1 b := by
  obtain ⟨T, hT, -⟩ := h.exists_linearEquiv k r Dg M o base
  refine ⟨T, fun a b => ⟨hT a b, fun hab => ?_⟩⟩
  obtain ⟨b₀, hb₀⟩ := h.exists_rel k r Dg M o base a
  exact h.rel_of_toClosed_eq k r Dg M o base hb₀ ((hT a b₀ hb₀).symm.trans hab)

/-- Two decompositions joined by a sequence of moves have the same Euler characteristic. -/
theorem card_sub_card_add_card (h : IsTransition k r Dg M o base M' o' base' f R) :
    (Nat.card V' : ℤ) - Nat.card E' + Nat.card F' = Nat.card V - Nat.card E + Nat.card F :=
  h.card_sub_card_add_card k r Dg M o base

/-- **Lemma 5.2 of Kirillov** for two decompositions joined by a sequence of moves: the maps
`ρ = Dg⁻¹ ^ |V| • toClosed ∘ π` from the state spaces to the string-net spaces of the closed
surface correspond along the state sum `f` of the cylinder, under a linear equivalence of the
string-net spaces that takes the class of a string net to the class of every string net
related to it. -/
theorem exists_linearEquiv
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    ∃ T : closedSpace k C M o base.1 ≃ₗ[k] closedSpace k C M' o' base'.1,
      (∀ a b, R a b → T (toClosed k C M o base.1 a) = toClosed k C M' o' base'.1 b) ∧
      (Dg.1⁻¹ ^ Nat.card V' • toClosed k C M' o' base'.1 ∘ₗ
          weightedDualGraphMap k M' o' base'.1 r.1) ∘ₗ f =
        T.toLinearMap ∘ₗ
          (Dg.1⁻¹ ^ Nat.card V •
            toClosed k C M o base.1 ∘ₗ weightedDualGraphMap k M o base.1 r.1) :=
  h.exists_linearEquiv k r Dg M o base

end Properties

/-! ### The cylinder does not depend on the sequence that cuts it -/

section Cylinder

variable {D V E F D' V' E' F' D'' V'' E'' F'' : Type t} [Finite D] [Finite D'] [Finite D'']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {M'' : CombinatorialMapB D'' V'' E'' F''}
  {o : Orientation M} {o' : Orientation M'} {o'' : Orientation M''}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {base'' : {b : F'' → D'' // ∀ f, M''.face (b f) = f}}
  {f : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
  {R : space k C M o base.1 → space k C M' o' base'.1 → Prop}

/-- The state sum of the cylinder between two decompositions absorbs the state sum of the
cylinder over the second one: its values lie in the Turaev–Viro space of the second
decomposition. -/
theorem cylinderStateSum_comp
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    cylinderStateSum k M' o' base' r ∘ₗ f = f :=
  h.cylinderStateSum_comp k r Dg M o base

/-- Two sequences of moves, one after the other, form a sequence of moves: the state sums
compose, as the two cylinders glued along the middle decomposition, and so do the relations. -/
theorem trans
    {g : stateSpace k C M' o' base' →ₗ[k] stateSpace k C M'' o'' base''}
    {S : space k C M' o' base'.1 → space k C M'' o'' base''.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R)
    (h' : IsTransition k r Dg M' o' base' M'' o'' base'' g S) :
    IsTransition k r Dg M o base M'' o'' base'' (g ∘ₗ f) fun a c => ∃ b, R a b ∧ S b c :=
  h.trans k r Dg M o base h'

/-- A sequence of moves can be undone: the inverse moves in the opposite order give the
converse relation, and a state sum `g` with `g ∘ f` and `f ∘ g` the state sums of the cylinders
over the two decompositions. -/
theorem exists_symm
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    ∃ g : stateSpace k C M' o' base' →ₗ[k] stateSpace k C M o base,
      IsTransition k r Dg M' o' base' M o base g (fun b a => R a b) ∧
      g ∘ₗ f = cylinderStateSum k M o base r ∧
      f ∘ₗ g = cylinderStateSum k M' o' base' r :=
  h.exists_symm k r Dg M o base

/-- The state sum of the cylinder between two decompositions is a bijection between their
Turaev–Viro spaces, the ranges of the state sums of the cylinders over them. -/
theorem bijOn
    (h : IsTransition k r Dg M o base M' o' base' f R) :
    Set.BijOn f (LinearMap.range (cylinderStateSum k M o base r))
      (LinearMap.range (cylinderStateSum k M' o' base' r)) :=
  h.bijOn k r Dg M o base

/-- `Z_TV(S²) = k` through any sequence of moves: the Turaev–Viro space of a decomposition
joined to the sphere with one vertex and a loop is a line. -/
theorem finrank_range_eq_one {D' V' E' F' : Type} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} {o' : Orientation M'}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    {f : stateSpace k C loopSphere loopSphereOrientation ⟨id, loopSphere_face_id⟩ →ₗ[k]
      stateSpace k C M' o' base'}
    {R : space k C loopSphere loopSphereOrientation id → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg loopSphere loopSphereOrientation ⟨id, loopSphere_face_id⟩ M' o' base'
      f R) :
    Module.finrank k (LinearMap.range (cylinderStateSum k M' o' base' r)) = 1 := by
  unfold cylinderStateSum
  have hid : weightedCylinderSum k (C := C) loopSphere loopSphereOrientation id r.1 =
      LinearMap.id :=
    weightedCylinderSum_loopSphere k r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)
  have h1 := h.bijOn k r Dg loopSphere loopSphereOrientation ⟨id, loopSphere_face_id⟩
  rw [← Submodule.finrank_eq_of_bijOn _ h1, hid, LinearMap.range_id, finrank_top,
    finrank_stateSpace_loopSphere]

/-- The state sum is determined by the relation between the string nets: two sequences of moves
between the same decompositions with the same relation cut the cylinder in two ways, and have
the same state sum. -/
theorem eq
    {g : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    (h : IsTransition k r Dg M o base M' o' base' f R)
    (h' : IsTransition k r Dg M o base M' o' base' g R) : f = g :=
  h.eq k r Dg M o base h'

/-- Two sequences of moves between the same decompositions that relate every string net to a
common string net have the same state sum. -/
theorem eq_of_forall_exists_rel
    {g : stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base'}
    {R' : space k C M o base.1 → space k C M' o' base'.1 → Prop}
    (h : IsTransition k r Dg M o base M' o' base' f R)
    (h' : IsTransition k r Dg M o base M' o' base' g R')
    (hR : ∀ a, ∃ b, R a b ∧ R' a b) : f = g :=
  h.eq_of_forall_exists_rel k r Dg M o base h' hR

/-- A sequence of moves from a decomposition to itself that relates every string net to itself
has the state sum of the cylinder over the decomposition. -/
theorem eq_cylinderStateSum
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M o base}
    {R : space k C M o base.1 → space k C M o base.1 → Prop}
    (h : IsTransition k r Dg M o base M o base f R) (hR : ∀ a, R a a) :
    f = cylinderStateSum k M o base r :=
  h.eq_cylinderStateSum k r Dg M o base hR

/-- **Lemma 5.4 of Kirillov** for sequences of moves: the state sum of a sequence of moves from
a decomposition to itself that relates every string net to itself, such as the empty sequence,
is carried by the map to the string-net space of the surface without the vertices to the
product of the plaquette operators of all vertices, along any list of the vertices without
repetitions. -/
theorem dualGraphMap_comp_eq_prod_plaquette_comp
    {f : stateSpace k C M o base →ₗ[k] stateSpace k C M o base}
    {R : space k C M o base.1 → space k C M o base.1 → Prop}
    (h : IsTransition k r Dg M o base M o base f R) (hR : ∀ a, R a a)
    (L : List V) (hL : L.Nodup) (hmem : ∀ p, p ∈ L) :
    weightedDualGraphMap k M o base.1 r.1 ∘ₗ f =
      (L.map (plaquette k (C := C) M o base.1)).prod ∘ₗ weightedDualGraphMap k M o base.1 r.1 := by
  rw [h.eq_cylinderStateSum k r Dg M o base hR]
  exact weightedDualGraphMap_comp_weightedCylinderSum_eq_list_prod_plaquette_comp k M o base.1
    base.2 r.1 (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) L hL hmem

/-- Erasing a vertex of valency two and adding it again is a sequence of moves that fixes the
string nets: the composite of the two state sums is the state sum of the cylinder. -/
theorem addVertexStateSum_comp_eraseVertexStateSum {ι : D' → D} {d : D}
    (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f)) :
    addVertexStateSum k h ho hb base'.2 r Dg ∘ₗ eraseVertexStateSum k h ho hb base'.2
        r Dg =
      cylinderStateSum k M o base r :=
  (isTransition_addVertexStateSum_comp_eraseVertexStateSum k r Dg h ho
    hb).eq_cylinderStateSum k r Dg M o base fun _ => rfl

end Cylinder

/-! ### The auxiliary choices do not restrict the moves -/

section Choices

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- On every decomposition, moves lead from any orientation of the edges and any first sides of
the faces to any others. -/
theorem exists_isTransition_of_choices (o o₁ : Orientation M)
    (base base₁ : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ f R, IsTransition k (C := C) r Dg M o base M o₁ base₁ f R :=
  StringNet.exists_isTransition_of_choices k r Dg o o₁ base base₁

/-- Erasing a vertex of valency two gives a sequence of moves for any choices of orientations
and first sides of the two decompositions. -/
theorem exists_isTransition_eraseVertex_of_choices (h : M.IsVertexErasure M' ι d)
    (o : Orientation M) (o' : Orientation M') :
    ∃ f R, IsTransition k (C := C) r Dg M o base M' o' base' f R :=
  StringNet.exists_isTransition_eraseVertex_of_choices k r Dg h o o' base base'

/-- Adding a vertex on an edge gives a sequence of moves for any choices. -/
theorem exists_isTransition_addVertex_of_choices (h : M.IsVertexErasure M' ι d)
    (o : Orientation M) (o' : Orientation M') :
    ∃ f R, IsTransition k (C := C) r Dg M' o' base' M o base f R :=
  exists_isTransition_symm k r Dg
    (StringNet.exists_isTransition_eraseVertex_of_choices k r Dg h o o' base base')

/-- Erasing an edge between two different faces gives a sequence of moves for any choices,
whether or not the two darts of the edge are first sides of their faces. -/
theorem exists_isTransition_eraseEdge_of_choices (h : M.IsEdgeErasure M' ι d)
    (o : Orientation M) (o' : Orientation M') :
    ∃ f R, IsTransition k (C := C) r Dg M o base M' o' base' f R :=
  StringNet.exists_isTransition_eraseEdge_of_choices k r Dg h o o' base base'

/-- Adding an edge across a face gives a sequence of moves for any choices. -/
theorem exists_isTransition_addEdge_of_choices (h : M.IsEdgeErasure M' ι d)
    (o : Orientation M) (o' : Orientation M') :
    ∃ f R, IsTransition k (C := C) r Dg M' o' base' M o base f R :=
  exists_isTransition_symm k r Dg
    (StringNet.exists_isTransition_eraseEdge_of_choices k r Dg h o o' base base')

end Choices

/-! ### Sequences of two moves on the sphere -/

section Sphere

open VertexNetSanity

/-- From the sphere with three vertices on a circle to the sphere with one vertex and a loop,
by erasing two vertices one after the other: the state sum is the composite of the two state
sums, and a string net is related to the string nets of the class of the one obtained by
filling in the two vertices. -/
theorem isTransition_trigonSphere_loopSphere :
    IsTransition k r Dg trigonSphere (trigonSphereOrientation bigonOrientation)
      ⟨![0, 1], trigonSphere_face_base⟩ loopSphere loopOrientation ⟨![0, 1], by decide⟩
      (eraseVertexStateSum k bigonSphere_isVertexErasure_loopSphere (o := bigonOrientation)
          (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1]) (by decide) (by decide)
          (by decide) r Dg ∘ₗ
        eraseVertexStateSum k trigonSphere_isVertexErasure_bigonSphere
          (trigonSphereOrientation_apply bigonOrientation) trigonSphere_base_face (by decide)
          r Dg)
      fun a c => toClosed k C loopSphere loopOrientation ![0, 1]
          (eraseVertexNet k bigonSphere_isVertexErasure_loopSphere (o := bigonOrientation)
            (o' := loopOrientation) (base := ![0, 1]) (base' := ![0, 1]) (by decide) (by decide)
            (eraseVertexNet k trigonSphere_isVertexErasure_bigonSphere
              (o := trigonSphereOrientation bigonOrientation) trigonSphere_face_base (by decide)
              a)) =
        toClosed k C loopSphere loopOrientation ![0, 1] c := by
  have h1 := IsTransition.eraseVertex (Dg := Dg) bigonSphere_isVertexErasure_loopSphere
    (o₁ := bigonOrientation) (o₂ := loopOrientation) (base₁ := ⟨![0, 1], by decide⟩)
    (base₂ := ⟨![0, 1], by decide⟩) (by decide) (by decide)
    (StringNet.isTransition_eraseVertexStateSum (k := k) (r := r) (Dg := Dg)
      (base := ⟨![0, 1], trigonSphere_face_base⟩) trigonSphere_isVertexErasure_bigonSphere
      (trigonSphereOrientation_apply bigonOrientation) trigonSphere_base_face)
  convert h1 using 2
  funext c
  exact propext ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hab, hbc⟩ =>
    (toClosed_eraseVertexNet_congr k r Dg bigonSphere_isVertexErasure_loopSphere (by decide)
      (by decide) (by decide) (by decide) hab).trans hbc⟩

/-- The map of string nets from the theta graph on the sphere to the sphere with one vertex and
a loop: the map of the move M2 that erases an edge, then the map of the move M1 that erases a
vertex. -/
noncomputable def thetaLoopNet :
    space k C thetaSphere thetaChainOrientation thetaChainBase →ₗ[k]
      space k C loopSphere loopSphereOrientation id :=
  eraseVertexNet k bigonSphere_isVertexErasure_loopSphere_zero (o := bigonChainOrientation)
      (o' := loopSphereOrientation) bigonChainBase_face loopSphere_face_id ∘ₗ
    eraseEdgeNet k C thetaSphere_isEdgeErasure_bigonSphere bigonChainOrientation_apply
      thetaChainBase_face_two thetaChainBase_face_flip_two bigonChainBase_spec
      bigonChainBase_face

/-- From the theta graph on the sphere to the sphere with one vertex and a loop, by the move M2
and then the move M1: erasing an edge gives two edges between two vertices, and erasing a
vertex of these gives the loop. The state sum is the composite of the two state sums, and a
string net is related to the string nets of the class of its image under the two maps of
string nets. -/
theorem isTransition_thetaSphere_loopSphere :
    IsTransition k r Dg thetaSphere thetaChainOrientation ⟨thetaChainBase, thetaChainBase_face⟩
      loopSphere loopSphereOrientation ⟨id, loopSphere_face_id⟩
      (eraseVertexStateSum k bigonSphere_isVertexErasure_loopSphere_zero
          loopSphereOrientation_apply bigonChainBase_loop loopSphere_face_id r Dg ∘ₗ
        eraseEdgeStateSum k thetaSphere_isEdgeErasure_bigonSphere bigonChainOrientation_apply
          thetaChainBase_face_two thetaChainBase_face_flip_two bigonChainBase_spec
          bigonChainBase_face r)
      fun a c => toClosed k C loopSphere loopSphereOrientation id (thetaLoopNet k a) =
        toClosed k C loopSphere loopSphereOrientation id c := by
  have h1 := IsTransition.eraseVertex (Dg := Dg) bigonSphere_isVertexErasure_loopSphere_zero
    (base₂ := ⟨id, loopSphere_face_id⟩) loopSphereOrientation_apply bigonChainBase_loop
    (StringNet.isTransition_eraseEdgeStateSum (k := k) (r := r) (Dg := Dg)
      (base := ⟨thetaChainBase, thetaChainBase_face⟩)
      (base' := ⟨bigonChainBase, bigonChainBase_face⟩)
      thetaChainBase_face_two thetaChainBase_face_flip_two
      thetaSphere_isEdgeErasure_bigonSphere bigonChainOrientation_apply bigonChainBase_spec)
  convert h1 using 2
  funext c
  exact propext ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hab, hbc⟩ =>
    (toClosed_eraseVertexNet_congr k r Dg bigonSphere_isVertexErasure_loopSphere_zero
      loopSphereOrientation_apply bigonChainBase_face bigonChainBase_loop loopSphere_face_id
      hab).trans hbc⟩

/-- A sequence of two moves that changes the first side of a face and nothing else. On the
sphere with two vertices and two edges, adding the third edge of the theta graph across the
face `1` and erasing it again from its other side moves the first side of that face from the
dart `2` to the dart `1`; the orientation and the first side `3` of the face `0` stay. The
state sum is the composite of the two state sums, and two string nets are related when they
have the classes of the images of one string net of the theta graph under the maps of the two
erasures. -/
theorem isTransition_bigonSphere_firstSide :
    IsTransition k r Dg bigonSphere bigonChainOrientation ⟨![3, 2], bigonChainBase_face⟩
      bigonSphere bigonChainOrientation ⟨![3, 1], by decide⟩
      (eraseEdgeStateSum k thetaSphere_isEdgeErasure_bigonSphere_five
          bigonChainOrientation_apply (d := 5) (base := thetaChainBase) (base' := ![3, 1])
          (by decide) (by decide) (by decide) (by decide) r ∘ₗ
        addEdgeStateSum k thetaSphere_isEdgeErasure_bigonSphere bigonChainOrientation_apply
          thetaChainBase_face_two thetaChainBase_face_flip_two bigonChainBase_spec
          bigonChainBase_face r)
      (fun a c => ∃ b,
        toClosed k C bigonSphere bigonChainOrientation ![3, 2] a =
            toClosed k C bigonSphere bigonChainOrientation ![3, 2]
              (eraseEdgeNet k C thetaSphere_isEdgeErasure_bigonSphere bigonChainOrientation_apply
                thetaChainBase_face_two thetaChainBase_face_flip_two bigonChainBase_spec
                bigonChainBase_face b) ∧
          toClosed k C bigonSphere bigonChainOrientation ![3, 1]
              (eraseEdgeNet k C thetaSphere_isEdgeErasure_bigonSphere_five
                bigonChainOrientation_apply (d := 5) (base := thetaChainBase) (base' := ![3, 1])
                (by decide) (by decide) (by decide) (by decide) b) =
            toClosed k C bigonSphere bigonChainOrientation ![3, 1] c) := by
  have h1 := IsTransition.eraseEdge (Dg := Dg) thetaSphere_isEdgeErasure_bigonSphere_five
    bigonChainOrientation_apply (d := 5) (base₁ := ⟨thetaChainBase, thetaChainBase_face⟩)
    (base₂ := ⟨![3, 1], by decide⟩) (by decide) (by decide) (by decide)
    (StringNet.isTransition_addEdgeStateSum (k := k) (r := r) (Dg := Dg)
      (base := ⟨thetaChainBase, thetaChainBase_face⟩)
      (base' := ⟨bigonChainBase, bigonChainBase_face⟩)
      thetaChainBase_face_two thetaChainBase_face_flip_two
      thetaSphere_isEdgeErasure_bigonSphere bigonChainOrientation_apply bigonChainBase_spec)
  exact h1

/-- A sequence of moves that turns an edge around and changes nothing else. On the sphere with
two vertices and two edges, with the first sides `0` and `2` of the two faces, a sequence of
four moves joins the orientation with positive darts `0` and `3` to the orientation with
positive darts `2` and `3`: the darts `0` and `2` are the two ends of one edge. The moves add
a third edge next to that edge, add a fourth edge across the face between the two and erase it
from its other side, which moves the first side of that face, and erase the old edge. -/
theorem exists_isTransition_bigonSphere_reverse :
    ∃ f R, IsTransition k (C := C) r Dg bigonSphere ⟨![true, false, false, true], by decide⟩
      ⟨![0, 2], by decide⟩ bigonSphere ⟨![false, false, true, true], by decide⟩
      ⟨![0, 2], by decide⟩ f R :=
  StringNet.exists_isTransition_bigonSphere_reverse k C r Dg

end Sphere

/-! ### What is not a sequence of moves -/

section Fails

/-- The zero map is not the state sum of the cylinder of a sequence of moves that starts at the
sphere with one vertex and a loop. -/
theorem not_isTransition_loopSphere_zero (o : Orientation loopSphere) (ho : o.1 0 = true)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    {D' V' E' F' : Type} [Finite D'] (M' : CombinatorialMapB D' V' E' F')
    (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
    (R : space k C loopSphere o base.1 → space k C M' o' base'.1 → Prop) :
    ¬ IsTransition k r Dg loopSphere o base M' o' base' 0 R := fun h =>
  haveI := nontrivial_closedSpace_loopSphere k (C := C) o ho base.1 base.2
  h.ne_zero k r Dg loopSphere o base rfl

/-- No sequence of moves joins the sphere with one vertex and a loop to two spheres: the Euler
characteristics are `2` and `4`. -/
theorem not_isTransition_loopSphere_twoLoopSpheres (o : Orientation loopSphere)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f})
    (o' : Orientation twoLoopSpheres)
    (base' : {b : Fin 4 → Fin 4 // ∀ f, twoLoopSpheres.face (b f) = f})
    (f : stateSpace k C loopSphere o base →ₗ[k] stateSpace k C twoLoopSpheres o' base')
    (R : space k C loopSphere o base.1 → space k C twoLoopSpheres o' base'.1 → Prop) :
    ¬ IsTransition k r Dg loopSphere o base twoLoopSpheres o' base' f R := fun h => by
  have h1 := h.card_sub_card_add_card k r Dg loopSphere o base
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  norm_num at h1

end Fails

/-! ### The empty surface -/

section Empty

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] [IsEmpty D]

/-- A decomposition of the empty surface has no cells at all. -/
theorem isEmpty_of_haveHomeomorphicSurfaces {M : CombinatorialMapB D V E F}
    {M' : CombinatorialMapB D' V' E' F'} (h : M.HaveHomeomorphicSurfaces M') :
    IsEmpty D' ∧ IsEmpty V' ∧ IsEmpty E' ∧ IsEmpty F' := by
  obtain ⟨σ, -⟩ := h
  have hD : IsEmpty D' := ⟨fun d => isEmptyElim (σ.symm (M'.component d))⟩
  exact ⟨hD, ⟨fun v => isEmptyElim (M'.vert_surjective v).choose⟩,
    ⟨fun e => isEmptyElim (M'.edge_surjective e).choose⟩,
    ⟨fun f => isEmptyElim (M'.face_surjective f).choose⟩⟩

/-- The empty surface has one decomposition, so the sequence without moves serves for any two
maps of it on the same cells, whatever orientations and first sides are named. -/
theorem exists_isTransition_of_isEmpty (M M' : CombinatorialMapB D V E F) (o : Orientation M)
    (o' : Orientation M') (base : {b : F → D // ∀ f, M.face (b f) = f})
    (base' : {b : F → D // ∀ f, M'.face (b f) = f}) :
    ∃ (f : _) (R : _), IsTransition k (C := C) r Dg M o base M' o' base' f R := by
  obtain ⟨rot, flip, vert, edge, face, _, _, _, _, _, _, _, _⟩ := M
  obtain ⟨rot', flip', vert', edge', face', _, _, _, _, _, _, _, _⟩ := M'
  obtain rfl := Equiv.ext (f := rot) (g := rot') fun d => isEmptyElim d
  obtain rfl := Equiv.ext (f := flip) (g := flip') fun d => isEmptyElim d
  obtain rfl := funext (f := vert) (g := vert') fun d => isEmptyElim d
  obtain rfl := funext (f := edge) (g := edge') fun d => isEmptyElim d
  obtain rfl := funext (f := face) (g := face') fun d => isEmptyElim d
  obtain rfl : o = o' := Subtype.ext (funext fun d => isEmptyElim d)
  obtain rfl : base = base' := Subtype.ext (funext fun f => isEmptyElim (base.1 f))
  exact ⟨_, _, .refl⟩

end Empty

end TransitionSanity

end StringNet
