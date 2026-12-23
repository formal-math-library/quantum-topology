import Canon.Lemmas.StringNet.LabelledStateSpace
import Canon.Lemmas.StringNet.LegReverse
import Canon.Lemmas.StringNet.PentagonSphere
import Canon.StringNet.StateSpace

/-!
# Tests for the state space of a labelled surface

Tests of `StringNet.labelledStateSpace`, the state space `H(N, l)` of a combinatorial map with
objects on its edges.

The first tests link it to the state space of the cell decomposition: for the representatives
of a labelling by classes of simple objects it is the summand of that labelling, and the state
space of the decomposition is the sum of these spaces.

The space is written with an orientation of every edge and a first side of every face. The
next tests show that these choices, and the choice of the objects in their isomorphism
classes, do not matter.

* Isomorphic objects on the edges give isomorphic state spaces.
* Another first side of every face gives an isomorphic state space.
* Another orientation of the edges gives an isomorphic state space, when the objects on the
  reversed edges are replaced by their duals.

Then the dimension: the product over the faces of the dimensions of the state spaces of the
faces.

The other tests are values for the category of graded vector spaces of a finite group `G` with
any 3-cocycle, a spherical fusion category whose simple objects are the elements of `G`.

* The state space for the labels `c e` is a line when the labelling is flat, that is, the
  product of the labels along every face, read counterclockwise and inverted on the sides that
  are not positive, is trivial; it is zero otherwise.
* A single edge on the sphere: its face has the two darts of the edge as sides, so every
  label is flat.
* A triangle on the sphere with the labels `a, b, c`: a line when `a * b * c = 1` and zero
  otherwise, so the order of the sides of a face matters.
* A pentagon on the sphere with five labels: a line when their product in counterclockwise
  order is trivial.
* The theta graph on the sphere: three faces, and a line when the three labels agree.
* A loop on the sphere with a label other than the unit: the state space is zero.
-/

namespace StringNet

namespace LabelledStateSpaceSanity

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
open scoped TensorProduct DirectSum

section Link

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- For the chosen representatives of a labelling of the edges by classes of simple objects,
the state space of the labelled surface is the summand of that labelling in the state space of
the cell decomposition. -/
theorem labelledStateSpace_out (l : E → SimpleClass C) :
    (labelledStateSpace k M o base fun e => (l e).out : Type _) = labelSpace k C M o base.1 l :=
  rfl

open Classical in
/-- The state space of a cell decomposition is the sum, over the labellings of the edges by
classes of simple objects, of the state spaces of the labelled surface: the two are
identified by a linear isomorphism that carries the summand of every labelling to the state
space of that labelling. -/
theorem exists_linearEquiv_stateSpace :
    ∃ T : stateSpace k C M o base ≃ₗ[k]
        ⨁ l : E → SimpleClass C, labelledStateSpace k M o base fun e => (l e).out,
      ∀ (l : E → SimpleClass C) (x : labelSpace k C M o base.1 l),
        T (labelIncl k C M o base.1 l x) =
          DirectSum.lof k (E → SimpleClass C)
            (fun l => labelledStateSpace k M o base fun e => (l e).out) l x :=
  ⟨LinearEquiv.refl k _, fun _ _ => rfl⟩

end Link

section Choices

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The state space only depends on the isomorphism classes of the objects on the edges. -/
theorem nonempty_linearEquiv_of_iso (l l' : E → C) (h : ∀ e, Nonempty (l e ≅ l' e)) :
    Nonempty (labelledStateSpace k M o base l ≃ₗ[k] labelledStateSpace k M o base l') :=
  ⟨legsEquiv k (fun d => signedIso (o.1 d) (Classical.choice (h (M.edge d)))) base.1⟩

/-- The choice of the first side of every face is harmless: the space of morphisms from the
unit object to a tensor product only depends on the cyclic order of the factors, by the
pivotal structure, so the state spaces for two choices of first sides are isomorphic. -/
theorem nonempty_linearEquiv_base (base' : {b : F → D // ∀ f, M.face (b f) = f})
    (l : E → C) :
    Nonempty (labelledStateSpace k M o base l ≃ₗ[k] labelledStateSpace k M o base' l) :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  ⟨PiTensorProduct.congr fun f => Classical.choice
    (nonempty_linearEquiv_hom_boundaryWord k M o l f ((base'.2 f).trans (base.2 f).symm))⟩

open Classical in
/-- The choice of the orientation of the edges is harmless, and reversing an edge replaces its
object by the dual: the state space for the orientation `o` and the objects `l` is isomorphic
to the state space for another orientation `o'` and the objects that agree with `l` on the
edges on which the orientations agree and are the duals of the objects of `l` on the edges on
which they differ. -/
theorem nonempty_linearEquiv_orientation (o' : Orientation M) (l : E → C) :
    Nonempty (labelledStateSpace k M o base l ≃ₗ[k]
      labelledStateSpace k M o' base fun e =>
        if ∀ d, M.edge d = e → o.1 d = o'.1 d then l e else (l e)ᘁ) :=
  nonempty_linearEquiv_piTensorProduct_hom_dual k M o o' base.1 l

/-- The dimension of the state space of a labelled surface is the product, over the faces, of
the dimensions of the spaces of morphisms from the unit object to the product of the labels
of the sides of the face. -/
theorem finrank_labelledStateSpace [Fintype F] (l : E → C) :
    Module.finrank k (labelledStateSpace k M o base l) =
      ∏ f, Module.finrank k (𝟙_ C ⟶ listObj (leg M o l) (walk M (base.1 f))) :=
  StringNet.finrank_labelledStateSpace k M o base l

end Choices

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

open Classical in
/-- For graded vector spaces of a finite group `G`, the state space of the surface labelled by
the simple objects of the degrees `c e` is a line when the labelling is flat, that is, when
the product of the labels along every face, read counterclockwise and inverted on the sides
that are not positive, is trivial, and it is zero otherwise. -/
theorem finrank_labelledStateSpace_vecG (c : E → G) :
    Module.finrank k
        (labelledStateSpace k M o base fun e => (simpleClassEquiv k ω (c e)).out) =
      if ∀ f, ((walk M (base.1 f)).map fun d =>
        if o.1 d = true then c (M.edge d) else (c (M.edge d))⁻¹).prod = 1 then 1 else 0 :=
  StringNet.finrank_labelledStateSpace_vecG ω M o base c

/-- A single edge on the sphere: the two darts of the edge are the sides of the one face, so
the label of the edge and its dual are read, and the state space is a line for every label. -/
theorem finrank_labelledStateSpace_segmentSphere_vecG (g : G) :
    Module.finrank k
        (labelledStateSpace k segmentSphere segmentSphereOrientation ⟨fun _ => 1, by decide⟩
          fun _ => (simpleClassEquiv k ω g).out) = 1 := by
  rw [finrank_labelledStateSpace_vecG ω segmentSphere segmentSphereOrientation
    ⟨fun _ => 1, by decide⟩ fun _ => g]
  have h : ((walk segmentSphere 1).map fun d =>
      if segmentSphereOrientation.1 d = true then g else g⁻¹).prod = g⁻¹ * (g * 1) := by
    rw [walk_segmentSphere]
    rfl
  simp only [h, mul_one, inv_mul_cancel, forall_const, if_true]

/-- A triangle on the sphere, with the labels `a, b, c` on its sides in counterclockwise order:
the state space is a line when `a * b * c = 1` and is zero otherwise. For elements that do not
commute, the labels `a, b, (a * b)⁻¹` give a line and the labels `b, a, (a * b)⁻¹` give zero. -/
theorem finrank_labelledStateSpace_triangleSphere_vecG [DecidableEq G] (a b c : G) :
    Module.finrank k
        (labelledStateSpace k triangleSphere triangleSphereOrientation ⟨![0, 3], by decide⟩
          fun e => (simpleClassEquiv k ω (![a, b, c] e)).out) =
      if a * b * c = 1 then 1 else 0 := by
  rw [finrank_labelledStateSpace_vecG ω triangleSphere triangleSphereOrientation
    ⟨![0, 3], by decide⟩ ![a, b, c]]
  have h0 : ((walk triangleSphere (![0, 3] 0)).map fun d =>
      if triangleSphereOrientation.1 d = true then ![a, b, c] (triangleSphere.edge d)
      else (![a, b, c] (triangleSphere.edge d))⁻¹).prod = a * (b * (c * 1)) := by
    rw [show (![0, 3] 0 : Fin 6) = 0 from rfl, walk_triangleSphere_zero]
    rfl
  have h1 : ((walk triangleSphere (![0, 3] 1)).map fun d =>
      if triangleSphereOrientation.1 d = true then ![a, b, c] (triangleSphere.edge d)
      else (![a, b, c] (triangleSphere.edge d))⁻¹).prod = a⁻¹ * (c⁻¹ * (b⁻¹ * 1)) := by
    rw [show (![0, 3] 1 : Fin 6) = 3 from rfl, walk_triangleSphere_three]
    rfl
  have hiff : (∀ f : Fin 2, ((walk triangleSphere (![0, 3] f)).map fun d =>
      if triangleSphereOrientation.1 d = true then ![a, b, c] (triangleSphere.edge d)
      else (![a, b, c] (triangleSphere.edge d))⁻¹).prod = 1) ↔ a * b * c = 1 := by
    rw [Fin.forall_fin_two, h0, h1, mul_one, mul_one, ← mul_assoc]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [eq_inv_of_mul_eq_one_right h]
    group
  simp only [hiff]

/-- A pentagon on the sphere, with the labels `a 0, …, a 4` on its sides in counterclockwise
order: the inner face reads the word `a 0 ⋯ a 4` and the outer face reads the duals in the
opposite order, so the state space is a line when `a 0 * a 1 * a 2 * a 3 * a 4 = 1` and is
zero otherwise. -/
theorem finrank_labelledStateSpace_pentagonSphere_vecG [DecidableEq G] (a : Fin 5 → G) :
    Module.finrank k
        (labelledStateSpace k pentagonSphere pentagonSphereOrientation ⟨![0, 5], by decide⟩
          fun e => (simpleClassEquiv k ω (a e)).out) =
      if a 0 * a 1 * a 2 * a 3 * a 4 = 1 then 1 else 0 := by
  rw [finrank_labelledStateSpace_vecG ω pentagonSphere pentagonSphereOrientation
    ⟨![0, 5], by decide⟩ a]
  have h0 : ((walk pentagonSphere (![0, 5] 0)).map fun d =>
      if pentagonSphereOrientation.1 d = true then a (pentagonSphere.edge d)
      else (a (pentagonSphere.edge d))⁻¹).prod =
        a 0 * (a 1 * (a 2 * (a 3 * (a 4 * 1)))) := by
    rw [show (![0, 5] 0 : Fin 10) = 0 from rfl, walk_pentagonSphere_zero]
    rfl
  have h1 : ((walk pentagonSphere (![0, 5] 1)).map fun d =>
      if pentagonSphereOrientation.1 d = true then a (pentagonSphere.edge d)
      else (a (pentagonSphere.edge d))⁻¹).prod =
        (a 0)⁻¹ * ((a 4)⁻¹ * ((a 3)⁻¹ * ((a 2)⁻¹ * ((a 1)⁻¹ * 1)))) := by
    rw [show (![0, 5] 1 : Fin 10) = 5 from rfl, walk_pentagonSphere_five]
    rfl
  have hiff : (∀ f : Fin 2, ((walk pentagonSphere (![0, 5] f)).map fun d =>
      if pentagonSphereOrientation.1 d = true then a (pentagonSphere.edge d)
      else (a (pentagonSphere.edge d))⁻¹).prod = 1) ↔ a 0 * a 1 * a 2 * a 3 * a 4 = 1 := by
    rw [Fin.forall_fin_two, h0, h1]
    simp only [mul_one, ← mul_assoc]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [eq_inv_of_mul_eq_one_right h]
    group
  simp only [hiff]

/-- The theta graph on the sphere: each of its three faces has two sides, on two different
edges, so the state space is a line when the three edges carry the same label, and zero
otherwise. It is the tensor product of three lines, not their sum. -/
theorem finrank_labelledStateSpace_thetaSphere_vecG [DecidableEq G] (c : Fin 3 → G) :
    Module.finrank k
        (labelledStateSpace k thetaSphere thetaSphereOrientation ⟨![0, 1, 2], by decide⟩
          fun e => (simpleClassEquiv k ω (c e)).out) =
      if c 0 = c 1 ∧ c 1 = c 2 then 1 else 0 := by
  rw [finrank_labelledStateSpace_vecG ω thetaSphere thetaSphereOrientation
    ⟨![0, 1, 2], by decide⟩ c]
  have h : ∀ f : Fin 3, ((walk thetaSphere (![0, 1, 2] f)).map fun d =>
      if thetaSphereOrientation.1 d = true then c (thetaSphere.edge d)
      else (c (thetaSphere.edge d))⁻¹).prod = c f * ((c (f + 1))⁻¹ * 1) := by
    intro f
    rw [walk_thetaSphere]
    fin_cases f <;> rfl
  have hiff : (∀ f : Fin 3, ((walk thetaSphere (![0, 1, 2] f)).map fun d =>
      if thetaSphereOrientation.1 d = true then c (thetaSphere.edge d)
      else (c (thetaSphere.edge d))⁻¹).prod = 1) ↔ c 0 = c 1 ∧ c 1 = c 2 := by
    simp only [h, mul_one, mul_inv_eq_one]
    constructor
    · exact fun h => ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ f
      fin_cases f
      · exact h0
      · exact h1
      · exact (h0.trans h1).symm
  simp only [hiff]

/-- A loop on the sphere bounds a disc on either side, and the state space of each disc is the
space of morphisms from the unit object to the label of the loop or to its dual: for a label
other than the unit the state space is zero. -/
theorem subsingleton_labelledStateSpace_loopSphere_vecG (g : G) (hg : g ≠ 1) :
    Subsingleton
      (labelledStateSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
        fun _ => (simpleClassEquiv k ω g).out) := by
  classical
  refine (Module.finrank_zero_iff (R := k)).1 ?_
  rw [finrank_labelledStateSpace_vecG ω loopSphere loopSphereOrientation ⟨id, by decide⟩
    fun _ => g]
  refine if_neg fun h => hg ?_
  have h0 : ((walk loopSphere 0).map fun d =>
      if loopSphereOrientation.1 d = true then g else g⁻¹).prod = 1 := h 0
  rw [walk_loopSphere] at h0
  exact (mul_one g).symm.trans h0

end VecG

end LabelledStateSpaceSanity

end StringNet
