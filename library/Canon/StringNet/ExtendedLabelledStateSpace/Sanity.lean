import Canon.Lemmas.StringNet.ExtendedLabelledStateSpace
import Canon.Lemmas.StringNet.LabelledStateSpace
import Canon.Lemmas.StringNet.LegReverse
import Canon.Lemmas.StringNet.PuncturedSphere
import Canon.TensorCat.VecG.Pivotal

/-!
# Tests for the state space of a labelled extended surface

Tests of `StringNet.extendedLabelledStateSpace`, the state space `H(N, {Y_α}, l)` of a
combinatorial map with objects on its edges some of whose faces are embedded discs coloured
by objects of the Drinfeld centre.

* Without embedded discs it is the state space of the labelled surface,
  `StringNet.labelledStateSpace`, which is stated for spherical fusion categories.
* An embedded disc coloured by the unit object of the centre may be replaced by an ordinary
  2-cell.
* Isomorphic colours and isomorphic objects on the edges give isomorphic state spaces.
* Another choice of the first sides of the faces gives an isomorphic
  state space: for an ordinary 2-cell by the rotation of the factors, for an embedded disc by
  the rotation and the half-braiding of its colour, which is why the source fixes the marked
  point.
* Another orientation of the edges gives an isomorphic state space,
  when the objects on the reversed edges are replaced by their duals.
* The dimension is the product over the faces of the dimensions of the spaces of the faces.

The values are for the pointed category of a bicharacter on a commutative group `G`, whose
objects are the elements of `G`; an object of its centre lies over an element of `G`.

* The state space is a line when the labels around every face, negated on the sides that are
  not positive, and the element under the colour of the face if it is an embedded disc, add
  up to zero; it is zero otherwise.
* The sphere with two embedded discs of the source: the outer face reads
  `x₁, u₁, -x₁, x₂, u₂, -x₂` and the discs read `y₁, -u₁` and `y₂, -u₂`, so the state space is a
  line when `u₁ + u₂ = 0` and the colours lie over `u₁` and `u₂`.

For graded vector spaces of a group that need not be commutative:

* A triangle on the sphere with the labels `a, b, c`, without embedded discs and with the
  inner face an embedded disc coloured by the unit object of the centre: a line when
  `a * b * c = 1` and zero otherwise, so the sides are read in counterclockwise order.
-/

namespace StringNet

namespace ExtendedLabelledStateSpaceSanity

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
open scoped TensorProduct

section Link

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- Without embedded discs the state space of a labelled extended surface is the state space
of the labelled surface, for a spherical fusion category. -/
theorem extendedLabelledStateSpace_none (l : E → C) :
    (extendedLabelledStateSpace k M o base (fun _ => none) l : Type _) =
      labelledStateSpace k M o base l :=
  rfl

end Link

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

/-- An embedded disc coloured by the unit object of the Drinfeld centre may be replaced by an
ordinary 2-cell: the state space for the colours `Y`, and the state space in which every
ordinary 2-cell of `Y` is made an embedded disc coloured by the unit object, are isomorphic. -/
theorem nonempty_linearEquiv_tensorUnit (l : E → C) :
    Nonempty (extendedLabelledStateSpace k M o base
        (fun f => some ((Y f).getD (𝟙_ (Center C)))) l ≃ₗ[k]
      extendedLabelledStateSpace k M o base Y l) := by
  refine nonempty_linearEquiv_extendedLabelledStateSpace k M o base _ o base Y l l fun f => ?_
  cases Y f with
  | none => exact ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (λ_ _)⟩
  | some y => exact ⟨LinearEquiv.refl k _⟩

/-- The state space only depends on the isomorphism classes of the colours of the embedded
discs and of the objects on the edges. -/
theorem nonempty_linearEquiv_of_iso (Y' : F → Option (Center C)) (l l' : E → C)
    (hY : ∀ f, Option.Rel (fun y y' => Nonempty (y ≅ y')) (Y f) (Y' f))
    (hl : ∀ e, Nonempty (l e ≅ l' e)) :
    Nonempty (extendedLabelledStateSpace k M o base Y l ≃ₗ[k]
      extendedLabelledStateSpace k M o base Y' l') :=
  nonempty_linearEquiv_extendedLabelledStateSpace k M o base Y o base Y' l l' fun f =>
    ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (Classical.choice
      (nonempty_discWord_iso (Y f) (Y' f) (leg M o l) (leg M o l') (hY f)
        (fun d => ⟨signedIso (o.1 d) (Classical.choice (hl (M.edge d)))⟩) (walk M (base.1 f))))⟩

/-- Another choice of the first sides of the faces gives an isomorphic state space in a
pivotal category. For an ordinary 2-cell the isomorphism is the rotation of the factors, and
the first side is not important. For an embedded disc the marked point is moved along its
boundary: the isomorphism is the rotation followed by the half-braiding of the colour, so the
source fixes the marked point. -/
theorem nonempty_linearEquiv_base [MonoidalPreadditive C] [MonoidalLinear k C]
    (base' : {b : F → D // ∀ f, M.face (b f) = f}) (l : E → C) :
    Nonempty (extendedLabelledStateSpace k M o base Y l ≃ₗ[k]
      extendedLabelledStateSpace k M o base' Y l) :=
  nonempty_linearEquiv_extendedLabelledStateSpace k M o base Y o base' Y l l fun f =>
    nonempty_linearEquiv_hom_discWord k M o Y l f ((base'.2 f).trans (base.2 f).symm)

open Classical in
/-- The choice of the orientation of the edges is harmless, and reversing an edge replaces its
object by the dual: in a pivotal category the state space for the orientation `o` and the
objects `l` is isomorphic to the state space for another orientation `o'` and the objects
that agree with `l` on the edges on which the orientations agree and are the duals of the
objects of `l` on the edges on which they differ. -/
theorem nonempty_linearEquiv_orientation (o' : Orientation M)
    (l : E → C) :
    Nonempty (extendedLabelledStateSpace k M o base Y l ≃ₗ[k]
      extendedLabelledStateSpace k M o' base Y fun e =>
        if ∀ d, M.edge d = e → o.1 d = o'.1 d then l e else (l e)ᘁ) :=
  nonempty_linearEquiv_extendedLabelledStateSpace k M o base Y o' base Y l _ fun f =>
    ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (Classical.choice
      (nonempty_discWord_iso_of_iso (Y f) (leg M o l) _
        (nonempty_leg_iso_leg_dual M o o' l) (walk M (base.1 f))))⟩

/-- The dimension of the state space of a labelled extended surface is the product, over the
faces, of the dimensions of the spaces of morphisms from the unit object to the word of the
face: the product of the labels of its sides, preceded for an embedded disc by the object
under its colour. -/
theorem finrank_extendedLabelledStateSpace [Fintype F] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (l : E → C) :
    Module.finrank k (extendedLabelledStateSpace k M o base Y l) =
      ∏ f, Module.finrank k (𝟙_ C ⟶ discWord (Y f) (listObj (leg M o l) (walk M (base.1 f)))) :=
  StringNet.finrank_extendedLabelledStateSpace k M o base Y l

end General

section Pointed

open TensorCat.Pointed

variable {k : Type v} [Field k] {G : Type u} [AddCommGroup G] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center (Pointed b)))

open Classical in
/-- In the pointed category of a bicharacter on a commutative group, the state space of a
labelled extended surface is a line when for every face the degrees of the labels of its
sides, negated on the sides that are not positive, and the degree of the object under the
colour of the face if it is an embedded disc, add up to zero; it is zero otherwise. -/
theorem finrank_extendedLabelledStateSpace_pointed (l : E → Pointed b) :
    Module.finrank k (extendedLabelledStateSpace k M o base Y l) =
      if ∀ f, ((Y f).elim 0 fun y => y.1.deg) + ((walk M (base.1 f)).map fun d =>
        if o.1 d = true then (l (M.edge d)).deg else -(l (M.edge d)).deg).sum = 0
      then 1 else 0 :=
  StringNet.finrank_extendedLabelledStateSpace_pointed M o base Y l

/-- The sphere with two embedded discs, coloured by objects `y₁` and `y₂` of the centre of a
pointed category, with the labels `x₁, u₁, x₂, u₂` on the two edges from the central vertex
and the two loops around the discs. The outer face reads `x₁, u₁, -x₁, x₂, u₂, -x₂` and the
discs, read from their marked points, give `y₁, -u₁` and `y₂, -u₂`: the state space is a line
when `u₁ + u₂ = 0` and `y₁`, `y₂` lie over `u₁`, `u₂`, and it is zero otherwise. -/
theorem finrank_extendedLabelledStateSpace_twoPuncturedSphere_pointed [DecidableEq G]
    (y₁ y₂ : Center (Pointed b)) (l : Fin 4 → Pointed b) :
    Module.finrank k
        (extendedLabelledStateSpace k twoPuncturedSphere twoPuncturedSphereOrientation
          ⟨![0, 2, 6], by decide⟩ ![none, some y₁, some y₂] l) =
      if (l 1).deg + (l 3).deg = 0 ∧ y₁.1.deg = (l 1).deg ∧ y₂.1.deg = (l 3).deg
      then 1 else 0 := by
  rw [finrank_extendedLabelledStateSpace_pointed]
  have h0 : ((![none, some y₁, some y₂] (0 : Fin 3)).elim 0 fun y => y.1.deg) +
      ((walk twoPuncturedSphere (![0, 2, 6] 0)).map fun d =>
        if twoPuncturedSphereOrientation.1 d = true then (l (twoPuncturedSphere.edge d)).deg
        else -(l (twoPuncturedSphere.edge d)).deg).sum =
      0 + ((l 0).deg + ((l 1).deg + (-(l 0).deg + ((l 2).deg + ((l 3).deg +
        (-(l 2).deg + 0)))))) := by
    rw [walk_twoPuncturedSphere]
    rfl
  have h1 : ((![none, some y₁, some y₂] (1 : Fin 3)).elim 0 fun y => y.1.deg) +
      ((walk twoPuncturedSphere (![0, 2, 6] 1)).map fun d =>
        if twoPuncturedSphereOrientation.1 d = true then (l (twoPuncturedSphere.edge d)).deg
        else -(l (twoPuncturedSphere.edge d)).deg).sum = y₁.1.deg + (-(l 1).deg + 0) := by
    rw [walk_twoPuncturedSphere]
    rfl
  have h2 : ((![none, some y₁, some y₂] (2 : Fin 3)).elim 0 fun y => y.1.deg) +
      ((walk twoPuncturedSphere (![0, 2, 6] 2)).map fun d =>
        if twoPuncturedSphereOrientation.1 d = true then (l (twoPuncturedSphere.edge d)).deg
        else -(l (twoPuncturedSphere.edge d)).deg).sum = y₂.1.deg + (-(l 3).deg + 0) := by
    rw [walk_twoPuncturedSphere]
    rfl
  have hiff : (∀ f : Fin 3, ((![none, some y₁, some y₂] f).elim 0 fun y => y.1.deg) +
      ((walk twoPuncturedSphere (![0, 2, 6] f)).map fun d =>
        if twoPuncturedSphereOrientation.1 d = true then (l (twoPuncturedSphere.edge d)).deg
        else -(l (twoPuncturedSphere.edge d)).deg).sum = 0) ↔
      (l 1).deg + (l 3).deg = 0 ∧ y₁.1.deg = (l 1).deg ∧ y₂.1.deg = (l 3).deg := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [h0]
      have e : 0 + ((l 0).deg + ((l 1).deg + (-(l 0).deg + ((l 2).deg + ((l 3).deg +
          (-(l 2).deg + 0)))))) = (l 1).deg + (l 3).deg := by abel
      rw [e]
    · rw [show (Fin.succ 0 : Fin 3) = 1 from rfl, h1, add_zero, ← sub_eq_add_neg, sub_eq_zero]
    · rw [show (Fin.succ 1 : Fin 3) = 2 from rfl, h2, add_zero, ← sub_eq_add_neg, sub_eq_zero]
  simp only [hiff]

end Pointed

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- A triangle on the sphere without embedded discs, for graded vector spaces of a group `G`
and the labels `a, b, c` on its sides in counterclockwise order: the state space is a line
when `a * b * c = 1` and is zero otherwise. For elements that do not commute, the labels
`a, b, (a * b)⁻¹` give a line and the labels `b, a, (a * b)⁻¹` give zero. -/
theorem finrank_extendedLabelledStateSpace_triangleSphere_vecG [DecidableEq G] (a b c : G) :
    Module.finrank k
        (extendedLabelledStateSpace k triangleSphere triangleSphereOrientation
          ⟨![0, 3], by decide⟩ (fun _ => none)
          fun e => (simpleClassEquiv k ω (![a, b, c] e)).out) =
      if a * b * c = 1 then 1 else 0 := by
  refine (finrank_piTensorProduct_unit_hom_boundaryWord_vecG ω triangleSphere
    triangleSphereOrientation ![0, 3] ![a, b, c]).trans ?_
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

/-- The same triangle with its inner face an embedded disc coloured by the unit object of the
Drinfeld centre: the disc reads the unit object and then `a, b, c` from its marked point, and
the state space is again a line when `a * b * c = 1` and zero otherwise. -/
theorem finrank_extendedLabelledStateSpace_triangleSphere_vecG_tensorUnit [DecidableEq G]
    (a b c : G) :
    Module.finrank k
        (extendedLabelledStateSpace k triangleSphere triangleSphereOrientation
          ⟨![0, 3], by decide⟩ ![some (𝟙_ (Center (VecG k ω))), none]
          fun e => (simpleClassEquiv k ω (![a, b, c] e)).out) =
      if a * b * c = 1 then 1 else 0 := by
  rw [← finrank_extendedLabelledStateSpace_triangleSphere_vecG ω a b c]
  obtain ⟨T⟩ := nonempty_linearEquiv_extendedLabelledStateSpace k triangleSphere
    triangleSphereOrientation ⟨![0, 3], by decide⟩ ![some (𝟙_ (Center (VecG k ω))), none]
    triangleSphereOrientation ⟨![0, 3], by decide⟩
    (fun _ => none) (fun e => (simpleClassEquiv k ω (![a, b, c] e)).out)
    (fun e => (simpleClassEquiv k ω (![a, b, c] e)).out) (fun f => by
      fin_cases f
      · exact ⟨Linear.homCongr k (Iso.refl (𝟙_ (VecG k ω))) (λ_ _)⟩
      · exact ⟨LinearEquiv.refl k _⟩)
  exact T.finrank_eq

end VecG

end ExtendedLabelledStateSpaceSanity

end StringNet
