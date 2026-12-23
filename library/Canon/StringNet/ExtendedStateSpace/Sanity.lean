import Canon.Lemmas.StringNet.ExtendedCylinderColour
import Canon.Lemmas.StringNet.ExtendedStateSpace
import Canon.Lemmas.StringNet.PuncturedSphere
import Canon.Lemmas.StringNet.PuncturedSphereStateSpace
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.StringNet.SurfaceStateSpace
import Canon.TensorCat.VecG.Pivotal
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the state space of an extended surface

Tests of `StringNet.extendedStateSpace`, the state space `H(N, {Y_α})` of a combinatorial map
some of whose faces are embedded discs coloured by objects of the Drinfeld centre.

* Without embedded discs it is the Turaev–Viro state space of the surface,
  `StringNet.surfaceStateSpace`, which is stated for spherical fusion categories.
* An embedded disc coloured by the unit object of the centre may be replaced by an ordinary
  2-cell, and isomorphic colours give isomorphic state spaces.

The space is written with a representative of every class of labellings, a first side of
every face and an orientation of every edge. The next tests show that these choices do not
matter, up to the isomorphisms named.

* Any simple objects in the classes of a labelling give a state space of the labelled surface
  that is isomorphic to the summand of the labelling.
* In a pivotal category another choice of the first sides of the faces gives an isomorphic
  state space, summand by summand; for an embedded disc this moves the marked point and the
  isomorphism uses the half-braiding of the colour.
* In a multifusion category another orientation of the edges gives an isomorphic state space:
  the summand of a labelling corresponds to the summand of the labelling with the dual classes
  on the edges whose orientation is reversed.

The values are for the pointed category of a bicharacter on a finite commutative group `G`,
a fusion category whose simple objects are the elements of `G`; an object of its centre lies
over an element of `G`, and every element has such objects.

* The dimension is the number of labellings of the edges by elements of `G` for which the
  labels around every face, negated on the sides that are not positive, and the element under
  the colour of the face if it is an embedded disc, add up to zero.
* The sphere with one embedded disc of the source: dimension `|G|` when the colour lies over
  zero, and zero otherwise.
* The sphere with two embedded discs of the source: dimension `|G|²` when the colours lie over
  opposite elements, and zero otherwise.
* Colours over opposite elements give state spaces of the same dimension, as the state space for
  the dual colours is dual to the state space.

Every character of `G` gives a pivotal structure, and the values are stated for these and, for
the group with two elements, as the numbers `2`, `0` and `4`.

The source's properties and its example of the sphere with an embedded disc:

* The space is a covariant functor of the colours: morphisms of the Drinfeld centre act on the
  legs of the discs, compatibly with identities and composition.
* The sphere with one embedded disc coloured by `y`: for a fusion category over an algebraically
  closed field the dimension is that of `⊕ₓ Hom(1, x ⊗ y ⊗ x*)`. For graded vector spaces of a
  group, commutative or not, and a colour over the degree `g` this is the order of the group
  when `g = 1` and zero otherwise.
-/

namespace StringNet

namespace ExtendedStateSpaceSanity

universe w v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
open scoped TensorProduct DirectSum

section Link

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- Without embedded discs the state space of an extended surface is the Turaev–Viro state
space of the surface, for a spherical fusion category. -/
theorem extendedStateSpace_none :
    (extendedStateSpace k C M o base fun _ => none : Type _) = surfaceStateSpace k C M o base :=
  rfl

end Link

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

open Classical in
/-- The state space only depends on the isomorphism classes of the colours of the embedded
discs, by an isomorphism that maps the summand of every class of labellings to the summand of
the same class. -/
theorem exists_linearEquiv_of_iso (Y' : F → Option (Center C))
    (hY : ∀ f, Option.Rel (fun y y' => Nonempty (y ≅ y')) (Y f) (Y' f)) :
    ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y',
      ∀ (l : E → SimpleClass C)
        (x : extendedLabelledStateSpace k M o base Y fun e => (l e).out),
        T (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l x) ∈
          LinearMap.range (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base Y' fun e => (l e).out) l) := by
  obtain ⟨T, hT⟩ := DirectSum.exists_linearEquiv_lof
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y' fun e => (l e).out)
    (Equiv.refl _) fun l => Classical.choice
      (nonempty_linearEquiv_extendedLabelledStateSpace k M o base Y o base Y' _ _ fun f =>
        ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (Classical.choice
          (nonempty_discWord_iso (Y f) (Y' f) _ _ (hY f) (fun d => ⟨Iso.refl _⟩)
            (walk M (base.1 f))))⟩)
  exact ⟨T, fun l x => ⟨_, (hT l x).symm⟩⟩

open Classical in
/-- An embedded disc coloured by the unit object of the Drinfeld centre may be replaced by an
ordinary 2-cell: the state space for the colours `Y`, and the state space in which every
ordinary 2-cell of `Y` is made an embedded disc coloured by the unit object, are isomorphic,
by an isomorphism that maps the summand of every class of labellings to the summand of the
same class. -/
theorem exists_linearEquiv_tensorUnit :
    ∃ T : extendedStateSpace k C M o base (fun f => some ((Y f).getD (𝟙_ (Center C)))) ≃ₗ[k]
        extendedStateSpace k C M o base Y,
      ∀ (l : E → SimpleClass C)
        (x : extendedLabelledStateSpace k M o base
          (fun f => some ((Y f).getD (𝟙_ (Center C)))) fun e => (l e).out),
        T (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base
              (fun f => some ((Y f).getD (𝟙_ (Center C)))) fun e => (l e).out) l x) ∈
          LinearMap.range (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l) := by
  obtain ⟨T, hT⟩ := DirectSum.exists_linearEquiv_lof
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base
      (fun f => some ((Y f).getD (𝟙_ (Center C)))) fun e => (l e).out)
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)
    (Equiv.refl _) fun l => Classical.choice
      (nonempty_linearEquiv_extendedLabelledStateSpace k M o base _ o base Y _ _ fun f => by
        cases Y f with
        | none => exact ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (λ_ _)⟩
        | some y => exact ⟨LinearEquiv.refl k _⟩)
  exact ⟨T, fun l x => ⟨_, (hT l x).symm⟩⟩

open Classical in
/-- The choice of the representative of a class of labellings is harmless: for objects `X e`
isomorphic to the chosen objects of the classes `l e`, the state space of the extended
surface labelled by `X` is mapped isomorphically onto the summand of the class `l`. -/
theorem exists_linearMap_range_eq_of_iso (l : E → SimpleClass C) (X : E → C)
    (h : ∀ e, Nonempty (X e ≅ (l e).out)) :
    ∃ i : extendedLabelledStateSpace k M o base Y X →ₗ[k] extendedStateSpace k C M o base Y,
      Function.Injective i ∧
        LinearMap.range i = LinearMap.range (DirectSum.lof k (E → SimpleClass C)
          (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l) := by
  obtain ⟨T⟩ := nonempty_linearEquiv_extendedLabelledStateSpace k M o base Y o base Y X
    (fun e => (l e).out) fun f =>
      ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (Classical.choice
        (nonempty_discWord_iso_of_iso (Y f) (leg M o X) (leg M o fun e => (l e).out)
          (fun d => ⟨signedIso (o.1 d) (Classical.choice (h (M.edge d)))⟩) (walk M (base.1 f))))⟩
  have hinj : Function.Injective (DirectSum.lof k (E → SimpleClass C)
      (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l) :=
    DirectSum.of_injective
      (β := fun l : E → SimpleClass C =>
        extendedLabelledStateSpace k M o base Y fun e => (l e).out) l
  refine ⟨(DirectSum.lof k (E → SimpleClass C)
    (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l) ∘ₗ T.toLinearMap,
    hinj.comp T.injective, ?_⟩
  exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range T)

open Classical in
/-- The choice of the first side of every face is harmless up to isomorphism: in a pivotal
category the state spaces for two choices of the first sides of the faces are isomorphic, by
an isomorphism that maps the summand of every class of labellings to the summand of the same
class. For an embedded disc this moves the marked point along its boundary, and the
isomorphism uses the half-braiding of the colour. -/
theorem exists_linearEquiv_base [MonoidalPreadditive C] [MonoidalLinear k C]
    (base' : {b : F → D // ∀ f, M.face (b f) = f}) :
    ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base' Y,
      ∀ (l : E → SimpleClass C)
        (x : extendedLabelledStateSpace k M o base Y fun e => (l e).out),
        T (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l x) ∈
          LinearMap.range (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base' Y fun e => (l e).out) l) := by
  obtain ⟨T, hT⟩ := DirectSum.exists_linearEquiv_lof
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base' Y fun e => (l e).out)
    (Equiv.refl _) fun l => Classical.choice
      (nonempty_linearEquiv_extendedLabelledStateSpace k M o base Y o base' Y _ _ fun f =>
        nonempty_linearEquiv_hom_discWord k M o Y _ f ((base'.2 f).trans (base.2 f).symm))
  exact ⟨T, fun l x => ⟨_, (hT l x).symm⟩⟩

open Classical in
/-- The choice of the orientation of the edges is harmless, and reversing an edge replaces its
label by the dual class: in a multifusion category the state spaces for two orientations are
isomorphic, by an isomorphism that maps the summand of a class `l` to the summand of the class
that agrees with `l` on the edges on which the orientations agree and is the dual class of
`l e` on the edges `e` on which they differ. -/
theorem exists_linearEquiv_orientation [IsMultifusion k C] (o' : Orientation M) :
    ∃ T : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o' base Y,
      ∀ (l : E → SimpleClass C)
        (x : extendedLabelledStateSpace k M o base Y fun e => (l e).out),
        T (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l x) ∈
          LinearMap.range (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o' base Y fun e => (l e).out)
            (fun e => if ∀ d, M.edge d = e → o.1 d = o'.1 d then l e
              else SimpleClass.dual k (l e))) := by
  obtain ⟨T, hT⟩ := DirectSum.exists_linearEquiv_lof
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o base Y fun e => (l e).out)
    (fun l : E → SimpleClass C => extendedLabelledStateSpace k M o' base Y fun e => (l e).out)
    (reverseLabelEquiv k M o o') fun l => Classical.choice
      (nonempty_linearEquiv_extendedLabelledStateSpace k M o base Y o' base Y _ _ fun f =>
        ⟨Linear.homCongr k (Iso.refl (𝟙_ C)) (Classical.choice
          (nonempty_discWord_iso_of_iso (Y f) _ _
            (nonempty_leg_iso_leg_reverseLabel k M o o' l) (walk M (base.1 f))))⟩)
  exact ⟨T, fun l x => ⟨_, (hT l x).symm⟩⟩

end General

section Pointed

open TensorCat.Pointed

variable {k : Type v} [Field k] {G : Type u} [AddCommGroup G] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]

/-- In the pointed category of a bicharacter on a finite commutative group `G`, the dimension
of the state space of an extended surface is the number of labellings of the edges by elements
of `G` such that for every face the labels of its sides, negated on the sides that are not
positive, and the degree of the object under the colour of the face if it is an embedded disc,
add up to zero. -/
theorem finrank_extendedStateSpace_pointed [Finite G] {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center (Pointed b))) :
    Module.finrank k (extendedStateSpace k (Pointed b) M o base Y) =
      Nat.card {c : E → G // ∀ f, ((Y f).elim 0 fun y => y.1.deg) +
        ((walk M (base.1 f)).map fun d =>
          if o.1 d = true then c (M.edge d) else -c (M.edge d)).sum = 0} :=
  StringNet.finrank_extendedStateSpace_pointed M o base Y

/-- The sphere with one embedded disc coloured by an object `y` of the centre of a pointed
category: a labelling `x, u` of the edge from the central vertex and of the loop around the
disc contributes a line when `u = 0` and `y` lies over `u`. So the state space has dimension
`|G|` when `y` lies over zero, and is zero otherwise. -/
theorem finrank_extendedStateSpace_onePuncturedSphere_pointed [Finite G] [DecidableEq G]
    (y : Center (Pointed b)) :
    Module.finrank k (extendedStateSpace k (Pointed b) onePuncturedSphere
        onePuncturedSphereOrientation ⟨![0, 2], by decide⟩ ![none, some y]) =
      if y.1.deg = 0 then Nat.card G else 0 := by
  rw [finrank_extendedStateSpace_pointed]
  have h0 : ∀ c : Fin 2 → G, ((![none, some y] (0 : Fin 2)).elim 0 fun y => y.1.deg) +
      ((walk onePuncturedSphere (![0, 2] 0)).map fun d =>
        if onePuncturedSphereOrientation.1 d = true then c (onePuncturedSphere.edge d)
        else -c (onePuncturedSphere.edge d)).sum = 0 + (c 0 + (c 1 + (-c 0 + 0))) := by
    intro c
    rw [walk_onePuncturedSphere]
    rfl
  have h1 : ∀ c : Fin 2 → G, ((![none, some y] (1 : Fin 2)).elim 0 fun y => y.1.deg) +
      ((walk onePuncturedSphere (![0, 2] 1)).map fun d =>
        if onePuncturedSphereOrientation.1 d = true then c (onePuncturedSphere.edge d)
        else -c (onePuncturedSphere.edge d)).sum = y.1.deg + (-c 1 + 0) := by
    intro c
    rw [walk_onePuncturedSphere]
    rfl
  have hiff : ∀ c : Fin 2 → G,
      (∀ f : Fin 2, ((![none, some y] f).elim 0 fun y => y.1.deg) +
        ((walk onePuncturedSphere (![0, 2] f)).map fun d =>
          if onePuncturedSphereOrientation.1 d = true then c (onePuncturedSphere.edge d)
          else -c (onePuncturedSphere.edge d)).sum = 0) ↔ c 1 = 0 ∧ y.1.deg = c 1 := by
    intro c
    rw [Fin.forall_fin_two, h0, h1]
    refine and_congr ?_ ?_
    · have e : 0 + (c 0 + (c 1 + (-c 0 + 0))) = c 1 := by abel
      rw [e]
    · rw [add_zero, ← sub_eq_add_neg, sub_eq_zero]
  simp only [hiff]
  split_ifs with hy
  · refine Nat.card_congr ⟨fun c => c.1 0, fun g => ⟨![g, 0], rfl, hy⟩, fun c => ?_,
      fun g => rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact c.2.1.symm
  · have : IsEmpty {c : Fin 2 → G // c 1 = 0 ∧ y.1.deg = c 1} :=
      ⟨fun c => hy (c.2.2.trans c.2.1)⟩
    exact Nat.card_of_isEmpty

/-- The sphere with two embedded discs coloured by objects `y₁`, `y₂` of the centre of a
pointed category: a labelling `x₁, u₁, x₂, u₂` contributes a line when `u₁ + u₂ = 0` and
`y₁`, `y₂` lie over `u₁`, `u₂`. So the state space has dimension `|G|²` when `y₁` and `y₂` lie
over opposite elements of `G`, and is zero otherwise. -/
theorem finrank_extendedStateSpace_twoPuncturedSphere_pointed [Finite G] [DecidableEq G]
    (y₁ y₂ : Center (Pointed b)) :
    Module.finrank k (extendedStateSpace k (Pointed b) twoPuncturedSphere
        twoPuncturedSphereOrientation ⟨![0, 2, 6], by decide⟩ ![none, some y₁, some y₂]) =
      if y₁.1.deg + y₂.1.deg = 0 then Nat.card G ^ 2 else 0 := by
  rw [finrank_extendedStateSpace_pointed]
  have h0 : ∀ c : Fin 4 → G, ((![none, some y₁, some y₂] (0 : Fin 3)).elim 0 fun y => y.1.deg) +
      ((walk twoPuncturedSphere (![0, 2, 6] 0)).map fun d =>
        if twoPuncturedSphereOrientation.1 d = true then c (twoPuncturedSphere.edge d)
        else -c (twoPuncturedSphere.edge d)).sum =
      0 + (c 0 + (c 1 + (-c 0 + (c 2 + (c 3 + (-c 2 + 0)))))) := by
    intro c
    rw [walk_twoPuncturedSphere]
    rfl
  have h1 : ∀ c : Fin 4 → G, ((![none, some y₁, some y₂] (1 : Fin 3)).elim 0 fun y => y.1.deg) +
      ((walk twoPuncturedSphere (![0, 2, 6] 1)).map fun d =>
        if twoPuncturedSphereOrientation.1 d = true then c (twoPuncturedSphere.edge d)
        else -c (twoPuncturedSphere.edge d)).sum = y₁.1.deg + (-c 1 + 0) := by
    intro c
    rw [walk_twoPuncturedSphere]
    rfl
  have h2 : ∀ c : Fin 4 → G, ((![none, some y₁, some y₂] (2 : Fin 3)).elim 0 fun y => y.1.deg) +
      ((walk twoPuncturedSphere (![0, 2, 6] 2)).map fun d =>
        if twoPuncturedSphereOrientation.1 d = true then c (twoPuncturedSphere.edge d)
        else -c (twoPuncturedSphere.edge d)).sum = y₂.1.deg + (-c 3 + 0) := by
    intro c
    rw [walk_twoPuncturedSphere]
    rfl
  have hiff : ∀ c : Fin 4 → G,
      (∀ f : Fin 3, ((![none, some y₁, some y₂] f).elim 0 fun y => y.1.deg) +
        ((walk twoPuncturedSphere (![0, 2, 6] f)).map fun d =>
          if twoPuncturedSphereOrientation.1 d = true then c (twoPuncturedSphere.edge d)
          else -c (twoPuncturedSphere.edge d)).sum = 0) ↔
        c 1 + c 3 = 0 ∧ y₁.1.deg = c 1 ∧ y₂.1.deg = c 3 := by
    intro c
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [h0]
      have e : 0 + (c 0 + (c 1 + (-c 0 + (c 2 + (c 3 + (-c 2 + 0)))))) = c 1 + c 3 := by abel
      rw [e]
    · rw [show (Fin.succ 0 : Fin 3) = 1 from rfl, h1, add_zero, ← sub_eq_add_neg, sub_eq_zero]
    · rw [show (Fin.succ 1 : Fin 3) = 2 from rfl, h2, add_zero, ← sub_eq_add_neg, sub_eq_zero]
  simp only [hiff]
  split_ifs with hy
  · rw [sq, ← Nat.card_prod]
    refine Nat.card_congr ⟨fun c => (c.1 0, c.1 2),
      fun p => ⟨![p.1, y₁.1.deg, p.2, y₂.1.deg], hy, rfl, rfl⟩, fun c => ?_, fun p => rfl⟩
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact c.2.2.1
    · rfl
    · exact c.2.2.2
  · have : IsEmpty {c : Fin 4 → G // c 1 + c 3 = 0 ∧ y₁.1.deg = c 1 ∧ y₂.1.deg = c 3} :=
      ⟨fun c => hy ((congrArg₂ (· + ·) c.2.2.1 c.2.2.2).trans c.2.1)⟩
    exact Nat.card_of_isEmpty

/-- Every element `g` of `G` lies under objects of the centre, one for every character of `G`
with values in the units of `k`. With such a colour over `g` the sphere with one embedded disc
has a state space of dimension `|G|` when `g = 0`, and zero otherwise. -/
theorem finrank_extendedStateSpace_onePuncturedSphere_centerObj [Finite G] [DecidableEq G]
    (g : G) (χ : G → kˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    Module.finrank k (extendedStateSpace k (Pointed b) onePuncturedSphere
        onePuncturedSphereOrientation ⟨![0, 2], by decide⟩ ![none, some (centerObj g χ hχ)]) =
      if g = 0 then Nat.card G else 0 :=
  finrank_extendedStateSpace_onePuncturedSphere_pointed (centerObj g χ hχ)

end Pointed

/-! ### Functoriality in the colours -/

section Functorial

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The state space is a functor of the colours of the embedded discs: morphisms
`h f : y f ⟶ y' f` of the Drinfeld centre induce linear maps that compose the vertex of every
disc with `h f` on the leg of the disc, send identities to the identity and composites to
composites. -/
theorem exists_functorial_linearMap :
    ∃ Φ : ∀ {y y' : F → Center C} (_ : ∀ f, y f ⟶ y' f),
        extendedStateSpace k C M o base (fun f => some (y f)) →ₗ[k]
          extendedStateSpace k C M o base (fun f => some (y' f)),
      (∀ {y y' : F → Center C} (h : ∀ f, y f ⟶ y' f) (l : E → SimpleClass C),
        Φ h ∘ₗ discLabelIncl k M o base (fun f => some (y f)) l =
          discLabelIncl k M o base (fun f => some (y' f)) l ∘ₗ
            PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
              ((h f).f ▷ boundaryWord M o base.1 (fun e => (l e).out) f)) ∧
      (∀ y : F → Center C, Φ (fun f => 𝟙 (y f)) = LinearMap.id) ∧
      ∀ {y y' y'' : F → Center C} (h : ∀ f, y f ⟶ y' f) (g : ∀ f, y' f ⟶ y'' f),
        Φ (fun f => h f ≫ g f) = Φ g ∘ₗ Φ h := by
  refine ⟨fun {y y'} h => extendedStateSpaceMap k M o base (Y := fun f => some (y f))
      (Y' := fun f => some (y' f)) h, fun {y y'} h => extendedStateSpaceMap_comp_discLabelIncl k
        M o base (Y := fun f => some (y f)) (Y' := fun f => some (y' f)) h, fun y => ?_,
    fun {y y' y''} h g => ?_⟩
  · refine discLabelIncl_hom_ext k M o base _ fun l x => ?_
    refine (extendedStateSpaceMap_discLabelIncl k M o base (Y := fun f => some (y f))
      (Y' := fun f => some (y f)) (fun f => 𝟙 (y f)) l x).trans
        (congrArg (discLabelIncl k M o base (fun f => some (y f)) l) ?_)
    have hid : (fun f => Linear.rightComp k (𝟙_ C) ((𝟙 (y f) : y f ⟶ y f).f ▷
        boundaryWord M o base.1 (fun e => (l e).out) f)) = fun f => LinearMap.id := by
      funext f
      ext ψ
      simp
    exact (LinearMap.congr_fun (congrArg PiTensorProduct.map hid) x).trans
      (LinearMap.congr_fun PiTensorProduct.map_id x)
  · refine discLabelIncl_hom_ext k M o base _ fun l x => ?_
    refine ((extendedStateSpaceMap_discLabelIncl k M o base (Y := fun f => some (y f))
      (Y' := fun f => some (y'' f)) (fun f => h f ≫ g f) l x).trans
        (congrArg (discLabelIncl k M o base (fun f => some (y'' f)) l) ?_)).trans
      (((congrArg (extendedStateSpaceMap k M o base (Y := fun f => some (y' f))
          (Y' := fun f => some (y'' f)) g)
        (extendedStateSpaceMap_discLabelIncl k M o base (Y := fun f => some (y f))
          (Y' := fun f => some (y' f)) h l x))).trans
        (extendedStateSpaceMap_discLabelIncl k M o base (Y := fun f => some (y' f))
          (Y' := fun f => some (y'' f)) g l _)).symm
    have hcomp : (fun f => Linear.rightComp k (𝟙_ C) ((h f ≫ g f).f ▷
        boundaryWord M o base.1 (fun e => (l e).out) f)) = fun f =>
        Linear.rightComp k (𝟙_ C) ((g f).f ▷ boundaryWord M o base.1 (fun e => (l e).out) f) ∘ₗ
          Linear.rightComp k (𝟙_ C)
            ((h f).f ▷ boundaryWord M o base.1 (fun e => (l e).out) f) := by
      funext f
      ext ψ
      simp [Category.assoc]
    exact (LinearMap.congr_fun (congrArg PiTensorProduct.map hcomp) x).trans
      (LinearMap.congr_fun (PiTensorProduct.map_comp _ _) x)

end Functorial

/-! ### The sphere with one embedded disc -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- The example of the sphere with one embedded disc: the state space for the colour `y` has
the dimension of `⊕ₓ Hom(1, x ⊗ y ⊗ x*)`, the sum over the classes `x` of simple objects. -/
theorem finrank_extendedStateSpace_onePuncturedSphere [Fintype (SimpleClass C)] (y : Center C) :
    Module.finrank k (extendedStateSpace k C onePuncturedSphere onePuncturedSphereOrientation
        ⟨![0, 2], by decide⟩ ![none, some y]) =
      ∑ x : SimpleClass C, Module.finrank k (𝟙_ C ⟶ x.out ⊗ y.1 ⊗ ((x.out)ᘁ : C)) :=
  StringNet.finrank_extendedStateSpace_onePuncturedSphere k y

end Fusion

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Finite G]
  [DecidableEq G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- For graded vector spaces of a finite group `G`, which need not be commutative, and an
object `y` of the centre over the degree `g`, the sphere with one embedded disc coloured by `y`
has a state space of dimension `|G|` when `g = 1`, and zero otherwise. -/
theorem finrank_extendedStateSpace_onePuncturedSphere_vecG (y : Center (VecG k ω)) (g : G)
    (hy : Nonempty (y.1 ≅ single k ω g)) :
    Module.finrank k (extendedStateSpace k (VecG k ω) onePuncturedSphere
        onePuncturedSphereOrientation ⟨![0, 2], by decide⟩ ![none, some y]) =
      if g = 1 then Nat.card G else 0 := by
  classical
  have := Fintype.ofFinite G
  let _ : Fintype (SimpleClass (VecG k ω)) := Fintype.ofEquiv G (simpleClassEquiv k ω)
  rw [finrank_extendedStateSpace_onePuncturedSphere, ← (simpleClassEquiv k ω).sum_comp]
  have hx : ∀ x : G, Module.finrank k (𝟙_ (VecG k ω) ⟶ (simpleClassEquiv k ω x).out ⊗ y.1 ⊗
      (((simpleClassEquiv k ω x).out)ᘁ : VecG k ω)) = if g = 1 then 1 else 0 := by
    intro x
    have h := finrank_unit_hom_listObj (k := k) (ω := ω)
      (![(simpleClassEquiv k ω x).out, y.1,
        (((simpleClassEquiv k ω x).out)ᘁ : VecG k ω)] : Fin 3 → VecG k ω) ![x, g, x⁻¹]
      (fun i => by
        have hc : classDeg k ω (simpleClassEquiv k ω x) = x := Equiv.symm_apply_apply _ _
        fin_cases i
        · obtain ⟨e⟩ := nonempty_out_iso_single_classDeg (simpleClassEquiv k ω x)
          exact ⟨e ≪≫ eqToIso (by simp [hc])⟩
        · exact hy
        · obtain ⟨e⟩ := nonempty_signed_out_iso_single false (simpleClassEquiv k ω x)
          exact ⟨e ≪≫ eqToIso (by simp [hc])⟩) [0, 1, 2]
    refine ((Linear.homCongr k (Iso.refl (𝟙_ (VecG k ω))) (Iso.refl _ ⊗ᵢ (Iso.refl _ ⊗ᵢ
      (ρ_ (((simpleClassEquiv k ω x).out)ᘁ : VecG k ω)).symm))).finrank_eq.trans h).trans ?_
    refine if_congr ?_ rfl rfl
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    show x * (g * x⁻¹) = 1 ↔ g = 1
    exact ⟨fun h => by simpa [mul_assoc] using congrArg (fun z => x⁻¹ * z * x) h,
      fun h => by simp [h]⟩
  simp only [hx]
  split_ifs with h
  · simp [Nat.card_eq_fintype_card]
  · simp

end VecG

/-! ### Pivotal structures on pointed categories -/

section Constructed

open TensorCat.Pointed

variable {k : Type v} [Field k] {G : Type u} [AddCommGroup G] [Finite G] [DecidableEq G]
  (b : Bicharacter G k) (κ : G → kˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)

/-- With the pivotal structure of a character `κ`, for every element `g` and every character
`χ`: the sphere with one embedded disc coloured by the object of the centre of `g` and `χ` has
dimension `|G|` when `g = 0` and zero otherwise, and the sphere with two, coloured over `g`
and `g'`, has dimension `|G|²` when `g + g' = 0` and zero otherwise. -/
theorem finrank_extendedStateSpace_puncturedSpheres_pivotalOfCharacter (g g' : G) (χ χ' : G → kˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) (hχ' : ∀ u v, χ' (u + v) = χ' u * χ' v) :
    letI : PivotalCategoryB (Pointed b) := pivotalOfCharacter κ hκ
    Module.finrank k (extendedStateSpace k (Pointed b) onePuncturedSphere
        onePuncturedSphereOrientation ⟨![0, 2], by decide⟩ ![none, some (centerObj g χ hχ)]) =
      (if g = 0 then Nat.card G else 0) ∧
    Module.finrank k (extendedStateSpace k (Pointed b) twoPuncturedSphere
        twoPuncturedSphereOrientation ⟨![0, 2, 6], by decide⟩
        ![none, some (centerObj g χ hχ), some (centerObj g' χ' hχ')]) =
      if g + g' = 0 then Nat.card G ^ 2 else 0 :=
  letI : PivotalCategoryB (Pointed b) := pivotalOfCharacter κ hκ
  ⟨finrank_extendedStateSpace_onePuncturedSphere_centerObj g χ hχ,
    finrank_extendedStateSpace_twoPuncturedSphere_pointed _ _⟩

/-- The group with two elements over the rationals: the sphere with one embedded disc has a
plane over the element `0` and nothing over `1`, and the sphere with two discs over `1` has
dimension four. -/
theorem finrank_extendedStateSpace_zmodTwo :
    let b : Bicharacter (ZMod 2) ℚ :=
      ⟨fun _ _ => 1, fun _ _ _ => (mul_one 1).symm, fun _ _ _ => (mul_one 1).symm⟩
    letI : PivotalCategoryB (Pointed b) :=
      pivotalOfCharacter (fun _ => 1) fun _ _ => (mul_one 1).symm
    let y : ZMod 2 → Center (Pointed b) :=
      fun g => centerObj g (fun _ => 1) fun _ _ => (mul_one 1).symm
    Module.finrank ℚ (extendedStateSpace ℚ (Pointed b) onePuncturedSphere
        onePuncturedSphereOrientation ⟨![0, 2], by decide⟩ ![none, some (y 0)]) = 2 ∧
      Module.finrank ℚ (extendedStateSpace ℚ (Pointed b) onePuncturedSphere
        onePuncturedSphereOrientation ⟨![0, 2], by decide⟩ ![none, some (y 1)]) = 0 ∧
      Module.finrank ℚ (extendedStateSpace ℚ (Pointed b) twoPuncturedSphere
        twoPuncturedSphereOrientation ⟨![0, 2, 6], by decide⟩
        ![none, some (y 1), some (y 1)]) = 4 := by
  intro b
  let : PivotalCategoryB (Pointed b) :=
    pivotalOfCharacter (fun _ => 1) fun _ _ => (mul_one 1).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_extendedStateSpace_onePuncturedSphere_centerObj, if_pos rfl, Nat.card_zmod]
  · rw [finrank_extendedStateSpace_onePuncturedSphere_centerObj, if_neg (by decide)]
  · rw [finrank_extendedStateSpace_twoPuncturedSphere_pointed, if_pos (by decide), Nat.card_zmod]
    rfl

end Constructed

section Duality

open TensorCat.Pointed

variable {k : Type v} [Field k] {G : Type u} [AddCommGroup G] [Finite G] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- Colours over opposite elements give state spaces of the same dimension, as the state space
for the dual colours is dual to the state space. -/
theorem finrank_extendedStateSpace_pointed_neg (Y Y' : F → Option (Center (Pointed b)))
    (h : ∀ f, ((Y' f).elim 0 fun y => y.1.deg) = -((Y f).elim 0 fun y => y.1.deg)) :
    Module.finrank k (extendedStateSpace k (Pointed b) M o base Y') =
      Module.finrank k (extendedStateSpace k (Pointed b) M o base Y) := by
  rw [finrank_extendedStateSpace_pointed, finrank_extendedStateSpace_pointed]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.neg (E → G)) fun c => forall_congr' fun f => ?_)
  have hneg : ∀ L : List D, (L.map fun d =>
      if o.1 d = true then (Equiv.neg (E → G) c) (M.edge d)
      else -(Equiv.neg (E → G) c) (M.edge d)).sum =
      -(L.map fun d => if o.1 d = true then c (M.edge d) else -c (M.edge d)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, neg_add, ih]
      congr 1
      split_ifs <;> simp
  rw [h f, hneg, ← neg_eq_zero, neg_add, neg_neg]

end Duality

end ExtendedStateSpaceSanity

end StringNet
