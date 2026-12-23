import Canon.StringNet.ExtendedTuraevViroSpace
import Canon.StringNet.TuraevViroSpace
import Canon.Lemmas.StringNet.CylinderRange
import Canon.Lemmas.StringNet.ExtendedCylinderColour
import Canon.Lemmas.StringNet.ExtendedCylinderRange
import Canon.Lemmas.StringNet.ExtendedGroundStates

/-!
# Tests for the Turaev–Viro space of an extended surface

* No discs. For an extended surface without embedded discs the Turaev–Viro space is the
  Turaev–Viro space of the surface, `StringNet.turaevViroSpace`.
* The image of the cylinder operator. Every value of the operator lies in the space; for
  embedded discs coloured by the unit object of the Drinfeld centre, the space consists of the
  vectors that the operator fixes, and the removal of the discs carries it onto the Turaev–Viro
  space of the surface without discs.
* The choice of the square roots of the dimensions is harmless: two choices give spaces that
  correspond under an automorphism of the state space acting by signs on the summands of the
  labellings.
* The sphere with embedded discs, for the graded vector spaces of a finite group `G`. A
  character `χ` of `G` gives a half-braiding of the unit object, an object of the Drinfeld
  centre. For the sphere with one embedded disc of this colour the Turaev–Viro space is a line
  if `χ` is trivial and zero otherwise, inside a state space that is a line: the morphisms
  from the unit object of the centre to the colour; so the space is a proper subspace of the
  state space in general. For two embedded discs, coloured by `χ₀` and `χ₁`, it is the whole
  state space if `χ₀ * χ₁` is trivial and zero otherwise.
* Discs coloured over any object. For two colourings with the same embedded discs and
  isomorphic colours, over any objects of the category, an isomorphism of the state spaces
  carries the Turaev–Viro space of the first onto that of the second. For the graded vector
  spaces of a finite group and the sphere with one embedded disc coloured by the tensor
  product, in the Drinfeld centre, of two characters `χ₀` and `χ₁`, an object over `𝟙 ⊗ 𝟙`,
  the Turaev–Viro space is the whole state space, a line, if `χ₀ * χ₁` is trivial, and zero
  otherwise. For a disc coloured by any object of the Drinfeld centre of which a character `χ`
  is a retract, the Turaev–Viro space is not zero if `χ` is trivial and not the whole state
  space if `χ` is not trivial; for a group with a nontrivial character, some colour over a
  direct sum of two copies of the unit object gives a Turaev–Viro space that is a line,
  neither zero nor the whole state space, the space of the vectors fixed by the cylinder
  operator.
* `A² = A`. For discs coloured by any objects of the Drinfeld centre, on any cell
  decomposition, the cylinder operator fixes each of its values, so that the Turaev–Viro space
  consists of the vectors that the operator fixes and is a complement of the kernel of the
  operator in the state space.
* String nets. The Turaev–Viro space of an extended surface is isomorphic to the string-net
  space of the surface whose boundary values are the left duals of the colours of the discs,
  and the string-net space for the boundary values `Y` to the Turaev–Viro space for the right
  duals of `Y` (Kirillov, Theorem 7.3).
-/

namespace StringNet

namespace ExtendedTuraevViroSpaceSanity

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB CombinatorialMapB
open scoped TensorProduct

universe w v u t

/-- The choices of square roots of the dimensions of the chosen simple objects. -/
abbrev DimRoots (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] : Type _ :=
  {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out}

/-! ### The image of the cylinder operator -/

section Image

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- For an extended surface without embedded discs the Turaev–Viro space is the Turaev–Viro
space of the surface, whose square roots are `1` for the unit object and the same for dual
objects. -/
theorem extendedTuraevViroSpace_none
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    (extendedTuraevViroSpace k M o base (fun _ => none) ⟨r.1, r.2.1⟩ :
      Submodule k (stateSpace k C M o base)) = turaevViroSpace k M o base r :=
  rfl

/-- Every value of the cylinder operator lies in the Turaev–Viro space. -/
theorem cylinderOperator_apply_mem_extendedTuraevViroSpace
    (Y : F → Option (Center C)) (r : DimRoots k C) (x : extendedStateSpace k C M o base Y) :
    TuraevViro.cylinderOperator k M o base Y r x ∈ extendedTuraevViroSpace k M o base Y r :=
  LinearMap.mem_range_self _ x

/-- For embedded discs coloured by the unit object of the Drinfeld centre, the Turaev–Viro space
is the space of the vectors that the cylinder operator fixes. -/
theorem mem_extendedTuraevViroSpace_iff (Y : F → Option (Center C))
    (hY : ∀ f, Y f = none ∨ Y f = some (𝟙_ (Center C))) (r : DimRoots k C)
    (x : extendedStateSpace k C M o base Y) :
    x ∈ extendedTuraevViroSpace k M o base Y r ↔
      TuraevViro.cylinderOperator k M o base Y r x = x :=
  mem_range_cylinderOperator_iff_of_unit k M o base Y hY r x

/-- Embedded discs coloured by the unit object of the Drinfeld centre can be removed: an
isomorphism of the state space of the extended surface with the state space of the surface
without discs carries the Turaev–Viro space onto the Turaev–Viro space of the surface. -/
theorem exists_linearEquiv_map_extendedTuraevViroSpace (Y : F → Option (Center C))
    (hY : ∀ f, Y f = none ∨ Y f = some (𝟙_ (Center C)))
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    ∃ Φ : extendedStateSpace k C M o base Y ≃ₗ[k] stateSpace k C M o base,
      (extendedTuraevViroSpace k M o base Y ⟨r.1, r.2.1⟩).map Φ.toLinearMap =
        turaevViroSpace k M o base r :=
  exists_linearEquiv_map_range_cylinderOperator_unit k M o base Y hY ⟨r.1, r.2.1⟩

/-- The choice of the square roots is harmless: for two choices `r` and `r'` of square roots of
the dimensions, an automorphism of the state space that multiplies the summand of every
labelling of the edges by a sign carries the Turaev–Viro space for `r` onto the Turaev–Viro
space for `r'`. -/
theorem exists_map_extendedTuraevViroSpace_eq (Y : F → Option (Center C))
    (r r' : DimRoots k C) :
    ∃ S : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y,
      (∀ (l : E → SimpleClass C)
        (y : ⨂[k] f : F, (𝟙_ C ⟶
          discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))),
        S (discLabelIncl k M o base Y l y) = discLabelIncl k M o base Y l y ∨
          S (discLabelIncl k M o base Y l y) = -discLabelIncl k M o base Y l y) ∧
      (extendedTuraevViroSpace k M o base Y r).map S.toLinearMap =
        extendedTuraevViroSpace k M o base Y r' :=
  exists_linearEquiv_map_range_cylinderOperator_roots k M o base Y r r'

end Image

/-! ### Graded vector spaces -/

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- The half-braiding `β` of the unit object of the graded vector spaces of `G` is that of the
character `χ`: it is `χ g` times the unit isomorphisms at the one-dimensional object of degree
`g`, for all `g`. With it the unit object is the object of the Drinfeld centre that
corresponds to the one-dimensional representation `χ` of `G`. -/
abbrev CharacterBraiding (χ : G →* kˣ) (β : HalfBraiding (𝟙_ (VecG k ω))) : Prop :=
  ∀ g : G, (β.β (single k ω g)).hom =
    ((χ g : kˣ) : k) • ((λ_ (single k ω g)).hom ≫ (ρ_ (single k ω g)).inv)

/-- **The sphere with one embedded disc.**  For graded vector spaces of a finite group `G`, on
the sphere with one vertex whose first face is an embedded disc coloured by the unit object
with the half-braiding of a character `χ` of `G`, the Turaev–Viro space is the whole state
space if `χ` is trivial and zero otherwise. -/
theorem extendedTuraevViroSpace_loopSphere_vecG_disc (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω))) (hβ : CharacterBraiding ω χ β)
    (r : DimRoots k (VecG k ω)) :
    (χ = 1 → extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some ⟨𝟙_ (VecG k ω), β⟩, none] r = ⊤) ∧
    (χ ≠ 1 → extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some ⟨𝟙_ (VecG k ω), β⟩, none] r = ⊥) :=
  range_cylinderOperator_loopSphere_vecG_disc ω χ β hβ r

/-- The Turaev–Viro space of the sphere with one embedded disc coloured by the unit object with
the half-braiding of a character `χ` of a finite group `G`, for graded vector spaces, has
dimension `1` if `χ` is trivial and `0` otherwise: the dimension of the space of morphisms from
the unit object of the Drinfeld centre to the colour of the disc. -/
theorem finrank_extendedTuraevViroSpace_loopSphere_vecG_disc (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω))) (hβ : CharacterBraiding ω χ β)
    (r : DimRoots k (VecG k ω)) :
    (χ = 1 → Module.finrank k (extendedTuraevViroSpace k loopSphere loopSphereOrientation
      ⟨id, by decide⟩ ![some ⟨𝟙_ (VecG k ω), β⟩, none] r) = 1) ∧
    (χ ≠ 1 → Module.finrank k (extendedTuraevViroSpace k loopSphere loopSphereOrientation
      ⟨id, by decide⟩ ![some ⟨𝟙_ (VecG k ω), β⟩, none] r) = 0) :=
  finrank_range_cylinderOperator_loopSphere_vecG_disc ω χ β hβ r

/-- **The sphere with two embedded discs.**  For graded vector spaces of a finite group `G`, on
the sphere with one vertex whose two faces are embedded discs coloured by the unit object with
the half-braidings of characters `χ₀` and `χ₁` of `G`, the Turaev–Viro space is the whole state
space if `χ₀ * χ₁` is trivial and zero otherwise. -/
theorem extendedTuraevViroSpace_loopSphere_vecG_two_discs (χ₀ χ₁ : G →* kˣ)
    (β₀ β₁ : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₀ : CharacterBraiding ω χ₀ β₀) (hβ₁ : CharacterBraiding ω χ₁ β₁)
    (r : DimRoots k (VecG k ω)) :
    (χ₀ * χ₁ = 1 → extendedTuraevViroSpace k loopSphere loopSphereOrientation
      ⟨id, by decide⟩ ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] r = ⊤) ∧
    (χ₀ * χ₁ ≠ 1 → extendedTuraevViroSpace k loopSphere loopSphereOrientation
      ⟨id, by decide⟩ ![some ⟨𝟙_ (VecG k ω), β₀⟩, some ⟨𝟙_ (VecG k ω), β₁⟩] r = ⊥) :=
  range_cylinderOperator_loopSphere_vecG_two_discs ω χ₀ χ₁ β₀ β₁ hβ₀ hβ₁ r

/-- **The Turaev–Viro space is a proper subspace of the state space in general.**  For graded
vector spaces of a finite group `G` and a character `χ` of `G` that is not trivial, the unit
object has a half-braiding that is `χ g` times the unit isomorphisms at the one-dimensional
object of degree `g`, and for the sphere with one embedded disc of this colour the
Turaev–Viro space is not the whole state space. -/
theorem exists_halfBraiding_extendedTuraevViroSpace_ne_top (χ : G →* kˣ) (hχ : χ ≠ 1)
    (r : DimRoots k (VecG k ω)) :
    ∃ β : HalfBraiding (𝟙_ (VecG k ω)), CharacterBraiding ω χ β ∧
      extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
        ![some ⟨𝟙_ (VecG k ω), β⟩, none] r ≠ ⊤ :=
  exists_halfBraiding_range_cylinderOperator_loopSphere_ne_top ω χ hχ r

end VecG

/-! ### Discs coloured over any object -/

section Colour

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- **Isomorphic colours give corresponding Turaev–Viro spaces.**  Let `Y` and `Y'` be two
colourings of an extended surface with the same embedded discs, the two colours of every disc
isomorphic objects of the Drinfeld centre, over any objects of `C`. Then an isomorphism of the
state spaces carries the Turaev–Viro space for `Y` onto the Turaev–Viro space for `Y'`. -/
theorem exists_linearEquiv_map_extendedTuraevViroSpace_of_iso (Y Y' : F → Option (Center C))
    (hY : ∀ f, (Y f = none ∧ Y' f = none) ∨
      ∃ y y' : Center C, Y f = some y ∧ Y' f = some y' ∧ Nonempty (y ≅ y'))
    (r : DimRoots k C) :
    ∃ Φ : extendedStateSpace k C M o base Y ≃ₗ[k] extendedStateSpace k C M o base Y',
      (extendedTuraevViroSpace k M o base Y r).map Φ.toLinearMap =
        extendedTuraevViroSpace k M o base Y' r :=
  exists_linearEquiv_map_range_cylinderOperator_of_nonempty_iso k M o base Y Y' hY r

end Colour

section VecGColour

open TensorCat.VecG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- **A disc coloured by a tensor product.**  For graded vector spaces of a finite group `G`,
let the first face of the sphere with one vertex be an embedded disc coloured by the tensor
product, in the Drinfeld centre, of the unit object with the half-braiding of a character `χ₀`
and the unit object with the half-braiding of a character `χ₁`: an object over `𝟙 ⊗ 𝟙` whose
half-braiding crosses a strand with the two factors in turn. The Turaev–Viro space is the
whole state space, of dimension `1`, if `χ₀ * χ₁` is trivial, and zero otherwise. -/
theorem extendedTuraevViroSpace_loopSphere_vecG_disc_tensor (χ₀ χ₁ : G →* kˣ)
    (β₀ β₁ : HalfBraiding (𝟙_ (VecG k ω)))
    (hβ₀ : CharacterBraiding ω χ₀ β₀) (hβ₁ : CharacterBraiding ω χ₁ β₁)
    (r : DimRoots k (VecG k ω)) :
    (χ₀ * χ₁ = 1 → extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
        ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r = ⊤ ∧
      Module.finrank k (extendedTuraevViroSpace k loopSphere loopSphereOrientation
        ⟨id, by decide⟩ ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r) = 1) ∧
    (χ₀ * χ₁ ≠ 1 → extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some (⟨𝟙_ (VecG k ω), β₀⟩ ⊗ ⟨𝟙_ (VecG k ω), β₁⟩), none] r = ⊥) :=
  range_cylinderOperator_loopSphere_vecG_disc_tensor ω χ₀ χ₁ β₀ β₁ hβ₀ hβ₁ r

/-- **A colour with a character as a retract.**  For graded vector spaces of a finite group
`G`, let the first face of the sphere with one vertex be an embedded disc coloured by any
object `y` of the Drinfeld centre, over any object of the category, of which the unit object
with the half-braiding of a character `χ` is a retract. Then the Turaev–Viro space is not zero
if `χ` is trivial, and not the whole state space if `χ` is not trivial: a colour of which the
trivial character and a nontrivial character are both retracts has a Turaev–Viro space that
is neither zero nor the whole state space. -/
theorem extendedTuraevViroSpace_loopSphere_vecG_disc_of_retract (χ : G →* kˣ)
    (β : HalfBraiding (𝟙_ (VecG k ω))) (hβ : CharacterBraiding ω χ β)
    (y : Center (VecG k ω)) (ψ : Quiver.Hom (V := Center (VecG k ω)) ⟨𝟙_ (VecG k ω), β⟩ y)
    (π : y ⟶ ⟨𝟙_ (VecG k ω), β⟩) (h : ψ ≫ π = 𝟙 _) (r : DimRoots k (VecG k ω)) :
    (χ = 1 → extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some y, none] r ≠ ⊥) ∧
    (χ ≠ 1 → extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
      ![some y, none] r ≠ ⊤) :=
  range_cylinderOperator_loopSphere_vecG_disc_ne_of_retract ω χ β hβ y ψ π h r

/-- **A colour over a direct sum.**  For graded vector spaces of a finite group `G` with a
character that is not trivial, some object `y` of the Drinfeld centre lies over a direct sum
of two copies of the unit object, and on the sphere with one vertex whose first face is an
embedded disc coloured by `y` the Turaev–Viro space is a line, neither zero nor the whole
state space, and is the space of the vectors fixed by the cylinder operator. -/
theorem exists_extendedTuraevViroSpace_loopSphere_vecG_disc_ne_bot_ne_top (χ : G →* kˣ)
    (hχ : χ ≠ 1) (r : DimRoots k (VecG k ω)) :
    ∃ (c : Limits.BinaryBicone (𝟙_ (VecG k ω)) (𝟙_ (VecG k ω))) (y : Center (VecG k ω)),
      Nonempty c.IsBilimit ∧ y.1 = c.pt ∧
      extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
        ![some y, none] r ≠ ⊥ ∧
      extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
        ![some y, none] r ≠ ⊤ ∧
      Module.finrank k (extendedTuraevViroSpace k loopSphere loopSphereOrientation
        ⟨id, by decide⟩ ![some y, none] r) = 1 ∧
      extendedTuraevViroSpace k loopSphere loopSphereOrientation ⟨id, by decide⟩
          ![some y, none] r =
        LinearMap.eqLocus (TuraevViro.cylinderOperator k loopSphere loopSphereOrientation
          ⟨id, by decide⟩ ![some y, none] r) LinearMap.id := by
  obtain ⟨c, y, hc, hy, hA, h0, h1, hr⟩ :=
    exists_cylinderOperator_loopSphere_vecG_disc_comp_self ω χ hχ r
  exact ⟨c, y, hc, hy, h0, h1, hr, Submodule.ext fun x =>
    ⟨fun ⟨z, hz⟩ => hz ▸ LinearMap.congr_fun hA z, fun hx => ⟨x, hx⟩⟩⟩

end VecGColour

/-! ### The cylinder operator is a projector onto the space -/

section Projector

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- **`A² = A`.**  For embedded discs coloured by any objects of the Drinfeld centre, the
cylinder operator fixes every vector of the Turaev–Viro space: applied twice it gives what it
gives applied once. -/
theorem cylinderOperator_apply_of_mem (Y : F → Option (Center C)) (r : DimRoots k C)
    (x : extendedStateSpace k C M o base Y) (hx : x ∈ extendedTuraevViroSpace k M o base Y r) :
    TuraevViro.cylinderOperator k M o base Y r x = x :=
  (StringNet.mem_extendedTuraevViroSpace_iff k M o base Y r x).1 hx

/-- For embedded discs coloured by any objects of the Drinfeld centre, the Turaev–Viro space is
the space of the vectors that the cylinder operator fixes. -/
theorem extendedTuraevViroSpace_eq_eqLocus (Y : F → Option (Center C)) (r : DimRoots k C) :
    extendedTuraevViroSpace k M o base Y r =
      LinearMap.eqLocus (TuraevViro.cylinderOperator k M o base Y r) LinearMap.id :=
  Submodule.ext fun x => StringNet.mem_extendedTuraevViroSpace_iff k M o base Y r x

/-- For embedded discs coloured by any objects of the Drinfeld centre, the state space is the
direct sum of the Turaev–Viro space and the kernel of the cylinder operator. -/
theorem isCompl_extendedTuraevViroSpace_ker (Y : F → Option (Center C)) (r : DimRoots k C) :
    IsCompl (extendedTuraevViroSpace k M o base Y r)
      (LinearMap.ker (TuraevViro.cylinderOperator k M o base Y r)) :=
  LinearMap.IsIdempotentElem.isCompl
    (StringNet.cylinderOperator_comp_self k M o base Y r)

/-- **The Turaev–Viro space and string nets** (Kirillov, Theorem 7.3).  The string-net space of
the extended surface with the boundary value `Y f` at the marked point of every embedded disc
`f` is isomorphic to the Turaev–Viro space of the surface whose discs are coloured by the
right duals of the `Y f`. -/
theorem nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace
    (Y : F → Option (DrinfeldCenter C)) (r : DimRoots k C) :
    Nonempty (extendedClosedSpace k C M o base Y ≃ₗ[k]
      extendedTuraevViroSpace k M o base (fun f => (Y f).map fun X => (Xᘁ : DrinfeldCenter C))
        r) :=
  StringNet.nonempty_extendedClosedSpace_linearEquiv_extendedTuraevViroSpace k M o base Y r

/-- For embedded discs coloured by any objects `Y f` of the Drinfeld centre, the Turaev–Viro
space is isomorphic to the string-net space of the extended surface whose boundary values are
the left duals of the `Y f`. -/
theorem nonempty_extendedTuraevViroSpace_linearEquiv_extendedClosedSpace
    (Y : F → Option (DrinfeldCenter C)) (r : DimRoots k C) :
    Nonempty (extendedTuraevViroSpace k M o base Y r ≃ₗ[k]
      extendedClosedSpace k C M o base fun f => (Y f).map fun X => (ᘁX : DrinfeldCenter C)) :=
  StringNet.nonempty_extendedTuraevViroSpace_linearEquiv_extendedClosedSpace_leftDual k M o
    base Y r

end Projector

/-! ### The sphere with one and with two vertices -/

section Spheres

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section General

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (r : DimRoots k C)

/-- Without discs, for any square roots, the space is everything when the state sum of the
cylinder over the surface is onto. -/
theorem extendedTuraevViroSpace_none_eq_top
    (h : LinearMap.range (weightedCylinderSum k M o base.1 r.1) = ⊤) :
    extendedTuraevViroSpace k M o base (fun _ => none) r = ⊤ :=
  h

/-- Without discs, for any square roots, the space is not everything when the state sum of the
cylinder over the surface is not onto. -/
theorem extendedTuraevViroSpace_none_ne_top
    (h : LinearMap.range (weightedCylinderSum k M o base.1 r.1) ≠ ⊤) :
    extendedTuraevViroSpace k M o base (fun _ => none) r ≠ ⊤ :=
  h

/-- Without discs, for any square roots, the dimension of the space is the rank of the state
sum of the cylinder over the surface. -/
theorem finrank_extendedTuraevViroSpace_none :
    Module.finrank k (extendedTuraevViroSpace k M o base (fun _ => none) r) =
      Module.finrank k (LinearMap.range (weightedCylinderSum k M o base.1 r.1)) :=
  rfl

end General

/-- The sphere with one vertex and no embedded disc: for every spherical fusion category the
Turaev–Viro space is the whole state space, a line, whatever the dimensions of the simple
objects are. -/
theorem extendedTuraevViroSpace_loopSphere_none (r : DimRoots k C) :
    extendedTuraevViroSpace k (C := C) loopSphere loopSphereOrientation ⟨id, by decide⟩
      (fun _ => none) r = ⊤ :=
  extendedTuraevViroSpace_none_eq_top k loopSphere loopSphereOrientation ⟨id, by decide⟩ r <|
    (congrArg LinearMap.range (weightedCylinderSum_loopSphere k r.1 fun i =>
      sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 i))).trans LinearMap.range_id

/-- The sphere with two vertices joined by two edges and no embedded disc: the Turaev–Viro space
is a line. -/
theorem finrank_extendedTuraevViroSpace_bigonSphere_none (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true) (r : DimRoots k C) :
    Module.finrank k (extendedTuraevViroSpace k (C := C) bigonSphere o ⟨![0, 1], by decide⟩
      (fun _ => none) r) = 1 :=
  (finrank_extendedTuraevViroSpace_none k bigonSphere o ⟨![0, 1], by decide⟩ r).trans
    (finrank_range_cylinderStateSum_bigonSphere k o ho0 ho3 r)

/-- For graded vector spaces of a nontrivial finite group the line on the sphere with two
vertices is not the whole state space, whose dimension is the order of the group. -/
theorem extendedTuraevViroSpace_bigonSphere_none_vecG_ne_top {G : Type v} [Group G] [Finite G]
    [Nontrivial G] (ω : groupCohomology.mulCocycles₃ G kˣ) (o : Orientation bigonSphere)
    (ho0 : o.1 0 = true) (ho3 : o.1 3 = true) (r : DimRoots k (VecG k ω)) :
    extendedTuraevViroSpace k (C := VecG k ω) bigonSphere o ⟨![0, 1], by decide⟩
      (fun _ => none) r ≠ ⊤ :=
  extendedTuraevViroSpace_none_ne_top k bigonSphere o ⟨![0, 1], by decide⟩ r <|
    range_cylinderStateSum_bigonSphere_vecG_ne_top ω o ho0 ho3 r

end Spheres

end ExtendedTuraevViroSpaceSanity

end StringNet
