import Canon.Skein.Cluster.FockGoncharov.CoordinatePositiveSpace
import Canon.Skein.Cluster.FockGoncharov.PositiveSpace.Sanity
import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# Tests for positive spaces over a coordinate groupoid

* Every change of coordinates `ψ_f` is an isomorphism of `Pos`, with inverse `ψ` of the inverse
  of `f`; its pullback is a bijection between the positive rational functions of the two
  coordinate tori; any two coordinate tori are isomorphic in `Pos`.
* A positive space of `AlgebraicGeometry.PositiveSpace` (connected coordinate groupoid, changes
  of coordinates given as positive birational isomorphisms) is a positive space; the positive
  birational isomorphism is determined by its positive rational map.  The only positive spaces
  that do not arise in this way from a lift of their functor are those with an empty coordinate
  groupoid.
* Examples: the empty positive space; the constant positive spaces; the multiplicative group
  with `ℤ/2` acting by the inversion; the plane torus with two coordinate systems, related by
  `(x, y) ↦ (x, y (1 + x))`.
* Non-examples: two coordinate systems without any change of coordinates between them; the
  substitution `x ↦ -x`, which is not a positive rational map.
-/

namespace AlgebraicGeometry.CoordinatePositiveSpaceSanity

open CategoryTheory

universe u

/-! ### Changes of coordinates -/

/-- The change of coordinates of an identity is the identity. -/
theorem map_id (X : CoordinatePositiveSpace.{u}) (α : X.G) :
    X.ψ.map (𝟙 α) = 𝟙 (X.ψ.obj α) :=
  X.ψ.map_id α

/-- Changes of coordinates compose: `ψ_{f ≫ g}` is `ψ_f` followed by `ψ_g`. -/
theorem map_comp (X : CoordinatePositiveSpace.{u}) {α β γ : X.G} (f : α ⟶ β) (g : β ⟶ γ) :
    X.ψ.map (f ≫ g) = X.ψ.map f ≫ X.ψ.map g :=
  X.ψ.map_comp f g

/-- On positive rational functions: the pullback along `ψ_{f ≫ g}` is the pullback along `ψ_g`
followed by the pullback along `ψ_f`. -/
theorem pullback_map_comp (X : CoordinatePositiveSpace.{u}) {α β γ : X.G} (f : α ⟶ β)
    (g : β ⟶ γ) (h : (X.ψ.obj γ).positiveFunctions) :
    (X.ψ.map (f ≫ g)).pullback h = (X.ψ.map f).pullback ((X.ψ.map g).pullback h) := by
  rw [X.ψ.map_comp]
  rfl

/-- Every change of coordinates is an isomorphism of `Pos`. -/
theorem isIso_map (X : CoordinatePositiveSpace.{u}) {α β : X.G} (f : α ⟶ β) :
    IsIso (X.ψ.map f) :=
  inferInstance

/-- The inverse of the change of coordinates `ψ_f` is the change of coordinates of the inverse
of `f`. -/
theorem map_inv (X : CoordinatePositiveSpace.{u}) {α β : X.G} (f : α ⟶ β) :
    X.ψ.map (Groupoid.inv f) ≫ X.ψ.map f = 𝟙 (X.ψ.obj β) ∧
      X.ψ.map f ≫ X.ψ.map (Groupoid.inv f) = 𝟙 (X.ψ.obj α) := by
  rw [← X.ψ.map_comp, ← X.ψ.map_comp, Groupoid.inv_comp, Groupoid.comp_inv, X.ψ.map_id,
    X.ψ.map_id]
  exact ⟨rfl, rfl⟩

/-- Between any two coordinate systems there is a change of coordinates, and it is an
isomorphism of `Pos`. -/
theorem exists_hom_isIso (X : CoordinatePositiveSpace.{u}) (α β : X.G) :
    ∃ f : α ⟶ β, IsIso (X.ψ.map f) :=
  ⟨(X.nonempty_hom α β).some, inferInstance⟩

/-- Any two coordinate tori of a positive space are isomorphic in `Pos`. -/
theorem nonempty_iso (X : CoordinatePositiveSpace.{u}) (α β : X.G) :
    Nonempty (X.ψ.obj α ≅ X.ψ.obj β) :=
  ⟨X.ψ.mapIso ((Groupoid.isoEquivHom α β).symm (X.nonempty_hom α β).some)⟩

/-- The pullback along a change of coordinates is a bijection from the positive rational
functions of the target torus to those of the source torus. -/
theorem bijective_pullback (X : CoordinatePositiveSpace.{u}) {α β : X.G} (f : α ⟶ β) :
    Function.Bijective (X.ψ.map f).pullback := by
  obtain ⟨h₁, h₂⟩ := map_inv X f
  refine Function.bijective_iff_has_inverse.2 ⟨(X.ψ.map (Groupoid.inv f)).pullback,
    fun h => ?_, fun h => ?_⟩
  · exact congrArg (fun φ : X.ψ.obj β ⟶ X.ψ.obj β => φ.pullback h) h₁
  · exact congrArg (fun φ : X.ψ.obj α ⟶ X.ψ.obj α => φ.pullback h) h₂

/-! ### The connected-groupoid notion -/

/-- A positive birational isomorphism is determined by its positive rational map: two positive
birational isomorphisms whose pullbacks agree on the positive rational functions are equal. -/
theorem toPos_map_injective {H₁ H₂ : PositiveTorus.Birational} :
    Function.Injective (PositiveTorus.Birational.toPos.map : (H₁ ⟶ H₂) → _) := by
  intro φ φ' h
  let K := (torusScheme ℚ (PositiveTorus.Λ H₂)).functionField
  let ι : AddMonoidAlgebra ℚ (PositiveTorus.Λ H₂) →+* K := algebraMap _ _
  have hpos (f : PositiveTorus.positiveFunctions H₂) : φ.pullback f.1 = φ'.pullback f.1 :=
    congrArg Subtype.val (congrFun (congrArg PositiveMap.pullback h) f)
  have hι : φ.pullback.toRingHom.comp ι = φ'.pullback.toRingHom.comp ι := by
    refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun v => ?_)
    · exact RingHom.congr_fun (Subsingleton.elim
        ((φ.pullback.toRingHom.comp ι).comp AddMonoidAlgebra.singleZeroRingHom)
        ((φ'.pullback.toRingHom.comp ι).comp AddMonoidAlgebra.singleZeroRingHom)) r
    · exact hpos (PositiveTorus.character H₂ v)
  have := IsLocalization.ringHom_ext (nonZeroDivisors (AddMonoidAlgebra ℚ (PositiveTorus.Λ H₂))) hι
  exact PositiveBirationalIso.ext (RingEquiv.ext fun x => RingHom.congr_fun this x)

/-- A positive space with a connected coordinate groupoid whose changes of coordinates are given
as positive birational isomorphisms is a positive space: keep the positive rational maps. -/
noncomputable def ofPositiveSpace (X : PositiveSpace.{u}) : CoordinatePositiveSpace.{u} where
  G := Grpd.of X.G
  nonempty_hom := fun α β => nonempty_hom_of_preconnected_groupoid (G := X.G) α β
  ψ := X.ψ ⋙ PositiveTorus.Birational.toPos

/-- The coordinate tori of `ofPositiveSpace X` are those of `X`. -/
theorem ofPositiveSpace_obj (X : PositiveSpace.{u}) (α : X.G) :
    (ofPositiveSpace X).ψ.obj α = X.ψ.obj α :=
  rfl

/-- The pullback along a change of coordinates of `ofPositiveSpace X` is the field isomorphism
of `X`, restricted to the positive rational functions. -/
theorem ofPositiveSpace_pullback (X : PositiveSpace.{u}) {α β : X.G} (f : α ⟶ β)
    (h : PositiveTorus.positiveFunctions (X.ψ.obj β)) :
    (((ofPositiveSpace X).ψ.map f).pullback h).1 = (X.ψ.map f).pullback h.1 :=
  rfl

/-- Two morphisms of the coordinate groupoid have the same change of coordinates in
`ofPositiveSpace X` exactly when they have the same one in `X`. -/
theorem ofPositiveSpace_map_eq_iff (X : PositiveSpace.{u}) {α β : X.G} (f g : α ⟶ β) :
    (ofPositiveSpace X).ψ.map f = (ofPositiveSpace X).ψ.map g ↔ X.ψ.map f = X.ψ.map g :=
  toPos_map_injective.eq_iff

/-- A positive space whose functor lifts to positive birational isomorphisms is `ofPositiveSpace`
of a positive space. -/
theorem exists_eq_ofPositiveSpace (X : CoordinatePositiveSpace.{u})
    (F : X.G ⥤ PositiveTorus.Birational) (hF : F ⋙ PositiveTorus.Birational.toPos = X.ψ) :
    ∃ Y : PositiveSpace.{u}, ofPositiveSpace Y = X := by
  have : IsPreconnected X.G :=
    zigzag_isPreconnected fun α β => Zigzag.of_hom (X.nonempty_hom α β).some
  have e : ofPositiveSpace ⟨X.G, F⟩ =
      ⟨X.G, X.nonempty_hom, F ⋙ PositiveTorus.Birational.toPos⟩ := rfl
  exact ⟨⟨X.G, F⟩, by rw [e, hF]⟩

/-! ### Examples -/

/-- The empty positive space: no coordinate system at all. -/
noncomputable def empty : CoordinatePositiveSpace.{0} where
  G := Grpd.of (Discrete PEmpty)
  nonempty_hom := fun α => α.as.elim
  ψ := Functor.empty _

/-- There is a positive space whose coordinate groupoid is empty. -/
theorem exists_isEmpty : ∃ X : CoordinatePositiveSpace.{0}, IsEmpty X.G :=
  ⟨empty, ⟨fun α => α.as.elim⟩⟩

/-- The constant positive space on a groupoid `G` with the torus `H`: every coordinate torus is
`H` and every change of coordinates is the identity. -/
noncomputable def const (G : Type u) [Groupoid.{u} G] (hG : ∀ α β : G, Nonempty (α ⟶ β))
    (H : PositiveTorus) : CoordinatePositiveSpace.{u} where
  G := Grpd.of G
  nonempty_hom := hG
  ψ := (Functor.const G).obj H

/-- The changes of coordinates of a constant positive space pull every positive rational
function back to itself. -/
theorem const_pullback (G : Type u) [Groupoid.{u} G] (hG : ∀ α β : G, Nonempty (α ⟶ β))
    (H : PositiveTorus) {α β : G} (f : α ⟶ β) (h : H.positiveFunctions) :
    ((const G hG H).ψ.map f).pullback h = h :=
  rfl

/-- The multiplicative group with one coordinate system, on which the group `ℤ/2` of
automorphisms of the coordinate system acts by the inversion `x ↦ x⁻¹`. -/
noncomputable def gmModInversion : CoordinatePositiveSpace.{0} :=
  ofPositiveSpace PositiveSpaceSanity.gmModInversion

/-- The non-trivial loop of `gmModInversion` pulls the coordinate `x` back to `x⁻¹`. -/
theorem gmModInversion_pullback_character :
    (gmModInversion.ψ.map PositiveSpaceSanity.z2Loop).pullback
        (PositiveSpaceSanity.gm.character (1 : ℤ)) =
      PositiveSpaceSanity.gm.character (-1 : ℤ) :=
  PositiveSpaceSanity.gmInversionMap_prepWitness_character_one

/-- The change of coordinates of the non-trivial loop of `gmModInversion` is not the identity. -/
theorem gmModInversion_map_loop_ne_id :
    gmModInversion.ψ.map PositiveSpaceSanity.z2Loop ≠ 𝟙 _ :=
  PositiveSpaceSanity.gmInversionMap_prepWitness_ne_id

/-- The plane torus with two coordinate systems `true` and `false`; the change of coordinates
from `true` to `false` is `(x, y) ↦ (x, y (1 + x))`. -/
noncomputable def rankTwo : CoordinatePositiveSpace.{0} :=
  ofPositiveSpace PositiveSpaceSanity.RankTwo.rankTwoSpace

/-- The change of coordinates of `rankTwo` from the coordinate system `true` to the coordinate
system `false` pulls the coordinate `y` back to `y (1 + x)`, which is not a monomial. -/
theorem rankTwo_pullback_y :
    (show (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField from
      ((rankTwo.ψ.map (PositiveSpaceSanity.Chaotic.hom (PositiveSpaceSanity.Chaotic.of true)
        (PositiveSpaceSanity.Chaotic.of false))).pullback
          ((PositiveTorus.standard 2).character (Finsupp.single 1 1))).1) =
    algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) _ (.single (Finsupp.single 1 1) 1) *
      (1 + algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) _ (.single (Finsupp.single 0 1) 1)) :=
  PositiveSpaceSanity.RankTwo.rankTwoPullback_x1

/-- The same change of coordinates pulls the coordinate `x` back to `x`. -/
theorem rankTwo_pullback_x :
    (show (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField from
      ((rankTwo.ψ.map (PositiveSpaceSanity.Chaotic.hom (PositiveSpaceSanity.Chaotic.of true)
        (PositiveSpaceSanity.Chaotic.of false))).pullback
          ((PositiveTorus.standard 2).character (Finsupp.single 0 1))).1) =
    algebraMap (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) _ (.single (Finsupp.single 0 1) 1) :=
  PositiveSpaceSanity.RankTwo.rankTwoPullback_x0

/-! ### Non-examples -/

/-- Two coordinate systems with no change of coordinates between them do not form a positive
space: the coordinate groupoid of a positive space is not equivalent to the discrete category on
two objects. -/
theorem isEmpty_equivalence_discrete_bool (X : CoordinatePositiveSpace.{0}) :
    IsEmpty (X.G ≌ Discrete Bool) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f⟩ := X.nonempty_hom (e.inverse.obj ⟨false⟩) (e.inverse.obj ⟨true⟩)
  have h := Discrete.eq_of_hom (e.counitInv.app ⟨false⟩ ≫ e.functor.map f ≫ e.counit.app ⟨true⟩)
  exact absurd h (by decide)

/-- The substitution `x ↦ -x` is not a positive rational map of the multiplicative group: no
morphism of `Pos` pulls the coordinate `x` back to `-x`. -/
theorem not_exists_pullback_eq_neg :
    ¬ ∃ φ : PositiveSpaceSanity.Model.gmLattice ⟶ PositiveSpaceSanity.Model.gmLattice,
      (φ.pullback (PositiveSpaceSanity.Model.gmLattice.character (1 : ℤ))).1 =
        -(PositiveSpaceSanity.Model.gmLattice.character (1 : ℤ)).1 := by
  rintro ⟨φ, h⟩
  have hpos := PositiveSpaceSanity.Model.leadingCoeff_epsilonEmbedding_pos
    (φ.pullback (PositiveSpaceSanity.Model.gmLattice.character (1 : ℤ))).2
  have hx : PositiveSpaceSanity.Model.epsilonEmbedding
      (PositiveSpaceSanity.Model.gmLattice.character (1 : ℤ)).1 = HahnSeries.single 1 1 := by
    change PositiveSpaceSanity.Model.epsilonEmbedding
      (algebraMap (AddMonoidAlgebra ℚ ℤ) _ (AddMonoidAlgebra.single 1 1)) = _
    rw [PositiveSpaceSanity.Model.epsilonEmbedding, IsFractionRing.lift_algebraMap,
      PositiveSpaceSanity.Model.laurentEmbedding_single]
  rw [h, map_neg, hx, HahnSeries.leadingCoeff_neg, HahnSeries.leadingCoeff_of_single] at hpos
  norm_num at hpos

end AlgebraicGeometry.CoordinatePositiveSpaceSanity
