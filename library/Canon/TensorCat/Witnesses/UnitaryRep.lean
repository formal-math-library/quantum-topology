/-
Unitary representations of a group on finite-dimensional Hilbert spaces, as a symmetric
fusion category with an adjoint that is not modular.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.FDRep
import Canon.TensorCat.Witnesses.FdHilb
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Unitary representations of a group

An object of `TensorCat.UnitaryRep G` is a finite-dimensional complex Hilbert space with an
action of the group `G` by unitary maps; a morphism is a linear map that commutes with the
actions.  It is the full subcategory of the category `Action FdHilb G` of all actions of `G`
on finite-dimensional Hilbert spaces on the actions that are unitary, and it inherits the
tensor product, on which `G` acts diagonally, and the symmetric braiding.

The adjoint of an intertwiner of unitary representations is an intertwiner, and this gives
`TensorCat.UnitaryRep.adjoint`, with the same properties as the adjoint of Hilbert spaces.
For a finite group every finite-dimensional representation `ρ` on `V` is isomorphic to a
unitary one: the orbit map sends a vector `v` to the function `g ↦ ρ g v` on `G`, written in
coordinates of `V`; it is an injective linear map into the Hilbert space of functions from `G`
to a Euclidean space, and it carries `ρ` to the action of `G` by right translation, which is
unitary.  So forgetting the inner products is a braided equivalence with `FDRep ℂ G` and
`UnitaryRep G` is a fusion category.  The braiding is symmetric, so every object is transparent; the group
acts trivially on direct sums of copies of the unit object but not on the regular
representation, so the Müger centre is not trivial unless the group is.

## Main definitions

* `TensorCat.Unitarization.space ρ`, `TensorCat.Unitarization.rep ρ` and
  `TensorCat.Unitarization.equiv ρ`: the image of the orbit map of a representation `ρ`, the
  unitary action of `G` on it, and the identification of the space of `ρ` with it.
* `TensorCat.isUnitaryRep G`: the unitary actions among the actions of `G` on Hilbert spaces.
* `TensorCat.UnitaryRep G`: the category of unitary representations of `G`.
* `TensorCat.UnitaryRep.adjoint`: the adjoint of a morphism, as a conjugate-linear map.
* `TensorCat.UnitaryRep.ofIsometry`: the unitary representation given by a homomorphism to
  the unitary group of a Hilbert space.
* `TensorCat.UnitaryRep.regular G`: the regular representation of a finite group.
* `TensorCat.UnitaryRep.toFDRep G`: the functor to finite-dimensional representations.

## Main results

* `TensorCat.UnitaryRep.adjoint_comp`, `TensorCat.UnitaryRep.adjoint_adjoint`,
  `TensorCat.UnitaryRep.eq_zero_of_adjoint_comp_self`, `TensorCat.UnitaryRep.adjoint_tensorHom`,
  `TensorCat.UnitaryRep.adjoint_associator_hom`, `TensorCat.UnitaryRep.adjoint_leftUnitor_hom`,
  `TensorCat.UnitaryRep.adjoint_rightUnitor_hom`, `TensorCat.UnitaryRep.adjoint_braiding_hom`.
* `TensorCat.UnitaryRep.isBraidedEquivalent_fdRep` and the instance
  `IsFusion ℂ (UnitaryRep G)`, for a finite group `G`.
* `TensorCat.UnitaryRep.mugerCenter_eq_top`: every object is transparent.
* `TensorCat.UnitaryRep.not_hasTrivialMugerCenter`: the Müger centre of `UnitaryRep G` is not
  trivial when `G` is a non-trivial finite group.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace Unitarization

open Module

variable {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : G →* (V →ₗ[ℂ] V))

variable (G V) in
/-- The Hilbert space of functions from `G` to a coordinate space of `V`. -/
abbrev Ambient : Type _ :=
  PiLp 2 (fun _ : G => EuclideanSpace ℂ (Fin (finrank ℂ V)))

variable (V) in
/-- A linear identification of `V` with its coordinate space. -/
def coord : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
  LinearEquiv.ofFinrankEq _ _ (by simp)

omit [FiniteDimensional ℂ V] in
/-- Right translation of functions on `G`, a unitary map. -/
def translate (h : G) : Ambient G V ≃ₗᵢ[ℂ] Ambient G V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ (EuclideanSpace ℂ (Fin (finrank ℂ V)))
    (Equiv.mulRight h⁻¹)

omit [FiniteDimensional ℂ V] in
theorem translate_apply (h : G) (w : Ambient G V) (g : G) : translate h w g = w (g * h) := by
  simp [translate, LinearIsometryEquiv.piLpCongrLeft_apply]

omit [FiniteDimensional ℂ V] in
theorem translate_mul (h₁ h₂ : G) (w : Ambient G V) :
    translate (h₁ * h₂) w = translate h₁ (translate h₂ w) := by
  ext g : 1
  simp only [translate_apply, mul_assoc]

omit [FiniteDimensional ℂ V] in
theorem translate_one (w : Ambient G V) : translate (1 : G) w = w := by
  ext g : 1
  simp only [translate_apply, mul_one]

/-- The orbit map: a vector `v` goes to the function `g ↦ ρ g v`, in coordinates. -/
def orbitMap : V →ₗ[ℂ] Ambient G V where
  toFun v := WithLp.toLp 2 (fun g => coord V (ρ g v))
  map_add' v w := by
    ext g : 1
    simp
  map_smul' c v := by
    ext g : 1
    simp

omit [Fintype G] in
theorem orbitMap_apply (v : V) (g : G) : orbitMap ρ v g = coord V (ρ g v) :=
  rfl

omit [Fintype G] in
theorem orbitMap_injective : Function.Injective (orbitMap ρ) := by
  intro v w h
  have h1 := congrArg (fun f : Ambient G V => f 1) h
  simpa [orbitMap_apply] using h1

/-- The orbit map carries the action `ρ` to right translation. -/
theorem translate_orbitMap (h : G) (v : V) :
    translate h (orbitMap ρ v) = orbitMap ρ (ρ h v) := by
  ext g : 1
  simp [translate_apply, orbitMap_apply]

/-- The image of the orbit map, a copy of `V` inside a Hilbert space. -/
def space : Submodule ℂ (Ambient G V) :=
  LinearMap.range (orbitMap ρ)

theorem translate_mem (h : G) (w : Ambient G V) (hw : w ∈ space ρ) :
    translate h w ∈ space ρ := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨ρ h v, (translate_orbitMap ρ h v).symm⟩

/-- The action of `G` on the image of the orbit map by right translation. -/
def rep : G →* (space ρ →ₗ[ℂ] space ρ) where
  toFun h := (translate h).toLinearEquiv.toLinearMap.restrict (translate_mem ρ h)
  map_one' := by
    ext w : 2
    exact translate_one (w : Ambient G V)
  map_mul' h₁ h₂ := by
    ext w : 2
    exact translate_mul h₁ h₂ (w : Ambient G V)

theorem coe_rep_apply (h : G) (w : space ρ) : (rep ρ h w : Ambient G V) = translate h w :=
  rfl

/-- The action on the image of the orbit map is unitary: the adjoint of the action of `g` is
the action of `g⁻¹`. -/
theorem adjoint_rep (g : G) :
    LinearMap.adjoint (𝕜 := ℂ) (E := space ρ) (F := space ρ) (rep ρ g) = rep ρ g⁻¹ := by
  symm
  refine (LinearMap.eq_adjoint_iff (𝕜 := ℂ) (E := space ρ) (F := space ρ) _ _).mpr ?_
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_rep_apply, coe_rep_apply]
  have h := (translate g).inner_map_map (translate g⁻¹ (x : Ambient G V)) (y : Ambient G V)
  rw [← translate_mul, mul_inv_cancel, translate_one] at h
  exact h.symm

/-- The identification of `V` with the image of the orbit map. -/
def equiv : V ≃ₗ[ℂ] space ρ :=
  LinearEquiv.ofInjective (orbitMap ρ) (orbitMap_injective ρ)

omit [Fintype G] in
theorem coe_equiv_apply (v : V) : (equiv ρ v : Ambient G V) = orbitMap ρ v :=
  rfl

/-- The identification of `V` with the image of the orbit map intertwines the two actions. -/
theorem equiv_apply_rep (g : G) (v : V) : equiv ρ (ρ g v) = rep ρ g (equiv ρ v) := by
  apply Subtype.ext
  rw [coe_rep_apply, coe_equiv_apply, coe_equiv_apply, translate_orbitMap]

end Unitarization

variable (G : Type) [Group G]

/-- An action of `G` on a finite-dimensional Hilbert space is unitary when every group
element acts by a unitary map: the adjoint of the action of `g` is the action of `g⁻¹`. -/
def isUnitaryRep : ObjectProperty (Action FdHilb G) :=
  fun X => ∀ g : G, FdHilb.adjoint (X.ρ g) = X.ρ g⁻¹

/-- The trivial action on `ℂ` is unitary, and the diagonal action on a tensor product of
unitary actions is unitary. -/
instance : (isUnitaryRep G).IsMonoidal where
  prop_unit _ := LinearMap.adjoint_id
  prop_tensor X Y hX hY g := by
    change FdHilb.adjoint (X.ρ g ⊗ₘ Y.ρ g) = X.ρ g⁻¹ ⊗ₘ Y.ρ g⁻¹
    rw [FdHilb.adjoint_tensorHom, hX g, hY g]

/-- The category of unitary representations of `G` on finite-dimensional Hilbert spaces:
the objects are the unitary actions of `G` and the morphisms are the linear maps commuting
with the actions.  The tensor product and the symmetric braiding are those of the underlying
Hilbert spaces. -/
abbrev UnitaryRep : Type 1 :=
  (isUnitaryRep G).FullSubcategory

/-- An endomorphism of a finite-dimensional Hilbert space is a function on vectors. -/
instance (X : FdHilb) : FunLike (End X) X X :=
  inferInstanceAs (FunLike (X →ₗ[ℂ] X) X X)

namespace UnitaryRep

variable {G}

/-- The unitary representation on the Hilbert space `X` given by a homomorphism `ρ` from
`G` to the linear endomorphisms of `X` whose values are unitary. -/
def of (X : FdHilb) (ρ : G →* (X →ₗ[ℂ] X)) (h : ∀ g, LinearMap.adjoint (ρ g) = ρ g⁻¹) :
    UnitaryRep G :=
  ⟨⟨X, { toFun := fun g => ρ g, map_one' := map_one ρ, map_mul' := map_mul ρ }⟩, h⟩

/-- The unitary representation given by a homomorphism from `G` to the unitary group of a
Hilbert space `X`, the group of its linear isometric automorphisms. -/
def ofIsometry (X : FdHilb) (u : G →* (X ≃ₗᵢ[ℂ] X)) : UnitaryRep G :=
  of X
    { toFun := fun g => (u g).toLinearEquiv.toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
    (fun g => by
      change LinearMap.adjoint (u g).toLinearEquiv.toLinearMap =
        (u g⁻¹).toLinearEquiv.toLinearMap
      rw [map_inv]
      exact (u g).adjoint_toLinearMap_eq_symm)

theorem ofIsometry_ρ_apply (X : FdHilb) (u : G →* (X ≃ₗᵢ[ℂ] X)) (g : G) (x : X) :
    (ofIsometry X u).obj.ρ g x = u g x :=
  rfl

/-- The adjoint of an intertwiner of unitary representations is an intertwiner. -/
theorem adjoint_comm {X Y : UnitaryRep G} (f : X ⟶ Y) (g : G) :
    Y.obj.ρ g ≫ FdHilb.adjoint f.hom.hom = FdHilb.adjoint f.hom.hom ≫ X.obj.ρ g := by
  have h := congrArg FdHilb.adjoint (f.hom.comm g⁻¹)
  rw [FdHilb.adjoint_comp, FdHilb.adjoint_comp, X.property g⁻¹, Y.property g⁻¹, inv_inv] at h
  exact h.symm

/-- The adjoint `f†` of a morphism of unitary representations, as a conjugate-linear map of
morphism spaces: the adjoint of the underlying linear map of Hilbert spaces. -/
def adjoint {X Y : UnitaryRep G} : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) where
  toFun f := ObjectProperty.homMk ⟨FdHilb.adjoint f.hom.hom, adjoint_comm f⟩
  map_add' f g := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    exact map_add FdHilb.adjoint f.hom.hom g.hom.hom
  map_smul' c f := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    exact map_smulₛₗ FdHilb.adjoint c f.hom.hom

/-- The linear map underlying the adjoint is the Hilbert space adjoint. -/
theorem adjoint_hom_hom {X Y : UnitaryRep G} (f : X ⟶ Y) :
    (adjoint f).hom.hom = FdHilb.adjoint f.hom.hom :=
  rfl

/-- The adjoint reverses composition. -/
theorem adjoint_comp {X Y Z : UnitaryRep G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjoint (f ≫ g) = adjoint g ≫ adjoint f := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact FdHilb.adjoint_comp f.hom.hom g.hom.hom

/-- The adjoint is an involution. -/
theorem adjoint_adjoint {X Y : UnitaryRep G} (f : X ⟶ Y) : adjoint (adjoint f) = f := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact FdHilb.adjoint_adjoint f.hom.hom

/-- The adjoint is positive: if `f ∘ f† = 0` then `f = 0`. -/
theorem eq_zero_of_adjoint_comp_self {X Y : UnitaryRep G} (f : X ⟶ Y)
    (h : adjoint f ≫ f = 0) : f = 0 := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact FdHilb.eq_zero_of_adjoint_comp_self f.hom.hom (congrArg (fun k => k.hom.hom) h)

/-- The adjoint of a tensor product of morphisms is the tensor product of the adjoints. -/
theorem adjoint_tensorHom {W X Y Z : UnitaryRep G} (f : W ⟶ X) (g : Y ⟶ Z) :
    adjoint (f ⊗ₘ g) = adjoint f ⊗ₘ adjoint g := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact FdHilb.adjoint_tensorHom f.hom.hom g.hom.hom

/-- The associator is unitary: its adjoint is its inverse. -/
theorem adjoint_associator_hom (X Y Z : UnitaryRep G) :
    adjoint (α_ X Y Z).hom = (α_ X Y Z).inv := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  change FdHilb.adjoint (α_ X.obj Y.obj Z.obj).hom.hom = (α_ X.obj Y.obj Z.obj).inv.hom
  rw [Action.associator_hom_hom, Action.associator_inv_hom]
  exact FdHilb.adjoint_associator_hom X.obj.V Y.obj.V Z.obj.V

/-- The left unitor is unitary: its adjoint is its inverse. -/
theorem adjoint_leftUnitor_hom (X : UnitaryRep G) : adjoint (λ_ X).hom = (λ_ X).inv := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  change FdHilb.adjoint (λ_ X.obj).hom.hom = (λ_ X.obj).inv.hom
  rw [Action.leftUnitor_hom_hom, Action.leftUnitor_inv_hom]
  exact FdHilb.adjoint_leftUnitor_hom X.obj.V

/-- The right unitor is unitary: its adjoint is its inverse. -/
theorem adjoint_rightUnitor_hom (X : UnitaryRep G) : adjoint (ρ_ X).hom = (ρ_ X).inv := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  change FdHilb.adjoint (ρ_ X.obj).hom.hom = (ρ_ X.obj).inv.hom
  rw [Action.rightUnitor_hom_hom, Action.rightUnitor_inv_hom]
  exact FdHilb.adjoint_rightUnitor_hom X.obj.V

/-- The braiding is unitary: its adjoint is its inverse. -/
theorem adjoint_braiding_hom (X Y : UnitaryRep G) : adjoint (β_ X Y).hom = (β_ X Y).inv := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  exact FdHilb.adjoint_braiding_hom X.obj.V Y.obj.V

/-- Every object of the symmetric category of unitary representations is transparent. -/
theorem mugerCenter_eq_top : mugerCenter (UnitaryRep G) = ⊤ := by
  ext X
  simp only [mugerCenter_iff, Pi.top_apply, Prop.top_eq_true, iff_true]
  intro Y
  exact SymmetricCategory.symmetry X Y

/-- The group acts trivially on a direct sum of copies of the unit object: the action
commutes with the projections to the summands and the inclusions of the summands, and it is
trivial on each summand. -/
theorem ρ_eq_id_of_iso_bicone_unit {X : UnitaryRep G} {n : ℕ}
    {b : Bicone (fun _ : Fin n => 𝟙_ (UnitaryRep G))} (hb : b.IsBilimit) (e : X ≅ b.pt)
    (g : G) : X.obj.ρ g = 𝟙 X.obj.V := by
  have hpt : b.pt.obj.ρ g = 𝟙 b.pt.obj.V := by
    have htot : ∑ j, (b.π j).hom.hom ≫ (b.ι j).hom.hom = 𝟙 b.pt.obj.V := by
      have h := congrArg ((isUnitaryRep G).ι ⋙ Action.forget FdHilb G).map (IsBilimit.total hb)
      rw [Functor.map_sum] at h
      exact h
    calc b.pt.obj.ρ g = b.pt.obj.ρ g ≫ ∑ j, (b.π j).hom.hom ≫ (b.ι j).hom.hom := by
          rw [htot, Category.comp_id]
      _ = ∑ j, (b.π j).hom.hom ≫ (b.ι j).hom.hom := by
          rw [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Category.assoc, (b.π j).hom.comm g]
          change ((b.π j).hom.hom ≫ (𝟙_ (Action FdHilb G)).ρ g) ≫ _ = _
          rw [Action.tensorUnit_ρ]
          exact congrArg (fun k => k ≫ (b.ι j).hom.hom) (Category.comp_id (b.π j).hom.hom)
      _ = 𝟙 b.pt.obj.V := htot
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 X.obj.V :=
    congrArg (fun k : X ⟶ X => k.hom.hom) e.hom_inv_id
  calc X.obj.ρ g = X.obj.ρ g ≫ e.hom.hom.hom ≫ e.inv.hom.hom := by
        rw [he, Category.comp_id]
    _ = e.hom.hom.hom ≫ b.pt.obj.ρ g ≫ e.inv.hom.hom := by
        rw [← Category.assoc, e.hom.hom.comm g, Category.assoc]
    _ = 𝟙 X.obj.V := by
        rw [hpt, Category.id_comp, he]

variable (G) in
/-- The functor from unitary representations to finite-dimensional representations that
forgets the inner products. -/
def toFDRep : UnitaryRep G ⥤ FDRep ℂ G :=
  (isUnitaryRep G).ι ⋙ FdHilb.forget.mapAction G

instance : (toFDRep G).Faithful :=
  inferInstanceAs ((isUnitaryRep G).ι ⋙ FdHilb.forget.mapAction G).Faithful

instance : (toFDRep G).Full :=
  inferInstanceAs ((isUnitaryRep G).ι ⋙ FdHilb.forget.mapAction G).Full

instance : (toFDRep G).Additive :=
  inferInstanceAs ((isUnitaryRep G).ι ⋙ FdHilb.forget.mapAction G).Additive

instance : (toFDRep G).Linear ℂ :=
  inferInstanceAs (((isUnitaryRep G).ι ⋙ FdHilb.forget.mapAction G).Linear ℂ)

instance : (toFDRep G).Monoidal :=
  inferInstanceAs ((isUnitaryRep G).ι ⋙ FdHilb.forget.mapAction G).Monoidal

instance : (FdHilb.forget.mapAction G).Braided where
  braided X Y := by
    apply Action.Hom.ext
    exact Functor.Braided.braided (F := FdHilb.forget) X.V Y.V

instance : (toFDRep G).Braided :=
  inferInstanceAs ((isUnitaryRep G).ι ⋙ FdHilb.forget.mapAction G).Braided

section Finite

variable [Finite G]

/-- The unitarization of a finite-dimensional representation `Y` of a finite group: the
space of the functions `g ↦ g • v` on `G` for the vectors `v` of `Y`, a subspace of a Hilbert
space of functions on `G`, on which `G` acts by right translation. -/
def ofFDRep (Y : FDRep ℂ G) : UnitaryRep G :=
  letI := Fintype.ofFinite G
  of ⟨Unitarization.space Y.ρ⟩ (Unitarization.rep Y.ρ) (Unitarization.adjoint_rep Y.ρ)

/-- A finite-dimensional representation of a finite group is isomorphic to its
unitarization. -/
def ofFDRepIso (Y : FDRep ℂ G) : (toFDRep G).obj (ofFDRep Y) ≅ Y :=
  letI := Fintype.ofFinite G
  Action.mkIso (Unitarization.equiv Y.ρ).symm.toFGModuleCatIso (by
    intro g
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (w : Unitarization.space Y.ρ)
    change (Unitarization.equiv Y.ρ).symm (Unitarization.rep Y.ρ g w) =
      Y.ρ g ((Unitarization.equiv Y.ρ).symm w)
    rw [LinearEquiv.symm_apply_eq, Unitarization.equiv_apply_rep, LinearEquiv.apply_symm_apply])

/-- Every finite-dimensional representation of a finite group is isomorphic to a unitary
one. -/
instance : (toFDRep G).EssSurj where
  mem_essImage Y := ⟨ofFDRep Y, ⟨ofFDRepIso Y⟩⟩

instance : (toFDRep G).IsEquivalence where

variable (G) in
/-- Forgetting the inner products is a braided equivalence of the category of unitary
representations of a finite group with the category of its finite-dimensional
representations. -/
theorem isBraidedEquivalent_fdRep : IsBraidedEquivalent ℂ (UnitaryRep G) (FDRep ℂ G) :=
  ⟨toFDRep G, inferInstance, IsTensorFunctor.of_isEquivalence (toFDRep G), inferInstance⟩

/-- The unitary representations of a finite group form a fusion category over `ℂ`, because
its finite-dimensional representations do. -/
instance : IsFusion ℂ (UnitaryRep G) :=
  haveI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  (isBraidedEquivalent_fdRep G).isTensorEquivalent.isFusion_iff.2 (fdRep_isFusion ℂ G)

end Finite

section Regular

variable [Fintype G]

/-- Left translation of functions on `G` by `g`, a unitary map: a function `w` goes to the
function `h ↦ w (g⁻¹ * h)`. -/
def leftTranslation (g : G) : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulLeft g)

theorem leftTranslation_apply (g : G) (w : EuclideanSpace ℂ G) (h : G) :
    leftTranslation g w h = w (g⁻¹ * h) := by
  simp [leftTranslation, LinearIsometryEquiv.piLpCongrLeft_apply]

variable (G) in
/-- The regular representation of a finite group `G`, on the Hilbert space of complex
functions on `G` with `⟪v, w⟫ = ∑ h, conj (v h) * w h`: the element `g` sends a function `w`
to the function `h ↦ w (g⁻¹ * h)`. -/
def regular : UnitaryRep G :=
  ofIsometry ⟨EuclideanSpace ℂ G⟩
    { toFun := leftTranslation
      map_one' := by
        ext w h
        rw [leftTranslation_apply, inv_one, one_mul]
        rfl
      map_mul' := fun g₁ g₂ => by
        ext w h
        change leftTranslation (g₁ * g₂) w h = leftTranslation g₁ (leftTranslation g₂ w) h
        rw [leftTranslation_apply, leftTranslation_apply, leftTranslation_apply, mul_inv_rev,
          mul_assoc] }

/-- Left translation by `g` sends the basis vector at `h` to the basis vector at `g * h`. -/
theorem leftTranslation_single [DecidableEq G] (g h : G) :
    leftTranslation g (EuclideanSpace.single h (1 : ℂ)) = EuclideanSpace.single (g * h) 1 := by
  ext k
  rw [leftTranslation_apply, PiLp.single_apply, PiLp.single_apply]
  simp only [inv_mul_eq_iff_eq_mul]

/-- In the regular representation `g` acts by left translation. -/
theorem regular_ρ_apply (g : G) (w : EuclideanSpace ℂ G) :
    (regular G).obj.ρ g w = leftTranslation g w :=
  rfl

/-- In the regular representation a non-trivial group element does not act as the
identity: it moves the basis vector at `1`. -/
theorem regular_ρ_ne_id {g : G} (hg : g ≠ 1) : (regular G).obj.ρ g ≠ 𝟙 (regular G).obj.V := by
  classical
  intro h
  have h1 : leftTranslation g (EuclideanSpace.single (1 : G) (1 : ℂ)) =
      EuclideanSpace.single (1 : G) (1 : ℂ) :=
    congrArg (fun k : (regular G).obj.V ⟶ (regular G).obj.V =>
      k (EuclideanSpace.single (1 : G) (1 : ℂ))) h
  rw [leftTranslation_single, mul_one] at h1
  have h2 := congrArg (fun w : EuclideanSpace ℂ G => w g) h1
  simp only [PiLp.single_apply, if_true, if_neg hg] at h2
  exact one_ne_zero h2

end Regular

/-- The category of unitary representations of a non-trivial finite group is not modular:
every object is transparent, but the regular representation is not a direct sum of copies
of the unit object. -/
theorem not_hasTrivialMugerCenter [Finite G] [Nontrivial G] :
    ¬ HasTrivialMugerCenter (UnitaryRep G) := by
  intro h
  let _ := Fintype.ofFinite G
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h (regular G) (by rw [mugerCenter_eq_top]; trivial)
  exact regular_ρ_ne_id hg (ρ_eq_id_of_iso_bicone_unit hb e g)

end UnitaryRep

end TensorCat
