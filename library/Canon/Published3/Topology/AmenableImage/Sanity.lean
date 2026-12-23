import Canon.Lemmas.Links3.Topology.AmenableHandlebody
import Canon.Published3.Topology.AmenableImage
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for maps with amenable image

Maps from or to a space with amenable fundamental groups have amenable image, and so do constant
maps. The identity of a handlebody has amenable image only if it has at most one handle. All base
points count.
-/

namespace Published3.AmenableImageSanity

open Published2

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Maps from a space with amenable fundamental groups have amenable image. -/
theorem amenable_source (h : ∀ x, IsAmenable (FundamentalGroup X x)) (f : C(X, Y)) :
    HasAmenableImage f := fun x =>
  (h x).of_surjective _ (FundamentalGroup.map f x).rangeRestrict_surjective

/-- Maps to a space with amenable fundamental groups have amenable image. -/
theorem amenable_target (h : ∀ y, IsAmenable (FundamentalGroup Y y)) (f : C(X, Y)) :
    HasAmenableImage f := fun x =>
  (h (f x)).of_injective _ (FundamentalGroup.map f x).range.subtype_injective

/-- Maps from a simply connected space have amenable image. -/
theorem simply_connected_source [SimplyConnectedSpace X] (f : C(X, Y)) : HasAmenableImage f :=
  amenable_source (fun _ => isAmenable_of_finite) f

/-- The homomorphism induced by a composition. -/
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) (x : X) : FundamentalGroup.map (g.comp f) x =
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) :=
  MonoidHom.ext fun γ => by
    induction γ using Quotient.inductionOn
    rfl

/-- If `f` has amenable image, so has every composition `g ∘ f`. -/
theorem composition {f : C(X, Y)} (h : HasAmenableImage f) (g : C(Y, Z)) :
    HasAmenableImage (g.comp f) := fun x => by
  rw [map_comp, ← MonoidHom.map_range]
  exact (h x).of_surjective _ (MonoidHom.subgroupMap_surjective _ _)

/-- If `f` has amenable image, so has every composition `f ∘ k`, for instance the restriction of `f`
to a subspace. -/
theorem restriction {f : C(X, Y)} (h : HasAmenableImage f) (k : C(Z, X)) :
    HasAmenableImage (f.comp k) := fun z => by
  have hz : (FundamentalGroup.map (f.comp k) z).range ≤ (FundamentalGroup.map f (k z)).range := by
    rw [map_comp]
    rintro _ ⟨γ, rfl⟩
    exact ⟨_, rfl⟩
  exact (h (k z)).of_injective _ (Subgroup.inclusion_injective hz)

/-- Constant maps have amenable image. -/
theorem constant_map (y : Y) : HasAmenableImage (ContinuousMap.const X y) :=
  composition (amenable_target (fun _ => isAmenable_of_finite) (ContinuousMap.const X ()))
    (ContinuousMap.const Unit y)

/-- A map from a point to a handlebody with two handles has amenable image. -/
theorem point_of_handlebody (y : Trisection.model 2) :
    HasAmenableImage (ContinuousMap.const Unit y) :=
  constant_map y

/-- The identity has amenable image exactly if the fundamental groups are amenable. -/
theorem identity : HasAmenableImage (ContinuousMap.id X) ↔
    ∀ x, IsAmenable (FundamentalGroup X x) := by
  refine ⟨fun h x => ?_, fun h => amenable_source h _⟩
  have e : FundamentalGroup.map (ContinuousMap.id X) x = MonoidHom.id (FundamentalGroup X x) :=
    MonoidHom.ext fun γ => by
      induction γ using Quotient.inductionOn
      rfl
  refine (h x).of_injective ((FundamentalGroup.map (ContinuousMap.id X) x).rangeRestrict)
    fun γ γ' hγ => ?_
  have h' : FundamentalGroup.map (ContinuousMap.id X) x γ = FundamentalGroup.map _ x γ' :=
    congrArg Subtype.val hγ
  rwa [e] at h'

/-- The identity of a handlebody has amenable image exactly if there is at most one handle. -/
theorem handlebody (k : ℕ) : HasAmenableImage (ContinuousMap.id (Trisection.model k)) ↔ k ≤ 1 := by
  simp only [identity, isAmenable_handlebody_iff]
  obtain ⟨x, hx⟩ := (HandleCalculus.Model.isPathConnected_model k).nonempty
  exact ⟨fun h => h ⟨x, hx⟩, fun h _ => h⟩

/-- Every base point counts: the map from the disjoint union of a point and a handlebody with two
handles to the handlebody does not have amenable image. -/
theorem all_base_points (x : Trisection.model 2) : ¬ HasAmenableImage
    (⟨Sum.elim (fun _ => x) id, by fun_prop⟩ : C(Unit ⊕ Trisection.model 2, Trisection.model 2)) :=
  fun h => absurd ((handlebody 2).1 (restriction h ⟨Sum.inr, continuous_inr⟩)) (by decide)

end Published3.AmenableImageSanity
