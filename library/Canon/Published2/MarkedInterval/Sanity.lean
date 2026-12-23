import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Canon.FactorizationHomology.Coefficient.Sanity
import Canon.FactorizationHomology.MarkedSurface.Sanity
import Canon.Published2.MarkedInterval

/-!
# Tests for the pointed module category of a surface with a marked interval

The existence of factorization homology is a theorem of the source. Over the zero ring it is
elementary, and it gives examples on the surfaces of gluing patterns.

* For the disc, the plane with the interval at its end, the module category is `A` acting on itself
  by the tensor product, and the distinguished object is the unit object.
* The moduli algebra, the algebra of internal endomorphisms of the distinguished object, is defined.
* An embedding of the plane that is no collar of an interval gives no module category.
-/

namespace Published2.MarkedInterval.Sanity

open CategoryTheory MonoidalCategory FactorizationHomology PrTensor InfinityCat
open scoped MonoidalRightAction

universe w

variable {k : Type w} [CommRing k]

/-- **Example.** Over the zero ring the surface of every gluing pattern, with its marked interval,
has a pointed module category: the zero category. -/
theorem isPointedModule_gluingPattern [Subsingleton k] {n : ℕ} (P : Surface.GluingPattern n) :
    IsPointedModule (GluingPattern.markedInterval.{w + 1} P).2 (PrCat.zero.{w} k) (Iso.refl _)
      (PrCat.zero k) (Functor.empty _) :=
  have : Small.{w} (GluingPattern.markedInterval.{w + 1} P).1 :=
    inferInstanceAs (Small.{w} (ULift.{w + 1} (GluingPattern.points P)))
  ⟨_, MarkedSurfaceSanity.isIntervalModuleOf_and_isDistinguishedObject_zeroRing k _
    (GluingPattern.isProperAtEnd_collarHom P)⟩

/-- The embedding of no plane in a plane is the morphism from the empty family. -/
theorem embeddingEdge_unitMap :
    (Disk2Op.embeddingEdge.{w + 1} Disk2Op.unitMap).1 =
      OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
        (OperadicNerve.Fam.singleObj _ _ (Surface.plane.{w + 1} false))) := by
  have key : ∀ (X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false)) (_ : X = OperadicNerve.Fam.empty _ _)
      (f : X ⟶ OperadicNerve.Fam.singleObj _ _ (Surface.plane.{w + 1} false)),
      OperadicNerve.edge f = OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
        (OperadicNerve.Fam.singleObj _ _ (Surface.plane.{w + 1} false))) := by
    rintro X rfl f
    rw [OperadicNerve.Fam.Hom.eq_ofEmpty f]
  exact key _ (congrArg (Sigma.mk 0) (funext fun i => i.elim0)) _

/-- **The disc.** For the plane with the interval at its end the module category is `A` and the
distinguished object is the unit object. -/
theorem eq_unit_of_isPointedModule_plane {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier M.carrier] {O : M.carrier}
    (h : IsPointedModule (𝟙 (Surface.plane.{w + 1} false)) A θ M O) :
    M = A ∧ HEq O (𝟙_ A.carrier) := by
  obtain ⟨𝔽, h, hO⟩ := h
  obtain rfl := MarkedSurfaceSanity.cat_eq_algebra_of_isIntervalModuleOf_plane h
  exact ⟨rfl, heq_of_eq (h.1.1.2.unit_unique O
    ((congrArg (𝔽.app _) embeddingEdge_unitMap).trans hO.2))⟩

/-- **The action on the disc** is the tensor product of `A`. -/
theorem nonempty_action_iso_tensor {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    [MonoidalRightAction A.carrier A.carrier] {O : A.carrier}
    (h : IsPointedModule (𝟙 (Surface.plane.{w + 1} false)) A θ A O) :
    Nonempty (Functor.uncurry.obj
        (MonoidalRightAction.curriedAction A.carrier A.carrier).flip ≅
      Functor.uncurry.obj (curriedTensor A.carrier)) :=
  let ⟨_, h, _⟩ := h
  MarkedSurfaceSanity.nonempty_action_iso_tensor_of_isIntervalModuleOf_plane h

/-- **The moduli algebra** of the surface: an algebra in `A` whose object represents the morphisms
from the translates of the distinguished object to the distinguished object. -/
theorem exists_moduliAlgebra {S : Surface.{w + 1} false} {c : Surface.plane.{w + 1} false ⟶ S}
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} [MonoidalRightAction A.carrier M.carrier] {O : M.carrier}
    (h : IsPointedModule c A θ M O) :
    ∃ (B : Mon A.carrier) (e : ∀ a : A.carrier, (O ⊙ᵣ a ⟶ O) ≃ (a ⟶ B.X)),
      (∀ {a a' : A.carrier} (f : a ⟶ a') (g : O ⊙ᵣ a' ⟶ O),
          e a ((O ⊴ᵣ f) ≫ g) = f ≫ e a' g) ∧
        e (𝟙_ A.carrier) (ρᵣ O).hom = MonObj.one (X := B.X) :=
  let ⟨_, h, hO⟩ := h
  MarkedSurfaceSanity.exists_moduliAlgebra_of_isIntervalModuleOf h hO

/-- **Non-example.** The embedding of the plane in itself as the half-plane `x < 0` is no collar of
an interval: the plane continues beyond it. There is no pointed module category for it. -/
theorem not_isPointedModule_halfPlane (A M : Pr.{w, w, w+1} k) [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    [MonoidalRightAction A.carrier M.carrier] (O : M.carrier) :
    ¬ IsPointedModule (Surface.planeProd.{w + 1} IncreasingMap.negExp IncreasingMap.id) A θ M O :=
  fun ⟨𝔽, h, _⟩ => (MarkedSurfaceSanity.not_isIntervalModuleOf_negExp 𝔽 A θ M).1 h

end Published2.MarkedInterval.Sanity
