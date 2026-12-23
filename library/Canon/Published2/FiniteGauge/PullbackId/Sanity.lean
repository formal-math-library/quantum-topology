/-
Tests for the pull-back of principal bundles along the identity map.
-/
import Canon.FiniteGauge.Pullback.Sanity
import Canon.Published2.FiniteGauge.PullbackId

/-!
# Tests for the pull-back along the identity map

* The values of the isomorphism and of its inverse at the points of a bundle.
* Pulled back along a map `f` it forgets the middle one of the coordinates `y`, `f y`, `p`, and so
  does the isomorphism for the base of `f` (the unit laws of pulling back).
* It is not the only natural isomorphism: a central element of the group gives another one.
* For a constant map in place of the identity there is none: over the circle the double cover is
  not trivial.
-/

namespace Published2.FiniteGaugeTests

universe u v

open CategoryTheory MulOpposite

open Published2.FiniteGauge _root_.FiniteGauge _root_.FiniteGauge.PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The isomorphism sends the pair of a point of `X` and a point of the bundle over it to the point
of the bundle. -/
theorem pullbackIdIso_hom_app_apply (P : PrincipalBundleB Γ X)
    (q : {q : X × P.TotalSpace // q.1 = P.proj q.2}) :
    Hom.toFun ((pullbackIdIso Γ X).hom.app P) q = q.1.2 :=
  rfl

/-- The inverse sends a point of the bundle to its pair with its image in `X`. -/
theorem pullbackIdIso_inv_app_apply (P : PrincipalBundleB Γ X) (p : P.TotalSpace) :
    (Hom.toFun ((pullbackIdIso Γ X).inv.app P) p : {q : X × P.TotalSpace // q.1 = P.proj q.2}) =
      ⟨(P.proj p, p), rfl⟩ :=
  rfl

/-- The first unit law: pulled back along a map `f`, the isomorphism sends `(y, (f y, p))` to
`(y, p)`. -/
theorem map_pullbackIdIso_apply (P : PrincipalBundleB Γ X) (f : C(Y, X)) (y : Y)
    (p : P.TotalSpace) (h : f y = P.proj p) :
    Hom.toFun ((pullbackFunctor Γ f).map ((pullbackIdIso Γ X).hom.app P))
        (⟨(y, (⟨(f y, p), h⟩ : {q : X × P.TotalSpace // q.1 = P.proj q.2})), rfl⟩ :
          {q : Y × (P.pullback (ContinuousMap.id X)).TotalSpace //
            f q.1 = (P.pullback (ContinuousMap.id X)).proj q.2}) =
      (⟨(y, p), h⟩ : {q : Y × P.TotalSpace // f q.1 = P.proj q.2}) :=
  rfl

/-- The second unit law: on the pull-back along a map `f` the isomorphism of the source of `f`
sends `(y, (y, p))` to `(y, p)`. -/
theorem pullbackIdIso_pullback_apply (P : PrincipalBundleB Γ X) (f : C(Y, X)) (y : Y)
    (p : P.TotalSpace) (h : f y = P.proj p) :
    Hom.toFun ((pullbackIdIso Γ Y).hom.app (P.pullback f))
        (⟨(y, (⟨(y, p), h⟩ : {q : Y × P.TotalSpace // f q.1 = P.proj q.2})), rfl⟩ :
          {q : Y × (P.pullback f).TotalSpace // q.1 = (P.pullback f).proj q.2}) =
      (⟨(y, p), h⟩ : {q : Y × P.TotalSpace // f q.1 = P.proj q.2}) :=
  rfl

/-- For a commutative group with more than one element there is another natural isomorphism, the
one followed by the multiplication by an element. -/
theorem exists_iso_ne_pullbackIdIso {Γ : Type v} [CommGroup Γ] [Nontrivial Γ] [Nonempty X] :
    ∃ η : pullbackFunctor Γ (ContinuousMap.id X) ≅ 𝟭 (PrincipalBundleB Γ X),
      η ≠ pullbackIdIso Γ X := by
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  let μ : 𝟭 (PrincipalBundleB Γ X) ⟶ 𝟭 (PrincipalBundleB Γ X) :=
    { app := fun P =>
        { toFun := fun p : P.TotalSpace => op g • p
          continuous_toFun := P.isQuotientCoveringMap.continuous_const_smul (op g)
          map_smul' := fun h p => smul_comm (op g) h p
          proj_toFun := fun p => P.isQuotientCoveringMap.map_smul (op g) }
      naturality := fun P Q φ => Hom.ext (funext fun p => (Hom.map_smul' φ (op g) p).symm) }
  have hμ : ∀ P, IsIso (μ.app P) := fun P => hom_isIso _
  have := NatIso.isIso_of_isIso_app μ
  refine ⟨pullbackIdIso Γ X ≪≫ asIso μ, fun h => hg ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  have h₁ := congrArg (fun η : pullbackFunctor Γ (ContinuousMap.id X) ≅ 𝟭 _ =>
    Hom.toFun (η.hom.app (trivial Γ X))
      (⟨(x, ((x, 1) : X × Γ)), rfl⟩ :
        {q : X × (trivial Γ X).TotalSpace // q.1 = (trivial Γ X).proj q.2})) h
  have h₂ : (1 : Γ) * g = 1 := congrArg (fun p : X × Γ => p.2) h₁
  rwa [one_mul] at h₂

/-- Pulling back along a constant map of the circle is not the identity functor, because the
double cover of the circle is not trivial. -/
theorem isEmpty_pullbackFunctor_const_iso (x : AddCircle (1 : ℝ)) :
    IsEmpty (pullbackFunctor CircleTwoTorsion (ContinuousMap.const (AddCircle (1 : ℝ)) x) ≅
      𝟭 (FiniteGauge.PrincipalBundleB CircleTwoTorsion (AddCircle (1 : ℝ)))) :=
  ⟨fun η => circleDoubleCover_not_trivial
    (circleDoubleCover.nonempty_pullback_const_iso x |>.map (η.app circleDoubleCover).symm.trans)⟩

end Published2.FiniteGaugeTests
