import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismLurie.FibrewiseBounded
import Canon.CobordismLurie.FunctorMaps.Sanity
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.StandardForms.AnySize.GammaMap

/-!
# Tests for lifted maps of `Γ`-objects

* Simplex by simplex the lifted map is the small one, and in the lowest universe the isomorphism
  of a small `Γ`-object with its lift carries one to the other.
* Lifting respects identities and composites, and every map of lifted `Γ`-objects is the lift of
  exactly one small map.
* The lifted map is a weak homotopy equivalence at a level exactly when the small one is.
* A theory on lifted objects, restricted along the lift of `k`, takes at the lift of a cell `p` the
  value that it took at the lift of `k p`.
* The lift of the inclusion of the framed bordisms among the fibrewise bounded ones sends the
  lifted framed point to the lifted framed point; the lift of doubling on a commutative monoid
  doubles, so it is neither the identity nor constant.
-/

namespace StandardForms.AnySize.GammaMapSanity

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

universe w

variable {n : ℕ} {A B D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Simplex by simplex the lifted map is the small one. -/
theorem down_app (k : A ⟶ B) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ) (x : (((liftGamma.{w} A).obj m).obj K).obj c) :
    (ULift.down ((((liftGammaMap.{w} k).app m).app K).app c x) : ((B.obj m).obj K).obj c) =
      ((k.app m).app K).app c (ULift.down x) :=
  rfl

/-- In the lowest universe the isomorphisms with the lifts carry the small map to the lifted
one. -/
theorem up_comp (k : A ⟶ B) :
    AnyUniverseSanity.up A ≫ liftGammaMap.{0} k = k ≫ AnyUniverseSanity.up B :=
  rfl

/-- The lift of the identity is the identity. -/
theorem lift_id : liftGammaMap.{w} (𝟙 A) = 𝟙 (liftGamma.{w} A) :=
  rfl

/-- The lift of a composite is the composite of the lifts. -/
theorem lift_comp (k : A ⟶ B) (l : B ⟶ D) :
    liftGammaMap.{w} (k ≫ l) = liftGammaMap.{w} k ≫ liftGammaMap.{w} l :=
  rfl

/-- Every map of lifted `Γ`-objects is the lift of exactly one small map. -/
theorem bijective : Function.Bijective
    (liftGammaMap.{w} : (A ⟶ B) → (liftGamma.{w} A ⟶ liftGamma.{w} B)) :=
  (((SSet.Ulift.fullyFaithful.{w, 0}.whiskeringRight _).whiskeringRight _).map_bijective A B)

/-- The lifted map is a weak homotopy equivalence at a level exactly when the small one is. -/
theorem isWeakEquivalence_iff (k : A ⟶ B) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((liftGammaMap.{w} k).app m).app K) ↔
      IsWeakEquivalence ((k.app m).app K) := by
  rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat, ← SSet.Ulift.isWeakEquivalence_iff_higherCat]
  exact SSet.Ulift.isWeakEquivalence_map_iff _

/-- A theory on lifted objects, restricted along the lift of `k`, takes at the lift of a cell `p`
the value that it took at the lift of `k p`. -/
theorem funPrecomp_evalAt (k : A ⟶ B) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    (funPrecomp (liftGammaMap.{w} k) C).app (op (zeroIndex n)) ≫
        symmMonoidalFun.evalAt (A := liftGamma.{w} A) C K (ULift.up p) =
      symmMonoidalFun.evalAt (A := liftGamma.{w} B) C K
        (ULift.up (((k.app (1 : ℕ)).app K).app (op ⦋0⦌) p)) :=
  FunctorMapsSanity.evalAt_funPrecomp (liftGammaMap.{w} k) K (ULift.up p)

/-- The lifted inclusion of the framed bordisms among the fibrewise bounded ones sends the lifted
point to the lifted point. -/
theorem toFib_point (n : ℕ) :
    objMap ((liftGammaMap.{w} (PBordFrGamma.toFib n n)).app (1 : ℕ))
        (ULift.up (HigherBord.PBordFrGamma.point n)) =
      ULift.up (objMap ((PBordFrGamma.toFib n n).app (1 : ℕ)) (HigherBord.PBordFrGamma.point n)) :=
  rfl

/-- The lift of doubling on the natural numbers doubles. -/
theorem double (n a : ℕ) :
    gammaConst.toElement (ULift.down (objMap ((liftGammaMap.{w} ((gammaConst n).map
        (AddCommMonCat.ofHom (AddMonoidHom.id ℕ + .id ℕ)))).app (1 : ℕ))
      (ULift.up (gammaConst.ofElement n (op (zeroIndex n)) a)))) = a + a :=
  rfl

end StandardForms.AnySize.GammaMapSanity
