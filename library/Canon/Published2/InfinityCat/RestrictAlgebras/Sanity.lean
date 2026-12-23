import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad
import Canon.Published2.InfinityCat.RestrictAlgebras

/-!
# Tests of the restriction of algebras

* The restriction of an algebra is its composite with the map of ∞-operads.
* Restriction along the identity is the identity, and restriction along a composite is restriction
  in two steps.
* An algebra restricts to every full suboperad.
-/

namespace Published2.RestrictAlgebrasSanity

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

universe u

variable {O O' O'' P : SSet.{u}} {p : O ⟶ NFin.{u}} {p' : O' ⟶ NFin.{u}} {p'' : O'' ⟶ NFin.{u}}
  {F : O' ⟶ O} {G : O'' ⟶ O'} (q : P ⟶ NFin.{u})

/-- The restriction of an algebra is its composite with the map of ∞-operads. -/
theorem homVertexEquiv_restrictAlgebras (hF : IsOperadMap p' p F) (A : (operadAlgebras p q : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv O' P).symm ((restrictAlgebras hF q).app _ A).1 = F ≫ (homVertexEquiv O P).symm A.1 :=
  rfl

/-- Restriction along the identity is the identity. -/
theorem restrictAlgebras_id (h : IsOperadMap p p (𝟙 O)) : restrictAlgebras h q = 𝟙 _ := by
  rw [← cancel_mono (operadAlgebras p q).ι, restrictAlgebras, Subcomplex.lift_ι, MonoidalClosed.pre_id]
  rfl

/-- Restriction along a composite is restriction in two steps. -/
theorem restrictAlgebras_comp (hF : IsOperadMap p' p F) (hG : IsOperadMap p'' p' G)
    (h : IsOperadMap p'' p (G ≫ F)) :
    restrictAlgebras h q = restrictAlgebras hF q ≫ restrictAlgebras hG q := by
  rw [← cancel_mono (operadAlgebras p'' q).ι, Category.assoc, restrictAlgebras, restrictAlgebras,
    restrictAlgebras, Subcomplex.lift_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, MonoidalClosed.pre_map]
  rfl

/-- The inclusion of a full suboperad is a map of ∞-operads, so that algebras can be restricted
along it. -/
theorem isOperadMap_fullSuboperad (hp : IsInfinityOperad p) (D : Set (Color p)) :
    IsOperadMap ((fullSuboperad p D).ι ≫ p) p (fullSuboperad p D).ι :=
  ⟨rfl, fun _ he => ⟨he.1, isCoCartesianEdge_of_fullSuboperad hp he.1 he.2⟩⟩

end Published2.RestrictAlgebrasSanity
