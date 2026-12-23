/-
Tests for homotopy coherent diagrams as maps to the homotopy coherent nerve.
-/
import Canon.Published3.HomotopyCoherent.Nerve

/-!
# Tests for homotopy coherent diagrams as maps to the homotopy coherent nerve

Every homotopy coherent diagram comes from exactly one map of nerves.
-/

namespace Published3.CoherentFunctor.NerveSanity

universe v u v' u'

open CategoryTheory SimplicialCategory Simplicial

variable {P : Type u'} [Category.{v'} P] {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The map of nerves that a homotopy coherent diagram gives. -/
def toNerve (F : CoherentFunctor P C) : NerveMap P C where
  app _ := ↾fun σ => ⟨F.onChain σ.down⟩
  naturality _ _ θ := by
    ext σ
    exact congrArg ULift.up (F.onChain_reindex θ.unop.toOrderHom σ.down)

theorem toNerve_ofNerve (f : NerveMap P C) : toNerve (ofNerve f) = f := by
  ext n σ
  exact congrArg ULift.up (onChain_ofNerve f σ.down)

/-- The diagram of the map of nerves of a diagram is this diagram. -/
theorem ofNerve_toNerve (F : CoherentFunctor P C) : ofNerve (toNerve F) = F :=
  ext_onChain fun σ => onChain_ofNerve (toNerve F) σ

/-- Homotopy coherent diagrams are the same as maps of nerves. -/
theorem bijective_ofNerve : Function.Bijective (ofNerve : NerveMap P C → CoherentFunctor P C) :=
  Function.bijective_iff_has_inverse.2 ⟨toNerve, toNerve_ofNerve, ofNerve_toNerve⟩

/-- The restriction of a diagram belongs to the composite with the map of nerves of the functor. -/
theorem restrict_ofNerve {Q : Type u'} [Category.{v'} Q] (G : Q ⥤ P) (f : NerveMap P C) :
    (ofNerve f).restrict G = ofNerve (SSet.uliftFunctor.map (nerveMap G) ≫ f) :=
  ext_onChain fun σ => (onChain_ofNerve f (σ ⋙ G)).trans
    (onChain_ofNerve (SSet.uliftFunctor.map (nerveMap G) ≫ f) σ).symm

/-- Every homotopy coherent triangle comes from a map of nerves, whether it commutes or not. -/
theorem exists_ofNerve_eq (F : CoherentFunctor (Fin 3) (SimplicialThickening (Fin 3))) :
    ∃ f : NerveMap (Fin 3) (SimplicialThickening (Fin 3)), ofNerve f = F :=
  bijective_ofNerve.2 F

end Published3.CoherentFunctor.NerveSanity
