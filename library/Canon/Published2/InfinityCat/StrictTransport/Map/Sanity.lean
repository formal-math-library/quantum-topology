import Canon.Lemmas.InfinityCat.FibrewiseEquivalenceSections
import Canon.Published2.InfinityCat.StrictTransport.Map
import Canon.Published2.InfinityCat.StrictTransport.Sanity

/-!
# Tests for the action of a map of fibrations on strict transports

* A section under `i` goes to its composite with the map, and its value at `i` to the image of the
  value.
* The identity acts as the identity, and a composite as the composite.
* A map of coCartesian fibrations that is an equivalence on every fibre acts by equivalences.
-/

namespace Published2.StrictTransportMapSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open StrictTransportSanity

variable {I : Type u} [Category.{u} I] {X Y Z : SSet.{u}} {p : X ⟶ nerve I} {q : Y ⟶ nerve I}
  {r : Z ⟶ nerve I} (F : X ⟶ Y) (w : F ≫ q = p)
  (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))

/-- A section under `i` goes to its composite with the map. -/
theorem sectionOf_map_app (i : I) (x : ((strictTransport p).obj i) _⦋0⦌) :
    sectionOf q (((strictTransportMap F w hF).app i).app _ x) = sectionOf p x ≫ F :=
  rfl

/-- The value at `i` of a section goes to its image. -/
theorem valueAt_map_app (i : I) (x : ((strictTransport p).obj i) _⦋0⦌) :
    valueAt q (((strictTransportMap F w hF).app i).app _ x) = F.app _ (valueAt p x) :=
  rfl

/-- The identity acts as the identity. -/
theorem map_id : strictTransportMap (𝟙 X) (Category.id_comp p) (fun _ h => h) = 𝟙 _ :=
  rfl

/-- A composite acts as the composite. -/
theorem map_comp (G : Y ⟶ Z) (w' : G ≫ r = q)
    (hG : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (G.app _ e)) :
    strictTransportMap (F ≫ G) ((Category.assoc _ _ _).trans ((congrArg (F ≫ ·) w').trans w))
        (fun e h => hG _ (hF e h)) =
      strictTransportMap F w hF ≫ strictTransportMap G w' hG :=
  rfl

/-- A map of coCartesian fibrations that is an equivalence on every fibre acts by equivalences. -/
theorem isEquivalence_app (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
    (hfib : ∀ s, IsEquivalence (fibreMap F w s)) (i : I) :
    IsEquivalence ((strictTransportMap F w hF).app i) := by
  subst w
  have := ChainColimit.quasicategory_stdSimplex.{u} 0
  exact isEquivalence_coCartesianSections_map (Φ := (strictTransportMap F rfl hF).app i) hq hp hF hfib
    rfl

end Published2.StrictTransportMapSanity
