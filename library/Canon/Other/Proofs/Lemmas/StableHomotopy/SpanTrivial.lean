import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanEquivalences
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistClasses
import Canon.Other.Proofs.StableHomotopy.ReflectionPositive

/-!
# Trivial maps of spans

The map of spans that is trivial in all three places absorbs maps and classes of maps on either
side.

## Main definitions

* `Canon.StableHomotopy.spanTrivialMap`: the map of spans that is trivial in all three places.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum PositivitySpan
open StableSymmetryType.Splitting (trivialBorelMap)

variable {X Y : RestrictionData} {A B : BorelSpectrum TwoGroup}

/-- The twist of a trivial map is trivial. -/
theorem gammaTwistFunctor_map_trivialMap (E F : Spectrum) :
    gammaTwistFunctor.map (trivialMap E F) =
      trivialBorelMap (gammaTwistFunctor.obj E) (gammaTwistFunctor.obj F) :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ =>
    Path.ext (funext fun _ => rfl)))

/-- A trivial map followed by a map is trivial. -/
theorem trivialBorelMap_comp (φ : A ⟶ B) (Z : BorelSpectrum TwoGroup) :
    trivialBorelMap Z A ≫ φ = trivialBorelMap Z B :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun _ => φ.hom.map_base n))

/-- A map followed by a trivial map is trivial. -/
theorem comp_trivialBorelMap (φ : A ⟶ B) (Z : BorelSpectrum TwoGroup) :
    φ ≫ trivialBorelMap B Z = trivialBorelMap A Z :=
  Action.Hom.ext rfl

/-- A map of spectra keeps the trivial maps. -/
theorem trivialMap_comp_hom {E E' : Spectrum} (φ : E ⟶ E') (Z : Spectrum) :
    trivialMap Z E ≫ φ = trivialMap Z E' :=
  Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun _ => φ.map_base n)

/-- The map of spans that is trivial in all three places. -/
def spanTrivialMap (X Y : RestrictionData) : X ⟶ Y where
  bulk := trivialBorelMap _ _
  boundary := trivialBorelMap _ _
  positive := trivialMap _ _
  incl_comm := (comp_trivialBorelMap _ _).trans (trivialBorelMap_comp _ _).symm
  proj_comm := ((congrArg (X.proj ≫ ·) (gammaTwistFunctor_map_trivialMap _ _)).trans
    (comp_trivialBorelMap _ _)).trans (trivialBorelMap_comp _ _).symm

/-- A trivial map of spans followed by a map is trivial. -/
theorem spanTrivialMap_comp {Z : RestrictionData} (φ : Y ⟶ Z) :
    spanTrivialMap X Y ≫ φ = spanTrivialMap X Z :=
  PositivitySpan.hom_ext (trivialBorelMap_comp _ _) (trivialBorelMap_comp _ _)
    (trivialMap_comp_hom _ _)

/-- A map of spans followed by a trivial map is trivial. -/
theorem comp_spanTrivialMap {Z : RestrictionData} (φ : X ⟶ Y) :
    φ ≫ spanTrivialMap Y Z = spanTrivialMap X Z :=
  PositivitySpan.hom_ext (comp_trivialBorelMap _ _) (comp_trivialBorelMap _ _) rfl

/-- The trivial class absorbs every class composed with it. -/
theorem Q_spanTrivialMap_comp {Z : RestrictionData}
    (u : spanEquivalences.Q.obj Y ⟶ spanEquivalences.Q.obj Z) :
    spanEquivalences.Q.map (spanTrivialMap X Y) ≫ u =
      spanEquivalences.Q.map (spanTrivialMap X Z) := by
  let τ : (CategoryTheory.Functor.const spanEquivalences.Localization).obj
      (spanEquivalences.Q.obj X) ⟶ 𝟭 _ :=
    Localization.Construction.natTransExtension
      { app := fun V => spanEquivalences.Q.map (spanTrivialMap X V)
        naturality := fun V V' φ => by
          change 𝟙 _ ≫ spanEquivalences.Q.map (spanTrivialMap X V') =
            spanEquivalences.Q.map (spanTrivialMap X V) ≫ spanEquivalences.Q.map φ
          rw [Category.id_comp, ← Functor.map_comp, spanTrivialMap_comp] }
  have e : ∀ V, τ.app (spanEquivalences.Q.obj V) = spanEquivalences.Q.map (spanTrivialMap X V) :=
    fun V => congr_app (Localization.Construction.whiskerLeft_natTransExtension _) V
  have h := τ.naturality u
  erw [e, e, Category.id_comp] at h
  exact h.symm

/-- A class followed by the trivial class is trivial. -/
theorem comp_Q_spanTrivialMap {Z : RestrictionData}
    (u : spanEquivalences.Q.obj X ⟶ spanEquivalences.Q.obj Y) :
    u ≫ spanEquivalences.Q.map (spanTrivialMap Y Z) =
      spanEquivalences.Q.map (spanTrivialMap X Z) := by
  let τ : 𝟭 spanEquivalences.Localization ⟶
      (CategoryTheory.Functor.const spanEquivalences.Localization).obj
        (spanEquivalences.Q.obj Z) :=
    Localization.Construction.natTransExtension
      { app := fun V => spanEquivalences.Q.map (spanTrivialMap V Z)
        naturality := fun V V' φ => by
          change spanEquivalences.Q.map φ ≫ spanEquivalences.Q.map (spanTrivialMap V' Z) =
            spanEquivalences.Q.map (spanTrivialMap V Z) ≫ 𝟙 _
          rw [Category.comp_id, ← Functor.map_comp, comp_spanTrivialMap] }
  have e : ∀ V, τ.app (spanEquivalences.Q.obj V) = spanEquivalences.Q.map (spanTrivialMap V Z) :=
    fun V => congr_app (Localization.Construction.whiskerLeft_natTransExtension _) V
  have h := τ.naturality u
  erw [e, e, Category.comp_id] at h
  exact h

end StableHomotopy

end Canon

end
