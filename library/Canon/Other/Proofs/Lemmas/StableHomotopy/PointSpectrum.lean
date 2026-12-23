import Canon.Other.Proofs.StableHomotopy.AndersonDual
import Canon.Other.Proofs.StableHomotopy.BorelSpectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSpectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereYoneda

/-!
# Classes of maps out of a point

The trivial class absorbs every class composed with it; hence there is one class out of the
one-point spectrum, and one out of its twist in the Borel homotopy category.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum

/-- Composing a trivial class with any class gives a trivial class. -/
theorem Q_trivialMap_comp {A B C : Spectrum} (u : HomotopyClasses B C) :
    stableEquivalences.Q.map (Spectrum.trivialMap A B) ≫ u =
      stableEquivalences.Q.map (Spectrum.trivialMap A C) := by
  let τ : (CategoryTheory.Functor.const stableEquivalences.Localization).obj
      (stableEquivalences.Q.obj A) ⟶ 𝟭 _ :=
    Localization.Construction.natTransExtension
      { app := fun X => stableEquivalences.Q.map (Spectrum.trivialMap A X)
        naturality := fun X Y φ => by
          change 𝟙 _ ≫ stableEquivalences.Q.map (Spectrum.trivialMap A Y) =
            stableEquivalences.Q.map (Spectrum.trivialMap A X) ≫ stableEquivalences.Q.map φ
          rw [Category.id_comp, ← CategoryTheory.Functor.map_comp]
          refine congrArg stableEquivalences.Q.map
            (Spectrum.Hom.ext (funext fun k => ContinuousMap.ext fun _ => ?_))
          exact (φ.map_base k).symm }
  have e : ∀ X, τ.app (stableEquivalences.Q.obj X) =
      stableEquivalences.Q.map (Spectrum.trivialMap A X) := fun X =>
    congr_app (Localization.Construction.whiskerLeft_natTransExtension _) X
  have h := τ.naturality u
  erw [e, e, Category.id_comp] at h
  exact h.symm

/-- The one-point spectrum. -/
abbrev pointSpectrum : Spectrum := levelZeroSpectrum (TopCat.of PUnit) PUnit.unit

/-- The twist of the one-point spectrum. -/
abbrev pointTwist : BorelSpectrum TwoGroup := gammaTwistFunctor.obj pointSpectrum

/-- Every space of the one-point spectrum is a point. -/
theorem subsingleton_pointSpace (j : ℕ) : Subsingleton (pointSpectrum.space j) := by
  cases j <;> exact inferInstanceAs (Subsingleton PUnit)

/-- Every space of the twist of the one-point spectrum is a point. -/
theorem subsingleton_pointTwist (j : ℕ) : Subsingleton (pointTwist.V.space j) :=
  ⟨fun _ _ => Path.ext (funext fun _ => (subsingleton_pointSpace (1 + j)).elim _ _)⟩

/-- There is one class of maps out of the one-point spectrum. -/
theorem subsingleton_fromPoint (T : Spectrum) : Subsingleton (HomotopyClasses pointSpectrum T) :=
  ⟨fun u v => by
    have e : stableEquivalences.Q.map (trivialMap pointSpectrum pointSpectrum) = 𝟙 _ := by
      rw [show trivialMap pointSpectrum pointSpectrum = 𝟙 pointSpectrum from Spectrum.Hom.ext
        (funext fun j => ContinuousMap.ext fun _ => (subsingleton_pointSpace j).elim _ _)]
      exact stableEquivalences.Q.map_id pointSpectrum
    have k : ∀ w : HomotopyClasses pointSpectrum T,
        w = stableEquivalences.Q.map (trivialMap pointSpectrum T) := fun w => by
      refine Eq.trans ?_ (Q_trivialMap_comp w)
      rw [e, Category.id_comp]
    rw [k u, k v]⟩

/-- The map out of the twist of the one-point spectrum. -/
def fromPointTwist (A : BorelSpectrum TwoGroup) : pointTwist ⟶ A where
  hom := trivialMap _ _
  comm g := Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun _ =>
    ((A.ρ g).map_base j).symm)

/-- It is the only map out of the twist of the one-point spectrum. -/
theorem eq_fromPointTwist {A : BorelSpectrum TwoGroup} (φ : pointTwist ⟶ A) :
    φ = fromPointTwist A :=
  Action.Hom.ext (Spectrum.Hom.ext (funext fun j => ContinuousMap.ext fun p =>
    (congrArg (φ.hom.app j) ((subsingleton_pointTwist j).elim p _)).trans (φ.hom.map_base j)))

/-- There is one class of maps out of the twist of the one-point spectrum. -/
theorem subsingleton_fromPointTwist (Z : BorelSpectrum TwoGroup) :
    Subsingleton (BorelHomotopyClasses pointTwist Z) := by
  refine ⟨fun u v => ?_⟩
  let τ : (CategoryTheory.Functor.const (borelEquivalences TwoGroup).Localization).obj
      ((borelEquivalences TwoGroup).Q.obj pointTwist) ⟶ 𝟭 _ :=
    Localization.Construction.natTransExtension
      { app := fun X => (borelEquivalences TwoGroup).Q.map (fromPointTwist X)
        naturality := fun X Y φ => by
          change 𝟙 _ ≫ (borelEquivalences TwoGroup).Q.map (fromPointTwist Y) =
            (borelEquivalences TwoGroup).Q.map (fromPointTwist X) ≫
              (borelEquivalences TwoGroup).Q.map φ
          rw [Category.id_comp, ← CategoryTheory.Functor.map_comp]
          exact congrArg _ (eq_fromPointTwist _).symm }
  have e : ∀ X, τ.app ((borelEquivalences TwoGroup).Q.obj X) =
      (borelEquivalences TwoGroup).Q.map (fromPointTwist X) :=
    fun X => congr_app (Localization.Construction.whiskerLeft_natTransExtension _) X
  have k : ∀ w : BorelHomotopyClasses pointTwist Z,
      w = (borelEquivalences TwoGroup).Q.map (fromPointTwist Z) := fun w => by
    have h := τ.naturality w
    erw [e, e, Category.id_comp, ← eq_fromPointTwist (𝟙 pointTwist),
      CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h.symm
  exact (k u).trans (k v).symm

end StableHomotopy

end Canon

end
