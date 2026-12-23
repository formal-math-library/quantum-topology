import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelHomotopies
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv
import Canon.Other.Proofs.StableHomotopy.SpherePartition

/-!
# Classes of maps of twists and their underlying classes

Forgetting the action is a functor on homotopy categories; after twisting it is isomorphic to the
identity. So twisting is faithful, every underlying class between twists comes from an equivariant
one, and trivial classes go to trivial classes both ways.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G]

/-- The twist by `γ` on homotopy categories. -/
abbrev gammaTwistClasses : stableEquivalences.Localization ⥤ BorelHomotopyCategory TwoGroup :=
  Localization.Construction.lift (gammaTwistFunctor ⋙ (borelEquivalences TwoGroup).Q)
    fun _ _ _ h => (borelEquivalences TwoGroup).Q_inverts _ (gammaTwistFunctor_map_mem h)

/-- Forgetting the action, on homotopy categories. -/
def borelForgetClasses : BorelHomotopyCategory G ⥤ stableEquivalences.Localization :=
  Localization.Construction.lift (W := borelEquivalences G)
    (Action.forget Spectrum G ⋙ stableEquivalences.Q)
    fun _ _ φ h => MorphismProperty.Q_inverts _ φ.hom h

theorem borelForgetClasses_map_Q {X Y : BorelSpectrum G} (φ : X ⟶ Y) :
    borelForgetClasses.map ((borelEquivalences G).Q.map φ) = stableEquivalences.Q.map φ.hom :=
  Category.id_comp _

theorem borelForgetClasses_map_trivial (X Y : BorelSpectrum G) :
    borelForgetClasses.map ((borelEquivalences G).Q.map (trivialBorelMap X Y)) =
      stableEquivalences.Q.map (Spectrum.trivialMap X.V Y.V) :=
  borelForgetClasses_map_Q _

theorem gammaTwistClasses_map_Q {E F : Spectrum} (φ : E ⟶ F) :
    gammaTwistClasses.map (stableEquivalences.Q.map φ) =
      (borelEquivalences TwoGroup).Q.map (gammaTwistFunctor.map φ) :=
  Category.id_comp _

theorem gammaTwistClasses_map_trivial (E F : Spectrum) :
    gammaTwistClasses.map (stableEquivalences.Q.map (Spectrum.trivialMap E F)) =
      (borelEquivalences TwoGroup).Q.map
        (trivialBorelMap (gammaTwistFunctor.obj E) (gammaTwistFunctor.obj F)) := by
  refine (gammaTwistClasses_map_Q _).trans (congrArg _ (Action.Hom.ext (Spectrum.Hom.ext
    (funext fun q => ContinuousMap.ext fun p => Path.ext (funext fun _ => ?_)))))
  rfl

/-- Twisting and then forgetting the action is isomorphic to the identity. -/
def forgetTwistIso : gammaTwistClasses ⋙ borelForgetClasses ≅ 𝟭 stableEquivalences.Localization :=
  eqToIso (Localization.Construction.uniq _ (Localization.Construction.lift
      (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))) rfl) ≪≫
    nonempty_underlyingTwist_iso.some

/-- The value on stable homotopy of an equivariant class into a twist, with the action forgotten
and the loop coordinate of the twist removed. -/
def untwistedValue {A : BorelSpectrum TwoGroup} {E : Spectrum}
    (u : BorelHomotopyClasses A (gammaTwistFunctor.obj E)) (k : ℤ)
    (c : A.V.StableHomotopyGroup k) : E.StableHomotopyGroup k :=
  Spectrum.inducedMap (forgetTwistIso.app (stableEquivalences.Q.obj E)).hom k
    (Spectrum.inducedMap (borelForgetClasses.map u) k c)

/-- Every underlying class between twists is that of an equivariant one. -/
theorem surjective_borelForgetClasses_twist {E F : Spectrum} :
    Function.Surjective fun u : BorelHomotopyClasses (gammaTwistFunctor.obj E)
      (gammaTwistFunctor.obj F) => borelForgetClasses.map u := by
  intro v
  let i := forgetTwistIso
  refine ⟨gammaTwistClasses.map ((i.app (stableEquivalences.Q.obj E)).inv ≫ v ≫
    (i.app (stableEquivalences.Q.obj F)).hom), ?_⟩
  have h := i.hom.naturality ((i.app (stableEquivalences.Q.obj E)).inv ≫ v ≫
    (i.app (stableEquivalences.Q.obj F)).hom)
  exact (cancel_mono (i.app (stableEquivalences.Q.obj F)).hom).1
    (h.trans (Iso.hom_inv_id_assoc (i.app (stableEquivalences.Q.obj E)) _))

/-- An underlying class that is trivial after twisting is trivial. -/
theorem eq_trivial_of_forget_twist {E F : Spectrum} (u : HomotopyClasses E F)
    (h : borelForgetClasses.map (gammaTwistClasses.map u) =
      stableEquivalences.Q.map (Spectrum.trivialMap _ _)) :
    u = stableEquivalences.Q.map (Spectrum.trivialMap E F) := by
  let i := forgetTwistIso
  refine (cancel_epi (i.hom.app (stableEquivalences.Q.obj E))).1 ?_
  refine (i.hom.naturality u).symm.trans (Eq.trans ?_ (i.hom.naturality _))
  refine congrArg (· ≫ _) (h.trans ?_)
  exact ((congrArg borelForgetClasses.map (gammaTwistClasses_map_trivial E F)).trans
    (borelForgetClasses_map_trivial _ _)).symm

end StableHomotopy

end Canon

end
