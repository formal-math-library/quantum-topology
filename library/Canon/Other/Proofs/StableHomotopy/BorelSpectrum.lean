import Canon.Other.Proofs.StableHomotopy.LoopSuspension
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Borel equivariant spectra

A spectrum with an action of a group by maps of spectra; the Borel homotopy category inverts the
equivariant maps whose underlying maps are stable equivalences.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

/-- A spectrum with a left action of the finite group `G` by maps of spectra, the structure maps
being equivariant for the trivial action on the suspension coordinate.


-/
abbrev BorelSpectrum (G : Type) [Group G] [Finite G] := Action Spectrum G

/-- The Borel weak equivalences: equivariant maps whose underlying maps are stable equivalences.

-/
def borelEquivalences (G : Type) [Group G] [Finite G] : MorphismProperty (BorelSpectrum G) :=
  fun _ _ φ => stableEquivalences φ.hom

/-- The homotopy category of Borel `G`-spectra: the Borel weak equivalences inverted.

-/
abbrev BorelHomotopyCategory (G : Type) [Group G] [Finite G] := (borelEquivalences G).Localization

/-- The set `[X, Y]_G` of morphisms between `X` and `Y` in the Borel homotopy category.

-/
abbrev BorelHomotopyClasses {G : Type} [Group G] [Finite G] (X Y : BorelSpectrum G) :=
  (borelEquivalences G).Q.obj X ⟶ (borelEquivalences G).Q.obj Y

/-- The group `ℤ/2` of order two, which acts in the applications, written multiplicatively.

-/
abbrev TwoGroup := Multiplicative (ZMod 2)

/-- The spectrum `E` with the trivial action of `G`, Mathlib's `Action.trivial`. -/
abbrev trivialBorel (G : Type) [Group G] [Finite G] (E : Spectrum) : BorelSpectrum G :=
  Action.trivial G E

/-- The identity for `0` and the reversal of loops for `1`. -/
def reflectLoop (E : Spectrum) (g : TwoGroup) : E.loop ⟶ E.loop :=
  if g.toAdd = 0 then 𝟙 _ else E.reverse

theorem reflectLoop_one (E : Spectrum) : reflectLoop E 1 = 𝟙 _ := if_pos rfl

theorem reflectLoop_mul (E : Spectrum) (g h : TwoGroup) :
    reflectLoop E (g * h) = reflectLoop E h ≫ reflectLoop E g := by
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz g.toAdd with hg | hg <;> rcases hz h.toAdd with hh | hh <;>
    simp [reflectLoop, hg, hh, h2, toAdd_mul, Spectrum.reverse_comp_reverse]

theorem loopMap_comp_reflectLoop {E F : Spectrum} (φ : E ⟶ F) (g : TwoGroup) :
    Spectrum.loopMap φ ≫ reflectLoop F g = reflectLoop E g ≫ Spectrum.loopMap φ := by
  unfold reflectLoop
  split_ifs
  · rw [Category.id_comp, Category.comp_id]
  · exact Spectrum.loopMap_comp_reverse _

theorem loopMap_shiftMap_id (E : Spectrum) :
    Spectrum.loopMap (Spectrum.shiftMap (𝟙 E) 1) = 𝟙 (E.shift 1).loop := by
  refine Spectrum.Hom.ext (funext fun n => ?_)
  ext (p : Path _ _)
  exact Path.ext rfl

theorem loopMap_shiftMap_comp {E F G : Spectrum} (φ : E ⟶ F) (ψ : F ⟶ G) :
    Spectrum.loopMap (Spectrum.shiftMap (φ ≫ ψ) 1) =
      Spectrum.loopMap (Spectrum.shiftMap φ 1) ≫ Spectrum.loopMap (Spectrum.shiftMap ψ 1) := by
  refine Spectrum.Hom.ext (funext fun n => ?_)
  ext (p : Path _ _)
  exact Path.ext rfl

/-- The twist `X^γ = S^(1-σ) ∧ X` of a spectrum with an action of the group of order two: in
level `n` the loops in the level `1 + n` of `X`, an element acting by its action on the values
and, if it is not the identity, by reversal of the loops.


-/
def gammaTwist (X : BorelSpectrum TwoGroup) : BorelSpectrum TwoGroup where
  V := (X.V.shift 1).loop
  ρ :=
    { toFun := fun g => Spectrum.loopMap (Spectrum.shiftMap (X.ρ g) 1) ≫ reflectLoop _ g
      map_one' := by
        rw [reflectLoop_one, map_one, Category.comp_id]
        exact loopMap_shiftMap_id X.V
      map_mul' := fun g h => by
        change _ = (_ ≫ _) ≫ (_ ≫ _)
        rw [map_mul, End.mul_def, loopMap_shiftMap_comp, reflectLoop_mul, Category.assoc,
          Category.assoc]
        congr 1
        rw [← Category.assoc, loopMap_comp_reflectLoop, Category.assoc] }

/-- On a spectrum with trivial action the twist acts by reversal of the loops alone. -/
theorem gammaTwist_trivialBorel_ρ (E : Spectrum) (g : TwoGroup) :
    (gammaTwist (trivialBorel TwoGroup E)).ρ g = reflectLoop (E.shift 1) g := by
  change Spectrum.loopMap (Spectrum.shiftMap (𝟙 E) 1) ≫ _ = _
  rw [loopMap_shiftMap_id]
  exact Category.id_comp _

/-- The natural action of the virtual representation `γ = 1 - σ`: the functor sending a spectrum to
the twist of it with trivial action, a section of forgetting the action up to suspension and loops.


-/
def gammaTwistFunctor : Spectrum ⥤ BorelSpectrum TwoGroup where
  obj E := gammaTwist (trivialBorel TwoGroup E)
  map {E F} φ :=
    { hom := Spectrum.loopMap (Spectrum.shiftMap φ 1)
      comm := fun g => by
        rw [gammaTwist_trivialBorel_ρ, gammaTwist_trivialBorel_ρ]
        exact (loopMap_comp_reflectLoop _ g).symm }
  map_id E := Action.Hom.ext (loopMap_shiftMap_id E)
  map_comp φ ψ := Action.Hom.ext (loopMap_shiftMap_comp φ ψ)

theorem gammaTwistFunctor_map_mem {E F : Spectrum} {φ : E ⟶ F} (h : stableEquivalences φ) :
    borelEquivalences TwoGroup (gammaTwistFunctor.map φ) :=
  Spectrum.loopMap_mem (Spectrum.shiftMap_mem h 1)

end StableHomotopy

end Canon

end
