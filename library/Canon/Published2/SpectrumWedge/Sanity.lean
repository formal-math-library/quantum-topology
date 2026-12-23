/-
Sanity checks for the wedge of spectra.
-/
import Canon.Lemmas.Links2.SpectrumWedge
import Canon.Published2.SpectrumWedge
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The wedge of spectra: sanity checks

* The wedge with its inclusions is the coproduct of the family in the category of spectra.
* Every member of the family is a retract of the wedge.
* The wedge of two spectra with two points on every level has three points on every level, one less
  than the product.
* The wedge of no spectrum is the spectrum of points.
-/

namespace Published2.SpectrumWedge.Tests

universe u

open CategoryTheory Limits

variable {J : Type u} (E : J → SequentialSpectrum.{u})

/-- The wedge is the coproduct in the category of spectra. -/
theorem nonempty_isColimit : Nonempty (IsColimit (Cofan.mk (wedge E) (inclusion E))) :=
  SpectrumWedge.nonempty_isColimit E

/-- Every member is a retract of the wedge, and the projection kills the other members. -/
theorem exists_projection (j : J) : ∃ p : wedge E ⟶ E j, inclusion E j ≫ p = 𝟙 (E j) ∧
    ∀ i ≠ j, ∀ n y, p.app n ((inclusion E i).app n y) = (E j).base n :=
  SpectrumWedge.exists_projection E j

/-- Two spectra with two points on every level: the wedge has three. -/
theorem card_wedge_bool (n : ℕ) :
    Nat.card ((wedge fun _ : Fin 2 => (⟨fun _ => Bool, fun _ => false, fun _ => .const _ false,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ : SequentialSpectrum)).space n) = 3 := by
  let e : WedgeSum.Wedge (fun _ : Fin 2 => false) ≃ Option (Fin 2) :=
    { toFun := Quot.lift (Sum.elim (fun _ => none) fun x => if x.2 then some x.1 else none)
        (by rintro _ _ ⟨j, rfl, rfl⟩; rfl)
      invFun := fun o => o.elim (WedgeSum.basePoint _) fun j => WedgeSum.inclusion _ j true
      left_inv := by
        rintro ⟨_ | ⟨j, _ | _⟩⟩
        exacts [rfl, Quot.sound ⟨j, rfl, rfl⟩, rfl]
      right_inv := by rintro (_ | j) <;> rfl }
  exact (Nat.card_congr e).trans (by simp)

/-- In this example the point of a member that is not its base point stays different from the base
point. -/
theorem inclusion_ne_base (n : ℕ) :
    (inclusion (fun _ : Fin 2 => (⟨fun _ => Bool, fun _ => false, fun _ => .const _ false,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ : SequentialSpectrum)) 0).app n true ≠
        (wedge _).base n := by
  set E := fun _ : Fin 2 => (⟨fun _ => Bool, fun _ => false, fun _ => .const _ false,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ : SequentialSpectrum)
  obtain ⟨p, hp, -⟩ := SpectrumWedge.exists_projection E 0
  intro h
  have h' : (true : Bool) = p.app n ((inclusion E 0).app n true) :=
    congrArg (fun f : E 0 ⟶ E 0 => f.app n true) hp.symm
  rw [h, p.app_base] at h'
  exact Bool.noConfusion h'

/-- The wedge of no spectrum has one point on every level. -/
theorem subsingleton_wedge [IsEmpty J] (n : ℕ) : Subsingleton ((wedge E).space n) :=
  subsingleton_of_forall_eq ((wedge E).base n) fun p =>
    (eq_or_exists E n p).resolve_right fun ⟨j, _⟩ => isEmptyElim j

end Published2.SpectrumWedge.Tests
