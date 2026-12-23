import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Published2.Spectrum.SmashUnit
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Tests for the unit isomorphism of the smash product of a spectrum with a space

The map is an isomorphism, natural in the spectrum, and its inverse sends `[x, s]` to `x`.  The sphere
`S⁰` can also be taken as the cube of dimension zero modulo its boundary, which is empty.
-/

namespace Published2.Spectrum

universe u

open CategoryTheory SequentialSpectrum
open scoped unitInterval

variable (E : SequentialSpectrum.{u})

/-- The map is an isomorphism of spectra, and the inverse sends `[x, s]` to `x` if `s` is not the base
point. -/
theorem exists_smashUnit_inverse : ∃ g : E.smash Bool false ⟶ E,
    smashUnit E ≫ g = 𝟙 E ∧ g ≫ smashUnit E = 𝟙 _ ∧
      ∀ n x, Hom.app g n (E.smashMk Bool false n (x, true)) = x := by
  have key {n : ℕ} {p : E.space n × Bool} (hp : E.IsCollapsed Bool {false} n p) :
      (bif p.2 then p.1 else E.base n) = E.base n := by
    obtain ⟨x, s⟩ := p
    cases s
    · rfl
    · exact hp.resolve_right Bool.noConfusion
  refine ⟨{
    app n := ⟨Quot.lift (fun p => bif p.2 then p.1 else E.base n) fun p q h =>
        (key h.1).trans (key h.2).symm,
      continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun s => by
        cases s
        · exact continuous_const
        · exact continuous_id)⟩
    app_base _ := rfl
    app_structMap n t := Quot.ind fun (x, s) => by
      cases s
      · exact (E.structMap_base n t).symm
      · rfl }, rfl, hom_ext fun n => Quot.ind fun (x, s) => ?_, fun n x => rfl⟩
  cases s
  · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩
  · rfl

/-- The map is an isomorphism. -/
theorem isIso_smashUnit : IsIso (smashUnit E) :=
  have ⟨g, h, h', _⟩ := exists_smashUnit_inverse E
  ⟨g, h, h'⟩

/-- The map is natural. -/
theorem smashUnit_naturality {E' : SequentialSpectrum.{u}} (f : E ⟶ E') :
    f ≫ smashUnit E' = smashUnit E ≫ smashPairMap Bool {false} f false :=
  rfl

/-- With the cube of dimension zero modulo its boundary as `S⁰`, the map is `x ↦ [x, 0]`. -/
theorem exists_smashUnit_cube :
    ∃ e : E.smashPair (Fin 0 → I) (Cube.boundary (Fin 0)) 0 ⟶ E.smash Bool false, IsIso e ∧
      ∀ n x, Hom.app e n (Quot.mk _ (x, 0)) = Hom.app (smashUnit E) n x := by
  have key {n : ℕ} {p : E.space n × (Fin 0 → I)}
      (hp : E.IsCollapsed _ (Cube.boundary (Fin 0)) n p) : p.1 = E.base n :=
    hp.resolve_right fun ⟨i, _⟩ => i.elim0
  let c : E.smashPair (Fin 0 → I) (Cube.boundary (Fin 0)) 0 ⟶ E :=
    { app n := ⟨Quot.lift Prod.fst fun _ _ h => (key h.1).trans (key h.2).symm,
        continuous_quot_lift _ continuous_fst⟩
      app_base _ := rfl
      app_structMap _ _ := Quot.ind fun _ => rfl }
  have : IsIso c := ⟨{
    app n := ⟨fun x => Quot.mk _ (x, 0), by fun_prop⟩
    app_base _ := rfl
    app_structMap _ _ _ := rfl },
    hom_ext fun n => Quot.ind fun p =>
      congrArg (fun s => (Quot.mk _ (p.1, s) : E.SmashSpace _ (Cube.boundary (Fin 0)) n))
        (Subsingleton.elim 0 p.2), rfl⟩
  have := isIso_smashUnit E
  exact ⟨c ≫ smashUnit E, inferInstance, fun _ _ => rfl⟩

end Published2.Spectrum
