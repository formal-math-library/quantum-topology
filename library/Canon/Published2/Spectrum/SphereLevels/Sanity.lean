import Canon.CobordismProgram.InfiniteLoop.Sanity
import Canon.Lemmas.Links2.SphereSmash
import Canon.Lemmas.StableHomotopy.SuspensionShift
import Canon.Published2.Spectrum.SphereLevels

/-!
# Tests for the infinite loop spaces of the suspensions of a spectrum

The smash product with `S^m` shifts the homotopy groups by `m`, and it is the smash product with the
cube `I^m` modulo its boundary.  The set of components of the level `m` of the spectrum of infinite
loop spaces is the homotopy group of degree `-m` of the spectrum.
-/

namespace Published2.Spectrum

universe u

open CategoryTheory CobordismProgram MonoidalCategory Simplicial
open scoped unitInterval

section SphereSmash

variable (E : SequentialSpectrum.{u}) (m : ℕ)

/-- The smash product with `S^m` is the `m`-fold suspension. -/
theorem sphereSmash_obj : (sphereSmash m).obj E = SequentialSpectrum.suspension^[m] E := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- A map acts on the points of the spectrum and leaves the points of the sphere alone. -/
theorem sphereSmash_map_app {E E' : SequentialSpectrum.{u}} (f : E ⟶ E') (n : ℕ)
    (x : ((sphereSmash m).obj E).space n) (t : I) :
    SequentialSpectrum.Hom.app ((sphereSmash (m + 1)).map f) n
        (((sphereSmash m).obj E).suspensionMk n (x, t)) =
      ((sphereSmash m).obj E').suspensionMk n
        (SequentialSpectrum.Hom.app ((sphereSmash m).map f) n x, t) :=
  rfl

/-- The homotopy groups of `E ∧ S^m` are those of `E`, shifted by `m`. -/
theorem nonempty_homotopyGroup_sphereSmash (n : ℤ) :
    Nonempty (E.homotopyGroup n ≃* ((sphereSmash m).obj E).homotopyGroup (n + m)) := by
  induction m with
  | zero => exact (add_zero n).symm ▸ ⟨MulEquiv.refl _⟩
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact ⟨ih.some.trans (((sphereSmash m).obj E).suspensionHomotopyGroupEquiv (n + m))⟩

/-- The smash product with `S^m` is the smash product with the cube `I^m` modulo its boundary. -/
theorem nonempty_sphereSmash_iso : Nonempty ((sphereSmash m).obj E ≅
    E.smashPair (Fin m → I) (Cube.boundary (Fin m)) 0) :=
  ⟨(SphereSmash.cubeIso m).app E⟩

end SphereSmash

section SphereLevels

variable (E : SequentialSpectrum.{0}) (m : ℕ)

/-- The level `m` is the infinite loop space of `E ∧ S^m`. -/
theorem sphereLevels_obj_X :
    (sphereLevels.obj E).X m = infiniteLoop.obj ((sphereSmash m).obj E) :=
  rfl

/-- A map induces in the level `m` the map of infinite loop spaces. -/
theorem sphereLevels_map_app {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') :
    SSet.Spectrum.Hom.app (sphereLevels.map f) m = infiniteLoop.map ((sphereSmash m).map f) :=
  rfl

/-- The spectrum of the spaces of loops in `E_q ∧ S^m`: a loop `γ` and a point `t` of the circle go
to the loop `x ↦ [γ(x), t]`. -/
theorem stage_structMap (q : ℕ) (t : I)
    (γ : GenLoop (Fin q) (((sphereSmash m).obj E).space q) (((sphereSmash m).obj E).base q))
    (x : Fin q → I) :
    (show GenLoop (Fin q) (((sphereSmash (m + 1)).obj E).space q) _ from
      (LoopLevels.stage (fun m => (sphereSmash m).obj E) (fun _ => 𝟙 _) q).structMap m (t, γ)) x =
        ((sphereSmash m).obj E).suspensionMk q (γ x, t) :=
  rfl

/-- The structure map is that of the spaces of loops in `E_q ∧ S^m`. -/
theorem ι_sphereLevels_σ (q : ℕ) :
    (Limits.colimit.ι (loopSystem ((sphereSmash m).obj E)) q ▷ Δ[1]) ≫ (sphereLevels.obj E).σ m =
      (singularSpectrum.obj
        (LoopLevels.stage (fun m => (sphereSmash m).obj E) (fun _ => 𝟙 _) q)).σ m ≫
          Limits.colimit.ι (loopSystem ((sphereSmash (m + 1)).obj E)) q :=
  ((LoopLevels.ι (fun m => (sphereSmash m).obj E) (fun _ => 𝟙 _) q).σ m).symm

/-- The components of the level `m` form the homotopy group of degree `-m`. -/
theorem nonempty_π₀_sphereLevels :
    Nonempty (((sphereLevels.obj E).X m).π₀ ≃ E.homotopyGroup (-m)) := by
  have e := nonempty_homotopyGroup_sphereSmash E m (-m)
  rw [neg_add_cancel] at e
  exact ⟨(InfiniteLoopSanity.nonempty_π₀_infiniteLoop_equiv_homotopyGroup_zero
    ((sphereSmash m).obj E)).some.trans e.some.symm.toEquiv⟩

end SphereLevels

end Published2.Spectrum
