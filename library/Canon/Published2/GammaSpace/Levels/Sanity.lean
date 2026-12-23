import Canon.CobordismProgram.DeloopingSpectrum.Sanity
import Canon.Published2.GammaSpace.Levels

/-!
# Tests for the levels of the spectrum of a Γ-space

* `levelIso_natural`, `levelIso_base`, `levelIso_structMap`: the isomorphisms with the levels are
  natural, keep base points, and turn the structure maps into the inclusions of the slices of
  `S^n ∧ S^1`.
* `bijective_levelIso_labels`: the levels of the spectrum of the sets `⟨m⟩` are the spheres.
* `isEmpty_level_const`: for a constant Γ-space with two points the levels are not the values.
-/

namespace Published2.GammaSpace.LevelsSanity

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismProgram (deloopingSpectrumSSet deloopingSpectrumSSetFunctor fromZero sliceMap)
open CobordismProgram.DeloopingSpectrumSanity (labels)

section

variable {A B : SegalGamma ⥤ SSet.{u}} (h : IsTerminal (A.obj (0 : ℕ)))
  (h' : IsTerminal (B.obj (0 : ℕ)))

/-- The isomorphisms with the levels are natural in the Γ-space. -/
theorem levelIso_natural (g : A ⟶ B) (n : ℕ) :
    (value.map g).app (sphere n) ≫ (levelIso B h' n).hom =
      (levelIso A h n).hom ≫ (deloopingSpectrumSSetFunctor.map g).app n :=
  rfl

/-- They keep base points. -/
theorem levelIso_base (n : ℕ) {k : SimplexCategoryᵒᵖ} (y : (A.obj (0 : ℕ)).obj k) :
    (levelIso A h n).hom.app k ((A.map (fromZero _)).app k y) =
      ((deloopingSpectrumSSet A).base n).app k PUnit.unit :=
  Quot.sound ⟨rfl, y, rfl⟩

/-- The structure maps are the inclusions of the slices. -/
theorem levelIso_structMap (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (A.obj ((sphere n).obj k)).obj k)
    (e : (Δ[1] : SSet.{u}).obj k) :
    ((deloopingSpectrumSSet A).σ n).app k ((levelIso A h n).hom.app k x, e) =
      (levelIso A h (n + 1)).hom.app k ((A.map (sliceMap n e)).app k x) :=
  congrArg (fun y => Quot.mk _ (some y))
    (ConcreteCategory.congr_hom ((A.obj ((sphere (n + 1)).obj k)).map_id k) _)

end

/-- The Γ-space of the sets `⟨m⟩` is a point at `⟨0⟩`, and the levels of its spectrum are the
spheres. -/
theorem bijective_levelIso_labels :
    ∃ h : IsTerminal (labels.obj (0 : ℕ)), ∀ (n : ℕ) (k : SimplexCategoryᵒᵖ),
      Function.Bijective fun x : Fin ((show ℕ from (sphere n).obj k) + 1) =>
        (levelIso labels h n).hom.app k x :=
  ⟨IsTerminal.ofUniqueHom (fun X => { app := fun k => ↾fun _ => (0 : Fin 1) })
    fun X f => by ext k x; exact Subsingleton.elim (α := Fin 1) _ _,
    fun n k => (isIso_iff_bijective ((levelIso labels _ n).hom.app k)).1 inferInstance⟩

/-- For a constant Γ-space with two points the levels are points, and not the values. -/
theorem isEmpty_level_const (n : ℕ) :
    let A : SegalGamma ⥤ SSet.{0} := (Functor.const _).obj ((Functor.const _).obj Bool)
    IsEmpty ((value.obj A).obj (sphere n) ≅ (deloopingSpectrumSSet A).X n) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨u⟩ := CobordismProgram.DeloopingSpectrumSanity.nonempty_unique_deloopingLevel_const
    ((Functor.const _).obj Bool) n (op ⦋0⦌)
  have h : Function.Injective (e.hom.app (op ⦋0⦌)) := (mono_iff_injective _).1 inferInstance
  exact Bool.false_ne_true (h (Subsingleton.elim (h := u.instSubsingleton) _ _))

end Published2.GammaSpace.LevelsSanity
