/-
Sanity checks for Serre traces.
-/
import Canon.Published.SerreDuality.SerreTrace
import Canon.Published.SerreDuality.SerreTrace.Witnesses.VectorSpaces
import Mathlib.CategoryTheory.Yoneda

/-!
# Sanity checks for Serre traces

* A functional on `Hom(P, Z)` is a Serre trace exactly when it is the universal element of a
  representation of the functor `Y ↦ Hom(P, Y)*` by `Z`, in Mathlib's sense.
* The trace of endomorphisms of a finite-dimensional vector space is a Serre trace.
* Neither is the plane the value of the Serre functor at the line, nor the line at the plane.
* The zero functional on `Hom(P, Z)` is not a Serre trace unless `Z` is a zero object.
-/

namespace Published.SerreDuality

open CategoryTheory Opposite

section General

universe v u

variable {k : Type v} {C : Type u} [CommRing k] [Category.{v} C] [Preadditive C] [Linear k C]

/-- The functor `Y ↦ Hom(P, Y)*`. -/
def dualHom (k : Type v) {C : Type u} [CommRing k] [Category.{v} C] [Preadditive C] [Linear k C]
    (P : C) : Cᵒᵖ ⥤ Type v where
  obj Y := Module.Dual k (P ⟶ unop Y)
  map g := ↾fun φ => φ ∘ₗ Linear.rightComp k P g.unop

/-- Property. A functional on `Hom(P, Z)` is a Serre trace exactly when it is the universal element
of a representation of `Y ↦ Hom(P, Y)*` by `Z`. -/
theorem isSerreTrace_iff_representableBy {P Z : C} (t : Module.Dual k (P ⟶ Z)) :
    IsSerreTrace t ↔ ∃ r : (dualHom k P).RepresentableBy Z, r.homEquiv (𝟙 Z) = t := by
  constructor
  · intro ht
    refine ⟨{ homEquiv := Equiv.ofBijective _ (ht _), homEquiv_comp := fun f g => ?_ }, ?_⟩
    · exact LinearMap.ext fun h => congrArg t (Category.assoc h f g).symm
    · exact LinearMap.ext fun h => congrArg t (Category.comp_id h)
  · rintro ⟨r, rfl⟩ Y
    have hr : (fun g : Y ⟶ Z => (r.homEquiv (𝟙 Z) : Module.Dual k (P ⟶ Z)) ∘ₗ
        Linear.rightComp k P g) = r.homEquiv := by
      funext g
      have := r.homEquiv_comp g (𝟙 Z)
      rw [Category.comp_id] at this
      exact this.symm
    rw [hr]
    exact r.homEquiv.bijective

/-- Counterexample. The zero functional on `Hom(P, Z)` is not a Serre trace unless `Z` is zero. -/
theorem not_isSerreTrace_zero {P Z : C} (hZ : 𝟙 Z ≠ 0) :
    ¬ IsSerreTrace (0 : Module.Dual k (P ⟶ Z)) :=
  fun h => hZ ((h Z).1 (by simp))

end General

section VectorSpaces

universe u

variable {k : Type u} [Field k]

/-- Example. The trace of the endomorphisms of a finite-dimensional vector space is a Serre trace,
in the category of all vector spaces. -/
theorem isSerreTrace_trace_endomorphism (P : ModuleCat.{u} k) [Module.Finite k P] :
    IsSerreTrace (LinearMap.trace k P ∘ₗ (ModuleCat.homLinearEquiv (S := k)).toLinearMap :
      Module.Dual k (P ⟶ P)) :=
  isSerreTrace_trace P

/-- Counterexample. The plane is not the value of the Serre functor at the line: no functional on
the linear maps `k → k²` is a Serre trace. -/
theorem not_isSerreTrace_plane (t : Module.Dual k (ModuleCat.of k k ⟶ ModuleCat.of k (k × k))) :
    ¬ IsSerreTrace t := by
  intro ht
  have hker : ∀ g : ModuleCat.of k k ⟶ ModuleCat.of k (k × k), t g = 0 → g.hom = 0 := by
    intro g hg
    suffices h : g = 0 from by simp [h]
    refine (ht (ModuleCat.of k k)).1 (LinearMap.ext fun h => ?_)
    have hh : h ≫ g = h.hom (1 : k) • g :=
      ModuleCat.hom_ext (LinearMap.ext_ring (by simp [← map_smul]))
    simp [hh, hg]
  let i₁ : ModuleCat.of k k ⟶ ModuleCat.of k (k × k) := ModuleCat.ofHom (LinearMap.inl k k k)
  let i₂ : ModuleCat.of k k ⟶ ModuleCat.of k (k × k) := ModuleCat.ofHom (LinearMap.inr k k k)
  have h1 := LinearMap.congr_fun (hker (t i₂ • i₁ - t i₁ • i₂) (by simp [mul_comm])) (1 : k)
  have h2 : t i₁ = 0 := by simpa [i₁, i₂] using congrArg Prod.snd h1
  simpa [i₁] using congrArg Prod.fst (LinearMap.congr_fun (hker i₁ h2) (1 : k))

end VectorSpaces

/-- Counterexample. The line is not the value of the Serre functor at the plane: no functional on
the linear maps `ℚ² → ℚ` is a Serre trace. -/
theorem not_isSerreTrace_line
    (t : Module.Dual ℚ (ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ ℚ)) : ¬ IsSerreTrace t := by
  intro ht
  have key : ∀ v : ℚ × ℚ, ∃ c : ℚ, ∀ h : ModuleCat.of ℚ (ℚ × ℚ) ⟶ ModuleCat.of ℚ ℚ,
      h.hom v = c * t h := by
    intro v
    obtain ⟨g, hg⟩ := (ht (ModuleCat.of ℚ ℚ)).2
      (LinearMap.applyₗ v ∘ₗ (ModuleCat.homLinearEquiv (S := ℚ)).toLinearMap)
    refine ⟨g.hom (1 : ℚ), fun h => (LinearMap.congr_fun hg h).symm.trans ?_⟩
    have hh : h ≫ g = g.hom (1 : ℚ) • h :=
      ModuleCat.hom_ext (LinearMap.ext fun w => by simp)
    simp [hh]
  obtain ⟨a, ha⟩ := key (1, 0)
  obtain ⟨b, hb⟩ := key (0, 1)
  have h1 := ha (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ))
  have h2 := hb (ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ))
  have h3 := hb (ModuleCat.ofHom (LinearMap.snd ℚ ℚ ℚ))
  simp only [ModuleCat.hom_ofHom, LinearMap.fst_apply, LinearMap.snd_apply] at h1 h2 h3
  rcases mul_eq_zero.1 h2.symm with h | h
  · simp [h] at h3
  · simp [h] at h1

end Published.SerreDuality
