import Canon.Other.Proofs.Lemmas.Algebra.Center.FiniteOverCenter
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.Center.FiniteOverSubalgebra
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction

/-!
# Skein algebras at roots of unity are finite over their centres

At a root of unity some Chebyshev polynomial of every simple closed curve is central, so a skein
algebra spanned by chord diagrams whose simple ones are simple closed curves is a finite module
over its centre; by the plane model this passes to every surface of finite type.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

open ChordCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {o : ManifoldOrientation I F} {ζ : ℂˣ}

/-- At a root of unity a skein algebra spanned by chord diagrams whose simple ones are simple
closed curves is finite over its centre. -/
theorem moduleFinite_center_of_rules [I.Boundaryless] [T2Space F] (hE : Module.finrank ℝ E = 2)
    (hζ : IsOfFinOrder ζ) {β : Type*} [Finite β] {C : Rules β ℂ (SkeinAlgebra o ℂ ζ)}
    (hspan : Submodule.span ℂ (C.val '' {l | IsState C.disc l}) = ⊤)
    (hloop : ∀ l, IsState C.disc l → IsCrossingless C.pos l → ¬HasTurn l →
      IsConnected C.disc l →
        ∃ γ : SimpleClosedCurve I F, UnitMultiple ℂ (C.val l) (γ.skein o ℂ ζ)) :
    Module.Finite (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)) (SkeinAlgebra o ℂ ζ) := by
  have hA : (ζ : ℂ) ^ (2 * orderOf ζ) = 1 := by
    rw [mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, one_pow]
  exact moduleFinite_of_rules_of_threaded hspan hloop hζ.orderOf_pos _ fun γ =>
    Skein.aeval_chebyshev_flatLift_mem_center o hE hA γ

end Canon.SkeinAlgebra

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- Finiteness over the centre passes from the plane models to every surface of finite type. -/
theorem IsFiniteTypeSurface.moduleFinite_center_of_plane {R : Type*} [CommRing R] {A : Rˣ}
    (h : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
      (o₀ : ManifoldOrientation (𝓡 2) X), IsFiniteTypeSurface (𝓡 2) X →
        Module.Finite (Subalgebra.center R (SkeinAlgebra o₀ R A)) (SkeinAlgebra o₀ R A))
    (o : ManifoldOrientation I F) (hF : IsFiniteTypeSurface I F) :
    Module.Finite (Subalgebra.center R (SkeinAlgebra o R A)) (SkeinAlgebra o R A) := by
  obtain ⟨X, _, _, _, _, _, o₀, f, g, hX, -, -, -, -, -, he⟩ := hF.exists_plane_model o
  obtain ⟨e⟩ := he R A
  have := h X o₀ hX
  exact moduleFinite_center_of_surjective e.toAlgHom e.surjective

end Canon
