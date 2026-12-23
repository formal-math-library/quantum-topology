import Canon.Surface.Homeotopy.Sanity
import Canon.Surface.SymplecticBasis
import Canon.Surface.ToHomeoMod
import Canon.Surface.TorelliGroup.Sanity

/-!
# Tests for the passage from diffeomorphisms to homeomorphisms

The value on representatives, the agreement of the two actions on first homology, the Torelli
group as a kernel, and, on the torus, the injectivity on the classes of the linear
diffeomorphisms, also with a marked point.  On the annulus the twists of the boundary and the spins
about a marked point keep non-trivial classes, and the latter die when the point is forgotten.
-/

noncomputable section

namespace Surface

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

open TorelliGroupSanity

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- On a representative the map is the inclusion. -/
theorem Mod.toHomeoMod_mk (P : Set S) (f : diffeoGroup o P) :
    Mod.toHomeoMod o P (QuotientGroup.mk f) =
      HomeoMod.mk ⟨f, diffeoGroup_le_homeoGroup P f.2⟩ :=
  rfl

/-- The two actions on first homology agree. -/
theorem Mod.homologyAction_toHomeoMod (φ : Mod o (∅ : Set S)) :
    HomeoMod.homologyAction o (Mod.toHomeoMod o ∅ φ) = (torelliGroup.action o φ).hom.hom := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [action_mk_hom]
  rfl

/-- The Torelli group is the kernel of the action on homology read through homeomorphisms. -/
theorem Mod.mem_torelliGroup_iff_toHomeoMod (φ : Mod o (∅ : Set S)) :
    φ ∈ torelliGroup o ↔ HomeoMod.homologyAction o (Mod.toHomeoMod o ∅ φ) = 1 := by
  rw [Mod.homologyAction_toHomeoMod]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [show torelliGroup.action o φ = 1 from h]
    rfl
  · exact MonoidHom.mem_ker.2 (Iso.ext (ModuleCat.hom_ext h))

/-- On the torus no non-trivial linear class is lost. -/
theorem Mod.injective_toHomeoMod_modHom
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    Function.Injective ((Mod.toHomeoMod o ∅).comp (Torus.modHom o)) := by
  refine (injective_iff_map_eq_one _).2 fun A hA => ?_
  have hA' : Mod.toHomeoMod o ∅ (Torus.modHom o A) = 1 := hA
  exact (modHom_mem_torelliGroup_iff o A).1
    ((Mod.mem_torelliGroup_iff_toHomeoMod o _).2 (by rw [hA', map_one]))

/-- A matrix of `SL(2, ℤ)` fixes the point `(1, 1)` of the torus. -/
theorem Mod.slDiffeo_mem_marked (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((Torus.slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle)) ∈ diffeoGroup o {(1, 1)} := by
  refine ⟨(Torus.slDiffeo o A).2.1, ?_⟩
  change (Torus.slDiffeo o A : Circle × Circle ≃ₜ Circle × Circle) '' {(1, 1)} = {(1, 1)}
  simp [Set.image_singleton, Torus.slDiffeo_apply]

/-- With a marked point, no non-trivial linear class of the torus is lost, even after the point
is forgotten. -/
theorem Mod.forget_toHomeoMod_marked_ne_one
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hA : A ≠ 1) :
    HomeoMod.forget o {(1, 1)} (Mod.toHomeoMod o {(1, 1)}
      (QuotientGroup.mk ⟨_, Mod.slDiffeo_mem_marked o A⟩)) ≠ 1 := fun h =>
  hA (Mod.injective_toHomeoMod_modHom o
    ((show Mod.toHomeoMod o ∅ (Torus.modHom o A) = 1 from h).trans (map_one _).symm))

open HomeotopySanity Surface.AnnulusTwist Surface.AnnulusSpin Surface.HomeotopyExamples

/-- On the annulus, whose boundary is fixed, no non-trivial twist is lost. -/
theorem Mod.toHomeoMod_twist_ne_one
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) {n : ℤ}
    (hn : n ≠ 0) :
    Mod.toHomeoMod o ∅ (QuotientGroup.mk ⟨_, twist_intCast_mem_diffeoGroup o n⟩) ≠ 1 := fun h =>
  twist_ne_one o hn (h.trans (QuotientGroup.mk_one _).symm)

/-- The spins are diffeomorphisms that keep the marked point. -/
theorem Mod.spin_mem_diffeoGroup_mid
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) (m : ℤ) :
    spin (m : ℝ) ∈ diffeoGroup o {mid} := by
  rw [← marked_one]
  exact AnnulusSpin.spin_mem_diffeoGroup o (n := 1) (m := m) (by simp)

/-- A spin about the marked point is not isotopic to the identity relative to that point and
the boundary, so its class is kept. -/
theorem Mod.toHomeoMod_spin_ne_one
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) {m : ℤ}
    (hm : m ≠ 0) :
    Mod.toHomeoMod o {mid} (QuotientGroup.mk ⟨_, Mod.spin_mem_diffeoGroup_mid o m⟩) ≠ 1 :=
  spin_ne_one o hm

/-- The classes of the spins die when the marked point is forgotten. -/
theorem Mod.forget_toHomeoMod_spin
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) (m : ℤ) :
    HomeoMod.forget o {mid} (Mod.toHomeoMod o {mid} (QuotientGroup.mk
      ⟨_, Mod.spin_mem_diffeoGroup_mid o m⟩)) = 1 :=
  forget_spin_eq_one o m

end Surface

end
