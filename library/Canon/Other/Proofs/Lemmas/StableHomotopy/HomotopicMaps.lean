import Canon.Other.Proofs.StableHomotopy.Spectrum
import Mathlib.Topology.Algebra.Algebra

/-!
# Homotopic maps of spectra in the stable homotopy category

The paths in the levels of a spectrum form a spectrum, stably equivalent to the spectrum itself.
Hence two maps of spectra joined by a homotopy are one morphism in the stable homotopy category.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

/-- The free paths in the levels of a spectrum, as a spectrum. -/
def paths (F : Spectrum) : Spectrum where
  space n := TopCat.of C(I, F.space n)
  base n := ContinuousMap.const I (F.base n)
  structureMap n :=
    ⟨fun q : I × C(I, F.space n) => (⟨fun s => F.structureMap n (q.1, q.2 s),
        (map_continuous _).comp (continuous_const.prodMk (map_continuous q.2))⟩ :
          C(I, F.space (n + 1))),
      ContinuousMap.continuous_of_continuous_uncurry _
        ((map_continuous (F.structureMap n)).comp
          ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_snd.comp continuous_fst).eval continuous_snd)))⟩
  structureMap_collapse n t (p : C(I, F.space n)) h := ContinuousMap.ext fun s =>
    F.structureMap_collapse n t _ (h.imp id (Or.imp id fun e => DFunLike.congr_fun e s))

/-- The value of the paths at a time. -/
def pathsEval (F : Spectrum) (s : I) : F.paths ⟶ F where
  app n := (⟨fun p => p s, continuous_eval_const s⟩ : C(C(I, F.space n), F.space n))
  map_base _ := rfl
  comm _ _ _ := rfl

/-- The constant paths. -/
def constPaths (F : Spectrum) : F ⟶ F.paths where
  app n := ⟨fun x => (ContinuousMap.const I x : C(I, F.space n)), ContinuousMap.continuous_const'⟩
  map_base _ := rfl
  comm _ _ _ := rfl

/-- The value of a constant path is its point. -/
theorem constPaths_comp_pathsEval (F : Spectrum) (s : I) :
    F.constPaths ≫ F.pathsEval s = 𝟙 F := rfl

/-- The constant paths form a stable equivalence: every loop of paths shrinks to its initial
values. -/
theorem constPaths_mem (F : Spectrum) : stableEquivalences F.constPaths := by
  intro k
  have hl : ∀ c, stableHomotopyMap (F.pathsEval 0) k (stableHomotopyMap F.constPaths k c) = c :=
    fun c => by
      rw [← Function.comp_apply (f := stableHomotopyMap (F.pathsEval 0) k),
        ← stableHomotopyMap_comp, constPaths_comp_pathsEval, stableHomotopyMap_id]
      rfl
  have hr : ∀ c, stableHomotopyMap F.constPaths k (stableHomotopyMap (F.pathsEval 0) k c) = c := by
    rintro ⟨n, m, h, f⟩
    let g : (Fin m → I) → C(I, F.space n) := fun y => f y
    have hg : Continuous g := f.1.continuous
    have hb : ∀ y ∈ Cube.boundary (Fin m), g y = ContinuousMap.const I (F.base n) := f.2
    let G : I × (Fin m → I) → C(I, F.space n) := fun q =>
      ⟨fun s => g q.2 (q.1 * s), (map_continuous _).comp (continuous_const.mul continuous_id)⟩
    have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _
      ((hg.comp (continuous_snd.comp continuous_fst)).eval
        ((continuous_fst.comp continuous_fst).mul continuous_snd))
    refine Quot.sound (Step.homotopic h ⟨⟨⟨⟨G, hG⟩, fun y => ?_, fun y => ?_⟩, fun t y hy => ?_⟩⟩)
    · exact ContinuousMap.ext fun s => congrArg (g y) (zero_mul s)
    · exact ContinuousMap.ext fun s => congrArg (g y) (one_mul s)
    · exact ContinuousMap.ext fun s =>
        (DFunLike.congr_fun (hb y hy) (t * s)).trans (DFunLike.congr_fun (hb y hy) 0).symm
  exact ⟨Function.LeftInverse.injective hl, fun c => ⟨_, hr c⟩⟩

/-- Two maps joined by a homotopy are one morphism of the stable homotopy category. -/
theorem Q_map_eq_of_homotopy {E F : Spectrum} {φ ψ : E ⟶ F} (H : E ⟶ F.paths)
    (h₀ : H ≫ F.pathsEval 0 = φ) (h₁ : H ≫ F.pathsEval 1 = ψ) :
    stableEquivalences.Q.map φ = stableEquivalences.Q.map ψ := by
  have : IsIso (stableEquivalences.Q.map F.constPaths) :=
    MorphismProperty.Q_inverts _ _ F.constPaths_mem
  have e : stableEquivalences.Q.map (F.pathsEval 0) = stableEquivalences.Q.map (F.pathsEval 1) :=
    (cancel_epi (stableEquivalences.Q.map F.constPaths)).1 (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)
  rw [← h₀, ← h₁, Functor.map_comp, Functor.map_comp, e]

end Spectrum

end StableHomotopy

end Canon

end
