import Canon.Other.Proofs.StableHomotopy.Spectrum
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Homotopy fibres of maps of spectra

The homotopy fibre is formed in every level: a point of the source with a path from the base
point of the target to its image.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval
open CategoryTheory

variable {E F : Spectrum}

/-- The points of the homotopy fibre in level `n`. -/
abbrev FibreSpace (φ : E ⟶ F) (n : ℕ) : Type :=
  {p : E.space n × C(I, F.space n) // p.2 0 = F.base n ∧ p.2 1 = φ.app n p.1}

theorem fibreStructure_mem (φ : E ⟶ F) {n : ℕ} (q : I × FibreSpace φ n) :
    F.structureMap n (q.1, q.2.1.2 0) = F.base (n + 1) ∧
      F.structureMap n (q.1, q.2.1.2 1) = φ.app (n + 1) (E.structureMap n (q.1, q.2.1.1)) :=
  ⟨F.structureMap_collapse n _ _ (Or.inr (Or.inr q.2.2.1)),
    (congrArg (fun z => F.structureMap n (q.1, z)) q.2.2.2).trans (φ.comm n q.1 q.2.1.1).symm⟩

theorem fibreBase_mem (φ : E ⟶ F) (n : ℕ) :
    (ContinuousMap.const I (F.base n)) 0 = F.base n ∧
      (ContinuousMap.const I (F.base n)) 1 = φ.app n (E.base n) :=
  ⟨rfl, (φ.map_base n).symm⟩

/-- The structure map of the homotopy fibre, applied pointwise to the path. -/
def fibreStructure (φ : E ⟶ F) {n : ℕ} (q : I × FibreSpace φ n) : FibreSpace φ (n + 1) :=
  ⟨(E.structureMap n (q.1, q.2.1.1),
    ⟨fun s => F.structureMap n (q.1, q.2.1.2 s),
      (map_continuous _).comp (continuous_const.prodMk (map_continuous q.2.1.2))⟩),
    fibreStructure_mem φ q⟩

theorem continuous_fibreStructure (φ : E ⟶ F) (n : ℕ) :
    Continuous (fibreStructure φ : I × FibreSpace φ n → FibreSpace φ (n + 1)) := by
  refine (Continuous.prodMk ?_ ?_).subtype_mk _
  · exact (map_continuous _).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (map_continuous (F.structureMap n)).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (((continuous_snd.comp continuous_subtype_val).comp
          (continuous_snd.comp continuous_fst)).eval continuous_snd))

/-- The homotopy fibre of a map of spectra, formed in each level.


-/
def homotopyFibre (φ : E ⟶ F) : Spectrum where
  space n := TopCat.of (FibreSpace φ n)
  base n := ⟨(E.base n, ContinuousMap.const _ (F.base n)), fibreBase_mem φ n⟩
  structureMap n := ⟨fibreStructure φ, continuous_fibreStructure φ n⟩
  structureMap_collapse n t (p : FibreSpace φ n) h := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact E.structureMap_collapse n _ _ (h.imp id (Or.imp id fun h => by subst h; rfl))
    · ext s
      exact F.structureMap_collapse n _ _ (h.imp id (Or.imp id fun h => by subst h; rfl))

/-- The projection of the homotopy fibre to the source. -/
def fibreProjection (φ : E ⟶ F) : homotopyFibre φ ⟶ E where
  app n := ⟨fun p : FibreSpace φ n => p.1.1, continuous_fst.comp continuous_subtype_val⟩
  map_base _ := rfl
  comm _ _ _ := rfl

end Spectrum

end StableHomotopy

end Canon

end
