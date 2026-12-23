import Canon.Other.Proofs.Lemmas.StableHomotopy.CellColimit
import Canon.Other.Proofs.Lemmas.StableHomotopy.CellWedgeGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.ColimitHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap
import Canon.Other.Proofs.Lemmas.StableHomotopy.Shift
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereYoneda
import Canon.Other.Proofs.StableHomotopy.BorelColimit
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Killing stable homotopy from a degree on

Cones on all loops of degree at least `m` are attached to a spectrum, again and again. In the
colimit stable homotopy vanishes in these degrees and is unchanged below them. The construction
is functorial, with no choice of generators.

## Main definitions

* `Canon.StableHomotopy.killAbove`: the functor.
* `Canon.StableHomotopy.toKillAbove`: the natural map into it.

## Main results

* `Canon.StableHomotopy.subsingleton_killAbove`: nothing is left from degree `m` on.
* `Canon.StableHomotopy.bijective_toKillAbove`: nothing changes below degree `m`.
* `Canon.StableHomotopy.killAbove_map_mem`: killing preserves stable equivalences.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology Topology.Homotopy Set CellWedge

namespace Spectrum

variable (m : ℕ)

/-- All representatives of stable homotopy classes in degree at least `m`. -/
abbrev KillCells (E : Spectrum) : Type :=
  (k : {k : ℤ // (m : ℤ) ≤ k}) × E.Representative k.1

/-- The wedge of spheres with one sphere for each representative in degree at least `m`. -/
abbrev killSource (E : Spectrum) : Spectrum :=
  cellWedge (fun a : KillCells m E => a.2.index) fun a => a.2.dim

/-- The spheres mapped by their representatives. -/
def killAttach (E : Spectrum) : killSource m E ⟶ E :=
  cellDesc fun a => a.2.loop

variable {E F : Spectrum}

/-- The spheres permuted as a map of spectra permutes representatives. -/
def killSourceMap (φ : E ⟶ F) : killSource m E ⟶ killSource m F :=
  cellDesc fun a => cellLoop (fun b : KillCells m F => b.2.index)
    (fun b => b.2.dim) ⟨a.1, a.2.map φ⟩

theorem killAttach_comp (φ : E ⟶ F) :
    killAttach m E ≫ φ = killSourceMap m φ ≫ killAttach m F := by
  refine CellWedge.hom_ext fun a => ?_
  show mapLoop φ (mapLoop (killAttach m E) (cellLoop _ _ a)) =
    mapLoop (killAttach m F) (mapLoop (killSourceMap m φ) (cellLoop _ _ a))
  refine (congrArg (mapLoop φ) (mapLoop_cellDesc _ a)).trans
    (Eq.trans ?_ (congrArg (mapLoop (killAttach m F))
      (mapLoop_cellDesc (fun b : KillCells m E => cellLoop (fun c : KillCells m F => c.2.index)
        (fun c => c.2.dim) ⟨b.1, b.2.map φ⟩) a)).symm)
  exact (mapLoop_cellDesc (fun b : KillCells m F => b.2.loop) ⟨a.1, a.2.map φ⟩).symm

theorem killSourceMap_id (E : Spectrum) : killSourceMap m (𝟙 E) = 𝟙 (killSource m E) := by
  refine CellWedge.hom_ext fun a => ?_
  exact mapLoop_cellDesc _ a

theorem killSourceMap_comp {G : Spectrum} (φ : E ⟶ F) (ψ : F ⟶ G) :
    killSourceMap m (φ ≫ ψ) = killSourceMap m φ ≫ killSourceMap m ψ := by
  refine CellWedge.hom_ext fun a => ?_
  show mapLoop (killSourceMap m (φ ≫ ψ)) (cellLoop _ _ a) =
    mapLoop (killSourceMap m ψ) (mapLoop (killSourceMap m φ) (cellLoop _ _ a))
  refine (mapLoop_cellDesc _ a).trans
    (Eq.trans ?_ (congrArg (mapLoop (killSourceMap m ψ))
      (mapLoop_cellDesc (fun b : KillCells m E => cellLoop (fun c : KillCells m F => c.2.index)
        (fun c => c.2.dim) ⟨b.1, b.2.map φ⟩) a)).symm)
  exact (mapLoop_cellDesc (fun b : KillCells m F => cellLoop
    (fun c : KillCells m G => c.2.index) (fun c => c.2.dim) ⟨b.1, b.2.map ψ⟩)
    ⟨a.1, a.2.map φ⟩).symm

/-- One step of killing: the cones on all representatives in degree at least `m` are attached. -/
def killStep : Spectrum ⥤ Spectrum where
  obj E := cofibre (killAttach m E)
  map φ := cofibreMap (killSourceMap m φ) φ (killAttach_comp m φ)
  map_id E := by
    convert cofibreMap_id (killAttach m E) (by simp) using 2
    exact killSourceMap_id m E
  map_comp φ ψ := by
    rw [cofibreMap_comp _ _ _ _ _ _ (by rw [← Category.assoc, killAttach_comp, Category.assoc,
      killAttach_comp, Category.assoc])]
    congr 1
    exact killSourceMap_comp m φ ψ

/-- The inclusion in one step of killing. -/
def toKillStep : 𝟭 Spectrum ⟶ killStep m where
  app E := cofibreInclusion (killAttach m E)
  naturality _ _ φ := (cofibreInclusion_map (killSourceMap m φ) φ (killAttach_comp m φ)).symm

/-- The stages of killing. -/
def killStage : ℕ → Spectrum ⥤ Spectrum
  | 0 => 𝟭 Spectrum
  | i + 1 => killStage i ⋙ killStep m

/-- The inclusion of each stage in the next. -/
def killStageInclusion (i : ℕ) : killStage m i ⟶ killStage m (i + 1) :=
  Functor.whiskerLeft (killStage m i) (toKillStep m)

/-- The stages of killing of each spectrum, as a sequence. -/
def killSequence : Spectrum ⥤ ℕ ⥤ Spectrum :=
  (Functor.ofSequence (killStageInclusion m)).flip

theorem transition_killSequence (E : Spectrum) (i q : ℕ) :
    transition ((killSequence m).obj E) (Nat.le_succ i) q =
      (cofibreInclusion (killAttach m ((killStage m i).obj E))).app q := by
  have h : ((killSequence m).obj E).map (homOfLE (Nat.le_succ i)) =
      (killStageInclusion m i).app E :=
    congrArg (fun τ => NatTrans.app τ E)
      (Functor.ofSequence_map_homOfLE_succ (killStageInclusion m) i)
  exact congrArg (fun φ => (Spectrum.Hom.app φ q : _ → _)) h

theorem isClosedEmbedding_killSequence (E : Spectrum) (i q : ℕ) :
    IsClosedEmbedding (transition ((killSequence m).obj E) (Nat.le_succ i) q) := by
  rw [transition_killSequence]
  exact isClosedEmbedding_coneTarget _ q

instance hasClosedNewPoints_killSequence (E : Spectrum) :
    HasClosedNewPoints ((killSequence m).obj E) :=
  hasClosedNewPoints_of_steps (isClosedEmbedding_killSequence m E) fun i q x hx => by
    rw [transition_killSequence] at hx
    exact isClosed_singleton_of_notMem_coneTarget hx

end Spectrum

open Spectrum

variable (m : ℕ)

/-- The functor that kills stable homotopy in the degrees at least `m`: the colimit of the
repeated cones on all representatives in these degrees. -/
def killAbove : Spectrum ⥤ Spectrum :=
  killSequence m ⋙ sequentialColimitFunctor

/-- The natural map to the spectrum with stable homotopy killed from degree `m` on. -/
def toKillAbove : 𝟭 Spectrum ⟶ killAbove m where
  app E := colimitInclusion ((killSequence m).obj E) 0
  naturality _ _ _ := rfl

variable {m} {E : Spectrum} {k : ℤ}

/-- Every class in degree at least `m` of a stage dies in the next one. -/
theorem map_killStageInclusion_eq_zero (hk : (m : ℤ) ≤ k) (i : ℕ)
    (c : ((killStage m i).obj E).StableHomotopyGroup k) :
    stableHomotopyMap ((killStageInclusion m i).app E) k c = 0 := by
  induction c using Quot.ind with
  | mk a =>
    let A := killAttach m ((killStage m i).obj E)
    let x : (killSource m ((killStage m i).obj E)).StableHomotopyGroup k :=
      cellClass (level := fun b : KillCells m ((killStage m i).obj E) => b.2.index)
        (dim := fun b => b.2.dim) ⟨⟨k, hk⟩, a⟩ a.dim_eq
    have h : stableHomotopyMap A k x = StableHomotopyGroup.mk a :=
      stableHomotopyMap_cellClass (fun b : KillCells m ((killStage m i).obj E) => b.2.loop) _
        a.dim_eq
    have e : stableHomotopyMap (A ≫ cofibreInclusion A) k x =
        stableHomotopyMap (trivialMap _ (cofibre A)) k x := by
      rw [← inducedMap_Q, ← inducedMap_Q, Q_comp_cofibreInclusion]
    show stableHomotopyMap (cofibreInclusion A) k (StableHomotopyGroup.mk a) = 0
    rw [← h, ← Function.comp_apply (f := stableHomotopyMap (cofibreInclusion A) k),
      ← stableHomotopyMap_comp]
    exact e.trans (stableHomotopyMap_trivialMap _ _)

/-- Stable homotopy in the killed degrees is trivial. -/
theorem subsingleton_killAbove (hk : (m : ℤ) ≤ k) :
    Subsingleton (((killAbove m).obj E).StableHomotopyGroup k) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨i, a, rfl⟩ :=
    exists_stableHomotopyMap_colimitInclusion (isClosedEmbedding_killSequence m E) c
  have h : ((killSequence m).obj E).map (homOfLE (Nat.le_succ i)) =
      (killStageInclusion m i).app E :=
    congrArg (fun τ => NatTrans.app τ E)
      (Functor.ofSequence_map_homOfLE_succ (killStageInclusion m) i)
  rw [← map_comp_colimitInclusion (Nat.le_succ i), stableHomotopyMap_comp, Function.comp_apply, h]
  exact (congrArg (stableHomotopyMap (colimitInclusion ((killSequence m).obj E) (i + 1)) k)
    (map_killStageInclusion_eq_zero hk i a)).trans (stableHomotopyMap_zero _ k)

/-- A step of killing changes nothing below degree `m`. -/
theorem bijective_killStageInclusion (hk : k < m) (i : ℕ) :
    Function.Bijective (stableHomotopyMap ((killStageInclusion m i).app E) k) := by
  have hW : ∀ {l : ℤ}, l < m →
      Subsingleton ((killSource m ((killStage m i).obj E)).StableHomotopyGroup l) :=
    fun {l} hl => subsingleton_cellWedge fun a => by
      have := a.2.dim_eq
      have := a.1.2
      omega
  exact bijective_cofibreInclusion _ (hW hk) (hW (by omega))

/-- Killing changes nothing below degree `m`. -/
theorem bijective_toKillAbove (hk : k < m) :
    Function.Bijective (stableHomotopyMap ((toKillAbove m).app E) k) := by
  let S := (killSequence m).obj E
  have hsucc : ∀ j, Function.Bijective
      (stableHomotopyMap (S.map (homOfLE (Nat.le_succ j))) k) := fun j => by
    have h : S.map (homOfLE (Nat.le_succ j)) = (killStageInclusion m j).app E :=
      congrArg (fun τ => NatTrans.app τ E)
        (Functor.ofSequence_map_homOfLE_succ (killStageInclusion m) j)
    rw [h]
    exact bijective_killStageInclusion hk j
  have step : ∀ j, Function.Bijective
      (stableHomotopyMap (S.map (homOfLE (Nat.zero_le j))) k) := by
    intro j
    induction j with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 0 from rfl, CategoryTheory.Functor.map_id,
        stableHomotopyMap_id]
      exact Function.bijective_id
    | succ j ih =>
      rw [← homOfLE_comp (Nat.zero_le j) (Nat.le_succ j), Functor.map_comp,
        stableHomotopyMap_comp]
      exact (hsucc j).comp ih
  show Function.Bijective (stableHomotopyMap (colimitInclusion S 0) k)
  have hS := isClosedEmbedding_killSequence m E
  refine ⟨fun x y e => ?_, fun c => ?_⟩
  · obtain ⟨j, h, h', hxy⟩ := (stableHomotopyMap_colimitInclusion_eq_iff hS x y).1 e
    exact (step j).1 hxy
  · obtain ⟨i, a, rfl⟩ := exists_stableHomotopyMap_colimitInclusion hS c
    obtain ⟨b, rfl⟩ := (step i).2 a
    exact ⟨b, by rw [← map_comp_colimitInclusion (Nat.zero_le i), stableHomotopyMap_comp]; rfl⟩

/-- Killing preserves stable equivalences. -/
theorem killAbove_map_mem {F : Spectrum} {φ : E ⟶ F} (h : stableEquivalences φ) :
    stableEquivalences ((killAbove m).map φ) := by
  intro k
  rcases lt_or_ge k (m : ℤ) with hk | hk
  · have e : stableHomotopyMap ((killAbove m).map φ) k ∘
        stableHomotopyMap ((toKillAbove m).app E) k =
        stableHomotopyMap ((toKillAbove m).app F) k ∘ stableHomotopyMap φ k := by
      rw [← stableHomotopyMap_comp, ← stableHomotopyMap_comp]
      exact congrArg (fun ψ => stableHomotopyMap ψ k) ((toKillAbove m).naturality φ).symm
    refine (Function.Bijective.of_comp_iff _ (bijective_toKillAbove hk)).1 ?_
    rw [e]
    exact (bijective_toKillAbove hk).comp (h k)
  · have := subsingleton_killAbove (E := E) hk
    have := subsingleton_killAbove (E := F) hk
    exact ⟨Function.injective_of_subsingleton _, fun c => ⟨0, Subsingleton.elim _ _⟩⟩

end StableHomotopy

end Canon

end
