import Canon.Other.Proofs.Lemmas.StableHomotopy.CharacterTests
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.ColimitHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.KillHomotopy
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Completing a character until tests detect classes

For a character of the zeroth stable homotopy of a spectrum with values in a divisible group,
cones are attached on all loops with zero test, again and again. The character extends over every
step, as it kills the classes that are coned off and the group is divisible. In the colimit a loop
with zero test has zero class.

## Main results

* `Canon.StableHomotopy.Spectrum.exists_extend_cofibre`: extending a character over a cone.
* `Canon.StableHomotopy.Spectrum.exists_testsDetect_completion`: the completion.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology Topology.Homotopy Set CellWedge

namespace Spectrum

variable {D : Type} [AddCommGroup D] [DivisibleBy D ℕ] {W E : Spectrum}

/-- A character that vanishes on the image of a map extends over the cone of the map. -/
theorem exists_extend_cofibre (φ : W ⟶ E) (θ : E.StableHomotopyGroup 0 →+ D)
    (h : θ.comp (stableHomotopyHom φ 0) = 0) :
    ∃ θ' : (cofibre φ).StableHomotopyGroup 0 →+ D,
      θ'.comp (stableHomotopyHom (cofibreInclusion φ) 0) = θ := by
  let := AddGroup.divisibleByIntOfDivisibleByNat D
  let i := stableHomotopyHom (cofibreInclusion φ) 0
  have hker : i.ker ≤ θ.ker := fun a ha => by
    obtain ⟨b, rfl⟩ := (exact_map_cofibreInclusion φ 0 a).1 ha
    exact DFunLike.congr_fun h b
  obtain ⟨θ', hθ'⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift i) (QuotientAddGroup.kerLift_injective i)
    (QuotientAddGroup.lift i.ker θ hker)
  exact ⟨θ', AddMonoidHom.ext fun a =>
    DFunLike.congr_fun hθ' (QuotientAddGroup.mk a : E.StableHomotopyGroup 0 ⧸ i.ker)⟩

/-- The loops with zero test. -/
abbrev TestCells (θ : E.StableHomotopyGroup 0 →+ D) : Type :=
  Σ n m : ℕ, {f : Ω^ (Fin m) (E.space n) (E.base n) // loopTest θ f = 0}

/-- The spheres of the loops with zero test, mapped by these loops. -/
def testAttach (θ : E.StableHomotopyGroup 0 →+ D) :
    cellWedge (fun a : TestCells θ => a.1) (fun a => a.2.1) ⟶ E :=
  cellDesc fun a => a.2.2.1

omit [DivisibleBy D ℕ] in
/-- The character vanishes on the images of the spheres of loops with zero test. -/
theorem comp_testAttach (θ : E.StableHomotopyGroup 0 →+ D) :
    θ.comp (stableHomotopyHom (testAttach θ) 0) = 0 := by
  refine AddMonoidHom.ext fun c => ?_
  obtain ⟨S, hS⟩ := CellWedge.exists_sum_cells c
  rw [← hS, map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  have e : cellInclusion (fun a : TestCells θ => a.1) (fun a => a.2.1) r ≫ testAttach θ =
      loopCellMap r.2.2.1 := CellWedge.hom_ext fun _ => by
    show mapLoop (testAttach θ) (mapLoop (cellInclusion _ _ r) (cellLoop _ _ _)) = _
    refine ((congrArg (mapLoop (testAttach θ)) (mapLoop_cellDesc _ _)).trans
      (mapLoop_cellDesc _ r)).trans (mapLoop_cellDesc _ _).symm
  show θ (stableHomotopyMap (testAttach θ) 0 (stableHomotopyMap (cellInclusion _ _ r) 0 _)) = 0
  rw [← Function.comp_apply (f := stableHomotopyMap (testAttach θ) 0),
    ← stableHomotopyMap_comp, e]
  exact DFunLike.congr_fun r.2.2.2 _

/-- A character extended over the cone on the loops with zero test. -/
def extendTest (θ : E.StableHomotopyGroup 0 →+ D) :
    (cofibre (testAttach θ)).StableHomotopyGroup 0 →+ D :=
  (exists_extend_cofibre _ θ (comp_testAttach θ)).choose

theorem extendTest_comp (θ : E.StableHomotopyGroup 0 →+ D) :
    (extendTest θ).comp (stableHomotopyHom (cofibreInclusion (testAttach θ)) 0) = θ :=
  (exists_extend_cofibre _ θ (comp_testAttach θ)).choose_spec

/-- The stages of completing a character, each with its character. -/
def testStage (θ : E.StableHomotopyGroup 0 →+ D) : ℕ → Σ F : Spectrum, F.StableHomotopyGroup 0 →+ D
  | 0 => ⟨E, θ⟩
  | i + 1 => ⟨cofibre (testAttach (testStage θ i).2), extendTest (testStage θ i).2⟩

/-- The stages of completing a character, as a sequence. -/
def testSequence (θ : E.StableHomotopyGroup 0 →+ D) : ℕ ⥤ Spectrum :=
  Functor.ofSequence (X := fun i => (testStage θ i).1)
    fun i => cofibreInclusion (testAttach (testStage θ i).2)

theorem testSequence_map_succ (θ : E.StableHomotopyGroup 0 →+ D) (i : ℕ) :
    (testSequence θ).map (homOfLE (Nat.le_succ i)) =
      cofibreInclusion (testAttach (testStage θ i).2) :=
  Functor.ofSequence_map_homOfLE_succ _ i

theorem transition_testSequence (θ : E.StableHomotopyGroup 0 →+ D) (i q : ℕ) :
    transition (testSequence θ) (Nat.le_succ i) q =
      (cofibreInclusion (testAttach (testStage θ i).2)).app q :=
  congrArg (fun φ => (Spectrum.Hom.app φ q : _ → _)) (testSequence_map_succ θ i)

theorem isClosedEmbedding_testSequence (θ : E.StableHomotopyGroup 0 →+ D) (i q : ℕ) :
    IsClosedEmbedding (transition (testSequence θ) (Nat.le_succ i) q) := by
  rw [transition_testSequence]
  exact isClosedEmbedding_coneTarget _ q

instance hasClosedNewPoints_testSequence (θ : E.StableHomotopyGroup 0 →+ D) :
    HasClosedNewPoints (testSequence θ) :=
  hasClosedNewPoints_of_steps (isClosedEmbedding_testSequence θ) fun i q x hx => by
    rw [transition_testSequence] at hx
    exact isClosed_singleton_of_notMem_coneTarget hx

/-- The characters of the stages agree. -/
theorem testStage_map (θ : E.StableHomotopyGroup 0 →+ D) {i j : ℕ} (h : i ≤ j)
    (a : ((testSequence θ).obj i).StableHomotopyGroup 0) :
    (testStage θ j).2 (stableHomotopyMap ((testSequence θ).map (homOfLE h)) 0 a) =
      (testStage θ i).2 a := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl i) = 𝟙 i from rfl, CategoryTheory.Functor.map_id,
      stableHomotopyMap_id]
    rfl
  | succ j h ih =>
    rw [← homOfLE_comp h (Nat.le_succ j), Functor.map_comp, stableHomotopyMap_comp,
      Function.comp_apply, testSequence_map_succ, ← ih]
    exact DFunLike.congr_fun (extendTest_comp (testStage θ j).2) _

/-- Every character with values in a divisible group extends along a map to one whose tests
detect classes. -/
theorem exists_testsDetect_completion (θ : E.StableHomotopyGroup 0 →+ D) :
    ∃ (Z : Spectrum) (c : E ⟶ Z) (θ' : Z.StableHomotopyGroup 0 →+ D),
      θ'.comp (stableHomotopyHom c 0) = θ ∧ TestsDetect θ' := by
  have hE := isClosedEmbedding_testSequence θ
  choose st rep hrep using fun c : (sequentialColimit (testSequence θ)).StableHomotopyGroup 0 =>
    exists_stableHomotopyMap_colimitInclusion hE c
  have hT : ∀ i a,
      (testStage θ (st (stableHomotopyMap (colimitInclusion (testSequence θ) i) 0 a))).2
      (rep (stableHomotopyMap (colimitInclusion (testSequence θ) i) 0 a)) = (testStage θ i).2 a :=
    fun i a => by
      obtain ⟨j, h, h', e⟩ := (stableHomotopyMap_colimitInclusion_eq_iff hE _ a).1
        (hrep (stableHomotopyMap (colimitInclusion (testSequence θ) i) 0 a))
      rw [← testStage_map θ h, e, testStage_map θ h']
  have push : ∀ {i j : ℕ} (h : i ≤ j) (k : ℤ) (a : ((testSequence θ).obj i).StableHomotopyGroup k),
      stableHomotopyMap (colimitInclusion (testSequence θ) j) k
        (stableHomotopyMap ((testSequence θ).map (homOfLE h)) k a) =
          stableHomotopyMap (colimitInclusion (testSequence θ) i) k a := fun h k a => by
    rw [← map_comp_colimitInclusion h, stableHomotopyMap_comp]; rfl
  let θ' : (sequentialColimit (testSequence θ)).StableHomotopyGroup 0 →+ D :=
    AddMonoidHom.mk' (fun c => (testStage θ (st c)).2 (rep c)) fun x y => by
      obtain ⟨i, a, rfl⟩ := exists_stableHomotopyMap_colimitInclusion hE x
      obtain ⟨i', b, rfl⟩ := exists_stableHomotopyMap_colimitInclusion hE y
      rw [← push (le_max_left i i'), ← push (le_max_right i i'), ← stableHomotopyMap_add]
      simp only [hT]
      exact map_add _ _ _
  refine ⟨_, colimitInclusion (testSequence θ) 0, θ', AddMonoidHom.ext (hT 0),
    fun k n m h f hf => ?_⟩
  obtain ⟨i, -, g, hg⟩ := exists_lift_colimit hE f.1 0
  let g' : Ω^ (Fin m) ((testStage θ i).1.space n) ((testStage θ i).1.base n) :=
    ⟨g, fun y hy => (isClosedEmbedding_colimitInclusion hE i n).injective
      ((hg y).trans ((f.2 y hy).trans ((colimitInclusion _ i).map_base n).symm))⟩
  have hfg : mapLoop (colimitInclusion (testSequence θ) i) g' = f := GenLoop.ext _ _ hg
  have hzero : loopTest (testStage θ i).2 g' = 0 := by
    have := loopTest_mapLoop θ' (colimitInclusion (testSequence θ) i) g'
    rw [hfg, hf, show θ'.comp (stableHomotopyHom (colimitInclusion (testSequence θ) i) 0) =
      (testStage θ i).2 from AddMonoidHom.ext (hT i)] at this
    exact this.symm
  let A := testAttach (testStage θ i).2
  have hx : stableHomotopyMap A k (cellClass (level := fun a : TestCells (testStage θ i).2 => a.1)
      (dim := fun a => a.2.1) ⟨n, m, ⟨g', hzero⟩⟩ h) = StableHomotopyGroup.mk ⟨n, m, h, g'⟩ :=
    stableHomotopyMap_cellClass (fun a : TestCells (testStage θ i).2 => a.2.2.1) _ h
  have hdead : stableHomotopyMap ((testSequence θ).map (homOfLE (Nat.le_succ i))) k
      (StableHomotopyGroup.mk ⟨n, m, h, g'⟩) = 0 := by
    rw [testSequence_map_succ]
    show stableHomotopyMap (cofibreInclusion A) k (StableHomotopyGroup.mk ⟨n, m, h, g'⟩) = 0
    rw [← hx, ← Function.comp_apply (f := stableHomotopyMap (cofibreInclusion A) k),
      ← stableHomotopyMap_comp, ← inducedMap_Q, Q_comp_cofibreInclusion, inducedMap_Q,
      stableHomotopyMap_trivialMap]
  rw [← hfg]
  show stableHomotopyMap (colimitInclusion (testSequence θ) i) k
    (StableHomotopyGroup.mk ⟨n, m, h, g'⟩) = 0
  rw [← push (Nat.le_succ i) k, hdead, stableHomotopyMap_zero]

end Spectrum

end StableHomotopy

end Canon

end
