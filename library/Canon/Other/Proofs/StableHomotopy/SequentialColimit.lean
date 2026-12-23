import Canon.Other.Proofs.StableHomotopy.Spectrum
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Colimits of sequences of spectra

The colimit of a sequence of spectra is formed in each level, with the inclusions of the stages.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory
open scoped unitInterval

namespace Spectrum

variable (E : ℕ ⥤ Spectrum)

/-- The transition map of a sequence, at one level. -/
abbrev transition {i j : ℕ} (h : i ≤ j) (q : ℕ) : (E.obj i).space q → (E.obj j).space q :=
  (E.map (homOfLE h)).app q

theorem transition_refl (i q : ℕ) (x : (E.obj i).space q) : transition E (le_refl i) q x = x := by
  simp [transition]

theorem transition_trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (q : ℕ) (x : (E.obj i).space q) :
    transition E h' q (transition E h q x) = transition E (h.trans h') q x := by
  simp only [transition, ← homOfLE_comp h h', Functor.map_comp, comp_app,
    ContinuousMap.comp_apply]

/-- Two points of a sequence are identified when they agree at some later stage. -/
def colimitSetoid (q : ℕ) : Setoid (Σ i, (E.obj i).space q) where
  r a b := ∃ (k : ℕ) (ha : a.1 ≤ k) (hb : b.1 ≤ k),
    transition E ha q a.2 = transition E hb q b.2
  iseqv :=
    { refl := fun a => ⟨a.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨k, ha, hb, h⟩ => ⟨k, hb, ha, h.symm⟩
      trans := by
        rintro a b c ⟨k, ha, hb, h⟩ ⟨l, hb', hc, h'⟩
        refine ⟨max k l, ha.trans (le_max_left k l), hc.trans (le_max_right k l), ?_⟩
        rw [← transition_trans E ha (le_max_left k l), h, transition_trans,
          ← transition_trans E hb' (le_max_right k l), h', transition_trans] }

/-- The colimit of one level of a sequence of spectra. -/
abbrev ColimitSpace (q : ℕ) := Quotient (colimitSetoid E q)

/-- The suspension of a point of some stage. -/
def suspendStage (q : ℕ) (p : I × Σ i, (E.obj i).space q) : Σ i, (E.obj i).space (q + 1) :=
  ⟨p.2.1, (E.obj p.2.1).structureMap q (p.1, p.2.2)⟩

theorem continuous_suspendStage (q : ℕ) : Continuous (suspendStage E q) := by
  have h : Continuous fun p : Σ i, (E.obj i).space q × I =>
      (⟨p.1, (E.obj p.1).structureMap q (p.2.2, p.2.1)⟩ : Σ i, (E.obj i).space (q + 1)) :=
    continuous_sigma fun i =>
      (continuous_sigmaMk (i := i)).comp
        ((map_continuous ((E.obj i).structureMap q)).comp continuous_swap)
  exact h.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap) |>.congr fun _ => rfl

/-- The base points of all stages give one class. -/
theorem mk_base (i q : ℕ) : (⟦⟨i, (E.obj i).base q⟩⟧ : ColimitSpace E q) =
    ⟦⟨0, (E.obj 0).base q⟩⟧ :=
  Quotient.sound ⟨i, le_rfl, Nat.zero_le i, by
    rw [transition_refl]; exact ((E.map _).map_base _).symm⟩

/-- Identified points have identified suspensions. -/
theorem suspendStage_congr {q : ℕ} (t : I) {a b : Σ i, (E.obj i).space q}
    (h : colimitSetoid E q a b) :
    (⟦suspendStage E q (t, a)⟧ : ColimitSpace E (q + 1)) = ⟦suspendStage E q (t, b)⟧ := by
  obtain ⟨k, ha, hb, h⟩ := h
  exact Quotient.sound ⟨k, ha, hb, ((E.map (homOfLE ha)).comm q _ _).trans
    ((congrArg (fun z => (E.obj k).structureMap q (t, z)) h).trans
      ((E.map (homOfLE hb)).comm q _ _).symm)⟩

/-- The suspension of a class. -/
def suspendClass (q : ℕ) (p : I × ColimitSpace E q) : ColimitSpace E (q + 1) :=
  Quotient.liftOn p.2 (fun a => ⟦suspendStage E q (p.1, a)⟧) fun _ _ h =>
    suspendStage_congr E p.1 h

theorem continuous_suspendClass (q : ℕ) : Continuous (suspendClass E q) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := suspendClass E q)
    (continuous_quotient_mk'.comp (continuous_suspendStage E q))

/-- The suspension of classes collapses the ends of the interval and the base point. -/
theorem suspendClass_collapse (q : ℕ) (t : I) (x : ColimitSpace E q)
    (h : t = 0 ∨ t = 1 ∨ x = ⟦⟨0, (E.obj 0).base q⟩⟧) :
    suspendClass E q (t, x) = ⟦⟨0, (E.obj 0).base (q + 1)⟩⟧ := by
  have hp : ∀ a : Σ i, (E.obj i).space q, t = 0 ∨ t = 1 ∨ a.2 = (E.obj a.1).base q →
      suspendClass E q (t, ⟦a⟧) = ⟦⟨0, (E.obj 0).base (q + 1)⟩⟧ := fun a ha =>
    (congrArg (fun z => (⟦⟨a.1, z⟩⟧ : ColimitSpace E (q + 1)))
      ((E.obj a.1).structureMap_collapse q t _ ha)).trans (mk_base E _ _)
  induction x using Quotient.inductionOn with
  | _ a =>
    rcases h with h | h | h
    · exact hp a (Or.inl h)
    · exact hp a (Or.inr (Or.inl h))
    · exact (congrArg (fun z => suspendClass E q (t, z)) h).trans
        (hp ⟨0, (E.obj 0).base q⟩ (Or.inr (Or.inr rfl)))

/-- The colimit of a sequence of spectra, formed in each level.


-/
def sequentialColimit : Spectrum where
  space q := TopCat.of (ColimitSpace E q)
  base q := ⟦⟨0, (E.obj 0).base q⟩⟧
  structureMap q := ⟨suspendClass E q, continuous_suspendClass E q⟩
  structureMap_collapse := suspendClass_collapse E

/-- The inclusion of a stage in the colimit. -/
def colimitInclusion (i : ℕ) : E.obj i ⟶ sequentialColimit E where
  app q := ⟨fun x => (⟦⟨i, x⟩⟧ : ColimitSpace E q),
    continuous_quotient_mk'.comp continuous_sigmaMk⟩
  map_base q := mk_base E i q
  comm _ _ _ := rfl

end Spectrum

end StableHomotopy

end Canon

end
