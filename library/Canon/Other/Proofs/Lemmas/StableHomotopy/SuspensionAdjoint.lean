import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionSpectrum
import Canon.Other.Proofs.StableHomotopy.LoopSuspension

/-!
# The map of spectra given by a based map into one level

A based map `Z → Eₙ` gives a map of spectra from the suspension spectrum of `Z` to `E` shifted by
`n`: level `j` is the `j`-fold suspension. It is one to one off the base points if the map and the
structure maps are.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

namespace Spectrum

variable (E : Spectrum) (n : ℕ)

/-- The iterated structure map on a cube of suspension coordinates, the last one innermost. -/
def cubeSuspend : ∀ j, C((Fin j → I) × E.space n, E.space (n + j))
  | 0 => ⟨Prod.snd, continuous_snd⟩
  | j + 1 => ⟨fun p => E.structureMap (n + j) (p.1 0, cubeSuspend j (Fin.tail p.1, p.2)),
      (map_continuous _).comp (((continuous_apply 0).comp continuous_fst).prodMk
        ((map_continuous (cubeSuspend j)).comp
          ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
            continuous_snd)))⟩

theorem cubeSuspend_succ (j : ℕ) (y : Fin (j + 1) → I) (x : E.space n) :
    E.cubeSuspend n (j + 1) (y, x) =
      E.structureMap (n + j) (y 0, E.cubeSuspend n j (Fin.tail y, x)) := rfl

/-- The iterated structure map collapses the boundary of the cube and the base point. -/
theorem cubeSuspend_collapse (j : ℕ) (y : Fin j → I) (x : E.space n)
    (h : y ∈ Cube.boundary (Fin j) ∨ x = E.base n) :
    E.cubeSuspend n j (y, x) = E.base (n + j) := by
  induction j with
  | zero => exact h.elim (fun ⟨i, _⟩ => i.elim0) id
  | succ j ih =>
    rw [cubeSuspend_succ]
    rcases h with ⟨i, hi⟩ | h
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · exact E.structureMap_collapse _ _ _ (hi.imp id Or.inl)
      · exact E.structureMap_collapse _ _ _ (Or.inr (Or.inr (ih _ (Or.inl ⟨i, hi⟩))))
    · exact E.structureMap_collapse _ _ _ (Or.inr (Or.inr (ih _ (Or.inr h))))

variable {E n} {Z : TopCat.{0}} {z₀ : Z} (f : C(Z, E.space n)) (hf : f z₀ = E.base n)

/-- The level `j` of the map of spectra given by a based map into level `n`. -/
def fromSuspensionLevel (j : ℕ) : C(SuspensionSpace Z z₀ j, E.space (n + j)) where
  toFun := Quot.lift (fun a => E.cubeSuspend n j (a.1, f a.2)) fun _ _ ⟨ha, hb⟩ =>
    (E.cubeSuspend_collapse n j _ _ (ha.imp id fun h => (congrArg f h).trans hf)).trans
      (E.cubeSuspend_collapse n j _ _ (hb.imp id fun h => (congrArg f h).trans hf)).symm
  continuous_toFun := continuous_quot_lift _ ((map_continuous (E.cubeSuspend n j)).comp
    (continuous_fst.prodMk ((map_continuous f).comp continuous_snd)))

/-- The map of spectra given by a based map into level `n`. -/
def fromSuspension : suspensionSpectrum Z z₀ ⟶ E.shift n where
  app j := fromSuspensionLevel f hf j
  map_base j := E.cubeSuspend_collapse n j (fun _ => 0) _ (Or.inr hf)
  comm j t x := by
    induction x using Quot.ind with
    | mk a =>
      show E.cubeSuspend n (j + 1) (Fin.cons t a.1, f a.2) =
        E.structureMap (n + j) (t, E.cubeSuspend n j (a.1, f a.2))
      simp [cubeSuspend_succ]

/-- The map is one to one at every level if the map and the structure maps are one to one off the
base points. -/
theorem fromSuspensionLevel_injective (hinj : Function.Injective f)
    (hE : ∀ (q : ℕ) (a b : I × E.space q), E.structureMap q a = E.structureMap q b →
      E.structureMap q a ≠ E.base (q + 1) → a = b)
    (hE' : ∀ (q : ℕ) (a : I × E.space q), E.structureMap q a = E.base (q + 1) →
      a.1 = 0 ∨ a.1 = 1 ∨ a.2 = E.base q) (j : ℕ) :
    Function.Injective (fromSuspensionLevel f hf j) := by
  have hb : ∀ (j : ℕ) (y : Fin j → I) (z : Z),
      E.cubeSuspend n j (y, f z) = E.base (n + j) → IsCollapsed Z z₀ j (y, z) := by
    intro j
    induction j with
    | zero => exact fun y z h => Or.inr (hinj (h.trans hf.symm))
    | succ j ih =>
      intro y z h
      rcases hE' _ _ h with h | h | h
      · exact Or.inl ⟨0, Or.inl h⟩
      · exact Or.inl ⟨0, Or.inr h⟩
      · exact (ih _ _ h).imp (fun ⟨i, hi⟩ => ⟨i.succ, hi⟩) id
  have key : ∀ (j : ℕ) (y y' : Fin j → I) (z z' : Z),
      E.cubeSuspend n j (y, f z) = E.cubeSuspend n j (y', f z') →
      E.cubeSuspend n j (y, f z) ≠ E.base (n + j) → (y, z) = (y', z') := by
    intro j
    induction j with
    | zero => exact fun y y' z z' h _ => Prod.ext (funext fun i => i.elim0) (hinj h)
    | succ j ih =>
      intro y y' z z' h hne
      obtain ⟨h0, h1⟩ := Prod.ext_iff.1 (hE _ _ _ h hne)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (ih _ _ _ _ h1 fun e =>
        hne (E.structureMap_collapse _ _ _ (Or.inr (Or.inr e))))
      exact Prod.ext (funext (Fin.cases h0 (congrFun e1))) e2
  intro x x' h
  induction x using Quot.ind with
  | mk a =>
    induction x' using Quot.ind with
    | mk b =>
      by_cases ha : E.cubeSuspend n j (a.1, f a.2) = E.base (n + j)
      · exact Quot.sound ⟨hb j _ _ ha, hb j _ _ (h.symm.trans ha)⟩
      · exact congrArg (Quot.mk _) (key j _ _ _ _ h ha)

end Spectrum

end StableHomotopy

end Canon

end
