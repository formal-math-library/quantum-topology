import Canon.Other.Proofs.StableHomotopy.Spectrum
import Mathlib.Topology.Path

/-!
# Loops and shifts of spectra

The shift of a spectrum by an integer `j` re-indexes its spaces and represents its `j`-fold
suspension, a desuspension for negative `j`. The loop spectrum takes the based loop space in
every level, with reversal and multiplication of loops as maps of spectra.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory

namespace Spectrum

/-- The spectrum with the based loop space of `E 0` in level `0`, the space `E n` in level `n + 1`
and the evaluation of loops as the structure map between the first two. -/
def desuspend (E : Spectrum) : Spectrum where
  space
    | 0 => TopCat.of (Path (E.base 0) (E.base 0))
    | n + 1 => E.space n
  base
    | 0 => Path.refl (E.base 0)
    | n + 1 => E.base n
  structureMap
    | 0 => (⟨fun q => q.2 q.1, continuous_snd.eval continuous_fst⟩ :
        C(I × Path (E.base 0) (E.base 0), E.space 0))
    | n + 1 => E.structureMap n
  structureMap_collapse
    | 0 => fun t (p : Path (E.base 0) (E.base 0)) h => by
      obtain rfl | rfl | rfl := h
      exacts [p.source, p.target, rfl]
    | n + 1 => E.structureMap_collapse n

/-- The shift suspension of a spectrum by an integer `j`: its space at index `n` is `E (j + n)`
where `j + n ≥ 0`, and the `-(j + n)`-fold based loop space of `E 0` where `j + n < 0`, with
evaluation of loops as the structure maps there.


-/
def shift (E : Spectrum) : ℤ → Spectrum
  | (j : ℕ) =>
    { space := fun n => E.space (j + n)
      base := fun n => E.base (j + n)
      structureMap := fun n => E.structureMap (j + n)
      structureMap_collapse := fun n => E.structureMap_collapse (j + n) }
  | Int.negSucc j => desuspend^[j + 1] E

/-- The shift of a map of spectra by a natural number. -/
def shiftMap {E F : Spectrum} (φ : E ⟶ F) (j : ℕ) : E.shift j ⟶ F.shift j where
  app n := φ.app (j + n)
  map_base n := φ.map_base (j + n)
  comm n := φ.comm (j + n)

/-- The image of a based loop under the structure map, at a fixed suspension coordinate. -/
def structureLoop (E : Spectrum) {n : ℕ} (p : I × Path (E.base n) (E.base n)) :
    Path (E.base (n + 1)) (E.base (n + 1)) where
  toFun s := E.structureMap n (p.1, p.2 s)
  continuous_toFun := (map_continuous _).comp (continuous_const.prodMk p.2.continuous)
  source' := E.structureMap_collapse n _ _ (Or.inr (Or.inr p.2.source))
  target' := E.structureMap_collapse n _ _ (Or.inr (Or.inr p.2.target))

theorem continuous_structureLoop (E : Spectrum) (n : ℕ) :
    Continuous (E.structureLoop : I × Path (E.base n) (E.base n) → _) :=
  Path.continuous_uncurry_iff.1 <|
    (map_continuous (E.structureMap n)).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).eval continuous_snd))

/-- The loop spectrum of a sequential spectrum: the based loop space in each level.


-/
def loop (E : Spectrum) : Spectrum where
  space n := TopCat.of (Path (E.base n) (E.base n))
  base n := Path.refl (E.base n)
  structureMap n := ⟨E.structureLoop, E.continuous_structureLoop n⟩
  structureMap_collapse n t (p : Path (E.base n) (E.base n)) h := by
    refine Path.ext (funext fun s => ?_)
    exact E.structureMap_collapse n _ _ (h.imp id (Or.imp id fun h => by subst h; rfl))

theorem loop_structureMap_apply (E : Spectrum) (n : ℕ) (t : I) (p : Path (E.base n) (E.base n))
    (s : I) : E.structureLoop (t, p) s = E.structureMap n (t, p s) := rfl

/-- The image of a based loop under a map of spectra. -/
def loopApp {E F : Spectrum} (φ : E ⟶ F) {n : ℕ} (p : Path (E.base n) (E.base n)) :
    Path (F.base n) (F.base n) :=
  (p.map (φ.app n).continuous).cast (φ.map_base n).symm (φ.map_base n).symm

/-- The map induced on loop spectra. -/
def loopMap {E F : Spectrum} (φ : E ⟶ F) : E.loop ⟶ F.loop where
  app n := ⟨(loopApp φ : Path (E.base n) (E.base n) → Path (F.base n) (F.base n)),
    Path.continuous_uncurry_iff.1 <| (φ.app n).continuous.comp
      ((continuous_fst (X := Path (E.base n) (E.base n))).eval continuous_snd)⟩
  map_base n := Path.ext (funext fun _ => φ.map_base n)
  comm n t (p : Path (E.base n) (E.base n)) :=
    Path.ext (funext fun s => φ.comm n _ (p s))

/-- Reversal of loops, as a map of spectra. -/
def reverse (E : Spectrum) : E.loop ⟶ E.loop where
  app n := ⟨Path.symm, Path.continuous_symm⟩
  map_base n := Path.refl_symm
  comm n t (p : Path (E.base n) (E.base n)) := Path.ext rfl

theorem reverse_comp_reverse (E : Spectrum) : E.reverse ≫ E.reverse = 𝟙 E.loop := by
  refine Hom.ext (funext fun n => ?_)
  ext p
  exact Path.symm_symm p

theorem loopMap_comp_reverse {E F : Spectrum} (φ : E ⟶ F) :
    loopMap φ ≫ F.reverse = E.reverse ≫ loopMap φ := by
  refine Hom.ext (funext fun n => ?_)
  ext (p : Path _ _)
  exact Path.ext rfl

/-- The iterated concatenation of a loop with itself: `m` copies, associated to the left. -/
def iterateLoop {E : Spectrum} {n : ℕ} : ℕ → Path (E.base n) (E.base n) →
    Path (E.base n) (E.base n)
  | 0, _ => Path.refl _
  | m + 1, p => (iterateLoop m p).trans p

theorem continuous_iterateLoop (E : Spectrum) (n : ℕ) :
    ∀ m, Continuous (iterateLoop m : Path (E.base n) (E.base n) → _)
  | 0 => continuous_const
  | m + 1 => (continuous_iterateLoop E n m).path_trans continuous_id

theorem iterateLoop_base (E : Spectrum) (n : ℕ) :
    ∀ m, iterateLoop m (Path.refl (E.base n)) = Path.refl (E.base n)
  | 0 => rfl
  | m + 1 => by rw [iterateLoop, iterateLoop_base E n m, Path.refl_trans_refl]

theorem iterateLoop_structureLoop (E : Spectrum) {n : ℕ} (t : I) :
    ∀ (m : ℕ) (p : Path (E.base n) (E.base n)),
      iterateLoop m (E.structureLoop (t, p)) = E.structureLoop (t, iterateLoop m p)
  | 0, p => by
      ext s
      exact (E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))).symm
  | m + 1, p => by
      ext s
      simp only [iterateLoop, iterateLoop_structureLoop E t m p, loop_structureMap_apply,
        Path.trans_apply]
      split_ifs <;> rfl

/-- Multiplication by `m` on a loop spectrum, for the addition given by concatenation of loops. -/
def loopMultiple (E : Spectrum) (m : ℕ) : E.loop ⟶ E.loop where
  app n := ⟨iterateLoop m, E.continuous_iterateLoop n m⟩
  map_base n := E.iterateLoop_base n m
  comm _ t p := E.iterateLoop_structureLoop t m p

/-- The map that is the base point in every level. -/
def trivialMap (E F : Spectrum) : E ⟶ F where
  app n := ContinuousMap.const _ (F.base n)
  map_base _ := rfl
  comm n _ _ := (F.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))).symm

end Spectrum

end StableHomotopy

end Canon

end
