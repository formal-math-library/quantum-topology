import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Sequential spectra and the stable homotopy category

A spectrum is a sequence of based spaces with based maps from the reduced suspension of each
space to the next one. Its homotopy groups are the colimits of the homotopy groups of its spaces,
and the stable homotopy category inverts the maps that are bijective on all of these.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

/-- A spectrum: based spaces `space n` and, for each `n`, a based map out of the reduced
suspension of `space n`, written as a map on `I × space n` that collapses `{0, 1} × space n` and
`I × {base n}`.


-/
structure Spectrum where
  /-- The spaces of the spectrum. -/
  space : ℕ → TopCat.{0}
  /-- The base points. -/
  base : ∀ n, space n
  /-- The structure maps. -/
  structureMap : ∀ n, C(I × space n, space (n + 1))
  structureMap_collapse : ∀ n t x, (t = 0 ∨ t = 1 ∨ x = base n) →
    structureMap n (t, x) = base (n + 1)

namespace Spectrum

/-- A map of spectra: based maps of the spaces that commute with the structure maps.

-/
@[ext]
structure Hom (E F : Spectrum) where
  /-- The maps of the spaces. -/
  app : ∀ n, C(E.space n, F.space n)
  map_base : ∀ n, app n (E.base n) = F.base n
  comm : ∀ n t x, app (n + 1) (E.structureMap n (t, x)) = F.structureMap n (t, app n x)

/-- The composite of two maps of spectra commutes with the structure maps. -/
theorem Hom.comm_comp {E F G : Spectrum} (f : Hom E F) (g : Hom F G) (n : ℕ) (t : I)
    (x : E.space n) : g.app (n + 1) (f.app (n + 1) (E.structureMap n (t, x))) =
      G.structureMap n (t, g.app n (f.app n x)) := by
  rw [f.comm, g.comm]

instance : Category Spectrum where
  Hom := Hom
  id E := ⟨fun n => ContinuousMap.id _, fun _ => rfl, fun _ _ _ => rfl⟩
  comp f g :=
    ⟨fun n => (g.app n).comp (f.app n),
      fun n => by simp [f.map_base, g.map_base],
      f.comm_comp g⟩

@[simp]
theorem id_app (E : Spectrum) (n : ℕ) : (𝟙 E : E ⟶ E).app n = ContinuousMap.id _ := rfl

@[simp]
theorem comp_app {E F G : Spectrum} (f : E ⟶ F) (g : F ⟶ G) (n : ℕ) :
    (f ≫ g).app n = (g.app n).comp (f.app n) := rfl

/-- The suspension of an `m`-loop in the space `n`, an `(m + 1)`-loop in the space `n + 1`. -/
def suspendLoop (E : Spectrum) {n m : ℕ} (f : Ω^ (Fin m) (E.space n) (E.base n)) :
    Ω^ (Fin (m + 1)) (E.space (n + 1)) (E.base (n + 1)) :=
  ⟨⟨fun y => E.structureMap n (y 0, f (Fin.tail y)), by
      have : Continuous (fun y : Fin (m + 1) → I => Fin.tail y) :=
        continuous_pi fun i => continuous_apply i.succ
      exact (map_continuous _).comp ((continuous_apply 0).prodMk (f.1.continuous.comp this))⟩,
    fun y ⟨i, hi⟩ => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact E.structureMap_collapse n _ _ (hi.imp id Or.inl)
      · exact E.structureMap_collapse n _ _ (Or.inr (Or.inr (f.2 _ ⟨j, hi⟩)))⟩

theorem suspendLoop_apply (E : Spectrum) {n m : ℕ} (f : Ω^ (Fin m) (E.space n) (E.base n))
    (y : Fin (m + 1) → I) :
    E.suspendLoop f y = E.structureMap n (y 0, f (Fin.tail y)) := rfl

/-- A representative of a class in degree `k`: an `m`-loop in the space `n`, where
`m = n + k`. -/
abbrev Representative (E : Spectrum) (k : ℤ) :=
  (n : ℕ) × (m : ℕ) × (_ : (m : ℤ) = n + k) ×' Ω^ (Fin m) (E.space n) (E.base n)

/-- The index of the space of a representative. -/
abbrev Representative.index {E : Spectrum} {k : ℤ} (a : E.Representative k) : ℕ := a.1

/-- The dimension of the loop of a representative. -/
abbrev Representative.dim {E : Spectrum} {k : ℤ} (a : E.Representative k) : ℕ := a.2.1

theorem Representative.dim_eq {E : Spectrum} {k : ℤ} (a : E.Representative k) :
    (a.dim : ℤ) = a.index + k := a.2.2.1

/-- The loop of a representative. -/
abbrev Representative.loop {E : Spectrum} {k : ℤ} (a : E.Representative k) :
    Ω^ (Fin a.dim) (E.space a.index) (E.base a.index) := a.2.2.2

/-- A representative and the one obtained from it by suspension. -/
def Representative.suspend {E : Spectrum} {k : ℤ} (a : E.Representative k) : E.Representative k :=
  ⟨a.index + 1, a.dim + 1, by have := a.dim_eq; push_cast; omega, E.suspendLoop a.loop⟩

/-- The elementary identifications of representatives: homotopy relative to the boundary of two
loops of one stage, and suspension. -/
def Step (E : Spectrum) (k : ℤ) (a b : E.Representative k) : Prop :=
  (∃ (n m : ℕ) (h : (m : ℤ) = n + k) (f g : Ω^ (Fin m) (E.space n) (E.base n)),
    GenLoop.Homotopic f g ∧ a = ⟨n, m, h, f⟩ ∧ b = ⟨n, m, h, g⟩) ∨ b = a.suspend

theorem Step.homotopic {E : Spectrum} {k : ℤ} {n m : ℕ} (h : (m : ℤ) = n + k)
    {f g : Ω^ (Fin m) (E.space n) (E.base n)} (H : GenLoop.Homotopic f g) :
    Step E k ⟨n, m, h, f⟩ ⟨n, m, h, g⟩ :=
  Or.inl ⟨n, m, h, f, g, H, rfl, rfl⟩

theorem Step.suspend {E : Spectrum} {k : ℤ} (a : E.Representative k) : Step E k a a.suspend :=
  Or.inr rfl

/-- The underlying set of the `k`th stable homotopy group of a spectrum, `k` an integer: the colimit
over `n` of the homotopy classes of `(n + k)`-loops in the space `n`. Its addition, by concatenation
at a common stage, is that of `homotopyGroupFunctor`. -/
def StableHomotopyGroup (E : Spectrum) (k : ℤ) : Type :=
  Quot (Step E k)

/-- The class of a representative. -/
def StableHomotopyGroup.mk {E : Spectrum} {k : ℤ} (a : E.Representative k) :
    E.StableHomotopyGroup k :=
  Quot.mk _ a

/-- The composite of a loop with a map of spectra. -/
def mapLoop {E F : Spectrum} (φ : E ⟶ F) {n m : ℕ}
    (f : Ω^ (Fin m) (E.space n) (E.base n)) : Ω^ (Fin m) (F.space n) (F.base n) :=
  ⟨(φ.app n).comp f.1, fun y hy => by
    exact (congrArg (φ.app n) (f.2 y hy)).trans (φ.map_base n)⟩

/-- The map induced on stable homotopy by a map of spectra. -/
def stableHomotopyMap {E F : Spectrum} (φ : E ⟶ F) (k : ℤ) :
    E.StableHomotopyGroup k → F.StableHomotopyGroup k :=
  Quot.lift (fun a => StableHomotopyGroup.mk ⟨a.index, a.dim, a.dim_eq, mapLoop φ a.loop⟩) <| by
    rintro a b (⟨_, _, h, _, _, H, rfl, rfl⟩ | rfl)
    · exact Quot.sound (.homotopic h (Nonempty.map (fun K => K.compContinuousMap (φ.app _)) H))
    · refine (Quot.sound (Step.suspend _)).trans (congrArg StableHomotopyGroup.mk ?_)
      obtain ⟨n, m, h, f⟩ := a
      have e : F.suspendLoop (mapLoop φ f) = mapLoop φ (E.suspendLoop f) := by
        ext y
        exact (φ.comm _ _ _).symm
      exact congrArg (fun g => (⟨n + 1, m + 1, by push_cast; omega, g⟩ : F.Representative k)) e

theorem stableHomotopyMap_id (E : Spectrum) (k : ℤ) : stableHomotopyMap (𝟙 E) k = id := by
  funext a
  obtain ⟨a⟩ := a
  rfl

theorem stableHomotopyMap_comp {E F G : Spectrum} (φ : E ⟶ F) (ψ : F ⟶ G) (k : ℤ) :
    stableHomotopyMap (φ ≫ ψ) k = stableHomotopyMap ψ k ∘ stableHomotopyMap φ k := by
  funext a
  obtain ⟨a⟩ := a
  rfl

end Spectrum

/-- The stable equivalences: maps of spectra that are bijective on every stable homotopy group.

-/
def stableEquivalences : MorphismProperty Spectrum :=
  fun _ _ φ => ∀ k : ℤ, Function.Bijective (Spectrum.stableHomotopyMap φ k)

/-- The set `[E, F]` of stable homotopy classes of maps: the morphisms from `E` to `F` in the stable
homotopy category, the category of spectra with the stable equivalences inverted.

-/
abbrev HomotopyClasses (E F : Spectrum) :=
  stableEquivalences.Q.obj E ⟶ stableEquivalences.Q.obj F

end StableHomotopy

end Canon

end
