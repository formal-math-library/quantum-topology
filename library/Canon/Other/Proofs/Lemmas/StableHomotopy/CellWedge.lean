import Canon.Other.Proofs.Lemmas.StableHomotopy.HomotopicMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.MapEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.Representative
import Canon.Other.Proofs.StableHomotopy.LoopSuspension

/-!
# Wedges of spheres that begin at given levels

For a family of cells, each with a level and a dimension, the spectrum whose space at a level is
the wedge of one sphere for every cell that has begun, of the dimension of the cell plus the number
of levels passed since. A map out of it is the same as a loop of that dimension at that level for
every cell, and maps out of it with homotopic values on the cubes of each level agree on stable
homotopy.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

namespace CellWedge

variable {R : Type} (level dim : R → ℕ)

/-- The cells of the level `n`: a cell with the number of levels passed since it began. -/
abbrev Cell (n : ℕ) : Type := {z : R × ℕ // level z.1 + z.2 = n}

/-- The cubes of the level `n`, before their boundaries are collapsed. -/
abbrev Cube (n : ℕ) : Type := Σ c : Cell level n, Fin (dim c.1.1 + c.1.2) → I

/-- Identifies the boundaries of the cubes with the base point. -/
def Rel (n : ℕ) (a b : Cube level dim n ⊕ PUnit.{1}) : Prop :=
  ∃ z, a = .inl z ∧ b = .inr PUnit.unit ∧ z.2 ∈ Cube.boundary _

/-- The wedge of the spheres of the level `n`. -/
def Space (n : ℕ) : TopCat.{0} := TopCat.of (Quot (Rel level dim n))

/-- The base point of a wedge. -/
def base (n : ℕ) : Space level dim n := Quot.mk _ (.inr PUnit.unit)

variable {level dim} {n : ℕ}

/-- A point of the cube of the cell `r`, `j` levels after it began, read in the wedge. -/
def mk (r : R) (j : ℕ) (h : level r + j = n) (p : Fin (dim r + j) → I) : Space level dim n :=
  Quot.mk _ (.inl ⟨⟨(r, j), h⟩, p⟩)

theorem continuous_mk (r : R) (j : ℕ) (h : level r + j = n) :
    Continuous (mk r j h : (Fin (dim r + j) → I) → Space level dim n) :=
  continuous_quot_mk.comp (continuous_inl.comp
    (continuous_sigmaMk : Continuous (Sigma.mk (β := fun c : Cell level n =>
      Fin (dim c.1.1 + c.1.2) → I) ⟨(r, j), h⟩)))

theorem mk_eq_base (r : R) (j : ℕ) (h : level r + j = n) {p : Fin (dim r + j) → I}
    (hp : p ∈ Cube.boundary _) : mk r j h p = base level dim n :=
  Quot.sound ⟨_, rfl, rfl, hp⟩

/-- A point of a wedge is the base point or a point of one of the cubes. -/
theorem induction {P : Space level dim n → Prop} (hb : P (base level dim n))
    (hmk : ∀ r j h p, P (mk r j h p)) (x : Space level dim n) : P x := by
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨⟨⟨r, j⟩, h⟩, p⟩ | u
    · exact hmk r j h p
    · exact hb

open scoped Classical in
/-- The cube in whose interior a point of a wedge lies, if there is one. -/
def openCube (n : ℕ) : Space level dim n → Option (Cube level dim n) :=
  Quot.lift (Sum.elim (fun z => if z.2 ∈ Cube.boundary _ then none else some z) fun _ => none)
    (by rintro _ _ ⟨z, rfl, rfl, hz⟩; exact if_pos hz)

/-- A point inside a cube lies in the interior of that cube only. -/
theorem openCube_mk_of_notMem {z : Cube level dim n} (hz : z.2 ∉ Cube.boundary _) :
    openCube n (mk z.1.1.1 z.1.1.2 z.1.2 z.2) = some z :=
  if_neg hz

/-- The base point lies in the interior of no cube. -/
theorem openCube_base : openCube n (base level dim n) = none := rfl

/-- The map out of a wedge given by a loop on each of its cubes. -/
def lift {Y : Type*} [TopologicalSpace Y] (y : Y)
    (g : ∀ r j, level r + j = n → Ω^ (Fin (dim r + j)) Y y) : C(Space level dim n, Y) where
  toFun := Quot.lift (Sum.elim (fun z => g z.1.1.1 z.1.1.2 z.1.2 z.2) fun _ => y) <| by
    rintro _ _ ⟨z, rfl, rfl, hz⟩
    exact (g _ _ z.1.2).2 _ hz
  continuous_toFun := continuous_quot_lift _ (Continuous.sumElim
    (continuous_sigma fun c => (g c.1.1 c.1.2 c.2).1.continuous) continuous_const)

variable (level dim) in
/-- The suspension coordinate put in front of the points of the cubes. -/
def structureMap (n : ℕ) : C(I × Space level dim n, Space level dim (n + 1)) :=
  ⟨fun q => (lift (ContinuousMap.const I (base level dim (n + 1))) fun r j h =>
      ⟨(⟨fun z : (Fin (dim r + j) → I) × I => mk r (j + 1) (congrArg (· + 1) h) (Fin.cons z.2 z.1),
          (continuous_mk r (j + 1) _).comp
            (Continuous.finCons continuous_snd continuous_fst)⟩ :
          C((Fin (dim r + j) → I) × I, Space level dim (n + 1))).curry,
        fun p ⟨i, hi⟩ => ContinuousMap.ext fun t =>
          mk_eq_base r (j + 1) _ ⟨i.succ, by simpa using hi⟩⟩) q.2 q.1,
    ((map_continuous _).comp continuous_snd).eval continuous_fst⟩

theorem structureMap_mk (t : I) (r : R) (j : ℕ) (h : level r + j = n) (p : Fin (dim r + j) → I) :
    structureMap level dim n (t, mk r j h p) =
      mk r (j + 1) (congrArg (· + 1) h) (Fin.cons t p) := rfl

end CellWedge

open CellWedge in
/-- The wedge of spheres with, for each cell `r`, a sphere of dimension `dim r` that begins at the
level `level r`. -/
def cellWedge {R : Type} (level dim : R → ℕ) : Spectrum where
  space := Space level dim
  base := base level dim
  structureMap := structureMap level dim
  structureMap_collapse n t x h := by
    rcases h with h | h | rfl
    · induction x using CellWedge.induction with
      | hb => rfl
      | hmk r j hr p => exact mk_eq_base r _ _ ⟨0, Or.inl (by simpa using h)⟩
    · induction x using CellWedge.induction with
      | hb => rfl
      | hmk r j hr p => exact mk_eq_base r _ _ ⟨0, Or.inr (by simpa using h)⟩
    · rfl

namespace Spectrum

variable {E F : Spectrum}

/-- The suspensions of a loop, `j` levels on. -/
def suspendLoopIter {l m : ℕ} (f : Ω^ (Fin m) (E.space l) (E.base l)) :
    ∀ j, Ω^ (Fin (m + j)) (E.space (l + j)) (E.base (l + j))
  | 0 => f
  | j + 1 => E.suspendLoop (suspendLoopIter f j)

/-- Maps of spectra commute with the iterated suspensions of loops. -/
theorem mapLoop_suspendLoopIter (φ : E ⟶ F) {l m : ℕ} (f : Ω^ (Fin m) (E.space l) (E.base l)) :
    ∀ j, mapLoop φ (suspendLoopIter f j) = suspendLoopIter (mapLoop φ f) j
  | 0 => rfl
  | j + 1 => (mapLoop_suspendLoop φ _).trans (congrArg _ (mapLoop_suspendLoopIter φ f j))

/-- Homotopic loops have homotopic iterated suspensions. -/
theorem homotopic_suspendLoopIter {l m : ℕ} {f g : Ω^ (Fin m) (E.space l) (E.base l)}
    (h : GenLoop.Homotopic f g) :
    ∀ j, GenLoop.Homotopic (suspendLoopIter f j) (suspendLoopIter g j)
  | 0 => h
  | j + 1 => homotopic_suspendLoop (homotopic_suspendLoopIter h j)

end Spectrum

namespace CellWedge

open Spectrum

variable {R : Type} {level dim : R → ℕ} {E : Spectrum}

variable (level dim) in
/-- The sphere of the cell `r` at the level where it begins, as a loop. -/
def cellLoop (r : R) : Ω^ (Fin (dim r)) ((cellWedge level dim).space (level r))
    ((cellWedge level dim).base (level r)) :=
  ⟨⟨mk r 0 (Nat.add_zero _), continuous_mk r 0 _⟩, fun _ hy => mk_eq_base r 0 _ hy⟩

/-- The class of the sphere of the cell `r`, in the degree `k` with `dim r = level r + k`. -/
def cellClass {k : ℤ} (r : R) (h : (dim r : ℤ) = level r + k) :
    (cellWedge level dim).StableHomotopyGroup k :=
  .mk ⟨level r, dim r, h, cellLoop level dim r⟩

/-- The suspensions of the sphere of a cell are its spheres at the later levels. -/
theorem suspendLoopIter_cellLoop (r : R) : ∀ j (p : Fin (dim r + j) → I),
    suspendLoopIter (cellLoop level dim r) j p = mk r j rfl p
  | 0, _ => rfl
  | j + 1, p => by
    refine (congrArg (fun x => structureMap level dim (level r + j) (p 0, x))
      (suspendLoopIter_cellLoop r j (Fin.tail p))).trans ?_
    exact (structureMap_mk _ r j rfl _).trans (congrArg (mk r (j + 1) rfl) (Fin.cons_self_tail p))

/-- The map out of a wedge of spheres given by a loop for each cell. -/
def cellDesc (f : ∀ r, Ω^ (Fin (dim r)) (E.space (level r)) (E.base (level r))) :
    cellWedge level dim ⟶ E where
  app n := lift (E.base n) fun r j h => h ▸ suspendLoopIter (f r) j
  map_base _ := rfl
  comm n t x := by
    induction x using CellWedge.induction with
    | hb => exact (E.structureMap_collapse n _ _ (Or.inr (Or.inr rfl))).symm
    | hmk r j h p =>
      cases h
      change E.suspendLoop (suspendLoopIter (f r) j) (Fin.cons t p) =
        E.structureMap (level r + j) (t, suspendLoopIter (f r) j p)
      rw [suspendLoop_apply, Fin.cons_zero, Fin.tail_cons]

/-- The map given by loops takes the sphere of each cell to its loop. -/
theorem mapLoop_cellDesc (f : ∀ r, Ω^ (Fin (dim r)) (E.space (level r)) (E.base (level r)))
    (r : R) : mapLoop (cellDesc f) (cellLoop level dim r) = f r :=
  rfl

/-- The map given by loops takes the class of each cell to the class of its loop. -/
theorem stableHomotopyMap_cellClass
    (f : ∀ r, Ω^ (Fin (dim r)) (E.space (level r)) (E.base (level r))) {k : ℤ} (r : R)
    (h : (dim r : ℤ) = level r + k) :
    stableHomotopyMap (cellDesc f) k (cellClass r h) = .mk ⟨level r, dim r, h, f r⟩ :=
  congrArg (fun l => StableHomotopyGroup.mk (⟨level r, dim r, h, l⟩ : E.Representative k))
    (mapLoop_cellDesc f r)

/-- A map out of a wedge of spheres is given by its values on the cells. -/
theorem app_mk (φ : cellWedge level dim ⟶ E) (r : R) (j : ℕ) (p : Fin (dim r + j) → I) :
    φ.app (level r + j) (mk r j rfl p) =
      suspendLoopIter (mapLoop φ (cellLoop level dim r)) j p := by
  rw [← mapLoop_suspendLoopIter, ← suspendLoopIter_cellLoop r j p]
  rfl

/-- Maps out of a wedge of spheres that agree on the cells are equal. -/
theorem hom_ext {φ ψ : cellWedge level dim ⟶ E}
    (h : ∀ r, mapLoop φ (cellLoop level dim r) = mapLoop ψ (cellLoop level dim r)) : φ = ψ := by
  refine Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => ?_)
  induction x using CellWedge.induction with
  | hb => exact (φ.map_base n).trans (ψ.map_base n).symm
  | hmk r j hr p =>
    cases hr
    rw [app_mk, app_mk, h]

/-- Maps out of a wedge of spheres whose values on the cubes of each level are homotopic agree on
stable homotopy. -/
theorem stableHomotopyMap_congr {φ ψ : cellWedge level dim ⟶ E}
    (h : ∀ r j, GenLoop.Homotopic (suspendLoopIter (mapLoop φ (cellLoop level dim r)) j)
      (suspendLoopIter (mapLoop ψ (cellLoop level dim r)) j)) (k : ℤ) :
    stableHomotopyMap φ k = stableHomotopyMap ψ k := by
  let H := fun r j => (h r j).some
  refine stableHomotopyMap_eq_of_homotopy (fun n => ?_) k
  let G : ∀ r j, level r + j = n → Ω^ (Fin (dim r + j)) C(I, E.space n)
      (ContinuousMap.const I (E.base n)) := fun r j hr => hr ▸
    ⟨((H r j).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry,
      fun y hy => ContinuousMap.ext fun t => ((H r j).eq_fst t hy).trans
        ((suspendLoopIter (mapLoop φ (cellLoop level dim r)) j).2 y hy)⟩
  let L : C(Space level dim n, C(I, E.space n)) := lift (ContinuousMap.const I (E.base n)) G
  refine ⟨⟨fun q => L q.2 q.1, ((map_continuous L).comp continuous_snd).eval continuous_fst⟩,
    fun x => ?_, fun x => ?_, fun t => rfl⟩
  · induction x using CellWedge.induction with
    | hb => exact (φ.map_base n).symm
    | hmk r j hr p =>
      cases hr
      exact ((H r j).apply_zero p).trans (app_mk φ r j p).symm
  · induction x using CellWedge.induction with
    | hb => exact (ψ.map_base n).symm
    | hmk r j hr p =>
      cases hr
      exact ((H r j).apply_one p).trans (app_mk ψ r j p).symm

end CellWedge

end StableHomotopy

end Canon

end
