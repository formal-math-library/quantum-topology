import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelHomotopies
import Canon.Other.Proofs.Lemmas.StableHomotopy.CellWedge
import Canon.Other.Proofs.Lemmas.StableHomotopy.FibreMap

/-!
# Free wedges of spheres and acyclic Borel spectra

The wedge of spheres with one copy of each cell for every group element is free: an equivariant
map out of it is given by a loop for each cell, and is equivariantly null as soon as those loops
are null. A Borel spectrum without stable homotopy has one class of maps to every target.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy Spectrum CellWedge
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G] {X T : BorelSpectrum G}

/-- A Borel spectrum with trivial stable homotopy has one class of maps to every target. -/
theorem subsingleton_borelClasses_of_acyclic (hX : ∀ k, Subsingleton (X.V.StableHomotopyGroup k)) :
    Subsingleton (BorelHomotopyClasses X T) := by
  have h : borelEquivalences G (trivialBorelMap X X) :=
    fun k => ⟨fun a b _ => (hX k).elim a b, fun b => ⟨b, (hX k).elim _ _⟩⟩
  have : IsIso ((borelEquivalences G).Q.map (trivialBorelMap X X)) :=
    MorphismProperty.Q_inverts _ _ h
  exact ⟨fun u v => (cancel_epi ((borelEquivalences G).Q.map (trivialBorelMap X X))).1
    ((Q_trivialBorelMap_comp u).trans (Q_trivialBorelMap_comp v).symm)⟩

section Free

variable (G) {R : Type} (level dim : R → ℕ)

/-- The sphere of the copy of a cell at a group element. -/
private def freeCell (g : G) (r : R) :
    Ω^ (Fin (dim r)) ((cellWedge (fun p : G × R => level p.2) fun p => dim p.2).space (level r))
      ((cellWedge (fun p : G × R => level p.2) fun p => dim p.2).base (level r)) :=
  cellLoop (fun p : G × R => level p.2) (fun p => dim p.2) (g, r)

/-- The spheres of the cells, one for each group element, permuted by a group element. -/
private def freeCellShift (g : G) : cellWedge (fun p : G × R => level p.2) (fun p => dim p.2) ⟶
    cellWedge (fun p : G × R => level p.2) (fun p => dim p.2) :=
  cellDesc fun p => freeCell G level dim (g * p.1) p.2

omit [Finite G] in
private theorem mapLoop_freeCellShift (g a : G) (r : R) :
    mapLoop (freeCellShift G level dim g) (freeCell G level dim a r) =
      freeCell G level dim (g * a) r :=
  mapLoop_cellDesc (fun p : G × R => freeCell G level dim (g * p.1) p.2) (a, r)

omit [Finite G] in
private theorem freeCellShift_mul (g h : G) :
    freeCellShift G level dim (g * h) = freeCellShift G level dim h ≫ freeCellShift G level dim g :=
  CellWedge.hom_ext fun ⟨a, r⟩ => by
    refine (mapLoop_freeCellShift G level dim (g * h) a r).trans (Eq.trans ?_
      (congrArg (mapLoop (freeCellShift G level dim g))
        (mapLoop_freeCellShift G level dim h a r)).symm)
    rw [mapLoop_freeCellShift, mul_assoc]

omit [Finite G] in
private theorem freeCellShift_one : freeCellShift G level dim 1 = 𝟙 _ :=
  CellWedge.hom_ext fun ⟨a, r⟩ =>
    (mapLoop_freeCellShift G level dim 1 a r).trans
      (congrArg (fun b => freeCell G level dim b r) (one_mul a))

/-- The wedge of the spheres of the cells, one for each group element, permuted by the group. -/
def freeCellWedge : BorelSpectrum G where
  V := cellWedge (fun p : G × R => level p.2) fun p => dim p.2
  ρ :=
    { toFun := freeCellShift G level dim
      map_one' := freeCellShift_one G level dim
      map_mul' := freeCellShift_mul G level dim }

variable {G level dim} {Y : BorelSpectrum G}

/-- The equivariant map out of a free wedge given by a loop for each cell. -/
def freeCellDesc (f : ∀ r, Ω^ (Fin (dim r)) (Y.V.space (level r)) (Y.V.base (level r))) :
    freeCellWedge G level dim ⟶ Y where
  hom := cellDesc fun p => mapLoop (show Y.V ⟶ Y.V from Y.ρ p.1) (f p.2)
  comm g := CellWedge.hom_ext fun ⟨a, r⟩ => by
    let F : ∀ p : G × R, Ω^ (Fin (dim p.2)) (Y.V.space (level p.2)) (Y.V.base (level p.2)) :=
      fun p => mapLoop (show Y.V ⟶ Y.V from Y.ρ p.1) (f p.2)
    refine (congrArg (mapLoop (cellDesc F)) (mapLoop_freeCellShift G level dim g a r)).trans
      (Eq.trans ?_ (congrArg (mapLoop (show Y.V ⟶ Y.V from Y.ρ g))
        (mapLoop_cellDesc F (a, r))).symm)
    refine (mapLoop_cellDesc F (g * a, r)).trans ?_
    show mapLoop (show Y.V ⟶ Y.V from Y.ρ (g * a)) (f r) = _
    rw [map_mul]
    rfl

/-- An equivariant map out of a free wedge is null when it is null on one copy of each cell. -/
theorem exists_nullhomotopy_freeCellDesc
    (f : ∀ r, Ω^ (Fin (dim r)) (Y.V.space (level r)) (Y.V.base (level r)))
    (φ : Y ⟶ T) (h : ∀ r, GenLoop.Homotopic (mapLoop φ.hom (f r)) GenLoop.const) :
    ∃ H : freeCellWedge G level dim ⟶ borelPaths T,
      H.hom ≫ T.V.pathsEval 0 = (freeCellDesc f).hom ≫ φ.hom ∧
        H.hom ≫ T.V.pathsEval 1 = trivialMap _ T.V := by
  let H := fun r => (h r).some
  let l : ∀ r, Ω^ (Fin (dim r)) (T.V.paths.space (level r)) (T.V.paths.base (level r)) := fun r =>
    ⟨((H r).toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry,
      fun y hy => ContinuousMap.ext fun t =>
        ((H r).eq_fst t hy).trans ((mapLoop φ.hom (f r)).2 y hy)⟩
  refine ⟨freeCellDesc (Y := borelPaths T) l,
    CellWedge.hom_ext fun p => GenLoop.ext _ _ fun y => ?_,
    CellWedge.hom_ext fun p => GenLoop.ext _ _ fun y => ?_⟩
  · show (show T.V ⟶ T.V from T.ρ p.1).app (level p.2) (H p.2 (0, y)) =
      φ.hom.app (level p.2) ((show Y.V ⟶ Y.V from Y.ρ p.1).app (level p.2) (f p.2 y))
    rw [(H p.2).apply_zero]
    exact (borel_comm_app φ p.1 _ _).symm
  · show (show T.V ⟶ T.V from T.ρ p.1).app (level p.2) (H p.2 (1, y)) = T.V.base (level p.2)
    rw [(H p.2).apply_one]
    exact (show T.V ⟶ T.V from T.ρ p.1).map_base _

end Free

end StableHomotopy

end Canon

end
