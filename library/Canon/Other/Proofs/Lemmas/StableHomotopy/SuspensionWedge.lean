import Canon.Other.Proofs.Lemmas.StableHomotopy.CellWedgeGroups
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSpectrum
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionShift

/-!
# Suspension spectra of wedges of spheres

The suspension spectrum of a wedge of `q`-spheres is the wedge of spheres of the same cells begun
at level `0`, and the sphere of one `q`-cell has the stable homotopy of the sphere spectrum `q`
degrees down. So a class of a wedge of `q`-spheres is a finite sum of classes of stems.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum Topology.Homotopy
open LinkHomology

variable (R : Type) (q : ℕ)

/-- The wedge of `q`-spheres begun at level `0`. -/
abbrev wedgeCells : Spectrum := cellWedge (fun _ : R => 0) fun _ => q

/-- A cube and a point of a wedge of spheres as a point of a higher wedge. -/
def wedgeJoin (n : ℕ) (p : (Fin n → I) × sphereWedge q R) :
    CellWedge.Space (fun _ : R => 0) (fun _ => q) n :=
  Quot.lift (Sum.elim
      (fun z => CellWedge.mk z.1 n (Nat.zero_add n) (joinCube p.1 z.2))
      fun _ => CellWedge.base _ _ n)
    (by
      rintro _ _ ⟨z, rfl, rfl, hz⟩
      exact CellWedge.mk_eq_base z.1 n (Nat.zero_add n) (joinCube_mem_boundary.2 (.inr hz))) p.2

theorem wedgeJoin_of_isCollapsed {n : ℕ} {p : (Fin n → I) × sphereWedge q R}
    (h : IsCollapsed (sphereWedge q R) SphereWedge.base n p) :
    wedgeJoin R q n p = CellWedge.base _ _ n := by
  obtain ⟨u, c⟩ := p
  rcases h with hu | hc
  · induction c using Quot.ind with
    | mk c =>
      rcases c with ⟨r, w⟩ | c
      · exact CellWedge.mk_eq_base r n _ (joinCube_mem_boundary.2 (.inl hu))
      · rfl
  · obtain rfl : c = SphereWedge.base := hc
    rfl

theorem continuous_wedgeJoin (n : ℕ) : Continuous (wedgeJoin R q n) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right (g := wedgeJoin R q n) ?_
  refine Homeomorph.prodSumDistrib.symm.comp_continuous_iff'.1 ?_
  refine continuous_sum_dom.2 ⟨?_, continuous_const⟩
  refine (Homeomorph.prodComm (Σ _ : R, Fin q → I) (Fin n → I)).comp_continuous_iff'.1 ?_
  refine Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff'.1 ?_
  exact continuous_sigma fun r => (CellWedge.continuous_mk r n (Nat.zero_add n)).comp
    ((continuous_joinCube q n).comp (continuous_snd.prodMk continuous_fst))

/-- The suspension spectrum of a wedge of spheres maps to the wedge of cells. -/
def wedgeSuspensionMap :
    suspensionSpectrum (sphereWedge q R) SphereWedge.base ⟶ wedgeCells R q where
  app n := ⟨Quot.lift (wedgeJoin R q n) fun _ _ h =>
      (wedgeJoin_of_isCollapsed R q h.1).trans (wedgeJoin_of_isCollapsed R q h.2).symm,
    continuous_quot_lift _ (continuous_wedgeJoin R q n)⟩
  map_base _ := rfl
  comm n t x := by
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨u, c⟩ := a
      induction c using Quot.ind with
      | mk c =>
        rcases c with ⟨r, w⟩ | c
        · exact (congrArg (CellWedge.mk r (n + 1) (Nat.zero_add (n + 1)))
            (joinCube_cons t u w)).trans
              (CellWedge.structureMap_mk t r n (Nat.zero_add n) _).symm
        · rfl

/-- A point of a higher wedge split into a cube and a point of the wedge. -/
def wedgeSplit (n : ℕ) : C(CellWedge.Space (fun _ : R => 0) (fun _ => q) n,
    SuspensionSpace (sphereWedge q R) SphereWedge.base n) :=
  CellWedge.lift ((suspensionSpectrum (sphereWedge q R) SphereWedge.base).base n) fun r j h =>
    ⟨⟨fun v : Fin (q + j) → I => Quot.mk _
        (fun i => firstCube v (Fin.cast ((Nat.zero_add j).symm.trans h).symm i),
          SphereWedge.mk r (secondCube v)),
      continuous_quot_mk.comp
        ((continuous_pi fun i => (continuous_apply _).comp (continuous_firstCube q j)).prodMk
          ((SphereWedge.continuous_mk r).comp (continuous_secondCube q j)))⟩,
      fun v hv => by
        obtain rfl : j = n := (Nat.zero_add j).symm.trans h
        refine (mk_eq_base_iff _ _ j _).2 ?_
        rw [← joinCube_firstCube_secondCube v] at hv
        exact (joinCube_mem_boundary.1 hv).imp (fun hu => by simpa using hu)
          fun hw => SphereWedge.mk_eq_base hw⟩

/-- The suspension spectrum of a wedge of spheres is the wedge of cells. -/
theorem stableEquivalences_wedgeSuspensionMap :
    stableEquivalences (wedgeSuspensionMap R q) := by
  refine stableEquivalences_of_levelwiseInverse _ (wedgeSplit R q) (fun n x => ?_) fun n x => ?_
  · induction x using Quot.ind with
    | mk a =>
      obtain ⟨u, c⟩ := a
      induction c using Quot.ind with
      | mk c =>
        rcases c with ⟨r, w⟩ | c
        · show (Quot.mk _ (fun i => firstCube (joinCube u w) (Fin.cast _ i),
            SphereWedge.mk r (secondCube (joinCube u w))) : SuspensionSpace _ _ n) = _
          simp only [firstCube_joinCube, secondCube_joinCube]
          rfl
        · exact ((mk_eq_base_iff _ _ n (u, SphereWedge.base)).2 (Or.inr rfl)).symm
  · induction x using CellWedge.induction with
    | hb => rfl
    | hmk r j h v =>
      obtain rfl : j = n := (Nat.zero_add j).symm.trans h
      show CellWedge.mk (dim := fun _ : R => q) r j _
        (joinCube (d := q) (fun i => firstCube (d := q) v i) (secondCube (n := j) v)) = _
      rw [joinCube_firstCube_secondCube]

/-- The sphere of one `q`-cell read in the sphere spectrum moved up by `q`. -/
def cellSphereMap : wedgeCells Unit q ⟶ sphereSpectrum.shift q :=
  CellWedge.cellDesc fun _ => CubeLoop.identityLoop q

/-- The suspensions of the identity of a sphere are identities. -/
theorem suspendLoopIter_identityLoop : ∀ j (p : Fin (q + j) → I),
    Spectrum.suspendLoopIter (E := sphereSpectrum.shift q)
      (CubeLoop.identityLoop q : Ω^ (Fin q) ((sphereSpectrum.shift q).space 0)
        ((sphereSpectrum.shift q).base 0)) j p =
      (SphereWedge.mk () (fun i => p (Fin.cast (by omega) i)) :
        SphereWedge (q + (0 + j)) Unit)
  | 0, _ => rfl
  | j + 1, p => by
    refine (congrArg (fun x => (sphereSpectrum.shift q).structureMap (0 + j) (p 0, x))
      (suspendLoopIter_identityLoop j (Fin.tail p))).trans ?_
    refine congrArg (SphereWedge.mk ()) (funext fun i => ?_)
    induction i using Fin.cases with
    | zero => exact (Fin.cons_zero _ _).trans (congrArg p (Fin.ext rfl))
    | succ i => exact (Fin.cons_succ _ _ i).trans (congrArg p (Fin.ext rfl))

/-- The values of the map from the sphere of one cell. -/
theorem cellSphereMap_mk (n j : ℕ) (h : 0 + j = n) (p : Fin (q + j) → I) :
    (cellSphereMap q).app n (CellWedge.mk () j h p) =
      (SphereWedge.mk () (fun i => p (Fin.cast (by omega) i)) : SphereWedge (q + n) Unit) := by
  cases h
  exact suspendLoopIter_identityLoop q j p

/-- A point of the sphere of one cell does not depend on how its level is written. -/
theorem cellMk_congr {n i j : ℕ} (e : i = j) (h : 0 + i = n) (h' : 0 + j = n)
    {p : Fin (q + i) → I} {p' : Fin (q + j) → I}
    (hp : ∀ k, p k = p' (Fin.cast (congrArg (q + ·) e) k)) :
    CellWedge.mk (level := fun _ : Unit => 0) (dim := fun _ => q) () i h p =
      CellWedge.mk () j h' p' := by
  subst e
  exact congrArg (CellWedge.mk () i h) (funext hp)

/-- The sphere of one `q`-cell has the stable homotopy of the sphere spectrum `q` degrees down. -/
theorem stableEquivalences_cellSphereMap : stableEquivalences (cellSphereMap q) := by
  refine stableEquivalences_of_levelwiseInverse _ (fun n =>
    (⟨Quot.lift (Sum.elim (fun z => CellWedge.mk () n (Nat.zero_add n) z.2)
        fun _ => CellWedge.base _ _ n) (by
          rintro _ _ ⟨z, rfl, rfl, hz⟩
          exact CellWedge.mk_eq_base () n (Nat.zero_add n) hz),
      continuous_quot_lift _ (Continuous.sumElim
        (continuous_sigma fun _ => CellWedge.continuous_mk (level := fun _ : Unit => 0)
          (dim := fun _ => q) () n (Nat.zero_add n))
        continuous_const)⟩ : C(SphereWedge (q + n) Unit, _))) (fun n x => ?_) fun n x => ?_
  · induction x using CellWedge.induction with
    | hb => rfl
    | hmk r j h v =>
      refine (congrArg _ (cellSphereMap_mk q n j h v)).trans ?_
      cases h
      exact cellMk_congr (q := q) (Nat.zero_add j) _ _ fun i => congrArg v (Fin.ext rfl)
  · induction x using Quot.ind with
    | mk c =>
      rcases c with ⟨r, w⟩ | c
      · exact cellSphereMap_mk q n n (Nat.zero_add n) w
      · rfl

/-- The stable homotopy of the sphere of one `q`-cell is that of the sphere spectrum `q` degrees
down. -/
def cellSphereEquiv (k : ℤ) :
    (wedgeCells Unit q).StableHomotopyGroup k ≃+ sphereSpectrum.StableHomotopyGroup (k - q) :=
  AddEquiv.ofBijective
    ((AddMonoidHom.mk' (sphereSpectrum.ofShift q k) ofShift_add).comp
      (stableHomotopyHom (cellSphereMap q) k))
    ((sphereSpectrum.shiftHomotopyEquiv q k).bijective.comp (stableEquivalences_cellSphereMap q k))

/-- The stable homotopy of a wedge of `q`-spheres, read in the wedge of cells. -/
def wedgeSuspensionEquiv (k : ℤ) :
    (suspensionSpectrum (sphereWedge q R) SphereWedge.base).StableHomotopyGroup k ≃+
      (wedgeCells R q).StableHomotopyGroup k :=
  AddEquiv.ofBijective (stableHomotopyHom (wedgeSuspensionMap R q) k)
    (stableEquivalences_wedgeSuspensionMap R q k)

end StableHomotopy

end Canon

end
