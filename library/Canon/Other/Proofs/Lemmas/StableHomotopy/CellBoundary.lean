import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereDegreeBridge
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionExact
import Canon.Other.Proofs.Lemmas.StableHomotopy.SuspensionWedge
import Canon.Other.Proofs.Lemmas.Topology.CellCollapse

/-!
# The boundary of a cone on a wedge of spheres, cell by cell

A loop of a based space gives a class of the stable homotopy of the space in the degree of its
dimension. For the mapping cone of a based map of a wedge of `q`-spheres, the coordinates of the
boundary of the class of a loop are the classes of the loop collapsed onto the cells; in dimension
`q + 1` they are the degrees of the loop at the centres of the cells.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Spectrum Topology.Homotopy
open LinkHomology CubeLoop

/-- A time put in front of a cube through the empty cube. -/
theorem joinCube_singleton {q : ℕ} (τ : I) (u : Fin 0 → I) (w : Fin q → I) :
    joinCube (Fin.cons τ u) w = (Fin.cons τ w : Fin (q + 1) → I) := by
  rw [joinCube_cons]
  refine congrArg (Fin.cons (α := fun _ => I) τ) (funext fun i => ?_)
  show Fin.append u w (Fin.cast _ i) = w i
  rw [show Fin.cast (Nat.add_comm q 0) i = Fin.natAdd 0 i from Fin.ext (Nat.zero_add _).symm,
    Fin.append_right]

variable {Z : TopCat.{0}} {z₀ : Z} {Z' : TopCat.{0}} {z₀' : Z'} {m : ℕ} {k : ℤ}

variable (Z z₀) in
/-- A space as the level `0` of its suspension spectrum. -/
def levelZero : C(Z, SuspensionSpace Z z₀ 0) :=
  ⟨fun z => Quot.mk _ (fun i => i.elim0, z),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩

theorem levelZero_base : levelZero Z z₀ z₀ = (suspensionSpectrum Z z₀).base 0 :=
  (mk_eq_base_iff Z z₀ 0 _).2 (Or.inr rfl)

/-- A loop of a space as a loop of the level `0` of its suspension spectrum. -/
def suspensionLoop (g : Ω^ (Fin m) Z z₀) :
    Ω^ (Fin m) ((suspensionSpectrum Z z₀).space 0) ((suspensionSpectrum Z z₀).base 0) :=
  ⟨(levelZero Z z₀).comp g.1,
    fun y hy => (congrArg (levelZero Z z₀) (g.2 y hy)).trans levelZero_base⟩

/-- The stable class of a loop of a space. -/
def suspensionClass (g : Ω^ (Fin m) Z z₀) (h : (m : ℤ) = k) :
    (suspensionSpectrum Z z₀).StableHomotopyGroup k :=
  .mk ⟨0, m, h.trans (zero_add k).symm, suspensionLoop g⟩

theorem stableHomotopyMap_suspensionClass (f : C(Z, Z')) (hf : f z₀ = z₀')
    (g : Ω^ (Fin m) Z z₀) (h : (m : ℤ) = k) :
    stableHomotopyMap (suspensionMap f hf) k (suspensionClass g h) =
      suspensionClass ⟨f.comp g.1, fun y hy => (congrArg f (g.2 y hy)).trans hf⟩ h :=
  rfl

section Cells

variable {R : Type} {q : ℕ} {X : TopCat.{0}} {x₀ : X} (φ : C(sphereWedge q R, X))
  (hφ : φ SphereWedge.base = x₀)

/-- The coordinate at the cell `r` of the boundary of a class of the cone. -/
def cellCoordinate (r : R) (k : ℤ) :
    (suspensionSpectrum (coneSpace φ SphereWedge.base x₀)
        (coneBase φ SphereWedge.base x₀)).StableHomotopyGroup k →+
      sphereSpectrum.StableHomotopyGroup (k - ((1 : ℕ) : ℤ) - q) :=
  (((cellSphereEquiv q (k - ((1 : ℕ) : ℤ))).toAddMonoidHom.comp
    (stableHomotopyHom (CellWedge.cellProjection (fun _ : R => 0) (fun _ => q) r) _)).comp
      (wedgeSuspensionEquiv R q (k - ((1 : ℕ) : ℤ))).toAddMonoidHom).comp
    (coneBoundary φ hφ k)

/-- The projection of a point of the wedge of cells onto the cell `r`, read in the sphere. -/
theorem cellSphereMap_cellProjection [DecidableEq R] (r x : R) (v : Fin (q + 1) → I) :
    (cellSphereMap q).app 1 ((CellWedge.cellProjection (fun _ : R => 0) (fun _ => q) r).app 1
        (CellWedge.mk x 1 (Nat.zero_add 1) v)) =
      if x = r then (SphereWedge.mk () v : SphereWedge (q + 1) Unit) else SphereWedge.base := by
  let G := CellWedge.cellProjection (fun _ : R => 0) (fun _ => q) r
  have e : G.app 1 (CellWedge.mk x 1 (Nat.zero_add 1) v) =
      suspendLoopIter (mapLoop G (CellWedge.cellLoop _ _ x)) 1 v := CellWedge.app_mk G x 1 v
  rw [e]
  unfold G
  rw [CellWedge.cellProjection, CellWedge.mapLoop_cellDesc]
  by_cases h : x = r
  · subst h
    rw [dif_pos rfl, if_pos rfl, CellWedge.suspendLoopIter_cellLoop]
    exact (cellSphereMap_mk q 1 1 (Nat.zero_add 1) v).trans
      (congrArg (SphereWedge.mk ()) (funext fun i => congrArg v (Fin.ext rfl)))
  · rw [dif_neg h, if_neg h, Spectrum.suspendLoopIter_const]
    rfl

/-- The coordinate of the boundary of the class of a loop is the class of the loop collapsed onto
the cell. -/
theorem cellCoordinate_suspensionClass (r : R) (g : Ω^ (Fin m) (coneSpace φ SphereWedge.base x₀)
    (coneBase φ SphereWedge.base x₀)) (h : (m : ℤ) = k) :
    cellCoordinate φ hφ r k (suspensionClass g h) =
      StableHomotopyGroup.mk ⟨q + 1, m, by push_cast; omega,
        MappingCone.cellCollapseLoop φ x₀ r g⟩ := by
  classical
  let L : Ω^ (Fin m) ((cofibre (suspensionMap φ hφ)).space 0)
      ((cofibre (suspensionMap φ hφ)).base 0) :=
    ⟨⟨fun y => coneComparisonInv φ hφ 0 (fun i => i.elim0, g y),
      (continuous_coneComparisonInv φ hφ 0).comp (continuous_const.prodMk g.1.continuous)⟩,
      fun y hy => coneComparisonInv_of_isCollapsed φ hφ (Or.inr (g.2 y hy))⟩
  have hL : mapLoop (coneComparison φ hφ) L = suspensionLoop g := GenLoop.ext _ _ fun y => by
    show (coneComparison φ hφ).app 0 (coneComparisonInv φ hφ 0 (_, g y)) = levelZero _ _ (g y)
    induction g y using MappingCone.induction with
    | line a τ => rfl
    | target x => rfl
  have hc : suspensionClass g h = stableHomotopyMap (coneComparison φ hφ) k
      (.mk ⟨0, m, h.trans (zero_add k).symm, L⟩) :=
    congrArg (fun l => StableHomotopyGroup.mk (⟨0, m, h.trans (zero_add k).symm, l⟩ :
      (suspensionSpectrum (coneSpace φ SphereWedge.base x₀)
        (coneBase φ SphereWedge.base x₀)).Representative k)) hL.symm
  rw [cellCoordinate, AddMonoidHom.comp_apply, hc, coneBoundary_apply, cofibreBoundary_mk]
  refine congrArg (fun l => StableHomotopyGroup.mk (⟨q + 1, m, by push_cast; omega, l⟩ :
    sphereSpectrum.Representative (k - ((1 : ℕ) : ℤ) - q))) (GenLoop.ext _ _ fun y => ?_)
  show (cellSphereMap q).app 1 ((CellWedge.cellProjection _ _ r).app 1
    ((wedgeSuspensionMap R q).app 1 (coneCollapse (suspensionMap φ hφ) 0
      (coneComparisonInv φ hφ 0 (_, g y))))) = MappingCone.cellCollapse φ x₀ r (g y)
  induction g y using MappingCone.induction with
  | line a τ =>
    induction a using Quot.ind with
    | mk a =>
      rcases a with ⟨x, w⟩ | u
      · refine (congrArg (fun z => (cellSphereMap q).app 1
            ((CellWedge.cellProjection (fun _ : R => 0) (fun _ => q) r).app 1 z))
          (?_ : _ = CellWedge.mk x 1 (Nat.zero_add 1) (Fin.cons τ w))).trans ?_
        · exact congrArg (CellWedge.mk x 1 _) (joinCube_singleton τ _ w)
        · rw [cellSphereMap_cellProjection]
          by_cases hx : x = r
          · subst hx
            rw [if_pos rfl]
            exact (MappingCone.cellCollapse_ofLine_self φ x₀ x w τ).symm
          · rw [if_neg hx]
            exact (MappingCone.cellCollapse_ofLine_of_ne φ x₀ hx w τ).symm
      · rfl
  | target x => rfl

/-- In dimension `q + 1` the coordinate of the boundary of the class of a loop is the degree of the
loop at the centre of the cell, times the class of the spheres. -/
theorem cellCoordinate_suspensionClass_eq_zsmul {M : ℕ} {φ : C(sphereWedge (M + 1) R, X)}
    (hφ : φ SphereWedge.base = x₀) (r : R)
    (g : Ω^ (Fin (M + 2)) (coneSpace φ SphereWedge.base x₀) (coneBase φ SphereWedge.base x₀))
    (h : ((M + 2 : ℕ) : ℤ) = k) (m : ℤ)
    (hm : IsNullAway {centre (M + 2)}
      (loopChain (MappingCone.cellCollapseLoop φ x₀ r g) - m • loopChain (identityLoop (M + 2)))) :
    cellCoordinate φ hφ r k (suspensionClass g h) =
      m • StableHomotopyGroup.mk
        ⟨0, 0, by push_cast at h ⊢; omega, (sphereRepresentative 0).loop⟩ := by
  rw [cellCoordinate_suspensionClass]
  have key : ∀ {j : ℤ} (hj : j = 0) (h₁ : ((M + 2 : ℕ) : ℤ) = (M + 1 + 1 : ℕ) + j)
      (h₂ : ((0 : ℕ) : ℤ) = (0 : ℕ) + j),
      (StableHomotopyGroup.mk
          ⟨M + 1 + 1, M + 2, h₁, MappingCone.cellCollapseLoop φ x₀ r g⟩ :
        sphereSpectrum.StableHomotopyGroup j) =
        m • StableHomotopyGroup.mk ⟨0, 0, h₂, (sphereRepresentative 0).loop⟩ := by
    rintro j rfl h₁ h₂
    exact mk_eq_zsmul_sphereClass hm
  exact key (by push_cast at h ⊢; omega) _ _

end Cells

end StableHomotopy

end Canon

end
