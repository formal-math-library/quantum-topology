import Canon.Other.Proofs.Lemmas.Topology.BasedMappingCone
import Canon.Other.Proofs.LinkHomology.Spectrum.BoxMap
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The collapse of a mapping cone onto one of its cells

The mapping cone of a based map of a wedge of `q`-spheres has a `(q + 1)`-cell for each sphere.
Collapsing everything outside the cell of one sphere gives the `(q + 1)`-sphere; the point of the
cell at the time `τ` over the point `w` of the cube goes to the point `(τ, w)` of the cube.
-/

noncomputable section

namespace Canon

open scoped unitInterval Topology
open LinkHomology Topology.Homotopy

variable {R : Type} {q : ℕ}

/-- The cone line over a point of a wedge of spheres, read in the sphere of the cell `r`. -/
def cellLineMap (r : R) : C(SphereWedge q R, C(I, SphereWedge (q + 1) Unit)) where
  toFun := Quot.lift (Sum.elim
      (fun z => open scoped Classical in
        if z.1 = r then ⟨fun τ => SphereWedge.mk () (Fin.cons τ z.2),
          (SphereWedge.continuous_mk ()).comp (Continuous.finCons continuous_id continuous_const)⟩
        else ContinuousMap.const I SphereWedge.base)
      fun _ => ContinuousMap.const I SphereWedge.base) <| by
    rintro _ _ ⟨z, rfl, rfl, i, hi⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · exact ContinuousMap.ext fun τ => SphereWedge.mk_eq_base ⟨i.succ, by simpa using hi⟩
    · rfl
  continuous_toFun := by
    classical
    refine continuous_quot_lift _ (Continuous.sumElim ?_ continuous_const)
    refine continuous_sigma fun x => ?_
    by_cases h : x = r
    · simp only [if_pos h]
      exact ContinuousMap.continuous_of_continuous_uncurry _
        ((SphereWedge.continuous_mk ()).comp (Continuous.finCons continuous_snd continuous_fst))
    · simp only [if_neg h]
      exact continuous_const

variable {X : Type} [TopologicalSpace X] (φ : C(SphereWedge q R, X)) (x₀ : X)

/-- The collapse of the mapping cone onto the sphere of the cell `r`. -/
def MappingCone.cellCollapse (r : R) :
    C(MappingCone φ SphereWedge.base x₀, SphereWedge (q + 1) Unit) :=
  MappingCone.desc (ContinuousMap.const X SphereWedge.base)
    ⟨fun p => cellLineMap r p.1 p.2,
      ((map_continuous (cellLineMap r)).comp continuous_fst).eval continuous_snd⟩
    (fun a => by
      induction a using Quot.ind with
      | mk a =>
        rcases a with ⟨x, w⟩ | u
        · show (open scoped Classical in
            if x = r then _ else _ : C(I, SphereWedge (q + 1) Unit)) 0 = _
          split_ifs
          · exact SphereWedge.mk_eq_base ⟨0, Or.inl (Fin.cons_zero _ _)⟩
          · rfl
        · rfl)
    (fun a => by
      induction a using Quot.ind with
      | mk a =>
        rcases a with ⟨x, w⟩ | u
        · show (open scoped Classical in
            if x = r then _ else _ : C(I, SphereWedge (q + 1) Unit)) 1 = _
          split_ifs
          · exact SphereWedge.mk_eq_base ⟨0, Or.inr (Fin.cons_zero _ _)⟩
          · rfl
        · rfl)
    fun _ => rfl

/-- On its own cell the collapse puts the time in front of the point of the cube. -/
theorem MappingCone.cellCollapse_ofLine_self (r : R) (w : Fin q → I) (τ : I) :
    MappingCone.cellCollapse φ x₀ r
        (MappingCone.ofLine φ SphereWedge.base x₀ (SphereWedge.mk r w, τ)) =
      SphereWedge.mk () (Fin.cons τ w) := by
  classical
  exact congrArg (fun f : C(I, SphereWedge (q + 1) Unit) => f τ) (if_pos rfl)

/-- The collapse sends the other cells to the base point. -/
theorem MappingCone.cellCollapse_ofLine_of_ne {r x : R} (h : x ≠ r) (w : Fin q → I) (τ : I) :
    MappingCone.cellCollapse φ x₀ r
        (MappingCone.ofLine φ SphereWedge.base x₀ (SphereWedge.mk x w, τ)) =
      SphereWedge.base := by
  classical
  exact congrArg (fun f : C(I, SphereWedge (q + 1) Unit) => f τ) (if_neg h)

/-- A loop of the cone collapsed onto the sphere of one cell. -/
def MappingCone.cellCollapseLoop (r : R) {M : Type}
    (g : Ω^ M (MappingCone φ SphereWedge.base x₀)
      (MappingCone.ofTarget φ SphereWedge.base x₀ x₀)) :
    Ω^ M (SphereWedge (q + 1) Unit) SphereWedge.base :=
  ⟨(MappingCone.cellCollapse φ x₀ r).comp g.1, fun y hy =>
    congrArg (MappingCone.cellCollapse φ x₀ r) (g.2 y hy)⟩

end Canon

end
