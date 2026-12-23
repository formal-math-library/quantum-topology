/-
The ghost vacua of a pointed curve, the frame which a Lagrangian subgroup gives them, and the
connection along motions of the curve.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections.GhostModes
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.FormExpansion

/-!
# Ghost vacua

The ghost vacua of a pointed curve, also called its abelian vacua, are the linear forms on the Fock
space of the ghosts of central charge `-2` at its points which the functions and the one-forms
holomorphic off the points kill.  They form a line, and these lines a bundle over the pointed
curves, with a connection for which a motion with expansions `ℓ` moves the forms by `-T[ℓ]`.  The
wedge of the holomorphic one-forms with unit periods on a Lagrangian subgroup gives a frame.

## Main definitions

* `FurtherNotions.Ghost.vacua`: the ghost vacua of a pointed curve.
* `FurtherNotions.Ghost.IsPreferredFrame`: the ghost vacuum which a Lagrangian subgroup fixes.
* `FurtherNotions.Ghost.IsConnectionForm`: the connection form in a frame.
-/

noncomputable section

open AlgebraicTopology BordismB FarTopology.ConformalBlocks

namespace FurtherNotions.Ghost

variable {S : MarkedSurface} {m : ℕ}

/-- The **space of ghost vacua** of a pointed curve: the linear forms on the Fock space of the
ghosts at its points which vanish on the image of every function, and on that of every one-form,
holomorphic off the points and meromorphic at them.

See more: standard notion (Andersen and Ueno, Abelian conformal field theory and determinant bundles, abelian vacua)
Convention: the functions and one-forms act through their expansions in the coordinates at the points; by the residue theorem and duality it is the same to ask that the correlators of `b` and `c` be global. -/
def vacua (c : PointedCurve S m) : Submodule ℂ (Module.Dual ℂ (Fock (PointIndex S m))) where
  carrier := {e | (∀ f ∈ c.insertion.expansions, ∀ v, e (functionMode f v) = 0) ∧
    ∀ (η : CovectorField S.surface.carrier) (w : PointIndex S m → LaurentSeries ℂ),
      (letI := c.complexStructure.chartedSpace
       IsHolomorphicFormOn η (Set.range c.point)ᶜ) →
      (∀ i, IsFormExpansion η (c.insertion.coord i) (w i)) → ∀ v, e (formMode w v) = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  add_mem' {e e'} h h' :=
    ⟨fun f hf v => by rw [LinearMap.add_apply, h.1 f hf, h'.1 f hf, add_zero],
      fun η w hη hw v => by rw [LinearMap.add_apply, h.2 η w hη hw, h'.2 η w hη hw, add_zero]⟩
  smul_mem' a e h :=
    ⟨fun f hf v => by rw [LinearMap.smul_apply, h.1 f hf, smul_zero],
      fun η w hη hw v => by rw [LinearMap.smul_apply, h.2 η w hη hw, smul_zero]⟩

/-- The one-forms `ω` of the pointed curve are holomorphic with **unit periods** on `L`: for some
basis of `L` and loops dual to it the periods of the forms are the unit matrix. -/
def HasUnitPeriods (c : PointedCurve S m)
    (L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)) {g : ℕ}
    (ω : Fin g → CovectorField S.surface.carrier) : Prop :=
  letI := c.complexStructure.chartedSpace
  (∀ j, ω j ∈ holomorphicForms S.surface.carrier) ∧
    ∃ (a : Fin g → singularCohomologyB ℤ S.surface.carrier ℤ 1)
      (γ : Fin g → ℝ → S.surface.carrier),
      LinearIndependent ℤ a ∧ Submodule.span ℤ (Set.range a) = L ∧
        (∀ i, IsDualLoop S.surface (a i) (γ i)) ∧
          ∀ i j, pathIntegral (ω j) (γ i) = if i = j then 1 else 0

/-- The **preferred frame** of the ghost vacua of a pointed curve for the Lagrangian subgroup `L`:
the ghost vacuum `e` which corresponds to the wedge of the holomorphic one-forms `ω₁, …, ω_g` with
unit periods on `L`.  That is, for all tuples `f₁, …, f_g` of series at the points,
`e (b[f₁] ⋯ b[f_g] c₀ ⋯ c₀ |0⟩)` is the determinant of the sums of the residues of `fᵢ ωⱼ`; here the
modes `c₀` are taken at one point of each component.

See more: standard notion (Andersen and Ueno, Abelian conformal field theory and determinant bundles, preferred sections)
Convention: `L` is meant Lagrangian; then there is such a vacuum, and exactly one up to the sign which the order of the basis of `L` and of the components leaves open. -/
def IsPreferredFrame (c : PointedCurve S m)
    (L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1))
    (e : Module.Dual ℂ (Fock (PointIndex S m))) : Prop :=
  e ∈ vacua c ∧ ∃ (g h : ℕ) (ω : Fin g → CovectorField S.surface.carrier)
    (w : Fin g → PointIndex S m → LaurentSeries ℂ) (q : Fin h → PointIndex S m),
    HasUnitPeriods c L ω ∧ (∀ j i, IsFormExpansion (ω j) (c.insertion.coord i) (w j i)) ∧
      (∀ x, ∃! k, c.point (q k) ∈ connectedComponent x) ∧
        ∀ f : Fin g → PointIndex S m → LaurentSeries ℂ,
          e ((List.ofFn fun i => functionMode (f i)).prod
            ((List.ofFn fun k => cMode (q k) 0).prod (vacuum _))) =
              Matrix.det fun i j => ∑ k, (f i k * w j k).coeff (-1)

/-- In the frame `e` of the ghost vacua along a path of pointed curves, `θ` is the value of the
**connection form** at time `t` on a motion with expansions `ℓ`: the derivative of `e`, for fixed
vectors, is `-e ∘ T[ℓ] + θ e`. -/
def IsConnectionForm (e : ℝ → Module.Dual ℂ (Fock (PointIndex S m))) (t : ℝ)
    (ℓ : PointIndex S m → LaurentSeries ℂ) (θ : ℂ) : Prop :=
  ∀ v, HasDerivAt (fun τ => e τ v) (e t (-energyMomentum ℓ v) + θ * e t v) t

end FurtherNotions.Ghost
