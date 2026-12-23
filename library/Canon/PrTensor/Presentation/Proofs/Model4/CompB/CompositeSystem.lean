import Canon.PrTensor.Presentation.Proofs.Model.CollageTriangle
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeCompat
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.BalancedCrossing

/-!
# Central systems on the collage of a composite

A law of a central system mentions at most three points, and at most two unless it says how a
composite is crossed. So on the collage of a balanced functor a central system is given by systems
at the three points and crossings over the three edges, each of which makes a system on its edge,
as soon as the balanced functor carries the crossings over the first two to that over the third.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem.pointFunctor`: the functor of a system on a point.
* `BraidedDualizability.BrTensModel.IsEdgeCrossing`: crossings that make a system on an edge.
* `BraidedDualizability.BrTensModel.CentralSystem.composite`: the system on the collage of a
  balanced functor.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {V : Type (u + 1)} [Category.{u} V] [MonoidalCategory V]
  [Preadditive V] [Linear k V] {br : ∀ a a' : V, a ⊗ a' ≅ a' ⊗ a}
  {A B C M N R : PrCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj] [IsCocontinuousBimodule A.Obj B.Obj M.Obj]
  [MonoidalLeftAction B.Obj N.Obj] [MonoidalRightAction C.Obj N.Obj]
  [BimoduleCategory k B.Obj C.Obj N.Obj] [IsCocontinuousBimodule B.Obj C.Obj N.Obj]
  [MonoidalLeftAction A.Obj R.Obj] [MonoidalRightAction C.Obj R.Obj]
  [BimoduleCategory k A.Obj C.Obj R.Obj] [IsCocontinuousBimodule A.Obj C.Obj R.Obj]
  (S₀ : CentralSystem (Collage.point A) V br) (S₁ : CentralSystem (Collage.point B) V br)
  (S₂ : CentralSystem (Collage.point C) V br)

/-- The functor of a central system on a point, to the category at that point. -/
abbrev CentralSystem.pointFunctor {P : PrCode k} [MonoidalCategory P.Obj]
    [MonoidalPreadditive P.Obj] [MonoidalLinear k P.Obj]
    [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
    [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
    (S : CentralSystem (Collage.point P) V br) : V ⥤ P.Obj :=
  S.obj 0

/-- A family of crossings over an edge is the one of a central system on it with the given
systems at the two ends. -/
def IsEdgeCrossing (c : ∀ (a : V) (X : M.Obj),
    S₀.pointFunctor.obj a ⊙ₗ X ≅ X ⊙ᵣ S₁.pointFunctor.obj a) : Prop :=
  ∃ (S : CentralSystem (Collage.edge A B M) V br) (_ : S.restrict sourcePoint = S₀)
    (_ : S.restrict targetPoint = S₁),
    HEq (fun a X ↦ S.cross (p := 0) (q := 1) (by decide) a X) c

variable (F : BimoduleBalancedFunctor k A.Obj B.Obj C.Obj M.Obj N.Obj R.Obj)
  (hF : IsCocontinuousBilinear k F.toFunctor)
  {cM : ∀ (a : V) (X : M.Obj),
    S₀.pointFunctor.obj a ⊙ₗ X ≅ X ⊙ᵣ S₁.pointFunctor.obj a}
  {cN : ∀ (a : V) (X : N.Obj),
    S₁.pointFunctor.obj a ⊙ₗ X ≅ X ⊙ᵣ S₂.pointFunctor.obj a}
  {cR : ∀ (a : V) (X : R.Obj),
    S₀.pointFunctor.obj a ⊙ₗ X ≅ X ⊙ᵣ S₂.pointFunctor.obj a}
  (hM : IsEdgeCrossing S₀ S₁ cM) (hN : IsEdgeCrossing S₁ S₂ cN)
  (hR : IsEdgeCrossing S₀ S₂ cR)
  (hcomp : ∀ a : V, BalancedCrossing F (fun X ↦ (cM a X).hom) (fun X ↦ (cN a X).hom)
    fun X ↦ (cR a X).hom)

/-- A property of monotone pairs of points of `[2]` holds if it holds for the six of them. -/
theorem forall_monotone_two {P : ∀ p q : Fin ((SimplexCategory.mk 2).len + 1), p ≤ q → Prop}
    (h₀₀ : ∀ g, P 0 0 g) (h₀₁ : ∀ g, P 0 1 g) (h₀₂ : ∀ g, P 0 2 g) (h₁₁ : ∀ g, P 1 1 g)
    (h₁₂ : ∀ g, P 1 2 g) (h₂₂ : ∀ g, P 2 2 g) :
    ∀ (p q : Fin ((SimplexCategory.mk 2).len + 1)) (g : p ≤ q), P p q g := by
  intro p q g
  fin_cases p <;> fin_cases q <;> first | exact absurd g (by decide) | apply_assumption

/-- The central system on the collage of a balanced functor with given systems at the points and
crossings over the edges. -/
def CentralSystem.composite :
    CentralSystem (Collage.composite A B C M N R F hF) V br where
  obj q := match q with
    | 0 => S₀.obj 0
    | 1 => S₁.obj 0
    | 2 => S₂.obj 0
  cocontinuous q := by
    fin_cases q
    exacts [S₀.cocontinuous 0, S₁.cocontinuous 0, S₂.cocontinuous 0]
  μ q := match q with
    | 0 => S₀.μ 0
    | 1 => S₁.μ 0
    | 2 => S₂.μ 0
  ε q := match q with
    | 0 => S₀.ε 0
    | 1 => S₁.ε 0
    | 2 => S₂.ε 0
  μ_naturality_left q := by
    fin_cases q
    exacts [S₀.μ_naturality_left 0, S₁.μ_naturality_left 0, S₂.μ_naturality_left 0]
  μ_naturality_right q := by
    fin_cases q
    exacts [S₀.μ_naturality_right 0, S₁.μ_naturality_right 0, S₂.μ_naturality_right 0]
  μ_assoc q := by
    fin_cases q
    exacts [S₀.μ_assoc 0, S₁.μ_assoc 0, S₂.μ_assoc 0]
  μ_lu q := by
    fin_cases q
    exacts [S₀.μ_lu 0, S₁.μ_lu 0, S₂.μ_lu 0]
  μ_ru q := by
    fin_cases q
    exacts [S₀.μ_ru 0, S₁.μ_ru 0, S₂.μ_ru 0]
  cross {p q} g := match p, q, g with
    | 0, 0, _ => S₀.cross (p := 0) (q := 0) le_rfl
    | 0, 1, _ => cM
    | 0, 2, _ => cR
    | 1, 0, g => absurd g (by decide)
    | 1, 1, _ => S₁.cross (p := 0) (q := 0) le_rfl
    | 1, 2, _ => cN
    | 2, 0, g => absurd g (by decide)
    | 2, 1, g => absurd g (by decide)
    | 2, 2, _ => S₂.cross (p := 0) (q := 0) le_rfl
  cross_naturality_left {p q} g := by
    induction p, q, g using forall_monotone_two
    · exact S₀.cross_naturality_left (p := 0) (q := 0) le_rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hM
      obtain rfl := eq_of_heq h
      exact S.cross_naturality_left (p := 0) (q := 1) _
    · obtain ⟨S, rfl, rfl, h⟩ := hR
      obtain rfl := eq_of_heq h
      exact S.cross_naturality_left (p := 0) (q := 1) _
    · exact S₁.cross_naturality_left (p := 0) (q := 0) le_rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hN
      obtain rfl := eq_of_heq h
      exact S.cross_naturality_left (p := 0) (q := 1) _
    · exact S₂.cross_naturality_left (p := 0) (q := 0) le_rfl
  cross_naturality_right {p q} g := by
    induction p, q, g using forall_monotone_two
    · exact S₀.cross_naturality_right (p := 0) (q := 0) le_rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hM
      obtain rfl := eq_of_heq h
      exact S.cross_naturality_right (p := 0) (q := 1) _
    · obtain ⟨S, rfl, rfl, h⟩ := hR
      obtain rfl := eq_of_heq h
      exact S.cross_naturality_right (p := 0) (q := 1) _
    · exact S₁.cross_naturality_right (p := 0) (q := 0) le_rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hN
      obtain rfl := eq_of_heq h
      exact S.cross_naturality_right (p := 0) (q := 1) _
    · exact S₂.cross_naturality_right (p := 0) (q := 0) le_rfl
  cross_comp {p q r} g g' := by
    induction p, q, r, g, g' using Collage.forall_monotone_three
    · exact S₀.cross_comp (p := 0) (q := 0) (r := 0) le_rfl le_rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hM
      obtain rfl := eq_of_heq h
      exact S.cross_comp (p := 0) (q := 0) (r := 1) le_rfl (by decide)
    · obtain ⟨S, rfl, rfl, h⟩ := hR
      obtain rfl := eq_of_heq h
      exact S.cross_comp (p := 0) (q := 0) (r := 1) le_rfl (by decide)
    · obtain ⟨S, rfl, rfl, h⟩ := hM
      obtain rfl := eq_of_heq h
      exact S.cross_comp (p := 0) (q := 1) (r := 1) (by decide) le_rfl
    · intro a (X : M.Obj) (Y : N.Obj)
      have h := hcomp a X Y
      refine ((Iso.eq_comp_inv _).2 h).trans ?_
      simp only [Category.assoc]
      rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hR
      obtain rfl := eq_of_heq h
      exact S.cross_comp (p := 0) (q := 1) (r := 1) (by decide) le_rfl
    · exact S₁.cross_comp (p := 0) (q := 0) (r := 0) le_rfl le_rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hN
      obtain rfl := eq_of_heq h
      exact S.cross_comp (p := 0) (q := 0) (r := 1) le_rfl (by decide)
    · obtain ⟨S, rfl, rfl, h⟩ := hN
      obtain rfl := eq_of_heq h
      exact S.cross_comp (p := 0) (q := 1) (r := 1) (by decide) le_rfl
    · exact S₂.cross_comp (p := 0) (q := 0) (r := 0) le_rfl le_rfl
  cross_tensor {p q} g := by
    induction p, q, g using forall_monotone_two
    · exact S₀.cross_tensor (p := 0) (q := 0) le_rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hM
      obtain rfl := eq_of_heq h
      exact S.cross_tensor (p := 0) (q := 1) _
    · obtain ⟨S, rfl, rfl, h⟩ := hR
      obtain rfl := eq_of_heq h
      exact S.cross_tensor (p := 0) (q := 1) _
    · exact S₁.cross_tensor (p := 0) (q := 0) le_rfl
    · obtain ⟨S, rfl, rfl, h⟩ := hN
      obtain rfl := eq_of_heq h
      exact S.cross_tensor (p := 0) (q := 1) _
    · exact S₂.cross_tensor (p := 0) (q := 0) le_rfl
  cross_braiding q := by
    fin_cases q
    exacts [S₀.cross_braiding 0, S₁.cross_braiding 0, S₂.cross_braiding 0]

end BraidedDualizability.BrTensModel

end
