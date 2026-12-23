import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Whittaker
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry.Laumon

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.Whittaker

/-- An object of the model over `X`: a degree `ofAdd d` and a trace function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by simp) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism (sheaf–function dictionary): `D(X)` is
degrees and trace functions, `⊗` adds degrees and multiplies functions, `f^*` precomposes,
`f_!` sums over the fibres. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by simp)))

/-- The Whittaker coefficient `h_d(1, 2) = 1 + 2 + ⋯ + 2^d = 2^{d+1} - 1`: the trace of
Frobenius on `W^d_E` for an unramified rank-2 `E` with Frobenius eigenvalues `1, 2`. -/
def whitCoeff (d : ℕ) : ℚ := 2 ^ (d + 1) - 1

/-- The component `ι_d : Q̃^d = * → Q = ℕ`, `* ↦ d`. -/
def compIncl (d : ℕ) : PUnit ⟶ ℕ := ↾fun _ => d

/-- `W^d_E` on `Q̃^d = *`: degree `0`, trace `h_d(1, 2)`. -/
def whitComp (d : ℕ) : model.D PUnit := (⟨(1, fun _ => whitCoeff d)⟩ : Discrete _)

/-- FGV's `W_E` on `Q = ⊔_d Q̃^d` (`Q̃^d = {d} ⊂ ℕ`) in the function-level model: the trace
function `d ↦ 2^{d+1} - 1` in degree `0`, whose restriction to each `Q̃^d` is `W^d_E`. -/
def whittakerSheafModel : WhittakerSheaf model compIncl whitComp where
  obj := (⟨(1, whitCoeff)⟩ : Discrete _)
  restrictIso _ := Iso.refl _

/-- The model is not constant: `W_E` has trace `1` on `Q̃^0` and `3` on `Q̃^1`. -/
theorem whittakerSheafModel_trace :
    whittakerSheafModel.obj.as.2 0 = 1 ∧ whittakerSheafModel.obj.as.2 1 = 3 := by
  constructor <;> norm_num [whittakerSheafModel, whitCoeff]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Vanishing.Whittaker
