import Canon.Lemmas.RepresentationTheory.Categorification.SegmentModel
import Canon.Lemmas.RepresentationTheory.Categorification.SubsetModel
import Canon.Lemmas.RootSystem.SlTwoMatrixDatum
import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Data
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Tests for the data of a 2-representation

Consequences of the shape of the data, for every root datum and every bicategory with the
universes of `Cat`: composites of the `E_s` raise the weight by any sum of simple roots and
composites of the `F_s` lower it; a 1-arrow raising the weight by `α_s` is a left adjoint;
`F_s` is the right adjoint of `E_s`, so it is determined by `E_s` up to isomorphism; the
powers of the dot `x_s` multiply and dots on two strands commute; there is a 2-arrow from
`E_s E_t` to `E_t E_s`, and an invertible `τ_{st}` identifies the two.

Two models for `sl₂`, whose weights are the integers and whose simple root is `2`.

* `segData`, in `Cat`: the ordered set `ℕ` at the weights `λ ≥ 0` and a point at the weights
  `λ < 0`; `E` is the inclusion and `F` the truncation.  Here `F` is not left adjoint to `E`
  (`isEmpty_adjunction_f_e_segData`).  The mirrored family of ordered sets, `ℕ` at the weights
  `λ ≤ 0` and a point at the weights `λ > 0`, carries action data (`segDownAction`) and no
  generating data at all (`not_exists_generatingData_obj_eq_segDown`), because no functor from
  `ℕ` to a point is a left adjoint.  The family with a one-object category at the weights
  `λ ≤ 0` and the empty category at the weights `λ > 0` carries no action data
  (`not_exists_actionData_obj_eq_discrete`).
* `subsetData`, linear over `ℚ`: the families of vector spaces on the subsets of a two-element
  set, with one, two and one subsets in the weights `-2`, `0` and `2`.  Its dot and its crossing
  are not zero, and they satisfy the relations of the nil Hecke algebra: the crossing squares to
  zero, and the dot moves through the crossing up to the identity, with either sign.
-/

namespace TwoKacMoody

namespace DataSanity

open CategoryTheory Bicategory

section Consequences

universe u

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  {D : C.RootDatum X Y} {B : Type (u + 1)} [Bicategory.{u, u} B]

/-- Composites of the `E_s` along a list of indices raise the weight by the sum of their simple
roots, and composites of the `F_s` lower it by the same sum. -/
theorem nonempty_hom_add_sum (V : ActionData D B) (l : List I) (μ : X) :
    Nonempty (V.obj μ ⟶ V.obj (μ + (l.map D.simpleRoot).sum)) ∧
      Nonempty (V.obj (μ + (l.map D.simpleRoot).sum) ⟶ V.obj μ) := by
  induction l generalizing μ with
  | nil => exact ⟨⟨eqToHom (by simp)⟩, ⟨eqToHom (by simp)⟩⟩
  | cons s l ih =>
    obtain ⟨⟨p⟩, ⟨q⟩⟩ := ih (μ + D.simpleRoot s)
    have h : μ + D.simpleRoot s + (l.map D.simpleRoot).sum =
        μ + ((s :: l).map D.simpleRoot).sum := by
      rw [List.map_cons, List.sum_cons, add_assoc]
    exact ⟨⟨V.e s rfl ≫ p ≫ eqToHom (congrArg V.obj h)⟩,
      ⟨eqToHom (congrArg V.obj h.symm) ≫ q ≫ V.f s rfl⟩⟩

/-- In generating data some 1-arrow raising the weight by `α_s` is a left adjoint. -/
theorem exists_adjunction_raising (V : GeneratingData D B) (s : I) (μ : X) :
    ∃ (l : V.obj μ ⟶ V.obj (μ + D.simpleRoot s)) (r : V.obj (μ + D.simpleRoot s) ⟶ V.obj μ),
      Nonempty (Bicategory.Adjunction l r) :=
  ⟨V.e s rfl, V.f s rfl, ⟨V.adj s rfl⟩⟩

/-- `F_s` is determined by `E_s`: every right adjoint of `E_s` is isomorphic to `F_s`. -/
theorem nonempty_iso_f_of_adjunction (V : GeneratingData D B) (s : I) {μ ν : X}
    (h : μ + D.simpleRoot s = ν) {g : V.obj ν ⟶ V.obj μ}
    (adj : Bicategory.Adjunction (V.e s h) g) : Nonempty (V.f s h ≅ g) :=
  ⟨conjugateIsoEquiv (V.adj s h) adj (Iso.refl _)⟩

/-- The powers of the dot on `E_s` multiply. -/
theorem x_pow_comp_x_pow (V : GeneratingData D B) (s : I) {μ ν : X}
    (h : μ + D.simpleRoot s = ν) (m n : ℕ) :
    (· ≫ V.x s h)^[m] (𝟙 (V.e s h)) ≫ (· ≫ V.x s h)^[n] (𝟙 (V.e s h)) =
      (· ≫ V.x s h)^[m + n] (𝟙 (V.e s h)) := by
  induction n with
  | zero => exact Category.comp_id _
  | succ n ih =>
    rw [← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      Category.assoc]

/-- Dots on the two strands of `E_s E_t` commute. -/
theorem x_whisker_exchange (V : GeneratingData D B) (s t : I) {μ ν ρ : X}
    (h₁ : μ + D.simpleRoot t = ν) (h₂ : ν + D.simpleRoot s = ρ) :
    (V.x t h₁ ▷ V.e s h₂) ≫ (V.e t h₁ ◁ V.x s h₂) =
      (V.e t h₁ ◁ V.x s h₂) ≫ (V.x t h₁ ▷ V.e s h₂) :=
  (whisker_exchange _ _).symm

/-- In generating data there is a 2-arrow from `E_s E_t` to `E_t E_s`. -/
theorem nonempty_hom_e_comp_e (V : GeneratingData D B) (s t : I) {μ ν₁ ν₂ ρ : X}
    (h₁ : μ + D.simpleRoot t = ν₁) (h₂ : ν₁ + D.simpleRoot s = ρ)
    (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot t = ρ) :
    Nonempty (V.e t h₁ ≫ V.e s h₂ ⟶ V.e s h₃ ≫ V.e t h₄) :=
  ⟨V.tau s t h₁ h₂ h₃ h₄⟩

/-- An invertible crossing `τ_{st}` identifies `E_s E_t` with `E_t E_s`. -/
theorem nonempty_iso_of_isIso_tau (V : GeneratingData D B) (s t : I) {μ ν₁ ν₂ ρ : X}
    (h₁ : μ + D.simpleRoot t = ν₁) (h₂ : ν₁ + D.simpleRoot s = ρ)
    (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot t = ρ)
    [IsIso (V.tau s t h₁ h₂ h₃ h₄)] :
    Nonempty (V.e t h₁ ≫ V.e s h₂ ≅ V.e s h₃ ≫ V.e t h₄) :=
  ⟨asIso (V.tau s t h₁ h₂ h₃ h₄)⟩

end Consequences

section Segments

open SegmentModel Matrix.RootDatum

/-- For `sl₂`: the ordered set `ℕ` at the weights `λ ≥ 0` and a point at the weights `λ < 0`,
with the inclusions for `E` and the truncations for `F`. -/
def segAction : ActionData slTwo Cat.{0, 0} where
  obj μ := segCat (0 ≤ μ)
  e _ {μ ν} h := inclHom (P := 0 ≤ μ) (Q := 0 ≤ ν) fun hμ => h ▸ add_nonneg hμ zero_le_two
  f _ {μ ν} h := truncHom (P := 0 ≤ μ) (Q := 0 ≤ ν) fun hμ => h ▸ add_nonneg hμ zero_le_two

/-- The action data `segAction` with the only 2-arrows there are for `x` and `τ`, and the
adjunction between the inclusion and the truncation. -/
def segData : GeneratingData slTwo Cat.{0, 0} where
  toActionData := segAction
  x _ {_ _} _ := 𝟙 _
  tau _ _ {_ _ _ _} _ _ _ _ := twoArrowOfLE fun _ => le_rfl
  adj _ {_ _} _ := adjInclTrunc _

/-- In `segData` the adjunction cannot be turned around: from weight `-2` to weight `0` the
truncation `F` of `ℕ` to a point is not left adjoint to the inclusion `E`. -/
theorem isEmpty_adjunction_f_e_segData (h : (-2 : ℤ) + slTwo.simpleRoot 0 = 0) :
    IsEmpty (Bicategory.Adjunction (segData.f 0 h) (segData.e 0 h)) :=
  isEmpty_adjunction (Q := 0 ≤ (0 : ℤ)) (P := 0 ≤ (-2 : ℤ)) le_rfl (by decide) _ _

/-- For `sl₂`: the ordered set `ℕ` at the weights `λ ≤ 0` and a point at the weights `λ > 0`,
with the truncations for `E` and the inclusions for `F`. -/
def segDownAction : ActionData slTwo Cat.{0, 0} where
  obj μ := segCat (μ ≤ 0)
  e _ {μ ν} h := truncHom (P := ν ≤ 0) (Q := μ ≤ 0) fun hν =>
    le_trans (h ▸ le_add_of_nonneg_right zero_le_two) hν
  f _ {μ ν} h := inclHom (P := ν ≤ 0) (Q := μ ≤ 0) fun hν =>
    le_trans (h ▸ le_add_of_nonneg_right zero_le_two) hν

/-- The objects of `segDownAction` carry no generating data: a 1-arrow from `ℕ` in weight `0`
to the point in weight `2` is never a left adjoint. -/
theorem not_exists_generatingData_obj_eq_segDown :
    ¬ ∃ V : GeneratingData slTwo Cat.{0, 0}, V.obj = segDownAction.obj := by
  rintro ⟨⟨⟨obj, e, f⟩, x, tau, adj⟩, hV⟩
  change obj = fun μ => segCat (μ ≤ 0) at hV
  subst hV
  exact (isEmpty_adjunction (Q := (0 : ℤ) ≤ 0) (P := (0 : ℤ) + slTwo.simpleRoot 0 ≤ 0) le_rfl
    (by decide) _ _).false (adj 0 rfl)

/-- No action data of `sl₂` in `Cat` have a one-object category at the weights `λ ≤ 0` and the
empty category at the weights `λ > 0`: there is no functor for `E` from weight `0` to weight
`2`. -/
theorem not_exists_actionData_obj_eq_discrete :
    ¬ ∃ V : ActionData slTwo Cat.{0, 0},
      V.obj = fun μ => Cat.of (Discrete (PLift (μ ≤ 0))) := by
  rintro ⟨⟨obj, e, f⟩, hV⟩
  change obj = _ at hV
  subst hV
  exact absurd ((e 0 (rfl : (0 : ℤ) + slTwo.simpleRoot 0 = _)).toFunctor.obj ⟨⟨le_rfl⟩⟩).as.down
    (by decide)

end Segments

section Subsets

open SubsetModel Matrix.RootDatum

/-- Data for `sl₂` on the families of rational vector spaces indexed by the subsets of a
two-element set, a subset with `i` elements having weight `2 i - 2`.  `E` and `F` send a
family to the constant family on the subsets of the next weight whose value is the sum of all
its members; the dot multiplies the member at `p` over `q` by `1` when the first element is
added from `p` to `q` and by `0` when the second is; the crossing is a divided difference;
the unit of the adjunction is the diagonal and the counit is the sum. -/
noncomputable def subsetData : GeneratingData slTwo (FamB ℚ) where
  obj l := ob ℚ l
  e _ {μ ν} _ := spreadHom μ ν
  f _ {μ ν} _ := spreadHom ν μ
  x _ {μ ν} _ := dotK μ ν
  tau _ _ {μ ν₁ ν₂ ρ} _ _ _ _ := crossK μ ν₁ ν₂ ρ
  adj _ {μ ν} _ := adjK μ ν

/-- The dot of `subsetData` on `E` from weight `0` to weight `2` is not zero. -/
theorem x_subsetData_ne_zero :
    subsetData.x 0 (rfl : (0 : ℤ) + slTwo.simpleRoot 0 = 2) ≠ 0 :=
  scale_ne_zero (a := 0) (b := 2) ⟨(false, true), by decide⟩ ⟨(true, true), by decide⟩
    (by simp [chi])

/-- The crossing of `subsetData` on `E E` from weight `-2` to weight `2` is not zero. -/
theorem tau_subsetData_ne_zero :
    subsetData.tau 0 0 (μ := -2) (ν₁ := 0) (ν₂ := 0) (ρ := 2) rfl rfl rfl rfl ≠ 0 :=
  show crossK (k := ℚ) (-2) 0 0 2 ≠ 0 from
    kern_ne_zero (a := -2) (b := 0) (b' := 0) (c := 2) ⟨(true, true), by decide⟩
      ⟨(true, false), by decide⟩ ⟨(false, true), by decide⟩ ⟨(false, false), by decide⟩
      (by simp [chi])

/-- In `subsetData` the crossing squares to zero. -/
theorem tau_comp_tau_subsetData {μ ν ρ : ℤ} (h₁ : μ + slTwo.simpleRoot 0 = ν)
    (h₂ : ν + slTwo.simpleRoot 0 = ρ) :
    subsetData.tau 0 0 h₁ h₂ h₁ h₂ ≫ subsetData.tau 0 0 h₁ h₂ h₁ h₂ = 0 :=
  crossK_comp_crossK h₁ h₂

/-- In `subsetData` the dot on the second strand moves through the crossing to the first strand
up to the identity: the relation `τ x₁ - x₂ τ = 1` of the nil Hecke algebra. -/
theorem dot_left_subsetData {μ ν ρ : ℤ} (h₁ : μ + slTwo.simpleRoot 0 = ν)
    (h₂ : ν + slTwo.simpleRoot 0 = ρ) :
    (subsetData.e 0 h₁ ◁ subsetData.x 0 h₂) ≫ subsetData.tau 0 0 h₁ h₂ h₁ h₂ -
      subsetData.tau 0 0 h₁ h₂ h₁ h₂ ≫ (subsetData.x 0 h₁ ▷ subsetData.e 0 h₂) = 𝟙 _ :=
  dotK_crossK_left h₁ h₂

/-- In `subsetData` the dot on the first strand moves through the crossing to the second strand
up to minus the identity. -/
theorem dot_right_subsetData {μ ν ρ : ℤ} (h₁ : μ + slTwo.simpleRoot 0 = ν)
    (h₂ : ν + slTwo.simpleRoot 0 = ρ) :
    (subsetData.x 0 h₁ ▷ subsetData.e 0 h₂) ≫ subsetData.tau 0 0 h₁ h₂ h₁ h₂ -
      subsetData.tau 0 0 h₁ h₂ h₁ h₂ ≫ (subsetData.e 0 h₁ ◁ subsetData.x 0 h₂) = -𝟙 _ :=
  dotK_crossK_right h₁ h₂

end Subsets

end DataSanity

end TwoKacMoody
