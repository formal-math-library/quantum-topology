import Canon.Lemmas.PlanarAlgebra.AnnularOps
import Canon.Lemmas.PlanarAlgebra.ChargePresentation
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Published.PlanarAlgebra.TangleValue
import Mathlib

/-!
# Tests for the value of a tangle labelled by elements

* The box labelled `x` has the value `x`, tangles on the labels of the presentation keep their
  value, and the two properties leave only one presentation on the elements. So the values followed
  by an automorphism that moves an element are not the values.
* Homomorphisms of planar algebras carry values to values.
* A box may carry the value of a tangle in place of this tangle, and the value is linear in each
  label; a further string gives the included element, and two boxes side by side in a stack give
  the product.
* In the planar algebra of scalars with a loop of value `c`, closing a box labelled `x` gives
  `c * x`.
-/

namespace Published.PlanarAlgebra

namespace TangleValueSanity

open PlanarAlgebraB

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)} (Φ : Presentation K L P incl)

/-- **Nothing depends on a choice.** The value is that of every presentation on the elements which
defines the same planar algebra structure. -/
theorem tangleValue_eq {Ψ : Presentation K P P incl}
    (hΨ : Φ.IsPlanarHom Ψ fun _ => LinearMap.id) (k : ℕ) (T : TangleB P false k k) :
    tangleValue Φ k T = Ψ.toFun k (MonoidAlgebra.of K _ T) := by
  change (existsUnique_extension Φ).choose.toFun k (MonoidAlgebra.of K _ T) = _
  rw [(existsUnique_extension Φ).choose_eq_iff.2 ⟨hΨ.1, hΨ⟩]

/-- **The box labelled `x` has the value `x`.** -/
theorem tangleValue_box (k : ℕ) (x : P k) : tangleValue Φ k (TangleB.box x) = x :=
  (existsUnique_extension Φ).choose_spec.1.1 k x

/-- **Tangles on the labels of the presentation keep their value** when each label is replaced by
the value of its box. -/
theorem tangleValue_relabel (k : ℕ) (T : TangleB L false k k) :
    tangleValue Φ k (TangleB.relabel
      (fun j l => Φ.toFun j (MonoidAlgebra.of K _ (TangleB.box l))) T) =
      Φ.toFun k (MonoidAlgebra.of K _ T) :=
  ((existsUnique_extension Φ).choose_spec.1.2.2 k T).symm

/-- **The values are not twisted by automorphisms.** Automorphisms `σ k` of the levels that move an
element `x` take the values to something else, also if they respect the planar algebra structure:
the box labelled `x` has the value `x` and not `σ k x`. -/
theorem comp_tangleValue_ne (σ : ∀ k, P k ≃ₐ[K] P k) {k : ℕ} {x : P k} (hx : σ k x ≠ x) :
    (σ k : P k →* P k).comp (tangleValue Φ k) ≠ tangleValue Φ k := fun h =>
  hx (by simpa [tangleValue_box] using DFunLike.congr_fun h (TangleB.box x))

/-- A presentation on the elements in which every box has its label as value gives the value of
every tangle labelled by elements. -/
theorem tangleValue_self {Ψ : Presentation K P P incl}
    (hΨ : ∀ (k : ℕ) (x : P k), Ψ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) = x) (k : ℕ)
    (T : TangleB P false k k) : tangleValue Ψ k T = Ψ.toFun k (MonoidAlgebra.of K _ T) := by
  refine tangleValue_eq Ψ ⟨hΨ, fun k T => ?_⟩ k T
  simp only [LinearMap.id_apply, hΨ]
  rw [TangleB.relabel_id]

/-- **Homomorphisms of planar algebras carry values to values** (Proposition 1.20): the image of the
value of a tangle is the value of the tangle whose boxes carry the images of the elements. -/
theorem map_tangleValue {P' : ℕ → Type*} [∀ k, Ring (P' k)] [∀ k, Algebra K (P' k)]
    {incl' : ∀ k, P' k →ₐ[K] P' (k + 1)} {Φ' : Presentation K P' P' incl'}
    {Γ : ∀ k, P k →ₗ[K] P' k} (hΓ : Φ.IsPlanarHom Φ' Γ) (k : ℕ) (T : TangleB P false k k) :
    Γ k (tangleValue Φ k T) = tangleValue Φ' k (TangleB.relabel (fun j x => Γ j x) T) := by
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  obtain ⟨Ψ, ⟨-, hΨ⟩, -⟩ := existsUnique_extension Φ
  have h := Φ.wordValue_map_eq_expand hΓ.1 hΓ.2 w (u := []) rfl hw
  have h' := Φ.wordValue_map_eq_expand hΨ.1 hΨ.2 w (u := []) rfl hw
  have hid : (Slice.relabel fun j (x : P j) => (LinearMap.id : P j →ₗ[K] P j) x) = id :=
    funext Slice.relabel_id
  rw [List.map_nil, List.nil_append, hid, List.map_id, Ψ.wordValue_of_valid hw] at h'
  rw [List.map_nil, List.nil_append, Φ'.wordValue_of_valid ((valid_map_relabel _).2 hw)] at h
  rw [tangleValue_eq Φ hΨ, h', LinearMap.id_apply, ← h, tangleValue_self hΓ.1]
  rfl

/-- The linear extension of the value to combinations of tangles is the presenting map of the
presentation on the elements. -/
theorem lift_tangleValue {Ψ : Presentation K P P incl}
    (hΨ : Φ.IsPlanarHom Ψ fun _ => LinearMap.id) (k : ℕ) :
    MonoidAlgebra.lift K (P k) (TangleB P false k k) (tangleValue Φ k) = Ψ.toFun k := by
  refine AlgHom.ext fun y => ?_
  induction y using MonoidAlgebra.induction_on with
  | of T => rw [MonoidAlgebra.lift_of, tangleValue_eq Φ hΨ]
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | smul c y hy => rw [map_smul, map_smul, hy]

/-- **A combination of tangles may be replaced by the box of its value.** If a combination `y` of
tangles labelled by elements has the value `x`, then a box that carries `x` may be put into any
tangle in the place of `y`, without changing the value. -/
theorem lift_tangleValue_act {j k : ℕ} (A : AnnularTangle P j k) (x : P j)
    (y : MonoidAlgebra K (TangleB P false j j))
    (hy : MonoidAlgebra.lift K (P j) (TangleB P false j j) (tangleValue Φ j) y = x) :
    MonoidAlgebra.lift K (P k) (TangleB P false k k) (tangleValue Φ k)
        (MonoidAlgebra.mapDomain A.act y) = tangleValue Φ k (A.act (TangleB.box x)) := by
  obtain ⟨Ψ, ⟨-, hΨ⟩, -⟩ := existsUnique_extension Φ
  rw [lift_tangleValue Φ hΨ] at hy ⊢
  have h0 : Ψ.toFun j (y - MonoidAlgebra.of K _ (TangleB.box x)) = 0 := by
    rw [map_sub, hy, hΨ.1, sub_self]
  have h1 : Ψ.toFun k (MonoidAlgebra.mapDomainLinearMap K K A.act
      (y - MonoidAlgebra.of K _ (TangleB.box x))) = 0 := Ψ.annular j k A _ h0
  rw [map_sub, map_sub, sub_eq_zero] at h1
  rw [tangleValue_eq Φ hΨ]
  refine h1.trans (congrArg (Ψ.toFun k) ?_)
  exact MonoidAlgebra.mapDomain_single

/-- **The value is linear in each label.** -/
theorem tangleValue_act_box_add {j k : ℕ} (A : AnnularTangle P j k) (x y : P j) (a b : K) :
    tangleValue Φ k (A.act (TangleB.box (a • x + b • y))) =
      a • tangleValue Φ k (A.act (TangleB.box x)) + b • tangleValue Φ k (A.act (TangleB.box y)) := by
  have h := lift_tangleValue_act Φ A (a • x + b • y)
    (a • MonoidAlgebra.of K _ (TangleB.box x) + b • MonoidAlgebra.of K _ (TangleB.box y)) (by
      rw [map_add, map_smul, map_smul, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of,
        tangleValue_box, tangleValue_box])
  rw [← h, MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_smul, MonoidAlgebra.mapDomain_smul,
    MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
    MonoidAlgebra.mapDomain_single, map_add, map_smul, map_smul, MonoidAlgebra.lift_single,
    MonoidAlgebra.lift_single, one_smul, one_smul]

/-- A further straight string on the right gives the included element. -/
theorem tangleValue_addStrand (k : ℕ) (T : TangleB P false k k) :
    tangleValue Φ (k + 1) T.addStrand = incl k (tangleValue Φ k T) :=
  (existsUnique_extension Φ).choose.map_addStrand k T

/-- Two boxes, one above the other, give the product of their labels. -/
theorem tangleValue_box_mul_box (k : ℕ) (x y : P k) :
    tangleValue Φ k (TangleB.box x * TangleB.box y) = x * y := by
  rw [map_mul, tangleValue_box, tangleValue_box]

/-- In the planar algebra with the scalars as all its levels the box labelled `x` has the value
`x`, although every label of the given presentation has the value `1`. -/
theorem tangleValue_ofCharge_box {L : ℕ → Type} (c : ℂˣ) (x : ℂ) :
    tangleValue (Presentation.ofCharge L c) 1 (TangleB.box (L := fun _ => ℂ) x) = x :=
  tangleValue_box (Presentation.ofCharge L c) 1 x

/-- **An example.** In the planar algebra with the scalars as all its levels, in which a closed
loop has the value `c`, the closure of the box labelled `x` has the value `c * x`. -/
theorem tangleValue_ofCharge_closeRight_box {L : ℕ → Type} (c : ℂˣ) (x : ℂ) :
    tangleValue (Presentation.ofCharge L c) 0
      (TangleB.closeRight (TangleB.box (L := fun _ => ℂ) (k := 1) x)) = c * x := by
  obtain ⟨A, hA⟩ := AnnularTangle.exists_act_eq_closeRight (L := fun _ : ℕ => ℂ) 0
  have h1 := lift_tangleValue_act (Presentation.ofCharge L c) A x
    (x • MonoidAlgebra.of ℂ _ (1 : TangleB (fun _ : ℕ => ℂ) false 1 1)) (by
      rw [map_smul, MonoidAlgebra.lift_of, map_one, smul_eq_mul, mul_one])
  rw [hA, MonoidAlgebra.mapDomain_smul, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single,
    map_smul, MonoidAlgebra.lift_single, one_smul, hA] at h1
  have h2 := tangleValue_relabel (Presentation.ofCharge L c) 0
    (TangleB.closeRight (1 : TangleB L false 1 1))
  rw [TangleB.relabel_closeRight, TangleB.relabel_one, Presentation.ofCharge_toFun, chargeFun_of,
    TangleB.charge_closeRight, TangleB.charge_one] at h2
  rw [← h1, h2, smul_eq_mul, mul_comm]
  simp

end TangleValueSanity

end Published.PlanarAlgebra
