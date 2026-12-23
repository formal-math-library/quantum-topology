/-
Modules over the twisted quantum double from the Drinfeld centre of twisted graded vector spaces.
-/
import Canon.Lemmas.Links.TwistedDouble.Exchange
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleRep

/-!
# Modules over the twisted quantum double from the centre of twisted graded vector spaces

The Drinfeld centre of `Vec_G^ω` is equivalent to the category of modules over the twisted quantum
double `D^ω(G)` of a finite group `G`. The module of an object `X` of the centre consists of the
linear functions on `X`, which are given by their values at the basis vectors of `X`: the group acts
by the half-braiding of `X` with the lines of all degrees.

* `Published.TwistedDouble.centerAction`: the action of `D^ω(G)` on the linear functions on `X`.
* `Published.TwistedDouble.centerModule`: this module.
* `Published.TwistedDouble.centerModuleFunctor`: the contravariant functor from the centre to
  modules.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ}

/-- The *action of the twisted quantum double* `D^ω(G)` on the linear functions on an object `X` of
the Drinfeld centre of `Vec_G^ω`. The half-braiding of `X` with the line `δ_x` of degree `x` sends
`v ⊗ δ_x` to `δ_x ⊗ v x`. The basis element `e (g, x)` of `D^ω(G)` sends a function `f` on `X` to
the function that is `v ↦ f (v x)` on the vectors of degree `g` and vanishes on those of other
degrees. Functions are columns of values at the basis vectors of `X`.

See more: naidu-nikshych-lagrangian-subcategories-braided p.2 -/
def centerAction (X : DrinfeldCenter (VecG k ω)) :
    TwistedQuantumDouble k G (onTriples ω) →ₗ[k] Module.End k ((space X).ι → k) :=
  (TwistedQuantumDouble.e (onTriples ω)).constr k fun a =>
    Matrix.mulVecLin (Matrix.of fun i j => if (space X).deg i = a.1 then exchange X a.2 i j else 0)

omit [Fintype G] in
/-- The action of a basis element. -/
theorem centerAction_e (X : DrinfeldCenter (VecG k ω)) (g x : G) (f : (space X).ι → k)
    (i : (space X).ι) : centerAction X (TwistedQuantumDouble.e (onTriples ω) (g, x)) f i =
      if (space X).deg i = g then ∑ j, exchange X x i j * f j else 0 := by
  rw [centerAction, Module.Basis.constr_basis, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply]
  split_ifs <;> simp

omit [Fintype G] in
/-- The action respects the product of `D^ω(G)`. -/
theorem centerAction_mul (X : DrinfeldCenter (VecG k ω))
    (s t : TwistedQuantumDouble k G (onTriples ω)) :
    centerAction X (TwistedQuantumDouble.mul (onTriples ω) s t) =
      centerAction X s * centerAction X t := by
  refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
    (TwistedQuantumDouble.mul (onTriples ω)).compr₂ (centerAction X) =
      (LinearMap.mul k (Module.End k ((space X).ι → k))).compl₁₂ (centerAction X)
        (centerAction X)) s) t
  refine (TwistedQuantumDouble.e _).ext fun p => (TwistedQuantumDouble.e _).ext fun q =>
    LinearMap.ext fun f => funext fun i => ?_
  obtain ⟨g, x⟩ := p
  obtain ⟨h, y⟩ := q
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    Module.End.mul_apply, TwistedQuantumDouble.mul, Module.Basis.constr_basis]
  rw [centerAction_e]
  simp only [centerAction_e]
  by_cases hi : (space X).deg i = g
  · have key : ∀ j, (space X).deg i * x = x * (space X).deg j →
        ((space X).deg j = h ↔ g = x * h * x⁻¹) := fun j hj => by
      rw [← hi, eq_mul_inv_iff_mul_eq, hj, mul_right_inj]
    rw [if_pos hi]
    by_cases hg : g = x * h * x⁻¹
    · rw [if_pos hg, map_smul, LinearMap.smul_apply, Pi.smul_apply, centerAction_e, if_pos hi,
        smul_eq_mul, Finset.mul_sum]
      have e : ∀ l, (TwistedQuantumDouble.theta (onTriples ω) g x y : k) *
          (exchange X (x * y) i l * f l) =
            ∑ j, exchange X x i j * (exchange X y j l * f l) := fun l => by
        rw [← mul_assoc, ← hi]
        refine (congrArg (· * f l) (theta_mul_exchange X x y i l)).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      simp only [e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : (space X).deg i * x = x * (space X).deg j
      · rw [if_pos ((key j hj).2 hg), Finset.mul_sum]
      · simp [exchange_eq_zero X hj]
    · rw [if_neg hg, map_zero, LinearMap.zero_apply, Pi.zero_apply]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      by_cases hj : (space X).deg i * x = x * (space X).deg j
      · rw [if_neg fun h' => hg ((key j hj).1 h'), mul_zero]
      · rw [exchange_eq_zero X hj, zero_mul]
  · rw [if_neg hi]
    split_ifs
    · rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, centerAction_e, if_neg hi, smul_zero]
    · rw [map_zero]; rfl

variable (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

omit [Fintype G] [DecidableEq G] in
include hω in
/-- The half-braiding with a line of degree `1` is trivial. -/
theorem exchange_one_eq_one (X : DrinfeldCenter (VecG k ω)) : exchange X 1 = 1 :=
  exchange_one X fun _ => TwistedQuantumDouble.theta_one_fst hω _ _

include hω in
/-- The unit of `D^ω(G)` acts as the identity. -/
theorem centerAction_unit (X : DrinfeldCenter (VecG k ω)) :
    centerAction X (TwistedQuantumDouble.unit (onTriples ω)) = 1 := by
  refine LinearMap.ext fun f => funext fun i => ?_
  rw [TwistedQuantumDouble.unit, map_sum, LinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single ((space X).deg i), centerAction_e, if_pos rfl, exchange_one_eq_one hω]
  · simp [Matrix.one_apply]
  · intro g _ hg
    rw [centerAction_e, if_neg (Ne.symm hg)]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The *module over the twisted quantum double* `D^ω(G)` of an object `X` of the Drinfeld centre of
`Vec_G^ω`: the space of linear functions on `X`, with the action given by the half-braiding.

See more: naidu-nikshych-lagrangian-subcategories-braided p.2 -/
def centerModule (X : DrinfeldCenter (VecG k ω)) :
    TwistedQuantumDouble.Rep (onTriples ω) hω where
  carrier := (space X).ι → k
  ρ := centerAction X
  map_mul := centerAction_mul X
  map_unit := centerAction_unit hω X

/-- The action of a basis element on the module of an object of the centre. -/
theorem centerModule_op (X : DrinfeldCenter (VecG k ω)) (g x : G) (f : (space X).ι → k)
    (i : (space X).ι) : (centerModule hω X).op g x f i =
      if (space X).deg i = g then Matrix.mulVec (exchange X x) f i else 0 :=
  centerAction_e X g x f i

/-- A morphism of the centre commutes with the actions on column vectors. -/
theorem mulVec_centerModule_op {X Y : DrinfeldCenter (VecG k ω)} (f : Y ⟶ X) (g x : G)
    (v : (space X).ι → k) :
    Matrix.mulVec (VecG.mat ((DrinfeldCenter.forget _).map f)) ((centerModule hω X).op g x v) =
      (centerModule hω Y).op g x
        (Matrix.mulVec (VecG.mat ((DrinfeldCenter.forget _).map f)) v) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (space Y).ι (space X).ι k,
      M = VecG.mat ((DrinfeldCenter.forget _).map f) := ⟨_, rfl⟩
  have h₀ : ∀ i j, (space Y).deg i ≠ (space X).deg j → M i j = 0 := fun i j h => by
    rw [hM]
    exact VecG.mat_eq_zero _ h
  have h := exchange_mul_mat f x
  rw [← hM] at h ⊢
  refine funext fun i => ?_
  rw [centerModule_op, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
  by_cases hi : (space Y).deg i = g
  · rw [if_pos hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (space Y).deg i = (space X).deg j
    · rw [centerModule_op, if_pos (hj.symm.trans hi)]
    · exact (mul_eq_zero_of_left (h₀ i j hj) _).trans (mul_eq_zero_of_left (h₀ i j hj) _).symm
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (space Y).deg i = (space X).deg j
    · rw [centerModule_op, if_neg fun e => hi (hj.trans e), mul_zero]
    · exact mul_eq_zero_of_left (h₀ i j hj) _

/-- The contravariant functor from the Drinfeld centre of `Vec_G^ω` to the modules over the twisted
quantum double `D^ω(G)`. It sends an object to the linear functions on it and a morphism to the
composition of functions with it. On dual objects it is the braided equivalence
`Published.TwistedDouble.centerRepFunctor`.

See more: naidu-nikshych-lagrangian-subcategories-braided p.2
Convention: the functor is contravariant, because an object is sent to the functions on it; applied to dual objects it gives the source's braided equivalence, for the formulas of `TwistedQuantumDouble.Rep`, by which the associator of modules carries `ω⁻¹`. -/
def centerModuleFunctor :
    (DrinfeldCenter (VecG k ω))ᵒᵖ ⥤ TwistedQuantumDouble.Rep (onTriples ω) hω where
  obj X := centerModule hω X.unop
  map {X Y} f := ⟨Matrix.mulVecLin (VecG.mat ((DrinfeldCenter.forget _).map f.unop)),
    TwistedQuantumDouble.RepObj.mem_intertwiners (X := centerModule hω X.unop)
      (Y := centerModule hω Y.unop) (mulVec_centerModule_op hω f.unop)⟩
  map_id _ := Subtype.ext (LinearMap.ext fun v => Matrix.one_mulVec v)
  map_comp _ _ := Subtype.ext (LinearMap.ext fun v => (Matrix.mulVec_mulVec v _ _).symm)

end Published.TwistedDouble
