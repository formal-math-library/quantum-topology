import Canon.Other.Proofs.Lemmas.Topology.PlaneWinding

/-!
# Classes of logarithms along maps with a lift

Along a map on which a function has a continuous logarithm that vanishes on the base points the
class of its logarithm is zero, and a closed curve on which it has one does not wind.

## Main definitions

* `Canon.CircleWinding.turnDegree`: the hom to `ℂ / 2ℤ` with a given value on one turn.

## Main results

* `Canon.CircleWinding.map_mk_logCocycle'`, `Canon.CircleWinding.map_mk_logCocycle_eq_zero`;
* `Canon.CircleWinding.increment_eq_zero_of_exp`.
-/

noncomputable section

open Set
open scoped Real

namespace Canon.CircleWinding

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Type} [AddCommGroup A]

/-- The hom that takes one turn to the class of `a`. -/
def turnDegree (a : ℂ) : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.mulLeft (a / (2 * π * Complex.I)))

lemma turnDegree_int_mul (a : ℂ) (k : ℤ) :
    turnDegree a (k * (2 * π * Complex.I)) = k • QuotientAddGroup.mk a := by
  rw [← QuotientAddGroup.mk_zsmul]
  refine congrArg QuotientAddGroup.mk ?_
  show a / (2 * π * Complex.I) * (k * (2 * π * Complex.I)) = _
  have : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [zsmul_eq_mul]
  field_simp

/-- The cocycle of a logarithm pulls back to that of the composite. -/
theorem map_mk_logCocycle' (a : C(X, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A) {s : Set X} {t : Set Y}
    (hs : IsTotallyDisconnected s) (f : C(Y, X)) (h : MapsTo f t s)
    (ht : IsTotallyDisconnected t) :
    RelativeCohomologyOne.map f h (RelativeCohomologyOne.mk (logCocycle a χ hs)) =
      RelativeCohomologyOne.mk (logCocycle (a.comp f) χ ht) :=
  congrArg RelativeCohomologyOne.mk (Subtype.ext (funext fun τ ↦
    congrArg χ (logIncrement_comp a f τ).symm))

/-- The class of a logarithm pulls back to zero along a map on which the function has a continuous
logarithm that vanishes on the base points. -/
theorem map_mk_logCocycle_eq_zero (a : C(X, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A) {s : Set X}
    (hs : IsTotallyDisconnected s) (f : C(Y, X)) {t : Set Y} (h : MapsTo f t s) (l : C(Y, ℂ))
    (hl : ∀ y, (a (f y) : ℂ) = Complex.exp (l y)) (h0 : ∀ y ∈ t, l y = 0) :
    RelativeCohomologyOne.map f h (RelativeCohomologyOne.mk (logCocycle a χ hs)) = 0 := by
  rw [RelativeCohomologyOne.map_mk, RelativeCohomologyOne.mk_eq_zero]
  refine ⟨fun τ ↦ χ (l (τ (simplexVertex 0))), mem_relativeCochains.2 fun τ hτ ↦ ?_,
    funext fun τ ↦ ?_⟩
  · show χ (l _) = 0
    rw [h0 _ (hτ ⟨_, rfl⟩), map_zero]
  · have hb := logIncrement_eq a (f.comp τ) ⟨fun p ↦ l (τ p), l.continuous.comp τ.continuous⟩
      (fun p ↦ (hl (τ p)).symm) 0 1
    simp [singularCoboundary, SingularSimplex.face, Fin.sum_univ_two, stdSimplex.map_vertex,
      simplexVertex, logCocycle] at hb ⊢
    show _ = χ (logIncrement a (f.comp τ) 0 1)
    rw [hb, map_sub, sub_eq_add_neg]

/-- A closed curve on which a continuous logarithm exists does not wind. -/
theorem increment_eq_zero_of_exp (g : C(Circle, {z : ℂ // z ≠ 0})) (l : C(Circle, ℂ))
    (hl : ∀ z, (g z : ℂ) = Complex.exp (l z)) : increment g = 0 := by
  refine (increment_eq_of_homotopic ⟨{
    toFun := fun p ↦ ⟨Complex.exp ((1 - (p.1 : ℝ) : ℂ) * l p.2), Complex.exp_ne_zero _⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ Subtype.ext (by simp [hl])
    map_one_left := fun z ↦ Subtype.ext (by simp) }⟩).trans (increment_const ⟨1, one_ne_zero⟩)

end Canon.CircleWinding

end
