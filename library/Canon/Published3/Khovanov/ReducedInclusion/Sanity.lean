/-
Tests for the inclusion of the reduced Khovanov complex.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Links3.Khovanov.Circles
import Canon.Lemmas.Links3.Khovanov.LabelDegree
import Canon.Published3.Khovanov.ReducedInclusion

/-!
# Tests for the inclusion of the reduced complex

* It is induced by multiplication by `x` at the marked arc: the class in the reduced complex of a
  chain of the Khovanov complex goes to the product of the chain with `x`.
* It is injective and commutes with the differentials, so that its image is a subcomplex isomorphic
  to the reduced complex; the image consists of the chains on the enhanced states whose marked
  circle is labelled `x`.
* It keeps the height and lowers the degree by one.
* Values: on one circle it sends `1` to `x`, and on two circles `1 ⊗ 1` to `x ⊗ 1`.
-/

namespace Published3.Khovanov.ReducedInclusionSanity

open Diagram KhovanovB

universe u

variable (R : Type u) [CommRing R] {D : PD} (p : D.Edge)

/-- The image of a basis vector: the marked circle, labelled `1`, is labelled `x` instead. -/
theorem reducedInclusion_single (S : ReducedState D p) :
    reducedInclusion R D p (Pi.single S 1) =
      Pi.single ⟨S.1.state, Function.update S.1.label (D.circleOf S.1.state p) true⟩ 1 := by
  rw [← Pi.basisFun_apply, reducedInclusion, Module.Basis.constr_basis]

/-- The coefficient of the image at an enhanced state whose marked circle is labelled `x` is the
coefficient at the state in which that circle is labelled `1`. -/
theorem reducedInclusion_apply (g : ReducedState D p → R) (T : EnhancedState D)
    (h : T.label (D.circleOf T.state p) = true) :
    reducedInclusion R D p g T =
      g ⟨⟨T.state, Function.update T.label (D.circleOf T.state p) false⟩,
        Function.update_self ..⟩ := by
  rw [reducedInclusion, Module.Basis.constr_apply_fintype, Finset.sum_apply]
  simp only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ⟨⟨T.state, Function.update T.label (D.circleOf T.state p) false⟩,
    Function.update_self ..⟩]
  · rw [Pi.single_apply, if_pos, mul_one]
    rw [Function.update_idem, ← h, Function.update_eq_self]
  · rintro ⟨⟨s, l⟩, hS⟩ - hne
    rw [Pi.single_eq_of_ne, mul_zero]
    rintro rfl
    refine hne (Subtype.ext (congrArg (EnhancedState.mk s) ?_))
    exact (Function.update_idem ..).trans (Function.update_eq_self_iff.2 hS.symm) |>.symm
  · intro h1
    exact absurd (Finset.mem_univ _) h1

/-- The coefficient of the image at an enhanced state whose marked circle is labelled `1` is
zero. -/
theorem reducedInclusion_apply_of_false (g : ReducedState D p → R) (T : EnhancedState D)
    (h : T.label (D.circleOf T.state p) = false) : reducedInclusion R D p g T = 0 := by
  rw [reducedInclusion, Module.Basis.constr_apply_fintype, Finset.sum_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
  rintro rfl
  simp at h

/-- **Multiplication by `x`.** For a chain `f` of the Khovanov complex, the inclusion sends the
class of `f` in the reduced complex, its restriction to the enhanced states whose marked circle is
labelled `1`, to the product of `f` with `x` at the marked arc. -/
theorem reducedInclusion_restrict (f : EnhancedState D → R) :
    reducedInclusion R D p (fun S => f S.1) = basepointMap R D p f := by
  funext T
  rw [basepointMap_apply]
  split_ifs with h
  · exact reducedInclusion_apply R p _ T h
  · exact reducedInclusion_apply_of_false R p _ T (by simpa using h)

/-- The inclusion is injective. -/
theorem reducedInclusion_injective : Function.Injective (reducedInclusion R D p) := by
  intro f g h
  funext ⟨⟨s, l⟩, hS⟩
  have h1 := congrFun h ⟨s, Function.update l (D.circleOf s p) true⟩
  rw [reducedInclusion_apply R p _ _ (by simp), reducedInclusion_apply R p _ _ (by simp)] at h1
  have h2 : (⟨⟨s, Function.update (Function.update l (D.circleOf s p) true) (D.circleOf s p) false⟩,
      Function.update_self ..⟩ : ReducedState D p) = ⟨⟨s, l⟩, hS⟩ :=
    Subtype.ext (congrArg (EnhancedState.mk s)
      ((Function.update_idem ..).trans (Function.update_eq_self_iff.2 hS.symm)))
  rwa [h2] at h1

/-- **The inclusion is a chain map**: it carries the differential of the reduced complex to the
Khovanov differential, so that its image is a subcomplex isomorphic to the reduced complex. -/
theorem differential_reducedInclusion (g : ReducedState D p → R) :
    differential R D (reducedInclusion R D p g) =
      reducedInclusion R D p (reducedDifferential R D p g) := by
  let f : EnhancedState D → R := fun T =>
    if h : T.label (D.circleOf T.state p) = false then g ⟨T, h⟩ else 0
  have hf : (fun S : ReducedState D p => f S.1) = g := funext fun S => dif_pos S.2
  have hd : (fun S : ReducedState D p => differential R D f S.1) = reducedDifferential R D p g := by
    funext S
    show _ = ∑ T, g T * (incidence D T.1 S.1 : R)
    rw [differential_apply, ← Finset.sum_filter_of_ne (p := fun T =>
      T.label (D.circleOf T.state p) = false), Finset.sum_subtype (p := fun T =>
      T.label (D.circleOf T.state p) = false) _ (by simp)]
    · exact Finset.sum_congr rfl fun T _ => congrArg (· * _) (dif_pos T.2)
    · intro T _ hT
      by_contra h
      exact hT (by rw [show f T = 0 from dif_neg h, zero_mul])
  rw [← hd, reducedInclusion_restrict, ← differential_basepointMap, ← reducedInclusion_restrict, hf]

/-- The image consists of the chains on the enhanced states whose marked circle is labelled `x`.
With `differential_reducedInclusion` these chains form a subcomplex; the quotient by it is the
reduced complex again. -/
theorem mem_range_reducedInclusion (f : EnhancedState D → R) :
    f ∈ LinearMap.range (reducedInclusion R D p) ↔
      ∀ T : EnhancedState D, T.label (D.circleOf T.state p) = false → f T = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ T hT
    exact reducedInclusion_apply_of_false R p g T hT
  · intro h
    refine ⟨fun S => f ⟨S.1.state, Function.update S.1.label (D.circleOf S.1.state p) true⟩,
      funext fun T => ?_⟩
    by_cases hT : T.label (D.circleOf T.state p) = true
    · rw [reducedInclusion_apply R p _ T hT]
      simp only [Function.update_idem]
      rw [← hT, Function.update_eq_self]
    · rw [Bool.not_eq_true] at hT
      rw [reducedInclusion_apply_of_false R p _ T hT, h T hT]

/-- The inclusion keeps the height and lowers the degree by one. -/
theorem reducedInclusion_mem_bracketPiece {i j : ℤ} {g : ReducedState D p → R}
    (hg : g ∈ reducedPiece R D p i j) : reducedInclusion R D p g ∈ bracketPiece R D i (j - 1) := by
  intro T hT
  have h : T.label (D.circleOf T.state p) = true := by
    by_contra h
    exact hT (reducedInclusion_apply_of_false R p g T (by simpa using h))
  rw [reducedInclusion_apply R p g T h] at hT
  obtain ⟨h1, h2⟩ := hg _ hT
  have h3 := qDegree_update_true ⟨T.state, Function.update T.label (D.circleOf T.state p) false⟩
    (D.circleOf T.state p) (Function.update_self ..)
  simp only [Function.update_idem] at h3
  rw [← h, Function.update_eq_self] at h3
  exact ⟨h1, h3.trans (by rw [← h2]; ring)⟩

/-! ### Examples -/

/-- Value. On one circle the inclusion sends the generator `1` of the reduced complex to `x`. -/
theorem reducedInclusion_circle :
    reducedInclusion ℤ (circles 1) (circleArc 0) (Pi.single ⟨labels ![false], rfl⟩ 1) =
      Pi.single (labels ![true]) 1 := by
  refine (reducedInclusion_single ℤ _ _).trans (congrArg (Pi.single · 1) ?_)
  decide

/-- Value. On two circles, the first of them marked, the inclusion sends `1 ⊗ 1` to `x ⊗ 1`: the
label of the other circle is kept. -/
theorem reducedInclusion_two_circles :
    reducedInclusion ℤ (circles 2) (circleArc 0)
        (Pi.single ⟨labels ![false, false], rfl⟩ 1) =
      Pi.single (labels ![true, false]) 1 := by
  refine (reducedInclusion_single ℤ _ _).trans (congrArg (Pi.single · 1) ?_)
  decide

end Published3.Khovanov.ReducedInclusionSanity
