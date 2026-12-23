import Canon.Lemmas.Alexander.Module
import Canon.Published.Alexander.MonodromyModule
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The Alexander module of a split extension

Let the infinite cyclic group `⟨t⟩` act on a group `N`, its element `t ^ n` as the automorphism
`θ n`. The semidirect product `N ⋊ ⟨t⟩` projects onto `⟨t⟩` with kernel `N`, so its Alexander
module is the abelianisation of `N`, on which the variable `T` acts through the automorphism `θ 1`.

The group of a space that fibres over the circle is of this form: `N` is the fundamental group of
the fibre and `θ 1` is the monodromy. The Alexander module is then the first homology of the fibre
with the action of the monodromy. For a fibred knot the fibre is a Seifert surface, and the
Alexander polynomial is the characteristic polynomial of the monodromy on its homology.

## Main definitions

* `Published.Alexander.splitExtensionEquiv θ`: the Alexander module of `N ⋊ ⟨t⟩` is the monodromy
  module of `θ`.
-/

open LaurentPolynomial SemidirectProduct

namespace Published.Alexander

variable {N : Type*} [Group N]

/-- The kernel of the projection of the semidirect product `N ⋊ ℤ` onto `ℤ` is the group `N`. -/
def kerRightHomEquiv (θ : Multiplicative ℤ →* MulAut N) :
    (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker ≃* N where
  toFun k := k.1.left
  invFun x := ⟨inl x, rightHom_inl x⟩
  left_inv k := Subtype.ext (SemidirectProduct.ext rfl k.2.symm)
  right_inv _ := rfl
  map_mul' k l := by
    change k.1.left * θ k.1.right l.1.left = _
    rw [show k.1.right = 1 from k.2, map_one]
    rfl

/-- The **Alexander module of a split extension**: the Alexander module of the semidirect product
`N ⋊ ℤ`, with its projection onto `ℤ`, is the abelianisation of `N`, on which `T` acts through the
automorphism `θ 1`. The kernel of the projection consists of the elements `x` of `N`, and the
isomorphism sends the class of `x` in the Alexander module to its class in the abelianisation.

See more: standard textbooks
Convention: the element `1` of `ℤ` acts on `N` as `θ 1`, which in the semidirect product is conjugation `x ↦ t * x * t⁻¹` by it. -/
noncomputable def splitExtensionEquiv (θ : Multiplicative ℤ →* MulAut N) :
    _root_.Alexander.Module (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
      rightHom_surjective ≃ₗ[ℤ[T;T⁻¹]] monodromyModule θ :=
  let e : _root_.Alexander.Module (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
      rightHom_surjective ≃+ monodromyModule θ :=
    MulEquiv.toAdditive (kerRightHomEquiv θ).abelianizationCongr
  { e with
    map_smul' := _root_.Alexander.Module.map_smul_of_T _ _ (RingHom.id _) e.toAddMonoidHom
      fun n k => by
        have h := _root_.Alexander.T_smul_mk rightHom rightHom_surjective
          (inr (Multiplicative.ofAdd n) : N ⋊[θ] Multiplicative ℤ) k
        rw [rightHom_inr, toAdd_ofAdd] at h
        rw [h, RingHom.id_apply, monodromyModule_T_smul]
        refine congrArg (fun x : N => Additive.ofMul (Abelianization.of x)) ?_
        change (inr (Multiplicative.ofAdd n) * k.1 * (inr (Multiplicative.ofAdd n))⁻¹ :
          N ⋊[θ] Multiplicative ℤ).left = θ (Multiplicative.ofAdd n) k.1.left
        simp }

end Published.Alexander
