/-
The bar involution of the idempotented quantum group.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedBar

/-!
# The bar involution `ψ` of the idempotented quantum group `U̇`

The bar involution of the quantum group is the ring involution `ψ` that fixes the generators
`E_i` and `F_i`, exchanges `K_μ` and `K_{-μ}`, and acts on the scalars `ℚ(q)` by `q ↦ q⁻¹`.  It
extends to the idempotented quantum group `U̇` by `ψ(1_λ) = 1_λ`, and so preserves every weight
space `1_μ U̇ 1_λ`.

## Main definitions

* `QuantumGroup.Udot.bar C α h lam mu`: the bar involution `ψ` on the weight space `1_mu U̇ 1_lam`,
  a map that is semilinear along the bar involution `QuantumGroup.ratFuncBar` of `ℚ(q)`.
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The bar involution on the space `U̇ 1_lam` of all elements of `U̇` with right weight `lam`:
the class of an element `a` of the free algebra on the letters `E_i`, `F_i` is sent to the class
of `LusztigFree.bar a`, the element obtained from `a` by applying `q ↦ q⁻¹` to the coefficients
of its monomials.  The defining relations of `U̇` have coefficients fixed by `q ↦ q⁻¹`, so this
does not depend on `a`. -/
noncomputable def barFrom (lam : X) :
    From C α h (RatFunc ℚ) indeterminate lam →+ From C α h (RatFunc ℚ) indeterminate lam :=
  QuotientAddGroup.lift (relIdeal C α h (RatFunc ℚ) indeterminate lam).toAddSubgroup
    ((mkFrom C α h (RatFunc ℚ) indeterminate lam).toAddMonoidHom.comp
      (LusztigFree.bar : FreeAlgebra (RatFunc ℚ) (ℤˣ × I) →+* _).toAddMonoidHom)
    (fun _ hx => (Submodule.Quotient.mk_eq_zero _).2 (bar_mem_relIdeal C α h lam hx))

theorem barFrom_mkFrom (lam : X) (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)) :
    barFrom C α h lam (mkFrom C α h (RatFunc ℚ) indeterminate lam a) =
      mkFrom C α h (RatFunc ℚ) indeterminate lam (LusztigFree.bar a) :=
  rfl

theorem barFrom_smul (lam : X) (c : RatFunc ℚ)
    (x : From C α h (RatFunc ℚ) indeterminate lam) :
    barFrom C α h lam (c • x) = ratFuncBar c • barFrom C α h lam x := by
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate lam x
  rw [← mkFrom_smul, barFrom_mkFrom, barFrom_mkFrom, LusztigFree.bar_smul, mkFrom_smul]

theorem barFrom_mem (lam mu : X) {x : From C α h (RatFunc ℚ) indeterminate lam}
    (hx : x ∈ homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    barFrom C α h lam x ∈ homSubmodule C α h (RatFunc ℚ) indeterminate lam mu := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [barFrom_mkFrom, bar_word]
    exact Submodule.subset_span ⟨v, hv, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [barFrom_smul]; exact Submodule.smul_mem _ _ hx

/-- The bar involution `ψ` of the idempotented quantum group `U̇`, on the weight space
`1_mu U̇ 1_lam`: the additive map that fixes every product `E_{±i₁} ⋯ E_{±iₘ} 1_lam` of the
generators `E_{+i} = E_i` and `E_{-i} = F_i` (in particular the idempotent `1_lam`) and is
antilinear, `ψ (f x) = f̄ ψ x` for `f` in `ℚ(q)`, where `f̄ (q) = f (q⁻¹)` is the bar involution
`ratFuncBar` of `ℚ(q)`.  So `ψ` replaces `q` by `q⁻¹` in the coefficients of a linear combination
of products of generators.

See more: khovanov-lauda-iii p.8
See more: khovanov-lauda-iii p.9
Convention: `U̇` is given by its weight spaces and `ψ` by its restrictions to them; the `K_μ` act on a weight space by powers of `q`, so that `ψ (K_μ) = K_{-μ}` is the antilinearity; outside root data the weight spaces are zero, as stated for `Udot.Hom`, and `ψ` is the zero map. -/
noncomputable def bar (lam mu : X) : Hom C α h lam mu →ₛₗ[ratFuncBar] Hom C α h lam mu where
  toFun x := ⟨barFrom C α h lam x.1, barFrom_mem C α h lam mu x.2⟩
  map_add' x y := Subtype.ext (map_add (barFrom C α h lam) x.1 y.1)
  map_smul' c x := Subtype.ext (barFrom_smul C α h lam c x.1)

end Udot

end QuantumGroup
