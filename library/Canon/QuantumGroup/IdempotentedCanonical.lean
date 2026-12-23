/-
Lusztig's canonical basis of the idempotented quantum group.
-/
import Canon.QuantumGroup.IdempotentedBar
import Canon.QuantumGroup.IdempotentedForm
import Canon.QuantumGroup.LusztigCanonicalBasis

/-!
# The canonical basis of the idempotented quantum group `U̇`

Lusztig's canonical basis `Ḃ` of the idempotented quantum group `U̇` is a basis of the integral
form `AU̇` over `ℤ[q, q⁻¹]`. Its elements `b ♦ b''` are fixed by the bar involution, have square
length in `1 + q ℤ[[q]]` for Lusztig's bilinear form of `U̇`, and are congruent to
`b⁺ b''⁻ 1_ζ` modulo products of fewer generators, for elements `b`, `b''` of the canonical
basis of `f`; these properties determine them.

## Main definitions

* `QuantumGroup.AUdot.canonicalBasis C α h lam mu`: the part of Lusztig's canonical basis `Ḃ`
  in the weight space `1_mu (AU̇) 1_lam`.
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The algebra homomorphism from the free algebra `'f` on the `θ_i` to the free algebra on
the letters `E_i`, `F_i` that sends `θ_i` to `E_i` (for the sign `e = 1`) or to `F_i` (for
`e = -1`). -/
noncomputable def side (e : ℤˣ) :
    FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) (ℤˣ × I) :=
  FreeAlgebra.lift (RatFunc ℚ) fun i => FreeAlgebra.ι (RatFunc ℚ) (e, i)

/-- The element `x⁺ y⁻ 1_lam` of `U̇ 1_lam` attached to two elements `x`, `y` of the free
algebra `'f`: the class of the product of the image of `x` under `θ_i ↦ E_i` and the image of
`y` under `θ_i ↦ F_i`. -/
noncomputable def plusMinus (lam : X) (x y : FreeAlgebra (RatFunc ℚ) I) :
    From C α h (RatFunc ℚ) indeterminate lam :=
  mkFrom C α h (RatFunc ℚ) indeterminate lam (side 1 x * side (-1) y)

end Udot

namespace AUdot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

open Classical RatFunc in
/-- Lusztig's canonical basis `Ḃ` of the idempotented quantum group of a root datum, in the
weight space `1_mu (AU̇) 1_lam` of the integral form.  The simple roots `α` and the simple
coroots `h` are to form a root datum with the Cartan datum: `⟨h_i, α_j⟩ = a_ij` for all `i`,
`j`.  Then it is the set of the elements `β` of `1_mu (AU̇) 1_lam` such that

* `β` is fixed by the bar involution;
* `(β, β) ∈ 1 + q ℤ[[q]]` for Lusztig's bilinear form `Udot.form` of `U̇`, the value being
  expanded as a Laurent series in `q`;
* there are elements `b`, `b''` of the canonical basis of `f`, homogeneous of heights `n`, `n'`,
  such that `β - b⁺ b''⁻ 1_lam` is a `ℚ(q)`-linear combination of products
  `E_{i₁} ⋯ E_{i_r} F_{j₁} ⋯ F_{j_s} 1_lam` with `r < n` and `s < n'`.

The first two properties single out the elements `± b ♦ b''` of `Ḃ ∪ -Ḃ`, and the third one,
the leading term of `b ♦ b''`, fixes the sign. All of `Ḃ` is the union of these sets over all
pairs of weights. If `⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`, the set is empty.

Lusztig constructs `b ♦ b''` as the element that sends the vector `ξ ⊗ η`, in every tensor product of
a lowest and a highest weight module, to the member of the canonical basis attached to `b` and `b''`.
For every root datum these elements are the same as those above, by
`QuantumGroup.LowestHighest.mem_canonicalBasis_iff`.

See more: standard textbooks
Convention: outside root data (`⟨h_i, α_j⟩ ≠ a_ij` for some `i`, `j`) the set is empty; Lusztig's characterisation (book, 26.3.1 and 25.2.1) is the definition; `q` is his `v⁻¹`, so square lengths are expanded in powers of `q`; `b⁺`, `b''⁻` are taken on representatives in `'f` homogeneous of degrees `n`, `n'`. -/
def canonicalBasis (lam mu : X) : Set (Hom C α h lam mu) :=
  {β | (∀ i j, h i (α j) = C.cartan i j) ∧
    Udot.bar C α h lam mu β.1 = β.1 ∧
    (∃ p : PowerSeries ℤ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu β.1 β.1) =
        1 + HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p)) ∧
    ∃ (n n' : ℕ) (x y : FreeAlgebra (RatFunc ℚ) I),
      x ∈ Submodule.span (RatFunc ℚ)
        {a | ∃ w : List I, w.length = n ∧ a = LusztigFree.word w} ∧
      y ∈ Submodule.span (RatFunc ℚ)
        {a | ∃ w : List I, w.length = n' ∧ a = LusztigFree.word w} ∧
      LusztigAlgebraB.mk C x ∈ LusztigAlgebraB.canonicalBasis C ∧
      LusztigAlgebraB.mk C y ∈ LusztigAlgebraB.canonicalBasis C ∧
      (β.1.1 - Udot.plusMinus C α h lam x y) ∈ Submodule.span (RatFunc ℚ)
        {z | ∃ w w' : List I, w.length < n ∧ w'.length < n' ∧
          z = Udot.plusMinus C α h lam (LusztigFree.word w) (LusztigFree.word w')}}

end AUdot

end QuantumGroup
