/-
The PBW monomials of Lusztig's algebra `f` with given exponents.
-/
import Canon.Lemmas.QuantumGroup.LusztigPositive
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid
import Canon.QuantumGroup.PBW

/-!
# The PBW monomials of Lusztig's algebra with given exponents

Let `w = (i_1, …, i_N)` be a reduced word of a Cartan datum of finite type.  The ordered monomials
`E^(c) = E_(γ_N)^(c_N) ⋯ E_(γ_1)^(c_1)` in the divided powers of the root vectors of `w` lie in the
positive part of the quantized enveloping algebra, which is Lusztig's algebra `f`.  The monomials of
`f` that arise in this way are pairwise orthogonal for Lusztig's bilinear form, and for a longest
word they are a basis of `f`.

## Main definition

* `Published.QuantumGroup.pbwMonomial hC hw c`: the monomial `E^(c)` as an element of `f`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- In finite type, the monomials `E^(c)` of a reduced word lie in the positive part of the
quantized enveloping algebra over `ℚ(q)` at `v = q⁻¹`: each is the image of one element of Lusztig's
algebra `f` under `θ_i ↦ E_i`. -/
theorem existsUnique_toUqPos_eq_posDividedMonomial (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsReducedWord w) (c : Fin w.length → ℕ) :
    ∃! x : LusztigAlgebraB C, LusztigAlgebraB.toUqPos C x =
      Uq.posDividedMonomial (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ C w c := by
  refine existsUnique_of_exists_of_unique ?_
    fun x y hx hy => LusztigAlgebraB.toUq_injective hC (hx.trans hy.symm)
  suffices h : Uq.posDividedMonomial (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ C w c ∈
      LinearMap.range (LusztigAlgebraB.toUq hC).toLinearMap from h
  rw [LusztigAlgebraB.range_toUq, Uq.posSub_eq_posPart]
  unfold Uq.posDividedMonomial Uq.posRootVector
  refine Subalgebra.list_prod_mem _ fun z hz => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hz)
  rw [dividedPowerB, Uq.rootVectorE_eq_braidWord hC LusztigAlgebraB.inv_mk0_X_pow_ne_one]
  exact Subalgebra.smul_mem _ (pow_mem
    (Uq.braidWord_take_E_mem_posPart hC LusztigAlgebraB.inv_mk0_X_pow_ne_one hw r).1 _) _

/-- The **PBW monomial `E^(c)` of Lusztig's algebra `f`** with exponents `c = (c_1, …, c_N)`,
attached to a reduced word `w = (i_1, …, i_N)` of a Cartan datum of finite type.  It is the only
element of `f` whose image in the quantized enveloping algebra over `ℚ(q)` at `v = q⁻¹`, under the
injective algebra map `θ_i ↦ E_i`, is the product `E^(c) = E_(γ_N)^(c_N) ⋯ E_(γ_1)^(c_1)` of the
divided powers of the root vectors of `w`.

See more: habiro-le-unified-simple-lie p.42
Original citation: Lusztig, Introduction to Quantum Groups.
See more: Sevostyanov, A proof of De Concini–Kac–Procesi conjecture I, arXiv:1303.2001
Convention: `f` is over `ℚ(q)`, and `q` is the inverse of the parameter `v` of the sources; any reduced word is allowed, a basis of `f` belonging to the words of the longest element of the Weyl group; the monomials of Lusztig for a longest word `(i_1, …, i_N)` are the ones here for the word `(i_N*, …, i_1*)`, where `*` is the opposition involution. -/
noncomputable def pbwMonomial (hC : C.IsFiniteType) {w : List I} (hw : C.IsReducedWord w)
    (c : Fin w.length → ℕ) : LusztigAlgebraB C :=
  (existsUnique_toUqPos_eq_posDividedMonomial hC hw c).exists.choose

end Published.QuantumGroup
