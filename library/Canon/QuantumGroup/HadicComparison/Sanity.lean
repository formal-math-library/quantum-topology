/-
Tests for the homomorphism from the generic quantum group to the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.QuantumGroup.HadicComparison
import Canon.Hadic.Exp
import Canon.QuantumGroup.CoOpposite
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.AntipodeCopInverse
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.HadicComparison
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.QuantumGroup.PBW.Rescaling
import Canon.Lemmas.QuantumGroup.Sl3VectorModule
import Canon.Lemmas.QuantumGroup.UhBraid.Operator
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Lemmas.QuantumGroup.UhIntegral.RootVector
import Canon.Lemmas.QuantumGroup.UhTriangularClosure
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for `QuantumGroup.Uq.toHadic` and `QuantumGroup.Uq.IsHadicEmbedding`

Write `φ` for the comparison homomorphism `Uq.toHadic k C` from `U_q(𝔤)` over `ℚ(q)` to the
extension of scalars `Frac k⟦h⟧ ⊗ U_h(𝔤)` of the `h`-adic quantum group.

* The homomorphism of fields: `q ↦ e^h`, the exponential series (`isHadicEmbedding_fieldHom_X`), and
  `q⁻¹ ↦ e^{-h}`; it is injective; `q - q⁻¹` goes to `e^h - e^{-h}`, which is not a unit of
  `k⟦h⟧`; the Laurent polynomials `ℤ[q, q⁻¹]` go into `k⟦h⟧`.
* Values: `φ` is semilinear (`toHadic_smul`), `φ E_i = 1 ⊗ E_i`, `φ F_i = 1 ⊗ F_i`,
  `φ K_i = 1 ⊗ e^{h d_i H_i}` (`toHadic_K_single_eq_exp`), `φ K_i ^ z = 1 ⊗ K_i ^ z`, and `φ` is
  the only ring homomorphism with these properties (`eq_toHadic`); for `𝔰𝔩_(n+1)` over `ℂ`, the
  source's setting, `φ K_i = 1 ⊗ e^{h H_i}` (`toHadic_complex_typeA_K`).
* Lusztig's form: the divided powers of `U_q(𝔤)` go to the divided powers of `U_h(𝔤)`, and the
  image of Lusztig's form is contained in `1 ⊗ U_h(𝔤)`
  (`toHadic_mem_range_of_mem_lusztigForm`); in rank one `E / (q - q⁻¹)` does not go into
  `1 ⊗ U_h(𝔤)` (`toHadic_inv_smul_E_not_mem_range`).
* The structure of a Hopf algebra: `φ` carries the counit to the counit (`toHadic_counit`) and
  the coproduct of `U_q(𝔤)` to the coproduct of `U_h(𝔤)`, with the two factors exchanged for the
  coproduct of the instance (`toHadic_comul`) and in the same order for the opposite coproduct
  `Uq.bialgebraCop`, which follows the convention of `U_h(𝔤)` (`toHadic_comul_bialgebraCop`);
  the values on the generators are `toHadic_comul_generators`; the antipode of `U_h(𝔤)` takes
  `φ (S x)` back to `φ x` (`toHadic_antipode`, on the generators
  `toHadic_antipode_generators`).
* Injectivity: `φ` is injective for a Cartan datum of finite type (`toHadic_injective`), for
  instance for `𝔰𝔩₃` over `ℂ` (`toHadic_complex_sl3_injective`); for every Cartan datum it is
  injective on the scalars (`toHadic_algebraMap_eq_zero_iff`).
* Embeddings: for a Cartan datum of finite type `φ` is an embedding of `U_q(𝔤)` into the
  `h`-adic quantum group (`isHadicEmbedding_toHadic`, `exists_isHadicEmbedding`), for instance
  for `𝔰𝔩₃` over `ℂ`
  (`isHadicEmbedding_complex_sl3`); an embedding sends `K_i` to `1 ⊗ e^{h d_i H_i}`, `K_i⁻¹` to
  `1 ⊗ K_i⁻¹` and the scalar `q` to `e^h ⊗ 1`, the image of `E_i` is skew-primitive and killed
  by the counit, and an embedding with `E_i ↦ 1 ⊗ E_i`, `F_i ↦ 1 ⊗ F_i` is `φ`
  (`IsHadicEmbedding.eq_toHadic`); in rank one `φ` after the Chevalley involution and the
  homomorphism with `E ↦ E / (e^h - e^{-h})` are not embeddings
  (`not_isHadicEmbedding_comp_chevalleyInvolution`, `exists_semilinear_not_isHadicEmbedding`).
-/

namespace QuantumGroup

open PowerSeries TensorProduct

namespace Uq

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I}

/-! ### The homomorphism of fields -/

/-- The homomorphism of fields sends the variable `q` of `ℚ(q)` to the exponential series
`e^h = ∑ hⁿ / n!`. -/
theorem isHadicEmbedding_fieldHom_X :
    IsHadicEmbedding.fieldHom k RatFunc.X =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (PowerSeries.exp k) := by
  have h : ((UhB.q k 1 : (k⟦X⟧)ˣ) : k⟦X⟧) = PowerSeries.exp k := by simp [UhB.q]
  rw [IsHadicEmbedding.fieldHom_X, ← h]
  rfl

/-- The homomorphism of fields sends `q⁻¹` to `e^{-h}`. -/
theorem isHadicEmbedding_fieldHom_inv_X :
    IsHadicEmbedding.fieldHom k (RatFunc.X)⁻¹ =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (PowerSeries.evalNegHom (PowerSeries.exp k)) := by
  rw [map_inv₀, isHadicEmbedding_fieldHom_X]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← map_mul, PowerSeries.exp_mul_exp_neg_eq_one, map_one]

/-- The homomorphism of fields is injective: `ℚ(q)` is a subfield of the field of fractions of
`k⟦h⟧`. -/
theorem isHadicEmbedding_fieldHom_injective : Function.Injective (IsHadicEmbedding.fieldHom k) :=
  (IsHadicEmbedding.fieldHom k).injective

/-- The homomorphism of fields sends `q - q⁻¹` to `e^h - e^{-h}`, a series without constant
term: its image is not invertible in `k⟦h⟧`. -/
theorem isHadicEmbedding_fieldHom_sub_inv :
    ∃ s : k⟦X⟧, constantCoeff s = 0 ∧
      IsHadicEmbedding.fieldHom k (RatFunc.X - (RatFunc.X)⁻¹) =
        algebraMap k⟦X⟧ (FractionRing k⟦X⟧) s := by
  refine ⟨PowerSeries.exp k - PowerSeries.evalNegHom (PowerSeries.exp k), ?_, ?_⟩
  · rw [map_sub, PowerSeries.evalNegHom, PowerSeries.rescale]
    simp
  · rw [map_sub, map_sub, isHadicEmbedding_fieldHom_X, isHadicEmbedding_fieldHom_inv_X]

/-! ### Values -/

variable (k C)

/-- The comparison homomorphism is semilinear over the homomorphism of fields. -/
theorem toHadic_smul (c : RatFunc ℚ)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    toHadic k C (c • x) = IsHadicEmbedding.fieldHom k c • toHadic k C x :=
  (toHadic.unique k C).default.2.1 c x

/-- The comparison homomorphism sends `E_i` to `1 ⊗ E_i`. -/
theorem toHadic_E (i : I) :
    toHadic k C (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.E k C 1 i :=
  ((toHadic.unique k C).default.2.2 i).1

/-- The comparison homomorphism sends `F_i` to `1 ⊗ F_i`. -/
theorem toHadic_F (i : I) :
    toHadic k C (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.F k C 1 i :=
  ((toHadic.unique k C).default.2.2 i).2.1

/-- The comparison homomorphism sends `K_i` to `1 ⊗ K_i`. -/
theorem toHadic_K_single (i : I) :
    toHadic k C
        (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (UhB.K k C 1 i : UhB k C 1) :=
  ((toHadic.unique k C).default.2.2 i).2.2

/-- The comparison homomorphism sends `K_i` to `1 ⊗ e^{h d_i H_i}`, the sum of the exponential
series of `h d_i H_i`. -/
theorem toHadic_K_single_eq_exp (i : I) :
    toHadic k C
        (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
        Hadic.exp k ((C.d i • (X : k⟦X⟧)) • UhB.H k C 1 i) := by
  rw [toHadic_K_single, UhB.K_eq_exp, mul_smul_comm, mul_one]

/-- **The source's setting.**  For `𝔤 = 𝔰𝔩_(n+1)` over the complex numbers, where all `d_i` are
`1`, the comparison homomorphism `U_q(𝔰𝔩_(n+1)) → Frac ℂ⟦h⟧ ⊗ U_h(𝔰𝔩_(n+1))` sends `K_i` to
`1 ⊗ e^{h H_i}`. -/
theorem toHadic_complex_typeA_K (n : ℕ) (i : Fin n) :
    toHadic ℂ (CartanDatum.typeA n)
        (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA n))
          (Finsupp.single i 1)) =
      (1 : FractionRing ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
        Hadic.exp ℂ ((X : ℂ⟦X⟧) • UhB.H ℂ (CartanDatum.typeA n) 1 i) := by
  rw [toHadic_K_single_eq_exp]
  have h : (CartanDatum.typeA n).d i = 1 := rfl
  rw [h, one_smul]

/-- The comparison homomorphism is the change of the ground field of `U_q(𝔤)` along `q ↦ e^h`
followed by the comparison map from the quantum group over the field of fractions of `k⟦h⟧`. -/
theorem toHadic_eq_comp :
    toHadic k C = (UhB.ofUq k C 1 (by rw [map_one]; exact one_ne_zero)).toRingHom.comp
      (fieldChange (IsHadicEmbedding.fieldHom k) (genericParameter ℚ) (UhB.qFrac k 1)
        (RootDatum.rootLattice C) IsHadicEmbedding.map_fieldHom_genericParameter) :=
  rfl

/-- The comparison homomorphism sends `K_i ^ z = K_(z α_i)` to `1 ⊗ K_i ^ z`; for `z = -1` this
is `1 ⊗ e^{-h d_i H_i}`. -/
theorem toHadic_K_single_int (i : I) (z : ℤ) :
    toHadic k C
        (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i z)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] ((UhB.K k C 1 i ^ z : (UhB k C 1)ˣ) : UhB k C 1) := by
  rw [toHadic_eq_comp, RingHom.comp_apply, fieldChange_K]
  exact UhB.ofUq_K_single_int _ i z

/-- The comparison homomorphism sends a scalar `c` of `ℚ(q)` to `c(e^h) ⊗ 1`. -/
theorem toHadic_algebraMap (c : RatFunc ℚ) :
    toHadic k C (algebraMap (RatFunc ℚ) _ c) =
      IsHadicEmbedding.fieldHom k c ⊗ₜ[k⟦X⟧] (1 : UhB k C 1) := by
  rw [Algebra.algebraMap_eq_smul_one, toHadic_smul, map_one, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A ring homomorphism that is semilinear over `q ↦ e^h` and has the values of the comparison
homomorphism on the generators is the comparison homomorphism. -/
theorem eq_toHadic
    (φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1)
    (hφ : ∀ (c : RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)),
      φ (c • x) = IsHadicEmbedding.fieldHom k c • φ x)
    (hE : ∀ i, φ (E _ _ _ i) = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.E k C 1 i)
    (hF : ∀ i, φ (F _ _ _ i) = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.F k C 1 i)
    (hK : ∀ i, φ (K _ _ _ (Finsupp.single i 1)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (UhB.K k C 1 i : UhB k C 1)) :
    φ = toHadic k C :=
  congrArg Subtype.val
    ((toHadic.unique k C).uniq ⟨φ, hφ, fun i => ⟨hE i, hF i, hK i⟩⟩)

/-! ### Lusztig's form goes into `U_h` -/

/-- The homomorphism of fields takes the Laurent polynomials `ℤ[q, q⁻¹]` into the power series
ring `k⟦h⟧`. -/
theorem isHadicEmbedding_fieldHom_mem_range {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    IsHadicEmbedding.fieldHom k a ∈ (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).range := by
  unfold laurentSubalgebra at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨_, isHadicEmbedding_fieldHom_X.symm⟩
    · refine ⟨_, (isHadicEmbedding_fieldHom_inv_X (k := k)).symm.trans (congrArg _ ?_)⟩
      rw [Units.val_inv_eq_inv_val, Units.val_mk0]
  | algebraMap n =>
    refine ⟨(n : k⟦X⟧), ?_⟩
    rw [map_intCast, eq_intCast, map_intCast]
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The comparison homomorphism sends the divided power `E_i^(n) = E_i^n / [n]_(q_i)!` of
`U_q(𝔤)` to `1 ⊗ E_i^(n)`, the divided power of `U_h(𝔤)` at `q_i = e^{d_i h}`. -/
theorem toHadic_dividedPower_E (i : I) (n : ℕ) :
    toHadic k C (dividedPowerB (genericParameter ℚ ^ C.d i)
        (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
        dividedPowerB (UhB.q k 1 ^ C.d i) (UhB.E k C 1 i) n := by
  rw [toHadic_eq_comp, RingHom.comp_apply, fieldChange_dividedPower, fieldChange_E,
    map_pow, IsHadicEmbedding.map_fieldHom_genericParameter]
  have h1 := map_dividedPower_of_commRing (UhB.ofUq k C 1 (by rw [map_one]; exact one_ne_zero))
    (UhB.qFrac k 1 ^ C.d i) (E (FractionRing k⟦X⟧) (UhB.qFrac k 1) (RootDatum.rootLattice C) i) n
  have h2 : UhB.qFrac k 1 ^ C.d i =
      Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom (UhB.q k 1 ^ C.d i) := by
    rw [map_pow]
    rfl
  refine h1.trans ?_
  rw [UhB.ofUq_E, h2, dividedPower_baseChange _ (UhB.isUnit_qFactorial_q_pow k 1 (C.d i)),
    ← map_dividedPower_of_commRing]
  rfl

/-- The comparison homomorphism sends the divided power `F_i^(n) = F_i^n / [n]_(q_i)!` of
`U_q(𝔤)` to `1 ⊗ F_i^(n)`, the divided power of `U_h(𝔤)` at `q_i = e^{d_i h}`. -/
theorem toHadic_dividedPower_F (i : I) (n : ℕ) :
    toHadic k C (dividedPowerB (genericParameter ℚ ^ C.d i)
        (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
        dividedPowerB (UhB.q k 1 ^ C.d i) (UhB.F k C 1 i) n := by
  rw [toHadic_eq_comp, RingHom.comp_apply, fieldChange_dividedPower, fieldChange_F,
    map_pow, IsHadicEmbedding.map_fieldHom_genericParameter]
  have h1 := map_dividedPower_of_commRing (UhB.ofUq k C 1 (by rw [map_one]; exact one_ne_zero))
    (UhB.qFrac k 1 ^ C.d i) (F (FractionRing k⟦X⟧) (UhB.qFrac k 1) (RootDatum.rootLattice C) i) n
  have h2 : UhB.qFrac k 1 ^ C.d i =
      Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom (UhB.q k 1 ^ C.d i) := by
    rw [map_pow]
    rfl
  refine h1.trans ?_
  rw [UhB.ofUq_F, h2, dividedPower_baseChange _ (UhB.isUnit_qFactorial_q_pow k 1 (C.d i)),
    ← map_dividedPower_of_commRing]
  rfl

/-- The comparison homomorphism sends every `K_μ`, `μ` in the root lattice, into `1 ⊗ U_h`. -/
theorem toHadic_K_mem_range (μ : I →₀ ℤ) :
    toHadic k C (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ) ∈
      (Hadic.fracMk k (UhB k C 1)).range := by
  induction μ using Finsupp.induction_linear with
  | zero => rw [K_zero, map_one]; exact one_mem _
  | add μ ν hμ hν => rw [← K_mul_K, map_mul]; exact mul_mem hμ hν
  | single i z => exact ⟨_, (toHadic_K_single_int k C i z).symm⟩

/-- **The image of Lusztig's form lies in `U_h`.**  The comparison homomorphism sends Lusztig's
form of `U_q(𝔤)`, the subalgebra over `ℤ[q, q⁻¹]` generated by the divided powers of the `E_i`
and the `F_i` and by the `K_μ`, into the image `1 ⊗ U_h(𝔤)` of the `h`-adic quantum group in
its extension of scalars. -/
theorem toHadic_mem_range_of_mem_lusztigForm
    {x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hx : x ∈ lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    ∃ u : UhB k C 1, toHadic k C x = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] u := by
  suffices h : toHadic k C x ∈ (Hadic.fracMk k (UhB k C 1)).range by
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu.symm⟩
  unfold lusztigForm lusztigFormOver at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
    · exact ⟨_, (toHadic_dividedPower_E k C i n).symm⟩
    · exact ⟨_, (toHadic_dividedPower_F k C i n).symm⟩
    · exact toHadic_K_mem_range k C μ
  | algebraMap a =>
    obtain ⟨r, hr⟩ := isHadicEmbedding_fieldHom_mem_range (k := k) a.2
    refine ⟨r • 1, ?_⟩
    have h : algebraMap (laurentSubalgebra ℤ ℚ)
        (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) a =
        (a : RatFunc ℚ) • (1 : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    refine Eq.trans ?_ (congrArg (toHadic k C) h).symm
    rw [toHadic_smul, map_one, ← hr]
    exact (Hadic.algebraMap_smul_fracMk (k := k) (A := UhB k C 1) r 1).symm
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-! ### Elements that do not go into `U_h` -/

/-- **Not everything goes into `U_h`.**  In rank one the element `E / (q - q⁻¹)` of `U_q(𝔤)`,
which is not in Lusztig's form, is not sent into `1 ⊗ U_h(𝔤)`: its image is
`E / (e^h - e^{-h})` and `e^h - e^{-h}` is not invertible in `k⟦h⟧`. -/
theorem toHadic_inv_smul_E_not_mem_range [Subsingleton I] (i : I) :
    ¬ ∃ u : UhB k C 1,
      toHadic k C ((RatFunc.X - (RatFunc.X)⁻¹ : RatFunc ℚ)⁻¹ •
          E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
        (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] u := by
  rintro ⟨u, hu⟩
  obtain ⟨s, hs0, hs⟩ := isHadicEmbedding_fieldHom_sub_inv (k := k)
  have hne : (RatFunc.X - (RatFunc.X)⁻¹ : RatFunc ℚ) ≠ 0 := by
    intro h
    have h1 : (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) = 1 := by
      have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
      have h2 : (RatFunc.X : RatFunc ℚ) = (RatFunc.X)⁻¹ := sub_eq_zero.mp h
      rw [zpow_ofNat, pow_two]
      nth_rewrite 2 [h2]
      exact mul_inv_cancel₀ hX
    have h3 : Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (2 : ℤ) = 1 :=
      Units.ext (by rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, h1, Units.val_one])
    exact absurd (ratFuncX_zpow_eq_one (F := ℚ) 2 h3) (by norm_num)
  -- multiply by `e^h - e^{-h}`
  have h1 : (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.E k C 1 i =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (s • u) := by
    have h2 : IsHadicEmbedding.fieldHom k (RatFunc.X - (RatFunc.X)⁻¹) • toHadic k C
          ((RatFunc.X - (RatFunc.X)⁻¹ : RatFunc ℚ)⁻¹ •
            E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
        IsHadicEmbedding.fieldHom k (RatFunc.X - (RatFunc.X)⁻¹) •
          ((1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] u) := by
      rw [hu]
    rw [← toHadic_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, toHadic_E, hs] at h2
    rw [h2]
    exact Hadic.algebraMap_smul_fracMk (k := k) (A := UhB k C 1) s u
  -- read the entry `(0, 1)` of the vector representation
  have h3 := congrArg
    (fun y => Algebra.TensorProduct.rid k⟦X⟧ (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)
      ((UhB.rankOneEntry k C 1 0 1).baseChange (FractionRing k⟦X⟧) y)) h1
  simp only [LinearMap.baseChange_tmul, Algebra.TensorProduct.rid_tmul, map_smul] at h3
  rw [UhB.rankOneEntry_apply k C 1 0 1 (UhB.E k C 1 i), UhB.rankOneRep_E] at h3
  have h4 : (1 : k⟦X⟧) = s * UhB.rankOneEntry k C 1 0 1 u := by
    apply IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
    simpa [Algebra.smul_def] using h3
  have h5 := congrArg constantCoeff h4
  rw [map_one, map_mul, hs0, zero_mul] at h5
  exact one_ne_zero h5

/-! ### The counit, the coproduct and the antipode -/

/-- **The counit.**  The comparison homomorphism carries the counit of `U_q(𝔤)` to the counit
of `U_h(𝔤)`: the counit of `U_h(𝔤)`, extended to the field of fractions, takes `φ x` to
`(ε x)(e^h) ⊗ 1`. -/
theorem toHadic_counit (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    Hadic.fracMap k (UhB.counit k C 1) (toHadic k C x) =
      IsHadicEmbedding.fieldHom k (Coalgebra.counit (R := RatFunc ℚ) x) ⊗ₜ[k⟦X⟧] (1 : k⟦X⟧) := by
  let f : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] k⟦X⟧ :=
    (Hadic.fracMap k (UhB.counit k C 1)).toRingHom.comp (toHadic k C)
  let g : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] k⟦X⟧ :=
    (Algebra.TensorProduct.includeLeft (R := k⟦X⟧) (S := k⟦X⟧) (A := FractionRing k⟦X⟧)
      (B := k⟦X⟧)).toRingHom.comp ((IsHadicEmbedding.fieldHom k).comp
        (Uq.counit (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).toRingHom)
  have hfg : f = g := by
    refine ringHom_ext_rootLattice_of_semilinear (IsHadicEmbedding.fieldHom k) (fun c y => ?_)
      (fun c y => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · change Hadic.fracMap k (UhB.counit k C 1) (toHadic k C (c • y)) = _
      rw [toHadic_smul, map_smul]
      rfl
    · change (IsHadicEmbedding.fieldHom k
        (Uq.counit (RatFunc ℚ) (genericParameter ℚ) _ (c • y))) ⊗ₜ[k⟦X⟧] (1 : k⟦X⟧) = _
      rw [map_smul, smul_eq_mul, map_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      rfl
    · change Hadic.fracMap k (UhB.counit k C 1) (toHadic k C (E _ _ _ i)) =
        (IsHadicEmbedding.fieldHom k
          (Uq.counit (RatFunc ℚ) (genericParameter ℚ) _ (E _ _ _ i))) ⊗ₜ[k⟦X⟧] (1 : k⟦X⟧)
      rw [toHadic_E, Hadic.fracMap_tmul, UhB.counit_E, Uq.counit_E, map_zero,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    · change Hadic.fracMap k (UhB.counit k C 1) (toHadic k C (F _ _ _ i)) =
        (IsHadicEmbedding.fieldHom k
          (Uq.counit (RatFunc ℚ) (genericParameter ℚ) _ (F _ _ _ i))) ⊗ₜ[k⟦X⟧] (1 : k⟦X⟧)
      rw [toHadic_F, Hadic.fracMap_tmul, UhB.counit_F, Uq.counit_F, map_zero,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul]
    · change Hadic.fracMap k (UhB.counit k C 1) (toHadic k C (K _ _ _ (Finsupp.single i 1))) =
        (IsHadicEmbedding.fieldHom k (Uq.counit (RatFunc ℚ) (genericParameter ℚ) _
          (K _ _ _ (Finsupp.single i 1)))) ⊗ₜ[k⟦X⟧] (1 : k⟦X⟧)
      rw [toHadic_K_single, Hadic.fracMap_tmul, UhB.counit_K, Uq.counit_K, map_one]
  exact DFunLike.congr_fun hfg x

/-- The comparison homomorphism is injective on the scalars: `φ (c · 1) = 0` only for
`c = 0`. -/
theorem toHadic_algebraMap_eq_zero_iff (c : RatFunc ℚ) :
    toHadic k C (algebraMap (RatFunc ℚ) _ c) = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, map_zero]⟩
  have h1 := toHadic_counit k C (algebraMap (RatFunc ℚ)
    (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) c)
  rw [h, map_zero] at h1
  have h2 : Coalgebra.counit (R := RatFunc ℚ) (algebraMap (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) c) = c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]
  rw [h2] at h1
  have h3 := congrArg (Algebra.TensorProduct.rid k⟦X⟧ (FractionRing k⟦X⟧) (FractionRing k⟦X⟧))
    h1
  rw [map_zero, Algebra.TensorProduct.rid_tmul, one_smul] at h3
  exact (map_eq_zero (IsHadicEmbedding.fieldHom k)).mp h3.symm

/-- The coproduct of `U_h(𝔤)`, extended to the field of fractions, on the images of the
generators: `Δ (φ E_i) = 1 ⊗ (E_i ⊗̂ 1 + K_i ⊗̂ E_i)`,
`Δ (φ F_i) = 1 ⊗ (F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i)` and `Δ (φ K_i) = 1 ⊗ (K_i ⊗̂ K_i)`. -/
theorem toHadic_comul_generators (i : I) :
    Hadic.fracMap k (UhB.comul k C 1)
        (toHadic k C (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (Hadic.tmul k (UhB.E k C 1 i) 1 +
        Hadic.tmul k (UhB.K k C 1 i : UhB k C 1) (UhB.E k C 1 i)) ∧
    Hadic.fracMap k (UhB.comul k C 1)
        (toHadic k C (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
        (Hadic.tmul k (UhB.F k C 1 i) (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) +
          Hadic.tmul k 1 (UhB.F k C 1 i)) ∧
    Hadic.fracMap k (UhB.comul k C 1)
        (toHadic k C (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i 1))) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
        Hadic.tmul k (UhB.K k C 1 i : UhB k C 1) (UhB.K k C 1 i : UhB k C 1) :=
  ⟨(congrArg (Hadic.fracMap k (UhB.comul k C 1)) (toHadic_E k C i)).trans
      (congrArg (fun w => (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] w) (UhB.comul_E k C 1 i)),
    (congrArg (Hadic.fracMap k (UhB.comul k C 1)) (toHadic_F k C i)).trans
      (congrArg (fun w => (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] w) (UhB.comul_F k C 1 i)),
    (congrArg (Hadic.fracMap k (UhB.comul k C 1)) (toHadic_K_single k C i)).trans
      (congrArg (fun w => (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] w) (UhB.comul_K k C 1 i))⟩

/-- For elements `u`, `v` of `U_q(𝔤)` with `φ u = 1 ⊗ a` and `φ v = 1 ⊗ b`, the product of the
image of `φ u` in the first factor and the image of `φ v` in the second factor of the completed
tensor square is `1 ⊗ (a ⊗̂ b)`. -/
theorem toHadic_inl_mul_inr
    {u v : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)} {a b : UhB k C 1}
    (hu : toHadic k C u = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] a)
    (hv : toHadic k C v = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] b) :
    Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1)) (toHadic k C u) *
        Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1)) (toHadic k C v) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] Hadic.tmul k a b :=
  (congrArg₂ (· * ·) (congrArg (Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1))) hu)
    (congrArg (Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1))) hv)).trans
    (((Hadic.fracMk k _).map_mul (Hadic.inl k _ _ a) (Hadic.inr k _ _ b)).symm.trans
      (congrArg (Hadic.fracMk k _) (Hadic.inl_mul_inr k a b)))

/-- **The coproduct.**  The comparison homomorphism carries the coproduct of `U_q(𝔤)` to the
opposite of the coproduct of `U_h(𝔤)`: if `Δ x = ∑ y_j ⊗ z_j` in `U_q(𝔤)` then, in the
extension of scalars of the completed tensor square of `U_h(𝔤)`, the coproduct of `φ x` is
`∑ φ z_j ⊗̂ φ y_j`.  The factors are exchanged because the two coproducts follow opposite
conventions, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` in `U_q(𝔤)` and `Δ E_i = E_i ⊗̂ 1 + K_i ⊗̂ E_i` in
`U_h(𝔤)`; with one convention on both sides the comparison homomorphism is a homomorphism of
Hopf algebras. -/
theorem toHadic_comul (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    {ι : Type*} (s : Finset ι)
    (y z : ι → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (h : Coalgebra.comul (R := RatFunc ℚ) x = ∑ j ∈ s, y j ⊗ₜ[RatFunc ℚ] z j) :
    Hadic.fracMap k (UhB.comul k C 1) (toHadic k C x) =
      ∑ j ∈ s, Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1)) (toHadic k C (z j)) *
        Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1)) (toHadic k C (y j)) := by
  -- the two inclusions and the coproduct after the comparison homomorphism
  let A := (Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1))).toRingHom.comp (toHadic k C)
  let B := (Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1))).toRingHom.comp (toHadic k C)
  let D := (Hadic.fracMap k (UhB.comul k C 1)).toRingHom.comp (toHadic k C)
  have hA : ∀ (c : RatFunc ℚ) (a : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)), A (c • a) = IsHadicEmbedding.fieldHom k c • A a := fun c a =>
    (congrArg (Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1))) (toHadic_smul k C c a)).trans
      ((Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1))).toLinearMap.map_smul _ _)
  have hB : ∀ (c : RatFunc ℚ) (a : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)), B (c • a) = IsHadicEmbedding.fieldHom k c • B a := fun c a =>
    (congrArg (Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1))) (toHadic_smul k C c a)).trans
      ((Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1))).toLinearMap.map_smul _ _)
  have hD : ∀ (c : RatFunc ℚ) (a : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)), D (c • a) = IsHadicEmbedding.fieldHom k c • D a := fun c a =>
    (congrArg (Hadic.fracMap k (UhB.comul k C 1)) (toHadic_smul k C c a)).trans
      ((Hadic.fracMap k (UhB.comul k C 1)).toLinearMap.map_smul _ _)
  -- the tensor square of the comparison homomorphism, with the two factors exchanged
  obtain ⟨ψ, hψ, hsmul⟩ := Algebra.TensorProduct.exists_ringHom_of_semilinear
    (IsHadicEmbedding.fieldHom k) A B hA hB
    (fun a b => Hadic.commute_fracMap_inl_inr k (toHadic k C a) (toHadic k C b))
  have h1' : toHadic k C 1 = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (1 : UhB k C 1) := map_one _
  have hfg : D = ψ.comp
      (Uq.comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).toRingHom := by
    refine ringHom_ext_rootLattice_of_semilinear (IsHadicEmbedding.fieldHom k) hD (fun c a => ?_)
      (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · exact (congrArg ψ ((Uq.comul (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C)).toLinearMap.map_smul c a)).trans (hsmul c _)
    · have e1 : Uq.comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (E _ _ _ i) = E _ _ _ i ⊗ₜ[RatFunc ℚ] K _ _ _ (Finsupp.single i 1) +
            1 ⊗ₜ[RatFunc ℚ] E _ _ _ i := by
        rw [Uq.comul_E, LatticeDatum.rootLattice_root]
      exact (toHadic_comul_generators k C i).1.trans ((congrArg ψ e1).trans
        (Algebra.TensorProduct.map_tmul_add_tmul_of_eq (Hadic.fracMk k _).toRingHom A B ψ hψ
          (toHadic_inl_mul_inr k C (toHadic_K_single k C i) (toHadic_E k C i))
          (toHadic_inl_mul_inr k C (toHadic_E k C i) h1'))).symm
    · have e1 : Uq.comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (F _ _ _ i) = F _ _ _ i ⊗ₜ[RatFunc ℚ] 1 +
            K _ _ _ (Finsupp.single i (-1)) ⊗ₜ[RatFunc ℚ] F _ _ _ i := by
        rw [Uq.comul_F, LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
      have e3 : toHadic k C (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i (-1))) = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
            (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) := by
        rw [toHadic_K_single_int k C i (-1), zpow_neg, zpow_one]
      exact (toHadic_comul_generators k C i).2.1.trans ((congrArg ψ e1).trans
        (Algebra.TensorProduct.map_tmul_add_tmul_of_eq (Hadic.fracMk k _).toRingHom A B ψ hψ
          (toHadic_inl_mul_inr k C h1' (toHadic_F k C i))
          (toHadic_inl_mul_inr k C (toHadic_F k C i) e3))).symm
    · have e1 : Uq.comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (K _ _ _ (Finsupp.single i 1)) = K _ _ _ (Finsupp.single i 1) ⊗ₜ[RatFunc ℚ]
            K _ _ _ (Finsupp.single i 1) := Uq.comul_K _
      exact (toHadic_comul_generators k C i).2.2.trans ((congrArg ψ e1).trans
        (Algebra.TensorProduct.map_tmul_of_eq (Hadic.fracMk k _).toRingHom A B ψ hψ
          (toHadic_inl_mul_inr k C (toHadic_K_single k C i) (toHadic_K_single k C i)))).symm
  have h1 : Hadic.fracMap k (UhB.comul k C 1) (toHadic k C x) =
      ψ (Uq.comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) x) :=
    DFunLike.congr_fun hfg x
  have h2 : ψ (Uq.comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) x) =
      ψ (∑ j ∈ s, y j ⊗ₜ[RatFunc ℚ] z j) := congrArg ψ ((Uq.comul_apply x).symm.trans h)
  exact h1.trans (h2.trans (Algebra.TensorProduct.map_sum_tmul_of_eq A B ψ hψ s y z))

/-- **A homomorphism of bialgebras.**  For the coproduct of `U_q(𝔤)` with
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` (`Uq.bialgebraCop`, the opposite of the instance), which is the
convention of the coproduct of `U_h(𝔤)`, the comparison homomorphism commutes with the
coproducts: if `Δ x = ∑ y_j ⊗ z_j` in `U_q(𝔤)` then the coproduct of `φ x` is
`∑ φ y_j ⊗̂ φ z_j`. -/
theorem toHadic_comul_bialgebraCop
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) {ι : Type*}
    (s : Finset ι) (y z : ι → Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (h : (bialgebraCop (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).comul x =
      ∑ j ∈ s, y j ⊗ₜ[RatFunc ℚ] z j) :
    Hadic.fracMap k (UhB.comul k C 1) (toHadic k C x) =
      ∑ j ∈ s, Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1)) (toHadic k C (y j)) *
        Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1)) (toHadic k C (z j)) := by
  refine toHadic_comul k C x s z y ?_
  have h1 : TensorProduct.comm (RatFunc ℚ) _ _ (Coalgebra.comul (R := RatFunc ℚ) x) =
      ∑ j ∈ s, y j ⊗ₜ[RatFunc ℚ] z j :=
    (DFunLike.congr_fun (Uq.comulOp_eq (k := RatFunc ℚ) (q := genericParameter ℚ)
      (R := RootDatum.rootLattice C)) x).symm.trans h
  have h2 := congrArg (TensorProduct.comm (RatFunc ℚ)
    (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))).symm h1
  rw [LinearEquiv.symm_apply_apply, map_sum] at h2
  exact h2

/-- **The antipode on the generators.**  The antipode `S` of `U_h(𝔤)`, extended to the field of
fractions, takes `φ (S x)` back to `φ x` for `x = E_i`, `F_i`, `K_i`: the comparison
homomorphism carries the antipode of `U_q(𝔤)` to the inverse of the antipode of `U_h(𝔤)`, the
antipode of the opposite coproduct. -/
theorem toHadic_antipode_generators (i : I) :
    (UhB.antipode k C 1).baseChange (FractionRing k⟦X⟧) (toHadic k C (HopfAlgebra.antipode
        (RatFunc ℚ) (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i))) =
      toHadic k C (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) ∧
    (UhB.antipode k C 1).baseChange (FractionRing k⟦X⟧) (toHadic k C (HopfAlgebra.antipode
        (RatFunc ℚ) (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i))) =
      toHadic k C (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) ∧
    (UhB.antipode k C 1).baseChange (FractionRing k⟦X⟧) (toHadic k C (HopfAlgebra.antipode
        (RatFunc ℚ) (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          (Finsupp.single i 1)))) =
      toHadic k C (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (Finsupp.single i 1)) := by
  have hK : toHadic k C (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      (Finsupp.single i (-1))) = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
        (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) := by
    rw [toHadic_K_single_int k C i (-1), zpow_neg, zpow_one]
  refine ⟨?_, ?_, ?_⟩
  · have h : HopfAlgebra.antipode (RatFunc ℚ)
        (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
        -(E _ _ _ i * K _ _ _ (Finsupp.single i (-1))) := by
      rw [Uq.antipode_apply, Uq.antipode_E, MulOpposite.unop_op, LatticeDatum.rootLattice_root,
        ← Finsupp.single_neg]
    rw [h, map_neg, map_mul, toHadic_E k C i, hK, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      map_neg, LinearMap.baseChange_tmul, UhB.antipode_mul, UhB.antipode_K_inv, UhB.antipode_E,
      mul_neg, ← mul_assoc, Units.mul_inv, one_mul, TensorProduct.tmul_neg, neg_neg]
  · have h : HopfAlgebra.antipode (RatFunc ℚ)
        (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
        -(K _ _ _ (Finsupp.single i 1) * F _ _ _ i) := by
      rw [Uq.antipode_apply, Uq.antipode_F, MulOpposite.unop_op, LatticeDatum.rootLattice_root]
    rw [h, map_neg, map_mul, toHadic_F k C i, toHadic_K_single k C i,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_neg, LinearMap.baseChange_tmul,
      UhB.antipode_mul, UhB.antipode_K, UhB.antipode_F, neg_mul, mul_assoc, Units.mul_inv,
      mul_one, TensorProduct.tmul_neg, neg_neg]
  · have h : HopfAlgebra.antipode (RatFunc ℚ)
        (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
        K _ _ _ (Finsupp.single i (-1)) := by
      rw [Uq.antipode_apply, Uq.antipode_K, MulOpposite.unop_op, ← Finsupp.single_neg]
    rw [h, hK, LinearMap.baseChange_tmul, UhB.antipode_K_inv, toHadic_K_single k C i]

/-- **The antipode.**  The antipode `S` of `U_h(𝔤)`, extended to the field of fractions, takes
`φ (S x)` back to `φ x` for every `x` in `U_q(𝔤)`: the comparison homomorphism carries the
antipode of `U_q(𝔤)` to the inverse of the antipode of `U_h(𝔤)`, which is the antipode for the
opposite coproduct.  With `toHadic_counit` and `toHadic_comul_bialgebraCop` this makes the
comparison homomorphism a homomorphism of Hopf algebras, once `U_q(𝔤)` carries the coproduct
written in the order of `U_h(𝔤)`. -/
theorem toHadic_antipode
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    (UhB.antipode k C 1).baseChange (FractionRing k⟦X⟧)
        (toHadic k C (HopfAlgebra.antipode (RatFunc ℚ) x)) = toHadic k C x := by
  -- the left side is a ring homomorphism in `x`, semilinear and equal to `φ` on the generators
  let T : (FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1)ᵐᵒᵖ →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1 :=
    { toFun := fun a => (UhB.antipode k C 1).baseChange (FractionRing k⟦X⟧) a.unop
      map_one' := by rw [MulOpposite.unop_one, UhB.baseChange_antipode_one]
      map_mul' := fun a b => by rw [MulOpposite.unop_mul, UhB.baseChange_antipode_mul]
      map_zero' := by rw [MulOpposite.unop_zero, map_zero]
      map_add' := fun a b => by rw [MulOpposite.unop_add, map_add] }
  let f : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1 :=
    T.comp ((toHadic k C).op.comp
      (Uq.antipode (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).toRingHom)
  have hf : ∀ y, f y = (UhB.antipode k C 1).baseChange (FractionRing k⟦X⟧)
      (toHadic k C (HopfAlgebra.antipode (RatFunc ℚ) y)) := fun y => by
    rw [Uq.antipode_apply]
    rfl
  have h : f = toHadic k C := by
    refine ringHom_ext_rootLattice_of_semilinear (IsHadicEmbedding.fieldHom k) (fun c y => ?_)
      (toHadic_smul k C) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · rw [hf, hf, map_smul, toHadic_smul, map_smul]
    · rw [hf]
      exact (toHadic_antipode_generators k C i).1
    · rw [hf]
      exact (toHadic_antipode_generators k C i).2.1
    · rw [hf]
      exact (toHadic_antipode_generators k C i).2.2
  rw [← hf, h]

/-! ### Injectivity -/

/-- The comparison homomorphism is injective for a Cartan datum of finite type, such as the
datum of a simple Lie algebra: it is the embedding of the source. -/
theorem toHadic_injective [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) :
    Function.Injective (toHadic k C) :=
  UhB.ofUq_comp_fieldChange_injective IsHadicEmbedding.map_fieldHom_genericParameter hC _

/-- **The source's setting.**  For `𝔤 = 𝔰𝔩₃` over the complex numbers the comparison
homomorphism `U_q(𝔰𝔩₃) → Frac ℂ⟦h⟧ ⊗ U_h(𝔰𝔩₃)` is injective. -/
theorem toHadic_complex_sl3_injective :
    Function.Injective (toHadic ℂ (CartanDatum.typeA 2)) :=
  toHadic_injective ℂ (CartanDatum.typeA 2) Sl3Vector.isFiniteType_typeA_two

/-! ### Embeddings of `U_q(𝔤)` into the `h`-adic quantum group -/

/-- The comparison homomorphism carries the antipode `Uq.antipodeCop` of `U_q(𝔤)`, the antipode
for the coproduct written in the order of `U_h(𝔤)`, to the antipode of `U_h(𝔤)`. -/
theorem toHadic_antipodeCop
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    (UhB.antipode k C 1).baseChange (FractionRing k⟦X⟧) (toHadic k C x) =
      toHadic k C
        (antipodeCop (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) x) := by
  have h := toHadic_antipode k C
    (antipodeCop (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) x)
  rw [antipode_antipodeCop] at h
  exact h

/-- **The comparison homomorphism is an embedding.**  For a Cartan datum of finite type, such
as the datum of a simple Lie algebra, the comparison homomorphism `Uq.toHadic`, with
`E_i ↦ 1 ⊗ E_i` and `F_i ↦ 1 ⊗ F_i`, is an embedding of `U_q(𝔤)` into the `h`-adic quantum
group. -/
theorem isHadicEmbedding_toHadic [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) :
    IsHadicEmbedding k C (toHadic k C) where
  injective := toHadic_injective k C hC
  map_smul := toHadic_smul k C
  map_K := toHadic_K_single k C
  counit := toHadic_counit k C
  comul := fun x _ y z h => toHadic_comul_bialgebraCop k C x Finset.univ y z h
  antipode := toHadic_antipodeCop k C
  lusztig := fun _ hx => toHadic_mem_range_of_mem_lusztigForm k C hx

/-- **Existence.**  For a Cartan datum of finite type there is an embedding of `U_q(𝔤)` into
the `h`-adic quantum group with `E_i ↦ 1 ⊗ E_i` and `F_i ↦ 1 ⊗ F_i`. -/
theorem exists_isHadicEmbedding [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) :
    ∃ φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1,
      IsHadicEmbedding k C φ ∧
      (∀ i, φ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
        (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.E k C 1 i) ∧
      ∀ i, φ (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
        (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.F k C 1 i :=
  ⟨toHadic k C, isHadicEmbedding_toHadic k C hC, toHadic_E k C, toHadic_F k C⟩

/-- **The source's setting.**  For `𝔤 = 𝔰𝔩₃` over the complex numbers the comparison
homomorphism is an embedding of `U_q(𝔰𝔩₃)` into `Frac ℂ⟦h⟧ ⊗ U_h(𝔰𝔩₃)`. -/
theorem isHadicEmbedding_complex_sl3 :
    IsHadicEmbedding ℂ (CartanDatum.typeA 2) (toHadic ℂ (CartanDatum.typeA 2)) :=
  isHadicEmbedding_toHadic ℂ (CartanDatum.typeA 2) Sl3Vector.isFiniteType_typeA_two

variable {k C}

/-- An embedding sends `K_i` to `1 ⊗ e^{h d_i H_i}`, the sum of the exponential series of
`h d_i H_i`. -/
theorem IsHadicEmbedding.map_K_eq_exp
    {φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1} (hφ : IsHadicEmbedding k C φ) (i : I) :
    φ (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
        Hadic.exp k ((C.d i • (X : k⟦X⟧)) • UhB.H k C 1 i) := by
  rw [hφ.map_K, UhB.K_eq_exp, mul_smul_comm, mul_one]

/-- An embedding sends `K_i⁻¹ = K_(-α_i)` to `1 ⊗ K_i⁻¹`, which is `1 ⊗ e^{-h d_i H_i}`. -/
theorem IsHadicEmbedding.map_K_neg
    {φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1} (hφ : IsHadicEmbedding k C φ) (i : I) :
    φ (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i (-1))) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) := by
  have h1 : K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i (-1)) *
      K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1) = 1 := by
    rw [K_mul_K, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, K_zero]
  have h2 := congrArg φ h1
  rw [map_mul, map_one, hφ.map_K] at h2
  have h3 : (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (UhB.K k C 1 i : UhB k C 1) *
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Units.mul_inv,
      Algebra.TensorProduct.one_def]
  rw [← mul_one (φ _), ← h3, ← mul_assoc, h2, one_mul]

/-- An embedding sends a scalar `c` of `ℚ(q)` to `c(e^h) ⊗ 1`. -/
theorem IsHadicEmbedding.map_algebraMap
    {φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1} (hφ : IsHadicEmbedding k C φ) (c : RatFunc ℚ) :
    φ (algebraMap (RatFunc ℚ) _ c) = IsHadicEmbedding.fieldHom k c ⊗ₜ[k⟦X⟧] (1 : UhB k C 1) := by
  rw [Algebra.algebraMap_eq_smul_one, hφ.map_smul, map_one, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- An embedding sends the scalar `q` to `e^h ⊗ 1`, the exponential series. -/
theorem IsHadicEmbedding.map_algebraMap_X
    {φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1} (hφ : IsHadicEmbedding k C φ) :
    φ (algebraMap (RatFunc ℚ) _ RatFunc.X) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (PowerSeries.exp k) ⊗ₜ[k⟦X⟧] (1 : UhB k C 1) := by
  rw [hφ.map_algebraMap, isHadicEmbedding_fieldHom_X]

/-- The counit of `U_h(𝔤)`, extended to the field of fractions, vanishes on the image of `E_i`
under an embedding. -/
theorem IsHadicEmbedding.counit_map_E
    {φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1} (hφ : IsHadicEmbedding k C φ) (i : I) :
    Hadic.fracMap k (UhB.counit k C 1)
      (φ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i)) = 0 := by
  have h : (bialgebraCop (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).counit
      (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) = 0 := Uq.counit_E i
  refine (hφ.counit _).trans ?_
  rw [h, map_zero, TensorProduct.zero_tmul]

/-- The image of `E_i` under an embedding is skew-primitive in the extension of scalars of
`U_h(𝔤)`: its coproduct is `φ E_i ⊗̂ 1 + K_i ⊗̂ φ E_i`. -/
theorem IsHadicEmbedding.comul_map_E
    {φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1} (hφ : IsHadicEmbedding k C φ) (i : I) :
    Hadic.fracMap k (UhB.comul k C 1)
        (φ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i)) =
      Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1))
          (φ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i)) +
        Hadic.fracMap k (Hadic.inl k (UhB k C 1) (UhB k C 1))
            ((1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (UhB.K k C 1 i : UhB k C 1)) *
          Hadic.fracMap k (Hadic.inr k (UhB k C 1) (UhB k C 1))
            (φ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i)) := by
  have h := hφ.comul (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) 2
    ![E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i,
      K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)]
    ![1, E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i]
    (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (Uq.comulOp_E i).trans (by rw [LatticeDatum.rootLattice_root]))
  rw [Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one, hφ.map_K] at h
  exact h

/-- Two embeddings with the same values on the generators `E_i` and `F_i` are equal. -/
theorem IsHadicEmbedding.ext_of_E_F
    {φ ψ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1} (hφ : IsHadicEmbedding k C φ)
    (hψ : IsHadicEmbedding k C ψ)
    (hE : ∀ i, φ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      ψ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i))
    (hF : ∀ i, φ (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      ψ (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i)) : φ = ψ :=
  ringHom_ext_rootLattice_of_semilinear (IsHadicEmbedding.fieldHom k) hφ.map_smul hψ.map_smul hE hF
    (fun i => (hφ.map_K i).trans (hψ.map_K i).symm)

/-- An embedding with `E_i ↦ 1 ⊗ E_i` and `F_i ↦ 1 ⊗ F_i` is the comparison homomorphism
`Uq.toHadic`. -/
theorem IsHadicEmbedding.eq_toHadic
    {φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1} (hφ : IsHadicEmbedding k C φ)
    (hE : ∀ i, φ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.E k C 1 i)
    (hF : ∀ i, φ (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] UhB.F k C 1 i) : φ = toHadic k C :=
  Uq.eq_toHadic k C φ hφ.map_smul hE hF hφ.map_K

variable (k C)

/-- **Not an embedding: the generators exchanged.**  In rank one the comparison homomorphism
after the Chevalley involution, which exchanges `E` and `F` and inverts `K`, is an injective
semilinear ring homomorphism, but it sends `K` to `1 ⊗ e^{-h d H}`: it is not an embedding of
`U_q(𝔤)` into the `h`-adic quantum group. -/
theorem not_isHadicEmbedding_comp_chevalleyInvolution [Subsingleton I] (i : I) :
    ¬ IsHadicEmbedding k C ((toHadic k C).comp
      (chevalley (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice C)).toAlgHom.toRingHom) := by
  intro h
  have h1 := h.map_K i
  have h2 : chevalley (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i (-1)) :=
    (chevalleyHom_K (Finsupp.single i 1)).trans
        (congrArg _ (Finsupp.single_neg i 1).symm)
  have h3 : toHadic k C (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
      (Finsupp.single i (-1))) = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧]
        (((UhB.K k C 1 i)⁻¹ : (UhB k C 1)ˣ) : UhB k C 1) := by
    rw [toHadic_K_single_int k C i (-1), zpow_neg, zpow_one]
  have h4 : toHadic k C (chevalley (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C) (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (Finsupp.single i 1))) = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (UhB.K k C 1 i : UhB k C 1) :=
    h1
  rw [h2, h3] at h4
  exact UhB.one_tmul_K_ne_one_tmul_K_inv k C 1 (by rw [map_one]; exact one_ne_zero) i h4.symm

/-- **Not an embedding: another normalisation.**  In rank one there is a ring homomorphism
`ψ : U_q(𝔤) → Frac k⟦h⟧ ⊗ U_h(𝔤)` that is semilinear over `q ↦ e^h` and has `ψ K = 1 ⊗ K`,
namely the one with `ψ E = E / (e^h - e^{-h})` and `ψ F = (e^h - e^{-h}) F`, which does not send
Lusztig's form into `1 ⊗ U_h(𝔤)`: it is not an embedding of `U_q(𝔤)` into the `h`-adic quantum
group. -/
theorem exists_semilinear_not_isHadicEmbedding [Subsingleton I] (i : I) :
    ∃ ψ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →+*
        FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C 1,
      (∀ (c : RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)),
        ψ (c • x) = IsHadicEmbedding.fieldHom k c • ψ x) ∧
      (∀ j, ψ (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (Finsupp.single j 1)) = (1 : FractionRing k⟦X⟧) ⊗ₜ[k⟦X⟧] (UhB.K k C 1 j : UhB k C 1)) ∧
      ¬ IsHadicEmbedding k C ψ := by
  obtain ⟨Ψ, hE, -, hK⟩ := exists_algHom_smul (k := RatFunc ℚ) (q := genericParameter ℚ)
    (R := RootDatum.rootLattice C) (fun _ => (RatFunc.X - (RatFunc.X)⁻¹ : RatFunc ℚ)⁻¹)
    (fun _ => RatFunc.X - (RatFunc.X)⁻¹)
    (fun _ => inv_mul_cancel₀ UhB.ratFuncX_sub_inv_ne_zero)
  refine ⟨(toHadic k C).comp Ψ.toRingHom, fun c x => ?_, fun j => ?_, fun h => ?_⟩
  · exact (congrArg (toHadic k C) (map_smul Ψ c x)).trans (toHadic_smul k C c _)
  · exact (congrArg (toHadic k C) (hK _)).trans (toHadic_K_single k C j)
  · obtain ⟨u, hu⟩ := h.lusztig _ (E_mem_lusztigForm (A := laurentSubalgebra ℤ ℚ)
      (q := genericParameter ℚ) (R := RootDatum.rootLattice C) i)
    exact toHadic_inv_smul_E_not_mem_range k C i
      ⟨u, (congrArg (toHadic k C) (hE i)).symm.trans hu⟩

end Uq

end QuantumGroup
