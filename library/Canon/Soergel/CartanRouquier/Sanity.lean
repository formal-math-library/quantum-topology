import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Canon.RepresentationTheory.Soergel.PolynomialRing
import Canon.Soergel.CartanRouquier
import Canon.Soergel.Bimodule
import Canon.RingTheory.BottSamelsonBimodule
import Canon.Lemmas.Checks.StandardBimodule
import Canon.Lemmas.Soergel.Monoidal
import Canon.Lemmas.Soergel.Cartan.Summands
import Canon.Lemmas.Soergel.Cartan.Words
import Canon.Models.SoergelDC1A2

/-!
# Tests for Soergel bimodules and Rouquier complexes of a realization

* Any realization: linear forms move by `γ ↦ γ - ⟨α_s^∨, γ⟩ α_s`, the reflection is the action
  of `s` on `Sym(h*)`; in type `B_2` the geometric realization, with `√2`, is the Cartan one after
  rescaling a root; the complex with the unit map halved is isomorphic.

* The symmetric group permuting the coordinates of `kⁿ`: the complexes are those of Elias and
  Hogancamp (`Soergel.rouquierEH`).

* Simple reflections: the root of the reflection changes sign, the others follow the Cartan
  matrix (tested on `B_2`, where the two off-diagonal entries differ), and reflections are
  involutions; the type `A_2` reflections satisfy the braid relation.
* `B_s`: `1 ⊗ 1` has degree `-1`; `α ⊗ 1` and `1 ⊗ α` differ, `α² ⊗ 1 = 1 ⊗ α²`.
* The letters: terms, degrees and differentials, with composite of the two differentials `2 α`.
* Words: empty word, first letter; `F_s F_s⁻¹ ≃ R ≃ F_s⁻¹ F_s`; moved by minus the exponent sum,
  a word is the product of its moved letters, with `R(±1)` in degree zero, and moved also in
  internal degree the letters are those of Hogancamp and Mellit.
* Bott–Samelson bimodules see the order of their letters (two letters of type `A_2`).
* Complexes of Soergel bimodules: `R` is one; an unbounded complex, an infinite sum and `R` with its
  right action twisted by a reflection are not.
-/

namespace Soergel

namespace CartanRouquierTests

open TensorProduct MvPolynomial QuantumGroup

/-- The datum of type `A_1`. -/
def datumA1 : CartanDatum (Fin 1) where
  cartan := !![2]
  d := fun _ => 1
  cartan_diag := by decide
  cartan_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all
  d_pos := by decide
  symm := by decide

/-- The datum of type `A_2`. -/
def datumA2 : CartanDatum (Fin 2) where
  cartan := !![2, -1; -1, 2]
  d := fun _ => 1
  cartan_diag := by decide
  cartan_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all
  d_pos := by decide
  symm := by decide

/-- The datum of type `B_2` with `a 0 1 = -2` and `a 1 0 = -1`. -/
def datumB2 : CartanDatum (Fin 2) where
  cartan := !![2, -2; -1, 2]
  d := ![1, 2]
  cartan_diag := by decide
  cartan_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all
  d_pos := by decide
  symm := by decide

/-- The empty datum. -/
def datumEmpty : CartanDatum (Fin 0) where
  cartan := 0
  d := fun _ => 1
  cartan_diag := by decide
  cartan_nonpos i := i.elim0
  d_pos := by decide
  symm := by decide

section Realization

variable {k : Type} [Field k] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k))

/-- A linear form as a polynomial. -/
noncomputable def linearPoly : Module.Dual k (Fin n → k) →ₗ[k] MvPolynomial (Fin n) k :=
  (Pi.basisFun k (Fin n)).dualBasis.constr k X

/-- A linear form `γ` goes to `γ - ⟨α_s^∨, γ⟩ α_s`. -/
theorem rootReflection_linearPoly (s : B) (γ : Module.Dual k (Fin n → k)) :
    rootReflection k P s (linearPoly γ) =
      linearPoly γ - γ (P.coroot s) • linearPoly (P.root s) := by
  have hlin : ∀ δ : Module.Dual k (Fin n → k),
      linearPoly δ = ∑ j, δ (Pi.single j 1) • (X j : MvPolynomial (Fin n) k) := fun δ => by
    rw [linearPoly, Module.Basis.constr_apply_fintype]
    simp [Module.Basis.equivFun_apply]
  have hγ : γ (P.coroot s) = ∑ j, γ (Pi.single j 1) * P.coroot s j := by
    conv_lhs => rw [pi_eq_sum_univ' (P.coroot s)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hlin γ, hlin (P.root s), hγ, map_sum]
  simp only [map_smul, rootReflection, aeval_X, smul_sub, smul_smul, Finset.sum_sub_distrib,
    ← Finset.sum_smul]
  rfl

/-- The reflection is the action of `s` on the symmetric algebra of `h*`, read in the coordinate
functions. -/
theorem rootReflection_eq_polynomialAction {G : Type*} [Group G] (cs : CoxeterSystem W G) (s : B)
    (r : SymmetricAlgebra k (Module.Dual k (Fin n → k))) :
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin n)).dualBasis
        (P.polynomialAction cs (cs.simple s) r) =
      rootReflection k P s
        (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin n)).dualBasis r) := by
  let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin n)).dualBasis
  have he : ∀ γ, e (SymmetricAlgebra.ι k _ γ) = linearPoly γ := fun γ =>
    SymmetricAlgebra.lift_ι_apply _ _
  suffices h : e.toAlgHom.comp (P.polynomialAction cs (cs.simple s)).toAlgHom =
      (rootReflection k P s).comp e.toAlgHom from AlgHom.congr_fun h r
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun γ => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
  change e (P.polynomialAction cs (cs.simple s) (SymmetricAlgebra.ι k _ γ)) =
    rootReflection k P s (e (SymmetricAlgebra.ι k _ γ))
  rw [he, rootReflection_linearPoly, CoxeterMatrix.Realization.polynomialAction_apply,
    SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, he, ← map_smul, ← map_sub]
  congr 1
  refine LinearMap.ext fun v => ?_
  rw [Representation.dual_apply, CoxeterSystem.inv_simple,
    CoxeterMatrix.Realization.representation_simple, Module.Dual.transpose_apply]
  simp [Module.preReflection_apply, mul_comm]

variable [CharZero k]

/-- The map `R → R ⊗ R` with `1 ↦ ½ (α ⊗ 1 + 1 ⊗ α)`. -/
noncomputable def halfUnit (s : B) :
    ((regular k n).shift 1 (-1)).carrier →ₗ[k] (reflectionBimodule k P s).carrier :=
  let u : ((regular k n).shift 1 (-1)).carrier →ₗ[k] (reflectionBimodule k P s).carrier :=
    reflectionUnit k P s
  (2⁻¹ : k) • u

/-- The complex with the map `1 ↦ ½ (α ⊗ 1 + 1 ⊗ α)` is homotopy equivalent to the inverse
letter. -/
theorem exists_half_cartanNegative (s : B) :
    ∃ (hf : ((regular k n).shift 1 (-1)).IsHom (reflectionBimodule k P s) 1 (halfUnit P s))
      (hd : (reflectionBimodule k P s).d ∘ₗ halfUnit P s +
        halfUnit P s ∘ₗ ((regular k n).shift 1 (-1)).d = 0),
      (cartanNegative k P s).HomotopyEquivalent (BimoduleComplex.cone ((regular k n).shift 1 (-1))
        (reflectionBimodule k P s) (halfUnit P s) hf hd) := by
  obtain ⟨h1, h2, h3⟩ := reflectionUnit_isHom k P s
  let A := (regular k n).shift 1 (-1)
  let Bs := reflectionBimodule k P s
  let u : A.carrier →ₗ[k] Bs.carrier := reflectionUnit k P s
  have hu : halfUnit P s = (2⁻¹ : k) • u := rfl
  have hd0 : Bs.d ∘ₗ u + u ∘ₗ A.d = 0 :=
    BimoduleComplex.comp_add_comp_eq_zero A Bs u (BimoduleComplex.shift_d_eq_zero _ _ _ rfl) rfl
  refine ⟨⟨fun j => ?_, fun j => ?_, fun a b m hm => Submodule.smul_mem _ _ (h3 a b m hm)⟩, ?_, ?_⟩
  · rw [hu, LinearMap.smul_comp, LinearMap.comp_smul]
    exact congrArg _ (h1 j)
  · rw [hu, LinearMap.smul_comp, LinearMap.comp_smul]
    exact congrArg _ (h2 j)
  · rw [hu, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_add, hd0, smul_zero]
  let f : A.carrier × Bs.carrier →ₗ[k] A.carrier × Bs.carrier :=
    LinearMap.id.prodMap ((2⁻¹ : k) • LinearMap.id)
  let g : A.carrier × Bs.carrier →ₗ[k] A.carrier × Bs.carrier :=
    LinearMap.id.prodMap ((2 : k) • LinearMap.id)
  refine ⟨f, g, 0, 0, ⟨fun j => ?_, fun j => ?_, fun a b m hm => ?_⟩, ?_,
    ⟨fun j => ?_, fun j => ?_, fun a b m hm => ?_⟩, ?_,
    ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ _ => zero_mem _⟩,
    ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ _ => zero_mem _⟩, ?_, ?_⟩
  all_goals try refine LinearMap.ext fun (m : A.carrier × Bs.carrier) => ?_
  · exact Prod.ext rfl (map_smul (Bs.xl j) _ _).symm
  · exact Prod.ext rfl (map_smul (Bs.xr j) _ _).symm
  · rw [add_zero]
    exact ⟨hm.1, Submodule.smul_mem _ _ hm.2⟩
  · refine Prod.ext rfl ?_
    change (2⁻¹ : k) • (u m.1 + Bs.d m.2) = (2⁻¹ : k) • u m.1 + Bs.d ((2⁻¹ : k) • m.2)
    rw [map_smul, smul_add]
  · exact Prod.ext rfl (map_smul (Bs.xl j) _ _).symm
  · exact Prod.ext rfl (map_smul (Bs.xr j) _ _).symm
  · rw [add_zero]
    exact ⟨hm.1, Submodule.smul_mem _ _ hm.2⟩
  · refine Prod.ext rfl ?_
    change (2 : k) • ((2⁻¹ : k) • u m.1 + Bs.d m.2) = u m.1 + Bs.d ((2 : k) • m.2)
    rw [map_smul, smul_add, smul_smul, mul_inv_cancel₀ (two_ne_zero' k), one_smul]
  · change g (f m) - m = _
    simp only [LinearMap.comp_zero, LinearMap.zero_comp, LinearMap.add_apply, LinearMap.zero_apply,
      add_zero]
    exact sub_eq_zero.2 (Prod.ext rfl (by
      change (2 : k) • (2⁻¹ : k) • m.2 = m.2
      rw [smul_smul, mul_inv_cancel₀ (two_ne_zero' k), one_smul]))
  · change f (g m) - m = _
    simp only [LinearMap.comp_zero, LinearMap.zero_comp, LinearMap.add_apply, LinearMap.zero_apply,
      add_zero]
    exact sub_eq_zero.2 (Prod.ext rfl (by
      change (2⁻¹ : k) • (2 : k) • m.2 = m.2
      rw [smul_smul, inv_mul_cancel₀ (two_ne_zero' k), one_smul]))

end Realization

section Permutation

variable {k : Type} [Field k] {n : ℕ} {W : CoxeterMatrix (Fin (n - 1))}
  {P : W.Realization k (Fin n → k)}
  (hc : ∀ i, P.coroot i = Pi.single (lo n i) 1 - Pi.single (hi n i) 1)
  (hr : ∀ i v, P.root i v = v (lo n i) - v (hi n i))

include hr in
/-- The root of a neighbour transposition is the difference of the two variables. -/
theorem rootPoly_permutation (i : Fin (n - 1)) :
    rootPoly k P i = X (lo n i) - X (hi n i) := by
  simp [rootPoly, hr, Pi.single_apply, sub_smul, Finset.sum_sub_distrib]

include hc hr in
/-- The simple reflections of the symmetric group exchange neighbouring variables. -/
theorem rootReflection_permutation (i : Fin (n - 1)) :
    rootReflection k P i = swapVar k n i := by
  have hne : lo n i ≠ hi n i := by simp [lo, hi, Fin.ext_iff]
  refine algHom_ext fun j => ?_
  rw [rootReflection, aeval_X, rootPoly_permutation hr, hc, swapVar, rename_X]
  by_cases h1 : j = lo n i
  · subst h1
    simp [hne]
  by_cases h2 : j = hi n i
  · subst h2
    simp [h1]
  · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne]

include hc hr in
/-- The complex of a neighbour transposition is that of a positive crossing. -/
theorem cartanPositive_permutation (i : Fin (n - 1)) :
    cartanPositive k P i = positiveEH k n i := by
  have key : ∀ (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (_ : σ = swapVar k n i)
      (hσ : IsDegreePreserving σ)
      (f : (fixedTensor σ hσ).carrier →ₗ[k] ((regular k n).shift (-1) 1).carrier)
      (_ : f = (Algebra.TensorProduct.lmul' (fixedPoly σ)
        (S := MvPolynomial (Fin n) k)).toLinearMap.restrictScalars k) (hf) (hd),
      BimoduleComplex.cone (fixedTensor σ hσ) ((regular k n).shift (-1) 1) f hf hd =
        positiveEH k n i := by
    rintro _ rfl hσ _ rfl hf hd
    rfl
  exact key _ (rootReflection_permutation hc hr i) _ _ rfl _ _

variable [CharZero k]

include hc hr in
/-- The complex of the inverse of a neighbour transposition is that of a negative crossing. -/
theorem cartanNegative_permutation (i : Fin (n - 1)) :
    (cartanNegative k P i).HomotopyEquivalent (negativeEH k n i) := by
  obtain ⟨hf, hd, h⟩ := exists_half_cartanNegative P i
  have key : ∀ (σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k) (_ : σ = swapVar k n i)
      (hσ : IsDegreePreserving σ) (f : ((regular k n).shift 1 (-1)).carrier →ₗ[k]
        (fixedTensor σ hσ).carrier)
      (_ : ∀ x : MvPolynomial (Fin n) k, f x = (x ⊗ₜ[fixedPoly σ] (1 : MvPolynomial (Fin n) k)) *
        (X (lo n i) ⊗ₜ[fixedPoly σ] 1 - 1 ⊗ₜ[fixedPoly σ] X (hi n i)))
      (hf) (hd), BimoduleComplex.cone ((regular k n).shift 1 (-1)) (fixedTensor σ hσ) f hf hd =
        negativeEH k n i := by
    rintro _ rfl hσ f hfx hf hd
    obtain rfl : f = unitMap k n i := LinearMap.ext hfx
    rfl
  have e := rootReflection_permutation hc hr i
  rw [← key _ e _ _ (fun x => ?_) hf hd]
  · exact h
  have hs : (X (lo n i) + X (hi n i) : MvPolynomial (Fin n) k) ∈
      fixedPoly (rootReflection k P i) := by
    rw [e]
    exact X_add_X_mem_invariants k n i
  have h1 := fixed_tmul_one k P hs
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add] at h1
  change (2⁻¹ : k) • ((x ⊗ₜ[fixedPoly (rootReflection k P i)] (1 : MvPolynomial (Fin n) k)) *
    rootUnitElement k P i) = _
  rw [rootUnitElement, rootPoly_permutation hr, ← mul_smul_comm]
  congr 1
  rw [inv_smul_eq_iff₀ (two_ne_zero' k), two_smul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  linear_combination (exp := 1) -h1

/-- For the symmetric group that permutes the coordinates of `kᵐ⁺¹`, with the coroots
`e_i - e_(i+1)` and the roots `x_i - x_(i+1)`, the Rouquier complex of a word is, up to homotopy
equivalence, the complex of Elias and Hogancamp of the braid word. -/
theorem exists_rouquierCartan_homotopyEquivalent_rouquierEH (k : Type) [Field k] [CharZero k]
    (m : ℕ) :
    ∃ P : (CoxeterMatrix.A m).Realization k (Fin (m + 1) → k),
      (∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1) ∧
      (∀ i v, P.root i v = v i.castSucc - v i.succ) ∧
      ∀ w, (rouquierCartan k P w).HomotopyEquivalent (rouquierEH k (m + 1) w) := by
  refine ⟨SoergelDC1A2.dcRealization k m, fun _ => rfl, fun _ _ => rfl, fun w => ?_⟩
  have hc : ∀ i, (SoergelDC1A2.dcRealization k m).coroot i =
      Pi.single (lo (m + 1) i) 1 - Pi.single (hi (m + 1) i) 1 := fun _ => rfl
  have hr : ∀ i v, (SoergelDC1A2.dcRealization k m).root i v =
      v (lo (m + 1) i) - v (hi (m + 1) i) := fun _ _ => rfl
  refine BimoduleComplex.HtpyEquiv.homotopyEquivalent ?_
  induction w with
  | nil => exact BimoduleComplex.HtpyEquiv.refl _
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact (BimoduleComplex.htpyEquiv_iff_homotopyEquivalent.2
        (cartanNegative_permutation (n := m + 1) hc hr i)).tensor ih
    · exact BimoduleComplex.HtpyEquiv.tensor
        (cartanPositive_permutation (n := m + 1) hc hr i ▸ BimoduleComplex.HtpyEquiv.refl _) ih

end Permutation

section Geometric

/-- The roots of the geometric representation of type `B_2`, in the basis of coroots. -/
noncomputable def geometricB2Root (t : Fin 2) : Module.Dual ℝ (Fin 2 → ℝ) :=
  ∑ r, (!![2, -√2; -√2, 2] : Matrix (Fin 2) (Fin 2) ℝ) r t •
    (LinearMap.proj r : Module.Dual ℝ (Fin 2 → ℝ))

/-- The reflections of the geometric representation of type `B_2` satisfy its Coxeter relations. -/
theorem isLiftable_geometricB2 :
    datumB2.coxeterMatrix.IsLiftable fun s : Fin 2 => Module.preReflection
      (Pi.single s (1 : ℝ) : Fin 2 → ℝ) (geometricB2Root s) := by
  intro s t
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, pow_two, h2]
  have h4 : √2 ^ 4 = 4 := by rw [pow_succ, h3, mul_assoc, h2]; norm_num
  have h5 : √2 ^ 5 = 4 * √2 := by rw [pow_succ, h4]
  have h6 : √2 ^ 6 = 8 := by rw [pow_succ, h5, mul_assoc, h2]; norm_num
  have h7 : √2 ^ 7 = 8 * √2 := by rw [pow_succ, h6]
  have h8 : √2 ^ 8 = 16 := by rw [pow_succ, h7, mul_assoc, h2]; norm_num
  refine LinearMap.ext fun v => funext fun j => ?_
  fin_cases s <;> fin_cases t <;> fin_cases j <;>
    simp [QuantumGroup.CartanDatum.coxeterMatrix, datumB2, pow_succ, Module.preReflection_apply,
      geometricB2Root,
      Fin.sum_univ_two] <;> ring_nf <;>
    simp only [h3, h4, h5, h6, h7, h8, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] <;> ring

/-- The geometric realization of type `B_2`: the coroots are a basis and `⟨α_s^∨, α_t⟩` is
`-2 cos (π / m_st)`. -/
noncomputable def geometricB2 : datumB2.coxeterMatrix.Realization ℝ (Fin 2 → ℝ) where
  coroot s := Pi.single s 1
  root := geometricB2Root
  root_coroot s := by fin_cases s <;> simp [geometricB2Root, Fin.sum_univ_two]
  isLiftable := isLiftable_geometricB2
  twoColorQuantum_eq_zero s t hst _ := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | skip
    all_goals
      simp [QuantumGroup.CartanDatum.coxeterMatrix, datumB2,
        CoxeterMatrix.Realization.twoColorQuantum, geometricB2Root, Fin.sum_univ_two, h2]
      norm_num

/-- It is the geometric one: its Cartan matrix is `-2 cos (π / m_st)` and its coroots a basis. -/
theorem geometricB2_spec :
    geometricB2.cartanMatrix = datumB2.coxeterMatrix.geometricCartanMatrix ∧
      LinearIndependent ℝ geometricB2.coroot := by
  refine ⟨?_, Pi.linearIndependent_single_one (Fin 2) ℝ⟩
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [CoxeterMatrix.Realization.cartanMatrix, CoxeterMatrix.geometricCartanMatrix, geometricB2,
      geometricB2Root,
      QuantumGroup.CartanDatum.coxeterMatrix, datumB2, Fin.sum_univ_two, Real.cos_pi_div_four] <;>
    ring

/-- In the geometric realization of type `B_2`, `s_0` sends `α_1` to `α_1 + √2 α_0`. -/
theorem rootReflection_geometricB2 :
    rootReflection ℝ geometricB2 0 (rootPoly ℝ geometricB2 1) =
      rootPoly ℝ geometricB2 1 + √2 • rootPoly ℝ geometricB2 0 := by
  simp [rootReflection, rootPoly, geometricB2, geometricB2Root, Fin.sum_univ_two, smul_eq_C_mul]
  ring

/-- In the geometric realization the variables are dual to the coroots: `s_0` moves the first
variable by its root and fixes the second. -/
theorem rootReflection_geometricB2_X :
    rootReflection ℝ geometricB2 0 (X 0) = X 0 - rootPoly ℝ geometricB2 0 ∧
      rootReflection ℝ geometricB2 0 (X 1) = (X 1 : MvPolynomial (Fin 2) ℝ) := by
  constructor <;> simp [rootReflection, geometricB2]

/-- After the second root is multiplied by `√2` the geometric realization of type `B_2` is the
Cartan one. -/
theorem exists_rescale_geometricB2 :
    ∃ φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ, Function.Surjective φ ∧
      ∀ (s : Fin 2) (f : MvPolynomial (Fin 2) ℝ),
        φ (rootReflection ℝ (datumB2.rootRealization ℝ) s f) =
          rootReflection ℝ geometricB2 s (φ f) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    aeval ![rootPoly ℝ geometricB2 0, √2 • rootPoly ℝ geometricB2 1]
  have h0 : φ (X 0) = (2 : ℝ) • X 0 - √2 • X 1 := by
    simp [φ, rootPoly, geometricB2, geometricB2Root, Fin.sum_univ_two, sub_eq_add_neg]
  have h1 : φ (X 1) = (2 * √2) • X 1 - (2 : ℝ) • X 0 := by
    simp [φ, rootPoly, geometricB2, geometricB2Root, Fin.sum_univ_two, smul_add, smul_smul, h2,
      mul_comm √2 (2 : ℝ)]
    abel
  refine ⟨φ, ?_, fun s f => ?_⟩
  · have hr : ∀ j, X j ∈ φ.range := by
      intro j
      fin_cases j
      · exact ⟨X 0 + (2⁻¹ : ℝ) • X 1, by
          change φ (X 0 + (2⁻¹ : ℝ) • X 1) = X 0
          rw [map_add, map_smul, h0, h1, smul_sub, smul_smul, smul_smul,
            show (2⁻¹ : ℝ) * (2 * √2) = √2 by ring, show (2⁻¹ : ℝ) * 2 = 1 by norm_num]
          module⟩
      · exact ⟨(√2 / 2) • X 0 + (√2 / 2) • X 1, by
          change φ ((√2 / 2) • X 0 + (√2 / 2) • X 1) = X 1
          rw [map_add, map_smul, map_smul, h0, h1, smul_sub, smul_sub, smul_smul, smul_smul,
            smul_smul,
            show √2 / 2 * √2 = 1 by linear_combination h2 / 2,
            show √2 / 2 * (2 * √2) = 2 by linear_combination h2]
          module⟩
    intro g
    have : g ∈ φ.range := by
      induction g using MvPolynomial.induction_on with
      | C a => exact ⟨C a, by simp⟩
      | add p q hp hq => exact add_mem hp hq
      | mul_X p j hp => exact mul_mem hp (hr j)
    exact this
  · have hroot : ∀ s t, rootReflection ℝ geometricB2 s (rootPoly ℝ geometricB2 t) =
        rootPoly ℝ geometricB2 t -
          geometricB2.root t (geometricB2.coroot s) • rootPoly ℝ geometricB2 s := fun s t => by
      have h := rootReflection_linearPoly geometricB2 s (geometricB2.root t)
      simpa [rootPoly, linearPoly, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply]
        using h
    refine AlgHom.congr_fun (φ₁ := φ.comp (rootReflection ℝ (datumB2.rootRealization ℝ) s))
      (φ₂ := (rootReflection ℝ geometricB2 s).comp φ) (algHom_ext fun j => ?_) f
    have hφ : ∀ t, φ (X t) =
        (![rootPoly ℝ geometricB2 0, √2 • rootPoly ℝ geometricB2 1] : Fin 2 → _) t :=
      fun t => aeval_X _ _
    have hc : datumB2.cartan = !![2, -2; -1, 2] := rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rootReflection_X, map_sub, map_smul, hφ, hφ]
    fin_cases s <;> fin_cases j <;>
      simp [map_smul, hc, hroot, smul_sub, smul_smul] <;>
      simp [geometricB2, geometricB2Root, Fin.sum_univ_two, smul_smul, h2] <;> module

end Geometric

section General

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : CartanDatum (Fin n))

/-- `s_i α_i = -α_i`. -/
theorem rootReflection_X_self (i : Fin n) :
    rootReflection k (C.rootRealization k) i (X i) = -(X i : MvPolynomial (Fin n) k) := by
  exact Soergel.rootReflection_X_self k C i

/-- A simple reflection is an involution. -/
theorem rootReflection_involutive (i : Fin n) (f : MvPolynomial (Fin n) k) :
    rootReflection k (C.rootRealization k) i (rootReflection k (C.rootRealization k) i f) = f :=
  rootReflection_rootReflection k C i f

/-- The square of the root is fixed. -/
theorem X_mul_X_mem_fixedPoly (i : Fin n) :
    (X i * X i : MvPolynomial (Fin n) k) ∈ fixedPoly (rootReflection k (C.rootRealization k) i) :=
        by
  rw [mem_fixedPoly, map_mul, rootReflection_X_self, neg_mul_neg]

/-- The root itself is not fixed. -/
theorem X_notMem_fixedPoly (i : Fin n) :
    (X i : MvPolynomial (Fin n) k) ∉ fixedPoly (rootReflection k (C.rootRealization k) i) := by
  rw [mem_fixedPoly, rootReflection_X_self]
  intro h
  have h2 : (2 : MvPolynomial (Fin n) k) * X i = 0 := by linear_combination -h
  exact (mul_ne_zero (by norm_num) (X_ne_zero i)) h2

/-- In `B_s` the root does not pass through the tensor sign. -/
theorem X_tmul_one_ne (i : Fin n) :
    (X i : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)]
        (1 : MvPolynomial (Fin n) k) ≠ 1 ⊗ₜ (X i : MvPolynomial (Fin n) k) := by
  intro h
  let φ : MvPolynomial (Fin n) k →ₐ[fixedPoly (rootReflection k (C.rootRealization k) i)]
      MvPolynomial (Fin n) k :=
    { toRingHom := (rootReflection k (C.rootRealization k) i).toRingHom
      commutes' := fun r => mem_fixedPoly.1 r.2 }
  have h2 := congrArg (Algebra.TensorProduct.lift
    (AlgHom.id (fixedPoly (rootReflection k (C.rootRealization k) i)) (MvPolynomial (Fin n) k)) φ
    fun _ _ => Commute.all _ _) h
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one,
    mul_one, one_mul] at h2
  exact X_notMem_fixedPoly C i h2.symm

/-- In `B_s` the square of the root passes through the tensor sign. -/
theorem X_sq_tmul_one (i : Fin n) :
    (X i * X i : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)]
        (1 : MvPolynomial (Fin n) k) = 1 ⊗ₜ (X i * X i : MvPolynomial (Fin n) k) :=
  fixed_tmul_one k (C.rootRealization k) (X_mul_X_mem_fixedPoly C i)

/-- A variable acts from the right on `1 ⊗ 1` in the second factor. -/
theorem reflectionBimodule_xr_one (i j : Fin n) :
    (reflectionBimodule k (C.rootRealization k) i).xr j
        ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)]
          (1 : MvPolynomial (Fin n) k)) =
      (1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)]
        (X j : MvPolynomial (Fin n) k) := by
  change ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)]
    (X j : MvPolynomial (Fin n) k)) * ((1 : MvPolynomial (Fin n) k) ⊗ₜ
      (1 : MvPolynomial (Fin n) k)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- `B_s` is `R ⊗ R` over the polynomials fixed by `s`. -/
theorem reflectionBimodule_eq (i : Fin n) :
    reflectionBimodule k (C.rootRealization k) i =
      fixedTensor (rootReflection k (C.rootRealization k) i)
          (isDegreePreserving_rootReflection k (C.rootRealization k) i) :=
  rfl

/-- The positive letter has `B_s` in homological degree `0` and `R(1)` in degree `1`. -/
theorem cartanPositive_piece (i : Fin n) (a b : ℤ) :
    (cartanPositive k (C.rootRealization k) i).piece a b =
      (if b = 0 then fixedTensorPiece (rootReflection k (C.rootRealization k) i) (a + 1) else
          ⊥).prod
        (if b = 1 then polyPiece k n (a + 1) else ⊥) := by
  change (if b = 0 then fixedTensorPiece (rootReflection k (C.rootRealization k) i) (a + 1) else
      ⊥).prod
    (if b - 1 = 0 then polyPiece k n (a - -1) else ⊥) = _
  rw [sub_neg_eq_add]
  simp only [sub_eq_zero]

/-- The negative letter has `R(-1)` in homological degree `-1` and `B_s` in degree `0`. -/
theorem cartanNegative_piece (i : Fin n) (a b : ℤ) :
    (cartanNegative k (C.rootRealization k) i).piece a b =
      (if b = -1 then polyPiece k n (a - 1) else ⊥).prod
        (if b = 0 then fixedTensorPiece (rootReflection k (C.rootRealization k) i) (a + 1) else ⊥)
            := by
  change (if b - -1 = 0 then polyPiece k n (a - 1) else ⊥).prod
    (if b = 0 then fixedTensorPiece (rootReflection k (C.rootRealization k) i) (a + 1) else ⊥) = _
  simp only [sub_eq_zero]

/-- In the centred normalisation the positive letter has `R(1)` in homological degree `0` and
`B_s` in degree `-1`. -/
theorem cartanPositive_shift_piece (i : Fin n) (a b : ℤ) :
    ((cartanPositive k (C.rootRealization k) i).shift 0 (-1)).piece a b =
      (if b = -1 then fixedTensorPiece (rootReflection k (C.rootRealization k) i) (a + 1) else
          ⊥).prod
        (if b = 0 then polyPiece k n (a + 1) else ⊥) := by
  change (cartanPositive k (C.rootRealization k) i).piece (a - 0) (b - -1) = _
  rw [cartanPositive_piece, sub_zero, sub_neg_eq_add]
  simp only [add_eq_zero_iff_eq_neg, add_eq_right]
  rfl

/-- The differential of the positive letter is the multiplication. -/
theorem cartanPositive_d_tmul (i : Fin n) (f g h : MvPolynomial (Fin n) k) :
    (cartanPositive k (C.rootRealization k) i).d (f ⊗ₜ[fixedPoly
        (rootReflection k (C.rootRealization k) i)] g, h) = (0, f * g) := by
  have hm : reflectionMul k (C.rootRealization k) i (f ⊗ₜ[fixedPoly
      (rootReflection k (C.rootRealization k) i)] g) = f * g :=
    Algebra.TensorProduct.lmul'_apply_tmul (R := fixedPoly
        (rootReflection k (C.rootRealization k) i)) f g
  refine Prod.ext rfl ?_
  change reflectionMul k (C.rootRealization k) i (f ⊗ₜ[fixedPoly
      (rootReflection k (C.rootRealization k) i)] g) + ((1 : ℤ).negOnePow : k) •
      (0 : MvPolynomial (Fin n) k) = _
  rw [smul_zero, add_zero, hm]

/-- The differential of the negative letter sends `1` to `α ⊗ 1 + 1 ⊗ α`. -/
theorem cartanNegative_d_one (i : Fin n) :
    (cartanNegative k (C.rootRealization k) i).d ((1 : MvPolynomial (Fin n) k),
        (0 : MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k (C.rootRealization k) i)]
            MvPolynomial (Fin n) k)) =
      (0, (X i : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)]
          (1 : MvPolynomial (Fin n) k) + 1 ⊗ₜ (X i : MvPolynomial (Fin n) k)) := by
  refine Prod.ext ?_ ?_
  · change (((-1 : ℤ).negOnePow : ℤ) : k) • (0 : MvPolynomial (Fin n) k) = 0
    rw [smul_zero]
  · change ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)]
      (1 : MvPolynomial (Fin n) k)) * rootUnitElement k (C.rootRealization k) i +
      (0 : MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k (C.rootRealization k) i)]
          MvPolynomial (Fin n) k) = _
    rw [add_zero, ← Algebra.TensorProduct.one_def, one_mul, rootUnitElement_rootRealization]
    rfl

/-- Multiplying out the image of `1` gives twice the root, which is not zero. -/
theorem reflectionMul_reflectionUnit_one (i : Fin n) :
    reflectionMul k (C.rootRealization k) i (reflectionUnit k (C.rootRealization k) i 1) = 2 * X i ∧
      reflectionMul k (C.rootRealization k) i (reflectionUnit k (C.rootRealization k) i 1) ≠ 0 := by
  have h : reflectionMul k (C.rootRealization k) i (reflectionUnit k (C.rootRealization k) i 1) = 2
      * X i := by
    change Algebra.TensorProduct.lmul' (fixedPoly (rootReflection k (C.rootRealization k) i))
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ (1 : MvPolynomial (Fin n) k) *
        rootUnitElement k (C.rootRealization k) i) = _
    rw [rootUnitElement_rootRealization]
    rw [map_mul, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    ring
  exact ⟨h, h ▸ mul_ne_zero (by norm_num) (X_ne_zero i)⟩

/-- The empty word gives `R`. -/
theorem rouquierCartan_nil :
    rouquierCartan k (C.rootRealization k) [] = regular k n :=
  rfl

/-- The first letter of a word is the left tensor factor. -/
theorem rouquierCartan_cons (i : Fin n) (w : List (Fin n × Bool)) :
    rouquierCartan k (C.rootRealization k) ((i, true) :: w) =
        (cartanPositive k (C.rootRealization k) i).tensor (rouquierCartan k (C.rootRealization k) w)
            ∧
      rouquierCartan k (C.rootRealization k) ((i, false) :: w) =
        (cartanNegative k (C.rootRealization k) i).tensor (rouquierCartan k (C.rootRealization k) w)
            :=
  ⟨rfl, rfl⟩

/-- The Bott–Samelson bimodule of a word starts with `B_s` of its first letter. -/
theorem cartanBottSamelson_cons (i : Fin n) (w : List (Fin n)) :
    cartanBottSamelson k (C.rootRealization k) [] = regular k n ∧
      cartanBottSamelson k (C.rootRealization k) (i :: w) =
        (reflectionBimodule k (C.rootRealization k) i).tensor
            (cartanBottSamelson k (C.rootRealization k) w) :=
  ⟨rfl, rfl⟩

/-- `R` is a bounded complex of Soergel bimodules. -/
theorem isSoergelComplex_regular : IsSoergelComplex k (C.rootRealization k) (regular k n) := by
  refine ⟨⟨0, fun a b hb => ?_⟩, fun b => ?_⟩
  · change (if b = 0 then polyPiece k n a else ⊥) = ⊥
    rw [if_neg]
    rintro rfl
    simp at hb
  · by_cases hb : b = 0
    · subst hb
      refine ⟨1, fun _ => [], fun _ => 0, fun _ => LinearMap.id, fun _ => LinearMap.id,
        fun _ => ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => ?_⟩,
        fun _ => ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => ?_⟩, fun a x _ => ?_⟩
      · change m ∈ (regular k n).piece (a - 0) (b + 0 - 0)
        rw [sub_zero, add_zero, sub_zero]
        exact hm
      · change m ∈ (regular k n).piece (a - 0) (b - 0) at hm
        rw [sub_zero, sub_zero] at hm
        change m ∈ (regular k n).piece a (b + 0)
        rwa [add_zero]
      · rw [Fin.sum_univ_one]
        rfl
    · refine ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
        fun t => t.elim0, fun a x hx => ?_⟩
      change x ∈ (if b = 0 then polyPiece k n a else ⊥) at hx
      rw [if_neg hb] at hx
      obtain rfl : x = 0 := hx
      simp

/-- A letter followed by the empty word is non-zero in a bidegree where the letter has a
non-zero element of `R`, shown by the constant term of that element. -/
theorem letter_tensor_regular_piece_ne_bot (L : BimoduleComplex k n) (χ : L.carrier →ₗ[k] k)
    (hχ : ∀ j m, χ (L.xr j m) = 0) {a b : ℤ} {m : L.carrier} (hm : m ∈ L.piece a b)
    (h1 : χ m = 1) : (L.tensor (regular k n)).piece a b ≠ ⊥ := by
  let cc : MvPolynomial (Fin n) k →ₗ[k] k := (MvPolynomial.aeval fun _ => (0 : k)).toLinearMap
  let ψ := BimoduleComplex.tensorLift L (regular k n) ((LinearMap.mul k k).compl₁₂ χ cc)
    fun j x (y : MvPolynomial (Fin n) k) => by
      change χ (L.xr j x) * cc y = χ x * cc (X j * y)
      simp [hχ, cc]
  intro h
  have hmem := BimoduleComplex.tmul_mem_piece L (regular k n) hm
    (m' := (1 : MvPolynomial (Fin n) k)) (a' := 0) (b' := 0)
    (show (1 : MvPolynomial (Fin n) k) ∈ (if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥) by
      rw [if_pos rfl]; exact one_mem_polyPiece k n)
  rw [add_zero, add_zero, h] at hmem
  have h0 := congrArg ψ ((Submodule.mem_bot k).1 hmem)
  rw [map_zero] at h0
  change χ m * cc (1 : MvPolynomial (Fin n) k) = 0 at h0
  simp [h1, cc] at h0

/-- Where `R` sits in the complexes of the one-letter words: degree `1` and `-1` when `B_s` is in
degree `0`; `1` has internal degree `-1` in `R(1)` and `1` in `R(-1)`. -/
theorem rouquierCartan_letter_piece_ne_bot (i : Fin n) :
    (rouquierCartan k (C.rootRealization k) [(i, true)]).piece (-1) 1 ≠ ⊥ ∧
      (rouquierCartan k (C.rootRealization k) [(i, false)]).piece 1 (-1) ≠ ⊥ := by
  let B := MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k (C.rootRealization k) i)]
      MvPolynomial (Fin n) k
  let cc : MvPolynomial (Fin n) k →ₗ[k] k := (MvPolynomial.aeval fun _ => (0 : k)).toLinearMap
  let χp : B × MvPolynomial (Fin n) k →ₗ[k] k := cc ∘ₗ LinearMap.snd k _ _
  let χn : MvPolynomial (Fin n) k × B →ₗ[k] k := cc ∘ₗ LinearMap.fst k _ _
  have hp : ((0, 1) : B × MvPolynomial (Fin n) k) ∈
      ((cartanPositive k (C.rootRealization k) i).piece (-1) 1 : Submodule k
          (B × MvPolynomial (Fin n) k)) := by
    refine ⟨Submodule.zero_mem _, ?_⟩
    change (1 : MvPolynomial (Fin n) k) ∈ (if (1 : ℤ) - 1 = 0 then polyPiece k n (-1 - -1) else ⊥)
    simpa using one_mem_polyPiece k n
  have hn : ((1, 0) : MvPolynomial (Fin n) k × B) ∈
      ((cartanNegative k (C.rootRealization k) i).piece 1 (-1) : Submodule k
          (MvPolynomial (Fin n) k × B)) := by
    refine ⟨?_, Submodule.zero_mem _⟩
    change (1 : MvPolynomial (Fin n) k) ∈ (if (-1 : ℤ) - -1 = 0 then polyPiece k n (1 - 1) else ⊥)
    simpa using one_mem_polyPiece k n
  have hcp : ∀ (j : Fin n) (m : B × MvPolynomial (Fin n) k),
      χp ((cartanPositive k (C.rootRealization k) i).xr j m) = 0 := fun j m => by
    change cc (X j * m.2) = 0
    simp [cc]
  have hcn : ∀ (j : Fin n) (m : MvPolynomial (Fin n) k × B),
      χn ((cartanNegative k (C.rootRealization k) i).xr j m) = 0 := fun j m => by
    change cc (X j * m.1) = 0
    simp [cc]
  have h1p : χp ((0, 1) : B × MvPolynomial (Fin n) k) = 1 := by simp [χp, cc]
  have h1n : χn ((1, 0) : MvPolynomial (Fin n) k × B) = 1 := by simp [χn, cc]
  exact ⟨letter_tensor_regular_piece_ne_bot (cartanPositive k (C.rootRealization k) i) χp hcp hp
      h1p,
    letter_tensor_regular_piece_ne_bot (cartanNegative k (C.rootRealization k) i) χn hcn hn h1n⟩

/-- In `B_s` the element `1 ⊗ 1` has internal degree `-1`. -/
theorem one_tmul_one_mem_reflectionBimodule (i : Fin n) :
    (1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)]
        (1 : MvPolynomial (Fin n) k) ∈ (reflectionBimodule k (C.rootRealization k) i).piece (-1) 0
            := by
  change _ ∈ (if (0 : ℤ) = 0 then fixedTensorPiece (rootReflection k (C.rootRealization k) i)
      (-1 + 1) else ⊥)
  rw [if_pos rfl]
  exact Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n,
    by simpa using one_mem_polyPiece k n, rfl⟩

/-- `B_s` is a complex of Soergel bimodules. -/
theorem isSoergelComplex_reflectionBimodule (i : Fin n) :
    IsSoergelComplex k (C.rootRealization k) (reflectionBimodule k (C.rootRealization k) i) :=
  IsSoergelComplex.of_equiv (BimoduleComplex.rightUnitEquiv
      (reflectionBimodule k (C.rootRealization k) i))
    (BimoduleComplex.rightUnitEquiv_isBimodHom (reflectionBimodule k (C.rootRealization k) i))
    (Soergel.isSoergelComplex_regular.reflectionBimodule_tensor i)

/-- The internal shifts of `R` are complexes of Soergel bimodules. -/
theorem isSoergelComplex_regular_shift (m : ℤ) :
    IsSoergelComplex k (C.rootRealization k) ((regular k n).shift m 0) :=
  Soergel.isSoergelComplex_regular.shift m 0

/-- The two-term complex of a letter is a complex of Soergel bimodules. -/
theorem isSoergelComplex_letter (i : Fin n) (e : Bool) :
    IsSoergelComplex k (C.rootRealization k) (rouquierCartan k (C.rootRealization k) [(i, e)]) :=
  isSoergelComplex_rouquierCartan k C [(i, e)]

omit [CharZero k] in
/-- A map to `k` that kills the variables, one on each factor, gives one on the tensor product. -/
theorem exists_counit_tensor (L N : BimoduleComplex k n) (ε : L.carrier →ₗ[k] k)
    (χ : N.carrier →ₗ[k] k) (hr : ∀ j x, ε (L.xr j x) = 0) (hl : ∀ j x, ε (L.xl j x) = 0)
    (hN : ∀ j x, χ (N.xl j x) = 0) {a a' : ℤ} {u : L.carrier} {v : N.carrier}
    (hu : u ∈ L.piece a 0) (hv : v ∈ N.piece a' 0) (h1 : ε u = 1) (h2 : χ v = 1) :
    ∃ (ψ : (L.tensor N).carrier →ₗ[k] k) (w : (L.tensor N).carrier),
      w ∈ (L.tensor N).piece (a + a') 0 ∧ ψ w = 1 ∧ ∀ j x, ψ ((L.tensor N).xl j x) = 0 := by
  let ψ := BimoduleComplex.tensorLift L N ((LinearMap.mul k k).compl₁₂ ε χ)
    fun j x y => by simp [hr, hN]
  have h := BimoduleComplex.tmul_mem_piece L N hu hv
  rw [add_zero] at h
  refine ⟨ψ, BimoduleComplex.tmul L N u v, h, by simp [ψ, h1, h2], fun j x => ?_⟩
  induction x using BimoduleComplex.tensor_induction with
  | tmul m m' => rw [BimoduleComplex.tensor_xl_tmul]; simp [ψ, hl]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- A Bott–Samelson bimodule is non-zero in minus the length of its word, repetitions counted:
the product of the `1 ⊗ 1` is there, and a map to `k` that kills the variables sends it to `1`. -/
theorem exists_counit_cartanBottSamelson : ∀ w : List (Fin n),
    ∃ (χ : (cartanBottSamelson k (C.rootRealization k) w).carrier →ₗ[k] k)
        (v : (cartanBottSamelson k (C.rootRealization k) w).carrier),
      v ∈ (cartanBottSamelson k (C.rootRealization k) w).piece (-(w.length : ℤ)) 0 ∧ χ v = 1 ∧
        ∀ j x, χ ((cartanBottSamelson k (C.rootRealization k) w).xl j x) = 0
  | [] => by
    refine ⟨(MvPolynomial.aeval fun _ => (0 : k)).toLinearMap, (1 : MvPolynomial (Fin n) k), ?_,
      ?_, fun j (x : MvPolynomial (Fin n) k) => ?_⟩
    · change (1 : MvPolynomial (Fin n) k) ∈ (if (0 : ℤ) = 0 then polyPiece k n (-((0 : ℕ) : ℤ)) else
        ⊥)
      simpa using one_mem_polyPiece k n
    · change MvPolynomial.aeval (fun _ => (0 : k)) (1 : MvPolynomial (Fin n) k) = 1
      simp
    · change MvPolynomial.aeval (fun _ => (0 : k)) (X j * x : MvPolynomial (Fin n) k) = 0
      simp
  | i :: w => by
    obtain ⟨χ, v, hv, h1, hx⟩ := exists_counit_cartanBottSamelson w
    let ε : (reflectionBimodule k (C.rootRealization k) i).carrier →ₗ[k] k :=
      (MvPolynomial.aeval fun _ => (0 : k)).toLinearMap ∘ₗ reflectionMul k (C.rootRealization k) i
    have hε : ∀ (t : MvPolynomial (Fin n) k ⊗[fixedPoly (rootReflection k (C.rootRealization k) i)]
        MvPolynomial (Fin n) k) (f g : MvPolynomial (Fin n) k),
        MvPolynomial.aeval (fun _ => (0 : k)) f * MvPolynomial.aeval (fun _ => (0 : k)) g = 0 →
        MvPolynomial.aeval (fun _ => (0 : k)) (Algebra.TensorProduct.lmul'
          (fixedPoly (rootReflection k (C.rootRealization k) i)) ((f ⊗ₜ g) * t)) = 0 := fun t f g h
              => by
      rw [map_mul, Algebra.TensorProduct.lmul'_apply_tmul, map_mul, map_mul, h, zero_mul]
    have h0 : ε ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly
        (rootReflection k (C.rootRealization k) i)]
        (1 : MvPolynomial (Fin n) k)) = 1 := by
      change MvPolynomial.aeval (fun _ => (0 : k)) (Algebra.TensorProduct.lmul'
        (fixedPoly (rootReflection k (C.rootRealization k) i)) _) = 1
      rw [Algebra.TensorProduct.lmul'_apply_tmul]
      simp
    have h := exists_counit_tensor (reflectionBimodule k (C.rootRealization k) i)
        (cartanBottSamelson k (C.rootRealization k) w) ε χ
      (fun j x => hε x 1 (X j) (by simp)) (fun j x => hε x (X j) 1 (by simp)) hx
      (one_tmul_one_mem_reflectionBimodule C i) hv h0 h1
    rw [show (-1 : ℤ) + -(w.length : ℤ) = -(((i :: w).length : ℕ) : ℤ) by simp] at h
    exact h

/-- A Bott–Samelson bimodule of a doubled letter has a non-zero part of degree `-2`. -/
theorem cartanBottSamelson_piece_ne_bot (i : Fin n) :
    (cartanBottSamelson k (C.rootRealization k) [i, i]).piece (-2) 0 ≠ ⊥ := by
  obtain ⟨χ, v, hv, h1, -⟩ := exists_counit_cartanBottSamelson (k := k) C [i, i]
  intro h
  have hv' : v ∈ (cartanBottSamelson k (C.rootRealization k) [i, i]).piece (-2) 0 := hv
  rw [h, Submodule.mem_bot] at hv'
  rw [hv', map_zero] at h1
  exact zero_ne_one h1

omit [CharZero k] in
/-- `B_s` is the bimodule of `BottSamelsonBimodule` of the reflection, by `f ⊗ g ↦ f ⊗ g`. -/
theorem reflectionBimodule_equiv_bottSamelsonBimodule (i : Fin n) :
    ∃ e : (reflectionBimodule k (C.rootRealization k) i).carrier ≃+
        BottSamelsonBimodule (rootReflection k (C.rootRealization k) i).toRingHom,
      (∀ f g : MvPolynomial (Fin n) k,
        e (f ⊗ₜ[fixedPoly (rootReflection k (C.rootRealization k) i)] g) =
          (f ⊗ₜ[BottSamelsonBimodule.fixedSubring (rootReflection k (C.rootRealization k)
              i).toRingHom] g :
            BottSamelsonBimodule (rootReflection k (C.rootRealization k) i).toRingHom)) ∧
      ∀ (a : ℤ) x, x ∈ (reflectionBimodule k (C.rootRealization k) i).piece a 0 →
        e x ∈ BottSamelsonBimodule.piece (rootReflection k (C.rootRealization k) i).toRingHom
            (polyPiece k n) a := by
  let P := MvPolynomial (Fin n) k
  let S := fixedPoly (rootReflection k (C.rootRealization k) i)
  let S' := BottSamelsonBimodule.fixedSubring (rootReflection k (C.rootRealization k) i).toRingHom
  let θ : P ⊗[S] P →+ P ⊗[S'] P := TensorProduct.liftAddHom
    { toFun := fun f =>
        { toFun := fun g => f ⊗ₜ[S'] g, map_zero' := by simp, map_add' := tmul_add f }
      map_zero' := by ext g; simp
      map_add' := fun f f' => by ext g; simp [add_tmul] }
    fun r f g => TensorProduct.smul_tmul (R := S') (⟨r.1, r.2⟩ : S') f g
  let θ' : P ⊗[S'] P →+ P ⊗[S] P := TensorProduct.liftAddHom
    { toFun := fun f =>
        { toFun := fun g => f ⊗ₜ[S] g, map_zero' := by simp, map_add' := tmul_add f }
      map_zero' := by ext g; simp
      map_add' := fun f f' => by ext g; simp [add_tmul] }
    fun r f g => TensorProduct.smul_tmul (R := S) (⟨r.1, r.2⟩ : S) f g
  let e : P ⊗[S] P ≃+ P ⊗[S'] P :=
    { toFun := θ
      invFun := θ'
      left_inv := fun t => by
        induction t with
        | zero => simp
        | tmul f g => rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      right_inv := fun t => by
        induction t with
        | zero => simp
        | tmul f g => rfl
        | add x y hx hy => rw [map_add, map_add, hx, hy]
      map_add' := map_add θ }
  refine ⟨e, fun f g => rfl, fun a (x : P ⊗[S] P) hx => ?_⟩
  change x ∈ (if (0 : ℤ) = 0 then fixedTensorPiece (rootReflection k (C.rootRealization k) i)
      (a + 1) else ⊥) at hx
  rw [if_pos rfl] at hx
  suffices h : ∀ c : k, e (c • x) ∈ BottSamelsonBimodule.piece
      (rootReflection k (C.rootRealization k) i).toRingHom (polyPiece k n) a by
      have := h 1
      rwa [one_smul] at this
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, f, g, hf, hg, rfl⟩ := hx
    intro c
    refine AddSubgroup.subset_closure ⟨p, a + 1 - p, c • f, g, Submodule.smul_mem _ c hf, hg,
      by ring, ?_⟩
    change e (c • (f ⊗ₜ[S] g)) = (c • f) • (((1 : P) ⊗ₜ[S'] g) * ((1 : P) ⊗ₜ[S'] (1 : P)))
    rw [Algebra.TensorProduct.tmul_mul_tmul, smul_tmul', smul_tmul', smul_eq_mul, mul_one,
      mul_one, mul_one]
    rfl
  | zero => intro c; rw [smul_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => intro c; rw [smul_add, map_add]; exact add_mem (hx c) (hy c)
  | smul d x _ hx => intro c; rw [smul_smul]; exact hx _

/-- `F_s ⊗ F_s⁻¹ ≃ R ≃ F_s⁻¹ ⊗ F_s`: the complexes of the words `s s⁻¹` and `s⁻¹ s` are homotopy
equivalent to `R`. -/
theorem rouquierCartan_cancel (i : Fin n) :
    (rouquierCartan k (C.rootRealization k) [(i, true), (i, false)]).HomotopyEquivalent
        (regular k n) ∧
      (rouquierCartan k (C.rootRealization k) [(i, false), (i, true)]).HomotopyEquivalent
          (regular k n) :=
  ⟨((BimoduleComplex.HtpyEquiv.refl _).tensor (BimoduleComplex.HtpyEquiv.rightUnit _)).trans
      (cartanPositive_tensor_cartanNegative k C i) |>.homotopyEquivalent,
    ((BimoduleComplex.HtpyEquiv.refl _).tensor (BimoduleComplex.HtpyEquiv.rightUnit _)).trans
      (cartanNegative_tensor_cartanPositive k C i) |>.homotopyEquivalent⟩

/-- Moved by minus the exponent sum, a word is the product of its moved letters. -/
theorem rouquierCartan_shift_append (w w' : List (Fin n × Bool)) :
    ((rouquierCartan k (C.rootRealization k) (w ++ w')).shift 0
        (-((w ++ w').map fun x => if x.2 then (1 : ℤ) else -1).sum)).HomotopyEquivalent
      (((rouquierCartan k (C.rootRealization k) w).shift 0
          (-(w.map fun x => if x.2 then (1 : ℤ) else -1).sum)).tensor
        ((rouquierCartan k (C.rootRealization k) w').shift 0
          (-(w'.map fun x => if x.2 then (1 : ℤ) else -1).sum))) :=
  (htpyEquiv_rouquierCartan_shift_append k C w w').homotopyEquivalent

/-- A shift renumbers the pieces. -/
theorem piece_ne_bot_shift {M : BimoduleComplex k n} {p q : ℤ} (h : M.piece p q ≠ ⊥) (d q' : ℤ)
    (hq : q' - d = q) : (M.shift 0 d).piece p q' ≠ ⊥ := by
  change M.piece (p - 0) (q' - d) ≠ ⊥
  rw [sub_zero, hq]
  exact h

/-- The complex of a letter moved by minus its exponent has `R(±1)` in homological degree zero,
with `1` in internal degree `∓1`. -/
theorem rouquierCartan_shift_letter_piece_ne_bot (i : Fin n) :
    ((rouquierCartan k (C.rootRealization k) [(i, true)]).shift 0 (-1)).piece (-1) 0 ≠ ⊥ ∧
      ((rouquierCartan k (C.rootRealization k) [(i, false)]).shift 0 1).piece 1 0 ≠ ⊥ :=
  ⟨piece_ne_bot_shift (rouquierCartan_letter_piece_ne_bot C i).1 (-1) 0 (by norm_num),
    piece_ne_bot_shift (rouquierCartan_letter_piece_ne_bot C i).2 1 0 (by norm_num)⟩

/-- Moved by the exponent sum in internal degree, the moved letters are those of Hogancamp and
Mellit, `B_s(-1) → R` and `R → B_s(1)` with `R` in homological degree `0`: in `B_s(-1)` the element
`1 ⊗ 1` has degree `0`, in `B_s(1)` degree `-2`. -/
theorem cartanLetters_shift_piece (i : Fin n) (a b : ℤ) :
    (((cartanPositive k (C.rootRealization k) i).shift 0 (-1)).shift 1 0).piece a b =
        (if b = -1 then fixedTensorPiece (rootReflection k (C.rootRealization k) i) a else ⊥).prod
          (if b = 0 then polyPiece k n a else ⊥) ∧
      (((cartanNegative k (C.rootRealization k) i).shift 0 1).shift (-1) 0).piece a b =
        (if b = 0 then polyPiece k n a else ⊥).prod
          (if b = 1 then fixedTensorPiece (rootReflection k (C.rootRealization k) i) (a + 2)
            else ⊥) := by
  constructor
  · change ((cartanPositive k (C.rootRealization k) i).shift 0 (-1)).piece (a - 1) (b - 0) = _
    rw [cartanPositive_shift_piece, sub_zero, sub_add_cancel]
  · change (cartanNegative k (C.rootRealization k) i).piece (a - -1 - 0) (b - 0 - 1) = _
    rw [cartanNegative_piece, show a - -1 - 0 - 1 = a by ring,
      show a - -1 - 0 + 1 = a + 2 by ring]
    simp only [sub_zero, sub_eq_neg_self, sub_eq_zero]
    rfl

end General

/-- In type `B_2`, `s_0 α_1 = α_1 + 2 α_0` and `s_1 α_0 = α_0 + α_1`. -/
theorem rootReflection_B2 :
    rootReflection ℚ (datumB2.rootRealization ℚ) 0 (X 1) = (X 1 + 2 * X 0 : MvPolynomial (Fin 2) ℚ)
        ∧
      rootReflection ℚ (datumB2.rootRealization ℚ) 1 (X 0) = (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) :=
          by
  constructor <;> rw [rootReflection_X] <;> simp [datumB2, smul_eq_C_mul, map_ofNat]

/-- The reflection moves the other root by the entry in the row of the reflection. -/
theorem rootReflection_X_of_entry :
    ∀ (C : CartanDatum (Fin 2)), C.cartan 0 1 = -2 → C.cartan 1 0 = -1 →
      rootReflection ℚ (C.rootRealization ℚ) 0 (X 1) = (X 1 + 2 * X 0 : MvPolynomial (Fin 2) ℚ) :=
          by
  intro C h _
  rw [rootReflection_X, h]
  simp [smul_eq_C_mul, map_ofNat]

/-- In type `A_2` the two reflections satisfy the braid relation on the roots. -/
theorem rootReflection_braid_A2 (j : Fin 2) :
    rootReflection ℚ (datumA2.rootRealization ℚ) 0 (rootReflection ℚ (datumA2.rootRealization ℚ) 1
        (rootReflection ℚ (datumA2.rootRealization ℚ) 0 (X j))) =
      rootReflection ℚ (datumA2.rootRealization ℚ) 1
        (rootReflection ℚ (datumA2.rootRealization ℚ) 0
            (rootReflection ℚ (datumA2.rootRealization ℚ) 1 (X j))) := by
  fin_cases j <;> simp [rootReflection_X, datumA2, smul_eq_C_mul, map_ofNat] <;> ring

/-- There is a complex of Soergel bimodules on which the two actions differ. -/
theorem exists_isSoergelComplex_xl_ne_xr :
    ∃ (C : CartanDatum (Fin 1)) (M : BimoduleComplex ℚ 1),
      IsSoergelComplex ℚ (C.rootRealization ℚ) M ∧ M.xl 0 ≠ M.xr 0 := by
  refine ⟨datumA1, reflectionBimodule ℚ (datumA1.rootRealization ℚ) 0,
    isSoergelComplex_reflectionBimodule datumA1 0, fun h => X_tmul_one_ne (k := ℚ) datumA1 0 ?_⟩
  have h1 := LinearMap.congr_fun h ((1 : MvPolynomial (Fin 1) ℚ) ⊗ₜ[fixedPoly
    (rootReflection ℚ (datumA1.rootRealization ℚ) 0)] (1 : MvPolynomial (Fin 1) ℚ))
  change ((X 0 : MvPolynomial (Fin 1) ℚ) ⊗ₜ[fixedPoly (rootReflection ℚ (datumA1.rootRealization ℚ)
      0)]
      (1 : MvPolynomial (Fin 1) ℚ)) * ((1 : MvPolynomial (Fin 1) ℚ) ⊗ₜ (1 : MvPolynomial (Fin 1) ℚ))
          =
    ((1 : MvPolynomial (Fin 1) ℚ) ⊗ₜ (X 0 : MvPolynomial (Fin 1) ℚ)) *
      ((1 : MvPolynomial (Fin 1) ℚ) ⊗ₜ (1 : MvPolynomial (Fin 1) ℚ)) at h1
  simpa [Algebra.TensorProduct.tmul_mul_tmul] using h1

/-- A complex with a line in every homological degree and zero differential. -/
noncomputable def unboundedComplex : BimoduleComplex ℚ 0 where
  carrier := ℤ →₀ ℚ
  xl i := i.elim0
  xr i := i.elim0
  xl_comm i := i.elim0
  xr_comm i := i.elim0
  xl_xr_comm i := i.elim0
  piece a b := if a = 0 then LinearMap.range (Finsupp.lsingle b) else ⊥
  isInternal := by
    refine Internal.isInternal_of_proj _ ?_
      (fun p => if p.1 = 0 then Finsupp.lsingle p.2 ∘ₗ Finsupp.lapply p.2 else 0) ?_ ?_
    · rw [eq_top_iff]
      intro v _
      induction v using Finsupp.induction_linear with
      | zero => exact zero_mem _
      | add v w hv hw => exact add_mem (hv trivial) (hw trivial)
      | single b c => exact Submodule.mem_iSup_of_mem (0, b) (by simp)
    · rintro ⟨a, b⟩ v hv
      by_cases ha : a = 0
      · simp only [ha, if_true, LinearMap.mem_range] at hv ⊢
        obtain ⟨c, rfl⟩ := hv
        simp
      · simp only [ha, if_false, Submodule.mem_bot] at hv ⊢
        simp [hv]
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h v hv
      by_cases ha' : a' = 0
      · simp only [ha', if_true, LinearMap.mem_range] at hv
        obtain ⟨c, rfl⟩ := hv
        by_cases ha : a = 0
        · have hb : b ≠ b' := fun hb => h (by rw [ha, ha', hb])
          simp [ha, hb.symm]
        · simp [ha]
      · simp only [ha', if_false, Submodule.mem_bot] at hv
        simp [hv]
  xl_mem i := i.elim0
  xr_mem i := i.elim0
  d := 0
  d_xl i := i.elim0
  d_xr i := i.elim0
  d_mem a b m _ := by simp
  d_comp_d := by simp

/-- Every term of the unbounded complex is a copy of `R`. -/
theorem unboundedComplex_terms (b : ℤ) :
    ∃ (r : ℕ) (w : Fin r → List (Fin 0)) (m : Fin r → ℤ)
      (ι : ∀ t, unboundedComplex.carrier →ₗ[ℚ]
        ((cartanBottSamelson ℚ (datumEmpty.rootRealization ℚ) (w t)).shift (m t) b).carrier)
      (π : ∀ t, ((cartanBottSamelson ℚ (datumEmpty.rootRealization ℚ) (w t)).shift (m t) b).carrier
          →ₗ[ℚ]
        unboundedComplex.carrier),
      (∀ t, unboundedComplex.IsHom ((cartanBottSamelson ℚ (datumEmpty.rootRealization ℚ)
          (w t)).shift (m t) b) 0
        (ι t)) ∧
      (∀ t, ((cartanBottSamelson ℚ (datumEmpty.rootRealization ℚ) (w t)).shift (m t) b).IsHom
          unboundedComplex 0
        (π t)) ∧
      ∀ a, ∀ x ∈ unboundedComplex.piece a b, ∑ t, π t (ι t x) = x := by
  refine ⟨1, fun _ => [], fun _ => 0,
    fun _ => (Algebra.linearMap ℚ (MvPolynomial (Fin 0) ℚ)) ∘ₗ Finsupp.lapply b,
    fun _ => Finsupp.lsingle b ∘ₗ (MvPolynomial.aeval fun j : Fin 0 => (0 : ℚ)).toLinearMap,
    fun _ => ⟨fun j => j.elim0, fun j => j.elim0, fun a c (x : ℤ →₀ ℚ) hx => ?_⟩,
    fun _ => ⟨fun j => j.elim0, fun j => j.elim0, fun a c (x : MvPolynomial (Fin 0) ℚ) hx => ?_⟩,
    fun a (x : ℤ →₀ ℚ) hx => ?_⟩
  · change (algebraMap ℚ (MvPolynomial (Fin 0) ℚ) ((x : ℤ →₀ ℚ) b)) ∈
      (if c + 0 - b = 0 then polyPiece ℚ 0 (a - 0) else ⊥)
    change x ∈ (if a = 0 then LinearMap.range (Finsupp.lsingle c) else ⊥ :
      Submodule ℚ (ℤ →₀ ℚ)) at hx
    by_cases ha : a = 0
    · rw [if_pos ha] at hx
      obtain ⟨q, rfl⟩ := hx
      by_cases hc : c = b
      · subst hc ha
        rw [if_pos (by ring), sub_zero, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (one_mem_polyPiece ℚ 0)
      · simp [hc]
    · rw [if_neg ha] at hx
      obtain rfl : x = 0 := hx
      simp
  · change x ∈ (if c - b = 0 then polyPiece ℚ 0 (a - 0) else ⊥ :
      Submodule ℚ (MvPolynomial (Fin 0) ℚ)) at hx
    change Finsupp.single b (MvPolynomial.aeval (fun j : Fin 0 => (0 : ℚ))
        (x : MvPolynomial (Fin 0) ℚ)) ∈
      (if a = 0 then LinearMap.range (Finsupp.lsingle (c + 0)) else ⊥ : Submodule ℚ (ℤ →₀ ℚ))
    by_cases hc : c - b = 0
    · rw [if_pos hc, sub_zero] at hx
      by_cases ha : a = 0
      · rw [if_pos ha, add_zero, sub_eq_zero.1 hc]
        exact ⟨_, rfl⟩
      · have hx0 : (x : MvPolynomial (Fin 0) ℚ) = 0 := by
          rw [polyPiece, mem_weightedHomogeneousSubmodule] at hx
          refine MvPolynomial.ext _ _ fun d => ?_
          rw [coeff_zero]
          exact hx.coeff_eq_zero d (by simpa [Subsingleton.elim d 0] using Ne.symm ha)
        rw [if_neg ha, hx0]
        simp
    · rw [if_neg hc] at hx
      obtain rfl : x = 0 := hx
      simp
  · rw [Fin.sum_univ_one]
    change Finsupp.single b (MvPolynomial.aeval (fun j : Fin 0 => (0 : ℚ))
      (algebraMap ℚ (MvPolynomial (Fin 0) ℚ) ((x : ℤ →₀ ℚ) b))) = x
    rw [AlgHom.commutes]
    change x ∈ (if a = 0 then LinearMap.range (Finsupp.lsingle b) else ⊥ :
      Submodule ℚ (ℤ →₀ ℚ)) at hx
    by_cases ha : a = 0
    · rw [if_pos ha] at hx
      obtain ⟨q, rfl⟩ := hx
      simp
    · rw [if_neg ha] at hx
      obtain rfl : x = 0 := hx
      simp

/-- An unbounded complex is not a bounded complex of Soergel bimodules. -/
theorem not_isSoergelComplex_unbounded : ¬ IsSoergelComplex ℚ (datumEmpty.rootRealization ℚ)
    unboundedComplex := by
  rintro ⟨⟨N, hN⟩, -⟩
  have h := hN 0 ((N : ℤ) + 1) (by rw [abs_of_nonneg (by positivity)]; omega)
  have hm : Finsupp.single ((N : ℤ) + 1) (1 : ℚ) ∈
      unboundedComplex.piece 0 ((N : ℤ) + 1) := ⟨1, rfl⟩
  rw [h] at hm
  have h0 : Finsupp.single ((N : ℤ) + 1) (1 : ℚ) = 0 := hm
  exact one_ne_zero (Finsupp.single_eq_zero.1 h0)

/-- Boundedness is a condition of its own: some complex has every term a summand of shifted
Bott–Samelson bimodules and is no bounded complex of Soergel bimodules. -/
theorem exists_terms_not_isSoergelComplex :
    ∃ (C : CartanDatum (Fin 0)) (M : BimoduleComplex ℚ 0),
      (∀ b : ℤ, ∃ (r : ℕ) (w : Fin r → List (Fin 0)) (m : Fin r → ℤ)
        (ι : ∀ t, M.carrier →ₗ[ℚ] ((cartanBottSamelson ℚ (C.rootRealization ℚ) (w t)).shift (m t)
            b).carrier)
        (π : ∀ t, ((cartanBottSamelson ℚ (C.rootRealization ℚ) (w t)).shift (m t) b).carrier →ₗ[ℚ]
            M.carrier),
        (∀ t, M.IsHom ((cartanBottSamelson ℚ (C.rootRealization ℚ) (w t)).shift (m t) b) 0 (ι t)) ∧
        (∀ t, ((cartanBottSamelson ℚ (C.rootRealization ℚ) (w t)).shift (m t) b).IsHom M 0 (π t)) ∧
        ∀ a, ∀ x ∈ M.piece a b, ∑ t, π t (ι t x) = x) ∧
      ¬ IsSoergelComplex ℚ (C.rootRealization ℚ) M :=
  ⟨datumEmpty, unboundedComplex, unboundedComplex_terms, not_isSoergelComplex_unbounded⟩

/-- A vector space of infinite dimension in bidegree `(0, 0)`. -/
noncomputable def infiniteComplex : BimoduleComplex ℚ 0 where
  carrier := ℕ →₀ ℚ
  xl i := i.elim0
  xr i := i.elim0
  xl_comm i := i.elim0
  xr_comm i := i.elim0
  xl_xr_comm i := i.elim0
  piece a b := if b = 0 then (if a = 0 then ⊤ else ⊥) else ⊥
  isInternal := Internal.isInternal_slice (fun a => if a = 0 then ⊤ else ⊥)
    (Internal.isInternal_of_proj _ (eq_top_iff.2 (le_iSup_of_le 0 (by simp)))
      (fun a => if a = 0 then LinearMap.id else 0)
      (fun a v hv => by by_cases ha : a = 0 <;> simp_all)
      (fun a a' h v hv => by
        by_cases ha : a = 0
        · have ha' : a' ≠ 0 := fun h' => h (ha.trans h'.symm)
          rw [if_neg ha', Submodule.mem_bot] at hv
          simp [hv]
        · simp [ha])) 0
  xl_mem i := i.elim0
  xr_mem i := i.elim0
  d := 0
  d_xl i := i.elim0
  d_xr i := i.elim0
  d_mem a b m _ := by simp
  d_comp_d := by simp

/-- A term that is not a summand of a finite sum of Bott–Samelson bimodules is not allowed. -/
theorem not_isSoergelComplex_infinite : ¬ IsSoergelComplex ℚ (datumEmpty.rootRealization ℚ)
    infiniteComplex := by
  rintro ⟨-, h⟩
  obtain ⟨r, w, m, ι, π, -, -, hsum⟩ := h 0
  have hfin : ∀ t, Module.Finite ℚ
      (((cartanBottSamelson ℚ (datumEmpty.rootRealization ℚ) (w t)).shift (m t) 0).carrier) := by
    intro t
    have hw : w t = [] := by
      rcases w t with _ | ⟨i, l⟩
      · rfl
      · exact i.elim0
    change Module.Finite ℚ (cartanBottSamelson ℚ (datumEmpty.rootRealization ℚ) (w t)).carrier
    rw [hw]
    change Module.Finite ℚ (MvPolynomial (Fin 0) ℚ)
    exact Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toLinearEquiv.symm
  have hinj : Function.Injective (LinearMap.pi ι) := by
    intro x y hxy
    have hx : x ∈ infiniteComplex.piece 0 0 := by
      change x ∈ (if (0 : ℤ) = 0 then (if (0 : ℤ) = 0 then ⊤ else ⊥) else ⊥)
      rw [if_pos rfl, if_pos rfl]
      trivial
    have hy : y ∈ infiniteComplex.piece 0 0 := by
      change y ∈ (if (0 : ℤ) = 0 then (if (0 : ℤ) = 0 then ⊤ else ⊥) else ⊥)
      rw [if_pos rfl, if_pos rfl]
      trivial
    rw [← hsum 0 x hx, ← hsum 0 y hy]
    exact Finset.sum_congr rfl fun t _ => congrArg (π t) (congrFun hxy t)
  have : Module.Finite ℚ (ℕ →₀ ℚ) :=
    FiniteDimensional.of_injective (LinearMap.pi ι) hinj
  have : Finite ℕ :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-- Being free of rank one over `R` on either side is not enough: the graded bimodule `R`, in
homological degree zero, whose right action is twisted by a simple reflection is not a Soergel
bimodule. -/
theorem exists_standard_not_isSoergelComplex {k : Type} [Field k] [CharZero k] {n : ℕ} {B : Type*}
    {W : CoxeterMatrix B} (P : W.Realization k (Fin n → k)) (s : B) :
    ∃ (M : BimoduleComplex k n) (e : M.carrier ≃ₗ[k] MvPolynomial (Fin n) k),
      (∀ i m, e (M.xl i m) = X i * e m) ∧
      (∀ i m, e (M.xr i m) = rootReflection k P s (X i) * e m) ∧
      (∀ a m, m ∈ M.piece a 0 ↔ e m ∈ polyPiece k n a) ∧ (∀ a b, b ≠ 0 → M.piece a b = ⊥) ∧
      ¬ IsSoergelComplex k P M := by
  refine ⟨Checks.StandardBimodule.standard (rootReflection k P s)
    (isDegreePreserving_rootReflection k P s), LinearEquiv.refl k _, fun _ _ => rfl,
    fun _ _ => rfl, fun a m => Iff.rfl, fun a b hb => if_neg hb, fun h => ?_⟩
  have h1 := AlgHom.congr_fun ((Checks.StandardBimodule.isSoergelComplex_standard_iff P _
    fun p => ⟨_, Checks.DoubledLetter.rootReflection_rootReflection P s p⟩).1 h) (rootPoly k P s)
  rw [rootReflection_rootPoly] at h1
  exact Checks.DoubledLetter.rootPoly_ne_zero P s (self_eq_neg.1 h1.symm)

/-- In `B_s` a linear form fixed by `s` acts in the same way from both sides. -/
theorem reflectionBimodule_linear_xl_eq_xr (i : Fin 2) (a b : ℚ)
    (h : a • (X 0 : MvPolynomial (Fin 2) ℚ) + b • X 1 ∈ fixedPoly
        (rootReflection ℚ (datumA2.rootRealization ℚ) i))
    (m : (reflectionBimodule ℚ (datumA2.rootRealization ℚ) i).carrier) :
    a • (reflectionBimodule ℚ (datumA2.rootRealization ℚ) i).xl 0 m + b •
        (reflectionBimodule ℚ (datumA2.rootRealization ℚ) i).xl 1 m =
      a • (reflectionBimodule ℚ (datumA2.rootRealization ℚ) i).xr 0 m +
        b • (reflectionBimodule ℚ (datumA2.rootRealization ℚ) i).xr 1 m := by
  have key : ∀ m : MvPolynomial (Fin 2) ℚ ⊗[fixedPoly (rootReflection ℚ (datumA2.rootRealization ℚ)
      i)]
      MvPolynomial (Fin 2) ℚ,
      a • ((X 0 ⊗ₜ 1) * m) + b • ((X 1 ⊗ₜ 1) * m) =
        a • ((1 ⊗ₜ X 0) * m) + b • ((1 ⊗ₜ X 1) * m) := fun m => by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, smul_tmul', smul_tmul', ← add_tmul,
      fixed_tmul_one ℚ (datumA2.rootRealization ℚ) h, tmul_add, tmul_smul, tmul_smul, add_mul,
          smul_mul_assoc,
      smul_mul_assoc]
  exact key m

/-- In type `A_2` the bimodule `B_0 ⊗ B_1` has a relation that `B_1 ⊗ B_0` lacks: for the forms
`F = α_0 + 2 α_1`, fixed by `s_0`, and `G = 2 α_0 + α_1`, fixed by `s_1`, with `F` acting from the
left and `G` from the right, `9 α_0² = (F - 2 G)²`. So the order of the letters matters. -/
theorem cartanBottSamelson_order
    (x : (cartanBottSamelson ℚ (datumA2.rootRealization ℚ) [0, 1]).carrier) :
    let M := cartanBottSamelson ℚ (datumA2.rootRealization ℚ) [0, 1]
    let F := M.xl 0 + (2 : ℚ) • M.xl 1
    let G := (2 : ℚ) • M.xr 0 + M.xr 1
    (9 : ℚ) • M.xl 0 (M.xl 0 x) = F (F x) - (4 : ℚ) • F (G x) + (4 : ℚ) • G (G x) := by
  suffices key : ∀ y : ((reflectionBimodule ℚ (datumA2.rootRealization ℚ) 0).tensor
      ((reflectionBimodule ℚ (datumA2.rootRealization ℚ) 1).tensor (regular ℚ 2))).carrier,
      let M := (reflectionBimodule ℚ (datumA2.rootRealization ℚ) 0).tensor
        ((reflectionBimodule ℚ (datumA2.rootRealization ℚ) 1).tensor (regular ℚ 2))
      let F := M.xl 0 + (2 : ℚ) • M.xl 1
      let G := (2 : ℚ) • M.xr 0 + M.xr 1
      (9 : ℚ) • M.xl 0 (M.xl 0 y) = F (F y) - (4 : ℚ) • F (G y) + (4 : ℚ) • G (G y) from key x
  clear x
  intro x M F G
  let B0 := reflectionBimodule ℚ (datumA2.rootRealization ℚ) 0
  let B1 := reflectionBimodule ℚ (datumA2.rootRealization ℚ) 1
  let N := B1.tensor (regular ℚ 2)
  have hf : (1 : ℚ) • (X 0 : MvPolynomial (Fin 2) ℚ) + (2 : ℚ) • X 1 ∈
      fixedPoly (rootReflection ℚ (datumA2.rootRealization ℚ) 0) := by
    simp [rootReflection_X, datumA2, smul_eq_C_mul, map_ofNat]
    ring
  have hg : (2 : ℚ) • (X 0 : MvPolynomial (Fin 2) ℚ) + (1 : ℚ) • X 1 ∈
      fixedPoly (rootReflection ℚ (datumA2.rootRealization ℚ) 1) := by
    simp [rootReflection_X, datumA2, smul_eq_C_mul, map_ofNat]
    ring
  have hG : ∀ u : N.carrier, (2 : ℚ) • N.xr 0 u + N.xr 1 u = (2 : ℚ) • N.xl 0 u + N.xl 1 u := by
    intro u
    induction u using BimoduleComplex.tensor_induction with
    | tmul n r =>
      have := reflectionBimodule_linear_xl_eq_xr 1 2 1 hg n
      simp only [one_smul] at this
      rw [BimoduleComplex.tensor_xr_tmul, BimoduleComplex.tensor_xr_tmul,
        BimoduleComplex.tensor_xl_tmul, BimoduleComplex.tensor_xl_tmul,
        show (regular ℚ 2).xr = (regular ℚ 2).xl from rfl, ← BimoduleComplex.xr_tmul,
        ← BimoduleComplex.xr_tmul, ← BimoduleComplex.smul_tmul, ← BimoduleComplex.smul_tmul,
        ← BimoduleComplex.add_tmul, ← BimoduleComplex.add_tmul, this]
    | add a b ha hb => simp only [map_add, smul_add]; rw [add_add_add_comm, ha, hb]; abel
  induction x using BimoduleComplex.tensor_induction with
  | tmul m u =>
    have hF : ∀ m, F (BimoduleComplex.tmul B0 N m u) =
        BimoduleComplex.tmul B0 N (B0.xr 0 m + (2 : ℚ) • B0.xr 1 m) u := fun m => by
      have := reflectionBimodule_linear_xl_eq_xr 0 1 2 hf m
      simp only [one_smul] at this
      change (B0.tensor N).xl 0 (BimoduleComplex.tmul B0 N m u) +
        (2 : ℚ) • (B0.tensor N).xl 1 (BimoduleComplex.tmul B0 N m u) = _
      rw [BimoduleComplex.tensor_xl_tmul, BimoduleComplex.tensor_xl_tmul,
        ← BimoduleComplex.smul_tmul, ← BimoduleComplex.add_tmul, this]
    have hGG : ∀ m, G (BimoduleComplex.tmul B0 N m u) =
        BimoduleComplex.tmul B0 N ((2 : ℚ) • B0.xr 0 m + B0.xr 1 m) u := fun m => by
      change (2 : ℚ) • (B0.tensor N).xr 0 (BimoduleComplex.tmul B0 N m u) +
        (B0.tensor N).xr 1 (BimoduleComplex.tmul B0 N m u) = _
      rw [BimoduleComplex.tensor_xr_tmul, BimoduleComplex.tensor_xr_tmul,
        ← BimoduleComplex.tmul_smul, ← BimoduleComplex.tmul_add, hG]
      simp [BimoduleComplex.xr_tmul]
    have hsq : B0.xl 0 (B0.xl 0 m) = B0.xr 0 (B0.xr 0 m) := by
      have key : ∀ m : MvPolynomial (Fin 2) ℚ ⊗[fixedPoly
          (rootReflection ℚ (datumA2.rootRealization ℚ) 0)]
          MvPolynomial (Fin 2) ℚ, (X 0 ⊗ₜ 1) * ((X 0 ⊗ₜ 1) * m) =
            (1 ⊗ₜ X 0) * ((1 ⊗ₜ X 0) * m) := fun m => by
        rw [← mul_assoc, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, X_sq_tmul_one]
      exact key m
    change (9 : ℚ) • BimoduleComplex.tmul B0 N (B0.xl 0 (B0.xl 0 m)) u = _
    rw [hsq, hF, hGG, hF, hF, hGG]
    have e : ∀ (v : B0.carrier), BimoduleComplex.tmul B0 N v u =
        (BimoduleComplex.tmulₗ B0 N).flip u v := fun _ => rfl
    simp only [e, map_add, map_smul, smul_add, smul_smul, B0.xr_comm_apply 1 0]
    module
  | add a b ha hb =>
    simp only [map_add, smul_add]
    rw [ha, hb]
    module

end CartanRouquierTests

end Soergel
