/-
Tests of the h-adic quantum group of a Cartan datum with an invariant inner product on the
simple roots.
-/
import Canon.QuantumGroup.UhComp
import Canon.Lemmas.QuantumGroup.UhComp.Lift
import Canon.Lemmas.QuantumGroup.UhComp.Relations
import Canon.Lemmas.QuantumGroup.UhComp.Example
import Canon.Lemmas.QuantumGroup.UhComp.FormParameter
import Canon.Lemmas.QuantumGroup.UhComp.Neg
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QuantizedEnvelopingUhBEquiv
import Canon.Lemmas.QuantumGroup.UhComp.TypeATwo
import Canon.Lemmas.QuantumGroup.UhComp.TypeBTwo
import Canon.QuantumGroup.Uh.Sanity
import Canon.Lemmas.QuantumGroup.UhExp

/-!
# Tests for the h-adic quantum group `UhComp`

## The presentation `UhComp.ofSeries k C t` of a family of power series

Tests of the presentation for a family `t` of power series, `q_i = e^{d_i t_κ h}` for the
component `κ` of `i`: the link with `UhB` for a constant family and in rank one, the relations,
the universal property, the representations in rank one, in type `A₁ × A₁` with two independent
parameters and in type `A₂`; and the classical limit: at the zero family `[E_i, F_i] = H_i` and
`K_i = 1`.

## Invariant forms on the simple roots and their constants

* The argument `B` of `UhComp k C B` written out: the tests write its type `C.InvariantForm k`.
* The family of the constants of a form is `B i i / (4 d_i)` on the component of each node `i`,
  the only family with these values.  Conversely every family of units is the family of exactly
  one form, `(α_i, α_j) = 2 c_κ d_i a_ij`.
* The inner product `(α_i, α_j) = d_i a_ij` of Habiro and Lê is an invariant form, with the
  constant `1/2` on every component.
* An invariant form is determined by the square lengths `(α_i, α_i)`, simple roots of different
  components are orthogonal, and on a component the square lengths are proportional to the
  symmetrizers: `(α_i, α_i) = 4 d_i t_κ`.
* Type `A₁ × A₁`: any two units are the square lengths of the two simple roots.  Type `A₂`: the
  two simple roots have the same square length and are not orthogonal.
* The affine datum `A₁⁽¹⁾` has such a form, with dependent rows; in finite type, where the
  Cartan matrix is invertible, every form is nondegenerate.
* For the form `(α_i, α_j) = d_i a_ij` the algebra is `QuantumGroup.quantizedEnveloping` of the
  span of the coroots with the nondegenerate form in which the `H_α` have these products.

## The algebra `UhComp k C B` of an invariant form

* One simple factor, the case of the sources: for the form `(α_i, α_j) = 2 s d_i a_ij` the
  algebra is `U_h(𝔤)` at `q = e^{s h}`, with the same generators and the same `K_i`; the form of
  Habiro and Lê exists and is `s = 1/2`.
* The normalisation `[X⁺, X⁻] = 2 sinh (h H_α / 2) / h` of the generators for a Lie algebra
  with a chosen invariant form: `X⁺` is a unit multiple of `E_i`.
* The relations of Habiro and Lê, with `(α_i, α_j) = B i j`: with `H_α = ((α, α) / 2) • H_i`
  their (49) and (50); `K_α = exp(h H_α / 2)`; their (51),
  `(v_i - v_i⁻¹) [E_i, F_i] = K_i - K_i⁻¹` with `v_i = e^{h (α_i, α_i) / 4}`; their (55),
  `K_α E_β = v^{(α, β)} E_β K_α`; the quantum Serre relations (52) and (53); the `H_i` are the
  coroots.
* The universal property of the topological presentation, and completeness.
* Rank one: the vector representation `E ↦ e₁₂`, `F ↦ e₂₁`, `H ↦ diag(1, -1)`, in which `K` is
  `diag(v, v⁻¹)`; the example `U_h(𝔰𝔩₂)` of the source, `(α, α) = 2`, for a given form and with
  the form constructed; every representation with
  that `H` has `K = 1 + ((α, α) / 4) h + …` in its first entry, so the form is read off the
  algebra; the adjoint representation, with the quantum integer `[2] = v + v⁻¹` in the matrices
  of `E` and `F`; the generators are nonzero and do not commute.
* Two simple factors, type `A₁ × A₁`: the generators of the two vertices act on the two factors
  of `k⟦X⟧² ⊗ k⟦X⟧²`; the linear terms of `K_0`, `K_1` are the quarters of the two square
  lengths, which are independent; `E_0 E_1 = E_1 E_0 ≠ 0`.
* Two joined nodes, type `A₂`: the vector representation on `k⟦X⟧³`, with `K_0`, `K_1` acting by
  `diag(v, v⁻¹, 1)`, `diag(1, v, v⁻¹)`; `E_0 E_1 ≠ E_1 E_0`; the coefficient `v + v⁻¹` is the only
  one for which the quantum Serre relation holds.
* Two roots of different lengths, type `B₂`, with `α_0` short and `α_1` long: `a_01 = -2`,
  `a_10 = -1` and `(α_1, α_1) = 2 (α_0, α_0)`; the quantum Serre relation of degree two with
  `E_1` repeated holds exactly for the coefficient `v_1 + v_1⁻¹` of the repeated generator,
  `v_1 = e^{h (α_1, α_1) / 4}`, and none of degree two holds with `E_0` repeated.
-/

namespace QuantumGroup

namespace UhComp.ofSeries

open PowerSeries

section Link

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- One parameter: when all components have the same parameter `s`, the algebra is the
Drinfeld–Jimbo algebra `U_h(𝔤)` at `q = e^{s h}`, by an isomorphism that matches the generators
`E_i`, `F_i`, `H_i` and the elements `K_i`. -/
theorem exists_algEquiv_uhB_of_const (s : k⟦X⟧) (hs : ∀ κ, t κ = s) :
    ∃ φ : ofSeries k C t ≃ₐ[k⟦X⟧] UhB k C s,
      (∀ i, φ (E k C t i) = UhB.E k C s i) ∧ (∀ i, φ (F k C t i) = UhB.F k C s i) ∧
        (∀ i, φ (H k C t i) = UhB.H k C s i) ∧
          ∀ i, φ (K k C t i : ofSeries k C t) = (UhB.K k C s i : UhB k C s) := by
  obtain rfl : t = fun _ => s := funext hs
  exact ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Link

section Relations

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (t : C.Component → k⟦X⟧)

/-- The Cartan generators commute. -/
theorem H_mul_H_comm (i j : I) : H k C t i * H k C t j = H k C t j * H k C t i :=
  H_mul_H k C t i j

/-- `[H_i, E_j] = a_ij E_j`. -/
theorem commutator_H_E (i j : I) :
    H k C t i * E k C t j - E k C t j * H k C t i = C.cartan i j • E k C t j :=
  H_mul_E_sub k C t i j

/-- `[H_i, F_j] = -a_ij F_j`. -/
theorem commutator_H_F (i j : I) :
    H k C t i * F k C t j - F k C t j * H k C t i = -(C.cartan i j • F k C t j) :=
  H_mul_F_sub k C t i j

/-- `[E_i, F_j] = 0` for `i ≠ j`. -/
theorem commutator_E_F_of_ne {i j : I} (hij : i ≠ j) :
    E k C t i * F k C t j - F k C t j * E k C t i = 0 := by
  rw [E_mul_F_of_ne k C t hij, sub_self]

/-- `(q_i - q_i⁻¹) [E_i, F_i] = K_i - K_i⁻¹`, with `q_i = q_κ ^ d_i` and `q_κ = e^{t_κ h}` for the
component `κ` of `i`. -/
theorem smul_commutator_E_F (i : I) :
    (((UhB.q k (t (C.component i)) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) -
        (((UhB.q k (t (C.component i)) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (E k C t i * F k C t i - F k C t i * E k C t i) =
      (K k C t i : ofSeries k C t) - (((K k C t i)⁻¹ : (ofSeries k C t)ˣ) : ofSeries k C t) :=
  smul_E_mul_F_sub k C t i

/-- The quantum Serre relations between the `E_i`, at `q_i = q_κ ^ d_i`. -/
theorem serre_E {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (E k C t i)
      (E k C t j) = 0 :=
  qSerre_E k C t hij

/-- The quantum Serre relations between the `F_i`, at `q_i = q_κ ^ d_i`. -/
theorem serre_F {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (F k C t i)
      (F k C t j) = 0 :=
  qSerre_F k C t hij

/-- `K_i E_j = q_i^{a_ij} E_j K_i`. -/
theorem K_mul_E_eq (i j : I) : (K k C t i : ofSeries k C t) * E k C t j =
    (((UhB.q k (t (C.component i)) ^ C.d i) ^ C.cartan i j : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (E k C t j * K k C t i) :=
  K_mul_E k C t i j

/-- `K_i F_j = q_i^{-a_ij} F_j K_i`. -/
theorem K_mul_F_eq (i j : I) : (K k C t i : ofSeries k C t) * F k C t j =
    (((UhB.q k (t (C.component i)) ^ C.d i) ^ (-C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
      (F k C t j * K k C t i) :=
  K_mul_F k C t i j

/-- `K_i` commutes with `H_j`. -/
theorem K_mul_H_comm (i j : I) :
    (K k C t i : ofSeries k C t) * H k C t j = H k C t j * K k C t i :=
  (K_commute_H k C t i j).eq

/-- The generators of nodes of different components commute: `E_i E_j = E_j E_i`,
`F_i F_j = F_j F_i`, `E_i F_j = F_j E_i`, `H_i E_j = E_j H_i`, `H_i F_j = F_j H_i` and
`K_i E_j = E_j K_i`. -/
theorem commute_of_component_ne {i j : I} (h : C.component i ≠ C.component j) :
    E k C t i * E k C t j = E k C t j * E k C t i ∧
      F k C t i * F k C t j = F k C t j * F k C t i ∧
        E k C t i * F k C t j = F k C t j * E k C t i ∧
          H k C t i * E k C t j = E k C t j * H k C t i ∧
            H k C t i * F k C t j = F k C t j * H k C t i ∧
              (K k C t i : ofSeries k C t) * E k C t j = E k C t j * K k C t i := by
  have ha : C.cartan i j = 0 := CartanDatum.cartan_eq_zero_of_component_ne h
  have hij : i ≠ j := fun e => h (e ▸ rfl)
  have hn : C.serreExp i j = 1 := by
    rw [CartanDatum.serreExp, ha]
    rfl
  have hS : ∀ x y : ofSeries k C t,
      qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) 1 x y = x * y - y * x := fun x y => by
    rw [qSerre, Finset.sum_range_succ, Finset.sum_range_one]
    simp [qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]
  refine ⟨?_, ?_, E_mul_F_of_ne k C t hij, ?_, ?_, ?_⟩
  · have h1 := qSerre_E k C t hij
    rw [hn, hS] at h1
    exact sub_eq_zero.1 h1
  · have h1 := qSerre_F k C t hij
    rw [hn, hS] at h1
    exact sub_eq_zero.1 h1
  · have h1 := H_mul_E_sub k C t i j
    rw [ha, zero_smul] at h1
    exact sub_eq_zero.1 h1
  · have h1 := H_mul_F_sub k C t i j
    rw [ha, zero_smul, neg_zero] at h1
    exact sub_eq_zero.1 h1
  · have h1 := K_mul_E k C t i j
    rwa [ha, zpow_zero, Units.val_one, one_smul] at h1

/-- The algebra is separated and complete for the `h`-adic topology. -/
theorem isAdicComplete : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (ofSeries k C t) :=
  inferInstance

/-- The universal property: elements `e i`, `f i`, `h i` of a separated complete
`k⟦X⟧`-algebra that satisfy the defining relations, those of the node `i` at the parameter of
the component of `i`, are the images of the generators under a unique homomorphism of
`k⟦X⟧`-algebras. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (e f h : I → B)
    (hhh : ∀ i j, h i * h j = h j * h i)
    (hhe : ∀ i j, h i * e j - e j * h i = C.cartan i j • e j)
    (hhf : ∀ i j, h i * f j - f j * h i = -(C.cartan i j • f j))
    (hef : ∀ i, e i * f i - f i * e i =
      UhB.cartanEval k (h i) (UhB.cartanSeries k (C.d i • t (C.component i))))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j →
      qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (e i) (e j) = 0)
    (hsf : ∀ i j, i ≠ j →
      qSerre k⟦X⟧ (UhB.q k (t (C.component i)) ^ C.d i) (C.serreExp i j) (f i) (f j) = 0) :
    ∃! φ : ofSeries k C t →ₐ[k⟦X⟧] B,
      (∀ i, φ (E k C t i) = e i) ∧ (∀ i, φ (F k C t i) = f i) ∧ ∀ i, φ (H k C t i) = h i := by
  have hrel := preEval_eq_zero_of_relations (k := k) (C := C) (t := t) e f h hhh hhe hhf hef
    hef' hse hsf
  refine ⟨lift k C t e f h hrel, ⟨lift_E e f h hrel, lift_F e f h hrel, lift_H e f h hrel⟩,
    fun ψ hψ => hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_⟩
  · rw [hψ.1, lift_E]
  · rw [hψ.2.1, lift_F]
  · rw [hψ.2.2, lift_H]

end Relations

section RankOne

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum (Fin 1))
  (t : C.Component → k⟦X⟧)

/-- A Cartan datum of rank one has one component, so the algebra is `U_h` at its parameter. -/
theorem exists_algEquiv_uhB_of_rank_one :
    ∃ φ : ofSeries k C t ≃ₐ[k⟦X⟧] UhB k C (t (C.component 0)),
      φ (E k C t 0) = UhB.E k C (t (C.component 0)) 0 ∧
        φ (F k C t 0) = UhB.F k C (t (C.component 0)) 0 ∧
          φ (H k C t 0) = UhB.H k C (t (C.component 0)) 0 ∧
            φ (K k C t 0 : ofSeries k C t) =
              (UhB.K k C (t (C.component 0)) 0 : UhB k C (t (C.component 0))) := by
  obtain ⟨φ, hE, hF, hH, hK⟩ := exists_algEquiv_uhB_of_const k C t (t (C.component 0))
    fun κ => by
      obtain ⟨i, rfl⟩ := C.component_surjective κ
      rw [Subsingleton.elim i 0]
  exact ⟨φ, hE 0, hF 0, hH 0, hK 0⟩

/-- The vector representation, for every Cartan datum of rank one: there is a homomorphism of
`k⟦X⟧`-algebras to the `2 × 2` matrices over `k⟦X⟧` that sends `E`, `F`, `H` to the matrices
`e₁₂`, `e₂₁`, `diag(1, -1)`. -/
theorem exists_algHom_matrix :
    ∃ ρ : ofSeries k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧,
      ρ (E k C t 0) = !![0, 1; 0, 0] ∧ ρ (F k C t 0) = !![0, 0; 1, 0] ∧
        ρ (H k C t 0) = !![1, 0; 0, -1] := by
  obtain ⟨φ, hE, hF, hH, -⟩ := exists_algEquiv_uhB_of_rank_one k C t
  obtain ⟨ρ, hE', hF', hH'⟩ := UhB.exists_algHom_matrix k C (t (C.component 0))
  refine ⟨ρ.comp φ.toAlgHom, ?_, ?_, ?_⟩
  · exact (congrArg ρ hE).trans hE'
  · exact (congrArg ρ hF).trans hF'
  · exact (congrArg ρ hH).trans hH'

/-- The vector representation sends `K` to `diag(q_0, q_0⁻¹)`, with `q_0 = q ^ d` and
`q = e^{t h}` for the parameter `t` of the component: the series `K = e^{d t h H}` is the
exponential of `d t h H`, not of `-d t h H`. -/
theorem exists_algHom_matrix_K :
    ∃ ρ : ofSeries k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧,
      ρ (E k C t 0) = !![0, 1; 0, 0] ∧ ρ (F k C t 0) = !![0, 0; 1, 0] ∧
        ρ (H k C t 0) = !![1, 0; 0, -1] ∧
          ρ (K k C t 0 : ofSeries k C t) =
            !![((UhB.q k (t (C.component 0)) ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
              0, (((UhB.q k (t (C.component 0)) ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  obtain ⟨φ, hE, hF, hH, hK⟩ := exists_algEquiv_uhB_of_rank_one k C t
  obtain ⟨ρ, hE', hF', hH', hK'⟩ := UhB.exists_algHom_matrix_K k C (t (C.component 0))
  refine ⟨ρ.comp φ.toAlgHom, ?_, ?_, ?_, ?_⟩
  · exact (congrArg ρ hE).trans hE'
  · exact (congrArg ρ hF).trans hF'
  · exact (congrArg ρ hH).trans hH'
  · exact (congrArg ρ hK).trans hK'

/-- The adjoint representation, for every Cartan datum of rank one: there is a homomorphism of
`k⟦X⟧`-algebras to the `3 × 3` matrices over `k⟦X⟧` that sends `H` to `diag(2, 0, -2)`, `E` to
`e₁₂ + [2] e₂₃` and `F` to `[2] e₂₁ + e₃₂`, where `[2] = q_0 + q_0⁻¹` is the quantum integer at
`q_0 = q ^ d`, `q = e^{t h}` for the parameter `t` of the component. -/
theorem exists_algHom_matrix_three :
    ∃ ρ : ofSeries k C t →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧,
      ρ (E k C t 0) = !![0, 1, 0;
        0, 0, ((UhB.q k (t (C.component 0)) ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧) +
          (((UhB.q k (t (C.component 0)) ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧);
        0, 0, 0] ∧
      ρ (F k C t 0) = !![0, 0, 0;
        ((UhB.q k (t (C.component 0)) ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧) +
          (((UhB.q k (t (C.component 0)) ^ C.d 0)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 0, 0;
        0, 1, 0] ∧
      ρ (H k C t 0) = !![2, 0, 0; 0, 0, 0; 0, 0, -2] := by
  obtain ⟨φ, hE, hF, hH, -⟩ := exists_algEquiv_uhB_of_rank_one k C t
  obtain ⟨ρ, hE', hF', hH'⟩ := UhB.exists_algHom_matrix_three k C (t (C.component 0))
  refine ⟨ρ.comp φ.toAlgHom, ?_, ?_, ?_⟩
  · exact (congrArg ρ hE).trans hE'
  · exact (congrArg ρ hF).trans hF'
  · exact (congrArg ρ hH).trans hH'

/-- In rank one the generators are not zero. -/
theorem generators_ne_zero [Nontrivial k] :
    E k C t 0 ≠ 0 ∧ F k C t 0 ≠ 0 ∧ H k C t 0 ≠ 0 := by
  obtain ⟨ρ, hE, hF, hH⟩ := exists_algHom_matrix k C t
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, map_zero] at hE
    simpa using congrFun (congrFun hE 0) 1
  · rw [h, map_zero] at hF
    simpa using congrFun (congrFun hF 1) 0
  · rw [h, map_zero] at hH
    simpa using congrFun (congrFun hH 0) 0

/-- In rank one the algebra is not commutative. -/
theorem E_mul_F_ne [Nontrivial k] : E k C t 0 * F k C t 0 ≠ F k C t 0 * E k C t 0 := by
  obtain ⟨ρ, hE, hF, hH⟩ := exists_algHom_matrix k C t
  intro h
  have h1 := congrArg ρ h
  rw [map_mul, map_mul, hE, hF] at h1
  simpa using congrFun (congrFun h1 0) 0

end RankOne

section TwoComponents

open CartanDatum Kronecker

variable (k : Type*) [CommRing k] [Algebra ℚ k] (t : typeA1A1.Component → k⟦X⟧)

/-- The two parameters of type `A₁ × A₁` are independent: for any two scalars `a`, `b` there are
a family of parameters and a homomorphism to the matrices on `k⟦X⟧² ⊗ k⟦X⟧²` under which the
first diagonal entries of `K_0` and `K_1` are `1 + a h + …` and `1 + b h + …`. -/
theorem exists_algHom_matrix_pair_coeff (a b : k) :
    ∃ (t : typeA1A1.Component → k⟦X⟧)
      (ρ : ofSeries k typeA1A1 t →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧),
      coeff 0 (ρ (K k typeA1A1 t 0 : ofSeries k typeA1A1 t) (0, 0) (0, 0)) = 1 ∧
      coeff 1 (ρ (K k typeA1A1 t 0 : ofSeries k typeA1A1 t) (0, 0) (0, 0)) = a ∧
      coeff 0 (ρ (K k typeA1A1 t 1 : ofSeries k typeA1A1 t) (0, 0) (0, 0)) = 1 ∧
      coeff 1 (ρ (K k typeA1A1 t 1 : ofSeries k typeA1A1 t) (0, 0) (0, 0)) = b := by
  obtain ⟨t, h0, h1⟩ := typeA1A1_exists_family (PowerSeries.C a : k⟦X⟧) (PowerSeries.C b)
  refine ⟨t, pairRep k t, ?_, ?_, ?_, ?_⟩
  · rw [pairRep_K_zero]
    simpa using UhB.coeff_zero_q k (t (typeA1A1.component 0))
  · rw [coeff_one_pairRep_K_zero, h0, constantCoeff_C]
  · rw [pairRep_K_one]
    simpa using UhB.coeff_zero_q k (t (typeA1A1.component 1))
  · rw [coeff_one_pairRep_K_one, h1, constantCoeff_C]

/-- In type `A₁ × A₁` the generators `E_0` and `E_1` of the two components commute, and their
product is not zero. -/
theorem E_zero_mul_E_one_comm_ne_zero [Nontrivial k] :
    E k typeA1A1 t 0 * E k typeA1A1 t 1 = E k typeA1A1 t 1 * E k typeA1A1 t 0 ∧
      E k typeA1A1 t 0 * E k typeA1A1 t 1 ≠ 0 :=
  ⟨E_zero_mul_E_one k t, E_zero_mul_E_one_ne_zero k t⟩

end TwoComponents

section Classical

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)

/-- The classical limit: at the zero family, `[E_i, F_i] = H_i`. -/
theorem commutator_E_F_zero (i : I) :
    E k C 0 i * F k C 0 i - F k C 0 i * E k C 0 i = H k C 0 i := by
  rw [E_mul_F_sub, Pi.zero_apply, smul_zero, UhB.cartanSeries_zero]
  simp [cartan, H, UhB.preCartan, UhB.preH]

/-- The classical limit: at the zero family, `K_i = 1`. -/
theorem K_zero (i : I) : (K k C 0 i : ofSeries k C 0) = 1 := by
  rw [K_val, Pi.zero_apply, smul_zero, UhB.cartanArg, map_zero, mul_zero, UhB.exp_subst_zero,
    map_one]

end Classical

section JoinedNodes

open CartanDatum

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The quantum Serre relation of two nodes with `a_ij = -1`, written out:
`E_i² E_j - (q_i + q_i⁻¹) E_i E_j E_i + E_j E_i² = 0`, where `q_i = q_κ ^ d_i` and
`q_κ = e^{t_κ h}` for the component `κ` of `i`. -/
theorem serre_E_of_cartan_eq_neg_one {I : Type*} (C : CartanDatum I) (t : C.Component → k⟦X⟧)
    {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    E k C t i ^ 2 * E k C t j -
        (((UhB.q k (t (C.component i)) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) +
          (((UhB.q k (t (C.component i)) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (E k C t i * E k C t j * E k C t i) +
      E k C t j * E k C t i ^ 2 = 0 :=
  qSerre_E_of_cartan_eq_neg_one k C t hij h

/-- The quantum Serre relation of two nodes with `a_ij = -1`, written out:
`F_i² F_j - (q_i + q_i⁻¹) F_i F_j F_i + F_j F_i² = 0`, where `q_i = q_κ ^ d_i` and
`q_κ = e^{t_κ h}` for the component `κ` of `i`. -/
theorem serre_F_of_cartan_eq_neg_one {I : Type*} (C : CartanDatum I) (t : C.Component → k⟦X⟧)
    {i j : I} (hij : i ≠ j) (h : C.cartan i j = -1) :
    F k C t i ^ 2 * F k C t j -
        (((UhB.q k (t (C.component i)) ^ C.d i : (k⟦X⟧)ˣ) : k⟦X⟧) +
          (((UhB.q k (t (C.component i)) ^ C.d i)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (F k C t i * F k C t j * F k C t i) +
      F k C t j * F k C t i ^ 2 = 0 :=
  qSerre_F_of_cartan_eq_neg_one k C t hij h

variable (t : (typeA 2).Component → k⟦X⟧)

/-- In type `A₂` the generators `E_0` and `E_1` of the two joined nodes do not commute, while
those of two nodes of different components do. -/
theorem E_zero_mul_E_one_ne_typeA_two [Nontrivial k] :
    E k (typeA 2) t 0 * E k (typeA 2) t 1 ≠ E k (typeA 2) t 1 * E k (typeA 2) t 0 :=
  E_zero_mul_E_one_ne k t

/-- In type `A₂` the coefficient of the quantum Serre relation is forced: a relation
`E_0² E_1 - c E_0 E_1 E_0 + E_1 E_0² = 0` with a scalar `c` holds only for `c = q + q⁻¹`, where
`q = e^{t h}` for the parameter `t` of the component of the two nodes.  On the tensor square of
the vector representation the three monomials send `e₂ ⊗ e₃` to `q² + 1`, `q` and `0` times
`e₁ ⊗ e₁`. -/
theorem serre_coefficient_eq (c : k⟦X⟧)
    (h : E k (typeA 2) t 0 ^ 2 * E k (typeA 2) t 1 -
        c • (E k (typeA 2) t 0 * E k (typeA 2) t 1 * E k (typeA 2) t 0) +
      E k (typeA 2) t 1 * E k (typeA 2) t 0 ^ 2 = 0) :
    c = ((UhB.q k (t ((typeA 2).component 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) +
      (((UhB.q k (t ((typeA 2).component 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) :=
  eq_of_serre_smul_eq_zero k t c h

end JoinedNodes

end UhComp.ofSeries

/-! ### The algebra of an invariant form -/

namespace UhComp

open PowerSeries

section InvariantForm

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (B : C.InvariantForm k)

/-- The argument of `UhComp k C B`, written out, and the family of its constants.
`B : C.InvariantForm k` is an invariant form on the simple roots: `B.1` is symmetric,
`2 * B.1 i j = B.1 i i * a i j` and the `B.1 i i` are units of `k`.  Its constant at a component
`κ` is the constant series `B.1 i i / (4 d_i)` for every node `i` of `κ`, and
`4 d_i` times it is `(α_i, α_i)`. -/
theorem form_and_constants_written_out :
    ((∀ i j, B.1 i j = B.1 j i) ∧ (∀ i j, 2 * B.1 i j = B.1 i i * C.cartan i j) ∧
        ∀ i, IsUnit (B.1 i i)) ∧
      ∀ i, C.formConstant k B (C.component i) =
        PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))) :=
  ⟨B.2, fun _ => rfl⟩

/-- The family of constants is the only one with those values: a family `t` of power series that
takes the value `B i i / (4 d_i)` at the component of every node `i` is the family of the
constants of `B`, and its presentation is the algebra of `B`. -/
theorem eq_of_isFormFamily (t : C.Component → k⟦X⟧) (ht : C.IsFormFamily k t B) :
    t = C.formConstant k B ∧ ofSeries k C t = UhComp k C B := by
  have h := CartanDatum.family_eq_of_form k C t (C.formConstant k B) B ht fun _ => rfl
  subst h
  exact ⟨rfl, rfl⟩

/-- In the algebra of an invariant form `K_i = exp (h ((α_i, α_i) / 4) H_i)`. -/
theorem genK_eq_exp_quarter (i : I) :
    (genK k C B i : UhComp k C B) =
      Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i) : k⟦X⟧) •
        genH k C B i) := by
  have h := ofSeries.K_eq_cartanEval k C (C.formConstant k B) i
  rw [UhB.cartanEval_exp_eq_exp,
    CartanDatum.nsmul_family_of_form k C (C.formConstant k B) B (fun _ => rfl)] at h
  exact h

/-- The inner product of Habiro and Lê is an invariant form: `(α_i, α_j) = d_i a_ij`, with
`(α_i, α_i) = 2 d_i`, which is `2` on the short roots for the least symmetrizer; its constants
are `1/2` on every component. -/
theorem exists_form_eq_d_mul_cartan :
    ∃ B : C.InvariantForm k, (∀ i j, B.1 i j = (C.d i : k) * (C.cartan i j : k)) ∧
      C.formConstant k B = fun _ => PowerSeries.C (algebraMap ℚ k 2⁻¹) := by
  have hu : IsUnit (algebraMap ℚ k 2⁻¹) := (IsUnit.mk0 _ (inv_ne_zero two_ne_zero)).map _
  have h2 : 2 * algebraMap ℚ k 2⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  refine ⟨CartanDatum.formOfScale k C fun _ => hu.unit, fun i j => ?_,
    CartanDatum.family_eq_of_form k C _ _ _ (fun _ => rfl) fun i => ?_⟩
  · rw [CartanDatum.formOfScale_const_apply, IsUnit.unit_spec, h2, one_mul]
  · show PowerSeries.C (algebraMap ℚ k 2⁻¹) = _
    rw [← CartanDatum.C_eq_C_formOfScale, IsUnit.unit_spec]

/-- The invariant forms correspond to the families of units indexed by the components: every
family `c` of units of `k` is the family of the constants of exactly one invariant form; that
form is `(α_i, α_j) = 2 c_κ d_i a_ij`, with `κ` the component of `i`, and in its algebra
`K_i = exp (h d_i c_κ H_i)`. -/
theorem existsUnique_form_of_constants (c : C.Component → kˣ) :
    (∃! B : C.InvariantForm k, C.formConstant k B = fun κ => PowerSeries.C (c κ : k)) ∧
      ∀ B : C.InvariantForm k, C.formConstant k B = (fun κ => PowerSeries.C (c κ : k)) →
        (∀ i j, B.1 i j = 2 * (c (C.component i) : k) * (C.d i : k) * (C.cartan i j : k)) ∧
          ∀ i, (genK k C B i : UhComp k C B) =
            Hadic.exp k ((X * PowerSeries.C ((C.d i : k) * (c (C.component i) : k)) : k⟦X⟧) •
              genH k C B i) := by
  have key : ∀ (B : C.InvariantForm k)
      (_ : C.formConstant k B = fun κ => PowerSeries.C (c κ : k)) (i j : I),
      B.1 i j = 2 * (c (C.component i) : k) * (C.d i : k) * (C.cartan i j : k) :=
    fun B hB i j => CartanDatum.form_apply_of_family_eq_C k C (C.formConstant k B) B
      (fun _ => rfl) i j _ (congrFun hB _)
  refine ⟨⟨CartanDatum.formOfScale k C c, CartanDatum.family_eq_of_form k C _ _ _ (fun _ => rfl)
    (CartanDatum.C_eq_C_formOfScale k C c), fun B' hB' => ?_⟩, fun B hB => ⟨key B hB, fun i =>
        ?_⟩⟩
  · refine Subtype.ext (funext fun i => funext fun j => ?_)
    rw [key B' hB' i j, key _ (CartanDatum.family_eq_of_form k C _ _ _ (fun _ => rfl)
      (CartanDatum.C_eq_C_formOfScale k C c)) i j]
  · have h := ofSeries.K_eq_cartanEval k C (C.formConstant k B) i
    rw [UhB.cartanEval_exp_eq_exp, nsmul_eq_mul, congrFun hB (C.component i),
      ← map_natCast (PowerSeries.C (R := k)), ← map_mul] at h
    exact h

/-- An invariant form is determined by the square lengths of the simple roots:
`(α_i, α_j) = (α_i, α_i) a_ij / 2`; simple roots of different components are orthogonal, and
on a component the square lengths are proportional to the symmetrizers,
`(α_i, α_i) = 4 d_i · t κ`. -/
theorem form_apply_eq (i j : I) :
    B.1 i j = algebraMap ℚ k 2⁻¹ * (B.1 i i * (C.cartan i j : k)) ∧
      (C.component i ≠ C.component j → B.1 i j = 0) ∧
      PowerSeries.C (B.1 i i) = (4 * C.d i : k⟦X⟧) * C.formConstant k B (C.component i) := by
  have h2 : algebraMap ℚ k 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have h : B.1 i j = algebraMap ℚ k 2⁻¹ * (B.1 i i * (C.cartan i j : k)) := by
    rw [← B.2.2.1, ← mul_assoc, h2, one_mul]
  refine ⟨h, fun hij => ?_, ?_⟩
  · rw [h, CartanDatum.cartan_eq_zero_of_component_ne hij, Int.cast_zero, mul_zero, mul_zero]
  · have hd : (4 * (C.d i : ℚ)) ≠ 0 :=
      mul_ne_zero four_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne')
    have e : (4 * (C.d i : k)) * algebraMap ℚ k (1 / (4 * C.d i)) = 1 := by
      rw [← map_natCast (algebraMap ℚ k), ← map_ofNat (algebraMap ℚ k) 4, ← map_mul, ← map_mul,
        mul_one_div_cancel hd, map_one]
    rw [show C.formConstant k B (C.component i) =
        PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))) from rfl,
      ← map_natCast (PowerSeries.C : k →+* k⟦X⟧),
      ← map_ofNat (PowerSeries.C : k →+* k⟦X⟧) 4, ← map_mul, ← map_mul, mul_left_comm, e, mul_one]

end InvariantForm

section Examples

open CartanDatum

variable (k : Type*) [CommRing k]

/-- Type `A₁ × A₁`: the two simple roots are orthogonal and their square lengths are arbitrary
units: for units `a`, `b` there is an invariant form with `(α_0, α_0) = a` and
`(α_1, α_1) = b`. -/
theorem exists_form_typeA1A1 (a b : kˣ) :
    ∃ B : typeA1A1.InvariantForm k, B.1 0 0 = a ∧ B.1 1 1 = b ∧ B.1 0 1 = 0 := by
  refine ⟨⟨fun i j => if i = j then ![(a : k), b] i else 0, fun i j => ?_, fun i j => ?_,
    fun i => ?_⟩, rfl, rfl, rfl⟩
  · dsimp only
    by_cases h : i = j
    · rw [h]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · dsimp only
    by_cases h : i = j
    · rw [h, if_pos rfl, typeA1A1_cartan_self]
      push_cast
      ring
    · rw [if_neg h, if_pos rfl, typeA1A1_cartan_of_ne h, Int.cast_zero, mul_zero, mul_zero]
  · dsimp only
    rw [if_pos rfl]
    fin_cases i
    · exact a.isUnit
    · exact b.isUnit

/-- Type `A₂`: in an invariant form the two simple roots have the same square length and
`(α_0, α_1) = -(α_0, α_0) / 2`, so that the form is a multiple of the Cartan matrix; the
identity matrix, in which the simple roots are orthogonal, is not an invariant form. -/
theorem form_typeA_two [Nontrivial k] (B : (typeA 2).InvariantForm k) :
    B.1 1 1 = B.1 0 0 ∧ 2 * B.1 0 1 = -B.1 0 0 ∧ B.1 0 1 ≠ 0 := by
  have h01 : 2 * B.1 0 1 = -B.1 0 0 := by
    rw [B.2.2.1 0 1, show (typeA 2).cartan 0 1 = -1 from rfl]
    push_cast
    ring
  have h10 : 2 * B.1 1 0 = -B.1 1 1 := by
    rw [B.2.2.1 1 0, show (typeA 2).cartan 1 0 = -1 from rfl]
    push_cast
    ring
  refine ⟨?_, h01, fun h => (B.2.2.2 0).ne_zero ?_⟩
  · rw [B.2.1 1 0, h01] at h10
    exact (neg_injective h10).symm
  · rw [h, mul_zero] at h01
    exact neg_eq_zero.1 h01.symm

end Examples

section Form

variable (k : Type*) [CommRing k] [Algebra ℚ k] {I : Type*} (C : CartanDatum I)
  (B : C.InvariantForm k)

/-- One simple factor, the case of the sources: for the multiple `(α_i, α_j) = 2 s d_i a_ij` of
the form `d_i a_ij` the algebra is the Drinfeld–Jimbo algebra `U_h(𝔤)` at `q = e^{s h}`, by an
isomorphism that matches the generators `E_i`, `F_i`, `H_i` and the elements `K_i`.  The form of
Habiro and Lê, `(α_i, α_j) = d_i a_ij`, is the case `s = 1/2`: their algebra at `v = e^{h/2}`. -/
theorem exists_algEquiv_uhB_of_eq (s : k)
    (hs : ∀ i j, B.1 i j = 2 * s * (C.d i : k) * (C.cartan i j : k)) :
    ∃ φ : UhComp k C B ≃ₐ[k⟦X⟧] UhB k C (PowerSeries.C s),
      (∀ i, φ (genE k C B i) = UhB.E k C (PowerSeries.C s) i) ∧
      (∀ i, φ (genF k C B i) = UhB.F k C (PowerSeries.C s) i) ∧
      (∀ i, φ (genH k C B i) = UhB.H k C (PowerSeries.C s) i) ∧
      ∀ i, φ (genK k C B i) = (UhB.K k C (PowerSeries.C s) i : UhB k C _) :=
  ofSeries.exists_algEquiv_uhB_of_const k C (C.formConstant k B)
    (PowerSeries.C s) fun κ => CartanDatum.family_eq_C_of_form_eq k C (C.formConstant k B) B
      (fun _ => rfl) s hs κ

/-- The case of the source: Habiro and Lê's inner product `(α_i, α_j) = d_i a_ij` exists, and
its algebra is `U_h(𝔤)` at `v = e^{h/2}`, `UhB k C` at the constant `1/2`, by an isomorphism
that matches the generators and the `K_i`. -/
theorem exists_algEquiv_uhB_half :
    ∃ B : C.InvariantForm k, (∀ i, B.1 i i = 2 * (C.d i : k)) ∧
      ∃ φ : UhComp k C B ≃ₐ[k⟦X⟧] UhB k C (PowerSeries.C (algebraMap ℚ k 2⁻¹)),
        (∀ i, φ (genE k C B i) = UhB.E k C _ i) ∧ (∀ i, φ (genF k C B i) = UhB.F k C _ i) ∧
        (∀ i, φ (genH k C B i) = UhB.H k C _ i) ∧
        ∀ i, φ (genK k C B i) =
          (UhB.K k C (PowerSeries.C (algebraMap ℚ k 2⁻¹)) i : UhB k C _) := by
  obtain ⟨B, hB, -⟩ := exists_form_eq_d_mul_cartan k C
  have h2 : 2 * algebraMap ℚ k 2⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  refine ⟨B, fun i => ?_, exists_algEquiv_uhB_of_eq k C B _ fun i j => ?_⟩
  · rw [hB, C.cartan_diag]
    push_cast
    ring
  · rw [hB, h2, one_mul]

/-- The Cartan generators commute, and `[H_i, E_j] = a_ij E_j`, `[H_i, F_j] = -a_ij F_j`: the
`H_i` are the coroots, whatever the form. -/
theorem commutator_H (i j : I) :
    genH k C B i * genH k C B j = genH k C B j * genH k C B i ∧
    genH k C B i * genE k C B j - genE k C B j * genH k C B i =
      C.cartan i j • genE k C B j ∧
    genH k C B i * genF k C B j - genF k C B j * genH k C B i =
      -(C.cartan i j • genF k C B j) :=
  ⟨ofSeries.H_mul_H_comm k C (C.formConstant k B) i j,
    ofSeries.commutator_H_E k C (C.formConstant k B) i j,
    ofSeries.commutator_H_F k C (C.formConstant k B) i j⟩

/-- The element `H_α` of Habiro and Lê for the simple root `α = α_i`:
`H_α = ((α, α) / 2) • H_i`, so that `H_α E_β - E_β H_α = (α, β) E_β`. -/
noncomputable def rootH (i : I) : UhComp k C B :=
  PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) • genH k C B i

/-- Relations (49) and (50) of Habiro and Lê: the elements `H_α` commute,
`H_α E_β - E_β H_α = (α, β) E_β` and `H_α F_β - F_β H_α = -(α, β) F_β`, with the inner
products `(α_i, α_j) = B.1 i j` of the simple roots. -/
theorem rootH_relations (i j : I) :
    rootH k C B i * rootH k C B j = rootH k C B j * rootH k C B i ∧
    rootH k C B i * genE k C B j - genE k C B j * rootH k C B i =
      PowerSeries.C (B.1 i j) • genE k C B j ∧
    rootH k C B i * genF k C B j - genF k C B j * rootH k C B i =
      -(PowerSeries.C (B.1 i j) • genF k C B j) := by
  have key : ∀ t : C.Component → k⟦X⟧, ∀ a b : k⟦X⟧,
      (a • ofSeries.H k C t i) * (b • ofSeries.H k C t j) =
        (b • ofSeries.H k C t j) * (a • ofSeries.H k C t i) ∧
      (a • ofSeries.H k C t i) * ofSeries.E k C t j -
          ofSeries.E k C t j * (a • ofSeries.H k C t i) =
        (a * (C.cartan i j : k⟦X⟧)) • ofSeries.E k C t j ∧
      (a • ofSeries.H k C t i) * ofSeries.F k C t j -
          ofSeries.F k C t j * (a • ofSeries.H k C t i) =
        -((a * (C.cartan i j : k⟦X⟧)) • ofSeries.F k C t j) := by
    intro t a b
    refine ⟨?_, ?_, ?_⟩
    · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm, ofSeries.H_mul_H_comm k C t i j]
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ofSeries.commutator_H_E k C t i j,
        ← Int.cast_smul_eq_zsmul k⟦X⟧ (C.cartan i j), smul_smul]
    · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ofSeries.commutator_H_F k C t i j, smul_neg,
        ← Int.cast_smul_eq_zsmul k⟦X⟧ (C.cartan i j), smul_smul]
  have h := key (C.formConstant k B)
    (PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i)) (PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 j j))
  rw [← map_intCast (PowerSeries.C (R := k)), ← map_mul, mul_assoc,
    ← (form_apply_eq k C B i j).1] at h
  exact h

/-- The elements `K_i` as exponentials: `K_α = exp (h H_α / 2)`, as in the source, which is
`exp (h ((α, α) / 4) H_i)` in terms of the coroot `H_i`. -/
theorem genK_eq_exp (i : I) :
    (genK k C B i : UhComp k C B) =
        Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • rootH k C B i) ∧
      (genK k C B i : UhComp k C B) =
        Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i) : k⟦X⟧) •
          genH k C B i) := by
  have h1 : (genK k C B i : UhComp k C B) =
      Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i) : k⟦X⟧) •
        genH k C B i) := by
    have h := ofSeries.K_eq_cartanEval k C (C.formConstant k B) i
    rw [UhB.cartanEval_exp_eq_exp, CartanDatum.nsmul_family_of_form k C (C.formConstant k B) B
        (fun _ => rfl)] at h
    exact h
  have h2 : (genK k C B i : UhComp k C B) =
      Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
        (PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i i) • genH k C B i)) := by
    rw [h1, smul_smul, mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]
    norm_num
  exact ⟨h2, h1⟩

/-- Relation (51) of Habiro and Lê: `E_i F_j = F_j E_i` for `i ≠ j`, and
`(v_i - v_i⁻¹) (E_i F_i - F_i E_i) = K_i - K_i⁻¹`, where `v_i = e^{h (α_i, α_i) / 4}` is their
`v_α = v^{(α, α) / 2}`, `v = e^{h/2}`. -/
theorem commutator_E_F (i j : I) :
    (i ≠ j → genE k C B i * genF k C B j = genF k C B j * genE k C B i) ∧
    (((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i)) : (k⟦X⟧)ˣ) : k⟦X⟧) -
        (((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        (genE k C B i * genF k C B i - genF k C B i * genE k C B i) =
      (genK k C B i : UhComp k C B) - ((genK k C B i)⁻¹ : (UhComp k C B)ˣ) := by
  have h := ofSeries.smul_commutator_E_F k C (C.formConstant k B) i
  rw [CartanDatum.q_family_pow k C (C.formConstant k B) B (fun _ => rfl)] at h
  exact ⟨fun hij => sub_eq_zero.1
      (ofSeries.commutator_E_F_of_ne k C (C.formConstant k B) hij), h⟩

/-- The presentation of the quantum group of a Lie algebra with a chosen invariant form: there
is a unit `c` of `k⟦X⟧`, with constant term `(α_i, α_i) / 2`, such that `X⁺ = c • E_i` and
`X⁻ = F_i` satisfy `h [X⁺, X⁻] = 2 sinh (h H_α / 2)`, the right side being written as
`exp (h H_α / 2) - K_i⁻¹` with `K_i = exp (h H_α / 2)`, `genK_eq_exp`. -/
theorem exists_unit_smul_commutator_sinh (i : I) :
    ∃ c : (k⟦X⟧)ˣ, PowerSeries.constantCoeff (c : k⟦X⟧) = algebraMap ℚ k 2⁻¹ * B.1 i i ∧
      (X : k⟦X⟧) • (((c : k⟦X⟧) • genE k C B i) * genF k C B i -
          genF k C B i * ((c : k⟦X⟧) • genE k C B i)) =
        Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • rootH k C B i) -
          ((genK k C B i)⁻¹ : (UhComp k C B)ˣ) := by
  set a : k⟦X⟧ := PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i) with ha
  set d : k⟦X⟧ := ((UhB.q k a : (k⟦X⟧)ˣ) : k⟦X⟧) - (((UhB.q k a)⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) with hd
  have h0 : coeff 0 d = 0 := by
    rw [hd, ← UhB.q_neg_eq, map_sub, UhB.q_coeff_zero, UhB.q_coeff_zero, sub_self]
  have h1 : coeff 1 d = algebraMap ℚ k 2⁻¹ * B.1 i i := by
    rw [hd, ← UhB.q_neg_eq, map_sub, UhB.q_coeff_one, UhB.q_coeff_one, map_neg, sub_neg_eq_add,
      ha, constantCoeff_C, ← add_mul, ← map_add]
    norm_num
  obtain ⟨e, he⟩ : (X : k⟦X⟧) ∣ d := by
    rwa [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
  have he0 : constantCoeff e = algebraMap ℚ k 2⁻¹ * B.1 i i := by
    rw [he, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h1
    exact h1
  have hu : IsUnit e := by
    rw [PowerSeries.isUnit_iff_constantCoeff, he0]
    exact ((IsUnit.mk0 _ (inv_ne_zero two_ne_zero)).map _).mul (B.2.2.2 i)
  refine ⟨hu.unit, by rw [IsUnit.unit_spec]; exact he0, ?_⟩
  rw [IsUnit.unit_spec, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, ← he, hd, ha,
    (commutator_E_F k C B i i).2, ← (genK_eq_exp k C B i).1]

/-- Relation (55) of Habiro and Lê: `K_α E_β = v^{(α, β)} E_β K_α` and
`K_α F_β = v^{-(α, β)} F_β K_α` for simple roots `α = α_i`, `β = α_j`, where
`v^{(α, β)} = e^{h (α_i, α_j) / 2}`. -/
theorem genK_mul (i j : I) :
    (genK k C B i : UhComp k C B) * genE k C B j =
        ((UhB.q k (PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i j)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (genE k C B j * genK k C B i) ∧
      (genK k C B i : UhComp k C B) * genF k C B j =
        (((UhB.q k (PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i j)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) •
          (genF k C B j * genK k C B i) := by
  have hE := ofSeries.K_mul_E_eq k C (C.formConstant k B) i j
  have hF := ofSeries.K_mul_F_eq k C (C.formConstant k B) i j
  rw [CartanDatum.q_family_pow_zpow k C (C.formConstant k B) B (fun _ => rfl)] at hE
  rw [zpow_neg, CartanDatum.q_family_pow_zpow k C (C.formConstant k B) B (fun _ => rfl)] at hF
  exact ⟨hE, hF⟩

/-- Relations (52) and (53) of Habiro and Lê: the quantum Serre relations between the `E_i` and
between the `F_i`, with the quantum binomial coefficients at `v_i = e^{h (α_i, α_i) / 4}`. -/
theorem serre {i j : I} (hij : i ≠ j) :
    qSerre k⟦X⟧ (UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i))) (C.serreExp i j)
        (genE k C B i) (genE k C B j) = 0 ∧
      qSerre k⟦X⟧ (UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i))) (C.serreExp i j)
        (genF k C B i) (genF k C B j) = 0 := by
  have hE := ofSeries.serre_E k C (C.formConstant k B) hij
  have hF := ofSeries.serre_F k C (C.formConstant k B) hij
  rw [CartanDatum.q_family_pow k C (C.formConstant k B) B (fun _ => rfl)] at hE hF
  exact ⟨hE, hF⟩

/-- The universal property of the presentation: elements `e i`, `f i`, `h i` of a separated
complete `k⟦X⟧`-algebra that satisfy the defining relations, those of the node `i` at
`v_i = e^{h (α_i, α_i) / 4}`, are the images of the generators under a unique homomorphism of
`k⟦X⟧`-algebras.  The relation between `e i` and `f i` is
`[e_i, f_i] = sinh(u h_i) / sinh(u)` with `u = h (α_i, α_i) / 4`, the quotient
`(K_i - K_i⁻¹) / (v_i - v_i⁻¹)` as a power series in `h_i`. -/
theorem existsUnique_algHom_uhComp {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (e f h : I → A)
    (hhh : ∀ i j, h i * h j = h j * h i)
    (hhe : ∀ i j, h i * e j - e j * h i = C.cartan i j • e j)
    (hhf : ∀ i j, h i * f j - f j * h i = -(C.cartan i j • f j))
    (hef : ∀ i, e i * f i - f i * e i =
      UhB.cartanEval k (h i)
        (UhB.cartanSeries k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i))))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j →
      qSerre k⟦X⟧ (UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i))) (C.serreExp i j)
        (e i) (e j) = 0)
    (hsf : ∀ i j, i ≠ j →
      qSerre k⟦X⟧ (UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i))) (C.serreExp i j)
        (f i) (f j) = 0) :
    ∃! φ : UhComp k C B →ₐ[k⟦X⟧] A,
      (∀ i, φ (genE k C B i) = e i) ∧ (∀ i, φ (genF k C B i) = f i) ∧
        ∀ i, φ (genH k C B i) = h i :=
  ofSeries.existsUnique_algHom k C (C.formConstant k B) e f h hhh hhe hhf
    (fun i => (CartanDatum.nsmul_family_of_form k C (C.formConstant k B) B (fun _ => rfl) i).symm ▸
      hef i)
    hef'
    (fun i j hij => (CartanDatum.q_family_pow k C (C.formConstant k B) B (fun _ => rfl) i).symm ▸
      hse i j hij)
    (fun i j hij => (CartanDatum.q_family_pow k C (C.formConstant k B) B (fun _ => rfl) i).symm ▸
      hsf i j hij)

/-- The algebra is separated and complete for the `h`-adic topology. -/
theorem isAdicComplete_uhComp : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (UhComp k C B) :=
  (inferInstance :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (ofSeries k C (C.formConstant k B)))

end Form

section RankOne

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum (Fin 1))
  (B : C.InvariantForm k)

/-- Rank one, the vector representation: there is a homomorphism of `k⟦X⟧`-algebras to the
`2 × 2` matrices over `k⟦X⟧` that sends `E`, `F`, `H` to `e₁₂`, `e₂₁`, `diag(1, -1)` and `K` to
`diag(v, v⁻¹)`, where `v = e^{h (α, α) / 4}` for the simple root `α`. -/
theorem exists_algHom_matrix_two :
    ∃ ρ : UhComp k C B →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧,
      ρ (genE k C B 0) = !![0, 1; 0, 0] ∧ ρ (genF k C B 0) = !![0, 0; 1, 0] ∧
        ρ (genH k C B 0) = !![1, 0; 0, -1] ∧
          ρ (genK k C B 0) =
            !![((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0)) : (k⟦X⟧)ˣ) : k⟦X⟧), 0;
              0, (((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0)))⁻¹ : (k⟦X⟧)ˣ) :
                k⟦X⟧)] := by
  have h := ofSeries.exists_algHom_matrix_K k C (C.formConstant k B)
  rw [CartanDatum.q_family_pow k C (C.formConstant k B) B (fun _ => rfl)] at h
  exact h

/-- The example `U_h(𝔰𝔩₂)` of Habiro and Lê, rank one: the generators `H`, `E`, `F` satisfy
`HE - EH = 2E` and `HF - FH = -2F`, whatever the form. -/
theorem rank_one_commutator_H :
    genH k C B 0 * genE k C B 0 - genE k C B 0 * genH k C B 0 =
      (2 : ℤ) • genE k C B 0 ∧
    genH k C B 0 * genF k C B 0 - genF k C B 0 * genH k C B 0 =
      -((2 : ℤ) • genF k C B 0) := by
  have hH := commutator_H k C B 0 0
  rw [C.cartan_diag 0] at hH
  exact ⟨hH.2.1, hH.2.2⟩

/-- The example `U_h(𝔰𝔩₂)` of Habiro and Lê, rank one with `(α, α) = 2`: the element `H_α` is
the generator `H`, `K = exp(h H / 2)` and `(v - v⁻¹) (EF - FE) = K - K⁻¹` with `v = e^{h/2}`. -/
theorem rank_one_commutator_E_F (h1 : B.1 0 0 = 2) :
    rootH k C B 0 = genH k C B 0 ∧
    (genK k C B 0 : UhComp k C B) =
      Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • genH k C B 0) ∧
    ∃ v : (k⟦X⟧)ˣ, v = UhB.q k (PowerSeries.C (algebraMap ℚ k 2⁻¹)) ∧
      ((v : k⟦X⟧) - ((v⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (genE k C B 0 * genF k C B 0 - genF k C B 0 * genE k C B 0) =
        (genK k C B 0 : UhComp k C B) -
          ((genK k C B 0)⁻¹ : (UhComp k C B)ˣ) := by
  have h2 : algebraMap ℚ k 4⁻¹ * B.1 0 0 = algebraMap ℚ k 2⁻¹ := by
    rw [h1, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
    norm_num
  have h3 : algebraMap ℚ k 2⁻¹ * B.1 0 0 = 1 := by
    rw [h1, ← map_ofNat (algebraMap ℚ k) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have hEF := (commutator_E_F k C B 0 0).2
  have hK := (genK_eq_exp k C B 0).2
  rw [h2] at hEF hK
  exact ⟨by rw [rootH, h3, map_one, one_smul], hK, _, rfl, hEF⟩

/-- Rank one: a representation that sends `H` to `diag(1, -1)` sends `K` to a matrix whose first
entry is `1 + ((α, α) / 4) h + …`: the form is read off the algebra; the entry is `e^{h/2}` for
the form of Habiro and Lê, `(α, α) = 2`. -/
theorem coeff_map_genK (ρ : UhComp k C B →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hH : ρ (genH k C B 0) = !![1, 0; 0, -1]) :
    coeff 0 (ρ (genK k C B 0) 0 0) = 1 ∧
      coeff 1 (ρ (genK k C B 0) 0 0) = algebraMap ℚ k 4⁻¹ * B.1 0 0 := by
  have key : ∀ (t : C.Component → k⟦X⟧)
      (σ : ofSeries k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧),
      σ (ofSeries.H k C t 0) = !![1, 0; 0, -1] →
      σ (ofSeries.K k C t 0 : ofSeries k C t) 0 0 =
        ((UhB.q k (t (C.component 0)) ^ C.d 0 : (k⟦X⟧)ˣ) : k⟦X⟧) := by
    intro t σ hσ
    have h1 : (Polynomial.evalRingHom (1 : k)).comp Polynomial.C = RingHom.id k := by
      ext r
      simp
    rw [ofSeries.K_eq_cartanEval, UhB.map_cartanEval, hσ, UhB.rankOneH_eq, UhB.cartanEval_diagonal,
      UhB.q_pow_val]
    simp [UhB.map_exp_subst_cartanArg, h1]
  have hK := key (C.formConstant k B) ρ hH
  rw [CartanDatum.q_family_pow k C (C.formConstant k B) B (fun _ => rfl)] at hK
  have h0 := UhB.q_coeff_zero k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0))
  have h1 := UhB.q_coeff_one k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0))
  rw [constantCoeff_C] at h1
  exact ⟨hK ▸ h0, hK ▸ h1⟩

/-- Rank one, the adjoint representation: there is a homomorphism of `k⟦X⟧`-algebras to the
`3 × 3` matrices over `k⟦X⟧` that sends `H` to `diag(2, 0, -2)`, `E` to `e₁₂ + [2] e₂₃` and `F`
to `[2] e₂₁ + e₃₂`, where `[2] = v + v⁻¹` is the quantum integer at `v = e^{h (α, α) / 4}`. -/
theorem exists_algHom_matrix_adjoint :
    ∃ (ρ : UhComp k C B →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧) (x : k⟦X⟧),
      x = ((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) +
        (((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) ∧
      ρ (genE k C B 0) = !![0, 1, 0; 0, 0, x; 0, 0, 0] ∧
      ρ (genF k C B 0) = !![0, 0, 0; x, 0, 0; 0, 1, 0] ∧
      ρ (genH k C B 0) = !![2, 0, 0; 0, 0, 0; 0, 0, -2] := by
  obtain ⟨ρ, hE, hF, hH⟩ :=
    ofSeries.exists_algHom_matrix_three k C (C.formConstant k B)
  rw [CartanDatum.q_family_pow k C (C.formConstant k B) B (fun _ => rfl)] at hE hF
  exact ⟨ρ, _, rfl, hE, hF, hH⟩

/-- In rank one the generators are not zero and the algebra is not commutative. -/
theorem genE_genF_genH_ne_zero [Nontrivial k] :
    genE k C B 0 ≠ 0 ∧ genF k C B 0 ≠ 0 ∧ genH k C B 0 ≠ 0 ∧
      genE k C B 0 * genF k C B 0 ≠ genF k C B 0 * genE k C B 0 :=
  ⟨(ofSeries.generators_ne_zero k C (C.formConstant k B)).1,
    (ofSeries.generators_ne_zero k C (C.formConstant k B)).2.1,
    (ofSeries.generators_ne_zero k C (C.formConstant k B)).2.2,
    ofSeries.E_mul_F_ne k C (C.formConstant k B)⟩

/-- The example `U_h(𝔰𝔩₂)` of Habiro and Lê with nothing assumed: a Cartan datum of rank one has
an invariant form with `(α, α) = 2`, and in the algebra of that form `K = exp(h H / 2)`,
`(v - v⁻¹) (E F - F E) = K - K⁻¹` with `v = e^{h/2}`, and `E F ≠ F E`. -/
theorem exists_form_slTwo [Nontrivial k] :
    ∃ B : C.InvariantForm k,
      B.1 0 0 = 2 ∧
      (genK k C B 0 : UhComp k C B) =
        Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) • genH k C B 0) ∧
      (((UhB.q k (PowerSeries.C (algebraMap ℚ k 2⁻¹)) : (k⟦X⟧)ˣ) : k⟦X⟧) -
            (((UhB.q k (PowerSeries.C (algebraMap ℚ k 2⁻¹)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          (genE k C B 0 * genF k C B 0 - genF k C B 0 * genE k C B 0) =
        (genK k C B 0 : UhComp k C B) -
          ((genK k C B 0)⁻¹ : (UhComp k C B)ˣ) ∧
      genE k C B 0 * genF k C B 0 ≠ genF k C B 0 * genE k C B 0 := by
  have hd : (2 * (C.d 0 : ℚ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (C.d_pos 0).ne')
  have hu : IsUnit (algebraMap ℚ k (1 / (2 * C.d 0))) :=
    (IsUnit.mk0 _ (one_div_ne_zero hd)).map _
  have h1 : (CartanDatum.formOfScale k C fun _ => hu.unit).1 0 0 = 2 := by
    rw [CartanDatum.formOfScale_const_apply, IsUnit.unit_spec, C.cartan_diag 0,
      ← map_natCast (algebraMap ℚ k), ← map_ofNat (algebraMap ℚ k) 2,
      ← map_intCast (algebraMap ℚ k), ← map_mul, ← map_mul, ← map_mul]
    congr 1
    have hd0 : (C.d 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos 0).ne'
    push_cast
    field_simp
  obtain ⟨v, rfl, hEF⟩ := (rank_one_commutator_E_F k C _ h1).2.2
  exact ⟨_, h1, (rank_one_commutator_E_F k C _ h1).2.1, hEF,
    (genE_genF_genH_ne_zero k C _).2.2.2⟩

end RankOne

section TwoComponents

open CartanDatum Kronecker

variable (k : Type*) [CommRing k] [Algebra ℚ k]
  (B : typeA1A1.InvariantForm k)

/-- Two simple factors, type `A₁ × A₁`: there is a homomorphism of `k⟦X⟧`-algebras to the matrices
on `k⟦X⟧² ⊗ k⟦X⟧²` in which `E_0`, `F_0` act on the first factor and `E_1`, `F_1` on the second by
the matrix units `e₁₂`, `e₂₁`; in it `H_0`, `H_1` act by `diag(1, -1)` on the two factors, as in
the next test. -/
theorem exists_algHom_matrix_pair_generators :
    ∃ ρ : UhComp k typeA1A1 B →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧,
      ρ (genE k typeA1A1 B 0) = !![0, 1; 0, 0] ⊗ₖ 1 ∧
      ρ (genE k typeA1A1 B 1) = 1 ⊗ₖ !![0, 1; 0, 0] ∧
      ρ (genF k typeA1A1 B 0) = !![0, 0; 1, 0] ⊗ₖ 1 ∧
      ρ (genF k typeA1A1 B 1) = 1 ⊗ₖ !![0, 0; 1, 0] :=
  ⟨ofSeries.pairRep k _, ofSeries.pairRep_E k _ 0, ofSeries.pairRep_E k _ 1,
    ofSeries.pairRep_F k _ 0, ofSeries.pairRep_F k _ 1⟩

/-- Two simple factors, type `A₁ × A₁`: there is a homomorphism of `k⟦X⟧`-algebras to the matrices
on `k⟦X⟧² ⊗ k⟦X⟧²` in which `H_0` and `H_1` are `diag(1, -1)` on the first and on the second factor,
and in which the first diagonal entry of `K_i`, the series `e^{h (α_i, α_i) / 4}`, has the linear
term `(α_i, α_i) / 4` for both nodes.  The two square lengths are any two units, by
`exists_form_typeA1A1`: each factor is deformed at the scale of its own form. -/
theorem exists_algHom_matrix_pair :
    ∃ ρ : UhComp k typeA1A1 B →ₐ[k⟦X⟧] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k⟦X⟧,
      ρ (genH k typeA1A1 B 0) = !![1, 0; 0, -1] ⊗ₖ 1 ∧
      ρ (genH k typeA1A1 B 1) = 1 ⊗ₖ !![1, 0; 0, -1] ∧
      ∀ i, coeff 1 (ρ (genK k typeA1A1 B i) (0, 0) (0, 0)) = algebraMap ℚ k 4⁻¹ * B.1 i i := by
  have e : ∀ i : Fin 2, constantCoeff (typeA1A1.formConstant k B (typeA1A1.component i)) =
      algebraMap ℚ k 4⁻¹ * B.1 i i := by
    intro i
    have h := CartanDatum.nsmul_family_of_form k typeA1A1 (typeA1A1.formConstant k B) B
      (fun _ => rfl) i
    rw [typeA1A1_d, one_smul] at h
    rw [h, constantCoeff_C]
  have h0 := ofSeries.coeff_one_pairRep_K_zero k (typeA1A1.formConstant k B)
  have h1 := ofSeries.coeff_one_pairRep_K_one k (typeA1A1.formConstant k B)
  rw [e] at h0 h1
  refine ⟨ofSeries.pairRep k _, ofSeries.pairRep_H k _ 0, ofSeries.pairRep_H k _ 1, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1

/-- In type `A₁ × A₁` the generators of the two components commute, and the product `E_0 E_1` is
not zero. -/
theorem genE_zero_mul_genE_one [Nontrivial k] :
    genE k typeA1A1 B 0 * genE k typeA1A1 B 1 =
        genE k typeA1A1 B 1 * genE k typeA1A1 B 0 ∧
      genE k typeA1A1 B 0 * genE k typeA1A1 B 1 ≠ 0 :=
  ofSeries.E_zero_mul_E_one_comm_ne_zero k (typeA1A1.formConstant k B)

end TwoComponents

section JoinedNodes

open CartanDatum

variable (k : Type*) [CommRing k] [Algebra ℚ k]
  (B : (typeA 2).InvariantForm k)

/-- Type `A₂`, two joined nodes: the coefficient of the quantum Serre relation is forced: a
relation `E_0² E_1 - x E_0 E_1 E_0 + E_1 E_0² = 0` with a scalar `x` holds only for
`x = v + v⁻¹`, where `v = e^{h (α, α) / 4}` for the square length `(α, α)` of the roots. -/
theorem serre_coefficient_unique (x : k⟦X⟧)
    (h : genE k (typeA 2) B 0 ^ 2 * genE k (typeA 2) B 1 -
        x • (genE k (typeA 2) B 0 * genE k (typeA 2) B 1 * genE k (typeA 2) B 0) +
      genE k (typeA 2) B 1 * genE k (typeA 2) B 0 ^ 2 = 0) :
    x = ((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0)) : (k⟦X⟧)ˣ) : k⟦X⟧) +
      (((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧) := by
  have hq := CartanDatum.q_family_pow k (typeA 2) ((typeA 2).formConstant k B) B (fun _ => rfl) 0
  rw [show (typeA 2).d 0 = 1 from rfl, pow_one] at hq
  have hx := ofSeries.serre_coefficient_eq k
    ((typeA 2).formConstant k B) x h
  rw [hq] at hx
  exact hx

/-- Type `A₂`, the vector representation: there is a homomorphism of `k⟦X⟧`-algebras to the
`3 × 3` matrices over `k⟦X⟧` that sends `E_0`, `E_1` to the matrix units `e₁₂`, `e₂₃` and `F_0`,
`F_1` to `e₂₁`, `e₃₂`; in it `H_0`, `H_1` are `diag(1, -1, 0)`, `diag(0, 1, -1)`, as in the next
test. -/
theorem exists_algHom_matrix_typeA_two :
    ∃ ρ : UhComp k (typeA 2) B →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧,
      ρ (genE k (typeA 2) B 0) = Matrix.single 0 1 1 ∧
      ρ (genE k (typeA 2) B 1) = Matrix.single 1 2 1 ∧
      ρ (genF k (typeA 2) B 0) = Matrix.single 1 0 1 ∧
      ρ (genF k (typeA 2) B 1) = Matrix.single 2 1 1 := by
  refine ⟨ofSeries.vectorRepA2 k _, ?_, ?_, ?_, ?_⟩
  · refine (ofSeries.vectorRepA2_E k _ 0).trans ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, Matrix.single]
  · refine (ofSeries.vectorRepA2_E k _ 1).trans ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, Matrix.single]
  · refine (ofSeries.vectorRepA2_F k _ 0).trans ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, Matrix.single]
  · refine (ofSeries.vectorRepA2_F k _ 1).trans ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, Matrix.single]

/-- Type `A₂`: a representation on `k⟦X⟧³` in which `H_0`, `H_1` are `diag(1, -1, 0)`,
`diag(0, 1, -1)` and `K_0`, `K_1` are `diag(v, v⁻¹, 1)`, `diag(1, v, v⁻¹)`, where
`v = e^{h (α, α) / 4}` for the square length `(α, α)` of the roots. -/
theorem exists_algHom_matrix_typeA_two_genK :
    ∃ (ρ : UhComp k (typeA 2) B →ₐ[k⟦X⟧] Matrix (Fin 3) (Fin 3) k⟦X⟧) (v : (k⟦X⟧)ˣ),
      v = UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 0 0)) ∧
      ρ (genH k (typeA 2) B 0) = Matrix.diagonal ![1, -1, 0] ∧
      ρ (genH k (typeA 2) B 1) = Matrix.diagonal ![0, 1, -1] ∧
      ρ (genK k (typeA 2) B 0) =
        Matrix.diagonal ![(v : k⟦X⟧), ((v⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 1] ∧
      ρ (genK k (typeA 2) B 1) =
        Matrix.diagonal ![1, (v : k⟦X⟧), ((v⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  have hq := CartanDatum.q_family_pow k (typeA 2) ((typeA 2).formConstant k B) B (fun _ => rfl) 0
  rw [show (typeA 2).d 0 = 1 from rfl, pow_one] at hq
  have key : ∀ (t : (typeA 2).Component → k⟦X⟧) (v : (k⟦X⟧)ˣ),
      UhB.q k (t ((typeA 2).component 0)) = v →
      ofSeries.vectorRepA2 k t (ofSeries.H k (typeA 2) t 0) = Matrix.diagonal ![1, -1, 0] ∧
      ofSeries.vectorRepA2 k t (ofSeries.H k (typeA 2) t 1) = Matrix.diagonal ![0, 1, -1] ∧
      ofSeries.vectorRepA2 k t (ofSeries.K k (typeA 2) t 0 : ofSeries k (typeA 2) t) =
        Matrix.diagonal ![(v : k⟦X⟧), ((v⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧), 1] ∧
      ofSeries.vectorRepA2 k t (ofSeries.K k (typeA 2) t 1 : ofSeries k (typeA 2) t) =
        Matrix.diagonal ![1, (v : k⟦X⟧), ((v⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
    rintro t v rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ofSeries.vectorRepA2_H]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [UhB.vectorH, UhB.vectorWeight, Matrix.diagonal]
    · rw [ofSeries.vectorRepA2_H]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [UhB.vectorH, UhB.vectorWeight, Matrix.diagonal]
    · rw [ofSeries.vectorRepA2_K]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Sl3Vector.K, Matrix.diagonal]
    · rw [ofSeries.vectorRepA2_K]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Sl3Vector.K, Matrix.diagonal]
  exact ⟨ofSeries.vectorRepA2 k _, _, rfl,
    key ((typeA 2).formConstant k B) _ hq⟩

/-- In type `A₂` the generators `E_0` and `E_1` of the two joined nodes do not commute. -/
theorem genE_zero_mul_genE_one_ne [Nontrivial k] :
    genE k (typeA 2) B 0 * genE k (typeA 2) B 1 ≠
      genE k (typeA 2) B 1 * genE k (typeA 2) B 0 :=
  ofSeries.E_zero_mul_E_one_ne_typeA_two k ((typeA 2).formConstant k B)

end JoinedNodes

section TypeBTwo

open CartanDatum

variable (k : Type*) [CommRing k] [Algebra ℚ k]
  (B : typeB2.InvariantForm k)

/-- Type `B₂`, two roots of different lengths: `a_01 = -2`, `a_10 = -1`, so that `α_0` is the
short root and `α_1` the long one: `(α_1, α_1) = 2 (α_0, α_0)` in every invariant form, and the
parameters are `v_0 = e^{h (α_0, α_0) / 4}` and `v_1 = e^{h (α_1, α_1) / 4} = v_0²`.  With the
long root repeated the quantum Serre relation has degree two, `1 - a_10 = 2`, and its
coefficient is taken at the parameter `v_1` of the repeated generator: a relation
`E_1² E_0 - x E_1 E_0 E_1 + E_0 E_1² = 0` with a scalar `x` holds exactly for
`x = v_1 + v_1⁻¹`.  In the tensor square of the spin representation on `k⟦X⟧⁴` the images of
`e₃ ⊗ e₃` under the three monomials have the coefficients `0`, `1` and `v_1 + v_1⁻¹` at
`e₁ ⊗ e₂`. -/
theorem serre_coefficient_iff_typeB_two (x : k⟦X⟧) :
    B.1 1 1 = 2 * B.1 0 0 ∧
    (genE k typeB2 B 1 ^ 2 * genE k typeB2 B 0 -
          x • (genE k typeB2 B 1 * genE k typeB2 B 0 * genE k typeB2 B 1) +
        genE k typeB2 B 0 * genE k typeB2 B 1 ^ 2 = 0 ↔
      x = ((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 1 1)) : (k⟦X⟧)ˣ) : k⟦X⟧) +
        (((UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 1 1)))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) := by
  have h01 : 2 * B.1 0 1 = -(2 * B.1 0 0) := by
    rw [B.2.2.1 0 1, show typeB2.cartan 0 1 = -2 from by decide]
    push_cast
    ring
  have h10 : 2 * B.1 0 1 = -B.1 1 1 := by
    rw [B.2.1 0 1, B.2.2.1 1 0, show typeB2.cartan 1 0 = -1 from by decide]
    push_cast
    ring
  have hq := CartanDatum.q_family_pow k typeB2 (typeB2.formConstant k B) B (fun _ => rfl) 1
  rw [show typeB2.d 1 = 2 from rfl] at hq
  refine ⟨neg_injective (h10.symm.trans h01), fun h => ?_, fun h => ?_⟩
  · have hx := ofSeries.eq_of_serre_long_smul_eq_zero k (typeB2.formConstant k B) x h
    rw [show typeB2.formConstant k B (typeB2.component 0) =
      typeB2.formConstant k B (typeB2.component 1) from congrArg _ (typeB2_component_eq 0 1),
      hq] at hx
    exact hx
  · have hs := ofSeries.serre_E_of_cartan_eq_neg_one k typeB2 (typeB2.formConstant k B) (i := 1)
        (j := 0) (by decide)
      (by decide)
    rw [show typeB2.d 1 = 2 from rfl, hq] at hs
    rw [h]
    exact hs

/-- Type `B₂`, the short root repeated: the quantum Serre relation has degree three,
`1 - a_01 = 3`, and no relation of degree two holds: for every scalar `x` the element
`E_0² E_1 - x E_0 E_1 E_0 + E_1 E_0²` is not `0`.  In the tensor square of the spin
representation it sends `e₃ ⊗ e₄` to `(v_0 + v_0⁻¹ - x v_0) e₁ ⊗ e₃ - x e₃ ⊗ e₁`, which is `0`
for no `x`. -/
theorem serre_quadratic_ne_typeB_two [Nontrivial k] (x : k⟦X⟧) :
    genE k typeB2 B 0 ^ 2 * genE k typeB2 B 1 -
        x • (genE k typeB2 B 0 * genE k typeB2 B 1 * genE k typeB2 B 0) +
      genE k typeB2 B 1 * genE k typeB2 B 0 ^ 2 ≠ 0 :=
  ofSeries.serre_short_smul_ne_zero k (typeB2.formConstant k B) x

end TypeBTwo

section Affine

open CartanDatum

/-- The affine datum `A₁⁽¹⁾`, whose Cartan matrix is singular, has such a form as well, as
the source's relations make sense for it: `(α_i, α_j) = a i j`, whose two rows are opposite. -/
theorem exists_invariantForm_affineA1 (k : Type*) [CommRing k] [Algebra ℚ k] :
    ∃ B : affineA1.InvariantForm k, B.1 0 0 = 2 ∧ B.1 0 + B.1 1 = 0 := by
  have h2 : IsUnit (2 : k) := by
    rw [← map_ofNat (algebraMap ℚ k) 2]
    exact (IsUnit.mk0 _ two_ne_zero).map _
  refine ⟨⟨fun i j => (affineA1.cartan i j : k), fun i j => ?_, fun i j => ?_, fun i => ?_⟩,
    ?_, funext fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [show affineA1.cartan 0 1 = -2 from rfl,
      show affineA1.cartan 1 0 = -2 from rfl]
  · simp [affineA1.cartan_diag]
  · simpa [affineA1.cartan_diag] using h2
  · simp [affineA1.cartan_diag]
  · fin_cases j <;> simp [affineA1.cartan_diag, show affineA1.cartan 0 1 = -2 from rfl,
      show affineA1.cartan 1 0 = -2 from rfl]

/-- When the Cartan matrix is invertible, as in finite type, every invariant form is nondegenerate
on the simple roots: the inner product of the source, and its matrix is invertible. -/
theorem isUnit_det_form_of_det_ne_zero {I : Type*} [Fintype I] [DecidableEq I] (k : Type*)
    [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (hC : C.cartan.det ≠ 0)
    (B : C.InvariantForm k) : IsUnit (Matrix.of B.1).det := by
  have h2 : IsUnit (2 : k) := by
    rw [← map_ofNat (algebraMap ℚ k) 2]
    exact (IsUnit.mk0 _ two_ne_zero).map _
  have e : (2 : k) • Matrix.of B.1 =
      Matrix.diagonal (fun i => B.1 i i) * C.cartan.map (Int.cast : ℤ → k) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.of_apply, Matrix.map_apply, smul_eq_mul]
    exact B.2.2.1 i j
  have h := congrArg Matrix.det e
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal, ← Int.cast_det] at h
  refine isUnit_of_mul_isUnit_right (x := (2 : k) ^ Fintype.card I) (h ▸ IsUnit.mul ?_ ?_)
  · exact IsUnit.prod_univ_iff.mpr B.2.2.2
  · rw [← map_intCast (algebraMap ℚ k)]
    exact (IsUnit.mk0 _ (Int.cast_ne_zero.2 hC)).map _

end Affine

section DrinfeldJimbo

open quantizedEnveloping

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The algebra of the source on the span of the coroots: for an invertible Cartan matrix, as
in finite type, and the form with `(α_i, α_j) = d_i a_ij` the algebra `UhComp ℂ C B` is the algebra `U_h(𝔤)` of Drinfeld and Jimbo
of the nondegenerate form `(h_i, h_j) = a_ji / d_i` on the span of the coroots and of the
vectors `H_i = d_i h_i`, whose products are the `(α_i, α_j)`: an isomorphism sends `h_i` to
`H i`, `X_i⁺` to `E i` times `e^{h H_α / 4}` and `X_i⁻` to `c_i F i` times `e^{-h H_α / 4}` for
a unit `c_i`, `H_α` being the element `d_i • H i`. -/
theorem exists_algEquiv_quantizedEnveloping (hdetC : C.cartan.det ≠ 0) (B : C.InvariantForm ℂ)
    (hB : ∀ i j, B.1 i j = (C.d i : ℂ) * C.cartan i j) :
    (Matrix.toBilin' (Matrix.of fun i j => (C.cartan j i : ℂ) / C.d i)).Nondegenerate ∧
      (∀ i j, Matrix.toBilin' (Matrix.of fun i j => (C.cartan j i : ℂ) / C.d i)
        (Pi.single i (C.d i : ℂ)) (Pi.single j (C.d j : ℂ)) = B.1 i j) ∧
      ∃ ψ : Carrier (Matrix.toBilin' (Matrix.of fun i j => (C.cartan j i : ℂ) / C.d i))
          (fun i => Pi.single i (C.d i : ℂ)) C.cartan ≃ₐ[ℂ⟦X⟧] UhComp ℂ C B,
        (∀ i, ψ (cartan _ _ _ (Pi.single i 1)) = genH ℂ C B i) ∧
        (∀ i, ψ (pos _ _ _ i) =
          genE ℂ C B i * ψ (expCartan _ _ _ (1 / 4) (Pi.single i (C.d i : ℂ)))) ∧
        ∀ i, ∃ c : ℂ⟦X⟧ˣ, ψ (neg _ _ _ i) = (c : ℂ⟦X⟧) •
          (genF ℂ C B i * ψ (expCartan _ _ _ (-(1 / 4)) (Pi.single i (C.d i : ℂ)))) := by
  have hd : ∀ i, (C.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  refine ⟨?_, fun i j => ?_, ?_⟩
  · have hdet : (Matrix.of B.1).det ≠ 0 := by
      have e : Matrix.of B.1 = Matrix.diagonal (fun i => (C.d i : ℂ)) *
          C.cartan.map (Int.cast : ℤ → ℂ) := by
        ext i j
        rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.map_apply, hB]
      rw [e, Matrix.det_mul, Matrix.det_diagonal, ← Int.cast_det]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd i) (Int.cast_ne_zero.mpr hdetC)
    refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ fun h0 => hdet ?_
    have e : Matrix.of B.1 = Matrix.diagonal (fun i => (C.d i : ℂ)) *
        Matrix.of (fun i j => (C.cartan j i : ℂ) / C.d i) *
          Matrix.diagonal fun i => (C.d i : ℂ) := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, B.2.1 i j,
        hB]
      field_simp [hd i, hd j]
    rw [e, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]
  · exact (corootForm_rootVector_rootVector C i j).trans ((hB j i).symm.trans (B.2.1 j i))
  have hs : C.formConstant ℂ B = fun _ => PowerSeries.C (1 / 2 : ℂ) := funext fun κ =>
    CartanDatum.family_eq_C_of_form_eq ℂ C (C.formConstant ℂ B) B (fun _ => rfl) (1 / 2)
      (fun i j => by rw [hB]; ring) κ
  -- the algebras at a family and at the opposite family have the same relations
  have hneg : ∀ t t' : C.Component → ℂ⟦X⟧, t' = -t →
      ∃ φ : ofSeries ℂ C t' ≃ₐ[ℂ⟦X⟧] ofSeries ℂ C t, ∀ i,
        φ (ofSeries.E ℂ C t' i) = ofSeries.E ℂ C t i ∧
        φ (ofSeries.F ℂ C t' i) = ofSeries.F ℂ C t i ∧
        φ (ofSeries.H ℂ C t' i) = ofSeries.H ℂ C t i := by
    rintro t t' rfl
    let g : ofSeries ℂ C t →ₐ[ℂ⟦X⟧] ofSeries ℂ C (-t) :=
      ofSeries.lift ℂ C t (ofSeries.E ℂ C (-t)) (ofSeries.F ℂ C (-t)) (ofSeries.H ℂ C (-t))
        (ofSeries.preEval_eq_zero_of_neg _ _ _
          (ofSeries.preEval_algHom_eq_zero (AlgHom.id ℂ⟦X⟧ _)))
    refine ⟨AlgEquiv.ofAlgHom (ofSeries.ofNeg ℂ C t) g ?_ ?_,
      fun i => ⟨ofSeries.ofNeg_E ℂ C t i, ofSeries.ofNeg_F ℂ C t i, ofSeries.ofNeg_H ℂ C t i⟩⟩
    · refine ofSeries.hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
        simp [g, ofSeries.lift_E, ofSeries.lift_F, ofSeries.lift_H]
    · refine ofSeries.hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
        simp [g, ofSeries.lift_E, ofSeries.lift_F, ofSeries.lift_H]
  obtain ⟨φ, hφ⟩ := hneg (C.formConstant ℂ B) (fun _ => uhT) (by
    rw [hs]
    exact funext fun _ => by rw [Pi.neg_apply, ← map_neg])
  let φ' : UhB ℂ C uhT ≃ₐ[ℂ⟦X⟧] UhComp ℂ C B := φ
  have hφ' : ∀ i, φ' (UhB.E ℂ C uhT i) = genE ℂ C B i ∧ φ' (UhB.F ℂ C uhT i) = genF ℂ C B i ∧
      φ' (UhB.H ℂ C uhT i) = genH ℂ C B i := hφ
  refine ⟨(uhEquiv C).trans φ', fun i => ?_, fun i => ?_, fun i => ?_⟩
  · change φ' (uhEquiv C (djH C i)) = _
    rw [← fromUh_H, ← uhEquiv_symm_apply, AlgEquiv.apply_symm_apply]
    exact (hφ' i).2.2
  · change φ' (toUh C (pos (corootForm C) (rootVector C) C.cartan i)) = genE ℂ C B i *
      φ' (toUh C (expCartan (corootForm C) (rootVector C) C.cartan (1 / 4) (rootVector C i)))
    rw [toUh_pos, toUh_expCartan, uhPos, map_mul]
    exact congrArg (· * _) (hφ' i).1
  · refine ⟨⟨uhScalar C i, (uhScalar C i)⁻¹, uhScalar_mul_inv C i, uhScalar_inv_mul C i⟩, ?_⟩
    change φ' (toUh C (neg (corootForm C) (rootVector C) C.cartan i)) = uhScalar C i •
      (genF ℂ C B i * φ' (toUh C
        (expCartan (corootForm C) (rootVector C) C.cartan (-(1 / 4)) (rootVector C i))))
    rw [toUh_neg, toUh_expCartan, uhNeg, map_smul, map_mul]
    exact congrArg (_ • ·) (congrArg (· * _) (hφ' i).2.1)

end DrinfeldJimbo

end UhComp

end QuantumGroup
