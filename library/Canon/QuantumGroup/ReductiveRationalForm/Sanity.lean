/-
Tests for the rational form of the quantum group of a connected reductive group.
-/
import Canon.QuantumGroup.ReductiveRationalForm
import Canon.QuantumGroup.Basic.Sanity
import Canon.Lemmas.QuantumGroup.GeneratorNonzero
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Mathlib.Data.Complex.Basic

/-!
# Tests for `ReductiveDatum.rationalForm`

Write `U = G.rationalForm k`, an algebra over `K = k(t)`, with generators `E i`, `F i`, `K μ`.

* Every `G`, every `k`: `U` is the presented algebra `Uq` over `K` at the variable `t` of the
  lattice data of `G`; the defining relations in the form of the source; the relations
  determine the scalars `t ^ ⟨α_i, μ⟩`; the `K μ` are linearly independent, so they span a copy
  of the group algebra of the coweight lattice; the generators generate; the universal property
  of the presentation; no `E i` or `F i` vanishes, and `E i`, `F i` do not commute; with complex
  coefficients it is the algebra of the source.
* `SL₂`: the relations with their numbers; `K_α` is not the square of a `K μ`; there is no
  algebra map to a commutative algebra that does not kill `E`.
* `PGL₂`: `K_α` is the square of the `K` of the fundamental coweight.
* `GL₂`: the `K` of the determinant coweight is central and is not `1`.
* Types `A₂` and `B₂`: the Serre relations written out; at a long root of `B₂` the variable is
  `t²` and `K_α = K_(2 α^∨)`.
* A torus: the algebra is commutative and spanned by the `K μ`.
-/

namespace QuantumGroup.ReductiveDatum.RationalFormSanity

open rationalForm

/-! ### Every reductive datum -/

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k]

/-- The rational form is the presented algebra `Uq` over the field of rational functions, at the
variable, of the lattice data of `G`. -/
theorem rationalForm_eq_uq :
    G.rationalForm k = Uq (RatFunc k) (genericParameter k) G.latticeDatum :=
  rfl

/-- `K_0 = 1`. -/
theorem rationalForm_K_zero : K G k 0 = 1 :=
  Uq.K_zero

/-- `K_λ K_μ = K_(λ + μ)`. -/
theorem rationalForm_K_mul_K (μ ν : Λ →+ ℤ) : K G k μ * K G k ν = K G k (μ + ν) :=
  Uq.K_mul_K μ ν

/-- `K_λ E_i = t ^ ⟨α_i, λ⟩ E_i K_λ`. -/
theorem rationalForm_K_mul_E (μ : Λ →+ ℤ) (i : I) :
    K G k μ * E G k i =
      ((genericParameter k ^ μ (G.root i) : (RatFunc k)ˣ) : RatFunc k) • (E G k i * K G k μ) :=
  Uq.K_mul_E μ i

/-- `K_λ F_i = t ^ (-⟨α_i, λ⟩) F_i K_λ`. -/
theorem rationalForm_K_mul_F (μ : Λ →+ ℤ) (i : I) :
    K G k μ * F G k i =
      ((genericParameter k ^ (-μ (G.root i)) : (RatFunc k)ˣ) : RatFunc k) •
        (F G k i * K G k μ) :=
  Uq.K_mul_F μ i

/-- `K_λ E_i K_λ⁻¹ = t ^ ⟨α_i, λ⟩ E_i`, the relation in the form of the source. -/
theorem rationalForm_K_mul_E_mul_K_neg (μ : Λ →+ ℤ) (i : I) :
    K G k μ * E G k i * K G k (-μ) =
      ((genericParameter k ^ μ (G.root i) : (RatFunc k)ˣ) : RatFunc k) • E G k i := by
  rw [rationalForm_K_mul_E, smul_mul_assoc, mul_assoc, rationalForm_K_mul_K, add_neg_cancel,
    rationalForm_K_zero, mul_one]

/-- `K_λ F_i K_λ⁻¹ = t ^ (-⟨α_i, λ⟩) F_i`, the relation in the form of the source. -/
theorem rationalForm_K_mul_F_mul_K_neg (μ : Λ →+ ℤ) (i : I) :
    K G k μ * F G k i * K G k (-μ) =
      ((genericParameter k ^ (-μ (G.root i)) : (RatFunc k)ˣ) : RatFunc k) • F G k i := by
  rw [rationalForm_K_mul_F, smul_mul_assoc, mul_assoc, rationalForm_K_mul_K, add_neg_cancel,
    rationalForm_K_zero, mul_one]

/-- `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (t_i - t_i⁻¹)` with `t_i = t ^ d_i` and
`K_i = K_(d_i α_i^∨)`. -/
theorem rationalForm_E_mul_F_sub (i : I) :
    E G k i * F G k i - F G k i * E G k i =
      (((genericParameter k ^ G.cartan.d i : (RatFunc k)ˣ) : RatFunc k) -
          (((genericParameter k ^ G.cartan.d i)⁻¹ : (RatFunc k)ˣ) : RatFunc k))⁻¹ •
        (K G k ((G.cartan.d i : ℤ) • G.coroot i) - K G k (-((G.cartan.d i : ℤ) • G.coroot i))) :=
  Uq.E_mul_F_sub i

/-- `E_i` and `F_j` commute for `i ≠ j`. -/
theorem rationalForm_E_mul_F_comm {i j : I} (hij : i ≠ j) :
    E G k i * F G k j = F G k j * E G k i :=
  Uq.E_mul_F_comm hij

/-- The quantum Serre relation between `E_i` and `E_j`, in the variable `t_i = t ^ d_i`. -/
theorem rationalForm_qSerre_E {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc k) (genericParameter k ^ G.cartan.d i) (G.cartan.serreExp i j) (E G k i)
      (E G k j) = 0 :=
  Uq.qSerre_E hij

/-- The quantum Serre relation between `F_i` and `F_j`, in the variable `t_i = t ^ d_i`. -/
theorem rationalForm_qSerre_F {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc k) (genericParameter k ^ G.cartan.d i) (G.cartan.serreExp i j) (F G k i)
      (F G k j) = 0 :=
  Uq.qSerre_F hij

/-- The elements `K_λ` are linearly independent: with `K_λ K_μ = K_(λ + μ)` they span a copy of
the group algebra of the coweight lattice. -/
theorem rationalForm_linearIndependent_K : LinearIndependent (RatFunc k) (K G k) :=
  Uq.linearIndependent_K (RatFunc k) (genericParameter k) G.latticeDatum

/-- Different coweights give different elements `K_λ`. -/
theorem rationalForm_K_injective : Function.Injective (K G k) :=
  Uq.K_injective (RatFunc k) (genericParameter k) G.latticeDatum

/-- The elements `E_i`, `F_i` and `K_λ` generate the rational form. -/
theorem rationalForm_adjoin_generators :
    Algebra.adjoin (RatFunc k)
      (Set.range (E G k) ∪ Set.range (F G k) ∪ Set.range (K G k)) = ⊤ :=
  Uq.adjoin_generators

/-- Induction on the rational form: a property that holds for the scalars and the generators and
is preserved by sums and products holds for every element. -/
theorem rationalForm_induction_on {P : G.rationalForm k → Prop} (x : G.rationalForm k)
    (hr : ∀ r : RatFunc k, P (algebraMap (RatFunc k) (G.rationalForm k) r))
    (hE : ∀ i, P (E G k i)) (hF : ∀ i, P (F G k i)) (hK : ∀ μ, P (K G k μ))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y)) : P x :=
  Uq.induction_on x hr hE hF hK hadd hmul

/-- The universal property: elements `e i`, `f i`, `g λ` of an algebra over the field of
rational functions that satisfy the defining relations are the images of the generators under
exactly one algebra map from the rational form. -/
theorem rationalForm_existsUnique_algHom {B : Type*} [Ring B] [Algebra (RatFunc k) B]
    (e f : I → B) (g : (Λ →+ ℤ) → B) (h0 : g 0 = 1) (hgg : ∀ μ ν, g μ * g ν = g (μ + ν))
    (hge : ∀ μ i, g μ * e i =
      ((genericParameter k ^ μ (G.root i) : (RatFunc k)ˣ) : RatFunc k) • (e i * g μ))
    (hgf : ∀ μ i, g μ * f i =
      ((genericParameter k ^ (-μ (G.root i)) : (RatFunc k)ˣ) : RatFunc k) • (f i * g μ))
    (hef : ∀ i, e i * f i - f i * e i =
      (((genericParameter k ^ G.cartan.d i : (RatFunc k)ˣ) : RatFunc k) -
          (((genericParameter k ^ G.cartan.d i)⁻¹ : (RatFunc k)ˣ) : RatFunc k))⁻¹ •
        (g ((G.cartan.d i : ℤ) • G.coroot i) - g (-((G.cartan.d i : ℤ) • G.coroot i))))
    (hef' : ∀ i j, i ≠ j → e i * f j = f j * e i)
    (hse : ∀ i j, i ≠ j →
      qSerre (RatFunc k) (genericParameter k ^ G.cartan.d i) (G.cartan.serreExp i j) (e i)
        (e j) = 0)
    (hsf : ∀ i j, i ≠ j →
      qSerre (RatFunc k) (genericParameter k ^ G.cartan.d i) (G.cartan.serreExp i j) (f i)
        (f j) = 0) :
    ∃! φ : G.rationalForm k →ₐ[RatFunc k] B,
      (∀ i, φ (E G k i) = e i) ∧ (∀ i, φ (F G k i) = f i) ∧ ∀ μ, φ (K G k μ) = g μ := by
  refine ⟨Uq.lift e f g h0 hgg hge hgf hef hef' hse hsf,
    ⟨fun i => Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i, fun i => Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i,
      fun μ => Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ⟩, ?_⟩
  rintro ψ ⟨hE, hF, hK⟩
  exact Uq.hom_ext (fun i => (hE i).trans (Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i).symm)
    (fun i => (hF i).trans (Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i).symm)
    (fun μ => (hK μ).trans (Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ).symm)

/-- The variable `t_i = t ^ d_i` satisfies `t_i - t_i⁻¹ ≠ 0`. -/
theorem rationalForm_parameter_sub_inv_ne_zero (i : I) :
    ((genericParameter k ^ G.cartan.d i : (RatFunc k)ˣ) : RatFunc k) -
      (((genericParameter k ^ G.cartan.d i)⁻¹ : (RatFunc k)ˣ) : RatFunc k) ≠ 0 :=
  val_sub_val_inv_ne_zero _ fun n hn =>
    pow_zpow_eq_one _ ratFuncX_zpow_eq_one (G.cartan.d_pos i).ne' n hn

/-- The coweight `d_i α_i^∨` of `K_i` is not its own negative. -/
theorem rationalForm_coroot_ne_neg (i : I) : G.latticeDatum.root i ≠ -G.latticeDatum.root i := by
  intro h
  have h1 := DFunLike.congr_fun h (G.root i)
  rw [latticeDatum_root, AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, G.coroot_root,
    G.cartan.cartan_diag, smul_eq_mul] at h1
  have hd := G.cartan.d_pos i
  omega

/-- `E_i` and `F_i` do not commute. -/
theorem rationalForm_E_mul_F_ne (i : I) : E G k i * F G k i ≠ F G k i * E G k i :=
  Uq.E_mul_F_ne (RatFunc k) (genericParameter k) G.latticeDatum i
    (rationalForm_parameter_sub_inv_ne_zero G k i) (rationalForm_coroot_ne_neg G i)

/-- No generator `E_i` is zero. -/
theorem rationalForm_E_ne_zero (i : I) : E G k i ≠ 0 :=
  Uq.E_ne_zero_of_root_ne_neg (RatFunc k) (genericParameter k) G.latticeDatum i
    (rationalForm_parameter_sub_inv_ne_zero G k i) (rationalForm_coroot_ne_neg G i)

/-- No generator `F_i` is zero. -/
theorem rationalForm_F_ne_zero (i : I) : F G k i ≠ 0 :=
  Uq.F_ne_zero_of_root_ne_neg (RatFunc k) (genericParameter k) G.latticeDatum i
    (rationalForm_parameter_sub_inv_ne_zero G k i) (rationalForm_coroot_ne_neg G i)

/-- The relations determine the scalar: `K_λ E_i = c E_i K_λ` holds for `c = t ^ ⟨α_i, λ⟩`
only. -/
theorem rationalForm_K_mul_E_eq_smul_iff (μ : Λ →+ ℤ) (i : I) (c : RatFunc k) :
    K G k μ * E G k i = c • (E G k i * K G k μ) ↔
      c = ((genericParameter k ^ μ (G.root i) : (RatFunc k)ˣ) : RatFunc k) :=
  ⟨fun h => Uq.eq_of_K_mul_E_eq_smul (RatFunc k) (genericParameter k) G.latticeDatum i μ c
      (rationalForm_parameter_sub_inv_ne_zero G k i) (rationalForm_coroot_ne_neg G i) h,
    fun h => h ▸ rationalForm_K_mul_E G k μ i⟩

/-- The relations determine the scalar: `K_λ F_i = c F_i K_λ` holds for `c = t ^ (-⟨α_i, λ⟩)`
only. -/
theorem rationalForm_K_mul_F_eq_smul_iff (μ : Λ →+ ℤ) (i : I) (c : RatFunc k) :
    K G k μ * F G k i = c • (F G k i * K G k μ) ↔
      c = ((genericParameter k ^ (-μ (G.root i)) : (RatFunc k)ˣ) : RatFunc k) :=
  ⟨fun h => Uq.eq_of_K_mul_F_eq_smul (RatFunc k) (genericParameter k) G.latticeDatum i μ c
      (rationalForm_parameter_sub_inv_ne_zero G k i) (rationalForm_coroot_ne_neg G i) h,
    fun h => h ▸ rationalForm_K_mul_F G k μ i⟩

/-- The rational form is not commutative as soon as there is a simple root. -/
theorem rationalForm_not_commutative (i : I) :
    ¬ ∀ x y : G.rationalForm k, x * y = y * x :=
  fun h => rationalForm_E_mul_F_ne G k i (h _ _)

/-- With complex coefficients, the case of the source: the algebra over `ℂ(t)` presented by the
Drinfeld–Jimbo relations at the variable `t`. -/
theorem rationalForm_complex :
    G.rationalForm ℂ = Uq (RatFunc ℂ) (genericParameter ℂ) G.latticeDatum :=
  rfl

end General

/-! ### `SL₂`: the coweight lattice is spanned by the coroot -/

section SL2

variable (k : Type*) [Field k]

/-- In the rational form of `SL₂`, where `⟨α, α^∨⟩ = 2`: `K_(α^∨) E = t² E K_(α^∨)`. -/
theorem rationalForm_sl2_K_mul_E :
    K sl2 k (AddMonoidHom.id ℤ) * E sl2 k 0 =
      (RatFunc.X ^ 2 : RatFunc k) • (E sl2 k 0 * K sl2 k (AddMonoidHom.id ℤ)) := by
  have h := rationalForm_K_mul_E sl2 k (AddMonoidHom.id ℤ) 0
  have h2 : (AddMonoidHom.id ℤ) (sl2.root 0) = 2 := rfl
  rw [h2] at h
  simpa using h

/-- In the rational form of `SL₂`: `K_(α^∨) F = t⁻² F K_(α^∨)`. -/
theorem rationalForm_sl2_K_mul_F :
    K sl2 k (AddMonoidHom.id ℤ) * F sl2 k 0 =
      ((RatFunc.X ^ 2)⁻¹ : RatFunc k) • (F sl2 k 0 * K sl2 k (AddMonoidHom.id ℤ)) := by
  have h := rationalForm_K_mul_F sl2 k (AddMonoidHom.id ℤ) 0
  have h2 : (AddMonoidHom.id ℤ) (sl2.root 0) = 2 := rfl
  rw [h2] at h
  simpa using h

/-- In the rational form of `SL₂`, where `d = 1` and `K_α = K_(α^∨)`:
`E F - F E = (K_α - K_α⁻¹) / (t - t⁻¹)`. -/
theorem rationalForm_sl2_E_mul_F_sub :
    E sl2 k 0 * F sl2 k 0 - F sl2 k 0 * E sl2 k 0 =
      ((RatFunc.X : RatFunc k) - RatFunc.X⁻¹)⁻¹ •
        (K sl2 k (AddMonoidHom.id ℤ) - K sl2 k (-AddMonoidHom.id ℤ)) := by
  have h := rationalForm_E_mul_F_sub sl2 k 0
  have h1 : sl2.cartan.d 0 = 1 := rfl
  have h2 : sl2.coroot 0 = AddMonoidHom.id ℤ := rfl
  rw [h1, h2] at h
  simpa using h

/-- In the rational form of `SL₂` the element `K_α` is not the square of any `K_λ`: the Cartan
part is indexed by the coweights of `SL₂`, which are the multiples of the coroot. -/
theorem rationalForm_sl2_K_mul_self_ne (μ : ℤ →+ ℤ) :
    K sl2 k μ * K sl2 k μ ≠ K sl2 k (sl2.coroot 0) := by
  rw [rationalForm_K_mul_K]
  intro h
  have h1 := DFunLike.congr_fun (rationalForm_K_injective sl2 k h) 1
  have h2 : sl2.coroot 0 1 = 1 := rfl
  rw [h2, AddMonoidHom.add_apply] at h1
  omega

/-- Every algebra map from the rational form of `SL₂` to a commutative domain kills `E`: the
relation `K_λ E = t² E K_λ` has no solution with `E ≠ 0` among commuting elements. -/
theorem rationalForm_sl2_algHom_E {B : Type*} [CommRing B] [IsDomain B] [Algebra (RatFunc k) B]
    (φ : sl2.rationalForm k →ₐ[RatFunc k] B) : φ (E sl2 k 0) = 0 := by
  have h := congrArg φ (rationalForm_sl2_K_mul_E k)
  rw [map_mul, map_smul, map_mul, mul_comm (φ (E sl2 k 0)), ← sub_eq_zero, ← one_smul (RatFunc k)
    (φ (K sl2 k (AddMonoidHom.id ℤ)) * φ (E sl2 k 0)), smul_smul, mul_one, ← sub_smul] at h
  have hK : φ (K sl2 k (AddMonoidHom.id ℤ)) ≠ 0 := by
    intro h0
    have h1 := congrArg φ (rationalForm_K_mul_K sl2 k (AddMonoidHom.id ℤ) (-AddMonoidHom.id ℤ))
    rw [add_neg_cancel, rationalForm_K_zero, map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hc : (1 : RatFunc k) - RatFunc.X ^ 2 ≠ 0 := by
    intro h0
    have h1 := ratFuncX_zpow_eq_one (F := k) 2 (Units.ext (by
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_one]
      exact_mod_cast (sub_eq_zero.mp h0).symm))
    norm_num at h1
  rcases smul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hc
  · exact (mul_eq_zero.mp h0).resolve_left hK

end SL2

/-! ### `PGL₂`: the coroot is twice the fundamental coweight -/

section PGL2

variable (k : Type*) [Field k]

/-- In the rational form of `PGL₂` the element `K_α` is the square of the `K` of the fundamental
coweight, unlike in that of `SL₂`. -/
theorem rationalForm_pgl2_K_mul_self :
    K pgl2 k (AddMonoidHom.id ℤ) * K pgl2 k (AddMonoidHom.id ℤ) = K pgl2 k (pgl2.coroot 0) := by
  rw [rationalForm_K_mul_K]
  congr 1
  ext
  rfl

/-- In the rational form of `PGL₂`, for the fundamental coweight `ϖ^∨`, which pairs to `1` with
the root: `K_(ϖ^∨) E = t E K_(ϖ^∨)`. -/
theorem rationalForm_pgl2_K_mul_E :
    K pgl2 k (AddMonoidHom.id ℤ) * E pgl2 k 0 =
      (RatFunc.X : RatFunc k) • (E pgl2 k 0 * K pgl2 k (AddMonoidHom.id ℤ)) := by
  have h := rationalForm_K_mul_E pgl2 k (AddMonoidHom.id ℤ) 0
  have h2 : (AddMonoidHom.id ℤ) (pgl2.root 0) = 1 := rfl
  rw [h2] at h
  simpa using h

end PGL2

/-! ### `GL₂`: a central element of the Cartan part -/

section GL2

variable (k : Type*) [Field k]

/-- In the rational form of `GL₂` the element `K_λ` of the coweight `λ = (1, 1)`, the cocharacter
of the scalar matrices, is central. -/
theorem rationalForm_gl2_K_central (x : gl2.rationalForm k) :
    K gl2 k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) * x =
      x * K gl2 k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) := by
  have h0 : (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) (gl2.root 0) = 0 := rfl
  refine rationalForm_induction_on gl2 k
    (P := fun x => K gl2 k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) * x =
      x * K gl2 k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)) x
    (fun r => (Algebra.commutes r _).symm) (fun i => ?_)
    (fun i => ?_) (fun μ => by rw [rationalForm_K_mul_K, rationalForm_K_mul_K, add_comm])
    (fun x y hx hy => by rw [mul_add, add_mul, hx, hy])
    (fun x y hx hy => by rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc])
  · fin_cases i
    have h := rationalForm_K_mul_E gl2 k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) 0
    rw [h0, zpow_zero, Units.val_one, one_smul] at h
    exact h
  · fin_cases i
    have h := rationalForm_K_mul_F gl2 k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) 0
    rw [h0, neg_zero, zpow_zero, Units.val_one, one_smul] at h
    exact h

/-- In the rational form of `GL₂` the central element `K_λ`, `λ = (1, 1)`, is not `1`: the
Cartan part is the group algebra of a lattice of rank two, although there is one simple root. -/
theorem rationalForm_gl2_K_ne_one :
    K gl2 k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) ≠ 1 := by
  rw [← rationalForm_K_zero gl2 k]
  intro h
  have h1 := DFunLike.congr_fun (rationalForm_K_injective gl2 k h) (1, 0)
  simp at h1

end GL2

/-! ### Types `A₂` and `B₂`: the Serre relations and the variable `t_α = t ^ d_α` -/

section RankTwo

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (G : ReductiveDatum (Fin 2) Λ) (k : Type*) [Field k]

/-- For a group of type `A₂`, such as `SL₃`, `GL₃` or `PGL₃`, the Serre relation is
`E₀² E₁ - (t + t⁻¹) E₀ E₁ E₀ + E₁ E₀² = 0`. -/
theorem rationalForm_typeA2_qSerre_E (h : G.cartan = CartanDatum.typeA 2) :
    E G k 0 ^ 2 * E G k 1 - ((RatFunc.X : RatFunc k) + RatFunc.X⁻¹) • (E G k 0 * E G k 1 * E G k 0)
      + E G k 1 * E G k 0 ^ 2 = 0 := by
  have hs := rationalForm_qSerre_E G k (i := 0) (j := 1) (by decide)
  have hd : G.cartan.d 0 = 1 := by rw [h]; rfl
  have he : G.cartan.serreExp 0 1 = 2 := by rw [h]; rfl
  rw [hd, he, qSerre_two] at hs
  simpa using hs

/-- For a group of type `B₂`, at the long simple root `α₁`, where `d = 2`:
`E₁ F₁ - F₁ E₁ = (K₁ - K₁⁻¹) / (t² - t⁻²)` with `K₁ = K_(2 α₁^∨)`. -/
theorem rationalForm_typeB2_E_mul_F_sub (h : G.cartan = CartanDatum.typeB2) :
    E G k 1 * F G k 1 - F G k 1 * E G k 1 =
      ((RatFunc.X : RatFunc k) ^ 2 - (RatFunc.X ^ 2)⁻¹)⁻¹ •
        (K G k ((2 : ℤ) • G.coroot 1) - K G k (-((2 : ℤ) • G.coroot 1))) := by
  have hs := rationalForm_E_mul_F_sub G k 1
  have hd : G.cartan.d 1 = 2 := by rw [h]; rfl
  rw [hd] at hs
  simpa using hs

/-- For a group of type `B₂` the Serre relation at the long simple root `α₁` is in the variable
`t²`: `E₁² E₀ - (t² + t⁻²) E₁ E₀ E₁ + E₀ E₁² = 0`. -/
theorem rationalForm_typeB2_qSerre_E (h : G.cartan = CartanDatum.typeB2) :
    E G k 1 ^ 2 * E G k 0 -
        ((RatFunc.X : RatFunc k) ^ 2 + (RatFunc.X ^ 2)⁻¹) • (E G k 1 * E G k 0 * E G k 1) +
      E G k 0 * E G k 1 ^ 2 = 0 := by
  have hs := rationalForm_qSerre_E G k (i := 1) (j := 0) (by decide)
  have hd : G.cartan.d 1 = 2 := by rw [h]; rfl
  have he : G.cartan.serreExp 1 0 = 2 := by rw [h]; rfl
  rw [hd, he, qSerre_two] at hs
  simpa using hs

end RankTwo

/-! ### A torus: the group algebra of the coweight lattice -/

section Torus

variable (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (k : Type*) [Field k]

/-- The rational form of a torus is spanned by the elements `K_λ`: with their linear
independence and `K_λ K_μ = K_(λ + μ)`, it is the group algebra of the coweight lattice. -/
theorem rationalForm_torus_span_K :
    Submodule.span (RatFunc k) (Set.range (K (torus Λ) k)) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  refine rationalForm_induction_on (torus Λ) k x (fun r => ?_) (fun i => i.elim0)
    (fun i => i.elim0) (fun μ => Submodule.subset_span ⟨μ, rfl⟩)
    (fun x y hx hy => Submodule.add_mem _ hx hy) (fun x y hx hy => ?_)
  · rw [Algebra.algebraMap_eq_smul_one, ← rationalForm_K_zero (torus Λ) k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · refine Submodule.span_induction (p := fun x _ => x * y ∈ _) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨μ, rfl⟩
      refine Submodule.span_induction (p := fun y _ => K (torus Λ) k μ * y ∈ _) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨ν, rfl⟩
        rw [rationalForm_K_mul_K]
        exact Submodule.subset_span ⟨_, rfl⟩
      · rw [mul_zero]
        exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        rw [mul_add]
        exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c ha
    · rw [zero_mul]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [add_mul]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c ha

/-- The rational form of a torus is commutative. -/
theorem rationalForm_torus_mul_comm (x y : (torus Λ).rationalForm k) : x * y = y * x := by
  have hx : x ∈ Submodule.span (RatFunc k) (Set.range (K (torus Λ) k)) := by
    rw [rationalForm_torus_span_K]
    exact Submodule.mem_top
  have hy : y ∈ Submodule.span (RatFunc k) (Set.range (K (torus Λ) k)) := by
    rw [rationalForm_torus_span_K]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => x * y = y * x) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨μ, rfl⟩
    refine Submodule.span_induction (p := fun y _ => K (torus Λ) k μ * y = y * K (torus Λ) k μ)
      ?_ (by simp) ?_ ?_ hy
    · rintro _ ⟨ν, rfl⟩
      rw [rationalForm_K_mul_K, rationalForm_K_mul_K, add_comm]
    · intro a b _ _ ha hb
      rw [mul_add, add_mul, ha, hb]
    · intro c a _ ha
      rw [mul_smul_comm, smul_mul_assoc, ha]
  · intro a b _ _ ha hb
    rw [add_mul, mul_add, ha, hb]
  · intro c a _ ha
    rw [smul_mul_assoc, mul_smul_comm, ha]

end Torus

end QuantumGroup.ReductiveDatum.RationalFormSanity
