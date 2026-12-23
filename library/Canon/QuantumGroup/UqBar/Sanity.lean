/-
Tests for the bar involution of the quantum group over `ℚ(q)`.
-/
import Canon.QuantumGroup.UqBar
import Canon.QuantumGroup.Grading
import Canon.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.UqBar
import Canon.Lemmas.QuantumGroup.IdempotentedBar

/-!
# Tests for the bar involution `ψ`

Let `U` be the quantum group over `ℚ(q)` for any lattice data.

* `ψ` is an antilinear involution with the stated values on the generators, is bijective, and is
  the only antilinear ring endomorphism with these values on the generators.
* Values: `ψ (q • 1) = q⁻¹ • 1`, `ψ (f • E_i) = f̄ • E_i`, `ψ (f • F_i) = f̄ • F_i`,
  `ψ (K_μ E_i) = K_{-μ} E_i`; the commutator `E_i F_i - F_i E_i` and the element
  `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` are fixed; the divided powers of `E_i` and `F_i` are fixed.
* Link: `ψ` preserves the graded parts `Uq.gradedPart`.
* `ψ` is not the identity and is not linear; `ψ (K_μ) = K_μ` only when `μ = -μ`.

In `U_q(sl₂)`, the quantum group of a Cartan datum of rank one on its root lattice, with
`K = K_α`: `ψ (K) K = 1`, `ψ (K) ≠ K`, `ψ (E) ≠ F` and `ψ (q • E) ≠ q • E`.
-/

namespace QuantumGroup

namespace Uq

namespace BarInvolutionSanity

open Udot (indeterminate)

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-! ### The defining properties -/

/-- Property: `ψ` is an involution, `ψ (ψ x) = x`. -/
theorem barInvolution_barInvolution (x : Uq (RatFunc ℚ) indeterminate R) :
    barInvolution R (barInvolution R x) = x :=
  (existsUnique_bar R).choose_spec.1.1 x

/-- Property: `ψ` is antilinear over `ℚ(q)`, `ψ (f • x) = f̄ • ψ x`. -/
theorem barInvolution_smul (f : RatFunc ℚ) (x : Uq (RatFunc ℚ) indeterminate R) :
    barInvolution R (f • x) = ratFuncBar f • barInvolution R x :=
  (existsUnique_bar R).choose_spec.1.2.1 f x

/-- Value: `ψ (E_i) = E_i`. -/
theorem barInvolution_E (i : I) :
    barInvolution R (E (RatFunc ℚ) indeterminate R i) = E (RatFunc ℚ) indeterminate R i :=
  (existsUnique_bar R).choose_spec.1.2.2.1 i

/-- Value: `ψ (F_i) = F_i`. -/
theorem barInvolution_F (i : I) :
    barInvolution R (F (RatFunc ℚ) indeterminate R i) = F (RatFunc ℚ) indeterminate R i :=
  (existsUnique_bar R).choose_spec.1.2.2.2.1 i

/-- Value: `ψ (K_μ) = K_{-μ}`. -/
theorem barInvolution_K (μ : Λ) :
    barInvolution R (K (RatFunc ℚ) indeterminate R μ) = K (RatFunc ℚ) indeterminate R (-μ) :=
  (existsUnique_bar R).choose_spec.1.2.2.2.2 μ

/-- Property: `ψ` is bijective, so it is a ring automorphism of `U`. -/
theorem barInvolution_bijective : Function.Bijective (barInvolution R) :=
  Function.Involutive.bijective (barInvolution_barInvolution R)

/-- Property: `ψ` is the only antilinear ring endomorphism of `U` that fixes the `E_i` and `F_i`
and sends `K_μ` to `K_{-μ}`; that it is an involution need not be asked. -/
theorem eq_barInvolution (ψ : Uq (RatFunc ℚ) indeterminate R →+* Uq (RatFunc ℚ) indeterminate R)
    (hsmul : ∀ (f : RatFunc ℚ) (x), ψ (f • x) = ratFuncBar f • ψ x)
    (hE : ∀ i, ψ (E (RatFunc ℚ) indeterminate R i) = E (RatFunc ℚ) indeterminate R i)
    (hF : ∀ i, ψ (F (RatFunc ℚ) indeterminate R i) = F (RatFunc ℚ) indeterminate R i)
    (hK : ∀ μ, ψ (K (RatFunc ℚ) indeterminate R μ) = K (RatFunc ℚ) indeterminate R (-μ)) :
    ψ = barInvolution R :=
  ringHom_ext_semilinear hsmul (barInvolution_smul R)
    (fun i => (hE i).trans (barInvolution_E R i).symm)
    (fun i => (hF i).trans (barInvolution_F R i).symm)
    (fun μ => (hK μ).trans (barInvolution_K R μ).symm)

/-! ### Values -/

/-- Value: `ψ` acts on the scalars by the bar involution of `ℚ(q)`. -/
theorem barInvolution_algebraMap (f : RatFunc ℚ) :
    barInvolution R (algebraMap (RatFunc ℚ) (Uq (RatFunc ℚ) indeterminate R) f) =
      algebraMap (RatFunc ℚ) (Uq (RatFunc ℚ) indeterminate R) (ratFuncBar f) :=
  map_algebraMap_of_semilinear (barInvolution_smul R) f

/-- Value: `ψ (q • 1) = q⁻¹ • 1`. -/
theorem barInvolution_indeterminate_smul_one :
    barInvolution R ((indeterminate : RatFunc ℚ) • (1 : Uq (RatFunc ℚ) indeterminate R)) =
      ((indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • (1 : Uq (RatFunc ℚ) indeterminate R) := by
  rw [barInvolution_smul, map_one]
  congr 1
  simp [indeterminate]

/-- Value: `ψ (f • E_i) = f̄ • E_i`. -/
theorem barInvolution_smul_E (f : RatFunc ℚ) (i : I) :
    barInvolution R (f • E (RatFunc ℚ) indeterminate R i) =
      ratFuncBar f • E (RatFunc ℚ) indeterminate R i := by
  rw [barInvolution_smul, barInvolution_E]

/-- Value: `ψ (f • F_i) = f̄ • F_i`. -/
theorem barInvolution_smul_F (f : RatFunc ℚ) (i : I) :
    barInvolution R (f • F (RatFunc ℚ) indeterminate R i) =
      ratFuncBar f • F (RatFunc ℚ) indeterminate R i := by
  rw [barInvolution_smul, barInvolution_F]

/-- Value: `ψ (K_μ E_i) = K_{-μ} E_i`. -/
theorem barInvolution_K_mul_E (μ : Λ) (i : I) :
    barInvolution R (K (RatFunc ℚ) indeterminate R μ * E (RatFunc ℚ) indeterminate R i) =
      K (RatFunc ℚ) indeterminate R (-μ) * E (RatFunc ℚ) indeterminate R i := by
  rw [map_mul, barInvolution_K, barInvolution_E]

/-- Value: `ψ` fixes the commutator `E_i F_i - F_i E_i`. -/
theorem barInvolution_commutator (i : I) :
    barInvolution R (E (RatFunc ℚ) indeterminate R i * F (RatFunc ℚ) indeterminate R i -
        F (RatFunc ℚ) indeterminate R i * E (RatFunc ℚ) indeterminate R i) =
      E (RatFunc ℚ) indeterminate R i * F (RatFunc ℚ) indeterminate R i -
        F (RatFunc ℚ) indeterminate R i * E (RatFunc ℚ) indeterminate R i := by
  rw [map_sub, map_mul, map_mul, barInvolution_E, barInvolution_F]

/-- Value: `ψ` fixes `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`: the bar involution of `ℚ(q)` changes the
sign of `q_i - q_i⁻¹`, and `ψ` exchanges `K_i` and `K_i⁻¹`. -/
theorem barInvolution_inv_smul_K_sub (i : I) :
    barInvolution R ((((indeterminate ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((indeterminate ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
        (K (RatFunc ℚ) indeterminate R (R.root i) - K (RatFunc ℚ) indeterminate R (-R.root i))) =
      (((indeterminate ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((indeterminate ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
        (K (RatFunc ℚ) indeterminate R (R.root i) - K (RatFunc ℚ) indeterminate R (-R.root i)) := by
  rw [← E_mul_F_sub]
  exact barInvolution_commutator R i

/-- Link: `ψ` fixes the divided powers `E_i^(n)` of `QuantumGroup.dividedPowerB`. -/
theorem barInvolution_dividedPowerB_E (i : I) (n : ℕ) :
    barInvolution R (dividedPowerB (indeterminate ^ C.d i) (E (RatFunc ℚ) indeterminate R i) n) =
      dividedPowerB (indeterminate ^ C.d i) (E (RatFunc ℚ) indeterminate R i) n := by
  rw [dividedPowerB, barInvolution_smul, map_pow, barInvolution_E, Ring.inverse_eq_inv',
    map_inv₀, Udot.ratFuncBar_qFactorial]

/-- Link: `ψ` fixes the divided powers `F_i^(n)` of `QuantumGroup.dividedPowerB`. -/
theorem barInvolution_dividedPowerB_F (i : I) (n : ℕ) :
    barInvolution R (dividedPowerB (indeterminate ^ C.d i) (F (RatFunc ℚ) indeterminate R i) n) =
      dividedPowerB (indeterminate ^ C.d i) (F (RatFunc ℚ) indeterminate R i) n := by
  rw [dividedPowerB, barInvolution_smul, map_pow, barInvolution_F, Ring.inverse_eq_inv',
    map_inv₀, Udot.ratFuncBar_qFactorial]

/-- Link: `ψ` maps each graded part `Uq.gradedPart` of `U` into itself. -/
theorem barInvolution_mem_gradedPart {μ : Λ} {x : Uq (RatFunc ℚ) indeterminate R}
    (hx : x ∈ gradedPart (RatFunc ℚ) indeterminate R μ) :
    barInvolution R x ∈ gradedPart (RatFunc ℚ) indeterminate R μ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine Submodule.subset_span ⟨l.map (Sum.map id (Sum.map id Neg.neg)), ?_, ?_⟩
    · rw [List.map_map, ← hl]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      rcases s with i | i | ν <;> rfl
    · rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      rcases s with i | i | ν
      · exact barInvolution_E R i
      · exact barInvolution_F R i
      · exact barInvolution_K R ν
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [barInvolution_smul]
    exact Submodule.smul_mem _ _ hx

/-! ### What `ψ` is not -/

/-- Non-example: the identity of `U` is not `ψ`; it is not antilinear. -/
theorem barInvolution_ne_id : barInvolution R ≠ RingHom.id _ := by
  intro h
  have h1 := barInvolution_indeterminate_smul_one R
  rw [h, RingHom.id_apply] at h1
  exact indeterminate_ne_inv (smul_one_injective R h1)

/-- Non-example: `ψ` is not linear over `ℚ(q)`. -/
theorem barInvolution_not_linear :
    ¬ ∀ (f : RatFunc ℚ) (x : Uq (RatFunc ℚ) indeterminate R),
      barInvolution R (f • x) = f • barInvolution R x := by
  intro h
  have h1 := barInvolution_indeterminate_smul_one R
  rw [h, map_one] at h1
  exact indeterminate_ne_inv (smul_one_injective R h1)

/-- Property: `ψ (K_μ) = K_μ` exactly when `μ = -μ`. -/
theorem barInvolution_K_eq_iff (μ : Λ) :
    barInvolution R (K (RatFunc ℚ) indeterminate R μ) = K (RatFunc ℚ) indeterminate R μ ↔
      μ = -μ := by
  rw [barInvolution_K]
  exact ⟨fun h => (K_injective _ _ R h).symm, fun h => congrArg _ h.symm⟩

end General

/-! ### The quantum group of `sl₂` -/

section RankOne

variable (C : CartanDatum (Fin 1))

/-- Example: in `U_q(sl₂)`, the quantum group of a Cartan datum of rank one on its root lattice,
with `K = K_α`, `ψ (K) = K⁻¹`. -/
theorem sl2_barInvolution_K_mul_K :
    barInvolution (RootDatum.rootLattice C)
        (K (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) (Finsupp.single 0 1)) *
      K (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) (Finsupp.single 0 1) = 1 := by
  rw [barInvolution_K, K_neg_mul_K]

/-- Non-example: in `U_q(sl₂)`, `ψ (K) ≠ K`. -/
theorem sl2_barInvolution_K_ne :
    barInvolution (RootDatum.rootLattice C)
        (K (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) (Finsupp.single 0 1)) ≠
      K (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) (Finsupp.single 0 1) := by
  rw [Ne, barInvolution_K_eq_iff]
  intro h
  have h1 := DFunLike.congr_fun h 0
  rw [Finsupp.neg_apply, Finsupp.single_eq_same] at h1
  omega

/-- Non-example: in `U_q(sl₂)`, `ψ` does not exchange `E` and `F`: `ψ (E) ≠ F`. -/
theorem sl2_barInvolution_E_ne_F :
    barInvolution (RootDatum.rootLattice C)
        (E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0) ≠
      F (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0 := by
  rw [barInvolution_E]
  refine E_ne_F_of_root_ne _ 0 ?_ (indeterminate_pow_ne_inv (C.d_pos 0).ne')
  intro h
  have h1 := DFunLike.congr_fun h 0
  change (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 = (-Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 at h1
  rw [Finsupp.neg_apply, Finsupp.single_eq_same] at h1
  omega

/-- Non-example: in `U_q(sl₂)`, `ψ (q • E) = q⁻¹ • E` is not `q • E`. -/
theorem sl2_barInvolution_smul_E_ne :
    barInvolution (RootDatum.rootLattice C)
        ((indeterminate : RatFunc ℚ) • E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0) ≠
      (indeterminate : RatFunc ℚ) • E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0 := by
  rw [barInvolution_smul_E]
  intro h
  have hE : E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0 ≠ 0 := by
    refine E_ne_zero_of_root_ne _ 0 ?_ (indeterminate_pow_ne_inv (C.d_pos 0).ne')
    intro h
    have h1 := DFunLike.congr_fun h 0
    change (Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 = (-Finsupp.single (0 : Fin 1) (1 : ℤ)) 0 at h1
    rw [Finsupp.neg_apply, Finsupp.single_eq_same] at h1
    omega
  have h1 : (ratFuncBar (indeterminate : RatFunc ℚ) - (indeterminate : RatFunc ℚ)) •
      E (RatFunc ℚ) indeterminate (RootDatum.rootLattice C) 0 = 0 := by
    rw [sub_smul, h, sub_self]
  have h2 := (smul_eq_zero.mp h1).resolve_right hE
  have h3 : ratFuncBar (indeterminate : RatFunc ℚ) =
      ((indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    simp [indeterminate]
  rw [h3] at h2
  exact indeterminate_ne_inv (sub_eq_zero.mp h2).symm

end RankOne

end BarInvolutionSanity

end Uq

end QuantumGroup
