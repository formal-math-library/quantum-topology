/-
Tests for the Verlinde ring and the Verlinde numbers.
-/
import Canon.Verlinde.Basic
import Canon.Frobenius.Semisimple.Sanity
import Canon.QuantumGroup.WeylCharacter.Sanity
import Canon.Lemmas.RootSystem.Comark
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.RootNormTable
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.RootSystem.TypeD4
import Canon.Lemmas.Verlinde.LevelWeights
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Lemmas.Verlinde.TypeA1
import Canon.Lemmas.Verlinde.TypeA2
import Canon.Lemmas.Verlinde.TypeB2
import Canon.Lemmas.Verlinde.TypeB3
import Canon.Lemmas.Verlinde.SineSums
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tests for `Canon.Verlinde.Basic`

The worked example is `sl₂`, the Cartan datum `typeA 1`, at every level `k`: the weights of level
at most `k` are `0, …, k`; the projector traces are `(2 / (k + 2)) * sin ((n + 1) π / (k + 2)) ^ 2`
and sum to `1`; the Verlinde numbers are given by Verlinde's formula, with `N_0 = 1`,
`N_1 = k + 1`, `N_g = 2 ^ g` at level `1` and `N_2 = 10` at level `2`.  General facts, for every
Cartan datum and every level: the projector traces are positive, so that none is zero; the
Frobenius trace and the Euler class of the complexified Verlinde ring in terms of the projector
traces; Verlinde's formula `N_g = ∑ σ, θ_σ ^ (1 - g)`, a positive real number; the nondegeneracy
of the trace pairing; `N_1` as the number of weights; the classes of the representations of
level `k` as elements of the Verlinde ring, and the class of the vacuum as its unit.

For `sl₂` the class of the representation of highest weight `n` is the function
`σ ↦ sin ((n + 1) x) / sin x` with `x = (σ + 1) π / (k + 2)` (`classTypeA1`): `V_0` is the unit,
the fusion rule is `V_1 V_n = V_{n - 1} + V_{n + 1}` with `V_{k + 1} = 0`, and in general the
truncated Clebsch–Gordan rule `V_i V_j = ∑ l, V_{i + j - 2 l}` over
`max (i + j - k) 0 ≤ l ≤ min i j`, with the Ising rules at level `2` and the Yang–Lee rule
`V_2 V_2 = V_2 + 1` at level `3`; the value of `V_n` at the
weight `0` is the quantum dimension `[n + 1]`; the classes are orthonormal for the trace pairing,
the Frobenius trace of `V_n` is the multiplicity of the vacuum `V_0`, and the Euler class is the
sum of the squares of the classes.  The Verlinde ring of `sl₂` is the set of the combinations of
`V_0, …, V_k` with integer coefficients, a basis over `ℤ`: it is free of rank `k + 1`, it is
generated as a ring by `V_1`, and it spans the algebra over `ℂ`; the trace of such a combination
is the coefficient of `V_0`, an integer, so that neither half the unit nor, for `k ≥ 1`, a
projector is in the ring; the Euler class is in the ring, so that the Verlinde numbers are
positive integers; at level `0` the ring is `ℤ`, and at level `1` it is the set of pairs
of integers of the same parity; at every level the classes `V_j` with `j` even span a subring.

The last two sections are about data of rank two.  For `so₅`, the Cartan datum `typeB2` with
roots of two lengths, at level `1`: three weights, with projector traces `1 / 4`, `1 / 2`,
`1 / 4` of sum `1`, and the Verlinde numbers `N_g = 2 ^ (g - 1) * (2 ^ g + 1)`; the classes `S`
of the spin representation and `V` of the vector representation have the values `(√2, 0, -√2)`
and `(1, -1, 1)` at the three weights, and obey the fusion rules of the Ising model,
`S S = 1 + V`, `V V = 1` and `V S = S`, which test the form on the weights where the
symmetrizers are not all `1`; their Frobenius traces are `0`, the projector traces are the trace
at `0` times the squares of their values at `0`, and the Verlinde ring is the set of the
combinations of `1`, `S`, `V` with integer coefficients, a basis over `ℤ`.  For `sl₃`, the
Cartan datum `typeA 2`, at level `1`: three weights, with projector traces `1 / 3`; the classes
of the vector representation and of its dual, which is another representation, are the two
nontrivial characters of the group with three elements, with the fusion rules of this group,
and their Frobenius traces are `0`.

The weights of level at most `k` are, for every datum, the set `P_k`; for every simple Lie
algebra they are the shifted alcove of all the positive roots, the vacuum is the only one at
level `0` and the adjoint weight has level `2`; their values are given for `sl_N` at every level,
`G₂`, with two weights at level `1`, and `so₈`, with four.

Outside the source's domain, for a Cartan datum that is not of finite type and indecomposable
such as the datum of `sl₂ × sl₂`, there are no weights of any level, the Verlinde ring is the zero
ring and the Verlinde numbers are zero.
-/

namespace Verlinde

open QuantumGroup QuantumGroup.CartanDatum Finset

/-- The complexified Verlinde ring: the semisimple commutative Frobenius algebra over `ℂ` with
the projector traces `S_{0σ}²`, in which `Verlinde.ring C k` lies. -/
noncomputable abbrev complexification {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (k : ℕ) :=
  CommFrobAlgCat.ofTraces fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)

/-! ### Level-`k` weights -/

/-- Every weight of level at most `k` is dominant. -/
theorem isDominant_of_mem_levelWeights {I : Type*} [Fintype I] (C : CartanDatum I) (k : ℕ)
    {x : I → ℤ} (hx : x ∈ levelWeights C k) : C.IsDominant x := by
  unfold levelWeights at hx
  split_ifs at hx with h
  · exact ((Set.Finite.mem_toFinset h).1 hx).2.2.1
  · simp at hx

/-- **Outside the source's domain.** A Cartan datum that is not of finite type, or not
indecomposable, has no weights of any level. -/
theorem levelWeights_eq_empty {I : Type*} [Fintype I] (C : CartanDatum I) (k : ℕ)
    (h : ¬(C.IsFiniteType ∧ C.IsIndecomposable)) : levelWeights C k = ∅ := by
  unfold levelWeights
  split_ifs with hf
  · exact Finset.eq_empty_of_forall_notMem fun x hx =>
      h ⟨((Set.Finite.mem_toFinset hf).1 hx).1, ((Set.Finite.mem_toFinset hf).1 hx).2.1⟩
  · rfl

/-- **The link with the set `P_k`, for every datum.** The set `P_k` of
`CartanDatum.levelWeights` is always finite, so `Verlinde.levelWeights` is that set: the value
on an infinite set is never taken. -/
theorem coe_levelWeights {I : Type*} [Fintype I] (C : CartanDatum I) (k : ℕ) :
    (levelWeights C k : Set (I → ℤ)) = C.levelWeights k := by
  have hf : (C.levelWeights k).Finite := by
    by_cases h : C.IsFiniteType ∧ C.IsIndecomposable
    · exact C.finite_levelWeights (h.1.exists_isGreatest_roots h.2) k
    · exact Set.finite_empty.subset fun x hx => (h ⟨hx.1, hx.2.1⟩).elim
  rw [levelWeights, dif_pos hf, Set.Finite.coe_toFinset]

/-- The weights of level at most `k` of `sl₂`, `sl₃` and `so₅` are the weights of the sets
`P_k` of these Lie algebras. -/
theorem coe_levelWeights_small (k : ℕ) :
    (levelWeights (typeA 1) k : Set (Fin 1 → ℤ)) = (typeA 1).levelWeights k ∧
      (levelWeights (typeA 2) k : Set (Fin 2 → ℤ)) = (typeA 2).levelWeights k ∧
      (levelWeights typeB2 k : Set (Fin 2 → ℤ)) = typeB2.levelWeights k :=
  ⟨coe_levelWeights _ k, coe_levelWeights _ k, coe_levelWeights _ k⟩

section LevelWeightLaws

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The weights of level at most `k` of a simple Lie algebra are its dominant weights whose
pairing with the coroot of the highest root is at most `k`: that this pairing is not negative is
automatic. -/
theorem mem_levelWeights_iff {k : ℕ} {x : I → ℤ} :
    x ∈ levelWeights C k ↔ C.IsFiniteType ∧ C.IsIndecomposable ∧ C.IsDominant x ∧
      C.corootPairing C.highestRoot x ≤ k := by
  rw [← Finset.mem_coe, coe_levelWeights, CartanDatum.mem_levelWeights_iff]

/-- The vacuum weight `0` of a simple Lie algebra has every level. -/
theorem zero_mem_levelWeights (hF : C.IsFiniteType) (hI : C.IsIndecomposable) (k : ℕ) :
    (0 : I → ℤ) ∈ levelWeights C k := by
  refine (mem_levelWeights_iff C).2 ⟨hF, hI, fun _ => le_rfl, ?_⟩
  have h := C.corootPairing_highestRoot_add 0 0
  rw [add_zero] at h
  have h0 : C.corootPairing C.highestRoot 0 = 0 := by linarith
  rw [h0]
  exact Int.natCast_nonneg k

/-- At level `0` the vacuum is the only weight, for every simple Lie algebra: all the comarks
are positive. -/
theorem levelWeights_zero (hF : C.IsFiniteType) (hI : C.IsIndecomposable) :
    levelWeights C 0 = {0} := by
  classical
  refine eq_singleton_iff_unique_mem.2 ⟨zero_mem_levelWeights C hF hI 0, fun x hx => ?_⟩
  rw [mem_levelWeights_iff, C.corootPairing_highestRoot_eq_sum_comark] at hx
  funext i
  have hp : ∀ j ∈ univ, 0 ≤ (C.comark j : ℤ) * x j := fun j _ =>
    mul_nonneg (Int.natCast_nonneg _) (hx.2.2.1 j)
  have hs := (sum_eq_zero_iff_of_nonneg hp).1
    (le_antisymm (by simpa using hx.2.2.2) (sum_nonneg hp)) i (mem_univ i)
  rcases mul_eq_zero.1 hs with h | h
  · exact absurd (by exact_mod_cast h) (C.comark_pos (hF.exists_isGreatest_roots hI) i).ne'
  · exact h

/-- The weights of a level have every higher level. -/
theorem levelWeights_subset_of_le {k k' : ℕ} (h : k ≤ k') :
    levelWeights C k ⊆ levelWeights C k' := fun x hx => by
  rw [mem_levelWeights_iff] at hx ⊢
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.trans (by exact_mod_cast h)⟩

/-- The weight of the highest root, that of the adjoint representation, has level `2`: it
occurs exactly at the levels `k ≥ 2`. -/
theorem toWeight_highestRoot_mem_levelWeights_iff [DecidableEq I] (hF : C.IsFiniteType)
    (hI : C.IsIndecomposable) (k : ℕ) :
    C.toWeight C.highestRoot ∈ levelWeights C k ↔ 2 ≤ k := by
  have hg := hF.isGreatest_highestRoot hI
  have hdom : C.IsDominant (C.toWeight C.highestRoot) := fun i =>
    CartanDatum.IsFiniteType.toWeight_nonneg_of_maximal
      (fun i β hβ => C.rootReflection_mem_roots i hβ) ⟨hg.1, fun γ hγ _ => hg.2 hγ⟩ i
  have hn := C.rootNorm_pos_of_mem_roots hg.1
  have h2 : C.corootPairing C.highestRoot (C.toWeight C.highestRoot) = 2 :=
    Int.eq_of_mul_eq_mul_right hn.ne' (by rw [C.corootPairing_mul_rootNorm hg.1]; rfl)
  rw [mem_levelWeights_iff, h2]
  exact ⟨fun h => by exact_mod_cast h.2.2.2, fun h => ⟨hF, hI, hdom, by exact_mod_cast h⟩⟩

/-- **The shifted alcove.** A dominant weight `x` of a simple Lie algebra has level at most `k`
exactly when, for every positive root `β`, the number `(β, x + ρ)` is less than `k + h^∨` in the
form in which the long roots have square length `2`. -/
theorem mem_levelWeights_iff_form_lt (hF : C.IsFiniteType) (hI : C.IsIndecomposable) (k : ℕ)
    (x : I → ℤ) :
    x ∈ levelWeights C k ↔ C.IsDominant x ∧ ∀ β ∈ C.positiveRoots, 2 * C.form β (x + C.rho) <
      ((k + C.dualCoxeterNumber : ℕ) : ℤ) * C.rootNorm C.highestRoot := by
  refine ⟨fun hx => ⟨((mem_levelWeights_iff C).1 hx).2.2.1,
    fun β hβ => (LevelWeights.form_lt C k hx hβ).2⟩, fun ⟨hdom, h⟩ => ?_⟩
  have hg := hF.isGreatest_highestRoot hI
  have hn := C.rootNorm_pos_of_mem_roots hg.1
  have hb := h _ ⟨hg.1, C.highestRoot_nonneg⟩
  rw [← C.corootPairing_mul_rootNorm hg.1] at hb
  have hb' := lt_of_mul_lt_mul_right hb hn.le
  rw [← Finset.mem_coe, coe_levelWeights, CartanDatum.levelWeights_eq_alcoveLong]
  exact ⟨hF, hI, hdom, hb'⟩

end LevelWeightLaws

/-- **Outside the source's domain.** For a Cartan datum that is not of finite type, or not
indecomposable, the Verlinde ring is the zero ring, and the Verlinde numbers are zero. -/
theorem ring_eq_zero_of_not {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ)
    (h : ¬(C.IsFiniteType ∧ C.IsIndecomposable)) :
    (∀ a b : ring C k, a = b) ∧ ∀ g, number C k g = 0 := by
  have h0 : IsEmpty {σ // σ ∈ levelWeights C k} :=
    ⟨fun σ => Finset.eq_empty_iff_forall_notMem.1 (levelWeights_eq_empty C k h) σ.1 σ.2⟩
  have hs : ∀ f g : complexification C k, f = g := fun f g => funext fun σ => h0.elim σ
  refine ⟨fun a b => Subtype.ext (hs _ _), fun g => ?_⟩
  unfold number
  rw [hs (FrobeniusAlgebra.handleElement ℂ _ ^ g) 0, map_zero]

/-- The decomposable datum of type `A₁ × A₁` is outside the domain: the definitions are about
simple Lie algebras, with one level, and give it the zero ring and zero numbers.  The Verlinde
algebra of `SU(2) × SU(2)` at a pair of levels is `Verlinde.productRing` of the two data of type
`A₁`, whose tests prove that it is generated by the rings of the factors and is free of rank
`(k_1 + 1) (k_2 + 1)`. -/
theorem ring_typeA1A1 (k : ℕ) :
    Subsingleton (ring Witness.typeA1A1 k) ∧ ∀ g, number Witness.typeA1A1 k g = 0 :=
  ⟨⟨(ring_eq_zero_of_not _ k fun h => absurd h.2 (by decide)).1⟩,
    (ring_eq_zero_of_not _ k fun h => absurd h.2 (by decide)).2⟩

/-- For `sl₂` the weights of level at most `k` are the integers `0, …, k`. -/
theorem mem_levelWeights_typeA1 (k : ℕ) (x : Fin 1 → ℤ) :
    x ∈ levelWeights (typeA 1) k ↔ 0 ≤ x 0 ∧ x 0 ≤ k := by
  rw [levelWeights, CartanDatum.levelWeights_eq_alcoveLong,
    dif_pos (TypeA1.alcoveLong_finite _), Set.Finite.mem_toFinset,
    TypeA1.mem_alcoveLong, TypeA1.dualCoxeterNumber_eq]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem levelWeights_typeA1_eq_image (k : ℕ) :
    levelWeights (typeA 1) k = (range (k + 1)).image fun n : ℕ => fun _ : Fin 1 => (n : ℤ) := by
  ext x
  rw [mem_levelWeights_typeA1, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(x 0).toNat, mem_range.2 (by omega), ?_⟩
    funext j
    rw [Int.toNat_of_nonneg h1]
    exact congrArg x (Subsingleton.elim 0 j)
  · rintro ⟨n, hn, rfl⟩
    have := mem_range.1 hn
    exact ⟨by positivity, by push_cast; omega⟩

/-- `sl₂` has `k + 1` weights of level at most `k`. -/
theorem card_levelWeights_typeA1 (k : ℕ) : (levelWeights (typeA 1) k).card = k + 1 := by
  rw [levelWeights_typeA1_eq_image, card_image_of_injective, card_range]
  intro m n h
  have := congrFun h 0
  simp only [Nat.cast_inj] at this
  exact this

/-- The weight `0` has every level. -/
theorem zero_mem_levelWeights_typeA1 (k : ℕ) : (0 : Fin 1 → ℤ) ∈ levelWeights (typeA 1) k :=
  (mem_levelWeights_typeA1 k 0).2 ⟨le_rfl, by positivity⟩

/-- At level `0` the only weight of `sl₂` is `0`. -/
theorem levelWeights_typeA1_zero : levelWeights (typeA 1) 0 = {0} := by
  ext x
  rw [mem_levelWeights_typeA1, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    funext j
    rw [← Subsingleton.elim 0 j]
    simp only [Nat.cast_zero] at h2
    simp only [Pi.zero_apply]
    omega
  · rintro rfl
    simp

/-- The weight `k + 1` of `sl₂` is not of level at most `k`. -/
theorem succ_notMem_levelWeights_typeA1 (k : ℕ) :
    (fun _ : Fin 1 => (k : ℤ) + 1) ∉ levelWeights (typeA 1) k := by
  rw [mem_levelWeights_typeA1]
  omega

/-- A weight of `sl₂` that is not dominant has no level. -/
theorem neg_one_notMem_levelWeights_typeA1 (k : ℕ) :
    (fun _ : Fin 1 => (-1 : ℤ)) ∉ levelWeights (typeA 1) k := by
  rw [mem_levelWeights_typeA1]
  omega

/-- A sum over the weights of `sl₂` of level at most `k` is a sum over `0, …, k`. -/
theorem sum_levelWeights_typeA1 {M : Type*} [AddCommMonoid M] (k : ℕ) (F : (Fin 1 → ℤ) → M) :
    ∑ σ ∈ levelWeights (typeA 1) k, F σ = ∑ n ∈ range (k + 1), F fun _ => (n : ℤ) := by
  rw [levelWeights_typeA1_eq_image, sum_image]
  intro m _ n _ h
  have := congrFun h 0
  simp only [Nat.cast_inj] at this
  exact this

/-! ### Projector traces -/

/-- For `sl₂` at level `k` the projector trace at the weight `n` is
`(2 / (k + 2)) * sin ((n + 1) π / (k + 2)) ^ 2`. -/
theorem projectorTrace_typeA1 (k : ℕ) (n : ℤ) :
    projectorTrace (typeA 1) k (fun _ => n) =
      2 / ((k : ℝ) + 2) * Real.sin (Real.pi * ((n : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 := by
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  rw [projectorTrace, TypeA1.finprod_mem_positiveRoots, TypeA1.rootNorm_highestRoot,
    TypeA1.dualCoxeterNumber_eq, TypeA1.det_cartan, TypeA1.form_eq]
  simp only [Pi.add_apply, rho, one_mul, Fintype.card_fin, pow_one, univ_unique,
    TypeA1.d_apply, prod_singleton]
  have harg : Real.pi * (2 * (((n + 1 : ℤ)) : ℝ)) / (((2 : ℤ) : ℝ) * ((k : ℝ) + ((2 : ℕ) : ℝ))) =
      Real.pi * ((n : ℝ) + 1) / ((k : ℝ) + 2) := by
    push_cast
    field_simp
  rw [harg]
  push_cast
  field_simp

/-- The projector traces of `sl₂` at the weights `0, …, k` are positive. -/
theorem projectorTrace_typeA1_pos (k n : ℕ) (hn : n ≤ k) :
    0 < projectorTrace (typeA 1) k (fun _ => (n : ℤ)) := by
  rw [projectorTrace_typeA1]
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hn' : ((n : ℝ) + 1) < (k : ℝ) + 2 := by
    have : (n : ℝ) ≤ k := by exact_mod_cast hn
    linarith
  have hsin : 0 < Real.sin (Real.pi * (((n : ℤ) : ℝ) + 1) / ((k : ℝ) + 2)) := by
    push_cast
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hk]
      exact mul_lt_mul_of_pos_left hn' Real.pi_pos
  positivity

/-- The projector trace of `sl₂` vanishes at the weight `k + 1`, on the wall of the alcove. -/
theorem projectorTrace_typeA1_wall (k : ℕ) :
    projectorTrace (typeA 1) k (fun _ => (k : ℤ) + 1) = 0 := by
  rw [projectorTrace_typeA1]
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  have : Real.pi * ((((k : ℤ) + 1 : ℤ) : ℝ) + 1) / ((k : ℝ) + 2) = Real.pi := by
    push_cast
    field_simp
    ring
  rw [this, Real.sin_pi]
  simp

/-- At level `0` the single projector of `sl₂` has trace `1`. -/
theorem projectorTrace_typeA1_level_zero : projectorTrace (typeA 1) 0 (fun _ => 0) = 1 := by
  rw [projectorTrace_typeA1]
  have : Real.pi * (((0 : ℤ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 2) = Real.pi / 2 := by
    push_cast
    ring
  rw [this, Real.sin_pi_div_two]
  norm_num

/-- At level `1` the two projectors of `sl₂` have trace `1 / 2`. -/
theorem projectorTrace_typeA1_level_one :
    projectorTrace (typeA 1) 1 (fun _ => 0) = 1 / 2 ∧
      projectorTrace (typeA 1) 1 (fun _ => 1) = 1 / 2 := by
  have h3 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · rw [projectorTrace_typeA1]
    have : Real.pi * (((0 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi / 3 := by
      push_cast
      ring
    rw [this, h3]
    norm_num
  · rw [projectorTrace_typeA1]
    have : Real.pi * (((1 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi - Real.pi / 3 := by
      push_cast
      ring
    rw [this, Real.sin_pi_sub, h3]
    norm_num

/-- The projector traces of `sl₂` at level `k` sum to `1`: the Frobenius trace of the identity
of the Verlinde algebra is `1`. -/
theorem sum_projectorTrace_typeA1 (k : ℕ) :
    ∑ σ ∈ levelWeights (typeA 1) k, projectorTrace (typeA 1) k σ = 1 := by
  rw [sum_levelWeights_typeA1]
  simp_rw [projectorTrace_typeA1]
  rw [← mul_sum]
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h := sum_sin_sq_pi_div (k + 2) (by omega)
  rw [sum_range_succ' _ (k + 1)] at h
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h
  have h2 : ∑ n ∈ range (k + 1), Real.sin (Real.pi * (((n : ℤ) : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 =
      ∑ n ∈ range (k + 1), Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ^ 2 := by
    refine sum_congr rfl fun n _ => ?_
    push_cast
    rfl
  rw [h2, h]
  push_cast
  field_simp

/-- For `sl₂` the projector trace at the weight `n` is the trace at `0` times the square of the
quantum dimension `[n + 1] = sin ((n + 1) π / (k + 2)) / sin (π / (k + 2))` of the representation
of highest weight `n`. -/
theorem projectorTrace_typeA1_eq_mul_qdim_sq (k : ℕ) (n : ℤ) :
    projectorTrace (typeA 1) k (fun _ => n) =
      projectorTrace (typeA 1) k (fun _ => 0) *
        (Real.sin (Real.pi * ((n : ℝ) + 1) / ((k : ℝ) + 2)) /
          Real.sin (Real.pi / ((k : ℝ) + 2))) ^ 2 := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hsin : 0 < Real.sin (Real.pi / ((k : ℝ) + 2)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hk]
      nlinarith [Real.pi_pos]
  rw [projectorTrace_typeA1, projectorTrace_typeA1]
  have h0 : Real.pi * (((0 : ℤ) : ℝ) + 1) / ((k : ℝ) + 2) = Real.pi / ((k : ℝ) + 2) := by
    push_cast
    ring
  rw [h0]
  field_simp

/-- For `sl₂` the projector trace at `0` is the inverse of the sum `∑ n ≤ k, [n + 1]²` of the
squares of the quantum dimensions. -/
theorem projectorTrace_typeA1_zero_mul_sum_qdim_sq (k : ℕ) :
    projectorTrace (typeA 1) k (fun _ => 0) *
      ∑ n ∈ range (k + 1), (Real.sin (Real.pi * ((n : ℝ) + 1) / ((k : ℝ) + 2)) /
        Real.sin (Real.pi / ((k : ℝ) + 2))) ^ 2 = 1 := by
  have h := sum_projectorTrace_typeA1 k
  rw [sum_levelWeights_typeA1] at h
  rw [mul_sum]
  refine Eq.trans (sum_congr rfl fun n _ => ?_) h
  rw [projectorTrace_typeA1_eq_mul_qdim_sq k (n : ℤ)]
  push_cast
  rfl

/-! ### The complexified Verlinde ring -/

section general

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ)

omit [DecidableEq I] in
/-- A Cartan datum with a weight `σ` of level at most `k` is of finite type, its highest root
`θ` is the greatest of its roots, and `σ` is dominant with `2 (θ, σ + ρ) < (k + h^∨) (θ, θ)`. -/
theorem isGreatest_highestRoot_of_mem_levelWeights {σ : I → ℤ} (hσ : σ ∈ levelWeights C k) :
    C.IsFiniteType ∧ IsGreatest C.roots C.highestRoot ∧ C.IsDominant σ ∧
      2 * C.form C.highestRoot (σ + C.rho) <
        ((k + C.dualCoxeterNumber : ℕ) : ℤ) * C.rootNorm C.highestRoot :=
  LevelWeights.isGreatest_highestRoot C k hσ

/-- **The projector traces are positive**, for every Cartan datum and every level: at a weight
`σ` of level at most `k` the angles `π (β, σ + ρ) / (k + h^∨)` of the positive roots `β` lie
strictly between `0` and `π`.  So no projector trace of the complexified Verlinde ring is zero,
and the default of `CommFrobAlgCat.ofTraces` for a trace that is zero is never used. -/
theorem projectorTrace_pos {σ : I → ℤ} (hσ : σ ∈ levelWeights C k) : 0 < projectorTrace C k σ :=
  LevelWeights.projectorTrace_pos C k hσ

/-- The Frobenius trace of the complexified Verlinde ring is `f ↦ ∑ σ, θ_σ * f σ`. -/
theorem counit_apply (f : complexification C k) :
    Coalgebra.counit (R := ℂ) f =
      ∑ σ : {σ // σ ∈ levelWeights C k}, (projectorTrace C k σ : ℂ) * f σ := by
  have h : ∀ σ : {σ // σ ∈ levelWeights C k}, (projectorTrace C k σ : ℂ) ≠ 0 :=
    fun σ => Complex.ofReal_ne_zero.2 (projectorTrace_pos C k σ.2).ne'
  exact CommFrobAlgCat.counit_ofTraces_of_ne_zero
    (fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) h f

/-- The trace of the idempotent `P_σ`, the function that is `1` at `σ` and `0` elsewhere, is the
projector trace `θ_σ`. -/
theorem counit_idempotent (σ : {σ // σ ∈ levelWeights C k}) (P : complexification C k)
    (hP : ∀ τ, P τ = if τ = σ then 1 else 0) :
    Coalgebra.counit (R := ℂ) P = (projectorTrace C k σ : ℂ) := by
  rw [counit_apply C k, sum_eq_single σ]
  · rw [hP, if_pos rfl, mul_one]
  · intro τ _ hτ
    rw [hP, if_neg hτ, mul_zero]
  · intro h
    exact absurd (mem_univ σ) h

/-- The Euler class of the complexified Verlinde ring is the function `σ ↦ θ_σ⁻¹`. -/
theorem handleElement_apply (σ : {σ // σ ∈ levelWeights C k}) :
    FrobeniusAlgebra.handleElement ℂ (complexification C k) σ = (projectorTrace C k σ : ℂ)⁻¹ := by
  have h : ∀ σ : {σ // σ ∈ levelWeights C k}, (projectorTrace C k σ : ℂ) ≠ 0 :=
    fun σ => Complex.ofReal_ne_zero.2 (projectorTrace_pos C k σ.2).ne'
  exact CommFrobAlgCat.handleElement_ofTraces
    (fun σ : {σ // σ ∈ levelWeights C k} => (projectorTrace C k σ : ℂ)) h σ

/-- **Verlinde's formula**, for every Cartan datum and every level: the Verlinde number `N_g` is
`∑ σ, θ_σ * (θ_σ⁻¹) ^ g`, the sum of the powers `θ_σ ^ (1 - g)` of the projector traces over
the weights `σ` of level at most `k`. -/
theorem number_eq_sum (g : ℕ) :
    number C k g = ∑ σ : {σ // σ ∈ levelWeights C k},
      (projectorTrace C k σ : ℂ) * ((projectorTrace C k σ : ℂ)⁻¹) ^ g := by
  rw [number, counit_apply C k]
  refine sum_congr rfl fun σ _ => ?_
  have : (FrobeniusAlgebra.handleElement ℂ (complexification C k) ^ g) σ =
      FrobeniusAlgebra.handleElement ℂ (complexification C k) σ ^ g := rfl
  rw [this, handleElement_apply C k]

/-- The Verlinde numbers of a datum with a weight of level at most `k` are positive real
numbers. -/
theorem number_pos (h : (levelWeights C k).Nonempty) (g : ℕ) :
    ∃ r : ℝ, 0 < r ∧ number C k g = r := by
  have : Nonempty {σ // σ ∈ levelWeights C k} := h.to_subtype
  refine ⟨∑ σ : {σ // σ ∈ levelWeights C k},
    projectorTrace C k σ * (projectorTrace C k σ)⁻¹ ^ g, ?_, ?_⟩
  · exact Finset.sum_pos (fun σ _ => mul_pos (projectorTrace_pos C k σ.2)
      (pow_pos (inv_pos.2 (projectorTrace_pos C k σ.2)) g)) Finset.univ_nonempty
  · rw [number_eq_sum]
    push_cast
    rfl

/-- In genus one the Verlinde number is the number of weights of level at most `k`, the
rank of the Verlinde ring. -/
theorem number_one : number C k 1 = (levelWeights C k).card := by
  rw [number, pow_one, CommFrobAlgCat.counit_handleElement_ofTraces, Fintype.card_coe]

/-- The trace pairing `(f, g) ↦ ε (f * g)` of the complexified Verlinde ring is
nondegenerate. -/
theorem counit_mul_nondegenerate (f : complexification C k)
    (h : ∀ g : complexification C k, Coalgebra.counit (R := ℂ) (f * g) = 0) : f = 0 :=
  CommFrobAlgCat.counit_mul_nondegenerate_ofTraces _ f h

/-- The complexified Verlinde ring has one dimension for each weight of level at most `k`. -/
theorem finrank_algebra :
    Module.finrank ℂ (complexification C k) = (levelWeights C k).card := by
  rw [CommFrobAlgCat.finrank_ofTraces, Fintype.card_coe]

/-- The class of a representation of level `k` belongs to the Verlinde ring. -/
theorem simpleClass_mem_ring {x : I → ℤ} (hx : x ∈ levelWeights C k) :
    simpleClass C k x ∈ ring C k :=
  Subring.subset_closure ⟨x, hx, rfl⟩

/-- The value of the character `e^0` at every point of the torus is `1`. -/
theorem torusCharacter_zero (σ : I → ℤ) : torusCharacter C k 0 σ = 1 := by
  simp [torusCharacter, scaledWeightForm]

/-- For a Cartan datum of finite type the class of the trivial representation, the vacuum, is
the unit of the Verlinde ring. -/
theorem simpleClass_zero (hC : C.IsFiniteType) : simpleClass C k 0 = 1 := by
  funext σ
  change ((C.weylCharacter 0).coeff.sum fun μ m => (m : ℂ) * torusCharacter C k μ σ) = 1
  rw [WeylCharacterSanity.weylCharacter_zero C
    (WeylCharacterSanity.weylAlternant_rho_ne_zero_of_isFiniteType hC).2,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by rw [Int.cast_zero, zero_mul]), Int.cast_one, one_mul,
    torusCharacter_zero]

end general

/-! ### The complexified Verlinde ring and the Verlinde numbers of `sl₂` -/

/-- The complexified Verlinde ring of `sl₂` at level `k` has dimension `k + 1`. -/
theorem finrank_algebra_typeA1 (k : ℕ) :
    Module.finrank ℂ (complexification (typeA 1) k) = k + 1 := by
  rw [finrank_algebra, card_levelWeights_typeA1]

/-- A sum over the idempotents of the Verlinde algebra of `sl₂` is a sum over `0, …, k`. -/
theorem sum_alg_typeA1 {M : Type*} [AddCommMonoid M] (k : ℕ) (F : (Fin 1 → ℤ) → M) :
    ∑ σ : {σ // σ ∈ levelWeights (typeA 1) k}, F σ = ∑ n ∈ range (k + 1), F fun _ => (n : ℤ) := by
  rw [← sum_levelWeights_typeA1]
  exact sum_coe_sort (levelWeights (typeA 1) k) F


/-- The complex projector traces of `sl₂` at level `k` sum to `1`. -/
theorem sum_ofReal_projectorTrace_typeA1 (k : ℕ) :
    ∑ σ : {σ // σ ∈ levelWeights (typeA 1) k}, (projectorTrace (typeA 1) k σ : ℂ) = 1 := by
  rw [sum_coe_sort (levelWeights (typeA 1) k) fun σ => (projectorTrace (typeA 1) k σ : ℂ)]
  exact_mod_cast sum_projectorTrace_typeA1 k

/-- The Frobenius trace of the unit of the Verlinde ring of `sl₂` is `1`. -/
theorem counit_one_typeA1 (k : ℕ) :
    Coalgebra.counit (R := ℂ) (1 : complexification (typeA 1) k) = 1 := by
  rw [counit_apply, ← sum_ofReal_projectorTrace_typeA1 k]
  exact sum_congr rfl fun σ _ => mul_one _

/-- The genus `0` Verlinde number of `sl₂` is `1` at every level. -/
theorem number_typeA1_genus_zero (k : ℕ) : number (typeA 1) k 0 = 1 := by
  rw [number_eq_sum, ← sum_ofReal_projectorTrace_typeA1 k]
  exact sum_congr rfl fun σ _ => by rw [pow_zero, mul_one]

/-- The genus `1` Verlinde number of `sl₂` at level `k` is `k + 1`. -/
theorem number_typeA1_genus_one (k : ℕ) : number (typeA 1) k 1 = (k : ℂ) + 1 := by
  rw [number_one, card_levelWeights_typeA1]
  push_cast
  rfl

/-- The Verlinde numbers of `sl₂` in terms of the projector traces:
`N_g = ∑ n ≤ k, θ_n * (θ_n⁻¹) ^ g` with `θ_n = (2 / (k + 2)) * sin ((n + 1) π / (k + 2)) ^ 2`. -/
theorem number_typeA1 (k g : ℕ) :
    number (typeA 1) k g = ∑ n ∈ range (k + 1),
      ((2 / ((k : ℝ) + 2) * Real.sin (Real.pi * ((n : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 : ℝ) : ℂ) *
        (((2 / ((k : ℝ) + 2) * Real.sin (Real.pi * ((n : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 : ℝ) : ℂ)⁻¹)
          ^ g := by
  rw [number_eq_sum, sum_alg_typeA1 k fun σ =>
    (projectorTrace (typeA 1) k σ : ℂ) * ((projectorTrace (typeA 1) k σ : ℂ)⁻¹) ^ g]
  refine sum_congr rfl fun n hn => ?_
  rw [projectorTrace_typeA1]
  push_cast
  rfl

/-- The Verlinde formula for `sl₂` at level `k`:
`N_g = (2 k + 4) ^ (g - 1) * ∑_{j = 1}^{k + 1} (2 sin (j π / (k + 2))) ^ (2 - 2 g)`. -/
theorem number_typeA1_eq_verlinde_formula (k g : ℕ) :
    number (typeA 1) k g = (((2 * (k : ℝ) + 4) ^ ((g : ℤ) - 1) *
      ∑ j ∈ Ico 1 (k + 2), (2 * Real.sin ((j : ℝ) * Real.pi / ((k : ℝ) + 2))) ^ (2 - 2 * (g : ℤ)) :
        ℝ) : ℂ) := by
  rw [number_typeA1, sum_Ico_eq_sum_range, mul_sum]
  have hk : (k + 2 - 1 : ℕ) = k + 1 := by omega
  rw [hk]
  push_cast
  refine sum_congr rfl fun n hn => ?_
  have hn' : n < k + 1 := mem_range.1 hn
  have hc : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
  have hs : 2 * Real.sin ((1 + (n : ℝ)) * Real.pi / ((k : ℝ) + 2)) ≠ 0 := by
    have h := sin_pi_mul_div_pos (n + 1) (k + 2) (by omega) (by omega)
    have harg : Real.pi * ((n + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
        (1 + (n : ℝ)) * Real.pi / ((k : ℝ) + 2) := by
      push_cast
      ring
    rw [harg] at h
    positivity
  have key := mul_inv_pow_eq_zpow _ _ hc hs g
  have hθ : (2 / ((k : ℝ) + 2) * Real.sin (Real.pi * ((n : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 : ℝ) =
      (2 * Real.sin ((1 + (n : ℝ)) * Real.pi / ((k : ℝ) + 2))) ^ 2 / (2 * (k : ℝ) + 4) := by
    have : Real.pi * ((n : ℝ) + 1) / ((k : ℝ) + 2) = (1 + (n : ℝ)) * Real.pi / ((k : ℝ) + 2) := by
      ring
    rw [this]
    field_simp
    ring
  rw [← hθ] at key
  have := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at this
  exact this

/-- At level `0` all Verlinde numbers of `sl₂` are `1`. -/
theorem number_typeA1_level_zero (g : ℕ) : number (typeA 1) 0 g = 1 := by
  rw [number_typeA1]
  have h : Real.sin (Real.pi * (((0 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 2)) = 1 := by
    have : Real.pi * (((0 : ℕ) : ℝ) + 1) / (((0 : ℕ) : ℝ) + 2) = Real.pi / 2 := by
      push_cast
      ring
    rw [this, Real.sin_pi_div_two]
  simp only [zero_add, range_one, sum_singleton, h]
  norm_num

/-- At level `1` the Verlinde numbers of `sl₂` are `N_g = 2 ^ g`. -/
theorem number_typeA1_level_one (g : ℕ) : number (typeA 1) 1 g = 2 ^ g := by
  rw [number_typeA1]
  have h3 : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : Real.sin (Real.pi * (((0 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2)) ^ 2 = 3 / 4 := by
    have : Real.pi * (((0 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi / 3 := by
      push_cast
      ring
    rw [this, h3]
  have h1 : Real.sin (Real.pi * (((1 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2)) ^ 2 = 3 / 4 := by
    have : Real.pi * (((1 : ℕ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi - Real.pi / 3 := by
      push_cast
      ring
    rw [this, Real.sin_pi_sub, h3]
  rw [sum_range_succ, sum_range_one, h0, h1]
  norm_num
  ring

/-- At level `2` the genus `2` Verlinde number of `sl₂` is `10`. -/
theorem number_typeA1_level_two_genus_two : number (typeA 1) 2 2 = 10 := by
  rw [number_typeA1]
  have h4 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : Real.sin (Real.pi * (((0 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2)) ^ 2 = 1 / 2 := by
    have : Real.pi * (((0 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2) = Real.pi / 4 := by
      push_cast
      ring
    rw [this, h4]
  have h1 : Real.sin (Real.pi * (((1 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2)) ^ 2 = 1 := by
    have : Real.pi * (((1 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2) = Real.pi / 2 := by
      push_cast
      ring
    rw [this, Real.sin_pi_div_two]
    norm_num
  have h2 : Real.sin (Real.pi * (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2)) ^ 2 = 1 / 2 := by
    have : Real.pi * (((2 : ℕ) : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2) = Real.pi - Real.pi / 4 := by
      push_cast
      ring
    rw [this, Real.sin_pi_sub, h4]
  rw [sum_range_succ, sum_range_succ, sum_range_one, h0, h1, h2]
  norm_num

/-! ### The basis of representations for `sl₂` -/

/-- The class in the Verlinde algebra of `sl₂` at level `k` of the representation with highest
weight `n`: the function `σ ↦ sin ((n + 1) x) / sin x` with `x = (σ + 1) π / (k + 2)`, the
character of the representation of dimension `n + 1` at the angle `x`. -/
noncomputable def classTypeA1 (k n : ℕ) : complexification (typeA 1) k := fun σ =>
  ((Real.sin (((n : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
    Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ)

/-- The angle `(σ + 1) π / (k + 2)` of a weight `σ` of level at most `k` has positive sine. -/
theorem sin_angle_pos_typeA1 (k : ℕ) (σ : {σ // σ ∈ levelWeights (typeA 1) k}) :
    0 < Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) := by
  obtain ⟨h0, hk⟩ := (mem_levelWeights_typeA1 k σ.1).1 σ.2
  have h0' : (0 : ℝ) ≤ (σ.1 0 : ℝ) := by exact_mod_cast h0
  have hk' : (σ.1 0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos
    positivity
  · rw [div_lt_iff₀ hpos]
    have := Real.pi_pos
    nlinarith

/-- The class of the trivial representation, the vacuum, is the unit of the Verlinde
algebra. -/
theorem classTypeA1_zero (k : ℕ) : classTypeA1 k 0 = 1 := by
  funext σ
  have h := (sin_angle_pos_typeA1 k σ).ne'
  change ((Real.sin ((((0 : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
    Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) = 1
  rw [Nat.cast_zero, zero_add, one_mul, div_self h, Complex.ofReal_one]

/-- The fusion rule of `sl₂`: the product of the class of the representation of dimension two
with the class of highest weight `n + 1` is the sum of the classes of highest weights `n` and
`n + 2`. -/
theorem classTypeA1_one_mul (k n : ℕ) :
    classTypeA1 k 1 * classTypeA1 k (n + 1) = classTypeA1 k n + classTypeA1 k (n + 2) := by
  funext σ
  have h := (sin_angle_pos_typeA1 k σ).ne'
  set x : ℝ := Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2) with hx
  change ((Real.sin ((((1 : ℕ) : ℝ) + 1) * x) / Real.sin x : ℝ) : ℂ) *
      ((Real.sin ((((n + 1 : ℕ) : ℝ) + 1) * x) / Real.sin x : ℝ) : ℂ) =
    ((Real.sin (((n : ℝ) + 1) * x) / Real.sin x : ℝ) : ℂ) +
      ((Real.sin ((((n + 2 : ℕ) : ℝ) + 1) * x) / Real.sin x : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  have h1 := sin_two_mul_sin_succ x (n + 1)
  have e1 : (((1 : ℕ) : ℝ) + 1) * x = 2 * x := by push_cast; ring
  have e2 : (((n + 1 : ℕ) : ℝ) + 2) * x = (((n + 2 : ℕ) : ℝ) + 1) * x := by push_cast; ring
  have e3 : ((n + 1 : ℕ) : ℝ) * x = ((n : ℝ) + 1) * x := by push_cast; ring
  rw [e2, e3] at h1
  rw [e1, div_mul_div_comm, ← add_div, div_eq_div_iff (mul_ne_zero h h) h]
  linear_combination Real.sin x * h1

/-- The class of highest weight `k + 1` vanishes at level `k`: with the fusion rule this is the
truncation `V₁ V_k = V_{k - 1}`. -/
theorem classTypeA1_succ_level (k : ℕ) : classTypeA1 k (k + 1) = 0 := by
  funext σ
  have hpos : ((k : ℝ) + 2) ≠ 0 := by positivity
  change ((Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
    Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) = 0
  have e : (((k + 1 : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) =
      ((σ.1 0 + 1 : ℤ) : ℝ) * Real.pi := by
    push_cast
    field_simp
    ring
  rw [e, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero]

/-- The Clebsch–Gordan rule before truncation: the product of the classes of highest weights `m`
and `n` is the sum of the classes of highest weights `m + n - 2 l` for `0 ≤ l ≤ min m n`. -/
theorem classTypeA1_mul (k m n : ℕ) :
    classTypeA1 k m * classTypeA1 k n =
      ∑ l ∈ range (min m n + 1), classTypeA1 k (m + n - 2 * l) := by
  funext σ
  have h := (sin_angle_pos_typeA1 k σ).ne'
  set x : ℝ := Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2) with hx
  have hsum : (∑ l ∈ range (min m n + 1), classTypeA1 k (m + n - 2 * l)) σ =
      ((∑ l ∈ range (min m n + 1),
        Real.sin ((((m + n - 2 * l : ℕ) : ℝ) + 1) * x) / Real.sin x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_apply σ _ _
  rw [hsum]
  change ((Real.sin (((m : ℝ) + 1) * x) / Real.sin x : ℝ) : ℂ) *
    ((Real.sin (((n : ℝ) + 1) * x) / Real.sin x : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul]
  congr 1
  rw [div_mul_div_comm, sin_succ_mul_sin_succ, mul_div_mul_left _ _ h, sum_div]

/-- The class of highest weight `n` is the opposite of the class of its mirror image
`2 k + 2 - n` with respect to the point `k + 1`. -/
theorem classTypeA1_mirror (k n : ℕ) (hn : n ≤ 2 * k + 2) :
    classTypeA1 k (2 * k + 2 - n) = -classTypeA1 k n := by
  funext σ
  have hpos : ((k : ℝ) + 2) ≠ 0 := by positivity
  change ((Real.sin ((((2 * k + 2 - n : ℕ) : ℝ) + 1) *
      (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
    Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) =
    -((Real.sin (((n : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
      Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ)
  have e : (((2 * k + 2 - n : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) =
      ((σ.1 0 + 1 : ℤ) : ℝ) * (2 * Real.pi) -
        ((n : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) := by
    rw [Nat.cast_sub hn]
    push_cast
    field_simp
    ring
  rw [e, Real.sin_int_mul_two_pi_sub, neg_div, Complex.ofReal_neg]

/-- The truncated Clebsch–Gordan rule, the multiplication of the Verlinde ring of `sl₂` at level
`k`: for `i, j ≤ k` the product `V_i V_j` is the sum of the `V_{i + j - 2 l}` for
`max (i + j - k) 0 ≤ l ≤ min i j`.  The terms of the Clebsch–Gordan rule with highest weight
above `k` cancel against their mirror images. -/
theorem classTypeA1_mul_truncated (k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    classTypeA1 k i * classTypeA1 k j =
      ∑ l ∈ Icc (i + j - k) (min i j), classTypeA1 k (i + j - 2 * l) := by
  rw [classTypeA1_mul]
  set d := i + j - k with hd
  have hdle : d ≤ min i j + 1 := by omega
  have hzero : ∑ l ∈ range d, classTypeA1 k (i + j - 2 * l) = 0 := by
    have hrefl := sum_range_reflect (fun l => classTypeA1 k (i + j - 2 * l)) d
    have hneg : ∀ l ∈ range d,
        classTypeA1 k (i + j - 2 * (d - 1 - l)) = -classTypeA1 k (i + j - 2 * l) := by
      intro l hl
      have hl' := mem_range.1 hl
      have e : i + j - 2 * (d - 1 - l) = 2 * k + 2 - (i + j - 2 * l) := by omega
      rw [e]
      exact classTypeA1_mirror k _ (by omega)
    rw [sum_congr rfl hneg, sum_neg_distrib] at hrefl
    funext σ
    have h : -((∑ l ∈ range d, classTypeA1 k (i + j - 2 * l)) σ) =
        (∑ l ∈ range d, classTypeA1 k (i + j - 2 * l)) σ := congrFun hrefl σ
    exact self_eq_neg.1 h.symm
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le d) hdle, ← range_eq_Ico, hzero, zero_add,
    Ico_add_one_right_eq_Icc]

/-- The value of the class of highest weight `n` at the weight `0` is the quantum dimension
`[n + 1] = sin ((n + 1) π / (k + 2)) / sin (π / (k + 2))` of the representation. -/
theorem classTypeA1_apply_zero (k n : ℕ) :
    classTypeA1 k n ⟨0, zero_mem_levelWeights_typeA1 k⟩ =
      ((Real.sin (((n : ℝ) + 1) * (Real.pi / ((k : ℝ) + 2))) /
        Real.sin (Real.pi / ((k : ℝ) + 2)) : ℝ) : ℂ) := by
  change ((Real.sin (((n : ℝ) + 1) *
      (Real.pi * ((((0 : Fin 1 → ℤ) 0 : ℤ) : ℝ) + 1) / ((k : ℝ) + 2))) /
    Real.sin (Real.pi * ((((0 : Fin 1 → ℤ) 0 : ℤ) : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) = _
  rw [Pi.zero_apply, Int.cast_zero, zero_add, mul_one]

/-- At level `1` the class of the representation of dimension two is an involution: the
Verlinde ring of `sl₂` at level `1` is the group ring of the group with two elements. -/
theorem classTypeA1_level_one_mul : classTypeA1 1 1 * classTypeA1 1 1 = 1 := by
  have h : Icc (1 + 1 - 1) (min 1 1) = ({1} : Finset ℕ) := by decide
  rw [classTypeA1_mul_truncated 1 1 1 le_rfl le_rfl, h, sum_singleton]
  exact classTypeA1_zero 1

/-- At level `2` the classes of `sl₂` obey the Ising fusion rules: `V_1 V_1 = 1 + V_2`,
`V_1 V_2 = V_1` and `V_2 V_2 = 1`. -/
theorem classTypeA1_level_two :
    classTypeA1 2 1 * classTypeA1 2 1 = 1 + classTypeA1 2 2 ∧
      classTypeA1 2 1 * classTypeA1 2 2 = classTypeA1 2 1 ∧
      classTypeA1 2 2 * classTypeA1 2 2 = 1 := by
  have h11 : Icc (1 + 1 - 2) (min 1 1) = ({0, 1} : Finset ℕ) := by decide
  have h12 : Icc (1 + 2 - 2) (min 1 2) = ({1} : Finset ℕ) := by decide
  have h22 : Icc (2 + 2 - 2) (min 2 2) = ({2} : Finset ℕ) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [classTypeA1_mul_truncated 2 1 1 (by norm_num) (by norm_num), h11,
      sum_pair (by norm_num), add_comm]
    exact congrArg (· + classTypeA1 2 2) (classTypeA1_zero 2)
  · rw [classTypeA1_mul_truncated 2 1 2 (by norm_num) le_rfl, h12, sum_singleton]
  · rw [classTypeA1_mul_truncated 2 2 2 le_rfl le_rfl, h22, sum_singleton]
    exact classTypeA1_zero 2

/-- At level `3` the class `X = V_2` of `sl₂` obeys the Yang–Lee fusion rule `X X = X + 1`. -/
theorem classTypeA1_level_three_mul :
    classTypeA1 3 2 * classTypeA1 3 2 = classTypeA1 3 2 + 1 := by
  have h : Icc (2 + 2 - 3) (min 2 2) = ({1, 2} : Finset ℕ) := by decide
  rw [classTypeA1_mul_truncated 3 2 2 (by norm_num) (by norm_num), h, sum_pair (by norm_num)]
  exact congrArg (classTypeA1 3 2 + ·) (classTypeA1_zero 3)

/-- The classes of the representations of highest weight at most `k` are orthonormal for the
trace pairing of the Verlinde algebra of `sl₂` at level `k`. -/
theorem counit_classTypeA1_mul (k m n : ℕ) (hm : m ≤ k) (hn : n ≤ k) :
    Coalgebra.counit (R := ℂ) (classTypeA1 k m * classTypeA1 k n) = if m = n then 1 else 0 := by
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [counit_apply]
  let F : (Fin 1 → ℤ) → ℂ := fun x => (projectorTrace (typeA 1) k x : ℂ) *
    (((Real.sin (((m : ℝ) + 1) * (Real.pi * ((x 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
      Real.sin (Real.pi * ((x 0 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ) *
    ((Real.sin (((n : ℝ) + 1) * (Real.pi * ((x 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
      Real.sin (Real.pi * ((x 0 : ℝ) + 1) / ((k : ℝ) + 2)) : ℝ) : ℂ))
  have hterm : ∀ σ : {σ // σ ∈ levelWeights (typeA 1) k},
      (projectorTrace (typeA 1) k σ : ℂ) * (classTypeA1 k m * classTypeA1 k n) σ = F σ.1 :=
    fun σ => rfl
  rw [sum_congr rfl fun σ _ => hterm σ, sum_alg_typeA1 k F]
  have hval : ∀ j ∈ range (k + 1), F (fun _ => (j : ℤ)) =
        ((2 / ((k : ℝ) + 2) *
          (Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) *
            Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) : ℝ) :
          ℂ) := by
    intro j hj
    have hj' : j ≤ k := by have := mem_range.1 hj; omega
    have hs : Real.sin (Real.pi * ((j : ℝ) + 1) / ((k : ℝ) + 2)) ≠ 0 := by
      have := sin_pi_mul_div_pos (j + 1) (k + 2) (by omega) (by omega)
      push_cast at this
      exact this.ne'
    simp only [F]
    rw [projectorTrace_typeA1, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have e1 : Real.pi * ((m + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
        ((m : ℝ) + 1) * (Real.pi * ((j : ℝ) + 1) / ((k : ℝ) + 2)) := by
      push_cast
      ring
    have e2 : Real.pi * ((n + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
        ((n : ℝ) + 1) * (Real.pi * ((j : ℝ) + 1) / ((k : ℝ) + 2)) := by
      push_cast
      ring
    rw [e1, e2, Int.cast_natCast]
    field_simp
  rw [sum_congr rfl hval, ← Complex.ofReal_sum, ← mul_sum]
  have hsum := sum_sin_mul_sin_pi_div (k + 2) (m + 1) (n + 1) (by omega) (by omega) (by omega)
    (by omega)
  rw [sum_range_succ'] at hsum
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, add_zero] at hsum
  rw [hsum]
  by_cases hmn : m = n
  · rw [if_pos hmn, if_pos (by omega)]
    have h1 : 2 / ((k : ℝ) + 2) * (((k + 2 : ℕ) : ℝ) / 2) = 1 := by
      push_cast
      field_simp
    rw [h1, Complex.ofReal_one]
  · rw [if_neg hmn, if_neg (by omega)]
    simp

/-- The Frobenius trace of the class of a representation is the multiplicity of the vacuum: `1`
for the trivial representation and `0` for the others. -/
theorem counit_classTypeA1 (k n : ℕ) (hn : n ≤ k) :
    Coalgebra.counit (R := ℂ) (classTypeA1 k n) = if n = 0 then 1 else 0 := by
  have h := counit_classTypeA1_mul k 0 n (Nat.zero_le k) hn
  rw [classTypeA1_zero, one_mul] at h
  rw [h]
  by_cases h0 : n = 0
  · rw [if_pos h0, if_pos h0.symm]
  · rw [if_neg h0, if_neg (Ne.symm h0)]

/-- The classes of the representations of highest weight at most `k` are linearly independent in
the Verlinde algebra of `sl₂` at level `k`; their number `k + 1` is its dimension, so they form a
basis. -/
theorem linearIndependent_classTypeA1 (k : ℕ) :
    LinearIndependent ℂ fun n : Fin (k + 1) => classTypeA1 k n := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h1 := congrArg (fun f => Coalgebra.counit (R := ℂ) (classTypeA1 k i * f)) hg
  simp only [mul_zero, map_zero, mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul] at h1
  rw [sum_eq_single i] at h1
  · rw [counit_classTypeA1_mul k i i (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 i.2), if_pos rfl,
      mul_one] at h1
    exact h1
  · intro j _ hji
    rw [counit_classTypeA1_mul k i j (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 j.2),
      if_neg fun h => hji (Fin.ext h.symm), mul_zero]
  · intro h
    exact absurd hi h

/-- The handle element of the Verlinde algebra of `sl₂` at level `k` is the sum of the squares of
the classes of the representations of highest weight at most `k`. -/
theorem handleElement_typeA1 (k : ℕ) :
    FrobeniusAlgebra.handleElement ℂ (complexification (typeA 1) k) =
      ∑ n ∈ range (k + 1), classTypeA1 k n * classTypeA1 k n := by
  funext σ
  obtain ⟨h0, hk⟩ := (mem_levelWeights_typeA1 k σ.1).1 σ.2
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h0
  have hjk : j ≤ k := by
    rw [hj] at hk
    exact_mod_cast hk
  have hσ : σ.1 = fun _ => (j : ℤ) := by
    funext i
    rw [Fin.eq_zero i, hj]
  have hs := (sin_angle_pos_typeA1 k σ).ne'
  rw [handleElement_apply]
  have htr : (projectorTrace (typeA 1) k σ.1 : ℂ) =
      ((2 / ((k : ℝ) + 2) * Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 : ℝ) :
        ℂ) := by
    rw [hσ, projectorTrace_typeA1]
  rw [htr]
  have hsum : (∑ n ∈ range (k + 1), classTypeA1 k n * classTypeA1 k n) σ =
      ((∑ n ∈ range (k + 1),
        (Real.sin (((n : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
          Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine (Finset.sum_apply σ _ _).trans (sum_congr rfl fun n _ => ?_)
    rw [sq, Complex.ofReal_mul]
    rfl
  rw [hsum, ← Complex.ofReal_inv]
  congr 1
  have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have horth := sum_sin_mul_sin_pi_div (k + 2) (j + 1) (j + 1) (by omega) (by omega) (by omega)
    (by omega)
  rw [if_pos rfl, sum_range_succ'] at horth
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, add_zero] at horth
  have hterm : ∀ n ∈ range (k + 1),
      (Real.sin (((n : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) /
        Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2))) ^ 2 =
      (Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) *
        Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ))) /
        Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 := by
    intro n _
    have e : Real.pi * ((j + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
        ((n : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 2)) := by
      rw [hσ]
      push_cast
      ring
    rw [e, div_pow, sq]
  rw [sum_congr rfl hterm, ← sum_div, horth]
  push_cast
  field_simp

/-! ### The Verlinde ring of `sl₂` -/

/-- For `sl₂` the value of the character `e^μ` at the point `t_σ` of the torus is
`exp (i μ x)` with `x = (σ + 1) π / (k + 2)`. -/
theorem torusCharacter_typeA1 (k : ℕ) (μ σ : Fin 1 → ℤ) :
    torusCharacter (typeA 1) k μ σ = Complex.exp ((μ 0 : ℂ) *
      ((Real.pi * ((σ 0 : ℝ) + 1) / ((k : ℝ) + 2) : ℝ) * Complex.I)) := by
  have hk : ((k : ℂ) + 2) ≠ 0 := by
    have h : ((k : ℝ) + 2) ≠ 0 := by positivity
    exact_mod_cast h
  rw [torusCharacter, TypeA1.scaledWeightForm_eq, TypeA1.index_eq, TypeA1.rootNorm_highestRoot,
    TypeA1.dualCoxeterNumber_eq]
  congr 1
  simp only [Pi.add_apply, rho]
  push_cast
  field_simp

/-- For `sl₂` the class of the representation of highest weight `n` is the function
`σ ↦ sin ((n + 1) x) / sin x` with `x = (σ + 1) π / (k + 2)`. -/
theorem simpleClass_typeA1 (k n : ℕ) :
    simpleClass (typeA 1) k (fun _ => (n : ℤ)) = classTypeA1 k n := by
  funext σ
  change (((typeA 1).weylCharacter fun _ => (n : ℤ)).coeff.sum fun μ m =>
    (m : ℂ) * torusCharacter (typeA 1) k μ σ) = _
  rw [TypeA1.sum_coeff_weylCharacter]
  refine (sum_congr rfl fun j _ => ?_).trans
    (sum_exp_eq_sin_div_sin _ (sin_angle_pos_typeA1 k σ).ne' n)
  have e : (((fun _ : Fin 1 => (n : ℤ) - 2 * (j : ℤ)) 0 : ℤ) : ℂ) = (n : ℂ) - 2 * j := by
    push_cast
    rfl
  rw [torusCharacter_typeA1, e]

/-- The classes `V_0, …, V_k` belong to the Verlinde ring of `sl₂` at level `k`. -/
theorem classTypeA1_mem_ring (k n : ℕ) (hn : n ≤ k) : classTypeA1 k n ∈ ring (typeA 1) k := by
  rw [← simpleClass_typeA1]
  exact simpleClass_mem_ring _ _
    ((mem_levelWeights_typeA1 k _).2 ⟨by positivity, by exact_mod_cast hn⟩)

/-- The Verlinde ring of `sl₂` at level `k` is the set of the combinations of the classes
`V_0, …, V_k` with integer coefficients. -/
theorem mem_ring_typeA1_iff (k : ℕ) (f : complexification (typeA 1) k) :
    f ∈ ring (typeA 1) k ↔ ∃ c : Fin (k + 1) → ℤ, ∑ n, c n • classTypeA1 k n = f := by
  rw [← Submodule.mem_span_range_iff_exists_fun ℤ]
  set S := Submodule.span ℤ (Set.range fun n : Fin (k + 1) => classTypeA1 k n) with hS
  have hV : ∀ n, n ≤ k → classTypeA1 k n ∈ S := fun n hn =>
    Submodule.subset_span ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩
  have hV' : ∀ n, n ≤ k + 1 → classTypeA1 k n ∈ S := by
    intro n hn
    rcases Nat.lt_or_ge n (k + 1) with h | h
    · exact hV n (Nat.lt_succ_iff.1 h)
    · rw [le_antisymm hn h, classTypeA1_succ_level]
      exact S.zero_mem
  -- the product with `V_1` preserves the span
  have h1 : 1 ≤ k → ∀ f ∈ S, classTypeA1 k 1 * f ∈ S := by
    intro hk f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨n, rfl⟩
      change classTypeA1 k 1 * classTypeA1 k n ∈ S
      rcases Nat.eq_zero_or_pos (n : ℕ) with h0 | h0
      · rw [h0, classTypeA1_zero, mul_one]
        exact hV 1 hk
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        have hn := n.2
        rw [hm, classTypeA1_one_mul]
        exact S.add_mem (hV m (by omega)) (hV' (m + 2) (by omega))
    · rw [mul_zero]
      exact S.zero_mem
    · intro a b _ _ ha hb
      rw [mul_add]
      exact S.add_mem ha hb
    · intro c a _ ha
      rw [mul_smul_comm]
      exact S.smul_mem c ha
  -- so does the product with every `V_n`, by the fusion rule `V_{n + 2} = V_1 V_{n + 1} - V_n`
  have hmul : ∀ n, (n ≤ k → ∀ f ∈ S, classTypeA1 k n * f ∈ S) ∧
      (n + 1 ≤ k → ∀ f ∈ S, classTypeA1 k (n + 1) * f ∈ S) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ f hf => ?_, fun hk f hf => h1 hk f hf⟩
      rw [classTypeA1_zero, one_mul]
      exact hf
    | succ n ih =>
      refine ⟨ih.2, fun hk f hf => ?_⟩
      have e : classTypeA1 k (n + 2) =
          classTypeA1 k 1 * classTypeA1 k (n + 1) - classTypeA1 k n := by
        rw [classTypeA1_one_mul, add_sub_cancel_left]
      rw [e, sub_mul, mul_assoc]
      exact S.sub_mem (h1 (by omega) _ (ih.2 (by omega) f hf)) (ih.1 (by omega) f hf)
  have hSmul : ∀ a ∈ S, ∀ f ∈ S, a * f ∈ S := by
    intro a ha f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨n, rfl⟩
      exact (hmul n).1 (Nat.lt_succ_iff.1 n.2) f hf
    · rw [zero_mul]
      exact S.zero_mem
    · intro a b _ _ ha hb
      rw [add_mul]
      exact S.add_mem ha hb
    · intro c a _ ha
      rw [smul_mul_assoc]
      exact S.smul_mem c ha
  constructor
  · intro hf
    refine Subring.closure_induction (p := fun f _ => f ∈ S) ?_ S.zero_mem ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h0, hk⟩ := (mem_levelWeights_typeA1 k x).1 hx
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
      have hx' : x = fun _ => (n : ℤ) := by
        funext i
        rw [Fin.eq_zero i, hn]
      rw [hx', simpleClass_typeA1]
      exact hV n (by rw [hn] at hk; exact_mod_cast hk)
    · rw [← classTypeA1_zero k]
      exact hV 0 (Nat.zero_le k)
    · exact fun a b _ _ ha hb => S.add_mem ha hb
    · exact fun a _ ha => S.neg_mem ha
    · exact fun a b _ _ ha hb => hSmul a ha b hb
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨n, rfl⟩
      exact classTypeA1_mem_ring k n (Nat.lt_succ_iff.1 n.2)
    · exact zero_mem _
    · exact fun a b _ _ ha hb => add_mem ha hb
    · exact fun c a _ ha => zsmul_mem ha c

/-- At level `0` the Verlinde ring of `sl₂` is the ring of integers: its elements are the
integer multiples of the unit. -/
theorem mem_ring_typeA1_level_zero (f : complexification (typeA 1) 0) :
    f ∈ ring (typeA 1) 0 ↔ ∃ z : ℤ, z • (1 : complexification (typeA 1) 0) = f := by
  rw [mem_ring_typeA1_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero, classTypeA1_zero]
  · rintro ⟨z, rfl⟩
    refine ⟨fun _ => z, ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero, classTypeA1_zero]

/-- The Frobenius trace of a combination of the classes with integer coefficients is the
coefficient of the class of the vacuum. -/
theorem counit_sum_zsmul_classTypeA1 (k : ℕ) (c : Fin (k + 1) → ℤ) :
    Coalgebra.counit (R := ℂ) (∑ n, c n • classTypeA1 k n) = c 0 := by
  rw [map_sum, sum_eq_single 0]
  · rw [map_zsmul, Fin.val_zero, counit_classTypeA1 k 0 (Nat.zero_le k), if_pos rfl,
      zsmul_eq_mul, mul_one]
  · intro n _ hn
    rw [map_zsmul, counit_classTypeA1 k n (Nat.lt_succ_iff.1 n.2),
      if_neg (Fin.val_ne_zero_iff.2 hn), smul_zero]
  · intro h
    exact absurd (mem_univ 0) h

/-- The Frobenius trace of an element of the Verlinde ring of `sl₂` is an integer. -/
theorem counit_mem_ring_typeA1 (k : ℕ) (f : complexification (typeA 1) k)
    (hf : f ∈ ring (typeA 1) k) :
    ∃ z : ℤ, Coalgebra.counit (R := ℂ) f = z := by
  obtain ⟨c, rfl⟩ := (mem_ring_typeA1_iff k f).1 hf
  exact ⟨c 0, counit_sum_zsmul_classTypeA1 k c⟩

/-- The Euler class of the complexified Verlinde ring of `sl₂` lies in the Verlinde ring: it is
the sum of the squares of the classes `V_0, …, V_k`. -/
theorem handleElement_mem_ring_typeA1 (k : ℕ) :
    FrobeniusAlgebra.handleElement ℂ (complexification (typeA 1) k) ∈ ring (typeA 1) k := by
  rw [handleElement_typeA1]
  refine sum_mem fun n hn => ?_
  have hn' : n ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hn)
  exact mul_mem (classTypeA1_mem_ring k n hn') (classTypeA1_mem_ring k n hn')

/-- The Verlinde numbers of `sl₂` are positive integers: the Euler class lies in the Verlinde
ring, on which the Frobenius trace has integer values. -/
theorem number_typeA1_eq_natCast (k g : ℕ) : ∃ n : ℕ, 0 < n ∧ number (typeA 1) k g = n := by
  obtain ⟨z, hz⟩ := counit_mem_ring_typeA1 k _ (pow_mem (handleElement_mem_ring_typeA1 k) g)
  obtain ⟨r, hr, hnum⟩ := number_pos (typeA 1) k ⟨0, zero_mem_levelWeights_typeA1 k⟩ g
  have hzr : ((z : ℝ) : ℂ) = (r : ℂ) := by
    rw [← hnum]
    push_cast
    exact hz.symm
  have hzr' : (z : ℝ) = r := Complex.ofReal_injective hzr
  have hzpos : 0 < z := by
    have : (0 : ℝ) < (z : ℝ) := hzr' ▸ hr
    exact_mod_cast this
  refine ⟨z.toNat, by omega, ?_⟩
  have hcast : ((z.toNat : ℕ) : ℂ) = (z : ℂ) := by
    have h : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hzpos.le
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h
  rw [hcast]
  exact hz

/-- Half the unit is not in the Verlinde ring of `sl₂`: its Frobenius trace is `1 / 2`. -/
theorem half_smul_one_notMem_ring_typeA1 (k : ℕ) :
    (1 / 2 : ℂ) • (1 : complexification (typeA 1) k) ∉ ring (typeA 1) k := by
  intro h
  obtain ⟨z, hz⟩ := counit_mem_ring_typeA1 k _ h
  rw [map_smul, counit_one_typeA1, smul_eq_mul, mul_one] at hz
  have h2 : (2 : ℂ) * z = 1 := by
    rw [← hz]
    norm_num
  have h3 : 2 * z = 1 := by exact_mod_cast h2
  omega

/-- At level `1` the class of the representation of dimension two of `sl₂` has the value `1` at
the weight `0` and the value `-1` at the weight `1`. -/
theorem simpleClass_typeA1_level_one (σ : {σ // σ ∈ levelWeights (typeA 1) 1}) :
    simpleClass (typeA 1) 1 (fun _ => 1) σ = if σ.1 0 = 0 then 1 else -1 := by
  have h := congrFun (simpleClass_typeA1 1 1) σ
  rw [Nat.cast_one] at h
  rw [h]
  obtain ⟨h0, h1⟩ := (mem_levelWeights_typeA1 1 σ.1).1 σ.2
  have hs := (sin_angle_pos_typeA1 1 σ).ne'
  change ((Real.sin ((((1 : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2))) /
    Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2)) : ℝ) : ℂ) = _
  have e : (((1 : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2)) =
      2 * (Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2)) := by
    push_cast
    ring
  rw [e, Real.sin_two_mul, mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hs]
  have h01 : σ.1 0 = 0 ∨ σ.1 0 = 1 := by
    push_cast at h1
    omega
  rcases h01 with h | h
  · have e1 : Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi / 3 := by
      rw [h]
      push_cast
      ring
    rw [if_pos h, e1, Real.cos_pi_div_three]
    push_cast
    norm_num
  · have e1 : Real.pi * ((σ.1 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) + 2) = Real.pi - Real.pi / 3 := by
      rw [h]
      push_cast
      ring
    rw [if_neg (by omega), e1, Real.cos_pi_sub, Real.cos_pi_div_three]
    push_cast
    norm_num

/-- At level `2` the class of the representation of dimension two of `sl₂` has the value `√2` at
the weight `0`, the quantum dimension `[2]` at `q = e^(π i / 4)`. -/
theorem simpleClass_typeA1_level_two (σ : {σ // σ ∈ levelWeights (typeA 1) 2})
    (hσ : σ.1 0 = 0) :
    simpleClass (typeA 1) 2 (fun _ => 1) σ = ((Real.sqrt 2 : ℝ) : ℂ) := by
  have h := congrFun (simpleClass_typeA1 2 1) σ
  rw [Nat.cast_one] at h
  rw [h]
  change ((Real.sin ((((1 : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2))) /
    Real.sin (Real.pi * ((σ.1 0 : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2)) : ℝ) : ℂ) = _
  have e1 : (((1 : ℕ) : ℝ) + 1) * (Real.pi * ((σ.1 0 : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2)) =
      Real.pi / 2 := by
    rw [hσ]
    push_cast
    ring
  have e2 : Real.pi * ((σ.1 0 : ℝ) + 1) / (((2 : ℕ) : ℝ) + 2) = Real.pi / 4 := by
    rw [hσ]
    push_cast
    ring
  rw [e1, e2, Real.sin_pi_div_two, Real.sin_pi_div_four]
  congr 1
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linarith

/-- At level `1` the Verlinde ring of `sl₂` is the set of the functions `(a + b, a - b)` on the
two weights, for integers `a` and `b`: two integer values of the same parity. -/
theorem mem_ring_typeA1_level_one (f : CommFrobAlgCat.ofTraces
      fun σ : {σ // σ ∈ levelWeights (typeA 1) 1} => (projectorTrace (typeA 1) 1 σ : ℂ)) :
    f ∈ ring (typeA 1) 1 ↔
      ∃ a b : ℤ, ∀ σ, f σ = (a : ℂ) + b * (if σ.1 0 = 0 then 1 else -1) := by
  have hV : classTypeA1 1 1 = simpleClass (typeA 1) 1 (fun _ => 1) := by
    rw [← simpleClass_typeA1, Nat.cast_one]
  have key : ∀ (c : Fin 2 → ℤ) σ, (∑ n, c n • classTypeA1 1 n) σ =
      (c 0 : ℂ) + c 1 * (if σ.1 0 = 0 then 1 else -1) := by
    intro c σ
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, classTypeA1_zero, hV,
      ← simpleClass_typeA1_level_one σ]
    change (c 0 • (1 : ℂ)) + c 1 • simpleClass (typeA 1) 1 (fun _ => 1) σ = _
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
  rw [mem_ring_typeA1_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, key c⟩
  · rintro ⟨a, b, h⟩
    refine ⟨![a, b], ?_⟩
    funext σ
    rw [key, h]
    rfl

/-- The Verlinde ring of `sl₂` at level `k` is generated, as a ring, by the class `V_1` of the
representation of dimension two: by the fusion rule `V_{n + 2} = V_1 V_{n + 1} - V_n` every class
is a polynomial in `V_1` with integer coefficients. -/
theorem ring_typeA1_eq_closure (k : ℕ) :
    ring (typeA 1) k = Subring.closure {classTypeA1 k 1} := by
  apply le_antisymm
  · have key : ∀ n, classTypeA1 k n ∈ Subring.closure {classTypeA1 k 1} ∧
        classTypeA1 k (n + 1) ∈ Subring.closure {classTypeA1 k 1} := by
      intro n
      induction n with
      | zero =>
        refine ⟨?_, Subring.subset_closure rfl⟩
        rw [classTypeA1_zero]
        exact one_mem _
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have h : classTypeA1 k (n + 2) =
            classTypeA1 k 1 * classTypeA1 k (n + 1) - classTypeA1 k n := by
          rw [classTypeA1_one_mul, add_sub_cancel_left]
        rw [h]
        exact sub_mem (mul_mem (Subring.subset_closure rfl) ih.2) ih.1
    refine (Subring.closure_le (t := Subring.closure {classTypeA1 k 1})).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h0, -⟩ := (mem_levelWeights_typeA1 k x).1 (Finset.mem_coe.1 hx)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    have hx' : x = fun _ => (n : ℤ) := by
      funext i
      rw [Fin.eq_zero i, hn]
    rw [hx', simpleClass_typeA1]
    exact (key n).1
  · refine (Subring.closure_le (t := ring (typeA 1) k)).2 ?_
    rintro _ rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [classTypeA1_succ_level 0]
      exact zero_mem _
    · exact classTypeA1_mem_ring k 1 hk

/-- The Verlinde ring of `sl₂` at level `k` is a free abelian group of rank `k + 1`, the number
of the weights of level at most `k`: the classes `V_0, …, V_k` are a basis over `ℤ`. -/
theorem finrank_ring_typeA1 (k : ℕ) :
    Module.Free ℤ (ring (typeA 1) k) ∧ Module.finrank ℤ (ring (typeA 1) k) = k + 1 := by
  let v : Fin (k + 1) → ring (typeA 1) k := fun n =>
    ⟨classTypeA1 k n, classTypeA1_mem_ring k n (Nat.lt_succ_iff.1 n.2)⟩
  have hli : LinearIndependent ℤ v := by
    have h1 : LinearIndependent ℤ fun n : Fin (k + 1) => classTypeA1 k n :=
      (linearIndependent_classTypeA1 k).restrict_scalars (R := ℤ) fun a b h => by
        simpa using h
    exact LinearIndependent.of_comp (ring (typeA 1) k).subtype.toAddMonoidHom.toIntLinearMap h1
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨f, hf⟩ -
    obtain ⟨c, rfl⟩ := (mem_ring_typeA1_iff k f).1 hf
    have h : (⟨∑ n, c n • classTypeA1 k n, hf⟩ : ring (typeA 1) k) = ∑ n, c n • v n := by
      apply Subtype.ext
      simp [v]
    rw [h]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  exact ⟨Module.Free.of_basis (Module.Basis.mk hli hsp),
    by rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]⟩

/-- The Verlinde ring of `sl₂` spans its complexification over `ℂ`: with the rank `k + 1` over
`ℤ`, the semisimple algebra of all complex functions on the weights is the Verlinde ring with
complex coefficients. -/
theorem span_ring_typeA1 (k : ℕ) :
    Submodule.span ℂ (ring (typeA 1) k : Set (complexification (typeA 1) k)) = ⊤ := by
  have : FiniteDimensional ℂ (complexification (typeA 1) k) :=
    Module.finite_of_finrank_pos (by rw [finrank_algebra_typeA1]; omega)
  have h := (linearIndependent_classTypeA1 k).span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, finrank_algebra_typeA1])
  refine top_le_iff.1 (h ▸ Submodule.span_mono ?_)
  rintro _ ⟨n, rfl⟩
  exact classTypeA1_mem_ring k n (Nat.lt_succ_iff.1 n.2)

/-- The projectors of the complexification are not in the Verlinde ring of `sl₂` at a level
`k ≥ 1`: the Frobenius trace of the projector `P_σ` is the projector trace `θ_σ`, which lies
strictly between `0` and `1`, because the `k + 1 ≥ 2` projector traces are positive and sum to
`1`; the trace of an element of the ring is an integer. -/
theorem idempotent_notMem_ring_typeA1 (k : ℕ) (hk : 1 ≤ k)
    (σ : {σ // σ ∈ levelWeights (typeA 1) k}) (P : complexification (typeA 1) k)
    (hP : ∀ τ, P τ = if τ = σ then 1 else 0) : P ∉ ring (typeA 1) k := by
  intro h
  obtain ⟨z, hz⟩ := counit_mem_ring_typeA1 k P h
  rw [counit_idempotent _ _ σ P hP] at hz
  have hz' : projectorTrace (typeA 1) k σ = (z : ℝ) := by exact_mod_cast hz
  have hpos : ∀ τ ∈ levelWeights (typeA 1) k, 0 < projectorTrace (typeA 1) k τ := by
    intro τ hτ
    obtain ⟨h0, hk'⟩ := (mem_levelWeights_typeA1 k τ).1 hτ
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    have hτ' : τ = fun _ => (n : ℤ) := by
      funext i
      rw [Fin.eq_zero i, hn]
    rw [hτ']
    exact projectorTrace_typeA1_pos k n (by rw [hn] at hk'; exact_mod_cast hk')
  obtain ⟨τ, hτ, hne⟩ : ∃ τ ∈ levelWeights (typeA 1) k, τ ≠ σ.1 :=
    Finset.exists_mem_ne (by rw [card_levelWeights_typeA1]; omega) σ.1
  have hlt : projectorTrace (typeA 1) k σ.1 < 1 := by
    rw [← sum_projectorTrace_typeA1 k]
    exact Finset.single_lt_sum hne σ.2 hτ (hpos τ hτ) fun i hi _ => (hpos i hi).le
  have h0 := hpos σ.1 σ.2
  rw [hz'] at hlt h0
  have h1 : z < 1 := by exact_mod_cast hlt
  have h2 : 0 < z := by exact_mod_cast h0
  omega

/-- The even part of the Verlinde ring of `sl₂` at level `k`: the combinations with integer
coefficients of the classes `V_j` with `j ≤ k` even contain the unit, lie in the Verlinde ring
and are closed under the product, by the truncated Clebsch–Gordan rule.  They form the subring
spanned by the `V_j` with `j` even; at level `3` it has the basis `1`, `X = V_2`, with the
Yang–Lee rule `X X = X + 1`. -/
theorem classTypeA1_even_span (k : ℕ) :
    (1 : complexification (typeA 1) k) ∈
        Submodule.span ℤ {f | ∃ j, j ≤ k ∧ Even j ∧ classTypeA1 k j = f} ∧
      (∀ f ∈ Submodule.span ℤ {f | ∃ j, j ≤ k ∧ Even j ∧ classTypeA1 k j = f},
        f ∈ ring (typeA 1) k) ∧
      ∀ f ∈ Submodule.span ℤ {f | ∃ j, j ≤ k ∧ Even j ∧ classTypeA1 k j = f},
        ∀ g ∈ Submodule.span ℤ {f | ∃ j, j ≤ k ∧ Even j ∧ classTypeA1 k j = f},
          f * g ∈ Submodule.span ℤ {f | ∃ j, j ≤ k ∧ Even j ∧ classTypeA1 k j = f} := by
  set E := Submodule.span ℤ {f | ∃ j, j ≤ k ∧ Even j ∧ classTypeA1 k j = f} with hE
  have hgen : ∀ j, j ≤ k → Even j → classTypeA1 k j ∈ E := fun j hj he =>
    Submodule.subset_span ⟨j, hj, he, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← classTypeA1_zero k]
    exact hgen 0 (Nat.zero_le k) Even.zero
  · intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨j, hj, -, rfl⟩
      exact classTypeA1_mem_ring k j hj
    · exact zero_mem _
    · exact fun a b _ _ ha hb => add_mem ha hb
    · exact fun c a _ ha => zsmul_mem ha c
  · intro f hf g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, hi, hie, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨j, hj, hje, rfl⟩
        rw [classTypeA1_mul_truncated k i j hi hj]
        refine E.sum_mem fun l hl => ?_
        obtain ⟨hl1, hl2⟩ := mem_Icc.1 hl
        have hl3 : l ≤ i := hl2.trans (min_le_left i j)
        have hl4 : l ≤ j := hl2.trans (min_le_right i j)
        refine hgen _ (by omega) ?_
        obtain ⟨a, ha⟩ := hie
        obtain ⟨b, hb⟩ := hje
        exact ⟨a + b - l, by omega⟩
      · rw [mul_zero]
        exact E.zero_mem
      · intro a b _ _ ha hb
        rw [mul_add]
        exact E.add_mem ha hb
      · intro c a _ ha
        rw [mul_smul_comm]
        exact E.smul_mem c ha
    · rw [zero_mul]
      exact E.zero_mem
    · intro a b _ _ ha hb
      rw [add_mul]
      exact E.add_mem ha hb
    · intro c a _ ha
      rw [smul_mul_assoc]
      exact E.smul_mem c ha

/-! ### A datum with roots of two lengths: `so₅`

The Cartan datum `typeB2` has a short and a long simple root, so that the index of the coroot
lattice in the weight lattice, `4`, is not the determinant `2` of the Cartan matrix, and the
pairing with a root is not the pairing with its coroot.  At level `1` there are three weights,
with projector traces `1 / 4`, `1 / 2`, `1 / 4`: the squares of the first row
`(1 / 2, 1 / √2, 1 / 2)` of the `S`-matrix of the Ising fusion rules.  The form on the weights
is not symmetric in the symmetrizers either: the fundamental weight of the short root has square
length `1 / 2`, that of the long root `1`, and the classes of the spin and of the vector
representation, computed with this form, obey the Ising fusion rules. -/

/-- For `so₅`, the Cartan datum `typeB2`, the weights of level at most `k` are the pairs of
nonnegative integers with sum at most `k`. -/
theorem mem_levelWeights_typeB2 (k : ℕ) (x : Fin 2 → ℤ) :
    x ∈ levelWeights typeB2 k ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ k := by
  rw [levelWeights, CartanDatum.levelWeights_eq_alcoveLong,
    dif_pos (TypeB2.alcoveLong_finite _), Set.Finite.mem_toFinset,
    TypeB2.mem_alcoveLong, typeB2_dualCoxeterNumber]
  push_cast
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, h1, by omega⟩

/-- At level `1` the weights of `so₅` are `0` and the two fundamental weights. -/
theorem levelWeights_typeB2_one : levelWeights typeB2 1 = {![0, 0], ![1, 0], ![0, 1]} := by
  ext x
  rw [mem_levelWeights_typeB2]
  simp only [mem_insert, mem_singleton, Nat.cast_one]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h : x 0 = 0 ∧ x 1 = 0 ∨ x 0 = 1 ∧ x 1 = 0 ∨ x 0 = 0 ∧ x 1 = 1 := by omega
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left
      funext j
      fin_cases j <;> simp [a, b]
    · right; left
      funext j
      fin_cases j <;> simp [a, b]
    · right; right
      funext j
      fin_cases j <;> simp [a, b]
  · rintro (rfl | rfl | rfl) <;> simp

/-- For `so₅` at level `k` the projector trace at the weight `(a, b)` is the product of the four
squares `(2 sin (π (β, σ + ρ) / (k + 3)))²`, one for each positive root `β`, divided by
`4 (k + 3)²`: here `4 = |P / Q^∨|` is the determinant `2` of the Cartan matrix times the ratio
`2` of the square lengths of the long and the short roots. -/
theorem projectorTrace_typeB2 (k : ℕ) (a b : ℤ) :
    projectorTrace typeB2 k ![a, b] =
      (2 * Real.sin (Real.pi * ((a : ℝ) + b + 2) / ((k : ℝ) + 3))) ^ 2 *
        (2 * Real.sin (Real.pi * ((a : ℝ) + 2 * b + 3) / (2 * ((k : ℝ) + 3)))) ^ 2 *
        (2 * Real.sin (Real.pi * ((b : ℝ) + 1) / ((k : ℝ) + 3))) ^ 2 *
        (2 * Real.sin (Real.pi * ((a : ℝ) + 1) / (2 * ((k : ℝ) + 3)))) ^ 2 /
      (4 * ((k : ℝ) + 3) ^ 2) := by
  have hk : ((k : ℝ) + 3) ≠ 0 := by positivity
  rw [projectorTrace, TypeB2.finprod_mem_positiveRoots, TypeB2.rootNorm_highestRoot,
    typeB2_dualCoxeterNumber, TypeB2.det_cartan]
  simp only [TypeB2.form_eq, Pi.add_apply, rho, Fintype.card_fin, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd0 : typeB2.d 0 = 1 := rfl
  have hd1 : typeB2.d 1 = 2 := rfl
  rw [hd0, hd1]
  have h1 : Real.pi * (2 * (((2 * (a + 1) + 2 * (1 * (b + 1)) : ℤ)) : ℝ)) /
      (((4 : ℤ) : ℝ) * ((k : ℝ) + ((3 : ℕ) : ℝ))) =
      Real.pi * ((a : ℝ) + b + 2) / ((k : ℝ) + 3) := by
    push_cast
    field_simp
    ring
  have h2 : Real.pi * (2 * (((1 * (a + 1) + 2 * (1 * (b + 1)) : ℤ)) : ℝ)) /
      (((4 : ℤ) : ℝ) * ((k : ℝ) + ((3 : ℕ) : ℝ))) =
      Real.pi * ((a : ℝ) + 2 * b + 3) / (2 * ((k : ℝ) + 3)) := by
    push_cast
    field_simp
    ring
  have h3 : Real.pi * (2 * (((0 * (a + 1) + 2 * (1 * (b + 1)) : ℤ)) : ℝ)) /
      (((4 : ℤ) : ℝ) * ((k : ℝ) + ((3 : ℕ) : ℝ))) =
      Real.pi * ((b : ℝ) + 1) / ((k : ℝ) + 3) := by
    push_cast
    field_simp
    ring
  have h4 : Real.pi * (2 * (((1 * (a + 1) + 2 * (0 * (b + 1)) : ℤ)) : ℝ)) /
      (((4 : ℤ) : ℝ) * ((k : ℝ) + ((3 : ℕ) : ℝ))) =
      Real.pi * ((a : ℝ) + 1) / (2 * ((k : ℝ) + 3)) := by
    push_cast
    field_simp
    ring
  rw [h1, h2, h3, h4]
  push_cast
  field_simp
  ring

/-- For `so₅` at level `1` the projector trace at the weight `0` is `1 / 4`, the square of
`S_{00} = 1 / 2`. -/
theorem projectorTrace_typeB2_one_zero : projectorTrace typeB2 1 ![0, 0] = 1 / 4 := by
  rw [projectorTrace_typeB2]
  have e1 : Real.pi * (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 3) =
      Real.pi / 2 := by push_cast; ring
  have e2 : Real.pi * (((0 : ℤ) : ℝ) + 2 * ((0 : ℤ) : ℝ) + 3) / (2 * (((1 : ℕ) : ℝ) + 3)) =
      Real.pi / 2 - Real.pi / 8 := by push_cast; ring
  have e3 : Real.pi * (((0 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 4 := by
    push_cast; ring
  have e4 : Real.pi * (((0 : ℤ) : ℝ) + 1) / (2 * (((1 : ℕ) : ℝ) + 3)) = Real.pi / 8 := by
    push_cast; ring
  rw [e1, e2, e3, e4, Real.sin_pi_div_two, Real.sin_pi_div_two_sub,
    TypeB2.two_mul_sin_pi_div_four_sq]
  have h := TypeB2.sin_sq_mul_cos_sq_pi_div_eight
  push_cast
  nlinarith [h]

/-- For `so₅` at level `1` the projector trace at the fundamental weight of the short simple
root, the highest weight of the spin representation, is `1 / 2`, the square of `1 / √2`. -/
theorem projectorTrace_typeB2_one_spin : projectorTrace typeB2 1 ![1, 0] = 1 / 2 := by
  rw [projectorTrace_typeB2]
  have e1 : Real.pi * (((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 3) =
      Real.pi - Real.pi / 4 := by push_cast; ring
  have e2 : Real.pi * (((1 : ℤ) : ℝ) + 2 * ((0 : ℤ) : ℝ) + 3) / (2 * (((1 : ℕ) : ℝ) + 3)) =
      Real.pi / 2 := by push_cast; ring
  have e3 : Real.pi * (((0 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 4 := by
    push_cast; ring
  have e4 : Real.pi * (((1 : ℤ) : ℝ) + 1) / (2 * (((1 : ℕ) : ℝ) + 3)) = Real.pi / 4 := by
    push_cast; ring
  rw [e1, e2, e3, e4, Real.sin_pi_div_two, Real.sin_pi_sub, TypeB2.two_mul_sin_pi_div_four_sq]
  norm_num

/-- For `so₅` at level `1` the projector trace at the fundamental weight of the long simple
root, the highest weight of the vector representation, is `1 / 4`. -/
theorem projectorTrace_typeB2_one_vector : projectorTrace typeB2 1 ![0, 1] = 1 / 4 := by
  rw [projectorTrace_typeB2]
  have e1 : Real.pi * (((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 3) =
      Real.pi - Real.pi / 4 := by push_cast; ring
  have e2 : Real.pi * (((0 : ℤ) : ℝ) + 2 * ((1 : ℤ) : ℝ) + 3) / (2 * (((1 : ℕ) : ℝ) + 3)) =
      Real.pi / 8 + Real.pi / 2 := by push_cast; ring
  have e3 : Real.pi * (((1 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 2 := by
    push_cast; ring
  have e4 : Real.pi * (((0 : ℤ) : ℝ) + 1) / (2 * (((1 : ℕ) : ℝ) + 3)) = Real.pi / 8 := by
    push_cast; ring
  rw [e1, e2, e3, e4, Real.sin_pi_div_two, Real.sin_pi_sub, Real.sin_add_pi_div_two,
    TypeB2.two_mul_sin_pi_div_four_sq]
  have h := TypeB2.sin_sq_mul_cos_sq_pi_div_eight
  push_cast
  nlinarith [h]

/-- For `so₅` at level `1` the projector traces sum to `1`: the first row of the `S`-matrix has
norm `1`. -/
theorem sum_projectorTrace_typeB2_one :
    ∑ σ ∈ levelWeights typeB2 1, projectorTrace typeB2 1 σ = 1 := by
  rw [levelWeights_typeB2_one, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    projectorTrace_typeB2_one_zero, projectorTrace_typeB2_one_spin,
    projectorTrace_typeB2_one_vector]
  norm_num

/-- The complexified Verlinde ring of `so₅` at level `1` has dimension `3`. -/
theorem finrank_algebra_typeB2_one : Module.finrank ℂ (complexification typeB2 1) = 3 := by
  rw [finrank_algebra, levelWeights_typeB2_one]
  rfl

/-- The Verlinde numbers of `so₅` at level `1` are `N_g = 2 ^ (g - 1) * (2 ^ g + 1)`, as for the
Ising fusion rules: `N_0 = 1`, `N_1 = 3`, `N_2 = 10`, `N_3 = 36`. -/
theorem two_mul_number_typeB2_one (g : ℕ) : 2 * number typeB2 1 g = 4 ^ g + 2 ^ g := by
  rw [number_eq_sum,
    sum_coe_sort (levelWeights typeB2 1) fun σ =>
      (projectorTrace typeB2 1 σ : ℂ) * ((projectorTrace typeB2 1 σ : ℂ)⁻¹) ^ g,
    levelWeights_typeB2_one, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    projectorTrace_typeB2_one_zero, projectorTrace_typeB2_one_spin,
    projectorTrace_typeB2_one_vector]
  push_cast
  simp only [one_div, inv_inv]
  have h4 : (4 : ℂ) ^ g = 2 ^ g * 2 ^ g := by rw [← mul_pow]; norm_num
  rw [h4]
  ring

/-- The genus `2` Verlinde number of `so₅` at level `1` is `10`. -/
theorem number_typeB2_one_genus_two : number typeB2 1 2 = 10 := by
  have h := two_mul_number_typeB2_one 2
  have h' : (2 : ℂ) * number typeB2 1 2 = 2 * 10 := by rw [h]; norm_num
  exact mul_left_cancel₀ two_ne_zero h'

/-- The value of the character `e^μ` at the point `t_σ` of the maximal torus of `so₅` at level
`k` is the exponential of `π i / (k + 3)` times the integer
`μ₁ (σ₁ + 1) + μ₁ (σ₂ + 1) + μ₂ (σ₁ + 1) + 2 μ₂ (σ₂ + 1)`, which is `2 (μ, σ + ρ)` for the form
in which the long roots have square length `2`: the two fundamental weights have square lengths
`1 / 2` and `1`, and their product is `1 / 2`. -/
theorem torusCharacter_typeB2 (k : ℕ) (μ σ : Fin 2 → ℤ) :
    torusCharacter typeB2 k μ σ = Complex.exp (Real.pi * Complex.I *
      ((μ 0 * (σ 0 + 1) + μ 0 * (σ 1 + 1) + μ 1 * (σ 0 + 1) + 2 * μ 1 * (σ 1 + 1) : ℤ) : ℂ) /
        ((k : ℂ) + 3)) := by
  rw [torusCharacter, TypeB2.scaledWeightForm_eq, TypeB2.index_eq, TypeB2.rootNorm_highestRoot,
    typeB2_dualCoxeterNumber]
  congr 1
  simp only [Pi.add_apply, rho]
  have hk : ((k : ℂ) + 3) ≠ 0 := by
    have : ((k : ℂ) + 3) = ((k + 3 : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  push_cast
  field_simp
  ring

/-- For `so₅` at level `k` the class of the spin representation, of highest weight the
fundamental weight of the short simple root, is the sum of the values of its four weights at the
points of the torus: at the weight `σ = (a, b)` it is
`2 cos (π (a + b + 2) / (k + 3)) + 2 cos (π (b + 1) / (k + 3))`. -/
theorem simpleClass_typeB2_spin (k : ℕ) (σ : {σ // σ ∈ levelWeights typeB2 k}) :
    simpleClass typeB2 k ![1, 0] σ =
      2 * (Real.cos (Real.pi * ((σ.1 0 : ℝ) + σ.1 1 + 2) / ((k : ℝ) + 3)) : ℂ) +
        2 * (Real.cos (Real.pi * ((σ.1 1 : ℝ) + 1) / ((k : ℝ) + 3)) : ℂ) := by
  rw [simpleClass, TypeB2.sum_coeff_weylCharacter_spin, torusCharacter_typeB2,
    torusCharacter_typeB2, torusCharacter_typeB2, torusCharacter_typeB2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := TypeB2.exp_add_exp_neg
    (Real.pi * Complex.I * ((1 * (σ.1 0 + 1) + 1 * (σ.1 1 + 1) + 0 * (σ.1 0 + 1) +
      2 * 0 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3))
    (Real.pi * Complex.I * ((-1 * (σ.1 0 + 1) + -1 * (σ.1 1 + 1) + 0 * (σ.1 0 + 1) +
      2 * 0 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3))
    (Real.pi * ((σ.1 0 : ℝ) + σ.1 1 + 2) / ((k : ℝ) + 3))
    (by push_cast; ring) (by push_cast; ring)
  have h2 := TypeB2.exp_add_exp_neg
    (Real.pi * Complex.I * ((-1 * (σ.1 0 + 1) + -1 * (σ.1 1 + 1) + 1 * (σ.1 0 + 1) +
      2 * 1 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3))
    (Real.pi * Complex.I * ((1 * (σ.1 0 + 1) + 1 * (σ.1 1 + 1) + -1 * (σ.1 0 + 1) +
      2 * -1 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3))
    (Real.pi * ((σ.1 1 : ℝ) + 1) / ((k : ℝ) + 3))
    (by push_cast; ring) (by push_cast; ring)
  linear_combination h1 + h2

/-- For `so₅` at level `k` the class of the vector representation, of highest weight the
fundamental weight of the long simple root, is the sum of the values of its five weights at the
points of the torus: at the weight `σ = (a, b)` it is
`1 + 2 cos (π (a + 2 b + 3) / (k + 3)) + 2 cos (π (a + 1) / (k + 3))`. -/
theorem simpleClass_typeB2_vector (k : ℕ) (σ : {σ // σ ∈ levelWeights typeB2 k}) :
    simpleClass typeB2 k ![0, 1] σ =
      1 + 2 * (Real.cos (Real.pi * ((σ.1 0 : ℝ) + 2 * σ.1 1 + 3) / ((k : ℝ) + 3)) : ℂ) +
        2 * (Real.cos (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 3)) : ℂ) := by
  rw [simpleClass, TypeB2.sum_coeff_weylCharacter_vector, torusCharacter_typeB2,
    torusCharacter_typeB2, torusCharacter_typeB2, torusCharacter_typeB2, torusCharacter_typeB2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : Complex.exp (Real.pi * Complex.I * ((0 * (σ.1 0 + 1) + 0 * (σ.1 1 + 1) +
      0 * (σ.1 0 + 1) + 2 * 0 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3)) = 1 := by
    convert Complex.exp_zero using 2
    push_cast
    ring
  have h1 := TypeB2.exp_add_exp_neg
    (Real.pi * Complex.I * ((0 * (σ.1 0 + 1) + 0 * (σ.1 1 + 1) + 1 * (σ.1 0 + 1) +
      2 * 1 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3))
    (Real.pi * Complex.I * ((0 * (σ.1 0 + 1) + 0 * (σ.1 1 + 1) + -1 * (σ.1 0 + 1) +
      2 * -1 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3))
    (Real.pi * ((σ.1 0 : ℝ) + 2 * σ.1 1 + 3) / ((k : ℝ) + 3))
    (by push_cast; ring) (by push_cast; ring)
  have h2 := TypeB2.exp_add_exp_neg
    (Real.pi * Complex.I * ((2 * (σ.1 0 + 1) + 2 * (σ.1 1 + 1) + -1 * (σ.1 0 + 1) +
      2 * -1 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3))
    (Real.pi * Complex.I * ((-2 * (σ.1 0 + 1) + -2 * (σ.1 1 + 1) + 1 * (σ.1 0 + 1) +
      2 * 1 * (σ.1 1 + 1) : ℤ) : ℂ) / ((k : ℂ) + 3))
    (Real.pi * ((σ.1 0 : ℝ) + 1) / ((k : ℝ) + 3))
    (by push_cast; ring) (by push_cast; ring)
  linear_combination h0 + h1 + h2

/-- The coordinates of the three weights of `so₅` of level at most `1`. -/
theorem coordinates_of_mem_levelWeights_typeB2_one (σ : {σ // σ ∈ levelWeights typeB2 1}) :
    σ.1 0 = 0 ∧ σ.1 1 = 0 ∨ σ.1 0 = 1 ∧ σ.1 1 = 0 ∨ σ.1 0 = 0 ∧ σ.1 1 = 1 := by
  have h := (mem_levelWeights_typeB2 1 σ.1).1 σ.2
  rw [Nat.cast_one] at h
  omega

/-- For `so₅` at level `1` the values of the class of the spin representation at the weights
`0`, `ϖ₁` (spin) and `ϖ₂` (vector) are `√2`, `0` and `-√2`: at `σ = (a, b)` the value is
`√2 (1 - a - 2 b)`. -/
theorem simpleClass_typeB2_level_one_spin (σ : {σ // σ ∈ levelWeights typeB2 1}) :
    simpleClass typeB2 1 ![1, 0] σ = (Real.sqrt 2 : ℂ) * (1 - σ.1 0 - 2 * σ.1 1) := by
  rw [simpleClass_typeB2_spin]
  rcases coordinates_of_mem_levelWeights_typeB2_one σ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rw [ha, hb]
  · have e1 : Real.pi * (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 3) =
        Real.pi / 2 := by push_cast; ring
    have e2 : Real.pi * (((0 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 4 := by
      push_cast; ring
    rw [e1, e2, Real.cos_pi_div_two, Real.cos_pi_div_four]
    push_cast
    ring
  · have e1 : Real.pi * (((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 3) =
        3 * Real.pi / 4 := by push_cast; ring
    have e2 : Real.pi * (((0 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 4 := by
      push_cast; ring
    rw [e1, e2, TypeB2.cos_three_pi_div_four, Real.cos_pi_div_four]
    push_cast
    ring
  · have e1 : Real.pi * (((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) + 2) / (((1 : ℕ) : ℝ) + 3) =
        3 * Real.pi / 4 := by push_cast; ring
    have e2 : Real.pi * (((1 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 2 := by
      push_cast; ring
    rw [e1, e2, TypeB2.cos_three_pi_div_four, Real.cos_pi_div_two]
    push_cast
    ring

/-- For `so₅` at level `1` the values of the class of the vector representation at the weights
`0`, `ϖ₁` (spin) and `ϖ₂` (vector) are `1`, `-1` and `1`: at `σ = (a, b)` the value is
`1 - 2 a`. -/
theorem simpleClass_typeB2_level_one_vector (σ : {σ // σ ∈ levelWeights typeB2 1}) :
    simpleClass typeB2 1 ![0, 1] σ = 1 - 2 * (σ.1 0 : ℂ) := by
  rw [simpleClass_typeB2_vector]
  rcases coordinates_of_mem_levelWeights_typeB2_one σ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rw [ha, hb]
  · have e1 : Real.pi * (((0 : ℤ) : ℝ) + 2 * ((0 : ℤ) : ℝ) + 3) / (((1 : ℕ) : ℝ) + 3) =
        3 * Real.pi / 4 := by push_cast; ring
    have e2 : Real.pi * (((0 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 4 := by
      push_cast; ring
    rw [e1, e2, TypeB2.cos_three_pi_div_four, Real.cos_pi_div_four]
    push_cast
    ring
  · have e1 : Real.pi * (((1 : ℤ) : ℝ) + 2 * ((0 : ℤ) : ℝ) + 3) / (((1 : ℕ) : ℝ) + 3) =
        Real.pi := by push_cast; ring
    have e2 : Real.pi * (((1 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 2 := by
      push_cast; ring
    rw [e1, e2, Real.cos_pi, Real.cos_pi_div_two]
    push_cast
    ring
  · have e1 : Real.pi * (((0 : ℤ) : ℝ) + 2 * ((1 : ℤ) : ℝ) + 3) / (((1 : ℕ) : ℝ) + 3) =
        5 * Real.pi / 4 := by push_cast; ring
    have e2 : Real.pi * (((0 : ℤ) : ℝ) + 1) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 4 := by
      push_cast; ring
    rw [e1, e2, TypeB2.cos_five_pi_div_four, Real.cos_pi_div_four]
    push_cast
    ring

/-- The square of the complex number `√2` is `2`. -/
theorem ofReal_sqrt_two_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The fusion rule of the spin representation of `so₅` at level `1`: in the Verlinde ring the
square of the class `S` of the spin representation is the sum `1 + V` of the classes of the
vacuum and of the vector representation.  The adjoint representation, the third summand of the
tensor square of the spin representation, has level `2` and does not occur. -/
theorem simpleClass_typeB2_level_one_spin_mul_spin :
    simpleClass typeB2 1 ![1, 0] * simpleClass typeB2 1 ![1, 0] =
      1 + simpleClass typeB2 1 ![0, 1] := by
  funext σ
  change simpleClass typeB2 1 ![1, 0] σ * simpleClass typeB2 1 ![1, 0] σ =
    1 + simpleClass typeB2 1 ![0, 1] σ
  rw [simpleClass_typeB2_level_one_spin, simpleClass_typeB2_level_one_vector]
  have h := ofReal_sqrt_two_mul_self
  rcases coordinates_of_mem_levelWeights_typeB2_one σ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rw [ha, hb] <;> push_cast
  · linear_combination h
  · ring
  · linear_combination h

/-- The other fusion rules of `so₅` at level `1`, those of the Ising model: the class `V` of the
vector representation and the class `S` of the spin representation satisfy `V V = 1` and
`V S = S`. -/
theorem simpleClass_typeB2_level_one_fusion :
    simpleClass typeB2 1 ![0, 1] * simpleClass typeB2 1 ![0, 1] = 1 ∧
      simpleClass typeB2 1 ![0, 1] * simpleClass typeB2 1 ![1, 0] =
        simpleClass typeB2 1 ![1, 0] := by
  refine ⟨funext fun σ => ?_, funext fun σ => ?_⟩
  · change simpleClass typeB2 1 ![0, 1] σ * simpleClass typeB2 1 ![0, 1] σ = 1
    rw [simpleClass_typeB2_level_one_vector]
    rcases coordinates_of_mem_levelWeights_typeB2_one σ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rw [ha] <;> push_cast <;> ring
  · change simpleClass typeB2 1 ![0, 1] σ * simpleClass typeB2 1 ![1, 0] σ =
      simpleClass typeB2 1 ![1, 0] σ
    rw [simpleClass_typeB2_level_one_vector, simpleClass_typeB2_level_one_spin]
    rcases coordinates_of_mem_levelWeights_typeB2_one σ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rw [ha, hb] <;> push_cast <;> ring

/-- The Frobenius trace of the complexified Verlinde ring of `so₅` at level `1`: a function with
the values `x`, `y`, `z` at the weights `0`, `ϖ₁`, `ϖ₂` has the trace `(x + 2 y + z) / 4`. -/
theorem counit_typeB2_level_one (f : complexification typeB2 1) (F : (Fin 2 → ℤ) → ℂ)
    (hF : ∀ σ, f σ = F σ.1) :
    Coalgebra.counit (R := ℂ) f = (F ![0, 0] + 2 * F ![1, 0] + F ![0, 1]) / 4 := by
  rw [counit_apply, sum_congr rfl fun σ _ => by rw [hF σ],
    sum_coe_sort (levelWeights typeB2 1) fun x : Fin 2 → ℤ =>
      (projectorTrace typeB2 1 x : ℂ) * F x,
    levelWeights_typeB2_one, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    projectorTrace_typeB2_one_zero, projectorTrace_typeB2_one_spin,
    projectorTrace_typeB2_one_vector]
  push_cast
  ring

/-- For `so₅` at level `1` the Frobenius traces of the classes `S` of the spin representation
and `V` of the vector representation are `0`, and the trace of the unit, the class of the
vacuum, is `1`: the trace is the multiplicity of the vacuum.  With the fusion rules, the three
classes are orthonormal for the trace pairing. -/
theorem counit_simpleClass_typeB2_level_one :
    Coalgebra.counit (R := ℂ) (simpleClass typeB2 1 ![1, 0]) = 0 ∧
      Coalgebra.counit (R := ℂ) (simpleClass typeB2 1 ![0, 1]) = 0 ∧
      Coalgebra.counit (R := ℂ) (1 : complexification typeB2 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [counit_typeB2_level_one _ (fun x => (Real.sqrt 2 : ℂ) * (1 - x 0 - 2 * x 1))
      simpleClass_typeB2_level_one_spin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  · rw [counit_typeB2_level_one _ (fun x => 1 - 2 * (x 0 : ℂ))
      simpleClass_typeB2_level_one_vector]
    simp only [Matrix.cons_val_zero]
    push_cast
    ring
  · rw [counit_typeB2_level_one (1 : complexification typeB2 1) (fun _ => 1) fun _ => rfl]
    ring

/-- For `so₅` at level `1` the projector traces are the trace at `0` times the squares of the
quantum dimensions, the values `√2` and `1` of the classes of the spin and of the vector
representation at the weight `0`. -/
theorem projectorTrace_typeB2_one_eq_mul_qdim_sq
    (h0 : (![0, 0] : Fin 2 → ℤ) ∈ levelWeights typeB2 1) :
    (projectorTrace typeB2 1 ![1, 0] : ℂ) =
        projectorTrace typeB2 1 ![0, 0] * simpleClass typeB2 1 ![1, 0] ⟨![0, 0], h0⟩ ^ 2 ∧
      (projectorTrace typeB2 1 ![0, 1] : ℂ) =
        projectorTrace typeB2 1 ![0, 0] * simpleClass typeB2 1 ![0, 1] ⟨![0, 0], h0⟩ ^ 2 := by
  have h := ofReal_sqrt_two_mul_self
  rw [simpleClass_typeB2_level_one_spin, simpleClass_typeB2_level_one_vector,
    projectorTrace_typeB2_one_zero, projectorTrace_typeB2_one_spin,
    projectorTrace_typeB2_one_vector]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  constructor
  · linear_combination (-1 / 4 : ℂ) * h
  · ring

/-- The Verlinde ring of `so₅` at level `1` is the set of the combinations with integer
coefficients of the unit and of the classes `S` of the spin representation and `V` of the vector
representation: with the fusion rules `S S = 1 + V`, `V V = 1` and `V S = S`, it is the fusion
ring of the Ising model. -/
theorem mem_ring_typeB2_level_one_iff (f : complexification typeB2 1) :
    f ∈ ring typeB2 1 ↔ ∃ a b c : ℤ,
      f = a • (1 : complexification typeB2 1) + b • simpleClass typeB2 1 ![1, 0] +
        c • simpleClass typeB2 1 ![0, 1] := by
  have hSS := simpleClass_typeB2_level_one_spin_mul_spin
  obtain ⟨hVV, hVS⟩ := simpleClass_typeB2_level_one_fusion
  have hzero : simpleClass typeB2 1 ![0, 0] = 1 := by
    have e : (![0, 0] : Fin 2 → ℤ) = 0 := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact simpleClass_zero typeB2 1 typeB2_isFiniteType_and_isIndecomposable.1
  have hmem : ∀ x ∈ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)),
      simpleClass typeB2 1 x ∈ ring typeB2 1 := fun x hx =>
    simpleClass_mem_ring typeB2 1 (by rw [levelWeights_typeB2_one]; exact hx)
  constructor
  · intro hf
    refine Subring.closure_induction (p := fun f _ => ∃ a b c : ℤ,
      f = a • (1 : complexification typeB2 1) + b • simpleClass typeB2 1 ![1, 0] +
        c • simpleClass typeB2 1 ![0, 1]) ?_ ?_ ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ levelWeights typeB2 1 := hx
      rw [levelWeights_typeB2_one] at hx'
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by rw [hzero]; simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, by simp⟩
    · exact ⟨1, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
      exact ⟨a + a', b + b', c + c', by simp only [add_smul]; abel⟩
    · rintro _ _ ⟨a, b, c, rfl⟩
      exact ⟨-a, -b, -c, by simp only [neg_smul]; abel⟩
    · rintro _ _ _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
      refine ⟨a * a' + b * b' + c * c', a * b' + b * a' + b * c' + c * b',
        a * c' + c * a' + b * b', ?_⟩
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination ((b : complexification typeB2 1) * b') * hSS +
        ((c : complexification typeB2 1) * c') * hVV +
        ((b : complexification typeB2 1) * c' + c * b') * hVS
  · rintro ⟨a, b, c, rfl⟩
    exact add_mem (add_mem (zsmul_mem (one_mem _) a)
      (zsmul_mem (hmem _ (by simp)) b)) (zsmul_mem (hmem _ (by simp)) c)

/-- For `so₅` at level `1` the unit and the classes `S` and `V` of the spin and of the vector
representation are linearly independent over `ℂ`: with `mem_ring_typeB2_level_one_iff`, the
Verlinde ring is free over `ℤ` with the basis `1`, `S`, `V`, one class for each weight of level
at most `1`, and it spans the algebra of all functions on these weights. -/
theorem linearIndependent_simpleClass_typeB2_level_one :
    LinearIndependent ℂ ![(1 : complexification typeB2 1), simpleClass typeB2 1 ![1, 0],
      simpleClass typeB2 1 ![0, 1]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hg
  have hm : ∀ x ∈ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)),
      x ∈ levelWeights typeB2 1 := fun x hx => by rw [levelWeights_typeB2_one]; exact hx
  have key : ∀ σ : {σ // σ ∈ levelWeights typeB2 1},
      g 0 + g 1 * ((Real.sqrt 2 : ℂ) * (1 - σ.1 0 - 2 * σ.1 1)) + g 2 * (1 - 2 * (σ.1 0 : ℂ)) =
        0 := by
    intro σ
    have h : g 0 * (1 : ℂ) + g 1 * simpleClass typeB2 1 ![1, 0] σ +
        g 2 * simpleClass typeB2 1 ![0, 1] σ = 0 := congrFun hg σ
    rw [simpleClass_typeB2_level_one_spin, simpleClass_typeB2_level_one_vector, mul_one] at h
    exact h
  have h1 := key ⟨![0, 0], hm _ (by simp)⟩
  have h2 := key ⟨![1, 0], hm _ (by simp)⟩
  have h3 := key ⟨![0, 1], hm _ (by simp)⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3
  push_cast at h1 h2 h3
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h0
    have h := ofReal_sqrt_two_mul_self
    rw [h0] at h
    norm_num at h
  have g0 : g 0 = 0 := by
    linear_combination (1 / 4 : ℂ) * h1 + (1 / 2 : ℂ) * h2 + (1 / 4 : ℂ) * h3
  have g2 : g 2 = 0 := by
    linear_combination (1 / 4 : ℂ) * h1 - (1 / 2 : ℂ) * h2 + (1 / 4 : ℂ) * h3
  have g1 : g 1 = 0 := by
    have h : g 1 * (Real.sqrt 2 : ℂ) = 0 := by
      linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h3
    exact (mul_eq_zero.1 h).resolve_right hs
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2

/-! ### A datum of rank two with a representation that is not its own dual: `sl₃`

The Cartan datum `typeA 2` has rank two, and the index of its root lattice in its weight lattice
is `3`.  At level `1` there are three weights, `0` and the two fundamental weights, with
projector traces `1 / 3`; the classes of the vector representation and of its dual are the two
nontrivial characters of the group with three elements, so that the Verlinde ring has the fusion
rules of this group, the dual of a class is the class of the dual representation, and the
Frobenius trace is the multiplicity of the vacuum. -/

/-- For `sl₃`, the Cartan datum `typeA 2`, the weights of level at most `k` are the pairs of
nonnegative integers with sum at most `k`. -/
theorem mem_levelWeights_typeA2 (k : ℕ) (x : Fin 2 → ℤ) :
    x ∈ levelWeights (typeA 2) k ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ k := by
  rw [levelWeights, CartanDatum.levelWeights_eq_alcoveLong,
    dif_pos (TypeA2.alcoveLong_finite _), Set.Finite.mem_toFinset,
    TypeA2.mem_alcoveLong, typeA2_dualCoxeterNumber]
  push_cast
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0, h1, by omega⟩

/-- At level `1` the weights of `sl₃` are `0` and the two fundamental weights. -/
theorem levelWeights_typeA2_one : levelWeights (typeA 2) 1 = {![0, 0], ![1, 0], ![0, 1]} := by
  ext x
  rw [mem_levelWeights_typeA2]
  simp only [mem_insert, mem_singleton, Nat.cast_one]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h : x 0 = 0 ∧ x 1 = 0 ∨ x 0 = 1 ∧ x 1 = 0 ∨ x 0 = 0 ∧ x 1 = 1 := by omega
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left
      funext j
      fin_cases j <;> simp [a, b]
    · right; left
      funext j
      fin_cases j <;> simp [a, b]
    · right; right
      funext j
      fin_cases j <;> simp [a, b]
  · rintro (rfl | rfl | rfl) <;> simp

/-- For `sl₃` at level `k` the projector trace at the weight `(a, b)` is the product of the three
squares `(2 sin (π (β, σ + ρ) / (k + 3)))²`, one for each positive root `β`, divided by
`3 (k + 3)²`. -/
theorem projectorTrace_typeA2 (k : ℕ) (a b : ℤ) :
    projectorTrace (typeA 2) k ![a, b] =
      (2 * Real.sin (Real.pi * ((a : ℝ) + b + 2) / ((k : ℝ) + 3))) ^ 2 *
        (2 * Real.sin (Real.pi * ((b : ℝ) + 1) / ((k : ℝ) + 3))) ^ 2 *
        (2 * Real.sin (Real.pi * ((a : ℝ) + 1) / ((k : ℝ) + 3))) ^ 2 /
      (3 * ((k : ℝ) + 3) ^ 2) := by
  have hk : ((k : ℝ) + 3) ≠ 0 := by positivity
  rw [projectorTrace, TypeA2.finprod_mem_positiveRoots, TypeA2.rootNorm_highestRoot,
    typeA2_dualCoxeterNumber, TypeA2.det_cartan]
  simp only [TypeA2.form_eq, Pi.add_apply, rho, Fintype.card_fin, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, TypeA2.d_apply]
  have h1 : Real.pi * (2 * (((1 * (a + 1) + 1 * (b + 1) : ℤ)) : ℝ)) /
      (((2 : ℤ) : ℝ) * ((k : ℝ) + ((3 : ℕ) : ℝ))) =
      Real.pi * ((a : ℝ) + b + 2) / ((k : ℝ) + 3) := by
    push_cast
    field_simp
    ring
  have h2 : Real.pi * (2 * (((0 * (a + 1) + 1 * (b + 1) : ℤ)) : ℝ)) /
      (((2 : ℤ) : ℝ) * ((k : ℝ) + ((3 : ℕ) : ℝ))) =
      Real.pi * ((b : ℝ) + 1) / ((k : ℝ) + 3) := by
    push_cast
    field_simp
    ring
  have h3 : Real.pi * (2 * (((1 * (a + 1) + 0 * (b + 1) : ℤ)) : ℝ)) /
      (((2 : ℤ) : ℝ) * ((k : ℝ) + ((3 : ℕ) : ℝ))) =
      Real.pi * ((a : ℝ) + 1) / ((k : ℝ) + 3) := by
    push_cast
    field_simp
    ring
  rw [h1, h2, h3]
  push_cast
  field_simp

/-- For `sl₃` at level `1` the three projector traces are `1 / 3`: the squares of the first row
`(1 / √3, 1 / √3, 1 / √3)` of the `S`-matrix of the group with three elements. -/
theorem projectorTrace_typeA2_one {σ : Fin 2 → ℤ} (hσ : σ ∈ levelWeights (typeA 2) 1) :
    projectorTrace (typeA 2) 1 σ = 1 / 3 := by
  have e2 : Real.pi * (2 : ℝ) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 2 := by push_cast; ring
  have e1 : Real.pi * (1 : ℝ) / (((1 : ℕ) : ℝ) + 3) = Real.pi / 4 := by push_cast; ring
  have e3 : Real.pi * (3 : ℝ) / (((1 : ℕ) : ℝ) + 3) = Real.pi - Real.pi / 4 := by
    push_cast; ring
  have h4 := TypeB2.two_mul_sin_pi_div_four_sq
  rw [levelWeights_typeA2_one] at hσ
  simp only [mem_insert, mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl
  · rw [projectorTrace_typeA2]
    have a1 : ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 2 = 2 := by push_cast; ring
    have a2 : ((0 : ℤ) : ℝ) + 1 = 1 := by push_cast; ring
    rw [a1, a2, e1, e2, Real.sin_pi_div_two, h4]
    push_cast
    norm_num
  · rw [projectorTrace_typeA2]
    have a1 : ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) + 2 = 3 := by push_cast; ring
    have a2 : ((0 : ℤ) : ℝ) + 1 = 1 := by push_cast; ring
    have a3 : ((1 : ℤ) : ℝ) + 1 = 2 := by push_cast; ring
    rw [a1, a2, a3, e1, e2, e3, Real.sin_pi_div_two, Real.sin_pi_sub, h4]
    push_cast
    norm_num
  · rw [projectorTrace_typeA2]
    have a1 : ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) + 2 = 3 := by push_cast; ring
    have a2 : ((0 : ℤ) : ℝ) + 1 = 1 := by push_cast; ring
    have a3 : ((1 : ℤ) : ℝ) + 1 = 2 := by push_cast; ring
    rw [a1, a2, a3, e1, e2, e3, Real.sin_pi_div_two, Real.sin_pi_sub, h4]
    push_cast
    norm_num

/-- For `sl₃` at level `k` the class of the vector representation, of highest weight the first
fundamental weight, is the sum of the values of its three weights at the points of the torus:
at the weight `σ = (a, b)` it is the sum of the exponentials of `2 π i / (3 (k + 3))` times
`2 a + b + 3`, `b - a` and `-a - 2 b - 3`. -/
theorem simpleClass_typeA2_fundamental (k : ℕ) (σ : {σ // σ ∈ levelWeights (typeA 2) k}) :
    simpleClass (typeA 2) k ![1, 0] σ =
      Complex.exp (2 * Real.pi * Complex.I * ((2 * σ.1 0 + σ.1 1 + 3 : ℤ) : ℂ) /
        (3 * ((k : ℂ) + 3))) +
      Complex.exp (2 * Real.pi * Complex.I * ((σ.1 1 - σ.1 0 : ℤ) : ℂ) / (3 * ((k : ℂ) + 3))) +
      Complex.exp (2 * Real.pi * Complex.I * ((-σ.1 0 - 2 * σ.1 1 - 3 : ℤ) : ℂ) /
        (3 * ((k : ℂ) + 3))) := by
  have e1 : 2 * (![1, 0] : Fin 2 → ℤ) 0 * (σ.1 0 + 1) + (![1, 0] : Fin 2 → ℤ) 0 * (σ.1 1 + 1) +
      (![1, 0] : Fin 2 → ℤ) 1 * (σ.1 0 + 1) + 2 * (![1, 0] : Fin 2 → ℤ) 1 * (σ.1 1 + 1) =
      2 * σ.1 0 + σ.1 1 + 3 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e2 : 2 * (![-1, 1] : Fin 2 → ℤ) 0 * (σ.1 0 + 1) + (![-1, 1] : Fin 2 → ℤ) 0 * (σ.1 1 + 1) +
      (![-1, 1] : Fin 2 → ℤ) 1 * (σ.1 0 + 1) + 2 * (![-1, 1] : Fin 2 → ℤ) 1 * (σ.1 1 + 1) =
      σ.1 1 - σ.1 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e3 : 2 * (![0, -1] : Fin 2 → ℤ) 0 * (σ.1 0 + 1) + (![0, -1] : Fin 2 → ℤ) 0 * (σ.1 1 + 1) +
      (![0, -1] : Fin 2 → ℤ) 1 * (σ.1 0 + 1) + 2 * (![0, -1] : Fin 2 → ℤ) 1 * (σ.1 1 + 1) =
      -σ.1 0 - 2 * σ.1 1 - 3 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [simpleClass, TypeA2.sum_coeff_weylCharacter_fundamental, TypeA2.torusCharacter_eq,
    TypeA2.torusCharacter_eq, TypeA2.torusCharacter_eq, e1, e2, e3]

/-- For `sl₃` at level `k` the class of the dual of the vector representation, of highest weight
the second fundamental weight: at the weight `σ = (a, b)` it is the sum of the exponentials of
`2 π i / (3 (k + 3))` times `a + 2 b + 3`, `a - b` and `-2 a - b - 3`. -/
theorem simpleClass_typeA2_fundamental_dual (k : ℕ) (σ : {σ // σ ∈ levelWeights (typeA 2) k}) :
    simpleClass (typeA 2) k ![0, 1] σ =
      Complex.exp (2 * Real.pi * Complex.I * ((σ.1 0 + 2 * σ.1 1 + 3 : ℤ) : ℂ) /
        (3 * ((k : ℂ) + 3))) +
      Complex.exp (2 * Real.pi * Complex.I * ((σ.1 0 - σ.1 1 : ℤ) : ℂ) / (3 * ((k : ℂ) + 3))) +
      Complex.exp (2 * Real.pi * Complex.I * ((-(2 * σ.1 0) - σ.1 1 - 3 : ℤ) : ℂ) /
        (3 * ((k : ℂ) + 3))) := by
  have e1 : 2 * (![0, 1] : Fin 2 → ℤ) 0 * (σ.1 0 + 1) + (![0, 1] : Fin 2 → ℤ) 0 * (σ.1 1 + 1) +
      (![0, 1] : Fin 2 → ℤ) 1 * (σ.1 0 + 1) + 2 * (![0, 1] : Fin 2 → ℤ) 1 * (σ.1 1 + 1) =
      σ.1 0 + 2 * σ.1 1 + 3 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e2 : 2 * (![1, -1] : Fin 2 → ℤ) 0 * (σ.1 0 + 1) + (![1, -1] : Fin 2 → ℤ) 0 * (σ.1 1 + 1) +
      (![1, -1] : Fin 2 → ℤ) 1 * (σ.1 0 + 1) + 2 * (![1, -1] : Fin 2 → ℤ) 1 * (σ.1 1 + 1) =
      σ.1 0 - σ.1 1 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e3 : 2 * (![-1, 0] : Fin 2 → ℤ) 0 * (σ.1 0 + 1) + (![-1, 0] : Fin 2 → ℤ) 0 * (σ.1 1 + 1) +
      (![-1, 0] : Fin 2 → ℤ) 1 * (σ.1 0 + 1) + 2 * (![-1, 0] : Fin 2 → ℤ) 1 * (σ.1 1 + 1) =
      -(2 * σ.1 0) - σ.1 1 - 3 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [simpleClass, TypeA2.sum_coeff_weylCharacter_fundamental_dual, TypeA2.torusCharacter_eq,
    TypeA2.torusCharacter_eq, TypeA2.torusCharacter_eq, e1, e2, e3]

/-- The coordinates of the three weights of `sl₃` of level at most `1`. -/
theorem coordinates_of_mem_levelWeights_typeA2_one (σ : {σ // σ ∈ levelWeights (typeA 2) 1}) :
    σ.1 0 = 0 ∧ σ.1 1 = 0 ∨ σ.1 0 = 1 ∧ σ.1 1 = 0 ∨ σ.1 0 = 0 ∧ σ.1 1 = 1 := by
  have h := (mem_levelWeights_typeA2 1 σ.1).1 σ.2
  rw [Nat.cast_one] at h
  omega

/-- For `sl₃` at level `1` the class of the vector representation is a character of the group
with three elements: its values at the weights `0`, `ϖ₁`, `ϖ₂` are the three cube roots of unity
`1`, `e^(-2 π i / 3)`, `e^(2 π i / 3)`. -/
theorem simpleClass_typeA2_level_one (σ : {σ // σ ∈ levelWeights (typeA 2) 1}) :
    simpleClass (typeA 2) 1 ![1, 0] σ =
      Complex.exp (2 * Real.pi * Complex.I * ((σ.1 1 - σ.1 0 : ℤ) : ℂ) / 3) := by
  rw [simpleClass_typeA2_fundamental]
  rcases coordinates_of_mem_levelWeights_typeA2_one σ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rw [ha, hb]
  · have h := TypeA2.exp_twelfth_add_eq_zero (2 * 0 + 0 + 3) (-0 - 2 * 0 - 3) (by norm_num)
    have h0 := TypeA2.exp_twelfth_eq (0 - 0) (0 - 0) (by norm_num)
    rw [h0]
    linear_combination h
  · have h := TypeA2.exp_twelfth_add_eq_zero (2 * 1 + 0 + 3) (0 - 1) (by norm_num)
    have h0 := TypeA2.exp_twelfth_eq (-1 - 2 * 0 - 3) (0 - 1) (by norm_num)
    rw [h0]
    linear_combination h
  · have h := TypeA2.exp_twelfth_add_eq_zero (1 - 0) (-0 - 2 * 1 - 3) (by norm_num)
    have h0 := TypeA2.exp_twelfth_eq (2 * 0 + 1 + 3) (1 - 0) (by norm_num)
    rw [h0]
    linear_combination h

/-- For `sl₃` at level `1` the class of the dual of the vector representation is the inverse
character: its values at the weights `0`, `ϖ₁`, `ϖ₂` are `1`, `e^(2 π i / 3)`,
`e^(-2 π i / 3)`. -/
theorem simpleClass_typeA2_level_one_dual (σ : {σ // σ ∈ levelWeights (typeA 2) 1}) :
    simpleClass (typeA 2) 1 ![0, 1] σ =
      Complex.exp (2 * Real.pi * Complex.I * ((σ.1 0 - σ.1 1 : ℤ) : ℂ) / 3) := by
  rw [simpleClass_typeA2_fundamental_dual]
  rcases coordinates_of_mem_levelWeights_typeA2_one σ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rw [ha, hb]
  · have h := TypeA2.exp_twelfth_add_eq_zero (0 + 2 * 0 + 3) (-(2 * 0) - 0 - 3) (by norm_num)
    have h0 := TypeA2.exp_twelfth_eq (0 - 0) (0 - 0) (by norm_num)
    rw [h0]
    linear_combination h
  · have h := TypeA2.exp_twelfth_add_eq_zero (1 - 0) (-(2 * 1) - 0 - 3) (by norm_num)
    have h0 := TypeA2.exp_twelfth_eq (1 + 2 * 0 + 3) (1 - 0) (by norm_num)
    rw [h0]
    linear_combination h
  · have h := TypeA2.exp_twelfth_add_eq_zero (0 + 2 * 1 + 3) (0 - 1) (by norm_num)
    have h0 := TypeA2.exp_twelfth_eq (-(2 * 0) - 1 - 3) (0 - 1) (by norm_num)
    rw [h0]
    linear_combination h

/-- For `sl₃` at level `1` the class of the vector representation is not the class of its dual:
their values at the first fundamental weight are the two primitive cube roots of unity. -/
theorem simpleClass_typeA2_level_one_ne :
    simpleClass (typeA 2) 1 ![1, 0] ≠ simpleClass (typeA 2) 1 ![0, 1] := by
  intro h
  have hmem : (![1, 0] : Fin 2 → ℤ) ∈ levelWeights (typeA 2) 1 := by
    rw [levelWeights_typeA2_one]
    simp
  have h1 := congrFun h ⟨![1, 0], hmem⟩
  rw [simpleClass_typeA2_level_one, simpleClass_typeA2_level_one_dual] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have e1 : (0 - 1 : ℤ) = -1 := by norm_num
  have e2 : (1 - 0 : ℤ) = 1 := by norm_num
  rw [e1, e2] at h1
  have hs := TypeA2.exp_third_add_exp_third
  have hp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 3) *
      Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) / 3) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  rw [h1] at hs hp
  have hw : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 3) = -(1 / 2) := by
    linear_combination (1 / 2 : ℂ) * hs
  rw [hw] at hp
  norm_num at hp

/-- The fusion rules of `sl₃` at level `1` are those of the group with three elements: the
classes `V` of the vector representation and `V*` of its dual, which are different, satisfy
`V V* = 1`, `V V = V*` and `V* V* = V`. -/
theorem simpleClass_typeA2_level_one_fusion :
    simpleClass (typeA 2) 1 ![1, 0] * simpleClass (typeA 2) 1 ![0, 1] = 1 ∧
      simpleClass (typeA 2) 1 ![1, 0] * simpleClass (typeA 2) 1 ![1, 0] =
        simpleClass (typeA 2) 1 ![0, 1] ∧
      simpleClass (typeA 2) 1 ![0, 1] * simpleClass (typeA 2) 1 ![0, 1] =
        simpleClass (typeA 2) 1 ![1, 0] := by
  have key : ∀ n : ℤ, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 3) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / 3) =
      Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) / 3) := by
    intro n
    have h : 2 * Real.pi * Complex.I * (n : ℂ) / 3 + 2 * Real.pi * Complex.I * (n : ℂ) / 3 =
        2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) / 3 + n * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [← Complex.exp_add, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨funext fun σ => ?_, funext fun σ => ?_, funext fun σ => ?_⟩
  · change simpleClass (typeA 2) 1 ![1, 0] σ * simpleClass (typeA 2) 1 ![0, 1] σ = 1
    rw [simpleClass_typeA2_level_one, simpleClass_typeA2_level_one_dual, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  · change simpleClass (typeA 2) 1 ![1, 0] σ * simpleClass (typeA 2) 1 ![1, 0] σ =
      simpleClass (typeA 2) 1 ![0, 1] σ
    rw [simpleClass_typeA2_level_one, simpleClass_typeA2_level_one_dual, key, neg_sub]
  · change simpleClass (typeA 2) 1 ![0, 1] σ * simpleClass (typeA 2) 1 ![0, 1] σ =
      simpleClass (typeA 2) 1 ![1, 0] σ
    rw [simpleClass_typeA2_level_one, simpleClass_typeA2_level_one_dual, key, neg_sub]

/-- For `sl₃` at level `1` the Frobenius trace of the class of the vector representation and of
its dual is `0`, and the trace of the unit, the class of the vacuum, is `1`: the trace is the
multiplicity of the vacuum. -/
theorem counit_simpleClass_typeA2_level_one :
    Coalgebra.counit (R := ℂ) (simpleClass (typeA 2) 1 ![1, 0]) = 0 ∧
      Coalgebra.counit (R := ℂ) (simpleClass (typeA 2) 1 ![0, 1]) = 0 ∧
      Coalgebra.counit (R := ℂ) (1 : complexification (typeA 2) 1) = 1 := by
  have h := TypeA2.exp_third_add_exp_third
  have x1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / 3) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
    congr 1
    push_cast
    ring
  have x2 : Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) / 3) =
      Complex.exp (-(2 * Real.pi * Complex.I) / 3) := by
    congr 1
    push_cast
    ring
  rw [x1, x2] at h
  have e0 : Complex.exp (2 * Real.pi * Complex.I * ((0 - 0 : ℤ) : ℂ) / 3) = 1 := by
    rw [sub_self, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero]
  have e1 : (0 - 1 : ℤ) = -1 := by norm_num
  have e2 : (1 - 0 : ℤ) = 1 := by norm_num
  have h3 : ((1 / 3 : ℝ) : ℂ) = 1 / 3 := by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [counit_apply, sum_congr rfl fun σ _ => by
      rw [projectorTrace_typeA2_one σ.2, simpleClass_typeA2_level_one σ],
      sum_coe_sort (levelWeights (typeA 2) 1) fun x : Fin 2 → ℤ => ((1 / 3 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((x 1 - x 0 : ℤ) : ℂ) / 3),
      levelWeights_typeA2_one, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e0, e1, e2, x1, x2, h3]
    linear_combination (1 / 3 : ℂ) * h
  · rw [counit_apply, sum_congr rfl fun σ _ => by
      rw [projectorTrace_typeA2_one σ.2, simpleClass_typeA2_level_one_dual σ],
      sum_coe_sort (levelWeights (typeA 2) 1) fun x : Fin 2 → ℤ => ((1 / 3 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((x 0 - x 1 : ℤ) : ℂ) / 3),
      levelWeights_typeA2_one, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e0, e1, e2, x1, x2, h3]
    linear_combination (1 / 3 : ℂ) * h
  · have hone : ∀ σ : {σ // σ ∈ levelWeights (typeA 2) 1},
        ((projectorTrace (typeA 2) 1 σ : ℝ) : ℂ) * (1 : complexification (typeA 2) 1) σ =
          ((1 / 3 : ℝ) : ℂ) := fun σ => by
      rw [projectorTrace_typeA2_one σ.2]
      exact mul_one _
    rw [counit_apply, sum_congr rfl fun σ _ => hone σ, sum_const, card_univ, Fintype.card_coe,
      levelWeights_typeA2_one, card_insert_of_notMem (by decide),
      card_insert_of_notMem (by decide), card_singleton, h3]
    norm_num

/-! ### Weights of level at most `k` in other types

The comarks weigh the coordinates: they are all `1` in type `A`, they are `1, 2` in `G₂`, where
the highest root and the highest short root differ most, and `1, 2, 1, 1` in `D₄`. -/

/-- For `sl_{n+2}` the comarks are `1`: the weights of level at most `k` are those with
nonnegative coordinates of sum at most `k`. -/
theorem mem_levelWeights_typeA (n k : ℕ) (x : Fin (n + 1) → ℤ) :
    x ∈ levelWeights (typeA (n + 1)) k ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ k := by
  rw [mem_levelWeights_iff, corootPairing_highestRoot_eq_sum_comark]
  simp only [typeA_comark, Nat.cast_one, one_mul]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨isFiniteType_typeA _,
    isIndecomposable_of_cartan_eq_A rfl, h⟩⟩

/-- At level `1` the weights of `sl_{n+2}` are `0` and the fundamental weights. -/
theorem levelWeights_typeA_one (n : ℕ) :
    levelWeights (typeA (n + 1)) 1 = insert 0 (univ.image fun i => Pi.single i 1) := by
  ext x
  rw [mem_levelWeights_typeA, mem_insert, mem_image]
  constructor
  · rintro ⟨h0, h1⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi1 : 1 ≤ x i := lt_of_le_of_ne (h0 i) (Ne.symm hi)
    refine Or.inr ⟨i, mem_univ i, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same]
      have := single_le_sum (fun l _ => h0 l) (mem_univ j)
      push_cast at h1
      linarith
    · rw [Pi.single_eq_of_ne hj]
      have := sum_le_univ_sum_of_nonneg (s := {i, j}) h0
      rw [sum_pair hj.symm] at this
      have := h0 j
      push_cast at h1
      linarith
  · rintro (rfl | ⟨i, -, rfl⟩)
    · simp
    · refine ⟨(Pi.single_nonneg.2 zero_le_one : (0 : Fin (n + 1) → ℤ) ≤ _), ?_⟩
      simp

/-- `sl_N` has `N` weights of level at most `1`. -/
theorem card_levelWeights_typeA_one (n : ℕ) :
    (levelWeights (typeA (n + 1)) 1).card = n + 2 := by
  rw [levelWeights_typeA_one, card_insert_of_notMem, card_image_of_injective]
  · simp
  · intro i j h
    by_contra hne
    have := congrFun h i
    simp [Pi.single_eq_of_ne hne] at this
  · simp [Pi.single_eq_zero_iff]

/-- For `G₂`, whose first simple root is short, the comarks are `1` and `2`: the weights of
level at most `k` are the pairs with `x₀ + 2 x₁ ≤ k`. -/
theorem mem_levelWeights_typeG2 (k : ℕ) (x : Fin 2 → ℤ) :
    x ∈ levelWeights typeG2 k ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + 2 * x 1 ≤ k := by
  rw [mem_levelWeights_iff, corootPairing_highestRoot_eq_sum_comark, Fin.sum_univ_two,
    typeG2_comark.1, typeG2_comark.2, IsDominant, Fin.forall_fin_two]
  simp [typeG2_isFiniteType_and_isIndecomposable, and_assoc]

/-- At level `1` the weights of `G₂` are `0` and the fundamental weight of the short simple
root, the two simple objects of the Fibonacci category; the other fundamental weight, the
highest root, has level `2`. -/
theorem levelWeights_typeG2_one : levelWeights typeG2 1 = {![0, 0], ![1, 0]} := by
  ext x
  rw [mem_levelWeights_typeG2]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h : x 0 = 0 ∧ x 1 = 0 ∨ x 0 = 1 ∧ x 1 = 0 := by
      push_cast at h2
      omega
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · left
      funext j
      fin_cases j <;> simp [a, b]
    · right
      funext j
      fin_cases j <;> simp [a, b]
  · rintro (rfl | rfl) <;> simp

/-- For `so₈` the comark of the central node of the diagram is `2` and the other three are
`1`. -/
theorem mem_levelWeights_typeD4 (k : ℕ) (x : Fin 4 → ℤ) :
    x ∈ levelWeights typeD4 k ↔ (∀ i, 0 ≤ x i) ∧ x 0 + 2 * x 1 + x 2 + x 3 ≤ k := by
  have h : typeD4.corootPairing typeD4.highestRoot x = x 0 + 2 * x 1 + x 2 + x 3 := by
    have h2 : typeD4.rootNorm ![1, 2, 1, 1] = 2 := by decide
    rw [typeD4_highestRoot, corootPairing, h2]
    simp [form, typeD4, ofSymm, Fin.sum_univ_four]
  rw [mem_levelWeights_iff, h]
  simp [isFiniteType_typeD4, isIndecomposable_typeD4, IsDominant]

/-- At level `1` the four weights of `so₈` are `0` and the fundamental weights of the three outer
nodes; that of the central node, the adjoint weight, is not among them. -/
theorem levelWeights_typeD4_one :
    ![0, 0, 0, 0] ∈ levelWeights typeD4 1 ∧ ![1, 0, 0, 0] ∈ levelWeights typeD4 1 ∧
      ![0, 0, 1, 0] ∈ levelWeights typeD4 1 ∧ ![0, 0, 0, 1] ∈ levelWeights typeD4 1 ∧
      ![0, 1, 0, 0] ∉ levelWeights typeD4 1 ∧ ![0, 0, 1, 1] ∉ levelWeights typeD4 1 := by
  simp only [mem_levelWeights_typeD4]
  decide

/-- The genus `1` Verlinde number of `G₂` at level `1` is `2`, as the Fibonacci category has two
simple objects. -/
theorem number_typeG2_level_one_genus_one : number typeG2 1 1 = 2 := by
  rw [number_one, levelWeights_typeG2_one]
  simp [show (![0, 0] : Fin 2 → ℤ) ≠ ![1, 0] by decide]

/-- For `so₇` at level `1` the projector trace of the vacuum is `1 / 4`: the three simple objects
have the squared dimensions `1`, `1` and `2`. Two of the three simple roots are long and one is
short, and the coroot lattice has index `4` in the weight lattice. -/
theorem projectorTrace_typeB3_one_zero :
    projectorTrace (FiniteTypes.typeB 3) 1 0 = 1 / 4 := by
  have hd : (FiniteTypes.typeB 3).dualCoxeterNumber = 5 :=
    FiniteTypes.dualCoxeterNumber_typeB (n := 1)
  have he : ∀ β : Fin 3 → ℤ, Real.pi * (2 * ((FiniteTypes.typeB 3).form β
      (0 + (FiniteTypes.typeB 3).rho) : ℝ)) / (((4 : ℤ) : ℝ) * (((1 : ℕ) : ℝ) + ((5 : ℕ) : ℝ))) =
      Real.pi * ((FiniteTypes.typeB 3).form β (FiniteTypes.typeB 3).rho : ℝ) / 12 := fun β => by
    rw [zero_add]
    push_cast
    ring
  rw [projectorTrace, hd, TypeB3.rootNorm_highestRoot, TypeB3.det_cartan]
  simp only [he]
  rw [TypeB3.finprod_sin_sq, Fin.prod_univ_three, FiniteTypes.d_typeB, FiniteTypes.d_typeB,
    FiniteTypes.d_typeB]
  norm_num

end Verlinde
