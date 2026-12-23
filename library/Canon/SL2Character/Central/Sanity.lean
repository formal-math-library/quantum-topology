import Canon.SL2Character.Central
import Canon.Skein.CharacterVariety.Scheme
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for central characters

The central characters of a group `π` are the functions `γ ↦ 2 ε(γ)` for the homomorphisms `ε`
from `π` to `{1, -1}`, each for exactly one `ε`; they take the values `2` and `-2`, the value `2`
at the unit, and satisfy `2 χ(γ δ) = χ(γ) χ(δ)`. They are the trace functions at the points of
the character variety `Skein.sl2CharacterVariety` given by the representations with values in
the centre.

Examples: the constant function `2`, which is the only central character of a trivial group, and
so of the fundamental group of Euclidean 3-space; the two central characters of the infinite
cyclic group, the fundamental group of a circle; the trace function of a unipotent
representation, which is not central although its trace function is. Non-examples: the trace
function of a representation of the infinite cyclic group whose generator has the eigenvalues
`2` and `1/2`.
-/

namespace SL2Character.CentralSanity

open Matrix
open scoped MatrixGroups

/-- The homomorphism from `{1, -1}` to `SL(2, ℂ)` that sends `-1` to `-I`. -/
def unitsToSL : ℤˣ →* SL(2, ℂ) where
  toFun u := if u = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp

theorem neg_one_ne_one : (-1 : SL(2, ℂ)) ≠ 1 := fun h => by
  have h1 := congrArg (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp only [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one, one_apply_eq] at h1
  norm_num at h1

theorem trace_unitsToSL (u : ℤˣ) :
    Matrix.trace (unitsToSL u : Matrix (Fin 2) (Fin 2) ℂ) = 2 * ((u : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [unitsToSL]

theorem unitsToSL_eq (u : ℤˣ) : unitsToSL u = 1 ∨ unitsToSL u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [unitsToSL]

/-- Property. The centre of `SL(2, ℂ)` is `{I, -I}`. -/
theorem mem_center_iff (A : SL(2, ℂ)) : A ∈ Subgroup.center SL(2, ℂ) ↔ A = 1 ∨ A = -1 := by
  rw [SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [Fintype.card_fin, sq] at hr
    rcases mul_self_eq_one_iff.1 hr with rfl | rfl
    · left
      apply Subtype.ext
      rw [← h]
      simp
    · right
      apply Subtype.ext
      rw [← h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow _, by simp⟩
    · refine ⟨-1, by rw [Fintype.card_fin]; norm_num, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp

section Group

variable {π : Type*} [Group π]

/-- Property. The central characters of `π` are the functions `γ ↦ 2 ε(γ)` for the homomorphisms
`ε` from `π` to `{1, -1}`, and `ε` is determined by the character. -/
theorem isCentral_iff_existsUnique_sign (χ : π → ℂ) :
    IsCentral χ ↔ ∃! ε : π →* ℤˣ, ∀ γ, χ γ = 2 * ((ε γ : ℤ) : ℂ) := by
  constructor
  · rintro ⟨ρ, hρ, hχ⟩
    have hmul : ∀ γ δ, (if ρ (γ * δ) = 1 then (1 : ℤˣ) else -1) =
        (if ρ γ = 1 then (1 : ℤˣ) else -1) * (if ρ δ = 1 then (1 : ℤˣ) else -1) := by
      intro γ δ
      rw [map_mul]
      rcases hρ γ with h1 | h1 <;> rcases hρ δ with h2 | h2 <;>
        simp [h1, h2, neg_one_ne_one]
    refine ⟨⟨⟨fun γ => if ρ γ = 1 then 1 else -1, by simp⟩, hmul⟩, fun γ => ?_, ?_⟩
    · rw [hχ γ]
      rcases hρ γ with h1 | h1
      · simp [h1]
      · simp [h1, neg_one_ne_one]
    · intro ε' hε'
      refine MonoidHom.ext fun γ => ?_
      have h2 : (2 : ℂ) * ((ε' γ : ℤ) : ℂ) = 2 * (((if ρ γ = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℂ) := by
        rw [← hε' γ, hχ γ]
        rcases hρ γ with h1 | h1
        · simp [h1]
        · simp [h1, neg_one_ne_one]
      exact_mod_cast mul_left_cancel₀ two_ne_zero h2
  · rintro ⟨ε, hε, -⟩
    exact ⟨unitsToSL.comp ε, fun γ => unitsToSL_eq _, fun γ => by
      rw [hε γ, MonoidHom.comp_apply, trace_unitsToSL]⟩

/-- Property. A central character takes the values `2` and `-2` only. -/
theorem isCentral_apply_eq {χ : π → ℂ} (h : IsCentral χ) (γ : π) : χ γ = 2 ∨ χ γ = -2 := by
  obtain ⟨ε, hε, -⟩ := (isCentral_iff_existsUnique_sign χ).1 h
  rw [hε γ]
  rcases Int.units_eq_one_or (ε γ) with h1 | h1 <;> simp [h1]

/-- Property. A central character has the value `2` at the unit element. -/
theorem isCentral_map_one {χ : π → ℂ} (h : IsCentral χ) : χ 1 = 2 := by
  obtain ⟨ε, hε, -⟩ := (isCentral_iff_existsUnique_sign χ).1 h
  rw [hε 1, map_one]
  simp

/-- Property. Half of a central character is multiplicative: `2 χ(γ δ) = χ(γ) χ(δ)`. -/
theorem isCentral_map_mul {χ : π → ℂ} (h : IsCentral χ) (γ δ : π) :
    2 * χ (γ * δ) = χ γ * χ δ := by
  obtain ⟨ε, hε, -⟩ := (isCentral_iff_existsUnique_sign χ).1 h
  rw [hε, hε, hε, map_mul]
  push_cast
  ring

/-- Example. The constant function `2`, the trace function of the trivial representation, is a
central character of every group. -/
theorem isCentral_const_two : IsCentral (fun _ : π => (2 : ℂ)) :=
  ⟨1, fun _ => Or.inl rfl, fun _ => by simp⟩

/-- Example. A trivial group has exactly one central character, the constant function `2`. -/
theorem isCentral_iff_of_subsingleton [Subsingleton π] (χ : π → ℂ) :
    IsCentral χ ↔ χ = fun _ => 2 :=
  ⟨fun h => funext fun γ => by rw [Subsingleton.elim γ 1, isCentral_map_one h],
    fun h => h ▸ isCentral_const_two⟩

/-- The trace function of `γ` takes the value `tr (ρ γ)` at the point of `ρ`: the ideal of that
point is the kernel of evaluation at `ρ`, and that evaluation sends `t_γ` to `tr (ρ γ)`. -/
private theorem trace_mk_eq (ρ : π →* SL(2, ℂ)) (γ : π) :
    Skein.sl2CharacterVariety.trace γ (Skein.sl2CharacterVariety.mk ρ) =
      (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  let ψ := (Skein.SLRepRing.lift ρ).comp (Skein.characterRing ℂ 2 π).val
  have hval : ψ (Skein.characterTrace ℂ 2 π γ) = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    change Skein.SLRepRing.lift ρ (∑ i : Fin 2,
      ((Skein.universalRep ℂ 2 π γ : SL(2, Skein.SLRepRing ℂ 2 π)) :
        Matrix (Fin 2) (Fin 2) (Skein.SLRepRing ℂ 2 π)) i i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact MvPolynomial.aeval_X _ (γ, i, i)
  have hmem : ∀ c : ℂ, Skein.characterTrace ℂ 2 π γ - algebraMap ℂ _ c ∈
      (Skein.sl2CharacterVariety.mk ρ).asIdeal ↔
        c = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).trace := fun c => by
    change ψ (Skein.characterTrace ℂ 2 π γ - algebraMap ℂ _ c) = 0 ↔ _
    rw [map_sub, hval, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero,
      eq_comm]
  have hex : ∃ c : ℂ, Skein.characterTrace ℂ 2 π γ - algebraMap ℂ _ c ∈
      (Skein.sl2CharacterVariety.mk ρ).asIdeal := ⟨_, (hmem _).2 rfl⟩
  rw [Skein.sl2CharacterVariety.trace, dif_pos hex]
  exact (hmem _).1 hex.choose_spec

/-- Link. The central characters of `π` are the functions whose value at `γ` is the trace
function `t_γ` of the character variety `Skein.sl2CharacterVariety π` at the point of a
representation with values in the centre of `SL(2, ℂ)`. -/
theorem isCentral_iff_exists_point (χ : π → ℂ) :
    IsCentral χ ↔ ∃ ρ : π →* SL(2, ℂ), (∀ g, ρ g ∈ Subgroup.center SL(2, ℂ)) ∧
      ∀ γ, Skein.sl2CharacterVariety.trace γ (Skein.sl2CharacterVariety.mk ρ) = χ γ := by
  constructor
  · rintro ⟨ρ, hρ, hχ⟩
    exact ⟨ρ, fun g => (mem_center_iff _).2 (hρ g),
      fun γ => by rw [trace_mk_eq, hχ γ]⟩
  · rintro ⟨ρ, hρ, hχ⟩
    exact ⟨ρ, fun g => (mem_center_iff _).1 (hρ g), fun γ => by
      rw [← hχ γ, trace_mk_eq]⟩

end Group

/-- Example. Euclidean 3-space, a simply connected manifold, has exactly one central character:
the constant function `2`. -/
theorem isCentral_euclideanSpace_iff (x : EuclideanSpace ℝ (Fin 3))
    (χ : FundamentalGroup (EuclideanSpace ℝ (Fin 3)) x → ℂ) :
    IsCentral χ ↔ χ = fun _ => 2 :=
  isCentral_iff_of_subsingleton χ

/-- Example. The infinite cyclic group, the fundamental group of a circle, has exactly two
central characters: the constant function `2`, and the function with the value `2` at the even
powers of the generator and `-2` at the odd powers. -/
theorem isCentral_int_iff (χ : Multiplicative ℤ → ℂ) :
    IsCentral χ ↔ χ = (fun _ => 2) ∨ χ = fun n => if Even n.toAdd then 2 else -2 := by
  constructor
  · intro h
    obtain ⟨ε, hε, -⟩ := (isCentral_iff_existsUnique_sign χ).1 h
    have hn : ∀ n : Multiplicative ℤ, ε n = ε (Multiplicative.ofAdd 1) ^ n.toAdd := fun n => by
      rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rcases Int.units_eq_one_or (ε (Multiplicative.ofAdd 1)) with h1 | h1
    · left
      funext n
      rw [hε n, hn n, h1, one_zpow]
      simp
    · right
      funext n
      rw [hε n, hn n, h1]
      by_cases he : Even n.toAdd
      · rw [if_pos he, he.neg_one_zpow]
        simp
      · rw [if_neg he, (Int.not_even_iff_odd.1 he).neg_one_zpow]
        simp
  · rintro (rfl | rfl)
    · exact isCentral_const_two
    · refine (isCentral_iff_existsUnique_sign _).2 ⟨zpowersHom ℤˣ (-1), fun n => ?_, ?_⟩
      · rw [zpowersHom_apply]
        by_cases he : Even n.toAdd
        · rw [if_pos he, he.neg_one_zpow]
          simp
        · rw [if_neg he, (Int.not_even_iff_odd.1 he).neg_one_zpow]
          simp
      · intro ε' hε'
        refine MonoidHom.ext fun n => ?_
        have h2 : (2 : ℂ) * ((ε' n : ℤ) : ℂ) = 2 * (((zpowersHom ℤˣ (-1) n : ℤˣ) : ℤ) : ℂ) := by
          rw [← hε' n, zpowersHom_apply]
          by_cases he : Even n.toAdd
          · rw [if_pos he, he.neg_one_zpow]
            simp
          · rw [if_neg he, (Int.not_even_iff_odd.1 he).neg_one_zpow]
            simp
        exact_mod_cast mul_left_cancel₀ two_ne_zero h2

/-- The unipotent representation of the infinite cyclic group, `n ↦ !![1, n; 0, 1]`. -/
noncomputable def unipotentRep : Multiplicative ℤ →* SL(2, ℂ) where
  toFun n := ⟨!![1, (n.toAdd : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' m n := by
    apply Subtype.ext
    change !![1, ((m * n).toAdd : ℂ); 0, 1] =
      !![1, (m.toAdd : ℂ); 0, 1] * !![1, (n.toAdd : ℂ); 0, 1]
    rw [toAdd_mul, Int.cast_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem unipotentRep_apply (n : Multiplicative ℤ) :
    (unipotentRep n : Matrix (Fin 2) (Fin 2) ℂ) = !![1, (n.toAdd : ℂ); 0, 1] :=
  rfl

/-- Example. A representation that is not central may have a central character as its trace
function: the unipotent representation `n ↦ !![1, n; 0, 1]` of the infinite cyclic group does
not take its values in `{I, -I}`, and its trace function is the constant function `2`. -/
theorem isCentral_trace_unipotentRep :
    unipotentRep (Multiplicative.ofAdd 1) ≠ 1 ∧ unipotentRep (Multiplicative.ofAdd 1) ≠ -1 ∧
      IsCentral (fun n => Matrix.trace (unipotentRep n : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have h1 := congrArg (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    simp [unipotentRep_apply] at h1
  · have h1 := congrArg (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    simp [unipotentRep_apply] at h1
  · have h2 : (fun n => Matrix.trace (unipotentRep n : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun _ => (2 : ℂ) := by
      funext n
      rw [unipotentRep_apply, Matrix.trace_fin_two]
      norm_num
    rw [h2]
    exact isCentral_const_two

/-- Example. The trace function of a representation of the infinite cyclic group whose
generator is sent to the diagonal matrix with the entries `2` and `1/2` is not a central
character: its value at the generator is `5/2`. Such representations exist. -/
theorem not_isCentral_trace_of_diagonal :
    (∃ ρ : Multiplicative ℤ →* SL(2, ℂ),
        (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) = !![2, 0; 0, 1 / 2]) ∧
      ∀ ρ : Multiplicative ℤ →* SL(2, ℂ),
        (ρ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) = !![2, 0; 0, 1 / 2] →
          ¬ IsCentral (fun n => Matrix.trace (ρ n : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨⟨zpowersHom SL(2, ℂ) ⟨!![2, 0; 0, 1 / 2], by simp [Matrix.det_fin_two]⟩, ?_⟩,
    fun ρ hρ h => ?_⟩
  · have h1 : ∀ A : SL(2, ℂ), zpowersHom SL(2, ℂ) A (Multiplicative.ofAdd 1) = A := fun A => by
      rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
    exact congrArg Subtype.val (h1 _)
  · have h1 := isCentral_apply_eq h (Multiplicative.ofAdd 1)
    rw [hρ, Matrix.trace_fin_two] at h1
    norm_num at h1

end SL2Character.CentralSanity
