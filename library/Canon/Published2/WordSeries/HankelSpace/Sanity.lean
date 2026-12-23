/-
Tests for the Hankel space of a series in noncommuting letters.
-/
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Published2.WordSeries.HankelSpace
import Mathlib.Computability.MyhillNerode
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the Hankel space of a series in noncommuting letters

The main property: the Hankel space of a series over a field has finite dimension exactly when the
series has a linear representation by matrices, and its dimension is the smallest size of such a
representation; the letters acting on the Hankel space give one. The number of letters of one kind
has a Hankel space of dimension two, the series of the words `aⁿ bⁿ` one of infinite dimension.
The Hankel space is the column space of the Hankel matrix. Quotients by a letter are the operators
`∂ₖ` on the completed free algebra, and quotients of languages are those of Mathlib.
-/

namespace Published2.WordSeries.HankelSpaceSanity

open Module

variable (K : Type*) {A M : Type*}

section General

variable [Semiring K] [AddCommMonoid M] [Module K M]

omit [AddCommMonoid M] in
/-- Quotients by two words one after the other are one quotient. -/
theorem rightQuotient_rightQuotient (S : List A → M) (u w : List A) :
    rightQuotient (rightQuotient S u) w = rightQuotient S (w ++ u) :=
  funext fun v => congrArg S (List.append_assoc v w u)

/-- A series lies in its Hankel space. -/
theorem self_mem_hankelSpace (S : List A → M) : S ∈ hankelSpace K S :=
  Submodule.subset_span ⟨[], funext fun v => congrArg S (List.append_nil v)⟩

/-- The Hankel space is the smallest space that contains the series and the right quotients of its
elements by the letters. -/
theorem hankelSpace_le_iff (S : List A → M) (N : Submodule K (List A → M))
    (hN : ∀ f ∈ N, ∀ a, rightQuotient f [a] ∈ N) : hankelSpace K S ≤ N ↔ S ∈ N := by
  refine ⟨fun h => h (self_mem_hankelSpace K S), fun h => Submodule.span_le.2 ?_⟩
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => rwa [show rightQuotient S [] = S from funext fun v => congrArg S (List.append_nil v)]
  | cons a w ih =>
    rw [← List.singleton_append, ← rightQuotient_rightQuotient]
    exact hN _ ih a

/-- The letters of a word act on the series one after the other, the last one first, and make its
quotient by the word. -/
theorem prod_letterAction (S : List A → M) (w : List A) :
    ((w.map (letterAction K S)).prod ⟨S, self_mem_hankelSpace K S⟩).1 = rightQuotient S w := by
  induction w with
  | nil => exact funext fun v => (congrArg S (List.append_nil v)).symm
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    change rightQuotient ((w.map (letterAction K S)).prod _).1 [a] = _
    rw [ih, rightQuotient_rightQuotient]
    rfl

end General

/-- The dimension of the Hankel space is the rank of the Hankel matrix. -/
theorem rank_hankelSpace [CommRing K] (S : List A → K) : Module.rank K (hankelSpace K S) =
    (Matrix.of fun v w : List A => S (v ++ w)).cRank :=
  rfl

/-! ### Linear representations -/

section Representation

open Matrix

variable [Field K] (S : List A → K)

/-- A series with a linear representation by matrices of size `n`: its Hankel space has finite
dimension, at most `n`. -/
theorem finrank_hankelSpace_le {n : ℕ} (l : Fin n → K) (μ : A → Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) (h : ∀ w, S w = l ⬝ᵥ (w.map μ).prod *ᵥ x) :
    FiniteDimensional K (hankelSpace K S) ∧ finrank K (hankelSpace K S) ≤ n := by
  let T : (Fin n → K) →ₗ[K] List A → K :=
    LinearMap.pi fun v => dotProductBilin K K l ∘ₗ (v.map μ).prod.mulVecLin
  have hT : hankelSpace K S ≤ LinearMap.range T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    refine ⟨(w.map μ).prod *ᵥ x, funext fun v => ?_⟩
    change l ⬝ᵥ (v.map μ).prod *ᵥ (w.map μ).prod *ᵥ x = S (v ++ w)
    rw [h, List.map_append, List.prod_append, mulVec_mulVec]
  exact ⟨Submodule.finiteDimensional_of_le hT, (Submodule.finrank_mono hT).trans
    ((LinearMap.finrank_range_le T).trans_eq (Module.finrank_fin_fun K))⟩

/-- A series whose Hankel space has finite dimension `n` has a linear representation by matrices of
size `n`: the matrices of the letters acting on the Hankel space. -/
theorem exists_representation [FiniteDimensional K (hankelSpace K S)] :
    ∃ (l : Fin (finrank K (hankelSpace K S)) → K)
      (μ : A → Matrix (Fin (finrank K (hankelSpace K S))) (Fin (finrank K (hankelSpace K S))) K)
      (x : Fin (finrank K (hankelSpace K S)) → K), ∀ w, S w = l ⬝ᵥ (w.map μ).prod *ᵥ x := by
  let b := Module.finBasis K (hankelSpace K S)
  let e := LinearMap.toMatrixAlgEquiv b
  refine ⟨fun i => (b i).1 [], fun a => e (letterAction K S a),
    b.repr ⟨S, self_mem_hankelSpace K S⟩, fun w => ?_⟩
  have h : (w.map fun a => e (letterAction K S a)).prod = e (w.map (letterAction K S)).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  rw [h, show e (w.map (letterAction K S)).prod = LinearMap.toMatrix b b _ from rfl,
    LinearMap.toMatrix_mulVec_repr]
  have h2 := congrArg (fun f : hankelSpace K S => f.1 [])
    (b.sum_repr ((w.map (letterAction K S)).prod ⟨S, self_mem_hankelSpace K S⟩))
  simp only [prod_letterAction] at h2
  refine (h2.symm.trans ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A series over a field has a linear representation by matrices exactly when its Hankel space has
finite dimension. -/
theorem finiteDimensional_hankelSpace_iff : FiniteDimensional K (hankelSpace K S) ↔
    ∃ (n : ℕ) (l : Fin n → K) (μ : A → Matrix (Fin n) (Fin n) K) (x : Fin n → K),
      ∀ w, S w = l ⬝ᵥ (w.map μ).prod *ᵥ x :=
  ⟨fun _ => ⟨_, exists_representation K S⟩,
    fun ⟨_, l, μ, x, h⟩ => (finrank_hankelSpace_le K S l μ x h).1⟩

end Representation

/-! ### Examples -/

/-- The series in which every word has the number of its letters `true` as coefficient. -/
def count (w : List Bool) : ℚ :=
  w.count true

/-- The Hankel space of the number of letters `true` has dimension two: it is spanned by this series
and the series with all coefficients `1`. -/
theorem finrank_hankelSpace_count : finrank ℚ (hankelSpace ℚ count) = 2 := by
  have hq : ∀ w, rightQuotient count w = count + (w.count true : ℚ) • fun _ => 1 := fun w =>
    funext fun v => by simp [rightQuotient, count]
  have hs : hankelSpace ℚ count = Submodule.span ℚ (Set.range ![count, fun _ => 1]) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨w, rfl⟩
      rw [hq]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact self_mem_hankelSpace ℚ count
      · have h := Submodule.sub_mem (hankelSpace ℚ count) (Submodule.subset_span ⟨[true], rfl⟩)
          (self_mem_hankelSpace ℚ count)
        rwa [hq, add_sub_cancel_left, List.count_singleton_self, Nat.cast_one, one_smul] at h
  rw [hs, finrank_span_eq_card, Fintype.card_fin]
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 := congrFun h []
  have h1 := congrFun h [true]
  simp [count] at h0 h1
  exact ⟨by linarith, h0⟩

/-- The series of the words `aⁿ bⁿ`: these have the coefficient `1` and all other words `0`. -/
noncomputable def balanced (w : List Bool) : ℚ :=
  open Classical in if ∃ n, w = List.replicate n true ++ List.replicate n false then 1 else 0

/-- The Hankel space of the series of the words `aⁿ bⁿ` has infinite dimension: no representation by
matrices gives this series. -/
theorem not_finiteDimensional_hankelSpace_balanced :
    ¬ FiniteDimensional ℚ (hankelSpace ℚ balanced) := by
  intro h
  have hv : ∀ m n, balanced (List.replicate m true ++ List.replicate n false) =
      if m = n then 1 else 0 := by
    intro m n
    have h : (∃ k, List.replicate m true ++ List.replicate n false =
        List.replicate k true ++ List.replicate k false) ↔ m = n := by
      refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨n, by rw [h]⟩⟩
      have h1 := congrArg (List.count true) hk
      have h2 := congrArg (List.count false) hk
      simp [List.count_replicate] at h1 h2
      exact h1.trans h2.symm
    simp only [balanced, h]
  let f : ℕ → hankelSpace ℚ balanced := fun n =>
    ⟨rightQuotient balanced (List.replicate n false), Submodule.subset_span ⟨_, rfl⟩⟩
  have hf : LinearIndependent ℚ f := by
    refine linearIndependent_iff'.2 fun s g hg m hm => ?_
    have h1 := congrArg (fun f : hankelSpace ℚ balanced => f.1 (List.replicate m true)) hg
    simpa [f, rightQuotient, hv, Finset.sum_apply, hm] using h1
  have := hf.finite_of_isNoetherian
  exact not_finite ℕ

/-! ### Neighbours -/

/-- On the completed free algebra the quotient by a letter is the operator `∂ₖ`, which collects the
words that end with this letter. -/
theorem rightQuotient_coeff [Field K] [DecidableEq A] (a : KV.Ass K A) (k : A) :
    rightQuotient (fun w => KV.Ass.coeff w a) [k] =
      fun w => KV.Ass.coeff w (KV.Ass.partialDeriv k a) :=
  funext fun w => (KV.Ass.coeff_partialDeriv k a w).symm

/-- For languages, series with truth values as coefficients, the quotient by a word is that of
Mathlib, which takes away beginnings, applied to the reversed words. -/
theorem rightQuotient_language (L : Language A) (w : List A) :
    rightQuotient (fun v => v ∈ L) w =
      fun v => v ∈ (L.reverse.leftQuotient w.reverse).reverse := by
  refine funext fun v => propext ?_
  change v ++ w ∈ L ↔ (w.reverse ++ v.reverse).reverse ∈ L
  rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse]

end Published2.WordSeries.HankelSpaceSanity
