/-
Tests of the Bratteli diagram of a tower of finite-dimensional semisimple algebras.
-/
import Canon.Subfactor.BratteliDiagram
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Canon.Lemmas.Subfactor.BratteliVectors

/-!
# Tests for Bratteli diagrams

* The tower `ℂ ⊆ ℂ × M₂(ℂ) = ℂ × M₂(ℂ) = ⋯` has one vertex below and two above, joined by one
  edge and by two edges; above, each vertex goes on to itself by one edge.
* The dimension `4` is not the number of edges, nor are both numbers `1`, and `ℂ ⊆ ℂ` is one
  edge, not two.
* In general the inclusion matrix sends the sizes of the summands to the sizes one level up; the
  inclusion of `M₂(ℂ)` in `M₄(ℂ)` by diagonal blocks is two edges.
* One label for two summands, two labels for one summand, a decreasing tower and a tower that
  is not semisimple have no such diagram, and neither has an infinite-dimensional tower.
-/

noncomputable section

namespace Subfactor

namespace BratteliDiagramSanity

/-- The algebra `ℂ × M₂(ℂ)`. -/
abbrev M : Type := ℂ × Matrix (Fin 2) (Fin 2) ℂ

/-- The scalars, and from the first level on the whole algebra. -/
def tower : ℕ → Subalgebra ℂ M
  | 0 => ⊥
  | _ + 1 => ⊤

/-- One label below, two above. -/
def labels : ℕ → Set (Fin 3)
  | 0 => {0}
  | _ + 1 => {1, 2}

/-- One edge and two edges from below; one edge from each vertex above to itself. -/
def edges : Fin 3 → Fin 3 → ℕ :=
  ![![0, 1, 2], ![0, 1, 0], ![0, 0, 1]]

/-- The units of the simple summands. -/
def units : ℕ → Fin 3 → M
  | 0 => ![1, 0, 0]
  | _ + 1 => ![0, (1, 0), (0, 1)]

/-- A central idempotent matrix is `0` or `1`. -/
theorem matrix_eq_zero_or_one {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = P)
    (hc : ∀ N, P * N = N * P) : P = 0 ∨ P = 1 := by
  have e1 := congrFun (congrFun (hc !![0, 1; 0, 0]) 0) 1
  have e2 := congrFun (congrFun (hc !![0, 1; 0, 0]) 0) 0
  have e3 := congrFun (congrFun (hc !![0, 0; 1, 0]) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  have h00 : P 0 0 * P 0 0 = P 0 0 := by
    have h := congrFun (congrFun hP 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, e3] at h
    exact h
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h00 with h | h
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp_all
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp_all

/-- The primitive central idempotents of the whole algebra are the units of its two factors. -/
theorem isPrimitiveCentralIdempotent_top_iff {c : M} :
    IsPrimitiveCentralIdempotent (⊤ : Subalgebra ℂ M) c ↔ c = (1, 0) ∨ c = (0, 1) := by
  constructor
  · rintro ⟨-, hc0, hcc, hcen, hmin⟩
    have hmat : c.2 = 0 ∨ c.2 = 1 :=
      matrix_eq_zero_or_one (by simpa using congrArg Prod.snd hcc) fun N => by
        simpa using congrArg Prod.snd (hcen (0, N) trivial)
    have hone : c.1 = 0 ∨ c.1 = 1 := IsIdempotentElem.iff_eq_zero_or_one.1
      (by simpa [IsIdempotentElem] using congrArg Prod.fst hcc)
    rcases hone with h | h <;> rcases hmat with h' | h'
    · exact absurd (Prod.ext h h') hc0
    · exact Or.inr (Prod.ext h h')
    · exact Or.inl (Prod.ext h h')
    · exfalso
      have h₁ := hmin (1, 0) trivial (by ext <;> simp) (fun a _ => by ext <;> simp)
      simp [Prod.ext_iff, h, h'] at h₁
  · rintro (rfl | rfl)
    · refine ⟨trivial, by simp [Prod.ext_iff], by ext <;> simp, fun a _ => by ext <;> simp,
        fun q _ hq _ => ?_⟩
      have h' : q.1 * q.1 = q.1 := by simpa using congrArg Prod.fst hq
      rcases IsIdempotentElem.iff_eq_zero_or_one.1 h' with h0 | h0
      · left; ext <;> simp [h0]
      · right; ext <;> simp [h0]
    · refine ⟨trivial, by simp [Prod.ext_iff], by ext <;> simp, fun a _ => by ext <;> simp,
        fun q _ hq hqc => ?_⟩
      rcases matrix_eq_zero_or_one (by simpa using congrArg Prod.snd hq)
        (fun N => by simpa using congrArg Prod.snd (hqc (0, N) trivial)) with h | h
      · left; ext <;> simp [h]
      · right; ext <;> simp [h]

/-- The scalars have one primitive central idempotent. -/
theorem isPrimitiveCentralIdempotent_bot_iff {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B]
    {c : B} : IsPrimitiveCentralIdempotent (⊥ : Subalgebra ℂ B) c ↔ c = 1 := by
  constructor
  · rintro ⟨hc, hc0, hcc, -, -⟩
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hc
    have h' : a * a = a := (algebraMap ℂ B).injective (by rw [map_mul, hcc])
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h' with rfl | rfl
    · exact absurd (map_zero _) hc0
    · exact map_one _
  · rintro rfl
    refine ⟨one_mem _, one_ne_zero, one_mul 1, fun a _ => by simp, fun q hq hqq _ => ?_⟩
    obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 hq
    have h' : a * a = a := (algebraMap ℂ B).injective (by rw [map_mul, hqq])
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 h' with rfl | rfl <;> simp

/-- The scalars are semisimple. -/
theorem isSemisimpleRing_bot {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B] :
    IsSemisimpleRing (⊥ : Subalgebra ℂ B) :=
  (Algebra.botEquivOfInjective (algebraMap ℂ B).injective).symm.toRingEquiv.isSemisimpleRing

/-- The algebra `ℂ × M₂(ℂ)` is semisimple. -/
theorem isSemisimpleRing_M : IsSemisimpleRing M := inferInstance

/-- The dimension of `f S g`. -/
def corner (S : Subalgebra ℂ M) (f g : M) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ ((fun a => f * a * g) '' (S : Set M)))

/-- The factor `ℂ` has dimension one, the factor `M₂(ℂ)` dimension four. -/
theorem corner_top :
    corner ⊤ (1, 0) (1, 0) = 1 ∧ corner ⊤ (0, 1) (0, 1) = 4 := by
  constructor
  · have h : ((fun a => ((1, 0) : M) * a * (1, 0)) '' ((⊤ : Subalgebra ℂ M) : Set M)) =
        (LinearMap.range (LinearMap.inl ℂ ℂ (Matrix (Fin 2) (Fin 2) ℂ)) : Set M) := by
      ext x
      constructor
      · rintro ⟨a, -, rfl⟩; exact ⟨a.1, by ext <;> simp⟩
      · rintro ⟨a, rfl⟩; exact ⟨(a, 0), trivial, by ext <;> simp⟩
    rw [corner, h, Submodule.span_eq, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
      Module.finrank_self]
  · have h : ((fun a => ((0, 1) : M) * a * (0, 1)) '' ((⊤ : Subalgebra ℂ M) : Set M)) =
        (LinearMap.range (LinearMap.inr ℂ ℂ (Matrix (Fin 2) (Fin 2) ℂ)) : Set M) := by
      ext x
      constructor
      · rintro ⟨a, -, rfl⟩; exact ⟨a.2, by ext <;> simp⟩
      · rintro ⟨a, rfl⟩; exact ⟨(0, a), trivial, by ext <;> simp⟩
    rw [corner, h, Submodule.span_eq, LinearMap.finrank_range_of_inj LinearMap.inr_injective,
      Module.finrank_matrix]
    simp

/-- For a minimal idempotent `e` the algebra `e S e` is a line. -/
theorem corner_self {S : Subalgebra ℂ M} {e : M} (he : IsMinimalIdempotent S e) :
    corner S e e = 1 := by
  obtain ⟨hmem, he0, hee, hmin⟩ := he
  have h : Submodule.span ℂ ((fun a => e * a * e) '' (S : Set M)) = ℂ ∙ e := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨c, hc⟩ := hmin a ha
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨1, one_mem S, by simp [hee]⟩
  rw [corner, h, finrank_span_singleton he0]

/-- Nothing is cut out by zero. -/
theorem corner_zero (S : Subalgebra ℂ M) (g : M) : corner S 0 g = 0 := by
  have h : Submodule.span ℂ ((fun a => (0 : M) * a * g) '' (S : Set M)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨a, -, rfl⟩
    simp
  rw [corner, h, finrank_bot]

/-- The diagram of `ℂ ⊆ ℂ × M₂(ℂ) = ⋯`: one edge to the factor `ℂ`, two to `M₂(ℂ)`. -/
theorem isBratteliDiagram_tower : IsBratteliDiagram tower labels edges := by
  refine ⟨fun n => ?_, fun n => ⟨FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (tower n)), ?_⟩, units, fun n x hx => ?_, fun n => ?_,
    fun n c hc => ?_, fun n x hx y hy e he hex => ?_⟩
  · cases n with
    | zero => exact bot_le
    | succ n => exact le_rfl
  · cases n with
    | zero => exact isSemisimpleRing_bot
    | succ n =>
      have : IsSemisimpleRing M := isSemisimpleRing_M
      exact (Subalgebra.topEquiv (R := ℂ) (A := M)).symm.toRingEquiv.isSemisimpleRing
  · cases n with
    | zero =>
      obtain rfl : x = 0 := hx
      exact isPrimitiveCentralIdempotent_bot_iff.2 rfl
    | succ n =>
      rcases hx with rfl | rfl
      · exact isPrimitiveCentralIdempotent_top_iff.2 (Or.inl rfl)
      · exact isPrimitiveCentralIdempotent_top_iff.2 (Or.inr rfl)
  · cases n with
    | zero =>
      intro x hx y hy _
      exact (Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm
    | succ n =>
      rintro x (rfl | rfl) y (rfl | rfl) h <;> simp_all [units, Prod.ext_iff]
  · cases n with
    | zero => exact ⟨0, rfl, (isPrimitiveCentralIdempotent_bot_iff.1 hc).symm⟩
    | succ n =>
      rcases isPrimitiveCentralIdempotent_top_iff.1 hc with rfl | rfl
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨2, Or.inr rfl, rfl⟩
  · cases n with
    | zero =>
      obtain rfl : x = 0 := hx
      have he1 : e = 1 := by
        obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 he.1
        have h' : a * a = a := (algebraMap ℂ M).injective (by rw [map_mul, he.2.2.1])
        rcases IsIdempotentElem.iff_eq_zero_or_one.1 h' with rfl | rfl
        · exact absurd (map_zero _) he.2.1
        · exact map_one _
      subst he1
      show corner (tower (0 + 1)) (1 * units (0 + 1) y) (units (0 + 1) y * 1) = _
      rw [one_mul, mul_one]
      rcases hy with rfl | rfl
      · exact corner_top.1
      · exact corner_top.2
    | succ n =>
      have hcomm : units (n + 1) x * e = e * units (n + 1) x := by
        rcases hx with rfl | rfl <;> ext <;> simp [units]
      show corner (tower (n + 1 + 1)) (e * units (n + 1) y) (units (n + 1) y * e) = _
      have hzero : units (n + 1) x * units (n + 1) y = 0 → e * units (n + 1) y = 0 := fun hz => by
        rw [← hex, mul_assoc, hz, mul_zero]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [hcomm, hex]; exact corner_self he
      · rw [hzero (by ext <;> simp [units]), corner_zero]; rfl
      · rw [hzero (by ext <;> simp [units]), corner_zero]; rfl
      · rw [hcomm, hex]; exact corner_self he

/-- The number of edges is not the dimension `4` of the corner, and is not `1` for both
factors. -/
theorem not_isBratteliDiagram_edges :
    (¬ IsBratteliDiagram tower labels ![![0, 1, 4], ![0, 1, 0], ![0, 0, 1]]) ∧
      ¬ IsBratteliDiagram tower labels ![![0, 1, 1], ![0, 1, 0], ![0, 0, 1]] := by
  have key : ∀ m, IsBratteliDiagram tower labels m →
      (m 0 1 ^ 2 = 4 ∨ m 0 2 ^ 2 = 4) ∧ (m 0 2 ^ 2 = 1 ∨ m 0 2 ^ 2 = 4) := by
    intro m ⟨_, _, p, hp, hinj, honto, hm⟩
    have hp0 : p 0 0 = 1 := isPrimitiveCentralIdempotent_bot_iff.1 (hp 0 0 rfl)
    have hcor : ∀ y ∈ labels 1,
        (p 1 y = (1, 0) ∧ m 0 y ^ 2 = 1) ∨ (p 1 y = (0, 1) ∧ m 0 y ^ 2 = 4) := by
      intro y hy
      have := hm 0 0 rfl y hy 1
        ⟨one_mem _, one_ne_zero, one_mul 1, fun a ha => by
          obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 ha
          exact ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩⟩ (by rw [hp0, one_mul])
      change corner (tower 1) (1 * p 1 y) (p 1 y * 1) = _ at this
      rw [one_mul, mul_one] at this
      rcases isPrimitiveCentralIdempotent_top_iff.1 (hp 1 y hy) with h | h
      · exact Or.inl ⟨h, by rw [h] at this; exact this.symm.trans corner_top.1⟩
      · exact Or.inr ⟨h, by rw [h] at this; exact this.symm.trans corner_top.2⟩
    obtain ⟨z, hz, hpz⟩ := honto 1 (0, 1) (isPrimitiveCentralIdempotent_top_iff.2 (Or.inr rfl))
    have hz4 : m 0 z ^ 2 = 4 := by
      rcases hcor z hz with ⟨h, -⟩ | ⟨-, h⟩
      · simp [hpz, Prod.ext_iff] at h
      · exact h
    refine ⟨?_, (hcor 2 (Or.inr rfl)).imp And.right And.right⟩
    rcases hz with rfl | rfl
    · exact Or.inl hz4
    · exact Or.inr hz4
  constructor <;> intro h <;> have := key _ h <;> simp at this

/-- One label cannot stand for both summands. -/
theorem not_isBratteliDiagram_one_label :
    ¬ IsBratteliDiagram (fun _ => (⊤ : Subalgebra ℂ M)) (fun _ => {()}) fun _ _ => 1 := by
  rintro ⟨-, -, p, -, -, honto, -⟩
  obtain ⟨x, -, hx⟩ := honto 0 (1, 0) (isPrimitiveCentralIdempotent_top_iff.2 (Or.inl rfl))
  obtain ⟨y, -, hy⟩ := honto 0 (0, 1) (isPrimitiveCentralIdempotent_top_iff.2 (Or.inr rfl))
  have h := hx.symm.trans hy
  simp [Prod.ext_iff] at h

/-- The tower of the scalars has one vertex on every level, not two. -/
theorem not_isBratteliDiagram_two_labels :
    ¬ IsBratteliDiagram (fun _ => (⊥ : Subalgebra ℂ ℂ)) (fun _ => (Set.univ : Set Bool))
      fun _ _ => 1 := by
  rintro ⟨-, -, p, hp, hinj, -, -⟩
  have h : ∀ b : Bool, p 0 b = 1 := fun b =>
    isPrimitiveCentralIdempotent_bot_iff.1 (hp 0 b trivial)
  exact Bool.noConfusion (hinj 0 trivial trivial ((h false).trans (h true).symm))

/-- The inclusion `ℂ ⊆ ℂ` is one edge, not two. -/
theorem not_isBratteliDiagram_two_edges :
    ¬ IsBratteliDiagram (fun _ => (⊥ : Subalgebra ℂ ℂ))
      (fun n => if n = 0 then ({0} : Set (Fin 2)) else {1}) ![![1, 2], ![1, 1]] := by
  rintro ⟨-, -, p, hp, -, -, hm⟩
  have h0 : p 0 0 = 1 := isPrimitiveCentralIdempotent_bot_iff.1 (hp 0 0 rfl)
  have h1 : p (0 + 1) 1 = 1 := isPrimitiveCentralIdempotent_bot_iff.1 (hp (0 + 1) 1 rfl)
  have hmin : IsMinimalIdempotent (⊥ : Subalgebra ℂ ℂ) 1 :=
    ⟨one_mem _, one_ne_zero, one_mul 1, fun a _ => ⟨a, by simp⟩⟩
  have h := hm 0 0 rfl 1 rfl 1 hmin (by rw [h0, one_mul])
  have hle : Module.finrank ℂ (Submodule.span ℂ
      ((fun a => 1 * p (0 + 1) 1 * a * (p (0 + 1) 1 * 1)) '' ((⊥ : Subalgebra ℂ ℂ) : Set ℂ))) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self ℂ).le
  rw [h] at hle
  simp at hle

/-- A decreasing tower has no diagram. -/
theorem not_isBratteliDiagram_decreasing :
    ¬ ∃ (V : ℕ → Set (Fin 2)) (mult : Fin 2 → Fin 2 → ℕ), IsBratteliDiagram
      (fun n => if n = 0 then (⊤ : Subalgebra ℂ (ℂ × ℂ)) else ⊥) V mult := by
  rintro ⟨V, mult, h, -⟩
  have h01 : ((1, 0) : ℂ × ℂ) ∈ (⊥ : Subalgebra ℂ (ℂ × ℂ)) := by
    simpa using h 0 (x := ((1, 0) : ℂ × ℂ)) (by simp)
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 h01
  simp [Prod.ext_iff] at ha
  exact one_ne_zero (ha.1.symm.trans ha.2)

/-- An algebra with a nonzero nilpotent central element has no diagram. -/
theorem not_isBratteliDiagram_dualNumber :
    ¬ ∃ (V : ℕ → Set Unit) (mult : Unit → Unit → ℕ),
      IsBratteliDiagram (fun _ => (⊤ : Subalgebra ℂ (DualNumber ℂ))) V mult := by
  rintro ⟨V, mult, -, h, -⟩
  have : IsSemisimpleRing (DualNumber ℂ) :=
    haveI := (h 0).2
    (Subalgebra.topEquiv (R := ℂ) (A := DualNumber ℂ)).toRingEquiv.isSemisimpleRing
  have hnil : IsNilpotent (DualNumber.eps : DualNumber ℂ) :=
    ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have h0 : (DualNumber.eps : DualNumber ℂ) = 0 := IsReduced.eq_zero _ hnil
  simpa using congrArg TrivSqZeroExt.snd h0

/-- An infinite-dimensional semisimple algebra, the field of rational functions, has no
diagram. -/
theorem not_isBratteliDiagram_infinite :
    ¬ ∃ (V : ℕ → Set Unit) (mult : Unit → Unit → ℕ),
      IsBratteliDiagram (fun _ => (⊤ : Subalgebra ℂ (RatFunc ℂ))) V mult := by
  rintro ⟨V, mult, -, h, -⟩
  have := (h 0).1
  have : FiniteDimensional ℂ (RatFunc ℂ) :=
    Module.Finite.equiv (Subalgebra.topEquiv (R := ℂ) (A := RatFunc ℂ)).toLinearEquiv
  have : FiniteDimensional ℂ (Polynomial ℂ) :=
    Module.Finite.of_injective
      (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (RatFunc ℂ)).toLinearMap
      (RatFunc.algebraMap_injective ℂ)
  exact Polynomial.not_finite ‹_›

/-- The sizes of the simple summands of one level give those of the next: `b y` is the sum of
`a x` times the number of edges from `x` to `y`, so the transpose of the inclusion matrix sends
`a` to `b`. -/
theorem dimension_vectors {B : Type*} [Ring B] [Algebra ℂ B] {ι : Type*}
    {A : ℕ → Subalgebra ℂ B} {V : ℕ → Set ι} {mult : ι → ι → ℕ}
    (h : IsBratteliDiagram A V mult) (n : ℕ) :
    ∃ (k l : ℕ) (x : Fin k → ι) (y : Fin l → ι) (a : Fin k → ℕ) (b : Fin l → ℕ),
      Function.Injective x ∧ Set.range x = V n ∧ Function.Injective y ∧
        Set.range y = V (n + 1) ∧ (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
        Module.finrank ℂ (A n) = ∑ i, a i ^ 2 ∧ Module.finrank ℂ (A (n + 1)) = ∑ j, b j ^ 2 ∧
        ∀ j, b j = ∑ i, a i * mult (x i) (y j) :=
  h.exists_dimension_vectors n

open scoped Kronecker

/-- The square matrices of size four, as two by two blocks. -/
abbrev M₄ : Type := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- A matrix of size two repeated in two diagonal blocks. -/
def block : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] M₄ where
  toFun X := X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' X Y := Matrix.add_kronecker X Y _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker,
      Matrix.one_kronecker_one]

/-- Repeating a block loses nothing. -/
theorem block_injective : Function.Injective block := fun X Y h => by
  ext i j
  simpa [block] using congrFun (congrFun h (i, 0)) (j, 0)

/-- The two by two matrices in diagonal blocks, then all matrices of size four. -/
def blockTower : ℕ → Subalgebra ℂ M₄
  | 0 => block.range
  | _ + 1 => ⊤

/-- One vertex on each level, `0` below and `1` above. -/
def blockLabels : ℕ → Set (Fin 2)
  | 0 => {0}
  | _ + 1 => {1}

/-- The unit is the one primitive central idempotent of an algebra whose centre has no other
idempotent. -/
theorem isPrimitiveCentralIdempotent_one {B : Type*} [Ring B] [Algebra ℂ B] [Nontrivial B]
    (A : Subalgebra ℂ B)
    (h : ∀ q ∈ A, q * q = q → (∀ a ∈ A, q * a = a * q) → q = 0 ∨ q = 1) {c : B} :
    IsPrimitiveCentralIdempotent A c ↔ c = 1 := by
  refine ⟨fun ⟨hc, h0, hcc, hcc', _⟩ => (h c hc hcc hcc').resolve_left h0, ?_⟩
  rintro rfl
  refine ⟨one_mem _, one_ne_zero, one_mul 1, fun a _ => by simp, fun q hq hqq hqc => ?_⟩
  rcases h q hq hqq hqc with rfl | rfl <;> simp

/-- A central idempotent among all matrices is `0` or `1`. -/
theorem eq_zero_or_one_of_central {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : P * P = P) (hc : ∀ N, P * N = N * P) : P = 0 ∨ P = 1 := by
  cases isEmpty_or_nonempty n
  · exact Or.inl (Subsingleton.elim _ _)
  obtain ⟨c, rfl⟩ := Matrix.mem_range_scalar_of_commute_single (M := P) fun a b _ => (hc _).symm
  rw [← map_mul, Matrix.scalar_inj] at hP
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 hP with rfl | rfl
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_one _)

/-- No level of the blocks in the matrices of size four has a central idempotent but `0` and
`1`. -/
theorem central_blockTower (n : ℕ) : ∀ q ∈ blockTower n, q * q = q →
    (∀ a ∈ blockTower n, q * a = a * q) → q = 0 ∨ q = 1 := by
  intro q hq hqq hqc
  cases n with
  | zero =>
    obtain ⟨Q, rfl⟩ := hq
    change block Q * block Q = block Q at hqq
    rcases eq_zero_or_one_of_central (block_injective (by rw [map_mul, hqq]))
        (fun N => block_injective (by
          rw [map_mul, map_mul]; exact hqc _ ⟨N, rfl⟩)) with rfl | rfl
    · exact Or.inl (map_zero block)
    · exact Or.inr (map_one block)
  | succ n => exact eq_zero_or_one_of_central hqq fun N => hqc N trivial

/-- In `M₂(ℂ) ⊆ M₄(ℂ) = M₄(ℂ) = ⋯` the first summand occurs twice in the second: a minimal
idempotent of the blocks has trace two among the matrices of size four. -/
theorem isBratteliDiagram_block : IsBratteliDiagram blockTower blockLabels ![![0, 2], ![0, 1]] := by
  have hpc : ∀ n c, IsPrimitiveCentralIdempotent (blockTower n) c ↔ c = 1 :=
    fun n _ => isPrimitiveCentralIdempotent_one _ (central_blockTower n)
  -- the trace of a minimal idempotent of the whole matrix algebra is one
  have htr : ∀ {m : Type} [Fintype m] [DecidableEq m] (e : Matrix m m ℂ),
      IsMinimalIdempotent ⊤ e → e.trace = 1 := by
    intro m _ _ e ⟨_, he0, hee, hmin⟩
    have hline : Submodule.span ℂ (Set.range fun X => e * X * e) = ℂ ∙ e := by
      refine le_antisymm (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨X, rfl⟩
        obtain ⟨c, hc⟩ := hmin X trivial
        exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨1, by simp [hee]⟩
    have h := Matrix.finrank_span_corner e hee
    rw [hline, finrank_span_singleton he0] at h
    obtain ⟨t, ht⟩ := Matrix.exists_natCast_eq_trace e hee
    rw [ht] at h ⊢
    have h' : t ^ 2 = 1 := by exact_mod_cast h.symm
    simpa using h'
  refine ⟨fun n => ?_, fun n => ⟨FiniteDimensional.finiteDimensional_submodule
      (Subalgebra.toSubmodule (blockTower n)), ?_⟩, fun _ _ => 1,
    fun n x _ => (hpc n 1).2 rfl, fun n => ?_, fun n c hc => ?_,
    fun n x hx y hy e he _ => ?_⟩
  · cases n with
    | zero => exact le_top
    | succ n => exact le_rfl
  · cases n with
    | zero => exact (AlgEquiv.ofInjective block block_injective).toRingEquiv.isSemisimpleRing
    | succ n =>
      exact (Subalgebra.topEquiv (R := ℂ) (A := M₄)).symm.toRingEquiv.isSemisimpleRing
  · cases n <;>
      exact fun x hx y hy _ =>
        (Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm
  · cases n with
    | zero => exact ⟨0, rfl, ((hpc 0 c).1 hc).symm⟩
    | succ n => exact ⟨1, rfl, ((hpc _ c).1 hc).symm⟩
  · have hset : (fun a => e * 1 * a * (1 * e)) '' (blockTower (n + 1) : Set M₄) =
        Set.range fun X => e * X * e := by
      simp [blockTower, Set.image_univ]
    rw [hset]
    have hsq : (Module.finrank ℂ (Submodule.span ℂ (Set.range fun X => e * X * e)) : ℂ) =
        e.trace ^ 2 := Matrix.finrank_span_corner e he.2.2.1
    cases n with
    | zero =>
      obtain rfl : x = 0 := hx
      obtain rfl : y = 1 := hy
      obtain ⟨⟨X, rfl⟩, he0, hee, hmin⟩ := he
      have hX : IsMinimalIdempotent ⊤ X := by
        refine ⟨trivial, fun h => he0 (by rw [h]; exact map_zero block),
          block_injective ((map_mul block X X).trans hee), fun N _ => ?_⟩
        obtain ⟨c, hc⟩ := hmin (block N) ⟨N, rfl⟩
        exact ⟨c, block_injective (by rw [map_mul, map_mul, map_smul]; exact hc)⟩
      have h2 : (block X).trace = 2 := by
        simp [block, Matrix.trace_kronecker, htr X hX]
      change (_ : ℂ) = (block X).trace ^ 2 at hsq
      rw [h2] at hsq
      exact_mod_cast hsq
    | succ n =>
      obtain rfl : x = 1 := hx
      obtain rfl : y = 1 := hy
      rw [htr e he] at hsq
      exact_mod_cast hsq

/-- For the blocks two edges are forced: four is twice two. -/
theorem mult_block {ι : Type*} {V : ℕ → Set ι} {mult : ι → ι → ℕ}
    (h : IsBratteliDiagram blockTower V mult) :
    ∀ x ∈ V 0, ∀ y ∈ V 1, mult x y = 2 := by
  obtain ⟨k, l, x, y, a, b, hx, hxV, hy, hyV, ha, hb, hA, hA', hab⟩ := dimension_vectors h 0
  obtain ⟨_, _, p, hp, hinj, -, -⟩ := h
  have h0 : ∀ n, ∀ z ∈ V n, p n z = 1 := fun n z hz =>
    (isPrimitiveCentralIdempotent_one _ (central_blockTower n)).1 (hp n z hz)
  have hk : Subsingleton (Fin k) := ⟨fun i j => hx <| hinj 0 (hxV ▸ ⟨i, rfl⟩) (hxV ▸ ⟨j, rfl⟩)
    ((h0 0 _ (hxV ▸ ⟨i, rfl⟩)).trans (h0 0 _ (hxV ▸ ⟨j, rfl⟩)).symm)⟩
  have hl : Subsingleton (Fin l) := ⟨fun i j => hy <| hinj 1 (hyV ▸ ⟨i, rfl⟩) (hyV ▸ ⟨j, rfl⟩)
    ((h0 1 _ (hyV ▸ ⟨i, rfl⟩)).trans (h0 1 _ (hyV ▸ ⟨j, rfl⟩)).symm)⟩
  intro u hu v hv
  rw [← hxV] at hu
  rw [← hyV] at hv
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨j, rfl⟩ := hv
  have hA2 : a i ^ 2 = 4 := by
    rw [Fintype.sum_subsingleton _ i,
      show Module.finrank ℂ (blockTower 0) = 4 from
        (AlgEquiv.ofInjective block block_injective).toLinearEquiv.finrank_eq.symm.trans
          (by simp [Module.finrank_matrix])] at hA
    exact hA.symm
  have hB2 : b j ^ 2 = 16 := by
    rw [Fintype.sum_subsingleton _ j,
      show Module.finrank ℂ (blockTower (0 + 1)) = 16 from
        ((Subalgebra.topEquiv (R := ℂ) (A := M₄)).toLinearEquiv.finrank_eq).trans
          (by simp [Module.finrank_matrix])] at hA'
    exact hA'.symm
  have h' := hab j
  rw [Fintype.sum_subsingleton _ i] at h'
  have hai : a i = 2 := Nat.pow_left_injective two_ne_zero (hA2.trans (by norm_num))
  have hbj : b j = 4 := Nat.pow_left_injective two_ne_zero (hB2.trans (by norm_num))
  rw [hai, hbj] at h'
  omega

end BratteliDiagramSanity

end Subfactor

end
