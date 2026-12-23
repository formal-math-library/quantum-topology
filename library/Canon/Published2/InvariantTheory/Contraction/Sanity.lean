/-
Tests for the complete contractions by a bilinear form.
-/
import Canon.Published2.InvariantTheory.Contraction
import Canon.Published2.PartitionMap
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.FinCases

/-!
# Tests for `Published2.InvariantTheory.contraction`

* Two points have one matching, whose contraction is the form itself; four points have three.
* The contractions and all forms in their span are invariant under the isometries of the form; with
  an odd number of points the span is zero.
* For the dot product of a free module the value on basis vectors is the Kronecker symbol of the
  partition into pairs.
* For the dot product of the plane the three contractions in four vectors are linearly independent;
  for the determinant of the plane they satisfy the Plücker relation.
-/

namespace Published2.InvariantTheory.ContractionSanity

section General

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [LinearOrder ι] [Fintype ι]
  (B : LinearMap.BilinForm R M)

/-- A set with a perfect matching has an even number of points. -/
theorem even_card (σ : PerfectMatching ι) : Even (Fintype.card ι) := by
  have h := Equiv.Perm.two_dvd_card_support (σ := σ.involutive.toPerm)
    (Equiv.ext fun i => σ.involutive i)
  rwa [show σ.involutive.toPerm.support = Finset.univ from Finset.eq_univ_of_forall fun i =>
    Equiv.Perm.mem_support.2 (σ.partner_ne i), Finset.card_univ, ← even_iff_two_dvd] at h

/-- With an odd number of points there are no contractions. -/
theorem contractionSpan_eq_bot (h : Odd (Fintype.card ι)) : contractionSpan B ι = ⊥ := by
  have : IsEmpty (PerfectMatching ι) := ⟨fun σ => (Nat.not_even_iff_odd.2 h) (even_card σ)⟩
  rw [contractionSpan, Set.range_eq_empty, Submodule.span_empty]

/-- **Invariance**: a map that preserves the form preserves the contractions. -/
theorem contraction_map {g : M →ₗ[R] M} (hg : ∀ x y, B (g x) (g y) = B x y) (σ : PerfectMatching ι)
    (v : ι → M) : contraction B σ (fun i => g (v i)) = contraction B σ v :=
  Finset.prod_congr rfl fun _ _ => hg _ _

/-- All forms in the span of the contractions are invariant. -/
theorem invariant_of_mem_contractionSpan {g : M →ₗ[R] M} (hg : ∀ x y, B (g x) (g y) = B x y)
    {f : MultilinearMap R (fun _ : ι => M) R} (hf : f ∈ contractionSpan B ι) (v : ι → M) :
    f (fun i => g (v i)) = f v := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨σ, rfl⟩ := hf
    exact contraction_map B hg σ v
  | zero => rfl
  | add f f' _ _ h h' => exact congrArg₂ (· + ·) h h'
  | smul c f _ h => exact congrArg (c • ·) h

/-- The matching that a permutation of the points makes of a matching. -/
def conj (τ : Equiv.Perm ι) (σ : PerfectMatching ι) : PerfectMatching ι :=
  ⟨fun i => τ (σ.partner (τ.symm i)), fun i => by simp [σ.involutive (τ.symm i)], fun i h =>
    σ.partner_ne (τ.symm i) (τ.injective (by simpa using h))⟩

/-- For a symmetric form the order of the points does not matter: **permuting the vectors** permutes
the contractions. -/
theorem contraction_comp (hB : ∀ x y, B x y = B y x) (τ : Equiv.Perm ι) (σ : PerfectMatching ι)
    (v : ι → M) : contraction B σ (fun i => v (τ i)) = contraction B (conj τ σ) v := by
  have h1 : contraction B (conj τ σ) v =
      ∏ i with τ i < τ (σ.partner i), B (v (τ i)) (v (τ (σ.partner i))) :=
    (Finset.prod_equiv τ (fun i => by rw [Finset.mem_filter, Finset.mem_filter]; simp [conj])
      (by simp [conj])).symm
  rw [h1]
  change ∏ i with i < σ.partner i, _ = _
  have hσ := σ.involutive
  have hne : ∀ i, ¬ τ i < τ (σ.partner i) → τ (σ.partner i) < τ i := fun i h =>
    lt_of_le_of_ne (not_lt.1 h) fun h' => σ.partner_ne i (τ.injective h')
  have hne' : ∀ i, ¬ i < σ.partner i → σ.partner i < i := fun i h => lt_of_le_of_ne (not_lt.1 h) (σ.partner_ne i)
  refine Finset.prod_nbij' (fun i => if τ i < τ (σ.partner i) then i else σ.partner i)
    (fun i => if i < σ.partner i then i else σ.partner i) ?_ ?_ ?_ ?_ ?_
  · intro i _
    split_ifs with h
    · simpa using h
    · simpa [hσ i] using hne i h
  · intro i _
    split_ifs with h
    · simpa using h
    · simpa [hσ i] using hne' i h
  · intro i hi
    have hi' : i < σ.partner i := by simpa using hi
    split_ifs <;> simp_all [hσ i, not_lt_of_gt hi']
  · intro i hi
    have hi' : τ i < τ (σ.partner i) := by simpa using hi
    split_ifs <;> simp_all [hσ i, not_lt_of_gt hi']
  · intro i _
    dsimp only
    split_ifs
    · rfl
    · rw [hσ i, hB]

/-! ### Few points -/

/-- The matching of two points. -/
def two : PerfectMatching (Fin 2) :=
  ⟨![1, 0], by unfold Function.Involutive; decide, by decide⟩

/-- Two points have only one perfect matching. -/
theorem eq_two (σ : PerfectMatching (Fin 2)) : σ = two := by
  have h : ∀ σ : Fin 2 → Fin 2, (∀ i, σ (σ i) = i) → (∀ i, σ i ≠ i) → σ = ![1, 0] := by decide
  exact PerfectMatching.ext (h σ.partner σ.involutive σ.partner_ne)

/-- The contraction of two points is the bilinear form. -/
theorem contraction_two (σ : PerfectMatching (Fin 2)) (v : Fin 2 → M) :
    contraction B σ v = B (v 0) (v 1) := by
  rw [eq_two σ]
  change ∏ i with i < two.partner i, _ = _
  rw [Finset.prod_filter, Fin.prod_univ_two]
  simp [two]

/-- The three matchings of four points, by the partner of the first point. -/
def four : Fin 3 → PerfectMatching (Fin 4) :=
  ![⟨![1, 0, 3, 2], by unfold Function.Involutive; decide, by decide⟩,
    ⟨![2, 3, 0, 1], by unfold Function.Involutive; decide, by decide⟩,
    ⟨![3, 2, 1, 0], by unfold Function.Involutive; decide, by decide⟩]

/-- Four points have no other perfect matching. -/
theorem exists_eq_four (σ : PerfectMatching (Fin 4)) : ∃ k, σ = four k := by
  have h : ∀ σ : Fin 4 → Fin 4, (∀ i, σ (σ i) = i) → (∀ i, σ i ≠ i) →
      σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] := by
    decide +kernel
  rcases h σ.partner σ.involutive σ.partner_ne with h | h | h
  · exact ⟨0, PerfectMatching.ext h⟩
  · exact ⟨1, PerfectMatching.ext h⟩
  · exact ⟨2, PerfectMatching.ext h⟩

/-- Four points have three perfect matchings. -/
theorem card_four : Nat.card (PerfectMatching (Fin 4)) = 3 := by
  have h : Function.Bijective four :=
    ⟨fun a b hab => (by decide : ∀ a b, (four a).partner 0 = (four b).partner 0 → a = b) a b
      (congrArg (fun σ => σ.partner 0) hab), fun σ => (exists_eq_four σ).imp fun _ h => h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective four h), Nat.card_fin]

/-- The three contractions in four vectors. -/
theorem contraction_four (v : Fin 4 → M) :
    (fun k => contraction B (four k) v) = ![B (v 0) (v 1) * B (v 2) (v 3),
      B (v 0) (v 2) * B (v 1) (v 3), B (v 0) (v 3) * B (v 1) (v 2)] := by
  funext k
  change ∏ i with i < (four k).partner i, _ = _
  rw [Finset.prod_filter, Fin.prod_univ_four]
  fin_cases k <;> simp [four]

end General

/-! ### The dot product -/

section DotProduct

variable {R ι : Type*} [CommRing R] [LinearOrder ι] [Fintype ι]

/-- The partition of the points into the pairs of a matching. -/
def pairs (σ : PerfectMatching ι) : Setoid ι where
  r x y := x = y ∨ σ.partner x = y
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (σ.involutive x)
    · rintro x y z (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (σ.involutive x).symm

/-- The dot product of a free module with basis `κ`. -/
noncomputable def dot (R κ : Type*) [CommRing R] [Fintype κ] [DecidableEq κ] :
    LinearMap.BilinForm R (κ → R) :=
  Matrix.toBilin' 1

open Classical in
/-- On basis vectors the contraction is the **Kronecker symbol** of the partition into pairs. -/
theorem contraction_single {κ : Type*} [Fintype κ] (σ : PerfectMatching ι) (c : ι → κ) :
    contraction (dot R κ) σ (fun i => Pi.single (c i) 1) =
      if PartitionMap.Fits (pairs σ) c then 1 else 0 := by
  have h1 : ∀ a b : κ, dot R κ (Pi.single a 1) (Pi.single b 1) = if a = b then 1 else 0 :=
    fun a b => by rw [dot, Matrix.toBilin'_single, Matrix.one_apply]
  change ∏ i with i < σ.partner i, dot R κ _ _ = _
  simp only [h1, Finset.prod_ite_zero, Finset.prod_const_one]
  refine if_congr ⟨fun h x y hxy => ?_, fun h i _ => h _ _ (Or.inr rfl)⟩ rfl rfl
  rcases hxy with rfl | rfl
  · rfl
  · rcases lt_or_gt_of_ne (σ.partner_ne x) with hx | hx
    · have := h (σ.partner x) (by simpa [σ.involutive x] using hx)
      rw [σ.involutive x] at this
      exact this.symm
    · exact h x (by simpa using hx)

/-- For the dot product of the plane the three contractions in four vectors are linearly
independent, so their span has rank three. -/
theorem linearIndependent_four :
    LinearIndependent R fun k => contraction (dot R (Fin 2)) (four k) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h : ∀ v : Fin 4 → Fin 2 → R, ∑ k, g k * contraction (dot R (Fin 2)) (four k) v = 0 :=
    fun v => by simpa using congrArg (fun f => f v) hg
  have h4 := contraction_four (dot R (Fin 2))
  have hv : ∀ v : Fin 4 → Fin 2 → R, ∀ k, contraction (dot R (Fin 2)) (four k) v =
      ![dot R _ (v 0) (v 1) * dot R _ (v 2) (v 3), dot R _ (v 0) (v 2) * dot R _ (v 1) (v 3),
        dot R _ (v 0) (v 3) * dot R _ (v 1) (v 2)] k := fun v k => congrFun (h4 v) k
  simp only [hv, Fin.sum_univ_three] at h
  have h0 := h ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
  have h1 := h ![![1, 0], ![0, 1], ![1, 0], ![0, 1]]
  have h2 := h ![![1, 0], ![0, 1], ![0, 1], ![1, 0]]
  simp [dot, Matrix.toBilin'_apply] at h0 h1 h2
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

/-- For the determinant of the plane the three contractions satisfy the **Plücker relation**. -/
theorem contraction_det (v : Fin 4 → Fin 2 → R) :
    contraction (Matrix.toBilin' !![0, 1; -1, 0]) (four 0) v -
      contraction (Matrix.toBilin' !![0, 1; -1, 0]) (four 1) v +
        contraction (Matrix.toBilin' !![0, 1; -1, 0]) (four 2) v = 0 := by
  have hv : ∀ k, contraction (Matrix.toBilin' (!![0, 1; -1, 0] : Matrix _ _ R)) (four k) v = _ :=
    fun k => congrFun (contraction_four _ v) k
  rw [hv, hv, hv]
  simp [Matrix.toBilin'_apply]
  ring

end DotProduct

end Published2.InvariantTheory.ContractionSanity
