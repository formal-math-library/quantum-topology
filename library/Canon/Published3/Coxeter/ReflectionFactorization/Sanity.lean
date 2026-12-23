import Canon.Lemmas.GarsideBaxter.Artin.IncreasingFactorization
import Canon.Published3.Coxeter.ReflectionFactorization

/-!
# Tests for reduced reflection factorisations

* A reduced factorisation is a shortest list of reflections with the given product; every element
  has one.  Examples: the identity, a reflection, a product of two simple reflections.
* The list `[s_i, s_j, s_i]` is not reduced.
* The reflections below `u` are the first letters of the reduced factorisations of `u`.  Below a
  reflection there is only the reflection itself.
-/

namespace Published3.Coxeter.ReflectionFactorizationSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-! ### Reduced factorisations -/

/-- A reduced factorisation is a shortest list of reflections with the given product. -/
theorem isReducedFactorization_iff {u : W} {l : List W} :
    IsReducedFactorization cs u l ↔ ((∀ t ∈ l, cs.IsReflection t) ∧ l.prod = u) ∧
      ∀ l' : List W, (∀ t ∈ l', cs.IsReflection t) → l'.prod = u → l.length ≤ l'.length := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun l' h h' => ?_⟩
    rw [h3, ← h']
    exact GarsideBaxter.reflectionLength_prod_le cs h
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, le_antisymm ?_ ?_⟩
    · obtain ⟨l', hl, ht, hu⟩ := GarsideBaxter.exists_minimal_reflection_word cs u
      exact hl ▸ h3 l' ht hu
    · exact h2 ▸ GarsideBaxter.reflectionLength_prod_le cs h1

/-- Every element has a reduced factorisation. -/
theorem exists_isReducedFactorization (cs : CoxeterSystem M W) (u : W) :
    ∃ l, IsReducedFactorization cs u l := by
  obtain ⟨l, h1, h2, h3⟩ := GarsideBaxter.exists_isReducedFactorization cs u
  exact ⟨l, h1, h2, h3⟩

/-- The empty list is a reduced factorisation of the identity, and of no other element. -/
theorem isReducedFactorization_nil {u : W} : IsReducedFactorization cs u [] ↔ u = 1 := by
  simp [isReducedFactorization_iff, eq_comm]

/-- A list with one entry is a reduced factorisation exactly if the entry is a reflection. -/
theorem isReducedFactorization_singleton {t : W} :
    IsReducedFactorization cs t [t] ↔ cs.IsReflection t :=
  ⟨fun h => (isReducedFactorization_iff.1 h).1.1 t (by simp), fun h =>
    ⟨by simpa using h, by simp, by simp [GarsideBaxter.reflectionLength_of_isReflection h]⟩⟩

/-- A product of two different simple reflections is not a product of fewer reflections. -/
theorem isReducedFactorization_pair {i j : B} (h : cs.simple i ≠ cs.simple j) :
    IsReducedFactorization cs (cs.simple i * cs.simple j) [cs.simple i, cs.simple j] := by
  refine isReducedFactorization_iff.2 ⟨⟨by simp [cs.isReflection_simple], by simp⟩, ?_⟩
  rintro (_ | ⟨t, _ | ⟨t', l⟩⟩) hl hp
  · refine absurd ?_ h
    rw [← cs.inv_simple j]
    exact eq_inv_of_mul_eq_one_left (by simpa using hp.symm)
  · have ht : cs.IsReflection t := hl t (by simp)
    have h1 := ht.odd_length
    have h2 := cs.length_mul_mod_two (cs.simple i) (cs.simple j)
    rw [← hp, List.prod_singleton, cs.length_simple, cs.length_simple] at h2
    rw [Nat.odd_iff] at h1
    omega
  · simp

/-- The list `[s_i, s_j, s_i]` is not reduced: its product is a reflection. -/
theorem not_isReducedFactorization_triple (i j : B) :
    ¬ IsReducedFactorization cs (cs.simple i * cs.simple j * cs.simple i)
      [cs.simple i, cs.simple j, cs.simple i] := fun h => by
  have := (isReducedFactorization_iff.1 h).2 [cs.simple i * cs.simple j * cs.simple i]
    (by simpa using (cs.isReflection_simple j).conj (cs.simple i)) (by simp)
  simp at this

/-! ### The reflections below an element -/

/-- A reflection `t` lies below `u` exactly if `t u` is a product of fewer reflections than `u`. -/
theorem isReflectionBelow_iff_length {u t : W} :
    IsReflectionBelow cs u t ↔ cs.IsReflection t ∧
      GarsideBaxter.reflectionLength cs (t * u) + 1 = GarsideBaxter.reflectionLength cs u := by
  refine and_congr_right fun h => ?_
  rw [GarsideBaxter.mem_reflectionInterval, GarsideBaxter.reflectionLength_of_isReflection h, h.inv,
    add_comm]

/-- The reflections below `u` are the first letters of the reduced factorisations of `u`. -/
theorem isReflectionBelow_iff_exists {u t : W} :
    IsReflectionBelow cs u t ↔ ∃ l, IsReducedFactorization cs u (t :: l) := by
  rw [isReflectionBelow_iff_length]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨l, hl⟩ := GarsideBaxter.exists_isReducedFactorization cs (t * u)
    obtain ⟨h1, h2, h3⟩ := GarsideBaxter.IsReflectionBelow.cons ⟨h, h'⟩ hl
    exact ⟨l, h1, h2, h3⟩
  · rintro ⟨l, h1, h2, h3⟩
    obtain ⟨h, h'⟩ := (GarsideBaxter.IsReducedFactorization.cons ⟨h1, h2, h3⟩).1
    exact ⟨h, h'⟩

/-- Only the reflection itself lies below a reflection. -/
theorem isReflectionBelow_of_isReflection {t s : W} (ht : cs.IsReflection t) :
    IsReflectionBelow cs t s ↔ s = t := by
  refine ⟨fun h => ?_, ?_⟩
  · have h2 := (isReflectionBelow_iff_length.1 h).2
    rw [GarsideBaxter.reflectionLength_of_isReflection ht, Nat.add_eq_right] at h2
    have := GarsideBaxter.eq_one_of_reflectionLength_eq_zero cs h2
    rw [← h.1.inv]
    exact (eq_inv_of_mul_eq_one_right this).symm
  · rintro rfl
    exact ⟨ht, GarsideBaxter.self_mem_reflectionInterval cs s⟩

/-- No reflection lies below the identity. -/
theorem not_isReflectionBelow_one (t : W) : ¬ IsReflectionBelow cs 1 t := fun h => by
  simpa using (isReflectionBelow_iff_length.1 h).2

/-- Both factors of a product of two different simple reflections lie below the product. -/
theorem isReflectionBelow_pair {i j : B} (h : cs.simple i ≠ cs.simple j) :
    IsReflectionBelow cs (cs.simple i * cs.simple j) (cs.simple i) ∧
      IsReflectionBelow cs (cs.simple i * cs.simple j) (cs.simple j) := by
  obtain ⟨h1, h2, h3⟩ := isReducedFactorization_pair h
  have h4 : ∀ t ∈ [cs.simple i, cs.simple j], IsReflectionBelow cs (cs.simple i * cs.simple j) t :=
    fun t ht => by
      obtain ⟨h5, h6⟩ := GarsideBaxter.IsReducedFactorization.isReflectionBelow ⟨h1, h2, h3⟩ ht
      exact isReflectionBelow_iff_length.2 ⟨h5, h6⟩
  exact ⟨h4 _ (by simp), h4 _ (by simp)⟩

end Published3.Coxeter.ReflectionFactorizationSanity
