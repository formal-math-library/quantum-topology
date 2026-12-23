/-
Tests of the relations of the Fuss–Catalan algebras and of their Markov traces.
-/
import Canon.Published.TemperleyLieb.FussCatalanFamily
import Canon.Lemmas.TemperleyLieb.FussCatalan.BlockGenerators
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Tests of `Canon.Published.TemperleyLieb.FussCatalanFamily`

* In the Fuss–Catalan algebra of diagrams with `n` blocks, for every `n` and all loop values
  that are not zero, the diagrams with nested arcs and with one inner arc, divided by their loop
  values, satisfy the relations, and the closure trace, divided by its value at the unit, is a Markov
  trace for them.
* A Markov trace is determined on the generated algebra by the two weights: the relations reduce every
  product to one in which the last generators occur at most once.
* Explicit matrices with the weights `1 / 2` and `1 / 3`, which are not a family for the exchanged
  weights, and a Markov trace with these weights.
* Elements that violate one relation each.
-/

namespace Published.TemperleyLieb

open TemperleyLiebB TemperleyLiebB.FussCatalan TemperleyLiebB.ArcMatrix
  TemperleyLiebB.FussCatalan.ColourModel

section Diagrams

variable {K : Type*} [Field K] (a : Fin 2 → K) (n : ℕ)

/-- The diagram with two nested arcs on each edge at the boundary of the blocks `j - 1`, `j`,
divided by the two loop values. -/
noncomputable def nestedGen (j : ℕ) : FussCatalan K a n :=
  if h : 1 ≤ j ∧ j < n then (a 0 * a 1)⁻¹ • blockGen a n j 2 h.1 h.2 le_rfl else 0

/-- The colour of the inner arcs at the boundary of the blocks `j - 1`, `j`. -/
def innerColour (j : ℕ) : Fin 2 :=
  if Odd j then 1 else 0

/-- The diagram with one arc on each edge at the boundary of the blocks `j - 1`, `j`, divided by
the loop value of its colour. -/
noncomputable def innerGen (j : ℕ) : FussCatalan K a n :=
  if h : 1 ≤ j ∧ j < n then (a (innerColour j))⁻¹ • blockGen a n j 1 h.1 h.2 one_le_two else 0

variable {a n}

/-- The colours of the places after a boundary. -/
theorem colour_mul_two_add (j : ℕ) :
    colour 2 (j * 2 + 0) = innerColour j ∧ colour 2 (j * 2 + 1) = (innerColour j).rev := by
  have h0 : (j * 2 + 0) / 2 = j := by omega
  have h1 : (j * 2 + 1) / 2 = j := by omega
  have e0 : Fin.ofNat 2 (j * 2 + 0) = 0 := Fin.ext (by simp [Fin.ofNat])
  have e1 : Fin.ofNat 2 (j * 2 + 1) = 1 := Fin.ext (by simp [Fin.ofNat])
  rw [colour, colour, h0, h1, e0, e1, innerColour]
  by_cases h : Even j
  · simp [h, Nat.not_odd_iff_even.2 h]
  · simp [h, Nat.not_even_iff_odd.1 h]

/-- Both colours meet the boundary of two blocks, the colour of the inner arcs first. -/
theorem isInvolved_iff (j : ℕ) (c : Fin 2) :
    IsInvolved j 2 c ∧ (IsInvolved j 1 c ↔ c = innerColour j) := by
  obtain ⟨h0, h1⟩ := colour_mul_two_add j
  refine ⟨?_, ?_, fun hc => ⟨0, one_pos, h0.trans hc.symm⟩⟩
  · by_cases hc : c = innerColour j
    · exact ⟨0, two_pos, h0.trans hc.symm⟩
    · refine ⟨1, one_lt_two, h1.trans ?_⟩
      generalize innerColour j = d at hc ⊢
      revert c d
      decide
  · rintro ⟨s, hs, h⟩
    obtain rfl : s = 0 := by omega
    exact h.symm.trans h0

/-- The diagrams of the generators and their matrices in the two colours. -/
theorem exists_diagrams {j : ℕ} (hj : j ∈ Set.Ico 1 n) :
    ∃ E F : ColouredDiagram (colour 2) (n * 2) (n * 2),
      nestedGen a n j = (a 0 * a 1)⁻¹ • basis K a n E ∧
      innerGen a n j = (a (innerColour j))⁻¹ • basis K a n F ∧
      (∀ c : Fin 2, mat c n n E.1 = arcMat n (j - 1)) ∧
      ∀ c : Fin 2, mat c n n F.1 = if c = innerColour j then arcMat n (j - 1) else 1 := by
  obtain ⟨E, hE, -, mE⟩ := exists_blockGen_eq_basis a hj.1 hj.2 (le_refl 2)
  obtain ⟨F, hF, -, mF⟩ := exists_blockGen_eq_basis a hj.1 hj.2 (one_le_two : 1 ≤ 2)
  refine ⟨E, F, ?_, ?_, fun c => ?_, fun c => ?_⟩
  · rw [nestedGen, dif_pos ⟨hj.1, hj.2⟩, hE]
  · rw [innerGen, dif_pos ⟨hj.1, hj.2⟩, hF]
  · rw [mE c, genMat, if_pos (isInvolved_iff j c).1]
  · rw [mF c, genMat]
    by_cases hc : c = innerColour j
    · rw [if_pos hc, if_pos ((isInvolved_iff j c).2.2 hc)]
    · rw [if_neg hc, if_neg fun h => hc ((isInvolved_iff j c).2.1 h)]

/-- Diagrams whose matrices commute in every colour commute. -/
theorem commute_smul_basis {D E : ColouredDiagram (colour 2) (n * 2) (n * 2)} (x y : K)
    (h : ∀ c : Fin 2, mat c n n D.1 * mat c n n E.1 = mat c n n E.1 * mat c n n D.1) :
    Commute (x • basis K a n D) (y • basis K a n E) :=
  (Commute.smul_left (basis_mul_basis_congr h) x).smul_right y

/-- The matrices of distant arcs commute. -/
theorem arcMat_mul_comm {i j : ℕ} (hi : i ∈ Set.Ico 1 n) (hj : j ∈ Set.Ico 1 n)
    (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    arcMat n (i - 1) * arcMat n (j - 1) = arcMat n (j - 1) * arcMat n (i - 1) := by
  obtain ⟨h1, h2⟩ := hi
  obtain ⟨h3, h4⟩ := hj
  rcases h with h | h
  · exact arcMat_comm (by omega) (by omega)
  · exact (arcMat_comm (by omega) (by omega)).symm

/-- The matrices of neighbouring arcs satisfy the Temperley–Lieb relation. -/
theorem arcMat_mul_mul {i j : ℕ} (hi : i ∈ Set.Ico 1 n) (hj : j ∈ Set.Ico 1 n)
    (h : j = i + 1 ∨ i = j + 1) :
    arcMat n (i - 1) * arcMat n (j - 1) * arcMat n (i - 1) = arcMat n (i - 1) := by
  obtain ⟨h1, h2⟩ := hi
  obtain ⟨h3, h4⟩ := hj
  rcases h with rfl | rfl
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact arcMat_braid_left (by omega)
  · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact arcMat_braid (by omega)

/-- Neighbouring inner arcs have different colours. -/
theorem innerColour_eq_rev {i j : ℕ} (h : j = i + 1 ∨ i = j + 1) :
    innerColour j = (innerColour i).rev := by
  rw [innerColour, innerColour]
  rcases h with rfl | rfl
  · by_cases h : Odd i
    · rw [if_pos h, if_neg (by simpa [parity_simps] using h)]
      rfl
    · rw [if_neg h, if_pos (by simpa [parity_simps] using h)]
      rfl
  · by_cases h : Odd j
    · rw [if_pos h, if_neg (by simpa [parity_simps] using h)]
      rfl
    · rw [if_neg h, if_pos (by simpa [parity_simps] using h)]
      rfl

/-- The product of the loop values of a colour and of the other one. -/
theorem apply_mul_apply_rev (c : Fin 2) : a c * a c.rev = a 0 * a 1 := by
  fin_cases c
  · rfl
  · exact mul_comm _ _

/-- The factors of one loop of the colour `d`, and of one loop of the other colour. -/
theorem prod_pow_ite (d : Fin 2) :
    ∏ c, a c ^ (if c = d then 1 else 0) = a d ∧ ∏ c, a c ^ (if c = d then 0 else 1) = a d.rev := by
  fin_cases d <;> simp [Fin.prod_univ_two]

/-- The weight of the inner arcs. -/
theorem fussCatalanWeight_innerColour (j : ℕ) :
    fussCatalanWeight (a 1 ^ 2)⁻¹ (a 0 ^ 2)⁻¹ j = (a (innerColour j) ^ 2)⁻¹ := by
  rw [fussCatalanWeight, innerColour]
  split_ifs <;> rfl

/-- **The Fuss–Catalan algebra.**  In the algebra of the Fuss–Catalan diagrams with `n` blocks and
loop values `a 0`, `a 1` that are not zero, the normalised generators satisfy the relations with the
weights `(a 1 ^ 2)⁻¹` and `(a 0 ^ 2)⁻¹`. -/
theorem isFussCatalanFamily_nestedGen (ha : ∀ c, a c ≠ 0) (n : ℕ) :
    IsFussCatalanFamily (a 1 ^ 2)⁻¹ (a 0 ^ 2)⁻¹ n (nestedGen a n) (innerGen a n) := by
  have h0 := ha 0
  have h1 := ha 1
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_, fun i hi j hj hij => ?_,
    fun i hi j hj hij => ?_⟩
  all_goals
    obtain ⟨E, F, hE, hF, mE, mF⟩ := exists_diagrams (a := a) hi
    have hc := ha (innerColour i)
    have hc' := ha (innerColour i).rev
    have hcc := apply_mul_apply_rev (a := a) (innerColour i)
    have hne : (innerColour i).rev ≠ innerColour i := by
      generalize innerColour i = d
      revert d
      decide
  · have h2 : arcMat n (i - 1) * arcMat n (i - 1) = 2 • arcMat n (i - 1) :=
      arcMat_mul_self (by have := hi.1; have := hi.2; omega)
    constructor
    · rw [IsIdempotentElem, hE, smul_mul_smul_comm, basis_mul_basis_of_mat (e := fun _ => 1)
        (D := E) fun c => by rw [mE c, h2]; simp]
      simp only [pow_one, Fin.prod_univ_two, smul_smul]
      congr 1
      field_simp
    · rw [IsIdempotentElem, hF, smul_mul_smul_comm, basis_mul_basis_of_mat
        (e := fun c => if c = innerColour i then 1 else 0) (D := F) fun c => by
          rw [mF c]
          split_ifs
          · rw [h2]; simp
          · simp, (prod_pow_ite _).1, smul_smul]
      congr 1
      field_simp
  · have h2 : arcMat n (i - 1) * arcMat n (i - 1) = 2 • arcMat n (i - 1) :=
      arcMat_mul_self (by have := hi.1; have := hi.2; omega)
    constructor
    · rw [hE, hF, smul_mul_smul_comm, basis_mul_basis_of_mat
        (e := fun c => if c = innerColour i then 1 else 0) (D := E) fun c => by
          rw [mE c, mF c]
          split_ifs
          · rw [h2]; simp
          · simp, (prod_pow_ite _).1, smul_smul]
      congr 1
      field_simp
    · rw [hE, hF, smul_mul_smul_comm, basis_mul_basis_of_mat
        (e := fun c => if c = innerColour i then 1 else 0) (D := E) fun c => by
          rw [mE c, mF c]
          split_ifs
          · rw [h2]; simp
          · simp, (prod_pow_ite _).1, smul_smul]
      congr 1
      field_simp
  · obtain ⟨E', F', -, hF', -, mF'⟩ := exists_diagrams (a := a) hj
    rw [hF, hF']
    refine commute_smul_basis _ _ fun c => ?_
    rw [mF c, mF' c]
    by_cases hij : i = j
    · rw [hij]
    · split_ifs with h3 h4
      · refine arcMat_mul_comm hi hj ?_
        by_contra h5
        exact hne (by rw [← innerColour_eq_rev (j := j) (by omega), ← h4, h3])
      · simp
      · simp
      · simp
  · obtain ⟨E', F', hE', hF', mE', mF'⟩ := exists_diagrams (a := a) hj
    have hcomm := arcMat_mul_comm hi hj hij
    rw [hE, hE', hF']
    refine ⟨commute_smul_basis _ _ fun c => ?_, commute_smul_basis _ _ fun c => ?_⟩
    · rw [mE c, mE' c, hcomm]
    · rw [mE c, mF' c]
      split_ifs
      · rw [hcomm]
      · simp
  · obtain ⟨E', F', hE', hF', mE', mF'⟩ := exists_diagrams (a := a) hj
    have h2 : arcMat n (i - 1) * arcMat n (i - 1) = 2 • arcMat n (i - 1) :=
      arcMat_mul_self (by have := hi.1; have := hi.2; omega)
    have hbraid := arcMat_mul_mul hi hj hij
    have hrev := innerColour_eq_rev hij
    refine ⟨?_, ?_, ?_⟩
    · rw [hE, hE', smul_mul_smul_comm, smul_mul_smul_comm, basis_mul_basis_mul_basis_of_mat
        (e := fun _ => 0) (D := E) fun c => by rw [mE c, mE' c, hbraid]; simp]
      simp only [pow_zero, Finset.prod_const_one, smul_smul]
      congr 1
      field_simp
    · have hj0 := ha (innerColour j)
      have hj1 := ha (innerColour j).rev
      rw [hE, hF', smul_mul_smul_comm, smul_mul_smul_comm, basis_mul_basis_mul_basis_of_mat
        (e := fun c => if c = innerColour j then 0 else 1) (D := E) fun c => by
          rw [mE c, mF' c]
          split_ifs
          · rw [hbraid]; simp
          · rw [mul_one, h2]; simp, (prod_pow_ite _).2, smul_smul, smul_smul,
        fussCatalanWeight_innerColour, ← apply_mul_apply_rev (innerColour j)]
      congr 1
      field_simp
    · have hj0 := ha (innerColour j)
      have hmat (c : Fin 2) : mat c n n F.1 * mat c n n E'.1 * mat c n n F.1 =
          (2 : ℤ) ^ 0 • (mat c n n F.1 * mat c n n F'.1) := by
        rw [mF c, mE' c, mF' c, hrev, pow_zero, one_smul]
        by_cases h : c = innerColour i
        · rw [h, if_pos rfl, if_neg hne.symm, hbraid, mul_one]
        · have h' : c = (innerColour i).rev := by
            generalize innerColour i = d at h ⊢
            revert c d
            decide
          rw [if_neg h, if_pos h', one_mul, mul_one]
      rw [hF, hE', hF', smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
        basis_mul_basis_mul_basis_congr a hmat, fussCatalanWeight_innerColour, ← hcc, hrev]
      simp only [pow_zero, Finset.prod_const_one, smul_smul]
      congr 1
      field_simp

/-- The factors of the loops that the generators close. -/
theorem prod_pow_isInvolved (j : ℕ) [∀ c : Fin 2, Decidable (IsInvolved j 2 c)]
    [∀ c : Fin 2, Decidable (IsInvolved j 1 c)] :
    (∏ c : Fin 2, a c ^ if IsInvolved j 2 c then 1 else 0) = a 0 * a 1 ∧
      (∏ c : Fin 2, a c ^ if IsInvolved j 1 c then 1 else 0) = a (innerColour j) := by
  constructor
  · simp only [(isInvolved_iff j _).1, if_true, pow_one, Fin.prod_univ_two]
  · rw [← (prod_pow_ite (a := a) (innerColour j)).1]
    exact Finset.prod_congr rfl fun c _ => congrArg _ (if_congr (isInvolved_iff j c).2 rfl rfl)

/-- The algebra generated by the generators before the block `j` is spanned by diagrams that do
not touch that block. -/
theorem mem_span_of_mem_intermediateAlgebra {j : ℕ} (hj : j < n) {x : FussCatalan K a n}
    (hx : x ∈ intermediateAlgebra K (nestedGen a n) (innerGen a n) j) :
    x ∈ Submodule.span K {y | ∃ D : ColouredDiagram (colour 2) (n * 2) (n * 2),
      y = basis K a n D ∧ ∀ c : Fin 2, IsFreeAt ⟨j, hj⟩ (mat c n n D.1)} := by
  set S := {y | ∃ D : ColouredDiagram (colour 2) (n * 2) (n * 2),
    y = basis K a n D ∧ ∀ c : Fin 2, IsFreeAt ⟨j, hj⟩ (mat c n n D.1)} with hS
  have hone : (1 : FussCatalan K a n) ∈ Submodule.span K S :=
    Submodule.subset_span ⟨ColouredDiagram.id _ _, basis_id.symm, fun c => by
      rw [show (ColouredDiagram.id (colour 2) (n * 2)).1 = Diagram.id (n * 2) from rfl, mat_id]
      exact isFreeAt_one _⟩
  refine Algebra.adjoin_induction (p := fun x _ => x ∈ Submodule.span K S) ?_ ?_ ?_ ?_ hx
  · have hgen {i : ℕ} (h1 : 1 ≤ i) (h2 : i < j) : IsFreeAt ⟨j, hj⟩ (arcMat n (i - 1)) :=
      isFreeAt_arcMat (by simp only; omega) (by simp only; omega)
    rintro _ (⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩)
    · obtain ⟨E, -, hE, -, mE, -⟩ := exists_diagrams (a := a) (n := n) ⟨h1, h2.trans hj⟩
      rw [hE]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨E, rfl, fun c => mE c ▸ hgen h1 h2⟩)
    · obtain ⟨-, F, -, hF, -, mF⟩ := exists_diagrams (a := a) (n := n) ⟨h1, h2.trans hj⟩
      rw [hF]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, rfl, fun c => ?_⟩)
      rw [mF c]
      split_ifs
      · exact hgen h1 h2
      · exact isFreeAt_one _
  · intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ hone
  · exact fun x y _ _ hx hy => Submodule.add_mem _ hx hy
  · intro x y _ _ hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨D, rfl, hD⟩, _, ⟨D', rfl, hD'⟩, rfl⟩
    show basis K a n D * basis K a n D' ∈ _
    rw [basis_mul_basis]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl, fun c => ?_⟩)
    have h1 := (hD c).mul (hD' c)
    rw [mat_comp c D'.2 D.2] at h1
    exact h1.of_smul (pow_ne_zero _ two_ne_zero)

/-- **The Markov trace of the Fuss–Catalan algebra.**  The closure trace of the Fuss–Catalan
algebra, divided by its value at the unit, is a Markov trace for the normalised generators. -/
theorem isFussCatalanTrace_markovTrace (ha : ∀ c, a c ≠ 0) (n : ℕ) :
    IsFussCatalanTrace (a 1 ^ 2)⁻¹ (a 0 ^ 2)⁻¹ n (nestedGen a n) (innerGen a n)
      (((a 0 * a 1) ^ n)⁻¹ • markovTrace a n) := by
  classical
  have h0 := ha 0
  have h1 := ha 1
  refine ⟨?_, fun x _ y _ => ?_, fun j hj x hx => ?_⟩
  · rw [LinearMap.smul_apply, FussCatalan.markovTrace_one, Fin.prod_univ_two, smul_eq_mul]
    field_simp
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, FussCatalan.markovTrace_mul_comm]
  · have key {r : ℕ} (hr : r ≤ 2) :
        (∏ c : Fin 2, a c ^ if IsInvolved j r c then 1 else 0) *
          markovTrace a n (x * blockGen a n j r hj.1 hj.2 hr) = markovTrace a n x := by
      obtain ⟨G, hG, -, mG⟩ := exists_blockGen_eq_basis a hj.1 hj.2 hr
      rw [hG]
      refine LinearMap.eqOn_span (f := (∏ c : Fin 2, a c ^ if IsInvolved j r c then 1 else 0) •
        (markovTrace a n).comp (LinearMap.mulRight K (basis K a n G))) ?_
        (mem_span_of_mem_intermediateAlgebra hj.2 hx)
      rintro _ ⟨D, rfl, hD⟩
      exact prod_mul_markovTrace_mul_basis a hj.1 hj.2 mG hD
    have hE := key (le_refl 2)
    have hF := key one_le_two
    rw [(prod_pow_isInvolved j).1] at hE
    rw [(prod_pow_isInvolved j).2] at hF
    have hj0 := ha (innerColour j)
    rw [nestedGen, innerGen, dif_pos ⟨hj.1, hj.2⟩, dif_pos ⟨hj.1, hj.2⟩, mul_smul_comm,
      mul_smul_comm, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      map_smul, ← hE, fussCatalanWeight_innerColour]
    constructor
    · simp only [smul_eq_mul]
      field_simp
    · rw [hE, ← hF]
      simp only [smul_eq_mul]
      field_simp

end Diagrams


section Unique

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {s t : K} {n : ℕ} {e f : ℕ → A}

/-- The span of the two generators with index `m`. -/
def genSpan (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] (e f : ℕ → A) (m : ℕ) :
    Submodule K A :=
  Submodule.span K {e m, f m}

/-- The algebra generated by the generators before `m`, as a submodule. -/
def genModule (K : Type*) {A : Type*} [CommRing K] [Ring A] [Algebra K A] (e f : ℕ → A) (m : ℕ) :
    Submodule K A :=
  Subalgebra.toSubmodule (intermediateAlgebra K e f m)

theorem genModule_mul_self (m : ℕ) : genModule K e f m * genModule K e f m = genModule K e f m :=
  Subalgebra.isIdempotentElem_toSubmodule _

theorem one_le_genModule (m : ℕ) : (1 : Submodule K A) ≤ genModule K e f m :=
  Submodule.one_le.2 (one_mem (intermediateAlgebra K e f m))

theorem genModule_mono {m k : ℕ} (h : m ≤ k) : genModule K e f m ≤ genModule K e f k :=
  Algebra.adjoin_mono (Set.union_subset_union
    (Set.image_mono (Set.Ico_subset_Ico_right h)) (Set.image_mono (Set.Ico_subset_Ico_right h)))

/-- Without generators the algebra consists of the scalars. -/
theorem genModule_eq_one {m : ℕ} (h : m ≤ 1) : genModule K e f m = 1 := by
  rw [genModule, intermediateAlgebra, Set.Ico_eq_empty (by omega), Set.image_empty, Set.image_empty,
    Set.union_empty, Algebra.adjoin_empty, Algebra.toSubmodule_bot, Submodule.one_eq_span]

/-- Products of three neighbouring generators. -/
theorem genSpan_mul_mul_le (h : IsFussCatalanFamily s t n e f) {m : ℕ} (h1 : 1 ≤ m)
    (h2 : m + 1 < n) :
    genSpan K e f (m + 1) * genSpan K e f m * genSpan K e f (m + 1) ≤
      genModule K e f (m + 1) * genSpan K e f (m + 1) * genModule K e f (m + 1) := by
  have hm : m ∈ Set.Ico 1 n := ⟨h1, by omega⟩
  have hm' : m + 1 ∈ Set.Ico 1 n := ⟨by omega, h2⟩
  obtain ⟨r1, r2, r3⟩ := h.mul_mul_eq (m + 1) hm' m hm (Or.inr rfl)
  obtain ⟨a1, a2⟩ := h.mul_eq (m + 1) hm'
  have hc := (h.commute (m + 1) hm' m hm).eq
  obtain ⟨-, i2⟩ := h.isIdempotentElem (m + 1) hm'
  have hF : f m ∈ genModule K e f (m + 1) :=
    Algebra.subset_adjoin (Or.inr ⟨m, ⟨h1, by omega⟩, rfl⟩)
  have h1' : (1 : A) ∈ genModule K e f (m + 1) := one_mem (intermediateAlgebra K e f (m + 1))
  have he : e (m + 1) ∈ genSpan K e f (m + 1) := Submodule.subset_span (Or.inl rfl)
  have hf : f (m + 1) ∈ genSpan K e f (m + 1) := Submodule.subset_span (Or.inr rfl)
  have key {p g q : A} (hp : p ∈ genModule K e f (m + 1)) (hg : g ∈ genSpan K e f (m + 1))
      (hq : q ∈ genModule K e f (m + 1)) :
      p * g * q ∈ genModule K e f (m + 1) * genSpan K e f (m + 1) * genModule K e f (m + 1) :=
    Submodule.mul_mem_mul (Submodule.mul_mem_mul hp hg) hq
  rw [genSpan, genSpan, Submodule.span_mul_span, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨g, hg, k, hk, rfl⟩, g', hg', rfl⟩
  show g * k * g' ∈ genModule K e f (m + 1) * genSpan K e f (m + 1) * genModule K e f (m + 1)
  rcases hg with rfl | rfl <;> rcases hk with rfl | rfl <;> rcases hg' with rfl | rfl
  · rw [r1, ← one_mul (e (m + 1)), ← mul_one (1 * e (m + 1))]
    exact Submodule.smul_mem _ _ (key h1' he h1')
  · have : e (m + 1) * e m * f (m + 1) = fussCatalanWeight s t (m + 1) • (1 * e (m + 1) * f m) := by
      rw [← a1, mul_assoc (e (m + 1)), mul_assoc (e (m + 1)), r3, mul_smul_comm, one_mul,
        ← mul_assoc]
    rw [this]
    exact Submodule.smul_mem _ _ (key h1' he hF)
  · rw [r2, ← one_mul (e (m + 1)), ← mul_one (1 * e (m + 1))]
    exact Submodule.smul_mem _ _ (key h1' he h1')
  · have : e (m + 1) * f m * f (m + 1) = 1 * e (m + 1) * f m := by
      rw [mul_assoc, ← hc, ← mul_assoc, a1, one_mul]
    rw [this]
    exact key h1' he hF
  · have : f (m + 1) * e m * e (m + 1) = fussCatalanWeight s t (m + 1) • (f m * e (m + 1) * 1) := by
      conv_lhs => rw [← a2, ← mul_assoc, r3, smul_mul_assoc, hc, mul_assoc, a2]
      rw [mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (key hF he h1')
  · rw [r3, ← one_mul (f (m + 1))]
    exact Submodule.smul_mem _ _ (key h1' hf hF)
  · have : f (m + 1) * f m * e (m + 1) = f m * e (m + 1) * 1 := by
      rw [hc, mul_assoc, a2, mul_one]
    rw [this]
    exact key hF he h1'
  · have : f (m + 1) * f m * f (m + 1) = 1 * f (m + 1) * f m := by
      rw [mul_assoc, ← hc, ← mul_assoc, i2.eq, one_mul]
    rw [this]
    exact key h1' hf hF

/-- The square of the span of the generators with one index lies in that span. -/
theorem genSpan_mul_self_le (h : IsFussCatalanFamily s t n e f) {m : ℕ} (hm : m ∈ Set.Ico 1 n) :
    genSpan K e f m * genSpan K e f m ≤ genSpan K e f m := by
  obtain ⟨a1, a2⟩ := h.mul_eq m hm
  obtain ⟨i1, i2⟩ := h.isIdempotentElem m hm
  rw [genSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨g, hg, k, hk, rfl⟩
  show g * k ∈ Submodule.span K {e m, f m}
  rcases hg with rfl | rfl <;> rcases hk with rfl | rfl
  · rw [i1.eq]
    exact Submodule.subset_span (Or.inl rfl)
  · rw [a1]
    exact Submodule.subset_span (Or.inl rfl)
  · rw [a2]
    exact Submodule.subset_span (Or.inl rfl)
  · rw [i2.eq]
    exact Submodule.subset_span (Or.inr rfl)

/-- The generators with index `m + 1` commute with the algebra generated by those before `m`. -/
theorem commute_of_mem (h : IsFussCatalanFamily s t n e f) {m : ℕ} (h2 : m + 1 < n) {x y : A}
    (hx : x ∈ genSpan K e f (m + 1)) (hy : y ∈ genModule K e f m) : Commute x y := by
  have hm : m + 1 ∈ Set.Ico 1 n := ⟨by omega, h2⟩
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_
  intro g hg
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := K) (s := {e (m + 1), f (m + 1)})
    (Algebra.span_le_adjoin K _ hx) ?_).symm
  rintro k hk
  rcases hg with ⟨i, ⟨h3, h4⟩, rfl⟩ | ⟨i, ⟨h3, h4⟩, rfl⟩ <;>
    obtain ⟨c1, c2⟩ := h.commute_of_two_le i ⟨h3, by omega⟩ (m + 1) hm (Or.inl (by omega)) <;>
    obtain ⟨-, c3⟩ := h.commute_of_two_le (m + 1) hm i ⟨h3, by omega⟩ (Or.inr (by omega)) <;>
    rcases hk with rfl | rfl
  · exact c1
  · exact c2
  · exact c3.symm
  · exact h.commute i ⟨h3, by omega⟩ (m + 1) hm

/-- The generators with index `m + 1` commute with the algebra generated by those before `m`. -/
theorem genSpan_mul_genModule (h : IsFussCatalanFamily s t n e f) {m : ℕ} (h2 : m + 1 < n) :
    genSpan K e f (m + 1) * genModule K e f m = genModule K e f m * genSpan K e f (m + 1) :=
  le_antisymm
    (Submodule.mul_le.2 fun _ hx _ hy => (commute_of_mem h h2 hx hy).eq ▸ Submodule.mul_mem_mul hy hx)
    (Submodule.mul_le.2 fun _ hx _ hy => (commute_of_mem h h2 hy hx).eq ▸ Submodule.mul_mem_mul hy hx)

/-- The step from the algebra with the generators before `m` to that with those up to `m`. -/
theorem genModule_succ_le_of {m : ℕ}
    (h : genSpan K e f m * genModule K e f m * genSpan K e f m ≤
      genModule K e f m * genSpan K e f m * genModule K e f m) :
    genModule K e f (m + 1) ≤
      genModule K e f m ⊔ genModule K e f m * genSpan K e f m * genModule K e f m := by
  set N := genModule K e f m with hN
  set G := genSpan K e f m with hG
  have hNN : N * N = N := genModule_mul_self m
  have h1 : (1 : A) ∈ N := one_mem (intermediateAlgebra K e f m)
  have hT : (N ⊔ N * G * N) * (N ⊔ N * G * N) ≤ N ⊔ N * G * N := by
    have e1 : N * (N * G * N) = N * G * N := by rw [← mul_assoc, ← mul_assoc, hNN]
    have e2 : N * G * N * N = N * G * N := by rw [mul_assoc, hNN]
    have e3 : N * G * N * (N * G * N) ≤ N * G * N :=
      calc N * G * N * (N * G * N) = N * (G * N * G) * N := by
            rw [← mul_assoc, ← mul_assoc, mul_assoc (N * G), hNN]
            simp only [mul_assoc]
        _ ≤ N * (N * G * N) * N := mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
        _ = N * G * N := by rw [e1, e2]
    rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup, hNN, e1, e2]
    exact sup_le le_rfl (sup_le le_sup_right (e3.trans le_sup_right))
  refine Algebra.adjoin_le (S := (N ⊔ N * G * N).toSubalgebra (Submodule.mem_sup_left h1)
    fun x y hx hy => hT (Submodule.mul_mem_mul hx hy)) ?_
  have hg {g : A} (hg : g ∈ G) : g ∈ N ⊔ N * G * N := by
    have h2 := Submodule.mul_mem_mul (Submodule.mul_mem_mul h1 hg) h1
    rw [one_mul, mul_one] at h2
    exact Submodule.mem_sup_right h2
  rintro _ (⟨i, ⟨h3, h4⟩, rfl⟩ | ⟨i, ⟨h3, h4⟩, rfl⟩) <;>
    rcases (Nat.lt_succ_iff_lt_or_eq.1 h4) with h5 | rfl
  · exact Submodule.mem_sup_left (Algebra.subset_adjoin (Or.inl ⟨i, ⟨h3, h5⟩, rfl⟩))
  · exact hg (Submodule.subset_span (Or.inl rfl))
  · exact Submodule.mem_sup_left (Algebra.subset_adjoin (Or.inr ⟨i, ⟨h3, h5⟩, rfl⟩))
  · exact hg (Submodule.subset_span (Or.inr rfl))

/-- **The algebra of one more block.**  Every element of the algebra with the generators up to `m`
is a sum of elements of the algebra with those before `m` and of products with one generator of
index `m` between two such elements. -/
theorem genSpan_mul_genModule_mul_le (h : IsFussCatalanFamily s t n e f) {m : ℕ} (h1 : 1 ≤ m)
    (h2 : m < n) :
    genSpan K e f m * genModule K e f m * genSpan K e f m ≤
      genModule K e f m * genSpan K e f m * genModule K e f m := by
  induction m, h1 using Nat.le_induction with
  | base =>
    rw [genModule_eq_one le_rfl, mul_one, mul_one, one_mul]
    exact genSpan_mul_self_le h ⟨le_rfl, h2⟩
  | succ m h1 ih =>
    set N := genModule K e f (m + 1) with hN
    set G := genSpan K e f (m + 1) with hG
    set N' := genModule K e f m with hN'
    set G' := genSpan K e f m with hG'
    have h3 : N ≤ N' ⊔ N' * G' * N' := genModule_succ_le_of (ih (by omega))
    have hle : N' ≤ N := genModule_mono (Nat.le_succ m)
    have hcomm : G * N' = N' * G := genSpan_mul_genModule h h2
    have hNN : N * N = N := genModule_mul_self (m + 1)
    have hGG : G * G ≤ G := genSpan_mul_self_le h ⟨by omega, h2⟩
    have hone : (1 : Submodule K A) ≤ N := one_le_genModule (m + 1)
    have h5 : G * N' * G ≤ N * G * N :=
      calc G * N' * G = N' * (G * G) := by rw [hcomm, mul_assoc]
        _ ≤ N * G := mul_le_mul' hle hGG
        _ = N * G * 1 := (mul_one _).symm
        _ ≤ N * G * N := mul_le_mul' le_rfl hone
    have h6 : G * (N' * G' * N') * G ≤ N * G * N :=
      calc G * (N' * G' * N') * G = G * N' * G' * (N' * G) := by simp only [mul_assoc]
        _ = N' * (G * G' * G) * N' := by rw [← hcomm, hcomm]; simp only [mul_assoc]; rw [hcomm]
        _ ≤ N * (N * G * N) * N := mul_le_mul' (mul_le_mul' hle (genSpan_mul_mul_le h h1 h2)) hle
        _ = N * G * N := by simp only [← mul_assoc, hNN]; rw [mul_assoc, hNN]
    calc G * N * G ≤ G * (N' ⊔ N' * G' * N') * G := mul_le_mul' (mul_le_mul' le_rfl h3) le_rfl
      _ = G * N' * G ⊔ G * (N' * G' * N') * G := by rw [Submodule.mul_sup, Submodule.sup_mul]
      _ ≤ N * G * N := sup_le h5 h6

/-- Two Markov traces with the same weights agree on the algebra generated by the first generators
of a Fuss–Catalan family. -/
theorem genModule_le_eqLocus (h : IsFussCatalanFamily s t n e f) {tr tr' : A →ₗ[K] K}
    (h1 : IsFussCatalanTrace s t n e f tr) (h2 : IsFussCatalanTrace s t n e f tr') {m : ℕ}
    (hm : m ≤ n) : genModule K e f m ≤ LinearMap.eqLocus tr tr' := by
  have hone : (1 : Submodule K A) ≤ LinearMap.eqLocus tr tr' :=
    Submodule.one_le.2 (h1.map_one.trans h2.map_one.symm)
  induction m with
  | zero => exact (genModule_eq_one zero_le_one).trans_le hone
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact (genModule_eq_one le_rfl).trans_le hone
    have hmem : m ∈ Set.Ico 1 n := ⟨h0, hm⟩
    have hle := genModule_mono (K := K) (e := e) (f := f) (Nat.le_of_lt hm)
    refine (genModule_succ_le_of (genSpan_mul_genModule_mul_le h h0 hm)).trans
      (sup_le (ih (by omega)) (Submodule.mul_le.2 fun u hu z hz => ?_))
    refine Submodule.mul_induction_on hu (fun y hy g hg => ?_) fun u v hu hv => ?_
    · have hgn : g ∈ intermediateAlgebra K e f n := by
        have hG : genSpan K e f m ≤ genModule K e f n := by
          refine Submodule.span_le.2 ?_
          rintro _ (rfl | rfl)
          · exact Algebra.subset_adjoin (Or.inl ⟨m, hmem, rfl⟩)
          · exact Algebra.subset_adjoin (Or.inr ⟨m, hmem, rfl⟩)
        exact hG hg
      have hzy : z * y ∈ intermediateAlgebra K e f m := mul_mem hz hy
      have e1 : tr (y * g * z) = tr (z * y * g) := by
        rw [h1.map_mul_comm _ (mul_mem (hle hy) hgn) _ (hle hz), mul_assoc]
      have e2 : tr' (y * g * z) = tr' (z * y * g) := by
        rw [h2.map_mul_comm _ (mul_mem (hle hy) hgn) _ (hle hz), mul_assoc]
      show tr (y * g * z) = tr' (y * g * z)
      rw [e1, e2]
      have e3 : tr (z * y) = tr' (z * y) := ih (by omega) hzy
      obtain ⟨a1, a2⟩ := h1.map_mul m hmem _ hzy
      obtain ⟨b1, b2⟩ := h2.map_mul m hmem _ hzy
      refine LinearMap.eqOn_span (f := tr.comp (LinearMap.mulLeft K (z * y)))
        (g := tr'.comp (LinearMap.mulLeft K (z * y))) ?_ hg
      rintro _ (rfl | rfl)
      · exact a1.trans (e3 ▸ b1.symm)
      · exact a2.trans (e3 ▸ b2.symm)
    · rw [add_mul]
      exact add_mem hu hv

/-- **Uniqueness of the Markov trace.**  Two Markov traces with the same weights agree on the
algebra generated by a Fuss–Catalan family. -/
theorem IsFussCatalanTrace.apply_eq_apply (h : IsFussCatalanFamily s t n e f) {tr tr' : A →ₗ[K] K}
    (h1 : IsFussCatalanTrace s t n e f tr) (h2 : IsFussCatalanTrace s t n e f tr') :
    ∀ x ∈ intermediateAlgebra K e f n, tr x = tr' x :=
  fun _ hx => genModule_le_eqLocus h h1 h2 le_rfl hx

end Unique

section Values

/-- The `3 × 3` matrices `e₁`, `e₂` of the Fuss–Catalan algebra with three blocks and the weights
`1 / 2`, `1 / 3`, in its representation on the algebra with two blocks. -/
def matrixE (i : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  if i = 1 then !![1, 0, 0; 0, 0, 0; 0, 0, 0] else !![1/6, 1/3, 1/2; 1/6, 1/3, 1/2; 1/6, 1/3, 1/2]

/-- The matrices `f₁`, `f₂` of the same representation. -/
def matrixF (i : ℕ) : Matrix (Fin 3) (Fin 3) ℚ :=
  if i = 1 then !![1, 0, 0; 0, 1, 0; 0, 0, 0] else !![1/3, 2/3, 0; 1/3, 2/3, 0; 0, 0, 1]

/-- The four matrices satisfy the relations with the weights `1 / 2` and `1 / 3`. -/
theorem isFussCatalanFamily_matrix :
    IsFussCatalanFamily (1 / 2 : ℚ) (1 / 3) 3 matrixE matrixF := by
  have hI {i : ℕ} (hi : i ∈ Set.Ico 1 3) : i = 1 ∨ i = 2 := by
    obtain ⟨h1, h2⟩ := hi
    omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_, fun i hi j hj hij => ?_,
    fun i hi j hj hij => ?_⟩
  · unfold IsIdempotentElem
    rcases hI hi with rfl | rfl <;> decide +kernel
  · rcases hI hi with rfl | rfl <;> decide +kernel
  · rw [commute_iff_eq]
    rcases hI hi with rfl | rfl <;> rcases hI hj with rfl | rfl <;> decide +kernel
  · rcases hI hi with rfl | rfl <;> rcases hI hj with rfl | rfl <;> omega
  · rcases hI hi with rfl | rfl <;> rcases hI hj with rfl | rfl <;> first | omega | decide +kernel

/-- The weights are not symmetric: the four matrices do not satisfy the relations with the weights
`1 / 3` and `1 / 2`. -/
theorem not_isFussCatalanFamily_matrix :
    ¬ IsFussCatalanFamily (1 / 3 : ℚ) (1 / 2) 3 matrixE matrixF := by
  intro h
  have h1 := (h.mul_mul_eq 1 ⟨le_rfl, by norm_num⟩ 2 ⟨one_le_two, by norm_num⟩ (Or.inl rfl)).2.2
  revert h1
  decide +kernel

/-- The elements have to be idempotent: `0` and `2` are not a family. -/
theorem not_isFussCatalanFamily_two :
    ¬ IsFussCatalanFamily (1 : ℚ) 1 2 (fun _ => (0 : ℚ)) fun _ => 2 := fun h =>
  absurd (h.isIdempotentElem 1 ⟨le_rfl, one_lt_two⟩).2 (by norm_num [IsIdempotentElem])

/-- The idempotent `e₁` has to lie below `f₁`: `1` and `0` are not a family. -/
theorem not_isFussCatalanFamily_zero :
    ¬ IsFussCatalanFamily (1 : ℚ) 1 2 (fun _ => (1 : ℚ)) fun _ => 0 := fun h =>
  absurd (h.mul_eq 1 ⟨le_rfl, one_lt_two⟩).1 (by norm_num)

/-- The relations between neighbours hold on both sides: `e₁ = f₁ = 1` and `e₂ = f₂ = 0` are not a
family with the weights `1`, as `e₁ * e₂ * e₁` is not `e₁`. -/
theorem not_isFussCatalanFamily_ite :
    ¬ IsFussCatalanFamily (1 : ℚ) 1 3 (fun i => if i = 1 then (1 : ℚ) else 0)
      fun i => if i = 1 then 1 else 0 := fun h =>
  absurd (h.mul_mul_eq 1 ⟨le_rfl, by norm_num⟩ 2 ⟨one_le_two, by norm_num⟩ (Or.inl rfl)).1
    (by norm_num)

/-- The weighted sum of three coordinates, with the traces `1 / 6`, `1 / 3`, `1 / 2` of the minimal
idempotents of the Fuss–Catalan algebra with two blocks and the weights `1 / 2`, `1 / 3`. -/
def weightedSum : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
  (1 / 6 : ℚ) • LinearMap.proj 0 + (1 / 3 : ℚ) • LinearMap.proj 1 + (1 / 2 : ℚ) • LinearMap.proj 2

/-- Without generators the algebra consists of the scalars, and `e₁ = (1, 0, 0)` and
`f₁ = (1, 1, 0)` generate all of `ℚ³`. -/
theorem intermediateAlgebra_fin_three :
    intermediateAlgebra ℚ (fun _ => (![1, 0, 0] : Fin 3 → ℚ)) (fun _ => ![1, 1, 0]) 1 = ⊥ ∧
      intermediateAlgebra ℚ (fun _ => (![1, 0, 0] : Fin 3 → ℚ)) (fun _ => ![1, 1, 0]) 2 = ⊤ := by
  constructor
  · rw [intermediateAlgebra, Set.Ico_self, Set.image_empty, Set.image_empty, Set.union_empty,
      Algebra.adjoin_empty]
  · refine eq_top_iff.2 fun x _ => ?_
    have h1 : x = (x 0 - x 1) • ![1, 0, 0] + (x 1 - x 2) • ![1, 1, 0] + x 2 • (1 : Fin 3 → ℚ) := by
      ext i
      fin_cases i <;> simp
    have h2 : 1 ∈ Set.Ico 1 2 := ⟨le_rfl, one_lt_two⟩
    rw [h1, intermediateAlgebra]
    refine add_mem (add_mem (Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _)) (Subalgebra.smul_mem _ (one_mem _) _)
    · exact Or.inl ⟨1, h2, rfl⟩
    · exact Or.inr ⟨1, h2, rfl⟩

/-- The values of the weighted sum at `1`, `e₁` and `f₁`. -/
theorem weightedSum_apply :
    weightedSum 1 = 1 ∧ weightedSum ![1, 0, 0] = 1 / 6 ∧ weightedSum ![1, 1, 0] = 1 / 2 := by
  refine ⟨by norm_num [weightedSum], ?_, ?_⟩ <;> norm_num [weightedSum] <;> rfl

/-- The weighted sum is a Markov trace for `e₁ = (1, 0, 0)` and `f₁ = (1, 1, 0)` with the weights
`1 / 2` and `1 / 3`. -/
theorem isFussCatalanTrace_weightedSum :
    IsFussCatalanTrace (1 / 2 : ℚ) (1 / 3) 2 (fun _ => ![1, 0, 0]) (fun _ => ![1, 1, 0])
      weightedSum := by
  obtain ⟨h1, h2, h3⟩ := weightedSum_apply
  refine ⟨h1, fun x _ y _ => by rw [mul_comm], fun j hj x hx => ?_⟩
  obtain rfl : j = 1 := by
    obtain ⟨h4, h5⟩ := hj
    omega
  obtain ⟨r, rfl⟩ : ∃ r : ℚ, r • (1 : Fin 3 → ℚ) = x := by
    rw [← Submodule.mem_span_singleton, ← Submodule.one_eq_span]
    exact (genModule_eq_one le_rfl).le hx
  simp only [smul_mul_assoc, one_mul, map_smul, h1, h2, h3, fussCatalanWeight, odd_one, if_true,
    smul_eq_mul]
  constructor <;> ring

/-- The weight of `f₁` is the first one: with the weights `1 / 3` and `1 / 2` the weighted sum is not
a Markov trace. -/
theorem not_isFussCatalanTrace_weightedSum :
    ¬ IsFussCatalanTrace (1 / 3 : ℚ) (1 / 2) 2 (fun _ => ![1, 0, 0]) (fun _ => ![1, 1, 0])
      weightedSum := by
  intro h
  have h1 := (h.map_mul 1 ⟨le_rfl, one_lt_two⟩ 1 (one_mem _)).2
  rw [one_mul, weightedSum_apply.1, weightedSum_apply.2.2, fussCatalanWeight, if_pos odd_one] at h1
  norm_num at h1

/-- A Markov trace does not vanish at the unit. -/
theorem not_isFussCatalanTrace_zero (e f : ℕ → ℚ) :
    ¬ IsFussCatalanTrace (1 : ℚ) 1 2 e f 0 := fun h =>
  zero_ne_one h.map_one

end Values

end Published.TemperleyLieb
