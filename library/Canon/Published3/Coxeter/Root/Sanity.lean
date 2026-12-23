import Canon.Coxeter.TitsCone.Sanity
import Canon.Lemmas.GarsideBaxter.Artin.Root
import Canon.Published3.Coxeter.Root

/-!
# Tests for the roots of a Coxeter group

* General properties: the simple roots, the action of the group on the roots, the length of a
  root, and its sign.
* Type `A₂`: the six roots.
* The infinite dihedral group has infinitely many roots.
* Vectors that are not roots: zero, and the double of a root.
-/

namespace Published3.Coxeter.RootSanity

open CoxeterMatrix.TitsConeSanity

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- The root `w e_s`, for the decidable equality at hand. -/
theorem root_eq (w : M.Group) (s : B) : root M w s = M.titsRepresentation w (Pi.single s 1) := by
  unfold root
  congr!

/-! ### General properties -/

/-- The simple roots are the basis vectors. -/
theorem root_one (s : B) : root M 1 s = Pi.single s 1 := by simp [root_eq]

/-- The group acts on the roots. -/
theorem root_mul (u w : M.Group) (s : B) :
    root M (u * w) s = M.titsRepresentation u (root M w s) := by simp [root_eq]

/-- A simple reflection negates its own simple root. -/
theorem root_simple_self (s : B) : root M (M.simple s) s = -root M 1 s := by
  rw [root_one, root_eq, titsRepresentation_simple_self]

/-- The simple reflection `t` adds to the simple root `e_s` the multiple `2 cos (π / m_st)` of the
simple root `e_t`, when `m_st` is finite. -/
theorem root_simple {s t : B} (hst : M s t ≠ 0) :
    root M (M.simple t) s = root M 1 s + (2 * Real.cos (Real.pi / M s t)) • root M 1 t := by
  rw [root_one, root_one, root_eq]
  funext r
  have hG : M.geometricCartanMatrix s t = -2 * Real.cos (Real.pi / M s t) := by
    simp [CoxeterMatrix.geometricCartanMatrix, hst]
  rw [titsRepresentation_simple_apply]
  by_cases hr : r = t <;> simp [Pi.single_apply, hr, hG]

/-- The negative of a root is a root. -/
theorem neg_mem_rootSystem {f : B → ℝ} (hf : f ∈ rootSystem M) : -f ∈ rootSystem M := by
  obtain ⟨w, s, rfl⟩ := hf
  refine ⟨w * M.simple s, s, ?_⟩
  rw [root_mul, root_simple_self, map_neg, ← root_mul, mul_one]

/-- Every root has the length of the simple roots, `⟨f, f⟩ = 1`. -/
theorem form_self {f : B → ℝ} (hf : f ∈ rootSystem M) :
    ∑ r, ∑ t, f r * f t * M.geometricCartanMatrix r t = 2 := by
  obtain ⟨w, s, rfl⟩ := hf
  have hG : M.geometricCartanMatrix s s = 2 := by simp [CoxeterMatrix.geometricCartanMatrix]
  rw [root_eq, titsRepresentation_invariant_form]
  simp [Pi.single_apply, hG]

/-- Every root is positive or negative: its coordinates are all nonnegative or all nonpositive. -/
theorem nonneg_or_nonpos {f : B → ℝ} (hf : f ∈ rootSystem M) : 0 ≤ f ∨ f ≤ 0 := by
  obtain ⟨w, s, rfl⟩ := hf
  exact GarsideBaxter.IsRoot.nonneg_or_nonpos (M := M) ⟨w, s, (root_eq M w s).symm⟩

/-! ### Vectors that are not roots -/

/-- Zero is not a root. -/
theorem zero_notMem : (0 : B → ℝ) ∉ rootSystem M := fun h => by
  simpa using form_self M h

/-- The double of a root is not a root. -/
theorem two_smul_notMem {f : B → ℝ} (hf : f ∈ rootSystem M) : (2 : ℝ) • f ∉ rootSystem M :=
  fun h => by
    have h1 := form_self M hf
    have h2 := form_self M h
    have h3 : ∑ r, ∑ t, ((2 : ℝ) • f) r * ((2 : ℝ) • f) t * M.geometricCartanMatrix r t =
        4 * ∑ r, ∑ t, f r * f t * M.geometricCartanMatrix r t := by
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
    rw [h3, h1] at h2
    norm_num at h2

/-! ### Type `A₂` -/

/-- The two generators of type `A₂` in coordinates. -/
theorem typeA₂_apply (a b : ℝ) :
    typeA₂.titsRepresentation (typeA₂.simple 0) ![a, b] = ![b - a, b] ∧
      typeA₂.titsRepresentation (typeA₂.simple 1) ![a, b] = ![a, a - b] := by
  constructor <;> funext t <;> rw [titsRepresentation_simple_apply] <;> fin_cases t <;>
    norm_num [Fin.sum_univ_two, CoxeterMatrix.geometricCartanMatrix, typeA₂,
      Real.cos_pi_div_three] <;> ring

/-- Type `A₂` has six roots: the simple roots `e₀` and `e₁`, their sum and the negatives. -/
theorem rootSystem_typeA₂ :
    rootSystem typeA₂ = {![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]} := by
  have h0 : root typeA₂ 1 0 = ![1, 0] := by
    rw [root_one]
    funext t
    fin_cases t <;> rfl
  have h1 : root typeA₂ 1 1 = ![0, 1] := by
    rw [root_one]
    funext t
    fin_cases t <;> rfl
  have h2 : root typeA₂ (typeA₂.simple 0) 1 = ![1, 1] := by
    rw [← mul_one (typeA₂.simple 0), root_mul, h1, (typeA₂_apply 0 1).1, sub_zero]
  have neg : ∀ a b : ℝ, -![a, b] = ![-a, -b] := fun a b => by simp
  apply Set.Subset.antisymm
  · rintro _ ⟨w, s, rfl⟩
    induction w using typeA₂.toCoxeterSystem.simple_induction_left with
    | one =>
      fin_cases s
      · exact .inl h0
      · exact .inr (.inl h1)
    | mul_simple_left w t ih =>
      rw [root_mul, typeA₂.toCoxeterSystem_simple]
      have key : ∀ a b : ℝ, typeA₂.titsRepresentation (typeA₂.simple t) ![a, b] =
          if t = 0 then ![b - a, b] else ![a, a - b] := fun a b => by
        fin_cases t
        · exact (typeA₂_apply a b).1
        · exact (typeA₂_apply a b).2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ih ⊢
      rcases ih with h | h | h | h | h | h <;> rw [h, key] <;> split_ifs <;> norm_num
  · have m0 : ![(1 : ℝ), 0] ∈ rootSystem typeA₂ := ⟨_, _, h0⟩
    have m1 : ![(0 : ℝ), 1] ∈ rootSystem typeA₂ := ⟨_, _, h1⟩
    have m2 : ![(1 : ℝ), 1] ∈ rootSystem typeA₂ := ⟨_, _, h2⟩
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact m0
    · exact m1
    · exact m2
    · simpa [neg] using neg_mem_rootSystem typeA₂ m0
    · simpa [neg] using neg_mem_rootSystem typeA₂ m1
    · simpa [neg] using neg_mem_rootSystem typeA₂ m2

/-! ### The infinite dihedral group -/

/-- In the infinite dihedral group the element `(s₀ s₁) ^ n` takes `e₀` to
`(2 n + 1) e₀ + 2 n e₁`. -/
theorem root_infiniteDihedral (n : ℕ) :
    root infiniteDihedral ((infiniteDihedral.simple 0 * infiniteDihedral.simple 1) ^ n) 0 =
      ![2 * (n : ℝ) + 1, 2 * n] := by
  induction n with
  | zero =>
    rw [pow_zero, root_one]
    funext t
    fin_cases t <;> simp
  | succ n ih =>
    have h0 : ∀ a b : ℝ, infiniteDihedral.titsRepresentation (infiniteDihedral.simple 0) ![a, b] =
        ![2 * b - a, b] := fun a b => by
      funext t
      rw [titsRepresentation_simple_apply]
      fin_cases t <;> norm_num [Fin.sum_univ_two, CoxeterMatrix.geometricCartanMatrix,
        infiniteDihedral]
      ring
    have h1 : ∀ a b : ℝ, infiniteDihedral.titsRepresentation (infiniteDihedral.simple 1) ![a, b] =
        ![a, 2 * a - b] := fun a b => by
      funext t
      rw [titsRepresentation_simple_apply]
      fin_cases t <;> norm_num [Fin.sum_univ_two, CoxeterMatrix.geometricCartanMatrix,
        infiniteDihedral]
      ring
    rw [pow_succ', mul_assoc, root_mul, root_mul, ih, h1, h0]
    congr 1
    · push_cast
      ring
    · congr 1
      push_cast
      ring

/-- The infinite dihedral group has infinitely many roots. -/
theorem infinite_rootSystem_infiniteDihedral : (rootSystem infiniteDihedral).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ![2 * (n : ℝ) + 1, 2 * n])
    (fun m n h => ?_) fun n => ⟨_, _, root_infiniteDihedral n⟩
  have := congrFun h 1
  simpa using this

end Published3.Coxeter.RootSanity
