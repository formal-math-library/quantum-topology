import Canon.Subfactor.Witnesses.MatrixAmplification

/-!
# Isometries of Cuntz type commuting with a factor of type II₁

An injection `j` of index sets gives two operators between the spaces of square-summable
sequences: the composition with `j` (`GroupVonNeumann.lpComp`) and its adjoint, the extension
by zero along `j` (`GroupVonNeumann.lpExtendZero`), which is an isometry. Finitely many
injections of a set into itself whose ranges partition the set therefore give isometries with
pairwise orthogonal ranges adding up to the whole space
(`GroupVonNeumann.isIsometryFamily_lpExtendZero`): a representation of the Cuntz relations.

On `ℓ²(G)`, the extension by zero along a map that commutes with the left multiplications by a
subgroup `Λ` commutes with the group von Neumann algebra `L(Λ)`
(`GroupVonNeumann.mul_lpExtendZero_of_mem_groupVN`). For `G = Perm ℕ × ℤ`, the copy `Λ` of
`Perm ℕ` and the maps `(σ, m) ↦ (σ, n * m + i)`, `i < n`, this gives a factor of type II₁
together with `n` isometries of Cuntz type of its Hilbert space that commute with it
(`GroupVonNeumann.exists_isIIOneFactor_isIsometryFamily`). With such a family the matrix
amplification of `Canon.Subfactor.Witnesses.MatrixAmplification` can be iterated on one and
the same Hilbert space.

The file only provides examples and lemmas; it defines no notion of the library.
-/

open scoped InnerProductSpace ENNReal

namespace GroupVonNeumann

section Pullback

variable {ι κ : Type*}

/-- Sums of squares along an injection are bounded by the square of the norm. -/
theorem sum_rpow_comp_le {j : ι → κ} (hj : Function.Injective j) (f : GroupL2 κ)
    (s : Finset ι) :
    ∑ a ∈ s, ‖f (j a)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.sum_rpow_le_norm_rpow hp f (s.image j)
  rwa [Finset.sum_image (fun a _ b _ hab => hj hab)] at h1

/-- Composition with an injection of the index sets preserves square-summability. -/
theorem memℓp_two_comp_injective {j : ι → κ} (hj : Function.Injective j) (f : GroupL2 κ) :
    Memℓp (fun a => f (j a)) 2 :=
  memℓp_gen' (sum_rpow_comp_le hj f)

/-- Composition of sequences with an injection of the index sets, as a linear map. -/
noncomputable def lpCompLin (j : ι → κ) (hj : Function.Injective j) :
    GroupL2 κ →ₗ[ℂ] GroupL2 ι where
  toFun f := ⟨fun a => f (j a), memℓp_two_comp_injective hj f⟩
  map_add' f g := by ext a; rfl
  map_smul' c f := by ext a; rfl

/-- Composition with an injection does not increase the norm. -/
theorem norm_lpCompLin_le (j : ι → κ) (hj : Function.Injective j) (f : GroupL2 κ) :
    ‖lpCompLin j hj f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg f) (sum_rpow_comp_le hj f)

/-- Composition of square-summable sequences with an injection `j` of the index sets:
`(lpComp j f) a = f (j a)`. -/
noncomputable def lpComp (j : ι → κ) (hj : Function.Injective j) : GroupL2 κ →L[ℂ] GroupL2 ι :=
  (lpCompLin j hj).mkContinuous 1 (norm_lpCompLin_le j hj)

variable {j : ι → κ} (hj : Function.Injective j)

/-- Coordinates of a sequence composed with an injection. -/
theorem lpComp_apply (f : GroupL2 κ) (a : ι) : lpComp j hj f a = f (j a) := rfl

/-- Composition with `j` sends the basis vector at `j a` to the basis vector at `a`. -/
theorem lpComp_delta_apply (a : ι) : lpComp j hj (delta (j a)) = delta a := by
  ext b
  rw [lpComp_apply]
  by_cases hb : b = a
  · subst hb
    rw [delta_apply_self, delta_apply_self]
  · rw [delta_apply_ne hb, delta_apply_ne (fun h => hb (hj h))]

/-- Composition with `j` kills the basis vectors outside the range of `j`. -/
theorem lpComp_delta_of_notMem {k : κ} (hk : k ∉ Set.range j) : lpComp j hj (delta k) = 0 := by
  ext b
  rw [lpComp_apply, delta_apply_ne (fun h => hk ⟨b, h⟩)]
  rfl

/-- Extension by zero of square-summable sequences along an injection `j` of the index sets,
defined as the adjoint of the composition with `j`: it sends the basis vector at `a` to the
basis vector at `j a`. -/
noncomputable def lpExtendZero (j : ι → κ) (hj : Function.Injective j) :
    GroupL2 ι →L[ℂ] GroupL2 κ :=
  ContinuousLinearMap.adjoint (lpComp j hj)

/-- The extension by zero along `j` has the coordinates of `f` on the range of `j`. -/
theorem lpExtendZero_apply_apply (f : GroupL2 ι) (a : ι) : lpExtendZero j hj f (j a) = f a := by
  rw [← inner_delta_left (j a), lpExtendZero, ContinuousLinearMap.adjoint_inner_right,
    lpComp_delta_apply, inner_delta_left]

/-- The extension by zero along `j` vanishes outside the range of `j`. -/
theorem lpExtendZero_apply_of_notMem (f : GroupL2 ι) {k : κ} (hk : k ∉ Set.range j) :
    lpExtendZero j hj f k = 0 := by
  rw [← inner_delta_left k, lpExtendZero, ContinuousLinearMap.adjoint_inner_right,
    lpComp_delta_of_notMem hj hk, inner_zero_left]

/-- The adjoint of the extension by zero along `j` is the composition with `j`. -/
theorem adjoint_lpExtendZero : ContinuousLinearMap.adjoint (lpExtendZero j hj) = lpComp j hj := by
  rw [lpExtendZero, ContinuousLinearMap.adjoint_adjoint]

/-- The extension by zero along an injection is an isometry. -/
theorem adjoint_lpExtendZero_comp_self :
    ContinuousLinearMap.adjoint (lpExtendZero j hj) ∘L lpExtendZero j hj = 1 := by
  rw [adjoint_lpExtendZero]
  ext f a
  show lpComp j hj (lpExtendZero j hj f) a = f a
  rw [lpComp_apply, lpExtendZero_apply_apply]

/-- Extensions by zero along injections with disjoint ranges have orthogonal ranges. -/
theorem adjoint_lpExtendZero_comp_of_disjoint {j' : ι → κ} (hj' : Function.Injective j')
    (h : ∀ a b, j a ≠ j' b) :
    ContinuousLinearMap.adjoint (lpExtendZero j hj) ∘L lpExtendZero j' hj' = 0 := by
  rw [adjoint_lpExtendZero]
  ext f a
  show lpComp j hj (lpExtendZero j' hj' f) a = 0
  rw [lpComp_apply, lpExtendZero_apply_of_notMem]
  rintro ⟨b, hb⟩
  exact h a b hb.symm

/-- **Isometries of Cuntz type from a partition of the index set.** If finitely many
injections `j i : ι → ι` have pairwise disjoint ranges that cover `ι`, then the extensions by
zero along them are isometries of `ℓ²(ι)` with pairwise orthogonal ranges adding up to the
whole space. -/
theorem isIsometryFamily_lpExtendZero {I : Type*} [Fintype I] [DecidableEq I] {j : I → ι → ι}
    (hj : ∀ i, Function.Injective (j i)) (hdisj : ∀ i i' a b, j i a = j i' b → i = i')
    (hcover : ∀ k, ∃ i a, j i a = k) :
    MatrixAmplification.IsIsometryFamily (fun i => lpExtendZero (j i) (hj i)) := by
  refine ⟨fun i i' => ?_, ?_⟩
  · by_cases h : i = i'
    · subst h
      rw [if_pos rfl]
      exact adjoint_lpExtendZero_comp_self (hj i)
    · rw [if_neg h]
      exact adjoint_lpExtendZero_comp_of_disjoint (hj i) (hj i')
        (fun a b hab => h (hdisj _ _ _ _ hab))
  · ext f k
    obtain ⟨i₀, a₀, rfl⟩ := hcover k
    rw [sum_apply, lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
    · show lpExtendZero (j i₀) (hj i₀)
        (ContinuousLinearMap.adjoint (lpExtendZero (j i₀) (hj i₀)) f) (j i₀ a₀) = f (j i₀ a₀)
      rw [lpExtendZero_apply_apply, adjoint_lpExtendZero, lpComp_apply]
    · intro i _ hi
      show lpExtendZero (j i) (hj i)
        (ContinuousLinearMap.adjoint (lpExtendZero (j i) (hj i)) f) (j i₀ a₀) = 0
      rw [lpExtendZero_apply_of_notMem]
      rintro ⟨b, hb⟩
      exact hi (hdisj _ _ _ _ hb)

end Pullback

section Group

variable {G : Type*} [Group G] {j : G → G} (hj : Function.Injective j)

/-- Composition with a map that commutes with the left multiplication by `h⁻¹` commutes with
the left translation by `h`. -/
theorem lpComp_mul_leftRegular {h : G} (hh : ∀ x, j (h⁻¹ * x) = h⁻¹ * j x) :
    lpComp j hj * leftRegular G h = leftRegular G h * lpComp j hj := by
  ext f a
  show lpComp j hj (leftRegular G h f) a = leftRegular G h (lpComp j hj f) a
  rw [lpComp_apply, leftRegular_apply, leftRegular_apply, lpComp_apply, hh]

/-- Extension by zero along a map that commutes with the left multiplication by `h` commutes
with the left translation by `h`. -/
theorem leftRegular_mul_lpExtendZero {h : G} (hh : ∀ x, j (h * x) = h * j x) :
    leftRegular G h * lpExtendZero j hj = lpExtendZero j hj * leftRegular G h := by
  have h1 := lpComp_mul_leftRegular hj (h := h⁻¹) (by simpa using hh)
  have h2 := congrArg star h1
  rw [star_mul, star_mul, star_leftRegular, inv_inv, ContinuousLinearMap.star_eq_adjoint] at h2
  exact h2

/-- Extension by zero along a map that commutes with the left multiplications by the elements
of a subgroup `Λ` commutes with the group von Neumann algebra `L(Λ)`. -/
theorem mul_lpExtendZero_of_mem_groupVN {Λ : Subgroup G} (hΛ : ∀ h ∈ Λ, ∀ x, j (h * x) = h * j x)
    {x : GroupL2 G →L[ℂ] GroupL2 G} (hx : x ∈ groupVN Λ) :
    x * lpExtendZero j hj = lpExtendZero j hj * x :=
  (mem_groupVN_iff.mp hx (lpExtendZero j hj)
    (fun h hh => leftRegular_mul_lpExtendZero hj (hΛ h hh))).symm

end Group

section Concrete

/-- The map `(σ, m) ↦ (σ, n * m + i)` of the group `Perm ℕ × ℤ` into itself. -/
def scaleShift (n : ℕ) (i : Fin n) (g : Equiv.Perm ℕ × Multiplicative ℤ) :
    Equiv.Perm ℕ × Multiplicative ℤ :=
  (g.1, Multiplicative.ofAdd ((n : ℤ) * Multiplicative.toAdd g.2 + ((i : ℕ) : ℤ)))

/-- The maps `(σ, m) ↦ (σ, n * m + i)` are injective for `n ≠ 0`. -/
theorem scaleShift_injective (n : ℕ) [NeZero n] (i : Fin n) :
    Function.Injective (scaleShift n i) := by
  rintro ⟨σ, m⟩ ⟨τ, k⟩ h
  have h1 : σ = τ := congrArg Prod.fst h
  have h2 : (n : ℤ) * Multiplicative.toAdd m + ((i : ℕ) : ℤ)
      = (n : ℤ) * Multiplicative.toAdd k + ((i : ℕ) : ℤ) :=
    Multiplicative.ofAdd.injective (congrArg Prod.snd h)
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h3 : Multiplicative.toAdd m = Multiplicative.toAdd k :=
    mul_left_cancel₀ hn (add_right_cancel h2)
  rw [h1, Multiplicative.toAdd.injective h3]

/-- The ranges of the maps `(σ, m) ↦ (σ, n * m + i)`, `i < n`, are pairwise disjoint. -/
theorem scaleShift_disjoint (n : ℕ) (i i' : Fin n) (a b : Equiv.Perm ℕ × Multiplicative ℤ)
    (h : scaleShift n i a = scaleShift n i' b) : i = i' := by
  have h2 : (n : ℤ) * Multiplicative.toAdd a.2 + ((i : ℕ) : ℤ)
      = (n : ℤ) * Multiplicative.toAdd b.2 + ((i' : ℕ) : ℤ) :=
    Multiplicative.ofAdd.injective (congrArg Prod.snd h)
  have h3 := congrArg (fun z : ℤ => z % (n : ℤ)) h2
  simp only [Int.mul_add_emod_self_left] at h3
  have hi : ((i : ℕ) : ℤ) % (n : ℤ) = ((i : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)
  have hi' : ((i' : ℕ) : ℤ) % (n : ℤ) = ((i' : ℕ) : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i'.2)
  rw [hi, hi'] at h3
  exact Fin.ext (by exact_mod_cast h3)

/-- The ranges of the maps `(σ, m) ↦ (σ, n * m + i)`, `i < n`, cover `Perm ℕ × ℤ`. -/
theorem scaleShift_cover (n : ℕ) [NeZero n] (k : Equiv.Perm ℕ × Multiplicative ℤ) :
    ∃ (i : Fin n) (a : Equiv.Perm ℕ × Multiplicative ℤ), scaleShift n i a = k := by
  have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
  set z : ℤ := Multiplicative.toAdd k.2 with hz
  have h0 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z hn.ne'
  have h1 : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z hn
  refine ⟨⟨(z % (n : ℤ)).toNat, by omega⟩, (k.1, Multiplicative.ofAdd (z / (n : ℤ))), ?_⟩
  refine Prod.ext rfl ?_
  show Multiplicative.ofAdd ((n : ℤ) * (z / (n : ℤ)) + (((z % (n : ℤ)).toNat : ℕ) : ℤ)) = k.2
  rw [Int.toNat_of_nonneg h0, Int.mul_ediv_add_emod]
  rfl

/-- The copy `Perm ℕ × 1` of the group of all permutations of `ℕ` in `Perm ℕ × ℤ`. -/
def permCopy : Subgroup (Equiv.Perm ℕ × Multiplicative ℤ) :=
  Subgroup.prod ⊤ ⊥

/-- The maps `(σ, m) ↦ (σ, n * m + i)` commute with the left multiplications by the elements
of the copy of `Perm ℕ`. -/
theorem scaleShift_mul (n : ℕ) (i : Fin n) {h : Equiv.Perm ℕ × Multiplicative ℤ}
    (hh : h ∈ permCopy) (x : Equiv.Perm ℕ × Multiplicative ℤ) :
    scaleShift n i (h * x) = h * scaleShift n i x := by
  have h2 : h.2 = 1 := (Subgroup.mem_prod.mp hh).2
  refine Prod.ext rfl ?_
  show Multiplicative.ofAdd ((n : ℤ) * Multiplicative.toAdd (h.2 * x.2) + ((i : ℕ) : ℤ))
    = h.2 * Multiplicative.ofAdd ((n : ℤ) * Multiplicative.toAdd x.2 + ((i : ℕ) : ℤ))
  rw [h2, one_mul, one_mul]

/-- The group von Neumann algebra of the copy of `Perm ℕ`, acting on `ℓ²(Perm ℕ × ℤ)`, is a
factor of type II₁. -/
theorem isIIOneFactor_groupVN_permCopy : (groupVN permCopy).IsIIOneFactor := by
  refine isIIOneFactor_groupVN permCopy ⟨(Equiv.swap 0 1, 1), ?_, ?_⟩ ?_
  · exact Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl⟩
  · intro h
    have := congrArg (fun g : Equiv.Perm ℕ × Multiplicative ℤ => g.1 0) h
    simp at this
  · intro g hg hg1
    have hg2 : g.2 = 1 := (Subgroup.mem_prod.mp hg).2
    have hσ : g.1 ≠ 1 := fun h => hg1 (Prod.ext h hg2)
    have hinf := (perm_conjClass_infinite g.1 hσ).image
      (f := fun τ : Equiv.Perm ℕ => ((τ, 1) : Equiv.Perm ℕ × Multiplicative ℤ))
      (fun τ _ τ' _ h => congrArg Prod.fst h)
    refine hinf.mono ?_
    rintro _ ⟨τ, ⟨ρ, -, rfl⟩, rfl⟩
    refine ⟨(ρ, 1), Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl⟩, ?_⟩
    refine Prod.ext rfl ?_
    show (1 : Multiplicative ℤ) = 1 * g.2 * 1⁻¹
    rw [hg2]
    simp

/-- **A factor of type II₁ with a commuting family of isometries of Cuntz type.** For every
`n ≥ 1` there are a Hilbert space `H`, a factor `N₀` of type II₁ on `H` and isometries
`v 0, …, v (n - 1)` of `H` into itself, with pairwise orthogonal ranges adding up to `H`, that
commute with `N₀`. Here `H = ℓ²(Perm ℕ × ℤ)`, `N₀` is the von Neumann algebra of the copy of
`Perm ℕ`, and `v i` is the extension by zero along `(σ, m) ↦ (σ, n * m + i)`. -/
theorem exists_isIIOneFactor_isIsometryFamily (n : ℕ) [NeZero n] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N₀ : VonNeumannAlgebra H) (v : Fin n → H →L[ℂ] H),
      N₀.IsIIOneFactor ∧ MatrixAmplification.IsIsometryFamily v ∧
        ∀ i, ∀ x ∈ N₀, x * v i = v i * x :=
  ⟨GroupL2 (Equiv.Perm ℕ × Multiplicative ℤ), inferInstance, inferInstance, inferInstance,
    groupVN permCopy, fun i => lpExtendZero (scaleShift n i) (scaleShift_injective n i),
    isIIOneFactor_groupVN_permCopy,
    isIsometryFamily_lpExtendZero (scaleShift_injective n) (scaleShift_disjoint n)
      (scaleShift_cover n),
    fun i _ hx => mul_lpExtendZero_of_mem_groupVN (scaleShift_injective n i)
      (fun _ hh y => scaleShift_mul n i hh y) hx⟩

end Concrete

end GroupVonNeumann
