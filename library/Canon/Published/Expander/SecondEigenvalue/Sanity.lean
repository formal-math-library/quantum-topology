/-
Tests for the second eigenvalue of a regular graph and for Cayley graphs.
-/
import Canon.Published.Expander.SecondEigenvalue
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Cayley

namespace Published.Expander

namespace SecondEigenvalueSanity

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The condition on functions with sum zero -/

/-- A function is orthogonal to the constant functions if its values add up to zero. -/
theorem mem_orthogonal_iff {V : Type*} [Fintype V] (f : EuclideanSpace ℝ V) :
    f ∈ (ℝ ∙ WithLp.toLp 2 (1 : V → ℝ))ᗮ ↔ ∑ v, f v = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
  simp

/-- The second eigenvalue is at most `c` if and only if the adjacency matrix multiplies the norm of
every function with sum zero by at most `c`. -/
theorem secondEigenvalue_le_iff (A : Matrix V V ℝ) {c : ℝ} (hc : 0 ≤ c) :
    secondEigenvalue A ≤ c ↔
      ∀ f : V → ℝ, ∑ v, f v = 0 → ∑ v, (A *ᵥ f) v ^ 2 ≤ c ^ 2 * ∑ v, f v ^ 2 := by
  have key : ∀ f : EuclideanSpace ℝ V, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A f‖ ≤ c * ‖f‖ ↔
      ∑ v, (A *ᵥ f) v ^ 2 ≤ c ^ 2 * ∑ v, f v ^ 2 := by
    intro f
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    rfl
  unfold secondEigenvalue
  rw [ContinuousLinearMap.opNorm_le_iff hc]
  constructor
  · intro h f hf
    exact (key (WithLp.toLp 2 f)).1 (h ⟨WithLp.toLp 2 f, (mem_orthogonal_iff _).2 hf⟩)
  · rintro h ⟨f, hf⟩
    exact (key f).2 (h f ((mem_orthogonal_iff f).1 hf))

/-- The second eigenvalue is nonnegative. -/
theorem secondEigenvalue_nonneg (A : Matrix V V ℝ) : 0 ≤ secondEigenvalue A := by
  unfold secondEigenvalue
  positivity

/-- An eigenvalue with an eigenfunction whose values add up to zero is, in absolute value, at most
the second eigenvalue. -/
theorem abs_le_secondEigenvalue (A : Matrix V V ℝ) {μ : ℝ} {f : V → ℝ} (hf : f ≠ 0)
    (h0 : ∑ v, f v = 0) (h : A *ᵥ f = μ • f) : |μ| ≤ secondEigenvalue A := by
  have h1 := (secondEigenvalue_le_iff A (secondEigenvalue_nonneg A)).1
    le_rfl f h0
  rw [h] at h1
  have h2 : 0 < ∑ v, f v ^ 2 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨v, Finset.mem_univ v, by
      have : f v ≠ 0 := hv
      positivity⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at h1
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_right h1 h2) (secondEigenvalue_nonneg A)

/-- If a matrix multiplies all functions with sum zero by the same number, then its second
eigenvalue is the absolute value of this number. -/
theorem secondEigenvalue_eq_abs [Nontrivial V] (A : Matrix V V ℝ) {μ : ℝ}
    (h : ∀ f : V → ℝ, ∑ v, f v = 0 → A *ᵥ f = μ • f) : secondEigenvalue A = |μ| := by
  refine le_antisymm ((secondEigenvalue_le_iff A (abs_nonneg μ)).2 fun f hf => ?_) ?_
  · rw [h f hf]
    simp [mul_pow, ← Finset.mul_sum]
  · obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    have h0 : ∑ x, (Pi.single v 1 - Pi.single w 1 : V → ℝ) x = 0 := by simp
    refine abs_le_secondEigenvalue A (fun h1 => ?_) h0 (h _ h0)
    have h2 := congrFun h1 v
    simp [hvw] at h2

/-! ### Eigenvalues of a symmetric regular graph -/

/-- Every eigenvalue of a symmetric matrix with nonnegative entries and constant row sums is at most
the row sum. -/
theorem eigenvalues_le {A : Matrix V V ℝ} (hA : A.IsHermitian) {d : ℝ} (h0 : ∀ v w, 0 ≤ A v w)
    (hd : ∀ v, ∑ w, A v w = d) (i : V) : hA.eigenvalues i ≤ d := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (fun v => |hA.eigenvectorBasis i v|)
    ⟨i, Finset.mem_univ i⟩
  have h1 := congrFun (hA.mulVec_eigenvectorBasis i) v
  have hne : 0 < |hA.eigenvectorBasis i v| := by
    by_contra h
    have h2 : hA.eigenvectorBasis i = 0 := by
      ext w
      have := (hv w (Finset.mem_univ w)).trans (not_lt.1 h)
      simpa using this
    exact hA.eigenvectorBasis.orthonormal.ne_zero i h2
  refine le_trans (le_abs_self _) (le_of_mul_le_mul_right ?_ hne)
  rw [← abs_mul]
  calc |hA.eigenvalues i * hA.eigenvectorBasis i v|
      = |∑ w, A v w * hA.eigenvectorBasis i w| := congrArg _ h1.symm
    _ ≤ ∑ w, |A v w * hA.eigenvectorBasis i w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w, A v w * |hA.eigenvectorBasis i v| := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul, abs_of_nonneg (h0 v w)]
        exact mul_le_mul_of_nonneg_left (hv w (Finset.mem_univ w)) (h0 v w)
    _ = d * |hA.eigenvectorBasis i v| := by rw [← Finset.sum_mul, hd]

/-- The squares of the coefficients of a function in the basis of eigenvectors add up to the square
of its norm. -/
theorem sum_sq_eq {A : Matrix V V ℝ} (hA : A.IsHermitian) (f : V → ℝ) :
    ∑ v, f v ^ 2 = ∑ i, (⇑(hA.eigenvectorBasis i) ⬝ᵥ f) ^ 2 := by
  have h := hA.eigenvectorBasis.sum_sq_inner_right (WithLp.toLp 2 f)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- The coefficient of `A f` at an eigenvector is the eigenvalue times that of `f`. -/
theorem dotProduct_mulVec_eigenvectorBasis {A : Matrix V V ℝ} (hA : A.IsHermitian) (f : V → ℝ)
    (i : V) : ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ f) =
      hA.eigenvalues i * (⇑(hA.eigenvectorBasis i) ⬝ᵥ f) := by
  have h : Aᵀ = A := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hA
  rw [dotProduct_mulVec, ← mulVec_transpose, h, hA.mulVec_eigenvectorBasis, smul_dotProduct,
    smul_eq_mul]

/-- **The second eigenvalue of a regular graph.**  For the adjacency matrix of a graph in which all
vertices have the same degree `d`, with eigenvalues `λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ`, it is the maximum of `|λ₂|`
and `|λₙ|`. -/
theorem secondEigenvalue_eq_max [Nontrivial V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {d : ℝ}
    (h0 : ∀ v w, 0 ≤ A v w) (hd : ∀ v, ∑ w, A v w = d) :
    secondEigenvalue A = max |hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩|
      |hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩| := by
  set e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have hev : ∀ k, hA.eigenvalues (e k) = hA.eigenvalues₀ k := fun k => by
    simp [Matrix.IsHermitian.eigenvalues, he]
  -- the sums of the eigenfunctions
  have hsum : ∀ i, (hA.eigenvalues i - d) * ∑ v, hA.eigenvectorBasis i v = 0 := by
    intro i
    have h1 := dotProduct_mulVec_eigenvectorBasis hA 1 i
    have h2 : A *ᵥ (1 : V → ℝ) = d • 1 := by
      ext v
      simp [mulVec, dotProduct, hd]
    rw [h2, dotProduct_smul, smul_eq_mul, dotProduct_one] at h1
    rw [sub_mul, h1, sub_self]
  have h1 : (0 : ℕ) < Fintype.card V := Fintype.card_pos
  -- the eigenvalues other than the first one
  have hge : ∀ k : Fin (Fintype.card V), k ≠ ⟨0, h1⟩ →
      |hA.eigenvalues₀ k| ≤ secondEigenvalue A := by
    intro k hk
    have hor : ∀ i j, ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis j) =
        if i = j then 1 else 0 := by
      intro i j
      have h2 := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal i j
      rw [PiLp.inner_apply] at h2
      rw [← h2]
      simp [dotProduct, mul_comm]
    by_cases hk0 : ∑ v, hA.eigenvectorBasis (e k) v = 0
    · rw [← hev]
      refine abs_le_secondEigenvalue A (fun h2 => ?_) hk0 (hA.mulVec_eigenvectorBasis (e k))
      have h3 := hor (e k) (e k)
      rw [h2, zero_dotProduct, if_pos rfl] at h3
      exact zero_ne_one h3
    · have hkd : hA.eigenvalues (e k) = d :=
        sub_eq_zero.1 ((mul_eq_zero.1 (hsum (e k))).resolve_right hk0)
      have h0d : hA.eigenvalues (e ⟨0, h1⟩) = d := by
        refine le_antisymm (eigenvalues_le hA h0 hd _) ?_
        rw [← hkd, hev, hev]
        exact hA.eigenvalues₀_antitone (Fin.le_def.2 (Nat.zero_le _))
      rw [← hev, hkd]
      refine abs_le_secondEigenvalue A
        (f := (∑ v, hA.eigenvectorBasis (e ⟨0, h1⟩) v) • ⇑(hA.eigenvectorBasis (e k)) -
          (∑ v, hA.eigenvectorBasis (e k) v) • ⇑(hA.eigenvectorBasis (e ⟨0, h1⟩)))
        (fun h2 => ?_) ?_ ?_
      · have h3 := congrArg (fun f => ⇑(hA.eigenvectorBasis (e ⟨0, h1⟩)) ⬝ᵥ f) h2
        simp only [dotProduct_sub, dotProduct_smul, hor, e.apply_eq_iff_eq, if_neg hk.symm,
          mul_zero, zero_sub, if_pos, dotProduct_zero, smul_eq_mul, mul_one, neg_eq_zero] at h3
        exact hk0 h3
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        ring
      · rw [mulVec_sub, mulVec_smul, mulVec_smul, hA.mulVec_eigenvectorBasis,
          hA.mulVec_eigenvectorBasis, hkd, h0d, smul_sub, smul_comm d, smul_comm d]
  refine le_antisymm ?_ (max_le (hge _ ?_) (hge _ ?_))
  · rw [secondEigenvalue_le_iff A (le_max_of_le_left (abs_nonneg _))]
    intro f hf
    rw [sum_sq_eq hA, sum_sq_eq hA f, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [dotProduct_mulVec_eigenvectorBasis, mul_pow]
    obtain ⟨k, rfl⟩ := e.surjective i
    have hlast : ∀ k : Fin (Fintype.card V), hA.eigenvalues₀ ⟨Fintype.card V - 1,
        Nat.sub_lt Fintype.card_pos one_pos⟩ ≤ hA.eigenvalues₀ k := fun k =>
      hA.eigenvalues₀_antitone (Fin.le_def.2 (Nat.le_sub_one_of_lt k.2))
    rcases le_or_gt (hA.eigenvalues₀ k) (hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩) with hk | hk
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hev, sq_le_sq, abs_of_nonneg (le_max_of_le_left (abs_nonneg (hA.eigenvalues₀ _))),
        max_comm]
      exact abs_le_max_abs_abs (hlast k) hk
    · have hz : ∀ i, i ≠ e k → ∑ v, hA.eigenvectorBasis i v = 0 := by
        intro i hi
        obtain ⟨j, rfl⟩ := e.surjective i
        refine (mul_eq_zero.1 (hsum (e j))).resolve_left (sub_ne_zero.2 (ne_of_lt ?_))
        refine lt_of_le_of_lt ?_ (hk.trans_le ((hev k).symm.trans_le (eigenvalues_le hA h0 hd _)))
        rw [hev]
        refine hA.eigenvalues₀_antitone (Fin.le_def.2 (Nat.one_le_iff_ne_zero.2 fun hj => ?_))
        have hk0 : (k : ℕ) = 0 := by
          by_contra h
          exact hk.not_ge (hA.eigenvalues₀_antitone (Fin.le_def.2 (Nat.one_le_iff_ne_zero.2 h)))
        exact hi (congrArg e (Fin.ext (hj.trans hk0.symm)))
      have h2 : ∀ g : V → ℝ, ∑ v, g v =
          (∑ v, hA.eigenvectorBasis (e k) v) * (⇑(hA.eigenvectorBasis (e k)) ⬝ᵥ g) := by
        intro g
        have h3 := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 1) (WithLp.toLp 2 g)
        rw [Finset.sum_eq_single (e k) (fun i _ hi => by
          have := hz i hi
          simp only [PiLp.inner_apply] at *
          simp [this]) (by simp)] at h3
        simp only [PiLp.inner_apply] at h3
        simpa [dotProduct, mul_comm] using h3.symm
      have h3 : ∑ v, hA.eigenvectorBasis (e k) v ≠ 0 := by
        intro h
        have h4 := h2 1
        rw [h, zero_mul] at h4
        simp at h4
      have h4 : ⇑(hA.eigenvectorBasis (e k)) ⬝ᵥ f = 0 :=
        (mul_eq_zero.1 ((h2 f).symm.trans hf)).resolve_left h3
      simp [h4]
  · simp [Fin.ext_iff]
  · have := Fintype.one_lt_card (α := V)
    simp only [ne_eq, Fin.ext_iff]
    omega

/-- **The expander mixing lemma.**  In a graph with `n` vertices of degree `d`, the number of edges
from a set `S` of vertices to a set `T` differs from `d |S| |T| / n` by at most the square root of
`|S| |T|` times the second eigenvalue. -/
theorem abs_sum_sub_le (A : Matrix V V ℝ) {d : ℝ} (hd : ∀ v, ∑ w, A v w = d) (S T : Finset V) :
    |∑ v ∈ S, ∑ w ∈ T, A v w - d * S.card * T.card / Fintype.card V| ≤
      secondEigenvalue A * √(S.card * T.card) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Finset.eq_empty_of_isEmpty]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by simp
  set f : V → ℝ := fun w => (if w ∈ T then 1 else 0) - T.card / Fintype.card V with hf
  have h0 : ∑ w, f w = 0 := by
    simp [hf, mul_div_cancel₀ _ hn]
  have h1 : ∑ w, f w ^ 2 ≤ T.card := by
    have h : ∀ w, f w ^ 2 = (if w ∈ T then (1 - 2 * (T.card / Fintype.card V : ℝ)) else 0) +
        (T.card / Fintype.card V : ℝ) ^ 2 := by
      intro w
      simp only [hf]
      split_ifs <;> ring
    have h' : (0 : ℝ) ≤ T.card ^ 2 / Fintype.card V := by positivity
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have h'' : (T.card : ℝ) * (1 - 2 * (T.card / Fintype.card V : ℝ)) +
        Fintype.card V * (T.card / Fintype.card V : ℝ) ^ 2 =
        T.card - T.card ^ 2 / Fintype.card V := by
      field_simp
      ring
    linarith
  have h2 : ∑ v ∈ S, ∑ w ∈ T, A v w - d * S.card * T.card / Fintype.card V =
      ∑ v ∈ S, (A *ᵥ f) v := by
    have h : ∀ v, (A *ᵥ f) v = ∑ w ∈ T, A v w - d * (T.card / Fintype.card V) := by
      intro v
      simp only [mulVec, dotProduct, hf, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd]
      simp
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 := (secondEigenvalue_le_iff A (secondEigenvalue_nonneg A)).1 le_rfl f h0
  rw [h2]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (secondEigenvalue_nonneg A) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc (∑ v ∈ S, (A *ᵥ f) v) ^ 2 ≤ S.card * ∑ v ∈ S, (A *ᵥ f) v ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ S.card * ∑ v, (A *ᵥ f) v ^ 2 := by
        gcongr
        exact Finset.subset_univ S
    _ ≤ S.card * (secondEigenvalue A ^ 2 * T.card) := by
        gcongr
        exact h3.trans (by gcongr)
    _ = secondEigenvalue A ^ 2 * (S.card * T.card) := by ring

/-! ### Cayley graphs -/

variable {G ι : Type*} [Group G] [DecidableEq G] [Fintype ι]

/-- For a symmetric set of generators without the identity, the entries are those of the adjacency
matrix of Mathlib's Cayley graph, in which the neighbours are reached by multiplication from the
right; the inverse exchanges the two sides. -/
theorem adjMatrix_mulCayley (S : Finset G) (h1 : 1 ∉ S) (hS : ∀ g ∈ S, g⁻¹ ∈ S)
    [DecidableRel (SimpleGraph.mulCayley (S : Set G)).Adj] (g h : G) :
    (SimpleGraph.mulCayley (S : Set G)).adjMatrix ℝ g h =
      cayleyMatrix (fun s : S => (s : G)) g⁻¹ h⁻¹ := by
  have h3 : (Finset.univ.filter fun s : S => (s : G) * g⁻¹ = h⁻¹).card =
      if h⁻¹ * g ∈ S then 1 else 0 := by
    split_ifs with hm
    · rw [Finset.card_eq_one]
      refine ⟨⟨h⁻¹ * g, hm⟩, Finset.ext fun s => ?_⟩
      simp [mul_inv_eq_iff_eq_mul, Subtype.ext_iff]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro s - hs
      exact hm (mul_inv_eq_iff_eq_mul.1 hs ▸ s.2)
  rw [SimpleGraph.adjMatrix_apply, cayleyMatrix, of_apply, h3, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  rw [SimpleGraph.mulCayley_adj']
  constructor
  · rintro ⟨-, s, hs, rfl | rfl⟩
    · simpa using hS s hs
    · simpa using hs
  · intro hm
    refine ⟨fun hgh => h1 ?_, h⁻¹ * g, hm, Or.inr (mul_inv_cancel_left h g).symm⟩
    rwa [hgh, inv_mul_cancel] at hm

variable [Fintype G]

/-- The adjacency matrix of a Cayley graph adds up the values of a function at the neighbours. -/
theorem cayleyMatrix_mulVec (s : ι → G) (f : G → ℝ) (g : G) :
    (cayleyMatrix s *ᵥ f) g = ∑ i, f (s i * g) := by
  simp only [cayleyMatrix, mulVec, dotProduct, of_apply, Finset.card_filter, Nat.cast_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

/-- The family of all elements of a group with at least two elements gives a complete graph with
loops, and its second eigenvalue is zero. -/
theorem secondEigenvalue_cayleyMatrix_id : secondEigenvalue (cayleyMatrix (id : G → G)) = 0 := by
  refine le_antisymm ?_ (secondEigenvalue_nonneg _)
  rw [secondEigenvalue_le_iff _ le_rfl]
  intro f hf
  have h : ∀ g, (cayleyMatrix (id : G → G) *ᵥ f) g = 0 := fun g => by
    rw [cayleyMatrix_mulVec, ← hf]
    exact Equiv.sum_comp (Equiv.mulRight g) f
  simp [h]

/-- If all members of the family are the identity, the graph consists of loops, and the second
eigenvalue is the degree. -/
theorem secondEigenvalue_cayleyMatrix_one [Nontrivial G] :
    secondEigenvalue (cayleyMatrix (fun _ : ι => (1 : G))) = Fintype.card ι := by
  refine (secondEigenvalue_eq_abs _ (μ := Fintype.card ι) fun f _ => ?_).trans (Nat.abs_cast _)
  ext g
  rw [cayleyMatrix_mulVec]
  simp

/-- The second eigenvalue of a complete graph is `1`. -/
theorem secondEigenvalue_complete [Nontrivial V] :
    secondEigenvalue ((⊤ : SimpleGraph V).adjMatrix ℝ) = 1 := by
  refine (secondEigenvalue_eq_abs _ (μ := -1) fun f hf => ?_).trans (by norm_num)
  ext v
  have h : ∀ w, (⊤ : SimpleGraph V).adjMatrix ℝ v w * f w = f w - if v = w then f w else 0 := by
    intro w
    by_cases hvw : v = w <;> simp [hvw]
  simp only [mulVec, dotProduct, h, Finset.sum_sub_distrib, hf]
  simp

end SecondEigenvalueSanity

end Published.Expander
