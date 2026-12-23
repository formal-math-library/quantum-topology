import Canon.Lemmas.Subfactor.JonesTowerRestart
import Canon.Lemmas.Subfactor.SelfSimilarTower
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Subfactor.Witnesses.MatrixAmplification

/-!
# A Jones tower of von Neumann algebras on one Hilbert space

Let `N₀` be a factor of type II₁ on a Hilbert space `H`, and let `v 0, …, v (n - 1)` be
isometries of `H` into itself, with pairwise orthogonal ranges adding up to `H`, that commute
with `N₀`. The operators on `H` all of whose matrix entries `(v i)† ∘ x ∘ v j` lie in a von
Neumann algebra `A` on `H` form the von Neumann algebra of matrices over `A`
(`MatrixAmplification.matrices`), which again acts on `H`. Iterating this gives the tower
`N₀ ⊆ M_n(N₀) ⊆ M_n(M_n(N₀)) ⊆ ⋯` of factors of type II₁ on the one space `H`
(`Subfactor.SelfSimilar.level`, `Subfactor.SelfSimilar.isIIOneFactor_level`).

The main result, `Subfactor.SelfSimilar.exists_isJonesTower_level`, is that this tower, with the
projections `Subfactor.SelfSimilar.jones v` and a linear functional on the bounded operators
that restricts to the trace of every level, is the Jones tower of the inclusion
`N₀ ⊆ M_n(N₀)`, and that every step of the tower has index `n²`. The algebraic properties of
the tower are proved in `Canon/Lemmas/Subfactor/SelfSimilarTower.lean`.

The file only provides examples; it defines no notion of the library.
-/

open scoped ENNReal

namespace Subfactor

namespace SelfSimilar

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- The levels of the self-similar tower over a von Neumann algebra `N₀` on `H`, for isometries
`v i` of `H` into itself: `N₀`, the matrices over `N₀`, the matrices over these, and so on. All
levels are von Neumann algebras on `H`. -/
noncomputable def level (v : Fin n → H →L[ℂ] H) (N₀ : VonNeumannAlgebra H) :
    ℕ → VonNeumannAlgebra H
  | 0 => N₀
  | k + 1 => MatrixAmplification.matrices v (level v N₀ k)

variable {v : Fin n → H →L[ℂ] H} {N₀ : VonNeumannAlgebra H}

/-- Every level of the self-similar tower over a factor of type II₁ is a factor of type II₁. -/
theorem isIIOneFactor_level [NeZero n] (hv : MatrixAmplification.IsIsometryFamily v)
    (hN₀ : N₀.IsIIOneFactor) (k : ℕ) : (level v N₀ k).IsIIOneFactor := by
  induction k with
  | zero => exact hN₀
  | succ k ih => exact MatrixAmplification.isIIOneFactor_matrices hv ih

/-- A diagonal matrix entry of a diagonal coefficient with respect to the matrix units of the
isometries is the corresponding diagonal matrix entry of the operator. -/
theorem entry_coeff_unit (hv : MatrixAmplification.IsIsometryFamily v) (i₀ i : Fin n)
    (x : H →L[ℂ] H) :
    MatrixAmplification.entry v i₀ i₀
      (MatrixAmplification.coeff (MatrixAmplification.unit v) i i x) = star (v i) * x * v i := by
  have h : MatrixAmplification.coeff (MatrixAmplification.unit v) i i x =
      diag v (star (v i) * x * v i) := by
    unfold MatrixAmplification.coeff diag
    refine Finset.sum_congr rfl fun k _ => ?_
    show v k * star (v i) * x * (v i * star (v k)) = v k * (star (v i) * x * v i) * star (v k)
    simp only [mul_assoc]
  have h2 : MatrixAmplification.entry v i₀ i₀ (diag v (star (v i) * x * v i)) =
      star (v i₀) * diag v (star (v i) * x * v i) * v i₀ := (mul_assoc _ _ _).symm
  rw [h, h2, entry_diag hv.1, if_pos rfl]

/-- A functional that restricts to a trace of `A` and is the average of its values on the
diagonal matrix entries restricts to a trace of the matrices over `A`. -/
theorem isTrace_matrices [NeZero n] (hv : MatrixAmplification.IsIsometryFamily v)
    {A : VonNeumannAlgebra H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ} (hA : A.IsTrace (fun x => tr x))
    (hself : ∀ x ∈ MatrixAmplification.matrices v A,
      tr x = (n : ℂ)⁻¹ * ∑ i, tr (star (v i) * x * v i)) :
    (MatrixAmplification.matrices v A).IsTrace (fun x => tr x) := by
  have i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have h1 := MatrixAmplification.isTrace_ampTrace (MatrixAmplification.isMatrixUnits_unit hv)
    (MatrixAmplification.unit_mem_matrices hv A) (MatrixAmplification.isTrace_diagonal hv i₀ hA)
  have heq : ∀ x ∈ MatrixAmplification.matrices v A, tr x =
      MatrixAmplification.ampTrace (MatrixAmplification.unit v)
        (fun T => tr (MatrixAmplification.entry v i₀ i₀ T)) x := by
    intro x hx
    rw [hself x hx]
    unfold MatrixAmplification.ampTrace
    rw [Fintype.card_fin]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg tr (entry_coeff_unit hv i₀ i x).symm
  obtain ⟨⟨ξ, hξ, hval⟩, h1', hcomm, hf⟩ := h1
  exact ⟨⟨ξ, hξ, fun x hx => (heq x hx).trans (hval x hx)⟩, (heq 1 (one_mem _)).trans h1',
    fun x hx y hy => by
      show tr (x * y) = tr (y * x)
      rw [heq _ (mul_mem hx hy), heq _ (mul_mem hy hx)]
      exact hcomm x hx y hy,
    fun x hx h0 => hf x hx (by rw [← heq _ (mul_mem (star_mem hx) hx)]; exact h0)⟩

/-- **The self-similar tower is a Jones tower of von Neumann algebras on one Hilbert space.**
Let `N₀` be a factor of type II₁ on `H` and `v 0, …, v (n - 1)` isometries of `H` into itself,
with pairwise orthogonal ranges adding up to `H`, that commute with `N₀`. Then the von Neumann
algebras `N₀ ⊆ M_n(N₀) ⊆ M_n(M_n(N₀)) ⊆ ⋯` on `H`, with the projections `jones v` and a
suitable linear functional `tr` on the bounded operators, form the Jones tower of
`N₀ ⊆ M_n(N₀)`; the functional `tr` restricts to the trace of every level, and every step of
the tower has index `n²`. -/
theorem exists_isJonesTower_level [NeZero n] (hv : MatrixAmplification.IsIsometryFamily v)
    (hN₀ : N₀.IsIIOneFactor) (hc : ∀ i, ∀ x ∈ N₀, x * v i = v i * x) :
    ∃ tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
      IsJonesTower N₀ (MatrixAmplification.matrices v N₀)
        (fun k => (level v N₀ k).toStarSubalgebra) (jones v) tr ∧
      (∀ k, (level v N₀ k).IsTrace (fun x => tr x)) ∧
      ∀ k, jonesIndex (level v N₀ k) (level v N₀ (k + 1)) = (n : ℝ≥0∞) ^ 2 := by
  have hn : n ≠ 0 := NeZero.ne n
  have hL := isIIOneFactor_level hv hN₀
  obtain ⟨hfac, hinf, τ₀, hτ₀⟩ := hN₀
  have hv₁ : ∀ i j, star (v i) * v j = if i = j then 1 else 0 := hv.1
  have hv₂ : ∑ i, v i * star (v i) = 1 := hv.2
  have hT0 : ∀ x ∈ (level v N₀ 0).toStarSubalgebra, ∀ i, x * v i = v i * x :=
    fun x hx i => hc i x hx
  have hT : ∀ k x, x ∈ (level v N₀ (k + 1)).toStarSubalgebra ↔
      ∀ i j, star (v i) * x * v j ∈ (level v N₀ k).toStarSubalgebra := by
    intro k x
    show x ∈ MatrixAmplification.matrices v (level v N₀ k) ↔ _
    rw [MatrixAmplification.mem_matrices_iff hv]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    have h : MatrixAmplification.entry v i j x = star (v i) * x * v j :=
      (mul_assoc (star (v i)) x (v j)).symm
    rw [h]
    exact Iff.rfl
  -- the trace of `N₀` as a linear functional on all bounded operators
  obtain ⟨Ξ, hΞ, hΞ0⟩ := hτ₀.exists_vecSum
  let φ₀ : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := vecSum Ξ
      map_add' := vecSum_add Ξ
      map_smul' := fun c a => by rw [vecSum_smul, RingHom.id_apply, smul_eq_mul] }
  obtain ⟨tr, htr0, hself⟩ :=
    exists_trace (T := fun k => (level v N₀ k).toStarSubalgebra) hn hv₁ hT0 hT φ₀
  have htr : ∀ x ∈ N₀, tr x = τ₀ x := fun x hx => (htr0 x hx).trans (hΞ x hx).symm
  -- the functional restricts to the trace of every level
  have htrace : ∀ k, (level v N₀ k).IsTrace (fun x => tr x) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨⟨ξ, hξ, hval⟩, h1, hcomm, hf⟩ := hτ₀
      exact ⟨⟨ξ, hξ, fun x hx => (htr x hx).trans (hval x hx)⟩, (htr 1 (one_mem _)).trans h1,
        fun x hx y hy => by
          show tr (x * y) = tr (y * x)
          rw [htr _ (mul_mem hx hy), htr _ (mul_mem hy hx)]
          exact hcomm x hx y hy,
        fun x hx h0 => hf x hx (by rw [← htr _ (mul_mem (star_mem hx) hx)]; exact h0)⟩
    | succ k ih => exact isTrace_matrices hv ih (hself k)
  have ha : IsAlgebraicJonesTower (fun k => (level v N₀ k).toStarSubalgebra) (jones v) tr := by
    refine isAlgebraicJonesTower (T := fun k => (level v N₀ k).toStarSubalgebra) hn hv₁ hv₂ hT0 hT
      ?_ ?_ ?_ hself
    · rw [htr 1 (one_mem N₀)]
      exact hτ₀.map_one
    · intro x hx y hy
      rw [htr _ (mul_mem hx hy), htr _ (mul_mem hy hx)]
      exact hτ₀.mul_comm hx hy
    · intro x hx hx0
      refine ⟨‖ampApply Ξ x‖ ^ 2, pow_pos (norm_pos_iff.2 fun h0 => hx0 (hΞ0 x hx h0)) 2, ?_⟩
      rw [htr0 _ (mul_mem (star_mem hx) hx)]
      exact vecSum_star_mul_self Ξ x
  have hidx : ∀ k, jonesIndex (level v N₀ k) (level v N₀ (k + 1)) = (n : ℝ≥0∞) ^ 2 := by
    intro k
    rw [ha.jonesIndex_level_eq (fun j => (hL j).1) htrace k,
      tr_jones_one (T := fun k => (level v N₀ k).toStarSubalgebra) hv₁ hv₂ hT ha.tr_one hself]
    have h1 : ((n : ℂ)⁻¹ * (n : ℂ)⁻¹).re = ((n : ℝ) ^ 2)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        Complex.ofReal_re, ← mul_inv, sq]
    rw [h1, inv_inv, ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  refine ⟨tr, isJonesTower_of_isAlgebraicJonesTower (hL 0) (hL 1) (ha.mono 0) ?_ ha
    ⟨StarAlgEquiv.refl ℂ _, fun x => Iff.rfl, fun τ' hτ' x => ?_⟩, htrace, hidx⟩
  · have h := hidx 0
    have h2 : jonesIndex N₀ (MatrixAmplification.matrices v N₀) = (n : ℝ≥0∞) ^ 2 := h
    rw [h2]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
  · exact IsTrace.eq_of_isFactor (hL 1).1 hτ' (htrace 1) x.2

end SelfSimilar

end Subfactor
