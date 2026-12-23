import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.Subfactor.TensorJonesTower
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Star.TensorProduct
import Canon.Subfactor.Witnesses.MatrixAmplification
import Canon.Lemmas.VonNeumann.TraceUnique

/-!
# Amplification of a Jones tower

For star-subalgebras `T 0 ⊆ T 1 ⊆ …` of `B` with projections `e k` and trace `tr` satisfying the
laws of the iterated basic construction, and a star-algebra `A` with a faithful normalised trace
`φ`, the algebras `T k ⊗ A` inside `B ⊗ A`, with the projections `e k ⊗ 1` and the trace
`tr ⊗ φ`, again satisfy these laws, provided `tr ⊗ φ` is strictly positive on each `T k ⊗ A`
(`Subfactor.JonesAmplification.isAlgebraicJonesTower_ampLevel`). This holds for the tower
`ℂ ⊆ M_n ⊆ M_n ⊗ M_n ⊆ ⋯` of matrix algebras (`isAlgebraicJonesTower_tensorTower`,
`isAlgebraicJonesTower_ampLevel_level`).

Taking for `A` the relative commutant `N` of a system of `n × n` matrix units in a von Neumann
algebra `M` with a trace, the map `x ↦ ∑ i j, E_{ij} ⊗ x_{ij}` identifies `M` with `M_n ⊗ N`
and `N` with `ℂ ⊗ N` (`unitsEquiv`), and carries the trace of `M` to `tr ⊗ τ`. So the amplified
tower of matrix algebras is the Jones tower of `N ⊆ M` when both are factors of type II₁
(`isJonesTower_unitsCommutant`).
-/

open scoped TensorProduct

namespace Subfactor

namespace JonesAmplification

section Amplification

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The amplification `S ⊗ A` of a star-subalgebra `S` of `B` by a star-algebra `A`: the span in
`B ⊗ A` of the pure tensors `t ⊗ a` with `t` in `S`. -/
def ampLevel (S : StarSubalgebra ℂ B) : StarSubalgebra ℂ (B ⊗[ℂ] A) where
  carrier := Submodule.span ℂ {z : B ⊗[ℂ] A | ∃ t ∈ S, ∃ a : A, z = t ⊗ₜ[ℂ] a}
  mul_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, a, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, b, rfl⟩ := hy
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.subset_span ⟨t * s, mul_mem ht hs, a * b, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  one_mem' := Submodule.subset_span ⟨1, one_mem S, 1, Algebra.TensorProduct.one_def⟩
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span ⟨1, one_mem S, 1, Algebra.TensorProduct.one_def⟩)
  star_mem' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, a, rfl⟩ := hx
      rw [TensorProduct.star_tmul]
      exact Submodule.subset_span ⟨star t, star_mem ht, star a, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [star_add]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

variable {A}

/-- Membership in the amplification of a star-subalgebra. -/
theorem mem_ampLevel {S : StarSubalgebra ℂ B} {x : B ⊗[ℂ] A} :
    x ∈ ampLevel A S ↔
      x ∈ Submodule.span ℂ {z : B ⊗[ℂ] A | ∃ t ∈ S, ∃ a : A, z = t ⊗ₜ[ℂ] a} :=
  Iff.rfl

/-- Pure tensors with first leg in `S` lie in the amplification of `S`. -/
theorem tmul_mem_ampLevel {S : StarSubalgebra ℂ B} {t : B} (ht : t ∈ S) (a : A) :
    t ⊗ₜ[ℂ] a ∈ ampLevel A S :=
  Submodule.subset_span ⟨t, ht, a, rfl⟩

/-- The amplification is monotone in the subalgebra. -/
theorem ampLevel_mono {S S' : StarSubalgebra ℂ B} (h : S ≤ S') : ampLevel A S ≤ ampLevel A S' :=
  fun _ hx => Submodule.span_mono (by
    rintro z ⟨t, ht, a, hz⟩
    exact ⟨t, h ht, a, hz⟩) hx

/-- The tensor product `tr ⊗ φ` of two linear functionals, a functional on `B ⊗ A`. -/
noncomputable def ampTr (tr : B →ₗ[ℂ] ℂ) (φ : A →ₗ[ℂ] ℂ) : B ⊗[ℂ] A →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map tr φ

omit [StarRing B] [StarModule ℂ B] [StarRing A] [StarModule ℂ A] in
/-- The value of `tr ⊗ φ` on a pure tensor. -/
theorem ampTr_tmul (tr : B →ₗ[ℂ] ℂ) (φ : A →ₗ[ℂ] ℂ) (t : B) (a : A) :
    ampTr tr φ (t ⊗ₜ[ℂ] a) = tr t * φ a := by
  simp [ampTr]

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {φ : A →ₗ[ℂ] ℂ}

/-- **Amplification of a Jones tower.** If `T 0 ⊆ T 1 ⊆ …` is a Jones tower with projections
`e k` and trace `tr`, and `φ` is a normalised trace on a star-algebra `A` such that `tr ⊗ φ` is
strictly positive on the levels `T k ⊗ A`, then `T 0 ⊗ A ⊆ T 1 ⊗ A ⊆ …` is a Jones tower with
projections `e k ⊗ 1` and trace `tr ⊗ φ`. -/
theorem isAlgebraicJonesTower_ampLevel (h : IsAlgebraicJonesTower T e tr) (hφ1 : φ 1 = 1)
    (hφ : ∀ a b, φ (a * b) = φ (b * a))
    (hpos : ∀ k, ∀ x ∈ ampLevel A (T k), x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ ampTr tr φ (star x * x) = r) :
    IsAlgebraicJonesTower (fun k => ampLevel A (T k)) (fun k => e k ⊗ₜ[ℂ] (1 : A))
      (ampTr tr φ) := by
  refine ⟨fun k => ampLevel_mono (h.mono k), ?_, fun k x hx y hy => ?_, hpos, ?_, fun k => ?_,
    fun k x hx => ?_, fun k => ?_, fun k x hx => ?_⟩
  · rw [Algebra.TensorProduct.one_def, ampTr_tmul, h.tr_one, hφ1, mul_one]
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, a, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, b, rfl⟩ := hy
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ampTr_tmul,
          ampTr_tmul, h.tr_mul_comm k t ht s hs, hφ a b]
      | zero => rw [mul_zero, zero_mul]
      | add y z _ _ hy hz => rw [mul_add, add_mul, map_add, map_add, hy, hz]
      | smul c y _ hy => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hy]
    | zero => rw [mul_zero, zero_mul]
    | add x z _ _ hx hz => rw [mul_add, add_mul, map_add, map_add, hx, hz]
    | smul c x _ hx => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hx]
  · change e 0 ⊗ₜ[ℂ] (1 : A) = 0
    rw [h.e_zero, TensorProduct.zero_tmul]
  · refine ⟨?_, ?_⟩
    · change e (k + 1) ⊗ₜ[ℂ] (1 : A) * e (k + 1) ⊗ₜ[ℂ] (1 : A) = e (k + 1) ⊗ₜ[ℂ] (1 : A)
      rw [Algebra.TensorProduct.tmul_mul_tmul, h.e_mul_self k, mul_one]
    · change star (e (k + 1) ⊗ₜ[ℂ] (1 : A)) = e (k + 1) ⊗ₜ[ℂ] (1 : A)
      rw [TensorProduct.star_tmul, h.star_e k, star_one]
  · change ∃ y ∈ ampLevel A (T k), (∀ z ∈ ampLevel A (T k),
      ampTr tr φ (y * z) = ampTr tr φ (x * z)) ∧
      e (k + 1) ⊗ₜ[ℂ] (1 : A) * x * e (k + 1) ⊗ₜ[ℂ] (1 : A) = y * e (k + 1) ⊗ₜ[ℂ] (1 : A)
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, a, rfl⟩ := hx
      obtain ⟨y, hy, hyz, hye⟩ := h.e_mul_mul_e k t ht
      refine ⟨y ⊗ₜ[ℂ] a, tmul_mem_ampLevel hy a, fun z hz => ?_, ?_⟩
      · induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨s, hs, b, rfl⟩ := hz
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            ampTr_tmul, ampTr_tmul, hyz s hs]
        | zero => rw [mul_zero, mul_zero]
        | add z w _ _ hz hw => rw [mul_add, mul_add, map_add, map_add, hz, hw]
        | smul c z _ hz => rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, hz]
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, hye, one_mul, mul_one]
    | zero =>
      exact ⟨0, zero_mem _, fun z _ => by rw [zero_mul], by rw [mul_zero, zero_mul]⟩
    | add x w _ _ hx hw =>
      obtain ⟨y, hy, hyz, hye⟩ := hx
      obtain ⟨y', hy', hyz', hye'⟩ := hw
      refine ⟨y + y', add_mem hy hy', fun z hz => ?_, ?_⟩
      · rw [add_mul, add_mul, map_add, map_add, hyz z hz, hyz' z hz]
      · rw [mul_add, add_mul, hye, hye', add_mul]
    | smul c x _ hx =>
      obtain ⟨y, hy, hyz, hye⟩ := hx
      refine ⟨c • y, (ampLevel A (T k)).smul_mem hy c, fun z hz => ?_, ?_⟩
      · rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, hyz z hz]
      · rw [mul_smul_comm, smul_mul_assoc, hye, smul_mul_assoc]
  · refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro z ⟨x, hx, y, hy, rfl⟩
      change x * e (k + 1) ⊗ₜ[ℂ] (1 : A) * y ∈ ampLevel A (T (k + 2))
      exact mul_mem (mul_mem (ampLevel_mono (h.mono (k + 1)) hx)
        (tmul_mem_ampLevel (h.e_mem k) 1)) (ampLevel_mono (h.mono (k + 1)) hy)
    · intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, a, rfl⟩ := hz
        obtain ⟨m, x, y, hx, hy, rfl⟩ := h.exists_sum_mul_e_mul_eq k ht
        rw [TensorProduct.sum_tmul]
        refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
          ⟨x i ⊗ₜ[ℂ] a, tmul_mem_ampLevel (hx i) a, y i ⊗ₜ[ℂ] 1, tmul_mem_ampLevel (hy i) 1, ?_⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mul_one]
      | zero => exact Submodule.zero_mem _
      | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
      | smul c z _ hz => exact Submodule.smul_mem _ c hz
  · change ampTr tr φ (x * e (k + 1) ⊗ₜ[ℂ] (1 : A)) =
      ampTr tr φ (e 1 ⊗ₜ[ℂ] (1 : A)) * ampTr tr φ x
    rw [ampTr_tmul, hφ1, mul_one]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, a, rfl⟩ := hx
      rw [Algebra.TensorProduct.tmul_mul_tmul, ampTr_tmul, ampTr_tmul, h.markov k t ht, mul_one,
        mul_assoc]
    | zero => rw [zero_mul, map_zero, mul_zero]
    | add x w _ _ hx hw => rw [add_mul, map_add, map_add, hx, hw, mul_add]
    | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul]; ring

/-- The amplification of the scalars consists of the elements `1 ⊗ a`. -/
theorem exists_eq_one_tmul_of_mem_ampLevel_bot {x : B ⊗[ℂ] A}
    (hx : x ∈ ampLevel A (⊥ : StarSubalgebra ℂ B)) : ∃ a : A, x = (1 : B) ⊗ₜ[ℂ] a := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, a, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 ht
    exact ⟨c • a, by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
  | zero => exact ⟨0, by rw [TensorProduct.tmul_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by rw [TensorProduct.tmul_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨c • a, by rw [TensorProduct.tmul_smul]⟩

end Amplification

section Orthogonal

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {tr : B →ₗ[ℂ] ℂ} {φ : A →ₗ[ℂ] ℂ}

/-- For a finite family `u` in `B` that is orthogonal for `tr`, with `tr (star (u j) * u j) = c`
for all `j`, the value of `tr ⊗ φ` at `star x * x`, `x = ∑ j, u j ⊗ b j`, is
`c * ∑ j, φ (star (b j) * b j)`. -/
theorem ampTr_star_mul_self_sum {J : Type*} [Fintype J] [DecidableEq J] {u : J → B} {c : ℂ}
    (hu : ∀ j l, tr (star (u j) * u l) = if j = l then c else 0) (b : J → A) :
    ampTr tr φ (star (∑ j, u j ⊗ₜ[ℂ] b j) * ∑ j, u j ⊗ₜ[ℂ] b j) =
      c * ∑ j, φ (star (b j) * b j) := by
  rw [star_sum, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single j]
  · rw [TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, ampTr_tmul, hu, if_pos rfl]
  · intro l _ hl
    rw [TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul, ampTr_tmul, hu,
      if_neg (Ne.symm hl), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- If `φ` is strictly positive and the finite family `u` is orthogonal for `tr` with
`tr (star (u j) * u j) = c > 0`, then the value of `tr ⊗ φ` at `star x * x`, for
`x = ∑ j, u j ⊗ b j` with some `b j ≠ 0`, is a positive real number. -/
theorem exists_pos_ampTr_star_mul_self_of_exists_ne {J : Type*} [Fintype J] [DecidableEq J]
    {u : J → B} {c : ℝ} (hc : 0 < c)
    (hu : ∀ j l, tr (star (u j) * u l) = if j = l then (c : ℂ) else 0)
    (hφ : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) (b : J → A)
    (hb : ∃ j, b j ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      ampTr tr φ (star (∑ j, u j ⊗ₜ[ℂ] b j) * ∑ j, u j ⊗ₜ[ℂ] b j) = r := by
  have hnn : ∀ a : A, ∃ r : ℝ, 0 ≤ r ∧ (a ≠ 0 → 0 < r) ∧ φ (star a * a) = r := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, le_rfl, fun h => absurd ha h, by
        rw [ha, mul_zero, map_zero, Complex.ofReal_zero]⟩
    · obtain ⟨r, hr, hr'⟩ := hφ a ha
      exact ⟨r, hr.le, fun _ => hr, hr'⟩
  choose r hr0 hrpos hr using hnn
  obtain ⟨j₀, hj₀⟩ := hb
  refine ⟨c * ∑ j, r (b j), mul_pos hc ?_, ?_⟩
  · exact Finset.sum_pos' (fun j _ => hr0 (b j)) ⟨j₀, Finset.mem_univ j₀, hrpos (b j₀) hj₀⟩
  · rw [ampTr_star_mul_self_sum hu, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => hr (b j)

/-- If `φ` is strictly positive and the finite family `u` is orthogonal for `tr` with
`tr (star (u j) * u j) = c > 0`, then the coefficients `b j` of `∑ j, u j ⊗ b j` are determined:
if the sum vanishes, so does every `b j`. -/
theorem eq_zero_of_sum_tmul_eq_zero {J : Type*} [Fintype J] [DecidableEq J] {u : J → B} {c : ℝ}
    (hc : 0 < c) (hu : ∀ j l, tr (star (u j) * u l) = if j = l then (c : ℂ) else 0)
    (hφ : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) (b : J → A)
    (hb : ∑ j, u j ⊗ₜ[ℂ] b j = 0) (j : J) : b j = 0 := by
  by_contra hj
  obtain ⟨r, hr, hr'⟩ := exists_pos_ampTr_star_mul_self_of_exists_ne hc hu hφ b ⟨j, hj⟩
  rw [hb, mul_zero, map_zero] at hr'
  exact hr.ne' (Complex.ofReal_eq_zero.1 hr'.symm)

/-- If `φ` is strictly positive and the finite family `u` is orthogonal for `tr` with
`tr (star (u j) * u j) = c > 0`, then `tr ⊗ φ` is strictly positive on the nonzero elements
`∑ j, u j ⊗ b j`. -/
theorem exists_pos_ampTr_star_mul_self {J : Type*} [Fintype J] [DecidableEq J] {u : J → B}
    {c : ℝ} (hc : 0 < c) (hu : ∀ j l, tr (star (u j) * u l) = if j = l then (c : ℂ) else 0)
    (hφ : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) (b : J → A)
    (hb : ∑ j, u j ⊗ₜ[ℂ] b j ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      ampTr tr φ (star (∑ j, u j ⊗ₜ[ℂ] b j) * ∑ j, u j ⊗ₜ[ℂ] b j) = r := by
  refine exists_pos_ampTr_star_mul_self_of_exists_ne hc hu hφ b ?_
  by_contra hcon
  have hall : ∀ j, b j = 0 := fun j => by_contra fun hj => hcon ⟨j, hj⟩
  exact hb (Finset.sum_eq_zero fun j _ => by rw [hall j, TensorProduct.tmul_zero])

end Orthogonal

section TensorTower

open TensorTower

variable {n : ℕ} [NeZero n] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {φ : A →ₗ[ℂ] ℂ}

/-- The matrix units of a local algebra of the infinite tensor power of `M_n(ℂ)` are orthogonal
for the trace, with squares of trace the inverse of the number of configurations. -/
theorem tr_star_of_single_mul_of_single (T : Finset ℕ) (j l : Config n T × Config n T) :
    TensorTower.tr (star (of T (Matrix.single j.1 j.2 (1 : ℂ))) *
        of T (Matrix.single l.1 l.2 (1 : ℂ))) =
      if j = l then (((Fintype.card (Config n T) : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  obtain ⟨p, q⟩ := j
  obtain ⟨p', q'⟩ := l
  rw [← map_star, ← map_mul, tr_of, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
    star_one]
  dsimp only
  by_cases hp : p = p'
  · subst hp
    rw [Matrix.single_mul_single_same, mul_one]
    by_cases hq : q = q'
    · subst hq
      rw [if_pos rfl]
      unfold locTr
      rw [Matrix.trace_single_eq_same]
      push_cast
      rw [one_div]
    · rw [if_neg (fun h => hq (Prod.mk.inj h).2)]
      unfold locTr
      rw [Matrix.trace_single_eq_of_ne, zero_div]
      exact hq
  · rw [Matrix.single_mul_single_of_ne, if_neg (fun h => hp (Prod.mk.inj h).1)]
    · unfold locTr
      rw [Matrix.trace_zero, zero_div]
    · exact hp

omit [NeZero n] in
/-- Every element of the amplification of a local algebra is a combination of the matrix units
with coefficients in `A`. -/
theorem exists_eq_sum_of_single_tmul {T : Finset ℕ} {x : TensorTower n ⊗[ℂ] A}
    (hx : x ∈ ampLevel A (loc n T)) :
    ∃ b : Config n T × Config n T → A,
      x = ∑ j, of T (Matrix.single j.1 j.2 (1 : ℂ)) ⊗ₜ[ℂ] b j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, a, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := mem_loc.1 ht
    refine ⟨fun j => y j.1 j.2 • a, ?_⟩
    conv_lhs => rw [Matrix.matrix_eq_sum_single y]
    rw [Fintype.sum_prod_type, map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : Matrix.single p q (y p q) = y p q • Matrix.single p q (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, TensorProduct.smul_tmul]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨b', rfl⟩ := hy
    exact ⟨b + b', by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  | smul c x _ hx =>
    obtain ⟨b, rfl⟩ := hx
    exact ⟨c • b, by simp [Finset.smul_sum, TensorProduct.tmul_smul]⟩

/-- For a strictly positive functional `φ` on `A`, the functional `tr ⊗ φ` is strictly positive
on the amplification of every local algebra of the infinite tensor power of `M_n(ℂ)`. -/
theorem exists_pos_ampTr_star_mul_self_of_mem_loc
    (hφ : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) {T : Finset ℕ}
    {x : TensorTower n ⊗[ℂ] A} (hx : x ∈ ampLevel A (loc n T)) (hx0 : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ampTr TensorTower.tr φ (star x * x) = r := by
  obtain ⟨b, rfl⟩ := exists_eq_sum_of_single_tmul hx
  have hc : (0 : ℝ) < (Fintype.card (Config n T) : ℝ)⁻¹ := by
    have : Nonempty (Config n T) := ⟨fun _ => 0⟩
    exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  exact exists_pos_ampTr_star_mul_self hc (tr_star_of_single_mul_of_single T) hφ b hx0

/-- **The tower of matrix algebras.** The tower `ℂ ⊆ M_n ⊆ M_n ⊗ M_n ⊆ ⋯` of the local algebras
of the sites `0, …, k - 1` in the infinite tensor power of `M_n(ℂ)`, with the projections onto
the maximally entangled vectors of the sites `k - 1`, `k` and the normalised trace, has the
algebraic properties of the iterated basic construction. -/
theorem isAlgebraicJonesTower_tensorTower (n : ℕ) [NeZero n] :
    IsAlgebraicJonesTower (level n) (jones n) (TensorTower.tr (n := n)) :=
  ⟨level_mono, tr_one, fun _ x _ y _ => tr_mul_comm x y,
    fun _ x _ hx => tr_star_mul_self_pos x hx, jones_zero,
    fun k => isStarProjection_jones (k + 1) (Nat.succ_le_succ k.zero_le),
    fun k x hx => ⟨cond (Finset.range k) x, cond_mem_loc _ x,
      fun _ hz => tr_cond_mul _ x hz, jones_mul_mul_jones_level k hx⟩,
    span_level_mul_jones_mul,
    fun k x hx => by rw [tr_mul_jones_level k hx, tr_jones_one]⟩

/-- **The amplified tower of matrix algebras.** For a normalised, strictly positive trace `φ` on
a star-algebra `A`, the tower `A ⊆ M_n ⊗ A ⊆ M_n ⊗ M_n ⊗ A ⊆ ⋯`, with the Jones projections of
the tower of matrix algebras and the trace `tr ⊗ φ`, has the algebraic properties of the
iterated basic construction. -/
theorem isAlgebraicJonesTower_ampLevel_level (hφ1 : φ 1 = 1)
    (hφ : ∀ a b, φ (a * b) = φ (b * a))
    (hφpos : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) :
    IsAlgebraicJonesTower (fun k => ampLevel A (level n k)) (fun k => jones n k ⊗ₜ[ℂ] (1 : A))
      (ampTr TensorTower.tr φ) :=
  isAlgebraicJonesTower_ampLevel (isAlgebraicJonesTower_tensorTower n) hφ1 hφ fun _ _ hx hx0 =>
    exists_pos_ampTr_star_mul_self_of_mem_loc hφpos hx hx0

end TensorTower


section Trace

open scoped ComplexOrder

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K} {τ : (K →L[ℂ] K) → ℂ}

/-- A trace of a von Neumann algebra `N`, as a linear functional on the star-algebra of the
elements of `N`. -/
noncomputable def traceFunctional (hτ : N.IsTrace τ) : N.toStarSubalgebra →ₗ[ℂ] ℂ where
  toFun x := τ x
  map_add' x y := hτ.map_add x.2 y.2
  map_smul' c x := hτ.map_smul c x.2

/-- The functional of a trace is normalised. -/
theorem traceFunctional_one (hτ : N.IsTrace τ) : traceFunctional hτ 1 = 1 := hτ.map_one

/-- The functional of a trace is tracial. -/
theorem traceFunctional_mul_comm (hτ : N.IsTrace τ) (a b : N.toStarSubalgebra) :
    traceFunctional hτ (a * b) = traceFunctional hτ (b * a) := hτ.mul_comm a.2 b.2

/-- The functional of a trace is strictly positive. -/
theorem exists_pos_traceFunctional (hτ : N.IsTrace τ) (a : N.toStarSubalgebra) (ha : a ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ traceFunctional hτ (star a * a) = r := by
  have h0 : (0 : ℂ) ≤ τ (star (a : K →L[ℂ] K) * a) := hτ.star_mul_self_nonneg a.2
  have h1 : τ (star (a : K →L[ℂ] K) * a) = ((τ (star (a : K →L[ℂ] K) * a)).re : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (by rw [Complex.ofReal_zero]; exact h0)
  refine ⟨(τ (star (a : K →L[ℂ] K) * a)).re, ?_, h1⟩
  refine lt_of_le_of_ne (Complex.nonneg_iff.1 h0).1 fun h2 => ha ?_
  have h3 : τ (star (a : K →L[ℂ] K) * a) = 0 := by rw [h1, ← h2, Complex.ofReal_zero]
  exact Subtype.ext (hτ.eq_zero_of_star_mul_self a.2 h3)

end Trace


section Units

open MatrixAmplification TensorTower

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {n : ℕ} {M : VonNeumannAlgebra K} {u : Fin n → Fin n → K →L[ℂ] K}

/-- The coefficients of the unit with respect to a system of matrix units. -/
theorem coeff_one_eq (hu : IsMatrixUnits u) (i j : Fin n) :
    coeff u i j (1 : K →L[ℂ] K) = if i = j then 1 else 0 := by
  unfold coeff
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact coeff_one hu i
  · rw [if_neg hij]
    exact Finset.sum_eq_zero fun k _ => by rw [mul_one, hu.mul_of_ne k hij]

/-- The coefficients of a matrix unit with respect to the system of matrix units. -/
theorem coeff_unit_eq (hu : IsMatrixUnits u) (i j k l : Fin n) :
    coeff u i j (u k l) = if i = k ∧ j = l then 1 else 0 := by
  by_cases hik : i = k
  · by_cases hjl : j = l
    · subst hik hjl
      rw [if_pos ⟨rfl, rfl⟩]
      exact coeff_unit hu i j
    · rw [if_neg fun h => hjl h.2]
      unfold coeff
      exact Finset.sum_eq_zero fun m _ => by
        rw [mul_assoc, hu.mul_of_ne k (Ne.symm hjl), mul_zero]
  · rw [if_neg fun h => hik h.1]
    unfold coeff
    exact Finset.sum_eq_zero fun m _ => by rw [hu.mul_of_ne m hik, zero_mul]

/-- The coefficients of an operator that commutes with the matrix units. -/
theorem coeff_eq_of_comm (hu : IsMatrixUnits u) {x : K →L[ℂ] K}
    (hx : ∀ i j, u i j * x = x * u i j) (i j : Fin n) :
    coeff u i j x = if i = j then x else 0 := by
  have h1 := coeff_mul_left hx i j (1 : K →L[ℂ] K)
  rw [mul_one, coeff_one_eq hu] at h1
  rw [h1]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]

/-- The coefficient of an element of `M` with respect to a system of matrix units in `M`, as an
element of the relative commutant of the units. -/
noncomputable def coeffElem (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (i j : Fin n)
    (x : M.toStarSubalgebra) : (unitsCommutant M u).toStarSubalgebra :=
  ⟨coeff u i j x, coeff_mem hu hM i j x.2⟩

/-- The underlying operator of a coefficient. -/
theorem coe_coeffElem (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (i j : Fin n)
    (x : M.toStarSubalgebra) : (coeffElem hu hM i j x : K →L[ℂ] K) = coeff u i j x := rfl

/-- The coefficients of the unit. -/
theorem coeffElem_one (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (i j : Fin n) :
    coeffElem hu hM i j 1 = if i = j then 1 else 0 := by
  refine Subtype.ext ?_
  rw [coe_coeffElem]
  change coeff u i j (1 : K →L[ℂ] K) = _
  rw [coeff_one_eq hu]
  split_ifs <;> rfl

/-- Coefficients are additive. -/
theorem coeffElem_add (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (i j : Fin n)
    (x y : M.toStarSubalgebra) :
    coeffElem hu hM i j (x + y) = coeffElem hu hM i j x + coeffElem hu hM i j y :=
  Subtype.ext (coeff_add i j (x : K →L[ℂ] K) y)

/-- Coefficients are homogeneous. -/
theorem coeffElem_smul (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (i j : Fin n) (c : ℂ)
    (x : M.toStarSubalgebra) : coeffElem hu hM i j (c • x) = c • coeffElem hu hM i j x :=
  Subtype.ext (coeff_smul i j c (x : K →L[ℂ] K))

/-- The coefficients of a product are given by the matrix product. -/
theorem coeffElem_mul (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (i l : Fin n)
    (x y : M.toStarSubalgebra) :
    coeffElem hu hM i l (x * y) = ∑ j, coeffElem hu hM i j x * coeffElem hu hM j l y := by
  refine Subtype.ext ?_
  rw [coe_coeffElem, AddSubmonoidClass.coe_finsetSum]
  exact coeff_mul hu i l (x : K →L[ℂ] K) y

/-- The coefficients of the adjoint. -/
theorem coeffElem_star (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (i j : Fin n)
    (x : M.toStarSubalgebra) : coeffElem hu hM i j (star x) = star (coeffElem hu hM j i x) :=
  Subtype.ext (coeff_star hu i j (x : K →L[ℂ] K))

/-- The coefficients of an element of the relative commutant of the units. -/
theorem coeffElem_of_mem (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (i j : Fin n)
    (x : M.toStarSubalgebra) (hx : (x : K →L[ℂ] K) ∈ unitsCommutant M u) :
    coeffElem hu hM i j x = if i = j then ⟨x, hx⟩ else 0 := by
  refine Subtype.ext ?_
  rw [coe_coeffElem, coeff_eq_of_comm hu ((mem_unitsCommutant_iff hu).1 hx).2]
  split_ifs <;> rfl

/-- The function underlying the identification of `M` with the matrices over the relative
commutant of a system of matrix units: `x ↦ ∑ i j, E_{ij} ⊗ x_{ij}`, where `E_{ij}` are the
matrix units of the first tensor factor of the infinite tensor power of `M_n(ℂ)`. -/
noncomputable def unitsFun (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)
    (x : M.toStarSubalgebra) : TensorTower n ⊗[ℂ] (unitsCommutant M u).toStarSubalgebra :=
  ∑ i, ∑ j, siteUnit 0 i j ⊗ₜ[ℂ] coeffElem hu hM i j x

/-- The map `unitsFun` is unital. -/
theorem unitsFun_one (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) :
    unitsFun hu hM 1 = 1 := by
  unfold unitsFun
  have h1 : ∀ i : Fin n, ∑ j, siteUnit (n := n) 0 i j ⊗ₜ[ℂ] coeffElem hu hM i j 1 =
      siteUnit 0 i i ⊗ₜ[ℂ] (1 : (unitsCommutant M u).toStarSubalgebra) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [coeffElem_one, if_pos rfl]
    · intro j _ hj
      rw [coeffElem_one, if_neg (Ne.symm hj), TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← TensorProduct.sum_tmul, sum_siteUnit_diag,
    Algebra.TensorProduct.one_def]

/-- The map `unitsFun` is additive. -/
theorem unitsFun_add (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (x y : M.toStarSubalgebra) :
    unitsFun hu hM (x + y) = unitsFun hu hM x + unitsFun hu hM y := by
  unfold unitsFun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [coeffElem_add, TensorProduct.tmul_add]

/-- The map `unitsFun` is homogeneous. -/
theorem unitsFun_smul (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (c : ℂ)
    (x : M.toStarSubalgebra) : unitsFun hu hM (c • x) = c • unitsFun hu hM x := by
  unfold unitsFun
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [coeffElem_smul, TensorProduct.tmul_smul]

/-- The map `unitsFun` is multiplicative. -/
theorem unitsFun_mul (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (x y : M.toStarSubalgebra) :
    unitsFun hu hM (x * y) = unitsFun hu hM x * unitsFun hu hM y := by
  unfold unitsFun
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  have h1 : ∀ j : Fin n, siteUnit (n := n) 0 i j ⊗ₜ[ℂ] coeffElem hu hM i j x *
      ∑ k, ∑ l, siteUnit 0 k l ⊗ₜ[ℂ] coeffElem hu hM k l y =
      ∑ l, siteUnit 0 i l ⊗ₜ[ℂ] (coeffElem hu hM i j x * coeffElem hu hM j l y) := by
    intro j
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same]
    · intro k _ hk
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l _ => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_of_ne 0 (Ne.symm hk),
          TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeffElem_mul, TensorProduct.tmul_sum]

/-- The map `unitsFun` preserves adjoints. -/
theorem unitsFun_star (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (x : M.toStarSubalgebra) :
    unitsFun hu hM (star x) = star (unitsFun hu hM x) := by
  unfold unitsFun
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [TensorProduct.star_tmul, star_siteUnit, coeffElem_star]

/-- **Matrices over the relative commutant.** For a system of matrix units `u` in `M`, indexed
by `Fin n`, the map `x ↦ ∑ i j, E_{ij} ⊗ x_{ij}` is a star-homomorphism from `M` to the tensor
product of the infinite tensor power of `M_n(ℂ)` with the relative commutant of the units. -/
noncomputable def unitsHom (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) :
    M.toStarSubalgebra →⋆ₐ[ℂ] TensorTower n ⊗[ℂ] (unitsCommutant M u).toStarSubalgebra where
  toFun := unitsFun hu hM
  map_one' := unitsFun_one hu hM
  map_mul' := unitsFun_mul hu hM
  map_zero' := by
    have h := unitsFun_smul hu hM 0 0
    rwa [zero_smul, zero_smul] at h
  map_add' := unitsFun_add hu hM
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, unitsFun_smul,
      unitsFun_one]
  map_star' := unitsFun_star hu hM

/-- The value of the identification. -/
theorem unitsHom_apply (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (x : M.toStarSubalgebra) :
    unitsHom hu hM x = ∑ i, ∑ j, siteUnit 0 i j ⊗ₜ[ℂ] coeffElem hu hM i j x := rfl

/-- The identification as a single sum over pairs of indices. -/
theorem unitsHom_eq_sum_prod (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)
    (x : M.toStarSubalgebra) :
    unitsHom hu hM x = ∑ p : Fin n × Fin n, siteUnit 0 p.1 p.2 ⊗ₜ[ℂ] coeffElem hu hM p.1 p.2 x :=
  (Fintype.sum_prod_type
    (fun p : Fin n × Fin n => siteUnit (n := n) 0 p.1 p.2 ⊗ₜ[ℂ] coeffElem hu hM p.1 p.2 x)).symm

/-- The identification sends the relative commutant of the units to `1 ⊗ x`. -/
theorem unitsHom_of_mem (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (x : M.toStarSubalgebra)
    (hx : (x : K →L[ℂ] K) ∈ unitsCommutant M u) :
    unitsHom hu hM x =
      (1 : TensorTower n) ⊗ₜ[ℂ] (⟨x, hx⟩ : (unitsCommutant M u).toStarSubalgebra) := by
  rw [unitsHom_apply]
  have h1 : ∀ i : Fin n, ∑ j, siteUnit (n := n) 0 i j ⊗ₜ[ℂ] coeffElem hu hM i j x =
      siteUnit 0 i i ⊗ₜ[ℂ] (⟨x, hx⟩ : (unitsCommutant M u).toStarSubalgebra) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [coeffElem_of_mem hu hM i i x hx, if_pos rfl]
    · intro j _ hj
      rw [coeffElem_of_mem hu hM i j x hx, if_neg (Ne.symm hj), TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← TensorProduct.sum_tmul, sum_siteUnit_diag]

/-- The identification takes its values in the amplification of the first level of the tower of
matrix algebras. -/
theorem unitsHom_mem (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (x : M.toStarSubalgebra) :
    unitsHom hu hM x ∈ ampLevel (unitsCommutant M u).toStarSubalgebra (level n 1) := by
  rw [unitsHom_apply]
  refine sum_mem fun i _ => sum_mem fun j _ => tmul_mem_ampLevel ?_ _
  unfold level
  rw [Finset.range_one]
  exact siteUnit_mem_loc 0 i j

variable [NeZero n]

/-- The trace of a matrix unit of the first tensor factor. -/
theorem tr_siteUnit_zero (a b : Fin n) :
    TensorTower.tr (siteUnit (n := n) 0 a b) = if a = b then (n : ℂ)⁻¹ else 0 := by
  have h2 := tr_siteUnit_mul (n := n) (T := ∅) (a := 0) (Finset.notMem_empty 0) a b
    (one_mem (loc n ∅))
  rwa [mul_one, TensorTower.tr_one, mul_one] at h2

/-- The matrix units of the first tensor factor are orthogonal for the trace. -/
theorem tr_star_siteUnit_mul_siteUnit (p q : Fin n × Fin n) :
    TensorTower.tr (star (siteUnit (n := n) 0 p.1 p.2) * siteUnit 0 q.1 q.2) =
      if p = q then (((n : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  dsimp only
  rw [star_siteUnit, siteUnit_mul_siteUnit]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl, tr_siteUnit_zero]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl, if_pos rfl]
      push_cast
      rfl
    · rw [if_neg hjl, if_neg fun h => hjl (Prod.mk.inj h).2]
  · rw [if_neg hik, map_zero, if_neg fun h => hik (Prod.mk.inj h).1]

variable {τ : (K →L[ℂ] K) → ℂ}

/-- The coefficients of a combination of the matrix units of the first tensor factor with
coefficients in the relative commutant are determined by the combination. -/
theorem eq_zero_of_sum_siteUnit_tmul_eq_zero (hτ : (unitsCommutant M u).IsTrace τ)
    (b : Fin n × Fin n → (unitsCommutant M u).toStarSubalgebra)
    (hb : ∑ p : Fin n × Fin n, siteUnit (n := n) 0 p.1 p.2 ⊗ₜ[ℂ] b p = 0) (p : Fin n × Fin n) :
    b p = 0 :=
  eq_zero_of_sum_tmul_eq_zero (φ := traceFunctional hτ)
    (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))))
    tr_star_siteUnit_mul_siteUnit (exists_pos_traceFunctional hτ) b hb p

/-- The identification of `M` with the matrices over the relative commutant of the units is
injective. -/
theorem unitsHom_injective (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)
    (hτ : (unitsCommutant M u).IsTrace τ) : Function.Injective (unitsHom (n := n) hu hM) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [unitsHom_eq_sum_prod] at hx
  have h1 : ∀ i j, coeff u i j (x : K →L[ℂ] K) = 0 := fun i j =>
    congrArg Subtype.val (eq_zero_of_sum_siteUnit_tmul_eq_zero hτ _ hx (i, j))
  refine Subtype.ext ?_
  rw [← sum_coeff_mul hu (x : K →L[ℂ] K)]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [h1 i j, zero_mul]

omit [NeZero n] [CompleteSpace K] in
/-- The coefficients of a finite sum. -/
theorem coeff_sum {κ : Type*} (s : Finset κ) (i j : Fin n) (S : κ → K →L[ℂ] K) :
    coeff u i j (∑ p ∈ s, S p) = ∑ p ∈ s, coeff u i j (S p) := by
  unfold coeff
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, Finset.sum_mul]

omit [NeZero n] in
/-- The identification of `M` with the matrices over the relative commutant of the units is onto
the amplification of the first level of the tower of matrix algebras. -/
theorem unitsHom_surjective (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)
    {y : TensorTower n ⊗[ℂ] (unitsCommutant M u).toStarSubalgebra}
    (hy : y ∈ ampLevel (unitsCommutant M u).toStarSubalgebra (level n 1)) :
    ∃ x, unitsHom hu hM x = y := by
  have hy' : y ∈ ampLevel (unitsCommutant M u).toStarSubalgebra (loc n {0}) := by
    have h1 : level n 1 = loc n {0} := by
      unfold level
      rw [Finset.range_one]
    rwa [h1] at hy
  obtain ⟨b, rfl⟩ := exists_eq_sum_of_single_tmul hy'
  let c : Fin n × Fin n ≃ Config n {0} × Config n {0} :=
    (cstEquiv n 0).prodCongr (cstEquiv n 0)
  have hcomm : ∀ p : Fin n × Fin n, ∀ i j,
      u i j * (b (c p) : K →L[ℂ] K) = (b (c p) : K →L[ℂ] K) * u i j :=
    fun p => ((mem_unitsCommutant_iff hu).1 (b (c p)).2).2
  let x : M.toStarSubalgebra :=
    ⟨∑ p : Fin n × Fin n, (b (c p) : K →L[ℂ] K) * u p.1 p.2,
      sum_mem fun p _ => mul_mem (unitsCommutant_le hu (b (c p)).2) (hM p.1 p.2)⟩
  refine ⟨x, ?_⟩
  have hcoef : ∀ i j, coeffElem hu hM i j x = b (c (i, j)) := by
    intro i j
    refine Subtype.ext ?_
    rw [coe_coeffElem]
    change coeff u i j (∑ p : Fin n × Fin n, (b (c p) : K →L[ℂ] K) * u p.1 p.2) = _
    rw [coeff_sum, Finset.sum_eq_single (i, j)]
    · rw [coeff_mul_left (hcomm (i, j)), coeff_unit hu, mul_one]
    · intro p _ hp
      rw [coeff_mul_left (hcomm p), coeff_unit_eq hu, if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h1.symm h2.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [unitsHom_eq_sum_prod, ← Equiv.sum_comp c]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hcoef]
  rfl

/-- The identification of `M` with the matrices over the relative commutant of the units carries
the relative commutant onto the amplification of the level `0` of the tower of matrix algebras. -/
theorem unitsHom_mem_level_zero_iff (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)
    (hτ : (unitsCommutant M u).IsTrace τ) (x : M.toStarSubalgebra) :
    unitsHom (n := n) hu hM x ∈ ampLevel (unitsCommutant M u).toStarSubalgebra (level n 0) ↔
      (x : K →L[ℂ] K) ∈ unitsCommutant M u := by
  constructor
  · intro h
    rw [level_zero] at h
    obtain ⟨a, ha⟩ := exists_eq_one_tmul_of_mem_ampLevel_bot h
    have h1 := unitsHom_of_mem (n := n) hu hM ⟨a, unitsCommutant_le hu a.2⟩ a.2
    have h2 : x = ⟨a, unitsCommutant_le hu a.2⟩ :=
      unitsHom_injective hu hM hτ (ha.trans h1.symm)
    rw [h2]
    exact a.2
  · intro hx
    rw [unitsHom_of_mem hu hM x hx]
    exact tmul_mem_ampLevel (one_mem _) _

/-- The identification of `M` with the matrices over the relative commutant of the units carries
the amplified trace of `M` to the product trace. -/
theorem ampTr_unitsHom (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)
    (hτ : (unitsCommutant M u).IsTrace τ) (x : M.toStarSubalgebra) :
    ampTr TensorTower.tr (traceFunctional hτ) (unitsHom (n := n) hu hM x) = ampTrace u τ x := by
  rw [unitsHom_apply, map_sum]
  unfold ampTrace
  rw [Finset.mul_sum, Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single i]
  · rw [ampTr_tmul, tr_siteUnit_zero, if_pos rfl]
    rfl
  · intro j _ hj
    rw [ampTr_tmul, tr_siteUnit_zero, if_neg (Ne.symm hj), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **Matrices over the relative commutant.** For a system of `n × n` matrix units in `M` whose
relative commutant `N` in `M` has a trace, the algebra `M` is isomorphic to `M_n ⊗ N`, the
amplification of the first level of the tower of matrix algebras. -/
noncomputable def unitsEquiv (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)
    (hτ : (unitsCommutant M u).IsTrace τ) :
    M.toStarSubalgebra ≃⋆ₐ[ℂ] ampLevel (unitsCommutant M u).toStarSubalgebra (level n 1) :=
  StarAlgEquiv.ofBijective ((unitsHom hu hM).codRestrict _ (unitsHom_mem hu hM))
    ⟨fun _ _ hxy => unitsHom_injective hu hM hτ (congrArg Subtype.val hxy), fun y => by
      obtain ⟨x, hx⟩ := unitsHom_surjective hu hM y.2
      exact ⟨x, Subtype.ext hx⟩⟩

/-- The values of the isomorphism of `M` with `M_n ⊗ N`. -/
theorem coe_unitsEquiv (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M)
    (hτ : (unitsCommutant M u).IsTrace τ) (x : M.toStarSubalgebra) :
    (unitsEquiv (n := n) hu hM hτ x : TensorTower n ⊗[ℂ] (unitsCommutant M u).toStarSubalgebra) =
      unitsHom hu hM x := rfl

/-- **The Jones tower of a matrix amplification.** Let `M` contain a system of `n × n` matrix
units whose relative commutant `N` in `M` is a factor of type II₁ with trace `τ`. Then the tower
`N ⊆ M_n ⊗ N ⊆ M_n ⊗ M_n ⊗ N ⊆ ⋯`, with the Jones projections of the tower of matrix algebras
and the trace `tr ⊗ τ`, is the Jones tower of `N ⊆ M`. -/
theorem isJonesTower_unitsCommutant (hu : IsMatrixUnits u) (hM : ∀ i j, u i j ∈ M) (hN : (unitsCommutant M u).IsIIOneFactor)
    (hτ : (unitsCommutant M u).IsTrace τ) :
    IsJonesTower (unitsCommutant M u) M
      (fun k => ampLevel (unitsCommutant M u).toStarSubalgebra (level n k))
      (fun k => jones n k ⊗ₜ[ℂ] (1 : (unitsCommutant M u).toStarSubalgebra))
      (ampTr TensorTower.tr (traceFunctional hτ)) := by
  refine isJonesTower_of_isAlgebraicJonesTower hN (isIIOneFactor_of_unitsCommutant hu hM hN)
    (unitsCommutant_le hu) ?_
    (isAlgebraicJonesTower_ampLevel_level (traceFunctional_one hτ)
      (traceFunctional_mul_comm hτ) (exists_pos_traceFunctional hτ))
    ⟨unitsEquiv hu hM hτ, fun x => unitsHom_mem_level_zero_iff hu hM hτ x, fun τ' hτ' x => ?_⟩
  · rw [jonesIndex_unitsCommutant hu hM ⟨τ, hτ⟩]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  · rw [coe_unitsEquiv, ampTr_unitsHom]
    exact (VonNeumannAlgebra.IsTrace.eq_of_isFactor (isFactor_of_unitsCommutant hu hM hN.1)
      (isTrace_ampTrace hu hM hτ) hτ' x.2).symm

end Units

end JonesAmplification

end Subfactor
