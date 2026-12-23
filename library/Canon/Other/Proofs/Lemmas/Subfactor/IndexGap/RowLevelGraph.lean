import Canon.Other.Proofs.Lemmas.Subfactor.GraphWalks
import Canon.Other.Proofs.Lemmas.Subfactor.IndexGap.LevelGraph

/-!
# The principal graph of a row, level by level

The vertices, edges and scaled traces of a row with traces at least one form a level graph, whose
walks give the dimensions of the row. On a finite graph of this kind two positive eigenvectors
with the same value at the root and the same eigenvalue agree.

## Main results

* `Canon.Subfactor.IndexGap.eq_of_eigenvectors`
* `Canon.Subfactor.IsRowData.levelGraph`
* `Canon.Subfactor.IsRowData.finrank_eq_dim`
-/

noncomputable section

open scoped ComplexOrder ENNReal
open Finset

namespace Canon.Subfactor

universe u

namespace IndexGap

/-- On a finite graph sorted by levels a positive eigenvector is determined by the eigenvalue and
its value at the root. -/
theorem eq_of_eigenvectors {V : ℕ → Type u} [∀ k, Fintype (V k)] [Finite (Σ k, V k)] {root : V 0}
    (hroot : ∀ x, x = root) {edge : ∀ k, V k → V (k + 1) → ℕ}
    (hlower : ∀ k (y : V (k + 1)), ∃ x, edge k x y ≠ 0) {δ : ℝ} {w w' : ∀ k, V k → ℝ}
    (hpos : ∀ k x, 0 < w k x) (hpos' : ∀ k x, 0 < w' k x) (h0 : w 0 root = w' 0 root)
    (h : ∀ k y, δ * w (k + 1) y =
      (∑ x, (edge k x y : ℝ) * w k x) + ∑ z, (edge (k + 1) y z : ℝ) * w (k + 2) z)
    (h' : ∀ k y, δ * w' (k + 1) y =
      (∑ x, (edge k x y : ℝ) * w' k x) + ∑ z, (edge (k + 1) y z : ℝ) * w' (k + 2) z) :
    ∀ k x, w k x = w' k x := by
  have key : ∀ {w w' : ∀ k, V k → ℝ}, (∀ k x, 0 < w k x) → w 0 root = w' 0 root →
      (∀ k y, δ * w (k + 1) y =
        (∑ x, (edge k x y : ℝ) * w k x) + ∑ z, (edge (k + 1) y z : ℝ) * w (k + 2) z) →
      (∀ k y, δ * w' (k + 1) y =
        (∑ x, (edge k x y : ℝ) * w' k x) + ∑ z, (edge (k + 1) y z : ℝ) * w' (k + 2) z) →
      ∀ k x, w' k x ≤ w k x := by
    intro w w' hpos h0 h h' k x
    have : Nonempty (Σ k, V k) := ⟨⟨0, root⟩⟩
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x : Σ k, V k => w' x.1 x.2 / w x.1 x.2
    set r := w' x₀.1 x₀.2 / w x₀.1 x₀.2
    have hle : ∀ k x, w' k x ≤ r * w k x := fun k x => (div_le_iff₀ (hpos k x)).1 (hx₀ ⟨k, x⟩)
    have hdown : ∀ k y, w' k y = r * w k y → w' 0 root = r * w 0 root := by
      intro k
      induction k with
      | zero => intro y hy; rwa [← hroot y]
      | succ k ih =>
        intro y hy
        have h1 : (∑ x, (edge k x y : ℝ) * (r * w k x - w' k x)) +
            ∑ z, (edge (k + 1) y z : ℝ) * (r * w (k + 2) z - w' (k + 2) z) = 0 := by
          simp only [mul_sub, sum_sub_distrib, mul_left_comm _ r, ← mul_sum]
          linear_combination (-r) * h k y + h' k y - δ * hy
        have hnn : ∀ j (f : V j → ℕ), ∀ x ∈ (univ : Finset (V j)),
            0 ≤ (f x : ℝ) * (r * w j x - w' j x) :=
          fun j f x _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hle j x))
        have h2 := ((add_eq_zero_iff_of_nonneg (sum_nonneg (hnn k fun x => edge k x y))
          (sum_nonneg (hnn (k + 2) (edge (k + 1) y)))).1 h1).1
        obtain ⟨x, hx⟩ := hlower k y
        have h3 := (sum_eq_zero_iff_of_nonneg (hnn k fun x => edge k x y)).1 h2 x (mem_univ x)
        exact ih x (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hx))).symm
    have hr : r = 1 := by
      have h1 := hdown x₀.1 x₀.2 (div_mul_cancel₀ _ (hpos x₀.1 x₀.2).ne').symm
      rw [← h0] at h1
      exact (mul_eq_right₀ (hpos 0 root).ne').1 h1.symm
    simpa [hr] using hle k x
  exact fun k x => le_antisymm (key hpos' h0.symm h' h k x) (key hpos h0 h h' k x)

end IndexGap

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {e : ∀ k, A (k + 2)} {ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1)} {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ}

namespace IsRowData

/-- The value of a trace at the vertices of a level. -/
def vertexTrace (ψ : ∀ k, A k →ₗ[ℂ] ℂ) (hcomm : ∀ k x y, ψ k (x * y) = ψ k (y * x)) (k : ℕ) :
    Quotient (equivalenceSetoid e k) → ℂ :=
  Quotient.lift (fun p => ψ k p.1) fun _ _ ⟨v, hv, hv'⟩ => by rw [← hv, ← hv', hcomm]

/-- The scaled trace at the vertices of a level. -/
def vertexWeight (δ : ℝ) (ψ : ∀ k, A k →ₗ[ℂ] ℂ) (hcomm : ∀ k x y, ψ k (x * y) = ψ k (y * x))
    (k : ℕ) (x : Quotient (equivalenceSetoid e k)) : ℝ :=
  δ ^ k * (vertexTrace (e := e) ψ hcomm k x).re

variable (h : IsRowData e ι φ τ) [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)]
  (h₀ : IsMinimalProjection (1 : A 0)) {δ : ℝ}

omit [∀ k, FiniteDimensional ℂ (A k)] [∀ k, StarModule ℂ (A k)] in
/-- The bottom level has the unit as its only vertex. -/
theorem eq_mk_one (x : Quotient (equivalenceSetoid e 0)) :
    x = Quotient.mk _ ⟨1, h₀, fun h => h₀.2.1 ((Submodule.mem_bot ℂ).1 h)⟩ := by
  induction x using Quotient.ind with
  | _ p =>
    exact congrArg _ (Subtype.ext ((h₀.2.2 p.1 p.2.1.1 (mul_one _)).resolve_left p.2.1.2.1))

omit [∀ k, StarModule ℂ (A k)] [∀ k, FiniteDimensional ℂ (A k)] in
/-- The scaled values of a faithful positive trace are positive. -/
theorem vertexWeight_pos {ψ : ∀ k, A k →ₗ[ℂ] ℂ} (hpos : ∀ k x, x ≠ 0 → 0 < ψ k (star x * x))
    (hcomm : ∀ k x y, ψ k (x * y) = ψ k (y * x)) (hδ : 0 < δ) (k : ℕ)
    (x : Quotient (equivalenceSetoid e k)) : 0 < vertexWeight (e := e) δ ψ hcomm k x := by
  induction x using Quotient.ind with
  | _ p =>
    have h1 := hpos k p.1 p.2.1.2.1
    rw [p.2.1.1.isSelfAdjoint.star_eq, p.2.1.1.isIdempotentElem.eq] at h1
    exact mul_pos (pow_pos hδ _) (Complex.pos_iff.1 h1).1

include h h₀ in
/-- Every vertex above the root has an edge from below. -/
theorem exists_edgeCount_ne_zero (k : ℕ) (y : Quotient (equivalenceSetoid e (k + 1))) :
    ∃ x, edgeCount e ι k x y ≠ 0 := by
  obtain ⟨hy, -⟩ := h.walkCount_level_ne_zero h₀ (⟨k + 1, y⟩ : (principalPart e ι h₀).V)
  obtain ⟨⟨j, x⟩, hx⟩ : ∃ z, (principalPart e ι h₀).walkCount k (principalPart e ι h₀).base z *
      (principalPart e ι h₀).mult z ⟨k + 1, y⟩ ≠ 0 := by
    by_contra! hall
    exact hy (ENNReal.tsum_eq_zero.2 hall)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hx
  obtain ⟨h3, -⟩ := level_of_walkCount_ne_zero h₀ k ⟨j, x⟩ h1
  have hne : upEdges e ι ⟨j, x⟩ ⟨k + 1, y⟩ + upEdges e ι ⟨k + 1, y⟩ ⟨j, x⟩ ≠ 0 :=
    fun h0 => h2 (Nat.cast_eq_zero.2 h0)
  dsimp only at h3
  obtain rfl : j = k := by
    rcases eq_succ_of_mult_ne_zero hne with h5 | h5 <;> simp only at h5 <;> omega
  exact ⟨x, by simpa [upEdges, show ¬ j = j + 1 + 1 by omega] using hne⟩

include h

variable (ψ : ∀ k, A k →ₗ[ℂ] ℂ) (hpos : ∀ k x, x ≠ 0 → 0 < ψ k (star x * x))
  (hcomm : ∀ k x y, ψ k (x * y) = ψ k (y * x)) (hmap : ∀ k x, ψ (k + 1) (ι k x) = ψ k x)
  (hrefl : ∀ k r, ψ (k + 2) (ι (k + 1) (ι k r) * e k) = (τ : ℂ) * ψ k r)
  [∀ k, Fintype (Quotient (equivalenceSetoid e k))]

include hpos hmap

/-- The eigenvector equation at the root. -/
theorem delta_mul_vertexWeight_zero (x : Quotient (equivalenceSetoid e 0)) :
    δ * vertexWeight (e := e) δ ψ hcomm 0 x =
      ∑ y, (edgeCount e ι 0 x y : ℝ) * vertexWeight (e := e) δ ψ hcomm 1 y := by
  have h1 := congrArg Complex.re (h.trace_eq_sum_neighbours_zero ψ hpos hcomm hmap
    (vertexTrace ψ hcomm) (fun _ _ => rfl) x)
  simp only [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h1
  simp only [vertexWeight, h1, pow_zero, one_mul, pow_one, mul_sum]
  exact sum_congr rfl fun y _ => by ring

include hrefl in
/-- The eigenvector equation above the root. -/
theorem delta_mul_vertexWeight_succ (hδ : δ ^ 2 * τ = 1) (k : ℕ)
    (y : Quotient (equivalenceSetoid e (k + 1))) :
    δ * vertexWeight (e := e) δ ψ hcomm (k + 1) y =
      (∑ x, (edgeCount e ι k x y : ℝ) * vertexWeight (e := e) δ ψ hcomm k x) +
        ∑ z, (edgeCount e ι (k + 1) y z : ℝ) * vertexWeight (e := e) δ ψ hcomm (k + 2) z := by
  have h1 := congrArg Complex.re (h.trace_eq_sum_neighbours ψ hpos hcomm hmap hrefl
    (vertexTrace ψ hcomm) (fun _ _ => rfl) y)
  simp only [Complex.add_re, Complex.re_sum, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul] at h1
  simp only [vertexWeight, mul_left_comm (edgeCount e ι _ _ _ : ℝ), ← mul_sum]
  rw [h1]
  linear_combination δ ^ k *
    (∑ x, (edgeCount e ι k x y : ℝ) * (vertexTrace (e := e) ψ hcomm k x).re) * hδ

omit hpos hmap

/-- The level graph of a row in which every scaled trace is at least one. -/
def levelGraph (hδ : δ ^ 2 * τ = 1)
    (hw : ∀ k x, 1 ≤ vertexWeight (e := e) δ φ h.trace_mul_comm k x) (hone : φ 0 1 = 1) :
    IndexGap.LevelGraph.{u} δ where
  V k := Quotient (equivalenceSetoid e k)
  root := Quotient.mk _ ⟨1, h₀, fun h => h₀.2.1 ((Submodule.mem_bot ℂ).1 h)⟩
  eq_root := eq_mk_one h₀
  edge := edgeCount e ι
  exists_lower := h.exists_edgeCount_ne_zero h₀
  weight := vertexWeight δ φ h.trace_mul_comm
  one_le_weight := hw
  weight_root := by simp [vertexWeight, vertexTrace, hone]
  eigen_root := by
    have h1 := h.delta_mul_vertexWeight_zero (δ := δ) φ h.trace_pos h.trace_mul_comm h.trace_map
      (Quotient.mk _ ⟨1, h₀, fun h => h₀.2.1 ((Submodule.mem_bot ℂ).1 h)⟩)
    rw [← h1]
    simp [vertexWeight, vertexTrace, hone]
  eigen_succ := h.delta_mul_vertexWeight_succ φ h.trace_pos h.trace_mul_comm h.trace_map
    (fun k r => by rw [h.markov, h.trace_map]) hδ

variable (hδ : δ ^ 2 * τ = 1) (hw : ∀ k x, 1 ≤ vertexWeight (e := e) δ φ h.trace_mul_comm k x)
  (hone : φ 0 1 = 1)

/-- The walks of the level graph are those of the principal graph. -/
theorem walkCount_eq_walk : ∀ (k : ℕ) (x : (principalPart e ι h₀).V),
    (principalPart e ι h₀).walkCount k (principalPart e ι h₀).base x =
      ((h.levelGraph h₀ hδ hw hone).walk k x.1 x.2 : ℝ≥0∞)
  | 0, ⟨0, a⟩ => by
    obtain rfl := eq_mk_one h₀ a
    simp [PointedGraph.walkCount, IndexGap.LevelGraph.walk, principalPart]
  | 0, ⟨j + 1, a⟩ => by
    have : (principalPart e ι h₀).base ≠ ⟨j + 1, a⟩ := fun h => by
      simpa [principalPart] using congrArg Sigma.fst h
    simp [PointedGraph.walkCount, IndexGap.LevelGraph.walk, this]
  | k + 1, ⟨j, a⟩ => by
    show ∑' z : Σ i, Quotient (equivalenceSetoid e i),
      (principalPart e ι h₀).walkCount k (principalPart e ι h₀).base z *
        ((upEdges e ι z ⟨j, a⟩ + upEdges e ι ⟨j, a⟩ z : ℕ) : ℝ≥0∞) = _
    rw [tsum_congr fun z : Σ i, Quotient (equivalenceSetoid e i) =>
      congrArg (· * _) (walkCount_eq_walk k z), ENNReal.tsum_sigma']
    have hup : ∀ i x y, upEdges e ι ⟨i, x⟩ ⟨i + 1, y⟩ + upEdges e ι ⟨i + 1, y⟩ ⟨i, x⟩ =
        edgeCount e ι i x y :=
      fun i x y => by simp [upEdges, show ¬ i = i + 1 + 1 by omega]
    have hdown : ∀ i x y, upEdges e ι ⟨i + 1, y⟩ ⟨i, x⟩ + upEdges e ι ⟨i, x⟩ ⟨i + 1, y⟩ =
        edgeCount e ι i x y :=
      fun i x y => (add_comm _ _).trans (hup i x y)
    have hzero : ∀ i (x : Quotient (equivalenceSetoid e i)), j ≠ i + 1 → i ≠ j + 1 →
        upEdges e ι ⟨i, x⟩ ⟨j, a⟩ + upEdges e ι ⟨j, a⟩ ⟨i, x⟩ = 0 := fun i x h1 h2 => by
      simp [upEdges, h1, h2]
    simp only [tsum_fintype]
    cases j with
    | zero =>
      rw [tsum_eq_single 1 fun i hi => sum_eq_zero fun x _ => mul_eq_zero_of_right _
        (Nat.cast_eq_zero.2 (hzero i x (by omega) (by omega)))]
      show _ = ((∑ z, (h.levelGraph h₀ hδ hw hone).edge 0 a z *
        (h.levelGraph h₀ hδ hw hone).walk k 1 z : ℕ) : ℝ≥0∞)
      rw [Nat.cast_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [hdown 0 a z, Nat.cast_mul, mul_comm]
      rfl
    | succ j =>
      rw [tsum_eq_sum (s := {j, j + 2}) fun i hi => sum_eq_zero fun x _ => mul_eq_zero_of_right _
        (Nat.cast_eq_zero.2 (hzero i x
          (by simp only [mem_insert, mem_singleton] at hi; omega)
          (by simp only [mem_insert, mem_singleton] at hi; omega))),
        sum_pair (by omega)]
      refine Eq.trans ?_ (congrArg Nat.cast
        ((h.levelGraph h₀ hδ hw hone).walk_succ_succ k j a)).symm
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      congr 1 <;> refine sum_congr rfl fun z _ => ?_
      · rw [hup j z a, Nat.cast_mul, mul_comm]
        rfl
      · rw [hdown (j + 1) a z, Nat.cast_mul, mul_comm]
        rfl

/-- The dimension of an algebra of the row, read off from the level graph. -/
theorem finrank_eq_dim (k : ℕ) :
    Module.finrank ℂ (A k) = (h.levelGraph h₀ hδ hw hone).dim k := by
  refine Nat.cast_injective (R := ℝ≥0∞) ?_
  rw [h.finrank_eq_walkCount h₀ k, two_mul, PointedGraph.walkCount_add]
  change ∑' z : Σ i, Quotient (equivalenceSetoid e i), _ = _
  rw [ENNReal.tsum_sigma',
    tsum_eq_sum (s := range (k + 1)) fun i hi => ENNReal.tsum_eq_zero.2 fun x => by
      rw [h.walkCount_eq_walk h₀ hδ hw hone k ⟨i, x⟩,
        (h.levelGraph h₀ hδ hw hone).walk_eq_zero k i x (by simpa using hi), Nat.cast_zero,
        zero_mul],
    IndexGap.LevelGraph.dim, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tsum_fintype, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sq, Nat.cast_mul]
  exact congrArg₂ (· * ·) (h.walkCount_eq_walk h₀ hδ hw hone k ⟨i, x⟩)
    ((PointedGraph.walkCount_comm _ k _ _).trans (h.walkCount_eq_walk h₀ hδ hw hone k ⟨i, x⟩))

/-- A finite principal graph has empty levels from some level on. -/
theorem exists_forall_isEmpty [Finite (principalPart e ι h₀).V] :
    ∃ K, ∀ k, K ≤ k → IsEmpty ((h.levelGraph h₀ hδ hw hone).V k) := by
  obtain ⟨K, hK⟩ := (Set.finite_range fun x : (principalPart e ι h₀).V => x.1).bddAbove
  exact ⟨K + 1, fun k hk => ⟨fun x => absurd (hK ⟨⟨k, x⟩, rfl⟩) (by show ¬ k ≤ K; omega)⟩⟩

end IsRowData

end Canon.Subfactor

end
