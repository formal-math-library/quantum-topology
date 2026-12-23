import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The orientation of the fundamental chain of the four-cube

Only one of the straight simplices of the fundamental chain of a cube meets the points with
increasing coordinates. So the chain of the four-cube is, modulo the chains missing the centre, a
straight simplex whose edges form a positive frame in the standard coordinates.

## Main results

* `Canon.cubeChain_sub_staircase_mem`
* `Canon.exists_isNullAway_cubeChain_four_sub`
-/

noncomputable section

open Set Module

namespace Canon

/-- The vertex number `k` of the simplex of increasing coordinates: the last `k` coordinates are
one. -/
def staircaseVertices (N : ℕ) (k : Fin (N + 1)) (i : Fin N) : ℝ :=
  if N ≤ (i : ℕ) + k then 1 else 0

/-- The sign with which the simplex of increasing coordinates occurs in the chain of the cube. -/
def staircaseSign : ℕ → ℤ
  | 0 => 1
  | N + 1 => staircaseSign N * (-1) ^ N

/-- The inner points of the cube with increasing coordinates. -/
def increasingPoints (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i, 0 < x i ∧ x i < 1) ∧ StrictMono x}

theorem consMap_comp_prismSimplex {N : ℕ} (v : Fin (N + 1) → Fin N → ℝ)
    (p : Fin (N + 2) → ClosedSimplex N × ℝ) :
    (consMap N).comp (prismSimplex (straightSimplex v) p) =
      straightSimplex fun l => (Fin.cons (p l).2 (straightSimplex v (p l).1) : Fin
        (N + 1) → ℝ) := by
  refine ContinuousMap.ext fun t => funext fun i => ?_
  cases i using Fin.cases with
  | zero => simp [consMap, prismSimplex, straightSimplex_apply]
  | succ i =>
    simp only [consMap, prismSimplex, straightSimplex_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.prod_eval, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, affineSimplex, Finset.mul_sum,
      Function.comp_apply]
    show ∑ x, (∑ y, t y • ((p y).1 : Fin (N + 1) → ℝ)) x * v x i = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- Off the points with increasing coordinates the chain of the cube is a multiple of one
straight simplex. -/
theorem cubeChain_sub_staircase_mem : ∀ N, cubeChain N -
    staircaseSign N • (straightSimplex (staircaseVertices N)).toChain ∈
      chainsWithin (increasingPoints N)ᶜ N
  | 0 => by
    rw [show straightSimplex (staircaseVertices 0) = ContinuousMap.const _ 0 from
      ContinuousMap.ext fun t => Subsingleton.elim _ _]
    simp [cubeChain, staircaseSign]
  | N + 1 => by
    let P := (pushChain (consMap N) (N + 1)).comp (prismChain (Fin N → ℝ) 1 N)
    set σ := straightSimplex (staircaseVertices N)
    set z := cubeChain N - staircaseSign N • σ.toChain
    have hz : P z ∈ chainsWithin (increasingPoints (N + 1))ᶜ (N + 1) := by
      refine pushChain_mem_chainsWithin _ ?_
        (prismChain_mem_chainsWithin 1 (cubeChain_sub_staircase_mem N))
      rintro ⟨x, s⟩ ⟨hx, -⟩ ⟨hb, hm⟩
      refine hx ⟨fun i => by simpa [consMap] using hb i.succ, fun i j hij => ?_⟩
      simpa [consMap] using hm (Fin.succ_lt_succ_iff.2 hij)
    let T : Fin (N + 1) → SingularSimplex (Fin (N + 1) → ℝ) (N + 1) := fun i =>
      (consMap N).comp (prismSimplex σ
        (FiniteGauge.prismVertices (levelVertices 0 N) (levelVertices 1 N) i))
    have hP : P σ.toChain = ∑ i : Fin (N + 1), (-1 : ℤ) ^ (i : ℕ) • (T i).toChain := by
      simp [P, T, prismChain_toChain, FiniteGauge.prismSum, map_sum, map_zsmul]
    have hlast : T (Fin.last N) = straightSimplex (staircaseVertices (N + 1)) := by
      rw [show T (Fin.last N) = _ from consMap_comp_prismSimplex _ _]
      congr 1
      funext l i
      rcases Nat.lt_or_ge (l : ℕ) (N + 1) with hl | hl
      · cases i using Fin.cases with
        | zero => simp [FiniteGauge.prismVertices, Nat.le_of_lt_succ hl, levelVertices,
            staircaseVertices]
        | succ i =>
          simp [FiniteGauge.prismVertices, Nat.le_of_lt_succ hl, levelVertices, staircaseVertices,
            straightSimplex_apply, simplexVertex, Pi.single_apply]
          congr 1
          exact propext ⟨fun h => by omega, fun h => by omega⟩
      · obtain rfl : l = Fin.last (N + 1) := Fin.ext (by simp; omega)
        cases i using Fin.cases with
        | zero => simp [FiniteGauge.prismVertices, levelVertices, staircaseVertices]
        | succ i =>
          simp [FiniteGauge.prismVertices, levelVertices, staircaseVertices,
            straightSimplex_apply, simplexVertex, Pi.single_apply]
    have hrest : ∀ i, i ≠ Fin.last N →
        (T i).toChain ∈ chainsWithin (increasingPoints (N + 1))ᶜ (N + 1) := by
      intro i hi
      have hiN : (i : ℕ) < N := Fin.val_lt_last hi
      rw [show T i = _ from consMap_comp_prismSimplex _ _]
      refine toChain_mem_chainsOf ?_
      rintro _ ⟨t, rfl⟩ ⟨-, hm⟩
      have h01 := hm (show (0 : Fin (N + 1)) < (⟨0, by omega⟩ : Fin N).succ from Fin.succ_pos _)
      revert h01
      simp only [imp_false, not_lt, straightSimplex_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Fin.cons_zero, Fin.cons_succ]
      refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (t.2.1 l)
      simp only [FiniteGauge.prismVertices]
      split_ifs with hl
      · simp [levelVertices, simplexVertex, Pi.single_apply, staircaseVertices]
        refine Finset.sum_nonpos fun x _ => ?_
        split_ifs with h1 h2 <;> norm_num
        simp [Fin.ext_iff] at h2
        omega
      · simp [levelVertices, simplexVertex, Pi.single_apply, staircaseVertices]
        refine (Finset.sum_le_sum fun x _ => ?_).trans_eq ((Finset.sum_ite_eq' Finset.univ
          (⟨l - 1, by omega⟩ : Fin (N + 1)) fun _ => (1 : ℝ)).trans (if_pos (Finset.mem_univ _)))
        split_ifs <;> norm_num
    rw [show cubeChain (N + 1) = P (z + staircaseSign N • σ.toChain) from
      congrArg P (sub_add_cancel _ _).symm, map_add, map_zsmul, hP, add_sub_assoc]
    refine add_mem hz ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last N)), hlast, zsmul_add, smul_smul,
      Fin.val_last, staircaseSign, add_sub_cancel_left]
    exact zsmul_mem (sum_mem fun i hi => zsmul_mem (hrest i (Finset.ne_of_mem_erase hi)) _) _

/-- The chain of the four-cube, in Euclidean space, is modulo the chains missing the centre a
straight simplex around the centre with positive frame. -/
theorem exists_isNullAway_cubeChain_four_sub (T : C(Fin 4 → ℝ, EuclideanSpace ℝ (Fin 4)))
    (hT : ∀ x i, T x i = x i) :
    ∃ (v : Fin 5 → EuclideanSpace ℝ (Fin 4)) (t₀ : stdSimplex ℝ (Fin 5)),
      (∀ k, 0 < t₀ k) ∧ straightSimplex v t₀ = T (cubeCenter 4) ∧
      0 < Matrix.det (fun i k => simplexEdges v k i) ∧
      IsNullAway {T (cubeCenter 4)}
        (pushChain T 4 (cubeChain 4) - (straightSimplex v).toChain) := by
  let u : Fin 5 → EuclideanSpace ℝ (Fin 4) := fun k => T (staircaseVertices 4 k)
  let q : EuclideanSpace ℝ (Fin 4) := T fun i => ((i : ℕ) + 1 : ℝ) / 5
  let v : Fin 5 → EuclideanSpace ℝ (Fin 4) := fun k => q + (4 : ℝ) • (u k - q)
  set p := T (cubeCenter 4)
  let w₀ : stdSimplex ℝ (Fin 5) := ⟨fun _ => 1 / 5, fun _ => by norm_num, by
    simp⟩
  let t₀ : stdSimplex ℝ (Fin 5) := ⟨![11 / 40, 6 / 40, 6 / 40, 6 / 40, 11 / 40],
    fun k => by fin_cases k <;> norm_num, by simp [Fin.sum_univ_five]; norm_num⟩
  have hT' : ∀ w, straightSimplex u w = T (straightSimplex (staircaseVertices 4) w) := fun w => by
    ext i
    simp [u, straightSimplex_apply, hT]
  have hw₀ : ∀ k, w₀ k = 1 / 5 := fun _ => rfl
  have ht : ∀ k, t₀ k = ![11 / 40, 6 / 40, 6 / 40, 6 / 40, 11 / 40] k := fun _ => rfl
  have hqu : straightSimplex u w₀ = q := by
    ext i
    simp [hT', q, hT, straightSimplex_apply, staircaseVertices, hw₀, Fin.sum_univ_five]
    fin_cases i <;> norm_num
  have hvq : straightSimplex v w₀ = q := by
    rw [straightSimplex_homothety, hqu, sub_self, smul_zero, add_zero]
  have hvp : straightSimplex v t₀ = p := by
    rw [straightSimplex_homothety]
    ext i
    simp [hT', q, p, hT, straightSimplex_apply, staircaseVertices, ht, cubeCenter,
      Fin.sum_univ_five]
    fin_cases i <;> norm_num
  have ht₀ : ∀ k, 0 < t₀ k := fun k => by
    show (0 : ℝ) < ![(11 : ℝ) / 40, 6 / 40, 6 / 40, 6 / 40, 11 / 40] k
    fin_cases k <;> norm_num
  have hdet : 0 < Matrix.det (fun i k => simplexEdges v k i) := by
    have hM : (Matrix.of fun i k => simplexEdges v k i) =
        (4 : ℝ) • !![0, 0, 0, 1; 0, 0, 1, 1; 0, 1, 1, 1; 1, 1, 1, 1] := by
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [simplexEdges, v, u, q, hT, staircaseVertices] <;> norm_num
    show 0 < (Matrix.of fun i k => simplexEdges v k i).det
    rw [hM, Matrix.det_smul]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    refine LinearIndependent.of_comp
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toLinearMap ?_
    exact Matrix.linearIndependent_cols_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet.ne'))
  refine ⟨v, t₀, ht₀, hvp, hdet, ?_⟩
  set K := segment ℝ q p
  have hK : IsCompact K := by
    rw [show K = segment ℝ q p from rfl, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hqK : q ∈ K := left_mem_segment ℝ _ _
  set σ := straightSimplex v
  -- neither chain has boundary on the segment
  have hz : IsCycleAway K (pushChain T 4 (cubeChain 4) - σ.toChain) := by
    refine IsCycleAway.sub ((isCycleAway_cubeChain (A := T ⁻¹' K) fun x hx i => ?_).pushChain T
      fun x hx h => hx h) ?_
    · obtain ⟨a, b, ha, hb, hab, e⟩ := hx
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) e
      simp [q, p, hT, cubeCenter] at this
      rw [← this]
      have : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.2
      constructor <;> nlinarith
    · rw [isCycleAway_succ, singularBoundary_toChain]
      refine sum_mem fun l _ => zsmul_mem (toChain_mem_chainsOf ?_) _
      rintro _ ⟨t, rfl⟩ ⟨a, b, ha, hb, hab, e⟩
      let w : stdSimplex ℝ (Fin 5) := ⟨fun k => a * w₀ k + b * t₀ k,
        fun k => add_nonneg (mul_nonneg ha (w₀.2.1 k)) (mul_nonneg hb (t₀.2.1 k)), by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, stdSimplex.sum_eq_one,
            stdSimplex.sum_eq_one, mul_one, mul_one, hab]⟩
      have hw : straightSimplex v w = a • q + b • p := by
        rw [← hvq, ← hvp]
        show _ = a • straightSimplex v w₀ + b • straightSimplex v t₀
        simp only [straightSimplex_apply, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul,
          ← add_smul]
        rfl
      refine straightSimplex_ne_of_interior hind (fun k => ?_)
        ⟨l, ?_⟩ (e.symm.trans hw.symm)
      · show 0 < a * w₀ k + b * t₀ k
        have h1 : (0 : ℝ) < w₀ k := show (0 : ℝ) < 1 / 5 by norm_num
        rcases ha.lt_or_eq with h | rfl
        · exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg hb (t₀.2.1 k))
        · rw [zero_add] at hab
          simpa [hab] using ht₀ k
      · simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  -- they agree at the barycentre of the simplex
  have hq : IsNullAway {q} (pushChain T 4 (cubeChain 4) - σ.toChain) := by
    have h1 : IsNullAway {q} (pushChain T 4 (cubeChain 4) - (straightSimplex u).toChain) := by
      have h := pushChain_mem_chainsWithin T (show MapsTo T (increasingPoints 4)ᶜ {q}ᶜ from
        fun x hx (e : T x = q) => hx ?_) (cubeChain_sub_staircase_mem 4)
      · rw [map_sub, map_zsmul, pushChain_toChain, show staircaseSign 4 = 1 from rfl,
          one_smul, show T.comp (straightSimplex (staircaseVertices 4)) = straightSimplex u from
            ContinuousMap.ext fun w => (hT' w).symm] at h
        exact isNullAway_of_mem h
      · have hx' : x = fun i : Fin 4 => ((i : ℕ) + 1 : ℝ) / 5 := funext fun i => by
          have := congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i) e
          simpa [q, hT] using this
        subst hx'
        refine ⟨fun i => ⟨by positivity, ?_⟩, fun i j hij => ?_⟩
        · have : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.2
          linarith
        · have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
          linarith
    have hu : ∀ k, q + (1 / 4 : ℝ) • (v k - q) = u k := fun k => by
      simp [v, smul_smul]
    have h2 := (isNullAway_homothety (m := 3) convex_univ (p := ⟨q, mem_univ q⟩)
      (fun _ => mem_univ _) hind (t₀ := w₀) (fun _ => show (0 : ℝ) < 1 / 5 by norm_num) hvq
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (fun _ => mem_univ _)).pushChain
        (B := ({q} : Set _)) (subtypeInclusion univ) fun y hy (h :
          (y : EuclideanSpace ℝ (Fin 4)) = q) => hy (Subtype.ext h)
    rw [map_sub, pushChain_toChain, pushChain_toChain,
      show (subtypeInclusion univ).comp (straightSimplexIn convex_univ v fun _ => mem_univ _) = σ
        from rfl,
      show (subtypeInclusion univ).comp (straightSimplexIn convex_univ
          (fun k => q + (1 / 4 : ℝ) • (v k - q)) fun _ => mem_univ _) = straightSimplex u from
        congrArg straightSimplex (funext hu)] at h2
    have := h1.sub h2
    rwa [sub_sub_sub_cancel_right] at this
  exact (hq.of_singleton (convex_segment q p) hK hqK hz).mono
    (singleton_subset_iff.2 (right_mem_segment ℝ _ _))

end Canon

end
