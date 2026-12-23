import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Chains of affine simplices and barycentric subdivision

Formal chains of tuples of points of a standard simplex, their boundary, cones, barycentric
subdivision with its chain homotopy to the identity, and the estimate that subdivision shrinks
simplices by the factor `k / (k + 1)`.
-/

noncomputable section

open Finsupp

namespace Canon

/-- The closed standard simplex with vertices indexed by `Fin (n + 1)`. -/
abbrev ClosedSimplex (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

variable {n m k : ℕ}

/-- The affine map between simplices with given images of the vertices. -/
def affineSimplex (v : Fin (k + 1) → ClosedSimplex n) : C(ClosedSimplex k, ClosedSimplex n) where
  toFun t := ⟨∑ i, t i • (v i : Fin (n + 1) → ℝ),
    (convex_stdSimplex ℝ _).sum_mem (fun i _ ↦ t.2.1 i) t.2.2 fun i _ ↦ (v i).2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _

lemma coe_affineSimplex (v : Fin (k + 1) → ClosedSimplex n) (t : ClosedSimplex k) :
    (affineSimplex v t : Fin (n + 1) → ℝ) = ∑ i, t i • (v i : Fin (n + 1) → ℝ) := rfl

@[simp]
lemma affineSimplex_vertex (v : Fin (k + 1) → ClosedSimplex n) (i : Fin (k + 1)) :
    affineSimplex v (simplexVertex i) = v i := by
  refine DFunLike.coe_injective ?_
  rw [coe_affineSimplex, Finset.sum_eq_single i] <;> simp +contextual [simplexVertex]

lemma affineSimplex_affineSimplex (w : Fin (m + 1) → ClosedSimplex n)
    (v : Fin (k + 1) → ClosedSimplex m) (t : ClosedSimplex k) :
    affineSimplex w (affineSimplex v t) = affineSimplex (affineSimplex w ∘ v) t := by
  refine DFunLike.coe_injective ?_
  have h : ∀ j, affineSimplex v t j = ∑ i, t i * v i j := fun j ↦ by
    show (affineSimplex v t : Fin (m + 1) → ℝ) j = _
    simp [coe_affineSimplex]
  simp only [coe_affineSimplex, h, Function.comp_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

lemma affineSimplex_simplexVertex (t : ClosedSimplex k) :
    affineSimplex (simplexVertex : Fin (k + 1) → ClosedSimplex k) t = t := by
  refine DFunLike.coe_injective (funext fun j ↦ ?_)
  rw [coe_affineSimplex, Finset.sum_apply, Finset.sum_eq_single j] <;>
    simp +contextual [simplexVertex, eq_comm]

lemma map_eq_affineSimplex (f : Fin (k + 1) → Fin (n + 1)) (t : ClosedSimplex k) :
    stdSimplex.map f t = affineSimplex (simplexVertex ∘ f) t := by
  classical
  refine DFunLike.coe_injective (funext fun j ↦ ?_)
  rw [coe_affineSimplex, Finset.sum_apply]
  rw [stdSimplex.map_coe]
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [simplexVertex, Pi.single_apply, eq_comm]

lemma affineSimplex_face (v : Fin (k + 2) → ClosedSimplex n) (i : Fin (k + 2)) :
    SingularSimplex.face (affineSimplex v) i = affineSimplex (v ∘ i.succAbove) := by
  refine ContinuousMap.ext fun t ↦ ?_
  show affineSimplex v (stdSimplex.map i.succAbove t) = _
  rw [map_eq_affineSimplex, affineSimplex_affineSimplex]
  congr 2
  funext j
  simp

/-- The barycentre of a tuple of points. -/
def tupleBarycenter (v : Fin (k + 1) → ClosedSimplex n) : ClosedSimplex n :=
  affineSimplex v stdSimplex.barycenter

lemma affineSimplex_tupleBarycenter (w : Fin (m + 1) → ClosedSimplex n)
    (v : Fin (k + 1) → ClosedSimplex m) :
    affineSimplex w (tupleBarycenter v) = tupleBarycenter (affineSimplex w ∘ v) :=
  affineSimplex_affineSimplex w v _

/-- Formal chains of `(k + 1)`-tuples of points of the `n`-simplex. -/
abbrev AffineChains (n k : ℕ) : Type := (Fin (k + 1) → ClosedSimplex n) →₀ ℤ

/-- The boundary of affine chains. -/
def affineBoundary (n k : ℕ) : AffineChains n (k + 1) →ₗ[ℤ] AffineChains n k :=
  linearCombination ℤ fun v ↦ ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • single (v ∘ i.succAbove) 1

/-- The cone from a point. -/
def affineCone (b : ClosedSimplex n) (k : ℕ) : AffineChains n k →ₗ[ℤ] AffineChains n (k + 1) :=
  linearCombination ℤ fun v ↦ single (Fin.cons b v) 1

/-- The sum of the coefficients. -/
def affineAugmentation (n : ℕ) : AffineChains n 0 →ₗ[ℤ] ℤ :=
  linearCombination ℤ fun _ ↦ 1

lemma affineBoundary_cone (b : ClosedSimplex n) (c : AffineChains n (k + 1)) :
    affineBoundary n (k + 1) (affineCone b (k + 1) c) =
      c - affineCone b k (affineBoundary n k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single v a =>
    simp only [affineCone, affineBoundary, linearCombination_single, map_zsmul, map_sum]
    rw [← smul_single_one v a, ← smul_sub]
    congr 1
    rw [Fin.sum_univ_succ, one_smul]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.cons_comp_succ,
      Fin.val_succ]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ, mul_neg_one, neg_smul, neg_inj]
    congr 2
    funext j
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp

lemma affineBoundary_cone_zero (b : ClosedSimplex n) (c : AffineChains n 0) :
    affineBoundary n 0 (affineCone b 0 c) = c - affineAugmentation n c • single (fun _ ↦ b) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_smul]; abel
  | single v a =>
    simp only [affineCone, affineBoundary, affineAugmentation, linearCombination_single, map_zsmul,
      smul_eq_mul, mul_one, one_smul]
    rw [← smul_single_one v a, ← smul_sub]
    congr 1
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, Fin.cons_comp_succ,
      Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
    congr 3
    funext j
    fin_cases j
    simp

lemma affineAugmentation_boundary (c : AffineChains n 1) :
    affineAugmentation n (affineBoundary n 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v a => simp [affineBoundary, affineAugmentation, Fin.sum_univ_two]

lemma affineBoundary_boundary : ∀ (k : ℕ) (c : AffineChains n (k + 2)),
    affineBoundary n k (affineBoundary n (k + 1) c) = 0 := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | single v a =>
      rw [← smul_single_one v a, map_zsmul, map_zsmul,
        show single v (1 : ℤ) = affineCone (v 0) 1 (single (v ∘ Fin.succ) 1) by
          simp [affineCone]; exact congrArg (single · (1 : ℤ)) (Fin.cons_self_tail v).symm,
        affineBoundary_cone, map_sub, affineBoundary_cone_zero, affineAugmentation_boundary]
      simp
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
    | single v a =>
      rw [← smul_single_one v a, map_zsmul, map_zsmul,
        show single v (1 : ℤ) = affineCone (v 0) (k + 2) (single (v ∘ Fin.succ) 1) by
          simp [affineCone]; exact congrArg (single · (1 : ℤ)) (Fin.cons_self_tail v).symm,
        affineBoundary_cone, map_sub, affineBoundary_cone, ih]
      simp

/-- Barycentric subdivision of affine chains. -/
def subdivideAffine (n : ℕ) : (k : ℕ) → AffineChains n k →ₗ[ℤ] AffineChains n k
  | 0 => LinearMap.id
  | k + 1 => linearCombination ℤ fun v ↦
      affineCone (tupleBarycenter v) k (subdivideAffine n k (affineBoundary n k (single v 1)))

/-- The chain homotopy between the identity and subdivision. -/
def subdivisionHomotopy (n : ℕ) : (k : ℕ) → AffineChains n k →ₗ[ℤ] AffineChains n (k + 1)
  | 0 => 0
  | k + 1 => linearCombination ℤ fun v ↦
      affineCone (tupleBarycenter v) (k + 1) (single v 1 - subdivideAffine n (k + 1) (single v 1) -
        subdivisionHomotopy n k (affineBoundary n k (single v 1)))

lemma affineBoundary_subdivide : ∀ (k : ℕ) (c : AffineChains n (k + 1)),
    affineBoundary n k (subdivideAffine n (k + 1) c) =
      subdivideAffine n k (affineBoundary n k c) := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single v a =>
      rw [← smul_single_one v a]
      simp only [map_zsmul]
      congr 1
      simp only [subdivideAffine, linearCombination_single, one_smul]
      rw [affineBoundary_cone_zero]
      simp [affineAugmentation_boundary]
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single v a =>
      rw [← smul_single_one v a]
      simp only [map_zsmul]
      congr 1
      rw [subdivideAffine, linearCombination_single, one_smul, affineBoundary_cone, ih,
        affineBoundary_boundary, map_zero, map_zero, sub_zero]

lemma affineBoundary_homotopy : ∀ (k : ℕ) (c : AffineChains n (k + 1)),
    affineBoundary n (k + 1) (subdivisionHomotopy n (k + 1) c) +
        subdivisionHomotopy n k (affineBoundary n k c) =
      c - subdivideAffine n (k + 1) c := by
  intro k
  induction k with
  | zero =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]; abel
    | single v a =>
      rw [← smul_single_one v a]
      simp only [map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      simp only [subdivisionHomotopy, linearCombination_single, one_smul]
      rw [affineBoundary_cone]
      simp [map_sub, subdivideAffine, affineBoundary_cone_zero, affineAugmentation_boundary]
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]; abel
    | single v a =>
      rw [← smul_single_one v a]
      simp only [map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      rw [subdivisionHomotopy, linearCombination_single, one_smul, affineBoundary_cone]
      set w := single v (1 : ℤ) with hw
      have h := ih (affineBoundary n (k + 1) w)
      rw [affineBoundary_boundary, map_zero, add_zero] at h
      simp only [map_sub, affineBoundary_subdivide, h, sub_self, map_zero, sub_zero]
      abel

/-- The image of affine chains under an affine map of simplices. -/
def mapAffine (w : Fin (m + 1) → ClosedSimplex n) (k : ℕ) :
    AffineChains m k →ₗ[ℤ] AffineChains n k :=
  linearCombination ℤ fun v ↦ single (affineSimplex w ∘ v) 1

@[simp]
lemma mapAffine_single (w : Fin (m + 1) → ClosedSimplex n) (v : Fin (k + 1) → ClosedSimplex m)
    (a : ℤ) : mapAffine w k (single v a) = single (affineSimplex w ∘ v) a := by
  simp [mapAffine]

lemma mapAffine_cone (w : Fin (m + 1) → ClosedSimplex n) (b : ClosedSimplex m)
    (c : AffineChains m k) :
    mapAffine w (k + 1) (affineCone b k c) = affineCone (affineSimplex w b) k (mapAffine w k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    rw [← smul_single_one v a]
    simp only [map_zsmul, affineCone, linearCombination_single, one_smul, mapAffine_single]
    congr 2
    exact Fin.comp_cons (affineSimplex w) b v

lemma mapAffine_boundary (w : Fin (m + 1) → ClosedSimplex n) (c : AffineChains m (k + 1)) :
    mapAffine w k (affineBoundary m k c) = affineBoundary n k (mapAffine w (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single v a =>
    rw [← smul_single_one v a]
    simp only [map_zsmul, affineBoundary, linearCombination_single, one_smul, mapAffine_single,
      map_sum]
    rfl

lemma mapAffine_subdivide (w : Fin (m + 1) → ClosedSimplex n) : ∀ (k : ℕ) (c : AffineChains m k),
    mapAffine w k (subdivideAffine m k c) = subdivideAffine n k (mapAffine w k c) := by
  intro k
  induction k with
  | zero => intro c; rfl
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single v a =>
      rw [← smul_single_one v a]
      simp only [map_zsmul, mapAffine_single, subdivideAffine, linearCombination_single, one_smul]
      rw [mapAffine_cone, ih, mapAffine_boundary, affineSimplex_tupleBarycenter, mapAffine_single]

lemma mapAffine_homotopy (w : Fin (m + 1) → ClosedSimplex n) : ∀ (k : ℕ) (c : AffineChains m k),
    mapAffine w (k + 1) (subdivisionHomotopy m k c) =
      subdivisionHomotopy n k (mapAffine w k c) := by
  intro k
  induction k with
  | zero => intro c; simp [subdivisionHomotopy]
  | succ k ih =>
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single v a =>
      rw [← smul_single_one v a]
      simp only [map_zsmul, mapAffine_single, subdivisionHomotopy, linearCombination_single,
        one_smul]
      rw [mapAffine_cone, affineSimplex_tupleBarycenter]
      simp only [map_sub, ih, mapAffine_boundary, mapAffine_subdivide, mapAffine_single]

/-- The points of a tuple have pairwise distances at most `D`. -/
def IsTupleSmall (D : ℝ) (v : Fin (k + 1) → ClosedSimplex n) : Prop :=
  ∀ i j, dist (v i : Fin (n + 1) → ℝ) (v j) ≤ D

lemma affineSimplex_mem_closedBall {v : Fin (k + 1) → ClosedSimplex n} {p : Fin (n + 1) → ℝ}
    {r : ℝ} (h : ∀ i, dist (v i : Fin (n + 1) → ℝ) p ≤ r) (t : ClosedSimplex k) :
    dist (affineSimplex v t : Fin (n + 1) → ℝ) p ≤ r :=
  (convex_closedBall p r).sum_mem (fun i _ ↦ t.2.1 i) t.2.2 fun i _ ↦ h i

lemma dist_tupleBarycenter_le {D : ℝ} {v : Fin (k + 1) → ClosedSimplex n} (hv : IsTupleSmall D v)
    (a : Fin (k + 1)) :
    dist (tupleBarycenter v : Fin (n + 1) → ℝ) (v a) ≤ k / (k + 1) * D := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hb : (tupleBarycenter v : Fin (n + 1) → ℝ) - v a =
      ((k : ℝ) + 1)⁻¹ • ∑ i, ((v i : Fin (n + 1) → ℝ) - v a) := by
    rw [Finset.sum_sub_distrib, tupleBarycenter, coe_affineSimplex, smul_sub,
      Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, Nat.cast_succ, inv_mul_cancel₀ hk.ne', one_smul]
    refine congrArg (· - _) (Finset.sum_congr rfl fun i _ ↦ ?_)
    congr 1
    show (stdSimplex.barycenter : ClosedSimplex k).val i = _
    simp [stdSimplex.barycenter_apply]
  rw [dist_eq_norm, hb, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), div_mul_eq_mul_div,
    inv_mul_le_iff₀ hk, mul_div_cancel₀ _ hk.ne']
  calc ‖∑ i, ((v i : Fin (n + 1) → ℝ) - v a)‖
      ≤ ∑ i, ‖(v i : Fin (n + 1) → ℝ) - v a‖ := norm_sum_le _ _
    _ ≤ ∑ i, (if i = a then 0 else D) := Finset.sum_le_sum fun i _ ↦ by
        split_ifs with h
        · simp [h]
        · rw [← dist_eq_norm]; exact hv i a
    _ = k * D := by
        rw [Finset.sum_ite]
        simp [Finset.filter_ne', Finset.card_erase_of_mem]

lemma linearMap_mem_supported {α β : Type*} (f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ)) {P : Set α} {Q : Set β}
    (h : ∀ a ∈ P, f (single a 1) ∈ supported ℤ ℤ Q) {c : α →₀ ℤ} (hc : c ∈ supported ℤ ℤ P) :
    f c ∈ supported ℤ ℤ Q := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [← smul_single_one, map_zsmul]
  exact Submodule.smul_mem _ _ (h a (hc ha))

/-- Subdividing a small tuple gives smaller tuples in its convex hull. -/
lemma subdivideAffine_mem_supported : ∀ (k : ℕ) (D : ℝ) (v : Fin (k + 1) → ClosedSimplex n),
    IsTupleSmall D v → subdivideAffine n k (single v 1) ∈ supported ℤ ℤ
      {u | (∀ j, u j ∈ Set.range (affineSimplex v)) ∧ IsTupleSmall ((k : ℝ) / (k + 1) * D) u} := by
  intro k
  induction k with
  | zero =>
    intro D v hv
    refine single_mem_supported ℤ 1 ⟨fun j ↦ ⟨simplexVertex j, affineSimplex_vertex v j⟩,
      fun i j ↦ ?_⟩
    rw [Subsingleton.elim (α := Fin 1) i j, dist_self]
    simp
  | succ k ih =>
    intro D v hv
    have hD : 0 ≤ D := dist_nonneg.trans (hv 0 0)
    simp only [subdivideAffine, linearCombination_single, one_smul]
    have h1 : subdivideAffine n k (affineBoundary n k (single v 1)) ∈ supported ℤ ℤ
        {u | (∀ j, u j ∈ Set.range (affineSimplex v)) ∧ IsTupleSmall ((k : ℝ) / (k + 1) * D) u} := by
      simp only [affineBoundary, linearCombination_single, one_smul, map_sum, map_zsmul]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      refine Set.Subset.trans (ih D _ fun a b ↦ hv _ _) fun u hu ↦ ⟨fun j ↦ ?_, hu.2⟩
      obtain ⟨t, ht⟩ := hu.1 j
      refine ⟨stdSimplex.map i.succAbove t, ?_⟩
      rw [← ht, ← affineSimplex_face v i]
      rfl
    refine linearMap_mem_supported _ (fun u hu ↦ ?_) h1
    simp only [affineCone, linearCombination_single, one_smul]
    refine single_mem_supported ℤ 1 ⟨fun j ↦ ?_, ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact ⟨stdSimplex.barycenter, rfl⟩
      · simpa using hu.1 j
    · have hbound : ∀ j, dist (tupleBarycenter v : Fin (n + 1) → ℝ) (u j) ≤
          ((k : ℝ) + 1) / (k + 1 + 1) * D := fun j ↦ by
        obtain ⟨t, ht⟩ := hu.1 j
        rw [← ht, dist_comm]
        refine affineSimplex_mem_closedBall (fun a ↦ ?_) t
        rw [dist_comm]
        exact_mod_cast dist_tupleBarycenter_le hv a
      have hmono : (k : ℝ) / (k + 1) * D ≤ ((k : ℝ) + 1) / (k + 1 + 1) * D := by
        refine mul_le_mul_of_nonneg_right ?_ hD
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      intro i j
      push_cast
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
        simp only [Fin.cons_zero, Fin.cons_succ]
      · rw [dist_self]; positivity
      · exact hbound j
      · rw [dist_comm]; exact hbound i
      · exact (hu.2 i j).trans hmono

/-- Iterated subdivision of a small tuple. -/
lemma iterate_subdivideAffine_mem_supported (r k : ℕ) (D : ℝ) (v : Fin (k + 1) → ClosedSimplex n)
    (hv : IsTupleSmall D v) :
    (subdivideAffine n k)^[r] (single v 1) ∈
      supported ℤ ℤ {u | IsTupleSmall (((k : ℝ) / (k + 1)) ^ r * D) u} := by
  induction r with
  | zero => simpa using single_mem_supported ℤ 1 (s := {u | IsTupleSmall D u}) hv
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    refine linearMap_mem_supported _ (fun u hu ↦ ?_) ih
    refine Set.Subset.trans (subdivideAffine_mem_supported k _ u hu) fun w hw ↦ ?_
    rw [Set.mem_ofPred_eq, pow_succ' ((k : ℝ) / (k + 1)), mul_assoc]
    exact hw.2

end Canon
