/-
Tests for matching equations and vertex solutions.
-/
import Canon.Published2.NormalSurface.VertexSolution
import Canon.Published2.NormalSurface.Coordinates.Sanity
import Canon.NormalSurface.Cone.Sanity
import Mathlib.Tactic

namespace Published2.NormalSurfaceTest

open Finset Published2.NormalSurface

variable {V : Type*} [LinearOrder V]

/-! ### Matching equations -/

/-- The left side of the matching equation is the number of arcs that the discs in `s` leave at the
corner minus the number of those left by the discs in `t`. -/
theorem sum_matchingCoefficient {T : Finset (Finset V)} {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T)
    (F : Finset V) (u : V) (v : Finset V → Finset V → ℤ) :
    ∑ r ∈ T, ∑ P ∈ discTypes r, matchingCoefficient s t F u r P * v r P =
      cornerArcs (v s) s F u - cornerArcs (v t) t F u := by
  have h : ∀ r, ∑ P ∈ discTypes r, matchingCoefficient s t F u r P * v r P =
      ((if r = s then 1 else 0) - if r = t then 1 else 0) * cornerArcs (v r) r F u := fun r => by
    simp only [matchingCoefficient, mul_assoc, ← mul_sum]
    congr 1
    rw [cornerArcs, sum_filter]
    refine sum_congr rfl fun P hP => ?_
    simp only [cornerArcs, sum_filter]
    rw [sum_eq_single P (fun Q _ hQ => by simp [hQ]) fun h => absurd hP h]
    split_ifs <;> simp
  simp only [h, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', hs, ht, if_true]

/-- Between `{0, 1, 2, 3}` and `{0, 1, 2, 4}` the equation at the corner `1` of `{0, 1, 2}` has four
terms: the triangles at `1` and the quadrilaterals that separate `0` and `2` from the others. -/
theorem matchingCoefficient_example :
    ∀ r P : Finset (Fin 5),
      matchingCoefficient {0, 1, 2, 3} {0, 1, 2, 4} {0, 1, 2} 1 r P =
        if r = {0, 1, 2, 3} ∧ (P = {1} ∨ P = {0, 2}) then 1
        else if r = {0, 1, 2, 4} ∧ (P = {1} ∨ P = {0, 2}) then -1 else 0 := by
  decide +kernel

/-! ### Vertex solutions -/

open _root_.NormalSurface (IsMinimalVertexSolution hakenCone IsMatching mem_hull_singleton arcCount)

/-- A minimal vertex solution is a vertex solution. -/
theorem isVertexSolution_of_isMinimal {ι : Type*} {C : PointedCone ℝ (ι → ℝ)} {v : ι → ℤ}
    (h : IsMinimalVertexSolution C v) : IsVertexSolution C v :=
  ⟨h.1, h.2.1⟩

/-- The vertex solutions on the ray of a vertex solution `v` are its positive integral multiples and
more generally all nonzero integral vectors on the ray. -/
theorem isVertexSolution_smul {ι : Type*} {C : PointedCone ℝ (ι → ℝ)} {v : ι → ℤ}
    (h : IsVertexSolution C v) {m : ℕ} (hm : 0 < m) : IsVertexSolution C (m • v) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨smul_ne_zero hm.ne' h.1, ?_⟩
  have : PointedCone.hull ℝ {fun i => ((m • v) i : ℝ)} =
      PointedCone.hull ℝ {fun i => (v i : ℝ)} := by
    ext x
    rw [mem_hull_singleton, mem_hull_singleton]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c * m, by positivity, by ext i; simp [mul_assoc]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c / m, by positivity, by ext i; simp; field_simp⟩
  rw [this]
  exact h.2

/-- If a multiple of a vertex solution is the sum of two integral vectors of the cone, then both are
multiples of it. -/
theorem isVertexSolution_of_add {ι : Type*} {C : PointedCone ℝ (ι → ℝ)} {v y z : ι → ℤ}
    (h : IsVertexSolution C v) (hy : (fun i => (y i : ℝ)) ∈ C) (hz : (fun i => (z i : ℝ)) ∈ C)
    {n : ℕ} (hn : n • v = y + z) : ∃ c : ℝ, 0 ≤ c ∧ ∀ i, (y i : ℝ) = c * v i := by
  have hyz : (fun i => (y i : ℝ)) + (fun i => (z i : ℝ)) ∈
      PointedCone.hull ℝ {fun i => (v i : ℝ)} := by
    refine mem_hull_singleton.2 ⟨n, by positivity, ?_⟩
    ext i
    have := congrFun hn i
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, smul_eq_mul] at this ⊢
    exact_mod_cast this.symm
  obtain ⟨c, hc, h'⟩ := mem_hull_singleton.1 (h.2.mem_of_add_mem_left hy hz hyz)
  exact ⟨c, hc, fun i => congrFun h' i⟩

/-- Additive maps preserve the number of arcs at a corner. -/
theorem map_arcCount {n : ℕ} {R S : Type*} [AddCommMonoid R] [AddCommMonoid S] (φ : R →+ S)
    (K : AbstractSimplicialComplex (Fin n))
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → R)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) :
    arcCount K (fun i => φ (x i)) s F u = φ (arcCount K x s F u) := by
  simp only [arcCount, map_sum, apply_ite φ, map_zero]

/-- The number of arcs at a corner, for integers regarded as elements of another ring. -/
theorem intCast_arcCount {n : ℕ} {R : Type*} [Ring R] (K : AbstractSimplicialComplex (Fin n))
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ)
    (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4}) (F : Finset (Fin n)) (u : Fin n) :
    arcCount K (fun i => (x i : R)) s F u = (arcCount K x s F u : ℤ) :=
  map_arcCount (Int.castAddHom R) K x s F u

/-- The vertex solutions of the Haken cone are the nonzero vectors `v` of the cone such that every
integral solution of the matching equations that vanishes where `v` does is proportional to `v`. -/
theorem isVertexSolution_iff_support {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {v : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ} :
    IsVertexSolution (hakenCone K) v ↔ v ≠ 0 ∧ (fun i => (v i : ℝ)) ∈ hakenCone K ∧
      ∀ w : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ, IsMatching K w →
        (∀ i, v i = 0 → w i = 0) → ∀ i j, w i * v j = w j * v i := by
  classical
  constructor
  · rintro ⟨h0, hface⟩
    have hvC : (fun i => (v i : ℝ)) ∈ hakenCone K :=
      hface.le (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨h0, hvC, fun w hw hsupp i j => ?_⟩
    set N : ℤ := ∑ i, |w i| with hN
    have hv : ∀ i, 0 ≤ v i := fun i => by
      have h := hvC.1 i
      dsimp only at h
      exact_mod_cast h
    have hle : ∀ i, |w i| ≤ N * v i := fun i => by
      by_cases hi : v i = 0
      · simp [hi, hsupp i hi]
      · have h1 : 1 ≤ v i := lt_of_le_of_ne (hv i) (Ne.symm hi)
        have h2 : |w i| ≤ N :=
          single_le_sum (f := fun i => |w i|) (fun j _ => abs_nonneg _) (mem_univ i)
        nlinarith [abs_nonneg (w i)]
    have hmem : ∀ ε : ℤ, |ε| = 1 → (fun i => (N * v i + ε * w i : ℝ)) ∈ hakenCone K := by
      intro ε hε
      refine ⟨fun i => ?_, fun s t F hF hs ht u hu => ?_⟩
      · have h1 := hle i
        have h2 : |ε * w i| = |w i| := by rw [abs_mul, hε, one_mul]
        have h3 := neg_abs_le (ε * w i)
        have h4 : 0 ≤ N * v i + ε * w i := by linarith
        dsimp only
        exact_mod_cast h4
      · have key : ∀ r : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4},
            arcCount K (fun i => (N * v i + ε * w i : ℝ)) r F u =
              ((N * arcCount K v r F u + ε * arcCount K w r F u : ℤ) : ℝ) := by
          intro r
          simp only [arcCount, mul_sum, ← sum_add_distrib]
          push_cast
          refine sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
        have h1 : arcCount K v s F u = arcCount K v t F u := by
          have h2 := hvC.2 s t F hF hs ht u hu
          rw [intCast_arcCount, intCast_arcCount] at h2
          exact_mod_cast h2
        rw [key, key, h1, hw s t F hF hs ht u hu]
    have hsum : (fun i => (N * v i + (1 : ℤ) * w i : ℝ)) +
        (fun i => (N * v i + (-1 : ℤ) * w i : ℝ)) ∈ PointedCone.hull ℝ {fun i => (v i : ℝ)} := by
      refine mem_hull_singleton.2 ⟨2 * N, ?_, ?_⟩
      · have : 0 ≤ N := sum_nonneg fun i _ => abs_nonneg _
        have : (0 : ℝ) ≤ N := by exact_mod_cast this
        linarith
      · ext i
        simp
        ring
    obtain ⟨c, -, hc⟩ := mem_hull_singleton.1
      (hface.mem_of_add_mem_left (hmem 1 (by simp)) (hmem (-1) (by simp)) hsum)
    have hci : ∀ i, (w i : ℝ) = (c - N) * v i := fun i => by
      have := congrFun hc i
      simp only [Int.cast_one, one_mul, Pi.smul_apply, smul_eq_mul] at this
      linarith
    have : (w i : ℝ) * v j = w j * v i := by rw [hci i, hci j]; ring
    exact_mod_cast this
  · rintro ⟨h0, hvC, H⟩
    refine ⟨h0, Submodule.span_le.2 (Set.singleton_subset_iff.2 hvC), ?_⟩
    intro x y a hx hy ha hxy
    obtain ⟨c, hc, hcv⟩ := mem_hull_singleton.1 hxy
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (funext hcon)
    have hv : ∀ i, 0 ≤ v i := fun i => by
      have h := hvC.1 i
      dsimp only at h
      exact_mod_cast h
    have hsupp : ∀ i, v i = 0 → x i = 0 := fun i hi => by
      have h1 := congrFun hcv i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, Int.cast_zero, mul_zero] at h1
      have h2 := hx.1 i
      have h3 := hy.1 i
      nlinarith [mul_nonneg ha.le h2]
    have hprop : ∀ i, x i * v j = x j * v i := fun i => by
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ]
      intro φ
      obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
        (fun i => φ (x i))
      choose w hw using hb
      have hb0 : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero b.2
      have hw' : ∀ i, (w i : ℚ) = b * φ (x i) := fun i => by
        have := hw i
        simpa [Submonoid.smul_def, zsmul_eq_mul] using this
      have h1 := H w (fun s t F hF hs ht u hu => by
        have h2 := congrArg φ (hx.2 s t F hF hs ht u hu)
        rw [← LinearMap.toAddMonoidHom_coe, ← map_arcCount, ← map_arcCount] at h2
        have h3 : ∀ r, ((arcCount K w r F u : ℤ) : ℚ) =
            b * arcCount K (fun i => φ (x i)) r F u := fun r => by
          rw [← intCast_arcCount]
          simp only [hw', arcCount, mul_sum, mul_ite, mul_zero]
        have h4 : ((arcCount K w s F u : ℤ) : ℚ) = (arcCount K w t F u : ℤ) := by
          rw [h3, h3]
          exact congrArg _ h2
        exact_mod_cast h4) (fun i hi => by
        have : (w i : ℚ) = 0 := by rw [hw', hsupp i hi]; simp
        exact_mod_cast this) i j
      have h5 : (w i : ℚ) * v j = w j * v i := by exact_mod_cast h1
      rw [hw', hw'] at h5
      have h6 : φ (x i) * v j = φ (x j) * v i := by
        have : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
        apply mul_left_cancel₀ this
        linarith
      have h7 : ∀ (r : ℝ) (m : ℤ), φ (r * m) = φ r * m := fun r m => by
        rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
      rw [map_sub, h7, h7, h6, sub_self]
    have hj' : (0 : ℝ) < v j := by exact_mod_cast lt_of_le_of_ne (hv j) (Ne.symm hj)
    refine mem_hull_singleton.2 ⟨x j / v j, div_nonneg (hx.1 j) hj'.le, ?_⟩
    ext i
    have := hprop i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith

/-- One elementary disc in a single tetrahedron, and several parallel ones, are vertex solutions. -/
theorem isVertexSolution_smul_single
    (i : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧ s.card = 4} × Fin 7)
    {m : ℕ} (hm : 0 < m) : IsVertexSolution (hakenCone ⊤) (m • Pi.single i 1) :=
  isVertexSolution_smul (isVertexSolution_of_isMinimal
    ((_root_.NormalSurface.ConeSanity.isMinimalVertexSolution_top_iff _).2 ⟨i, rfl⟩)) hm

/-- Two discs of different types in a single tetrahedron are no vertex solution. -/
theorem not_isVertexSolution_add
    {i j : {s : Finset (Fin 4) // s ∈ (⊤ : AbstractSimplicialComplex (Fin 4)) ∧ s.card = 4} × Fin 7}
    (hij : i ≠ j) : ¬ IsVertexSolution (hakenCone ⊤) (Pi.single i 1 + Pi.single j 1) := fun h => by
  have h1 := (isVertexSolution_iff_support.1 h).2.2 (Pi.single i 1)
    (fun s t _ _ _ _ u _ => by
      have h4 : ∀ s : Finset (Fin 4), s.card = 4 → s = univ := by decide
      rw [show s = t from Subtype.ext ((h4 s s.2.2).trans (h4 t t.2.2).symm)]) (fun k hk => by
      by_cases hki : k = i
      · subst hki
        simp [Pi.single_eq_of_ne hij] at hk
      · exact Pi.single_eq_of_ne hki 1) i j
  simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij)] at h1

/-- The zero vector is no vertex solution. -/
theorem not_isVertexSolution_zero {ι : Type*} (C : PointedCone ℝ (ι → ℝ)) :
    ¬ IsVertexSolution C 0 :=
  fun h => h.1 rfl

end Published2.NormalSurfaceTest
