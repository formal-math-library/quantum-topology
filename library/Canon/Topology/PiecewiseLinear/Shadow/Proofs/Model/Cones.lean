/-
The models of simple polyhedra as cones cut off by the cube.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Chart
import Mathlib.Analysis.Convex.Hull

/-!
# The cones of the models

Each of the five models of a simple polyhedron is the part of a cone in the cube `[-1, 1]³`.

## Main results

* `HandleCalculus.Shadow.ModelCone`: for a model, its cone, with the data that turn a germ into a chart.
* `HandleCalculus.Shadow.modelCone_disc`, `HandleCalculus.Shadow.modelCone_halfDisc`,
  `HandleCalculus.Shadow.modelCone_tripleLine`, `HandleCalculus.Shadow.modelCone_tripleLineEnd`,
  `HandleCalculus.Shadow.modelCone_vertexCone`: the five models.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex SpineModel

namespace HandleCalculus.Shadow

/-- `C` is invariant under positive multiples and the model `m` is its part in the cube. -/
structure ModelCone (C m : Set (Fin 3 → ℝ)) : Prop where
  smul_mem_iff : ∀ r : ℝ, 0 < r → ∀ q, r • q ∈ C ↔ q ∈ C
  mem_iff : ∀ q ∈ Icc (-1 : Fin 3 → ℝ) 1, q ∈ m ↔ q ∈ C
  subset_cube : m ⊆ Icc (-1) 1

/-- A germ on the cone of a model gives a model chart. -/
theorem ModelCone.isLocalModel {C m : Set (Fin 3 → ℝ)} (hC : ModelCone C m)
    {W X : Set (Fin 4 → ℝ)} {x : Fin 4 → ℝ} (h : HasGerm X x C) (hW : W ∈ 𝓝 x) :
    IsLocalModel X W m x :=
  h.isLocalModel hC.smul_mem_iff hC.mem_iff hW

/-- The plane of a surface point. -/
def discCone : Set (Fin 3 → ℝ) := {q | q 2 = 0}

/-- The half plane of a boundary point. -/
def halfDiscCone : Set (Fin 3 → ℝ) := {q | q 2 = 0 ∧ 0 ≤ q 0}

/-- Three half planes along a line. -/
def tripleLineCone : Set (Fin 3 → ℝ) :=
  {q | (q 2 = 0 ∧ 0 ≤ q 1) ∨ (q 1 = 0 ∧ 0 ≤ q 2) ∨ (q 1 = q 2 ∧ q 1 ≤ 0)}

/-- Three quarter planes along a ray. -/
def tripleLineEndCone : Set (Fin 3 → ℝ) := {q ∈ tripleLineCone | 0 ≤ q 0}

/-- The cone on the edges of the tetrahedron: a creased plane and two wedges on its two sides. -/
def vertexConeCone : Set (Fin 3 → ℝ) :=
  {q | (q 1 = q 2 ∧ |q 1| ≤ q 0) ∨ (q 1 = -q 2 ∧ q 0 ≤ -|q 1|) ∨
    q 0 = |(q 1 + q 2) / 2| - |(q 1 - q 2) / 2|}

theorem mem_cube_iff {q : Fin 3 → ℝ} :
    q ∈ Icc (-1 : Fin 3 → ℝ) 1 ↔ |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1 := by
  simp only [mem_Icc, Pi.le_def, Fin.forall_fin_succ, abs_le]
  simp
  grind

theorem modelCone_disc : ModelCone discCone disc where
  smul_mem_iff r hr q := by simp [discCone, hr.ne']
  mem_iff q hq := by
    rw [mem_cube_iff] at hq
    simp [discCone, disc, hq.1, hq.2.1]
  subset_cube q hq := by
    obtain ⟨h2, h0, h1⟩ := hq
    exact mem_cube_iff.2 ⟨h0, h1, by simp [h2]⟩

theorem modelCone_halfDisc : ModelCone halfDiscCone halfDisc where
  smul_mem_iff r hr q := by simp [halfDiscCone, hr.ne', mul_nonneg_iff_of_pos_left hr]
  mem_iff q hq := by
    rw [mem_cube_iff] at hq
    simp [halfDiscCone, halfDisc, disc, hq.1, hq.2.1]
  subset_cube q hq := modelCone_disc.subset_cube hq.1

theorem modelCone_tripleLine : ModelCone tripleLineCone tripleLine where
  smul_mem_iff r hr q := by
    simp [tripleLineCone, hr.ne', mul_nonneg_iff_of_pos_left hr, mul_nonpos_iff_pos_imp_nonpos]
    constructor <;> rintro (h | h | ⟨h, h'⟩) <;> simp_all [hr.le]
  mem_iff q hq := by
    rw [mem_cube_iff] at hq
    simp only [mem_tripleLine_iff, tripleLineCone, mem_ofPred_eq, hq.1, true_and, abs_le] at hq ⊢
    grind
  subset_cube q hq := by
    rw [mem_tripleLine_iff] at hq
    rw [mem_cube_iff]
    simp only [abs_le] at hq ⊢
    grind

theorem modelCone_tripleLineEnd : ModelCone tripleLineEndCone tripleLineEnd where
  smul_mem_iff r hr q := by
    simp only [tripleLineEndCone, mem_ofPred_eq, modelCone_tripleLine.smul_mem_iff r hr,
      Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left hr]
  mem_iff q hq := by
    simp only [tripleLineEndCone, tripleLineEnd, mem_ofPred_eq,
      modelCone_tripleLine.mem_iff q hq]
  subset_cube q hq := modelCone_tripleLine.subset_cube hq.1

theorem exists_coeff_of_mem_vertexCone {q : Fin 3 → ℝ} (hq : q ∈ vertexCone) :
    ∃ (i j : Fin 4) (a b : ℝ), i ≠ j ∧ 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      q = a • tetrahedronCorner i + b • tetrahedronCorner j := by
  simp only [vertexCone, mem_iUnion] at hq
  obtain ⟨i, j, hij, hq⟩ := hq
  refine ⟨i, j, ?_⟩
  have : q ∈ {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
      z = a • tetrahedronCorner i + b • tetrahedronCorner j} := by
    refine convexHull_min ?_ ?_ hq
    · rintro z (rfl | rfl | rfl)
      · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
    · rintro x ⟨a, b, ha, hb, hab, rfl⟩ y ⟨a', b', ha', hb', hab', rfl⟩ s t hs ht hst
      refine ⟨s * a + t * a', s * b + t * b', by positivity, by positivity, ?_, ?_⟩
      · nlinarith
      · simp only [add_smul, mul_smul, smul_add]
        abel
  obtain ⟨a, b, h⟩ := this
  exact ⟨a, b, hij, h⟩

theorem mem_vertexCone_of_coeff {q : Fin 3 → ℝ} {i j : Fin 4} {a b : ℝ} (hij : i ≠ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hq : q = a • tetrahedronCorner i + b • tetrahedronCorner j) : q ∈ vertexCone := by
  simp only [vertexCone, mem_iUnion]
  refine ⟨i, j, hij, ?_⟩
  set s : Set (Fin 3 → ℝ) := {0, tetrahedronCorner i, tetrahedronCorner j}
  have hv : ∀ k : Fin 3, ![0, tetrahedronCorner i, tetrahedronCorner j] k ∈ convexHull ℝ s :=
    fun k => subset_convexHull ℝ s (by fin_cases k <;> simp [s])
  have := (convex_convexHull ℝ s).sum_mem (t := Finset.univ) (w := ![1 - a - b, a, b])
    (fun k _ => by fin_cases k <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring) fun k _ => hv k
  simpa [Fin.sum_univ_three, hq] using this

/-- The points of the six triangles lie in the cone and in the cube. -/
theorem mem_vertexConeCone_of_coeff {q : Fin 3 → ℝ} {i j : Fin 4} {a b : ℝ} (hij : i ≠ j)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (hq : q = a • tetrahedronCorner i + b • tetrahedronCorner j) :
    q ∈ vertexConeCone ∧ |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1 := by
  wlog hlt : i < j generalizing i j a b
  · exact this hij.symm hb ha (by linarith) (by rw [hq, add_comm])
      (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hcase : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨
      (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  have h0 : |a - b| ≤ 1 ∧ |-a + b| ≤ 1 ∧ |a + b| ≤ 1 ∧ |-a + -b| ≤ 1 := by
    simp only [abs_le]; grind
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hq, vertexConeCone, tetrahedronCorner]; grind
  · simp [hq, vertexConeCone, tetrahedronCorner]; grind
  · simp [hq, vertexConeCone, tetrahedronCorner]; grind
  · simp [hq, vertexConeCone, tetrahedronCorner]; grind
  · simp [hq, vertexConeCone, tetrahedronCorner]; grind
  · simp [hq, vertexConeCone, tetrahedronCorner]; grind

theorem modelCone_vertexCone : ModelCone vertexConeCone vertexCone where
  smul_mem_iff r hr q := by
    simp only [vertexConeCone, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub,
      ← mul_neg, mul_div_assoc, abs_mul, abs_of_pos hr, mul_le_mul_iff_right₀ hr,
      mul_right_inj' hr.ne']
  mem_iff q hq := by
    constructor
    · intro hv
      obtain ⟨i, j, a, b, hij, ha, hb, hab, hq'⟩ := exists_coeff_of_mem_vertexCone hv
      exact (mem_vertexConeCone_of_coeff hij ha hb hab hq').1
    · intro hC
      rw [mem_cube_iff, abs_le, abs_le, abs_le] at hq
      rcases hC with ⟨h12, h0⟩ | ⟨h12, h0⟩ | h0
      · refine mem_vertexCone_of_coeff (i := 0) (j := 1) (a := (q 0 + q 1) / 2)
          (b := (q 0 - q 1) / 2) (by decide) (by grind) (by grind) (by grind) ?_
        ext k; fin_cases k <;> simp [tetrahedronCorner] <;> grind
      · refine mem_vertexCone_of_coeff (i := 2) (j := 3) (a := (-q 0 + q 1) / 2)
          (b := (-q 0 - q 1) / 2) (by decide) (by grind) (by grind) (by grind) ?_
        ext k; fin_cases k <;> simp [tetrahedronCorner] <;> grind
      · rcases le_total 0 ((q 1 + q 2) / 2) with hx | hx <;>
          rcases le_total 0 ((q 1 - q 2) / 2) with hy | hy
        · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h0
          refine mem_vertexCone_of_coeff (i := 0) (j := 2) (a := (q 1 + q 2) / 2)
            (b := (q 1 - q 2) / 2) (by decide) hx hy (by grind) ?_
          ext k; fin_cases k <;> simp [tetrahedronCorner] <;> grind
        · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h0
          refine mem_vertexCone_of_coeff (i := 0) (j := 3) (a := (q 1 + q 2) / 2)
            (b := (q 2 - q 1) / 2) (by decide) hx (by linarith) (by grind) ?_
          ext k; fin_cases k <;> simp [tetrahedronCorner] <;> grind
        · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h0
          refine mem_vertexCone_of_coeff (i := 1) (j := 2) (a := -((q 1 + q 2) / 2))
            (b := (q 1 - q 2) / 2) (by decide) (by linarith) hy (by grind) ?_
          ext k; fin_cases k <;> simp [tetrahedronCorner] <;> grind
        · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h0
          refine mem_vertexCone_of_coeff (i := 1) (j := 3) (a := -((q 1 + q 2) / 2))
            (b := (q 2 - q 1) / 2) (by decide) (by linarith) (by linarith) (by grind) ?_
          ext k; fin_cases k <;> simp [tetrahedronCorner] <;> grind
  subset_cube q hq := by
    obtain ⟨i, j, a, b, hij, ha, hb, hab, hq'⟩ := exists_coeff_of_mem_vertexCone hq
    exact mem_cube_iff.2 (mem_vertexConeCone_of_coeff hij ha hb hab hq').2

end HandleCalculus.Shadow
