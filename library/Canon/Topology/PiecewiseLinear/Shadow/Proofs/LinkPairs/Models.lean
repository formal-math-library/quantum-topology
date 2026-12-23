/-
The circle, the suspended three points and the edges of the tetrahedron in the 2-sphere.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.GraphStars
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.LinkPairs.Starred
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Cones

/-!
# The three graphs in the sphere

The cones of the three models of a simple polyhedron without boundary cut the boundary of the cube
of `ℝ³` in a circle, a suspension of three points and the edges of a tetrahedron.  Any
piecewise-affine bijection between two of these graphs is between two of a kind, and it extends to
the boundary of the cube.

## Main results

* `HandleCalculus.exists_extension_sphere_two`: the extension.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends SpineModel

namespace HandleCalculus

open Shadow

/-- A polygon cut out by affine inequalities on a level linear along the rays from an inner point
is the cone from that point over its boundary. -/
theorem coneOver_polygon {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Nonempty ι]
    {f : ι → E → ℝ} {h : E → ℝ} {m : E}
    (hf : ∀ (i : ι) (t : ℝ) q, f i (m + t • (q - m)) = f i m + t * (f i q - f i m))
    (hh : ∀ (t : ℝ) q, 0 ≤ t → h (m + t • (q - m)) = t * h q) (hm : ∀ i, 0 < f i m)
    (honly : ∀ q, h q = 0 → (∀ i, f i m ≤ f i q) → q = m) {B : Set E}
    (hB : B = {q | h q = 0 ∧ (∀ i, 0 ≤ f i q) ∧ ∃ i, f i q = 0}) (hne : B.Nonempty) :
    IsRadialBase m B ∧ coneOver m B = {q | h q = 0 ∧ ∀ i, 0 ≤ f i q} := by
  subst hB
  refine ⟨⟨fun ⟨_, _, i, hi⟩ ↦ (hm i).ne' hi, fun b hb b' hb' t ht he ↦ ?_⟩,
    Subset.antisymm ?_ fun q ⟨hq, hq'⟩ ↦ ?_⟩
  · have hb'e : b' = m + t • (b - m) := by rw [← he]; abel
    have h1 : t ≤ 1 := by
      obtain ⟨-, -, i, hi⟩ := hb
      have h2 := hb'.2.1 i
      rw [hb'e, hf, hi] at h2
      by_contra! hlt
      nlinarith [hm i]
    have h2 : 1 ≤ t := by
      obtain ⟨-, -, i, hi⟩ := hb'
      rw [hb'e, hf] at hi
      by_contra! hlt
      nlinarith [hm i, hb.2.1 i]
    rw [hb'e, le_antisymm h1 h2, one_smul, add_sub_cancel]
  · rintro _ ⟨⟨b, t⟩, ⟨⟨hb, hb', -⟩, ht⟩, rfl⟩
    refine ⟨by rw [hh t b ht.1, hb, mul_zero], fun i ↦ ?_⟩
    rw [hf]
    nlinarith [hm i, hb' i, ht.1, ht.2, mul_nonneg ht.1 (hb' i)]
  · rcases eq_or_ne q m with rfl | hqm
    · obtain ⟨b, hb⟩ := hne
      simpa using add_smul_mem_coneOver (v := q) hb (show (0 : ℝ) ∈ Icc 0 1 by simp)
    obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ (f i m - f i q) / f i m
    set t := (f i m - f i q) / f i m with ht
    have ht0 : 0 < t := by
      by_contra! hle
      refine hqm (honly q hq fun j ↦ ?_)
      have := (div_le_iff₀ (hm j)).1 ((hi j).trans hle)
      linarith
    have ht1 : t ≤ 1 := (div_le_one (hm i)).2 (by linarith [hq' i])
    have hb : ∀ j, f j (m + t⁻¹ • (q - m)) = (t * f j m - (f j m - f j q)) / t := fun j ↦ by
      rw [hf]
      field_simp
      ring
    have hmem : m + t⁻¹ • (q - m) ∈ {q | h q = 0 ∧ (∀ i, 0 ≤ f i q) ∧ ∃ i, f i q = 0} := by
      refine ⟨by rw [hh _ q (inv_nonneg.2 ht0.le), hq, mul_zero], fun j ↦ ?_, i, ?_⟩
      · rw [hb]
        exact div_nonneg (by linarith [(div_le_iff₀ (hm j)).1 (hi j)]) ht0.le
      · rw [hb, ht, div_mul_cancel₀ _ (hm i).ne', sub_self, zero_div]
    have := add_smul_mem_coneOver (v := m) hmem (t := t) ⟨ht0.le, ht1⟩
    rwa [add_sub_cancel_left, smul_inv_smul₀ ht0.ne', add_sub_cancel] at this

/-- Two ends and a parameter of a segment, coordinatewise. -/
theorem mem_segment_iff₃ {a b q : Fin 3 → ℝ} : q ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    q 0 = a 0 + t * (b 0 - a 0) ∧ q 1 = a 1 + t * (b 1 - a 1) ∧ q 2 = a 2 + t * (b 2 - a 2) := by
  simp only [segment_eq_image', mem_image, mem_Icc, funext_iff, Fin.forall_fin_succ, and_assoc,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp [eq_comm]

/-- The corners of the square of the circle, the apexes and equator of the suspension of three
points. -/
def squarePoint : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 0], ![-1, 1, 0], ![-1, -1, 0], ![1, -1, 0]]

/-- The sides of the square. -/
def squareSide : Fin 4 → Fin 4 × Fin 4 :=
  ![(0, 1), (1, 2), (2, 3), (3, 0)]

/-- The two apexes, then the three points between them. -/
def thetaPoint : Fin 5 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, -1, -1]]

/-- The segments from the apexes. -/
def thetaSide : Fin 6 → Fin 5 × Fin 5 :=
  ![(1, 2), (2, 0), (1, 3), (3, 0), (1, 4), (4, 0)]

/-- The six edges of the tetrahedron. -/
def tetraSide : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

theorem isEmbeddedGraph_square : IsEmbeddedGraph squarePoint squareSide := by
  refine ⟨fun i j h ↦ ?_, by decide, by decide, fun e e' hne y hy hy' ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (exfalso; simp [squarePoint, funext_iff, Fin.forall_fin_succ] at h; done)
        | (exfalso; simp [squarePoint, funext_iff, Fin.forall_fin_succ] at h; norm_num at h)
  · rw [mem_segment_iff₃] at hy hy'
    obtain ⟨s, hs0, hs1, h0, h1, h2⟩ := hy
    obtain ⟨t, ht0, ht1, k0, k1, k2⟩ := hy'
    simp only [funext_iff, Fin.forall_fin_succ]
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl hne
        | (simp [squarePoint, squareSide] at h0 h1 h2 k0 k1 k2 ⊢; grind)

theorem isEmbeddedGraph_theta : IsEmbeddedGraph thetaPoint thetaSide := by
  refine ⟨fun i j h ↦ ?_, by decide, by decide, fun e e' hne y hy hy' ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (exfalso; simp [thetaPoint, funext_iff, Fin.forall_fin_succ] at h; done)
        | (exfalso; simp [thetaPoint, funext_iff, Fin.forall_fin_succ] at h; norm_num at h)
  · rw [mem_segment_iff₃] at hy hy'
    obtain ⟨s, hs0, hs1, h0, h1, h2⟩ := hy
    obtain ⟨t, ht0, ht1, k0, k1, k2⟩ := hy'
    simp only [funext_iff, Fin.forall_fin_succ]
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl hne
        | (simp [thetaPoint, thetaSide] at h0 h1 h2 k0 k1 k2 ⊢; grind)

theorem isEmbeddedGraph_tetra : IsEmbeddedGraph tetrahedronCorner tetraSide := by
  refine ⟨fun i j h ↦ ?_, by decide, by decide, fun e e' hne y hy hy' ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | (exfalso; simp [tetrahedronCorner, funext_iff, Fin.forall_fin_succ] at h; done)
        | (exfalso; simp [tetrahedronCorner, funext_iff, Fin.forall_fin_succ] at h; norm_num at h)
  · rw [mem_segment_iff₃] at hy hy'
    obtain ⟨s, hs0, hs1, h0, h1, h2⟩ := hy
    obtain ⟨t, ht0, ht1, k0, k1, k2⟩ := hy'
    simp only [funext_iff, Fin.forall_fin_succ]
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl hne
        | (simp [tetrahedronCorner, tetraSide] at h0 h1 h2 k0 k1 k2 ⊢; grind)

/-- An arc made of two segments, through the middle point at time zero. -/
def thetaArc (k : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  t • thetaPoint 0 + (1 - |t|) • thetaPoint ((![2, 3, 4] : Fin 3 → Fin 5) k)

/-- The gauge of the double pyramid over the triangle of the three points. -/
def thetaGauge (q : Fin 3 → ℝ) : ℝ :=
  |q 0| + max (q 1 + q 2) (max (q 2 - 2 * q 1) (q 1 - 2 * q 2))

/-- Two functions vanishing on the two arcs which bound a region. -/
def thetaSum : Fin 3 → Fin 2 → (Fin 3 → ℝ) → ℝ :=
  ![![fun q ↦ q 2 - q 1, fun q ↦ -q 1], ![fun q ↦ q 1 - q 2, fun q ↦ -q 2],
    ![fun q ↦ q 1, fun q ↦ q 2]]

/-- The middles of the regions. -/
def thetaCentre : Fin 3 → Fin 3 → ℝ :=
  ![![0, -1 / 2, 0], ![0, 0, -1 / 2], ![0, 1 / 2, 1 / 2]]

theorem thetaArc_apply (k : Fin 3) (t : ℝ) :
    thetaArc k t = ![![t, 1 - |t|, 0], ![t, 0, 1 - |t|], ![t, |t| - 1, |t| - 1]] k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [thetaArc, thetaPoint]

/-- An arc, by coordinates. -/
theorem mem_thetaArc_iff {k : Fin 3} {q : Fin 3 → ℝ} : q ∈ thetaArc k '' Icc (-1) 1 ↔
    ![q 2 = 0 ∧ 0 ≤ q 1 ∧ |q 0| + q 1 = 1, q 1 = 0 ∧ 0 ≤ q 2 ∧ |q 0| + q 2 = 1,
      q 1 = q 2 ∧ q 1 ≤ 0 ∧ |q 0| - q 1 = 1] k := by
  simp only [mem_image, thetaArc_apply, mem_Icc, ← abs_le]
  fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ] <;> grind

theorem isArcFamily_theta :
    IsArcFamily (⋃ k, thetaArc k '' Icc (-1) 1) (thetaPoint '' {0, 1}) thetaArc := by
  refine ⟨fun k ↦ ?_, fun k t ht ↦ ?_, fun k l hkl t ht hm ↦ ?_, rfl⟩
  · unfold thetaArc
    fun_prop
  · simp only [thetaArc_apply, image_pair, mem_insert_iff, mem_singleton_iff, thetaPoint]
    rw [mem_Icc] at ht
    fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ] <;> grind
  · rw [mem_thetaArc_iff] at hm
    rw [mem_Ioo, ← abs_lt] at ht
    simp only [thetaArc_apply] at hm
    fin_cases k <;> fin_cases l <;> simp at hkl hm <;> grind

theorem segmentGraph_theta :
    segmentGraph thetaPoint thetaSide = ⋃ k, thetaArc k '' Icc (-1) 1 := by
  ext q
  simp only [segmentGraph, mem_iUnion, mem_thetaArc_iff, mem_segment_iff₃]
  constructor
  · rintro ⟨e, t, ht0, ht1, h0, h1, h2⟩
    fin_cases e <;> simp [thetaPoint, thetaSide] at h0 h1 h2 <;>
      simp [Fin.exists_fin_succ] <;> grind
  · rintro ⟨k, hk⟩
    rcases le_total (q 0) 0 with h | h <;> fin_cases k <;> simp at hk
    · refine ⟨0, q 0 + 1, ?_⟩; simp [thetaPoint, thetaSide]; grind
    · refine ⟨2, q 0 + 1, ?_⟩; simp [thetaPoint, thetaSide]; grind
    · refine ⟨4, q 0 + 1, ?_⟩; simp [thetaPoint, thetaSide]; grind
    · refine ⟨1, q 0, ?_⟩; simp [thetaPoint, thetaSide]; grind
    · refine ⟨3, q 0, ?_⟩; simp [thetaPoint, thetaSide]; grind
    · refine ⟨5, q 0, ?_⟩; simp [thetaPoint, thetaSide]; grind

theorem thetaGauge_inter_cone :
    {q | thetaGauge q = 1} ∩ tripleLineCone = ⋃ k, thetaArc k '' Icc (-1) 1 := by
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_thetaArc_iff, thetaGauge,
    tripleLineCone]
  simp [Fin.exists_fin_succ]
  grind

/-- The regions between the three arcs on the double pyramid. -/
theorem isStarred_theta : IsStarred {q | thetaGauge q = 1} (⋃ k, thetaArc k '' Icc (-1) 1)
    thetaCentre fun i ↦ ⋃ k, ⋃ _ : k ≠ i, thetaArc k '' Icc (-1) 1 := by
  classical
  have hB : ∀ i, (⋃ k, ⋃ _ : k ≠ i, thetaArc k '' Icc (-1) 1) =
      {q | |q 0| + thetaSum i 0 q + thetaSum i 1 q - 1 = 0 ∧ (∀ j, 0 ≤ thetaSum i j q) ∧
        ∃ j, thetaSum i j q = 0} := fun i ↦ by
    ext q
    simp only [mem_iUnion, mem_thetaArc_iff, mem_ofPred_eq, exists_prop]
    fin_cases i <;> simp [thetaSum, Fin.exists_fin_succ, Fin.forall_fin_succ] <;> grind
  have hcone : ∀ i, IsRadialBase (thetaCentre i) (⋃ k, ⋃ _ : k ≠ i, thetaArc k '' Icc (-1) 1) ∧
      coneOver (thetaCentre i) (⋃ k, ⋃ _ : k ≠ i, thetaArc k '' Icc (-1) 1) =
        {q | |q 0| + thetaSum i 0 q + thetaSum i 1 q - 1 = 0 ∧ ∀ j, 0 ≤ thetaSum i j q} := fun i ↦ by
    refine coneOver_polygon (f := thetaSum i)
      (h := fun q ↦ |q 0| + thetaSum i 0 q + thetaSum i 1 q - 1) (fun j t q ↦ ?_) (fun t q ht ↦ ?_)
      (fun j ↦ ?_) (fun q hq hle ↦ ?_) (hB i) ?_
    · fin_cases i <;> fin_cases j <;> simp [thetaSum, thetaCentre, Matrix.vecHead, Matrix.vecTail] <;> ring
    · fin_cases i <;> simp [thetaSum, thetaCentre, abs_mul, abs_of_nonneg ht, Matrix.vecHead, Matrix.vecTail] <;> ring
    · fin_cases i <;> fin_cases j <;> simp [thetaSum, thetaCentre] <;> norm_num
    · rw [Fin.forall_fin_two] at hle
      have h0 := abs_nonneg (q 0)
      fin_cases i <;> simp [thetaSum, thetaCentre] at hq hle <;> ext j <;> fin_cases j <;>
        simp [thetaCentre] <;> grind
    · refine ⟨![1, 0, 0], ?_⟩
      simp only [mem_iUnion, mem_thetaArc_iff]
      fin_cases i <;> simp [Fin.exists_fin_succ]
  refine ⟨fun i ↦ ⟨?_, (hcone i).1⟩, ?_, ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · refine GluingSpines.isCompactPolyhedron_iUnion fun k ↦ ?_
    by_cases h : k = i
    · simpa [h] using GluingSpines.isCompactPolyhedron_biUnion_convexHull (E := Fin 3 → ℝ)
        finite_empty
    · simp only [ne_eq, h, not_false_eq_true, iUnion_true]
      rw [show thetaArc k '' Icc (-1) 1 =
        segment ℝ (-thetaPoint 0) (thetaPoint ((![2, 3, 4] : Fin 3 → Fin 5) k)) ∪
          segment ℝ (thetaPoint 0) (thetaPoint ((![2, 3, 4] : Fin 3 → Fin 5) k)) by
        ext q
        simp only [mem_union, mem_thetaArc_iff, mem_segment_iff₃]
        constructor
        · intro hk
          rcases le_total (q 0) 0 with h0 | h0
          · refine .inl ⟨q 0 + 1, ?_⟩
            fin_cases k <;> simp [thetaPoint] at hk ⊢ <;> grind
          · refine .inr ⟨1 - q 0, ?_⟩
            fin_cases k <;> simp [thetaPoint] at hk ⊢ <;> grind
        · rintro (⟨t, ht0, ht1, h0, h1, h2⟩ | ⟨t, ht0, ht1, h0, h1, h2⟩) <;>
            fin_cases k <;> simp [thetaPoint] at h0 h1 h2 ⊢ <;> grind]
      simp only [← convexHull_pair]
      exact GluingSpines.isCompactPolyhedron_union
        (GluingSpines.isCompactPolyhedron_convexHull (toFinite _))
        (GluingSpines.isCompactPolyhedron_convexHull (toFinite _))
  · ext q
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, k, by fin_cases k <;> decide, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  · ext q
    simp only [mem_iUnion, (hcone _).2, mem_ofPred_eq, thetaGauge]
    simp [thetaSum, Fin.exists_fin_succ, Fin.forall_fin_succ]
    grind
  · rw [(hcone i).2, (hcone j).2]
    rintro q ⟨hqi, hqj⟩
    simp only [mem_iUnion, mem_thetaArc_iff]
    fin_cases i <;> fin_cases j <;> simp [thetaSum, Fin.forall_fin_succ] at hij hqi hqj <;>
      simp [Fin.exists_fin_succ] <;> grind
  · rw [(hcone i).2]
    rintro q ⟨hqi, hqG⟩
    refine (hB i).superset ?_
    simp only [mem_iUnion, mem_thetaArc_iff] at hqG
    obtain ⟨k, hk⟩ := hqG
    refine ⟨hqi.1, hqi.2, ?_⟩
    have h2 := hqi.2
    have h1 := hqi.1
    fin_cases i <;> fin_cases k <;> simp [thetaSum, Fin.forall_fin_succ] at hk h2 h1 <;>
      simp [thetaSum, Fin.exists_fin_succ] <;> grind

/-- An edge of the tetrahedron, with unit speed in the middle. -/
def tetraArc (e : Fin 6) (t : ℝ) : Fin 3 → ℝ :=
  ((1 - t) / 2) • tetrahedronCorner (tetraSide e).1 +
    ((1 + t) / 2) • tetrahedronCorner (tetraSide e).2

/-- The faces of the tetrahedron as levels of functions. -/
def tetraFun (i : Fin 4) (q : Fin 3 → ℝ) : ℝ :=
  -∑ l, tetrahedronCorner i l * q l

/-- The gauge of the tetrahedron. -/
def tetraGauge (q : Fin 3 → ℝ) : ℝ :=
  max (max (tetraFun 0 q) (tetraFun 1 q)) (max (tetraFun 2 q) (tetraFun 3 q))

theorem tetraFun_eq (q : Fin 3 → ℝ) :
    tetraFun 0 q = -q 0 - q 1 - q 2 ∧ tetraFun 1 q = -q 0 + q 1 + q 2 ∧
      tetraFun 2 q = q 0 - q 1 + q 2 ∧ tetraFun 3 q = q 0 + q 1 - q 2 := by
  simp [tetraFun, Fin.sum_univ_three, tetrahedronCorner]
  grind

theorem tetraArc_image (e : Fin 6) : tetraArc e '' Icc (-1) 1 =
    segment ℝ (tetrahedronCorner (tetraSide e).1) (tetrahedronCorner (tetraSide e).2) := by
  rw [segment_eq_image]
  ext q
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(1 + t) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [tetraArc]
    rw [show (1 : ℝ) - (1 + t) / 2 = (1 - t) / 2 by ring]
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨2 * t - 1, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [tetraArc]
    congr 2 <;> ring

theorem segmentGraph_tetra :
    segmentGraph tetrahedronCorner tetraSide = ⋃ e, tetraArc e '' Icc (-1) 1 :=
  iUnion_congr fun e ↦ (tetraArc_image e).symm

theorem isArcFamily_tetra : IsArcFamily (segmentGraph tetrahedronCorner tetraSide)
    (range tetrahedronCorner) tetraArc := by
  refine ⟨fun e ↦ ?_, fun e t ht ↦ ?_, fun e e' hne t ht hm ↦ ?_, segmentGraph_tetra⟩
  · unfold tetraArc
    fun_prop
  · simp only [mem_range, Fin.exists_fin_succ]
    rw [mem_Icc] at ht
    fin_cases e <;> simp [tetraArc, tetraSide, tetrahedronCorner, funext_iff,
      Fin.forall_fin_succ] <;> grind
  · rw [tetraArc_image, mem_segment_iff₃] at hm
    obtain ⟨s, hs0, hs1, h0, h1, h2⟩ := hm
    rw [mem_Ioo] at ht
    fin_cases e <;> fin_cases e' <;>
      first
        | exact hne rfl
        | (simp [tetraArc, tetraSide, tetrahedronCorner] at h0 h1 h2; grind)

/-- An edge of the tetrahedron is where both faces at it are highest. -/
theorem mem_tetraEdge_iff {e : Fin 6} {q : Fin 3 → ℝ} : q ∈ tetraArc e '' Icc (-1) 1 ↔
    (∀ i, tetraFun i q ≤ 1) ∧
      ∀ i, i ≠ (tetraSide e).1 → i ≠ (tetraSide e).2 → tetraFun i q = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := tetraFun_eq q
  rw [tetraArc_image, mem_segment_iff₃]
  constructor
  · rintro ⟨t, ht0, ht1, k0, k1, k2⟩
    fin_cases e <;> simp [tetraSide, tetrahedronCorner] at k0 k1 k2 <;>
      simp [tetraSide, Fin.forall_fin_succ, h0, h1, h2, h3] <;> grind
  · rintro ⟨hle, heq⟩
    refine ⟨(1 - tetraFun (tetraSide e).2 q) / 4, ?_⟩
    fin_cases e <;>
      simp [tetraSide, Fin.forall_fin_succ, h0, h1, h2, h3] at hle heq <;>
      simp [tetraSide, tetrahedronCorner, h1, h2, h3] <;> grind

/-- The level one of the gauge, by the four functions. -/
theorem tetraGauge_eq_one_iff {q : Fin 3 → ℝ} :
    tetraGauge q = 1 ↔ (∀ i, tetraFun i q ≤ 1) ∧ ∃ i, tetraFun i q = 1 := by
  simp only [tetraGauge, Fin.forall_fin_succ, Fin.exists_fin_succ]
  simp
  grind

/-- Any two faces meet in an edge and avoid its ends' opposite faces. -/
theorem exists_tetraSide : ∀ i j : Fin 4, i ≠ j → ∃ e, (i ≠ (tetraSide e).1 ∧ i ≠ (tetraSide e).2) ∧
    ∀ k, k ≠ (tetraSide e).1 → k ≠ (tetraSide e).2 → k = i ∨ k = j := by
  decide

theorem tetraGauge_inter_cone :
    {q | tetraGauge q = 1} ∩ vertexConeCone = segmentGraph tetrahedronCorner tetraSide := by
  ext q
  simp only [segmentGraph_tetra, mem_iUnion, mem_inter_iff, mem_ofPred_eq, tetraGauge_eq_one_iff]
  constructor
  · rintro ⟨⟨hle, k, hk⟩, hC⟩
    obtain ⟨h0, h1, h2, h3⟩ := tetraFun_eq q
    simp only [mem_tetraEdge_iff]
    have hl0 := hle 0; have hl1 := hle 1; have hl2 := hle 2; have hl3 := hle 3
    rw [h0] at hl0; rw [h1] at hl1; rw [h2] at hl2; rw [h3] at hl3
    have hk' : -q 0 - q 1 - q 2 = 1 ∨ -q 0 + q 1 + q 2 = 1 ∨ q 0 - q 1 + q 2 = 1 ∨
        q 0 + q 1 - q 2 = 1 := by
      fin_cases k <;> simp at hk <;> grind
    suffices h : ∃ i j, i ≠ j ∧ tetraFun i q = 1 ∧ tetraFun j q = 1 by
      obtain ⟨i, j, hij, hi, hj⟩ := h
      obtain ⟨e, -, he⟩ := exists_tetraSide i j hij
      exact ⟨e, hle, fun l ha hb ↦ (he l ha hb).elim (fun h ↦ h ▸ hi) fun h ↦ h ▸ hj⟩
    rcases hC with ⟨h12, h⟩ | ⟨h12, h⟩ | h
    · rw [abs_le] at h
      exact ⟨2, 3, by decide, by grind, by grind⟩
    · rw [le_neg, abs_le] at h
      exact ⟨0, 1, by decide, by grind, by grind⟩
    · rcases le_total 0 ((q 1 + q 2) / 2) with hx | hx <;>
        rcases le_total 0 ((q 1 - q 2) / 2) with hy | hy
      · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
        exact ⟨1, 3, by decide, by grind, by grind⟩
      · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h
        exact ⟨1, 2, by decide, by grind, by grind⟩
      · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h
        exact ⟨0, 3, by decide, by grind, by grind⟩
      · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
        exact ⟨0, 2, by decide, by grind, by grind⟩
  · rintro ⟨e, he⟩
    obtain ⟨hle, heq⟩ := mem_tetraEdge_iff.1 he
    refine ⟨⟨hle, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ : ∃ i, i ≠ (tetraSide e).1 ∧ i ≠ (tetraSide e).2 := by fin_cases e <;> decide
      exact ⟨i, heq i hi.1 hi.2⟩
    · rw [tetraArc_image, segment_eq_image] at he
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := he
      exact (mem_vertexConeCone_of_coeff (isEmbeddedGraph_tetra.2.1 e) (sub_nonneg.2 ht1) ht0
        (by linarith) rfl).1

/-- The boundary of a face of the tetrahedron. -/
def tetraRim (i : Fin 4) : Set (Fin 3 → ℝ) :=
  ⋃ e, ⋃ _ : i ≠ (tetraSide e).1 ∧ i ≠ (tetraSide e).2, tetraArc e '' Icc (-1) 1

theorem mem_tetraRim_iff {i : Fin 4} {q : Fin 3 → ℝ} : q ∈ tetraRim i ↔ tetraFun i q - 1 = 0 ∧
    (∀ j : {j // j ≠ i}, 0 ≤ 1 - tetraFun j q) ∧ ∃ j : {j // j ≠ i}, 1 - tetraFun j q = 0 := by
  simp only [tetraRim, mem_iUnion, mem_tetraEdge_iff, exists_prop]
  constructor
  · rintro ⟨e, ⟨hi₁, hi₂⟩, hle, heq⟩
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i ∧ j ≠ (tetraSide e).1 ∧ j ≠ (tetraSide e).2 := by
      revert i; fin_cases e <;> decide
    exact ⟨sub_eq_zero.2 (heq i hi₁ hi₂), fun j ↦ sub_nonneg.2 (hle j), ⟨j, hj.1⟩,
      sub_eq_zero.2 (heq j hj.2.1 hj.2.2).symm⟩
  · rintro ⟨hi, hle, ⟨j, hji⟩, hj⟩
    obtain ⟨e, he, hk⟩ := exists_tetraSide i j (Ne.symm hji)
    refine ⟨e, he, fun l ↦ ?_, fun l ha hb ↦ ?_⟩
    · rcases eq_or_ne l i with rfl | hl
      · exact (sub_eq_zero.1 hi).le
      · exact sub_nonneg.1 (hle ⟨l, hl⟩)
    · rcases hk l ha hb with rfl | rfl
      exacts [sub_eq_zero.1 hi, (sub_eq_zero.1 hj).symm]

/-- A face of the tetrahedron is the cone from its middle over its boundary. -/
theorem coneOver_tetraRim (i : Fin 4) :
    IsRadialBase ((-1 / 3 : ℝ) • tetrahedronCorner i) (tetraRim i) ∧
      coneOver ((-1 / 3 : ℝ) • tetrahedronCorner i) (tetraRim i) =
        {q | tetraFun i q - 1 = 0 ∧ ∀ j : {j // j ≠ i}, 0 ≤ 1 - tetraFun j q} := by
  have : Nonempty {j // j ≠ i} := ⟨⟨i + 1, by fin_cases i <;> decide⟩⟩
  refine coneOver_polygon (f := fun (j : {j // j ≠ i}) q ↦ 1 - tetraFun j q)
    (h := fun q ↦ tetraFun i q - 1) (fun j t q ↦ ?_) (fun t q ht ↦ ?_) (fun j ↦ ?_)
    (fun q hq hle ↦ ?_) (Set.ext fun q ↦ mem_tetraRim_iff) ?_
  · simp [tetraFun, Fin.sum_univ_three]
    ring
  · fin_cases i <;>
      simp [tetraFun, Fin.sum_univ_three, tetrahedronCorner, Matrix.vecHead, Matrix.vecTail] <;>
      ring
  · obtain ⟨j, hj⟩ := j
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hj
        | (simp [tetraFun, Fin.sum_univ_three, tetrahedronCorner]; done)
        | (simp [tetraFun, Fin.sum_univ_three, tetrahedronCorner]; norm_num)
  · simp only [Subtype.forall] at hle
    fin_cases i <;>
      simp [Fin.forall_fin_succ, tetraFun, Fin.sum_univ_three, tetrahedronCorner] at hq hle <;>
      ext j <;> fin_cases j <;> simp [tetrahedronCorner] <;> grind
  · obtain ⟨j, hj⟩ : ∃ j, i ≠ (tetraSide j).1 ∧ i ≠ (tetraSide j).2 := by
      fin_cases i <;> decide
    exact ⟨tetraArc j 0, mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ (by simp)⟩⟩

/-- The faces of the tetrahedron. -/
theorem isStarred_tetra : IsStarred {q | tetraGauge q = 1}
    (segmentGraph tetrahedronCorner tetraSide) (fun i ↦ (-1 / 3 : ℝ) • tetrahedronCorner i)
    tetraRim := by
  refine ⟨fun i ↦ ⟨?_, (coneOver_tetraRim i).1⟩, ?_, ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · refine GluingSpines.isCompactPolyhedron_iUnion fun e ↦ ?_
    by_cases h : i ≠ (tetraSide e).1 ∧ i ≠ (tetraSide e).2
    · simp only [ne_eq, h.1, h.2, not_false_eq_true, and_self, iUnion_true]
      rw [tetraArc_image, ← convexHull_pair]
      exact GluingSpines.isCompactPolyhedron_convexHull (toFinite _)
    · simpa [h] using GluingSpines.isCompactPolyhedron_biUnion_convexHull (E := Fin 3 → ℝ)
        finite_empty
  · ext q
    simp only [tetraRim, segmentGraph_tetra, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨i, hi⟩ : ∃ i, i ≠ (tetraSide e).1 ∧ i ≠ (tetraSide e).2 := by fin_cases e <;> decide
      exact ⟨i, e, hi, he⟩
    · exact fun ⟨_, e, _, he⟩ ↦ ⟨e, he⟩
  · ext q
    simp only [mem_iUnion, (coneOver_tetraRim _).2, mem_ofPred_eq, tetraGauge_eq_one_iff,
      Subtype.forall]
    constructor
    · rintro ⟨hle, i, hi⟩
      exact ⟨i, sub_eq_zero.2 hi, fun j _ ↦ sub_nonneg.2 (hle j)⟩
    · rintro ⟨i, hi, hle⟩
      refine ⟨fun j ↦ ?_, i, sub_eq_zero.1 hi⟩
      rcases eq_or_ne j i with rfl | h
      exacts [(sub_eq_zero.1 hi).le, sub_nonneg.1 (hle j h)]
  · rw [(coneOver_tetraRim i).2, (coneOver_tetraRim j).2, segmentGraph_tetra]
    rintro q ⟨⟨hi, hle⟩, hj, hle'⟩
    obtain ⟨e, he, hk⟩ := exists_tetraSide i j hij
    refine mem_iUnion.2 ⟨e, mem_tetraEdge_iff.2 ⟨fun l ↦ ?_, fun l ha hb ↦ ?_⟩⟩
    · rcases eq_or_ne l i with rfl | hl
      exacts [(sub_eq_zero.1 hi).le, sub_nonneg.1 (hle ⟨l, hl⟩)]
    · rcases hk l ha hb with rfl | rfl
      exacts [sub_eq_zero.1 hi, sub_eq_zero.1 hj]
  · rw [(coneOver_tetraRim i).2, segmentGraph_tetra]
    rintro q ⟨hqi, hqG⟩
    refine mem_tetraRim_iff.2 ⟨hqi.1, hqi.2, ?_⟩
    obtain ⟨e, he⟩ := (mem_iUnion.1 hqG).imp fun e he ↦ mem_tetraEdge_iff.1 he
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a ≠ b ∧ (a ≠ (tetraSide e).1 ∧ a ≠ (tetraSide e).2) ∧
        b ≠ (tetraSide e).1 ∧ b ≠ (tetraSide e).2 := by
      fin_cases e <;> decide
    rcases eq_or_ne a i with rfl | hai
    · exact ⟨⟨b, hab.symm⟩, sub_eq_zero.2 (he.2 b hb.1 hb.2).symm⟩
    · exact ⟨⟨a, hai⟩, sub_eq_zero.2 (he.2 a ha.1 ha.2).symm⟩

end HandleCalculus
