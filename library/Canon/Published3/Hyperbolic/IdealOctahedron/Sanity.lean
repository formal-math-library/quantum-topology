import Canon.Hyperbolic.CanonicalDecomposition.Sanity
import Canon.Lemmas.Hyperbolic.Whitehead.Klein
import Canon.Lemmas.Links2.Hyperbolic.Hull
import Canon.Published3.Hyperbolic.IdealOctahedron
import Canon.Published3.Hyperbolic.RightAngledFamily

/-!
# Tests for the regular ideal octahedron

* The octahedron is the part over a unit square outside four hemispheres. It has eight faces, and
  all its dihedral angles are right. A similarity carries the octahedron of which two copies make up
  the complement of the Borromean rings to it.
* A Möbius transformation carries the vertices to the corners of the regular octahedron inscribed in
  the unit sphere of the Klein model.
* The set of vertices is invariant under the quarter turn about the vertical axis over
  `(1 + i) / 2` and under the rotation of order three `z ↦ 1 / (1 - z)`.
* There are six vertices. They form a cell of the canonical decomposition of the manifold that
  belongs to the congruence subgroup of level `2 + i` of the Picard group.
-/

namespace Published3.Hyperbolic.IdealOctahedronSanity

open scoped OnePoint MatrixGroups
open _root_.Hyperbolic Complex Matrix

/-- The set has six elements. -/
theorem ncard_idealOctahedronVertices : idealOctahedronVertices.ncard = 6 := by
  have h (z w : ℂ) : (z : OnePoint ℂ) = w ↔ z = w := OnePoint.coe_eq_coe
  rw [idealOctahedronVertices]
  repeat rw [Set.ncard_insert_of_notMem]
  · simp
  all_goals simp [h, Complex.ext_iff]

/-- The finite vertices. -/
theorem coe_mem_idealOctahedronVertices_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ idealOctahedronVertices ↔
      z = 0 ∨ z = 1 ∨ z = 1 + I ∨ z = I ∨ z = (1 + I) / 2 := by
  simp only [idealOctahedronVertices, Set.mem_insert_iff, Set.mem_singleton_iff,
    OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, false_or]

/-- The quarter turn `z ↦ i z + 1` about the vertical axis over `(1 + i) / 2` permutes the
vertices. -/
theorem quarterTurn_mem_iff (z : ℂ) :
    ((I * z + 1 : ℂ) : OnePoint ℂ) ∈ idealOctahedronVertices ↔
      (z : OnePoint ℂ) ∈ idealOctahedronVertices := by
  have h1 (w : ℂ) : I * z + 1 = w ↔ z = I * (1 - w) :=
    ⟨fun h => by linear_combination (-I) * h + z * I_mul_I, fun h => by
      rw [h]; linear_combination (1 - w) * I_mul_I⟩
  rw [coe_mem_idealOctahedronVertices_iff, coe_mem_idealOctahedronVertices_iff, h1, h1, h1, h1, h1]
  have e1 : I * (1 - 0) = I := by ring
  have e2 : I * (1 - 1) = 0 := by ring
  have e3 : I * (1 - (1 + I)) = 1 := by linear_combination -I_mul_I
  have e4 : I * (1 - I) = 1 + I := by linear_combination -I_mul_I
  have e5 : I * (1 - (1 + I) / 2) = (1 + I) / 2 := by linear_combination (-1 / 2) * I_mul_I
  rw [e1, e2, e3, e4, e5]
  tauto

/-- The image of a finite point under a Möbius transformation. -/
theorem moebiusAtInfinity_coe {a b c d : ℂ} (h : det !![a, b; c, d] = 1) (z : ℂ) :
    moebiusAtInfinity ⟨!![a, b; c, d], h⟩ (z : OnePoint ℂ) =
      if c * z + d = 0 then ∞ else (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ) :=
  OnePoint.smul_some_eq_ite

/-- The image of `∞` under a Möbius transformation. -/
theorem moebiusAtInfinity_infty {a b c d : ℂ} (h : det !![a, b; c, d] = 1) :
    moebiusAtInfinity ⟨!![a, b; c, d], h⟩ ∞ = if c = 0 then ∞ else ((a / c : ℂ) : OnePoint ℂ) :=
  OnePoint.smul_infty_eq_ite _

/-- The rotation `z ↦ 1 / (1 - z)` of order three, an element of the Picard group, permutes the
vertices. -/
theorem image_rotation :
    moebiusAtInfinity ⟨!![0, 1; -1, 1], by norm_num [det_fin_two]⟩ '' idealOctahedronVertices =
      idealOctahedronVertices := by
  have e1 : (1 : ℂ) / (-1 * (1 + I) + 1) = I := by
    rw [div_eq_iff (by simp)]
    linear_combination I_mul_I
  have e2 : (1 : ℂ) / (-1 * I + 1) = (1 + I) / 2 := by
    rw [div_eq_iff (by simp [Complex.ext_iff])]
    linear_combination (1 / 2) * I_mul_I
  have e3 : (1 : ℂ) / (-1 * ((1 + I) / 2) + 1) = 1 + I := by
    rw [div_eq_iff (by simp [Complex.ext_iff])]
    linear_combination (1 / 2) * I_mul_I
  have n1 : (-1 : ℂ) * (1 + I) + 1 ≠ 0 := by simp
  have n2 : (-1 : ℂ) * I + 1 ≠ 0 := by simp [Complex.ext_iff]
  have n3 : (-1 : ℂ) * ((1 + I) / 2) + 1 ≠ 0 := by simp [Complex.ext_iff]
  rw [idealOctahedronVertices]
  simp only [Set.image_insert_eq, Set.image_singleton, moebiusAtInfinity_infty,
    moebiusAtInfinity_coe, if_neg n1, if_neg n2, if_neg n3, zero_mul, zero_add, e1, e2, e3]
  norm_num
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Up to a Möbius transformation the vertices are the corners of the regular octahedron that is
inscribed in the unit sphere of the Klein model. -/
theorem exists_kleinPoint_image_eq :
    ∃ g : SL(2, ℂ), (fun p => kleinPoint (moebiusAtInfinity g p)) '' idealOctahedronVertices =
      {![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]} := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = 1 - I := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [Complex.ext_iff] at hs
  refine ⟨⟨!![s, -1 / s; 0, 1 / s], by simp [det_fin_two, hs0]⟩, ?_⟩
  have key (z : ℂ) : moebiusAtInfinity ⟨!![s, -1 / s; 0, 1 / s], by simp [det_fin_two, hs0]⟩
      (z : OnePoint ℂ) = (((1 - I) * z - 1 : ℂ) : OnePoint ℂ) := by
    rw [moebiusAtInfinity_coe, if_neg (by simpa using hs0), OnePoint.coe_eq_coe]
    field_simp
    linear_combination z * hs
  rw [idealOctahedronVertices]
  have v1 : (1 - I) * 0 - 1 = -1 := by ring
  have v2 : (1 - I) * 1 - 1 = -I := by ring
  have v3 : (1 - I) * (1 + I) - 1 = 1 := by linear_combination -I_mul_I
  have v4 : (1 - I) * I - 1 = I := by linear_combination -I_mul_I
  have v5 : (1 - I) * ((1 + I) / 2) - 1 = 0 := by linear_combination (-1 / 2) * I_mul_I
  simp only [Set.image_insert_eq, Set.image_singleton, moebiusAtInfinity_infty, key, if_true,
    CanonicalDecompositionSanity.kleinPoint_infty, CanonicalDecompositionSanity.kleinPoint_coe,
    v1, v2, v3, v4, v5]
  norm_num
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The octahedron is a canonical cell of the manifold that belongs to the congruence subgroup of
level `2 + i` of the Picard group. -/
theorem isCanonicalCell :
    picardModel.IsCanonicalCell (fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
      idealOctahedronVertices := by
  convert CanonicalDecompositionSanity.isCanonicalCell_octahedron using 1
  ext p
  simp only [idealOctahedronVertices, Picard.octahedronVertices, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-! ### The octahedron -/

/-- The octahedron in coordinates: the part over the unit square outside four hemispheres of radius
`1 / 2`, with centres at the midpoints of the sides. -/
theorem mem_idealOctahedron_iff (p : UpperHalfSpace) : p ∈ idealOctahedron ↔
    (0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ 0 ≤ p.z.im ∧ p.z.im ≤ 1) ∧
      ∀ c ∈ ({1 / 2, I / 2, 1 + I / 2, 1 / 2 + I} : Set ℂ), 1 / 4 ≤ normSq (p.z - c) + p.t ^ 2 := by
  let V : Set ℂ := {0, 1, 1 + I, I, (1 + I) / 2}
  have hV : Sum.inr '' idealOctahedronVertices =
      insert (Sum.inr ∞) (Published2.Hyperbolic.finitePoint '' (Sum.inr '' V)) := by
    simp [V, idealOctahedronVertices, Set.image_insert_eq, Published2.Hyperbolic.finitePoint]
  have hc : (∀ c ∈ ({1 / 2, I / 2, 1 + I / 2, 1 / 2 + I} : Set ℂ),
      1 / 4 ≤ normSq (p.z - c) + p.t ^ 2) ↔ p.z.re ≤ normSq p.z + p.t ^ 2 ∧
        p.z.im ≤ normSq p.z + p.t ^ 2 ∧ 2 * p.z.re + p.z.im - 1 ≤ normSq p.z + p.t ^ 2 ∧
          p.z.re + 2 * p.z.im - 1 ≤ normSq p.z + p.t ^ 2 := by
    simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, normSq_apply]
    norm_num
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;> constructor <;> intro h <;> linarith
  rw [idealOctahedron, hV, Published2.Hyperbolic.mem_hull_infty_iff, hc]
  constructor
  · rintro ⟨A, hA, h⟩
    let C : Set (ℂ × ℝ) := {q | (0 ≤ q.1.re ∧ q.1.re ≤ 1 ∧ 0 ≤ q.1.im ∧ q.1.im ≤ 1) ∧
      q.1.re ≤ q.2 ∧ q.1.im ≤ q.2 ∧ 2 * q.1.re + q.1.im - 1 ≤ q.2 ∧ q.1.re + 2 * q.1.im - 1 ≤ q.2}
    have hC : (p.z, A) ∈ C := by
      refine convexHull_min ?_ ?_ h
      · rintro _ ⟨_, ⟨v, rfl | rfl | rfl | rfl | rfl, rfl⟩, rfl⟩ <;>
          norm_num [C, Published2.Hyperbolic.lift, normSq_apply]
      · rintro ⟨q, A⟩ ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ ⟨q', A'⟩
          ⟨⟨h1', h2', h3', h4'⟩, h5', h6', h7', h8'⟩ a b ha hb hab
        have key {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ a * x + b * y := by positivity
        have := key (sub_nonneg.2 h2) (sub_nonneg.2 h2')
        have := key (sub_nonneg.2 h4) (sub_nonneg.2 h4')
        have := key (sub_nonneg.2 h5) (sub_nonneg.2 h5')
        have := key (sub_nonneg.2 h6) (sub_nonneg.2 h6')
        have := key (sub_nonneg.2 h7) (sub_nonneg.2 h7')
        have := key (sub_nonneg.2 h8) (sub_nonneg.2 h8')
        have h9 := key h1 h1'
        have h10 := key h3 h3'
        simp only [C, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul, smul_eq_mul]
        refine ⟨⟨h9, ?_, h10, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
    obtain ⟨h1, h2, h3, h4, h5⟩ := hC
    exact ⟨h1, h2.trans hA, h3.trans hA, h4.trans hA, h5.trans hA⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    have key (v : Fin 3 → ℂ) (hv : ∀ i, v i ∈ V) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
        (h : ∑ i, w i = 1) : (∑ i, w i • v i, ∑ i, w i * normSq (v i)) ∈
          convexHull ℝ (Published2.Hyperbolic.lift '' (Sum.inr '' V)) := by
      have := (convex_convexHull ℝ (Published2.Hyperbolic.lift '' (Sum.inr '' V))).sum_mem
        (t := Finset.univ) (fun i _ => hw i) h
        (z := fun i => (v i, normSq (v i)))
        fun i _ => subset_convexHull ℝ _ ⟨_, ⟨_, hv i, rfl⟩, rfl⟩
      convert this using 1
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    have hn : normSq ((1 + I) / 2) = 1 / 2 := by norm_num [normSq_apply]
    have hn' : normSq (1 + I) = 2 := by norm_num [normSq_apply]
    rcases le_total p.z.im p.z.re with h | h <;> rcases le_total (p.z.re + p.z.im) 1 with h' | h'
    · refine ⟨p.z.re, h5, ?_⟩
      convert key ![0, 1, (1 + I) / 2] (by simp [Fin.forall_fin_succ, V])
        ![1 - p.z.re - p.z.im, p.z.re - p.z.im, 2 * p.z.im]
        (by simp only [Fin.forall_fin_succ]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        (by simp [Fin.sum_univ_three]; ring) using 1
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [Fin.sum_univ_three, hn] <;> ring
    · refine ⟨2 * p.z.re + p.z.im - 1, h7, ?_⟩
      convert key ![1, 1 + I, (1 + I) / 2] (by simp [Fin.forall_fin_succ, V])
        ![p.z.re - p.z.im, p.z.re + p.z.im - 1, 2 * (1 - p.z.re)]
        (by simp only [Fin.forall_fin_succ]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        (by simp [Fin.sum_univ_three]; ring) using 1
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [Fin.sum_univ_three, hn, hn'] <;> ring
    · refine ⟨p.z.im, h6, ?_⟩
      convert key ![0, I, (1 + I) / 2] (by simp [Fin.forall_fin_succ, V])
        ![1 - p.z.re - p.z.im, p.z.im - p.z.re, 2 * p.z.re]
        (by simp only [Fin.forall_fin_succ]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        (by simp [Fin.sum_univ_three]; ring) using 1
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [Fin.sum_univ_three, hn] <;> ring
    · refine ⟨p.z.re + 2 * p.z.im - 1, h8, ?_⟩
      convert key ![I, 1 + I, (1 + I) / 2] (by simp [Fin.forall_fin_succ, V])
        ![p.z.im - p.z.re, p.z.re + p.z.im - 1, 2 * (1 - p.z.im)]
        (by simp only [Fin.forall_fin_succ]; simp; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        (by simp [Fin.sum_univ_three]; ring) using 1
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [Fin.sum_univ_three, hn, hn'] <;> ring

/-- The planes of the eight faces: four vertical planes and four hemispheres. -/
noncomputable def faces : Fin 4 ⊕ Fin 4 → OrientedPlane :=
  Sum.elim
    ![⟨0, 1, 0, by simp⟩, ⟨0, I, 0, by simp⟩, ⟨0, -1, 2, by simp⟩, ⟨0, -I, 2, by simp⟩]
    ![⟨2, -1, 0, by simp⟩, ⟨2, -I, 0, by simp⟩, ⟨2, -2 - I, 2, by norm_num [normSq_apply]⟩,
      ⟨2, -1 - 2 * I, 2, by norm_num [normSq_apply]⟩]

/-- The octahedron is bounded by eight planes, and **all its dihedral angles are right**: any two of
the planes are orthogonal or do not meet. -/
theorem idealOctahedron_eq_closedChamber :
    idealOctahedron = OrientedPlane.closedChamber faces ∧ OrientedPlane.IsRightAngled faces := by
  constructor
  · ext p
    have h (v : OrientedPlane) : 0 ≤ v.side p ↔
        0 ≤ v.a * (normSq p.z + p.t ^ 2) + 2 * (v.b.re * p.z.re + v.b.im * p.z.im) + v.d := by
      rw [OrientedPlane.side, le_div_iff₀ (mul_pos two_pos p.t_pos), zero_mul]
      simp
    rw [mem_idealOctahedron_iff]
    simp only [OrientedPlane.closedChamber, Set.mem_ofPred_eq, h, Sum.forall, faces, Sum.elim_inl,
      Sum.elim_inr, Fin.forall_fin_succ, Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq,
      normSq_apply]
    simp
    norm_num
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨⟨.mk ((1 + I) / 2) 1 one_pos, ?_⟩, ?_⟩
    · rintro (i | i) <;> fin_cases i <;> norm_num [faces, OrientedPlane.side, normSq_apply]
    · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        norm_num [faces, OrientedPlane.lorentzProduct]

/-- The octahedron is the image of the one with the vertices `0`, `∞`, `±1` and `±i` under the
similarity `z ↦ (1 + i) (z + 1) / 2`. -/
theorem place_mem_idealOctahedron_iff (p : UpperHalfSpace) :
    Whitehead.place p ∈ idealOctahedron ↔ p ∈ IsBorromeanStructure.idealOctahedron := by
  rw [mem_idealOctahedron_iff, Whitehead.mem_idealOctahedron_iff, Whitehead.place_apply_t_sq,
    Whitehead.place_apply_z]
  simp only [Set.forall_mem_insert, Set.mem_singleton_iff, forall_eq, normSq_apply]
  simp
  norm_num
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩
    rcases abs_cases p.z.re with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rcases abs_cases p.z.im with ⟨h', -⟩ | ⟨h', -⟩ <;>
      rcases abs_cases (p.z.re * p.z.re + p.z.im * p.z.im + p.t ^ 2 - 1)
        with ⟨h'', -⟩ | ⟨h'', -⟩ <;>
      rw [h, h', h''] <;> linarith
  · intro h
    have h1 := le_abs_self p.z.re
    have h2 := neg_abs_le p.z.re
    have h3 := le_abs_self p.z.im
    have h4 := neg_abs_le p.z.im
    have h5 := le_abs_self (p.z.re * p.z.re + p.z.im * p.z.im + p.t ^ 2 - 1)
    have h6 := neg_abs_le (p.z.re * p.z.re + p.z.im * p.z.im + p.t ^ 2 - 1)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith

end Published3.Hyperbolic.IdealOctahedronSanity
