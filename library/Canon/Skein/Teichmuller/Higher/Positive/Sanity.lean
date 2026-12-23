import Canon.Lemmas.AlgebraicGroup.SLTwoPositive
import Canon.Skein.Teichmuller.Higher.Positive
import Mathlib.Tactic

/-!
# Tests for positive maps to affine flags

The group is `SL₂` over `ℝ` as a split group with its upper triangular pinning and the lower
unitriangular opposite subgroup.  Its real points are the matrices of `SL(2, ℝ)`, an affine flag
is the first column of a matrix, and positivity is the positivity of determinants of columns.
-/

noncomputable section

namespace HigherTeichmuller.PositiveSanity

open Matrix HopfAlgebra HopfAlgebra.SplitReductiveGroup HopfAlgebra.SLTwo RootPairing
open scoped LinearAlgebra.Projectivization MatrixGroups

/-! ### Affine flags -/

/-- `U⁺(ℝ)` of `SL₂` is the group of the matrices `(1 t; 0 1)`. -/
theorem mem_upperUnipotent_iff (P : Points ℝ RealCoord ℝ) :
    P ∈ upperUnipotent pinning ↔ ∃ t, P = pt (unitri t) :=
  mem_closure_positiveRoot_iff P

/-- The affine flag of a matrix. -/
def flag (a : SL(2, ℝ)) : AffineFlag pinning := QuotientGroup.mk (pt a)

theorem smul_flag (g a : SL(2, ℝ)) : pt g • flag a = flag (g * a) := by
  rw [flag, flag, map_mul]
  rfl

/-- For `SL₂` an affine flag is a nonzero vector: the first column. -/
theorem flag_eq_flag_iff (a b : SL(2, ℝ)) : flag a = flag b ↔ firstCol a = firstCol b := by
  rw [flag, flag, QuotientGroup.eq, mem_upperUnipotent_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain rfl : b = a * unitri t := pt_injective (by
      rw [map_mul, ← ht, mul_inv_cancel_left])
    funext i
    simp [firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have ha := a.2
    have hb := b.2
    rw [det_fin_two] at ha hb
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [firstCol] at h0 h1
    refine ⟨a 1 1 * b 0 1 - a 0 1 * b 1 1, ?_⟩
    rw [inv_mul_eq_iff_eq_mul, ← map_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> 
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    · rw [← h0, ← h1] at hb
      try rw [← h0]
      linear_combination (-b 0 1) * ha + (a 0 1 : ℝ) * hb
    · rw [← h0, ← h1] at hb
      try rw [← h1]
      linear_combination (-b 1 1) * ha + (a 1 1 : ℝ) * hb

theorem flag_surjective : Function.Surjective flag := fun A => by
  obtain ⟨P, rfl⟩ := QuotientGroup.mk_surjective A
  obtain ⟨a, rfl⟩ := pt_surjective P
  exact ⟨a, rfl⟩

/-! ### The lift of the longest element -/

/-- Every family of chords of a polygon no two of which cross lies in a triangulation. -/
theorem exists_isPolygonTriangulation_superset {k : ℕ} (S : Set (Fin k × Fin k))
    (h : ∀ c ∈ S, c.1 < c.2 ∧ ∀ d ∈ S, ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2)) :
    ∃ T, IsPolygonTriangulation T ∧ S ⊆ T := by
  obtain ⟨T, hST, hT⟩ := Finite.exists_le_maximal
    (p := fun T : Set (Fin k × Fin k) =>
      ∀ c ∈ T, c.1 < c.2 ∧ ∀ d ∈ T, ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2)) h
  exact ⟨T, hT, hST⟩

/-- A square has two triangulations: the four sides with one of its two diagonals. -/
theorem isPolygonTriangulation_four_iff (T : Set (Fin 4 × Fin 4)) :
    IsPolygonTriangulation T ↔ T = {(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)} ∨
      T = {(0, 1), (1, 2), (2, 3), (0, 3), (1, 3)} := by
  have hA : ∀ c ∈ ({(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)} : Finset (Fin 4 × Fin 4)),
      c.1 < c.2 ∧ ∀ d ∈ ({(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)} : Finset (Fin 4 × Fin 4)),
        ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) := by decide
  have hB : ∀ c ∈ ({(0, 1), (1, 2), (2, 3), (0, 3), (1, 3)} : Finset (Fin 4 × Fin 4)),
      c.1 < c.2 ∧ ∀ d ∈ ({(0, 1), (1, 2), (2, 3), (0, 3), (1, 3)} : Finset (Fin 4 × Fin 4)),
        ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  have up : ∀ c : Fin 4 × Fin 4, c.1 < c.2 →
      c = (0, 1) ∨ c = (1, 2) ∨ c = (2, 3) ∨ c = (0, 3) ∨ c = (0, 2) ∨ c = (1, 3) := by decide
  have cross : ∀ U : Set (Fin 4 × Fin 4),
      (∀ c ∈ U, c.1 < c.2 ∧ ∀ d ∈ U, ¬(c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2)) →
      U ⊆ {(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)} ∨
        U ⊆ {(0, 1), (1, 2), (2, 3), (0, 3), (1, 3)} := by
    intro U hU
    by_cases h : ((0, 2) : Fin 4 × Fin 4) ∈ U
    · refine Or.inl fun c hc => ?_
      rcases up c (hU c hc).1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd (by decide) ((hU _ h).2 _ hc) | simp
    · refine Or.inr fun c hc => ?_
      rcases up c (hU c hc).1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hc h | simp
  constructor
  · intro hT
    rcases cross T hT.1 with h | h
    · exact Or.inl (h.antisymm (hT.2 (by simpa using hA) h))
    · exact Or.inr (h.antisymm (hT.2 (by simpa using hB) h))
  · rintro (rfl | rfl)
    · refine ⟨by simpa using hA, fun U hU hAU => ?_⟩
      rcases cross U hU with h | h
      · exact h
      · exact absurd (h (hAU (by simp : ((0, 2) : Fin 4 × Fin 4) ∈ _))) (by simp)
    · refine ⟨by simpa using hB, fun U hU hBU => ?_⟩
      rcases cross U hU with h | h
      · exact absurd (h (hBU (by simp : ((1, 3) : Fin 4 × Fin 4) ∈ _))) (by simp)
      · exact h

/-- `w̄₀ = y(1) x(-1) y(1) = (0 -1; 1 0)`. -/
theorem weylWordLift_simple : weylWordLift pinning opposite [simple] = pt weyl := by
  show (_ * _ * _) * 1 = _
  rw [mul_one]
  show rootPoint (lowerAlg ℝ) (1 : ℝ) * rootPoint (upperAlg ℝ) (-1 : ℝ) *
    rootPoint (lowerAlg ℝ) (1 : ℝ) = _
  rw [rootPoint_lower, rootPoint_upper, ← map_mul, ← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The twist `s_G` of `SL₂` is `-1`. -/
theorem weylWordLift_sq : weylWordLift pinning opposite [simple] ^ 2 = pt (-1) := by
  rw [weylWordLift_simple, ← map_pow]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- `w̄₀²` is the element `s_G` of the Tits lift. -/
theorem isSG_weylWordLift_sq :
    pinning.IsSG opposite (weylWordLift pinning opposite [simple] ^ 2) := by
  refine ⟨isOpposite, ⟨[simple], (isReducedWord_iff _).2 rfl⟩, fun w hw => ?_⟩
  obtain rfl := (isReducedWord_iff w).1 hw
  rw [weylWordLift_sq]
  show _ = ((rootPoint (upperAlg ℝ) (1 : ℝ) * rootPoint (lowerAlg ℝ) (-1 : ℝ) *
    rootPoint (upperAlg ℝ) (1 : ℝ)) * 1) ^ 2
  rw [mul_one, rootPoint_lower, rootPoint_upper, ← map_mul, ← map_mul, ← map_pow]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Positive pairs, triples and configurations -/

/-- The matrix that carries the standard pair to `(v, w)` up to the positive torus. -/
def frame (a b : SL(2, ℝ)) (hD : det2 (firstCol a) (firstCol b) ≠ 0) : SL(2, ℝ) :=
  ⟨!![-(b 0 0) / det2 (firstCol a) (firstCol b), a 0 0;
      -(b 1 0) / det2 (firstCol a) (firstCol b), a 1 0], by
    rw [det_fin_two_of]; field_simp; simp only [det2, firstCol]; ring⟩

@[simp] theorem coe_frame (a b : SL(2, ℝ)) (hD : det2 (firstCol a) (firstCol b) ≠ 0) :
    (frame a b hD : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-(b 0 0) / det2 (firstCol a) (firstCol b), a 0 0;
        -(b 1 0) / det2 (firstCol a) (firstCol b), a 1 0] := rfl

/-- A pair of affine flags of `SL₂` is positive iff the determinant of its vectors is. -/
theorem isPositiveAffinePair_iff (a b : SL(2, ℝ)) :
    IsPositiveAffinePair pinning (pt weyl) (flag a) (flag b) ↔
      0 < det2 (firstCol a) (firstCol b) := by
  constructor
  · rintro ⟨g, h, hh, ea, eb⟩
    obtain ⟨g, rfl⟩ := pt_surjective g
    obtain ⟨x, hx, rfl⟩ := (mem_positiveTorus_iff _).mp hh
    rw [← map_mul, ← map_mul] at eb
    rw [← flag, smul_flag, flag_eq_flag_iff] at ea eb
    have hg := g.2
    rw [det_fin_two] at hg
    have e : det2 (firstCol (g * weyl)) (firstCol (g * (d2 x hx.ne' * weyl * weyl))) =
        x * ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * g 1 1 - g 0 1 * g 1 0) := by
      simp [det2, firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [ea, eb, e, hg, mul_one]
    exact hx
  · intro hD
    have hD' := hD.ne'
    refine ⟨pt (frame a b hD'), pt (d2 _ hD'),
      (mem_positiveTorus_iff _).mpr ⟨_, hD, rfl⟩, ?_, ?_⟩
    · rw [← flag, smul_flag, flag_eq_flag_iff]
      funext i
      fin_cases i <;> simp [firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
    · rw [← map_mul, ← map_mul, ← flag, smul_flag, flag_eq_flag_iff]
      funext i
      fin_cases i <;> simp [firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> field_simp

/-- A triple of affine flags of `SL₂` is positive iff its three determinants are: the parameters
are `h₂ = D₁₂`, `h₃ = D₂₃` and `u = D₂₃ D₁₃ / D₁₂`. -/
theorem isPositiveAffineTriple_iff (a b c : SL(2, ℝ)) :
    IsPositiveAffineTriple pinning (pt weyl) (flag a) (flag b) (flag c) ↔
      0 < det2 (firstCol a) (firstCol b) ∧ 0 < det2 (firstCol b) (firstCol c) ∧
        0 < det2 (firstCol a) (firstCol c) := by
  constructor
  · rintro ⟨g, h₂, hh₂, h₃, hh₃, u, hu, ea, eb, ec⟩
    obtain ⟨g, rfl⟩ := pt_surjective g
    obtain ⟨x, hx, rfl⟩ := (mem_positiveTorus_iff _).mp hh₂
    obtain ⟨z, hz, rfl⟩ := (mem_positiveTorus_iff _).mp hh₃
    obtain ⟨t, ht, rfl⟩ := (mem_positiveUnipotent_iff _).mp hu
    simp only [← map_mul, ← map_inv] at eb ec
    rw [← flag, smul_flag, flag_eq_flag_iff] at ea eb ec
    have hg := g.2
    rw [det_fin_two] at hg
    have hxz : 0 < x * t / z := div_pos (mul_pos hx ht) hz
    rw [ea, eb, ec]
    refine ⟨?_, ?_, ?_⟩
    · convert hx using 1
      simp [det2, firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination x * hg
    · convert hz using 1
      simp [det2, firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      linear_combination z ^ 2 * hg
    · convert hxz using 1
      simp [det2, firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      linear_combination x ^ 2 * t * hg
  · rintro ⟨h1, h2, h3⟩
    have h1' := h1.ne'
    have h2' := h2.ne'
    refine ⟨pt (frame a b h1'), pt (d2 _ h1'),
      (mem_positiveTorus_iff _).mpr ⟨_, h1, rfl⟩, pt (d2 _ h2'),
      (mem_positiveTorus_iff _).mpr ⟨_, h2, rfl⟩,
      pt (unitri (det2 (firstCol b) (firstCol c) * det2 (firstCol a) (firstCol c) /
        det2 (firstCol a) (firstCol b))),
      (mem_positiveUnipotent_iff _).mpr ⟨_, div_pos (mul_pos h2 h3) h1, rfl⟩, ?_, ?_, ?_⟩
    · rw [← flag, smul_flag, flag_eq_flag_iff]
      funext i
      fin_cases i <;> simp [firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
    · rw [← map_mul, ← map_mul, ← flag, smul_flag, flag_eq_flag_iff]
      funext i
      fin_cases i <;> simp [firstCol, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> field_simp
    · simp only [← map_mul, ← map_inv]
      rw [← flag, smul_flag, flag_eq_flag_iff]
      funext i
      fin_cases i <;> simp [firstCol, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two] <;> field_simp <;> simp only [det2, firstCol] <;> ring

section General

variable {H : Type} [CommRing H] [HopfAlgebra ℝ H] {ι X Y : Type} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] {G : SplitReductiveGroup ℝ H ι X Y}
  [G.rootDatum.IsReduced] {p : G.Pinning} {y : p.base.support → (H →ₐ[ℝ] Polynomial ℝ)}

/-- Positivity in the charts of all triangulations is positivity of every pair and every triple
taken in the order of the polygon, each being an edge or a triangle of some triangulation. -/
theorem isPositiveAffineConfiguration_iff_pair_triple {k : ℕ} (A : Fin k → AffineFlag p) :
    IsPositiveAffineConfiguration p y A ↔
      ∀ w : List p.base.support, p.base.IsReducedWordOfLongest (w.map Subtype.val) →
        (∀ i j, i < j → IsPositiveAffinePair p (weylWordLift p y w) (A i) (A j)) ∧
          ∀ i j l, i < j → j < l →
            IsPositiveAffineTriple p (weylWordLift p y w) (A i) (A j) (A l) := by
  refine ⟨fun h w hw => ⟨fun i j hij => ?_, fun i j l hij hjl => ?_⟩, fun h w hw T hT =>
    ⟨fun i j hc => (h w hw).1 i j (hT.1 _ hc).1,
      fun i j l hij hjl _ => (h w hw).2 i j l (hT.1 _ hij).1 (hT.1 _ hjl).1⟩⟩
  · obtain ⟨T, hT, hS⟩ := exists_isPolygonTriangulation_superset {(i, j)} (by
      intro c hc
      obtain rfl := Set.mem_singleton_iff.mp hc
      refine ⟨hij, fun d hd hx => ?_⟩
      obtain rfl := Set.mem_singleton_iff.mp hd
      exact lt_irrefl _ hx.1)
    exact (h w hw T hT).1 i j (hS rfl)
  · obtain ⟨T, hT, hS⟩ := exists_isPolygonTriangulation_superset {(i, j), (j, l), (i, l)} (by
      intro c hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
      refine ⟨?_, fun d hd hx => ?_⟩
      · rcases hc with rfl | rfl | rfl
        exacts [hij, hjl, hij.trans hjl]
      · rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> dsimp at hx <;> omega)
    exact (h w hw T hT).2 i j l (hS (by simp)) (hS (by simp)) (hS (by simp))

end General

/-- A configuration of affine flags of `SL₂` is positive iff `det (vᵢ, vⱼ) > 0` for all `i < j`. -/
theorem isPositiveAffineConfiguration_iff {k : ℕ} (a : Fin k → SL(2, ℝ)) :
    IsPositiveAffineConfiguration pinning opposite (fun i => flag (a i)) ↔
      ∀ i j, i < j → 0 < det2 (firstCol (a i)) (firstCol (a j)) := by
  rw [isPositiveAffineConfiguration_iff_pair_triple]
  constructor
  · intro h i j hij
    have hp := (h [simple] ((isReducedWord_iff _).2 rfl)).1 i j hij
    rw [weylWordLift_simple] at hp
    exact (isPositiveAffinePair_iff _ _).mp hp
  · intro h w hw
    obtain rfl := (isReducedWord_iff w).1 hw
    rw [weylWordLift_simple]
    exact ⟨fun i j hij => (isPositiveAffinePair_iff _ _).mpr (h i j hij), fun i j l hij hjl =>
      (isPositiveAffineTriple_iff _ _ _).mpr ⟨h i j hij, h j l hjl, h i l (hij.trans hjl)⟩⟩

/-- Positivity of a quadrilateral can be read off one triangulation: if the triangles
`(1, 2, 3)` and `(1, 3, 4)` are positive, so is the configuration, hence so are `(1, 2, 4)` and
`(2, 3, 4)`. -/
theorem isPositiveAffineConfiguration_four (a b c d : SL(2, ℝ))
    (h₁ : IsPositiveAffineTriple pinning (pt weyl) (flag a) (flag b) (flag c))
    (h₂ : IsPositiveAffineTriple pinning (pt weyl) (flag a) (flag c) (flag d)) :
    IsPositiveAffineConfiguration pinning opposite (fun i => flag (![a, b, c, d] i)) := by
  obtain ⟨hab, hbc, hac⟩ := (isPositiveAffineTriple_iff _ _ _).mp h₁
  obtain ⟨-, hcd, had⟩ := (isPositiveAffineTriple_iff _ _ _).mp h₂
  have hbd : 0 < det2 (firstCol b) (firstCol d) := by
    have e : det2 (firstCol a) (firstCol c) * det2 (firstCol b) (firstCol d) =
        det2 (firstCol a) (firstCol b) * det2 (firstCol c) (firstCol d) +
          det2 (firstCol a) (firstCol d) * det2 (firstCol b) (firstCol c) := by
      simp only [det2]; ring
    exact (pos_iff_pos_of_mul_pos (e ▸ add_pos (mul_pos hab hcd) (mul_pos had hbc))).mp hac
  refine (isPositiveAffineConfiguration_iff _).mpr fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

/-- Positivity of configurations of `SL₂` is invariant under the twisted cyclic shift, which
moves the first flag to the end and multiplies it by `s_G = -1`. -/
theorem isPositiveAffineConfiguration_shift {k : ℕ} (a : Fin (k + 1) → SL(2, ℝ))
    (h : IsPositiveAffineConfiguration pinning opposite (fun i => flag (a i))) :
    IsPositiveAffineConfiguration pinning opposite
      (fun i => flag ((Fin.snoc (fun j : Fin k => a j.succ) (-1 * a 0) :
        Fin (k + 1) → SL(2, ℝ)) i)) := by
  rw [isPositiveAffineConfiguration_iff] at h ⊢
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact absurd hij (not_lt.mpr (Fin.le_last j))
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have h0 := h 0 i.succ (Fin.succ_pos i)
      have hneg : firstCol (-1 * a 0) = -firstCol (a 0) := by
        funext l; simp [firstCol]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hneg]
      simp only [det2, Pi.neg_apply] at h0 ⊢
      linarith
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact h i.succ j.succ (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp hij))

/-- Positivity of pairs is not symmetric: reversing a positive pair is not positive. -/
theorem not_isPositiveAffinePair_swap (A B : AffineFlag pinning)
    (h : IsPositiveAffinePair pinning (pt weyl) A B) :
    ¬ IsPositiveAffinePair pinning (pt weyl) B A := by
  obtain ⟨a, rfl⟩ := flag_surjective A
  obtain ⟨b, rfl⟩ := flag_surjective B
  intro h'
  have e1 := (isPositiveAffinePair_iff a b).mp h
  have e2 := (isPositiveAffinePair_iff b a).mp h'
  simp only [det2] at e1 e2
  linarith

/-- `|v₀| + |v₁|`. -/
def normQ (v : Fin 2 → ℚ) : ℚ := |v 0| + |v 1|

theorem normQ_pos {v : Fin 2 → ℚ} (hv : v ≠ 0) : 0 < normQ v := by
  rcases (abs_nonneg (v 0)).lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg h (abs_nonneg _)
  rcases (abs_nonneg (v 1)).lt_or_eq with h' | h'
  · exact add_pos_of_nonneg_of_pos (abs_nonneg _) h'
  refine absurd (funext fun i => ?_) hv
  fin_cases i
  · exact abs_eq_zero.mp h.symm
  · exact abs_eq_zero.mp h'.symm

/-- The ℓ¹-unit vector of `v`. -/
def unitVec (v : Fin 2 → ℚ) : Fin 2 → ℚ := (normQ v)⁻¹ • v

theorem unitVec_pos_smul {c : ℚ} (hc : 0 < c) (v : Fin 2 → ℚ) : unitVec (c • v) = unitVec v := by
  have hN : normQ (c • v) = c * normQ v := by
    simp only [normQ, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]; ring
  simp only [unitVec]
  rw [hN, smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem unitVec_neg (v : Fin 2 → ℚ) : unitVec (-v) = -unitVec v := by
  have hN : normQ (-v) = normQ v := by simp [normQ]
  simp only [unitVec, hN, smul_neg]

/-- The ℓ¹-unit vector of a ray, in `ℝ²`. -/
def rayVec (r : RationalRay) : Fin 2 → ℝ := fun i => (unitVec r.someVector i : ℝ)

theorem rayVec_neg (r : RationalRay) : rayVec (-r) = -rayVec r := by
  have h1 : rayOfNeZero ℚ _ (-r).someVector_ne_zero =
      rayOfNeZero ℚ (-r.someVector) (neg_ne_zero.mpr r.someVector_ne_zero) := by
    rw [Module.Ray.someVector_ray, ← neg_rayOfNeZero (R := ℚ) (h := r.someVector_ne_zero),
      Module.Ray.someVector_ray]
  obtain ⟨c, hc, hcv⟩ := ((ray_eq_iff _ _).mp h1).exists_pos_left (-r).someVector_ne_zero
    (neg_ne_zero.mpr r.someVector_ne_zero)
  have : unitVec (-r).someVector = -unitVec r.someVector := by
    rw [← unitVec_pos_smul hc, hcv, unitVec_neg]
  funext i
  simp [rayVec, this]

theorem rayVec_sq_pos (r : RationalRay) : 0 < rayVec r 0 ^ 2 + rayVec r 1 ^ 2 := by
  have hv := r.someVector_ne_zero
  have hu : unitVec r.someVector ≠ 0 := smul_ne_zero (inv_ne_zero (normQ_pos hv).ne') hv
  by_contra hlt
  have hle := not_lt.mp hlt
  have h0 : rayVec r 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (le_antisymm (by nlinarith [sq_nonneg (rayVec r 0), sq_nonneg (rayVec r 1)]) (sq_nonneg _))
  have h1 : rayVec r 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp
    (le_antisymm (by nlinarith [sq_nonneg (rayVec r 0), sq_nonneg (rayVec r 1)]) (sq_nonneg _))
  refine hu (funext fun i => ?_)
  fin_cases i
  · simpa [rayVec] using h0
  · simpa [rayVec] using h1

theorem rayVec_det (r s : RationalRay)
    (h : 0 < r.someVector 0 * s.someVector 1 - r.someVector 1 * s.someVector 0) :
    0 < det2 (rayVec r) (rayVec s) := by
  have hr := normQ_pos r.someVector_ne_zero
  have hs := normQ_pos s.someVector_ne_zero
  have e : det2 (rayVec r) (rayVec s) = (((normQ r.someVector)⁻¹ * (normQ s.someVector)⁻¹ *
      (r.someVector 0 * s.someVector 1 - r.someVector 1 * s.someVector 0) : ℚ) : ℝ) := by
    simp only [det2, rayVec, unitVec, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [e]
  exact_mod_cast mul_pos (mul_pos (inv_pos.mpr hr) (inv_pos.mpr hs)) h

/-! ### Rays and coherent lifts -/

theorem det_pos_of_ray_eq {ε : ℤˣ} {v₀ w₀ v w : Fin 2 → ℚ} {hv₀ : v₀ ≠ 0} {hw₀ : w₀ ≠ 0}
    {hv : v ≠ 0} {hw : w ≠ 0} (h : 0 < ((ε : ℤ) : ℚ) * (v₀ 0 * w₀ 1 - v₀ 1 * w₀ 0))
    (ev : rayOfNeZero ℚ v hv = rayOfNeZero ℚ v₀ hv₀)
    (ew : rayOfNeZero ℚ w hw = rayOfNeZero ℚ w₀ hw₀) :
    0 < ((ε : ℤ) : ℚ) * (v 0 * w 1 - v 1 * w 0) := by
  obtain ⟨c, hc, rfl⟩ := ((ray_eq_iff hv₀ hv).mp ev.symm).exists_pos_left hv₀ hv
  obtain ⟨d, hd, rfl⟩ := ((ray_eq_iff hw₀ hw).mp ew.symm).exists_pos_left hw₀ hw
  have e : ((ε : ℤ) : ℚ) * ((c • v₀) 0 * (d • w₀) 1 - (c • v₀) 1 * (d • w₀) 0) =
      (c * d) * (((ε : ℤ) : ℚ) * (v₀ 0 * w₀ 1 - v₀ 1 * w₀ 0)) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact mul_pos (mul_pos hc hd) h

theorem isCoherentLift_of_reps {k : ℕ} (ε : ℤˣ) (v : Fin k → Fin 2 → ℚ) (hv : ∀ i, v i ≠ 0)
    (h : ∀ i j, i < j → 0 < ((ε : ℤ) : ℚ) * (v i 0 * v j 1 - v i 1 * v j 0)) :
    IsCoherentLift ε (fun i => Projectivization.mk ℚ (v i) (hv i))
      (fun i => rayOfNeZero ℚ (v i) (hv i)) :=
  ⟨fun i => ⟨v i, hv i, rfl, rfl⟩, fun i j hij _ _ _ _ ev ew => det_pos_of_ray_eq (h i j hij) ev ew⟩

/-- The rays of `(1, 0), (1, 1), (0, 1)`, over `0, 1, ∞ ∈ P¹(ℚ)`. -/
def ccwVec : Fin 3 → Fin 2 → ℚ := ![![1, 0], ![1, 1], ![0, 1]]

theorem ccwVec_ne (i : Fin 3) : ccwVec i ≠ 0 := by fin_cases i <;> simp [ccwVec]

/-- (characterisation) The rays of `(1, 0), (1, 1), (0, 1)` are a counterclockwise coherent lift of
`(0, 1, ∞)`, cyclically ordered by increasing slope. -/
theorem isCoherentLift_zero_one_infty :
    IsCoherentLift 1 (fun i => Projectivization.mk ℚ (ccwVec i) (ccwVec_ne i))
      (fun i => rayOfNeZero ℚ (ccwVec i) (ccwVec_ne i)) :=
  isCoherentLift_of_reps 1 ccwVec ccwVec_ne fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [ccwVec]

/-- The rays of `(1, 0), (−1, −1)`, over `0, 1 ∈ P¹(ℚ)`. -/
def cwVec : Fin 2 → Fin 2 → ℚ := ![![1, 0], ![-1, -1]]

theorem cwVec_ne (i : Fin 2) : cwVec i ≠ 0 := by fin_cases i <;> simp [cwVec]

/-- (characterisation) The rays of `(1, 0), (−1, −1)` are a clockwise coherent lift of `(0, 1)`:
clockwise from `(1, 0)` the ray over `1` is reached after `3π/4`. -/
theorem isCoherentLift_clockwise :
    IsCoherentLift (-1) (fun i => Projectivization.mk ℚ (cwVec i) (cwVec_ne i))
      (fun i => rayOfNeZero ℚ (cwVec i) (cwVec_ne i)) :=
  isCoherentLift_of_reps (-1) cwVec cwVec_ne fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [cwVec]

/-- (non-instance) The rays of `(1, 0), (−1, −1)` are not a counterclockwise coherent lift of
`(0, 1)`: counterclockwise, the lift over `1` is `(1, 1)`, not `s(1, 1)`. -/
theorem not_isCoherentLift_ccw_of_cw (p : Fin 2 → ℙ ℚ (Fin 2 → ℚ)) :
    ¬ IsCoherentLift 1 p (fun i => rayOfNeZero ℚ (cwVec i) (cwVec_ne i)) := fun h => by
  have := h.2 0 1 (by decide) ![1, 0] ![-1, -1] (cwVec_ne 0) (cwVec_ne 1) rfl rfl
  norm_num at this

/-- The rays of `(1, 0), (0, 1), (−1, 0)`. -/
def halfVec : Fin 3 → Fin 2 → ℚ := ![![1, 0], ![0, 1], ![-1, 0]]

theorem halfVec_ne (i : Fin 3) : halfVec i ≠ 0 := by fin_cases i <;> simp [halfVec]

/-- (non-instance) The rays of `(1, 0), (0, 1), (−1, 0)` are no coherent lift: consecutive rays
turn counterclockwise, but the last is `s` of the first (a half turn, the points not distinct). -/
theorem not_isCoherentLift_halfTurn (p : Fin 3 → ℙ ℚ (Fin 2 → ℚ)) :
    ¬ IsCoherentLift 1 p (fun i => rayOfNeZero ℚ (halfVec i) (halfVec_ne i)) := fun h => by
  have := h.2 0 2 (by decide) ![1, 0] ![-1, 0] (halfVec_ne 0) (halfVec_ne 2) rfl rfl
  norm_num at this

/-- (degenerate) A single point with any lift over it is a coherent lift, for either orientation. -/
theorem isCoherentLift_single (ε : ℤˣ) (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    IsCoherentLift ε ![Projectivization.mk ℚ v hv] ![rayOfNeZero ℚ v hv] := by
  refine ⟨fun i => ⟨v, hv, ?_, ?_⟩, fun i j hij => ?_⟩
  · rw [Subsingleton.elim i 0]; rfl
  · rw [Subsingleton.elim i 0]; rfl
  · exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl j)

/-- (non-instance) A repeated point is never coherently lifted (the lifted points are distinct and
strictly cyclically ordered). -/
theorem not_isCoherentLift_repeat (ε : ℤˣ) (p : ℙ ℚ (Fin 2 → ℚ)) (r : RationalRay) :
    ¬ IsCoherentLift ε ![p, p] ![r, r] := by
  rintro ⟨h1, h2⟩
  obtain ⟨v, hv, hvr, -⟩ := h1 0
  have := h2 0 1 (by decide) v v hv hv (by simpa using hvr) (by simpa using hvr)
  rw [show v 0 * v 1 - v 1 * v 0 = 0 by ring, mul_zero] at this
  exact lt_irrefl _ this

/-- (the covering `π`) Over the point of `P¹(ℚ)` spanned by `v` lie exactly two rational rays, the
ray of `v` and its antipode, and they are distinct: `S¹(ℚ) → P¹(ℚ)` is two to one, with deck
transformation `s = -`. -/
theorem rationalRay_over_point_iff (v : Fin 2 → ℚ) (hv : v ≠ 0) (r : RationalRay) :
    ((∃ w : Fin 2 → ℚ, ∃ hw : w ≠ 0, rayOfNeZero ℚ w hw = r ∧
        Projectivization.mk ℚ w hw = Projectivization.mk ℚ v hv) ↔
      r = rayOfNeZero ℚ v hv ∨ r = -rayOfNeZero ℚ v hv) ∧
    rayOfNeZero ℚ v hv ≠ -rayOfNeZero ℚ v hv := by
  refine ⟨⟨?_, ?_⟩, Module.Ray.ne_neg_self _⟩
  · rintro ⟨w, hw, rfl, hp⟩
    obtain ⟨a, rfl⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mp hp
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · right
      rw [neg_rayOfNeZero, ray_eq_iff]
      have h : a • v = (-a) • (-v) := by rw [neg_smul, smul_neg, neg_neg]
      rw [h]
      exact SameRay.sameRay_pos_smul_left (-v) (neg_pos.mpr ha)
    · exact absurd (zero_smul ℚ v) hw
    · left
      rw [ray_eq_iff]
      exact SameRay.sameRay_pos_smul_left v ha
  · rintro (rfl | rfl)
    · exact ⟨v, hv, rfl, rfl⟩
    · exact ⟨-v, neg_ne_zero.mpr hv, (neg_rayOfNeZero ℚ v hv).symm,
        (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨-1, by simp⟩⟩

/-- The rays of `(1, 0), (1, 2), (0, 1)`: in counterclockwise order, the middle one over the point
`2`, not over `1`. -/
def offVec : Fin 3 → Fin 2 → ℚ := ![![1, 0], ![1, 2], ![0, 1]]

theorem offVec_ne (i : Fin 3) : offVec i ≠ 0 := by fin_cases i <;> simp [offVec]

/-- A coherent lift lies over its points: the line of any vector spanning the ray `r i` is
`p i`. -/
theorem mk_eq_of_isCoherentLift {k : ℕ} {ε : ℤˣ} {p : Fin k → ℙ ℚ (Fin 2 → ℚ)}
    {r : Fin k → RationalRay} (h : IsCoherentLift ε p r) (i : Fin k) (v : Fin 2 → ℚ) (hv : v ≠ 0)
    (hr : rayOfNeZero ℚ v hv = r i) : Projectivization.mk ℚ v hv = p i := by
  obtain ⟨v₀, hv₀, hr₀, hp₀⟩ := h.1 i
  rw [← hp₀]
  obtain ⟨c, hc, rfl⟩ := ((ray_eq_iff hv₀ hv).mp (hr₀.trans hr.symm)).exists_pos_left hv₀ hv
  exact (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨c, rfl⟩

/-- (non-instance) The rays of `(1, 0), (1, 2), (0, 1)` turn counterclockwise, each before the
next, but they are no coherent lift of `(0, 1, ∞)`: the second ray lies over the point `2`. The
lying-over clause is needed. -/
theorem not_isCoherentLift_off_points :
    (∀ i j, i < j → 0 < offVec i 0 * offVec j 1 - offVec i 1 * offVec j 0) ∧
      ¬ IsCoherentLift 1 (fun i => Projectivization.mk ℚ (ccwVec i) (ccwVec_ne i))
        (fun i => rayOfNeZero ℚ (offVec i) (offVec_ne i)) := by
  refine ⟨fun i j hij => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [offVec]
  · have h1 := mk_eq_of_isCoherentLift h 1 (offVec 1) (offVec_ne 1) rfl
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mp h1
    have e0 := congrFun ha 0
    have e1 := congrFun ha 1
    norm_num [offVec, ccwVec] at e0 e1
    linarith

/-- (uniqueness) A coherent lift is determined by its points, the orientation and its first ray:
two coherent lifts of the same points that start at the same ray `p̃₁` are equal. -/
theorem isCoherentLift_unique {n : ℕ} {ε : ℤˣ} {p : Fin (n + 1) → ℙ ℚ (Fin 2 → ℚ)}
    {r r' : Fin (n + 1) → RationalRay} (h : IsCoherentLift ε p r) (h' : IsCoherentLift ε p r')
    (h0 : r 0 = r' 0) : r = r' := by
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · exact h0
  have hpos : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hi
  obtain ⟨v, hv, hvr, -⟩ := h.1 0
  obtain ⟨w, hw, hwr, hwp⟩ := h.1 i
  obtain ⟨w', hw', hwr', hwp'⟩ := h'.1 i
  have d := h.2 0 i hpos v w hv hw hvr hwr
  have d' := h'.2 0 i hpos v w' hv hw' (hvr.trans h0) hwr'
  obtain ⟨a, rfl⟩ := (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mp (hwp.trans hwp'.symm)
  have e : ((ε : ℤ) : ℚ) * (v 0 * (a • w') 1 - v 1 * (a • w') 0) =
      a * (((ε : ℤ) : ℚ) * (v 0 * w' 1 - v 1 * w' 0)) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [e] at d
  have ha : 0 < a := (mul_pos_iff_of_pos_right d').mp d
  rw [← hwr, ← hwr', ray_eq_iff]
  exact SameRay.sameRay_pos_smul_left w' ha

/-- (the other lift) The antipodal family `s ∘ r` of a coherent lift `r` is again a coherent lift
of the same points, and it differs from `r` at every point: the two lifts correspond to the two
choices of `p̃₁` over `p₁`. -/
theorem isCoherentLift_neg {k : ℕ} {ε : ℤˣ} {p : Fin k → ℙ ℚ (Fin 2 → ℚ)}
    {r : Fin k → RationalRay} (h : IsCoherentLift ε p r) :
    IsCoherentLift ε p (fun i => -r i) ∧ ∀ i, -r i ≠ r i := by
  refine ⟨⟨fun i => ?_, fun i j hij v w hv hw hvr hwr => ?_⟩,
    fun i => (Module.Ray.ne_neg_self (r i)).symm⟩
  · obtain ⟨v, hv, hvr, hvp⟩ := h.1 i
    refine ⟨-v, neg_ne_zero.mpr hv, ?_, ?_⟩
    · rw [← neg_rayOfNeZero ℚ v hv, hvr]
    · rw [← hvp]
      exact (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨-1, by simp⟩
  · have hv' : rayOfNeZero ℚ (-v) (neg_ne_zero.mpr hv) = r i := by
      rw [← neg_rayOfNeZero ℚ v hv, hvr, neg_neg]
    have hw' : rayOfNeZero ℚ (-w) (neg_ne_zero.mpr hw) = r j := by
      rw [← neg_rayOfNeZero ℚ w hw, hwr, neg_neg]
    have d := h.2 i j hij (-v) (-w) _ _ hv' hw'
    simp only [Pi.neg_apply] at d
    linarith [d]

/-- (change of the initial point) If `r₁, …, rₙ` is a coherent lift of `p₁, …, pₙ`, then
`r₂, …, rₙ, s r₁` is the coherent lift of `p₂, …, pₙ, p₁`: starting at `p₂`, the lifted path
reaches the point over `p₁` after the others, at the antipode of `r₁`. -/
theorem isCoherentLift_rotate {n : ℕ} {ε : ℤˣ} {p : Fin (n + 1) → ℙ ℚ (Fin 2 → ℚ)}
    {r : Fin (n + 1) → RationalRay} (h : IsCoherentLift ε p r) :
    IsCoherentLift ε (Fin.snoc (fun i : Fin n => p i.succ) (p 0) : Fin (n + 1) → ℙ ℚ (Fin 2 → ℚ))
      (Fin.snoc (fun i : Fin n => r i.succ) (-r 0) : Fin (n + 1) → RationalRay) := by
  refine ⟨fun i => ?_, fun i j hij v w hv hw hvr hwr => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨v, hv, hvr, hvp⟩ := h.1 0
      refine ⟨-v, neg_ne_zero.mpr hv, ?_, ?_⟩
      · rw [Fin.snoc_last, ← neg_rayOfNeZero ℚ v hv, hvr]
      · rw [Fin.snoc_last, ← hvp]
        exact (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨-1, by simp⟩
    | cast i =>
      obtain ⟨v, hv, hvr, hvp⟩ := h.1 i.succ
      exact ⟨v, hv, by rw [Fin.snoc_castSucc, hvr], by rw [Fin.snoc_castSucc, hvp]⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        rw [Fin.snoc_castSucc] at hvr
        rw [Fin.snoc_last] at hwr
        have hw' : rayOfNeZero ℚ (-w) (neg_ne_zero.mpr hw) = r 0 := by
          rw [← neg_rayOfNeZero ℚ w hw, hwr, neg_neg]
        have d := h.2 0 i.succ (Fin.succ_pos i) (-w) v _ hv hw' hvr
        simp only [Pi.neg_apply] at d
        linarith [d]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast i =>
        rw [Fin.snoc_castSucc] at hvr hwr
        exact h.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp hij))
          v w hv hw hvr hwr

/-- The rays of `(1, 1), (0, 1), (−1, 0)`, over `1, ∞, 0 ∈ P¹(ℚ)`. -/
def rotVec : Fin 3 → Fin 2 → ℚ := ![![1, 1], ![0, 1], ![-1, 0]]

theorem rotVec_ne (i : Fin 3) : rotVec i ≠ 0 := by fin_cases i <;> simp [rotVec]

/-- (characterisation) Started at the point `1` with the ray of `(1, 1)`, the counterclockwise
coherent lift of `(1, ∞, 0)` ends at the ray of `(−1, 0)`, the antipode of the ray of `(1, 0)` with
which the lift of `(0, 1, ∞)` starts; the ray of `(1, 0)` itself does not end a coherent lift
there. -/
theorem isCoherentLift_one_infty_zero :
    IsCoherentLift 1 (fun i => Projectivization.mk ℚ (rotVec i) (rotVec_ne i))
        (fun i => rayOfNeZero ℚ (rotVec i) (rotVec_ne i)) ∧
      ∀ p : Fin 3 → ℙ ℚ (Fin 2 → ℚ), ¬ IsCoherentLift 1 p
        ![rayOfNeZero ℚ (rotVec 0) (rotVec_ne 0), rayOfNeZero ℚ (rotVec 1) (rotVec_ne 1),
          rayOfNeZero ℚ (ccwVec 0) (ccwVec_ne 0)] := by
  refine ⟨isCoherentLift_of_reps 1 rotVec rotVec_ne fun i j hij => ?_, fun p h => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [rotVec]
  · have := h.2 0 2 (by decide) (rotVec 0) (ccwVec 0) (rotVec_ne 0) (ccwVec_ne 0) rfl rfl
    norm_num [rotVec, ccwVec] at this

theorem rayVec_rayOfNeZero (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    rayVec (rayOfNeZero ℚ v hv) = fun i => (unitVec v i : ℝ) := by
  obtain ⟨c, hc, hcv⟩ := ((ray_eq_iff _ _).mp (Module.Ray.someVector_ray
    (rayOfNeZero ℚ v hv))).exists_pos_left (rayOfNeZero ℚ v hv).someVector_ne_zero hv
  have e : unitVec (rayOfNeZero ℚ v hv).someVector = unitVec v := by
    rw [← unitVec_pos_smul hc, hcv]
  funext i
  simp only [rayVec, e]


/-! ### Positive twisted maps -/

/-- For `SL₂` the positive twisted maps are the odd maps to nonzero vectors with positive
determinant on counterclockwise pairs: configurations of two points suffice. -/
theorem isPositiveTwistedMap_iff (a : RationalRay → SL(2, ℝ)) :
    IsPositiveTwistedMap pinning opposite isOpposite (fun r => flag (a r)) ↔
      (∀ r, firstCol (a (-r)) = -firstCol (a r)) ∧
        ∀ r s : RationalRay, 0 < r.someVector 0 * s.someVector 1 - r.someVector 1 * s.someVector 0 →
          0 < det2 (firstCol (a r)) (firstCol (a s)) := by
  have hneg : ∀ x : SL(2, ℝ), firstCol (-1 * x) = -firstCol x := fun x => by
    funext i; simp [firstCol]
  constructor
  · rintro ⟨-, htw, hpos⟩
    refine ⟨fun r => ?_, fun r s hrs => ?_⟩
    · have h : flag (a (-r)) = weylWordLift pinning opposite [simple] ^ 2 • flag (a r) :=
        htw [simple] ((isReducedWord_iff _).2 rfl) r
      rwa [weylWordLift_sq, smul_flag, flag_eq_flag_iff, hneg] at h
    · have hl : IsCoherentLift 1
          (fun i => Projectivization.mk ℚ (![r, s] i).someVector (![r, s] i).someVector_ne_zero)
          ![r, s] := by
        refine ⟨fun i => ⟨_, _, Module.Ray.someVector_ray _, rfl⟩,
          fun i j hij v w hv hw ev ew => ?_⟩
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
          revert hij; fin_cases i <;> fin_cases j <;> simp
        have e := det_pos_of_ray_eq (ε := 1) (hv₀ := r.someVector_ne_zero)
          (hw₀ := s.someVector_ne_zero) (hv := hv) (hw := hw) (by simpa using hrs)
          (ev.trans r.someVector_ray.symm) (ew.trans s.someVector_ray.symm)
        simpa using e
      exact (isPositiveAffineConfiguration_iff fun i => a (![r, s] i)).mp
        (hpos 2 _ _ hl) 0 1 (by decide)
  · rintro ⟨hodd, hpos⟩
    refine ⟨⟨[simple], (isReducedWord_iff _).2 rfl⟩, fun w hw r => ?_, fun k q r hr => ?_⟩
    · obtain rfl := (isReducedWord_iff w).1 hw
      show flag (a (-r)) = _ • flag (a r)
      rw [weylWordLift_sq, smul_flag, flag_eq_flag_iff, hneg]
      exact hodd r
    · exact (isPositiveAffineConfiguration_iff fun i => a (r i)).mpr fun i j hij => hpos _ _ (by
        simpa using hr.2 i j hij _ _ _ _ (Module.Ray.someVector_ray _)
          (Module.Ray.someVector_ray _))

/-- The matrix with first column a nonzero vector. -/
def vecSL (v : Fin 2 → ℝ) (hv : 0 < v 0 ^ 2 + v 1 ^ 2) : SL(2, ℝ) :=
  ⟨!![v 0, -v 1 / (v 0 ^ 2 + v 1 ^ 2); v 1, v 0 / (v 0 ^ 2 + v 1 ^ 2)], by
    have := hv.ne'
    rw [det_fin_two_of]; field_simp; ring⟩

@[simp] theorem coe_vecSL (v : Fin 2 → ℝ) (hv : 0 < v 0 ^ 2 + v 1 ^ 2) :
    (vecSL v hv : Matrix (Fin 2) (Fin 2) ℝ) =
      !![v 0, -v 1 / (v 0 ^ 2 + v 1 ^ 2); v 1, v 0 / (v 0 ^ 2 + v 1 ^ 2)] := rfl

theorem firstCol_vecSL (v : Fin 2 → ℝ) (hv : 0 < v 0 ^ 2 + v 1 ^ 2) :
    firstCol (vecSL v hv) = v := by
  funext i; fin_cases i <;> rfl

theorem rayVec_smul_pos (c : ℝ) (hc : 0 < c) (r : RationalRay) :
    0 < (c • rayVec r) 0 ^ 2 + (c • rayVec r) 1 ^ 2 := by
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_pos (mul_pos hc hc) (rayVec_sq_pos r)]

/-- The Farey map at scale `c`: a ray goes to `c` times its unit vector. -/
def fareyMap (c : ℝ) (hc : 0 < c) (r : RationalRay) : AffineFlag pinning :=
  flag (vecSL (c • rayVec r) (rayVec_smul_pos c hc r))

/-- The Farey maps are positive twisted maps of `SL₂`. -/
theorem fareyMap_isPositiveTwistedMap (c : ℝ) (hc : 0 < c) :
    IsPositiveTwistedMap pinning opposite isOpposite (fareyMap c hc) :=
  (isPositiveTwistedMap_iff fun r => vecSL (c • rayVec r) (rayVec_smul_pos c hc r)).mpr
    ⟨fun r => by rw [firstCol_vecSL, firstCol_vecSL, rayVec_neg, smul_neg], fun r s hrs => by
      rw [firstCol_vecSL, firstCol_vecSL]
      have e : det2 (c • rayVec r) (c • rayVec s) = c * c * det2 (rayVec r) (rayVec s) := by
        simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]
      exact mul_pos (mul_pos hc hc) (rayVec_det r s hrs)⟩

/-- A constant map is not a positive twisted map: `s_G = -1` moves every flag. -/
theorem not_isPositiveTwistedMap_const (A : AffineFlag pinning) :
    ¬ IsPositiveTwistedMap pinning opposite isOpposite fun _ => A := by
  obtain ⟨a, rfl⟩ := flag_surjective A
  intro h
  have e := ((isPositiveTwistedMap_iff fun _ => a).mp h).1 (rayOfNeZero ℚ ![1, 0] (by simp))
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  simp [firstCol] at h0 h1
  have hd := a.2
  rw [det_fin_two, show (a : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 by linarith,
    show (a : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 by linarith] at hd
  simp at hd

/-- Positivity does not survive reversing the orientation: a map of `SL₂` positive on
counterclockwise lifts is not positive on clockwise ones, so no map is positive for both. -/
theorem not_clockwise_of_isPositiveTwistedMap (α : RationalRay → AffineFlag pinning)
    (hα : IsPositiveTwistedMap pinning opposite isOpposite α) :
    ¬ ∀ (k : ℕ) (q : Fin k → ℙ ℚ (Fin 2 → ℚ)) (r : Fin k → RationalRay),
      IsCoherentLift (-1) q r → IsPositiveAffineConfiguration pinning opposite (α ∘ r) := by
  intro hcw
  have hE : ∀ i, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℚ) i ≠ 0 := by
    intro i; fin_cases i <;> simp
  have hF : ∀ i, (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℚ) i ≠ 0 := by
    intro i; fin_cases i <;> simp
  have hw := (isReducedWord_iff [simple]).2 rfl
  have h1 := ((isPositiveAffineConfiguration_iff_pair_triple _).mp (hα.2.2 2 _ _ (isCoherentLift_of_reps 1 _ hE fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)) _ hw).1 0 1
      (by decide)
  have h2 := ((isPositiveAffineConfiguration_iff_pair_triple _).mp (hcw 2 _ _ (isCoherentLift_of_reps (-1) _ hF fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)) _ hw).1 0 1
      (by decide)
  rw [weylWordLift_simple] at h1 h2
  exact not_isPositiveAffinePair_swap _ _ h1 h2

section General

variable {H : Type} [CommRing H] [HopfAlgebra ℝ H] {ι X Y : Type} [Finite ι] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] {G : SplitReductiveGroup ℝ H ι X Y}
  [G.rootDatum.IsReduced] {p : G.Pinning} {y : p.base.support → (H →ₐ[ℝ] Polynomial ℝ)}

theorem isPositiveAffineConfiguration_smul {k : ℕ} (g : Points ℝ H ℝ)
    (A : Fin k → AffineFlag p) (h : IsPositiveAffineConfiguration p y A) :
    IsPositiveAffineConfiguration p y (g • A) := by
  rw [isPositiveAffineConfiguration_iff_pair_triple] at h ⊢
  intro w hw
  refine ⟨fun i j hij => ?_, fun i j l hij hjl => ?_⟩
  · obtain ⟨a, h₂, hh₂, ea, eb⟩ := (h w hw).1 i j hij
    exact ⟨g * a, h₂, hh₂, by rw [mul_smul, ← ea]; rfl, by rw [mul_smul, ← eb]; rfl⟩
  · obtain ⟨a, h₂, hh₂, h₃, hh₃, v, hv, ea, eb, ec⟩ := (h w hw).2 i j l hij hjl
    exact ⟨g * a, h₂, hh₂, h₃, hh₃, v, hv, by rw [mul_smul, ← ea]; rfl,
      by rw [mul_smul, ← eb]; rfl, by rw [mul_smul, ← ec]; rfl⟩

end General

/-- The translates of a positive twisted map of `SL₂` are positive twisted maps. -/
theorem isPositiveTwistedMap_smul (g : Points ℝ RealCoord ℝ) {α : RationalRay → AffineFlag pinning}
    (h : IsPositiveTwistedMap pinning opposite isOpposite α) :
    IsPositiveTwistedMap pinning opposite isOpposite (g • α) := by
  refine ⟨h.1, fun w hw r => ?_, fun k q r hr =>
    isPositiveAffineConfiguration_smul g _ (h.2.2 k q r hr)⟩
  obtain rfl := (isReducedWord_iff w).1 hw
  obtain ⟨g, rfl⟩ := pt_surjective g
  have hc : pt g * pt (-1) = pt (-1) * pt g := by
    rw [← map_mul, ← map_mul]; congr 1; simp
  show pt g • α (-r) = _ • pt g • α r
  rw [h.2.1 [simple] hw r, weylWordLift_sq, smul_smul, smul_smul, hc]

/-- A class lies in the universal decorated Teichmüller space of `SL₂` iff any representative is
a positive twisted map. -/
theorem mk_mem_universalDecoratedTeichmuller_iff (α : RationalRay → AffineFlag pinning) :
    Quotient.mk _ α ∈ universalDecoratedTeichmuller pinning opposite isOpposite ↔
      IsPositiveTwistedMap pinning opposite isOpposite α := by
  refine ⟨?_, fun h => ⟨α, h, rfl⟩⟩
  rintro ⟨β, hβ, h⟩
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
  have := isPositiveTwistedMap_smul g⁻¹ hβ
  rwa [inv_smul_smul] at this

/-- The universal decorated Teichmüller space of `SL₂` is nonempty. -/
theorem universalDecoratedTeichmuller_nonempty :
    (universalDecoratedTeichmuller pinning opposite isOpposite).Nonempty :=
  ⟨_, fareyMap 1 one_pos, fareyMap_isPositiveTwistedMap 1 one_pos, rfl⟩

/-- The class of a constant map is not in the space. -/
theorem const_not_mem_universalDecoratedTeichmuller (A : AffineFlag pinning) :
    Quotient.mk _ (fun _ : RationalRay => A) ∉
      universalDecoratedTeichmuller pinning opposite isOpposite := fun h =>
  not_isPositiveTwistedMap_const A ((mk_mem_universalDecoratedTeichmuller_iff _).mp h)

/-- The space has two distinct points: the classes of the Farey map at scales `1` and `2`
(`g v = 2 v` on every ray would force `g = 2`, of determinant `4`). -/
theorem universalDecoratedTeichmuller_nontrivial :
    Nontrivial (universalDecoratedTeichmuller pinning opposite isOpposite) := by
  refine ⟨⟨⟨_, fareyMap 1 one_pos, fareyMap_isPositiveTwistedMap 1 one_pos, rfl⟩,
    ⟨_, fareyMap 2 two_pos, fareyMap_isPositiveTwistedMap 2 two_pos, rfl⟩, ?_⟩⟩
  intro h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact (congrArg Subtype.val h)))
  obtain ⟨g, rfl⟩ := pt_surjective g
  have key : ∀ (v : Fin 2 → ℚ) (hv : v ≠ 0) (i : Fin 2),
      firstCol (g * vecSL ((2 : ℝ) • rayVec (rayOfNeZero ℚ v hv)) (rayVec_smul_pos 2 two_pos _)) i =
        rayVec (rayOfNeZero ℚ v hv) i := by
    intro v hv i
    have := congrFun hg (rayOfNeZero ℚ v hv)
    simp only [Pi.smul_apply, fareyMap, smul_flag, flag_eq_flag_iff, firstCol_vecSL,
      one_smul] at this
    exact congrFun this i
  have h1 := key ![1, 0] (by simp)
  have h2 := key ![0, 1] (by simp)
  simp only [rayVec_rayOfNeZero, firstCol, coe_vecSL, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply,
    Fin.sum_univ_two, unitVec, normQ, Pi.smul_apply, smul_eq_mul] at h1 h2
  have a := h1 0
  have b := h1 1
  have c := h2 0
  have d := h2 1
  norm_num at a b c d
  have hdet := g.2
  rw [det_fin_two] at hdet
  nlinarith [a, b, c, d, hdet]

/-- The affine flags of `SL₂` are the nonzero vectors of the plane, by the first column. -/
theorem exists_flag_firstCol_iff (v : Fin 2 → ℝ) : (∃ a, firstCol a = v) ↔ v ≠ 0 := by
  constructor
  · rintro ⟨a, rfl⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [firstCol, Pi.zero_apply] at h0 h1
    have hd := a.2
    rw [det_fin_two, h0, h1] at hd
    simp at hd
  · intro h
    refine ⟨vecSL v ?_, firstCol_vecSL _ _⟩
    by_contra hle
    refine h (funext fun i => ?_)
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem swap_rayVec_sq_pos (r : RationalRay) :
    0 < (![rayVec r 1, rayVec r 0]) 0 ^ 2 + (![rayVec r 1, rayVec r 0]) 1 ^ 2 := by
  simpa [add_comm] using rayVec_sq_pos r

/-- The Farey map followed by a reflection of the plane is twisted equivariant but not positive. -/
theorem not_isPositiveTwistedMap_reflected :
    ¬ IsPositiveTwistedMap pinning opposite isOpposite
      (fun r => flag (vecSL ![rayVec r 1, rayVec r 0] (swap_rayVec_sq_pos r))) := by
  intro h
  have hD : 0 < (rayOfNeZero ℚ (![1, 0] : Fin 2 → ℚ) (by simp)).someVector 0 *
      (rayOfNeZero ℚ (![0, 1] : Fin 2 → ℚ) (by simp)).someVector 1 -
      (rayOfNeZero ℚ (![1, 0] : Fin 2 → ℚ) (by simp)).someVector 1 *
      (rayOfNeZero ℚ (![0, 1] : Fin 2 → ℚ) (by simp)).someVector 0 := by
    have := det_pos_of_ray_eq (ε := 1) (v₀ := ![1, 0]) (w₀ := ![0, 1]) (hv₀ := by simp)
      (hw₀ := by simp) (hv := Module.Ray.someVector_ne_zero _)
      (hw := Module.Ray.someVector_ne_zero _) (by norm_num)
      (Module.Ray.someVector_ray (rayOfNeZero ℚ (![1, 0] : Fin 2 → ℚ) (by simp)))
      (Module.Ray.someVector_ray (rayOfNeZero ℚ (![0, 1] : Fin 2 → ℚ) (by simp)))
    simpa using this
  have := ((isPositiveTwistedMap_iff fun r =>
    vecSL ![rayVec r 1, rayVec r 0] (swap_rayVec_sq_pos r)).mp h).2 _ _ hD
  have h' := rayVec_det _ _ hD
  simp only [firstCol_vecSL, det2] at this h'
  simp at this
  linarith


/-! ### Triangles matter, not only sides -/

/-- The lower unitriangular subgroup at half speed, which is not opposite to the pinning. -/
def halfSpeed : pinning.base.support → (RealCoord →ₐ[ℝ] Polynomial ℝ) := fun _ =>
  (Polynomial.aeval (Polynomial.C (1 / 2 : ℝ) * Polynomial.X)).comp (lowerAlg ℝ)

theorem rootPoint_halfSpeed (i : pinning.base.support) (t : ℝ) :
    rootPoint (halfSpeed i) t = pt (lowerTri (t / 2)) := by
  rw [← rootPoint_lower]
  apply ptMat_injective ℝ
  ext a b
  rw [ptMat_rootPoint, ptMat_rootPoint]
  simp only [Matrix.of_apply, halfSpeed, AlgHom.comp_apply, ← Polynomial.aeval_algHom_apply]
  congr 2
  simp
  ring

/-- The lift along the reduced word at half speed. -/
def weylHalf : SL(2, ℝ) := ⟨!![1 / 2, -1; 3 / 4, 1 / 2], by norm_num [det_fin_two]⟩

@[simp] theorem coe_weylHalf :
    (weylHalf : Matrix (Fin 2) (Fin 2) ℝ) = !![1 / 2, -1; 3 / 4, 1 / 2] := rfl

theorem weylWordLift_halfSpeed : weylWordLift pinning halfSpeed [simple] = pt weylHalf := by
  show (_ * _ * _) * 1 = _
  rw [mul_one, rootPoint_halfSpeed]
  show pt _ * rootPoint (upperAlg ℝ) (-1 : ℝ) * pt _ = _
  rw [rootPoint_upper, ← map_mul, ← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- The vector `(1, 0)`. -/
def sideA : SL(2, ℝ) := 1

/-- The vector `(-1, 3/4)`. -/
def sideB : SL(2, ℝ) := ⟨!![-1, -4 / 3; 3 / 4, 0], by norm_num [det_fin_two]⟩

/-- The vector `(-2, 3/4)`. -/
def sideC : SL(2, ℝ) := ⟨!![-2, -4 / 3; 3 / 4, 0], by norm_num [det_fin_two]⟩

/-- A configuration is positive on the triangles, which asks more than positive sides: at half
speed three flags with all sides positive form no positive triangle. -/
theorem not_isPositiveAffineConfiguration_sides :
    ¬ IsPositiveAffineConfiguration pinning halfSpeed
      (fun i => flag (![sideA, sideB, sideC] i)) := by
  intro h
  have ht := ((isPositiveAffineConfiguration_iff_pair_triple _).mp h [simple]
    ((isReducedWord_iff _).2 rfl)).2 0 1 2 (by decide) (by decide)
  rw [weylWordLift_halfSpeed] at ht
  obtain ⟨g, h₂, hh₂, h₃, hh₃, u, hu, ea, eb, ec⟩ := ht
  obtain ⟨g, rfl⟩ := pt_surjective g
  obtain ⟨x, hx, rfl⟩ := (mem_positiveTorus_iff _).mp hh₂
  obtain ⟨z, hz, rfl⟩ := (mem_positiveTorus_iff _).mp hh₃
  obtain ⟨t, ht, rfl⟩ := (mem_positiveUnipotent_iff _).mp hu
  simp only [← map_mul, ← map_inv] at eb ec
  rw [← flag, smul_flag, flag_eq_flag_iff] at ea eb ec
  have hg := g.2
  rw [det_fin_two] at hg
  have e1 : 3 / 4 = 3 / 8 * (x + x⁻¹) := by
    have := congrArg₂ det2 ea eb
    simp [det2, firstCol, sideA, sideB, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this + 3 / 8 * (x + x⁻¹) * hg
  have hx1 : x = 1 := by
    field_simp at e1
    nlinarith [sq_nonneg (x - 1), mul_pos hx hx]
  subst hx1
  have e2 : 3 / 4 = (3 / 4 + 9 * t / 16) / z := by
    have := congrArg₂ det2 ea ec
    simp [det2, firstCol, sideA, sideC, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this + (3 / 4 + 9 * t / 16) / z * hg
  have e3 : 3 / 4 = (3 / 4 + 9 * t / 16) / z / 2 + 3 / 4 * z * (1 / 2 - 3 * t / 8) := by
    have := congrArg₂ det2 eb ec
    simp [det2, firstCol, sideB, sideC, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] at this
    linear_combination this +
      ((3 / 4 + 9 * t / 16) / z / 2 + 3 / 4 * z * (1 / 2 - 3 * t / 8)) * hg
  rw [← e2] at e3
  have hz1 : z = 1 + 3 * t / 4 := by field_simp at e2; linarith
  subst hz1
  nlinarith [mul_pos ht ht]
end HigherTeichmuller.PositiveSanity
