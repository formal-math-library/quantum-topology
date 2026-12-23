/-
Tests of the Goeritz matrix of a link diagram.
-/
import Canon.Lemmas.Diagram.CheckerState
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Links3.Goeritz.RegionLaplacian
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.Signature
import Canon.Lemmas.TorusBundle.Exponent
import Canon.Published3.LinkDiagram.ComplementaryColouring.Sanity

/-!
# Tests of the Goeritz matrix of a link diagram

* The matrix of all white regions is the Laplacian of their graph: every crossing adds its weight
  times the square of the difference of the coordinates of its two white corners.
* The signature does not depend on the region that is left out, and changes its sign in the mirror
  image.
* With positive weights the matrix of a connected diagram is positive definite.
* The formula of Gordon and Litherland gives the signatures of the right-handed trefoil, the Hopf
  link, the figure-eight knot and the unknot, from both colourings.
* The determinants of these links, and that of an unlink drawn with two crossings.
* Components without crossings: the determinant of the unknot is `1`, and that of a link with a
  separate circle is `0`.
-/

namespace Published3.LinkDiagram.GoeritzMatrixSanity

open Diagram LinkPoly LinkPoly.HomflyExample Matrix ComplementaryColouringSanity RegionLaplacian

variable {D : PD} {χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ}}

/-! ### The matrix of all white regions -/

/-- The matrix is the Laplacian of the graph of the white regions: each crossing adds the square of
the difference of the coordinates of its two white corners, with its incidence number as weight. -/
theorem apply_eq_sum (r s : WhiteRegion D χ) : unreducedGoeritzMatrix D χ r s =
    ∑ c, incidenceNumber D χ c * (ends χ c r.1 * ends χ c s.1) :=
  RegionLaplacian.apply_eq_sum χ.2 r s

/-- The quadratic form of the matrix: every crossing adds its incidence number times the square of
the difference of the values at its two white corners. -/
theorem dotProduct_mulVec (x : Region D → ℝ) :
    (fun r : WhiteRegion D χ => x r.1) ⬝ᵥ
        ((unreducedGoeritzMatrix D χ).map (Int.cast : ℤ → ℝ) *ᵥ fun r => x r.1) =
      ∑ c, (incidenceNumber D χ c : ℝ) * (x (regionAt D (c, whiteDart χ c)) -
        x (regionAt D (c, whiteDart χ c + 2))) ^ 2 :=
  RegionLaplacian.dotProduct_mulVec χ.2 x

/-- The matrix is symmetric. -/
theorem isSymm : (unreducedGoeritzMatrix D χ).IsSymm :=
  RegionLaplacian.isSymm χ.2

/-- Every row of the matrix has sum zero. -/
theorem sum_row (r : WhiteRegion D χ) : ∑ s, unreducedGoeritzMatrix D χ r s = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have h : ∑ s ∈ Finset.univ.erase r, unreducedGoeritzMatrix D χ r s =
      -∑ t with t ≠ r, sharedIncidence D χ r.1 t.1 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr (Finset.filter_ne' _ _).symm fun s hs => ?_
    rw [unreducedGoeritzMatrix, of_apply, if_neg (Finset.mem_filter.1 hs).2.symm]
  rw [h, unreducedGoeritzMatrix, of_apply, if_pos rfl, add_neg_cancel]

/-- Leaving out the row and the column of a white region, whichever it is, does not change the
signature. -/
theorem signature_submatrix (r₀ : WhiteRegion D χ) :
    (((unreducedGoeritzMatrix D χ).submatrix (Subtype.val : {r // r ≠ r₀} → _) Subtype.val).map
        (Int.cast : ℤ → ℝ)).signature =
      ((unreducedGoeritzMatrix D χ).map (Int.cast : ℤ → ℝ)).signature := by
  set L := (unreducedGoeritzMatrix D χ).map (Int.cast : ℤ → ℝ) with hL
  have hs (r s : WhiteRegion D χ) : L r s = L s r := by
    rw [hL, map_apply, map_apply, ← isSymm.apply]
  have h0 (r : WhiteRegion D χ) : L r r₀ + ∑ s : {s // s ≠ r₀}, L r s = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) (sum_row r)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)] at h
    push_cast at h
    rw [← h]
    refine congrArg _ ((Finset.sum_subtype _ (fun s => ?_) fun s => L r s).symm)
    simp
  let e : Fin 1 ⊕ {r // r ≠ r₀} ≃ WhiteRegion D χ :=
    (Equiv.sumCongr ((Equiv.ofUnique (Fin 1) {r // r = r₀})) (Equiv.refl _)).trans
      (Equiv.sumCompl (· = r₀))
  set G : Matrix {r // r ≠ r₀} {r // r ≠ r₀} ℝ := L.submatrix Subtype.val Subtype.val
  have hG : G.IsHermitian := by
    ext r s
    exact hs _ _
  have hw : G *ᵥ (fun _ => -1) = fun r : {r // r ≠ r₀} => L r₀ r := by
    ext r
    have h := h0 r
    simp only [mulVec, dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib]
    rw [hs r₀]
    exact neg_eq_of_add_eq_zero_left h
  have h := signature_fromBlocks_of_mulVec_eq hG (L r₀ r₀) hw
  have hc : L r₀ r₀ - (fun r : {r // r ≠ r₀} => L r₀ r) ⬝ᵥ (fun _ => -1) = 0 := by
    simp only [dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact h0 r₀
  rw [hc, signature_const_fin_one, if_neg (lt_irrefl _), if_neg (lt_irrefl _), zero_add] at h
  have hE : L.submatrix e e = fromBlocks (of fun _ _ : Fin 1 => L r₀ r₀)
      (of fun _ (j : {r // r ≠ r₀}) => L r₀ j) (of fun (i : {r // r ≠ r₀}) _ => L r₀ i) G := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · exact hs _ _
    · rfl
  rw [← signature_submatrix_equiv e, hE, h]
  rfl

/-- In a connected diagram a function on the regions that takes equal values at the two white
corners of each crossing is constant on the white regions. -/
theorem eq_of_connected (hD : D.IsConnected)
    {y : Region D → ℝ} (hy : ∀ c, y (regionAt D (c, whiteDart χ c)) =
      y (regionAt D (c, whiteDart χ c + 2))) (r s : WhiteRegion D χ) : y r.1 = y s.1 := by
  have hc (d : D.Dart) (hd : χ.1 d = false) :
      y (regionAt D d) = y (regionAt D (d.1, whiteDart χ d.1)) := by
    rcases (exists_regionAt_iff χ.2 d.1 ⟨regionAt D d, .inl ⟨d, hd, rfl⟩⟩).1 ⟨d.2, rfl⟩ with h | h
    · exact congrArg y h.symm
    · exact (congrArg y h.symm).trans (hy d.1).symm
  have hn (d : D.Dart) : regionAt D (D.nextCorner d) = regionAt D d :=
    regionAt_eq_iff.2 ⟨-1, by simp⟩
  have hadj (c c' : D.Crossing) (h : D.Adj c c') :
      y (regionAt D (c, whiteDart χ c)) = y (regionAt D (c', whiteDart χ c')) := by
    obtain ⟨i, rfl⟩ := h
    cases hi : χ.1 (c, i)
    · rw [← hc (c, i) hi, ← hn]
      exact hc _ ((χ.2.1 _).trans hi)
    · have he : χ.1 (D.edge (c, i)) = false := by rw [χ.2.2, hi]; rfl
      have h : D.nextCorner (D.edge (c, i)) = (c, i + 1) := congrArg D.rot (D.edge_edge (c, i))
      have hw : χ.1 (c, i + 1) = false := by rw [← h, χ.2.1, he]
      have hr := hn (D.edge (c, i))
      rw [h] at hr
      exact (hc _ hw).symm.trans ((congrArg y hr).trans (hc _ he))
  obtain ⟨d, hd, hr⟩ | ⟨j, hr⟩ := r.2 <;> obtain ⟨e, he, hs⟩ | ⟨k, hs⟩ := s.2
  rotate_left
  · exact (Fin.cast (hD.loops_eq_zero_and_reflTransGen d.1).1 k).elim0
  · exact (Fin.cast (hD.loops_eq_zero_and_reflTransGen e.1).1 j).elim0
  · have h : D.loops ≤ 1 := by
      rcases hD with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
    rw [← hr, ← hs, Fin.ext (by omega : (j : ℕ) = k)]
  rw [← hr, ← hs, hc d hd, hc e he]
  generalize e.1 = c, (hD.loops_eq_zero_and_reflTransGen d.1).2 e.1 = h
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hadj _ _ h)

/-- If all incidence numbers have one sign and the diagram is connected, the Goeritz matrix is
definite. -/
theorem posDef_smul (hD : D.IsConnected) {ε : ℤ} (hε : ∀ c, 0 < ε * incidenceNumber D χ c)
    (r₀ : WhiteRegion D χ) : ((ε : ℝ) • (goeritzMatrix D χ r₀).map (Int.cast : ℤ → ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext r s
    simp only [conjTranspose_apply, Matrix.smul_apply, map_apply, goeritzMatrix, submatrix_apply,
      star_trivial]
    rw [← isSymm.apply]
  let y : Region D → ℝ := fun r =>
    if h : ∃ h, (⟨r, h⟩ : WhiteRegion D χ) ≠ r₀ then x ⟨⟨r, h.1⟩, h.2⟩ else 0
  have hy0 : y r₀.1 = 0 := dif_neg fun h => h.2 rfl
  have hyx (r : {r // r ≠ r₀}) : y r.1.1 = x r := dif_pos ⟨r.1.2, r.2⟩
  have hsum (f : WhiteRegion D χ → ℝ) (hf : f r₀ = 0) : ∑ r, f r = ∑ r : {r // r ≠ r₀}, f r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hf, zero_add]
    exact Finset.sum_subtype _ (fun s => by simp) f
  have h := dotProduct_mulVec (χ := χ) y
  have h' : (fun r : WhiteRegion D χ => y r.1) ⬝ᵥ
      ((unreducedGoeritzMatrix D χ).map (Int.cast : ℤ → ℝ) *ᵥ fun r => y r.1) =
      star x ⬝ᵥ ((goeritzMatrix D χ r₀).map (Int.cast : ℤ → ℝ) *ᵥ x) := by
    simp only [dotProduct, mulVec, star_trivial]
    rw [hsum _ (by rw [hy0, zero_mul])]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hyx, hsum _ (by rw [hy0, mul_zero])]
    simp only [hyx, map_apply, goeritzMatrix, submatrix_apply]
  have hε' (c : D.Crossing) : (0 : ℝ) < ε * incidenceNumber D χ c := by exact_mod_cast hε c
  rw [smul_mulVec, dotProduct_smul, ← h', h, smul_eq_mul, Finset.mul_sum]
  simp only [← mul_assoc]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun c _ => mul_nonneg (hε' c).le (sq_nonneg _))
    fun h0 => hx ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => mul_nonneg (hε' c).le
    (sq_nonneg _)).1 h0.symm
  ext r
  rw [← hyx, eq_of_connected (y := y) hD (fun c => ?_) r.1 r₀, hy0]
  · rfl
  · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 (hz c (Finset.mem_univ c))).resolve_left (hε' c).ne'))

/-! ### The Goeritz matrix -/

/-- The signature of the Goeritz matrix does not depend on the region that is left out. -/
theorem signature_goeritzMatrix (r₀ : WhiteRegion D χ) :
    ((goeritzMatrix D χ r₀).map (Int.cast : ℤ → ℝ)).signature = goeritzSignature D χ :=
  signature_submatrix r₀

/-- A crossing has incidence number `1` exactly when its black corners lie on the left of the
incoming and on the right of the outgoing over strand. -/
theorem incidenceNumber_eq_one_iff (c : D.Crossing) :
    incidenceNumber D χ c = 1 ↔ ∀ i, χ.1 (c, i) = true → D.isOver (c, i) = false := by
  rw [← isPositiveEdge_iff, incidenceNumber]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The incidence numbers of the mirror image are the negatives. -/
theorem incidenceNumber_mirror (c : D.Crossing) :
    incidenceNumber D.mirror ⟨χ.1, χ.2⟩ c = -incidenceNumber D χ c := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ k, f (k + 1) = !f k) → (∀ k, g (k + 1) = !g k) →
      ((∀ i, f i = true → (!g i) = false) ↔ ¬ ∀ i, f i = true → g i = false) := by decide
  have h := key (fun k => χ.1 (c, k)) (fun k => D.isOver (c, k))
    (fun k => D.checkerboard_rot χ.2.1 χ.2.2 (c, k)) (D.isOver_rot c)
  have h' : IsPositiveEdge D.mirror χ.1 c ↔ ¬ IsPositiveEdge D χ c := by
    rw [isPositiveEdge_iff (D := D), ← h]
    exact isPositiveEdge_iff (D := D.mirror) (χ := χ.1) c
  unfold incidenceNumber
  by_cases hc : IsPositiveEdge D χ c
  · rw [if_pos hc, if_neg (h'.not.2 (not_not.2 hc))]
  · rw [if_neg hc, if_pos (h'.2 hc), neg_neg]

/-- The matrix of the mirror image is the negative. -/
theorem unreducedGoeritzMatrix_mirror :
    unreducedGoeritzMatrix D.mirror ⟨χ.1, χ.2⟩ = -unreducedGoeritzMatrix D χ := by
  have h (r s : Region D) :
      sharedIncidence D.mirror ⟨χ.1, χ.2⟩ r s = -sharedIncidence D χ r s := by
    unfold sharedIncidence
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => incidenceNumber_mirror (D := D) (χ := χ) c
  refine Matrix.ext fun (r s : WhiteRegion D χ) => ?_
  change (if r = s then ∑ t : WhiteRegion D χ with t ≠ r, sharedIncidence D.mirror _ r.1 t.1
    else -sharedIncidence D.mirror _ r.1 s.1) = -unreducedGoeritzMatrix D χ r s
  simp only [h, Finset.sum_neg_distrib]
  exact (apply_ite Neg.neg _ _ _).symm

/-- The signature of the mirror image is the negative. -/
theorem goeritzSignature_mirror :
    goeritzSignature D.mirror ⟨χ.1, χ.2⟩ = -goeritzSignature D χ := by
  have h : (unreducedGoeritzMatrix D.mirror ⟨χ.1, χ.2⟩).map (Int.cast : ℤ → ℝ) =
      -(unreducedGoeritzMatrix D χ).map (Int.cast : ℤ → ℝ) :=
    (congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) unreducedGoeritzMatrix_mirror).trans
      (Matrix.ext fun _ _ => Int.cast_neg _)
  exact (congrArg signature h).trans (signature_neg _)

/-- The Goeritz matrix of a connected diagram is positive definite if all incidence numbers
are `1`. -/
theorem goeritzSignature_of_pos (hD : D.IsConnected)
    (hμ : ∀ c, incidenceNumber D χ c = 1) (r₀ : WhiteRegion D χ) :
    goeritzSignature D χ = Fintype.card (WhiteRegion D χ) - 1 := by
  have h := posDef_smul hD (χ := χ) (ε := 1) (fun c => by rw [hμ]; exact one_pos) r₀
  rw [Int.cast_one, one_smul, ← neg_neg (Matrix.map _ _)] at h
  have h' := signature_of_negDef h
  rw [signature_neg, neg_inj, signature_goeritzMatrix] at h'
  rw [h', Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨r₀⟩), Nat.cast_one]

/-- The Goeritz matrix of a connected diagram is negative definite if all incidence numbers
are `-1`. -/
theorem goeritzSignature_of_neg (hD : D.IsConnected)
    (hμ : ∀ c, incidenceNumber D χ c = -1) (r₀ : WhiteRegion D χ) :
    goeritzSignature D χ = 1 - Fintype.card (WhiteRegion D χ) := by
  have h := posDef_smul hD (χ := χ) (ε := -1) (fun c => by rw [hμ]; exact one_pos) r₀
  rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul] at h
  rw [← signature_goeritzMatrix r₀, signature_of_negDef h, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨r₀⟩), Nat.cast_one, neg_sub]

/-- The crossings of the right-handed trefoil have incidence number `-1` if the regions with two
corners are white, and `1` if they are black. -/
theorem incidenceNumber_trefoilRight (c : trefoilRight.Crossing) :
    incidenceNumber trefoilRight ⟨trefoilRight.isOver, by decide⟩ c = -1 ∧
      incidenceNumber trefoilRight ⟨fun d => !trefoilRight.isOver d, by decide⟩ c = 1 := by
  revert c
  decide

/-! ### The formula of Gordon and Litherland for the signature of a link -/

/-- The signature of the Goeritz matrix minus the sum of the incidence numbers of the crossings of
type II, where the incidence number is the sign of the crossing: the signature of the link. -/
noncomputable def linkSignature (D : PD) (o : D.Orientation)
    (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ}) : ℤ :=
  goeritzSignature D χ - ∑ c with D.sign o c = incidenceNumber D χ c, incidenceNumber D χ c

/-- The right-handed trefoil has signature `-2`, from both colourings. -/
theorem linkSignature_trefoilRight
    (χ : {χ : trefoilRight.Dart → Bool // trefoilRight.IsCheckerboardColouring χ}) :
    linkSignature trefoilRight trefoilRightO χ = -2 := by
  obtain rfl | rfl :=
    eq_or_eq_complementaryColouring ⟨trefoilRight.isOver, by decide⟩ (by decide) χ
  · rw [linkSignature, goeritzSignature_of_neg (by decide) (by decide)
      ⟨regionAt _ ((0 : Fin 3), 1), by decide⟩]
    decide +kernel
  · rw [linkSignature, goeritzSignature_of_pos (by decide) (by decide)
      ⟨regionAt _ ((0 : Fin 3), 0), by decide⟩]
    decide +kernel

/-- The Hopf link has signature `-1` or `1`, depending on the directions of its components, from
both colourings. -/
theorem linkSignature_hopf (χ : {χ : hopf.Dart → Bool // hopf.IsCheckerboardColouring χ}) :
    linkSignature hopf hopfPosO χ = -1 ∧ linkSignature hopf hopfNegO χ = 1 := by
  obtain rfl | rfl := eq_or_eq_complementaryColouring ⟨hopf.isOver, by decide⟩ (by decide) χ
  · rw [linkSignature, linkSignature, goeritzSignature_of_neg (by decide) (by decide)
      ⟨regionAt _ ((0 : Fin 2), 0), by decide⟩]
    decide +kernel
  · rw [linkSignature, linkSignature, goeritzSignature_of_pos (by decide) (by decide)
      ⟨regionAt _ ((0 : Fin 2), 1), by decide⟩]
    decide +kernel

/-- The figure-eight knot has signature `0`, although its Goeritz matrices are definite. -/
theorem linkSignature_figureEight
    (χ : {χ : figureEight.Dart → Bool // figureEight.IsCheckerboardColouring χ}) :
    linkSignature figureEight figureEightO χ = 0 := by
  obtain rfl | rfl :=
    eq_or_eq_complementaryColouring ⟨figureEight.isOver, by decide⟩ (by decide) χ
  · rw [linkSignature, goeritzSignature_of_neg (by decide) (by decide)
      ⟨regionAt _ ((0 : Fin 4), 0), by decide⟩]
    decide +kernel
  · rw [linkSignature, goeritzSignature_of_pos (by decide) (by decide)
      ⟨regionAt _ ((0 : Fin 4), 1), by decide⟩]
    decide +kernel

/-- The unknot drawn with one crossing has signature `0`, from both colourings; in one of them
both white corners at the crossing lie in one region. -/
theorem linkSignature_kink
    (χ : {χ : kinkPos.Dart → Bool // kinkPos.IsCheckerboardColouring χ}) :
    linkSignature kinkPos kinkPosO χ = 0 := by
  obtain rfl | rfl := eq_or_eq_complementaryColouring ⟨kinkPos.isOver, by decide⟩ (by decide) χ
  · rw [linkSignature, goeritzSignature_of_neg (by decide) (by decide)
      ⟨regionAt _ ((0 : Fin 1), 0), by decide⟩]
    decide +kernel
  · rw [linkSignature, goeritzSignature_of_pos (by decide) (by decide)
      ⟨regionAt _ ((0 : Fin 1), 1), by decide⟩]
    decide +kernel

/-- The determinant of the Goeritz matrix is that of the link, up to sign: `1`, `2`, `3` and `5` for
the unknot, the Hopf link, the trefoil and the figure-eight knot. -/
theorem det_goeritzMatrix :
    |(goeritzMatrix kinkPos ⟨kinkPos.isOver, by decide⟩
      ⟨regionAt _ ((0 : Fin 1), 0), by decide⟩).det| = 1 ∧
    |(goeritzMatrix hopf ⟨hopf.isOver, by decide⟩
      ⟨regionAt _ ((0 : Fin 2), 0), by decide⟩).det| = 2 ∧
    |(goeritzMatrix trefoilLeft ⟨trefoilLeft.isOver, by decide⟩
      ⟨regionAt _ ((0 : Fin 3), 0), by decide⟩).det| = 3 ∧
    |(goeritzMatrix trefoilRight ⟨trefoilRight.isOver, by decide⟩
      ⟨regionAt _ ((0 : Fin 3), 1), by decide⟩).det| = 3 ∧
    |(goeritzMatrix figureEight ⟨figureEight.isOver, by decide⟩
      ⟨regionAt _ ((0 : Fin 4), 0), by decide⟩).det| = 5 := by
  decide +kernel

/-- Two circles, one of them on top of the other, form an unlink, whose determinant is `0`: they
meet at two crossings with opposite incidence numbers. -/
theorem det_goeritzMatrix_stacked :
    (goeritzMatrix stacked ⟨fun d => decide (d.2 = 1 ∨ d.2 = 3), by decide⟩
      ⟨regionAt _ ((0 : Fin 2), 0), by decide⟩).det = 0 := by
  decide +kernel

/-! ### Components without crossings -/

/-- The white disc in a component without crossings. -/
def disc (χ : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ}) (j : Fin D.loops) :
    WhiteRegion D χ :=
  ⟨loopSide D j false, .inr ⟨j, rfl⟩⟩

/-- The disc meets no crossing. -/
theorem unreducedGoeritzMatrix_disc (j : Fin D.loops) (r : WhiteRegion D χ) :
    unreducedGoeritzMatrix D χ (disc χ j) r = 0 := by
  rw [apply_eq_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  have h (i : ZMod 4) : regionAt D (c, i) ≠ (disc χ j).1 := regionAt_ne_loopSide _ _ _
  rw [ends, if_neg (h _), if_neg (h _), sub_self, zero_mul, mul_zero]

/-- The diagram of the unknot without crossings has one white region, so its Goeritz matrix is
empty, and the determinant is `1`. -/
theorem det_goeritzMatrix_loops
    (χ : {χ : (HomflyExample.loops 1).Dart → Bool // PD.IsCheckerboardColouring _ χ})
    (r₀ : WhiteRegion (HomflyExample.loops 1) χ) :
    (goeritzMatrix (HomflyExample.loops 1) χ r₀).det = 1 := by
  have : IsEmpty {r // r ≠ r₀} := ⟨fun r => r.2 ?_⟩
  · exact det_isEmpty
  · obtain ⟨d, -⟩ | ⟨j, hj⟩ := r.1.2
    · exact d.1.elim0
    · obtain ⟨d, -⟩ | ⟨k, hk⟩ := r₀.2
      · exact d.1.elim0
      · exact Subtype.ext (hj.symm.trans ((congrArg (loopSide _ · false)
          (Subsingleton.elim (α := Fin 1) j k)).trans hk))

/-- A separate circle makes the determinant `0`. -/
theorem det_goeritzMatrix_of_loop (j : Fin D.loops)
    {r₀ r : WhiteRegion D χ} (hr : r ≠ r₀) [Fintype {r // r ≠ r₀}] [DecidableEq {r // r ≠ r₀}] :
    (goeritzMatrix D χ r₀).det = 0 := by
  by_cases h : disc χ j = r₀
  · refine exists_mulVec_eq_zero_iff.1 ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨r, hr⟩), ?_⟩
    ext s
    have h0 : unreducedGoeritzMatrix D χ r₀ s.1 = 0 :=
      h ▸ unreducedGoeritzMatrix_disc j s.1
    have hs := sum_row s.1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), ← isSymm.apply, h0, zero_add] at hs
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply]
    rw [← hs]
    exact (Finset.sum_subtype _ (fun t => by simp) fun t => unreducedGoeritzMatrix D χ s.1 t).symm
  · exact det_eq_zero_of_row_eq_zero (⟨disc χ j, h⟩ : {r // r ≠ r₀})
      fun s => unreducedGoeritzMatrix_disc j s.1

end Published3.LinkDiagram.GoeritzMatrixSanity
