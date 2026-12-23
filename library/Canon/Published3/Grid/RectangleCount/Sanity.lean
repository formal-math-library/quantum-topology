import Canon.Grid.Complex
import Canon.Grid.MinusHomology
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Grid.TwoGridSign
import Canon.Lemmas.Grid.UnknotTwo
import Canon.Published3.Grid.RectangleCount

/-!
# Tests for the counts of rectangles

* Without a condition the count is the differential of the grid complex, and for the rectangles
  without `X` that of its graded object.  The rectangles with a property and those without it make
  up all rectangles.
* The rectangles that contain a given `X` give a homotopy between the multiplications by two
  variables, and those that contain this `X` alone do so on the graded object, where they lower the
  gradings by one.
* Values on the smallest diagram of the unknot.
-/

namespace Published3.Grid.RectangleCountSanity

open _root_.Grid

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)

/-- The count of all empty rectangles is the one of the grid complex. -/
theorem rectangleCount_true : rectangleCount G k S (fun _ => True) = G.differential k S := by
  simp only [rectangleCount, and_true]
  rfl

/-- For a sign assignment this is the differential of the grid complex. -/
theorem rectangleCount_true_eq_gridDifferential (T : SignAssignment n) :
    rectangleCount G k T.sign (fun _ => True) = G.gridDifferential k T.sign := by
  rw [rectangleCount_true, Diagram.gridDifferential,
    if_pos (show IsSignFunction k T.sign from Or.inr ⟨T, rfl⟩)]

/-- The count of the empty rectangles without `X` is the one of the graded object of the grid
complex. -/
theorem rectangleCount_eq_gradedDifferential :
    rectangleCount G k S (fun r => ∀ i, r.chain (i, G.X i) = 0) = G.gradedDifferential k S :=
  rfl

/-- The rectangles with a property and those without it make up all rectangles. -/
theorem rectangleCount_add_not (P : RectB n → Prop) [DecidablePred P] :
    rectangleCount G k S P + rectangleCount G k S (fun r => ¬ P r) = G.differential k S := by
  rw [← rectangleCount_true]
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [rectangleCount, LinearMap.comp_apply, LinearMap.add_apply, Finsupp.lsingle_apply,
    Finsupp.linearCombination_single, one_smul, and_true, ← Finset.filter_filter]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- The count of rectangles on a multiple of a grid state. -/
theorem rectangleCount_single (P : RectB n → Prop) [DecidablePred P] (x : State n)
    (p : MvPolynomial (Fin n) k) :
    rectangleCount G k S P (Finsupp.single x p) =
      ∑ r : EmptyRectB n with r.src = x, (if P r.rect then 1 else 0 : ℤ) •
        (Finsupp.single r.tgt (p * (((S r : ℤ) : MvPolynomial (Fin n) k) *
          G.chainMonomial k r.rect.chain)) : State n →₀ MvPolynomial (Fin n) k) := by
  rw [rectangleCount, Finsupp.linearCombination_single, Finset.smul_sum, ← Finset.filter_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ite_smul, one_smul, zero_smul, Finsupp.smul_single, smul_eq_mul]
  rfl

variable {S}

/-- Two counts, one after the other and in both orders, if a number `w` that is given for all
two-chains tells for how many of the two orders a pair of rectangles is counted: the pairs cancel
but for the annuli. -/
theorem comp_add_comp (hS : IsSignFunction k S) (hn : 2 ≤ n) (P Q : RectB n → Prop)
    [DecidablePred P] [DecidablePred Q] (w : (Fin n × Fin n → ℤ) → ℤ)
    (hw : ∀ r₁ r₂ : EmptyRectB n, w (juxt r₁ r₂) =
      (if P r₁.rect then 1 else 0) * (if Q r₂.rect then 1 else 0) +
        (if Q r₁.rect then 1 else 0) * (if P r₂.rect then 1 else 0)) (x : State n) :
    rectangleCount G k S Q (rectangleCount G k S P (Finsupp.single x 1)) +
        rectangleCount G k S P (rectangleCount G k S Q (Finsupp.single x 1)) =
      Finsupp.single x (∑ i, (w (fun p => if p.2 = i then 1 else 0) • MvPolynomial.X (G.O.symm i) -
        w (fun p => if p.1 = i then 1 else 0) • MvPolynomial.X i)) := by
  have hS' : (∀ m : State n →₀ MvPolynomial (Fin n) k, m + m = 0) ∨
      ∃ T : SignAssignment n, T.sign = S := by
    rcases hS with h2 | hT
    · refine Or.inl fun m => ?_
      have h2' : (2 : MvPolynomial (Fin n) k) = 0 := by
        rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := k)) 2, h2, map_zero]
      rw [← two_smul (MvPolynomial (Fin n) k) m, h2', zero_smul]
    · exact Or.inr hT
  have key := sum_juxt_of_add_self_or_signAssignment S hS' (fun ch z => w ch •
    (Finsupp.single z (G.chainMonomial k ch) : State n →₀ MvPolynomial (Fin n) k)) x
  rw [rectangleCount_single, rectangleCount_single, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => ?_) (key.trans ?_)
  · rw [map_zsmul, map_zsmul, rectangleCount_single, rectangleCount_single, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have h : (Finsupp.single r₂.tgt (1 * (((S r₁ : ℤ) : MvPolynomial (Fin n) k) *
        G.chainMonomial k r₁.rect.chain) * (((S r₂ : ℤ) : MvPolynomial (Fin n) k) *
          G.chainMonomial k r₂.rect.chain)) : State n →₀ MvPolynomial (Fin n) k) =
        ((S r₁ * S r₂ : ℤˣ) : ℤ) • Finsupp.single r₂.tgt (G.chainMonomial k r₁.rect.chain *
          G.chainMonomial k r₂.rect.chain) := by
      rw [Finsupp.smul_single, zsmul_eq_mul, Units.val_mul, Int.cast_mul, one_mul, mul_mul_mul_comm]
    rw [h, hw, G.chainMonomial_juxt]
    simp only [smul_smul, ← add_smul]
    congr 1
    ring
  · have hh (i : Fin n) : hAnnulus i (finRotate n i) = fun p => if p.2 = i then 1 else 0 :=
      funext fun p => hAnnulus_finRotate_apply hn i p
    have hv (i : Fin n) : vAnnulus i (finRotate n i) = fun p => if p.1 = i then 1 else 0 :=
      funext fun p => vAnnulus_finRotate_apply hn i p
    rw [← Finsupp.singleAddHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [G.chainMonomial_hAnnulus k hn, G.chainMonomial_vAnnulus k hn, hh, hv,
      Finsupp.singleAddHom_apply, Finsupp.single_sub, Finsupp.smul_single, Finsupp.smul_single]

/-- **The homotopy between two variables.**  For the signs of a sign assignment, and for any signs
when `2 = 0` in the ring of coefficients, the count of the empty rectangles that contain the `X` of
column `j` is a chain homotopy between multiplication by the variable of the `O` in the row of this
`X` and multiplication by the variable of the `O` in its column. -/
theorem differential_comp_add_comp_differential (hS : IsSignFunction k S) (j : Fin n) :
    G.differential k S ∘ₗ rectangleCount G k S (fun r => r.chain (j, G.X j) = 1) +
        rectangleCount G k S (fun r => r.chain (j, G.X j) = 1) ∘ₗ G.differential k S =
      (MvPolynomial.X (G.O.symm (G.X j)) - MvPolynomial.X j : MvPolynomial (Fin n) k) •
        LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have key := comp_add_comp G k hS (G.two_le_of_column j) (fun r => r.chain (j, G.X j) = 1)
    (fun _ => True) (fun ch => ch (j, G.X j)) (fun r₁ r₂ => by
      rcases r₁.rect.chain_eq_zero_or_eq_one (j, G.X j) with h₁ | h₁ <;>
        rcases r₂.rect.chain_eq_zero_or_eq_one (j, G.X j) with h₂ | h₂ <;> simp [juxt, h₁, h₂]) x
  rw [rectangleCount_true] at key
  refine key.trans ?_
  simp [Finset.sum_sub_distrib]

/-- Two rectangles, one after the other, contain the `X` of column `j` once and no other `X` exactly
when one of them contains this `X` alone and the other one contains no `X`. -/
theorem ite_juxt (j : Fin n) (r₁ r₂ : EmptyRectB n) :
    (if ∀ i, juxt r₁ r₂ (i, G.X i) = if i = j then 1 else 0 then 1 else 0 : ℤ) =
      (if ∀ i, r₁.rect.chain (i, G.X i) = if i = j then 1 else 0 then 1 else 0) *
          (if ∀ i, r₂.rect.chain (i, G.X i) = 0 then 1 else 0) +
        (if ∀ i, r₁.rect.chain (i, G.X i) = 0 then 1 else 0) *
          (if ∀ i, r₂.rect.chain (i, G.X i) = if i = j then 1 else 0 then 1 else 0) := by
  simp only [juxt, Pi.add_apply]
  by_cases c : ∀ i, r₁.rect.chain (i, G.X i) = 0
  · have h : ¬ ∀ i, r₁.rect.chain (i, G.X i) = if i = j then 1 else 0 := fun h => by
      simpa [c j] using h j
    rw [if_neg h, if_pos c, zero_mul, zero_add, one_mul]
    simp only [c, zero_add]
  · have h : (∀ i, r₁.rect.chain (i, G.X i) + r₂.rect.chain (i, G.X i) = if i = j then 1 else 0) ↔
        (∀ i, r₁.rect.chain (i, G.X i) = if i = j then 1 else 0) ∧
          ∀ i, r₂.rect.chain (i, G.X i) = 0 := by
      have h₁ (i : Fin n) := r₁.rect.chain_nonneg (i, G.X i)
      have h₂ (i : Fin n) := r₂.rect.chain_nonneg (i, G.X i)
      refine ⟨fun h => ?_, fun h i => by rw [h.1, h.2, add_zero]⟩
      have hne (i : Fin n) (hi : i ≠ j) : r₁.rect.chain (i, G.X i) = 0 ∧
          r₂.rect.chain (i, G.X i) = 0 := by
        have := h i
        rw [if_neg hi] at this
        exact ⟨by linarith [h₁ i, h₂ i], by linarith [h₁ i, h₂ i]⟩
      have hj : r₁.rect.chain (j, G.X j) = 1 := by
        refine (r₁.rect.chain_eq_zero_or_eq_one _).resolve_left fun hj => c fun i => ?_
        obtain rfl | hi := eq_or_ne i j
        · exact hj
        · exact (hne i hi).1
      refine ⟨fun i => ?_, fun i => ?_⟩ <;> obtain rfl | hi := eq_or_ne i j
      · rw [hj, if_pos rfl]
      · rw [(hne i hi).1, if_neg hi]
      · have := h i
        rw [if_pos rfl] at this
        linarith
      · exact (hne i hi).2
    rw [if_neg c, zero_mul, add_zero, ite_zero_mul_ite_zero]
    exact if_congr h (mul_one 1).symm rfl

/-- **The homotopy on the graded object.**  The count of the empty rectangles that contain the `X`
of column `j` and no other `X` is a homotopy between the multiplications by the same two variables
on the associated graded object of the grid complex. -/
theorem gradedDifferential_comp_add_comp_gradedDifferential (hS : IsSignFunction k S) (j : Fin n) :
    G.gradedDifferential k S ∘ₗ
          rectangleCount G k S (fun r => ∀ i, r.chain (i, G.X i) = if i = j then 1 else 0) +
        rectangleCount G k S (fun r => ∀ i, r.chain (i, G.X i) = if i = j then 1 else 0) ∘ₗ
          G.gradedDifferential k S =
      (MvPolynomial.X (G.O.symm (G.X j)) - MvPolynomial.X j : MvPolynomial (Fin n) k) •
        LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  have key := comp_add_comp G k hS (G.two_le_of_column j)
    (fun r => ∀ i, r.chain (i, G.X i) = if i = j then 1 else 0)
    (fun r => ∀ i, r.chain (i, G.X i) = 0)
    (fun ch => if ∀ i, ch (i, G.X i) = if i = j then 1 else 0 then 1 else 0) (ite_juxt G j) x
  have h1 (i : Fin n) : (∀ l, (if G.X l = i then (1 : ℤ) else 0) = if l = j then 1 else 0) ↔
      i = G.X j := by
    constructor
    · intro h
      by_contra hi
      simpa [Ne.symm hi] using h j
    · rintro rfl l
      simp
  have h2 (i : Fin n) : (∀ l, (if l = i then (1 : ℤ) else 0) = if l = j then 1 else 0) ↔
      i = j := by
    constructor
    · intro h
      by_contra hi
      simpa [Ne.symm hi] using h j
    · rintro rfl l
      rfl
  refine key.trans ?_
  simp [Finset.sum_sub_distrib, h1, h2]

/-- **The bidegree.** The count of the empty rectangles that contain the `X` of column `j` and no
other `X` lowers the Maslov grading by one and the Alexander grading of the component of this `X` by
one; it keeps the other Alexander gradings. -/
theorem mem_bigradedPiece (j : Fin n) {d : ℤ} {s : G.Component → ℚ}
    {c : State n →₀ MvPolynomial (Fin n) k} (hc : c ∈ G.bigradedPiece k d s) :
    rectangleCount G k S (fun r => ∀ i, r.chain (i, G.X i) = if i = j then 1 else 0) c ∈
      G.bigradedPiece k (d - 1) (s - Pi.single (G.comp j) 1) := by
  unfold Grid.Diagram.bigradedPiece at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hx, rfl⟩ := hc
    rw [rectangleCount, Finsupp.linearCombination_single, Finset.smul_sum]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨hsrc, hX⟩ := (Finset.mem_filter.1 hr).2
    rw [Finsupp.smul_single, smul_eq_mul, mul_left_comm, ← zsmul_eq_mul, ← Finsupp.smul_single]
    refine zsmul_mem ?_ _
    refine Submodule.subset_span ⟨r.tgt, m + Finsupp.equivFunOnFinite.symm fun i =>
      (r.rect.chain (i, G.O i)).toNat, ?_, ?_⟩
    · have hO : ∀ i, (((r.rect.chain (i, G.O i)).toNat : ℕ) : ℤ) = r.rect.chain (i, G.O i) :=
        fun i => Int.toNat_of_nonneg (r.rect.chain_nonneg _)
      have hM := G.maslov_src r
      rw [hsrc] at hM
      refine Prod.ext ?_ (funext fun k => ?_)
      · have h1 := congrArg Prod.fst hx
        change G.maslov r.tgt - 2 * ∑ i, _ = d - 1
        change G.maslov x - 2 * ∑ i, _ = d at h1
        rw [← h1, hM]
        simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Nat.cast_add,
          Finset.sum_add_distrib, hO]
        ring
      · have h1 := congrFun (congrArg Prod.snd hx) k
        have hA := G.alexander_src_sub_tgt r k
        rw [hsrc] at hA
        change G.alexander r.tgt k - ∑ i ∈ G.columns k, _ = s k - _
        change G.alexander x k - ∑ i ∈ G.columns k, _ = s k at h1
        have h2 : ∑ i ∈ G.columns k, (if i = j then (1 : ℚ) else 0) =
            (Pi.single (G.comp j) 1 : G.Component → ℚ) k := by
          rw [Finset.sum_ite_eq', Pi.single_apply]
          exact if_congr (G.mem_columns.trans eq_comm) rfl rfl
        have hO' : ∀ i, (((r.rect.chain (i, G.O i)).toNat : ℕ) : ℚ) = r.rect.chain (i, G.O i) :=
          fun i => by rw [← Int.cast_natCast, hO i]
        simp only [hX] at hA
        push_cast at hA
        rw [Finset.sum_sub_distrib, h2] at hA
        simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Nat.cast_add,
          Finset.sum_add_distrib, hO']
        linarith
    · rw [uMonomial]
      simp only [oMultiplicity]
      rw [Grid.prod_X_pow_eq_monomial_fun, MvPolynomial.monomial_mul, mul_one]
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a c _ hc =>
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a c, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ hc

/-- The cell of the `X` of column `0` of the `2 × 2` diagram of the unknot, as an empty rectangle
from the transposition to the identity state. -/
def xCell : EmptyRectB 2 := ⟨Equiv.swap 0 1, 1, ⟨0, 1, 1, 0, by decide, by decide⟩, by decide,
  by decide, by decide, by decide, by decide, by decide⟩

/-- An empty rectangle that leaves the transposition and contains the `X` of column `0` of the
`2 × 2` diagram of the unknot is the cell of this `X`. -/
theorem eq_xCell_iff (r : EmptyRectB 2) : r = xCell ↔
    r.src = Equiv.swap 0 1 ∧ r.rect.chain (0, Diagram.unknotTwo.X 0) = 1 := by
  constructor
  · rintro rfl
    decide
  · intro h
    have h1 : r.rect.left = 0 ∧ r.rect.right = 1 := by
      revert r
      decide
    exact EmptyRectB.ext_cols h.1 h1.1 h1.2

/-- Value. On the smallest diagram of the unknot the only empty rectangle with the `X` of column `0`
is the cell of this `X`. It leads from the state at the `X`s to the state at the `O`s, contains no
`O`, and is counted with its sign. -/
theorem rectangleCount_unknotTwo_swap :
    rectangleCount Diagram.unknotTwo ℤ (fun _ => -1)
        (fun r => r.chain (0, Diagram.unknotTwo.X 0) = 1) (Finsupp.single (Equiv.swap 0 1) 1) =
      Finsupp.single 1 (-1) := by
  have h1 : oMultiplicity Diagram.unknotTwo xCell.rect.chain = 0 := by decide
  rw [rectangleCount, Finsupp.linearCombination_single, one_smul,
    Finset.filter_congr fun r _ => (eq_xCell_iff r).symm, Finset.filter_eq', if_pos (by simp),
    Finset.sum_singleton, uMonomial, h1]
  simp [xCell]

/-- Value. The two empty rectangles that leave the state at the `O`s contain one `O` each and no
`X`. -/
theorem rectangleCount_unknotTwo_one :
    rectangleCount Diagram.unknotTwo ℤ (fun _ => 1) (fun r => ∀ i,
        r.chain (i, Diagram.unknotTwo.X i) = 0) (Finsupp.single 1 1) =
      Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  have h1 : oMultiplicity Diagram.unknotTwo (TwoGrid.rect 1 0 1 (by decide)).rect.chain =
      Pi.single 0 1 := by decide
  have h2 : oMultiplicity Diagram.unknotTwo (TwoGrid.rect 1 1 0 (by decide)).rect.chain =
      Pi.single 1 1 := by decide
  have t (a b : Fin 2) (hab : a ≠ b) : (TwoGrid.rect 1 a b hab).tgt = Equiv.swap 0 1 := by
    revert a b
    decide
  rw [rectangleCount, Finsupp.linearCombination_single, one_smul, ← Finset.filter_filter,
    TwoGrid.filter_src_eq, Finset.sum_filter, Finset.sum_pair (TwoGrid.rect_ne 1),
    if_pos (by decide), if_pos (by decide), t, t, ← Finsupp.single_add, uMonomial, uMonomial, h1,
    h2]
  simp [Fin.prod_univ_two]

end Published3.Grid.RectangleCountSanity
