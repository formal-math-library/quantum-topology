/-
Tests for the domains on a toroidal grid.
-/
import Canon.FloerAnalysis.Domain
import Canon.Grid.Rect
import Canon.Lemmas.FloerAnalysis.IND.Quarters
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Links2.TorusCrossing
import Canon.Lemmas.SymmetricProduct.Topology
import Canon.Published2.Grid.Domain
import Canon.Published2.Grid.Torus
import Canon.Published3.Grid.Multiplicity

/-!
# Tests for the domains on a toroidal grid

* Examples: a single square.
* A row or a column of squares has point measure one at every state and contains one dot of each
  colour.
* A rectangle with two corners in a state has point measure `1 / 2` there, plus one for each point
  of the state in its interior; so an empty rectangle has point measure `1 / 2` at each of its two
  states, and the Maslov function changes across it by the formula of the source.
* The point measure is that of the Heegaard diagram on the torus, for the domain as a function on
  the torus.
-/

namespace Published2.GridDomain.Sanity

open Grid HeegaardFloer Published2.TorusArcs Real Set

variable {n : ℕ}

/-- Example. On the grid of grid number three the square in the lower left corner touches two points
of the state on the diagonal and one point of the state `(0, 1)`, `(1, 2)`, `(2, 0)`; the former has
its point measure `1 / 2`, the latter `1 / 4`. -/
theorem pointMeasure_square :
    pointMeasure (n := 3) (fun p => if p = (0, 0) then 1 else 0) 1 = 1 / 2 ∧
      pointMeasure (n := 3) (fun p => if p = (0, 0) then 1 else 0) (finRotate 3) = 1 / 4 := by
  decide +kernel

/-- Example. The upper right corner of this square is the crossing `(1, 1)`; the crossing `(2, 2)`
is no corner of it. -/
theorem localMultiplicity_square :
    localMultiplicity (n := 3) (fun p => if p = (0, 0) then 1 else 0) 1 1 = 1 / 4 ∧
      localMultiplicity (n := 3) (fun p => if p = (0, 0) then 1 else 0) 2 2 = 0 := by
  decide +kernel

/-- Example. In a diagram of grid number three whose white dots lie in the rows `1`, `2`, `0` and
whose black dots are on the diagonal, the second square of the first column contains a white dot. -/
theorem counts_square :
    whiteCount (⟨finRotate 3, 1, by decide⟩ : Diagram 3)
        (fun p => if p = (0, 1) then 1 else 0) = 1 ∧
      blackCount (⟨finRotate 3, 1, by decide⟩ : Diagram 3)
        (fun p => if p = (0, 1) then 1 else 0) = 0 := by
  decide

/-- Example. Of the three points on the diagonal of the grid of grid number three, the middle one
lies in the interior of the square of side two in the lower left corner, and the first one in the
interior of the square of side two around the origin, which crosses the edges of the fundamental
square. -/
theorem interiorCount_square :
    interiorCount (⟨0, 2, 0, 2, by decide, by decide⟩ : RectB 3) 1 = 1 ∧
      interiorCount (⟨2, 1, 2, 1, by decide, by decide⟩ : RectB 3) 1 = 1 ∧
      interiorCount (⟨0, 2, 0, 2, by decide, by decide⟩ : RectB 3) (Equiv.swap 0 1) = 0 := by
  decide

/-- The numbers of white and of black dots in a domain are the sums of the multiplicities of the
`O`s and of the `X`s. -/
theorem counts_eq_sum (G : Diagram n) (D : Fin n × Fin n → ℤ) :
    whiteCount G D = ∑ i, Published3.Grid.oMultiplicity G D i ∧
      blackCount G D = ∑ i, Published3.Grid.xMultiplicity G D i :=
  ⟨rfl, rfl⟩

/-- Of the two squares of one row beside a vertical circle, a rectangle of this row contains one if
the circle carries one of its sides, both if the circle runs between its sides, and none else. -/
theorem inArc_add_inArc_sub_one [NeZero n] {a b : Fin n} (h : a ≠ b) (i : Fin n) :
    (if InArc a b i then 1 else 0) + (if InArc a b (i - 1) then 1 else 0) =
      if i = a ∨ i = b then 1 else if InOpenArc a b i then 2 else (0 : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  have hi := Fin.coe_sub_one i
  have ha := a.2
  have hb := b.2
  have hi' := i.2
  simp only [InArc, InOpenArc, Fin.le_def, Fin.lt_def, Fin.ext_iff, hi, ne_eq, Nat.succ_eq_add_one,
    h0] at h ⊢
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The local multiplicity of a rectangle at a crossing is `1` inside the rectangle, `1 / 2` on its
sides, `1 / 4` at its corners and `0` outside. -/
theorem localMultiplicity_rect [NeZero n] (r : RectB n) (i j : Fin n) :
    localMultiplicity r.chain i j =
      (if i = r.left ∨ i = r.right then 1 else if InOpenArc r.left r.right i then 2 else 0) *
        (if j = r.bottom ∨ j = r.top then 1 else if InOpenArc r.bottom r.top j then 2 else 0) /
          4 := by
  have h : ∀ i j, (r.chain (i, j) : ℚ) = (if InArc r.left r.right i then 1 else 0) *
      (if InArc r.bottom r.top j then 1 else 0) := fun i j => by
    by_cases h₁ : InArc r.left r.right i <;> by_cases h₂ : InArc r.bottom r.top j <;>
      simp [RectB.chain, h₁, h₂]
  rw [← inArc_add_inArc_sub_one r.left_ne_right, ← inArc_add_inArc_sub_one r.bottom_ne_top,
    localMultiplicity, h, h, h, h]
  ring

/-- A rectangle whose lower left and upper right corners are points of the state `x`, or whose two
other corners are, has point measure `1 / 2 + #(x ∩ Int r)` at `x`. -/
theorem pointMeasure_rect [NeZero n] (r : RectB n) (x : State n)
    (hx : x r.left = r.bottom ∧ x r.right = r.top ∨ x r.left = r.top ∧ x r.right = r.bottom) :
    pointMeasure r.chain x = 1 / 2 + interiorCount r x := by
  have hne := r.left_ne_right
  have hc : (interiorCount r x : ℚ) =
      ∑ i, if InOpenArc r.left r.right i ∧ InOpenArc r.bottom r.top (x i) then 1 else 0 := by
    rw [interiorCount, Fintype.card_subtype, Finset.sum_boole]
  have ho : ∀ a b : Fin n, ¬ InOpenArc a b a ∧ ¬ InOpenArc a b b := fun a b => by
    simp only [InOpenArc, Fin.lt_def]
    omega
  have h : ∀ i, localMultiplicity r.chain i (x i) =
      (if i = r.left ∨ i = r.right then 1 / 4 else 0) +
        if InOpenArc r.left r.right i ∧ InOpenArc r.bottom r.top (x i) then 1 else 0 := fun i => by
    rw [localMultiplicity_rect]
    by_cases hi : i = r.left ∨ i = r.right
    · have hxi : x i = r.bottom ∨ x i = r.top := by
        rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hi with rfl | rfl <;> simp [*]
      have hno : ¬ InOpenArc r.left r.right i := by
        rcases hi with rfl | rfl
        exacts [(ho _ _).1, (ho _ _).2]
      rw [if_pos hi, if_pos hi, if_pos hxi, if_neg fun h => hno h.1]
      norm_num
    · have hxi : ¬ (x i = r.bottom ∨ x i = r.top) := by
        rintro (h | h) <;> rcases hx with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> refine hi ?_
        exacts [.inl (x.injective (h.trans h₁.symm)), .inr (x.injective (h.trans h₂.symm)),
          .inr (x.injective (h.trans h₂.symm)), .inl (x.injective (h.trans h₁.symm))]
      rw [if_neg hi, if_neg hi, if_neg hxi]
      by_cases h₁ : InOpenArc r.left r.right i <;> by_cases h₂ : InOpenArc r.bottom r.top (x i) <;>
        simp only [h₁, h₂, if_true, if_false, true_and, false_and] <;> norm_num
  rw [pointMeasure, hc, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_add _ _ hne (fun i _ hi => if_neg (not_or.2 hi)) (by simp) (by simp),
    if_pos (.inl rfl), if_pos (.inr rfl)]
  norm_num

/-- An empty rectangle has no point of its states in its interior. -/
theorem interiorCount_emptyRect (r : EmptyRectB n) :
    interiorCount r.rect r.src = 0 ∧ interiorCount r.rect r.tgt = 0 := by
  simp only [interiorCount, Fintype.card_eq_zero_iff, isEmpty_subtype, not_and]
  refine ⟨r.empty, fun i hi => ?_⟩
  rw [r.agree i]
  · exact r.empty i hi
  · rintro rfl
    simp only [InOpenArc, Fin.lt_def] at hi
    omega
  · rintro rfl
    simp only [InOpenArc, Fin.lt_def] at hi
    omega

/-- An empty rectangle has point measure `1 / 2` at both of its states. -/
theorem pointMeasure_emptyRect [NeZero n] (r : EmptyRectB n) :
    pointMeasure r.rect.chain r.src = 1 / 2 ∧ pointMeasure r.rect.chain r.tgt = 1 / 2 := by
  rw [pointMeasure_rect _ _ (.inl ⟨r.src_left, r.src_right⟩),
    pointMeasure_rect _ _ (.inr ⟨r.tgt_left, r.tgt_right⟩), (interiorCount_emptyRect r).1,
    (interiorCount_emptyRect r).2]
  simp

/-- The annulus of the squares of one row, and that of the squares of one column, have point measure
one at every state and contain one white and one black dot. -/
theorem annuli [NeZero n] (G : Diagram n) (x : State n) (k : Fin n) :
    (pointMeasure (fun p => if p.2 = k then 1 else 0) x = 1 ∧
      whiteCount G (fun p => if p.2 = k then 1 else 0) = 1 ∧
      blackCount G (fun p => if p.2 = k then 1 else 0) = 1) ∧
    pointMeasure (fun p => if p.1 = k then 1 else 0) x = 1 ∧
      whiteCount G (fun p => if p.1 = k then 1 else 0) = 1 ∧
      blackCount G (fun p => if p.1 = k then 1 else 0) = 1 := by
  have h : ∀ e : Equiv.Perm (Fin n), ∑ i, (if e i = k then (1 : ℚ) else 0) = 1 := fun e => by
    rw [Equiv.sum_comp e fun i => if i = k then (1 : ℚ) else 0]
    simp
  have h' : ∀ e : Equiv.Perm (Fin n), ∑ i, (if e i = k then (1 : ℤ) else 0) = 1 := fun e => by
    rw [Equiv.sum_comp e fun i => if i = k then (1 : ℤ) else 0]
    simp
  refine ⟨⟨?_, h' G.O, h' G.X⟩, ?_, h' 1, h' 1⟩
  · have h₁ := h x
    have h₂ : ∑ i, (if x i - 1 = k then (1 : ℚ) else 0) = 1 := h (x.trans (Equiv.subRight 1))
    simp only [pointMeasure, localMultiplicity]
    push_cast
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      h₁, h₂]
    norm_num
  · have h₁ : ∑ i, (if i = k then (1 : ℚ) else 0) = 1 := h 1
    have h₂ : ∑ i, (if i - 1 = k then (1 : ℚ) else 0) = 1 := h (Equiv.subRight 1)
    simp only [pointMeasure, localMultiplicity]
    push_cast
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      h₁, h₂]
    norm_num

/-- Across an empty rectangle `r` from `x` to `y` the Maslov function changes by
`P_x(r) + P_y(r) - 2 W(r)`. -/
theorem maslov_sub_maslov [NeZero n] (G : Diagram n) (r : EmptyRectB n) :
    (G.maslov r.src : ℚ) - G.maslov r.tgt = pointMeasure r.rect.chain r.src +
      pointMeasure r.rect.chain r.tgt - 2 * whiteCount G r.rect.chain := by
  rw [(pointMeasure_emptyRect r).1, (pointMeasure_emptyRect r).2, G.maslov_src r, whiteCount]
  push_cast
  ring

/-! ### The point measure of a Heegaard diagram -/

/-- The open squares of the grid are disjoint, open, and fill the torus without the circles. -/
theorem squares_torus (n : ℕ) [NeZero n] :
    (∀ p : Fin n × Fin n, IsOpen {q : AngleTorus | q.1 ∈ arc n p.1 ∧ q.2 ∈ arc n p.2}) ∧
      (Pairwise fun p p' : Fin n × Fin n =>
        Disjoint {q : AngleTorus | q.1 ∈ arc n p.1 ∧ q.2 ∈ arc n p.2}
          {q : AngleTorus | q.1 ∈ arc n p'.1 ∧ q.2 ∈ arc n p'.2}) ∧
      ⋃ p : Fin n × Fin n, {q : AngleTorus | q.1 ∈ arc n p.1 ∧ q.2 ∈ arc n p.2} =
        ((⋃ j, range (ToroidalGrid.horizontal n j)) ∪ ⋃ i, range (ToroidalGrid.vertical n i))ᶜ := by
  refine ⟨fun p => ((isOpen_arc n p.1).preimage AngleTorus.continuous_fst).inter
    ((isOpen_arc n p.2).preimage AngleTorus.continuous_snd), fun p p' h => ?_, ?_⟩
  · refine Set.disjoint_left.2 fun q hq hq' => h (Prod.ext ?_ ?_) <;> by_contra h'
    · exact Set.disjoint_left.1 (disjoint_arc n h') hq.1 hq'.1
    · exact Set.disjoint_left.1 (disjoint_arc n h') hq.2 hq'.2
  · ext q
    have h₁ := Set.ext_iff.1 (iUnion_arc n) q.1
    have h₂ := Set.ext_iff.1 (iUnion_arc n) q.2
    simp only [mem_iUnion, mem_compl_iff, mem_range, mem_union, not_or, not_exists,
      mem_ofPred_eq, Prod.exists] at h₁ h₂ ⊢
    constructor
    · rintro ⟨i, j, hi, hj⟩
      exact ⟨fun k u hu => h₂.1 ⟨j, hj⟩ k (congrArg Prod.snd hu),
        fun k u hu => h₁.1 ⟨i, hi⟩ k (congrArg Prod.fst hu)⟩
    · rintro ⟨h, h'⟩
      obtain ⟨i, hi⟩ := h₁.2 fun k hk => h' k q.2 (Prod.ext hk rfl)
      obtain ⟨j, hj⟩ := h₂.2 fun k hk => h k q.1 (Prod.ext rfl hk)
      exact ⟨i, j, hi, hj⟩

/-- The points a quarter of a step before and after a division point of the circle lie in the two
arcs beside it. -/
theorem quarter_mem_arc {n : ℕ} [NeZero n] (i : Fin n) :
    Circle.exp (2 * π * (i + 1 / 4) / n) ∈ arc n i ∧
      Circle.exp (2 * π * (i - 1 / 4) / n) ∈ arc n (i - 1) := by
  refine ⟨⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩, ((i - 1 : Fin n) : ℕ) + 3 / 4,
    ⟨by norm_num, by norm_num⟩, (exp_eq_exp_iff (NeZero.ne n)).2 ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [Fin.coe_sub_one]
  by_cases h : i = 0
  · refine ⟨1, ?_⟩
    subst h
    push_cast
    simp
    ring
  · refine ⟨0, ?_⟩
    rw [if_neg h, Nat.cast_pred (Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 h))]
    push_cast
    ring

/-- At a crossing of the circles, the local multiplicity of a domain on the grid is the point
measure of the domain as a function on the torus which is constant on the open squares. -/
theorem pointMeasureAt_eq [NeZero n] {D : Fin n × Fin n → ℤ} {f : AngleTorus → ℤ}
    (hf : ∀ i j : Fin n, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      f (ToroidalGrid.point n (i + s) (j + t)) = D (i, j)) (i j : Fin n) :
    FloerAnalysis.pointMeasureAt (fun j => range (ToroidalGrid.horizontal n j))
      (fun i => range (ToroidalGrid.vertical n i)) f (ToroidalGrid.point n i j) =
        localMultiplicity D i j := by
  set A := ⋃ j, range (ToroidalGrid.horizontal n j)
  set B := ⋃ i, range (ToroidalGrid.vertical n i)
  obtain ⟨ho, hd, hU⟩ := squares_torus n
  have hA : ∀ q : AngleTorus, id q ∈ A ↔
      ∃ k : Fin n, Circle.exp (2 * π * k / n) = q.2 := fun q => by
    simp only [A, mem_iUnion]
    exact ⟨fun ⟨k, u, hu⟩ => ⟨k, congrArg Prod.snd hu⟩, fun ⟨k, hk⟩ => ⟨k, q.1, Prod.ext rfl hk⟩⟩
  have hB : ∀ q : AngleTorus, id q ∈ B ↔
      ∃ k : Fin n, Circle.exp (2 * π * k / n) = q.1 := fun q => by
    simp only [B, mem_iUnion]
    exact ⟨fun ⟨k, u, hu⟩ => ⟨k, congrArg Prod.fst hu⟩, fun ⟨k, hk⟩ => ⟨k, q.2, Prod.ext hk rfl⟩⟩
  have hf' : ∀ (p : Fin n × Fin n) (q : AngleTorus), q.1 ∈ arc n p.1 ∧ q.2 ∈ arc n p.2 →
      f q = D p := by
    rintro ⟨k, l⟩ ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩
    have h := hf k l (x - k) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (y - l)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rwa [add_sub_cancel, add_sub_cancel] at h
  have hc₀ : ∀ T : Set AngleTorus, IsPreconnected T → T ⊆ (A ∪ B)ᶜ →
      ∀ z ∈ T, ∀ z' ∈ T, f z = f z' := by
    intro T hT hT' z hz z' hz'
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hU.symm ▸ hT' hz)
    rw [hf' p z hp, hf' p z' (TorusArcs.connectedComponentIn_subset ho hd hU hp
      (hT.subset_connectedComponentIn hz hT' hz'))]
  obtain ⟨c, hc, hc'⟩ := exists_isCrossingChart i j Topology.IsEmbedding.id range_id hA hB
  have h : FloerAnalysis.IsCrossing (fun j => range (ToroidalGrid.horizontal n j))
    (fun i => range (ToroidalGrid.vertical n i)) (ToroidalGrid.point n i j) := ⟨c, hc⟩
  have hs := FloerAnalysis.Index.sum_quadrantPoint_eq hc₀ (Classical.choose_spec h) hc
  rw [FloerAnalysis.pointMeasureAt, dif_pos h, localMultiplicity]
  congr 1
  have hs' : ∑ k, (f (FloerAnalysis.quadrantPoint (FloerAnalysis.crossingChart h) k) : ℚ) =
    ((∑ k, f (FloerAnalysis.quadrantPoint c k) : ℤ) : ℚ) := by
    rw [← hs]
    push_cast
    rfl
  have hq : ∀ (k : ZMod 4) {x y : ℝ}, (1 + Complex.I) / 2 * Complex.I ^ k.val = ⟨x, y⟩ →
      ∀ {i' j' : Fin n}, Circle.exp (2 * π * (i + x / 2) / n) ∈ arc n i' →
        Circle.exp (2 * π * (j + y / 2) / n) ∈ arc n j' →
          f (FloerAnalysis.quadrantPoint c k) = D (i', j') := fun k x y hk i' j' hi hj => by
    rw [FloerAnalysis.quadrantPoint, hk, hc']
    exact hf' _ _ ⟨hi, hj⟩
  have hp : ∀ i : Fin n, Circle.exp (2 * π * (i + 1 / 2 / 2) / n) ∈ arc n i := fun i => by
    rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num]
    exact (quarter_mem_arc i).1
  have hm : ∀ i : Fin n, Circle.exp (2 * π * (i + -(1 / 2) / 2) / n) ∈ arc n (i - 1) := fun i => by
    rw [show (i : ℝ) + -(1 / 2) / 2 = i - 1 / 4 by ring]
    exact (quarter_mem_arc i).2
  have h₀ : ∑ k, f (FloerAnalysis.quadrantPoint c k) =
      D (i, j) + D (i - 1, j) + D (i - 1, j - 1) + D (i, j - 1) := by
    have e : ∀ g : ZMod 4 → ℤ, ∑ k, g k = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    have hv₀ : (0 : ZMod 4).val = 0 := rfl
    have hv₁ : (1 : ZMod 4).val = 1 := rfl
    have hv₂ : (2 : ZMod 4).val = 2 := rfl
    have hv₃ : (3 : ZMod 4).val = 3 := rfl
    rw [e, hq 0 (x := 1 / 2) (y := 1 / 2) ?_ (hp i) (hp j),
      hq 1 (x := -(1 / 2)) (y := 1 / 2) ?_ (hm i) (hp j),
      hq 2 (x := -(1 / 2)) (y := -(1 / 2)) ?_ (hm i) (hm j),
      hq 3 (x := 1 / 2) (y := -(1 / 2)) ?_ (hp i) (hm j)]
    · rw [hv₃, Complex.I_pow_three]
      exact Complex.ext (by simp) (by simp)
    · rw [hv₂, Complex.I_sq]
      exact Complex.ext (by simp) (by simp)
    · rw [hv₁, pow_one]
      exact Complex.ext (by simp) (by simp)
    · exact Complex.ext (by simp [hv₀]) (by simp [hv₀])
  rw [hs', h₀]
  push_cast
  rfl

/-- The point measure of a domain on the grid at a grid state is that of the domain on the torus at
the unordered tuple of the points of the state. -/
theorem pointMeasure_eq [NeZero n] {D : Fin n × Fin n → ℤ} {f : AngleTorus → ℤ}
    (hf : ∀ i j : Fin n, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      f (ToroidalGrid.point n (i + s) (j + t)) = D (i, j)) (x : State n) :
    FloerAnalysis.pointMeasure (fun j => range (ToroidalGrid.horizontal n j))
      (fun i => range (ToroidalGrid.vertical n i)) f
      (SymmetricProductSpace.mk fun i => ToroidalGrid.point n i (x i)) = pointMeasure D x := by
  rw [FloerAnalysis.pointMeasure, SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
    Multiset.map_map]
  exact Finset.sum_congr rfl fun i _ => pointMeasureAt_eq hf i (x i)

end Published2.GridDomain.Sanity
