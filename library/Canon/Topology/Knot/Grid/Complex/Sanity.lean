import Canon.Topology.Knot.Grid.Complex
import Canon.Lemmas.Grid.LegacyComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.DirectSum.Module

namespace Grid.Complex.Sanity

open Grid

/-- The generating set `S(G)` of `C⁻(G)`, Mathlib's permutations of the `n` columns, has `n!`
elements: the one-to-one correspondences between the `n` vertical and `n` horizontal circles. -/
theorem card_generators (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- A rectangle connecting `x` to `y` has `y ≠ x`: its bottom and top circles differ. -/
theorem ne_of_emptyRect {n : ℕ} {x y : Equiv.Perm (Fin n)} (r : EmptyRect x y) : y ≠ x := by
  rintro rfl
  have h := r.2.1
  unfold Rectangle.Connects at h
  exact r.1.bottom_ne_top (h.1.symm.trans h.2.2.1)

/-- The weighted rectangle sum at a generator. -/
theorem weightedRectSum_single {n : ℕ} (G : GridDiagram n) (k : Type*) [CommRing k]
    (w : ∀ x y : Equiv.Perm (Fin n), EmptyRect x y → k) (x : Equiv.Perm (Fin n)) :
    weightedRectSum G k w (Finsupp.single x 1) = ∑ y : Equiv.Perm (Fin n), ∑ᶠ r : EmptyRect x y,
      Finsupp.single y (MvPolynomial.C (w x y r) * ∏ i : Fin n, MvPolynomial.X i ^ oCount G i r.1) := by
  unfold weightedRectSum
  rw [Finsupp.linearCombination_single, one_smul]

/-- Formula (3) at a generator. -/
theorem gridBoundary_single {n : ℕ} (G : GridDiagram n) : ∀ x : Equiv.Perm (Fin n),
    Grid.gridBoundary G (Finsupp.single x 1) = ∑ y : Equiv.Perm (Fin n), ∑ᶠ r : Grid.EmptyRect x y,
      Finsupp.single y (∏ i : Fin n, MvPolynomial.X i ^ Grid.oCount G i r.1) := by
  intro x
  simp only [gridBoundary, weightedRectSum_single, map_one, one_mul]

/-- T2: `∂⁻` is the weighted rectangle sum at weight `1`. -/
theorem gridBoundary_eq_weightedRectSum {n : ℕ} (G : GridDiagram n) :
    Grid.gridBoundary G = Grid.weightedRectSum G (ZMod 2) (fun _ _ _ => 1) := rfl

/-- `∂⁻ x` has no term in `x`. -/
theorem gridBoundary_single_apply_self {n : ℕ} (G : GridDiagram n) : ∀ x : Equiv.Perm (Fin n),
    Grid.gridBoundary G (Finsupp.single x 1) x = 0 := by
  intro x
  rw [gridBoundary_single, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  refine finsum_induction (fun c : GridModule G => c x = 0) (by simp)
    (fun a b ha hb => by simp [ha, hb]) fun r => ?_
  rw [Finsupp.single_apply, if_neg (ne_of_emptyRect r)]

/-- T11: `O_i(r)` is `0` or `1`. -/
theorem oCount_le_one {n : ℕ} (G : GridDiagram n) :
    ∀ (i : Fin n) (r : Grid.Rectangle n), Grid.oCount G i r ≤ 1 := by
  intro i r
  unfold oCount
  split <;> omega

/-- `U_i · U^m x = U^{m + e_i} x`. -/
theorem X_smul_single_monomial {n : ℕ} (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ) (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) •
        Finsupp.single x (MvPolynomial.monomial m (1 : ZMod 2)) =
      Finsupp.single x (MvPolynomial.monomial (m + Finsupp.single i 1) 1) := by
  rw [Finsupp.smul_single, smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
    add_comm]

/-- The level of `U^{m + d} x` is that of `U^m x` minus `∑ d_i g(i)`. -/
theorem monomialLevel_add {n : ℕ} (G : GridDiagram n) (m d : Fin n →₀ ℕ)
    (x : Equiv.Perm (Fin n)) :
    monomialLevel G (m + d) x =
      monomialLevel G m x - ∑ i : Fin n, (d i : ℚ) • Pi.single ⟨G.componentOf i, i, rfl⟩ (1 : ℚ) := by
  simp only [monomialLevel, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_smul,
    Finset.sum_add_distrib]
  abel

/-- Multiplying by a monomial lowers the level. -/
theorem monomialLevel_add_le {n : ℕ} (G : GridDiagram n) (m d : Fin n →₀ ℕ)
    (x : Equiv.Perm (Fin n)) : monomialLevel G (m + d) x ≤ monomialLevel G m x := by
  rw [monomialLevel_add]
  refine sub_le_self _ fun k => ?_
  simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (by rw [Pi.single_apply]; split_ifs <;> norm_num)

/-- Multiplying by `U_i` lowers the level by `g(i)`. -/
theorem monomialLevel_add_single {n : ℕ} (G : GridDiagram n) (m : Fin n →₀ ℕ)
    (x : Equiv.Perm (Fin n)) (i : Fin n) :
    monomialLevel G (m + Finsupp.single i 1) x =
      monomialLevel G m x - Pi.single ⟨G.componentOf i, i, rfl⟩ 1 := by
  rw [monomialLevel_add, Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

/-- Multiplying by `U_i` lowers the Maslov degree by `2`. -/
theorem monomialMaslov_add_single {n : ℕ} (G : GridDiagram n) (m : Fin n →₀ ℕ)
    (x : Equiv.Perm (Fin n)) (i : Fin n) :
    monomialMaslov G (m + Finsupp.single i 1) x = monomialMaslov G m x - 2 := by
  have hs : ∑ j : Fin n, ((Finsupp.single i 1 : Fin n →₀ ℕ) j : ℤ) = 1 := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  simp only [monomialMaslov, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib,
    hs]
  ring

/-- Every monomial term of an element of `F_s` has level `≤ s`. -/
theorem level_le_of_mem_gridFiltration {n : ℕ} (G : GridDiagram n)
    (s : {k : G.Component // ∃ c : Fin n, G.componentOf c = k} → ℚ) {c : GridModule G}
    (hc : c ∈ gridFiltration G s) :
    ∀ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ), MvPolynomial.coeff m (c x) ≠ 0 →
      monomialLevel G m x ≤ s := by
  unfold gridFiltration at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨m', x', h, rfl⟩ := hc
    intro x m hne
    rw [Finsupp.single_apply] at hne
    split_ifs at hne with hx
    · rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with hm
      · subst hx; subst hm; exact h
      · exact absurd rfl hne
    · exact absurd (MvPolynomial.coeff_zero m) hne
  | zero => intro x m hne; exact (hne (by simp)).elim
  | add a b _ _ ha hb =>
    intro x m hne
    rw [Finsupp.add_apply, MvPolynomial.coeff_add] at hne
    by_cases h' : MvPolynomial.coeff m (a x) = 0
    · exact hb x m (by rwa [h', zero_add] at hne)
    · exact ha x m h'
  | smul p c _ hc =>
    intro x m hne
    rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul] at hne
    obtain ⟨⟨u, v⟩, huv, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have huv' : u + v = m := Finset.mem_antidiagonal.1 huv
    subst huv'
    rw [add_comm]
    exact (monomialLevel_add_le G v u x).trans (hc x v (right_ne_zero_of_mul hne'))

/-- (Definition 2.1, first bullet): `F_s ⊆ F_t` for `s ≤ t`. -/
theorem gridFiltration_mono {n : ℕ} (G : GridDiagram n) :
    ∀ s t, s ≤ t → Grid.gridFiltration G s ≤ Grid.gridFiltration G t :=
  fun _ _ hst => Submodule.span_mono fun _ ⟨m, x, h, hc⟩ => ⟨m, x, h.trans hst, hc⟩

/-- (Definition 2.1, second bullet): `U_i` sends `F_s` into `F_{s − g(i)}`. -/
theorem X_smul_mem_gridFiltration {n : ℕ} (G : GridDiagram n) :
    ∀ (i : Fin n) s c, c ∈ Grid.gridFiltration G s →
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • c ∈
        Grid.gridFiltration G (s - Pi.single ⟨G.componentOf i, i, rfl⟩ 1) := by
  intro i s c hc
  unfold gridFiltration at hc ⊢
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨m, x, h, rfl⟩ := hc
    rw [X_smul_single_monomial]
    refine Submodule.subset_span ⟨m + Finsupp.single i 1, x, ?_, rfl⟩
    rw [monomialLevel_add_single]
    exact sub_le_sub_right h _
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul p c _ hc => rw [smul_comm]; exact Submodule.smul_mem _ p hc

/-- Definition 2.1, third bullet: `F_s` is everything for all large `s`. -/
theorem gridFiltration_eventually_top {n : ℕ} (G : GridDiagram n) :
    ∃ s₀, ∀ s, s₀ ≤ s → Grid.gridFiltration G s = ⊤ := by
  refine ⟨fun k => ∑ x : Equiv.Perm (Fin n), |G.alexanderGrading x k|, fun s hs => ?_⟩
  refine eq_top_iff.2 fun c _ => ?_
  induction c using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha Submodule.mem_top) (hb Submodule.mem_top)
  | single x p =>
    rw [← Finsupp.smul_single_one]
    refine Submodule.smul_mem _ p (Submodule.subset_span ⟨0, x, fun k => ?_, ?_⟩)
    · have h0 : monomialLevel G 0 x = G.alexanderGrading x := by simp [monomialLevel]
      rw [h0]
      exact (le_abs_self _).trans ((Finset.single_le_sum
        (fun y _ => abs_nonneg (G.alexanderGrading y k)) (Finset.mem_univ x)).trans (hs k))
    · rw [MvPolynomial.monomial_zero', MvPolynomial.C_1]

/-- The level formula, at every monomial: `U^m x ∈ F_s` exactly when its level is `≤ s`. -/
theorem single_monomial_mem_gridFiltration_iff {n : ℕ} (G : GridDiagram n) :
    ∀ s m x, Finsupp.single x (MvPolynomial.monomial m (1 : ZMod 2)) ∈ Grid.gridFiltration G s ↔
      Grid.monomialLevel G m x ≤ s := by
  intro s m x
  refine ⟨fun h => level_le_of_mem_gridFiltration G s h x m ?_,
    fun h => Submodule.subset_span ⟨m, x, h, rfl⟩⟩
  rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial, if_pos rfl]
  decide

/-- `F_s` is also the `F_2`-span of the monomials of level `≤ s`. -/
theorem gridFiltration_restrictScalars {n : ℕ} (G : GridDiagram n) :
    ∀ s, (Grid.gridFiltration G s).restrictScalars (ZMod 2) = Submodule.span (ZMod 2)
      {c | ∃ m x, Grid.monomialLevel G m x ≤ s ∧
        c = Finsupp.single x (MvPolynomial.monomial m 1)} := by
  intro s
  set N := Submodule.span (ZMod 2) {c : GridModule G | ∃ m x, Grid.monomialLevel G m x ≤ s ∧
    c = Finsupp.single x (MvPolynomial.monomial m 1)} with hN
  have hsmul : ∀ (a : MvPolynomial (Fin n) (ZMod 2)) (c : GridModule G), c ∈ N → a • c ∈ N := by
    intro a c hc
    induction hc using Submodule.span_induction generalizing a with
    | mem c hc =>
      obtain ⟨m, x, h, rfl⟩ := hc
      induction a using MvPolynomial.induction_on' with
      | monomial u b =>
        have hb : Finsupp.single x (MvPolynomial.monomial (u + m) b) =
            b • Finsupp.single x (MvPolynomial.monomial (u + m) (1 : ZMod 2)) := by
          rw [Finsupp.smul_single, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [Finsupp.smul_single, smul_eq_mul, MvPolynomial.monomial_mul, mul_one, hb]
        refine Submodule.smul_mem _ b (Submodule.subset_span ⟨u + m, x, ?_, rfl⟩)
        rw [add_comm]
        exact (monomialLevel_add_le G m u x).trans h
      | add p q hp hq => rw [add_smul]; exact add_mem hp hq
    | zero => rw [smul_zero]; exact zero_mem _
    | add c d _ _ hc hd => rw [smul_add]; exact add_mem (hc a) (hd a)
    | smul b c _ hc =>
      rw [← algebraMap_smul (MvPolynomial (Fin n) (ZMod 2)) b c, smul_smul]
      exact hc _
  let N' : Submodule (MvPolynomial (Fin n) (ZMod 2)) (GridModule G) :=
    { carrier := N
      add_mem' := fun ha hb => N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun a c hc => hsmul a c hc }
  apply le_antisymm
  · have hle : gridFiltration G s ≤ N' := by
      unfold gridFiltration
      exact Submodule.span_le.2 fun c hc => (Submodule.subset_span hc : c ∈ N)
    intro c hc
    exact (hle hc : c ∈ N)
  · refine Submodule.span_le.2 fun c hc => ?_
    show c ∈ gridFiltration G s
    exact Submodule.subset_span hc

/-- Every monomial term of an element of `C⁻_d` has Maslov degree `d`. -/
theorem maslov_eq_of_mem_gridMaslovPiece {n : ℕ} (G : GridDiagram n) (d : ℤ) {c : GridModule G}
    (hc : c ∈ gridMaslovPiece G d) :
    ∀ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ), MvPolynomial.coeff m (c x) ≠ 0 →
      monomialMaslov G m x = d := by
  unfold gridMaslovPiece at hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨m', x', h, rfl⟩ := hc
    intro x m hne
    rw [Finsupp.single_apply] at hne
    split_ifs at hne with hx
    · rw [MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with hm
      · subst hx; subst hm; exact h
      · exact absurd rfl hne
    · exact absurd (MvPolynomial.coeff_zero m) hne
  | zero => intro x m hne; exact (hne (by simp)).elim
  | add a b _ _ ha hb =>
    intro x m hne
    rw [Finsupp.add_apply, MvPolynomial.coeff_add] at hne
    by_cases h' : MvPolynomial.coeff m (a x) = 0
    · exact hb x m (by rwa [h', zero_add] at hne)
    · exact ha x m h'
  | smul b c _ hc =>
    intro x m hne
    rw [Finsupp.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul] at hne
    exact hc x m (right_ne_zero_of_mul hne)

/-- `U^m x ∈ C⁻_d` exactly when its Maslov degree is `d`. -/
theorem single_monomial_mem_gridMaslovPiece_iff {n : ℕ} (G : GridDiagram n) :
    ∀ d m x, Finsupp.single x (MvPolynomial.monomial m (1 : ZMod 2)) ∈ Grid.gridMaslovPiece G d ↔
      Grid.monomialMaslov G m x = d := by
  intro d m x
  refine ⟨fun h => maslov_eq_of_mem_gridMaslovPiece G d h x m ?_,
    fun h => Submodule.subset_span ⟨m, x, h, rfl⟩⟩
  rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial, if_pos rfl]
  decide

/-- `U_i` sends `C⁻_d` into `C⁻_{d − 2}`. -/
theorem X_smul_mem_gridMaslovPiece {n : ℕ} (G : GridDiagram n) :
    ∀ (i : Fin n) d c, c ∈ Grid.gridMaslovPiece G d →
      (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • c ∈ Grid.gridMaslovPiece G (d - 2) := by
  intro i d c hc
  unfold gridMaslovPiece at hc ⊢
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨m, x, h, rfl⟩ := hc
    rw [X_smul_single_monomial]
    exact Submodule.subset_span ⟨m + Finsupp.single i 1, x, by rw [monomialMaslov_add_single, h],
      rfl⟩
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul b c _ hc =>
    rw [← algebraMap_smul (MvPolynomial (Fin n) (ZMod 2)) b c, smul_smul, mul_comm, ← smul_smul,
      algebraMap_smul]
    exact Submodule.smul_mem _ b hc

/-- `(O; X) = (0 1; 1 0)`. -/
def unknot2 : GridDiagram 2 :=
  ⟨⟨![0, 1], ![0, 1], by decide, by decide⟩, ⟨![1, 0], ![1, 0], by decide, by decide⟩, by decide⟩

/-- The rectangle from vertical circle `0` to `1` and horizontal circle `0` to `1`: the square
`(0, 0)`. -/
def r₁ : Rectangle 2 := ⟨0, 1, 0, 1, by decide, by decide⟩

/-- The rectangle from vertical circle `1` round to `0` and horizontal circle `1` round to `0`:
the square `(1, 1)`. -/
def r₂ : Rectangle 2 := ⟨1, 0, 1, 0, by decide, by decide⟩

/-- `r₁` as an empty rectangle from `1` to `swap 0 1`. -/
def er₁ : EmptyRect (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1) :=
  ⟨r₁, by unfold Rectangle.Connects; decide, by
    unfold Rectangle.IsEmptyFor Rectangle.IsInterior; decide⟩

/-- `r₂` as an empty rectangle from `1` to `swap 0 1`. -/
def er₂ : EmptyRect (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1) :=
  ⟨r₂, by unfold Rectangle.Connects; decide, by
    unfold Rectangle.IsEmptyFor Rectangle.IsInterior; decide⟩

/-- The empty rectangles out of the state `1` of `unknot2`: they end at `swap 0 1` and are `r₁`,
`r₂`. -/
theorem emptyRect_unknot2 (y : Equiv.Perm (Fin 2)) (r : EmptyRect (1 : Equiv.Perm (Fin 2)) y) :
    y = Equiv.swap 0 1 ∧ (r.1 = r₁ ∨ r.1 = r₂) := by
  obtain ⟨⟨l, t, b, u, hlt, hbu⟩, hc, -⟩ := r
  unfold Rectangle.Connects at hc
  obtain ⟨h1, h2, h3, h4, -⟩ := hc
  simp only [Equiv.Perm.one_apply] at h1 h2
  subst h1; subst h2
  fin_cases l <;> fin_cases t
  · exact absurd rfl hlt
  · refine ⟨Equiv.ext fun c => ?_, Or.inl rfl⟩
    fin_cases c
    · simpa using h3
    · simpa using h4
  · refine ⟨Equiv.ext fun c => ?_, Or.inr rfl⟩
    fin_cases c
    · simpa using h4
    · simpa using h3
  · exact absurd rfl hlt

/-- `O_i(r)` at `unknot2`: the `O` of column `0` lies in `r₁` only, that of column `1` in `r₂`
only. The `X`'s (at `(0, 1)`, `(1, 0)`) lie in neither. -/
theorem oCount_unknot2 :
    oCount unknot2 0 r₁ = 1 ∧ oCount unknot2 1 r₁ = 0 ∧ oCount unknot2 0 r₂ = 0 ∧
      oCount unknot2 1 r₂ = 1 := by
  decide +kernel

/-- The weighted rectangle sum at the state `1` of `unknot2`:
`(C (w r₁) U_0 + C (w r₂) U_1) · swap 0 1`. -/
theorem weightedRectSum_unknot2 (k : Type*) [CommRing k]
    (w : ∀ x y : Equiv.Perm (Fin 2), EmptyRect x y → k) :
    weightedRectSum unknot2 k w (Finsupp.single 1 1) =
      Finsupp.single (Equiv.swap 0 1)
        (MvPolynomial.C (w 1 (Equiv.swap 0 1) er₁) * MvPolynomial.X 0 +
          MvPolynomial.C (w 1 (Equiv.swap 0 1) er₂) * MvPolynomial.X 1) := by
  classical
  rw [weightedRectSum_single, Finset.sum_eq_single (Equiv.swap 0 1)]
  · have hsupp : ∀ r : EmptyRect (1 : Equiv.Perm (Fin 2)) (Equiv.swap 0 1),
        r ∈ ({er₁, er₂} : Finset _) := by
      intro r
      rcases (emptyRect_unknot2 _ r).2 with h | h
      · exact Finset.mem_insert.2 (Or.inl (Subtype.ext h))
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Subtype.ext h)))
    have hne : er₁ ≠ er₂ := fun h => absurd (congrArg (fun r => (r.1.left : ℕ)) h) (by decide)
    rw [finsum_eq_sum_of_support_subset _ (s := {er₁, er₂}) fun r _ => hsupp r,
      Finset.sum_pair hne, ← Finsupp.single_add]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := oCount_unknot2
    have e₁ : er₁.1 = r₁ := rfl
    have e₂ : er₂.1 = r₂ := rfl
    simp only [Fin.prod_univ_two, e₁, e₂, h₁, h₂, h₃, h₄, pow_one, pow_zero, mul_one,
      one_mul]
  · intro y _ hy
    have : IsEmpty (EmptyRect (1 : Equiv.Perm (Fin 2)) y) :=
      ⟨fun r => hy (emptyRect_unknot2 y r).1⟩
    exact finsum_of_isEmpty _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `∂⁻(1) = (U_0 + U_1) · swap 0 1` at `unknot2`. -/
theorem gridBoundary_unknot2 :
    gridBoundary unknot2 (Finsupp.single 1 1) =
      Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  simp only [gridBoundary, weightedRectSum_unknot2, map_one, one_mul]

/-- The Maslov degree of `U_0 · 1` at `unknot2` is `M(1) − 2 = −1 − 2`. -/
theorem monomialMaslov_unknot2 :
    monomialMaslov unknot2 (Finsupp.single 0 1) 1 = -3 := by
  have hM : maslov unknot2 1 = -1 := by decide +kernel
  have h : monomialMaslov unknot2 (Finsupp.single 0 1) 1 =
      maslov unknot2 1 - 2 * ∑ i : Fin 2, ((Finsupp.single 0 1 : Fin 2 →₀ ℕ) i : ℤ) := rfl
  simp [h, Finsupp.single_apply, hM]

/-- The level of `U_0 · 1` at `unknot2` is `A(1) − g(0) = −1 − 1` at its one component. -/
theorem monomialLevel_unknot2 :
    monomialLevel unknot2 (Finsupp.single 0 1) 1 ⟨unknot2.componentOf 0, 0, rfl⟩ = -2 := by
  have hA : unknot2.alexanderGrading 1 ⟨unknot2.componentOf 0, 0, rfl⟩ = -1 := by
    decide +kernel
  simp [monomialLevel, Finsupp.single_apply, hA]
  norm_num

/-- Every element of the span of the summands `C⁻_j`, `j ≠ d`, has no monomial term of Maslov
degree `d`. -/
theorem maslov_ne_of_mem_iSup_ne {n : ℕ} (G : GridDiagram n) (d : ℤ) {c : GridModule G}
    (hc : c ∈ ⨆ (j : ℤ) (_ : j ≠ d), gridMaslovPiece G j) :
    ∀ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ), MvPolynomial.coeff m (c x) ≠ 0 →
      monomialMaslov G m x ≠ d := by
  let N : Submodule (ZMod 2) (GridModule G) :=
    { carrier := {c | ∀ (x : Equiv.Perm (Fin n)) (m : Fin n →₀ ℕ),
        MvPolynomial.coeff m (c x) ≠ 0 → monomialMaslov G m x ≠ d}
      add_mem' := fun {a b} ha hb x m hne => by
        rw [Finsupp.add_apply, MvPolynomial.coeff_add] at hne
        by_cases h' : MvPolynomial.coeff m (a x) = 0
        · exact hb x m (by rwa [h', zero_add] at hne)
        · exact ha x m h'
      zero_mem' := fun x m hne => (hne (by simp)).elim
      smul_mem' := fun k c hc x m hne => by
        rw [Finsupp.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul] at hne
        exact hc x m (right_ne_zero_of_mul hne) }
  have hle : (⨆ (j : ℤ) (_ : j ≠ d), gridMaslovPiece G j) ≤ N :=
    iSup_le fun j => iSup_le fun hj _ hc x m hne =>
      (maslov_eq_of_mem_gridMaslovPiece G j hc x m hne).trans_ne hj
  exact hle hc

/-- The summands `C⁻_d` together span `C⁻(G)`: every monomial `U^m x` lies in the summand of its
Maslov degree. -/
theorem iSup_gridMaslovPiece {n : ℕ} (G : GridDiagram n) :
    ⨆ d : ℤ, gridMaslovPiece G d = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun c => ?_
  induction c using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | single x p =>
    induction p using MvPolynomial.induction_on' with
    | monomial m b =>
      have hb : Finsupp.single x (MvPolynomial.monomial m b) =
          b • Finsupp.single x (MvPolynomial.monomial m (1 : ZMod 2)) := by
        rw [Finsupp.smul_single, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hb]
      exact Submodule.smul_mem _ b (Submodule.mem_iSup_of_mem (monomialMaslov G m x)
        (Submodule.subset_span ⟨m, x, rfl, rfl⟩))
    | add p q hp hq =>
      rw [Finsupp.single_add]
      exact add_mem hp hq

/-- `C⁻(G)` is the internal direct sum of its Maslov summands `C⁻_d`, `d ∈ ℤ`, as `F_2`-modules:
the monomials `U^m x` form an `F_2`-basis, each in the summand of its degree. -/
theorem gridMaslovPiece_isInternal {n : ℕ} (G : GridDiagram n) :
    DirectSum.IsInternal (fun d : ℤ => gridMaslovPiece G d) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (iSup_gridMaslovPiece G)
  intro d
  refine Submodule.disjoint_def.2 fun c hd hne => ?_
  refine Finsupp.ext fun x => MvPolynomial.ext _ _ fun m => ?_
  rw [Finsupp.zero_apply, MvPolynomial.coeff_zero]
  by_contra h
  exact maslov_ne_of_mem_iSup_ne G d hne x m h (maslov_eq_of_mem_gridMaslovPiece G d hd x m h)

/-- At `unknot2`, the monomial `U_0 · 1` lies in the summand `C⁻_{−3}` and not in `C⁻_{−1}`. -/
theorem gridMaslovPiece_unknot2 :
    Finsupp.single (1 : Equiv.Perm (Fin 2))
        (MvPolynomial.monomial (Finsupp.single 0 1) (1 : ZMod 2)) ∈
        gridMaslovPiece unknot2 (-3) ∧
      Finsupp.single (1 : Equiv.Perm (Fin 2))
        (MvPolynomial.monomial (Finsupp.single 0 1) (1 : ZMod 2)) ∉
        gridMaslovPiece unknot2 (-1) := by
  rw [single_monomial_mem_gridMaslovPiece_iff, single_monomial_mem_gridMaslovPiece_iff,
    monomialMaslov_unknot2]
  exact ⟨rfl, by decide⟩

/-! ### A `3 × 3` diagram: the rectangles counted are the empty ones -/

/-- A `3 × 3` grid diagram of the unknot: `O` in the squares `(0, 0)`, `(1, 2)`, `(2, 1)` and `X`
in the squares `(0, 1)`, `(1, 0)`, `(2, 2)`. -/
def grid3 : GridDiagram 3 := ⟨Equiv.swap 1 2, Equiv.swap 0 1, of_decide_eq_true rfl⟩

/-- The rectangle of `grid3` from the vertical circle `1` round to `0` and from the horizontal
circle `1` round to `0`, covering the four squares of the columns `1`, `2` and the rows `1`, `2`. It
connects the state `1` to `swap 0 1`, it contains the `O`'s of the columns `1` and `2`, and it is
not empty: the point `(2, 2)` of the state `1` lies in its interior. -/
theorem exists_rect_not_isEmptyFor_grid3 :
    ∃ r : Rect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1),
      r.1.left = 1 ∧ r.1.right = 0 ∧ ¬ r.1.IsEmptyFor 1 ∧
        oCount grid3 0 r.1 = 0 ∧ oCount grid3 1 r.1 = 1 ∧ oCount grid3 2 r.1 = 1 := by
  refine ⟨⟨⟨1, 0, 1, 0, by decide, by decide⟩, by unfold Rectangle.Connects; decide⟩,
    rfl, rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold Rectangle.IsEmptyFor Rectangle.IsInterior
  intro h
  exact h 2 (by decide)

/-- The empty rectangles out of the state `1` on the `3 × 3` torus: the three squares on the
diagonal, ending at `swap 0 1`, `swap 1 2` and `swap 0 2`. -/
theorem emptyRect_grid3 (y : Equiv.Perm (Fin 3)) (r : EmptyRect (1 : Equiv.Perm (Fin 3)) y) :
    (y = Equiv.swap 0 1 ∧ r.1 = ⟨0, 1, 0, 1, by decide, by decide⟩) ∨
      (y = Equiv.swap 1 2 ∧ r.1 = ⟨1, 2, 1, 2, by decide, by decide⟩) ∨
        (y = Equiv.swap 0 2 ∧ r.1 = ⟨2, 0, 2, 0, by decide, by decide⟩) := by
  obtain ⟨⟨l, t, b, u, hlt, hbu⟩, hc, he⟩ := r
  unfold Rectangle.Connects at hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  simp only [Equiv.Perm.one_apply] at h1 h2 h5
  subst h1; subst h2
  unfold Rectangle.IsEmptyFor Rectangle.IsInterior at he
  simp only [Equiv.Perm.one_apply] at he
  fin_cases l <;> fin_cases t
  · exact absurd rfl hlt
  · refine Or.inl ⟨Equiv.ext fun c => ?_, rfl⟩
    fin_cases c
    · simpa using h3
    · simpa using h4
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      simpa using (h5 2 (by decide) (by decide)).symm
  · exact absurd (by decide) (he 1)
  · exact absurd (by decide) (he 2)
  · exact absurd rfl hlt
  · refine Or.inr (Or.inl ⟨Equiv.ext fun c => ?_, rfl⟩)
    fin_cases c
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      simpa using (h5 0 (by decide) (by decide)).symm
    · simpa using h3
    · simpa using h4
  · refine Or.inr (Or.inr ⟨Equiv.ext fun c => ?_, rfl⟩)
    fin_cases c
    · simpa using h4
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      simpa using (h5 1 (by decide) (by decide)).symm
    · simpa using h3
  · exact absurd (by decide) (he 0)
  · exact absurd rfl hlt

/-- `∂⁻(1) = U_0 · swap 0 1 + swap 1 2 + swap 0 2` at `grid3`: one term for each of the three
empty rectangles out of the state `1`, of which only the square `(0, 0)` contains an `O`. The
three other rectangles out of `1`, such as the one of `exists_rect_not_isEmptyFor_grid3`, which
would add `U_1 U_2 · swap 0 1`, contain a point of the state and are not counted. -/
theorem gridBoundary_grid3 :
    gridBoundary grid3 (Finsupp.single 1 1) =
      Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X 0) + Finsupp.single (Equiv.swap 1 2) 1 +
        Finsupp.single (Equiv.swap 0 2) 1 := by
  let er₀ : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1) :=
    ⟨⟨0, 1, 0, 1, by decide, by decide⟩, by unfold Rectangle.Connects; decide, by
      unfold Rectangle.IsEmptyFor Rectangle.IsInterior; decide⟩
  let er₁ : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2) :=
    ⟨⟨1, 2, 1, 2, by decide, by decide⟩, by unfold Rectangle.Connects; decide, by
      unfold Rectangle.IsEmptyFor Rectangle.IsInterior; decide⟩
  let er₂ : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 2) :=
    ⟨⟨2, 0, 2, 0, by decide, by decide⟩, by unfold Rectangle.Connects; decide, by
      unfold Rectangle.IsEmptyFor Rectangle.IsInterior; decide⟩
  have o : oCount grid3 0 er₀.1 = 1 ∧ oCount grid3 1 er₀.1 = 0 ∧
      oCount grid3 2 er₀.1 = 0 ∧ oCount grid3 0 er₁.1 = 0 ∧ oCount grid3 1 er₁.1 = 0 ∧
      oCount grid3 2 er₁.1 = 0 ∧ oCount grid3 0 er₂.1 = 0 ∧ oCount grid3 1 er₂.1 = 0 ∧
      oCount grid3 2 er₂.1 = 0 := by
    decide +kernel
  obtain ⟨o₀₀, o₁₀, o₂₀, o₀₁, o₁₁, o₂₁, o₀₂, o₁₂, o₂₂⟩ := o
  have f₀ : ∑ᶠ r : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1),
      Finsupp.single (Equiv.swap (0 : Fin 3) 1)
        (∏ i : Fin 3, MvPolynomial.X i ^ oCount grid3 i r.1) =
      Finsupp.single (Equiv.swap 0 1) (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ZMod 2)) := by
    have e : ∀ r : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1), r = er₀ := by
      intro r
      rcases emptyRect_grid3 _ r with h | h | h
      · exact Subtype.ext h.2
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
    rw [finsum_eq_single _ er₀ (fun r hr => absurd (e r) hr), Fin.prod_univ_three, o₀₀, o₁₀, o₂₀]
    simp
  have f₁ : ∑ᶠ r : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2),
      Finsupp.single (Equiv.swap (1 : Fin 3) 2)
        (∏ i : Fin 3, MvPolynomial.X i ^ oCount grid3 i r.1) =
      Finsupp.single (Equiv.swap 1 2) (1 : MvPolynomial (Fin 3) (ZMod 2)) := by
    have e : ∀ r : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 1 2), r = er₁ := by
      intro r
      rcases emptyRect_grid3 _ r with h | h | h
      · exact absurd h.1 (by decide)
      · exact Subtype.ext h.2
      · exact absurd h.1 (by decide)
    rw [finsum_eq_single _ er₁ (fun r hr => absurd (e r) hr), Fin.prod_univ_three, o₀₁, o₁₁, o₂₁]
    simp
  have f₂ : ∑ᶠ r : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 2),
      Finsupp.single (Equiv.swap (0 : Fin 3) 2)
        (∏ i : Fin 3, MvPolynomial.X i ^ oCount grid3 i r.1) =
      Finsupp.single (Equiv.swap 0 2) (1 : MvPolynomial (Fin 3) (ZMod 2)) := by
    have e : ∀ r : EmptyRect (1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 2), r = er₂ := by
      intro r
      rcases emptyRect_grid3 _ r with h | h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact Subtype.ext h.2
    rw [finsum_eq_single _ er₂ (fun r hr => absurd (e r) hr), Fin.prod_univ_three, o₀₂, o₁₂, o₂₂]
    simp
  have hzero : ∀ y ∈ (Finset.univ : Finset (Equiv.Perm (Fin 3))),
      y ∉ ({Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))) →
      ∑ᶠ r : EmptyRect (1 : Equiv.Perm (Fin 3)) y,
        Finsupp.single y (∏ i : Fin 3,
          (MvPolynomial.X i : MvPolynomial (Fin 3) (ZMod 2)) ^ oCount grid3 i r.1) = 0 := by
    intro y _ hy
    have : IsEmpty (EmptyRect (1 : Equiv.Perm (Fin 3)) y) := ⟨fun r => hy (by
      rcases emptyRect_grid3 y r with h | h | h <;> simp [h.1])⟩
    exact finsum_of_isEmpty _
  rw [gridBoundary_single, ← Finset.sum_subset (Finset.subset_univ _) hzero,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) f₀ f₁) f₂

/-! ### A `4 × 4` diagram of a link with two components: the level has two coordinates -/

/-- A `4 × 4` grid diagram of the unlink of two components: `O` in the squares `(i, i)` and `X`
in the squares `(0, 1)`, `(1, 0)`, `(2, 3)`, `(3, 2)`. -/
def unlink4 : GridDiagram 4 := ⟨1, Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩

/-- The link of `unlink4` has two components: the `O`'s of the columns `0`, `1` lie on one and
those of the columns `2`, `3` on the other. -/
theorem componentOf_unlink4 :
    unlink4.componentOf 0 = unlink4.componentOf 1 ∧
      unlink4.componentOf 2 = unlink4.componentOf 3 ∧
        unlink4.componentOf 0 ≠ unlink4.componentOf 2 := by
  decide +kernel

/-- The level of `U_0 · swap 2 3` at `unlink4` is `A(swap 2 3) − g(0) = (−1, 0) − (1, 0)`, and
that of `U_3 · swap 2 3` is `(−1, 0) − (0, 1)`: a variable lowers the coordinate of the component
of its `O` and leaves the other coordinate alone. -/
theorem monomialLevel_unlink4 :
    monomialLevel unlink4 (Finsupp.single 0 1) (Equiv.swap 2 3)
        ⟨unlink4.componentOf 0, 0, rfl⟩ = -2 ∧
      monomialLevel unlink4 (Finsupp.single 0 1) (Equiv.swap 2 3)
        ⟨unlink4.componentOf 2, 2, rfl⟩ = 0 ∧
      monomialLevel unlink4 (Finsupp.single 3 1) (Equiv.swap 2 3)
        ⟨unlink4.componentOf 0, 0, rfl⟩ = -1 ∧
      monomialLevel unlink4 (Finsupp.single 3 1) (Equiv.swap 2 3)
        ⟨unlink4.componentOf 2, 2, rfl⟩ = -1 := by
  have hA : unlink4.alexanderGrading (Equiv.swap 2 3) ⟨unlink4.componentOf 0, 0, rfl⟩ = -1 ∧
      unlink4.alexanderGrading (Equiv.swap 2 3) ⟨unlink4.componentOf 2, 2, rfl⟩ = 0 := by
    decide +kernel
  obtain ⟨h02, h20⟩ : unlink4.componentOf 0 ≠ unlink4.componentOf 2 ∧
      unlink4.componentOf 2 ≠ unlink4.componentOf 0 := by decide +kernel
  obtain ⟨h30, h32⟩ : unlink4.componentOf 3 ≠ unlink4.componentOf 0 ∧
      unlink4.componentOf 3 = unlink4.componentOf 2 := by decide +kernel
  have e₀ : ∑ i : Fin 4, ((Finsupp.single (0 : Fin 4) 1 : Fin 4 →₀ ℕ) i : ℚ) •
      Pi.single (M := fun _ : {k : unlink4.Component // ∃ c, unlink4.componentOf c = k} => ℚ)
        ⟨unlink4.componentOf i, i, rfl⟩ (1 : ℚ) = Pi.single ⟨unlink4.componentOf 0, 0, rfl⟩ 1 := by
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  have e₃ : ∑ i : Fin 4, ((Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) i : ℚ) •
      Pi.single (M := fun _ : {k : unlink4.Component // ∃ c, unlink4.componentOf c = k} => ℚ)
        ⟨unlink4.componentOf i, i, rfl⟩ (1 : ℚ) = Pi.single ⟨unlink4.componentOf 3, 3, rfl⟩ 1 := by
    rw [Finset.sum_eq_single 3 (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  simp only [monomialLevel, e₀, e₃, Pi.sub_apply, hA.1, hA.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Pi.single_eq_same]; norm_num
  · rw [Pi.single_eq_of_ne (fun h => h20 (congrArg Subtype.val h))]; norm_num
  · rw [Pi.single_eq_of_ne (fun h => h30 (congrArg Subtype.val h).symm)]; norm_num
  · rw [show (⟨unlink4.componentOf 2, 2, rfl⟩ :
        {k : unlink4.Component // ∃ c, unlink4.componentOf c = k}) =
        ⟨unlink4.componentOf 3, 3, rfl⟩ from Subtype.ext h32.symm, Pi.single_eq_same]
    norm_num

/-- At `unlink4`, with `s = (−2, 0)`: the monomial `U_0 · swap 2 3`, of level `(−2, 0)`, lies in
`F_s`, and `U_3 · swap 2 3`, of level `(−1, −1)`, does not. -/
theorem gridFiltration_unlink4 :
    Finsupp.single (Equiv.swap (2 : Fin 4) 3)
        (MvPolynomial.monomial (Finsupp.single 0 1) (1 : ZMod 2)) ∈
        gridFiltration unlink4 (fun k => if k.1 = unlink4.componentOf 0 then -2 else 0) ∧
      Finsupp.single (Equiv.swap (2 : Fin 4) 3)
        (MvPolynomial.monomial (Finsupp.single 3 1) (1 : ZMod 2)) ∉
        gridFiltration unlink4 (fun k => if k.1 = unlink4.componentOf 0 then -2 else 0) := by
  obtain ⟨l₀₀, l₀₂, l₃₀, l₃₂⟩ := monomialLevel_unlink4
  have hk : ∀ k : {k : unlink4.Component // ∃ c, unlink4.componentOf c = k},
      k = ⟨unlink4.componentOf 0, 0, rfl⟩ ∨ k = ⟨unlink4.componentOf 2, 2, rfl⟩ := by
    rintro ⟨k, c, rfl⟩
    obtain ⟨h01, h23, -⟩ := componentOf_unlink4
    fin_cases c
    · exact Or.inl rfl
    · exact Or.inl (Subtype.ext h01.symm)
    · exact Or.inr rfl
    · exact Or.inr (Subtype.ext h23.symm)
  have h20 : unlink4.componentOf 2 ≠ unlink4.componentOf 0 := fun h =>
    componentOf_unlink4.2.2 h.symm
  rw [single_monomial_mem_gridFiltration_iff, single_monomial_mem_gridFiltration_iff]
  constructor
  · intro k
    rcases hk k with rfl | rfl
    · rw [l₀₀]
      exact le_of_eq (if_pos rfl).symm
    · rw [l₀₂]
      exact le_of_eq (if_neg h20).symm
  · intro h
    have h' := h ⟨unlink4.componentOf 0, 0, rfl⟩
    rw [l₃₀] at h'
    have h'' : (-1 : ℚ) ≤ -2 := h'.trans (le_of_eq (if_pos rfl))
    norm_num at h''

/-! ### The differential: `∂⁻ ∘ ∂⁻ = 0`, degree `-1`, filtered -/

/-- `∂⁻ ∘ ∂⁻ = 0`, so `C⁻(G)` with `∂⁻` is a chain complex. -/
theorem gridBoundary_gridBoundary {n : ℕ} (G : GridDiagram n) :
    ∀ c : GridModule G, Grid.gridBoundary G (Grid.gridBoundary G c) = 0 :=
  fun c => LinearMap.congr_fun (Grid.Legacy.gridBoundary_comp_gridBoundary G) c

/-- `∂⁻` lowers the Maslov grading by one: it sends `C⁻_d` into `C⁻_{d − 1}`. -/
theorem gridBoundary_mem_gridMaslovPiece {n : ℕ} (G : GridDiagram n) :
    ∀ d c, c ∈ Grid.gridMaslovPiece G d →
      Grid.gridBoundary G c ∈ Grid.gridMaslovPiece G (d - 1) :=
  fun _ _ hc => Grid.Legacy.gridBoundary_mem_gridMaslovPiece G hc

/-- `∂⁻` preserves the Alexander filtration: it sends `F_s` into `F_s`. -/
theorem gridBoundary_mem_gridFiltration {n : ℕ} (G : GridDiagram n) :
    ∀ s c, c ∈ Grid.gridFiltration G s → Grid.gridBoundary G c ∈ Grid.gridFiltration G s :=
  fun _ _ hc => Grid.Legacy.gridBoundary_mem_gridFiltration G hc

/-! ### Agreement with the grid complex of `Canon/Grid/Complex.lean` -/

/-- `∂⁻` is the differential `Grid.Diagram.gridDifferential` over `F_2` of the grid diagram
with the same decorations, whatever signs are given to the rectangles. -/
theorem gridBoundary_eq_gridDifferential {n : ℕ} (G : GridDiagram n) :
    ∀ S : Grid.EmptyRectB n → ℤˣ,
      Grid.gridBoundary G = (Grid.Legacy.toDiagram G).gridDifferential (ZMod 2) S :=
  Grid.Legacy.gridBoundary_eq_gridDifferential G

/-- The Maslov degree of `U^m x` is `M(x) − 2 ∑ m_i`, with `M` the Maslov function
`Grid.Diagram.maslov`. -/
theorem monomialMaslov_eq_maslov_sub {n : ℕ} (G : GridDiagram n) :
    ∀ m x, Grid.monomialMaslov G m x =
      (Grid.Legacy.toDiagram G).maslov x - 2 * ∑ i : Fin n, (m i : ℤ) :=
  Grid.Legacy.monomialMaslov_eq G

/-- `C⁻_d` is the summand `Grid.Diagram.maslovPiece` over `F_2`. -/
theorem gridMaslovPiece_eq_maslovPiece {n : ℕ} (G : GridDiagram n) :
    ∀ d, Grid.gridMaslovPiece G d = (Grid.Legacy.toDiagram G).maslovPiece (ZMod 2) d :=
  Grid.Legacy.gridMaslovPiece_eq G

/-- The coordinate of the level of `U^m x` at a component is `A(x)` there, with `A` the
Alexander function `Grid.Diagram.alexander`, minus the exponents of the `U_i` of that component. -/
theorem monomialLevel_eq_alexander_sub {n : ℕ} (G : GridDiagram n) :
    ∀ m x k, Grid.monomialLevel G m x k =
      (Grid.Legacy.toDiagram G).alexander x (Grid.Legacy.componentEquiv G k) -
        ∑ i ∈ (Grid.Legacy.toDiagram G).columns (Grid.Legacy.componentEquiv G k), (m i : ℚ) :=
  Grid.Legacy.monomialLevel_apply G

/-- `F_s` is the level `Grid.Diagram.alexanderFiltration` over `F_2`. -/
theorem gridFiltration_eq_alexanderFiltration {n : ℕ} (G : GridDiagram n) :
    ∀ s, Grid.gridFiltration G s = (Grid.Legacy.toDiagram G).alexanderFiltration (ZMod 2)
      fun c => s ((Grid.Legacy.componentEquiv G).symm c) :=
  Grid.Legacy.gridFiltration_eq G

end Grid.Complex.Sanity
