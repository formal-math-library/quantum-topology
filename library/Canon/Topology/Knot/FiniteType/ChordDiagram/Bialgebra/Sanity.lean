import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra.SanityOrderThree

noncomputable section

open scoped TensorProduct

namespace ChordDiagramBialgebraSanity

open LinearChordDiagram ChordDiagram

/-- `Θᵏ` has `k` chords. -/
@[simp] theorem isolatedChords_degree (k : ℕ) : (isolatedChords k).degree = k := rfl

/-- The degree of the closure of a linear diagram. -/
@[simp] theorem degree_mk (D : LinearChordDiagram) : (ChordDiagram.mk D).degree = D.degree := rfl

/-- A cut of `C` has the degree of `C`. -/
theorem degree_out (C : ChordDiagram) : (Quot.out C : LinearChordDiagram).degree = C.degree :=
  congrArg ChordDiagram.degree (Quot.out_eq C)

/-- Closing a cut of `C` gives back `C`. -/
theorem mk_out (C : ChordDiagram) : ChordDiagram.mk (Quot.out C) = C := Quot.out_eq C

/-- `pair` keeps the endpoints below `2n`. -/
theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  exact absurd ((D.pair_eq_self i).1 (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans
    (D.pair_pair i))) (not_le.2 hi)

/-- A diagram with no chords is the empty diagram. -/
theorem eq_empty_of_degree (D : LinearChordDiagram) (h : D.degree = 0) : D = empty := by
  ext i
  · exact h
  · exact (D.pair_eq_self i).2 (by omega)

/-- A diagram with one chord is `Θ`. -/
theorem eq_theta_of_degree (D : LinearChordDiagram) (h : D.degree = 1) : D = isolatedChords 1 := by
  have h0 := pair_lt D (i := 0) (by omega)
  have h1 := pair_lt D (i := 1) (by omega)
  have n0 := (D.pair_eq_self 0).not.2 (by omega)
  have n1 := (D.pair_eq_self 1).not.2 (by omega)
  have e0 : D.pair 0 = 1 := by omega
  have e1 : D.pair 1 = 0 := by rw [← e0, D.pair_pair]
  ext i
  · exact h
  · simp only [isolatedChords]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp [e0]
      · simp [e1]
    · rw [if_neg (by omega)]; exact (D.pair_eq_self i).2 (by omega)

/-- Every circle diagram of order `1` is the closure of `Θ`. -/
theorem mk_theta_of_degree (C : ChordDiagram) (h : C.degree = 1) :
    ChordDiagram.mk (isolatedChords 1) = C := by
  rw [← mk_out C, eq_theta_of_degree _ ((degree_out C).trans h)]

/-- The chords of `Θ`. -/
theorem chords_theta : (isolatedChords 1).chords = {0} := by decide

/-- The class of the empty diagram is `1`. -/
theorem mk_empty (R : Type*) [CommRing R] : ChordDiagramAlgebra.mk R empty = 1 := by
  rw [ChordDiagramAlgebra.mk, LinearChordDiagram.of_empty, map_one]

/-- Degenerate: `D_∅` is the empty diagram. -/
theorem restrict_empty (D : LinearChordDiagram) : D.restrict ∅ = empty := by
  have hc : Nat.count (D.IsKept ∅) (2 * D.degree) = 0 :=
    Nat.count_iff_forall_not.2 fun m _ h => Finset.notMem_empty _ h.2
  ext k
  · show ((Finset.range (2 * D.degree)).filter fun i => D.IsKept ∅ i ∧ i < D.pair i).card = 0
    simp [LinearChordDiagram.IsKept]
  · show (if k < Nat.count (D.IsKept ∅) (2 * D.degree) then _ else k) = k
    rw [hc, if_neg (Nat.not_lt_zero k)]

/-- Characterisation: `D_J` has `|J|` chords for `J ⊆ [D]`. -/
theorem degree_restrict (D : LinearChordDiagram) {J : Finset ℕ} (hJ : J ⊆ D.chords) :
    (D.restrict J).degree = J.card := by
  show ((Finset.range (2 * D.degree)).filter fun i => D.IsKept J i ∧ i < D.pair i).card = J.card
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, ⟨-, h⟩, hlt⟩
    rwa [min_eq_left hlt.le] at h
  · intro hi
    have := hJ hi
    simp only [chords, Finset.mem_filter, Finset.mem_range] at this
    exact ⟨this.1, ⟨this.1, by rwa [min_eq_left this.2.le]⟩, this.2⟩

/-- Characterisation: `D_{[D]} = D`. -/
theorem restrict_chords (D : LinearChordDiagram) : D.restrict D.chords = D := by
  have hk : ∀ i < 2 * D.degree, D.IsKept D.chords i := fun i hi => by
    refine ⟨hi, ?_⟩
    have hne := (D.pair_eq_self i).not.2 (by omega)
    simp only [chords, Finset.mem_filter, Finset.mem_range]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_right h.le]
      exact ⟨pair_lt D hi, by rw [D.pair_pair]; exact h⟩
    · rw [min_eq_left h.le]; exact ⟨hi, h⟩
  have hc : ∀ m ≤ 2 * D.degree, Nat.count (D.IsKept D.chords) m = m := fun m hm =>
    Nat.count_iff_forall.2 fun i hi => hk i (by omega)
  have key : ∀ k, (D.restrict D.chords).pair k = D.pair k := fun k => by
    show (if k < Nat.count (D.IsKept D.chords) (2 * D.degree) then _ else k) = _
    rw [hc _ le_rfl]
    by_cases h : k < 2 * D.degree
    · have h4 : Nat.nth (D.IsKept D.chords) k = k := by
        conv_lhs => rw [← hc k h.le]
        exact Nat.nth_count (hk k h)
      rw [if_pos h, h4, hc _ (pair_lt D h).le]
    · rw [if_neg h]; exact ((D.pair_eq_self k).2 (not_lt.1 h)).symm
  have e1 := (D.restrict D.chords).pair_eq_self (2 * D.degree)
  have e2 := (D.restrict D.chords).pair_eq_self (2 * (D.restrict D.chords).degree)
  rw [key] at e1 e2
  have f1 := e1.1 ((D.pair_eq_self _).2 le_rfl)
  have f2 := (D.pair_eq_self _).1 (e2.2 le_rfl)
  ext k
  · omega
  · exact key k

/-- Characterisation: `[D]` has `deg D` elements. -/
theorem card_chords (D : LinearChordDiagram) : D.chords.card = D.degree := by
  rw [← degree_restrict D subset_rfl, restrict_chords]

/-- `Θ²` is two consecutive isolated chords `{0,1}, {2,3}`, not two nested ones. -/
theorem isolatedChords_two_pair : (isolatedChords 2).pair 2 = 3 := by decide

/-- `Θ` has an isolated chord. -/
theorem hasIsolatedChord_theta : (isolatedChords 1).HasIsolatedChord :=
  ⟨0, by decide, fun k h1 h2 => absurd h2 (by simp [isolatedChords]; omega)⟩

/-- Non-instance of 1T: the class of `Θ` in `A^fr_1` (over `ℚ`) is nonzero. -/
theorem framedModule_theta_ne_zero :
    (Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk (isolatedChords 1), rfl⟩ 1) :
      FramedModule ℚ 1) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have hle : fourTermRelators ℚ 1 ≤
      LinearMap.ker (Finsupp.linearCombination ℚ fun _ => (1 : ℚ)) :=
    Submodule.span_le.2 (by rintro x ⟨D, hD, -, rfl⟩; simp)
  have := hle h
  simp at this

/-- Degenerate: the class of the empty diagram in `A^fr_0` (over `ℚ`) is nonzero. -/
theorem framedModule_empty_ne_zero :
    (Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk empty, rfl⟩ 1) :
      FramedModule ℚ 0) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have hle : fourTermRelators ℚ 0 ≤
      LinearMap.ker (Finsupp.linearCombination ℚ fun _ => (1 : ℚ)) :=
    Submodule.span_le.2 (by rintro x ⟨D, hD, -, rfl⟩; simp)
  have := hle h
  simp at this

/-- Degenerate: there are no 4T relators in order `1` (every order-1 diagram is `Θ`). -/
theorem fourTermRelators_one (R : Type*) [CommRing R] : fourTermRelators R 1 = ⊥ := by
  have hs : ∀ a b : {C : ChordDiagram // C.degree = 1}, a = b := fun a b =>
    Subtype.ext ((mk_theta_of_degree a.1 a.2).symm.trans (mk_theta_of_degree b.1 b.2))
  rw [fourTermRelators, Submodule.span_eq_bot]
  rintro x ⟨D, h, -, rfl⟩
  rw [hs ⟨.mk (D 1), h 1⟩ ⟨.mk (D 0), h 0⟩, hs ⟨.mk (D 3), h 3⟩ ⟨.mk (D 2), h 2⟩,
    sub_self, zero_add, sub_self]

/-- Test (p. 105): over a field, `dim A^fr_1 = 1`. -/
theorem finrank_framedModule_one (K : Type*) [Field K] :
    Module.finrank K (FramedModule K 1) = 1 := by
  let e : {C : ChordDiagram // C.degree = 1} ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨.mk (isolatedChords 1), rfl⟩,
      fun C => Subtype.ext (mk_theta_of_degree C.1 C.2), fun _ => rfl⟩
  rw [((Submodule.quotEquivOfEqBot _ (fourTermRelators_one K)).trans
    (Finsupp.domLCongr e)).finrank_eq, Module.finrank_finsupp_self, Fintype.card_unit]

/-- The linear extension of a function `w` on the chord diagrams to the free module on the
diagrams of order `n` vanishes on the four-term relators, and so descends to `A^fr_n`, exactly
when `w` satisfies the four-term relations `D₂ - D₁ + D₄ - D₃ = 0` among the diagrams of order
`n`: the linear functionals on `A^fr_n` are the framed weight systems of order `n`. -/
theorem fourTermRelators_le_ker_iff {R : Type*} [CommRing R] (n : ℕ) (w : ChordDiagram → R) :
    fourTermRelators R n ≤ LinearMap.ker (Finsupp.linearCombination R fun C => w C.1) ↔
      ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, D₁.degree = n → IsFourTerm D₁ D₂ D₃ D₄ →
        w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0 := by
  rw [fourTermRelators, Submodule.span_le]
  constructor
  · intro h D₁ D₂ D₃ D₄ hn h4
    have hD : ∀ i, (![D₁, D₂, D₃, D₄] i).degree = n := fun i => by
      fin_cases i
      exacts [hn, h4.1.trans hn, h4.2.1.trans hn, h4.2.2.1.trans hn]
    have := h ⟨![D₁, D₂, D₃, D₄], hD, h4, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul] at this
    exact this
  · rintro h x ⟨D, hD, h4, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul]
    exact h _ _ _ _ (hD 0) h4

/-- `I_n` satisfies every four-term relation, the four diagrams of a relation being of one order:
it is a framed weight system of order `n`. -/
theorem degreeIndicator_fourTerm (n : ℕ) {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    degreeIndicator ℚ n (.mk D₂) - degreeIndicator ℚ n (.mk D₁) +
      degreeIndicator ℚ n (.mk D₄) - degreeIndicator ℚ n (.mk D₃) = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := h
  simp only [degreeIndicator, degree_mk, h1, h2, h3]
  split_ifs <;> simp_all

/-- Non-instance: `I₁` is framed but not unframed (it fails 1T on `Θ`). -/
theorem degreeIndicator_one_not_mem_weightSystem : degreeIndicator ℚ 1 ∉ weightSystem ℚ 1 :=
  fun h => by simpa [degreeIndicator] using h.2.1 _ hasIsolatedChord_theta

/-- `I_n` vanishes on the empty diagram for `n ≠ 0`, and `I₀` is `1` there. -/
theorem degreeIndicator_empty (n : ℕ) (hn : n ≠ 0) :
    degreeIndicator ℚ n (.mk empty) = 0 ∧ degreeIndicator ℚ 0 (.mk empty) = 1 := by
  simp [degreeIndicator, empty, Ne.symm hn]

/-- The source's unit is the case `n = 0`: `I₀` takes the value one on the chord diagram without
chords and vanishes on every other chord diagram, over every commutative ring. -/
theorem degreeIndicator_zero_apply (R : Type*) [CommRing R] :
    degreeIndicator R 0 (.mk empty) = 1 ∧
      ∀ C : ChordDiagram, C ≠ .mk empty → degreeIndicator R 0 C = 0 := by
  refine ⟨if_pos rfl, fun C hC => if_neg fun h => hC ?_⟩
  rw [← mk_out C, eq_empty_of_degree _ ((degree_out C).trans h)]

/-- `I` is `1` on `Θ` while `I₀` is `0` there; both are `1` on the empty diagram. -/
theorem indicatorSum_theta : indicatorSum ℚ (.mk (isolatedChords 1)) = 1 ∧
    degreeIndicator ℚ 0 (.mk (isolatedChords 1)) = 0 ∧ indicatorSum ℚ (.mk empty) = 1 := by
  simp [indicatorSum, degreeIndicator]

/-- The product of two functions of the degree. -/
theorem convolution_degree (f g : ℕ → ℚ) (C : ChordDiagram) :
    convolution (fun C => f C.degree) (fun C => g C.degree) C =
      ∑ J ∈ (Quot.out C).chords.powerset, f J.card * g (C.degree - J.card) := by
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mem_powerset] at hJ
  simp only [degree_mk, degree_restrict _ hJ, degree_restrict _ Finset.sdiff_subset,
    Finset.card_sdiff_of_subset hJ, card_chords, degree_out]

/-- `I₀` is a left unit of the product. -/
theorem convolution_unit_left (w : ChordDiagram → ℚ) :
    convolution (degreeIndicator ℚ 0) w = w := by
  funext C
  rw [convolution, Finset.sum_eq_single ∅]
  · simp [restrict_empty, degreeIndicator, empty, restrict_chords, mk_out]
  · intro J hJ hne
    rw [Finset.mem_powerset] at hJ
    simp [degreeIndicator, degree_restrict _ hJ, hne]
  · exact fun h => absurd (Finset.empty_mem_powerset _) h

/-- `I₁^k = k! I_k`. -/
theorem convolutionPow_degreeIndicator_one (k : ℕ) :
    convolutionPow (degreeIndicator ℚ 1) k =
      fun C => if C.degree = k then (k.factorial : ℚ) else 0 := by
  induction k with
  | zero => funext C; simp [convolutionPow, degreeIndicator]
  | succ k ih =>
    funext C
    have e : convolutionPow (degreeIndicator ℚ 1) (k + 1) =
        convolution (convolutionPow (degreeIndicator ℚ 1) k) (degreeIndicator ℚ 1) :=
      Function.iterate_succ_apply' _ _ _
    rw [e, ih]
    unfold degreeIndicator
    rw [convolution_degree (fun d => if d = k then (k.factorial : ℚ) else 0)
      (fun d => if d = 1 then 1 else 0)]
    by_cases hn : C.degree = k + 1
    · rw [if_pos hn,
        Finset.sum_congr rfl (g := fun J => if J.card = k then (k.factorial : ℚ) else 0)
        (fun J _ => by split_ifs <;> first | omega | simp), ← Finset.sum_filter,
        ← Finset.powersetCard_eq_filter, Finset.sum_const, Finset.card_powersetCard, card_chords,
        degree_out, hn, Nat.choose_succ_self_right, nsmul_eq_mul, Nat.factorial_succ]
      push_cast; ring
    · rw [if_neg hn]
      exact Finset.sum_eq_zero fun J _ => by split_ifs <;> first | omega | simp

/-- `I₁ · I₁ = 2 I₂`, on `Θ²`. -/
theorem convolution_degreeIndicator_one_one :
    convolution (degreeIndicator ℚ 1) (degreeIndicator ℚ 1) (.mk (isolatedChords 2)) = 2 := by
  have := congrFun (convolutionPow_degreeIndicator_one 2) (.mk (isolatedChords 2))
  simp only [convolutionPow, Function.iterate_succ_apply', Function.iterate_zero_apply,
    convolution_unit_left] at this
  rw [this]; simp [Nat.factorial]

/-- Test (Corollary 4.5.5(ii)): `exp(I₁) = I`. -/
theorem weightExp_degreeIndicator_one :
    weightExp (degreeIndicator ℚ 1) (degreeIndicator_empty 1 one_ne_zero).1 =
      indicatorSum ℚ := by
  funext C
  simp only [weightExp, convolutionPow_degreeIndicator_one, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_range, indicatorSum]
  rw [if_pos (Nat.lt_succ_self _), smul_eq_mul, inv_mul_cancel₀]
  exact Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

/-- Degenerate: `exp(0) = I₀`. -/
theorem weightExp_zero : weightExp (0 : ChordDiagram → ℚ) rfl = degreeIndicator ℚ 0 := by
  have h0 : ∀ k, convolutionPow (0 : ChordDiagram → ℚ) (k + 1) = 0 := fun k => by
    rw [convolutionPow, Function.iterate_succ_apply']
    funext C; simp [convolution]
  have hz : convolutionPow (0 : ChordDiagram → ℚ) 0 = degreeIndicator ℚ 0 := rfl
  funext C
  rw [weightExp, Finset.sum_range_succ']
  simp [h0, hz]

/-- `p*(w)` vanishes on `Θ`, for every `w`. -/
theorem deframeWeight_theta (w : ChordDiagram → ℚ) :
    deframeWeight w (.mk (isolatedChords 1)) = 0 := by
  have hout := eq_theta_of_degree _ (degree_out (ChordDiagram.mk (isolatedChords 1)))
  have hΘ : (isolatedChords 1).restrict {0} = isolatedChords 1 :=
    chords_theta ▸ restrict_chords _
  rw [deframeWeight, hout, chords_theta,
    show ({0} : Finset ℕ).powerset = {∅, {0}} by decide,
    Finset.sum_pair (by simp), restrict_empty, hΘ,
    eq_theta_of_degree
      ((isolatedChords ((isolatedChords 1).degree - (∅ : Finset ℕ).card)).concat empty) rfl,
    eq_theta_of_degree
      ((isolatedChords ((isolatedChords 1).degree - ({0} : Finset ℕ).card)).concat
        (isolatedChords 1)) rfl]
  simp

/-- Degenerate: `p*(w)` agrees with `w` on the empty diagram. -/
theorem deframeWeight_empty (w : ChordDiagram → ℚ) :
    deframeWeight w (.mk empty) = w (.mk empty) := by
  have hout := eq_empty_of_degree _ (degree_out (ChordDiagram.mk empty))
  rw [deframeWeight, hout, show empty.chords = ∅ by decide, Finset.powerset_empty,
    Finset.sum_singleton, restrict_empty,
    eq_empty_of_degree ((isolatedChords (empty.degree - (∅ : Finset ℕ).card)).concat empty) rfl]
  simp [LinearChordDiagram.empty]

/-- `δ(Θ) = Θ ⊗ 1 + 1 ⊗ Θ`: `Θ` is primitive. -/
theorem diagramComul_theta (R : Type*) [CommRing R] :
    ChordDiagramAlgebra.diagramComul R (isolatedChords 1) =
      ChordDiagramAlgebra.mk R (isolatedChords 1) ⊗ₜ 1 +
        1 ⊗ₜ ChordDiagramAlgebra.mk R (isolatedChords 1) := by
  have hΘ : (isolatedChords 1).restrict {0} = isolatedChords 1 :=
    chords_theta ▸ restrict_chords _
  rw [ChordDiagramAlgebra.diagramComul, chords_theta,
    show ({0} : Finset ℕ).powerset = {∅, {0}} by decide,
    Finset.sum_pair (by simp), Finset.sdiff_empty, Finset.sdiff_self, restrict_empty, hΘ,
    mk_empty, add_comm]

/-- `ε(Θ) = 0`. -/
theorem counit_theta (R : Type*) [CommRing R] :
    ChordDiagramAlgebra.counit R (ChordDiagramAlgebra.mk R (isolatedChords 1)) = 0 := by
  rw [ChordDiagramAlgebra.counit, ChordDiagramAlgebra.mk, RingQuot.liftAlgHom_mkAlgHom_apply,
    LinearChordDiagram.liftMul_of]
  exact if_neg Nat.one_ne_zero

/-- Counit law on `Θ`: `(ε ⊗ id) δ(Θ) = Θ`. -/
theorem counit_comul_theta (R : Type*) [CommRing R] :
    TensorProduct.lid R _ (TensorProduct.map (ChordDiagramAlgebra.counit R).toLinearMap
      LinearMap.id (ChordDiagramAlgebra.diagramComul R (isolatedChords 1))) =
      ChordDiagramAlgebra.mk R (isolatedChords 1) := by
  rw [diagramComul_theta]
  simp [counit_theta]

/-- Characterisation (grading): the two factors of the summand of `J ⊆ [D]` in `δ(D)` have orders
adding up to the order of `D`, so `δ(A^fr_n) ⊆ ⨁_{k+l=n} A^fr_k ⊗ A^fr_l`. -/
theorem degree_restrict_add_degree_restrict_sdiff (D : LinearChordDiagram) {J : Finset ℕ}
    (hJ : J ⊆ D.chords) :
    (D.restrict J).degree + (D.restrict (D.chords \ J)).degree = D.degree := by
  rw [degree_restrict D hJ, degree_restrict D Finset.sdiff_subset,
    Finset.card_sdiff_of_subset hJ, card_chords]
  have := Finset.card_le_card hJ
  rw [card_chords] at this
  omega

/-- Degenerate (order `0`, the edge of the grading): `δ(∅) = 1 ⊗ 1`. -/
theorem diagramComul_empty (R : Type*) [CommRing R] :
    ChordDiagramAlgebra.diagramComul R empty = 1 ⊗ₜ 1 := by
  rw [ChordDiagramAlgebra.diagramComul, show empty.chords = ∅ by decide, Finset.powerset_empty,
    Finset.sum_singleton, Finset.sdiff_empty, restrict_empty, mk_empty]

/-- Test (order `2`): `δ(Θ²) = Θ² ⊗ 1 + 2 Θ ⊗ Θ + 1 ⊗ Θ²`: the summands lie in orders
`(2,0), (1,1), (0,2)`. -/
theorem diagramComul_theta_sq (R : Type*) [CommRing R] :
    ChordDiagramAlgebra.diagramComul R (isolatedChords 2) =
      ChordDiagramAlgebra.mk R (isolatedChords 2) ⊗ₜ 1 +
        2 • (ChordDiagramAlgebra.mk R (isolatedChords 1) ⊗ₜ
          ChordDiagramAlgebra.mk R (isolatedChords 1)) +
        1 ⊗ₜ ChordDiagramAlgebra.mk R (isolatedChords 2) := by
  have hc : (isolatedChords 2).chords = {0, 2} := by decide
  have h0 : (isolatedChords 2).restrict {0} = isolatedChords 1 :=
    eq_theta_of_degree _ (degree_restrict _ (by rw [hc]; decide))
  have h2 : (isolatedChords 2).restrict {2} = isolatedChords 1 :=
    eq_theta_of_degree _ (degree_restrict _ (by rw [hc]; decide))
  have hcc := restrict_chords (isolatedChords 2)
  rw [hc] at hcc
  rw [ChordDiagramAlgebra.diagramComul, hc,
    show ({0, 2} : Finset ℕ).powerset = {∅, {0}, {2}, {0, 2}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sdiff_empty, show ({0, 2} : Finset ℕ) \ {0} = {2} by decide,
    show ({0, 2} : Finset ℕ) \ {2} = {0} by decide, Finset.sdiff_self, restrict_empty, h0, h2,
    hcc, mk_empty, two_smul]
  abel

/-- A linear diagram is determined by its `pair`. -/
theorem ext_of_pair {X Y : LinearChordDiagram} (h : ∀ k, X.pair k = Y.pair k) : X = Y := by
  have e1 := X.pair_eq_self (2 * Y.degree)
  have e2 := Y.pair_eq_self (2 * X.degree)
  rw [h] at e1
  rw [← h] at e2
  have f1 := e1.1 ((Y.pair_eq_self _).2 le_rfl)
  have f2 := e2.1 ((X.pair_eq_self _).2 le_rfl)
  ext k
  · omega
  · exact h k

/-- A kept endpoint's partner is kept. -/
theorem isKept_pair (D : LinearChordDiagram) {J : Finset ℕ} {i : ℕ} (hi : D.IsKept J i) :
    D.IsKept J (D.pair i) :=
  ⟨pair_lt D hi.1, by rw [D.pair_pair, min_comm]; exact hi.2⟩

/-- `D_J` has as many endpoints as `D` has kept ones. -/
theorem two_mul_degree_restrict (D : LinearChordDiagram) (J : Finset ℕ) :
    2 * (D.restrict J).degree = Nat.count (D.IsKept J) (2 * D.degree) := by
  have hpair : ∀ k, (D.restrict J).pair k = if k < Nat.count (D.IsKept J) (2 * D.degree) then
      Nat.count (D.IsKept J) (D.pair (Nat.nth (D.IsKept J) k)) else k := fun _ => rfl
  have h1 := ((D.restrict J).pair_eq_self (Nat.count (D.IsKept J) (2 * D.degree))).1
    (by rw [hpair, if_neg (lt_irrefl _)])
  rcases Nat.eq_zero_or_pos (Nat.count (D.IsKept J) (2 * D.degree)) with h0 | h0
  · omega
  · have hk : Nat.count (D.IsKept J) (2 * D.degree) - 1 < Nat.count (D.IsKept J) (2 * D.degree) :=
      by omega
    have hx : D.IsKept J (Nat.nth (D.IsKept J) (Nat.count (D.IsKept J) (2 * D.degree) - 1)) :=
      Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count (D.IsKept J) (Nat.nth (D.IsKept J)
        (Nat.count (D.IsKept J) (2 * D.degree) - 1)) = Nat.count (D.IsKept J) (2 * D.degree) - 1 :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    have h2 : (D.restrict J).pair (Nat.count (D.IsKept J) (2 * D.degree) - 1) ≠
        Nat.count (D.IsKept J) (2 * D.degree) - 1 := by
      rw [hpair, if_pos hk]
      intro h
      exact absurd ((D.pair_eq_self _).1 (Nat.count_injective (isKept_pair D hx) hx
        (h.trans hxc.symm))) (not_le.2 hx.1)
    have h3 := ((D.restrict J).pair_eq_self _).not.1 h2
    omega

/-- In a rotation `E` of `D`, the chord at `i` is the chord at `i + 1` moved back. -/
theorem isRotation_pair_succ {D E : LinearChordDiagram} (h : D.IsCutShift E) {i : ℕ}
    (hi : i + 1 < 2 * D.degree) :
    (D.pair (i + 1) = 0 ∧ E.pair i = 2 * D.degree - 1) ∨
      (D.pair (i + 1) ≠ 0 ∧ E.pair i + 1 = D.pair (i + 1)) := by
  rw [h.2 i (by omega), Nat.mod_eq_of_lt hi]
  have hy := pair_lt D hi
  by_cases hy0 : D.pair (i + 1) = 0
  · left
    rw [hy0, zero_add]
    exact ⟨rfl, Nat.mod_eq_of_lt (by omega)⟩
  · right
    refine ⟨hy0, ?_⟩
    rw [show D.pair (i + 1) + (2 * D.degree - 1) = D.pair (i + 1) - 1 + 2 * D.degree by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- In a rotation `E` of `D`, the last endpoint of `E` is the first one of `D`. -/
theorem isRotation_pair_last {D E : LinearChordDiagram} (h : D.IsCutShift E)
    (hn : 0 < D.degree) : E.pair (2 * D.degree - 1) + 1 = D.pair 0 := by
  have hy := pair_lt D (i := 0) (by omega)
  have hy0 := (D.pair_eq_self 0).not.2 (by omega)
  rw [h.2 _ (by omega), show 2 * D.degree - 1 + 1 = 2 * D.degree by omega, Nat.mod_self,
    show D.pair 0 + (2 * D.degree - 1) = D.pair 0 - 1 + 2 * D.degree by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The name, in a rotation `E` of `D`, of the chord at endpoint `i` of `E`: the name in `D`
of the chord at endpoint `j = i + 1 mod 2n`, moved back. -/
theorem isRotation_name {D E : LinearChordDiagram} (h : D.IsCutShift E) {i j : ℕ}
    (hij : (j = i + 1 ∧ i + 1 < 2 * D.degree) ∨ (j = 0 ∧ i + 1 = 2 * D.degree)) :
    min i (E.pair i) =
      if min j (D.pair j) = 0 then D.pair 0 - 1 else min j (D.pair j) - 1 := by
  rcases hij with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · have h2 := (D.pair_eq_self (i + 1)).not.2 (by omega)
    have h3 := pair_lt D h1
    rcases isRotation_pair_succ h h1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have h7 := D.pair_pair (i + 1)
      rw [h5] at h7
      rw [h6, h7]
      split_ifs <;> omega
    · rw [if_neg (by omega)]
      omega
  · have h6 := isRotation_pair_last h (by omega)
    have h3 := pair_lt D (i := 0) (by omega)
    rw [show i = 2 * D.degree - 1 by omega, if_pos (by omega)]
    omega

/-- The chord named `a` in `D` is named `φ a` in a rotation `E` of `D`. -/
theorem isRotation_name_chord {D E : LinearChordDiagram} (h : D.IsCutShift E) {a : ℕ}
    (ha : a ∈ D.chords) :
    (if a = 0 then D.pair 0 - 1 else a - 1) < 2 * D.degree ∧
      min (if a = 0 then D.pair 0 - 1 else a - 1)
        (E.pair (if a = 0 then D.pair 0 - 1 else a - 1)) =
        if a = 0 then D.pair 0 - 1 else a - 1 := by
  simp only [chords, Finset.mem_filter, Finset.mem_range] at ha
  by_cases ha0 : a = 0
  · subst ha0
    have h3 := D.pair_pair 0
    have h5 := pair_lt D (i := 0) ha.1
    rw [if_pos rfl]
    refine ⟨by omega, ?_⟩
    rw [isRotation_name h (j := D.pair 0) (Or.inl ⟨by omega, by omega⟩), h3, min_eq_right
      (Nat.zero_le _), if_pos rfl]
  · rw [if_neg ha0]
    refine ⟨by omega, ?_⟩
    rw [isRotation_name h (j := a) (Or.inl ⟨by omega, by omega⟩), min_eq_left ha.2.le,
      if_neg ha0]

/-- `φ` is injective on the chords of `D`. -/
theorem injOn_rotName (D : LinearChordDiagram) :
    Set.InjOn (fun a => if a = 0 then D.pair 0 - 1 else a - 1) D.chords := by
  intro a ha b hb e
  rw [Finset.mem_coe, chords, Finset.mem_filter, Finset.mem_range] at ha hb
  dsimp only at e
  have h3 := D.pair_pair 0
  have h4 := pair_lt D (i := 0) (by omega)
  have h5 := (D.pair_eq_self 0).not.2 (by omega)
  split_ifs at e with h1 h2 h2
  · omega
  · have h6 : b = D.pair 0 := by omega
    rw [h6, h3] at hb
    omega
  · have h6 : a = D.pair 0 := by omega
    rw [h6, h3] at ha
    omega
  · omega

/-- The chords of a rotation `E` of `D` are the images of those of `D`. -/
theorem chords_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    E.chords = D.chords.image fun a => if a = 0 then D.pair 0 - 1 else a - 1 := by
  ext c
  simp only [Finset.mem_image]
  constructor
  · intro hc
    simp only [chords, Finset.mem_filter, Finset.mem_range, h.1] at hc
    obtain ⟨j, hij, hj⟩ : ∃ j, ((j = c + 1 ∧ c + 1 < 2 * D.degree) ∨
        (j = 0 ∧ c + 1 = 2 * D.degree)) ∧ j < 2 * D.degree := by
      by_cases hc1 : c + 1 < 2 * D.degree
      · exact ⟨c + 1, Or.inl ⟨rfl, hc1⟩, hc1⟩
      · exact ⟨0, Or.inr ⟨rfl, by omega⟩, by omega⟩
    have hn := isRotation_name h hij
    rw [min_eq_left hc.2.le] at hn
    refine ⟨min j (D.pair j), ?_, hn.symm⟩
    have h2 := (D.pair_eq_self j).not.2 (by omega)
    have h3 := pair_lt D hj
    have h4 := D.pair_pair j
    simp only [chords, Finset.mem_filter, Finset.mem_range]
    rcases lt_or_gt_of_ne h2 with h5 | h5
    · rw [min_eq_right h5.le, h4]; exact ⟨h3, h5⟩
    · rw [min_eq_left h5.le]; exact ⟨hj, h5⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := isRotation_name_chord h ha
    have h3 := (E.pair_eq_self (if a = 0 then D.pair 0 - 1 else a - 1)).not.2 (by rw [h.1]; omega)
    simp only [chords, Finset.mem_filter, Finset.mem_range, h.1]
    refine ⟨h1, ?_⟩
    omega

/-- The endpoints kept in `E_{φ K}` are those kept in `D_K`, moved back. -/
theorem isKept_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) {K : Finset ℕ}
    (hK : K ⊆ D.chords) {i j : ℕ}
    (hij : (j = i + 1 ∧ i + 1 < 2 * D.degree) ∨ (j = 0 ∧ i + 1 = 2 * D.degree)) :
    E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1) i ↔ D.IsKept K j := by
  have hi : i < 2 * D.degree := by omega
  have hj : j < 2 * D.degree := by omega
  have ha : min j (D.pair j) ∈ D.chords := by
    have h2 := (D.pair_eq_self j).not.2 (by omega)
    have h3 := pair_lt D hj
    have h4 := D.pair_pair j
    simp only [chords, Finset.mem_filter, Finset.mem_range]
    rcases lt_or_gt_of_ne h2 with h5 | h5
    · rw [min_eq_right h5.le, h4]; exact ⟨h3, h5⟩
    · rw [min_eq_left h5.le]; exact ⟨hj, h5⟩
  simp only [LinearChordDiagram.IsKept, h.1, isRotation_name h hij]
  refine ⟨fun ⟨_, hm⟩ => ⟨hj, ?_⟩, fun ⟨_, hm⟩ => ⟨hi, Finset.mem_image_of_mem _ hm⟩⟩
  obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hm
  rwa [← injOn_rotName D (hK hb) ha e]

/-- Counting kept endpoints of `E_{φ K}` against those of `D_K`. -/
theorem count_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) {K : Finset ℕ}
    (hK : K ⊆ D.chords) :
    ∀ x, x + 1 ≤ 2 * D.degree →
      Nat.count (E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)) x +
        (if D.IsKept K 0 then 1 else 0) = Nat.count (D.IsKept K) (x + 1) := by
  intro x
  induction x with
  | zero =>
    intro _
    rw [Nat.count_zero, Nat.count_succ, Nat.count_zero]
  | succ x ih =>
    intro hx
    have e := isKept_isRotation h hK (i := x) (j := x + 1) (Or.inl ⟨rfl, by omega⟩)
    rw [Nat.count_succ, Nat.count_succ (D.IsKept K) (x + 1), ← ih (by omega), if_congr e rfl rfl]
    omega

/-- `E_{φ K}` and `D_K` have as many endpoints. -/
theorem count_isRotation_top {D E : LinearChordDiagram} (h : D.IsCutShift E) {K : Finset ℕ}
    (hK : K ⊆ D.chords) :
    Nat.count (E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1))
      (2 * E.degree) = Nat.count (D.IsKept K) (2 * D.degree) := by
  rcases Nat.eq_zero_or_pos D.degree with h0 | h0
  · have a := Nat.count_le (p := E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1))
      (n := 2 * E.degree)
    have b := Nat.count_le (p := D.IsKept K) (n := 2 * D.degree)
    have := h.1
    omega
  · have e := isKept_isRotation h hK (i := 2 * D.degree - 1) (j := 0) (Or.inr ⟨rfl, by omega⟩)
    have c := count_isRotation h hK (2 * D.degree - 1) (by omega)
    rw [show 2 * D.degree - 1 + 1 = 2 * D.degree by omega] at c
    have s := Nat.count_succ (E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1))
      (2 * D.degree - 1)
    rw [show 2 * D.degree - 1 + 1 = 2 * E.degree by rw [h.1]; omega] at s
    rw [← c, s, if_congr e rfl rfl]

/-- Where the first endpoint of `D` is not kept, `E_{φ K} = D_K`. -/
theorem restrict_isRotation_of_not {D E : LinearChordDiagram} (h : D.IsCutShift E)
    {K : Finset ℕ} (hK : K ⊆ D.chords) (h0 : ¬ D.IsKept K 0) :
    E.restrict (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1) = D.restrict K := by
  have ct := count_isRotation_top h hK
  have cs := count_isRotation h hK
  simp only [if_neg h0, add_zero] at cs
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count _ (2 * E.degree) then _ else k) =
    (if k < Nat.count (D.IsKept K) (2 * D.degree) then _ else k)
  rw [ct]
  split_ifs with hk
  · set Q := E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)
    rw [← ct] at hk
    have hxQ : Q (Nat.nth Q k) := Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count Q (Nat.nth Q k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxN : Nat.nth Q k < 2 * D.degree := h.1 ▸ Nat.nth_lt_of_lt_count hk
    have hx1 : Nat.nth Q k + 1 < 2 * D.degree := by
      by_contra hc
      exact h0 ((isKept_isRotation h hK (Or.inr ⟨rfl, by omega⟩)).1 hxQ)
    have hP := (isKept_isRotation h hK (Or.inl ⟨rfl, hx1⟩)).1 hxQ
    have hcP := cs _ hx1.le
    rw [hxc] at hcP
    have hnth : Nat.nth (D.IsKept K) k = Nat.nth Q k + 1 := by
      have := Nat.nth_count hP
      rwa [← hcP] at this
    rw [hnth]
    have hy := isKept_pair D hP
    rcases isRotation_pair_succ h hx1 with ⟨h5, -⟩ | ⟨-, h6⟩
    · rw [h5] at hy; exact absurd hy h0
    · rw [← h6]
      exact cs _ (by rw [h6]; exact (pair_lt D hx1).le)
  · rfl

/-- Where the first endpoint of `D` is kept, `E_{φ K}` is a rotation of `D_K`. -/
theorem restrict_isRotation_of_isKept {D E : LinearChordDiagram} (h : D.IsCutShift E)
    {K : Finset ℕ} (hK : K ⊆ D.chords) (h0 : D.IsKept K 0) :
    (D.restrict K).IsCutShift
      (E.restrict (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)) := by
  have ct := count_isRotation_top h hK
  have cs := count_isRotation h hK
  simp only [if_pos h0] at cs
  have dD := two_mul_degree_restrict D K
  have dE := two_mul_degree_restrict E (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)
  set Q := E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)
  set P := D.IsKept K
  replace cs : ∀ x, x + 1 ≤ 2 * D.degree → Nat.count Q x + 1 = Nat.count P (x + 1) := cs
  replace dD : 2 * (D.restrict K).degree = Nat.count P (2 * D.degree) := dD
  have hN : 0 < D.degree := by have := h0.1; omega
  have hM : Nat.count P (2 * D.degree) = Nat.count Q (2 * D.degree - 1) + 1 := by
    have := cs (2 * D.degree - 1) (by omega)
    rwa [show 2 * D.degree - 1 + 1 = 2 * D.degree by omega, eq_comm] at this
  have hQl : Q (2 * D.degree - 1) :=
    (isKept_isRotation h hK (Or.inr ⟨rfl, by omega⟩)).2 h0
  have hc0 : Nat.count P 0 = 0 := Nat.count_zero _
  have hnth0 : Nat.nth P 0 = 0 := by
    have := Nat.nth_count h0
    rwa [hc0] at this
  have hmod : ∀ y, P y → 0 < y → y < 2 * D.degree →
      (Nat.count P y + (Nat.count P (2 * D.degree) - 1)) % Nat.count P (2 * D.degree) =
        Nat.count Q (y - 1) := by
    intro y hy hy0 hyN
    have c1 := cs (y - 1) (by omega)
    rw [show y - 1 + 1 = y by omega] at c1
    have c2 := Nat.count_strict_mono hy hyN
    have c3 : 1 ≤ Nat.count P y := by
      have := Nat.count_monotone P (show 1 ≤ y by omega)
      rw [Nat.count_succ, hc0, if_pos h0] at this
      omega
    rw [show Nat.count P y + (Nat.count P (2 * D.degree) - 1) =
      Nat.count P y - 1 + Nat.count P (2 * D.degree) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by have := dE.trans (ct.trans dD.symm); omega, fun k hk => ?_⟩
  rw [dD] at hk ⊢
  show (if k < Nat.count Q (2 * E.degree) then Nat.count Q (E.pair (Nat.nth Q k)) else k) =
    ((if (k + 1) % Nat.count P (2 * D.degree) < Nat.count P (2 * D.degree) then
      Nat.count P (D.pair (Nat.nth P ((k + 1) % Nat.count P (2 * D.degree)))) else
      (k + 1) % Nat.count P (2 * D.degree)) + (Nat.count P (2 * D.degree) - 1)) %
        Nat.count P (2 * D.degree)
  rw [ct, if_pos hk, if_pos (Nat.mod_lt _ (by omega))]
  rcases Nat.lt_or_ge (k + 1) (Nat.count P (2 * D.degree)) with hk1 | hk1
  · rw [Nat.mod_eq_of_lt hk1]
    rw [← ct] at hk
    have hxQ : Q (Nat.nth Q k) := Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count Q (Nat.nth Q k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxN : Nat.nth Q k < 2 * D.degree := h.1 ▸ Nat.nth_lt_of_lt_count hk
    have hx1 : Nat.nth Q k + 1 < 2 * D.degree := by
      by_contra hc
      have : Nat.nth Q k = 2 * D.degree - 1 := by omega
      rw [this] at hxc
      omega
    have hP := (isKept_isRotation h hK (Or.inl ⟨rfl, hx1⟩)).1 hxQ
    have hcP := cs _ hx1.le
    rw [hxc] at hcP
    have hnth : Nat.nth P (k + 1) = Nat.nth Q k + 1 := by
      have := Nat.nth_count hP
      rwa [← hcP] at this
    rw [hnth]
    have hy := isKept_pair D hP
    have hyN := pair_lt D hx1
    rcases isRotation_pair_succ h hx1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h5, h6, hc0, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hmod _ hy (by omega) hyN]
      congr 1
      omega
  · have hk2 : k = Nat.count Q (2 * D.degree - 1) := by omega
    rw [show k + 1 = Nat.count P (2 * D.degree) by omega, Nat.mod_self, hnth0, hk2,
      Nat.nth_count hQl]
    have h6 := isRotation_pair_last h hN
    have hz := isKept_pair D h0
    have hzN := pair_lt D (i := 0) (by omega)
    rw [hmod _ hz (by omega) hzN]
    congr 1
    omega

/-- `mk R (E_{φ K}) = mk R (D_K)`, for `E` a rotation of `D` and `K ⊆ [D]`. -/
theorem mk_restrict_isRotation (R : Type*) [CommRing R] {D E : LinearChordDiagram}
    (h : D.IsCutShift E) {K : Finset ℕ} (hK : K ⊆ D.chords) :
    ChordDiagramAlgebra.mk R
        (E.restrict (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)) =
      ChordDiagramAlgebra.mk R (D.restrict K) := by
  by_cases h0 : D.IsKept K 0
  · exact (RingQuot.mkAlgHom_rel R
      (LinearChordDiagram.circleRel.rotate (restrict_isRotation_of_isKept h hK h0))).symm
  · rw [restrict_isRotation_of_not h hK h0]

/-- `J ↦ φ J` is injective on the subsets of `[D]`. -/
theorem injOn_image_rotName (D : LinearChordDiagram) :
    Set.InjOn (fun J : Finset ℕ => J.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)
      D.chords.powerset := by
  intro J hJ J' hJ' e
  rw [Finset.mem_coe, Finset.mem_powerset] at hJ hJ'
  dsimp only at e
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, e'⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem _ ha)
    rwa [← injOn_rotName D (hJ' hb) (hJ ha) e']
  · intro ha
    obtain ⟨b, hb, e'⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_image_of_mem _ ha)
    rwa [← injOn_rotName D (hJ hb) (hJ' ha) e']

/-- Characterisation (cut-independence): `δ(D)` depends only on the circle diagram of `D`: for
`E` a rotation of `D` (`D` cut one endpoint later), `δ(E) = δ(D)`. -/
theorem diagramComul_eq_of_isRotation (R : Type*) [CommRing R] {D E : LinearChordDiagram}
    (h : D.IsCutShift E) :
    ChordDiagramAlgebra.diagramComul R E = ChordDiagramAlgebra.diagramComul R D := by
  rw [ChordDiagramAlgebra.diagramComul, ChordDiagramAlgebra.diagramComul, chords_isRotation h,
    Finset.powerset_image, Finset.sum_image (injOn_image_rotName D)]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mem_powerset] at hJ
  rw [← Finset.image_sdiff_of_injOn (injOn_rotName D) hJ, mk_restrict_isRotation R h hJ,
    mk_restrict_isRotation R h Finset.sdiff_subset]

/-- The point at which the circle is cut does not matter. Let `E` be `D` cut one endpoint later
and `J` a set of chords of `D`; in `E` the chord named `a` in `D` is named `φ a`, where
`φ 0 = D.pair 0 - 1` and `φ a = a - 1` otherwise. Then `E_(φ J)` and `D_J` close up to the same
chord diagram on the circle. -/
theorem mk_restrict_eq_of_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E)
    {J : Finset ℕ} (hJ : J ⊆ D.chords) :
    ChordDiagram.mk (E.restrict (J.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)) =
      ChordDiagram.mk (D.restrict J) := by
  by_cases h0 : D.IsKept J 0
  · exact (Quot.sound (restrict_isRotation_of_isKept h hJ h0)).symm
  · rw [restrict_isRotation_of_not h hJ h0]

/-- The source's formula `(w₁ · w₂)(D) = (w₁ ⊗ w₂)(δ(D)) = Σ_{J ⊆ [D]} w₁(D_J) w₂(D_{[D] ∖ J})`
for every linear diagram `D` and all functions `w₁`, `w₂`: the sum may be taken over the chords
of `D` itself, so the value of `convolution w₁ w₂` at the circle diagram of `D` does not depend on
the cut `Quot.out` that the definition takes. -/
theorem convolution_mk {R : Type*} [CommRing R] (w₁ w₂ : ChordDiagram → R)
    (D : LinearChordDiagram) :
    convolution w₁ w₂ (.mk D) = ∑ J ∈ D.chords.powerset,
      w₁ (.mk (D.restrict J)) * w₂ (.mk (D.restrict (D.chords \ J))) := by
  let S : LinearChordDiagram → R := fun D => ∑ J ∈ D.chords.powerset,
    w₁ (.mk (D.restrict J)) * w₂ (.mk (D.restrict (D.chords \ J)))
  have hS : ∀ D E, D.IsCutShift E → S D = S E := fun D E h => by
    show _ = ∑ J ∈ E.chords.powerset, _
    rw [chords_isRotation h, Finset.powerset_image, Finset.sum_image (injOn_image_rotName D)]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.mem_powerset] at hJ
    rw [← Finset.image_sdiff_of_injOn (injOn_rotName D) hJ, mk_restrict_eq_of_isRotation h hJ,
      mk_restrict_eq_of_isRotation h Finset.sdiff_subset]
  exact congrArg (Quot.lift S hS) (Quot.out_eq (ChordDiagram.mk D))

/-- The product of weight systems is commutative, as the coproduct of chord diagrams is
cocommutative: a set of chords and its complement change places. -/
theorem convolution_comm {R : Type*} [CommRing R] (w₁ w₂ : ChordDiagram → R) :
    convolution w₁ w₂ = convolution w₂ w₁ := by
  funext C
  refine Finset.sum_nbij' (fun J => (Quot.out C).chords \ J) (fun J => (Quot.out C).chords \ J)
    (fun J _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun J _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun J hJ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hJ))
    (fun J hJ => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hJ)) fun J hJ => ?_
  rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hJ), mul_comm]

/-- `I₀` is a right unit of the product as well. -/
theorem convolution_unit_right (w : ChordDiagram → ℚ) :
    convolution w (degreeIndicator ℚ 0) = w :=
  (convolution_comm _ _).trans (convolution_unit_left w)

/-- The product is linear in its first factor, and so, being commutative, in the second. -/
theorem convolution_add_smul {R : Type*} [CommRing R] (c : R) (w₁ w₁' w₂ : ChordDiagram → R) :
    convolution (w₁ + c • w₁') w₂ = convolution w₁ w₂ + c • convolution w₁' w₂ := by
  funext C
  simp only [convolution, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- The renumbering that moves place `p` back to place `q ≤ p` and shifts the places
`q, …, p - 1` up by one.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.5.6, pdf p. 113.
Catalogue: qt-con-deframing-operator-on-weight-systems. -/
def moveBackPlace (p q y : ℕ) : ℕ := if y = p then q else if q ≤ y ∧ y < p then y + 1 else y

/-- The inverse renumbering of `moveBackPlace p q`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.5.6, pdf p. 113.
Catalogue: qt-con-deframing-operator-on-weight-systems. -/
def moveBackPlaceInv (p q i : ℕ) : ℕ := if i = q then p else if q < i ∧ i ≤ p then i - 1 else i

/-- `moveBackPlaceInv p q` undoes `moveBackPlace p q`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.5.6, pdf p. 113.
Catalogue: qt-con-deframing-operator-on-weight-systems. -/
theorem moveBackPlaceInv_moveBackPlace {p q : ℕ} (h : q ≤ p) (y : ℕ) :
    moveBackPlaceInv p q (moveBackPlace p q y) = y := by
  unfold moveBackPlace moveBackPlaceInv
  split_ifs <;> omega

/-- `moveBackPlace p q` undoes `moveBackPlaceInv p q`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.5.6, pdf p. 113.
Catalogue: qt-con-deframing-operator-on-weight-systems. -/
theorem moveBackPlace_moveBackPlaceInv {p q : ℕ} (h : q ≤ p) (i : ℕ) :
    moveBackPlace p q (moveBackPlaceInv p q i) = i := by
  unfold moveBackPlace moveBackPlaceInv
  split_ifs <;> omega

/-- The diagram `Z` with its endpoint at place `p` moved back to place `q`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.5.6, pdf p. 113.
Catalogue: qt-con-deframing-operator-on-weight-systems. -/
def moveBack (Z : LinearChordDiagram) (p q : ℕ) (hq : q ≤ p) (hp : p < 2 * Z.degree) :
    LinearChordDiagram where
  degree := Z.degree
  pair i := moveBackPlace p q (Z.pair (moveBackPlaceInv p q i))
  pair_pair i := by
    rw [moveBackPlaceInv_moveBackPlace hq, Z.pair_pair, moveBackPlace_moveBackPlaceInv hq]
  pair_eq_self i := by
    constructor
    · intro e
      have e2 := congrArg (moveBackPlaceInv p q) e
      rw [moveBackPlaceInv_moveBackPlace hq] at e2
      have e3 := (Z.pair_eq_self _).1 e2
      unfold moveBackPlaceInv at e3
      split_ifs at e3 <;> omega
    · intro hi
      have e1 : moveBackPlaceInv p q i = i := by
        unfold moveBackPlaceInv
        split_ifs <;> omega
      rw [e1, (Z.pair_eq_self i).2 hi]
      unfold moveBackPlace
      split_ifs <;> omega

/-- Moving an endpoint back to its own place changes nothing.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.5.6, pdf p. 113.
Catalogue: qt-con-deframing-operator-on-weight-systems. -/
theorem moveBack_self (Z : LinearChordDiagram) (p : ℕ) (hp : p < 2 * Z.degree) :
    moveBack Z p p le_rfl hp = Z := by
  refine ext_of_pair fun i => ?_
  show moveBackPlace p p (Z.pair (moveBackPlaceInv p p i)) = Z.pair i
  have e1 : moveBackPlaceInv p p i = i := by
    unfold moveBackPlaceInv
    split_ifs <;> omega
  rw [e1]
  unfold moveBackPlace
  split_ifs <;> omega

/-- Moving the endpoint back one place less far amounts to exchanging two neighbouring places.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §4.5.6, pdf p. 113.
Catalogue: qt-con-deframing-operator-on-weight-systems. -/
theorem moveBack_step (Z : LinearChordDiagram) {p q : ℕ} (hq : q + 1 ≤ p)
    (hp : p < 2 * Z.degree) (i : ℕ) :
    (moveBack Z p (q + 1) hq hp).pair i =
      Equiv.swap q (q + 1) ((moveBack Z p q (by omega) hp).pair (Equiv.swap q (q + 1) i)) := by
  show moveBackPlace p (q + 1) (Z.pair (moveBackPlaceInv p (q + 1) i)) =
    Equiv.swap q (q + 1)
      (moveBackPlace p q (Z.pair (moveBackPlaceInv p q (Equiv.swap q (q + 1) i))))
  have e1 : moveBackPlaceInv p q (Equiv.swap q (q + 1) i) = moveBackPlaceInv p (q + 1) i := by
    unfold moveBackPlaceInv
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [e1]
  generalize Z.pair (moveBackPlaceInv p (q + 1) i) = y
  unfold moveBackPlace
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

section DeframeCut

/-!
### The deframing sum does not depend on the cut

`deframeWeight w C` is a sum over the chords of a cut `Quot.out C` of the circle diagram `C`.
For a function `w` that satisfies the four-term relations the sum is the same for every cut:
an endpoint passes a block of chords that are closed in themselves without changing the value of
`w`, which lets the block `Θᵏ` in front of a diagram be carried once around the circle.
-/

variable {M : Type*} [AddCommGroup M] {w : ChordDiagram → M}

/-- Moving an endpoint back past places that are paired among themselves keeps the value of a
function that satisfies the four-term relations: each chord of the passed block gives one
relation, and their sum is the difference of the two values. -/
theorem moveBack_block (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) (Z : LinearChordDiagram)
    {p q : ℕ} (hq : q ≤ p) (hp : p < 2 * Z.degree)
    (hblock : ∀ i, q ≤ i → i < p → q ≤ Z.pair i ∧ Z.pair i < p) :
    w (.mk (moveBack Z p q hq hp)) = w (.mk Z) := by
  let g : ℕ → M := fun i => if hi : i ≤ p then w (.mk (moveBack Z p i hi hp)) else 0
  have hg : ∀ i (hi : i ≤ p), g i = w (.mk (moveBack Z p i hi hp)) := fun i hi => dif_pos hi
  have key : ∀ a b, a < b → b < p → Z.pair a = b →
      g (a + 1) - g a + (g (b + 1) - g b) = 0 := by
    intro a b hab hb hZ
    have h4 : IsFourTerm (moveBack Z p a (by omega) hp) (moveBack Z p (a + 1) (by omega) hp)
        (moveBack Z p b (by omega) hp) (moveBack Z p (b + 1) (by omega) hp) := by
      refine ⟨rfl, rfl, rfl, a + 1, b + 1, by omega, by omega, ?_, fun i => ?_, fun i => ?_,
        fun i => ?_⟩
      · show moveBackPlace p a (Z.pair (moveBackPlaceInv p a (a + 1))) = b + 1
        have e1 : moveBackPlaceInv p a (a + 1) = a := by
          unfold moveBackPlaceInv
          split_ifs <;> omega
        rw [e1, hZ]
        unfold moveBackPlace
        split_ifs <;> omega
      · rw [Nat.add_sub_cancel]
        exact moveBack_step Z (q := a) (by omega) hp i
      · simp only [Nat.add_sub_cancel]
        show moveBackPlace p b (Z.pair (moveBackPlaceInv p b i)) =
          (fun j => if j = a then b else if a + 1 ≤ j ∧ j < b + 1 then j - 1 else j)
            (moveBackPlace p a (Z.pair (moveBackPlaceInv p a
              (if i = b then a else if a ≤ i ∧ i < b then i + 1 else i))))
        have e1 : moveBackPlaceInv p a (if i = b then a else if a ≤ i ∧ i < b then i + 1 else i) =
            moveBackPlaceInv p b i := by
          unfold moveBackPlaceInv
          split_ifs <;> omega
        rw [e1]
        generalize Z.pair (moveBackPlaceInv p b i) = y
        unfold moveBackPlace
        dsimp only
        split_ifs <;> omega
      · rw [Nat.add_sub_cancel]
        exact moveBack_step Z (q := b) (by omega) hp i
    rw [← hw _ _ _ _ h4, hg _ (by omega), hg a (by omega), hg (b + 1) (by omega), hg b (by omega)]
    abel
  have hsum : ∑ i ∈ Finset.Ico q p, (g (i + 1) - g i) = 0 :=
    Finset.sum_involution (fun i _ => Z.pair i)
      (fun i hi => by
        rw [Finset.mem_Ico] at hi
        rcases lt_or_gt_of_ne ((Z.pair_eq_self i).not.2 (by omega)) with h | h
        · rw [add_comm]
          exact key _ i h hi.2 (Z.pair_pair i)
        · exact key i _ h (hblock i hi.1 hi.2).2 rfl)
      (fun i hi _ => by
        rw [Finset.mem_Ico] at hi
        exact (Z.pair_eq_self i).not.2 (by omega))
      (fun i hi => by
        rw [Finset.mem_Ico] at hi ⊢
        exact hblock i hi.1 hi.2)
      (fun i _ => Z.pair_pair i)
  rw [Finset.sum_Ico_sub g hq, sub_eq_zero, hg p le_rfl, hg q hq, moveBack_self] at hsum
  exact hsum.symm

/-- In `Θᵏ · X`, cutting `X` one endpoint later keeps the value of a function that satisfies the
four-term relations: the first endpoint of `X` is moved back past the `k` isolated chords, and
then the circle is cut one endpoint later. -/
theorem isolatedChords_concat_isRotation (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram,
      IsFourTerm D₁ D₂ D₃ D₄ → w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) (k : ℕ)
    {X Y : LinearChordDiagram} (h : X.IsCutShift Y) :
    w (.mk ((isolatedChords k).concat Y)) = w (.mk ((isolatedChords k).concat X)) := by
  rcases Nat.eq_zero_or_pos X.degree with h0 | h0
  · rw [eq_empty_of_degree X h0, eq_empty_of_degree Y (h.1.trans h0)]
  set Z := (isolatedChords k).concat X with hZdef
  have hZd : Z.degree = k + X.degree := rfl
  have hp : 2 * k < 2 * Z.degree := by omega
  have hblock : ∀ i, 0 ≤ i → i < 2 * k → 0 ≤ Z.pair i ∧ Z.pair i < 2 * k := fun i _ hi => by
    refine ⟨Nat.zero_le _, ?_⟩
    show (if i < 2 * k then (if i < 2 * k then (if i % 2 = 0 then i + 1 else i - 1) else i) else
      _) < _
    rw [if_pos hi, if_pos hi]
    split_ifs <;> omega
  have hrot : (moveBack Z (2 * k) 0 (Nat.zero_le _) hp).IsCutShift
      ((isolatedChords k).concat Y) := by
    refine ⟨by show k + Y.degree = k + X.degree; rw [h.1], fun i hi => ?_⟩
    change i < 2 * (k + X.degree) at hi
    change ((isolatedChords k).concat Y).pair i = (moveBackPlace (2 * k) 0 (Z.pair
      (moveBackPlaceInv (2 * k) 0 ((i + 1) % (2 * (k + X.degree))))) +
        (2 * (k + X.degree) - 1)) % (2 * (k + X.degree))
    have hmod : ∀ y, y < 2 * (k + X.degree) → (y + (2 * (k + X.degree) - 1)) %
        (2 * (k + X.degree)) = if y = 0 then 2 * (k + X.degree) - 1 else y - 1 := by
      intro y hy
      split_ifs with hy0
      · subst hy0
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show y + (2 * (k + X.degree) - 1) = (y - 1) + 2 * (k + X.degree) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hZp : ∀ j, Z.pair j = if j < 2 * k then (if j % 2 = 0 then j + 1 else j - 1) else
        X.pair (j - 2 * k) + 2 * k := fun j => by
      show (if j < 2 * k then (if j < 2 * k then (if j % 2 = 0 then j + 1 else j - 1) else j) else
        X.pair (j - 2 * k) + 2 * k) = _
      split_ifs <;> omega
    have hEp : ∀ j, ((isolatedChords k).concat Y).pair j = if j < 2 * k then
        (if j % 2 = 0 then j + 1 else j - 1) else Y.pair (j - 2 * k) + 2 * k := fun j => by
      show (if j < 2 * k then (if j < 2 * k then (if j % 2 = 0 then j + 1 else j - 1) else j) else
        Y.pair (j - 2 * k) + 2 * k) = _
      split_ifs <;> omega
    rcases Nat.lt_or_ge (i + 1) (2 * (k + X.degree)) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
      by_cases h2 : i < 2 * k
      · have e1 : moveBackPlaceInv (2 * k) 0 (i + 1) = i := by
          unfold moveBackPlaceInv
          rw [if_neg (by omega), if_pos (by omega)]
          omega
        rw [e1, hZp i, hEp i, if_pos h2, if_pos h2]
        have hy : (if i % 2 = 0 then i + 1 else i - 1) < 2 * k ∧
            (if i % 2 = 0 then i + 1 else i - 1) + 1 ≠ 0 := by
          by_cases hpar : i % 2 = 0
          · rw [if_pos hpar]; omega
          · rw [if_neg hpar]; omega
        generalize (if i % 2 = 0 then i + 1 else i - 1) = y at hy ⊢
        have hv : moveBackPlace (2 * k) 0 y = y + 1 := by
          unfold moveBackPlace
          rw [if_neg (by omega), if_pos (by omega)]
        rw [hv, hmod _ (by omega), if_neg hy.2]
        omega
      · have e1 : moveBackPlaceInv (2 * k) 0 (i + 1) = i + 1 := by
          unfold moveBackPlaceInv
          rw [if_neg (by omega), if_neg (by omega)]
        rw [e1, hZp (i + 1), hEp i, if_neg h2, if_neg (show ¬ i + 1 < 2 * k by omega)]
        have hj : i - 2 * k + 1 < 2 * X.degree := by omega
        rw [show i + 1 - 2 * k = i - 2 * k + 1 by omega]
        have hx := pair_lt X hj
        rcases isRotation_pair_succ h hj with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [h5, h6]
          have hv : moveBackPlace (2 * k) 0 (0 + 2 * k) = 0 := by
            unfold moveBackPlace
            split_ifs <;> omega
          rw [hv, hmod 0 (by omega), if_pos rfl]
          omega
        · have hv : moveBackPlace (2 * k) 0 (X.pair (i - 2 * k + 1) + 2 * k) =
              X.pair (i - 2 * k + 1) + 2 * k := by
            unfold moveBackPlace
            split_ifs <;> omega
          rw [hv, hmod _ (by omega), if_neg (by omega)]
          omega
    · have e0 : (i + 1) % (2 * (k + X.degree)) = 0 := by
        rw [show i + 1 = 2 * (k + X.degree) by omega, Nat.mod_self]
      rw [e0]
      have e1 : moveBackPlaceInv (2 * k) 0 0 = 2 * k := by
        unfold moveBackPlaceInv
        rw [if_pos rfl]
      rw [e1, hZp (2 * k), if_neg (lt_irrefl _), Nat.sub_self, hEp i, if_neg (by omega)]
      have h6 := isRotation_pair_last h h0
      have hx := pair_lt X (i := 0) (by omega)
      have hx0 := (X.pair_eq_self 0).not.2 (by omega)
      rw [show i - 2 * k = 2 * X.degree - 1 by omega]
      have hv : moveBackPlace (2 * k) 0 (X.pair 0 + 2 * k) = X.pair 0 + 2 * k := by
        unfold moveBackPlace
        split_ifs <;> omega
      rw [hv, hmod _ (by omega), if_neg (by omega)]
      omega
  rw [← moveBack_block hw Z (Nat.zero_le _) hp hblock]
  exact congrArg w (Quot.sound hrot).symm

/-- The source's sum `Σ_{J ⊆ [D]} (-1)^(n - |J|) • w(Θ^(n - |J|) · D_J)` at a cut `D`, for
`w` with values in an abelian group. -/
def deframeSum (w : ChordDiagram → M) (D : LinearChordDiagram) : M :=
  ∑ J ∈ D.chords.powerset, (-1 : ℤ) ^ (D.degree - J.card) •
    w (.mk ((isolatedChords (D.degree - J.card)).concat (D.restrict J)))

/-- For a function that satisfies the four-term relations the deframing sum is the same on a
linear diagram `D` and on `D` cut one endpoint later. -/
theorem deframeSum_isRotation (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0)
    {D E : LinearChordDiagram} (h : D.IsCutShift E) : deframeSum w E = deframeSum w D := by
  rw [deframeSum, deframeSum, chords_isRotation h, Finset.powerset_image,
    Finset.sum_image (injOn_image_rotName D), h.1]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mem_powerset] at hJ
  rw [Finset.card_image_of_injOn ((injOn_rotName D).mono (Finset.coe_subset.2 hJ))]
  congr 1
  by_cases h0 : D.IsKept J 0
  · exact isolatedChords_concat_isRotation hw _ (restrict_isRotation_of_isKept h hJ h0)
  · rw [restrict_isRotation_of_not h hJ h0]

/-- The deframing sum at the chosen cut of the circle diagram of `D` is the one at `D`. -/
theorem deframeSum_out (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) (D : LinearChordDiagram) :
    deframeSum w (Quot.out (ChordDiagram.mk D)) = deframeSum w D :=
  congrArg (Quot.lift (deframeSum w) fun _ _ h => (deframeSum_isRotation hw h).symm)
    (Quot.out_eq (ChordDiagram.mk D))

variable {R : Type*} [CommRing R]

/-- `deframeWeight` is the deframing sum at the chosen cut. -/
theorem deframeWeight_eq_deframeSum (w : ChordDiagram → R) (C : ChordDiagram) :
    deframeWeight w C = deframeSum w (Quot.out C) := by
  simp [deframeWeight, deframeSum, zsmul_eq_mul]

/-- The source's formula `p*(w)(D) = Σ_{J ⊆ [D]} w((−Θ)^{n−|J|} · D_J)` for a function `w` that
satisfies the four-term relations (as every framed weight system does) and a linear diagram `D`
of order `n`: the sum may be taken over the chords of `D` itself, so the value of
`deframeWeight w` at the circle diagram of `D` does not depend on the cut `Quot.out` that the
definition takes. -/
theorem deframeWeight_mk {w : ChordDiagram → R}
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) (D : LinearChordDiagram) :
    deframeWeight w (.mk D) = ∑ J ∈ D.chords.powerset, (-1) ^ (D.degree - J.card) *
      w (.mk ((isolatedChords (D.degree - J.card)).concat (D.restrict J))) := by
  rw [deframeWeight_eq_deframeSum, deframeSum_out hw]
  simp [deframeSum, zsmul_eq_mul]

end DeframeCut

/-!
### Orders two and three

In order two every four-term quadruple is degenerate, so `A^fr_2` is free on the two chord
diagrams. In order three the relation is used in earnest.
-/

section SmallOrders

/-!
### Orders two and three

In order two the four-term relators vanish and `dim A^fr_2 = 2`. Order three is the first in
which they act: there are five chord diagrams, two independent relations among them, and
`dim A^fr_3 = 3`.
-/

/-- Two crossed chords `{0, 2}, {1, 3}` on a line. -/
def crossedTwo : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then (i + 2) % 4 else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- A linear diagram with two chords is one of three: side by side, crossed or nested. -/
theorem pair_cases_two (D : LinearChordDiagram) (hD : D.degree = 2) :
    (D.pair 0 = 1 ∧ D.pair 1 = 0 ∧ D.pair 2 = 3 ∧ D.pair 3 = 2) ∨
    (D.pair 0 = 2 ∧ D.pair 1 = 3 ∧ D.pair 2 = 0 ∧ D.pair 3 = 1) ∨
    (D.pair 0 = 3 ∧ D.pair 1 = 2 ∧ D.pair 2 = 1 ∧ D.pair 3 = 0) := by
  have hf : ∀ i, D.pair i = i ↔ 4 ≤ i := fun i => by rw [D.pair_eq_self, hD]
  have l : ∀ i < 4, D.pair i < 4 := fun i hi => by
    by_contra h
    have e := (hf (D.pair i)).2 (by omega)
    rw [D.pair_pair] at e
    have := (hf i).1 e.symm
    omega
  have inv : ∀ i j, D.pair i = j → D.pair j = i := fun i j e => by rw [← e, D.pair_pair]
  have n0 := (hf 0).not.2 (by omega)
  have n1 := (hf 1).not.2 (by omega)
  have n2 := (hf 2).not.2 (by omega)
  have l0 := l 0 (by omega)
  have l1 := l 1 (by omega)
  have l2 := l 2 (by omega)
  rcases (by omega : D.pair 0 = 1 ∨ D.pair 0 = 2 ∨ D.pair 0 = 3) with e | e | e
  · have e1 := inv _ _ e
    have e2 : D.pair 2 = 3 := by
      rcases (by omega : D.pair 2 = 0 ∨ D.pair 2 = 1 ∨ D.pair 2 = 3) with x | x | x
      · have := inv _ _ x; omega
      · have := inv _ _ x; omega
      · exact x
    exact Or.inl ⟨e, e1, e2, inv _ _ e2⟩
  · have e2 := inv _ _ e
    have e1 : D.pair 1 = 3 := by
      rcases (by omega : D.pair 1 = 0 ∨ D.pair 1 = 2 ∨ D.pair 1 = 3) with x | x | x
      · have := inv _ _ x; omega
      · have := inv _ _ x; omega
      · exact x
    exact Or.inr (Or.inl ⟨e, e1, e2, inv _ _ e1⟩)
  · have e3 := inv _ _ e
    have e1 : D.pair 1 = 2 := by
      rcases (by omega : D.pair 1 = 0 ∨ D.pair 1 = 2 ∨ D.pair 1 = 3) with x | x | x
      · have := inv _ _ x; omega
      · exact x
      · have := inv _ _ x; omega
    exact Or.inr (Or.inr ⟨e, e1, inv _ _ e1, e3⟩)

/-- Two linear diagrams with two chords are equal if their first four partners agree. -/
theorem ext_two {D E : LinearChordDiagram} (hD : D.degree = 2) (hE : E.degree = 2)
    (h : ∀ i < 4, D.pair i = E.pair i) : D = E := by
  ext k
  · rw [hD, hE]
  · by_cases hk : k < 4
    · exact h k hk
    · rw [(D.pair_eq_self k).2 (by omega), (E.pair_eq_self k).2 (by omega)]

/-- A chord diagram with two chords is the crossed one or the one with chords side by side;
the nested linear diagram is the latter cut elsewhere. -/
theorem mk_eq_two (D : LinearChordDiagram) (hD : D.degree = 2) :
    ChordDiagram.mk D = if D.pair 0 = 2 then ChordDiagram.mk crossedTwo
      else ChordDiagram.mk (isolatedChords 2) := by
  rcases pair_cases_two D hD with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
  · rw [if_neg (by omega)]
    congr 1
    refine ext_two hD rfl fun i hi => ?_
    interval_cases i
    · rw [e0]; rfl
    · rw [e1]; rfl
    · rw [e2]; rfl
    · rw [e3]; rfl
  · rw [if_pos e0]
    congr 1
    refine ext_two hD rfl fun i hi => ?_
    interval_cases i
    · rw [e0]; rfl
    · rw [e1]; rfl
    · rw [e2]; rfl
    · rw [e3]; rfl
  · rw [if_neg (by omega)]
    refine (Quot.sound ⟨hD, fun i hi => ?_⟩).symm
    have hi4 : i < 4 := hi
    interval_cases i
    · rw [e0]; rfl
    · rw [e1]; rfl
    · rw [e2]; rfl
    · rw [e3]; rfl

/-- The same among the chord diagrams of order two. -/
theorem subtype_eq_two (D : LinearChordDiagram) (hD : D.degree = 2) :
    (⟨ChordDiagram.mk D, hD⟩ : {C : ChordDiagram // C.degree = 2}) =
      if D.pair 0 = 2 then ⟨ChordDiagram.mk crossedTwo, rfl⟩
      else ⟨ChordDiagram.mk (isolatedChords 2), rfl⟩ := by
  split_ifs with hp
  · exact Subtype.ext ((mk_eq_two D hD).trans (if_pos hp))
  · exact Subtype.ext ((mk_eq_two D hD).trans (if_neg hp))

/-- In order two the four-term relators vanish: each quadruple repeats its two diagrams with
opposite signs. -/
theorem fourTermRelators_two (R : Type*) [CommRing R] : fourTermRelators R 2 = ⊥ := by
  rw [fourTermRelators, Submodule.span_eq_bot]
  rintro x ⟨D, h, ⟨-, -, -, a, b, ha, hab, hb, h2, h3, h4⟩, rfl⟩
  rw [subtype_eq_two _ (h 0), subtype_eq_two _ (h 1), subtype_eq_two _ (h 2),
    subtype_eq_two _ (h 3)]
  have ha4 : a < 4 := by
    have := ((D 0).pair_eq_self a).not.1 (by omega)
    rw [h 0] at this
    omega
  rcases pair_cases_two (D 0) (h 0) with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ |
      ⟨e0, e1, e2, e3⟩ <;>
    interval_cases a <;> simp only [e1, e2, e3] at hb <;> subst hb <;> (try omega) <;>
    simp [h2, h3, h4, Equiv.swap_apply_def, e0, e1]

/-- Two chords side by side and two crossed chords are different chord diagrams. -/
theorem mk_isolatedChords_two_ne :
    ChordDiagram.mk (isolatedChords 2) ≠ ChordDiagram.mk crossedTwo := by
  intro hm
  have inv : ∀ D E : LinearChordDiagram, D.IsCutShift E →
      (D.degree = 2 ∧ D.pair 0 = 2) = (E.degree = 2 ∧ E.pair 0 = 2) := by
    rintro D E ⟨hdeg, hp⟩
    apply propext
    by_cases hd : D.degree = 2
    · have e := hp 0 (by omega)
      rw [hd] at e
      rcases pair_cases_two D hd with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ <;>
        simp only [e1] at e <;> omega
    · constructor <;> rintro ⟨h1, -⟩ <;> omega
  have key := congrArg
    (Quot.lift (fun D : LinearChordDiagram => D.degree = 2 ∧ D.pair 0 = 2) inv) hm
  have k1 : (isolatedChords 2).degree = 2 ∧ (isolatedChords 2).pair 0 = 2 :=
    cast key.symm (⟨rfl, rfl⟩ : crossedTwo.degree = 2 ∧ crossedTwo.pair 0 = 2)
  exact absurd k1.2 (by decide)

/-- Over a field, `dim A^fr_2 = 2`. -/
theorem finrank_framedModule_two (K : Type*) [Field K] :
    Module.finrank K (FramedModule K 2) = 2 := by
  classical
  let X : {C : ChordDiagram // C.degree = 2} := ⟨ChordDiagram.mk crossedTwo, rfl⟩
  let Y : {C : ChordDiagram // C.degree = 2} := ⟨ChordDiagram.mk (isolatedChords 2), rfl⟩
  have hXY : Y ≠ X := fun h => mk_isolatedChords_two_ne (congrArg Subtype.val h)
  have hC : ∀ C : {C : ChordDiagram // C.degree = 2}, C = X ∨ C = Y := by
    rintro ⟨C, hC⟩
    obtain ⟨D, rfl⟩ := Quot.exists_rep C
    have := subtype_eq_two D hC
    split_ifs at this
    · exact Or.inl this
    · exact Or.inr this
  let e : {C : ChordDiagram // C.degree = 2} ≃ Bool :=
    { toFun := fun C => decide (C = X)
      invFun := fun b => if b then X else Y
      left_inv := fun C => by
        rcases hC C with rfl | rfl
        · simp
        · simp [hXY]
      right_inv := fun b => by
        cases b
        · simp [hXY]
        · simp }
  rw [((Submodule.quotEquivOfEqBot _ (fourTermRelators_two K)).trans
    (Finsupp.domLCongr e)).finrank_eq, Module.finrank_finsupp_self, Fintype.card_bool]

open ChordDiagramOrderThree

/-- Three chords side by side are `Θ³`. -/
theorem petals_eq : petals = isolatedChords 3 := ext_six rfl rfl (by decide)

/-- The two cuts of the chain close up to one chord diagram. -/
theorem mk_chainRotated : ChordDiagram.mk chainRotated = ChordDiagram.mk chain :=
  Quot.sound isRotation_chainRotated

/-- The four-term relation at work in `A^fr_3`, over any commutative ring: the triangle plus the
crossed pair with a chord beside it is twice the chain. -/
theorem framedModule_three_fourTerm (R : Type*) [CommRing R] :
    (Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk triangle, rfl⟩ 1) :
        FramedModule R 3) +
        Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk crossIsolated, rfl⟩ 1) =
      2 • Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk chain, rfl⟩ 1) := by
  have hx : (Finsupp.single ⟨.mk triangle, rfl⟩ 1 - Finsupp.single ⟨.mk chain, rfl⟩ 1 +
      Finsupp.single ⟨.mk crossIsolated, rfl⟩ 1 - Finsupp.single ⟨.mk chainRotated, rfl⟩ 1 :
        {C : ChordDiagram // C.degree = 3} →₀ R) ∈ fourTermRelators R 3 :=
    Submodule.subset_span ⟨![chain, triangle, chainRotated, crossIsolated],
      fun i => by fin_cases i <;> rfl, isFourTerm_chain, rfl⟩
  have hrot : (⟨.mk chainRotated, rfl⟩ : {C : ChordDiagram // C.degree = 3}) =
      ⟨.mk chain, rfl⟩ := Subtype.ext mk_chainRotated
  rw [hrot] at hx
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add] at h0
  rw [two_nsmul, ← sub_eq_zero, ← h0]
  abel

/-- The triangle is its only cut: a linear diagram closes up to it only if it is equal to it. -/
theorem mk_eq_mk_triangle_iff (D : LinearChordDiagram) :
    ChordDiagram.mk D = ChordDiagram.mk triangle ↔ D = triangle := by
  refine ⟨fun hm => ?_, fun h => h ▸ rfl⟩
  have inv : ∀ D E : LinearChordDiagram, D.IsCutShift E →
      (D.degree = 3 ∧ ∀ i < 6, D.pair i = (i + 3) % 6) =
        (E.degree = 3 ∧ ∀ i < 6, E.pair i = (i + 3) % 6) := by
    rintro D E ⟨hdeg, hp⟩
    refine propext ⟨fun ⟨hd, h⟩ => ⟨hdeg.trans hd, fun i hi => ?_⟩,
      fun ⟨he, h⟩ => ⟨hdeg.symm.trans he, fun j hj => ?_⟩⟩
    · have e := hp i (by omega)
      rw [hd] at e
      rw [e, h _ (Nat.mod_lt _ (by norm_num))]
      omega
    · have hd : D.degree = 3 := hdeg.symm.trans he
      have e := hp ((j + 5) % 6) (by omega)
      rw [hd, h _ (Nat.mod_lt _ (by norm_num)), show ((j + 5) % 6 + 1) % (2 * 3) = j by omega]
        at e
      have := pair_lt D (i := j) (by omega)
      omega
  have key := congrArg (Quot.lift (fun D : LinearChordDiagram =>
    D.degree = 3 ∧ ∀ i < 6, D.pair i = (i + 3) % 6) inv) hm
  obtain ⟨hd, h⟩ : D.degree = 3 ∧ ∀ i < 6, D.pair i = (i + 3) % 6 :=
    cast key.symm ⟨rfl, fun i hi => by interval_cases i <;> decide⟩
  refine ext_six hd rfl fun k hk => ?_
  rw [h k hk]
  interval_cases k <;> decide

/-- The chain and the triangle are different chord diagrams. -/
theorem mk_chain_ne_mk_triangle : ChordDiagram.mk chain ≠ ChordDiagram.mk triangle :=
  fun h => absurd (congrArg (fun D => D.pair 0) ((mk_eq_mk_triangle_iff _).1 h)) (by decide)

/-- The crossed pair with a chord beside it and the triangle are different chord diagrams. -/
theorem mk_crossIsolated_ne_mk_triangle :
    ChordDiagram.mk crossIsolated ≠ ChordDiagram.mk triangle :=
  fun h => absurd (congrArg (fun D => D.pair 0) ((mk_eq_mk_triangle_iff _).1 h)) (by decide)

/-- In order three there are four-term relators other than zero. -/
theorem fourTermRelators_three_ne_bot : fourTermRelators ℤ 3 ≠ ⊥ := by
  intro hbot
  have hx : (Finsupp.single ⟨.mk triangle, rfl⟩ 1 - Finsupp.single ⟨.mk chain, rfl⟩ 1 +
      Finsupp.single ⟨.mk crossIsolated, rfl⟩ 1 - Finsupp.single ⟨.mk chainRotated, rfl⟩ 1 :
        {C : ChordDiagram // C.degree = 3} →₀ ℤ) ∈ fourTermRelators ℤ 3 :=
    Submodule.subset_span ⟨![chain, triangle, chainRotated, crossIsolated],
      fun i => by fin_cases i <;> rfl, isFourTerm_chain, rfl⟩
  rw [hbot, Submodule.mem_bot] at hx
  have h1 := DFunLike.congr_fun hx ⟨.mk triangle, rfl⟩
  have n1 : (⟨.mk chain, rfl⟩ : {C : ChordDiagram // C.degree = 3}) ≠ ⟨.mk triangle, rfl⟩ :=
    fun h => mk_chain_ne_mk_triangle (congrArg Subtype.val h)
  have n2 : (⟨.mk crossIsolated, rfl⟩ : {C : ChordDiagram // C.degree = 3}) ≠
      ⟨.mk triangle, rfl⟩ := fun h => mk_crossIsolated_ne_mk_triangle (congrArg Subtype.val h)
  have n3 : (⟨.mk chainRotated, rfl⟩ : {C : ChordDiagram // C.degree = 3}) ≠
      ⟨.mk triangle, rfl⟩ := fun h =>
    mk_chain_ne_mk_triangle (mk_chainRotated.symm.trans (congrArg Subtype.val h))
  simp [n1, n2, n3] at h1

/-- The four-term relations kill no chord diagram: the class of each chord diagram of order `n`
in `A^fr_n` over `ℚ` is not zero. -/
theorem framedModule_single_ne_zero (n : ℕ) (C : {C : ChordDiagram // C.degree = n}) :
    (Submodule.Quotient.mk (Finsupp.single C 1) : FramedModule ℚ n) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have hle : fourTermRelators ℚ n ≤
      LinearMap.ker (Finsupp.linearCombination ℚ fun _ => (1 : ℚ)) :=
    Submodule.span_le.2 (by rintro x ⟨D, hD, -, rfl⟩; simp)
  have := hle h
  simp at this

/-- In order three the four-term relations are felt in the quotient: a combination of chord
diagrams that is not zero has the class zero in `A^fr_3`. -/
theorem framedModule_three_ker_ne_bot :
    ∃ x : {C : ChordDiagram // C.degree = 3} →₀ ℤ,
      x ≠ 0 ∧ (Submodule.Quotient.mk x : FramedModule ℤ 3) = 0 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 fourTermRelators_three_ne_bot
  exact ⟨x, hx0, (Submodule.Quotient.mk_eq_zero _).2 hx⟩

/-- The four-term relation at work in `A^fr_3`, over any commutative ring: three parallel chords
and three chords side by side have the same class. -/
theorem framedModule_three_parallel (R : Type*) [CommRing R] :
    (Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk nestIsolated, rfl⟩ 1) :
        FramedModule R 3) =
      Submodule.Quotient.mk (Finsupp.single ⟨ChordDiagram.mk (isolatedChords 3), rfl⟩ 1) := by
  have hx : (Finsupp.single ⟨.mk crossIsolatedRotated, rfl⟩ 1 -
      Finsupp.single ⟨.mk petals, rfl⟩ 1 + Finsupp.single ⟨.mk nestIsolated, rfl⟩ 1 -
      Finsupp.single ⟨.mk crossIsolatedRotated, rfl⟩ 1 :
        {C : ChordDiagram // C.degree = 3} →₀ R) ∈ fourTermRelators R 3 :=
    Submodule.subset_span ⟨![petals, crossIsolatedRotated, crossIsolatedRotated, nestIsolated],
      fun i => by fin_cases i <;> rfl, isFourTerm_petals, rfl⟩
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add] at h0
  have hp : (⟨.mk petals, rfl⟩ : {C : ChordDiagram // C.degree = 3}) =
      ⟨.mk (isolatedChords 3), rfl⟩ := Subtype.ext (congrArg ChordDiagram.mk petals_eq)
  rw [← hp, ← sub_eq_zero, ← h0]
  abel

/-- Over a field, `dim A^fr_3 = 3`. Of the five chord diagrams with three chords, the four-term
relations identify three parallel chords with three chords side by side, make the triangle
twice the chain minus the crossed pair with a chord beside it, and do nothing more: the classes
of `Θ³`, of the crossed pair with a chord beside it and of the chain form a basis. -/
theorem finrank_framedModule_three (K : Type*) [Field K] :
    Module.finrank K (FramedModule K 3) = 3 := by
  classical
  let v : ℕ → Fin 3 → K := fun c =>
    ![if c = 0 then 1 else 0, if c = 1 then 1 else if c = 3 then -1 else 0,
      if c = 2 then 1 else if c = 3 then 2 else 0]
  have hv : v 1 + v 3 = v 2 + v 2 := by
    ext i
    fin_cases i <;> simp [v, one_add_one_eq_two]
  let Φ₀ : ({C : ChordDiagram // C.degree = 3} →₀ K) →ₗ[K] (Fin 3 → K) :=
    Finsupp.lift (Fin 3 → K) K _ fun C => v (crossings C.1)
  have hΦ₀ : ∀ C, Φ₀ (Finsupp.single C 1) = v (crossings C.1) := fun C => by simp [Φ₀]
  have hΦ : fourTermRelators K 3 ≤ LinearMap.ker Φ₀ := Submodule.span_le.2 (by
    rintro x ⟨D, h, h4, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_sub, hΦ₀, hΦ₀, hΦ₀, hΦ₀]
    exact crossings_fourTerm v hv h4 (h 0))
  let Φ : FramedModule K 3 →ₗ[K] (Fin 3 → K) := (fourTermRelators K 3).liftQ Φ₀ hΦ
  let e : LinearChordDiagram → FramedModule K 3 := fun D =>
    if h : D.degree = 3 then Submodule.Quotient.mk (Finsupp.single ⟨.mk D, h⟩ 1) else 0
  have he : ∀ (D : LinearChordDiagram) (h : D.degree = 3),
      (Submodule.Quotient.mk (Finsupp.single ⟨.mk D, h⟩ 1) : FramedModule K 3) = e D :=
    fun D h => by simp only [e, dif_pos h]
  have hΦe : ∀ (D : LinearChordDiagram), D.degree = 3 → Φ (e D) = v (crossings (.mk D)) :=
    fun D h => by rw [← he D h]; exact hΦ₀ _
  let Ψ : (Fin 3 → K) →ₗ[K] FramedModule K 3 :=
    Fintype.linearCombination K ![e petals, e crossIsolated, e chain]
  have hΨ : ∀ t, Ψ t = t 0 • e petals + t 1 • e crossIsolated + t 2 • e chain := fun t => by
    simp [Ψ, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have h1 : Φ ∘ₗ Ψ = LinearMap.id := LinearMap.ext fun t => by
    rw [LinearMap.comp_apply, hΨ, map_add, map_add, map_smul, map_smul, map_smul, hΦe _ rfl,
      hΦe _ rfl, hΦe _ rfl, crossings_petals, crossings_crossIsolated, crossings_chain]
    ext i
    fin_cases i <;> simp [v]
  have h2 : Ψ ∘ₗ Φ = LinearMap.id := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_)
    obtain ⟨C, hC⟩ := C
    obtain ⟨D, rfl⟩ := Quot.exists_rep C
    change Ψ (Φ (Submodule.Quotient.mk (Finsupp.single ⟨.mk D, hC⟩ 1))) =
      Submodule.Quotient.mk (Finsupp.single ⟨.mk D, hC⟩ 1)
    have key : ∀ E : LinearChordDiagram, E.degree = 3 → ChordDiagram.mk D = .mk E →
        (Submodule.Quotient.mk (Finsupp.single ⟨.mk D, hC⟩ 1) : FramedModule K 3) = e E :=
      fun E hE hDE => by
        rw [← he E hE]
        congr 2
        exact Subtype.ext hDE
    have hpar : e nestIsolated = e petals := by
      rw [← he _ rfl, ← he _ rfl, framedModule_three_parallel K]
      congr 2
      exact Subtype.ext (congrArg ChordDiagram.mk petals_eq.symm)
    have htri : e triangle = (2 : K) • e chain - e crossIsolated := by
      have := framedModule_three_fourTerm K
      rw [he _ rfl, he _ rfl, he _ rfl] at this
      rw [eq_sub_iff_add_eq, this, two_nsmul, two_smul]
    rcases mk_cases D hC with h | h | h | h | h
    · rw [key _ rfl h, hΦe _ rfl, crossings_petals, hΨ]
      simp [v]
    · rw [key _ rfl h, hΦe _ rfl, crossings_nestIsolated, hΨ, hpar]
      simp [v]
    · rw [key _ rfl h, hΦe _ rfl, crossings_crossIsolated, hΨ]
      simp [v]
    · rw [key _ rfl h, hΦe _ rfl, crossings_chain, hΨ]
      simp [v]
    · rw [key _ rfl h, hΦe _ rfl, crossings_triangle, hΨ, htri]
      simp [v]
      abel
  exact (LinearEquiv.ofLinearMap Φ Ψ h1 h2).finrank_eq.trans (Module.finrank_fin_fun K)

/-!
### The deframing operator in order two

The two chord diagrams of order two are the crossed one `X` and `Θ²`. For every `w`,
`p*(w)(X) = w(X) - w(Θ²)` and `p*(w)(Θ²) = 0`; the cut of the circle does not matter in this
order.
-/

/-- Two nested chords `{0, 3}, {1, 2}` on a line. -/
def nestedTwo : LinearChordDiagram where
  degree := 2
  pair i := if i < 4 then 3 - i else i
  pair_pair i := by split_ifs <;> omega
  pair_eq_self i := by split_ifs <;> omega

/-- `Θ^k · Θ^l = Θ^(k + l)` as linear diagrams. -/
theorem isolatedChords_concat (k l : ℕ) :
    (isolatedChords k).concat (isolatedChords l) = isolatedChords (k + l) :=
  ext_of_pair fun i => by
    simp only [concat, isolatedChords]
    split_ifs <;> omega

/-- The empty diagram is a unit for the concatenation on the right. -/
theorem concat_empty (D : LinearChordDiagram) : D.concat empty = D :=
  ext_of_pair fun i => by
    simp only [concat, empty, id_eq]
    split_ifs with h
    · rfl
    · rw [(D.pair_eq_self i).2 (by omega)]
      omega

/-- The empty diagram `Θ^0` is a unit for the concatenation on the left. -/
theorem isolatedChords_zero_concat (D : LinearChordDiagram) : (isolatedChords 0).concat D = D :=
  ext_of_pair fun i => by simp [concat, isolatedChords]

/-- A linear diagram restricted to one of its chords is the one-chord diagram. -/
theorem restrict_singleton (D : LinearChordDiagram) {a : ℕ} (ha : a ∈ D.chords) :
    D.restrict {a} = isolatedChords 1 :=
  eq_theta_of_degree _ ((degree_restrict D (Finset.singleton_subset_iff.2 ha)).trans
    (Finset.card_singleton a))

/-- The nested linear diagram closes up to the chord diagram with two chords side by side. -/
theorem mk_nestedTwo : ChordDiagram.mk nestedTwo = ChordDiagram.mk (isolatedChords 2) :=
  (mk_eq_two nestedTwo rfl).trans (if_neg (by decide))

/-- The only linear diagram that closes up to the crossed chord diagram is the crossed one. -/
theorem eq_crossedTwo_of_mk {D : LinearChordDiagram}
    (h : ChordDiagram.mk D = ChordDiagram.mk crossedTwo) : D = crossedTwo := by
  have hD : D.degree = 2 := congrArg ChordDiagram.degree h
  have h2 : D.pair 0 = 2 := by
    by_contra hne
    exact mk_isolatedChords_two_ne ((if_neg hne ▸ mk_eq_two D hD).symm.trans h)
  refine ext_two hD rfl fun i hi => ?_
  rcases pair_cases_two D hD with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
  · omega
  · interval_cases i
    · rw [e0]; rfl
    · rw [e1]; rfl
    · rw [e2]; rfl
    · rw [e3]; rfl
  · omega

/-- A linear diagram that closes up to two chords side by side is that one or the nested one. -/
theorem eq_of_mk_isolatedChords_two {D : LinearChordDiagram}
    (h : ChordDiagram.mk D = ChordDiagram.mk (isolatedChords 2)) :
    D = isolatedChords 2 ∨ D = nestedTwo := by
  have hD : D.degree = 2 := congrArg ChordDiagram.degree h
  rcases pair_cases_two D hD with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩
  · refine Or.inl (ext_two hD rfl fun i hi => ?_)
    interval_cases i
    · rw [e0]; rfl
    · rw [e1]; rfl
    · rw [e2]; rfl
    · rw [e3]; rfl
  · exact absurd ((if_pos e0 ▸ mk_eq_two D hD).symm.trans h).symm mk_isolatedChords_two_ne
  · refine Or.inr (ext_two hD rfl fun i hi => ?_)
    interval_cases i
    · rw [e0]; rfl
    · rw [e1]; rfl
    · rw [e2]; rfl
    · rw [e3]; rfl

/-- The deframed weight at two crossed chords `X` is `w(X) - w(Θ²)`, for every `w`: of the four
sets of chords, the empty one and the full one give `w(Θ²)` and `w(X)`, and each single chord
gives `-w(Θ · Θ)`. -/
theorem deframeWeight_crossedTwo {R : Type*} [CommRing R] (w : ChordDiagram → R) :
    deframeWeight w (.mk crossedTwo) = w (.mk crossedTwo) - w (.mk (isolatedChords 2)) := by
  have hc : crossedTwo.chords = {0, 1} := by decide
  have h0 : crossedTwo.restrict {0} = isolatedChords 1 :=
    restrict_singleton _ (by rw [hc]; decide)
  have h1 : crossedTwo.restrict {1} = isolatedChords 1 :=
    restrict_singleton _ (by rw [hc]; decide)
  have h01 : crossedTwo.restrict {0, 1} = crossedTwo := hc ▸ restrict_chords _
  have e2 : (isolatedChords (crossedTwo.degree - (∅ : Finset ℕ).card)).concat empty =
      isolatedChords 2 := concat_empty _
  have e1 : (isolatedChords (crossedTwo.degree - ({0} : Finset ℕ).card)).concat
      (isolatedChords 1) = isolatedChords 2 := isolatedChords_concat 1 1
  have e1' : (isolatedChords (crossedTwo.degree - ({1} : Finset ℕ).card)).concat
      (isolatedChords 1) = isolatedChords 2 := isolatedChords_concat 1 1
  have e0 : (isolatedChords (crossedTwo.degree - ({0, 1} : Finset ℕ).card)).concat crossedTwo =
      crossedTwo := isolatedChords_zero_concat _
  rw [deframeWeight, eq_crossedTwo_of_mk (mk_out _), hc,
    show ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, restrict_empty, h0, h1, h01, e2, e1, e1', e0]
  simp [crossedTwo]
  ring

/-- The deframed weight vanishes at two chords side by side, for every `w`: whichever way the
circle is cut, the four sets of chords all give `w(Θ²)`, with the signs `+`, `-`, `-`, `+`. This
is the one-term relation for `p*(w)` on the smallest diagram with an isolated chord where the
sum has more than two terms. -/
theorem deframeWeight_isolatedChords_two {R : Type*} [CommRing R] (w : ChordDiagram → R) :
    deframeWeight w (.mk (isolatedChords 2)) = 0 := by
  rcases eq_of_mk_isolatedChords_two (mk_out (.mk (isolatedChords 2))) with hout | hout
  · have hc : (isolatedChords 2).chords = {0, 2} := by decide
    have h0 : (isolatedChords 2).restrict {0} = isolatedChords 1 :=
      restrict_singleton _ (by rw [hc]; decide)
    have h2 : (isolatedChords 2).restrict {2} = isolatedChords 1 :=
      restrict_singleton _ (by rw [hc]; decide)
    have h02 : (isolatedChords 2).restrict {0, 2} = isolatedChords 2 := hc ▸ restrict_chords _
    have e2 : (isolatedChords ((isolatedChords 2).degree - (∅ : Finset ℕ).card)).concat empty =
        isolatedChords 2 := concat_empty _
    have e1 : (isolatedChords ((isolatedChords 2).degree - ({0} : Finset ℕ).card)).concat
        (isolatedChords 1) = isolatedChords 2 := isolatedChords_concat 1 1
    have e1' : (isolatedChords ((isolatedChords 2).degree - ({2} : Finset ℕ).card)).concat
        (isolatedChords 1) = isolatedChords 2 := isolatedChords_concat 1 1
    have e0 : (isolatedChords ((isolatedChords 2).degree - ({0, 2} : Finset ℕ).card)).concat
        (isolatedChords 2) = isolatedChords 2 := isolatedChords_zero_concat _
    rw [deframeWeight, hout, hc,
      show ({0, 2} : Finset ℕ).powerset = {∅, {0}, {2}, {0, 2}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, restrict_empty, h0, h2, h02, e2, e1,
      e1', e0]
    simp [isolatedChords]
  · have hc : nestedTwo.chords = {0, 1} := by decide
    have h0 : nestedTwo.restrict {0} = isolatedChords 1 :=
      restrict_singleton _ (by rw [hc]; decide)
    have h1 : nestedTwo.restrict {1} = isolatedChords 1 :=
      restrict_singleton _ (by rw [hc]; decide)
    have h01 : nestedTwo.restrict {0, 1} = nestedTwo := hc ▸ restrict_chords _
    have e2 : (isolatedChords (nestedTwo.degree - (∅ : Finset ℕ).card)).concat empty =
        isolatedChords 2 := concat_empty _
    have e1 : (isolatedChords (nestedTwo.degree - ({0} : Finset ℕ).card)).concat
        (isolatedChords 1) = isolatedChords 2 := isolatedChords_concat 1 1
    have e1' : (isolatedChords (nestedTwo.degree - ({1} : Finset ℕ).card)).concat
        (isolatedChords 1) = isolatedChords 2 := isolatedChords_concat 1 1
    have e0 : (isolatedChords (nestedTwo.degree - ({0, 1} : Finset ℕ).card)).concat nestedTwo =
        nestedTwo := isolatedChords_zero_concat _
    rw [deframeWeight, hout, hc,
      show ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, restrict_empty, h0, h1, h01, e2, e1,
      e1', e0, mk_nestedTwo]
    simp [nestedTwo]

/-- In order two `p*` is a projector: deframing twice is deframing once at the crossed chord
diagram, for every `w`. -/
theorem deframeWeight_deframeWeight_crossedTwo {R : Type*} [CommRing R] (w : ChordDiagram → R) :
    deframeWeight (deframeWeight w) (.mk crossedTwo) = deframeWeight w (.mk crossedTwo) := by
  rw [deframeWeight_crossedTwo (deframeWeight w), deframeWeight_isolatedChords_two, sub_zero]

/-- The product at two crossed chords `X`, for all `w₁` and `w₂`: as
`δ(X) = 1 ⊗ X + 2 Θ ⊗ Θ + X ⊗ 1`, the value is `w₁(∅) w₂(X) + 2 w₁(Θ) w₂(Θ) + w₁(X) w₂(∅)`. -/
theorem convolution_crossedTwo {R : Type*} [CommRing R] (w₁ w₂ : ChordDiagram → R) :
    convolution w₁ w₂ (.mk crossedTwo) = w₁ (.mk empty) * w₂ (.mk crossedTwo) +
      2 * (w₁ (.mk (isolatedChords 1)) * w₂ (.mk (isolatedChords 1))) +
        w₁ (.mk crossedTwo) * w₂ (.mk empty) := by
  have hc : crossedTwo.chords = {0, 1} := by decide
  have h0 : crossedTwo.restrict {0} = isolatedChords 1 :=
    restrict_singleton _ (by rw [hc]; decide)
  have h1 : crossedTwo.restrict {1} = isolatedChords 1 :=
    restrict_singleton _ (by rw [hc]; decide)
  have h01 : crossedTwo.restrict {0, 1} = crossedTwo := hc ▸ restrict_chords _
  rw [convolution_mk, hc, show ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, show ({0, 1} : Finset ℕ) \ ∅ = {0, 1} by decide,
    show ({0, 1} : Finset ℕ) \ {0} = {1} by decide, show ({0, 1} : Finset ℕ) \ {1} = {0} by decide,
    show ({0, 1} : Finset ℕ) \ {0, 1} = ∅ by decide, restrict_empty, h0, h1, h01]
  ring

/-- The deframed weight of the weight that is `1` on every chord diagram is the indicator of the
empty diagram: the signs `(-1) ^ (n - |J|)` add up to zero as soon as there is a chord. -/
theorem deframeWeight_indicatorSum : deframeWeight (indicatorSum ℚ) = degreeIndicator ℚ 0 := by
  funext C
  have hcard := card_chords (Quot.out C)
  have key : ∀ J ∈ (Quot.out C).chords.powerset,
      ((-1 : ℚ) ^ ((Quot.out C).degree - J.card) * indicatorSum ℚ
        (.mk ((isolatedChords ((Quot.out C).degree - J.card)).concat ((Quot.out C).restrict J)))) =
        (-1) ^ (Quot.out C).degree * ((-1 : ℤ) ^ J.card : ℤ) := fun J hJ => by
    have hle : J.card ≤ (Quot.out C).degree :=
      hcard ▸ Finset.card_le_card (Finset.mem_powerset.1 hJ)
    rw [indicatorSum, mul_one]
    push_cast
    rw [← pow_add, show (Quot.out C).degree + J.card = (Quot.out C).degree - J.card + 2 * J.card by
      omega, pow_add, pow_mul]
    norm_num
  rw [deframeWeight, Finset.sum_congr rfl key, ← Finset.mul_sum, ← Int.cast_sum,
    Finset.sum_powerset_neg_one_pow_card, degreeIndicator, ← degree_out C, ← hcard]
  by_cases h : (Quot.out C).chords = ∅
  · simp [h]
  · simp [h, Finset.card_eq_zero]

/-!
### The deframing operator in every order

`p*` is linear, keeps the order, and is the identity on the weights that vanish on the chord
diagrams with an isolated chord.
-/

/-- A diagram that begins with an isolated chord `Θ` has an isolated chord. -/
theorem hasIsolatedChord_isolatedChords_concat (k : ℕ) (E : LinearChordDiagram) :
    ((isolatedChords (k + 1)).concat E).HasIsolatedChord :=
  ⟨0, by simp [concat, isolatedChords], fun j h0 h1 => by
    simp [concat, isolatedChords] at h1
    omega⟩

/-- The deframing sum of a function that vanishes on the diagrams with an isolated chord
is the value of the function, only the full set of chords contributing. -/
theorem deframeSum_eq_self {M : Type*} [AddCommGroup M] {w : ChordDiagram → M}
    (hw : ∀ D : LinearChordDiagram, D.HasIsolatedChord → w (.mk D) = 0) (D : LinearChordDiagram) :
    deframeSum w D = w (.mk D) := by
  rw [deframeSum, Finset.sum_eq_single D.chords]
  · rw [card_chords, Nat.sub_self, restrict_chords, isolatedChords_zero_concat, pow_zero, one_zsmul]
  · intro J hJ hne
    have hlt : J.card < D.degree := by
      rw [← card_chords]
      exact Finset.card_lt_card ((Finset.mem_powerset.1 hJ).ssubset_of_ne hne)
    obtain ⟨k, hk⟩ : ∃ k, D.degree - J.card = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hlt)).symm⟩
    rw [hk, hw _ (hasIsolatedChord_isolatedChords_concat k _), zsmul_zero]
  · intro h
    exact absurd (Finset.mem_powerset.2 subset_rfl) h

/-- `p*` fixes the unframed weight systems: if `w` vanishes on every chord diagram with an
isolated chord, then `p*(w) = w`. Only the full set of chords contributes to the sum, every
other term being the value of `w` at a diagram that begins with `Θ`. No four-term relation is
needed. -/
theorem deframeWeight_eq_self {R : Type*} [CommRing R] (w : ChordDiagram → R)
    (hw : ∀ D : LinearChordDiagram, D.HasIsolatedChord → w (.mk D) = 0) :
    deframeWeight w = w := by
  funext C
  rw [deframeWeight_eq_deframeSum, deframeSum_eq_self hw, mk_out]

/-- `p*` is additive. -/
theorem deframeWeight_add {R : Type*} [CommRing R] (w₁ w₂ : ChordDiagram → R) :
    deframeWeight (w₁ + w₂) = deframeWeight w₁ + deframeWeight w₂ := by
  funext C
  simp [deframeWeight, mul_add, Finset.sum_add_distrib]

/-- `p*` commutes with scalars. -/
theorem deframeWeight_smul {R : Type*} [CommRing R] (c : R) (w : ChordDiagram → R) :
    deframeWeight (c • w) = c • deframeWeight w := by
  funext C
  simp [deframeWeight, Finset.mul_sum, mul_left_comm]

/-- `p*` keeps the order: if `w` vanishes off the chord diagrams with `n` chords, so does
`p*(w)`, each diagram `Θ^(n - |J|) · D_J` having as many chords as `D`. -/
theorem deframeWeight_apply_eq_zero {R : Type*} [CommRing R] (w : ChordDiagram → R) (n : ℕ)
    (hw : ∀ C : ChordDiagram, C.degree ≠ n → w C = 0) (C : ChordDiagram) (hC : C.degree ≠ n) :
    deframeWeight w C = 0 := by
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hsub := Finset.mem_powerset.1 hJ
  have hle : J.card ≤ (Quot.out C).degree := card_chords (Quot.out C) ▸ Finset.card_le_card hsub
  rw [hw, mul_zero]
  change (Quot.out C).degree - J.card + ((Quot.out C).restrict J).degree ≠ n
  rw [degree_restrict _ hsub, Nat.sub_add_cancel hle, degree_out]
  exact hC

end SmallOrders

section Restriction

/-!
### The diagram `D_J`

The default of `restrict` outside `J ⊆ [D]`, the rule by which the kept endpoints are renumbered,
and its values on the triangle and the chain of order three.
-/

open ChordDiagramOrderThree

/-- The smaller endpoint of the chord through a point of `D` names a chord of `D`. -/
theorem min_pair_mem_chords (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    min i (D.pair i) ∈ D.chords := by
  have hne := (D.pair_eq_self i).not.2 (by omega)
  simp only [chords, Finset.mem_filter, Finset.mem_range]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_right h.le]
    exact ⟨pair_lt D hi, by rw [D.pair_pair]; exact h⟩
  · rw [min_eq_left h.le]; exact ⟨hi, h⟩

/-- Outside the source's domain: the numbers in `J` that name no chord of `D` are ignored,
`D_J = D_(J ∩ [D])`. -/
theorem restrict_inter_chords (D : LinearChordDiagram) (J : Finset ℕ) :
    D.restrict (J ∩ D.chords) = D.restrict J := by
  have hk : D.IsKept (J ∩ D.chords) = D.IsKept J := funext fun i => propext
    ⟨fun h => ⟨h.1, (Finset.mem_inter.1 h.2).1⟩,
      fun h => ⟨h.1, Finset.mem_inter.2 ⟨h.2, min_pair_mem_chords D h.1⟩⟩⟩
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count (D.IsKept (J ∩ D.chords)) (2 * D.degree) then
      Nat.count (D.IsKept (J ∩ D.chords)) (D.pair (Nat.nth (D.IsKept (J ∩ D.chords)) k)) else k) =
    if k < Nat.count (D.IsKept J) (2 * D.degree) then
      Nat.count (D.IsKept J) (D.pair (Nat.nth (D.IsKept J) k)) else k
  simp only [hk]

/-- Characterisation of the renumbering: if `n` is a kept endpoint with `m` kept endpoints before
it, the endpoint `m` of `D_J` is joined to the endpoint whose number is the number of kept
endpoints before the partner of `n`. -/
theorem restrict_pair_count (D : LinearChordDiagram) (J : Finset ℕ) {n : ℕ} (hn : D.IsKept J n) :
    (D.restrict J).pair (Nat.count (D.IsKept J) n) = Nat.count (D.IsKept J) (D.pair n) := by
  have hpair : ∀ k, (D.restrict J).pair k = if k < Nat.count (D.IsKept J) (2 * D.degree) then
      Nat.count (D.IsKept J) (D.pair (Nat.nth (D.IsKept J) k)) else k := fun _ => rfl
  rw [hpair, if_pos (Nat.count_strict_mono hn hn.1), Nat.nth_count hn]

/-- `restrict_pair_count` with the two counts named. -/
theorem restrict_pair_eq (D : LinearChordDiagram) (J : Finset ℕ) {n m r : ℕ} (hn : D.IsKept J n)
    (hm : Nat.count (D.IsKept J) n = m) (hr : Nat.count (D.IsKept J) (D.pair n) = r) :
    (D.restrict J).pair m = r := by
  subst hm hr
  exact restrict_pair_count D J hn

/-- The chords of the triangle `{0, 3}, {1, 4}, {2, 5}` are named `0`, `1`, `2`, by their smaller
endpoints. -/
theorem chords_triangle : triangle.chords = {0, 1, 2} := by decide

/-- The larger endpoint of a chord does not name it: `1 ∉ [Θ²]` for `Θ² = {0, 1}, {2, 3}`, and
`[Θ²] = {0, 2}`. -/
theorem chords_isolatedChords_two :
    (isolatedChords 2).chords = {0, 2} ∧ 1 ∉ (isolatedChords 2).chords := by decide

/-- For `Θ² = {0, 1}, {2, 3}` and `J = {0}`, both endpoints `0`, `1` of the chord `0` are kept,
the endpoint `2` of the other chord is not, and `4` is no endpoint. -/
theorem isKept_isolatedChords_two :
    (isolatedChords 2).IsKept {0} 0 ∧ (isolatedChords 2).IsKept {0} 1 ∧
      ¬ (isolatedChords 2).IsKept {0} 2 ∧ ¬ (isolatedChords 2).IsKept {0} 4 := by decide

/-- Two chords of the triangle cross: in `D_J` for `D = {0, 3}, {1, 4}, {2, 5}` and `J = {0, 1}`
the endpoints `0, 1, 3, 4` become `0, 1, 2, 3`, and `0` is joined to `2`, `1` to `3`. -/
theorem restrict_triangle_pair :
    (triangle.restrict {0, 1}).pair 0 = 2 ∧ (triangle.restrict {0, 1}).pair 1 = 3 :=
  ⟨restrict_pair_eq triangle {0, 1} (n := 0) (by decide) (by decide) (by decide),
    restrict_pair_eq triangle {0, 1} (n := 1) (by decide) (by decide) (by decide)⟩

/-- Any two chords of the triangle make the crossed diagram. -/
theorem restrict_triangle : triangle.restrict {0, 1} = crossedTwo := by
  refine ext_two (degree_restrict _ (by decide)) rfl fun i hi => ?_
  interval_cases i
  · exact restrict_pair_eq triangle {0, 1} (n := 0) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq triangle {0, 1} (n := 1) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq triangle {0, 1} (n := 3) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq triangle {0, 1} (n := 4) (by decide) (by decide) (by decide)

/-- The chain `{0, 4}, {1, 3}, {2, 5}` without its third chord: the two chords left are nested,
`{0, 3}, {1, 2}`. -/
theorem restrict_chain_nested : chain.restrict {0, 1} = nestedTwo := by
  refine ext_two (degree_restrict _ (by decide)) rfl fun i hi => ?_
  interval_cases i
  · exact restrict_pair_eq chain {0, 1} (n := 0) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq chain {0, 1} (n := 1) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq chain {0, 1} (n := 3) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq chain {0, 1} (n := 4) (by decide) (by decide) (by decide)

/-- The chain `{0, 4}, {1, 3}, {2, 5}` without its second chord: the two chords left cross. -/
theorem restrict_chain_crossed : chain.restrict {0, 2} = crossedTwo := by
  refine ext_two (degree_restrict _ (by decide)) rfl fun i hi => ?_
  interval_cases i
  · exact restrict_pair_eq chain {0, 2} (n := 0) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq chain {0, 2} (n := 2) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq chain {0, 2} (n := 4) (by decide) (by decide) (by decide)
  · exact restrict_pair_eq chain {0, 2} (n := 5) (by decide) (by decide) (by decide)

/-- `D_J` depends on `J`, not only on the number of its chords. -/
theorem restrict_chain_ne : chain.restrict {0, 1} ≠ chain.restrict {0, 2} := by
  rw [restrict_chain_nested, restrict_chain_crossed]
  exact fun h => absurd (congrArg (fun D : LinearChordDiagram => D.pair 0) h) (by decide)

/-- Outside the source's domain: `1` is an endpoint of `Θ` but names no chord, so `Θ_{1}` is the
empty diagram, while `Θ_{0} = Θ`. -/
theorem restrict_theta :
    (isolatedChords 1).restrict {1} = empty ∧ (isolatedChords 1).restrict {0} = isolatedChords 1 :=
  ⟨by rw [← restrict_inter_chords, chords_theta,
      show ({1} ∩ {0} : Finset ℕ) = ∅ by decide, restrict_empty],
    chords_theta ▸ restrict_chords (isolatedChords 1)⟩

/-- The same on an example: the chain cut at two points, with its first two chords. In the cut
`{0, 3}, {1, 5}, {2, 4}` they are named `0` and `1`, in the cut `{0, 4}, {1, 3}, {2, 5}` one
endpoint later `2` and `0`; both times the two chords left cross. -/
theorem restrict_chainRotated_crossed :
    chainRotated.restrict {0, 1} = crossedTwo ∧ chain.restrict {2, 0} = crossedTwo := by
  refine ⟨ext_two (degree_restrict _ (by decide)) rfl fun i hi => ?_, ?_⟩
  · interval_cases i
    · exact restrict_pair_eq chainRotated {0, 1} (n := 0) (by decide) (by decide) (by decide)
    · exact restrict_pair_eq chainRotated {0, 1} (n := 1) (by decide) (by decide) (by decide)
    · exact restrict_pair_eq chainRotated {0, 1} (n := 3) (by decide) (by decide) (by decide)
    · exact restrict_pair_eq chainRotated {0, 1} (n := 5) (by decide) (by decide) (by decide)
  · rw [show ({2, 0} : Finset ℕ) = {0, 2} by decide]
    exact restrict_chain_crossed

end Restriction

section Renumbering

/-!
### Helpers: renumbering of the endpoints

How `D_J` behaves under a renumbering, under concatenation and on a four-term quadruple, for the
tests of the product and of the projector below.
-/

theorem count_transport {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {f : ℕ → ℕ}
    (hm : ∀ x y, P x → P y → x < y → f x < f y) (hPQ : ∀ x, P x → Q (f x))
    (hQP : ∀ y, Q y → ∃ x, P x ∧ f x = y) {x : ℕ} (hx : P x) :
    Nat.count Q (f x) = Nat.count P x := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨hm a x ha.2 hx ha.1, hPQ a ha.2⟩
  · intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd e (hm a b ha.2 hb.2 h).ne
    · exact absurd e (hm b a hb.2 ha.2 h).ne'
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨a, ha, rfl⟩ := hQP y hy.2
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ha⟩
    rcases lt_trichotomy a x with h | h | h
    · exact h
    · subst h; exact absurd hy.1 (lt_irrefl _)
    · exact absurd hy.1 (not_lt.2 (hm x a hx ha h).le)

theorem count_transport_total {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {f : ℕ → ℕ} {N M : ℕ} (hm : ∀ x y, P x → P y → x < y → f x < f y)
    (hPQ : ∀ x, P x → Q (f x)) (hQP : ∀ y, Q y → ∃ x, P x ∧ f x = y)
    (hN : ∀ x, P x → x < N) (hM : ∀ y, Q y → y < M) :
    Nat.count Q M = Nat.count P N := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨hM _ (hPQ a ha.2), hPQ a ha.2⟩
  · intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd e (hm a b ha.2 hb.2 h).ne
    · exact absurd e (hm b a hb.2 ha.2 h).ne'
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨a, ha, rfl⟩ := hQP y hy.2
    exact ⟨a, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hN a ha, ha⟩, rfl⟩

theorem restrict_eq_of_transport (D D' : LinearChordDiagram) (J J' : Finset ℕ) (f : ℕ → ℕ)
    (hm : ∀ x y, D.IsKept J x → D.IsKept J y → x < y → f x < f y)
    (hPQ : ∀ x, D.IsKept J x → D'.IsKept J' (f x))
    (hQP : ∀ y, D'.IsKept J' y → ∃ x, D.IsKept J x ∧ f x = y)
    (hpair : ∀ x, D.IsKept J x → D'.pair (f x) = f (D.pair x)) :
    D'.restrict J' = D.restrict J := by
  have hN : Nat.count (D'.IsKept J') (2 * D'.degree) = Nat.count (D.IsKept J) (2 * D.degree) :=
    count_transport_total hm hPQ hQP (fun x hx => hx.1) (fun y hy => hy.1)
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count (D'.IsKept J') (2 * D'.degree) then
      Nat.count (D'.IsKept J') (D'.pair (Nat.nth (D'.IsKept J') k)) else k) =
    (if k < Nat.count (D.IsKept J) (2 * D.degree) then
      Nat.count (D.IsKept J) (D.pair (Nat.nth (D.IsKept J) k)) else k)
  rw [hN]
  split_ifs with hk
  · have hx : D.IsKept J (Nat.nth (D.IsKept J) k) :=
      Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count (D.IsKept J) (Nat.nth (D.IsKept J) k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hq : Nat.nth (D'.IsKept J') k = f (Nat.nth (D.IsKept J) k) := by
      have := Nat.nth_count (hPQ _ hx)
      rwa [count_transport hm hPQ hQP hx, hxc] at this
    rw [hq, hpair _ hx, count_transport hm hPQ hQP (isKept_pair D hx)]
  · rfl


/-- The name of the chord `c` after the endpoints are renumbered by `π`: its new smaller
endpoint. -/
def relabelName (D : LinearChordDiagram) (π : ℕ ≃ ℕ) (c : ℕ) : ℕ := min (π c) (π (D.pair c))

section Relabel

variable {D D' : LinearChordDiagram} {π : ℕ ≃ ℕ}

theorem mem_chords_iff' (D : LinearChordDiagram) (c : ℕ) :
    c ∈ D.chords ↔ c < 2 * D.degree ∧ c < D.pair c := by
  rw [LinearChordDiagram.chords, Finset.mem_filter, Finset.mem_range]

theorem relabel_lt (hdeg : D'.degree = D.degree) (hfix : ∀ x, 2 * D.degree ≤ x → π x = x)
    {x : ℕ} (hx : x < 2 * D.degree) : π x < 2 * D'.degree := by
  rw [hdeg]
  by_contra h
  have e := π.injective (hfix (π x) (not_lt.1 h))
  omega

theorem relabelName_min (D : LinearChordDiagram) (π : ℕ ≃ ℕ) (x : ℕ) :
    relabelName D π (min x (D.pair x)) = min (π x) (π (D.pair x)) := by
  rcases le_total x (D.pair x) with h | h
  · rw [min_eq_left h]; rfl
  · rw [min_eq_right h, relabelName, D.pair_pair, min_comm]

theorem min_pair_eq_of_mem_chords (D : LinearChordDiagram) {c e : ℕ} (hc : c ∈ D.chords)
    (he : e = c ∨ e = D.pair c) : min e (D.pair e) = c := by
  have h := ((mem_chords_iff' D c).1 hc).2
  rcases he with rfl | rfl
  · exact min_eq_left h.le
  · rw [D.pair_pair]; exact min_eq_right h.le

theorem relabelName_injOn (D : LinearChordDiagram) (π : ℕ ≃ ℕ) :
    Set.InjOn (relabelName D π) D.chords := by
  intro c hc c' hc' h
  have key : ∀ c, ∃ e, (e = c ∨ e = D.pair c) ∧ relabelName D π c = π e := fun c => by
    rcases min_choice (π c) (π (D.pair c)) with h | h
    · exact ⟨c, Or.inl rfl, h⟩
    · exact ⟨D.pair c, Or.inr rfl, h⟩
  obtain ⟨e, he, hce⟩ := key c
  obtain ⟨e', he', hce'⟩ := key c'
  have hee : e = e' := π.injective (hce.symm.trans (h.trans hce'))
  rw [← min_pair_eq_of_mem_chords D hc he, ← min_pair_eq_of_mem_chords D hc' he', hee]

theorem chords_relabel (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) :
    D'.chords = D.chords.image (relabelName D π) := by
  ext d
  rw [Finset.mem_image]
  constructor
  · intro hd
    have hd' := (mem_chords_iff' D' d).1 hd
    have hx : π.symm d < 2 * D.degree := by
      by_contra h
      have e := hfix _ (not_lt.1 h)
      rw [π.apply_symm_apply] at e
      rw [hdeg] at hd'
      omega
    refine ⟨min (π.symm d) (D.pair (π.symm d)), min_pair_mem_chords D hx, ?_⟩
    rw [relabelName_min, ← hπ, π.apply_symm_apply]
    exact min_eq_left hd'.2.le
  · rintro ⟨c, hc, rfl⟩
    have hc' := ((mem_chords_iff' D c).1 hc).1
    rw [relabelName, ← hπ]
    exact min_pair_mem_chords D' (relabel_lt hdeg hfix hc')

theorem isKept_relabel (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) {J : Finset ℕ} (hJ : J ⊆ D.chords) (x : ℕ) :
    D'.IsKept (J.image (relabelName D π)) (π x) ↔ D.IsKept J x := by
  by_cases hx : x < 2 * D.degree
  · have hm := min_pair_mem_chords D hx
    show (π x < 2 * D'.degree ∧ min (π x) (D'.pair (π x)) ∈ J.image (relabelName D π)) ↔
      (x < 2 * D.degree ∧ min x (D.pair x) ∈ J)
    rw [hπ, ← relabelName_min D π x, Finset.mem_image]
    constructor
    · rintro ⟨-, c, hc, e⟩
      refine ⟨hx, ?_⟩
      rw [← relabelName_injOn D π (hJ hc) hm e]
      exact hc
    · rintro ⟨-, h⟩
      exact ⟨relabel_lt hdeg hfix hx, _, h, rfl⟩
  · have e := hfix x (not_lt.1 hx)
    show (π x < 2 * D'.degree ∧ _) ↔ (x < 2 * D.degree ∧ _)
    rw [e, hdeg]
    exact ⟨fun h => absurd h.1 hx, fun h => absurd h.1 hx⟩

theorem restrict_relabel (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) {J : Finset ℕ} (hJ : J ⊆ D.chords)
    (hmono : ∀ x y, D.IsKept J x → D.IsKept J y → x < y → π x < π y) :
    D'.restrict (J.image (relabelName D π)) = D.restrict J :=
  restrict_eq_of_transport D D' J _ π hmono
    (fun x hx => (isKept_relabel hdeg hπ hfix hJ x).2 hx)
    (fun y hy => ⟨π.symm y, (isKept_relabel hdeg hπ hfix hJ _).1 (by rwa [π.apply_symm_apply]),
      π.apply_symm_apply y⟩)
    (fun x _ => hπ x)

theorem sum_powerset_relabel {M : Type*} [AddCommMonoid M] (G : Finset ℕ → Finset ℕ → M)
    (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) :
    ∑ J ∈ D'.chords.powerset, G J (D'.chords \ J) = ∑ J ∈ D.chords.powerset,
      G (J.image (relabelName D π)) ((D.chords \ J).image (relabelName D π)) := by
  rw [chords_relabel hdeg hπ hfix]
  symm
  refine Finset.sum_bij (fun J _ => J.image (relabelName D π)) ?_ ?_ ?_ ?_
  · intro J hJ
    exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hJ))
  · intro J hJ K hK e
    have hJ' := Finset.mem_powerset.1 hJ
    have hK' := Finset.mem_powerset.1 hK
    ext c
    constructor
    · intro hc
      have h1 : relabelName D π c ∈ K.image (relabelName D π) := by
        rw [← e]; exact Finset.mem_image_of_mem _ hc
      obtain ⟨c', hc', e'⟩ := Finset.mem_image.1 h1
      rwa [← relabelName_injOn D π (hK' hc') (hJ' hc) e']
    · intro hc
      have h1 : relabelName D π c ∈ J.image (relabelName D π) := by
        rw [e]; exact Finset.mem_image_of_mem _ hc
      obtain ⟨c', hc', e'⟩ := Finset.mem_image.1 h1
      rwa [← relabelName_injOn D π (hJ' hc') (hK' hc) e']
  · intro J' hJ'
    refine ⟨D.chords.filter fun c => relabelName D π c ∈ J', Finset.mem_powerset.2
      (Finset.filter_subset _ _), ?_⟩
    ext d
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (Finset.mem_filter.1 hc).2
    · intro hd
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hJ' hd)
      exact ⟨c, Finset.mem_filter.2 ⟨hc, hd⟩, rfl⟩
  · intro J hJ
    rw [Finset.image_sdiff_of_injOn (relabelName_injOn D π) (Finset.mem_powerset.1 hJ)]

end Relabel


/-- The renumbering of a four-term quadruple that moves the endpoint at `a - 1` to `b - 1`. -/
def fourTermMove (a b : ℕ) (ha : 0 < a) (hab : a < b) : ℕ ≃ ℕ where
  toFun j := if j = a - 1 then b - 1 else if a ≤ j ∧ j < b then j - 1 else j
  invFun i := if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i
  left_inv j := by dsimp only; split_ifs <;> omega
  right_inv i := by dsimp only; split_ifs <;> omega

theorem fourTerm_relabel {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄) :
    ∃ (a b : ℕ) (ha : 0 < a) (hab : a < b), D₁.pair a = b ∧
      (∀ x, D₂.pair (Equiv.swap (a - 1) a x) = Equiv.swap (a - 1) a (D₁.pair x)) ∧
      (∀ x, D₃.pair (fourTermMove a b ha hab x) = fourTermMove a b ha hab (D₁.pair x)) ∧
      ∀ x, D₄.pair (Equiv.swap (b - 1) b x) = Equiv.swap (b - 1) b (D₃.pair x) := by
  obtain ⟨-, -, -, a, b, ha, hab, hp, hD2, hD3, hD4⟩ := h
  refine ⟨a, b, ha, hab, hp, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hD2, Equiv.swap_apply_self]
  · rw [hD3]
    exact congrArg (fourTermMove a b ha hab)
      (congrArg D₁.pair ((fourTermMove a b ha hab).left_inv x))
  · rw [hD4, Equiv.swap_apply_self]

theorem fourTerm_lt {D₁ : LinearChordDiagram} {a b : ℕ} (hab : a < b) (hp : D₁.pair a = b) :
    b < 2 * D₁.degree := by
  have ha : a < 2 * D₁.degree := by
    by_contra h
    have := (D₁.pair_eq_self a).2 (not_lt.1 h)
    omega
  rw [← hp]
  exact pair_lt D₁ ha

theorem fourTermMove_fix {a b n : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < n) {x : ℕ}
    (hx : n ≤ x) : fourTermMove a b ha hab x = x := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) = x
  split_ifs <;> omega

theorem swap_fix {m n : ℕ} (hm : m + 1 < n) {x : ℕ} (hx : n ≤ x) :
    Equiv.swap m (m + 1) x = x :=
  Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

theorem swap_lt_swap {m x y : ℕ} (hxy : x < y) (hne : ¬ (x = m ∧ y = m + 1)) :
    Equiv.swap m (m + 1) x < Equiv.swap m (m + 1) y := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem fourTermMove_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) {x y : ℕ} (hx : x ≠ a - 1)
    (hy : y ≠ a - 1) (hxy : x < y) : fourTermMove a b ha hab x < fourTermMove a b ha hab y := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) <
    (if y = a - 1 then b - 1 else if a ≤ y ∧ y < b then y - 1 else y)
  split_ifs <;> omega


/-- The diagram `X` with its endpoints renumbered by `π`. -/
def relabelDiagram (X : LinearChordDiagram) (π : ℕ ≃ ℕ)
    (hfix : ∀ x, 2 * X.degree ≤ x → π x = x) : LinearChordDiagram where
  degree := X.degree
  pair i := π (X.pair (π.symm i))
  pair_pair i := by simp only [Equiv.symm_apply_apply, X.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self i := by
    constructor
    · intro h
      have h1 := (X.pair_eq_self _).1 ((Equiv.eq_symm_apply π).2 h)
      have h2 := hfix _ h1
      rw [Equiv.apply_symm_apply] at h2
      omega
    · intro h
      have hs : π.symm i = i := by rw [Equiv.symm_apply_eq]; exact (hfix i h).symm
      rw [hs, (X.pair_eq_self i).2 h, hfix i h]

theorem isKept_chords (X : LinearChordDiagram) (i : ℕ) :
    X.IsKept X.chords i ↔ i < 2 * X.degree :=
  ⟨fun h => h.1, fun h => ⟨h, min_pair_mem_chords X h⟩⟩

theorem equiv_lt {π : ℕ ≃ ℕ} {N : ℕ} (hfix : ∀ x, N ≤ x → π x = x) {r : ℕ} (hr : r < N) :
    π r < N := by
  by_contra h
  have e := π.injective (hfix (π r) (not_lt.1 h))
  omega

theorem equiv_symm_lt {π : ℕ ≃ ℕ} {N : ℕ} (hfix : ∀ x, N ≤ x → π x = x) {r : ℕ} (hr : r < N) :
    π.symm r < N := by
  by_contra h
  have e := hfix (π.symm r) (not_lt.1 h)
  rw [Equiv.apply_symm_apply] at e
  omega

theorem restrict_relabel_eq_relabelDiagram {D D' : LinearChordDiagram} {π : ℕ ≃ ℕ}
    (hdeg : D'.degree = D.degree) (hπ : ∀ x, D'.pair (π x) = π (D.pair x))
    (hfix : ∀ x, 2 * D.degree ≤ x → π x = x) {S : Finset ℕ} (hS : S ⊆ D.chords) (π' : ℕ ≃ ℕ)
    (hfix' : ∀ r, 2 * (D.restrict S).degree ≤ r → π' r = r)
    (hmono : ∀ z w, D.IsKept S z → D.IsKept S w → π z < π w →
      π' (Nat.count (D.IsKept S) z) < π' (Nat.count (D.IsKept S) w)) :
    D'.restrict (S.image (relabelName D π)) = relabelDiagram (D.restrict S) π' hfix' := by
  have hN := two_mul_degree_restrict D S
  have hk : ∀ z, D.IsKept S z → Nat.count (D.IsKept S) z < 2 * (D.restrict S).degree :=
    fun z hz => by rw [hN]; exact Nat.count_strict_mono hz hz.1
  have hX : ∀ z, D.IsKept S z → (D.restrict S).pair (Nat.count (D.IsKept S) z) =
      Nat.count (D.IsKept S) (D.pair z) := fun z hz => by
    show (if Nat.count (D.IsKept S) z < Nat.count (D.IsKept S) (2 * D.degree) then
      Nat.count (D.IsKept S) (D.pair (Nat.nth (D.IsKept S) (Nat.count (D.IsKept S) z)))
      else _) = _
    rw [if_pos (Nat.count_strict_mono hz hz.1), Nat.nth_count hz]
  have hback : ∀ x, D'.IsKept (S.image (relabelName D π)) x → D.IsKept S (π.symm x) :=
    fun x hx => (isKept_relabel hdeg hπ hfix hS (π.symm x)).1 (by rwa [Equiv.apply_symm_apply])
  rw [← restrict_chords (relabelDiagram (D.restrict S) π' hfix')]
  symm
  refine restrict_eq_of_transport D' _ _ _ (fun x => π' (Nat.count (D.IsKept S) (π.symm x)))
    ?_ ?_ ?_ ?_
  · intro x y hx hy hxy
    exact hmono _ _ (hback x hx) (hback y hy)
      (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  · intro x hx
    exact (isKept_chords _ _).2 (equiv_lt hfix' (hk _ (hback x hx)))
  · intro i hi
    have hi' : i < 2 * (D.restrict S).degree :=
      (isKept_chords (relabelDiagram (D.restrict S) π' hfix') i).1 hi
    have hr' : π'.symm i < Nat.count (D.IsKept S) (2 * D.degree) := by
      rw [← hN]; exact equiv_symm_lt hfix' hi'
    have hz : D.IsKept S (Nat.nth (D.IsKept S) (π'.symm i)) :=
      Nat.nth_mem _ fun hf => hr'.trans_le (Nat.count_le_card hf _)
    have hzc : Nat.count (D.IsKept S) (Nat.nth (D.IsKept S) (π'.symm i)) = π'.symm i :=
      Nat.count_nth fun hf => hr'.trans_le (Nat.count_le_card hf _)
    refine ⟨π (Nat.nth (D.IsKept S) (π'.symm i)), (isKept_relabel hdeg hπ hfix hS _).2 hz, ?_⟩
    show π' (Nat.count (D.IsKept S) (π.symm (π _))) = i
    rw [Equiv.symm_apply_apply, hzc, Equiv.apply_symm_apply]
  · intro x hx
    have e : π.symm (D'.pair x) = D.pair (π.symm x) := by
      have := hπ (π.symm x)
      rw [Equiv.apply_symm_apply] at this
      rw [this, Equiv.symm_apply_apply]
    show π' ((D.restrict S).pair (π'.symm (π' (Nat.count (D.IsKept S) (π.symm x))))) =
      π' (Nat.count (D.IsKept S) (π.symm (D'.pair x)))
    rw [Equiv.symm_apply_apply, hX _ (hback x hx), e]


theorem fourTermMove_lt_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) (x y : ℕ) :
    fourTermMove a b ha hab x < fourTermMove a b ha hab y ↔
      (x = a - 1 ∧ b ≤ y) ∨ (¬ x = a - 1 ∧ y = a - 1 ∧ x < b) ∨
        (¬ x = a - 1 ∧ ¬ y = a - 1 ∧ x < y) := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) <
    (if y = a - 1 then b - 1 else if a ≤ y ∧ y < b then y - 1 else y) ↔ _
  split_ifs <;> omega

theorem fourTermMove_eq_pred_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) (x : ℕ) :
    fourTermMove a b ha hab x = b - 1 ↔ x = a - 1 := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) = b - 1 ↔ _
  split_ifs <;> omega

theorem fourTermMove_eq_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) (x : ℕ) :
    fourTermMove a b ha hab x = b ↔ x = b := by
  show (if x = a - 1 then b - 1 else if a ≤ x ∧ x < b then x - 1 else x) = b ↔ _
  split_ifs <;> omega

theorem swap_lt_iff {m m' : ℕ} (hm : m + 1 = m') (x y : ℕ) :
    Equiv.swap m m' x < Equiv.swap m m' y ↔
      (x < y ∧ ¬ (x = m ∧ y = m')) ∨ (x = m' ∧ y = m) := by
  subst hm
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem transfer_swap {K : ℕ → Prop} {g : ℕ → ℕ} {m m' : ℕ} (hm : m + 1 = m')
    (hgm : g m + 1 = g m') (hg : ∀ u v, K u → K v → (u < v ↔ g u < g v))
    (hge : ∀ u v, K u → K v → (u = v ↔ g u = g v)) (hKm : K m) (hKm' : K m') {z w : ℕ}
    (hz : K z) (hw : K w) :
    Equiv.swap m m' z < Equiv.swap m m' w ↔
      Equiv.swap (g m) (g m') (g z) < Equiv.swap (g m) (g m') (g w) := by
  rw [swap_lt_iff hm, swap_lt_iff hgm, hg z w hz hw, hge z m hz hKm, hge w m' hw hKm',
    hge z m' hz hKm', hge w m hw hKm]

theorem transfer_move {K : ℕ → Prop} {g : ℕ → ℕ} {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (ha' : 0 < g a) (hab' : g a < g b) (hg : ∀ u v, K u → K v → (u < v ↔ g u < g v))
    (hge : ∀ u v, K u → K v → (u = v ↔ g u = g v))
    (hle : ∀ u v, K u → K v → (u ≤ v ↔ g u ≤ g v)) (hK1 : K (a - 1)) (hKb : K b)
    (hra : g (a - 1) = g a - 1) {z w : ℕ} (hz : K z) (hw : K w) :
    fourTermMove a b ha hab z < fourTermMove a b ha hab w ↔
      fourTermMove (g a) (g b) ha' hab' (g z) < fourTermMove (g a) (g b) ha' hab' (g w) := by
  rw [fourTermMove_lt_iff, fourTermMove_lt_iff, hge z (a - 1) hz hK1, hge w (a - 1) hw hK1,
    hle b w hKb hw, hg z b hz hKb, hg z w hz hw, hra]

theorem transfer_moveSwap {K : ℕ → Prop} {g : ℕ → ℕ} {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (ha' : 0 < g a) (hab' : g a < g b) (hg : ∀ u v, K u → K v → (u < v ↔ g u < g v))
    (hge : ∀ u v, K u → K v → (u = v ↔ g u = g v))
    (hle : ∀ u v, K u → K v → (u ≤ v ↔ g u ≤ g v)) (hK1 : K (a - 1)) (hKb : K b)
    (hra : g (a - 1) = g a - 1) {z w : ℕ} (hz : K z) (hw : K w) :
    Equiv.swap (b - 1) b (fourTermMove a b ha hab z) <
        Equiv.swap (b - 1) b (fourTermMove a b ha hab w) ↔
      Equiv.swap (g b - 1) (g b) (fourTermMove (g a) (g b) ha' hab' (g z)) <
        Equiv.swap (g b - 1) (g b) (fourTermMove (g a) (g b) ha' hab' (g w)) := by
  rw [swap_lt_iff (show b - 1 + 1 = b by omega), swap_lt_iff (show g b - 1 + 1 = g b by omega)]
  simp only [fourTermMove_eq_pred_iff, fourTermMove_eq_iff, fourTermMove_lt_iff]
  rw [hge z (a - 1) hz hK1, hge w (a - 1) hw hK1, hge z b hz hKb, hge w b hw hKb,
    hle b w hKb hw, hg z b hz hKb, hg z w hz hw, hra]

/-- Restricting the four diagrams of a four-term quadruple to corresponding sets of chords that
hold both the fixed chord and the moving one gives a four-term quadruple. -/
theorem isFourTerm_restrict {D₁ D₂ D₃ D₄ : LinearChordDiagram} {a b : ℕ} (ha : 0 < a)
    (hab : a < b) (hd2 : D₂.degree = D₁.degree) (hd3 : D₃.degree = D₁.degree)
    (hd4 : D₄.degree = D₁.degree) (hp : D₁.pair a = b)
    (h2 : ∀ x, D₂.pair (Equiv.swap (a - 1) a x) = Equiv.swap (a - 1) a (D₁.pair x))
    (h3 : ∀ x, D₃.pair (fourTermMove a b ha hab x) = fourTermMove a b ha hab (D₁.pair x))
    (h4 : ∀ x, D₄.pair (Equiv.swap (b - 1) b x) = Equiv.swap (b - 1) b (D₃.pair x))
    {S : Finset ℕ} (hS : S ⊆ D₁.chords) (hcS : min (a - 1) (D₁.pair (a - 1)) ∈ S) (haS : a ∈ S) :
    LinearChordDiagram.IsFourTerm (D₁.restrict S)
      (D₂.restrict (S.image (relabelName D₁ (Equiv.swap (a - 1) a))))
      (D₃.restrict (S.image (relabelName D₁ (fourTermMove a b ha hab))))
      (D₄.restrict (S.image
        (relabelName D₁ ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b))))) := by
  have hb := fourTerm_lt hab hp
  have ha1 : a - 1 < 2 * D₁.degree := by omega
  have ha2 : a < 2 * D₁.degree := by omega
  have hK1 : D₁.IsKept S (a - 1) := ⟨ha1, hcS⟩
  have hKa : D₁.IsKept S a := ⟨ha2, by rw [hp, min_eq_left hab.le]; exact haS⟩
  have hpb : D₁.pair b = a := by rw [← hp, D₁.pair_pair]
  have hKb : D₁.IsKept S b := ⟨hb, by rw [hpb, min_eq_right hab.le]; exact haS⟩
  have hg : ∀ u v, D₁.IsKept S u → D₁.IsKept S v →
      (u < v ↔ Nat.count (D₁.IsKept S) u < Nat.count (D₁.IsKept S) v) := fun u v hu hv =>
    ⟨fun h => Nat.count_strict_mono hu h, fun h => by
      by_contra h'
      rcases (not_lt.1 h').lt_or_eq with h'' | h''
      · exact absurd h (not_lt.2 (Nat.count_strict_mono hv h'').le)
      · rw [h''] at h; exact lt_irrefl _ h⟩
  have hge : ∀ u v, D₁.IsKept S u → D₁.IsKept S v →
      (u = v ↔ Nat.count (D₁.IsKept S) u = Nat.count (D₁.IsKept S) v) := fun u v hu hv => by
    constructor
    · intro h; rw [h]
    · intro h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · exact absurd ((hg u v hu hv).1 h') (by omega)
      · exact absurd ((hg v u hv hu).1 h') (by omega)
  have hle : ∀ u v, D₁.IsKept S u → D₁.IsKept S v →
      (u ≤ v ↔ Nat.count (D₁.IsKept S) u ≤ Nat.count (D₁.IsKept S) v) := fun u v hu hv => by
    constructor
    · intro h
      rcases h.lt_or_eq with h' | h'
      · exact ((hg u v hu hv).1 h').le
      · rw [h']
    · intro h
      by_contra h'
      exact absurd ((hg v u hv hu).1 (not_le.1 h')) (by omega)
  have hra : Nat.count (D₁.IsKept S) a = Nat.count (D₁.IsKept S) (a - 1) + 1 := by
    have := Nat.count_succ (p := D₁.IsKept S) (n := a - 1)
    rw [if_pos hK1, show a - 1 + 1 = a by omega] at this
    exact this
  have hra' : Nat.count (D₁.IsKept S) (a - 1) = Nat.count (D₁.IsKept S) a - 1 := by omega
  have ha' : 0 < Nat.count (D₁.IsKept S) a := by omega
  have hab' : Nat.count (D₁.IsKept S) a < Nat.count (D₁.IsKept S) b := (hg a b hKa hKb).1 hab
  have hN := two_mul_degree_restrict D₁ S
  have hbN : Nat.count (D₁.IsKept S) b < 2 * (D₁.restrict S).degree := by
    rw [hN]; exact Nat.count_strict_mono hKb hb
  have hσfix : ∀ x, 2 * D₁.degree ≤ x → Equiv.swap (a - 1) a x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hτfix : ∀ x, 2 * D₁.degree ≤ x → fourTermMove a b ha hab x = x := fun x hx =>
    fourTermMove_fix ha hab hb hx
  have hσ'fix : ∀ x, 2 * D₃.degree ≤ x → Equiv.swap (b - 1) b x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h4' : ∀ x, D₄.pair (((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) x) =
      ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) (D₁.pair x) := fun x => by
    rw [Equiv.trans_apply, Equiv.trans_apply, h4, h3]
  have hπfix : ∀ x, 2 * D₁.degree ≤ x →
      ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) x = x := fun x hx => by
    rw [Equiv.trans_apply, hτfix x hx, hσ'fix x (by omega)]
  have hf2 : ∀ r, 2 * (D₁.restrict S).degree ≤ r → Equiv.swap
      (Nat.count (D₁.IsKept S) a - 1) (Nat.count (D₁.IsKept S) a) r = r := fun r hr =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hf3 : ∀ r, 2 * (D₁.restrict S).degree ≤ r →
      fourTermMove (Nat.count (D₁.IsKept S) a) (Nat.count (D₁.IsKept S) b) ha' hab' r = r :=
    fun r hr => fourTermMove_fix ha' hab' hbN hr
  have hf4 : ∀ r, 2 * (D₁.restrict S).degree ≤ r →
      ((fourTermMove (Nat.count (D₁.IsKept S) a) (Nat.count (D₁.IsKept S) b) ha' hab').trans
        (Equiv.swap (Nat.count (D₁.IsKept S) b - 1) (Nat.count (D₁.IsKept S) b))) r = r :=
    fun r hr => by
      rw [Equiv.trans_apply, hf3 r hr]
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e2 := restrict_relabel_eq_relabelDiagram hd2 h2 hσfix hS _ hf2 fun z w hz hw hzw => by
    have := (transfer_swap (m := a - 1) (m' := a) (by omega) (by omega) hg hge hK1 hKa hz
      hw).1 hzw
    rwa [hra'] at this
  have e3 := restrict_relabel_eq_relabelDiagram hd3 h3 hτfix hS _ hf3 fun z w hz hw hzw =>
    (transfer_move ha hab ha' hab' hg hge hle hK1 hKb hra' hz hw).1 hzw
  have e4 := restrict_relabel_eq_relabelDiagram hd4 h4' hπfix hS _ hf4 fun z w hz hw hzw =>
    (transfer_moveSwap ha hab ha' hab' hg hge hle hK1 hKb hra' hz hw).1 hzw
  have hXa : (D₁.restrict S).pair (Nat.count (D₁.IsKept S) a) = Nat.count (D₁.IsKept S) b := by
    show (if Nat.count (D₁.IsKept S) a < Nat.count (D₁.IsKept S) (2 * D₁.degree) then
      Nat.count (D₁.IsKept S) (D₁.pair (Nat.nth (D₁.IsKept S) (Nat.count (D₁.IsKept S) a)))
      else _) = _
    rw [if_pos (Nat.count_strict_mono hKa ha2), Nat.nth_count hKa, hp]
  rw [e2, e3, e4]
  refine ⟨rfl, rfl, rfl, _, _, ha', hab', hXa, fun i => ?_, fun i => rfl, fun i => ?_⟩
  · show Equiv.swap _ _ ((D₁.restrict S).pair ((Equiv.swap _ _).symm i)) = _
    rw [Equiv.symm_swap]
  · show Equiv.swap _ _ (fourTermMove _ _ ha' hab' ((D₁.restrict S).pair
        ((fourTermMove _ _ ha' hab').symm ((Equiv.swap _ _).symm i)))) = _
    rw [Equiv.symm_swap]
    rfl

/-- A sum over the splittings of the chords into two parts respects the four-term relations when
the summand respects them in each part. -/
theorem sum_powerset_fourTerm {M : Type*} [AddCommMonoid M]
    (F : LinearChordDiagram → LinearChordDiagram → M)
    (hl : ∀ D₁ D₂ D₃ D₄ Y : LinearChordDiagram, LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄ →
      F D₂ Y + F D₄ Y = F D₁ Y + F D₃ Y)
    (hr : ∀ D₁ D₂ D₃ D₄ X : LinearChordDiagram, LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄ →
      F X D₂ + F X D₄ = F X D₁ + F X D₃)
    {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄) :
    ∑ J ∈ D₂.chords.powerset, F (D₂.restrict J) (D₂.restrict (D₂.chords \ J)) +
        ∑ J ∈ D₄.chords.powerset, F (D₄.restrict J) (D₄.restrict (D₄.chords \ J)) =
      ∑ J ∈ D₁.chords.powerset, F (D₁.restrict J) (D₁.restrict (D₁.chords \ J)) +
        ∑ J ∈ D₃.chords.powerset, F (D₃.restrict J) (D₃.restrict (D₃.chords \ J)) := by
  have hd2 := h.1
  have hd3 := h.2.1
  have hd4 := h.2.2.1
  obtain ⟨a, b, ha, hab, hp, h2, h3, h4⟩ := fourTerm_relabel h
  have hb := fourTerm_lt hab hp
  have hσfix : ∀ x, 2 * D₁.degree ≤ x → Equiv.swap (a - 1) a x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hτfix : ∀ x, 2 * D₁.degree ≤ x → fourTermMove a b ha hab x = x := fun x hx =>
    fourTermMove_fix ha hab hb hx
  have hσ'fix : ∀ x, 2 * D₃.degree ≤ x → Equiv.swap (b - 1) b x = x := fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h4' : ∀ x, D₄.pair (((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) x) =
      ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) (D₁.pair x) := fun x => by
    rw [Equiv.trans_apply, Equiv.trans_apply, h4, h3]
  have hπfix : ∀ x, 2 * D₁.degree ≤ x →
      ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) x = x := fun x hx => by
    rw [Equiv.trans_apply, hτfix x hx, hσ'fix x (by omega)]
  have ha1 : a - 1 < 2 * D₁.degree := by omega
  have ha2 : a < 2 * D₁.degree := by omega
  have hcmem : min (a - 1) (D₁.pair (a - 1)) ∈ D₁.chords := min_pair_mem_chords D₁ ha1
  have hamem : a ∈ D₁.chords := (mem_chords_iff' D₁ a).2 ⟨ha2, by rw [hp]; exact hab⟩
  have kA1 : ∀ S : Finset ℕ, D₁.IsKept S (a - 1) ↔ min (a - 1) (D₁.pair (a - 1)) ∈ S :=
    fun S => ⟨fun h => h.2, fun h => ⟨ha1, h⟩⟩
  have kA : ∀ S : Finset ℕ, D₁.IsKept S a ↔ a ∈ S := fun S => by
    show (a < 2 * D₁.degree ∧ min a (D₁.pair a) ∈ S) ↔ _
    rw [hp, min_eq_left hab.le]
    exact ⟨fun h => h.2, fun h => ⟨ha2, h⟩⟩
  have kB : ∀ S : Finset ℕ, D₁.IsKept S b ↔ a ∈ S := fun S => by
    have hpb : D₁.pair b = a := by rw [← hp, D₁.pair_pair]
    show (b < 2 * D₁.degree ∧ min b (D₁.pair b) ∈ S) ↔ _
    rw [hpb, min_eq_right hab.le]
    exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩
  have E2 : ∀ S ⊆ D₁.chords, ¬ (min (a - 1) (D₁.pair (a - 1)) ∈ S ∧ a ∈ S) →
      D₂.restrict (S.image (relabelName D₁ (Equiv.swap (a - 1) a))) = D₁.restrict S :=
    fun S hS hn => restrict_relabel hd2 h2 hσfix hS fun x y hx hy hxy => by
      have hne : ¬ (x = a - 1 ∧ y = a - 1 + 1) := by
        rintro ⟨rfl, e2⟩
        rw [show y = a by omega] at hy
        exact hn ⟨(kA1 S).1 hx, (kA S).1 hy⟩
      have := swap_lt_swap hxy hne
      rwa [show a - 1 + 1 = a by omega] at this
  have E3 : ∀ S ⊆ D₁.chords, min (a - 1) (D₁.pair (a - 1)) ∉ S →
      D₃.restrict (S.image (relabelName D₁ (fourTermMove a b ha hab))) = D₁.restrict S :=
    fun S hS hn => restrict_relabel hd3 h3 hτfix hS fun x y hx hy hxy =>
      fourTermMove_lt ha hab (fun e => hn ((kA1 S).1 (e ▸ hx)))
        (fun e => hn ((kA1 S).1 (e ▸ hy))) hxy
  have hcomp : ∀ d, relabelName D₃ (Equiv.swap (b - 1) b)
      (relabelName D₁ (fourTermMove a b ha hab) d) =
      relabelName D₁ ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)) d := fun d => by
    have e0 : relabelName D₁ (fourTermMove a b ha hab) d =
        min (fourTermMove a b ha hab d) (fourTermMove a b ha hab (D₁.pair d)) := rfl
    rcases min_choice (fourTermMove a b ha hab d) (fourTermMove a b ha hab (D₁.pair d))
      with e | e
    · rw [e0, e, relabelName, h3]
      rfl
    · rw [e0, e, relabelName, h3, D₁.pair_pair, min_comm]
      rfl
  have himg : ∀ S : Finset ℕ, (S.image (relabelName D₁ (fourTermMove a b ha hab))).image
      (relabelName D₃ (Equiv.swap (b - 1) b)) =
      S.image (relabelName D₁ ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b))) :=
    fun S => by
      rw [Finset.image_image]
      congr 1
      funext d
      exact hcomp d
  have t1 : fourTermMove a b ha hab (a - 1) = b - 1 := by
    show (if a - 1 = a - 1 then b - 1 else _) = _
    rw [if_pos rfl]
  have t2 : fourTermMove a b ha hab b = b := by
    show (if b = a - 1 then b - 1 else if a ≤ b ∧ b < b then b - 1 else b) = b
    split_ifs <;> omega
  have E43 : ∀ S ⊆ D₁.chords, ¬ (min (a - 1) (D₁.pair (a - 1)) ∈ S ∧ a ∈ S) →
      D₄.restrict (S.image
        (relabelName D₁ ((fourTermMove a b ha hab).trans (Equiv.swap (b - 1) b)))) =
      D₃.restrict (S.image (relabelName D₁ (fourTermMove a b ha hab))) := fun S hS hn => by
    have hS3 : S.image (relabelName D₁ (fourTermMove a b ha hab)) ⊆ D₃.chords := by
      rw [chords_relabel hd3 h3 hτfix]
      exact Finset.image_subset_image hS
    rw [← himg S]
    refine restrict_relabel (hd4.trans hd3.symm) h4 hσ'fix hS3 fun x y hx hy hxy => ?_
    have hne : ¬ (x = b - 1 ∧ y = b - 1 + 1) := by
      rintro ⟨rfl, e2⟩
      rw [show y = b by omega] at hy
      have k1 := (isKept_relabel hd3 h3 hτfix hS (a - 1)).1 (by rw [t1]; exact hx)
      have k2 := (isKept_relabel hd3 h3 hτfix hS b).1 (by rw [t2]; exact hy)
      exact hn ⟨(kA1 S).1 k1, (kB S).1 k2⟩
    have := swap_lt_swap hxy hne
    rwa [show b - 1 + 1 = b by omega] at this
  rw [sum_powerset_relabel (fun J K => F (D₂.restrict J) (D₂.restrict K)) hd2 h2 hσfix,
    sum_powerset_relabel (fun J K => F (D₄.restrict J) (D₄.restrict K)) hd4 h4' hπfix,
    sum_powerset_relabel (fun J K => F (D₃.restrict J) (D₃.restrict K)) hd3 h3 hτfix,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hS := Finset.mem_powerset.1 hJ
  have hSc : D₁.chords \ J ⊆ D₁.chords := Finset.sdiff_subset
  by_cases hcJ : min (a - 1) (D₁.pair (a - 1)) ∈ J <;> by_cases haJ : a ∈ J
  · have hc' : min (a - 1) (D₁.pair (a - 1)) ∉ D₁.chords \ J :=
      fun h => (Finset.mem_sdiff.1 h).2 hcJ
    rw [E2 _ hSc (fun h => hc' h.1), E43 _ hSc (fun h => hc' h.1), E3 _ hSc hc']
    exact hl _ _ _ _ _ (isFourTerm_restrict ha hab hd2 hd3 hd4 hp h2 h3 h4 hS hcJ haJ)
  · have hc' : min (a - 1) (D₁.pair (a - 1)) ∉ D₁.chords \ J :=
      fun h => (Finset.mem_sdiff.1 h).2 hcJ
    rw [E2 _ hS (fun h => haJ h.2), E43 _ hS (fun h => haJ h.2), E2 _ hSc (fun h => hc' h.1),
      E43 _ hSc (fun h => hc' h.1), E3 _ hSc hc']
  · have ha' : a ∉ D₁.chords \ J := fun h => (Finset.mem_sdiff.1 h).2 haJ
    rw [E2 _ hS (fun h => hcJ h.1), E43 _ hS (fun h => hcJ h.1), E3 _ hS hcJ,
      E2 _ hSc (fun h => ha' h.2), E43 _ hSc (fun h => ha' h.2)]
  · have hc' : min (a - 1) (D₁.pair (a - 1)) ∈ D₁.chords \ J :=
      Finset.mem_sdiff.2 ⟨hcmem, hcJ⟩
    have ha' : a ∈ D₁.chords \ J := Finset.mem_sdiff.2 ⟨hamem, haJ⟩
    rw [E2 _ hS (fun h => hcJ h.1), E43 _ hS (fun h => hcJ h.1), E3 _ hS hcJ]
    exact hr _ _ _ _ _ (isFourTerm_restrict ha hab hd2 hd3 hd4 hp h2 h3 h4 hSc hc' ha')

theorem concat_pair_lt (D E : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    (D.concat E).pair i = D.pair i := by
  show (if i < 2 * D.degree then D.pair i else _) = _
  exact if_pos hi

theorem concat_pair_add (D E : LinearChordDiagram) (j : ℕ) :
    (D.concat E).pair (j + 2 * D.degree) = E.pair j + 2 * D.degree := by
  show (if j + 2 * D.degree < 2 * D.degree then D.pair (j + 2 * D.degree) else
    E.pair (j + 2 * D.degree - 2 * D.degree) + 2 * D.degree) = _
  rw [if_neg (Nat.not_lt.2 (Nat.le_add_left _ _)), Nat.add_sub_cancel]

theorem lt_of_mem_chords (D : LinearChordDiagram) {a : ℕ} (ha : a ∈ D.chords) :
    a < 2 * D.degree := by
  rw [LinearChordDiagram.chords, Finset.mem_filter, Finset.mem_range] at ha
  exact ha.1

theorem mem_shift {J : Finset ℕ} {m a : ℕ} :
    a ∈ (J.filter (m ≤ ·)).image (· - m) ↔ a + m ∈ J := by
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hmb⟩, rfl⟩
    rwa [Nat.sub_add_cancel hmb]
  · intro h
    exact ⟨a + m, ⟨h, Nat.le_add_left m a⟩, Nat.add_sub_cancel a m⟩

theorem add_mem_image_add {B : Finset ℕ} {m a : ℕ} :
    a + m ∈ B.image (· + m) ↔ a ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, e⟩
    rwa [Nat.add_right_cancel e] at hb
  · intro h
    exact ⟨a, h, rfl⟩

theorem not_mem_image_add {B : Finset ℕ} {m a : ℕ} (ha : a < m) :
    a ∉ B.image (· + m) := by
  rw [Finset.mem_image]
  rintro ⟨b, -, e⟩
  omega

theorem chords_concat (D E : LinearChordDiagram) :
    (D.concat E).chords = D.chords ∪ E.chords.image (· + 2 * D.degree) := by
  ext i
  rw [Finset.mem_union]
  by_cases hi : i < 2 * D.degree
  · rw [iff_false_intro (not_mem_image_add hi), or_false]
    simp only [LinearChordDiagram.chords, Finset.mem_filter, Finset.mem_range,
      show (D.concat E).degree = D.degree + E.degree from rfl, concat_pair_lt D E hi]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hi, h⟩
    · rintro ⟨-, h⟩
      exact ⟨by omega, h⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * D.degree := ⟨i - 2 * D.degree, by omega⟩
    rw [add_mem_image_add, iff_false_intro (fun h => hi (lt_of_mem_chords D h)), false_or]
    simp only [LinearChordDiagram.chords, Finset.mem_filter, Finset.mem_range,
      show (D.concat E).degree = D.degree + E.degree from rfl, concat_pair_add]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, by omega⟩

theorem restrict_concat_of (D E : LinearChordDiagram) {J J₁ J₂ : Finset ℕ}
    (h₁ : ∀ a < 2 * D.degree, a ∈ J ↔ a ∈ J₁) (h₂ : ∀ a, a + 2 * D.degree ∈ J ↔ a ∈ J₂) :
    (D.concat E).restrict J = (D.restrict J₁).concat (E.restrict J₂) := by
  have hdeg : 2 * (D.concat E).degree = 2 * D.degree + 2 * E.degree := by
    show 2 * (D.degree + E.degree) = _; omega
  have hP₁ : ∀ i < 2 * D.degree, (D.concat E).IsKept J i ↔ D.IsKept J₁ i := by
    intro i hi
    show (i < 2 * (D.concat E).degree ∧ min i ((D.concat E).pair i) ∈ J) ↔
      (i < 2 * D.degree ∧ min i (D.pair i) ∈ J₁)
    rw [concat_pair_lt D E hi, h₁ _ (lt_of_le_of_lt (min_le_left _ _) hi), hdeg]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨hi, h⟩
    · rintro ⟨-, h⟩
      exact ⟨by omega, h⟩
  have hP₂ : ∀ j, (D.concat E).IsKept J (2 * D.degree + j) ↔ E.IsKept J₂ j := by
    intro j
    show (2 * D.degree + j < 2 * (D.concat E).degree ∧
      min (2 * D.degree + j) ((D.concat E).pair (2 * D.degree + j)) ∈ J) ↔
      (j < 2 * E.degree ∧ min j (E.pair j) ∈ J₂)
    rw [Nat.add_comm (2 * D.degree) j, concat_pair_add, min_add_add_right, h₂, hdeg]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨by omega, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨by omega, h'⟩
  have hc₁ : ∀ m, m ≤ 2 * D.degree →
      Nat.count ((D.concat E).IsKept J) m = Nat.count (D.IsKept J₁) m := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.count_zero, Nat.count_zero]
    | succ m ih =>
      intro hm
      rw [Nat.count_succ, Nat.count_succ, ih (by omega), if_congr (hP₁ m (by omega)) rfl rfl]
  have hc₂ : ∀ m, Nat.count ((D.concat E).IsKept J) (2 * D.degree + m) =
      Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) m := by
    intro m
    induction m with
    | zero => rw [Nat.add_zero, Nat.count_zero, Nat.add_zero, hc₁ _ le_rfl]
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.count_succ, ih, Nat.count_succ, Nat.add_assoc,
        if_congr (hP₂ m) rfl rfl]
  have dX := two_mul_degree_restrict D J₁
  have hN : Nat.count ((D.concat E).IsKept J) (2 * (D.concat E).degree) =
      Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) (2 * E.degree) :=
    (congrArg (Nat.count ((D.concat E).IsKept J)) hdeg).trans (hc₂ _)
  have rX : ∀ k, (D.restrict J₁).pair k = if k < Nat.count (D.IsKept J₁) (2 * D.degree) then
      Nat.count (D.IsKept J₁) (D.pair (Nat.nth (D.IsKept J₁) k)) else k := fun _ => rfl
  have rY : ∀ k, (E.restrict J₂).pair k = if k < Nat.count (E.IsKept J₂) (2 * E.degree) then
      Nat.count (E.IsKept J₂) (E.pair (Nat.nth (E.IsKept J₂) k)) else k := fun _ => rfl
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count ((D.concat E).IsKept J) (2 * (D.concat E).degree) then
      Nat.count ((D.concat E).IsKept J)
        ((D.concat E).pair (Nat.nth ((D.concat E).IsKept J) k)) else k) =
    (if k < 2 * (D.restrict J₁).degree then (D.restrict J₁).pair k
      else (E.restrict J₂).pair (k - 2 * (D.restrict J₁).degree) + 2 * (D.restrict J₁).degree)
  rw [dX, hN]
  by_cases hk :
      k < Nat.count (D.IsKept J₁) (2 * D.degree) + Nat.count (E.IsKept J₂) (2 * E.degree)
  · rw [if_pos hk]
    rw [← hN] at hk
    have hx : (D.concat E).IsKept J (Nat.nth ((D.concat E).IsKept J) k) :=
      Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count ((D.concat E).IsKept J) (Nat.nth ((D.concat E).IsKept J) k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    by_cases hxd : Nat.nth ((D.concat E).IsKept J) k < 2 * D.degree
    · have hx₁ := (hP₁ _ hxd).1 hx
      have hkc : Nat.count (D.IsKept J₁) (Nat.nth ((D.concat E).IsKept J) k) = k :=
        (hc₁ _ hxd.le).symm.trans hxc
      have hk₁ : k < Nat.count (D.IsKept J₁) (2 * D.degree) :=
        hkc ▸ Nat.count_strict_mono hx₁ hxd
      have hnth : Nat.nth (D.IsKept J₁) k = Nat.nth ((D.concat E).IsKept J) k := by
        have := Nat.nth_count hx₁
        rwa [hkc] at this
      rw [if_pos hk₁, rX, if_pos hk₁, hnth, concat_pair_lt D E hxd, hc₁ _ (pair_lt D hxd).le]
    · obtain ⟨j, hj⟩ : ∃ j, Nat.nth ((D.concat E).IsKept J) k = 2 * D.degree + j :=
        ⟨Nat.nth ((D.concat E).IsKept J) k - 2 * D.degree, by omega⟩
      rw [hj] at hx hxc
      have hx₂ := (hP₂ j).1 hx
      rw [hc₂] at hxc
      have hk₂ : Nat.count (E.IsKept J₂) j < Nat.count (E.IsKept J₂) (2 * E.degree) :=
        Nat.count_strict_mono hx₂ hx₂.1
      have hkk : k - Nat.count (D.IsKept J₁) (2 * D.degree) = Nat.count (E.IsKept J₂) j := by
        omega
      rw [if_neg (show ¬ k < Nat.count (D.IsKept J₁) (2 * D.degree) by omega), rY, hkk,
        if_pos hk₂, Nat.nth_count hx₂, hj, Nat.add_comm (2 * D.degree) j, concat_pair_add,
        Nat.add_comm (E.pair j) (2 * D.degree), hc₂]
      omega
  · rw [if_neg hk, if_neg (show ¬ k < Nat.count (D.IsKept J₁) (2 * D.degree) by omega), rY,
      if_neg (show ¬ k - Nat.count (D.IsKept J₁) (2 * D.degree) <
        Nat.count (E.IsKept J₂) (2 * E.degree) by omega)]
    omega

end Renumbering

section Projector

/-!
### The product keeps the four-term relations and is associative; `p` is a projector

On the functions that satisfy the four-term relations the product is again one, and `p*` maps
them to functions that also vanish on the diagrams with an isolated chord. So `p* ∘ p* = p*`,
and on `A^fr_n` the operator `p` is a projector with kernel the multiples of `Θ`.
-/

variable {M : Type*} [AddCommGroup M] {w : ChordDiagram → M} {R : Type*} [CommRing R]

/-- `Θᵏ · Θˡ · X = Θ^(k + l) · X`. -/
theorem isolatedChords_concat_concat (k l : ℕ) (X : LinearChordDiagram) :
    (isolatedChords k).concat ((isolatedChords l).concat X) =
      (isolatedChords (k + l)).concat X :=
  ext_of_pair fun i => by
    simp only [concat, isolatedChords]
    rcases Nat.lt_or_ge i (2 * (k + l)) with h | h
    · split_ifs <;> omega
    · simp only [show ¬ i < 2 * k by omega, show ¬ i - 2 * k < 2 * l by omega,
        show ¬ i < 2 * (k + l) by omega, if_false, Nat.sub_sub, ← Nat.mul_add]
      omega

/-- A four-term quadruple stays one when `Θᵏ` is put in front. -/
theorem isFourTerm_isolatedChords_concat (k : ℕ) {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) : IsFourTerm ((isolatedChords k).concat D₁)
      ((isolatedChords k).concat D₂) ((isolatedChords k).concat D₃)
      ((isolatedChords k).concat D₄) := by
  obtain ⟨d2, d3, d4, a, b, ha, hab, hp, h2, h3, h4⟩ := h
  have hΘ : ∀ i < 2 * k, (isolatedChords k).pair i < 2 * k := fun i hi =>
    pair_lt (isolatedChords k) hi
  have hlo : ∀ (X : LinearChordDiagram) i, i < 2 * k →
      ((isolatedChords k).concat X).pair i = (isolatedChords k).pair i := fun X _ hi =>
    concat_pair_lt (isolatedChords k) X hi
  have hhi : ∀ (X : LinearChordDiagram) i, ((isolatedChords k).concat X).pair (i + 2 * k) =
      X.pair i + 2 * k := fun X i => concat_pair_add (isolatedChords k) X i
  have hswap : ∀ m n x, Equiv.swap (m + 2 * k) (n + 2 * k) (x + 2 * k) =
      Equiv.swap m n x + 2 * k := fun m n x => by
    simp only [Equiv.swap_apply_def, Nat.add_right_cancel_iff]
    split_ifs <;> rfl
  refine ⟨congrArg (k + ·) d2, congrArg (k + ·) d3, congrArg (k + ·) d4, a + 2 * k, b + 2 * k,
    by omega, by omega, by rw [hhi, hp], fun i => ?_, fun i => ?_, fun i => ?_⟩
  all_goals simp only [show a + 2 * k - 1 = a - 1 + 2 * k by omega,
    show b + 2 * k - 1 = b - 1 + 2 * k by omega]
  all_goals rcases Nat.lt_or_ge i (2 * k) with hi | hi
  · have := hΘ i hi
    rw [Equiv.swap_apply_of_ne_of_ne (x := i) (by omega) (by omega), hlo _ _ hi, hlo _ _ hi,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * k := ⟨i - 2 * k, by omega⟩
    rw [hswap, hhi, hhi, hswap, h2]
  · have := hΘ i hi
    have e : (if i = b - 1 + 2 * k then a - 1 + 2 * k
        else if a - 1 + 2 * k ≤ i ∧ i < b - 1 + 2 * k then i + 1 else i) = i := by
      rw [if_neg (by omega), if_neg (by omega)]
    rw [e, hlo _ _ hi, hlo _ _ hi]
    split_ifs <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * k := ⟨i - 2 * k, by omega⟩
    have e : (if j + 2 * k = b - 1 + 2 * k then a - 1 + 2 * k
        else if a - 1 + 2 * k ≤ j + 2 * k ∧ j + 2 * k < b - 1 + 2 * k then j + 2 * k + 1
          else j + 2 * k) =
        (if j = b - 1 then a - 1 else if a - 1 ≤ j ∧ j < b - 1 then j + 1 else j) + 2 * k := by
      split_ifs <;> omega
    rw [e, hhi, hhi, h3]
    dsimp only
    generalize D₁.pair (if j = b - 1 then a - 1
      else if a - 1 ≤ j ∧ j < b - 1 then j + 1 else j) = y
    split_ifs <;> omega
  · have := hΘ i hi
    rw [Equiv.swap_apply_of_ne_of_ne (x := i) (by omega) (by omega), hlo _ _ hi, hlo _ _ hi,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 * k := ⟨i - 2 * k, by omega⟩
    rw [hswap, hhi, hhi, hswap, h4]

/-- The deframing sum of a function that satisfies the four-term relations satisfies
them. -/
theorem deframeSum_fourTerm (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0)
    {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    deframeSum w D₂ - deframeSum w D₁ + deframeSum w D₄ - deframeSum w D₃ = 0 := by
  let F : LinearChordDiagram → LinearChordDiagram → M := fun X Y =>
    (-1 : ℤ) ^ Y.degree • w (.mk ((isolatedChords Y.degree).concat X))
  have hsum : ∀ D : LinearChordDiagram, deframeSum w D =
      ∑ J ∈ D.chords.powerset, F (D.restrict J) (D.restrict (D.chords \ J)) := fun D =>
    Finset.sum_congr rfl fun J hJ => by
      show _ = (-1 : ℤ) ^ (D.restrict (D.chords \ J)).degree • _
      rw [degree_restrict D Finset.sdiff_subset,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hJ), card_chords]
  have hl : ∀ D₁ D₂ D₃ D₄ Y : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      F D₂ Y + F D₄ Y = F D₁ Y + F D₃ Y := fun D₁ D₂ D₃ D₄ Y hq => by
    have := hw _ _ _ _ (isFourTerm_isolatedChords_concat Y.degree hq)
    show _ • _ + _ • _ = _ • _ + _ • _
    rw [← smul_add, ← smul_add]
    congr 1
    rw [← sub_eq_zero, ← this]
    abel
  have hr : ∀ D₁ D₂ D₃ D₄ X : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      F X D₂ + F X D₄ = F X D₁ + F X D₃ := fun D₁ D₂ D₃ D₄ X hq => by
    simp only [F, hq.1, hq.2.1, hq.2.2.1]
  have hmain := sum_powerset_fourTerm F hl hr h
  rw [← hsum, ← hsum, ← hsum, ← hsum, ← sub_eq_zero] at hmain
  rw [← hmain]
  abel

/-- The deframing sum vanishes at `Θ · X`: a set of chords without the isolated one and
the same set with it give the same diagram `Θ^(n - |J|) · D_J` with opposite signs. No four-term
relation is needed at this cut. -/
theorem deframeSum_theta_concat (w : ChordDiagram → M) (X : LinearChordDiagram) :
    deframeSum w ((isolatedChords 1).concat X) = 0 := by
  have hc : ((isolatedChords 1).concat X).chords = insert 0 (X.chords.image (· + 2)) := by
    rw [chords_concat, chords_theta]
    rfl
  have h0 : ∀ J : Finset ℕ, (0 : ℕ) ∉ J.image (· + 2) := fun J =>
    not_mem_image_add (by omega)
  rw [deframeSum, hc, Finset.sum_powerset_insert (h0 _), Finset.powerset_image,
    Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
  rotate_left
  · exact fun J _ K _ e => Finset.image_injective (add_left_injective 2) e
  · exact fun J _ K _ e => Finset.image_injective (add_left_injective 2) e
  refine Finset.sum_eq_zero fun J hJ => ?_
  have hle : J.card ≤ X.degree := card_chords X ▸ Finset.card_le_card (Finset.mem_powerset.1 hJ)
  have hshift : ∀ a, a + 2 * (isolatedChords 1).degree ∈ J.image (· + 2) ↔ a ∈ J := fun a =>
    add_mem_image_add
  have e0 : ((isolatedChords 1).concat X).restrict (J.image (· + 2)) = X.restrict J := by
    rw [restrict_concat_of (isolatedChords 1) X (J₁ := ∅) (J₂ := J)
      (fun a ha => iff_of_false (not_mem_image_add (m := 2) ha)
        (Finset.notMem_empty a)) hshift, restrict_empty,
      ← eq_empty_of_degree (isolatedChords 0) rfl, isolatedChords_zero_concat]
  have e1 : ((isolatedChords 1).concat X).restrict (insert 0 (J.image (· + 2))) =
      (isolatedChords 1).concat (X.restrict J) := by
    rw [restrict_concat_of _ _ (J₁ := (isolatedChords 1).chords)
      (J₂ := J) ?_ ?_, restrict_chords]
    · intro a ha
      rw [isolatedChords_degree] at ha
      rw [chords_theta, Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_left (not_mem_image_add (by omega))
    · intro a
      rw [Finset.mem_insert, or_iff_right (by simp), hshift]
  have hd : ((isolatedChords 1).concat X).degree = 1 + X.degree := rfl
  rw [e0, e1, Finset.card_insert_of_notMem (h0 J),
    Finset.card_image_of_injective _ (add_left_injective 2), hd,
    isolatedChords_concat_concat, show 1 + X.degree - J.card = X.degree - J.card + 1 by omega,
    show 1 + X.degree - (J.card + 1) = X.degree - J.card by omega, pow_succ, mul_neg_one,
    neg_zsmul]
  exact neg_add_cancel _

/-- The deframing sum of a function that satisfies the four-term relations vanishes at
every diagram with an isolated chord, wherever that chord lies: with the four-term relations its
ends are brought next to each other and then to the front. -/
theorem deframeSum_eq_zero_of_hasIsolatedChord
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) {D : LinearChordDiagram}
    (hD : D.HasIsolatedChord) : deframeSum w D = 0 := by
  let v : ChordDiagram → M :=
    Quot.lift (deframeSum w) fun _ _ h => (deframeSum_isRotation hw h).symm
  have hv : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      v (.mk D₂) - v (.mk D₁) + v (.mk D₄) - v (.mk D₃) = 0 :=
    fun _ _ _ _ h => deframeSum_fourTerm hw h
  have adjacent : ∀ i (D : LinearChordDiagram), D.pair i = i + 1 → v (.mk D) = 0 := by
    intro i
    induction i with
    | zero =>
      intro D h0
      have hn : 0 < D.degree := by
        by_contra hn
        have := (D.pair_eq_self 0).2 (by omega)
        omega
      have h1 : D.pair 1 = 0 := by
        have := D.pair_pair 0
        rwa [h0] at this
      have hge : ∀ j, 2 ≤ j → 2 ≤ D.pair j := fun j hj => by
        by_contra h
        have hz := D.pair_pair j
        have hor : D.pair j = 0 ∨ D.pair j = 1 := by omega
        rcases hor with e | e <;> rw [e] at hz <;> omega
      let X : LinearChordDiagram :=
        { degree := D.degree - 1
          pair := fun j => D.pair (j + 2) - 2
          pair_pair := fun j => by
            rw [Nat.sub_add_cancel (hge _ (by omega)), D.pair_pair, Nat.add_sub_cancel]
          pair_eq_self := fun j => by
            have := D.pair_eq_self (j + 2)
            have := hge (j + 2) (by omega)
            omega }
      have hDX : D = (isolatedChords 1).concat X := ext_of_pair fun j => by
        show D.pair j = if j < 2 * 1 then (if j < 2 * 1 then (if j % 2 = 0 then j + 1 else j - 1)
          else j) else D.pair (j - 2 * 1 + 2) - 2 + 2 * 1
        by_cases hj : j < 2
        · interval_cases j
          · exact h0
          · exact h1
        · rw [if_neg (by omega), show j - 2 * 1 + 2 = j by omega, Nat.mul_one,
            Nat.sub_add_cancel (hge j (by omega))]
      rw [hDX]
      exact deframeSum_theta_concat w X
    | succ i ih =>
      intro D hi
      have h2 : i + 2 < 2 * D.degree := by
        have h := pair_lt D (i := i + 1) (by
          by_contra h
          have := (D.pair_eq_self (i + 1)).2 (by omega)
          omega)
        omega
      let E := moveBack (moveBack D (i + 2) i (by omega) h2) (i + 2) i (by omega) h2
      have hE : moveBack E (i + 2) i (by omega) h2 = D := ext_of_pair fun x => by
        show moveBackPlace (i + 2) i (moveBackPlace (i + 2) i (moveBackPlace (i + 2) i
          (D.pair (moveBackPlaceInv (i + 2) i (moveBackPlaceInv (i + 2) i
            (moveBackPlaceInv (i + 2) i x)))))) = D.pair x
        have e3 : moveBackPlaceInv (i + 2) i (moveBackPlaceInv (i + 2) i
            (moveBackPlaceInv (i + 2) i x)) = x := by
          unfold moveBackPlaceInv
          split_ifs <;> omega
        rw [e3]
        generalize D.pair x = y
        unfold moveBackPlace
        split_ifs <;> omega
      have hEi : E.pair i = i + 1 := by
        show moveBackPlace (i + 2) i (moveBackPlace (i + 2) i
          (D.pair (moveBackPlaceInv (i + 2) i (moveBackPlaceInv (i + 2) i i)))) = i + 1
        have e : moveBackPlaceInv (i + 2) i (moveBackPlaceInv (i + 2) i i) = i + 1 := by
          unfold moveBackPlaceInv
          split_ifs <;> omega
        rw [e, hi]
        unfold moveBackPlace
        split_ifs <;> omega
      rw [← hE, moveBack_block hv E (by omega) h2 ?_]
      · exact ih E hEi
      intro j hj hj'
      have hE' : E.pair (i + 1) = i := hEi ▸ E.pair_pair i
      obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
      · omega
      · omega
  obtain ⟨i, hij, hcl⟩ := hD
  have hp : D.pair i < 2 * D.degree := by
    by_contra h
    have := (D.pair_eq_self (D.pair i)).2 (by omega)
    rw [D.pair_pair] at this
    omega
  show v (.mk D) = 0
  rw [← moveBack_block hv D (q := i + 1) hij hp
    (fun k hk hk' => hcl k (by omega) hk')]
  refine adjacent i _ ?_
  show moveBackPlace (D.pair i) (i + 1) (D.pair (moveBackPlaceInv (D.pair i) (i + 1) i)) = i + 1
  have e : moveBackPlaceInv (D.pair i) (i + 1) i = i := by
    unfold moveBackPlaceInv
    split_ifs <;> omega
  rw [e, moveBackPlace, if_pos rfl]

/-- `p*` maps the functions that satisfy the four-term relations to such functions: it is an
operator on framed weight systems. -/
theorem deframeWeight_fourTerm {w : ChordDiagram → R}
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0)
    {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    deframeWeight w (.mk D₂) - deframeWeight w (.mk D₁) + deframeWeight w (.mk D₄) -
      deframeWeight w (.mk D₃) = 0 := by
  simp only [deframeWeight_eq_deframeSum, deframeSum_out hw]
  exact deframeSum_fourTerm hw h

/-- `p*(w)` is an unframed weight system: for `w` satisfying the four-term relations it vanishes
on every diagram with an isolated chord, in every order and at every position of that chord. -/
theorem deframeWeight_eq_zero_of_hasIsolatedChord {w : ChordDiagram → R}
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) {D : LinearChordDiagram}
    (hD : D.HasIsolatedChord) : deframeWeight w (.mk D) = 0 := by
  rw [deframeWeight_eq_deframeSum, deframeSum_out hw]
  exact deframeSum_eq_zero_of_hasIsolatedChord hw hD

/-- `p` kills the multiples of `Θ`: `p*(w)(Θ^(k + 1) · D) = 0`. -/
theorem deframeWeight_isolatedChords_concat {w : ChordDiagram → R}
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) (k : ℕ) (D : LinearChordDiagram) :
    deframeWeight w (.mk ((isolatedChords (k + 1)).concat D)) = 0 :=
  deframeWeight_eq_zero_of_hasIsolatedChord hw (hasIsolatedChord_isolatedChords_concat k D)

/-- `p*` is a projector on framed weight systems: `p* ∘ p* = p*`, in every order. -/
theorem deframeWeight_deframeWeight {w : ChordDiagram → R}
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) :
    deframeWeight (deframeWeight w) = deframeWeight w :=
  deframeWeight_eq_self _ fun _ hD => deframeWeight_eq_zero_of_hasIsolatedChord hw hD

/-- The image of `p*` is the space `W` of unframed weight systems: a framed weight system is
fixed by `p*` exactly if it vanishes on every diagram with an isolated chord. -/
theorem deframeWeight_eq_self_iff {w : ChordDiagram → R}
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) :
    deframeWeight w = w ↔ ∀ D : LinearChordDiagram, D.HasIsolatedChord → w (.mk D) = 0 :=
  ⟨fun h _ hD => h ▸ deframeWeight_eq_zero_of_hasIsolatedChord hw hD, deframeWeight_eq_self w⟩

/-- The class of a chord diagram in `A^fr_n`, zero in the other orders. -/
def framedClass (R : Type*) [CommRing R] (n : ℕ) (C : ChordDiagram) : FramedModule R n :=
  if h : C.degree = n then Submodule.Quotient.mk (Finsupp.single ⟨C, h⟩ 1) else 0

/-- The classes satisfy the four-term relations. -/
theorem framedClass_fourTerm (R : Type*) [CommRing R] (n : ℕ) {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) : framedClass R n (.mk D₂) - framedClass R n (.mk D₁) +
      framedClass R n (.mk D₄) - framedClass R n (.mk D₃) = 0 := by
  by_cases hn : D₁.degree = n
  · have hD : ∀ i, (![D₁, D₂, D₃, D₄] i).degree = n := fun i => by
      fin_cases i
      exacts [hn, h.1.trans hn, h.2.1.trans hn, h.2.2.1.trans hn]
    rw [framedClass, dif_pos (show (ChordDiagram.mk D₂).degree = n from hD 1), framedClass,
      dif_pos (show (ChordDiagram.mk D₁).degree = n from hD 0), framedClass,
      dif_pos (show (ChordDiagram.mk D₄).degree = n from hD 3), framedClass,
      dif_pos (show (ChordDiagram.mk D₃).degree = n from hD 2)]
    simp only [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, hD, h, rfl⟩)
  · have hne : ∀ D : LinearChordDiagram, D.degree = D₁.degree → framedClass R n (.mk D) = 0 :=
      fun D hD => dif_neg fun e => hn (hD.symm.trans e)
    rw [hne _ h.1, hne _ rfl, hne _ h.2.2.1, hne _ h.2.1]
    simp

/-- The deframing projector on `A^fr_n`, given by `p(D) = Σ_{J ⊆ [D]} (-Θ)^(n - |J|) · D_J`,
exists, satisfies `p ∘ p = p`, and its kernel is exactly the span of the multiples `Θ · X` of
`Θ`. -/
theorem exists_deframing_projector (R : Type*) [CommRing R] (n : ℕ) :
    ∃ P : FramedModule R n →ₗ[R] FramedModule R n,
      (∀ D : LinearChordDiagram, D.degree = n → P (framedClass R n (.mk D)) =
        ∑ J ∈ D.chords.powerset, (-1 : ℤ) ^ (D.degree - J.card) • framedClass R n
          (.mk ((isolatedChords (D.degree - J.card)).concat (D.restrict J)))) ∧
      P ∘ₗ P = P ∧
      LinearMap.ker P = Submodule.span R
        {x | ∃ X : LinearChordDiagram, X.degree + 1 = n ∧
          x = framedClass R n (.mk ((isolatedChords 1).concat X))} := by
  have hcls : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      framedClass R n (.mk D₂) - framedClass R n (.mk D₁) + framedClass R n (.mk D₄) -
        framedClass R n (.mk D₃) = 0 := fun _ _ _ _ h => framedClass_fourTerm R n h
  let S : {C : ChordDiagram // C.degree = n} → FramedModule R n := fun C =>
    deframeSum (framedClass R n) (Quot.out C.1)
  have hS : fourTermRelators R n ≤ LinearMap.ker (Finsupp.linearCombination R S) := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨D, hD, h4, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      Finsupp.linearCombination_single, one_smul, S, deframeSum_out hcls]
    exact deframeSum_fourTerm hcls h4
  let P := (fourTermRelators R n).liftQ (Finsupp.linearCombination R S) hS
  have hgen : ∀ C : {C : ChordDiagram // C.degree = n}, framedClass R n C.1 =
      Submodule.Quotient.mk (Finsupp.single C 1) := fun C => dif_pos C.2
  have hP : ∀ C : {C : ChordDiagram // C.degree = n}, P (framedClass R n C.1) = S C := fun C => by
    rw [hgen]
    exact (Finsupp.linearCombination_single R _ _).trans (one_smul R _)
  have hPD : ∀ D : LinearChordDiagram, D.degree = n →
      P (framedClass R n (.mk D)) = deframeSum (framedClass R n) D := fun D hD =>
    (hP ⟨.mk D, hD⟩).trans (deframeSum_out hcls D)
  have hker : ∀ X : LinearChordDiagram, P (framedClass R n
      (.mk ((isolatedChords 1).concat X))) = 0 := fun X => by
    by_cases h : ((isolatedChords 1).concat X).degree = n
    · rw [hPD _ h, deframeSum_theta_concat]
    · rw [framedClass, dif_neg (show ¬ (ChordDiagram.mk ((isolatedChords 1).concat X)).degree = n
        from h), map_zero]
  let T := Submodule.span R {x | ∃ X : LinearChordDiagram, X.degree + 1 = n ∧
    x = framedClass R n (.mk ((isolatedChords 1).concat X))}
  have hdiff : ∀ D : LinearChordDiagram, D.degree = n →
      deframeSum (framedClass R n) D - framedClass R n (.mk D) ∈ T := fun D hD => by
    rw [deframeSum, ← Finset.sum_erase_add _ _ (Finset.mem_powerset.2 (subset_refl D.chords))]
    rw [card_chords, Nat.sub_self, restrict_chords, isolatedChords_zero_concat, pow_zero,
      one_zsmul, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun J hJ => ?_
    obtain ⟨hne, hJ⟩ := Finset.mem_erase.1 hJ
    rw [Finset.mem_powerset] at hJ
    have hlt : J.card < D.degree :=
      card_chords D ▸ Finset.card_lt_card (hJ.ssubset_of_ne hne)
    obtain ⟨k, hk⟩ : ∃ k, D.degree - J.card = 1 + k := ⟨D.degree - J.card - 1, by omega⟩
    rw [hk, ← isolatedChords_concat_concat]
    refine Submodule.smul_of_tower_mem T _ (Submodule.subset_span ?_)
    refine ⟨_, ?_, rfl⟩
    show k + (D.restrict J).degree + 1 = n
    rw [degree_restrict D hJ]
    omega
  refine ⟨P, hPD, ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun C => LinearMap.ext_ring ?_)
    show P (P (Submodule.Quotient.mk (Finsupp.single C 1))) =
      P (Submodule.Quotient.mk (Finsupp.single C 1))
    rw [← hgen, ← mk_out C.1, hPD _ ((degree_out C.1).trans C.2)]
    have hD := (degree_out C.1).trans C.2
    have h0 : P (deframeSum (framedClass R n) (Quot.out C.1) - framedClass R n
        (.mk (Quot.out C.1))) = 0 := by
      refine (Submodule.span_le.2 ?_ : T ≤ LinearMap.ker P) (hdiff _ hD)
      rintro _ ⟨X, -, rfl⟩
      exact hker X
    rw [map_sub, sub_eq_zero, hPD _ hD] at h0
    exact h0
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hle : ∀ y, Submodule.Quotient.mk y - P (Submodule.Quotient.mk y) ∈ T := fun y => by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz =>
        rw [Submodule.Quotient.mk_add, map_add]
        convert T.add_mem hy hz using 1
        abel
      | single C r =>
        have e : (Submodule.Quotient.mk (Finsupp.single C r) : FramedModule R n) =
            r • framedClass R n C.1 := by
          rw [hgen, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [e, map_smul, ← smul_sub, ← mk_out C.1, hPD _ ((degree_out C.1).trans C.2), ← neg_sub,
          smul_neg]
        exact T.neg_mem (T.smul_mem r (hdiff _ ((degree_out C.1).trans C.2)))
    have := hle y
    rwa [show P (Submodule.Quotient.mk y) = 0 from hx, sub_zero] at this
  · rw [Submodule.span_le]
    rintro _ ⟨X, -, rfl⟩
    exact hker X

/-- The product of two functions that satisfy the four-term relations satisfies them: the
source's product makes framed weight systems from framed weight systems. -/
theorem convolution_fourTerm {w₁ w₂ : ChordDiagram → R}
    (hw₁ : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w₁ (.mk D₂) - w₁ (.mk D₁) + w₁ (.mk D₄) - w₁ (.mk D₃) = 0)
    (hw₂ : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w₂ (.mk D₂) - w₂ (.mk D₁) + w₂ (.mk D₄) - w₂ (.mk D₃) = 0)
    {D₁ D₂ D₃ D₄ : LinearChordDiagram} (h : IsFourTerm D₁ D₂ D₃ D₄) :
    convolution w₁ w₂ (.mk D₂) - convolution w₁ w₂ (.mk D₁) + convolution w₁ w₂ (.mk D₄) -
      convolution w₁ w₂ (.mk D₃) = 0 := by
  have hmain := sum_powerset_fourTerm
    (fun X Y => w₁ (.mk X) * w₂ (.mk Y))
    (fun _ _ _ _ Y hq => by linear_combination w₂ (.mk Y) * hw₁ _ _ _ _ hq)
    (fun _ _ _ _ X hq => by linear_combination w₁ (.mk X) * hw₂ _ _ _ _ hq) h
  simp only [convolution_mk]
  linear_combination hmain

/-- The chords of `D_J`, numbered in the kept endpoints. -/
theorem chords_restrict (D : LinearChordDiagram) {J : Finset ℕ} (hJ : J ⊆ D.chords) :
    (D.restrict J).chords = J.image (Nat.count (D.IsKept J)) := by
  have hk : ∀ a ∈ J, D.IsKept J a ∧ a < D.pair a := fun a ha => by
    obtain ⟨h1, h2⟩ := (mem_chords_iff' D a).1 (hJ ha)
    exact ⟨⟨h1, by rwa [min_eq_left h2.le]⟩, h2⟩
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hka, hlt⟩ := hk a ha
    rw [mem_chords_iff', restrict_pair_count D J hka, two_mul_degree_restrict]
    exact ⟨Nat.count_strict_mono hka hka.1, Nat.count_strict_mono hka hlt⟩
  · rw [card_chords, degree_restrict D hJ, Finset.card_image_of_injOn fun a ha b hb e =>
      Nat.count_injective (hk a ha).1 (hk b hb).1 e]

/-- `(D_J)_K = D_K` for `K ⊆ J`, the chords of `K` renumbered in `D_J`. -/
theorem restrict_restrict (D : LinearChordDiagram) {J K : Finset ℕ} (hJ : J ⊆ D.chords)
    (hK : K ⊆ J) : (D.restrict J).restrict (K.image (Nat.count (D.IsKept J))) = D.restrict K := by
  have hKJ : ∀ x, D.IsKept K x → D.IsKept J x := fun x hx => ⟨hx.1, hK hx.2⟩
  have hk : ∀ a ∈ K, D.IsKept J a := fun a ha => by
    obtain ⟨h1, h2⟩ := (mem_chords_iff' D a).1 (hJ (hK ha))
    exact ⟨h1, by rw [min_eq_left h2.le]; exact hK ha⟩
  have hmin : ∀ x, min (Nat.count (D.IsKept J) x) (Nat.count (D.IsKept J) (D.pair x)) =
      Nat.count (D.IsKept J) (min x (D.pair x)) := fun x =>
    (Nat.count_monotone (D.IsKept J)).map_min.symm
  refine restrict_eq_of_transport D (D.restrict J) K _
    (Nat.count (D.IsKept J)) (fun x y hx _ hxy => Nat.count_strict_mono (hKJ x hx) hxy)
    (fun x hx => ⟨?_, ?_⟩) (fun y hy => ?_) fun x hx => restrict_pair_count D J (hKJ x hx)
  · rw [two_mul_degree_restrict]
    exact Nat.count_strict_mono (hKJ x hx) hx.1
  · rw [restrict_pair_count D J (hKJ x hx), hmin]
    exact Finset.mem_image_of_mem _ hx.2
  · have hy' : y < Nat.count (D.IsKept J) (2 * D.degree) := two_mul_degree_restrict D J ▸ hy.1
    have hx : D.IsKept J (Nat.nth (D.IsKept J) y) :=
      Nat.nth_mem _ fun hf => hy'.trans_le (Nat.count_le_card hf _)
    have hxy : Nat.count (D.IsKept J) (Nat.nth (D.IsKept J) y) = y :=
      Nat.count_nth fun hf => hy'.trans_le (Nat.count_le_card hf _)
    refine ⟨Nat.nth (D.IsKept J) y, ⟨hx.1, ?_⟩, hxy⟩
    have hm := hy.2
    rw [← hxy, restrict_pair_count D J hx, hmin] at hm
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hm
    rwa [← Nat.count_injective (hk a ha) (show D.IsKept J (min (Nat.nth (D.IsKept J) y) _) from ?_)
      e]
    rcases min_choice (Nat.nth (D.IsKept J) y) (D.pair (Nat.nth (D.IsKept J) y)) with e' | e' <;>
      rw [e']
    exacts [hx, isKept_pair D hx]

/-- The product is associative, as the coproduct of chord diagrams is coassociative: both sides
are the sum over the splittings of the chords into three parts. -/
theorem convolution_assoc (w₁ w₂ w₃ : ChordDiagram → R) :
    convolution (convolution w₁ w₂) w₃ = convolution w₁ (convolution w₂ w₃) := by
  funext C
  rw [← mk_out C]
  generalize (Quot.out C : LinearChordDiagram) = D
  have hsub : ∀ J ⊆ D.chords, ∀ v₁ v₂ : ChordDiagram → R,
      convolution v₁ v₂ (.mk (D.restrict J)) =
        ∑ K ∈ J.powerset, v₁ (.mk (D.restrict K)) * v₂ (.mk (D.restrict (J \ K))) := by
    intro J hJ v₁ v₂
    have hinj : Set.InjOn (Nat.count (D.IsKept J)) J := fun a ha b hb e => by
      have hk : ∀ a ∈ J, D.IsKept J a := fun a ha => by
        obtain ⟨h1, h2⟩ := (mem_chords_iff' D a).1 (hJ ha)
        exact ⟨h1, by rwa [min_eq_left h2.le]⟩
      exact Nat.count_injective (hk a ha) (hk b hb) e
    rw [convolution_mk, chords_restrict D hJ, Finset.powerset_image, Finset.sum_image]
    · refine Finset.sum_congr rfl fun K hK => ?_
      rw [Finset.mem_powerset] at hK
      rw [← Finset.image_sdiff_of_injOn hinj hK, restrict_restrict D hJ hK,
        restrict_restrict D hJ Finset.sdiff_subset]
    · intro K hK K' hK' e
      rw [Finset.mem_coe, Finset.mem_powerset] at hK hK'
      exact Finset.image_injOn_powerset_of_injOn hinj (Finset.mem_powerset.2 hK)
        (Finset.mem_powerset.2 hK') e
  have hl : convolution (convolution w₁ w₂) w₃ (.mk D) = ∑ J ∈ D.chords.powerset,
      ∑ K ∈ J.powerset, w₁ (.mk (D.restrict K)) * w₂ (.mk (D.restrict (J \ K))) *
        w₃ (.mk (D.restrict (D.chords \ J))) := by
    rw [convolution_mk]
    exact Finset.sum_congr rfl fun J hJ => by
      rw [hsub J (Finset.mem_powerset.1 hJ), Finset.sum_mul]
  have hr : convolution w₁ (convolution w₂ w₃) (.mk D) = ∑ A ∈ D.chords.powerset,
      ∑ B ∈ (D.chords \ A).powerset, w₁ (.mk (D.restrict A)) * (w₂ (.mk (D.restrict B)) *
        w₃ (.mk (D.restrict ((D.chords \ A) \ B)))) := by
    rw [convolution_mk]
    exact Finset.sum_congr rfl fun J hJ => by rw [hsub _ Finset.sdiff_subset, Finset.mul_sum]
  rw [hl, hr, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 \ x.2⟩) (fun y => ⟨y.1 ∪ y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J, K⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 subset_rfl⟩
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
    exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  · rintro ⟨J, K⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    simp only [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨A, B⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have hd : Disjoint A B := Finset.disjoint_left.2 fun a ha hb =>
      (Finset.mem_sdiff.1 (h.2 hb)).2 ha
    simp only [Finset.union_sdiff_cancel_left hd]
  · rintro ⟨J, K⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h
    have e : (D.chords \ K) \ (J \ K) = D.chords \ J := by
      ext a
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨ha, hK⟩, hn⟩
        exact ⟨ha, fun hJ => hn ⟨hJ, hK⟩⟩
      · rintro ⟨ha, hn⟩
        exact ⟨⟨ha, fun hK => hn (h.2 hK)⟩, fun hh => hn hh.1⟩
    simp only [e, mul_assoc]

/-- Every chord of `Θᵏ` is isolated: it joins two neighbouring points. -/
theorem isolatedChords_pair_of_mem (k : ℕ) {a : ℕ} (ha : a ∈ (isolatedChords k).chords) :
    (isolatedChords k).pair a = a + 1 := by
  obtain ⟨h1, h2⟩ := (mem_chords_iff' (isolatedChords k) a).1 ha
  rw [isolatedChords_degree] at h1
  simp only [isolatedChords] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

/-- `Θᵏ` has an isolated chord as soon as it has a chord, and `p*(w)` vanishes on it. -/
theorem deframeWeight_isolatedChords {w : ChordDiagram → R}
    (hw : ∀ D₁ D₂ D₃ D₄ : LinearChordDiagram, IsFourTerm D₁ D₂ D₃ D₄ →
      w (.mk D₂) - w (.mk D₁) + w (.mk D₄) - w (.mk D₃) = 0) (k : ℕ) :
    deframeWeight w (.mk (isolatedChords (k + 1))) = 0 := by
  simpa only [concat_empty] using deframeWeight_isolatedChords_concat hw k empty

end Projector

end ChordDiagramBialgebraSanity
