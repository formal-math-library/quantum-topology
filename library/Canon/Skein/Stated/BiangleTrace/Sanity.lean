import Canon.Skein.Stated.BiangleTrace

noncomputable section

open Set unitInterval ArcMarkedSurface Kauffman
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace BiangleTraceSanity

theorem stateInversionNumber_plus_minus :
    stateInversionNumber ![(1 : ℤˣ), -1] = 1 ∧ statePlusCount ![(1 : ℤˣ), -1] = 1 := by
  decide

theorem stateInversionNumber_minus_plus : stateInversionNumber ![(-1 : ℤˣ), 1] = 0 := by
  decide

theorem statePlusCount_plus_plus :
    statePlusCount ![(1 : ℤˣ), 1] = 2 ∧ stateInversionNumber ![(1 : ℤˣ), 1] = 0 := by
  decide

theorem quantumDet_one (M : Matrix (Fin 2) (Fin 2) ℚ) : M.quantumDet (1 : ℚˣ) = M.det := by
  simp [Matrix.quantumDet, Matrix.det_fin_two]

theorem quantumDet_two :
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ).quantumDet (Units.mk0 (2 : ℚ) two_ne_zero) =
      1 / 2 := by
  norm_num [Matrix.quantumDet]

theorem one_ne_neg_one_units : (1 : ℤˣ) ≠ -1 := by decide

open LaurentPolynomial in
def laurentParameters : BiangleTraceParameters (LaurentPolynomial ℤ) where
  A := ⟨T (-2), T 2, by rw [← T_add]; simp, by rw [← T_add]; simp⟩
  α := -T (-5)
  β := T (-1)
  sq_add_sq := by simp only [neg_sq, T_pow]; norm_num
  mul_eq := by simp only [neg_mul, T_pow, ← T_add]; norm_num

variable {R : Type*} [CommRing R] (P : BiangleTraceParameters R)

theorem biangleStateSum_cap_plus_minus : biangleStateSum P [.cap 0] [-1, 1] [] = P.α := by
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.capMap,
    BiangleTraceParameters.capValue]

theorem biangleStateSum_cap_minus_plus : biangleStateSum P [.cap 0] [1, -1] [] = P.β := by
  have h1 := one_ne_neg_one_units
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.capMap,
    BiangleTraceParameters.capValue, h1]

theorem biangleStateSum_cup_plus_minus :
    biangleStateSum P [.cup 0] [] [-1, 1] = -((P.A⁻¹ : Rˣ) : R) ^ 3 * P.α := by
  have h1 := one_ne_neg_one_units
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.cupMap,
    BiangleTraceParameters.capValue, Fintype.sum_prod_type, h1, h1.symm]

theorem biangleStateSum_circle :
    biangleStateSum P [.cup 0, .cap 0] [] [] = -(P.A : R) ^ 2 - ((P.A⁻¹ : Rˣ) : R) ^ 2 := by
  have h1 := one_ne_neg_one_units
  have hab : (P.A : R) * ((P.A⁻¹ : Rˣ) : R) = 1 := P.A.mul_inv
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.cupMap,
    BiangleTraceParameters.capMap, BiangleTraceParameters.capValue, Fintype.sum_prod_type, h1,
    h1.symm]
  linear_combination (-((P.A⁻¹ : Rˣ) : R) ^ 3) * P.sq_add_sq +
    (-(P.A : R) ^ 2 * (((P.A : R) * ((P.A⁻¹ : Rˣ) : R)) ^ 2 + (P.A : R) * ((P.A⁻¹ : Rˣ) : R) + 1) -
      ((P.A⁻¹ : Rˣ) : R) ^ 2) * hab

theorem biangleStateSum_snake : biangleStateSum P [.cup 1, .cap 0] [1] [1] = 1 := by
  have h1 := one_ne_neg_one_units
  have hab : (P.A : R) * ((P.A⁻¹ : Rˣ) : R) = 1 := P.A.mul_inv
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.cupMap,
    BiangleTraceParameters.capMap, BiangleTraceParameters.capValue, Fintype.sum_prod_type, h1,
    h1.symm]
  linear_combination (-((P.A⁻¹ : Rˣ) : R) ^ 3) * P.mul_eq +
    ((((P.A : R) * ((P.A⁻¹ : Rˣ) : R)) ^ 2 + (P.A : R) * ((P.A⁻¹ : Rˣ) : R) + 1)) * hab

theorem biangleStateSum_crossing_plus_plus :
    biangleStateSum P [.crossing 0 true] [1, 1] [1, 1] = ((P.A⁻¹ : Rˣ) : R) := by
  have h1 := one_ne_neg_one_units
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.cupMap,
    BiangleTraceParameters.capMap, BiangleTraceParameters.capValue, h1]

theorem biangleStateSum_crossing_plus_minus :
    biangleStateSum P [.crossing 0 true] [-1, 1] [1, -1] = (P.A : R) := by
  have h1 := one_ne_neg_one_units
  have hab : (P.A : R) * ((P.A⁻¹ : Rˣ) : R) = 1 := P.A.mul_inv
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.cupMap,
    BiangleTraceParameters.capMap, BiangleTraceParameters.capValue, Fintype.sum_prod_type, h1,
    h1.symm]
  linear_combination (-(P.A : R) * ((P.A⁻¹ : Rˣ) : R) ^ 3) * P.mul_eq +
    ((P.A : R) * (((P.A : R) * ((P.A⁻¹ : Rˣ) : R)) ^ 2 + (P.A : R) * ((P.A⁻¹ : Rˣ) : R) + 1)) *
      hab

theorem biangleStateSum_halfTwist_plus_minus :
    biangleStateSum P [.crossing 0 false] [-1, 1] [-1, 1] =
      (P.A : R) - ((P.A⁻¹ : Rˣ) : R) ^ 4 * P.α ^ 2 := by
  have h1 := one_ne_neg_one_units
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.cupMap,
    BiangleTraceParameters.capMap, BiangleTraceParameters.capValue, Fintype.sum_prod_type, h1,
    h1.symm]
  ring

theorem biangleStateSum_halfTwist_plus_minus_minus_plus :
    biangleStateSum P [.crossing 0 false] [-1, 1] [1, -1] =
      -((P.A⁻¹ : Rˣ) : R) ^ 4 * P.α * P.β := by
  have h1 := one_ne_neg_one_units
  simp [biangleStateSum, BiangleSlab.transfer, BiangleTraceParameters.cupMap,
    BiangleTraceParameters.capMap, BiangleTraceParameters.capValue, Fintype.sum_prod_type, h1,
    h1.symm]
  ring

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : ArcMarkedSurface 𝓝 F} {eL eR : S.Edge}

def emptyStated (S : ArcMarkedSurface 𝓝 F) : S.StatedTangle where
  link := FramedLink.empty _
  κ := Empty
  arc := Empty.elim
  injective p _ _ := p.1.elim
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem a := a.elim
  end_mem a := a.elim
  end_vertical a := a.elim
  end_up a := a.elim
  heights_ne a := a.elim
  state a := a.elim

theorem coreSet_emptyStated : (emptyStated S).coreSet = ∅ := by
  ext p
  simp only [Tangle.coreSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro (⟨a, -⟩ | ⟨k, -⟩)
  · exact Empty.elim a
  · exact Empty.elim k

theorem sweepExtrema_emptyStated (f : C(F, I)) (b : Bool) :
    (emptyStated S).sweepExtrema f b = ∅ := by
  ext p
  simp only [Tangle.sweepExtrema, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro (⟨a, -⟩ | ⟨k, -⟩)
  · exact Empty.elim a
  · exact Empty.elim k

theorem coreCrossings_emptyStated : (emptyStated S).coreCrossings = ∅ := by
  simp [Tangle.coreCrossings, coreSet_emptyStated]

theorem mem_sweepExtrema_true_of_isMax (L : S.Tangle) (f : C(F, I)) (k : L.link.ι) (θ : Circle)
    (h : ∀ θ', f (L.link.toFun k (θ', ½, ½)).1 ≤ f (L.link.toFun k (θ, ½, ½)).1) :
    L.link.toFun k (θ, ½, ½) ∈ L.sweepExtrema f true :=
  Or.inr ⟨k, θ, rfl, Filter.Eventually.of_forall h⟩

theorem mem_sweepExtrema_false_of_isMin (L : S.Tangle) (f : C(F, I)) (k : L.link.ι) (θ : Circle)
    (h : ∀ θ', f (L.link.toFun k (θ, ½, ½)).1 ≤ f (L.link.toFun k (θ', ½, ½)).1) :
    L.link.toFun k (θ, ½, ½) ∈ L.sweepExtrema f false :=
  Or.inr ⟨k, θ, rfl, Filter.Eventually.of_forall h⟩

theorem isBalanced_switchStates_iff (L : S.StatedTangle) :
    (L.switchStates fun _ => True).IsBalanced eL eR ↔ L.IsBalanced eL eR := by
  have key : ∀ b, (L.switchStates fun _ => True).edgeStateSum b = -L.edgeStateSum b := by
    intro b
    simp only [StatedTangle.edgeStateSum, StatedTangle.switchStates, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨b', hb'⟩ := (L.end_mem x.1 x.2 ½).1
    rw [if_pos ⟨b', trivial, hb'⟩, Units.val_neg]
  simp only [StatedTangle.IsBalanced, key, neg_inj]

variable {k : ℕ} (D : S.HorizontalArcs eL eR k true true)

theorem edge_ne (hne : eL ≠ eR) (s t : I) : S.edge eL s ≠ S.edge eR t := fun h =>
  hne (congrArg Prod.fst (S.injective (a₁ := (eL, s)) (a₂ := (eR, t)) h))

theorem end_one_not_mem (hne : eL ≠ eR) (a : D.tangle.κ) :
    (D.tangle.arc a (½, 1, ½)).1 ∉ range (S.edge eL) := by
  obtain ⟨t, ht⟩ := (D.ends a).2
  rintro ⟨s, hs⟩
  exact edge_ne hne s t (hs.trans ht.symm)

theorem end_zero_not_mem (hne : eL ≠ eR) (a : D.tangle.κ) :
    (D.tangle.arc a (½, 0, ½)).1 ∉ range (S.edge eR) := by
  obtain ⟨s, hs⟩ := (D.ends a).1
  rintro ⟨t, ht⟩
  exact edge_ne hne s t (hs.trans ht.symm)

theorem edgeStateSum_left (hne : eL ≠ eR) (η μ : Fin k → ℤˣ) :
    (⟨D.tangle, D.state η μ⟩ : S.StatedTangle).edgeStateSum eL = ∑ i, (η i : ℤ) := by
  classical
  unfold StatedTangle.edgeStateSum
  dsimp only
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← D.index.symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_bool, cond_true, cond_false]
  rw [if_neg (end_one_not_mem D hne a), if_pos (D.ends a).1]
  simp [HorizontalArcs.state]

theorem edgeStateSum_right (hne : eL ≠ eR) (η μ : Fin k → ℤˣ) :
    (⟨D.tangle, D.state η μ⟩ : S.StatedTangle).edgeStateSum eR = ∑ i, (μ i : ℤ) := by
  classical
  unfold StatedTangle.edgeStateSum
  dsimp only
  rw [Finset.sum_filter, Fintype.sum_prod_type, ← D.index.symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_bool, cond_true, cond_false]
  rw [if_pos (D.ends a).2, if_neg (end_zero_not_mem D hne a)]
  simp [HorizontalArcs.state]

theorem isBalanced_horizontalArcs_iff (hne : eL ≠ eR) (η μ : Fin k → ℤˣ) :
    (⟨D.tangle, D.state η μ⟩ : S.StatedTangle).IsBalanced eL eR ↔
      ∑ i, (η i : ℤ) = ∑ i, (μ i : ℤ) := by
  rw [StatedTangle.IsBalanced, edgeStateSum_left D hne, edgeStateSum_right D hne]

theorem arcTypeCount_across (hne : eL ≠ eR) (η μ : Fin k → ℤˣ) (ε₁ ε₂ : ℤˣ) :
    (⟨D.tangle, D.state η μ⟩ : S.StatedTangle).arcTypeCount eL eR .across ε₁ ε₂ =
      Nat.card {i : Fin k // η i = ε₁ ∧ μ i = ε₂} := by
  refine Nat.card_congr (D.index.symm.subtypeEquiv fun a => ?_)
  constructor
  · rintro ⟨e, h1, h2, h3, -⟩
    cases e
    · exact ⟨by simpa [HorizontalArcs.state] using h1, by simpa [HorizontalArcs.state] using h2⟩
    · exact absurd h3 (end_one_not_mem D hne a)
  · rintro ⟨h1, h2⟩
    exact ⟨false, by simpa [HorizontalArcs.state] using h1,
      by simpa [HorizontalArcs.state] using h2, (D.ends a).1, (D.ends a).2⟩

theorem arcTypeCount_turnLeft (hne : eL ≠ eR) (η μ : Fin k → ℤˣ) (ε₁ ε₂ : ℤˣ) :
    (⟨D.tangle, D.state η μ⟩ : S.StatedTangle).arcTypeCount eL eR .turnLeft ε₁ ε₂ = 0 := by
  rw [StatedTangle.arcTypeCount, Nat.card_eq_zero]
  refine Or.inl ⟨fun x => ?_⟩
  obtain ⟨a, e, -, -, h1, h2, -⟩ := x
  cases e
  · exact end_one_not_mem D hne a h2
  · exact end_one_not_mem D hne a h1

variable {F₁ F₂ : Type*} [TopologicalSpace F₁] [ChartedSpace H F₁] [TopologicalSpace F₂]
  [ChartedSpace H F₂] {S₁ : ArcMarkedSurface 𝓝 F₁} {S₂ : ArcMarkedSurface 𝓝 F₂}

theorem band_half_compat : FramedLink.band ½ = ½ := Subtype.ext (by norm_num [FramedLink.band])

theorem hasState_of_mem_ends {L : S.StatedTangle} {x : F × Icc (-1 : ℝ) 1} (hx : x ∈ L.ends) :
    ∃ v, L.HasState x v := by
  obtain ⟨a, e, rfl⟩ := hx
  exact ⟨L.state a e, a, e, ½, by rw [band_half_compat], rfl⟩

theorem hasState_unique {L : S.StatedTangle} {x : F × Icc (-1 : ℝ) 1} {v w : ℤˣ}
    (hv : L.HasState x v) (hw : L.HasState x w) : v = w := by
  obtain ⟨a, e, s, rfl, rfl⟩ := hv
  obtain ⟨a', e', s', h, rfl⟩ := hw
  have h' := L.injective (a₁ := (a, (FramedLink.band s, cond e 1 0, ½)))
    (a₂ := (a', (FramedLink.band s', cond e' 1 0, ½))) h.symm
  have ha : a = a' := congrArg Prod.fst h'
  have he : cond e (1 : I) 0 = cond e' 1 0 := congrArg (fun p => p.2.2.1) h'
  subst ha
  cases e <;> cases e' <;> first
    | rfl
    | exact absurd (congrArg Subtype.val he) (by norm_num)

end BiangleTraceSanity
