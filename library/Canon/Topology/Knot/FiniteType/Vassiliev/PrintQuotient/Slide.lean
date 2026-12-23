import Canon.Topology.Knot.FiniteType.Vassiliev.PrintQuotient.Concat


namespace PrintQuotient

open LinearChordDiagram

universe u


def cyc (k i : ℕ) : ℕ := if i = 0 then k else if i ≤ k then i - 1 else i

def cycInv (k i : ℕ) : ℕ := if i = k then 0 else if i < k then i + 1 else i

theorem cycInv_cyc (k i : ℕ) : cycInv k (cyc k i) = i := by
  unfold cyc cycInv
  split_ifs <;> omega

theorem cyc_cycInv (k i : ℕ) : cyc k (cycInv k i) = i := by
  unfold cyc cycInv
  by_cases h1 : i = k
  · rw [if_pos h1, if_pos rfl, h1]
  · by_cases h2 : i < k
    · rw [if_neg h1, if_pos h2, if_neg (by omega), if_pos (by omega)]
      omega
    · rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega)]

theorem cyc_eq_iff (k y i : ℕ) : cyc k y = i ↔ y = cycInv k i := by
  constructor
  · rintro rfl
    rw [cycInv_cyc]
  · rintro rfl
    rw [cyc_cycInv]

def slide (D : LinearChordDiagram) (j : ℕ) : LinearChordDiagram where
  degree := D.degree
  pair i := cyc (min j (2 * D.degree - 1)) (D.pair (cycInv (min j (2 * D.degree - 1)) i))
  pair_pair i := by rw [cycInv_cyc, D.pair_pair, cyc_cycInv]
  pair_eq_self i := by
    rw [cyc_eq_iff, D.pair_eq_self]
    unfold cycInv
    split_ifs <;> omega

def SlideZero : Prop := ∀ D : LinearChordDiagram, slide D 0 = D

def SlideLast : Prop :=
  ∀ D E : LinearChordDiagram, IsCutShift D E → slide D (2 * D.degree - 1) = E

def SlidePartner : Prop :=
  ∀ D : LinearChordDiagram, 0 < D.degree → slide D (D.pair 0) = slide D (D.pair 0 - 1)

def SlideFourTerm : Prop :=
  ∀ (D : LinearChordDiagram) (a b : ℕ), 0 < a → a < b → D.pair a = b →
    IsFourTerm (slide D (a - 1)) (slide D a) (slide D (b - 1)) (slide D b)


theorem pair_lt_of_lt {D : LinearChordDiagram} {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
  rw [D.pair_pair] at h1
  exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)

theorem pair_ne_of_lt {D : LinearChordDiagram} {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i ≠ i := fun h => absurd ((D.pair_eq_self i).1 h) (by omega)

theorem slide_pair (D : LinearChordDiagram) (j i : ℕ) :
    (slide D j).pair i =
      cyc (min j (2 * D.degree - 1)) (D.pair (cycInv (min j (2 * D.degree - 1)) i)) := rfl

theorem slide_degree (D : LinearChordDiagram) (j : ℕ) : (slide D j).degree = D.degree := rfl

theorem slide_pair_of_lt {D : LinearChordDiagram} {j : ℕ} (hj : j < 2 * D.degree) (i : ℕ) :
    (slide D j).pair i = cyc j (D.pair (cycInv j i)) := by
  rw [slide_pair, min_eq_left (by omega)]

theorem slide_step (D : LinearChordDiagram) {j : ℕ} (hj0 : 0 < j) (hj : j < 2 * D.degree)
    (i : ℕ) : (slide D j).pair i =
      Equiv.swap (j - 1) j ((slide D (j - 1)).pair (Equiv.swap (j - 1) j i)) := by
  rw [slide_pair_of_lt hj, slide_pair_of_lt (by omega)]
  have h1 : cycInv (j - 1) (Equiv.swap (j - 1) j i) = cycInv j i := by
    unfold cycInv
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [h1]
  generalize D.pair (cycInv j i) = y
  unfold cyc
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem swap_pair_conj (P : LinearChordDiagram) (x i : ℕ) :
    Equiv.swap x (P.pair x) (P.pair (Equiv.swap x (P.pair x) i)) = P.pair i := by
  by_cases h1 : i = x
  · rw [h1, Equiv.swap_apply_left, P.pair_pair, Equiv.swap_apply_left]
  · by_cases h2 : i = P.pair x
    · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right, P.pair_pair]
    · have h3 : P.pair i ≠ x := fun h => h2 (by rw [← h, P.pair_pair])
      have h4 : P.pair i ≠ P.pair x := fun h => h1 (by
        rw [← P.pair_pair i, h, P.pair_pair])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

theorem slideZero : SlideZero := by
  intro D
  ext i
  · rfl
  · rw [slide_pair, Nat.zero_min]
    have h1 : cycInv 0 i = i := by
      unfold cycInv
      split_ifs <;> omega
    rw [h1]
    unfold cyc
    split_ifs <;> omega

theorem slideLast : SlideLast := by
  intro D E h
  ext i
  · exact h.1.symm
  · by_cases hi : i < 2 * D.degree
    · rw [h.2 i hi, slide_pair, min_self]
      have hc : cycInv (2 * D.degree - 1) i = (i + 1) % (2 * D.degree) := by
        unfold cycInv
        split_ifs with h1 h2
        · have e : i + 1 = 2 * D.degree := by omega
          rw [e, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega)]
        · omega
      rw [hc]
      have hy : D.pair ((i + 1) % (2 * D.degree)) < 2 * D.degree :=
        pair_lt_of_lt (Nat.mod_lt _ (by omega))
      generalize D.pair ((i + 1) % (2 * D.degree)) = y at hy
      unfold cyc
      split_ifs with h1 h2
      · have e : y + (2 * D.degree - 1) = 2 * D.degree - 1 := by omega
        rw [e, Nat.mod_eq_of_lt (by omega)]
      · have e : y + (2 * D.degree - 1) = (y - 1) + 2 * D.degree := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · omega
    · have h1 := ((slide D (2 * D.degree - 1)).pair_eq_self i).2
        (by rw [slide_degree]; omega)
      have h2 := (E.pair_eq_self i).2 (by rw [h.1]; omega)
      rw [h1, h2]

theorem slidePartner : SlidePartner := by
  intro D hD
  have hq0 : D.pair 0 ≠ 0 := pair_ne_of_lt (by omega)
  have hq : D.pair 0 < 2 * D.degree := pair_lt_of_lt (by omega)
  have hP : (slide D (D.pair 0 - 1)).pair (D.pair 0 - 1) = D.pair 0 := by
    rw [slide_pair_of_lt (by omega)]
    have h1 : cycInv (D.pair 0 - 1) (D.pair 0 - 1) = 0 := by
      unfold cycInv
      rw [if_pos rfl]
    rw [h1]
    unfold cyc
    split_ifs <;> omega
  ext i
  · rfl
  · rw [slide_step D (by omega) hq i]
    have := swap_pair_conj (slide D (D.pair 0 - 1)) (D.pair 0 - 1) i
    rwa [hP] at this

theorem slideFourTerm : SlideFourTerm := by
  intro D a b ha hab hpa
  have hb : b < 2 * D.degree := by
    by_contra hc
    have h1 := (D.pair_eq_self b).2 (by omega)
    rw [← hpa, D.pair_pair] at h1
    omega
  refine ⟨rfl, rfl, rfl, a, b, ha, hab, ?_, slide_step D ha (by omega), fun i => ?_,
    slide_step D (by omega) hb⟩
  · rw [slide_pair_of_lt (by omega)]
    have h1 : cycInv (a - 1) a = a := by
      unfold cycInv
      split_ifs <;> omega
    rw [h1, hpa]
    unfold cyc
    split_ifs <;> omega
  · rw [slide_pair_of_lt (by omega), slide_pair_of_lt (by omega)]
    have h1 : cycInv (a - 1)
        (if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) =
        cycInv (b - 1) i := by
      unfold cycInv
      split_ifs <;> omega
    rw [h1]
    generalize D.pair (cycInv (b - 1) i) = y
    beta_reduce
    unfold cyc
    split_ifs <;> omega


theorem slideRotationZero_of_parts (hZ : SlideZero) (hL : SlideLast) (hP : SlidePartner)
    (hF : SlideFourTerm) : SlideRotationZero.{u} := by
  intro R _ D E h
  have hpl : ∀ {i}, i < 2 * D.degree → D.pair i < 2 * D.degree := fun {i} hi => by
    by_contra hc
    have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
    rw [D.pair_pair] at h1
    exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)
  have hne : ∀ {i}, i < 2 * D.degree → D.pair i ≠ i := fun {i} hi hc =>
    absurd ((D.pair_eq_self i).1 hc) (by omega)
  have htel : Finsupp.single D (1 : R) - Finsupp.single E 1 =
      -∑ i ∈ Finset.range (2 * D.degree - 1),
        (Finsupp.single (slide D (i + 1)) (1 : R) - Finsupp.single (slide D i) 1) := by
    rw [Finset.sum_range_sub (fun i => Finsupp.single (slide D i) (1 : R)), hL D E h, hZ]
    abel
  have hmk : ∀ x, x ∈ linFourTerm R ↔ (linFourTerm R).mkQ x = 0 := fun x => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [htel, hmk, map_neg, map_sum, neg_eq_zero]
  refine Finset.sum_involution
    (fun i _ => if i + 1 = D.pair 0 then i else D.pair (i + 1) - 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    by_cases hq : i + 1 = D.pair 0
    · have hs : slide D (i + 1) = slide D i := by
        rw [hq, hP D (by omega), show D.pair 0 - 1 = i by omega]
      rw [if_pos hq, hs, sub_self, map_zero, add_zero]
    · rw [if_neg hq, ← map_add, ← hmk]
      have hp := hpl (show i + 1 < 2 * D.degree by omega)
      have hpp : D.pair (D.pair (i + 1)) = i + 1 := D.pair_pair _
      have hp0 : D.pair (i + 1) ≠ 0 := fun hc => hq (by rw [← hc, hpp])
      have hpi := hne (show i + 1 < 2 * D.degree by omega)
      rw [Nat.sub_add_cancel (by omega)]
      rcases Nat.lt_or_gt_of_ne hpi with hlt | hgt
      · have h4 := hF D (D.pair (i + 1)) (i + 1) (by omega) hlt hpp
        rw [Nat.add_sub_cancel] at h4
        have hm : Finsupp.single (slide D (D.pair (i + 1))) (1 : R) +
            Finsupp.single (slide D (i + 1)) 1 - Finsupp.single (slide D (D.pair (i + 1) - 1)) 1 -
            Finsupp.single (slide D i) 1 ∈ linFourTerm R :=
          Submodule.subset_span ⟨_, _, _, _, h4, rfl⟩
        convert hm using 1
        abel
      · have h4 := hF D (i + 1) (D.pair (i + 1)) (by omega) hgt rfl
        rw [Nat.add_sub_cancel] at h4
        have hm : Finsupp.single (slide D (i + 1)) (1 : R) +
            Finsupp.single (slide D (D.pair (i + 1))) 1 - Finsupp.single (slide D i) 1 -
            Finsupp.single (slide D (D.pair (i + 1) - 1)) 1 ∈ linFourTerm R :=
          Submodule.subset_span ⟨_, _, _, _, h4, rfl⟩
        convert hm using 1
        abel
  · intro i hi hf
    rw [Finset.mem_range] at hi
    by_cases hq : i + 1 = D.pair 0
    · refine absurd ?_ hf
      have hs : slide D (i + 1) = slide D i := by
        rw [hq, hP D (by omega), show D.pair 0 - 1 = i by omega]
      rw [hs, sub_self, map_zero]
    · show (if i + 1 = D.pair 0 then i else D.pair (i + 1) - 1) ≠ i
      rw [if_neg hq]
      have hpi := hne (show i + 1 < 2 * D.degree by omega)
      have hp0 : D.pair (i + 1) ≠ 0 := fun hc => hq (by
        rw [← hc, D.pair_pair])
      omega
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    by_cases hq : i + 1 = D.pair 0
    · rw [if_pos hq]
      exact hi
    · rw [if_neg hq]
      have hp := hpl (show i + 1 < 2 * D.degree by omega)
      have hpp : D.pair (D.pair (i + 1)) = i + 1 := D.pair_pair _
      have hp0 : D.pair (i + 1) ≠ 0 := fun hc => hq (by rw [← hc, hpp])
      omega
  · intro i hi
    rw [Finset.mem_range] at hi
    by_cases hq : i + 1 = D.pair 0
    · simp only [if_pos hq]
    · have hpp : D.pair (D.pair (i + 1)) = i + 1 := D.pair_pair _
      have hp0 : D.pair (i + 1) ≠ 0 := fun hc => hq (by rw [← hc, hpp])
      have hq' : D.pair (i + 1) - 1 + 1 ≠ D.pair 0 := by
        rw [Nat.sub_add_cancel (by omega)]
        intro hc
        have := congrArg D.pair hc
        rw [hpp, D.pair_pair] at this
        omega
      simp only [if_neg hq, if_neg hq']
      rw [Nat.sub_add_cancel (by omega), hpp, Nat.add_sub_cancel]

noncomputable def rightMul (R : Type u) [CommRing R] (Y : LinearChordDiagram) :
    (LinearChordDiagram →₀ R) →ₗ[R] (LinearChordDiagram →₀ R) :=
  Finsupp.lmapDomain R R (·.concat Y)

theorem linFourTerm_le_comap_right (R : Type u) [CommRing R] (hR : FourTermConcatRight)
    (Y : LinearChordDiagram) : linFourTerm R ≤ (linFourTerm R).comap (rightMul R Y) := by
  rw [linFourTerm, Submodule.span_le]
  rintro x ⟨A₁, A₂, A₃, A₄, hA, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_add, rightMul,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact Submodule.subset_span ⟨_, _, _, _, hR Y _ _ _ _ hA, rfl⟩

theorem slideRotation_of_zero (h0 : SlideRotationZero.{u}) (hR : FourTermConcatRight) :
    SlideRotation.{u} := by
  intro R _ D E Y h
  have := linFourTerm_le_comap_right R hR Y (h0 R D E h)
  rw [Submodule.mem_comap, map_sub, rightMul, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at this
  exact this

theorem slideRotationZero : SlideRotationZero.{u} :=
  slideRotationZero_of_parts slideZero slideLast slidePartner slideFourTerm

theorem slideRotation : SlideRotation.{u} :=
  slideRotation_of_zero slideRotationZero fourTermConcatRight

end PrintQuotient
