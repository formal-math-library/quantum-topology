import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Final.Comparison
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.Singular.PieceBound
import Canon.Lemmas.Soergel.Singular.SmallWords
import Canon.Lemmas.Soergel.Singular.Uncoloured
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ColouredHomology
import Canon.Soergel.Singular.Hochschild
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Canon.Lemmas.Soergel.Coloured.Stabilisation
import Canon.Lemmas.Soergel.Singular.Modelled
import Canon.Lemmas.Soergel.Singular.Outer.Invariance
import Canon.Lemmas.Soergel.Singular.Curl

/-!
# Tests for coloured triply graded homology

Over a field every closable coloured word has exactly one Euler series.  The homology is computed
for the empty braid on no strand and on one strand of colour one, in weights four and six for one
strand of colour two, and in weight three and top Hochschild degree for a negative crossing of two
strands of colour one.  The last fixes the sign of the homological degree in the Euler series.
With all colours one the coloured homology is the triply graded homology of Khovanov; so the
homology of either crossing of two strands of colour one is that of the unknot up to a shift.  For
all colours it is the homology of the complex of the `ℓ`-adic cohomology of the closed webs, and the
second page of the spectral sequence by which the source defines its invariant.
-/

namespace Soergel.Singular.HochschildSanity

noncomputable section

open TensorProduct MvPolynomial GradedBimoduleComplex

section General

variable {K : Type} [Field K] {N : ℕ} {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
  (M : GradedBimoduleComplex K wl wr) (el : Fin N → ι) (er : Fin N → κ) {l p b : ℤ}

/-- If one set has the cardinality `l`, a chain is its entry at that set. -/
def chainsEquiv (I : Finset (Fin N)) (hI : ∀ J : Finset (Fin N), (J.card : ℤ) = l ↔ J = I) :
    ↥(M.hochschildChains el l p b) ≃ₗ[K] ↥(M.piece (p - ∑ t ∈ I, wl (el t)) b) where
  toFun f := ⟨f.1 I, ((M.mem_hochschildChains el).1 f.2 I).1 ((hI I).2 rfl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨Pi.single I m.1, (M.mem_hochschildChains el).2 fun J =>
    ⟨fun hJ => by rw [(hI J).1 hJ, Pi.single_eq_same]; exact m.2,
      fun hJ => Pi.single_eq_of_ne (fun h => hJ ((hI J).2 h)) _⟩⟩
  left_inv f := by
    refine Subtype.ext (funext fun J => ?_)
    by_cases hJ : J = I
    · subst hJ
      exact Pi.single_eq_same _ _
    · exact (Pi.single_eq_of_ne hJ _).trans
        (((M.mem_hochschildChains el).1 f.2 J).2 fun h => hJ ((hI J).1 h)).symm
  right_inv m := Subtype.ext (Pi.single_eq_same _ _)

/-- There are no chains of a degree that is not the cardinality of a set of variables. -/
theorem chains_eq_bot (hl : ∀ J : Finset (Fin N), (J.card : ℤ) ≠ l) :
    M.hochschildChains el l p b = ⊥ :=
  eq_bot_iff.mpr fun _ hf => (Submodule.mem_bot K).mpr
    (funext fun J => ((M.mem_hochschildChains el).1 hf J).2 (hl J))

/-- A term without cycles has no homology. -/
theorem subsingleton_termHomology (h : M.hochschildCycles el er l p b = ⊥) :
    Subsingleton (M.termHomology el er l p b) := by
  have := Submodule.subsingleton_iff_eq_bot.2 h
  exact (Submodule.mkQ_surjective _).subsingleton

/-- Without boundaries the homology of a term is its cycles. -/
theorem finrank_termHomology (h : M.hochschildBoundaries el er l p b = ⊥) :
    Module.finrank K (M.termHomology el er l p b) =
      Module.finrank K ↥(M.hochschildCycles el er l p b) :=
  (Submodule.quotEquivOfEqBot _ (by rw [h]; exact Submodule.ker_subtype _)).finrank_eq

/-- If the two maps at a degree vanish, the homology there is that of the term. -/
theorem finrank_termwiseHomology (h1 : M.termHomologyMap el er l p b (b + 1) rfl = 0)
    (h0 : M.termHomologyMap el er l p (b - 1) b (sub_add_cancel b 1) = 0) :
    Module.finrank K (M.termwiseHomology el er l p b) =
      Module.finrank K (M.termHomology el er l p b) :=
  ((Submodule.quotEquivOfEqBot _ (by
    rw [h0, LinearMap.range_zero]; exact Submodule.ker_subtype _)).trans
    ((LinearEquiv.ofEq _ ⊤ (by rw [h1, LinearMap.ker_zero])).trans
      Submodule.topEquiv)).finrank_eq

end General

section Boundaries

variable (k : Type) [CommRing k] {n : ℕ} (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))

/-- The boundaries of a tridegree are chains of this tridegree: the differential keeps the
weight and lowers the Hochschild degree by one. -/
theorem hochschildBoundaries_le_chains (h : endColours w μ = μ) (i j l : ℤ) :
    (braidComplex k μ w).hochschildBoundaries (colourVarAt μ) (endVarAt μ w h) l j i ≤
      (braidComplex k μ w).hochschildChains (colourVarAt μ) l j i := by
  rintro _ ⟨f, hf, rfl⟩
  have hf' := ((braidComplex k μ w).mem_hochschildChains _).1 hf
  refine ((braidComplex k μ w).mem_hochschildChains _).2 fun J => ⟨fun hJ => ?_, fun hJ => ?_⟩
  · refine Submodule.sum_mem _ fun t ht => Submodule.smul_of_tower_mem _ _ ?_
    have ht' : t ∉ J := Finset.mem_compl.1 ht
    have hc : ((insert t J).card : ℤ) = l + 1 := by
      rw [Finset.card_insert_of_notMem ht']
      omega
    have hm := (hf' (insert t J)).1 hc
    rw [Finset.sum_insert ht'] at hm
    have hl := (braidComplex k μ w).xl_mem (colourVarAt μ t) _ _ _ hm
    have hr := (braidComplex k μ w).xr_mem (endVarAt μ w h t) _ _ _ hm
    have hw : colourWeight (endColours w μ) (endVarAt μ w h t) =
        colourWeight μ (colourVarAt μ t) := by
      simp [colourWeight, endVarAt, h]
    rw [hw] at hr
    have e : j - (colourWeight μ (colourVarAt μ t) + ∑ s ∈ J, colourWeight μ (colourVarAt μ s)) +
        colourWeight μ (colourVarAt μ t) = j - ∑ s ∈ J, colourWeight μ (colourVarAt μ s) := by ring
    rw [e] at hl hr
    exact sub_mem hl hr
  · refine Finset.sum_eq_zero fun t ht => smul_eq_zero_of_right _ ?_
    rw [(hf' (insert t J)).2, map_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 ht)]
    omega

end Boundaries

section Euler

variable (K : Type) [Field K] {n : ℕ} (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))

/-- Over a field every closable word has exactly one Euler series. -/
theorem existsUnique_isColouredEulerSeries (h : endColours w μ = μ) :
    ∃! χ, IsColouredEulerSeries K μ w h χ := by
  obtain ⟨c, hc⟩ := exists_bound_colouredHomology K μ w h
  let N : ℤ := ((∑ s, μ s : ℕ) : ℤ)
  let f : ℤ → LaurentPolynomial ℤ := fun j => ∑ᶠ p : ℤ × ℤ,
    ((p.1.negOnePow : ℤ) *
        (Module.finrank K (colouredHomology K μ w h p.1 (j - p.2) (-p.2)) : ℤ)) •
      LaurentPolynomial.T p.2
  have hlow : ∀ j < -c - N, ∀ i k, Subsingleton (colouredHomology K μ w h i (j - k) (-k)) :=
    fun j hj i k => not_nontrivial_iff_subsingleton.1 fun hn => by
      obtain ⟨h0, -, -, h3, h4⟩ := hc i (j - k) (-k) hn
      omega
  have hf : BddBelow (Function.support f) := by
    refine ⟨-c - N, fun j hj => not_lt.1 fun hlt => hj ?_⟩
    refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
    have := hlow j hlt p.1 p.2
    simp [Module.finrank_zero_of_subsingleton]
  refine ⟨HahnSeries.ofSuppBddBelow f hf, ⟨fun i j l => finite_colouredHomology K μ w h i j l,
    ⟨-c - N, hlow⟩, fun j => ?_, fun j => rfl⟩, fun χ hχ => ?_⟩
  · refine ((Set.finite_Icc (-c) c).prod (Set.finite_Icc (-N) 0)).subset ?_
    intro p hp
    obtain ⟨-, h1, h2, h3, h4⟩ := hc p.1 (j - p.2) (-p.2) hp
    exact ⟨⟨h1, h2⟩, ⟨by omega, by omega⟩⟩
  · exact HahnSeries.ext (funext fun j => hχ.2.2.2 j)

/-- A coefficient of an Euler series to which one homological degree contributes. -/
theorem coeff_of_unique {h : endColours w μ = μ} {χ : LaurentSeries (LaurentPolynomial ℤ)}
    (hχ : IsColouredEulerSeries K μ w h χ) (i₀ j k : ℤ)
    (hi : ∀ i, i ≠ i₀ → Module.finrank K (colouredHomology K μ w h i (j - k) (-k)) = 0) :
    (χ.coeff j).coeff k = (i₀.negOnePow : ℤ) *
      (Module.finrank K (colouredHomology K μ w h i₀ (j - k) (-k)) : ℤ) := by
  classical
  let S : Finset (ℤ × ℤ) := insert (i₀, k) (hχ.2.2.1 j).toFinset
  rw [hχ.2.2.2 j, finsum_eq_sum_of_support_subset _ (s := S) fun p hp => ?_]
  · rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (i₀, k)]
    · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T_apply, if_pos rfl,
        smul_eq_mul, mul_one]
    · intro p _ hp
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T_apply]
      by_cases hl : p.2 = k
      · subst hl
        simp [hi p.1 fun he => hp (by rw [← he])]
      · rw [if_neg hl, smul_zero]
    · exact fun hn => absurd (Finset.mem_insert_self _ _) hn
  · refine Finset.mem_coe.2 (Finset.mem_insert_of_mem ((hχ.2.2.1 j).mem_toFinset.2 ?_))
    by_contra hn
    have : Subsingleton (colouredHomology K μ w h p.1 (j - p.2) (-p.2)) :=
      not_nontrivial_iff_subsingleton.1 hn
    exact hp (by simp [Module.finrank_zero_of_subsingleton])

end Euler

section EmptyWord

variable (K : Type) [Field K] {n : ℕ} (μ : Fin n → ℕ) (j l : ℤ)

/-- The empty word keeps the colours. -/
theorem endColours_nil : endColours [] μ = μ := rfl

/-- The homology of the empty word is the space of chains. -/
theorem finrank_nil (i : ℤ) :
    Module.finrank K (colouredHomology K μ [] (endColours_nil μ) i j l) =
      Module.finrank K ↥((regularGraded K (colourWeight μ)).hochschildChains
        (colourVarAt μ) l j i) := by
  let M := regularGraded K (colourWeight μ)
  have hδ : M.hochschildDiff (colourVarAt μ) (colourVarAt μ) = 0 := by
    refine LinearMap.ext fun f => funext fun J => ?_
    change ∑ t ∈ Jᶜ, _ • ((M.xl _ - M.xr _) _) = 0
    exact Finset.sum_eq_zero fun t _ => smul_eq_zero_of_right _ (sub_self _)
  have hmap : ∀ b b' (hb : b + 1 = b'),
      M.termHomologyMap (colourVarAt μ) (colourVarAt μ) l j b b' hb = 0 := fun b b' hb => by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h0 : ((M.d.compLeft (Finset (Fin (∑ s, μ s)))).restrict
        (M.compLeft_d_mem_hochschildCycles (colourVarAt μ) (colourVarAt μ) hb) x) = 0 :=
      Subtype.ext (funext fun _ => rfl)
    rw [h0]
    exact zero_mem _
  change Module.finrank K (M.termwiseHomology (colourVarAt μ) (colourVarAt μ) l j i) = _
  rw [finrank_termwiseHomology M _ _ (hmap _ _ _) (hmap _ _ _), finrank_termHomology M _ _
    (by rw [hochschildBoundaries, hδ, Submodule.map_zero]), hochschildCycles, hδ,
    LinearMap.ker_zero, inf_top_eq]

/-- The rank where one set of variables has the cardinality `l`. -/
theorem finrank_nil_of_unique (i : ℤ) (I : Finset (Fin (∑ s, μ s)))
    (hI : ∀ J : Finset (Fin (∑ s, μ s)), (J.card : ℤ) = l ↔ J = I) :
    Module.finrank K (colouredHomology K μ [] (endColours_nil μ) i j l) =
      if i = 0 then Module.finrank K ↥(weightedHomogeneousSubmodule K (colourWeight μ)
        (j - ∑ t ∈ I, colourWeight μ (colourVarAt μ t))) else 0 := by
  rw [finrank_nil, (chainsEquiv _ _ I hI).finrank_eq]
  exact finrank_regular_piece K (colourWeight μ) _ i

/-- The empty braid on no strand has the homology of a point, in tridegree zero. -/
theorem finrank_colouredHomology_empty (i : ℤ) :
    Module.finrank K (colouredHomology K (![] : Fin 0 → ℕ) [] (endColours_nil _) i j l) =
      if i = 0 ∧ j = 0 ∧ l = 0 then 1 else 0 := by
  have : IsEmpty (ColourVar (![] : Fin 0 → ℕ)) := ⟨fun x => x.1.elim0⟩
  by_cases hl : l = 0
  · rw [finrank_nil_of_unique K _ j l i ∅ fun J => by
      rw [hl, Nat.cast_eq_zero, Finset.card_eq_zero], Finset.sum_empty, sub_zero]
    by_cases hj : j = 0
    · subst hj
      rw [finrank_weighted_zero K fun s => isEmptyElim s]
      simp [hl]
    · have hb : weightedHomogeneousSubmodule K (colourWeight (![] : Fin 0 → ℕ)) j = ⊥ := by
        refine eq_bot_iff.mpr fun p hp =>
          (Submodule.mem_bot K).mpr (MvPolynomial.ext _ _ fun e => ?_)
        by_contra he
        rw [coeff_zero] at he
        have hw := (mem_weightedHomogeneousSubmodule K _ _ _).mp hp he
        rw [Subsingleton.elim e 0, map_zero] at hw
        exact hj hw.symm
      rw [hb, finrank_bot]
      simp [hj]
  · rw [finrank_nil, chains_eq_bot _ _ fun J hJ => hl ?_, finrank_bot]
    · simp [hl]
    · have h0 : J = ∅ := Finset.ext fun t => (Fin.cast (by simp) t : Fin 0).elim0
      rw [← hJ, h0]
      rfl

/-- The colours of the unknot coloured by one. -/
abbrev oneOne : Fin 1 → ℕ := fun _ => 1

/-- The pieces of a polynomial ring in one variable of degree two. -/
theorem finrank_weighted_oneOne (a : ℤ) :
    Module.finrank K ↥(weightedHomogeneousSubmodule K (colourWeight oneOne) a) =
      if 0 ≤ a ∧ Even a then 1 else 0 := by
  classical
  let x : ColourVar oneOne := ⟨0, 0⟩
  have hu : ∀ y : ColourVar oneOne, y = x := fun ⟨s, r⟩ => by
    obtain rfl := Subsingleton.elim s 0
    obtain rfl := Subsingleton.elim r 0
    rfl
  have hwt : ∀ e : ColourVar oneOne →₀ ℕ,
      Finsupp.weight (colourWeight oneOne) e = 2 * (e x : ℤ) := fun e => by
    have he : e = Finsupp.single x (e x) := Finsupp.ext fun y => by rw [hu y]; simp
    conv_lhs => rw [he]
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
    simp [colourWeight, x, mul_comm]
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) _).finrank_eq]
  split_ifs with ha
  · obtain ⟨m, rfl⟩ := ha.2
    have hs : {e : ColourVar oneOne →₀ ℕ | Finsupp.weight (colourWeight oneOne) e = m + m} =
        {Finsupp.single x m.toNat} := by
      ext e
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hwt]
      refine ⟨fun he => Finsupp.ext fun y => ?_, fun he => ?_⟩
      · rw [hu y, Finsupp.single_eq_same]
        omega
      · rw [he, Finsupp.single_eq_same]
        omega
    rw [hs, Module.finrank_finsupp_self, Fintype.card_unique]
  · have : IsEmpty {e : ColourVar oneOne →₀ ℕ |
        Finsupp.weight (colourWeight oneOne) e = a} :=
      ⟨fun e => ha (by have := (hwt e.1).symm.trans e.2; exact ⟨by omega, e.1 x, by omega⟩)⟩
    exact Module.finrank_zero_of_subsingleton

/-- The unknot of colour one: rank one in homological degree zero, in Hochschild degree zero for
even weights from zero and in Hochschild degree one for even weights from two. -/
theorem finrank_colouredHomology_unknot (i : ℤ) :
    Module.finrank K (colouredHomology K (fun _ => 1 : Fin 1 → ℕ) [] (endColours_nil _) i j l) =
      if i = 0 ∧ ((l = 0 ∧ 0 ≤ j ∧ Even j) ∨ (l = 1 ∧ 2 ≤ j ∧ Even j)) then 1 else 0 := by
  have hJ : ∀ J : Finset (Fin (∑ s, oneOne s)), J = ∅ ∨ J = Finset.univ := fun J => by
    revert J
    decide
  rcases eq_or_ne l 0 with rfl | h0
  · rw [finrank_nil_of_unique K _ j 0 i ∅ fun J => by
      rw [Nat.cast_eq_zero, Finset.card_eq_zero], Finset.sum_empty, sub_zero,
      finrank_weighted_oneOne]
    by_cases hi : i = 0 <;> simp [hi]
  rcases eq_or_ne l 1 with rfl | h1
  · have hu : ∀ J : Finset (Fin (∑ s, oneOne s)), (J.card : ℤ) = 1 ↔ J = Finset.univ := by decide
    rw [finrank_nil_of_unique K _ j 1 i Finset.univ hu, finrank_weighted_oneOne]
    have hw : ∑ t, colourWeight oneOne (colourVarAt oneOne t) = 2 := by decide
    rw [hw]
    by_cases hi : i = 0
    · simp only [hi, if_true, true_and]
      refine if_congr ?_ rfl rfl
      simp only [Int.even_iff]
      omega
    · simp [hi]
  · rw [finrank_nil, chains_eq_bot _ _ fun J hc => ?_, finrank_bot]
    · rw [if_neg]
      rintro ⟨-, h | h⟩
      · exact h0 h.1
      · exact h1 h.1
    · rcases hJ J with rfl | rfl
      · exact h0 (by simpa using hc.symm)
      · exact h1 (by simpa using hc.symm)

/-- The Euler series of the unknot of colour one is `(1 + t⁻¹ q) / (1 - q ^ 2)`. -/
theorem exists_isColouredEulerSeries_unknot :
    ∃ χ, IsColouredEulerSeries K (fun _ => 1 : Fin 1 → ℕ) [] (endColours_nil _) χ ∧
      ∀ j k : ℤ, (χ.coeff j).coeff k =
        if (k = 0 ∧ 0 ≤ j ∧ Even j) ∨ (k = -1 ∧ 1 ≤ j ∧ Odd j) then 1 else 0 := by
  obtain ⟨χ, hχ, -⟩ := existsUnique_isColouredEulerSeries K (fun _ => 1 : Fin 1 → ℕ) []
    (endColours_nil _)
  refine ⟨χ, hχ, fun j k => ?_⟩
  rw [coeff_of_unique K _ _ hχ 0 j k fun i hi => by
    rw [finrank_colouredHomology_unknot, if_neg fun h => hi h.1],
    finrank_colouredHomology_unknot, Int.negOnePow_zero, Units.val_one, one_mul]
  simp only [true_and, Int.even_iff, Int.odd_iff]
  split_ifs <;> first | rfl | omega

/-- The zero series is not the Euler series of the unknot. -/
theorem not_isColouredEulerSeries_zero :
    ¬ IsColouredEulerSeries K (fun _ => 1 : Fin 1 → ℕ) [] (endColours_nil _) 0 := fun h => by
  obtain ⟨χ, hχ, hc⟩ := exists_isColouredEulerSeries_unknot K
  obtain rfl := (existsUnique_isColouredEulerSeries K _ [] _).unique hχ h
  simpa using hc 0 0

/-- In colour two the two variables have degrees two and four: the top Hochschild degree starts
in weight six. -/
theorem finrank_colouredHomology_colourTwo :
    Module.finrank K (colouredHomology K (fun _ => 2 : Fin 1 → ℕ) [] (endColours_nil _) 0 4 2) = 0 ∧
      Module.finrank K (colouredHomology K (fun _ => 2 : Fin 1 → ℕ) [] (endColours_nil _) 0 6 2) =
        1 := by
  have hI : ∀ J : Finset (Fin (∑ s : Fin 1, 2)), (J.card : ℤ) = 2 ↔ J = Finset.univ := fun J => by
    rw [← Finset.card_eq_iff_eq_univ, show Fintype.card (Fin (∑ s : Fin 1, 2)) = 2 by simp]
    omega
  have hw : ∑ t, colourWeight (fun _ => 2 : Fin 1 → ℕ) (colourVarAt _ t) = 6 := by decide
  constructor
  · rw [finrank_nil_of_unique K _ 4 2 0 Finset.univ hI, if_pos rfl, hw,
      weightedHomogeneousSubmodule_eq_bot K (colourWeight_pos _) (by norm_num), finrank_bot]
  · rw [finrank_nil_of_unique K _ 6 2 0 Finset.univ hI, if_pos rfl, hw, sub_self,
      finrank_weighted_zero K (colourWeight_pos _)]

end EmptyWord

section Crossing

variable (K : Type) [Field K]

/-- The word keeps the colours. -/
theorem endColours_negWord : endColours negWord twoOnes = twoOnes := rfl

/-- A top chain in weight three is a multiple of one generator at the set of both variables. -/
theorem exists_of_mem_chains {c : ℤ}
    {f : Finset (Fin (∑ s, twoOnes s)) → (braidComplex K twoOnes negWord).carrier}
    (hf : f ∈ (braidComplex K twoOnes negWord).hochschildChains (colourVarAt twoOnes) 2 3 c) :
    (∀ J, J ≠ Finset.univ → f J = 0) ∧
      ((∀ i : Fin 2, c ≠ (i : ℤ)) → f Finset.univ = 0) ∧
      ∀ i : Fin 2, c = (i : ℤ) →
        ∃ r : K, f Finset.univ = r • negWordEquiv K (crossingUnit K i) := by
  have h := ((braidComplex K twoOnes negWord).mem_hochschildChains (colourVarAt twoOnes)).1 hf
  have hp := (h Finset.univ).1 rfl
  have hw : ∑ t, colourWeight twoOnes (colourVarAt twoOnes t) = 4 := by decide
  rw [hw, show (3 : ℤ) - 4 = -1 from rfl] at hp
  have hm := mem_piece_negOne K (symm_mem_piece _ (negWordEquiv K) (negWordEquiv_mem K) hp)
  refine ⟨fun J hJ => (h J).2 ?_, fun hc => ?_, fun i hi => ?_⟩
  · have : ∀ J : Finset (Fin (∑ s, twoOnes s)), (J.card : ℤ) = 2 → J = Finset.univ := by decide
    exact fun hc => hJ (this J hc)
  · have h0 : (negWordEquiv K).symm (f Finset.univ) = 0 := funext fun i => hm.1 i (hc i)
    exact (LinearEquiv.map_eq_zero_iff _).1 h0
  · obtain ⟨r, hr⟩ := hm.2 i hi
    exact ⟨r, by rw [← map_smul, ← hr, LinearEquiv.apply_symm_apply]⟩

/-- Above the top Hochschild degree there are no chains. -/
theorem boundaries_eq_bot (h : endColours negWord twoOnes = twoOnes) (c : ℤ) :
    (braidComplex K twoOnes negWord).hochschildBoundaries (colourVarAt twoOnes)
      (endVarAt twoOnes negWord h) 2 3 c = ⊥ := by
  rw [hochschildBoundaries, chains_eq_bot _ _ fun J hJ => ?_, Submodule.map_bot]
  have h2 : J.card ≤ 2 := (Finset.card_le_univ J).trans_eq rfl
  omega

/-- Only the second term has cycles. -/
theorem cycles_eq_bot (h : endColours negWord twoOnes = twoOnes) {c : ℤ} (hc : c ≠ 1) :
    (braidComplex K twoOnes negWord).hochschildCycles (colourVarAt twoOnes)
      (endVarAt twoOnes negWord h) 2 3 c = ⊥ := by
  refine eq_bot_iff.mpr fun f hf => (Submodule.mem_bot K).mpr ?_
  obtain ⟨h0, hne, heq⟩ := exists_of_mem_chains K hf.1
  suffices hu : f Finset.univ = 0 by
    funext J
    by_cases hJ : J = Finset.univ
    · rw [hJ]
      exact hu
    · exact h0 J hJ
  by_cases hc0 : c = 0
  · obtain ⟨r, hr⟩ := heq 0 (by simpa using hc0)
    obtain ⟨t₀, ht⟩ : ∃ t, colourVarAt twoOnes t = firstVar := ⟨_, Equiv.symm_apply_apply _ _⟩
    have hd := congrFun (LinearMap.mem_ker.1 hf.2) (Finset.univ.erase t₀)
    change ∑ t ∈ (Finset.univ.erase t₀)ᶜ, _ = (0 : (braidComplex K twoOnes negWord).carrier) at hd
    rw [show (Finset.univ.erase t₀)ᶜ = {t₀} by simp, Finset.sum_singleton,
      Finset.insert_erase (Finset.mem_univ t₀)] at hd
    have hd' : ((braidComplex K twoOnes negWord).xl firstVar -
        (braidComplex K twoOnes negWord).xr firstVar) (f Finset.univ) = 0 := by
      rw [← ht]
      rcases neg_one_pow_eq_or ℤ (Finset.univ.filter fun s => s < t₀).card with he | he <;>
        rw [he] at hd
      · rwa [one_smul] at hd
      · rwa [neg_one_smul, neg_eq_zero] at hd
    rw [hr, LinearMap.sub_apply, ← map_smul,
      xl_negWordEquiv K _ _ strandVar_lo.1, xr_negWordEquiv K _ _ strandVar_lo.2, ← map_sub,
      LinearEquiv.map_eq_zero_iff, map_smul, map_smul, ← smul_sub, smul_eq_zero] at hd'
    rcases hd' with hr0 | hd'
    · rw [hr, hr0, zero_smul]
    · have h1 := congrFun hd' (0 : Fin 2)
      change leftValue K 1 1 0 (.inl 0) * 1 - rightValue K 1 1 0 (.inl 0) * 1 = 0 at h1
      rw [mul_one, mul_one, sub_eq_zero] at h1
      exact absurd h1 (leftValue_ne_rightValue K)
  · refine hne fun i => ?_
    fin_cases i
    · simpa using hc0
    · simpa using hc

/-- On the second term every chain is a cycle. -/
theorem cycles_one (h : endColours negWord twoOnes = twoOnes) :
    (braidComplex K twoOnes negWord).hochschildCycles (colourVarAt twoOnes)
        (endVarAt twoOnes negWord h) 2 3 1 =
      (braidComplex K twoOnes negWord).hochschildChains (colourVarAt twoOnes) 2 3 1 := by
  refine inf_eq_left.2 fun f hf => LinearMap.mem_ker.2 (funext fun J => ?_)
  obtain ⟨h0, -, heq⟩ := exists_of_mem_chains K hf
  change ∑ t ∈ Jᶜ, _ = (0 : (braidComplex K twoOnes negWord).carrier)
  refine Finset.sum_eq_zero fun t _ => smul_eq_zero_of_right _ ?_
  by_cases hJ : insert t J = Finset.univ
  · obtain ⟨r, hr⟩ := heq 1 rfl
    rw [hJ, hr]
    obtain ⟨g, hg, hg'⟩ := strandVar_cases (colourVarAt twoOnes t)
    change ((braidComplex K twoOnes negWord).xl (colourVarAt twoOnes t) -
      (braidComplex K twoOnes negWord).xr (colourVarAt twoOnes t)) _ = 0
    rw [map_smul, LinearMap.sub_apply, xl_negWordEquiv K _ _ hg, xr_negWordEquiv K _ _ hg',
      ← map_sub, smul_eq_zero]
    refine Or.inr ((LinearEquiv.map_eq_zero_iff _).2 (funext fun i => ?_))
    change leftValue K 1 1 i g *
        Pi.single (M := fun i : Fin (min 1 1 + 1) => SquareRing K 1 1 i) 1 1 i -
      rightValue K 1 1 i g *
        Pi.single (M := fun i : Fin (min 1 1 + 1) => SquareRing K 1 1 i) 1 1 i = 0
    by_cases hi : i = 1
    · subst hi
      rw [← sub_mul]
      exact mul_eq_zero_of_left (sub_eq_zero.2 (leftValue_eq_rightValue K g)) _
    · rw [Pi.single_eq_of_ne hi, mul_zero, mul_zero, sub_zero]
  · rw [h0 _ hJ, map_zero]

/-- For a negative crossing of two strands of colour one, in weight three and Hochschild degree
two, only homological degree one has homology, of rank one. -/
theorem finrank_colouredHomology_negativeLetter (i : ℤ) :
    Module.finrank K (colouredHomology K twoOnes negWord endColours_negWord i 3 2) =
      if i = 1 then 1 else 0 := by
  let M := braidComplex K twoOnes negWord
  let er := endVarAt twoOnes negWord endColours_negWord
  have hsub : ∀ c, c ≠ (1 : ℤ) → Subsingleton (M.termHomology (colourVarAt twoOnes) er 2 3 c) :=
    fun c hc => subsingleton_termHomology M _ _ (cycles_eq_bot K _ hc)
  have hmap : ∀ c c' (hc : c + 1 = c'),
      M.termHomologyMap (colourVarAt twoOnes) er 2 3 c c' hc = 0 :=
    fun c c' hc => by
      by_cases h1 : c = 1
      · have := hsub c' (by omega)
        exact LinearMap.ext fun _ => Subsingleton.elim _ _
      · have := hsub c h1
        exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  change Module.finrank K (M.termwiseHomology (colourVarAt twoOnes) er 2 3 i) = _
  rw [finrank_termwiseHomology M _ _ (hmap _ _ _) (hmap _ _ _),
    finrank_termHomology M _ _ (boundaries_eq_bot K _ i)]
  by_cases hi : i = 1
  · subst hi
    rw [if_pos rfl, cycles_one, (chainsEquiv M _ Finset.univ (by decide)).finrank_eq]
    have hw : ∑ t, colourWeight twoOnes (colourVarAt twoOnes t) = 4 := by decide
    rw [hw]
    exact finrank_piece_negWord K
  · rw [if_neg hi, cycles_eq_bot K _ hi, finrank_bot]

/-- The sign of the Euler series is that of the homological degree: the coefficient of
`q t⁻²` of the negative crossing, of weight three, is `-1`. -/
theorem exists_isColouredEulerSeries_negativeLetter :
    ∃ χ, IsColouredEulerSeries K twoOnes negWord endColours_negWord χ ∧
      (χ.coeff 1).coeff (-2) = -1 := by
  obtain ⟨χ, hχ, -⟩ := existsUnique_isColouredEulerSeries K twoOnes negWord endColours_negWord
  refine ⟨χ, hχ, ?_⟩
  have e := coeff_of_unique K _ _ hχ 1 1 (-2)
  rw [show (1 : ℤ) - -2 = 3 by rfl, show -(-2 : ℤ) = 2 by rfl] at e
  rw [e fun i hi => by rw [finrank_colouredHomology_negativeLetter, if_neg hi],
    finrank_colouredHomology_negativeLetter, if_pos rfl, Int.negOnePow_one]
  simp

/-- One crossing of two strands of the same colour closes to an unknot with a kink: up to a shift it
has the homology of one strand. -/
theorem exists_shift_kink {r : ℕ} (hr : 1 ≤ r) (e : Bool)
    (h : endColours (n := 2) [(0, e)] (fun _ => r) = fun _ => r) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (colouredHomology K _ _ h i j l ≃ₗ[K]
        colouredHomology K (fun _ : Fin 1 => r) [] (endColours_nil _) (i + a) (j + b) (l + c)) := by
  have hs : Fin.snoc (α := fun _ : Fin 2 => ℕ) (fun _ : Fin 1 => r) r = fun _ => r :=
    funext fun x => by fin_cases x <;> rfl
  have := seriesRel_stabilisation (K := K) 0 [] (!e) (fun _ => r) fun _ => rfl
  rw [hs] at this
  exact exists_shift_of_seriesRel (hasCabledSeries K _ (fun _ => hr) _ _)
    (hasCabledSeries K _ (fun _ => hr) _ _) this

/-- The homology of the closure of one positive crossing of two strands of colour `r` is that of the
unknot of this colour, with the weight shifted by `r ^ 2`. -/
theorem nonempty_equiv_curl {r : ℕ} (hr : 1 ≤ r) (i j l : ℤ) :
    Nonempty (colouredHomology K _ _ (endColours_curl r true) i j l ≃ₗ[K]
      colouredHomology K (fun _ : Fin 1 => r) [] (endColours_nil _) i (j + (r * r : ℕ)) l) :=
  nonempty_colouredHomology_curl K hr i j l

/-- In colour two the top Hochschild degree of this closure starts in weight two. -/
theorem finrank_colouredHomology_curl :
    Module.finrank K (colouredHomology K (fun _ : Fin 2 => 2) [(0, true)] (endColours_curl 2 true)
        0 0 2) = 0 ∧
      Module.finrank K (colouredHomology K (fun _ : Fin 2 => 2) [(0, true)] (endColours_curl 2 true)
        0 2 2) = 1 := by
  obtain ⟨e⟩ := nonempty_equiv_curl K one_le_two 0 0 2
  obtain ⟨e'⟩ := nonempty_equiv_curl K one_le_two 0 2 2
  rw [e.finrank_eq, e'.finrank_eq]
  exact finrank_colouredHomology_colourTwo K

end Crossing

section ColoursOne

open Braid.BraidGroup

variable (K : Type) [CommRing K] [IsDomain K]

/-- With all colours one the coloured homology is the triply graded homology of Khovanov, the
homology of the Hochschild homologies of the terms of the Rouquier complex. -/
theorem nonempty_colouredHomology_one_equiv {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (h : endColours w (fun _ : Fin n => 1) = fun _ => 1) (i j l : ℤ) :
    Nonempty (colouredHomology K (fun _ : Fin n => 1) w h i j l ≃ₗ[K]
      tripleHomology (rouquierEK K n w) l
        (j - 2 * l - Multiplicative.toAdd (exponentSum n (mk n (FreeGroup.mk w)))) i) :=
  nonempty_colouredHomology_unit_equiv K w h i j l

/-- The word keeps the colours. -/
theorem endColours_letter (e : Bool) :
    endColours [((0 : Fin (2 - 1)), e)] twoOnes = twoOnes := rfl

/-- The rank for one crossing of two strands of colour one as that of a Rouquier complex. -/
theorem finrank_colouredHomology_letter (e : Bool) (i j l : ℤ) :
    Module.finrank K (colouredHomology K twoOnes [(0, e)] (endColours_letter e) i j l) =
      Module.finrank K (HHH (rouquierEH K 2 [((0 : Fin (2 - 1)), !e)]) (j - 4) (2 - l) i) := by
  let w : List (Fin (2 - 1) × Bool) := [(0, e)]
  let s := Multiplicative.toAdd (exponentSum 2 (mk 2 (FreeGroup.mk w)))
  obtain ⟨e₁⟩ := nonempty_colouredHomology_one_equiv K w (endColours_letter e) i j l
  have e₂ := HHH.equivTripleHomology (rouquierEK K 2 w) (j - 4 - s) (2 - l) i
  rw [show ((2 : ℕ) : ℤ) - (2 - l) = l by push_cast; ring,
    show j - 4 - s + 2 * (2 - l) = j - 2 * l - s by ring] at e₂
  obtain ⟨e₃⟩ := (htpyEquiv_rouquierEK_shift (k := K) w).homotopyEquivalent.nonempty_linearEquiv_HHH
    (j - 4 - s) (2 - l) i
  obtain ⟨e₄⟩ := HHH.nonempty_linearEquiv_shift (rouquierEH K 2 (flipLetters w)) (-s) 0
    (j - 4 - s) (2 - l) i (j - 4) i (by ring) (by ring)
  exact (e₁.trans ((e₂.symm.trans e₃).trans e₄)).finrank_eq

/-- For a negative crossing of two strands of colour one the homology is that of the unknot with
all three degrees raised by one.  The second term of its complex has Hochschild homology of
degree zero too, which the differential cancels. -/
theorem finrank_colouredHomology_negWord (i j l : ℤ) :
    Module.finrank K (colouredHomology K twoOnes negWord endColours_negWord i j l) =
      if i = 1 ∧ (l = 1 ∨ l = 2) ∧ 2 * l - 1 ≤ j ∧ Odd j then 1 else 0 := by
  rw [finrank_colouredHomology_letter]
  refine (Crossing.finrank_HHH_rouquierEH_crossing K _ _ _).trans (if_congr ?_ rfl rfl)
  simp only [Int.odd_iff]
  omega

/-- For a positive crossing of two strands of colour one the homology is that of the unknot with
the weight lowered by one. -/
theorem finrank_colouredHomology_posWord (i j l : ℤ) :
    Module.finrank K (colouredHomology K twoOnes [(0, true)] (endColours_letter true) i j l) =
      if i = 0 ∧ (l = 0 ∨ l = 1) ∧ 2 * l - 1 ≤ j ∧ Odd j then 1 else 0 := by
  rw [finrank_colouredHomology_letter]
  refine (Crossing.finrank_HHH_rouquierEH_inverse_crossing K _ _ _).trans (if_congr ?_ rfl rfl)
  simp only [Int.odd_iff]
  omega

end ColoursOne

section Cohomology

open CategoryTheory WebsterWilliamson QuotientStack

universe v

variable {Fq F : Type} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F] [Algebra.IsAlgebraic Fq F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
  [∀ S : QuotientStack Fq, HasExt.{v} (Sheaf (S.etaleTopology F) (ModuleCat.{0} ℤ_[ℓ]))]
  (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]

variable (Fq F ℓ) in
/-- **For all colours, the coloured homology is made of the `ℓ`-adic cohomology of quotient
stacks**, those of the closed webs of the word: there is one web for each choice of a term in the
complexes of the letters. The maps are direct images of inverse images, for the correspondences
between neighbouring webs. In weight `j` and Hochschild degree `l`, the terms are the parts of
weight `j` in the cohomological degree `j - l`, up to the shift of the term. -/
theorem exists_equiv_cohomology : ∃ c : ChernClasses.{v} Fq F ℓ,
    ∀ (n : ℕ) (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) (h : endColours w μ = μ) (i j : ℤ)
      (l : ℕ), Nonempty (colouredHomology K μ w h i j l ≃ₗ[K]
        (LevelWebs.closed : LevelWebs μ w).homology (c.pivotImage K l)
          (c.cohomologyGrading K l) j i) :=
  let ⟨c⟩ := nonempty_chernClasses Fq F ℓ
  ⟨c, fun _ _ _ h i j l ↦ LevelWebs.nonempty_colouredHomology_equiv_cohomology c K h i j l⟩

end Cohomology

section Sheaf

open WebsterWilliamson

/-- **For all colours, the coloured homology is the geometric invariant of the source**, which is
defined by a sheaf: the second page of the spectral sequence of the weight filtration, for the sheaf
of the diagram of the closure. The sheaf has such a filtration, as a shifted perverse sheaf, and the
page does not depend on it. -/
theorem exists_isPerverse_page_equiv {n : ℕ} {μ : Fin n → ℕ} (w : List (Fin (n - 1) × Bool))
    (h : endColours w μ = μ) {Fq F : Type} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F]
    [IsAlgClosure Fq F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
    {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
    (r : SquareRoot E Fq) :
    Nonempty (Adic.WeightFiltration (Adic.diagramSheaf F (colouredClosure w h) r)) ∧
      ∀ (W : Adic.WeightFiltration (Adic.diagramSheaf F (colouredClosure w h) r)) (j k l : ℤ),
        Nonempty (W.page 2 j k l ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
          colouredHomology (AlgebraicClosure ℚ_[ℓ]) μ w h (-l) (j - k) (-k)) :=
  let ⟨⟨W, hW⟩, H⟩ := FurtherNotions.WebsterWilliamson.exists_isPerverse_page_colouredClosure w h r
  ⟨⟨⟨W, hW⟩⟩, fun W ↦ H W.toPureFiltration W.isPerverse⟩

end Sheaf

end

end Soergel.Singular.HochschildSanity
