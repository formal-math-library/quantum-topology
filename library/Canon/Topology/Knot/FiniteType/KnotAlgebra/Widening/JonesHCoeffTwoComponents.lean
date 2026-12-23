import Canon.Topology.Knot.FiniteType.KnotAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Connected.Clopen


open Real LaurentPolynomial

namespace Khovanov.PlaneDiagram.KnotAlgebraWideningJones

noncomputable def twoCirclesFun : Fin 2 → ℝ → (ℝ × ℝ) × ℝ :=
  fun i t => ((Real.cos (2 * π * t) + 3 * (i : ℕ), Real.sin (2 * π * t)), 0)

theorem twoCirclesFun_hasDerivAt (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun t => (twoCirclesFun i t).1)
      (-Real.sin (2 * π * t) * (2 * π * 1), Real.cos (2 * π * t) * (2 * π * 1)) t :=
  (((hasDerivAt_id' t).const_mul (2 * π)).cos.add_const _).prodMk
    ((hasDerivAt_id' t).const_mul (2 * π)).sin

theorem twoCirclesFun_fst_mem (i : Fin 2) (t : ℝ) :
    3 * ((i : ℕ) : ℝ) - 1 ≤ (twoCirclesFun i t).1.1 ∧
      (twoCirclesFun i t).1.1 ≤ 3 * ((i : ℕ) : ℝ) + 1 := by
  simp only [twoCirclesFun]
  constructor <;> linarith [Real.neg_one_le_cos (2 * π * t), Real.cos_le_one (2 * π * t)]

noncomputable def twoCircles : PlaneDiagram :=
  { n := 2
    toFun := twoCirclesFun
    smooth := fun _ => by unfold twoCirclesFun; fun_prop
    periodic := fun _ t => by
      simp [twoCirclesFun, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
    eq := fun i j s t h => by
      have hij : i = j := by
        have hi := twoCirclesFun_fst_mem i s
        have hj := twoCirclesFun_fst_mem j t
        rw [h] at hi
        fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> linarith
      subst hij
      refine ⟨rfl, ?_⟩
      simp only [twoCirclesFun, Prod.mk.injEq, and_true, add_left_inj] at h
      have he : Complex.exp (↑(2 * π * s) * Complex.I) =
          Complex.exp (↑(2 * π * t) * Complex.I) :=
        Complex.ext (by simp only [Complex.exp_ofReal_mul_I_re]; exact h.1)
          (by simp only [Complex.exp_ofReal_mul_I_im]; exact h.2)
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
      have hre := congrArg Complex.im hm
      simp at hre
      have h2 : (2 * π) * s = (2 * π) * (t + m) := by linear_combination hre
      have h3 := mul_left_cancel₀ (by positivity) h2
      exact ⟨-m, by push_cast; linarith⟩
    deriv_ne_zero := fun i t => by
      rw [(twoCirclesFun_hasDerivAt i t).deriv]
      intro h
      simp only [Prod.mk_eq_zero, mul_one, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero,
        Real.pi_ne_zero, or_false] at h
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      rw [h.1, h.2] at this
      norm_num at this
    no_triple := fun _ _ _ _ _ _ h1 _ => Or.inl (Prod.ext h1 rfl)
    transverse := fun _ _ _ _ h hne => absurd (Prod.ext h rfl) hne
    finite := Set.finite_empty.subset (by
      rintro x ⟨i, j, s, t, h1, h2, hne⟩
      exact hne (Prod.ext (h1.trans h2.symm) rfl)) }

theorem twoCircles_crossings : twoCircles.crossings = ∅ := by
  ext x
  simp only [crossings, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  exact hne (Prod.ext (h1.trans h2.symm) rfl)

theorem twoCircles_crossingFinset : twoCircles.crossingFinset = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx => by
    have hx' : x ∈ twoCircles.crossings := (Set.Finite.mem_toFinset _).1 hx
    rw [twoCircles_crossings] at hx'
    exact hx'

theorem twoCircles_numCircles : twoCircles.numCircles ∅ = 2 := by
  have hc := twoCircles_crossings
  have hex : ∃ S, twoCircles.IsResolution ∅ S :=
    ⟨twoCircles.image, by simp, fun _ => ∅, by simp [hc], by simp [hc], by simp [hc]⟩
  have hR : Classical.epsilon (twoCircles.IsResolution ∅) = twoCircles.image := by
    obtain ⟨-, K, -, h, -⟩ := Classical.epsilon_spec hex
    simpa [hc] using h
  rw [numCircles, hR, CurveDiagram.ncomp]
  let U : Fin 2 → Set twoCircles.image := ![{p | p.1.1 < 3 / 2}, {p | 3 / 2 < p.1.1}]
  have hmem : ∀ p : twoCircles.image, ∃ i t, (twoCirclesFun i t).1 = p.1 := by
    rintro ⟨p, hp⟩
    simp only [image, Set.mem_iUnion, Set.mem_range] at hp
    exact hp
  have hne : ∀ p : twoCircles.image, p.1.1 ≠ 3 / 2 := by
    intro p
    obtain ⟨i, t, ht⟩ := hmem p
    have := twoCirclesFun_fst_mem i t
    rw [ht] at this
    fin_cases i <;> simp at this <;> intro h <;> linarith
  have hopen0 : IsOpen {p : twoCircles.image | p.1.1 < 3 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hopen1 : IsOpen {p : twoCircles.image | 3 / 2 < p.1.1} :=
    isOpen_lt continuous_const (by fun_prop)
  have hcompl : {p : twoCircles.image | p.1.1 < 3 / 2}ᶜ = {p | 3 / 2 < p.1.1} := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hne p).symm, le_of_lt⟩
  have hclopen : ∀ i, IsClopen (U i) := by
    intro i
    fin_cases i
    · exact ⟨isOpen_compl_iff.1 (hcompl ▸ hopen1), hopen0⟩
    · refine ⟨?_, hopen1⟩
      show IsClosed {p : twoCircles.image | 3 / 2 < p.1.1}
      rw [← hcompl]; exact hopen0.isClosed_compl
  have hd : Disjoint {p : twoCircles.image | p.1.1 < 3 / 2} {p | 3 / 2 < p.1.1} :=
    Set.disjoint_left.2 fun p h1 h2 => lt_asymm (show p.1.1 < 3 / 2 from h1) h2
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  have hunion : ⋃ i, U i = Set.univ := by
    refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
    rcases lt_or_gt_of_ne (hne p) with h | h
    · exact ⟨0, by simpa [U] using h⟩
    · exact ⟨1, by simpa [U] using h⟩
  have hconn : ∀ i, IsConnected (U i) := by
    intro i
    let g : ℝ → twoCircles.image := fun t =>
      ⟨(twoCirclesFun i t).1, Set.mem_iUnion.2 ⟨i, t, rfl⟩⟩
    have hg : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      unfold twoCirclesFun; fun_prop
    have hU : U i = Set.range g := by
      ext p
      constructor
      · intro hp
        obtain ⟨j, t, ht⟩ := hmem p
        have hj := twoCirclesFun_fst_mem j t
        rw [ht] at hj
        have : j = i := by
          fin_cases i <;> fin_cases j <;> simp [U] at hp hj ⊢ <;> linarith
        subst this
        exact ⟨t, Subtype.ext ht⟩
      · rintro ⟨t, rfl⟩
        have := twoCirclesFun_fst_mem i t
        fin_cases i <;> simp [U, g] at this ⊢ <;> linarith
    rw [hU]
    exact isConnected_range hg
  rw [Nat.card_congr (ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hunion
    hconn), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem twoCircles_jonesPolynomial : twoCircles.jonesPolynomial = -T 1 - T (-1) := by
  rw [jonesPolynomial, numPos, numNeg, twoCircles_crossingFinset]
  simp [twoCircles_numCircles, T_zero]

theorem jonesHCoeff_twoCircles_and_not_a_knot :
    twoCircles.jonesHCoeff 0 = -2 ∧ twoCircles.jonesHCoeff 2 = -1 / 4 ∧
      twoCircles.n = 2 ∧ twoCircles.n ≠ 1 := by
  refine ⟨?_, ?_, rfl, by decide⟩ <;>
  · simp only [jonesHCoeff, twoCircles_jonesPolynomial, map_sub, map_neg,
      LaurentPolynomial.expSubstitution, LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
      MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num [Nat.factorial]

end Khovanov.PlaneDiagram.KnotAlgebraWideningJones
