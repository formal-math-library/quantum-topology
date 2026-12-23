import Canon.Topology.Knot.Polynomial.Jones.UnknotDetection

open LaurentPolynomial Real

noncomputable section

namespace Khovanov

namespace PlaneDiagram

namespace UnknotDetectionSanity

/-- The round unit circle in the plane `z = 0`. -/
def circleFun : Fin 1 → ℝ → (ℝ × ℝ) × ℝ :=
  fun _ t => ((Real.cos (2 * π * t), Real.sin (2 * π * t)), 0)

/-- Two round unit circles in the plane `z = 0`, centred at `(0, 0)` and `(3, 0)`. -/
def unlinkFun : Fin 2 → ℝ → (ℝ × ℝ) × ℝ :=
  fun i t => ((Real.cos (2 * π * t) + 3 * (i : ℕ), Real.sin (2 * π * t)), 0)

theorem cos_sin_eq_iff {s t : ℝ} (h : Real.cos (2 * π * s) = Real.cos (2 * π * t) ∧
    Real.sin (2 * π * s) = Real.sin (2 * π * t)) : ∃ k : ℤ, t = s + k := by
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

theorem circle_hasDerivAt (c : ℝ) (t : ℝ) :
    HasDerivAt (fun t => (Real.cos (2 * π * t) + c, Real.sin (2 * π * t)))
      (-Real.sin (2 * π * t) * (2 * π * 1), Real.cos (2 * π * t) * (2 * π * 1)) t :=
  (((hasDerivAt_id' t).const_mul (2 * π)).cos.add_const _).prodMk
    ((hasDerivAt_id' t).const_mul (2 * π)).sin

theorem circle_deriv_ne_zero (c : ℝ) (t : ℝ) :
    deriv (fun t => (Real.cos (2 * π * t) + c, Real.sin (2 * π * t))) t ≠ 0 := by
  rw [(circle_hasDerivAt c t).deriv]
  intro h
  simp only [Prod.mk_eq_zero, mul_one, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero,
    Real.pi_ne_zero, or_false] at h
  have := Real.sin_sq_add_cos_sq (2 * π * t)
  rw [h.1, h.2] at this
  norm_num at this

/-- The first coordinate of a point of circle `i` lies in `[3i - 1, 3i + 1]`. -/
theorem unlinkFun_fst_mem (i : Fin 2) (t : ℝ) :
    3 * ((i : ℕ) : ℝ) - 1 ≤ (unlinkFun i t).1.1 ∧ (unlinkFun i t).1.1 ≤ 3 * ((i : ℕ) : ℝ) + 1 := by
  simp only [unlinkFun]
  constructor <;> linarith [Real.neg_one_le_cos (2 * π * t), Real.cos_le_one (2 * π * t)]

/-- The crossingless diagram of the unknot: the round unit circle. -/
def circleDiagram : PlaneDiagram :=
  { n := 1
    toFun := circleFun
    smooth := fun _ => by unfold circleFun; fun_prop
    periodic := fun _ t => by
      simp [circleFun, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
    eq := fun i j s t h => by
      refine ⟨Subsingleton.elim i j, cos_sin_eq_iff ?_⟩
      simp only [circleFun, Prod.mk.injEq, and_true] at h
      exact h
    deriv_ne_zero := fun i t => by
      simpa [circleFun] using circle_deriv_ne_zero 0 t
    no_triple := fun _ _ _ _ _ _ h1 _ => Or.inl (Prod.ext h1 rfl)
    transverse := fun _ _ _ _ h hne => absurd (Prod.ext h rfl) hne
    finite := Set.finite_empty.subset (by
      rintro x ⟨i, j, s, t, h1, h2, hne⟩
      exact hne (Prod.ext (h1.trans h2.symm) rfl)) }

/-- The crossingless diagram of the two-component unlink: two disjoint round circles. -/
def unlinkDiagram : PlaneDiagram :=
  { n := 2
    toFun := unlinkFun
    smooth := fun _ => by unfold unlinkFun; fun_prop
    periodic := fun _ t => by
      simp [unlinkFun, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
    eq := fun i j s t h => by
      have hij : i = j := by
        have hi := unlinkFun_fst_mem i s
        have hj := unlinkFun_fst_mem j t
        rw [h] at hi
        fin_cases i <;> fin_cases j <;> simp at hi hj ⊢ <;> linarith
      subst hij
      refine ⟨rfl, cos_sin_eq_iff ?_⟩
      simp only [unlinkFun, Prod.mk.injEq, and_true, add_left_inj] at h
      exact h
    deriv_ne_zero := fun i t => circle_deriv_ne_zero _ t
    no_triple := fun _ _ _ _ _ _ h1 _ => Or.inl (Prod.ext h1 rfl)
    transverse := fun _ _ _ _ h hne => absurd (Prod.ext h rfl) hne
    finite := Set.finite_empty.subset (by
      rintro x ⟨i, j, s, t, h1, h2, hne⟩
      exact hne (Prod.ext (h1.trans h2.symm) rfl)) }

/-- The empty diagram (no components). -/
def emptyDiagram : PlaneDiagram :=
  { n := 0
    toFun := fun i => i.elim0
    smooth := fun i => i.elim0
    periodic := fun i => i.elim0
    eq := fun i => i.elim0
    deriv_ne_zero := fun i => i.elim0
    no_triple := fun i => i.elim0
    transverse := fun i => i.elim0
    finite := Set.finite_empty.subset (by
      rintro x ⟨k, _⟩
      exact k.elim0) }

/-- The tilt `(x, y, z) ↦ (x, y, z + x - 3/2)` of `ℝ³`. -/
def tilt : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) where
  toFun p := (p.1, p.2 + p.1.1 - 3 / 2)
  invFun p := (p.1, p.2 - p.1.1 + 3 / 2)
  left_inv := fun ⟨⟨x, _⟩, z⟩ => Prod.ext rfl (show z + x - 3 / 2 - x + 3 / 2 = z by ring)
  right_inv := fun ⟨⟨x, _⟩, z⟩ => Prod.ext rfl (show z - x + 3 / 2 + x - 3 / 2 = z by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem circleDiagram_crossings : circleDiagram.crossings = ∅ := by
  ext x
  simp only [crossings, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, j, s, t, h1, h2, hne⟩
  exact hne (Prod.ext (h1.trans h2.symm) rfl)

theorem circleDiagram_isTrivialKnot : circleDiagram.IsTrivialKnot :=
  ⟨rfl, circleDiagram_crossings⟩

theorem emptyDiagram_crossingFinset : emptyDiagram.crossingFinset = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx => by
    obtain ⟨i, -⟩ := (Set.Finite.mem_toFinset _).1 hx
    exact i.elim0

theorem emptyDiagram_numCircles : emptyDiagram.numCircles ∅ = 0 := by
  have hX : emptyDiagram.crossings = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  have hI : emptyDiagram.image = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hx => by
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
      exact i.elim0
  have hE : emptyDiagram.IsResolution ∅ ∅ :=
    ⟨by simp, fun _ => ∅, by rw [hX]; exact Set.pairwiseDisjoint_empty, by simp [hI],
      by simp [hX]⟩
  have hR : ∀ C, emptyDiagram.IsResolution ∅ C → C = ∅ := by
    rintro C ⟨-, K, -, hC, -⟩
    simpa [hX, hI] using hC
  rw [numCircles, hR _ (Classical.epsilon_spec ⟨∅, hE⟩), CurveDiagram.ncomp]
  have hc (q : ConnectedComponents (∅ : Set (ℝ × ℝ))) : False := by
    obtain ⟨p, -⟩ := ConnectedComponents.surjective_coe q
    exact p.2
  have := IsEmpty.mk hc
  exact Nat.card_of_isEmpty

/-- `V(∅) = 1`, the decided empty-link convention of `jonesPolynomial`. -/
theorem jonesPolynomial_emptyDiagram : emptyDiagram.jonesPolynomial = 1 := by
  rw [jonesPolynomial, numPos, numNeg, emptyDiagram_crossingFinset]
  simp [emptyDiagram_numCircles, T_zero]

theorem isotopicIn_n_eq {K : Set (ℝ × ℝ)} {D D' : PlaneDiagram}
    (h : D.IsotopicIn K D') : D.n = D'.n := by
  obtain ⟨-, -, -, -, e, -⟩ := h
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr e).trans (Fintype.card_fin _))

theorem isotopic_n_eq {D D' : PlaneDiagram} (h : D.Isotopic D') :
    D.n = D'.n := by
  obtain ⟨-, -, -, -, e, -⟩ := h
  calc D.n = Fintype.card (Fin D.n) := (Fintype.card_fin _).symm
    _ = Fintype.card (Fin D'.n) := Fintype.card_congr e
    _ = D'.n := Fintype.card_fin _

theorem reidemeisterMove_n_eq {D D' : PlaneDiagram} (h : D.ReidemeisterMove D') : D.n = D'.n := by
  obtain ⟨K, h | h | h | h | h | h | h⟩ := h
  · exact isotopicIn_n_eq h.2.1
  · exact (isotopicIn_n_eq h.2.1).symm
  · exact isotopicIn_n_eq h.2.1
  · exact (isotopicIn_n_eq h.2.1).symm
  · exact isotopicIn_n_eq h.2.1
  · exact (isotopicIn_n_eq h.2.1).symm
  · rcases h.2.1 with h' | h'
    · exact isotopicIn_n_eq h'
    · exact (isotopicIn_n_eq h').symm

end UnknotDetectionSanity

open UnknotDetectionSanity

/-- `SameLink` is the equivalence relation generated by planar isotopy and Reidemeister moves. -/
theorem sameLink_iff_eqvGen (D D' : PlaneDiagram) : D.SameLink D' ↔
    Relation.EqvGen (fun a b : PlaneDiagram => a.Isotopic b ∨ a.ReidemeisterMove b) D D' :=
  Iff.rfl

/-- A single Reidemeister move does not change the link type. -/
theorem sameLink_of_reidemeisterMove {D D' : PlaneDiagram} (h : D.ReidemeisterMove D') :
    D.SameLink D' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- The number of components is an invariant of the link type. -/
theorem SameLink.n_eq {D D' : PlaneDiagram} (h : D.SameLink D') : D.n = D'.n := by
  unfold SameLink at h
  induction h with
  | rel a b hab => exact hab.elim isotopic_n_eq reidemeisterMove_n_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The two-component unlink and the round circle present different links. -/
theorem not_sameLink_unlinkDiagram_circleDiagram : ¬ unlinkDiagram.SameLink circleDiagram :=
  fun h => absurd h.n_eq (show (2 : ℕ) ≠ 1 by decide)

/-- ORACLE: the round circle is an unknot diagram. -/
theorem isUnknotDiagram_circleDiagram : circleDiagram.IsUnknotDiagram :=
  ⟨circleDiagram, circleDiagram_isTrivialKnot, Relation.EqvGen.refl _⟩

/-- The two-component unlink, crossingless, is not an unknot diagram. -/
theorem not_isUnknotDiagram_unlinkDiagram : ¬ unlinkDiagram.IsUnknotDiagram := by
  rintro ⟨D₀, ⟨hn, -⟩, h⟩
  have := h.n_eq
  rw [hn] at this
  exact absurd this (show (2 : ℕ) ≠ 1 by decide)

/-- Being an unknot diagram depends only on the link type. -/
theorem IsUnknotDiagram.of_sameLink {D D' : PlaneDiagram} (h : D.SameLink D')
    (hD' : D'.IsUnknotDiagram) : D.IsUnknotDiagram := by
  obtain ⟨D₀, h₀, h'⟩ := hD'
  exact ⟨D₀, h₀, Relation.EqvGen.trans _ _ _ h h'⟩

/-- ORACLE: two round circles side by side in the plane `z = 0` are split, by the tilt
`(x, y, z) ↦ (x, y, z + x - 3/2)`, which puts the first below and the second above `z = 0`. -/
theorem isSplit_unlinkDiagram : unlinkDiagram.IsSplit := by
  show ∃ (S : Set (Fin 2)) (h : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)), S.Nonempty ∧ Sᶜ.Nonempty ∧
    (∀ i ∈ S, ∀ t, (h (unlinkFun i t)).2 < 0) ∧ (∀ i ∉ S, ∀ t, 0 < (h (unlinkFun i t)).2)
  refine ⟨{0}, tilt, Set.singleton_nonempty 0, ⟨1, by simp⟩, ?_, ?_⟩
  · intro i hi t
    rw [Set.mem_singleton_iff] at hi
    subst hi
    have h2 : (unlinkFun 0 t).2 = 0 := rfl
    have := unlinkFun_fst_mem 0 t
    show (unlinkFun 0 t).2 + (unlinkFun 0 t).1.1 - 3 / 2 < 0
    norm_num at this
    linarith
  · intro i hi t
    have hi1 : i = 1 := by
      fin_cases i
      · simp at hi
      · rfl
    subst hi1
    have h2 : (unlinkFun 1 t).2 = 0 := rfl
    have := unlinkFun_fst_mem 1 t
    show 0 < (unlinkFun 1 t).2 + (unlinkFun 1 t).1.1 - 3 / 2
    norm_num at this
    linarith

/-- DEGENERATE: a diagram with at most one component (a knot, or the empty diagram) is never
split. -/
theorem not_isSplit_of_n_le_one {D : PlaneDiagram} (hn : D.n ≤ 1) : ¬ D.IsSplit := by
  rintro ⟨S, -, ⟨i, hi⟩, ⟨j, hj⟩, -, -⟩
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  exact hj (hij ▸ hi)

end PlaneDiagram

open PlaneDiagram.UnknotDetectionSanity

end Khovanov
