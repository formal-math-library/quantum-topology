import Canon.RepresentationTheory.Categorification.KLR.Diagram
import Canon.KLR.ParameterPolynomials
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FinCases

noncomputable section

open CategoryTheory

namespace KLR.Sanity

variable {I : Type*} {C : Matrix I I ℤ}
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : C.RootDatum X Y) (S : D.SymmetrizedForm) {k : Type*} [CommRing k]

/-- Every elementary diagram has the same weight shift `∑ α` along its bottom and its top.
Checks: qt-def-khovanov-lauda-diagram-undecorated-strand-diagram. -/
theorem wordWeight_generator_top (g : Generator I) :
    D.wordWeight g.top = D.wordWeight g.bottom := by
  cases g <;> simp [Generator.top, Generator.bottom, Matrix.RootDatum.wordWeight,
    Matrix.RootDatum.signedRoot, add_comm]

/-- Every blank KL diagram has the same weight shift `∑ α` along its bottom and its top.
Checks: qt-def-khovanov-lauda-diagram-undecorated-strand-diagram. -/
theorem wordWeight_eq_of_blankDiagram {w w' : Word I} (p : BlankDiagram w w') :
    D.wordWeight w = D.wordWeight w' := by
  induction p with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨l, g, r, hb, ht⟩ := s
    subst hb ht
    rw [ih]
    have hg := wordWeight_generator_top D g
    simp only [Matrix.RootDatum.wordWeight, List.map_append, List.sum_append] at hg ⊢
    rw [hg]

/-- Degenerate case: strand ends are created in pairs, so there is no slice `∅ → (i)`.
Checks: qt-def-khovanov-lauda-diagram-undecorated-strand-diagram. -/
theorem isEmpty_slice_nil_single (i : I) : IsEmpty (Slice ([] : Word I) [(i, 1)]) :=
  ⟨fun ⟨_, g, _, hb, ht⟩ => by cases g <;> simp_all [Generator.bottom, Generator.top]⟩

/-- The two ends of a cup have opposite orientations, so no slice starts two upward strands of a
colour from the empty line, while one starts an upward and a downward strand. -/
theorem slice_nil_pair :
    IsEmpty (Slice ([] : Word Unit) [((), 1), ((), 1)]) ∧
      Nonempty (Slice ([] : Word Unit) [((), 1), ((), -1)]) := by
  refine ⟨⟨fun ⟨l, g, r, hb, ht⟩ => ?_⟩, ⟨⟨[], .cup () 1, [], rfl, rfl⟩⟩⟩
  cases g <;> simp_all [Generator.bottom, Generator.top]
  obtain ⟨rfl, h⟩ := ht
  exact absurd h (by decide)

/-- The KL pair `((i), L)`, i.e. `E_i`, has far-right weight `R = L + α_i`.
Checks: qt-def-khovanov-lauda-diagram-with-weight-labeling. -/
theorem klPair_R_E (i : I) (L : X) :
    KLPair.R D ⟨[(i, 1)], L⟩ = L + D.simpleRoot i := by
  simp [KLPair.R, Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot]

/-- The identification of KL diagrams: a crossing and a dot to its right may be performed in
either order.
Checks: qt-def-khovanov-lauda-diagram-with-weight-labeling. -/
theorem crossing_dot_interchange (i j l : I) :
    tensorHom (Generator.crossing (i, -1) (j, -1)).hom (𝟙 (DiagramCategory.mk (Generator.dot (l, -1)).bottom)) ≫
      tensorHom (𝟙 (DiagramCategory.mk (Generator.crossing (i, -1) (j, -1)).top)) (Generator.dot (l, -1)).hom =
    tensorHom (𝟙 (DiagramCategory.mk (Generator.crossing (i, -1) (j, -1)).bottom)) (Generator.dot (l, -1)).hom ≫
      tensorHom (Generator.crossing (i, -1) (j, -1)).hom (𝟙 (DiagramCategory.mk (Generator.dot (l, -1)).top)) := by
  simp [tensorHom, whisker, Generator.hom, Slice.hom, Slice.whisker]
  exact CategoryTheory.Quotient.sound _ (Isotopy.exchange [] [] [] (.crossing (i, -1) (j, -1)) (.dot (l, -1)) _ _ _ _
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)

/-- Horizontal composition of KL pairs is reverse concatenation: `E_i ∘ F_j = (-j, i)`.
Checks: qt-def-composition-of-2-morphisms-in-the-khovanov-lauda-diagrammati. -/
theorem klPair_hcomp_E_F (i j : I) (L : X) :
    KLPair.hcomp D ⟨[(i, 1)], KLPair.R D ⟨[(j, -1)], L⟩⟩ ⟨[(j, -1)], L⟩ =
      some ⟨[(j, -1), (i, 1)], L⟩ := by
  simp [KLPair.hcomp]

omit [AddCommGroup X] in
/-- Vertical composition of diagrams with different far-left weights is the formal `0`.
Checks: qt-def-composition-of-2-morphisms-in-the-khovanov-lauda-diagrammati. -/
theorem diagram_vcomp_of_ne (w : Word I) (L L' : X) (h : L ≠ L') :
    Diagram.vcomp (⟨L, w, w, 𝟙 _⟩ : Diagram I X) ⟨L', w, w, 𝟙 _⟩ = none := by
  simp [Diagram.vcomp, h]

/-- The leading term `u^{-c_ij}` has degree `-2⟨α_i, α_j⟩`: `2 d_i (-c_ij) = -2⟨α_i, α_j⟩`.
Checks: qt-con-klr-algebra-parameter-polynomials-q-ij. -/
theorem qParameters_leading_degree [Nontrivial k] (P : QParameters S k) {i j : I} (hij : i ≠ j) :
    S.form (D.simpleRoot i) (D.simpleRoot i) * ((-C i j).toNat : ℚ) =
      -2 * S.form (D.simpleRoot i) (D.simpleRoot j) := by
  have h := P.isHomogeneous i j _
    (MvPolynomial.mem_support_iff.mpr (P.isUnit_leading i j hij).ne_zero)
  simpa using h

/-- The convention `t_ii = 1`.
Checks: qt-con-klr-algebra-parameter-polynomials-q-ij. -/
theorem qParameters_t_self (P : QParameters S k) (i : I) : P.t i i = 1 := by
  simp [QParameters.t]

/-- The only monomial of `Q_ij` without `v` is `u^{-c_ij}`: a monomial `u^a` of degree
`-2⟨α_i, α_j⟩ = -2 d_i c_ij` has `a = -c_ij`, since `u` has degree `2 d_i > 0`. -/
theorem qParameters_eq_single_of_apply_one_eq_zero (P : QParameters S k) (i j : I)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (P.Q i j).support) (h1 : m 1 = 0) :
    m = Finsupp.single 0 (-C i j).toNat := by
  have hpos : (0 : ℚ) < S.form (D.simpleRoot i) (D.simpleRoot i) :=
    lt_of_lt_of_le two_pos (S.two_le i)
  have hform : S.form (D.simpleRoot i) (D.simpleRoot j) =
      S.form (D.simpleRoot i) (D.simpleRoot i) / 2 * C i j := by
    rw [S.form_simpleRoot, D.pairing_simpleCoroot_simpleRoot]
  have h := P.isHomogeneous i j m hm
  rw [h1, hform] at h
  have h0 : ((m 0 : ℤ) : ℚ) = ((-C i j : ℤ) : ℚ) := by
    push_cast
    have : S.form (D.simpleRoot i) (D.simpleRoot i) * ((m 0 : ℚ) + C i j) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hpos.ne'
    · linarith
  have h0' : (m 0 : ℤ) = -C i j := by exact_mod_cast h0
  ext x
  fin_cases x
  · simp [← h0']
  · simp [h1]

/-- For `i ≠ j` the scalar `t_ij = Q_ij(1, 0)` is the coefficient of `u^{-c_ij}` in `Q_ij`.
Checks: qt-con-klr-algebra-parameter-polynomials-q-ij. -/
theorem qParameters_t_eq_coeff (P : QParameters S k) {i j : I} (hij : i ≠ j) :
    P.t i j = (P.Q i j).coeff (Finsupp.single 0 (-C i j).toNat) := by
  rw [QParameters.t, if_neg hij, MvPolynomial.eval_eq']
  rw [Finset.sum_eq_single (Finsupp.single 0 (-C i j).toNat)]
  · simp [Fin.prod_univ_two]
  · intro b hb hne
    have hb1 : b 1 ≠ 0 := fun h1 =>
      hne (qParameters_eq_single_of_apply_one_eq_zero D S P i j hb h1)
    simp [Fin.prod_univ_two, hb1]
  · intro h
    simp [MvPolynomial.notMem_support_iff.mp h]

/-- For `i ≠ j` the scalar `t_ij` is a unit of `k`.
Checks: qt-con-klr-algebra-parameter-polynomials-q-ij. -/
theorem qParameters_isUnit_t (P : QParameters S k) {i j : I} (hij : i ≠ j) :
    IsUnit (P.t i j) := by
  rw [qParameters_t_eq_coeff D S P hij]
  exact P.isUnit_leading i j hij

/-- The other end of the expansion `Q_ij = t_ij u^{-c_ij} + ⋯ + t_ji v^{-c_ji}`: for `i ≠ j` the
coefficient of `v^{-c_ji}` in `Q_ij` is `t_ji`.
Checks: qt-con-klr-algebra-parameter-polynomials-q-ij. -/
theorem qParameters_coeff_single_one (P : QParameters S k) {i j : I} (hij : i ≠ j) :
    (P.Q i j).coeff (Finsupp.single 1 (-C j i).toNat) = P.t j i := by
  rw [P.Q_swap i j, qParameters_t_eq_coeff D S P (Ne.symm hij)]
  have h := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
    (P.Q j i) (Finsupp.single 0 (-C j i).toNat)
  rwa [Finsupp.mapDomain_single, Equiv.swap_apply_left] at h

/-- For `i ≠ j` with `c_ij = 0` the polynomial `Q_ij` is the constant `t_ij`: it is homogeneous
of degree `0` for positive degrees of `u` and `v`.
Checks: qt-con-klr-algebra-parameter-polynomials-q-ij. -/
theorem qParameters_Q_eq_C_t (P : QParameters S k) {i j : I} (hij : i ≠ j) (hc : C i j = 0) :
    P.Q i j = MvPolynomial.C (P.t i j) := by
  have hposi : (0 : ℚ) < S.form (D.simpleRoot i) (D.simpleRoot i) :=
    lt_of_lt_of_le two_pos (S.two_le i)
  have hposj : (0 : ℚ) < S.form (D.simpleRoot j) (D.simpleRoot j) :=
    lt_of_lt_of_le two_pos (S.two_le j)
  have hform : S.form (D.simpleRoot i) (D.simpleRoot j) = 0 := by
    rw [S.form_simpleRoot, D.pairing_simpleCoroot_simpleRoot, hc]; simp
  have hsupp : ∀ m ∈ (P.Q i j).support, m = 0 := by
    intro m hm
    have h := P.isHomogeneous i j m hm
    rw [hform, mul_zero] at h
    have h0 : (0 : ℚ) ≤ S.form (D.simpleRoot i) (D.simpleRoot i) * (m 0 : ℚ) := by positivity
    have h1 : (0 : ℚ) ≤ S.form (D.simpleRoot j) (D.simpleRoot j) * (m 1 : ℚ) := by positivity
    have h0' : (m 0 : ℚ) = 0 := by
      rcases mul_eq_zero.mp (le_antisymm (by linarith) h0) with h' | h'
      · exact absurd h' hposi.ne'
      · exact h'
    have h1' : (m 1 : ℚ) = 0 := by
      rcases mul_eq_zero.mp (le_antisymm (by linarith) h1) with h' | h'
      · exact absurd h' hposj.ne'
      · exact h'
    ext x
    fin_cases x
    · simpa using h0'
    · simpa using h1'
  rw [qParameters_t_eq_coeff D S P hij, hc]
  ext m
  rw [MvPolynomial.coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg (Ne.symm hm)]
    by_contra hne
    exact hm (hsupp m (MvPolynomial.mem_support_iff.mpr hne))

open scoped Classical in
/-- Khovanov–Lauda's choice of parameters: `Q_ij = u^{-c_ij} + v^{-c_ji}` for `i ≠ j` with
`c_ij ≠ 0`, `Q_ij = 1` for `i ≠ j` with `c_ij = 0`, and `Q_ii = 0`. -/
def khovanovLaudaQ (k : Type*) [CommRing k] (i j : I) : MvPolynomial (Fin 2) k :=
  if i = j then 0 else if C i j = 0 then 1 else
    MvPolynomial.X 0 ^ (-C i j).toNat + MvPolynomial.X 1 ^ (-C j i).toNat

/-- The parameters of a root datum with a symmetrized form are parameter polynomials, in the
sense of `KLR.IsParameterPolynomials`, for every Cartan datum with the same Cartan matrix whose
symmetrizers are the half lengths `(α_i, α_i) / 2` of the simple roots. -/
theorem isParameterPolynomials_of_qParameters (P : QParameters S k)
    (C' : QuantumGroup.CartanDatum I) (hC : C'.cartan = C)
    (hd : ∀ i, S.form (D.simpleRoot i) (D.simpleRoot i) = 2 * (C'.d i : ℚ)) :
    KLR.IsParameterPolynomials C' P.Q where
  diag := P.Q_self
  symm i j := P.Q_swap j i
  isUnit_coeff i j hij := by
    rw [hC]
    exact P.isUnit_leading i j hij
  isWeightedHomogeneous i j _ := by
    intro m hm
    have h := P.isHomogeneous i j m (MvPolynomial.mem_support_iff.2 hm)
    rw [S.form_simpleRoot i (D.simpleRoot j), D.pairing_simpleCoroot_simpleRoot, hd i, hd j] at h
    have h' : (2 * (C'.d i : ℤ) * (m 0 : ℤ) + 2 * (C'.d j : ℤ) * (m 1 : ℤ) : ℤ) =
        -(2 * (C'.d i : ℤ) * C i j) := by
      have : ((2 * (C'.d i : ℤ) * (m 0 : ℤ) + 2 * (C'.d j : ℤ) * (m 1 : ℤ) : ℤ) : ℚ) =
          ((-(2 * (C'.d i : ℤ) * C i j) : ℤ) : ℚ) := by
        push_cast
        linear_combination h
      exact_mod_cast this
    rw [hC, ← h', Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul]
    ring

/-- Non-vacuity: Khovanov–Lauda's choice (with `Q_ij = 1` when `c_ij = 0`) is a `QParameters`.
Checks: qt-con-klr-algebra-parameter-polynomials-q-ij. -/
theorem exists_qParameters_khovanovLaudaQ :
    ∃ P : QParameters S k, P.Q = khovanovLaudaQ (C := C) k := by
  classical
  have hC := D.isGeneralizedCartan
  have hform : ∀ a b : I, S.form (D.simpleRoot a) (D.simpleRoot b) =
      S.form (D.simpleRoot a) (D.simpleRoot a) / 2 * C a b := fun a b => by
    rw [S.form_simpleRoot, D.pairing_simpleCoroot_simpleRoot]
  refine ⟨⟨khovanovLaudaQ k, fun i => by simp [khovanovLaudaQ], fun i j => ?_,
    fun i j m hm => ?_, fun i j hij => ?_⟩, rfl⟩
  · by_cases hij : i = j
    · subst hij; simp [khovanovLaudaQ]
    by_cases hc : C i j = 0
    · have hc' : C j i = 0 := (hC.eq_zero_iff i j).mp hc
      simp [khovanovLaudaQ, hij, Ne.symm hij, hc, hc']
    · have hc' : C j i ≠ 0 := fun h => hc ((hC.eq_zero_iff i j).mpr h)
      simp only [khovanovLaudaQ, hij, Ne.symm hij, hc, hc', if_false, map_add, map_pow,
        MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact add_comm _ _
  · by_cases hij : i = j
    · simp [khovanovLaudaQ, hij] at hm
    have hji := S.symm (D.simpleRoot i) (D.simpleRoot j)
    by_cases hc : C i j = 0
    · have hm0 : m = 0 := by
        by_contra h
        simp [khovanovLaudaQ, hij, hc, MvPolynomial.coeff_one, Ne.symm h] at hm
      subst hm0
      rw [hform i j, hc]
      simp
    · have hc' : C j i ≠ 0 := fun h => hc ((hC.eq_zero_iff i j).mpr h)
      have hle := hC.nonpos i j hij
      have hle' := hC.nonpos j i (Ne.symm hij)
      rw [MvPolynomial.mem_support_iff] at hm
      simp only [khovanovLaudaQ, hij, hc, if_false, MvPolynomial.coeff_add,
        MvPolynomial.coeff_X_pow] at hm
      by_cases h0 : Finsupp.single 0 (-C i j).toNat = m
      · subst h0
        simp only [Finsupp.single_eq_same, Finsupp.single_apply, zero_ne_one,
          if_false, Nat.cast_zero, mul_zero, add_zero, hform i j]
        have : ((-C i j).toNat : ℚ) = -C i j := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
        rw [this]; ring
      · have h1 : Finsupp.single 1 (-C j i).toNat = m := by
          by_contra h1; simp [h0, h1] at hm
        subst h1
        simp only [Finsupp.single_eq_same, Finsupp.single_apply, one_ne_zero, if_false,
          Nat.cast_zero, mul_zero, zero_add]
        rw [hji, hform j i]
        have : ((-C j i).toNat : ℚ) = -C j i := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
        rw [this]; ring
  · by_cases hc : C i j = 0
    · simp [khovanovLaudaQ, hij, hc]
    · have hc' : C j i ≠ 0 := fun h => hc ((hC.eq_zero_iff i j).mpr h)
      have hle' := hC.nonpos j i (Ne.symm hij)
      have hne : Finsupp.single (1 : Fin 2) (-C j i).toNat ≠ Finsupp.single 0 (-C i j).toNat := by
        intro h
        have := congrArg (fun f => f 1) h
        simp only [Finsupp.single_eq_same, Finsupp.single_apply, zero_ne_one, if_false] at this
        omega
      simp [khovanovLaudaQ, hij, hc, MvPolynomial.coeff_X_pow, hne]

/-- The degree of an elementary diagram with left-hand weight `μ` is given by the table.
Checks: qt-def-grading-on-the-klr-2-category-quiver-hecke-algebra. -/
theorem degree_generator_hom (μ : X) (g : Generator I) : degree S μ g.hom = g.degree S μ := by
  change Multiplicative.toAdd (Multiplicative.ofAdd (g.degree S (μ + D.wordWeight [])) * 1) = _
  simp [Matrix.RootDatum.wordWeight]

include D S in
/-- Two dots and one dot on the same strand are different KL diagrams: their degrees differ.
Checks: qt-def-khovanov-lauda-diagram-with-weight-labeling. -/
theorem dot_comp_dot_ne_dot (i : I) :
    (Generator.dot (i, -1)).hom ≫ (Generator.dot (i, -1)).hom ≠ (Generator.dot (i, -1)).hom := by
  intro h
  have hc : degree S (0 : X) ((Generator.dot (i, -1)).hom ≫ (Generator.dot (i, -1)).hom) =
      2 * S.form (D.simpleRoot i) (D.simpleRoot i) := by
    change Multiplicative.toAdd (Multiplicative.ofAdd ((Generator.dot (i, -1)).degree S
        (0 + D.wordWeight [])) * (Multiplicative.ofAdd ((Generator.dot (i, -1)).degree S
        (0 + D.wordWeight [])) * 1)) = _
    simp only [Generator.degree, mul_one, toAdd_mul, toAdd_ofAdd]
    ring
  rw [h, degree_generator_hom] at hc
  have := S.two_le i
  simp only [Generator.degree] at hc
  linarith

/-- A crossing of oppositely oriented strands is forced to have degree `0`: it is a crossing of
equally oriented strands turned by a cup and a cap, and the degrees of these three pieces, at
their weights, add up to `0` for both orientations and all labels. -/
theorem degree_crossing_mixed_eq_composite (μ : X) (i j : I) (a : ℤˣ) :
    (Generator.crossing (i, -a) (j, a)).degree S μ =
      (Generator.cup i a).degree S (μ + D.wordWeight [(i, -a), (j, a)]) +
        (Generator.crossing (j, a) (i, a)).degree S (μ + D.wordWeight [(i, -a)]) +
          (Generator.cap i (-a)).degree S μ := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    simp [Generator.degree, Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot] <;> ring

/-- A crossing of two `i`-strands and a dot have opposite degrees (the nil-Hecke relation is
homogeneous).
Checks: qt-def-grading-on-the-klr-2-category-quiver-hecke-algebra. -/
theorem degree_crossing_self_add_dot (μ : X) (i : I) :
    (Generator.crossing (i, -1) (i, -1)).degree S μ + (Generator.dot (i, -1)).degree S μ = 0 := by
  simp [Generator.degree]

/-- Test (Webster (2.3a)): the undotted bubble with outer weight `μ` and inner weight
`μ + s α_i` has degree `⟨α_i, α_i⟩ + 2 s ⟨μ, α_i⟩`, so the degree-`0` bubbles carry `-s μ^i - 1`
dots.
Checks: qt-def-grading-on-the-klr-2-category-quiver-hecke-algebra. -/
theorem degree_bubble (μ : X) (i : I) (s : ℤˣ) :
    degree S μ ((⟨[], .cup i s, [], rfl, rfl⟩ : Slice ([] : Word I) [(i, s), (i, -s)]).hom ≫
      (⟨[], .cap i s, [], rfl, rfl⟩ : Slice [(i, s), (i, -s)] ([] : Word I)).hom) =
      S.form (D.simpleRoot i) (D.simpleRoot i) + 2 * ((s : ℤ) : ℚ) * S.form μ (D.simpleRoot i) := by
  change Multiplicative.toAdd (Multiplicative.ofAdd ((Generator.cap i s).degree S
      (μ + D.wordWeight [])) * (Multiplicative.ofAdd ((Generator.cup i s).degree S
      (μ + D.wordWeight [])) * 1)) = _
  have hs : ((s : ℤ) : ℚ) * ((s : ℤ) : ℚ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  simp only [Generator.degree, Matrix.RootDatum.wordWeight, List.map_nil, List.sum_nil, add_zero,
    mul_one, toAdd_mul, toAdd_ofAdd, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
    zsmul_eq_mul]
  linear_combination (2 * S.form (D.simpleRoot i) (D.simpleRoot i)) * hs

/-- The dot has degree `⟨α_i, α_i⟩ = 2 d_i`.
Checks: qt-con-dot-2-morphism-in-the-klr-2-category. -/
theorem dot_mem_gradedPiece (i : I) (μ : X) :
    dot D k i μ ∈ TwoMorphism.gradedPiece S (OneMorphism.F i μ) (OneMorphism.F i μ)
      (S.form (D.simpleRoot i) (D.simpleRoot i)) :=
  Finsupp.single_mem_supported (M := k) (R := k) (1 : k) (degree_generator_hom D S μ (.dot (i, -1)))

/-- The dot is not the zero 2-morphism.
Checks: qt-con-dot-2-morphism-in-the-klr-2-category. -/
theorem dot_ne_zero [Nontrivial k] (i : I) (μ : X) : dot D k i μ ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

/-- The crossing has degree `-⟨α_i, α_j⟩` (also for `i = j`).
Checks: qt-con-crossing-2-morphism-in-the-klr-2-category. -/
theorem crossing_mem_gradedPiece (i j : I) (μ : X) :
    crossing D k i j μ ∈ TwoMorphism.gradedPiece S _ _
      (-S.form (D.simpleRoot i) (D.simpleRoot j)) :=
  Finsupp.single_mem_supported (M := k) (R := k) (1 : k)
    (degree_generator_hom D S μ (.crossing (i, -1) (j, -1)))

/-- The crossing is not the zero 2-morphism.
Checks: qt-con-crossing-2-morphism-in-the-klr-2-category. -/
theorem crossing_ne_zero [Nontrivial k] (i j : I) (μ : X) : crossing D k i j μ ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

/-- `ι′` to the left of an upward strand `i`. -/
def cupLeft (i : I) : Slice [(i, 1)] [(i, 1), (i, -1), (i, 1)] :=
  ⟨[], .cup i 1, [(i, 1)], by simp [Generator.bottom], by simp [Generator.top]⟩

/-- `ε` closing the right two strands. -/
def capRight (i : I) : Slice [(i, 1), (i, -1), (i, 1)] [(i, 1)] :=
  ⟨[(i, 1)], .cap i (-1), [], by simp [Generator.bottom], by simp [Generator.top]⟩

/-- `ι` to the right of an upward strand `i`. -/
def cupRight (i : I) : Slice [(i, 1)] [(i, 1), (i, -1), (i, 1)] :=
  ⟨[(i, 1)], .cup i (-1), [], by simp [Generator.bottom], by simp [Generator.top]⟩

/-- `ε′` closing the left two strands. -/
def capLeft (i : I) : Slice [(i, 1), (i, -1), (i, 1)] [(i, 1)] :=
  ⟨[], .cap i 1, [(i, 1)], by simp [Generator.bottom], by simp [Generator.top]⟩

/-- The zigzag `E_i → E_i` built from `ι′` and `ε` exists and has degree `0`.
Checks: qt-con-cup-2-morphism-unit-of-a-biadjunction-in-the-klr-2-category. -/
theorem degree_zigzag_left (μ : X) (i : I) :
    degree S μ ((cupLeft i).hom ≫ (capRight i).hom) = 0 := by
  change Multiplicative.toAdd (Multiplicative.ofAdd ((Generator.cap i (-1)).degree S
      (μ + D.wordWeight [(i, 1)])) * (Multiplicative.ofAdd ((Generator.cup i 1).degree S
      (μ + D.wordWeight [])) * 1)) = 0
  simp only [Matrix.RootDatum.wordWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.RootDatum.signedRoot]
  simp [Generator.degree]
  ring

/-- The zigzag `E_i → E_i` built from `ι` and `ε′` exists and has degree `0`.
Checks: qt-con-cap-2-morphism-counit-of-a-biadjunction-in-the-klr-2-categor. -/
theorem degree_zigzag_right (μ : X) (i : I) :
    degree S μ ((cupRight i).hom ≫ (capLeft i).hom) = 0 := by
  change Multiplicative.toAdd (Multiplicative.ofAdd ((Generator.cap i 1).degree S
      (μ + D.wordWeight [])) * (Multiplicative.ofAdd ((Generator.cup i (-1)).degree S
      (μ + D.wordWeight [(i, 1)])) * 1)) = 0
  simp only [Matrix.RootDatum.wordWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.RootDatum.signedRoot]
  simp [Generator.degree]
  ring

/-- The cup is not the zero 2-morphism.
Checks: qt-con-cup-2-morphism-unit-of-a-biadjunction-in-the-klr-2-category. -/
theorem cup_ne_zero [Nontrivial k] (i : I) (s : ℤˣ) (μ : X) : cup D k i s μ ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

/-- The cap is not the zero 2-morphism.
Checks: qt-con-cap-2-morphism-counit-of-a-biadjunction-in-the-klr-2-categor. -/
theorem cap_ne_zero [Nontrivial k] (i : I) (s : ℤˣ) (μ : X) : cap D k i s μ ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

/-- Composition of 1-morphisms is Webster's reverse concatenation: `F_j F_i = (-i, -j)`.
Checks: qt-def-khovanov-lauda-rouquier-2-category-undecorated-free-version. -/
theorem comp_F_F (i j : I) (μ : X) :
    ((OneMorphism.F (D := D) i μ).comp (OneMorphism.F j (μ - D.simpleRoot i))).1 =
      [(i, -1), (j, -1)] := rfl

/-- Horizontal composition of single diagrams is their juxtaposition, with the product coefficient.
Checks: qt-def-khovanov-lauda-rouquier-2-category-undecorated-free-version. -/
theorem hcomp_single {μ ν ρ : X} {f f' : OneMorphism D μ ν} {g g' : OneMorphism D ν ρ}
    (x : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk f'.1)
    (y : DiagramCategory.mk g.1 ⟶ DiagramCategory.mk g'.1) (r s : k) :
    TwoMorphism.hcomp (p := f) (p' := f') (q := g) (q' := g')
      (Finsupp.single (InducedCategory.homMk y) s) (Finsupp.single (InducedCategory.homMk x) r) =
      Finsupp.single (InducedCategory.homMk (X := f.comp g) (Y := f'.comp g') (tensorHom x y))
        (r * s) := by
  refine (Finsupp.sum_single_index ?_).trans (Finsupp.sum_single_index ?_)
  · refine (Finsupp.sum_single_index ?_).trans ?_ <;> rw [zero_mul] <;>
      exact Finsupp.single_zero _
  · rw [mul_zero]
    exact Finsupp.single_zero _

set_option backward.isDefEq.respectTransparency false in
/-- The interchange law: juxtaposition of KL diagrams is bifunctorial,
`(x ≫ x') ⊗ (y ≫ y') = (x ⊗ y) ≫ (x' ⊗ y')`.
Checks: qt-def-composition-of-2-morphisms-in-the-khovanov-lauda-diagrammati.
Checks: qt-def-khovanov-lauda-rouquier-2-category-undecorated-free-version. -/
theorem tensorHom_comp {a a' a'' b b' b'' : Word I}
    (x : DiagramCategory.mk a ⟶ DiagramCategory.mk a')
    (x' : DiagramCategory.mk a' ⟶ DiagramCategory.mk a'')
    (y : DiagramCategory.mk b ⟶ DiagramCategory.mk b')
    (y' : DiagramCategory.mk b' ⟶ DiagramCategory.mk b'') :
    tensorHom (x ≫ x') (y ≫ y') = tensorHom x y ≫ tensorHom x' y' := by
  have exchange := @DiagramCategory.interchange I
  change (DiagramCategory.whiskerRight b).map (x ≫ x') ≫
      (DiagramCategory.whiskerLeft a'').map (y ≫ y') =
    ((DiagramCategory.whiskerRight b).map x ≫ (DiagramCategory.whiskerLeft a').map y) ≫
      ((DiagramCategory.whiskerRight b').map x' ≫ (DiagramCategory.whiskerLeft a'').map y')
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← Category.assoc
    ((DiagramCategory.whiskerRight b).map x'), ← exchange x' y]
  simp only [Category.assoc]

/-- Whiskering the dot `y_i` by `F_j` on the right is the single slice with the dot on the left.
Checks: qt-def-khovanov-lauda-rouquier-2-category-undecorated-free-version. -/
theorem whiskerRight_dot (i j : I) (μ : X) :
    Bicategory.whiskerRight (B := UTilde D k) (dot D k i μ)
      (OneMorphism.F (X := X) (D := D) j (μ - D.simpleRoot i)) =
      Finsupp.single (InducedCategory.homMk
        (X := (OneMorphism.F (D := D) i μ).comp (OneMorphism.F j (μ - D.simpleRoot i)))
        (Y := (OneMorphism.F (D := D) i μ).comp (OneMorphism.F j (μ - D.simpleRoot i)))
        (Slice.hom (⟨[], .dot (i, -1), [(j, -1)], rfl, rfl⟩ : Slice [(i, -1), (j, -1)]
          [(i, -1), (j, -1)]))) (1 : k) :=
  Free.mapHom_single _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal composition of two dots is `(F_i ◁ y_j) ≫ (y_i ▷ F_j)` in the 2-category `Ũ`.
Checks: qt-def-khovanov-lauda-rouquier-2-category-undecorated-free-version. -/
theorem hcomp_dot_dot (i j : I) (μ : X) :
    TwoMorphism.hcomp (dot D k j (μ - D.simpleRoot i)) (dot D k i μ) =
      Bicategory.whiskerLeft (B := UTilde D k) (OneMorphism.F (X := X) (D := D) i μ)
          (dot D k j (μ - D.simpleRoot i)) ≫
        Bicategory.whiskerRight (B := UTilde D k) (dot D k i μ)
          (OneMorphism.F (X := X) (D := D) j (μ - D.simpleRoot i)) := by
  refine Eq.trans ?_ (Bicategory.whisker_exchange (B := UTilde D k) (dot D k i μ)
    (dot D k j (μ - D.simpleRoot i))).symm
  rw [dot, dot, hcomp_single]
  change _ = Free.mapHom (BlankHomCategory.whiskerRight
      (OneMorphism.F (D := D) j (μ - D.simpleRoot i))).map _ ≫
    Free.mapHom (BlankHomCategory.whiskerLeft (OneMorphism.F (D := D) i μ)).map _
  rw [Free.mapHom_single, Free.mapHom_single]
  erw [Free.single_comp_single]
  rfl

/-- The 2-morphisms of `Ũ` are `k`-linear combinations, and `f ◁ -` is `k`-linear on them.
Checks: qt-def-khovanov-lauda-rouquier-2-category-undecorated-free-version. -/
theorem whiskerLeft_linear {μ ν ρ : UTilde D k} (f : μ ⟶ ν) {g h : ν ⟶ ρ} (a : k)
    (η θ : g ⟶ h) :
    Bicategory.whiskerLeft f (a • η + θ) =
      a • Bicategory.whiskerLeft f η + Bicategory.whiskerLeft f θ :=
  Finsupp.mapDomain_add.trans (congrArg (· + _) (Finsupp.mapDomain_smul a η))

end KLR.Sanity

noncomputable section

open CategoryTheory Module

namespace KLRDiagramRouteModels

/-- The Cartan matrix of type `A₂` (the Cartan matrix of `sl₃`). -/
def cA₂ : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- `A₂` is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_cA₂ : cA₂.IsGeneralizedCartan :=
  ⟨by simp [cA₂, Fin.forall_fin_two], by simp [cA₂, Fin.forall_fin_two],
    by simp [cA₂, Fin.forall_fin_two]⟩

/-- The root datum of `SL₃`: `X = ℤ²` (fundamental weights), `Y = X^*`, `α_j = C_{·j}`,
`α_i^∨ = i`-th coordinate. -/
def sl₃ : cA₂.RootDatum (Fin 2 → ℤ) (Dual ℤ (Fin 2 → ℤ)) where
  isGeneralizedCartan := isGeneralizedCartan_cA₂
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := fun j i => cA₂ i j
  simpleCoroot := fun i => LinearMap.proj i
  injective_simpleRoot := fun a b h => by
    have h0 := congrFun h 0
    fin_cases a <;> fin_cases b <;> simp_all [cA₂]
  injective_simpleCoroot := fun a b h => by
    have h0 := LinearMap.congr_fun h (Pi.single a 1)
    fin_cases a <;> fin_cases b <;> simp at h0 ⊢
  pairing_simpleCoroot_simpleRoot := fun _ _ => rfl

/-- The bilinear form `⟨x, y⟩ = (2 x₁ y₁ + x₁ y₂ + x₂ y₁ + 2 x₂ y₂) / 3 = xᵀ C⁻¹ y` on the weight
lattice of `SL₃`. -/
def sl₃FormFun (x y : Fin 2 → ℤ) : ℚ :=
  ((2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 : ℤ) : ℚ) / 3

/-- The symmetrized form of `SL₃`: `⟨α_i, α_i⟩ = 2` (so `d_i = 1`) and `⟨α_i, λ⟩ = α_i^∨(λ)`. -/
def sl₃Form : sl₃.SymmetrizedForm where
  form := LinearMap.mk₂ ℤ sl₃FormFun
    (fun _ _ _ => by simp only [sl₃FormFun, Pi.add_apply]; push_cast; ring)
    (fun _ _ _ => by
      simp only [sl₃FormFun, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
    (fun _ _ _ => by simp only [sl₃FormFun, Pi.add_apply]; push_cast; ring)
    (fun _ _ _ => by
      simp only [sl₃FormFun, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  symm := fun _ _ => by simp only [LinearMap.mk₂_apply, sl₃FormFun]; push_cast; ring
  form_simpleRoot := fun i μ => by
    fin_cases i <;> simp [sl₃, sl₃FormFun, cA₂] <;> ring
  exists_form_simpleRoot_self := fun i =>
    ⟨1, one_pos, by fin_cases i <;> simp [sl₃, sl₃FormFun, cA₂] <;> norm_num⟩

/-- Khovanov–Lauda's matrix for `sl₃`: `Q_ii = 0` and `Q_ij(u, v) = u + v` for `i ≠ j`
(`u = X 0`, `v = X 1`). -/
def klQ (i j : Fin 2) : MvPolynomial (Fin 2) ℚ :=
  if i = j then 0 else MvPolynomial.X 0 + MvPolynomial.X 1

/-- `klQ` is the library's Khovanov–Lauda choice `u^{-c_ij} + v^{-c_ji}` at the Cartan matrix
`A₂`. -/
theorem klQ_eq_khovanovLaudaQ : klQ = KLR.Sanity.khovanovLaudaQ (C := cA₂) ℚ := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [klQ, KLR.Sanity.khovanovLaudaQ, cA₂]

/-- Khovanov–Lauda's parameters for `sl₃` over `ℚ`: `Q₁₂(u, v) = Q₂₁(u, v) = u + v`,
`Q_ii = 0`.
See more: Webster, *Knot invariants and higher representation theory*, §2.2, p. 8 (the choice of
the polynomials `Q_ij`). -/
def khovanovLaudaSl₃ : KLR.QParameters sl₃Form ℚ where
  Q := klQ
  Q_self i := by simp [klQ]
  Q_swap i j := by
    obtain ⟨P, hP⟩ := KLR.Sanity.exists_qParameters_khovanovLaudaQ sl₃ sl₃Form (k := ℚ)
    rw [klQ_eq_khovanovLaudaQ, ← hP]
    exact P.Q_swap i j
  isHomogeneous i j m hm := by
    obtain ⟨P, hP⟩ := KLR.Sanity.exists_qParameters_khovanovLaudaQ sl₃ sl₃Form (k := ℚ)
    rw [klQ_eq_khovanovLaudaQ, ← hP] at hm
    exact P.isHomogeneous i j m hm
  isUnit_leading i j hij := by
    obtain ⟨P, hP⟩ := KLR.Sanity.exists_qParameters_khovanovLaudaQ sl₃ sl₃Form (k := ℚ)
    have h := P.isUnit_leading i j hij
    rwa [hP, ← klQ_eq_khovanovLaudaQ] at h

/-- The matrix of the witness is Khovanov–Lauda's `u^{-c_ij} + v^{-c_ji}` at `A₂`. -/
theorem khovanovLaudaSl₃_Q :
    khovanovLaudaSl₃.Q = KLR.Sanity.khovanovLaudaQ (C := cA₂) ℚ :=
  klQ_eq_khovanovLaudaQ

/-- `Q₁₂(u, v) = u + v`. -/
theorem khovanovLaudaSl₃_Q_zero_one :
    khovanovLaudaSl₃.Q 0 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [khovanovLaudaSl₃, klQ]

/-- `Q₂₁(u, v) = u + v`. -/
theorem khovanovLaudaSl₃_Q_one_zero :
    khovanovLaudaSl₃.Q 1 0 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [khovanovLaudaSl₃, klQ]

/-- The first condition on the parameters, for `sl₃`: in the notation of [CL15],
`Q₁₂(u, v) = t₁₂ u^{-c₁₂} + t₂₁ v^{-c₂₁}` (no `s^{pq}` terms, since by homogeneity
`u` and `v` are the only monomials of degree `2`), with `t₁₂ = Q₁₂(1, 0) = 1` and `t₂₁ = 1`.
See more: Webster, *Knot invariants and higher representation theory*, §2.2, p. 8, where the
polynomials `Q_{ij}` are required to have this form. -/
theorem khovanovLaudaSl₃_first_CL15 :
    khovanovLaudaSl₃.Q 0 1 =
        MvPolynomial.C (khovanovLaudaSl₃.t 0 1) * MvPolynomial.X 0 ^ (-cA₂ 0 1).toNat +
          MvPolynomial.C (khovanovLaudaSl₃.t 1 0) * MvPolynomial.X 1 ^ (-cA₂ 1 0).toNat ∧
      khovanovLaudaSl₃.t 0 1 = 1 ∧ khovanovLaudaSl₃.t 1 0 = 1 := by
  have h01 : khovanovLaudaSl₃.t 0 1 = 1 := by
    simp [KLR.QParameters.t, khovanovLaudaSl₃, klQ]
  have h10 : khovanovLaudaSl₃.t 1 0 = 1 := by
    simp [KLR.QParameters.t, khovanovLaudaSl₃, klQ]
  refine ⟨?_, h01, h10⟩
  rw [h01, h10, khovanovLaudaSl₃_Q_zero_one]
  simp [cA₂]

/-- Homogeneity of the parameters for `sl₃`: with `deg u = deg v = 2` (`d₁ = d₂ = 1`), `Q₁₂`
is homogeneous of degree `2 = -2⟨α₁, α₂⟩`.
See more: Webster, §2.2, p. 8, where `Q_{ij}` is required to be homogeneous of this degree
(the printed degree is −⟨α_i, α_j⟩; with deg u = 2 as here, the degree is −2⟨α_i, α_j⟩, possibly a difference of grading convention). -/
theorem khovanovLaudaSl₃_first_homogeneous :
    MvPolynomial.IsWeightedHomogeneous (fun _ : Fin 2 => (2 : ℕ)) (khovanovLaudaSl₃.Q 0 1) 2 ∧
      -2 * sl₃Form.form (sl₃.simpleRoot 0) (sl₃.simpleRoot 1) = 2 ∧
      sl₃Form.form (sl₃.simpleRoot 0) (sl₃.simpleRoot 0) = 2 ∧
      sl₃Form.form (sl₃.simpleRoot 1) (sl₃.simpleRoot 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [khovanovLaudaSl₃_Q_zero_one]
    exact (MvPolynomial.isWeightedHomogeneous_X ℚ _ 0).add
      (MvPolynomial.isWeightedHomogeneous_X ℚ _ 1)
  all_goals norm_num [sl₃Form, sl₃, sl₃FormFun, cA₂]

/-- Separation, in general: for `i ≠ j` no `QParameters` over a nontrivial ring has
`Q_ij = 0`, since the leading coefficient `t_ij` of `u^{-c_ij}` is a unit. This is the
nondegeneracy condition on Rouquier's matrix `ParameterMatrix` of the `TwoKacMoody` modules. -/
theorem sep_Q_ne_zero {I : Type*} {C : Matrix I I ℤ} {X Y : Type*} [AddCommGroup X]
    [AddCommGroup Y] {D : C.RootDatum X Y} {S : D.SymmetrizedForm} {k : Type*} [CommRing k]
    [Nontrivial k] (P : KLR.QParameters S k) {i j : I} (hij : i ≠ j) : P.Q i j ≠ 0 := by
  intro h
  have hu := P.isUnit_leading i j hij
  rw [h, MvPolynomial.coeff_zero] at hu
  exact not_isUnit_zero hu

/-- Separation at `sl₃`: the zero matrix (the nearest degenerate model) carries no
`QParameters` structure. -/
theorem khovanovLaudaSl₃_sep_no_zero :
    ¬ ∃ P : KLR.QParameters sl₃Form ℚ, P.Q = 0 := by
  rintro ⟨P, hP⟩
  exact sep_Q_ne_zero P (show (0 : Fin 2) ≠ 1 by decide) (by rw [hP]; rfl)

/-- Separation of the `sl₃` type from the rank-one and `c_ij = 0` data (holds of every
`QParameters sl₃Form ℚ`, each being `t u + t′ v` with units `t, t′`): `Q₁₂ ≠ 0` and `Q₂₁ ≠ 0`. -/
theorem khovanovLaudaSl₃_sep_ne_zero :
    khovanovLaudaSl₃.Q 0 1 ≠ 0 ∧ khovanovLaudaSl₃.Q 1 0 ≠ 0 :=
  ⟨sep_Q_ne_zero _ (by decide), sep_Q_ne_zero _ (by decide)⟩

/-- Separation of the `sl₃` type from the rank-one and `c_ij = 0` data (holds of every
`QParameters sl₃Form ℚ`, each being `t u + t′ v` with units `t, t′`): `Q₁₂` is not a constant
(it is not the `c_ij = 0` choice `Q_ij = 1`), and both `t₁₂` and `t₂₁` are nonzero, so `Q₁₂`
is neither `u` nor `v`. -/
theorem khovanovLaudaSl₃_sep_not_const :
    (∀ c : ℚ, khovanovLaudaSl₃.Q 0 1 ≠ MvPolynomial.C c) ∧
      khovanovLaudaSl₃.Q 0 1 ≠ MvPolynomial.X 0 ∧
      khovanovLaudaSl₃.Q 0 1 ≠ MvPolynomial.X 1 := by
  rw [khovanovLaudaSl₃_Q_zero_one]
  refine ⟨fun c h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C,
      Finsupp.single_eq_single_iff, eq_comm (a := (0 : Fin 2 →₀ ℕ))] at this
  · have := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h
    simp [MvPolynomial.coeff_X] at this
  · have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
    simp [MvPolynomial.coeff_X] at this

/-- Non-vacuity at `sl₃`, as a closed statement: parameters exist. With the printed degree
`-⟨α_i, α_j⟩` in place of `-2⟨α_i, α_j⟩` there would be none, since `2 a + 2 b = 1` has no
solution in natural numbers. -/
theorem nonempty_qParameters_sl₃Form : Nonempty (KLR.QParameters sl₃Form ℚ) :=
  ⟨khovanovLaudaSl₃⟩

/-- A matrix for `sl₃` that is not symmetric in `u` and `v`: `Q₁₂(u, v) = 2u + 3v`,
`Q₂₁(u, v) = 3u + 2v`, `Q_ii = 0`. -/
def asymQ (i j : Fin 2) : MvPolynomial (Fin 2) ℚ :=
  if i = j then 0 else if i = 0 then
    MvPolynomial.C 2 * MvPolynomial.X 0 + MvPolynomial.C 3 * MvPolynomial.X 1
  else MvPolynomial.C 3 * MvPolynomial.X 0 + MvPolynomial.C 2 * MvPolynomial.X 1

/-- The monomials of `a u + b v` are among `u` and `v`. -/
theorem apply_of_mem_support_linear (a b : ℚ) (m : Fin 2 →₀ ℕ)
    (hm : m ∈ (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℚ).support) :
    (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hm
  by_cases h0 : Finsupp.single (0 : Fin 2) 1 = m
  · left; subst h0; simp
  · by_cases h1 : Finsupp.single (1 : Fin 2) 1 = m
    · right; subst h1; simp
    · simp [h0, h1] at hm

/-- Parameters for `sl₃` over `ℚ` with `t₁₂ ≠ t₂₁`: `Q₁₂(u, v) = 2u + 3v` and
`Q₂₁(u, v) = 3u + 2v`. -/
def asymSl₃ : KLR.QParameters sl₃Form ℚ where
  Q := asymQ
  Q_self i := by simp [asymQ]
  Q_swap i j := by
    fin_cases i <;> fin_cases j <;> simp [asymQ, add_comm]
  isHomogeneous i j m hm := by
    have hf : ∀ a b : Fin 2, sl₃Form.form (sl₃.simpleRoot a) (sl₃.simpleRoot b) =
        if a = b then 2 else -1 := by
      intro a b
      fin_cases a <;> fin_cases b <;> norm_num [sl₃Form, sl₃, sl₃FormFun, cA₂]
    have h : i ≠ j ∧ ((m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1)) := by
      fin_cases i <;> fin_cases j <;>
        first
        | (exfalso; simp [asymQ] at hm; done)
        | exact ⟨by decide, apply_of_mem_support_linear _ _ m (by simpa [asymQ] using hm)⟩
    obtain ⟨hij, h | h⟩ := h <;> simp [hf, hij, h.1, h.2]
  isUnit_leading i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp [asymQ, cA₂, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] at hij ⊢

/-- The scalars of the asymmetric parameters: `t₁₂ = Q₁₂(1, 0) = 2` and `t₂₁ = Q₂₁(1, 0) = 3`,
the coefficients of `u`; evaluating at `(0, 1)` instead would exchange the two values. -/
theorem asymSl₃_t : asymSl₃.t 0 1 = 2 ∧ asymSl₃.t 1 0 = 3 := by
  constructor <;> simp [KLR.QParameters.t, asymSl₃, asymQ]

/-- The expansion `Q₁₂ = t₁₂ u + t₂₁ v` at the asymmetric parameters. -/
theorem asymSl₃_Q_zero_one :
    asymSl₃.Q 0 1 = MvPolynomial.C (asymSl₃.t 0 1) * MvPolynomial.X 0 +
      MvPolynomial.C (asymSl₃.t 1 0) * MvPolynomial.X 1 := by
  rw [asymSl₃_t.1, asymSl₃_t.2]
  simp [asymSl₃, asymQ]

/-- The Cartan matrix of type `B₂` with `d = (1, 2)`: `c₁₂ = -2`, `c₂₁ = -1`, so that
`d₁ c₁₂ = d₂ c₂₁ = -2`. -/
def cB₂ : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- `B₂` is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_cB₂ : cB₂.IsGeneralizedCartan :=
  ⟨by simp [cB₂, Fin.forall_fin_two], by simp [cB₂, Fin.forall_fin_two],
    by simp [cB₂, Fin.forall_fin_two]⟩

/-- The root datum of type `B₂` on its weight lattice: `X = ℤ²` (fundamental weights),
`Y = X^*`, `α_j = C_{·j}`, `α_i^∨ = i`-th coordinate. -/
def rdB₂ : cB₂.RootDatum (Fin 2 → ℤ) (Dual ℤ (Fin 2 → ℤ)) where
  isGeneralizedCartan := isGeneralizedCartan_cB₂
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := fun j i => cB₂ i j
  simpleCoroot := fun i => LinearMap.proj i
  injective_simpleRoot := fun a b h => by
    have h0 := congrFun h 0
    fin_cases a <;> fin_cases b <;> simp_all [cB₂]
  injective_simpleCoroot := fun a b h => by
    have h0 := LinearMap.congr_fun h (Pi.single a 1)
    fin_cases a <;> fin_cases b <;> simp at h0 ⊢
  pairing_simpleCoroot_simpleRoot := fun _ _ => rfl

/-- The bilinear form `⟨x, y⟩ = x₁ y₁ + x₁ y₂ + x₂ y₁ + 2 x₂ y₂ = xᵀ (Cᵀ)⁻¹ diag(1, 2) y` on the
weight lattice of `B₂`. -/
def b₂FormFun (x y : Fin 2 → ℤ) : ℚ :=
  ((x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 : ℤ) : ℚ)

/-- The symmetrized form of `B₂`: `⟨α₁, α₁⟩ = 2`, `⟨α₂, α₂⟩ = 4`, `⟨α_i, λ⟩ = d_i α_i^∨(λ)`. -/
def b₂Form : rdB₂.SymmetrizedForm where
  form := LinearMap.mk₂ ℤ b₂FormFun
    (fun _ _ _ => by simp only [b₂FormFun, Pi.add_apply]; push_cast; ring)
    (fun _ _ _ => by
      simp only [b₂FormFun, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
    (fun _ _ _ => by simp only [b₂FormFun, Pi.add_apply]; push_cast; ring)
    (fun _ _ _ => by
      simp only [b₂FormFun, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; push_cast; ring)
  symm := fun _ _ => by simp only [LinearMap.mk₂_apply, b₂FormFun]; push_cast; ring
  form_simpleRoot := fun i μ => by
    fin_cases i <;> simp [rdB₂, b₂FormFun, cB₂] <;> ring
  exists_form_simpleRoot_self := fun i => by
    fin_cases i
    · exact ⟨1, one_pos, by norm_num [rdB₂, b₂FormFun, cB₂]⟩
    · exact ⟨2, two_pos, by norm_num [rdB₂, b₂FormFun, cB₂]⟩

/-- Khovanov–Lauda's matrix for `B₂`: `Q₁₂(u, v) = u² + v`, `Q₂₁(u, v) = u + v²`,
`Q_ii = 0`. -/
def klQB₂ (i j : Fin 2) : MvPolynomial (Fin 2) ℚ :=
  if i = j then 0 else if i = 0 then MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
    else MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2

/-- `klQB₂` is the library's Khovanov–Lauda choice `u^{-c_ij} + v^{-c_ji}` at `B₂`. -/
theorem klQB₂_eq_khovanovLaudaQ : klQB₂ = KLR.Sanity.khovanovLaudaQ (C := cB₂) ℚ := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [klQB₂, KLR.Sanity.khovanovLaudaQ, cB₂]

/-- Khovanov–Lauda's parameters for `B₂` over `ℚ` with `d = (1, 2)`: `Q₁₂(u, v) = u² + v`,
the first case where `u` and `v` have different degrees (`2` and `4`).
See more: Webster, *Knot invariants and higher representation theory*, §2.2, p. 8, where the
polynomials `Q_{ij}` are introduced. -/
def khovanovLaudaB₂ : KLR.QParameters b₂Form ℚ where
  Q := klQB₂
  Q_self i := by simp [klQB₂]
  Q_swap i j := by
    obtain ⟨P, hP⟩ := KLR.Sanity.exists_qParameters_khovanovLaudaQ rdB₂ b₂Form (k := ℚ)
    rw [klQB₂_eq_khovanovLaudaQ, ← hP]
    exact P.Q_swap i j
  isHomogeneous i j m hm := by
    obtain ⟨P, hP⟩ := KLR.Sanity.exists_qParameters_khovanovLaudaQ rdB₂ b₂Form (k := ℚ)
    rw [klQB₂_eq_khovanovLaudaQ, ← hP] at hm
    exact P.isHomogeneous i j m hm
  isUnit_leading i j hij := by
    obtain ⟨P, hP⟩ := KLR.Sanity.exists_qParameters_khovanovLaudaQ rdB₂ b₂Form (k := ℚ)
    have h := P.isUnit_leading i j hij
    rwa [hP, ← klQB₂_eq_khovanovLaudaQ] at h

/-- At `B₂`: `Q₁₂ = u² + v` is weighted homogeneous of degree `4 = -2⟨α₁, α₂⟩` for
`deg u = 2 d₁ = 2`, `deg v = 2 d₂ = 4`; the same holds for `Q₂₁ = u + v²` with the
degrees exchanged.
See more: Webster, §2.2, p. 8, where `Q_{ij}` is required to be homogeneous of this degree. -/
theorem khovanovLaudaB₂_first_homogeneous :
    MvPolynomial.IsWeightedHomogeneous ![2, 4] (khovanovLaudaB₂.Q 0 1) 4 ∧
      MvPolynomial.IsWeightedHomogeneous ![4, 2] (khovanovLaudaB₂.Q 1 0) 4 ∧
      -2 * b₂Form.form (rdB₂.simpleRoot 0) (rdB₂.simpleRoot 1) = 4 ∧
      b₂Form.form (rdB₂.simpleRoot 0) (rdB₂.simpleRoot 0) = 2 ∧
      b₂Form.form (rdB₂.simpleRoot 1) (rdB₂.simpleRoot 1) = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [khovanovLaudaB₂, klQB₂, if_neg (show (0 : Fin 2) ≠ 1 by decide)]
    exact ((MvPolynomial.isWeightedHomogeneous_X ℚ _ 0).pow 2).add
      (MvPolynomial.isWeightedHomogeneous_X ℚ _ 1)
  · simp only [khovanovLaudaB₂, klQB₂, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    exact (MvPolynomial.isWeightedHomogeneous_X ℚ _ 0).add
      ((MvPolynomial.isWeightedHomogeneous_X ℚ _ 1).pow 2)
  all_goals norm_num [b₂Form, rdB₂, b₂FormFun, cB₂]

/-- Separation at `B₂`: `Q₁₂ ≠ Q₂₁` (the two variables weigh differently, so the matrix is not
symmetric), and `Q₁₂ ≠ 0`. -/
theorem khovanovLaudaB₂_sep :
    khovanovLaudaB₂.Q 0 1 ≠ khovanovLaudaB₂.Q 1 0 ∧ khovanovLaudaB₂.Q 0 1 ≠ 0 := by
  refine ⟨fun h => ?_, sep_Q_ne_zero _ (by decide)⟩
  have := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h
  simp [khovanovLaudaB₂, klQB₂, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
    Finsupp.single_eq_single_iff] at this

end KLRDiagramRouteModels

namespace KLRDiagramRouteModels

/-- The fundamental weight `ω₁ = (1, 0)` of `SL₃`, in fundamental-weight coordinates: the
far-left weight of the KL diagram and the KL pair below. -/
def ω₁ : Fin 2 → ℤ := ![1, 0]

/-- A slice of an `SL₃` KL diagram: the crossing `ψ` of the downward strands labelled `1` and
`2`, with one upward strand labelled `1` to its left and none to its right; its bottom word is
`(1, -1, -2)` and its top word `(1, -2, -1)` (indices `0, 1` of `Fin 2` are Webster's `1, 2`).
See more: Webster, *Knot invariants and higher representation theory*, Def. 2.1, p. 7, which
defines KL diagrams as built from labelled, oriented strands.
The generator is Webster's crossing, p. 8 (i = 1, j = 2). -/
def crossingSlice : KLR.Slice ([(0, 1), (0, -1), (1, -1)] : KLR.Word (Fin 2))
    [(0, 1), (1, -1), (0, -1)] :=
  ⟨[(0, 1)], .crossing (0, -1) (1, -1), [], by simp [KLR.Generator.bottom], by simp [KLR.Generator.top]⟩

/-- Identification of `crossingSlice`: the strand `+1` on its left, the crossing of the
downward strands `1` and `2`, nothing on its right. -/
theorem crossingSlice_ident :
    crossingSlice.left = [(0, 1)] ∧ crossingSlice.gen = .crossing (0, -1) (1, -1) ∧
      crossingSlice.right = [] :=
  ⟨rfl, rfl, rfl⟩

/-- The characterisation (every blank diagram preserves `wordWeight`; not printed by
Webster) at the two words of `crossingSlice`. The equality holds of every slice; the value here
is `∑ α = α₁ - α₁ - α₂ = -α₂` (a slice is a blank diagram of length one). -/
theorem crossingSlice_first :
    sl₃.wordWeight [(0, 1), (0, -1), (1, -1)] = sl₃.wordWeight [(0, 1), (1, -1), (0, -1)] ∧
      sl₃.wordWeight [(0, 1), (1, -1), (0, -1)] = -sl₃.simpleRoot 1 := by
  refine ⟨KLR.Sanity.wordWeight_eq_of_blankDiagram sl₃
    (Quiver.Path.nil.cons (crossingSlice : _ ⟶ _)), ?_⟩
  simp [Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot]

/-- Degree of `crossingSlice`: Webster, p. 8, assigns a crossing of strands labelled `i` and
`j` the degree `-⟨α_i, α_j⟩` (the formula is given in a figure); here `-⟨α₁, α₂⟩ = 1`, at every
left-hand weight (so this check does not read `left`). -/
theorem crossingSlice_degree (μ : Fin 2 → ℤ) : crossingSlice.gen.degree sl₃Form μ = 1 := by
  norm_num [crossingSlice, KLR.Generator.degree, sl₃Form, sl₃, sl₃FormFun, cA₂]

/-- The generator fits the words in one way only: every slice
`(1, -1, -2) → (1, -2, -1)` is `crossingSlice` (a crossing with the strand `1` on its left). -/
theorem crossingSlice_unique
    (s : KLR.Slice ([(0, 1), (0, -1), (1, -1)] : KLR.Word (Fin 2)) [(0, 1), (1, -1), (0, -1)]) :
    s = crossingSlice := by
  obtain ⟨l, g, r, hb, ht⟩ := s
  have key : l = [(0, 1)] ∧ g = .crossing (0, -1) (1, -1) ∧ r = [] := by
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rcases r with _ | ⟨c, _ | ⟨d, r⟩⟩ <;>
      cases g <;> simp_all [KLR.Generator.bottom, KLR.Generator.top]
  obtain ⟨rfl, rfl, rfl⟩ := key
  rfl

/-- A strand keeps its orientation through a crossing: no elementary diagram turns `(1, -2)`
into `(2, -1)`, although it turns it into `(-2, 1)` by one sideways crossing. -/
theorem slice_sideways :
    Nonempty (KLR.Slice ([(0, 1), (1, -1)] : KLR.Word (Fin 2)) [(1, -1), (0, 1)]) ∧
    IsEmpty (KLR.Slice ([(0, 1), (1, -1)] : KLR.Word (Fin 2)) [(1, 1), (0, -1)]) := by
  refine ⟨⟨⟨[], .crossing (0, 1) (1, -1), [], rfl, rfl⟩⟩, ?_⟩
  refine ⟨fun ⟨l, g, r, hb, ht⟩ => ?_⟩
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rcases r with _ | ⟨c, _ | ⟨d, r⟩⟩ <;>
    cases g <;> simp_all [KLR.Generator.bottom, KLR.Generator.top]

/-- Separation from the least slices (a dot, whose bottom and top agree; a same-label crossing).
The non-instance on record is `isEmpty_slice_nil_single`. Its bottom and top words differ, its
crossing joins strands of two different labels, its degree is not `0`, and it is the only slice
between its two words (so a bare crossing, with nothing on its left, is not one of them). -/
theorem crossingSlice_sep :
    (∀ s : KLR.Slice ([(0, 1), (0, -1), (1, -1)] : KLR.Word (Fin 2))
      [(0, 1), (1, -1), (0, -1)], s = crossingSlice) ∧
      ([(0, 1), (0, -1), (1, -1)] : KLR.Word (Fin 2)) ≠ [(0, 1), (1, -1), (0, -1)] ∧
      crossingSlice.gen ≠ .crossing (0, -1) (0, -1) ∧ crossingSlice.gen ≠ .crossing (1, -1) (1, -1) ∧
      crossingSlice.gen.degree sl₃Form ω₁ ≠ 0 := by
  refine ⟨crossingSlice_unique, by decide, by simp [crossingSlice], by simp [crossingSlice], ?_⟩
  rw [crossingSlice_degree]
  exact one_ne_zero

/-- The `SL₃` KL diagram: the crossing of the downward strands `1` and `2`, with far-left weight
`ω₁`; bottom `(-1, -2)`, top `(-2, -1)`. It has one generator only, so `Isotopy.swap`, `≫` and a
defined `vcomp` are not used, and the degree does not read `L`.
See more: Webster, *Knot invariants and higher representation theory*, Def. 2.1, p. 7, which
defines KL diagrams as built from labelled, oriented strands with weights in the regions.
The generator is Webster's crossing, p. 8 (i = 1, j = 2). -/
def crossingDiagram : KLR.Diagram (Fin 2) (Fin 2 → ℤ) :=
  ⟨ω₁, [(0, -1), (1, -1)], [(1, -1), (0, -1)], (KLR.Generator.crossing (0, -1) (1, -1)).hom⟩

/-- Identification of `crossingDiagram`: far-left weight `ω₁ = (1, 0)`, bottom `(-1, -2)`,
top `(-2, -1)`, and the diagram is the crossing generator. -/
theorem crossingDiagram_ident :
    crossingDiagram.L = ![1, 0] ∧ crossingDiagram.bottom = [(0, -1), (1, -1)] ∧
      crossingDiagram.top = [(1, -1), (0, -1)] ∧
      HEq crossingDiagram.hom (KLR.Generator.crossing ((0 : Fin 2), -1) (1, -1)).hom :=
  ⟨rfl, rfl, rfl, HEq.rfl⟩

/-- Webster, p. 7, on the weights labelling the regions of a KL diagram: the equality below
holds for every KL diagram, and here we also compute its value: the far-right weight
`R = L + ∑ α` is the same along the bottom and the top, here `ω₁ - α₁ - α₂ = (0, -1)`. -/
theorem crossingDiagram_first :
    KLR.KLPair.R sl₃ ⟨crossingDiagram.bottom, crossingDiagram.L⟩ =
        KLR.KLPair.R sl₃ ⟨crossingDiagram.top, crossingDiagram.L⟩ ∧
      KLR.KLPair.R sl₃ ⟨crossingDiagram.bottom, crossingDiagram.L⟩ = ![0, -1] := by
  refine ⟨?_, ?_⟩
  · exact congrArg (ω₁ + ·) (KLR.Sanity.wordWeight_eq_of_blankDiagram sl₃
      (Quiver.Path.nil.cons ((⟨[], .crossing (0, -1) (1, -1), [], rfl, rfl⟩ :
        KLR.Slice ([(0, -1), (1, -1)] : KLR.Word (Fin 2)) [(1, -1), (0, -1)]) : _ ⟶ _)))
  · funext i
    fin_cases i <;> simp [KLR.KLPair.R, crossingDiagram, ω₁, Matrix.RootDatum.wordWeight,
      Matrix.RootDatum.signedRoot, sl₃, cA₂]

/-- The degree of `crossingDiagram` at its far-left weight is `-⟨α₁, α₂⟩ = 1`. -/
theorem crossingDiagram_degree :
    KLR.degree sl₃Form crossingDiagram.L crossingDiagram.hom = 1 :=
  (KLR.Sanity.degree_generator_hom sl₃ sl₃Form ω₁ (.crossing (0, -1) (1, -1))).trans
    (crossingSlice_degree ω₁)

/-- An identity KL diagram has degree `0`. -/
theorem degree_id (L : Fin 2 → ℤ) (w : KLR.Word (Fin 2)) :
    KLR.degree sl₃Form L (𝟙 (KLR.DiagramCategory.mk w)) = 0 := by
  simp [KLR.degree]
  rfl

/-- Separation from the degenerate diagrams on record (the identity diagrams
`⟨L, w, w, 𝟙 _⟩` of `diagram_vcomp_of_ne`): `crossingDiagram` has different bottom and top,
degree `1` where every identity diagram has degree `0`, and, as Webster's Def. 2.2 demands, its
composite with itself is the formal `0` since the bottom of one is not the top of the other. -/
theorem crossingDiagram_sep :
    crossingDiagram.bottom ≠ crossingDiagram.top ∧
      KLR.degree sl₃Form crossingDiagram.L crossingDiagram.hom ≠
        KLR.degree sl₃Form crossingDiagram.L (𝟙 (KLR.DiagramCategory.mk crossingDiagram.top)) ∧
      KLR.Diagram.vcomp crossingDiagram crossingDiagram = none := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [crossingDiagram_degree, degree_id]
    exact one_ne_zero
  · simp [KLR.Diagram.vcomp, crossingDiagram]

/-- The `SL₃` KL diagram of two generators at far-left weight `ω₁`: the crossing of the downward
strands `1` and `2`, then a dot on the downward strand `1` standing to its right; bottom
`(-1, -2, -1)`, top `(-2, -1, -1)`. The degree does not read `L`.
See more: Webster, *Knot invariants and higher representation theory*, p. 8 (pdf p. 8), for the
crossing and dot generators; p. 7 (pdf p. 7), for diagrams being taken up to isotopy. -/
def crossingDotDiagram : KLR.Diagram (Fin 2) (Fin 2 → ℤ) :=
  ⟨ω₁, [(0, -1), (1, -1), (0, -1)], [(1, -1), (0, -1), (0, -1)],
    KLR.tensorHom (KLR.Generator.crossing (0, -1) (1, -1)).hom
        (𝟙 (KLR.DiagramCategory.mk (KLR.Generator.dot (0, -1)).bottom)) ≫
      KLR.tensorHom (𝟙 (KLR.DiagramCategory.mk (KLR.Generator.crossing (0, -1) (1, -1)).top))
        (KLR.Generator.dot (0, -1)).hom⟩

/-- Identification of `crossingDotDiagram`: far-left weight `ω₁ = (1, 0)`, bottom `(-1, -2, -1)`,
top `(-2, -1, -1)`. -/
theorem crossingDotDiagram_ident :
    crossingDotDiagram.L = ![1, 0] ∧ crossingDotDiagram.bottom = [(0, -1), (1, -1), (0, -1)] ∧
      crossingDotDiagram.top = [(1, -1), (0, -1), (0, -1)] :=
  ⟨rfl, rfl, rfl⟩

/-- First theorem at `crossingDotDiagram`: Webster's identification of isotopic diagrams, p. 7
(pdf p. 7), lets the dot be drawn before the crossing (`crossing_dot_interchange` at the labels
`1, 2, 1`). -/
theorem crossingDotDiagram_first :
    crossingDotDiagram.hom =
      KLR.tensorHom (𝟙 (KLR.DiagramCategory.mk (KLR.Generator.crossing ((0 : Fin 2), -1) (1, -1)).bottom))
          (KLR.Generator.dot (0, -1)).hom ≫
        KLR.tensorHom (KLR.Generator.crossing (0, -1) (1, -1)).hom
          (𝟙 (KLR.DiagramCategory.mk (KLR.Generator.dot ((0 : Fin 2), -1)).top)) :=
  KLR.Sanity.crossing_dot_interchange 0 1 0

/-- The degree of `crossingDotDiagram` at `ω₁` is the sum over its two generators,
`-⟨α₁, α₂⟩ + ⟨α₁, α₁⟩ = 1 + 2 = 3`. -/
theorem crossingDotDiagram_degree :
    KLR.degree sl₃Form crossingDotDiagram.L crossingDotDiagram.hom = 3 := by
  change Multiplicative.toAdd (Multiplicative.ofAdd ((KLR.Generator.dot (0, -1)).degree sl₃Form
      (ω₁ + sl₃.wordWeight ([] ++ [(1, -1), (0, -1)]))) *
    (Multiplicative.ofAdd ((KLR.Generator.crossing (0, -1) (1, -1)).degree sl₃Form
      (ω₁ + sl₃.wordWeight ([] ++ []))) * 1)) = 3
  norm_num [KLR.Generator.degree, sl₃Form, sl₃, sl₃FormFun, cA₂]

/-- Separation from the one-generator diagrams (`crossingDiagram`, of degree `1`, and the
identities, of degree `0`): `crossingDotDiagram` has bottom different from top and degree `3`,
and defined (`isSome` only) is the vertical composite of its dot slice over its crossing slice. -/
theorem crossingDotDiagram_sep :
    crossingDotDiagram.bottom ≠ crossingDotDiagram.top ∧
      KLR.degree sl₃Form crossingDotDiagram.L crossingDotDiagram.hom ≠
        KLR.degree sl₃Form crossingDiagram.L crossingDiagram.hom ∧
      KLR.degree sl₃Form crossingDotDiagram.L crossingDotDiagram.hom ≠
        KLR.degree sl₃Form crossingDotDiagram.L
          (𝟙 (KLR.DiagramCategory.mk crossingDotDiagram.top)) ∧
      (KLR.Diagram.vcomp
        ⟨ω₁, [(1, -1), (0, -1), (0, -1)], [(1, -1), (0, -1), (0, -1)],
          KLR.tensorHom (𝟙 (KLR.DiagramCategory.mk (KLR.Generator.crossing ((0 : Fin 2), -1) (1, -1)).top))
            (KLR.Generator.dot (0, -1)).hom⟩
        ⟨ω₁, [(0, -1), (1, -1), (0, -1)], [(1, -1), (0, -1), (0, -1)],
          KLR.tensorHom (KLR.Generator.crossing (0, -1) (1, -1)).hom
            (𝟙 (KLR.DiagramCategory.mk (KLR.Generator.dot ((0 : Fin 2), -1)).bottom))⟩).isSome := by
  refine ⟨by decide, ?_, ?_, by simp [KLR.Diagram.vcomp]⟩
  · rw [crossingDotDiagram_degree, crossingDiagram_degree]
    norm_num
  · rw [crossingDotDiagram_degree, degree_id]
    norm_num

/-- The `SL₃` KL diagram of the bubble at far-left weight `ω₁`: a cup and then a cap on the
label `1`, the strand running up on the left, so the inner region is `ω₁ + α₁`; bottom and top
are empty. `Isotopy.swap`, `vcomp` idle here.
See more: Webster, *Knot invariants and higher representation theory*, p. 9 (pdf p. 9), on
bubbles. -/
def bubbleDiagram : KLR.Diagram (Fin 2) (Fin 2 → ℤ) :=
  ⟨ω₁, [], [], (⟨[], .cup 0 1, [], rfl, rfl⟩ :
      KLR.Slice ([] : KLR.Word (Fin 2)) [(0, 1), (0, -1)]).hom ≫
    (⟨[], .cap 0 1, [], rfl, rfl⟩ : KLR.Slice [(0, 1), (0, -1)] ([] : KLR.Word (Fin 2))).hom⟩

/-- Identification of `bubbleDiagram`: far-left weight `ω₁ = (1, 0)`, empty bottom and top. -/
theorem bubbleDiagram_ident :
    bubbleDiagram.L = ![1, 0] ∧ bubbleDiagram.bottom = [] ∧ bubbleDiagram.top = [] :=
  ⟨rfl, rfl, rfl⟩

/-- First theorem at `bubbleDiagram`: the degrees of the cup and the cap are read off Webster's
table (p. 8, pdf p. 8), so the bubble has degree `⟨α₁, α₁⟩ + 2⟨ω₁, α₁⟩ = 4`
(`degree_bubble`); at far-left weight `0` the same blank diagram has degree `2`. -/
theorem bubbleDiagram_first :
    KLR.degree sl₃Form bubbleDiagram.L bubbleDiagram.hom = 4 ∧
      KLR.degree sl₃Form 0 bubbleDiagram.hom = 2 := by
  refine ⟨(KLR.Sanity.degree_bubble sl₃ sl₃Form ω₁ 0 1).trans ?_,
    (KLR.Sanity.degree_bubble sl₃ sl₃Form 0 0 1).trans ?_⟩ <;>
    norm_num [ω₁, sl₃Form, sl₃, sl₃FormFun, cA₂]

/-- Separation from the identity of the empty word and from `L = 0`: the bubble is not the
identity diagram (degree `4` against `0`), and its degree reads the far-left weight (`4` at
`ω₁` against `2` at `0`). -/
theorem bubbleDiagram_sep :
    bubbleDiagram.hom ≠ 𝟙 (KLR.DiagramCategory.mk []) ∧
      KLR.degree sl₃Form bubbleDiagram.L bubbleDiagram.hom ≠
        KLR.degree sl₃Form 0 bubbleDiagram.hom := by
  refine ⟨fun h => ?_, ?_⟩
  · have h4 := bubbleDiagram_first.1
    rw [h] at h4
    exact absurd (h4.symm.trans (degree_id ω₁ [])) (by norm_num)
  · rw [bubbleDiagram_first.1, bubbleDiagram_first.2]
    norm_num

/-- The `SL₃` KL pair: the word `(1, -2)` (the 1-morphism `F₂ E₁`: first `E₁`, then `F₂`) at
far-left weight `ω₁`, recorded as a word in the signed labels together with a far-left weight.
See more: Webster, *Knot invariants and higher representation theory*, p. 7 (pdf p. 7), prose
after Def. 2.1. -/
def klPairE₁F₂ : KLR.KLPair (Fin 2) (Fin 2 → ℤ) := ⟨[(0, 1), (1, -1)], ω₁⟩

/-- Identification of `klPairE₁F₂`: the word `(1, -2)` and the weight `ω₁ = (1, 0)`. -/
theorem klPairE₁F₂_ident : klPairE₁F₂.seq = [(0, 1), (1, -1)] ∧ klPairE₁F₂.L = ![1, 0] :=
  ⟨rfl, rfl⟩

/-- Webster's definition of the far-right weight `R` (p. 7, pdf p. 7) evaluated at
`klPairE₁F₂`: `R = L + α₁ - α₂ = (1, 0) + (2, -1) - (-1, 2) = (4, -3)`. -/
theorem klPairE₁F₂_first :
    KLR.KLPair.R sl₃ klPairE₁F₂ = ω₁ + sl₃.simpleRoot 0 - sl₃.simpleRoot 1 ∧
      KLR.KLPair.R sl₃ klPairE₁F₂ = ![4, -3] := by
  refine ⟨?_, ?_⟩
  · simp [KLR.KLPair.R, klPairE₁F₂, Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot,
      sub_eq_add_neg, add_assoc]
  · funext i
    fin_cases i <;> simp [KLR.KLPair.R, klPairE₁F₂, ω₁, Matrix.RootDatum.wordWeight,
      Matrix.RootDatum.signedRoot, sl₃, cA₂]

/-- First theorem at `klPairE₁F₂` (Webster, p. 7, pdf p. 7, after Def. 2.2, on horizontal
composition of KL pairs): it is the horizontal composite `(-2) ∘ (1)` of the KL pairs `F₂` at
`ω₁ + α₁` and `E₁` at `ω₁`. -/
theorem klPairE₁F₂_hcomp :
    KLR.KLPair.hcomp sl₃ ⟨[(1, -1)], ω₁ + sl₃.simpleRoot 0⟩ ⟨[(0, 1)], ω₁⟩ =
      some klPairE₁F₂ := by
  simp [KLR.KLPair.hcomp, KLR.KLPair.R, klPairE₁F₂, Matrix.RootDatum.wordWeight,
    Matrix.RootDatum.signedRoot]

/-- Separation from the degenerate KL pair (the empty word, the identity 1-morphism at `ω₁`):
the word of `klPairE₁F₂` is not empty, its far-right weight differs from its far-left weight,
and `R - L = (3, -3)` is no integer multiple of `α₁` or of `α₂`, so words in one label fail. -/
theorem klPairE₁F₂_sep :
    klPairE₁F₂.seq ≠ [] ∧ KLR.KLPair.R sl₃ klPairE₁F₂ ≠ klPairE₁F₂.L ∧
      (∀ n : ℤ, KLR.KLPair.R sl₃ klPairE₁F₂ - klPairE₁F₂.L ≠ n • sl₃.simpleRoot 0) ∧
      (∀ n : ℤ, KLR.KLPair.R sl₃ klPairE₁F₂ - klPairE₁F₂.L ≠ n • sl₃.simpleRoot 1) := by
  rw [klPairE₁F₂_first.2]
  refine ⟨by simp [klPairE₁F₂], fun h => ?_, fun n h => ?_, fun n h => ?_⟩
  · have := congrFun h 0
    simp [klPairE₁F₂, ω₁] at this
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [klPairE₁F₂, ω₁, sl₃, cA₂] at h0 h1
    omega
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [klPairE₁F₂, ω₁, sl₃, cA₂] at h0 h1
    omega

/-- The undefined case of Webster's composition rule at `klPairE₁F₂` (p. 7, pdf p. 7): when the
weights do not match, the composite is the formal `0`. Here `klPairE₁F₂` composed with itself
is `0`, since `L = ω₁ ≠ (4, -3) = R`. -/
theorem klPairE₁F₂_hcomp_self : KLR.KLPair.hcomp sl₃ klPairE₁F₂ klPairE₁F₂ = none := by
  rw [KLR.KLPair.hcomp, if_neg]
  rw [klPairE₁F₂_first.2]
  intro h
  have := congrFun h 0
  simp [klPairE₁F₂, ω₁] at this

/-- The KL pair `F₁` at the weight `0`: a letter of `±Γ` may be a downward strand, so some KL pair
has far-left weight `0` and far-right weight `-α₁`. With letters in `Γ` alone no pair has. -/
theorem exists_klPair_R_eq_neg_simpleRoot :
    ∃ p : KLR.KLPair (Fin 2) (Fin 2 → ℤ), p.L = 0 ∧ KLR.KLPair.R sl₃ p = -sl₃.simpleRoot 0 :=
  ⟨⟨[(0, -1)], 0⟩, rfl, by
    simp [KLR.KLPair.R, Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot]⟩

/-- The weights of the regions are part of a KL diagram: two KL diagrams whose boundary words
match can still fail to compose vertically (the empty diagrams at the weights `ω₁` and `0`). -/
theorem exists_vcomp_eq_none_of_top_eq_bottom :
    ∃ a b : KLR.Diagram (Fin 2) (Fin 2 → ℤ), b.top = a.bottom ∧ KLR.Diagram.vcomp a b = none := by
  refine ⟨⟨ω₁, [], [], 𝟙 _⟩, ⟨0, [], [], 𝟙 _⟩, rfl, ?_⟩
  rw [KLR.Diagram.vcomp, dif_neg]
  rintro ⟨-, h⟩
  have := congrFun h 0
  simp [ω₁] at this

end KLRDiagramRouteModels

namespace KLR.UTildeSanity

open KLRDiagramRouteModels

variable {I : Type*} {C : Matrix I I ℤ}
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : C.RootDatum X Y) {k : Type*} [CommRing k]

/-! ### 1-morphisms -/

/-- The 1-morphisms `μ → ν` of `Ũ` are exactly the KL pairs with far-left weight `μ` and
far-right weight `ν`: a word underlies a 1-morphism `μ → ν` iff its pair at `L = μ` has `R = ν`. -/
theorem exists_oneMorphism_val_eq_iff (μ ν : X) (w : Word I) :
    (∃ f : OneMorphism D μ ν, f.1 = w) ↔ KLPair.R D ⟨w, μ⟩ = ν :=
  ⟨fun ⟨f, hf⟩ => hf ▸ f.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩

/-- A 1-morphism is determined by its sequence. -/
theorem oneMorphism_ext {μ ν : X} {f g : OneMorphism D μ ν} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- `E_w` is the 1-morphism attached to the sequence `w`. -/
theorem ofWord_val (μ : X) (w : Word I) : (OneMorphism.ofWord (D := D) μ w).1 = w := rfl

/-- Every 1-morphism `μ → ν` is `E_w` for its sequence `w`, and then `ν = μ + wt(w)`. -/
theorem exists_ofWord_heq {μ ν : X} (f : OneMorphism D μ ν) :
    ∃ w : Word I, μ + D.wordWeight w = ν ∧ HEq f (OneMorphism.ofWord (D := D) μ w) := by
  obtain ⟨w, rfl⟩ := f
  exact ⟨w, rfl, HEq.rfl⟩

/-- `E_{uv} = E_u E_v`: the 1-morphism of a concatenation is the composite, `u` first. -/
theorem ofWord_append (μ : X) (u v : Word I) :
    (OneMorphism.ofWord (D := D) μ (u ++ v)).1 =
      ((OneMorphism.ofWord (D := D) μ u).comp (OneMorphism.ofWord (μ + D.wordWeight u) v)).1 :=
  rfl

/-- The empty sequence gives the identity 1-morphism. -/
theorem ofWord_nil (μ : X) :
    (OneMorphism.ofWord (D := D) μ []).1 = (OneMorphism.id (D := D) μ).1 := rfl

/-- The identity 1-morphism is the empty sequence. -/
theorem id_val (μ : X) : (OneMorphism.id (D := D) μ).1 = [] := rfl

/-- The identity is not the only 1-morphism `μ → μ`: `E_i F_i` is another one. -/
theorem exists_oneMorphism_ne_id (i : I) (μ : X) : ∃ f : OneMorphism D μ μ, f ≠ OneMorphism.id μ :=
  ⟨⟨[(i, 1), (i, -1)], by
    simp [Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot]⟩,
    fun h => by simpa [OneMorphism.id] using congrArg Subtype.val h⟩

/-- Composition of 1-morphisms is associative. -/
theorem comp_assoc {μ ν ρ σ : X} (f : OneMorphism D μ ν) (g : OneMorphism D ν ρ)
    (h : OneMorphism D ρ σ) : (f.comp g).comp h = f.comp (g.comp h) :=
  Subtype.ext (List.append_assoc f.1 g.1 h.1)

/-- The identity is a left unit for the composition of 1-morphisms. -/
theorem id_comp {μ ν : X} (f : OneMorphism D μ ν) : (OneMorphism.id μ).comp f = f :=
  Subtype.ext (List.nil_append f.1)

/-- The identity is a right unit for the composition of 1-morphisms. -/
theorem comp_id {μ ν : X} (f : OneMorphism D μ ν) : f.comp (OneMorphism.id ν) = f :=
  Subtype.ext (List.append_nil f.1)

/-- The identity is the only 1-morphism from `μ` to itself that equals its square, so the only
unit. -/
theorem eq_id_of_comp_self {μ : X} {e : OneMorphism D μ μ} (h : e.comp e = e) :
    e = OneMorphism.id μ :=
  Subtype.ext (List.append_right_eq_self.1 (congrArg Subtype.val h))

/-- The sequence of a composite: the pairs are placed side by side, the first factor on the
left. -/
theorem comp_val {μ ν ρ : X} (f : OneMorphism D μ ν) (g : OneMorphism D ν ρ) :
    (f.comp g).1 = f.1 ++ g.1 := rfl

/-- `E_i` is the one-term sequence `(i)`. -/
theorem E_val (i : I) (μ : X) : (OneMorphism.E (D := D) i μ).1 = [(i, 1)] := rfl

/-- `F_i` is the one-term sequence `(-i)`. -/
theorem F_val (i : I) (μ : X) : (OneMorphism.F (D := D) i μ).1 = [(i, -1)] := rfl

/-- `E_i` is `E_w` for the sequence `w = (i)`. -/
theorem E_val_eq_ofWord (i : I) (μ : X) :
    (OneMorphism.E (D := D) i μ).1 = (OneMorphism.ofWord (D := D) μ [(i, 1)]).1 := rfl

/-- The sequence `-w`: `w` with every sign reversed. -/
def negWord (w : Word I) : Word I := w.map fun s => (s.1, -s.2)

/-- Reversing the signs of a sequence negates its weight, so `F_w := E_{-w}` goes from `μ` to
`μ - wt(w)`. -/
theorem wordWeight_negWord (w : Word I) : D.wordWeight (negWord w) = -D.wordWeight w := by
  induction w with
  | nil => simp [negWord, Matrix.RootDatum.wordWeight]
  | cons s w ih =>
    simp only [negWord, Matrix.RootDatum.wordWeight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, neg_add, Matrix.RootDatum.signedRoot, Matrix.RootDatum.signedRoot, Units.val_neg,
      neg_smul]

/-- `F_i = E_{-i}`: the sequence of `F_i` is that of `E_i` with its sign reversed. -/
theorem F_val_eq_negWord (i : I) (μ ν : X) :
    (OneMorphism.F (D := D) i μ).1 = negWord (OneMorphism.E (D := D) i ν).1 := by
  simp [negWord, OneMorphism.F, OneMorphism.E]

/-- `E_i = F_{-i}`. -/
theorem E_val_eq_negWord (i : I) (μ ν : X) :
    (OneMorphism.E (D := D) i μ).1 = negWord (OneMorphism.F (D := D) i ν).1 := by
  simp [negWord, OneMorphism.F, OneMorphism.E]

/-- `E_i` raises the weight by `α_i`, and `F_i` lowers it back. -/
theorem E_comp_F_val (i : I) (μ : X) :
    ((OneMorphism.E (D := D) i μ).comp (OneMorphism.F i (μ + D.simpleRoot i))).1 =
      [(i, 1), (i, -1)] := rfl

/-! ### 2-morphisms -/

/-- The 2-morphism `f ⇒ g` of `Ũ` given by a single KL diagram `x` with coefficient `r`. -/
def ofDiagram {D : C.RootDatum X Y} {μ ν : X} (f g : OneMorphism D μ ν)
    (x : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk g.1) (r : k) : TwoMorphism k f g :=
  Finsupp.single (InducedCategory.homMk x) r

/-- The 1-morphism `F_i F_j`, with sequence `(-i, -j)`. -/
def FF (i j : I) (μ : X) : OneMorphism D μ (μ - D.simpleRoot i - D.simpleRoot j) :=
  (OneMorphism.F i μ).comp (OneMorphism.F j (μ - D.simpleRoot i))

/-- A dot on the left strand of `(-i, -j)`. -/
def dotLeft (i j : I) : Slice [(i, -1), (j, -1)] [(i, (-1 : ℤˣ)), (j, -1)] :=
  ⟨[], .dot (i, -1), [(j, -1)], rfl, rfl⟩

/-- A dot on the right strand of `(-i, -j)`. -/
def dotRight (i j : I) : Slice [(i, -1), (j, -1)] [(i, (-1 : ℤˣ)), (j, -1)] :=
  ⟨[(i, -1)], .dot (j, -1), [], rfl, rfl⟩

/-- Isotopic KL diagrams are the same 2-morphism: sliding a dot on the left strand past a dot on
the right strand does not change the 2-morphism `F_i F_j ⇒ F_i F_j`. -/
theorem ofDiagram_dotLeft_comp_dotRight (i j : I) (μ : X) (r : k) :
    ofDiagram (FF D i j μ) (FF D i j μ) ((dotLeft i j).hom ≫ (dotRight i j).hom) r =
      ofDiagram (FF D i j μ) (FF D i j μ) ((dotRight i j).hom ≫ (dotLeft i j).hom) r := by
  have h : (dotLeft i j).hom ≫ (dotRight i j).hom = (dotRight i j).hom ≫ (dotLeft i j).hom :=
    CategoryTheory.Quotient.sound _ (Isotopy.exchange [] [] [] (.dot (i, -1)) (.dot (j, -1)) (dotLeft i j)
      (dotRight i j) (dotRight i j) (dotLeft i j) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩)
  exact congrArg (fun x => ofDiagram (FF D i j μ) (FF D i j μ) x r) h

/-- The dot is the 2-morphism of the one-dot diagram. -/
theorem dot_eq_ofDiagram (i : I) (μ : X) :
    dot D k i μ = ofDiagram (OneMorphism.F i μ) (OneMorphism.F i μ) (Generator.dot (i, -1)).hom 1 := rfl

/-- Vertical composition of 2-morphisms is stacking of diagrams, extended bilinearly. -/
theorem ofDiagram_comp {μ ν : X} (f g h : OneMorphism D μ ν)
    (x : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk g.1)
    (y : DiagramCategory.mk g.1 ⟶ DiagramCategory.mk h.1) (r s : k) :
    ofDiagram f g x r ≫ ofDiagram g h y s = ofDiagram f h (x ≫ y) (r * s) :=
  Free.single_comp_single _ _ _ _ r s

/-- The identity 2-morphism is the empty diagram with coefficient `1`. -/
theorem id_eq_ofDiagram {μ ν : X} (f : OneMorphism D μ ν) :
    𝟙 (Free.of k (C := BlankHomCategory D μ ν) f) = ofDiagram f f (𝟙 _) 1 := rfl

/-- The degree of the empty diagram is `0`. -/
theorem degree_one (S : D.SymmetrizedForm) (μ : X) (w : Word I) :
    degree S μ (𝟙 (DiagramCategory.mk w)) = 0 := by
  change Multiplicative.toAdd (1 : Multiplicative ℚ) = 0
  rfl

/-- The degree is additive under stacking. -/
theorem degree_comp (S : D.SymmetrizedForm) (μ : X) {u v w : Word I}
    (x : DiagramCategory.mk u ⟶ DiagramCategory.mk v)
    (y : DiagramCategory.mk v ⟶ DiagramCategory.mk w) :
    degree S μ (x ≫ y) = degree S μ x + degree S μ y := by
  rw [degree, CategoryTheory.Functor.map_comp]
  exact add_comm _ _

/-- Non-isotopic KL diagrams are different 2-morphisms, and they are linearly independent: the
empty diagram, one dot and two dots on the strand `F_i` (of degrees `0`, `2d_i` and `4d_i`). -/
theorem eq_zero_of_smul_id_add_smul_dot (S : D.SymmetrizedForm) (i : I) (μ : X) (a b c : k)
    (h : a • 𝟙 (Free.of k (C := BlankHomCategory D μ _) (OneMorphism.F i μ)) + b • dot D k i μ +
      c • (dot D k i μ ≫ dot D k i μ) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd := S.two_le i
  obtain ⟨y, hy⟩ : ∃ y : DiagramCategory.mk (OneMorphism.F (D := D) i μ).1 ⟶
      DiagramCategory.mk (OneMorphism.F (D := D) i μ).1, y = (Generator.dot (i, -1)).hom := ⟨_, rfl⟩
  have d1 : degree S μ y = S.form (D.simpleRoot i) (D.simpleRoot i) :=
    hy ▸ KLR.Sanity.degree_generator_hom D S μ (.dot (i, -1))
  have d0 := degree_one D S μ (OneMorphism.F (D := D) i μ).1
  have d2 := degree_comp D S μ y y
  have h01 : 𝟙 _ ≠ y := fun e => by
    have := congrArg (degree S μ) e
    linarith
  have h02 : 𝟙 _ ≠ y ≫ y := fun e => by
    have := congrArg (degree S μ) e
    linarith
  have h12 : y ≠ y ≫ y := fun e => by
    have := congrArg (degree S μ) e
    linarith
  have hdot : dot D k i μ = ofDiagram (OneMorphism.F i μ) (OneMorphism.F i μ) y 1 := by
    rw [hy]
    rfl
  rw [hdot, ofDiagram_comp, id_eq_ofDiagram, mul_one] at h
  let Fi : BlankHomCategory D μ (μ - D.simpleRoot i) := OneMorphism.F i μ
  have inj : ∀ {x z : DiagramCategory.mk (OneMorphism.F (D := D) i μ).1 ⟶
      DiagramCategory.mk (OneMorphism.F (D := D) i μ).1}, x ≠ z →
      InducedCategory.homMk (X := Fi) (Y := Fi) x ≠ InducedCategory.homMk (X := Fi) (Y := Fi) z :=
    fun hxz e => hxz (congrArg (fun m : Fi ⟶ Fi => m.hom) e)
  have h' : (a • Finsupp.single (InducedCategory.homMk (X := Fi) (Y := Fi) (𝟙 _)) (1 : k) +
      b • Finsupp.single (InducedCategory.homMk (X := Fi) (Y := Fi) y) (1 : k) +
      c • Finsupp.single (InducedCategory.homMk (X := Fi) (Y := Fi) (y ≫ y)) (1 : k) :
      (Fi ⟶ Fi) →₀ k) = 0 := h
  have e0 := DFunLike.congr_fun h' (InducedCategory.homMk (X := Fi) (Y := Fi) (𝟙 _))
  have e1 := DFunLike.congr_fun h' (InducedCategory.homMk (X := Fi) (Y := Fi) y)
  have e2 := DFunLike.congr_fun h' (InducedCategory.homMk (X := Fi) (Y := Fi) (y ≫ y))
  classical
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at e0 e1 e2
  rw [Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply] at e0 e1 e2
  rw [if_pos rfl, if_neg (inj h01.symm), if_neg (inj h02.symm)] at e0
  rw [if_neg (inj h01), if_pos rfl, if_neg (inj h12.symm)] at e1
  rw [if_neg (inj h02), if_neg (inj h12), if_pos rfl] at e2
  simp only [mul_one, mul_zero, add_zero, zero_add] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

/-! ### Horizontal composition of 2-morphisms -/

variable {D}

/-- Horizontal composition is additive in the right-hand diagram. -/
theorem hcomp_add_left {μ ν ρ : X} {f f' : OneMorphism D μ ν} {g g' : OneMorphism D ν ρ}
    (a a' : TwoMorphism k g g') (b : TwoMorphism k f f') :
    TwoMorphism.hcomp (a + a') b = TwoMorphism.hcomp a b + TwoMorphism.hcomp a' b := by
  unfold TwoMorphism.hcomp
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => Finsupp.sum_add_index' (fun y => ?_) fun y s s' => ?_
  · rw [mul_zero, Finsupp.single_zero]
  · rw [mul_add, Finsupp.single_add]

/-- Horizontal composition is additive in the left-hand diagram. -/
theorem hcomp_add_right {μ ν ρ : X} {f f' : OneMorphism D μ ν} {g g' : OneMorphism D ν ρ}
    (a : TwoMorphism k g g') (b b' : TwoMorphism k f f') :
    TwoMorphism.hcomp a (b + b') = TwoMorphism.hcomp a b + TwoMorphism.hcomp a b' := by
  unfold TwoMorphism.hcomp
  refine Finsupp.sum_add_index' (fun x => ?_) fun x r r' => ?_
  · simp only [zero_mul, Finsupp.single_zero, Finsupp.sum_fun_zero]
  · rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun y _ => by rw [add_mul, Finsupp.single_add]

/-- Horizontal composition commutes with scalars in the right-hand diagram. -/
theorem hcomp_smul_left {μ ν ρ : X} {f f' : OneMorphism D μ ν} {g g' : OneMorphism D ν ρ}
    (c : k) (a : TwoMorphism k g g') (b : TwoMorphism k f f') :
    TwoMorphism.hcomp (c • a) b = c • TwoMorphism.hcomp a b := by
  unfold TwoMorphism.hcomp
  rw [Finsupp.smul_sum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.sum_smul_index' (fun y => by rw [mul_zero, Finsupp.single_zero]), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun y _ => by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Horizontal composition commutes with scalars in the left-hand diagram. -/
theorem hcomp_smul_right {μ ν ρ : X} {f f' : OneMorphism D μ ν} {g g' : OneMorphism D ν ρ}
    (c : k) (a : TwoMorphism k g g') (b : TwoMorphism k f f') :
    TwoMorphism.hcomp a (c • b) = c • TwoMorphism.hcomp a b := by
  unfold TwoMorphism.hcomp
  rw [Finsupp.smul_sum, Finsupp.sum_smul_index'
    (fun x => by simp only [zero_mul, Finsupp.single_zero, Finsupp.sum_fun_zero])]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Finsupp.smul_sum]
  exact Finsupp.sum_congr fun y _ => by
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The horizontal composite of identity 2-morphisms is the identity. -/
theorem hcomp_id_id {μ ν ρ : X} (f : OneMorphism D μ ν) (g : OneMorphism D ν ρ) :
    TwoMorphism.hcomp (𝟙 (Free.of k (C := BlankHomCategory D ν ρ) g))
      (𝟙 (Free.of k (C := BlankHomCategory D μ ν) f)) =
      𝟙 (Free.of k (C := BlankHomCategory D μ ρ) (f.comp g)) := by
  rw [id_eq_ofDiagram, id_eq_ofDiagram, id_eq_ofDiagram, ofDiagram, ofDiagram,
    KLR.Sanity.hcomp_single, mul_one]
  refine congrArg (fun x => ofDiagram (f.comp g) (f.comp g) x (1 : k)) ?_
  exact (congrArg₂ (· ≫ ·) (CategoryTheory.Functor.map_id _ _)
    (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- The interchange law on single diagrams: stacking juxtapositions is juxtaposing stackings. -/
theorem hcomp_comp_ofDiagram {μ ν ρ : X} (f f' f'' : OneMorphism D μ ν)
    (g g' g'' : OneMorphism D ν ρ) (x : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk f'.1)
    (x' : DiagramCategory.mk f'.1 ⟶ DiagramCategory.mk f''.1)
    (y : DiagramCategory.mk g.1 ⟶ DiagramCategory.mk g'.1)
    (y' : DiagramCategory.mk g'.1 ⟶ DiagramCategory.mk g''.1) (r r' s s' : k) :
    TwoMorphism.hcomp (ofDiagram g g' y s ≫ ofDiagram g' g'' y' s')
        (ofDiagram f f' x r ≫ ofDiagram f' f'' x' r') =
      TwoMorphism.hcomp (ofDiagram g g' y s) (ofDiagram f f' x r) ≫
        TwoMorphism.hcomp (ofDiagram g' g'' y' s') (ofDiagram f' f'' x' r') := by
  rw [ofDiagram_comp, ofDiagram_comp]
  simp only [ofDiagram]
  rw [KLR.Sanity.hcomp_single, KLR.Sanity.hcomp_single, KLR.Sanity.hcomp_single]
  refine Eq.trans ?_ (ofDiagram_comp D _ _ _ _ _ _ _).symm
  rw [KLR.Sanity.tensorHom_comp, mul_mul_mul_comm]
  rfl

variable (D)

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal composition of two dots, in the other order of whiskering: with `hcomp_dot_dot`
this is the interchange of a dot on the left strand and a dot on the right strand. -/
theorem hcomp_dot_dot' (i j : I) (μ : X) :
    TwoMorphism.hcomp (dot D k j (μ - D.simpleRoot i)) (dot D k i μ) =
      Bicategory.whiskerRight (B := UTilde D k) (dot D k i μ)
          (OneMorphism.F (X := X) (D := D) j (μ - D.simpleRoot i)) ≫
        Bicategory.whiskerLeft (B := UTilde D k) (OneMorphism.F (X := X) (D := D) i μ)
          (dot D k j (μ - D.simpleRoot i)) :=
  (KLR.Sanity.hcomp_dot_dot D i j μ).trans
    (Bicategory.whisker_exchange (B := UTilde D k) (dot D k i μ) (dot D k j (μ - D.simpleRoot i)))

/-! ### Composition of KL diagrams -/

/-- The KL diagram with far-left weight `L` made of the vertical strands `w` only. -/
def idDiagram (L : X) (w : Word I) : Diagram I X := ⟨L, w, w, 𝟙 _⟩

/-- The KL diagram with far-left weight `L` made of one generator. -/
def genDiagram (L : X) (g : Generator I) : Diagram I X := ⟨L, g.bottom, g.top, g.hom⟩

omit [AddCommGroup X] in
/-- `ab` is defined exactly when the bottom sequence of `a` is the top sequence of `b` and
`L_a = L_b`. -/
theorem vcomp_isSome_iff (a b : Diagram I X) :
    (Diagram.vcomp a b).isSome ↔ b.top = a.bottom ∧ a.L = b.L := by
  unfold Diagram.vcomp
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h' h⟩

omit [AddCommGroup X] in
/-- `ab` is `a` above `b`: when the sequences match and the far-left weights agree, the bottom of
`ab` is that of `b`, its top is that of `a`, and its diagram is `b` followed by `a`. -/
theorem vcomp_mk (L : X) {u v w : Word I} (x : DiagramCategory.mk v ⟶ DiagramCategory.mk w)
    (y : DiagramCategory.mk u ⟶ DiagramCategory.mk v) :
    Diagram.vcomp ⟨L, v, w, x⟩ ⟨L, u, v, y⟩ = some ⟨L, u, w, y ≫ x⟩ := by
  rw [Diagram.vcomp, dif_pos ⟨rfl, rfl⟩]
  exact congrArg (fun z => some (Diagram.mk L u w z)) (congrArg (y ≫ ·) (Category.id_comp x))

omit [AddCommGroup X] in
/-- Vertical strands below a diagram do not change it. -/
theorem vcomp_idDiagram (a : Diagram I X) : Diagram.vcomp a (idDiagram a.L a.bottom) = some a := by
  obtain ⟨L, u, v, x⟩ := a
  exact (vcomp_mk L x (𝟙 _)).trans (congrArg (fun z => some (Diagram.mk L u v z))
    (Category.id_comp x))

omit [AddCommGroup X] in
/-- Vertical strands above a diagram do not change it. -/
theorem idDiagram_vcomp (a : Diagram I X) : Diagram.vcomp (idDiagram a.L a.top) a = some a := by
  obtain ⟨L, u, v, x⟩ := a
  exact (vcomp_mk L (𝟙 _) x).trans (congrArg (fun z => some (Diagram.mk L u v z))
    (Category.comp_id x))

omit [AddCommGroup X] in
/-- The cap above the cup is a bubble, a diagram `∅ → ∅`. -/
theorem vcomp_cap_cup (L : X) (i : I) (s : ℤˣ) :
    Diagram.vcomp (genDiagram L (.cap i s)) (genDiagram L (.cup i s)) =
      some ⟨L, [], [], (Generator.cup i s).hom ≫ (Generator.cap i s).hom⟩ :=
  vcomp_mk L (Generator.cap i s).hom (Generator.cup i s).hom

omit [AddCommGroup X] in
/-- In the other order, the cup above the cap is a diagram `(i, -i) → (i, -i)`. -/
theorem vcomp_cup_cap (L : X) (i : I) (s : ℤˣ) :
    (Diagram.vcomp (genDiagram L (.cup i s)) (genDiagram L (.cap i s))).map
      (fun d => (d.bottom, d.top)) = some ([(i, s), (i, -s)], [(i, s), (i, -s)]) := by
  rw [Diagram.vcomp, dif_pos ⟨rfl, rfl⟩]
  rfl

omit [AddCommGroup X] in
/-- Strands with the same label and opposite orientations do not match. -/
theorem vcomp_idDiagram_neg (L : X) (i : I) :
    Diagram.vcomp (idDiagram L [(i, 1)]) (idDiagram L [(i, -1)]) = none := by
  rw [Diagram.vcomp, dif_neg]
  rintro ⟨h, -⟩
  simp [idDiagram] at h

/-- The far-right weight `R_b` of a KL diagram is the same along its bottom and its top. -/
theorem klPair_R_top (b : Diagram I X) : KLPair.R D ⟨b.top, b.L⟩ = KLPair.R D ⟨b.bottom, b.L⟩ := by
  obtain ⟨L, u, v, x⟩ := b
  induction x using Quot.ind with
  | _ p => exact congrArg (L + ·) (KLR.Sanity.wordWeight_eq_of_blankDiagram D p).symm

/-- `a ∘ b` is defined exactly when `L_a = R_b`. -/
theorem hcomp_isSome_iff (a b : Diagram I X) :
    (Diagram.hcomp D a b).isSome ↔ a.L = KLPair.R D ⟨b.top, b.L⟩ := by
  rw [klPair_R_top]
  unfold Diagram.hcomp KLPair.R
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd h' h⟩

/-- `a ∘ b = 0` when `L_a ≠ R_b`. -/
theorem hcomp_eq_none (a b : Diagram I X) (h : a.L ≠ KLPair.R D ⟨b.bottom, b.L⟩) :
    Diagram.hcomp D a b = none :=
  if_neg h

/-- `a ∘ b` has `b` on the left and `a` on the right, and its far-left weight is `L_b`. -/
theorem hcomp_genDiagram (L : X) (g h : Generator I) :
    Diagram.hcomp D (genDiagram (L + D.wordWeight h.bottom) g) (genDiagram L h) =
      some ⟨L, h.bottom ++ g.bottom, h.top ++ g.top, tensorHom h.hom g.hom⟩ :=
  if_pos rfl

/-- The bottom boundary of `a ∘ b` is the composite of the bottom KL pairs of `a` and `b`. -/
theorem hcomp_map_bottom (a b : Diagram I X) :
    (Diagram.hcomp D a b).map (fun d => (⟨d.bottom, d.L⟩ : KLPair I X)) =
      KLPair.hcomp D ⟨a.bottom, a.L⟩ ⟨b.bottom, b.L⟩ := by
  unfold Diagram.hcomp KLPair.hcomp KLPair.R
  split_ifs <;> rfl

variable {D} in
/-- Horizontal composition of 2-morphisms is horizontal composition of KL diagrams: for diagrams
`x : f ⇒ f'` and `y : g ⇒ g'` between composable 1-morphisms, `y ∘ x` is defined and is the
diagram of `TwoMorphism.hcomp`. -/
theorem hcomp_of_oneMorphism {μ ν ρ : X} (f f' : OneMorphism D μ ν) (g g' : OneMorphism D ν ρ)
    (x : DiagramCategory.mk f.1 ⟶ DiagramCategory.mk f'.1)
    (y : DiagramCategory.mk g.1 ⟶ DiagramCategory.mk g'.1) :
    Diagram.hcomp D ⟨ν, g.1, g'.1, y⟩ ⟨μ, f.1, f'.1, x⟩ =
      some ⟨μ, (f.comp g).1, (f'.comp g').1, tensorHom x y⟩ :=
  if_pos f.2.symm

/-! ### The `SL₃` model -/

/-- Every weight shift of a sequence lies in the root lattice of `SL₃`: `3 ∣ x₀ - x₁`. -/
theorem three_dvd_wordWeight_sl₃ (w : Word (Fin 2)) :
    (3 : ℤ) ∣ sl₃.wordWeight w 0 - sl₃.wordWeight w 1 := by
  induction w with
  | nil => simp [Matrix.RootDatum.wordWeight]
  | cons s w ih =>
    have hs : (3 : ℤ) ∣ sl₃.signedRoot s 0 - sl₃.signedRoot s 1 := by
      obtain ⟨i, e⟩ := s
      rcases Int.units_eq_one_or e with rfl | rfl <;> fin_cases i <;>
        simp [Matrix.RootDatum.signedRoot, sl₃, cA₂]
    have h : sl₃.wordWeight (s :: w) 0 - sl₃.wordWeight (s :: w) 1 =
        (sl₃.signedRoot s 0 - sl₃.signedRoot s 1) + (sl₃.wordWeight w 0 - sl₃.wordWeight w 1) := by
      simp only [Matrix.RootDatum.wordWeight, List.map_cons, List.sum_cons, Pi.add_apply]
      ring
    rw [h]
    exact dvd_add hs ih

/-- Non-example: there is no 1-morphism from the weight `0` to the fundamental weight `ω₁` of
`SL₃`, which is not in the root lattice. -/
theorem isEmpty_oneMorphism_zero_ω₁ : IsEmpty (OneMorphism sl₃ 0 ω₁) :=
  ⟨fun f => by
    have h := three_dvd_wordWeight_sl₃ f.1
    have h0 := congrFun f.2 0
    have h1 := congrFun f.2 1
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, ω₁] at h0 h1
    rw [h0, h1] at h
    norm_num at h⟩

/-- The order of composition matters: `E₁E₂` and `E₂E₁` have different sequences. -/
theorem E_comp_E_val_ne (μ : Fin 2 → ℤ) :
    ((OneMorphism.E (D := sl₃) 0 μ).comp (OneMorphism.E 1 (μ + sl₃.simpleRoot 0))).1 ≠
      ((OneMorphism.E (D := sl₃) 1 μ).comp (OneMorphism.E 0 (μ + sl₃.simpleRoot 1))).1 := by
  simp [OneMorphism.comp, OneMorphism.E]

/-- Two dots of `SL₃` side by side. Take for `b` the dot on a downward strand `1` with far-left
weight `0`, whose far-right weight is `-α₁`, and for `a` the dot on a downward strand `2` with
far-left weight `-α₁`. Then `a ∘ b` is defined, its far-left weight is `0`, and the strand of `b`
comes first: both of its sequences are `(-1, -2)`. -/
theorem hcomp_sl₃_dot_dot :
    Diagram.hcomp sl₃ (genDiagram (-sl₃.simpleRoot 0) (.dot (1, -1))) (genDiagram 0 (.dot (0, -1))) =
      some ⟨0, [(0, -1), (1, -1)], [(0, -1), (1, -1)],
        tensorHom (Generator.dot (0, -1)).hom (Generator.dot (1, -1)).hom⟩ := by
  rw [Diagram.hcomp, if_pos]
  · rfl
  · simp [genDiagram, Generator.bottom, Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot]

/-- Non-example in `SL₃`: the empty diagram with far-left weight `0` cannot be placed on the right
of an upward strand `1` with far-left weight `0`, whose far-right weight is `α₁ ≠ 0`, although the
two far-left weights agree. -/
theorem hcomp_sl₃_empty_strand :
    Diagram.hcomp sl₃ (idDiagram 0 []) (idDiagram 0 [(0, 1)]) = none := by
  rw [Diagram.hcomp, if_neg]
  intro e
  have e0 := congrFun e 0
  simp [idDiagram, Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot, sl₃, cA₂] at e0

/-! ### The grading -/

/-- The weight on the left of a piece is the far-left weight shifted by the strands on its left:
a cup to the right of a strand `(j, t)`, in a diagram with far-left weight `μ`, has the degree of
the cup at the weight `μ + t α_j`. -/
theorem degree_strand_cup (S : D.SymmetrizedForm) (μ : X) (j i : I) (t s : ℤˣ) :
    degree S μ (⟨[(j, t)], .cup i s, [], rfl, rfl⟩ :
        Slice [(j, t)] [(j, t), (i, s), (i, -s)]).hom =
      ((s : ℤ) : ℚ) * S.form (μ + (t : ℤ) • D.simpleRoot j) (D.simpleRoot i) +
        S.form (D.simpleRoot i) (D.simpleRoot i) / 2 := by
  change Multiplicative.toAdd (Multiplicative.ofAdd ((Generator.cup i s).degree S
      (μ + D.wordWeight [(j, t)])) * 1) = _
  simp only [Matrix.RootDatum.wordWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.RootDatum.signedRoot]
  simp [Generator.degree]
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num <;> ring

/-- The dot has one degree only: it lies in no other graded piece. -/
theorem eq_of_dot_mem_gradedPiece [Nontrivial k] (S : D.SymmetrizedForm) (i : I) (μ : X) (n : ℚ)
    (h : dot D k i μ ∈ TwoMorphism.gradedPiece S (OneMorphism.F i μ) (OneMorphism.F i μ) n) :
    n = S.form (D.simpleRoot i) (D.simpleRoot i) := by
  let Fi : BlankHomCategory D μ (μ - D.simpleRoot i) := OneMorphism.F i μ
  have h1 : ((Finsupp.single (InducedCategory.homMk (X := Fi) (Y := Fi) (Generator.dot (i, -1)).hom)
      (1 : k) : (Fi ⟶ Fi) →₀ k).support : Set (Fi ⟶ Fi)) ⊆
      {x | degree S μ x.hom = n} := (Finsupp.mem_supported k _).1 h
  rw [Finsupp.support_single _ one_ne_zero, Finset.coe_singleton,
    Set.singleton_subset_iff] at h1
  exact (show degree S μ (Generator.dot (i, -1)).hom = n from h1).symm.trans
    (KLR.Sanity.degree_generator_hom D S μ (.dot (i, -1)))

/-- The cup whose inner region has weight `λ = μ + s α_i` has degree `s ⟨λ, α_i⟩ - d_i`, where
`d_i = ⟨α_i, α_i⟩ / 2`. -/
theorem cup_mem_gradedPiece (S : D.SymmetrizedForm) (i : I) (s : ℤˣ) (μ : X) :
    cup D k i s μ ∈ TwoMorphism.gradedPiece S _ _
      (((s : ℤ) : ℚ) * S.form (μ + (s : ℤ) • D.simpleRoot i) (D.simpleRoot i) -
        S.form (D.simpleRoot i) (D.simpleRoot i) / 2) := by
  refine Finsupp.single_mem_supported (M := k) (R := k) (1 : k) ?_
  have h := KLR.Sanity.degree_generator_hom D S μ (.cup i s)
  refine h.trans ?_
  rfl

/-- The cap whose inner region has weight `λ = μ + s α_i` has degree `s ⟨λ, α_i⟩ - d_i`. -/
theorem cap_mem_gradedPiece (S : D.SymmetrizedForm) (i : I) (s : ℤˣ) (μ : X) :
    cap D k i s μ ∈ TwoMorphism.gradedPiece S _ _
      (((s : ℤ) : ℚ) * S.form (μ + (s : ℤ) • D.simpleRoot i) (D.simpleRoot i) -
        S.form (D.simpleRoot i) (D.simpleRoot i) / 2) := by
  refine Finsupp.single_mem_supported (M := k) (R := k) (1 : k) ?_
  have h := KLR.Sanity.degree_generator_hom D S μ (.cap i s)
  refine h.trans ?_
  rfl

/-- The 2-morphisms `f ⇒ g` are the direct sum of their graded pieces: the pieces are
independent and span. -/
theorem gradedPiece_iSupIndep_and_iSup (S : D.SymmetrizedForm) {μ ν : X}
    (f g : OneMorphism D μ ν) :
    iSupIndep (TwoMorphism.gradedPiece (k := k) S f g) ∧
      ⨆ n, TwoMorphism.gradedPiece (k := k) S f g n = ⊤ := by
  have key : ∀ {α : Type _} (d : α → ℚ),
      iSupIndep (fun n : ℚ => Finsupp.supported k k {x | d x = n}) ∧
        ⨆ n : ℚ, Finsupp.supported k k {x | d x = n} = ⊤ := by
    intro α d
    constructor
    · intro n
      have h1 : (⨆ (j : ℚ) (_ : j ≠ n), Finsupp.supported k k {x | d x = j}) =
          Finsupp.supported k k (⋃ j : {j : ℚ // j ≠ n}, {x | d x = j.1}) := by
        rw [iSup_subtype', Finsupp.supported_iUnion]
      have h2 : {x | d x = n} ∩ ⋃ j : {j : ℚ // j ≠ n}, {x | d x = j.1} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
          Set.mem_empty_iff_false, iff_false, not_and, not_exists]
        intro hx j hxj
        exact j.2 (hxj.symm.trans hx)
      rw [h1, disjoint_iff, ← Finsupp.supported_inter, h2, Finsupp.supported_empty]
    · rw [← Finsupp.supported_iUnion]
      have h3 : ⋃ n : ℚ, {x | d x = n} = Set.univ := by
        ext x
        simp
      rw [h3, Finsupp.supported_univ]
  exact key fun x : (show BlankHomCategory D μ ν from f) ⟶ (show BlankHomCategory D μ ν from g) =>
    degree S μ x.hom

/-- The grading is multiplicative for stacking: the vertical composite of 2-morphisms of degrees
`m` and `n` has degree `m + n`. -/
theorem comp_mem_gradedPiece (S : D.SymmetrizedForm) {μ ν : X} (f g h : OneMorphism D μ ν)
    (m n : ℚ) (a : TwoMorphism k f g) (b : TwoMorphism k g h)
    (ha : a ∈ TwoMorphism.gradedPiece S f g m) (hb : b ∈ TwoMorphism.gradedPiece S g h n) :
    a ≫ b ∈ TwoMorphism.gradedPiece S f h (m + n) := by
  have ha' := (Finsupp.mem_supported k _).1 ha
  have hb' := (Finsupp.mem_supported k _).1 hb
  show (Finsupp.sum a fun x r => Finsupp.sum b fun y s => Finsupp.single (x ≫ y) (r * s)) ∈ _
  refine Submodule.finsuppSum_mem k _ _ _ fun x hx =>
    Submodule.finsuppSum_mem k _ _ _ fun y hy => ?_
  refine Finsupp.single_mem_supported (M := k) (R := k) _ ?_
  have hx' : degree S μ x.hom = m := ha' (Finsupp.mem_support_iff.2 hx)
  have hy' : degree S μ y.hom = n := hb' (Finsupp.mem_support_iff.2 hy)
  exact (degree_comp D S μ x.hom y.hom).trans (by rw [hx', hy'])

/-- The degree of a slice is that of its piece at the weight left of the piece. -/
theorem degree_slice (S : D.SymmetrizedForm) (L : X) {v w : Word I} (s : Slice v w) :
    degree S L s.hom = s.gen.degree S (L + D.wordWeight s.left) := by
  change Multiplicative.toAdd (Multiplicative.ofAdd _ * 1) = _
  rw [mul_one, toAdd_ofAdd]

/-- Strands added on the two sides keep the degree: only the weight at the left edge of the
diagram moves by the weight of the strands added left of it. -/
theorem degree_whisker (S : D.SymmetrizedForm) (L : X) (l r : Word I) (F : Word I → Word I)
    (hF : ∀ w, F w = l ++ w ++ r) {v w : Word I}
    (x : DiagramCategory.mk v ⟶ DiagramCategory.mk w) :
    degree S L (v := F v) (w := F w) ((whisker l r F hF).map x) =
      degree S (L + D.wordWeight l) x := by
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (isotopy (I := I))).map_surjective x
  change Quiver.Path v w at p
  induction p with
  | nil =>
    change degree S L (𝟙 (DiagramCategory.mk (F v))) = degree S _ (𝟙 (DiagramCategory.mk v))
    rw [degree_one, degree_one]
  | @cons b c p s ih =>
    change degree S L (v := F v) (w := F c) ((whisker l r F hF).map (CategoryStruct.comp
        (Y := DiagramCategory.mk b) ((CategoryTheory.Quotient.functor _).map p) s.hom)) =
      degree S (L + D.wordWeight l) (CategoryStruct.comp
        (Y := DiagramCategory.mk b) ((CategoryTheory.Quotient.functor _).map p) s.hom)
    refine (congrArg (degree S L (v := F v) (w := F c))
      ((whisker l r F hF).map_comp _ _)).trans ?_
    refine (degree_comp D S L (v := F b) _ _).trans
      ((congrArg₂ (· + ·) ih ?_).trans (degree_comp D S _ _ _).symm)
    refine (congrArg (degree S L (v := F b) (w := F c)) (whisker_map_slice l r F hF s)).trans ?_
    refine (degree_slice D S L _).trans (Eq.trans ?_ (degree_slice D S _ s).symm)
    simp only [Slice.whisker, Matrix.RootDatum.wordWeight_append, add_assoc]

/-- The degree is additive under juxtaposition, the right factor being read in the region right
of the left one: horizontal composition respects the grading. -/
theorem degree_tensorHom (S : D.SymmetrizedForm) (L : X) {v v' w w' : Word I}
    (x : DiagramCategory.mk v ⟶ DiagramCategory.mk v')
    (y : DiagramCategory.mk w ⟶ DiagramCategory.mk w') :
    degree S L (tensorHom x y) = degree S L x + degree S (L + D.wordWeight v') y := by
  refine (degree_comp D S L (v := v' ++ w) _ _).trans ?_
  exact congrArg₂ (· + ·)
    ((degree_whisker D S L _ _ _ _ x).trans
      (congrArg (fun μ => degree S μ x) (add_zero L)))
    (degree_whisker D S L _ _ _ _ y)

/-- Horizontal composites of homogeneous 2-morphisms are homogeneous, of the sum of the degrees. -/
theorem hcomp_mem_gradedPiece (S : D.SymmetrizedForm) {μ ν ρ : X} {f f' : OneMorphism D μ ν}
    {g g' : OneMorphism D ν ρ} (m n : ℚ) (a : TwoMorphism k g g') (b : TwoMorphism k f f')
    (ha : a ∈ TwoMorphism.gradedPiece S g g' m) (hb : b ∈ TwoMorphism.gradedPiece S f f' n) :
    TwoMorphism.hcomp a b ∈ TwoMorphism.gradedPiece S (f.comp g) (f'.comp g') (n + m) := by
  have ha' := (Finsupp.mem_supported k _).1 ha
  have hb' := (Finsupp.mem_supported k _).1 hb
  refine Submodule.finsuppSum_mem k _ _ _ fun x hx =>
    Submodule.finsuppSum_mem k _ _ _ fun y hy => ?_
  refine Finsupp.single_mem_supported (M := k) (R := k) _ ?_
  have hx' : degree S μ x.hom = n := hb' (Finsupp.mem_support_iff.2 hx)
  have hy' : degree S ν y.hom = m := ha' (Finsupp.mem_support_iff.2 hy)
  exact (degree_tensorHom D S μ x.hom y.hom).trans
    ((congrArg (fun z => degree S μ x.hom + degree S z y.hom) f'.2).trans
      (congrArg₂ (· + ·) hx' hy'))

/-- A cup with `u` put left of it and `v` right of it is read at the weight right of `u`. -/
theorem degree_whisker_cup (S : D.SymmetrizedForm) (L : X) (i : I) (u v : Word I) :
    degree S L (v := u ++ ([] : Word I) ++ v) (w := u ++ [(i, 1), (i, -1)] ++ v)
        ((whisker u v (fun w => u ++ w ++ v) fun _ => rfl).map (Generator.cup i 1).hom) =
      (Generator.cup i 1).degree S (L + D.wordWeight u) :=
  (degree_whisker D S L u v (fun w => u ++ w ++ v) (fun _ => rfl) _).trans
    ((degree_slice D S _ _).trans (congrArg (fun μ => (Generator.cup i 1).degree S μ)
      (add_zero (L + D.wordWeight u))))

/-- The dot on a downward strand, bent upward with a cup and a cap, is a
diagram of degree `2 dᵢ`, as the dot on a downward strand is. -/
theorem degree_upward_dot (S : D.SymmetrizedForm) (L : X) (i : I) :
    degree S L
      ((⟨[], .cup i 1, [(i, 1)], rfl, rfl⟩ : Slice [(i, 1)] [(i, 1), (i, -1), (i, 1)]).hom ≫
        (⟨[(i, 1)], .dot (i, -1), [(i, 1)], rfl, rfl⟩ :
          Slice [(i, 1), (i, -1), (i, 1)] [(i, 1), (i, -1), (i, 1)]).hom ≫
        (⟨[(i, 1)], .cap i (-1), [], rfl, rfl⟩ : Slice [(i, 1), (i, -1), (i, 1)] [(i, 1)]).hom) =
      S.form (D.simpleRoot i) (D.simpleRoot i) := by
  simp only [degree_comp, degree_slice]
  simp only [Matrix.RootDatum.wordWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.RootDatum.signedRoot]
  simp [Generator.degree]
  ring

/-- The downward crossing, bent upward with two cups and two caps, is a diagram of degree
`-(αᵢ, αⱼ)`. -/
theorem degree_upward_crossing (S : D.SymmetrizedForm) (L : X) (i j : I) :
    degree S L
      ((⟨[], .cup j 1, [(i, 1), (j, 1)], rfl, rfl⟩ :
          Slice [(i, 1), (j, 1)] [(j, 1), (j, -1), (i, 1), (j, 1)]).hom ≫
        (⟨[(j, 1)], .cup i 1, [(j, -1), (i, 1), (j, 1)], rfl, rfl⟩ :
          Slice [(j, 1), (j, -1), (i, 1), (j, 1)]
            [(j, 1), (i, 1), (i, -1), (j, -1), (i, 1), (j, 1)]).hom ≫
        (⟨[(j, 1), (i, 1)], .crossing (i, -1) (j, -1), [(i, 1), (j, 1)], rfl, rfl⟩ :
          Slice [(j, 1), (i, 1), (i, -1), (j, -1), (i, 1), (j, 1)]
            [(j, 1), (i, 1), (j, -1), (i, -1), (i, 1), (j, 1)]).hom ≫
        (⟨[(j, 1), (i, 1), (j, -1)], .cap i (-1), [(j, 1)], rfl, rfl⟩ :
          Slice [(j, 1), (i, 1), (j, -1), (i, -1), (i, 1), (j, 1)]
            [(j, 1), (i, 1), (j, -1), (j, 1)]).hom ≫
        (⟨[(j, 1), (i, 1)], .cap j (-1), [], rfl, rfl⟩ :
          Slice [(j, 1), (i, 1), (j, -1), (j, 1)] [(j, 1), (i, 1)]).hom) =
      -S.form (D.simpleRoot i) (D.simpleRoot j) := by
  simp only [degree_comp, degree_slice]
  simp only [Matrix.RootDatum.wordWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.RootDatum.signedRoot]
  simp [Generator.degree]
  linear_combination S.symm (D.simpleRoot j) (D.simpleRoot i)

/-- The downward crossing, bent with a cup and a cap into one of an upward strand with a
downward one, is a diagram of degree `0`. -/
theorem degree_sideways_crossing (S : D.SymmetrizedForm) (L : X) (i j : I) :
    degree S L
      ((⟨[(i, 1), (j, -1)], .cup i (-1), [], rfl, rfl⟩ :
          Slice [(i, 1), (j, -1)] [(i, 1), (j, -1), (i, -1), (i, 1)]).hom ≫
        (⟨[(i, 1)], .crossing (j, -1) (i, -1), [(i, 1)], rfl, rfl⟩ :
          Slice [(i, 1), (j, -1), (i, -1), (i, 1)] [(i, 1), (i, -1), (j, -1), (i, 1)]).hom ≫
        (⟨[], .cap i 1, [(j, -1), (i, 1)], rfl, rfl⟩ :
          Slice [(i, 1), (i, -1), (j, -1), (i, 1)] [(j, -1), (i, 1)]).hom) = 0 := by
  simp only [degree_comp, degree_slice]
  simp only [Matrix.RootDatum.wordWeight, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Matrix.RootDatum.signedRoot]
  simp [Generator.degree]
  ring

end KLR.UTildeSanity

namespace KLR.WeightSanity

variable {I : Type*} {C : Matrix I I ℤ}
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : C.RootDatum X Y)

/-- The root of a letter of `±Γ`: an upward strand coloured `i` carries the simple root `α_i`. -/
theorem signedRoot_one (i : I) : D.signedRoot (i, 1) = D.simpleRoot i := by
  simp [Matrix.RootDatum.signedRoot]

/-- A downward strand coloured `i` carries `α_{-i} = -α_i`; a root that forgot the sign of its
letter would give `α_i` here. -/
theorem signedRoot_neg_one (i : I) : D.signedRoot (i, -1) = -D.simpleRoot i := by
  simp [Matrix.RootDatum.signedRoot]

/-- The roots of the two letters over one colour cancel: `α_i + α_{-i} = 0`, the weight of a cup
or a cap. -/
theorem signedRoot_add_signedRoot_neg (i : I) (s : ℤˣ) :
    D.signedRoot (i, s) + D.signedRoot (i, -s) = 0 := by
  simp [Matrix.RootDatum.signedRoot]

/-- The empty sequence has weight `0`. -/
theorem wordWeight_nil : D.wordWeight ([] : Word I) = 0 := by
  simp [Matrix.RootDatum.wordWeight]

/-- The weight of a sequence adds the root of each letter, `wt(s w) = α_s + wt(w)`; with
`wordWeight_nil` this determines the weight, with its sign: the weight of `(i)` is `α_i`, the
difference `R - L` of the source, not `L - R`. -/
theorem wordWeight_cons (s : I × ℤˣ) (w : Word I) :
    D.wordWeight (s :: w) = D.signedRoot s + D.wordWeight w := by
  simp [Matrix.RootDatum.wordWeight]

/-- The weight of `E_i F_j`, the sequence `(i, -j)`, is `α_i - α_j`. -/
theorem wordWeight_pair (i j : I) :
    D.wordWeight [(i, 1), (j, -1)] = D.simpleRoot i - D.simpleRoot j := by
  simp [Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot, sub_eq_add_neg]

end KLR.WeightSanity

namespace KLR.TwoMorphismSanity

variable {I : Type*} {C : Matrix I I ℤ}
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : C.RootDatum X Y}
variable {k : Type*} [CommRing k]

/-- The number of elementary diagrams of a KL diagram, as a functor to the additive monoid `ℕ`:
the identifications of KL diagrams exchange two distant elementary diagrams and keep their
number. -/
def lengthFunctor (I : Type*) : DiagramCategory I ⥤ SingleObj (Multiplicative ℕ) :=
  CategoryTheory.Quotient.lift _ (Paths.lift
    { obj := fun _ => SingleObj.star _
      map := fun {_ _} _ => Multiplicative.ofAdd 1 })
    (by
      intro x y p q hpq
      induction hpq with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | comp _ _ ih ih' => rw [Functor.map_comp, Functor.map_comp, ih, ih']
      | exchange => rfl)

/-- An elementary diagram counts once. -/
theorem lengthFunctor_map_hom {w w' : Word I} (s : Slice w w') :
    (lengthFunctor I).map s.hom = Multiplicative.ofAdd 1 :=
  rfl

/-- The zigzag `E_i → E_i`, a cup to the left of the strand followed by a cap, is not the
identity strand: KL diagrams are not taken up to the isotopies that cancel critical points. -/
theorem zigzag_ne_id (i : I) :
    (Sanity.cupLeft i).hom ≫ (Sanity.capRight i).hom ≠ 𝟙 (DiagramCategory.mk [(i, 1)]) := by
  intro h
  have h1 := congrArg (lengthFunctor I).map h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, lengthFunctor_map_hom,
    lengthFunctor_map_hom] at h1
  have h2 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative ℕ) = 1 := h1
  exact absurd h2 (by decide)

/-- A dot on a strand is not the strand without dot. -/
theorem dot_hom_ne_id (i : I) :
    (Generator.dot (i, -1)).hom ≠ 𝟙 (DiagramCategory.mk [(i, -1)]) := by
  intro h
  have h1 := congrArg (lengthFunctor I).map h
  rw [Generator.hom, lengthFunctor_map_hom] at h1
  have h2 : (Multiplicative.ofAdd 1 : Multiplicative ℕ) = 1 :=
    h1.trans ((lengthFunctor I).map_id _)
  exact absurd h2 (by decide)

/-- The 2-morphisms between two 1-morphisms are the formal linear combinations of KL diagrams,
not the diagrams themselves: over the zero ring any two of them are equal. -/
theorem subsingleton_twoMorphism [Subsingleton k] {μ ν : X} (f g : OneMorphism D μ ν) :
    Subsingleton (TwoMorphism k f g) :=
  inferInstanceAs (Subsingleton (@Quiver.Hom (BlankHomCategory D μ ν) _ f g →₀ k))

/-- Over a non-trivial ring the strand with a dot and the strand without are different
2-morphisms `F_i ⇒ F_i`. -/
theorem dot_ne_id [Nontrivial k] (i : I) (μ : X) :
    dot D k i μ ≠ 𝟙 (Free.of k (C := BlankHomCategory D μ (μ - D.simpleRoot i))
      (OneMorphism.F i μ)) := by
  intro h
  have h1 : (Finsupp.single (InducedCategory.homMk (Generator.dot (i, -1)).hom) (1 : k) :
      @Quiver.Hom (BlankHomCategory D μ (μ - D.simpleRoot i)) _ (OneMorphism.F i μ)
        (OneMorphism.F i μ) →₀ k) = Finsupp.single (𝟙 _) 1 := h
  have h2 := (Finsupp.single_eq_single_iff _ _ _ _).1 h1
  rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
  · have h4 := congrArg InducedCategory.Hom.hom h3
    exact dot_hom_ne_id i h4
  · exact one_ne_zero h3

/-- A strand added on the left of a slice is a strand of the slice left of its piece, a strand
added on the right one right of its piece. -/
theorem whiskerLeft_whiskerRight_dot (i j : I) :
    (DiagramCategory.whiskerLeft [(i, -1)]).map (Generator.dot (j, -1)).hom =
        (UTildeSanity.dotRight i j).hom ∧
      (DiagramCategory.whiskerRight [(j, -1)]).map (Generator.dot (i, -1)).hom =
        (UTildeSanity.dotLeft i j).hom :=
  ⟨whisker_map_slice _ _ _ _ _, whisker_map_slice _ _ _ _ _⟩

/-- `whisker` adds `u` at the far left and `v` at the far right, and leaves the piece alone. -/
theorem whisker_dot (i : I) (u v : Word I) :
    (whisker u v (fun w => u ++ w ++ v) fun _ => rfl).map (Generator.dot (i, -1)).hom =
      (⟨u, .dot (i, -1), v, rfl, rfl⟩ :
        Slice (u ++ [(i, -1)] ++ v) (u ++ [(i, -1)] ++ v)).hom :=
  (whisker_map_slice _ _ _ _ _).trans (by simp [Slice.whisker, Slice.hom]; rfl)

/-- A whiskered slice carries its piece along. -/
theorem slice_whisker_gen (i : I) (u v : Word I) :
    (Slice.whisker u v (⟨[], .dot (i, -1), [], rfl, rfl⟩ : Slice [(i, -1)] [(i, -1)]) rfl rfl).gen =
      .dot (i, -1) :=
  rfl

/-- The functor `whisker u v` can be formed on the sequences `u w v`, and there a dot lands with
`u` left of it and `v` right of it. -/
theorem whisker_places (a : I × ℤˣ) (u v : Word I) :
    ∃ hF, (whisker u v (fun w => u ++ w ++ v) hF).map (Generator.dot a).hom =
      (⟨u, .dot a, v, rfl, rfl⟩ : Slice (u ++ [a] ++ v) (u ++ [a] ++ v)).hom :=
  ⟨fun _ => rfl, (whisker_map_slice _ _ _ _ _).trans (by simp [Slice.whisker, Slice.hom]; rfl)⟩

/-- Whiskering a lone dot by `u` and `v` gives a slice on `u a v` with `u` left of the dot and
`v` right of it. -/
theorem slice_whisker_places (a : I × ℤˣ) (u v : Word I) :
    (Slice.whisker u v (⟨[], .dot a, [], rfl, rfl⟩ : Slice [a] [a])
        (v' := u ++ [a] ++ v) (w' := u ++ [a] ++ v) rfl rfl).left = u ∧
      (Slice.whisker u v (⟨[], .dot a, [], rfl, rfl⟩ : Slice [a] [a])
        (v' := u ++ [a] ++ v) (w' := u ++ [a] ++ v) rfl rfl).right = v :=
  ⟨List.append_nil u, List.nil_append v⟩

/-- Whiskering in the hom categories concatenates the sequences, the left factor first. -/
theorem blankWhisker_obj {μ ν ρ : X} (f : OneMorphism D μ ν) (g : OneMorphism D ν ρ) :
    ((BlankHomCategory.whiskerLeft f).obj g).1 = f.1 ++ g.1 ∧
      ((BlankHomCategory.whiskerRight g).obj f).1 = f.1 ++ g.1 :=
  ⟨rfl, rfl⟩

/-- Whiskering `F_j` with `E_i` on its left and `E_i` with `F_j` on its right both give `E_i F_j`,
never `F_j E_i`. -/
theorem blankWhisker_obj_E_F (i j : I) (μ : X) :
    ((BlankHomCategory.whiskerLeft (OneMorphism.E (D := D) i μ)).obj
        (OneMorphism.F j (μ + D.simpleRoot i))).1 = [(i, 1), (j, -1)] ∧
      ((BlankHomCategory.whiskerRight (OneMorphism.F (D := D) j (μ + D.simpleRoot i))).obj
        (OneMorphism.E i μ)).1 = [(i, 1), (j, -1)] :=
  ⟨rfl, rfl⟩

/-- A dot on `F_j` whiskered with `F_i` on the left sits on the right strand of `F_i F_j`, a dot
on `F_i` whiskered with `F_j` on the right on the left one. -/
theorem blankWhisker_map_dot (i j : I) (μ : X) :
    ((BlankHomCategory.whiskerLeft (OneMorphism.F (D := D) i μ)).map
        (InducedCategory.homMk (Generator.dot (j, -1)).hom :
          @Quiver.Hom (BlankHomCategory D _ _) _ (OneMorphism.F (D := D) j (μ - D.simpleRoot i))
            (OneMorphism.F j _))).hom =
        (UTildeSanity.dotRight i j).hom ∧
      ((BlankHomCategory.whiskerRight (OneMorphism.F (D := D) j (μ - D.simpleRoot i))).map
        (InducedCategory.homMk (Generator.dot (i, -1)).hom :
          @Quiver.Hom (BlankHomCategory D _ _) _ (OneMorphism.F (D := D) i μ)
            (OneMorphism.F i μ))).hom =
        (UTildeSanity.dotLeft i j).hom :=
  whiskerLeft_whiskerRight_dot i j

/-- The morphisms of the hom category form a `k`-module in which a dot is not zero. -/
theorem homCategory_dot_ne_zero [Nontrivial k] (i : I) (μ : X) :
    ∃ f : HomCategory D k μ (μ - D.simpleRoot i), ∃ x : f ⟶ f, x ≠ 0 :=
  ⟨Free.of k (OneMorphism.F i μ), dot D k i μ, Sanity.dot_ne_zero D i μ⟩

/-- Isotopic diagrams have the same number of elementary pieces: none of the isotopies cancels or
creates a critical point. -/
theorem isotopy_length {v w : Paths (Word I)} {p q : v ⟶ w} (h : Isotopy p q) :
    Quiver.Path.length p = Quiver.Path.length q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' =>
    exact (Quiver.Path.length_comp _ _).trans
      ((congrArg₂ (· + ·) ih ih').trans (Quiver.Path.length_comp _ _).symm)
  | exchange => rfl

/-- Isotopy is an equivalence and may be applied inside a diagram: the identification itself and
not only a single exchange. -/
theorem isotopy_equivalence (v w : Paths (Word I)) :
    Equivalence (fun p q : v ⟶ w => Isotopy p q) :=
  ⟨fun p => .refl p, .symm, .trans⟩

/-- Two dots on different strands are isotopic in either order of heights. -/
theorem isotopy_dots (i j : I) :
    Isotopy ((Paths.of (Word I)).map (UTildeSanity.dotLeft i j) ≫
        (Paths.of (Word I)).map (UTildeSanity.dotRight i j))
      ((Paths.of (Word I)).map (UTildeSanity.dotRight i j) ≫
        (Paths.of (Word I)).map (UTildeSanity.dotLeft i j)) :=
  Isotopy.exchange [] [] [] (.dot (i, -1)) (.dot (j, -1)) _ _ _ _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- The degree functor sends two stacked dots to twice the square length of their colour. -/
theorem degreeFunctor_dot_dot (S : D.SymmetrizedForm) (L : X) (i : I) :
    (degreeFunctor S L).map ((Generator.dot (i, -1)).hom ≫ (Generator.dot (i, -1)).hom) =
      Multiplicative.ofAdd (2 * S.form (D.simpleRoot i) (D.simpleRoot i)) := by
  change (Multiplicative.ofAdd (S.form (D.simpleRoot i) (D.simpleRoot i)) *
    (Multiplicative.ofAdd (S.form (D.simpleRoot i) (D.simpleRoot i)) * 1) : Multiplicative ℚ) = _
  rw [mul_one, ← ofAdd_add, two_mul]

/-- The multiset of elementary pieces of a list of slices, as a functor. -/
def pieces (I : Type*) : Paths (Word I) ⥤ SingleObj (Multiplicative (Multiset (Generator I))) :=
  Paths.lift
    { obj := fun _ => SingleObj.star _
      map := fun {_ _} s => Multiplicative.ofAdd {s.gen} }

/-- Isotopic lists of slices consist of the same pieces. -/
theorem isotopy_pieces {v w : Paths (Word I)} {p q : v ⟶ w} (h : Isotopy p q) :
    (pieces I).map p = (pieces I).map q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => rw [Functor.map_comp, Functor.map_comp, ih, ih']
  | exchange l m r g h a b c d ha hb hc hd =>
    change Multiplicative.ofAdd ({b.gen} : Multiset _) * (Multiplicative.ofAdd {a.gen} * 1) =
      Multiplicative.ofAdd ({d.gen} : Multiset _) * (Multiplicative.ofAdd {c.gen} * 1)
    rw [ha.2.1, hb.2.1, hc.2.1, hd.2.1, mul_one, mul_one, mul_comm]

/-- The pitchfork: a cup right of an upward strand and then a crossing, against the cup left of
the strand and then the other crossing. The critical point may not slide through the crossing. -/
theorem pitchfork_not_isotopy (i j : I) :
    ¬ Isotopy
      ((Paths.of (Word I)).map
          (⟨[(j, 1)], .cup i 1, [], rfl, rfl⟩ : Slice [(j, 1)] [(j, 1), (i, 1), (i, -1)]) ≫
        (Paths.of (Word I)).map
          (⟨[], .crossing (j, 1) (i, 1), [(i, -1)], rfl, rfl⟩ :
            Slice [(j, 1), (i, 1), (i, -1)] [(i, 1), (j, 1), (i, -1)]))
      ((Paths.of (Word I)).map
          (⟨[], .cup i 1, [(j, 1)], rfl, rfl⟩ : Slice [(j, 1)] [(i, 1), (i, -1), (j, 1)]) ≫
        (Paths.of (Word I)).map
          (⟨[(i, 1)], .crossing (i, -1) (j, 1), [], rfl, rfl⟩ :
            Slice [(i, 1), (i, -1), (j, 1)] [(i, 1), (j, 1), (i, -1)])) := by
  intro h
  have h2 : Multiplicative.ofAdd ({.crossing (j, 1) (i, 1)} : Multiset (Generator I)) *
        (Multiplicative.ofAdd {.cup i 1} * 1) =
      Multiplicative.ofAdd ({.crossing (i, -1) (j, 1)} : Multiset (Generator I)) *
        (Multiplicative.ofAdd {.cup i 1} * 1) := isotopy_pieces h
  have h3 := Multiset.singleton_inj.1 (Multiplicative.ofAdd.injective (mul_right_cancel h2))
  have h4 : (1 : ℤˣ) = -1 := congrArg Prod.snd (Generator.crossing.inj h3).1
  exact absurd h4 (by decide)

end KLR.TwoMorphismSanity

/-! ### Pieces on strands of every orientation -/

namespace KLR.OrientationSanity

open KLR.Sanity KLR.UTildeSanity KLR.TwoMorphismSanity

variable {I : Type*} {C : Matrix I I ℤ}
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : C.RootDatum X Y}

/-- A dot on the middle, downward strand of a zigzag. -/
def dotMiddle (i : I) : Slice [(i, 1), (i, -1), (i, 1)] [(i, 1), (i, -1), (i, 1)] :=
  ⟨[(i, 1)], .dot (i, -1), [(i, 1)], rfl, rfl⟩

/-- A dot on an upward strand is a diagram of its own, `E_i → E_i`: it is not the dot on a
downward strand bent up with a cup and a cap, which has two critical points. -/
theorem dot_up_ne_bent (i : I) :
    (Generator.dot (i, (1 : ℤˣ))).hom ≠
      (cupLeft i).hom ≫ (dotMiddle i).hom ≫ (capRight i).hom := by
  intro h
  have h1 : (Multiplicative.ofAdd 1 : Multiplicative ℕ) =
      Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 :=
    congrArg (lengthFunctor I).map h
  exact absurd h1 (by decide)

/-- A dot has degree `(α_i, α_i)` whichever way its strand points. -/
theorem degree_dot_piece (S : D.SymmetrizedForm) (μ : X) (i : I) (s : ℤˣ) :
    degree S μ (Generator.dot (i, s)).hom = S.form (D.simpleRoot i) (D.simpleRoot i) :=
  Sanity.degree_generator_hom D S μ _

/-- The upward crossing joins `E_i E_j` to `E_j E_i` by one piece, without a cup or a cap, and has
the degree `-(α_i, α_j)` of the downward crossing. -/
theorem crossing_up (S : D.SymmetrizedForm) (μ : X) (i j : I) :
    (Generator.crossing (i, (1 : ℤˣ)) (j, 1)).bottom = [(i, 1), (j, 1)] ∧
      (Generator.crossing (i, (1 : ℤˣ)) (j, 1)).top = [(j, 1), (i, 1)] ∧
      degree S μ (Generator.crossing (i, (1 : ℤˣ)) (j, 1)).hom =
        -S.form (D.simpleRoot i) (D.simpleRoot j) :=
  ⟨rfl, rfl, (Sanity.degree_generator_hom D S μ _).trans (by simp [Generator.degree])⟩

/-- A crossing of opposite strands, of equal or different colours, has degree `0`: the degree of
the bent downward crossing with the same boundary (`UTildeSanity.degree_sideways_crossing`). -/
theorem degree_crossing_opposite (S : D.SymmetrizedForm) (μ : X) (i j : I) (s : ℤˣ) :
    degree S μ (Generator.crossing (i, s) (j, -s)).hom = 0 := by
  refine (Sanity.degree_generator_hom D S μ _).trans ?_
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Generator.degree]

end KLR.OrientationSanity

/-! ### Boundaries, forbidden moves and the categories of diagrams -/

namespace KLR.PieceSanity

open KLR.UTildeSanity KLR.TwoMorphismSanity KLRDiagramRouteModels

variable {I : Type*} {C : Matrix I I ℤ}
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : C.RootDatum X Y) {k : Type*} [CommRing k]

/-- A cap closes the cup of its colour and orientation to a bubble: the lower edge of the one is
the upper edge of the other. -/
theorem cap_bottom_eq_cup_top (i : I) (s : ℤˣ) :
    (Generator.cap i s).bottom = (Generator.cup i s).top :=
  rfl

/-- The slices are the blank diagrams with one piece; the others are stacks of several. -/
theorem nonempty_slice_equiv (v w : Word I) :
    Nonempty (Slice v w ≃ {p : BlankDiagram v w // p.length = 1}) := by
  refine ⟨Equiv.ofBijective (fun s => ⟨Quiver.Path.nil.cons s, rfl⟩) ⟨fun s t h => ?_, ?_⟩⟩
  · exact eq_of_heq (Quiver.Path.cons.inj (congrArg Subtype.val h)).2.2
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact absurd hp (by simp)
    | cons p s =>
      cases p with
      | nil => exact ⟨s, rfl⟩
      | cons p t => exact absurd hp (by simp)

/-- A strand with two dots and a bubble are stacks of two slices, and neither is one slice. -/
theorem slice_hom_ne_two_dots_and_bubble (i : I) :
    (∀ s : Slice [(i, (1 : ℤˣ))] [(i, 1)],
        s.hom ≠ (Generator.dot (i, 1)).hom ≫ (Generator.dot (i, 1)).hom) ∧
      ∀ s : Slice ([] : Word I) [], s.hom ≠ (Generator.cup i 1).hom ≫ (Generator.cap i 1).hom := by
  have h : ∀ {n : Multiplicative ℕ}, n = Multiplicative.ofAdd 1 →
      n ≠ Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := by
    rintro _ rfl
    decide
  exact ⟨fun s e => h rfl (congrArg (lengthFunctor I).map e),
    fun s e => h rfl (congrArg (lengthFunctor I).map e)⟩

/-- The piece of a slice may have strands on both sides: a dot on the middle one of three. -/
theorem exists_slice_dot_middle :
    ∃ s : Slice ([(0, 1), (1, 1), (2, 1)] : Word (Fin 3)) [(0, 1), (1, 1), (2, 1)],
      s.gen = .dot (1, 1) :=
  ⟨⟨[(0, 1)], .dot (1, 1), [(2, 1)], rfl, rfl⟩, rfl⟩

/-- Two strands may end at a height or begin there, so a slice changes the number of strands by
two or not at all. -/
theorem slice_length {v w : Word I} (s : Slice v w) :
    w.length = v.length ∨ w.length = v.length + 2 ∨ v.length = w.length + 2 := by
  obtain ⟨l, g, r, rfl, rfl⟩ := s
  cases g <;> simp [Generator.bottom, Generator.top] <;> omega

/-- A cup opens upwards: the one slice from the empty line to the ends `(i, -i)` is the cup, with
no strand beside it. -/
theorem slice_cup_unique (i : I) (s : ℤˣ) (t : Slice ([] : Word I) [(i, s), (i, -s)]) :
    t.left = [] ∧ t.gen = .cup i s ∧ t.right = [] := by
  obtain ⟨l, g, r, hb, ht⟩ := t
  change l = [] ∧ g = .cup i s ∧ r = []
  cases g <;> simp_all [Generator.bottom, Generator.top]

/-- The strands beside a piece keep their sides: of three strands, a dot on the middle one has the
first on its left and the third on its right. -/
theorem slice_dot_middle_sides
    (s : Slice ([(0, 1), (1, 1), (2, 1)] : Word (Fin 3)) [(0, 1), (1, 1), (2, 1)])
    (h : s.gen = .dot (1, 1)) : s.left = [(0, 1)] ∧ s.right = [(2, 1)] := by
  obtain ⟨l, g, r, hb, ht⟩ := s
  obtain rfl : g = .dot (1, 1) := h
  change l = [(0, 1)] ∧ r = [(2, 1)]
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp_all [Generator.bottom, Generator.top]

/-- A slice holds one piece: two crossings of separate pairs of strands take two slices. -/
theorem isEmpty_slice_two_crossings :
    IsEmpty (Slice ([(0, 1), (1, 1), (2, 1), (3, 1)] : Word (Fin 4))
      [(1, 1), (0, 1), (3, 1), (2, 1)]) := by
  refine ⟨fun ⟨l, g, r, hb, ht⟩ => ?_⟩
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, l⟩⟩⟩⟩ <;>
    rcases g with g | ⟨g, g'⟩ | ⟨i, s⟩ | ⟨i, s⟩ <;>
    simp_all [Generator.bottom, Generator.top]

/-- An upward strand may carry a dot: there is a slice `E_i → E_i`. -/
theorem nonempty_slice_dot_up (i : I) : Nonempty (Slice [(i, (1 : ℤˣ))] [(i, 1)]) :=
  ⟨⟨[], .dot (i, 1), [], rfl, rfl⟩⟩

/-- The empty picture is a blank diagram, and a bubble is one with the same, empty, boundary. -/
theorem nonempty_blankDiagram_nil :
    Nonempty (BlankDiagram ([] : Word I) []) :=
  ⟨Quiver.Path.nil⟩

/-- Dots on two strands are identified in either order of heights. -/
theorem isotopy_exchange_dots (i j : I) :
    isotopy ((Paths.of (Word I)).map (dotLeft i j) ≫ (Paths.of (Word I)).map (dotRight i j))
      ((Paths.of (Word I)).map (dotRight i j) ≫ (Paths.of (Word I)).map (dotLeft i j)) :=
  isotopy_dots i j

/-- The elementary pieces of a diagram with their multiplicities, forgetting their places. -/
def pieceFunctor (I : Type*) :
    DiagramCategory I ⥤ SingleObj (Multiplicative (Multiset (Generator I))) :=
  CategoryTheory.Quotient.lift _ (Paths.lift
    { obj := fun _ => SingleObj.star _
      map := fun {_ _} s => Multiplicative.ofAdd ({s.gen} : Multiset (Generator I)) })
    (by
      intro x y p q hpq
      induction hpq with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | comp _ _ ih ih' => rw [Functor.map_comp, Functor.map_comp, ih, ih']
      | exchange l m r g h a b c d ha hb hc hd =>
        obtain ⟨-, hag, -⟩ := ha
        obtain ⟨-, hbg, -⟩ := hb
        obtain ⟨-, hcg, -⟩ := hc
        obtain ⟨-, hdg, -⟩ := hd
        change Multiplicative.ofAdd ({b.gen} : Multiset (Generator I)) *
            (Multiplicative.ofAdd ({a.gen} : Multiset (Generator I)) * 1) =
          Multiplicative.ofAdd ({d.gen} : Multiset (Generator I)) *
            (Multiplicative.ofAdd ({c.gen} : Multiset (Generator I)) * 1)
        rw [hag, hbg, hcg, hdg, mul_one, mul_one, mul_comm])

/-- A dot does not slide over a minimum: on the two ends of a cup it gives two different blank
diagrams, although the degree is the same. -/
theorem dot_slide_ne (i : I) :
    (Generator.cup i 1).hom ≫
        (⟨[], .dot (i, 1), [(i, -1)], rfl, rfl⟩ : Slice [(i, 1), (i, -1)] [(i, 1), (i, -1)]).hom ≠
      (Generator.cup i 1).hom ≫
        (⟨[(i, 1)], .dot (i, -1), [], rfl, rfl⟩ :
          Slice [(i, 1), (i, -1)] [(i, 1), (i, -1)]).hom := by
  intro h
  have h1 : Multiplicative.ofAdd ({Generator.dot (i, (1 : ℤˣ))} : Multiset (Generator I)) *
        (Multiplicative.ofAdd ({Generator.cup i 1} : Multiset (Generator I)) * 1) =
      Multiplicative.ofAdd ({Generator.dot (i, (-1 : ℤˣ))} : Multiset (Generator I)) *
        (Multiplicative.ofAdd ({Generator.cup i 1} : Multiset (Generator I)) * 1) :=
    congrArg (pieceFunctor I).map h
  simp at h1

/-- Some two diagrams with one boundary are different: a diagram is not just its boundary. -/
theorem exists_diagram_ne_id [Nonempty I] :
    ∃ (a : DiagramCategory I) (x : a ⟶ a), x ≠ 𝟙 a :=
  ⟨DiagramCategory.mk _, _, dot_hom_ne_id (Classical.arbitrary I)⟩

/-- The empty sequence, the boundary of closed diagrams, is an object, also without colours. -/
theorem nonempty_diagramCategory : Nonempty (DiagramCategory I) :=
  ⟨DiagramCategory.mk []⟩

/-- `whisker u v` takes the sequence `w` to `u w v`. -/
theorem whisker_obj (u v w : Word I) :
    (whisker u v (fun w => u ++ w ++ v) fun _ => rfl).obj (DiagramCategory.mk w) =
      DiagramCategory.mk (u ++ w ++ v) :=
  rfl

/-- Strands put on the left stay left of those put on the right. -/
theorem whiskerLeft_whiskerRight_obj (u v w : Word I) :
    (DiagramCategory.whiskerLeft u).obj ((DiagramCategory.whiskerRight v).obj
      (DiagramCategory.mk w)) = DiagramCategory.mk (u ++ (w ++ v)) :=
  rfl

/-- No diagrams join the weight `0` on the far left to `ω₁` on the far right. -/
theorem isEmpty_blankHomCategory_zero_ω₁ : IsEmpty (BlankHomCategory sl₃ 0 ω₁) :=
  isEmpty_oneMorphism_zero_ω₁

/-- The morphisms of the hom category are linear combinations: over the zero ring there is only
one between any two pairs. -/
theorem subsingleton_homCategory [Subsingleton k] {μ ν : X} (f g : HomCategory D k μ ν) :
    Subsingleton (f ⟶ g) :=
  subsingleton_twoMorphism f g

/-- Every weight is an object of `Ũ`, also outside the root lattice. -/
theorem nonempty_uTilde_equiv : Nonempty (UTilde D k ≃ X) :=
  ⟨Equiv.refl X⟩

/-- `Ũ` is a strict 2-category: units and associativity hold on the nose. -/
theorem uTilde_strict : Bicategory.Strict (UTilde D k) :=
  inferInstance

end KLR.PieceSanity

/-! ### A dot does not pass a crossing -/

namespace KLR.SlideSanity

variable {I : Type*}

/-- An action of a piece on integers written on the strands, from the place `n` on: a dot adds
one, a crossing `(a, b) ↦ (b, 2 a)`; cups and caps have no value. -/
def act (n : ℕ) : Generator I → (ℕ → ℤ) → Option (ℕ → ℤ)
  | .dot _, x => some fun k => if k = n then x k + 1 else x k
  | .crossing _ _, x =>
    some fun k => if k = n then x (n + 1) else if k = n + 1 then 2 * x n else x k
  | .cup _ _, _ => none
  | .cap _ _, _ => none

/-- The action of a slice. -/
def actSlice {v w : Word I} (s : Slice v w) (x : Option (ℕ → ℤ)) : Option (ℕ → ℤ) :=
  x.bind (act s.left.length s.gen)

theorem bind_act_comm (l m : ℕ) (g h : Generator I) (x : Option (ℕ → ℤ)) :
    (x.bind (act l g)).bind (act (l + g.top.length + m) h) =
      (x.bind (act (l + g.bottom.length + m) h)).bind (act l g) := by
  rcases x with _ | x
  · rfl
  cases g <;> cases h <;>
    simp only [Option.bind_some, Option.bind_none, act, Generator.top, Generator.bottom,
      List.length_cons, List.length_nil, Option.some.injEq] <;>
    (funext k; grind)

/-- The action as a functor on diagrams. -/
def actFunctor (I : Type*) :
    DiagramCategory I ⥤ SingleObj (Function.End (Option (ℕ → ℤ))) :=
  CategoryTheory.Quotient.lift _ (Paths.lift
    { obj := fun _ => SingleObj.star _
      map := fun {_ _} s => actSlice s })
    (by
      intro x y p q hpq
      induction hpq with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | comp _ _ ih ih' => rw [Functor.map_comp, Functor.map_comp, ih, ih']
      | exchange l m r g h a b c d ha hb hc hd =>
        obtain ⟨hal, hag, -⟩ := ha
        obtain ⟨hbl, hbg, -⟩ := hb
        obtain ⟨hcl, hcg, -⟩ := hc
        obtain ⟨hdl, hdg, -⟩ := hd
        funext z
        change (z.bind (act a.left.length a.gen)).bind (act b.left.length b.gen) =
          (z.bind (act c.left.length c.gen)).bind (act d.left.length d.gen)
        rw [hal, hag, hbl, hbg, hcl, hcg, hdl, hdg]
        simpa [List.length_append, add_assoc] using bind_act_comm l.length m.length g h z)

/-- A dot does not slide through a crossing: below it on one strand and above it on the same
strand give two diagrams, with the same pieces and the same ends. -/
theorem dot_crossing_slide_ne (i j : I) :
    (⟨[], .dot (i, -1), [(j, -1)], rfl, rfl⟩ :
        Slice [(i, (-1 : ℤˣ)), (j, -1)] [(i, -1), (j, -1)]).hom ≫
      (Generator.crossing (i, -1) (j, -1)).hom ≠
    (Generator.crossing (i, -1) (j, -1)).hom ≫
      (⟨[(j, -1)], .dot (i, -1), [], rfl, rfl⟩ :
        Slice [(j, (-1 : ℤˣ)), (i, -1)] [(j, -1), (i, -1)]).hom := by
  intro h
  have h1 : actSlice (v := [(i, (-1 : ℤˣ)), (j, -1)]) (w := [(j, (-1 : ℤˣ)), (i, -1)])
        ⟨[], .crossing (i, -1) (j, -1), [], rfl, rfl⟩
        (actSlice (v := [(i, (-1 : ℤˣ)), (j, -1)]) (w := [(i, (-1 : ℤˣ)), (j, -1)])
          ⟨[], .dot (i, -1), [(j, -1)], rfl, rfl⟩ (some 0)) =
      actSlice (v := [(j, (-1 : ℤˣ)), (i, -1)]) (w := [(j, (-1 : ℤˣ)), (i, -1)])
        ⟨[(j, -1)], .dot (i, -1), [], rfl, rfl⟩
        (actSlice (v := [(i, (-1 : ℤˣ)), (j, -1)]) (w := [(j, (-1 : ℤˣ)), (i, -1)])
          ⟨[], .crossing (i, -1) (j, -1), [], rfl, rfl⟩ (some 0)) :=
    congrFun (congrArg (actFunctor I).map h) (some 0)
  have h2 := congrArg (fun o : Option (ℕ → ℤ) => o.map fun x => x 1) h1
  simp [actSlice, act] at h2

/-- Dots on two strands may be placed in either order of heights. -/
theorem dot_hom_comm (i j : I) :
    (UTildeSanity.dotLeft i j).hom ≫ (UTildeSanity.dotRight i j).hom =
      (UTildeSanity.dotRight i j).hom ≫ (UTildeSanity.dotLeft i j).hom :=
  CategoryTheory.Quotient.sound _ (Isotopy.exchange [] [] [] (.dot (i, -1)) (.dot (j, -1)) _ _ _ _
    ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩)

/-- Closed diagrams commute: at some object, the empty sequence, any two endomorphisms may be
stacked in either order, as pieces over disjoint parts exchange heights. -/
theorem exists_comm_end : ∃ a : DiagramCategory I, ∀ x y : a ⟶ a, x ≫ y = y ≫ x := by
  refine ⟨DiagramCategory.mk [], fun x y => ?_⟩
  have hl : ∀ z : DiagramCategory.mk ([] : Word I) ⟶ DiagramCategory.mk [],
      (DiagramCategory.whiskerLeft ([] : Word I)).map z = z := fun z =>
    (CategoryTheory.Functor.congr_hom (whisker_nil _) z).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hr : ∀ z : DiagramCategory.mk ([] : Word I) ⟶ DiagramCategory.mk [],
      (DiagramCategory.whiskerRight ([] : Word I)).map z = z := fun z =>
    (CategoryTheory.Functor.congr_hom (whisker_nil _) z).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  exact ((congrArg₂ (CategoryStruct.comp (X := DiagramCategory.mk ([] : Word I))
      (Y := DiagramCategory.mk []) (Z := DiagramCategory.mk [])) (hr x) (hl y)).symm.trans
    (DiagramCategory.interchange x y).symm).trans
      (congrArg₂ (CategoryStruct.comp (X := DiagramCategory.mk ([] : Word I))
        (Y := DiagramCategory.mk []) (Z := DiagramCategory.mk [])) (hl y) (hr x))

end KLR.SlideSanity

/-! ### Pictures with several pieces -/

namespace KLR.PictureSanity

open KLR.Sanity KLR.UTildeSanity KLR.TwoMorphismSanity

variable {I : Type*} {C : Matrix I I ℤ}
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (D : C.RootDatum X Y) {k : Type*} [CommRing k]

/-- A diagram with bottom `(-c, a, c, -b, -a)` and top `(-c, c, -a, a, -b)`: the two ends of
colour `a` below are joined by a cap after crossing the other strands, those above by a cup. -/
def pictured (a b c : I) :
    BlankDiagram [(c, -1), (a, 1), (c, 1), (b, -1), (a, -1)]
      [(c, -1), (c, 1), (a, -1), (a, (1 : ℤˣ)), (b, -1)] :=
  (((Quiver.Path.nil.cons
      (⟨[(c, -1)], .crossing (a, 1) (c, 1), [(b, -1), (a, -1)], rfl, rfl⟩ :
        Slice [(c, -1), (a, 1), (c, 1), (b, -1), (a, -1)]
          [(c, -1), (c, 1), (a, 1), (b, -1), (a, -1)])).cons
      (⟨[(c, -1), (c, 1)], .crossing (a, 1) (b, -1), [(a, -1)], rfl, rfl⟩ :
        Slice _ [(c, -1), (c, 1), (b, -1), (a, 1), (a, -1)])).cons
      (⟨[(c, -1), (c, 1), (b, -1)], .cap a 1, [], rfl, rfl⟩ :
        Slice _ [(c, -1), (c, 1), (b, -1)])).cons
      (⟨[(c, -1), (c, 1)], .cup a (-1), [(b, -1)], rfl, rfl⟩ :
        Slice [(c, -1), (c, 1), (b, -1)] [(c, -1), (c, 1), (a, -1), (a, 1), (b, -1)])

/-- The picture has four pieces, and from left to right both its edges change the weight by
`-α_b`. -/
theorem pictured_length_weight (a b c : I) :
    Quiver.Path.length (pictured a b c) = 4 ∧
      D.wordWeight [(c, -1), (a, 1), (c, 1), (b, -1), (a, -1)] = -D.simpleRoot b ∧
      D.wordWeight [(c, -1), (c, 1), (a, -1), (a, 1), (b, -1)] = -D.simpleRoot b := by
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp [Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot] <;> abel

/-- A line of `n` strands carries one of `(2 |I|) ^ n` sequences: each strand has a colour and
one of two orientations, and their order counts. -/
theorem card_word_length [Finite I] (n : ℕ) :
    Nat.card {w : Word I // w.length = n} = (2 * Nat.card I) ^ n := by
  have : Fintype I := Fintype.ofFinite I
  calc Nat.card {w : Word I // w.length = n}
      = Fintype.card (List.Vector (I × ℤˣ) n) := Nat.card_eq_fintype_card (α := List.Vector (I × ℤˣ) n)
    _ = (2 * Nat.card I) ^ n := by
        rw [card_vector, Fintype.card_prod, Fintype.card_units_int, Nat.card_eq_fintype_card,
          mul_comm]

/-- A piece exchanges neighbours only: no slice swaps two upward strands of different colours
past a strand between them. -/
theorem isEmpty_slice_swap_outer :
    IsEmpty (Slice ([(0, 1), (2, 1), (1, 1)] : Word (Fin 3)) [(1, 1), (2, 1), (0, 1)]) := by
  refine ⟨fun ⟨l, g, r, hb, ht⟩ => ?_⟩
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> rcases g with g | ⟨g, g'⟩ | ⟨i, s⟩ | ⟨i, s⟩ <;>
    simp_all [Generator.bottom, Generator.top]

/-- Critical points are not cancelled: a zigzag is not isotopic to the straight strand. -/
theorem not_isotopy_zigzag (i : I) :
    ¬ isotopy ((Paths.of (Word I)).map (cupLeft i) ≫ (Paths.of (Word I)).map (capRight i))
      (𝟙 ((Paths.of (Word I)).obj [(i, 1)])) :=
  fun h => Nat.succ_ne_zero _ (isotopy_length h)

/-- Adding strands to a cup: with `u` on its left it is read at the weight `L + wt u`, whatever
`v` on its right. -/
theorem degree_slice_whisker_cup (S : D.SymmetrizedForm) (L : X) (i : I) (u v : Word I) :
    ∃ hv hw,
      degree S L ((Slice.whisker u v (⟨[], .cup i 1, [], rfl, rfl⟩ : Slice [] [(i, 1), (i, -1)])
          (v' := u ++ v) (w' := u ++ [(i, 1), (i, -1)] ++ v) hv hw).hom) =
        (Generator.cup i 1).degree S (L + D.wordWeight u) := by
  refine ⟨by simp, rfl, (degree_slice D S L _).trans ?_⟩
  simp [Slice.whisker]

/-- `E_j` with a cup of colour `i` to its right, as a 1-morphism from `μ` to `μ + α_j`. -/
def strandPair (j i : I) (μ : X) : OneMorphism D μ (μ + D.simpleRoot j) :=
  ⟨[(j, 1), (i, 1), (i, -1)], by
    simp [Matrix.RootDatum.wordWeight, Matrix.RootDatum.signedRoot]⟩

/-- A strand `j` and to its right a cup `i`, from `μ` to `μ + α_j`, is homogeneous of degree
`(μ + α_j, α_i) + d_i`: the cup is read at the weight between the two. -/
theorem strand_cup_mem_gradedPiece (S : D.SymmetrizedForm) (μ : X) (j i : I) :
    ofDiagram (k := k) (OneMorphism.E j μ) (strandPair D j i μ)
        (⟨[(j, 1)], .cup i 1, [], rfl, rfl⟩ :
          Slice [(j, 1)] [(j, 1), (i, 1), (i, -1)]).hom 1 ∈
      TwoMorphism.gradedPiece S (OneMorphism.E j μ) (strandPair D j i μ)
        (S.form (μ + D.simpleRoot j) (D.simpleRoot i) +
          S.form (D.simpleRoot i) (D.simpleRoot i) / 2) := by
  refine Finsupp.single_mem_supported k 1 ?_
  exact (degree_strand_cup D S μ j i 1 1).trans (by simp)

end KLR.PictureSanity
