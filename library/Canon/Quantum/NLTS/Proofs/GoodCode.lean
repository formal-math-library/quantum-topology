import Canon.Lemmas.Quantum.NLTS.GoodCode
import Canon.Lemmas.Quantum.PauliString
import Canon.Lemmas.Quantum.SiteString
import Canon.Quantum.NLTS.Statements

/-!
# Proof: good quantum LDPC codes and their Hamiltonians

The clustered family of binary CSS codes has rate at least `1/4` by counting rows, linear distance
because a light vector that violates no check lies in the row space, and a code Hamiltonian whose
terms are commuting projections supported on the rows.
-/

open Finset Matrix

namespace Quantum

variable {n mX mZ : ℕ} (C : CSSCode n mX mZ)

/-- The terms of a code Hamiltonian are star projections. -/
theorem CSSCode.isStarProjection_term (t : Fin mX ⊕ Fin mZ) : IsStarProjection (C.term t) := by
  have key : ∀ P : EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2),
      P * P = 1 → star P = P → IsStarProjection ((2⁻¹ : ℂ) • (1 - P)) := fun P hP hs => by
    refine ⟨?_, ?_⟩
    · change (2⁻¹ : ℂ) • (1 - P) * (2⁻¹ : ℂ) • (1 - P) = _
      refine ContinuousLinearMap.ext fun ψ => ?_
      have h : P (P ψ) = ψ := by
        rw [← mul_apply_eq_comp, hP]
        rfl
      simp only [mul_apply_eq_comp, _root_.smul_apply, _root_.sub_apply, map_smul, map_sub,
        one_apply_eq_self, h]
      module
    · change star ((2⁻¹ : ℂ) • (1 - P)) = _
      have h1 : star (1 - P) = 1 - P := by
        rw [ContinuousLinearMap.star_eq_adjoint, map_sub, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, hs, star_one]
      rw [star_smul, h1]
      simp
  obtain a | b := t
  · exact key _ (pauliXString_mul_self _) (star_pauliXString _)
  · exact key _ (pauliZString_mul_self _) (star_pauliZString _)

/-- Any two terms of a code Hamiltonian commute. -/
theorem CSSCode.commute_term (s t : Fin mX ⊕ Fin mZ) : Commute (C.term s) (C.term t) := by
  have horth : ∀ a b, C.HX a ⬝ᵥ C.HZ b = 0 := fun a b => by
    have h := congrFun (congrFun C.orthogonal a) b
    rwa [Matrix.mul_apply] at h
  have key : ∀ P Q : EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2),
      Commute P Q → Commute ((2⁻¹ : ℂ) • (1 - P)) ((2⁻¹ : ℂ) • (1 - Q)) := fun P Q h => by
    refine ContinuousLinearMap.ext fun ψ => ?_
    have h' : P (Q ψ) = Q (P ψ) := by rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp]
    simp only [mul_apply_eq_comp, _root_.smul_apply, _root_.sub_apply, map_smul, map_sub,
      one_apply_eq_self, h']
    module
  obtain a | b := s <;> obtain a' | b' := t
  · exact key _ _ (commute_pauliXString _ _)
  · exact key _ _ (commute_pauliXString_pauliZString (horth a b'))
  · exact key _ _ (commute_pauliXString_pauliZString (horth a' b)).symm
  · exact key _ _ (commute_pauliZString _ _)

/-- A term of a code Hamiltonian acts only on the qubits of its check. -/
theorem CSSCode.support_term_subset (t : Fin mX ⊕ Fin mZ) :
    support (C.term t) ⊆ {q | t.elim (fun a => C.HX a q) (fun b => C.HZ b q) ≠ 0} := by
  intro q hq
  set S : Finset (Fin n) := {i | t.elim (fun a => C.HX a i) (fun b => C.HZ b i) ≠ 0} with hS
  suffices h : ∃ A : Matrix (∀ _ : S, ZMod 2) (∀ _ : S, ZMod 2) ℂ, C.term t = localOpOn S A by
    simpa [hS] using hq S h
  obtain a | b := t
  · refine ⟨(2⁻¹ : ℂ) • (1 + (-1 : ℂ) • Matrix.of fun c c' : S → ZMod 2 =>
      if c = c' + (fun i : S => C.HX a i) then (1 : ℂ) else 0), ?_⟩
    rw [SiteString.localOpOn_smul, SiteString.localOpOn_add, SiteString.localOpOn_smul,
      SiteString.localOpOn_one, SiteString.localOpOn_xMatrix S (C.HX a) fun i hi => by
        rw [hS, mem_filter] at hi; simpa using hi]
    change (2⁻¹ : ℂ) • _ = _
    congr 1
    ext ψ
    simp [sub_eq_add_neg]
  · refine ⟨(2⁻¹ : ℂ) • (1 + (-1 : ℂ) • Matrix.diagonal fun c : S → ZMod 2 =>
      if (fun i : S => C.HZ b i) ⬝ᵥ c = 0 then (1 : ℂ) else -1), ?_⟩
    rw [SiteString.localOpOn_smul, SiteString.localOpOn_add, SiteString.localOpOn_smul,
      SiteString.localOpOn_one, SiteString.localOpOn_zMatrix S (C.HZ b) fun i hi => by
        rw [hS, mem_filter] at hi; simpa using hi]
    change (2⁻¹ : ℂ) • _ = _
    congr 1
    ext ψ
    simp [sub_eq_add_neg]

/-- Good quantum LDPC codes exist and their code Hamiltonians are sums of commuting local
projections with bounded degree.

Route: the source takes the codes of Panteleev–Kalachev and Leverrier–Zémor; here
`Quantum.NLTS.exists_clustered_css` gives quantum Tanner codes. Two departures: the expanders are
Cayley graphs of `SL₃(ℤ/p)` (`NLTS.Expander.exists_mixing_families`) instead of Ramanujan graphs,
and the product-expanding local codes (`Quantum.NLTS.exists_productExpanding_codes`) are codes over
a larger field of characteristic two, so the codes are expanded in trace-dual bases
(`Quantum.NLTS.exists_binary_expansion`). Rate, distance and locality follow. -/
theorem exists_good_css_ldpc_hamiltonians_proved :
    ∃ w : ℕ, 1 ≤ w ∧ ∃ ρ δ : ℝ, 0 < ρ ∧ 0 < δ ∧
      ∃ (n mX mZ : ℕ → ℕ) (C : ∀ j, CSSCode (n j) (mX j) (mZ j)),
        StrictMono n ∧ Filter.Tendsto n Filter.atTop Filter.atTop ∧ ∀ j,
          (C j).IsSparse w ∧ ρ * n j ≤ (C j).dimension ∧
          (∃ d : ℕ, (C j).distance = d ∧ δ * n j ≤ d) ∧
          (C j).hamiltonian = ∑ t, (C j).term t ∧
          (∀ t, IsStarProjection ((C j).term t)) ∧
          (∀ t, (support ((C j).term t)).ncard ≤ w) ∧
          (∀ s t, Commute ((C j).term s) ((C j).term t)) ∧
          (∀ q : Fin (n j), {t | q ∈ support ((C j).term t)}.ncard ≤ 2 * w) ∧
          mX j + mZ j ≤ 2 * w * n j := by
  classical
  obtain ⟨w, c₁, c₂, hw, -, hc₂, h⟩ := NLTS.exists_clustered_css
  choose n mX mZ HX HZ hn horth hrX hrZ hcX hcZ hcount hclX hclZ using h
  let s : ℕ → ℕ := fun j => Nat.rec 1 (fun _ k => n k + 1) j
  have hmono : StrictMono fun j => n (s j) :=
    strictMono_nat_of_lt_succ fun j => Nat.lt_of_succ_le (hn (s (j + 1)))
  refine ⟨w, hw, 1 / 4, c₂, by norm_num, hc₂, fun j => n (s j), fun j => mX (s j),
    fun j => mZ (s j), fun j => ⟨HX (s j), HZ (s j), horth (s j)⟩, hmono, hmono.tendsto_atTop,
    fun j => ?_⟩
  set C : CSSCode (n (s j)) (mX (s j)) (mZ (s j)) := ⟨HX (s j), HZ (s j), horth (s j)⟩
  have hpos : 0 < n (s j) := by
    refine lt_of_lt_of_le ?_ (hn (s j))
    cases j <;> simp [s]
  have hX := C.HX.rank_le_height
  have hZ := C.HZ.rank_le_height
  have hk : n (s j) ≤ 4 * C.dimension := by
    have := hcount (s j)
    simp only [CSSCode.dimension]
    omega
  refine ⟨⟨hrX _, hrZ _, hcX _, hcZ _⟩, ?_, ?_, rfl, C.isStarProjection_term, fun t => ?_,
    C.commute_term, fun q => ?_, ?_⟩
  · have : (n (s j) : ℝ) ≤ 4 * (C.dimension : ℝ) := by exact_mod_cast hk
    linarith
  · let V : Finset (Fin (n (s j)) → ZMod 2) :=
      {v | (C.HZ.mulVec v = 0 ∧ v ∉ Submodule.span (ZMod 2) (Set.range C.HX.row)) ∨
        (C.HX.mulVec v = 0 ∧ v ∉ Submodule.span (ZMod 2) (Set.range C.HZ.row))}
    have hne : V.Nonempty := by
      by_contra hV
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hV
      have hle : LinearMap.ker C.HX.mulVecLin ≤ Submodule.span (ZMod 2) (Set.range C.HZ.row) :=
        fun v hv => by_contra fun hv' => hV v (mem_filter.2 ⟨mem_univ _, .inr ⟨hv, hv'⟩⟩)
      have h1 := Submodule.finrank_mono hle
      rw [← Matrix.rank_eq_finrank_span_row] at h1
      have h2 := LinearMap.finrank_range_add_finrank_ker C.HX.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
      have h3 : C.HX.rank = Module.finrank (ZMod 2) (LinearMap.range C.HX.mulVecLin) := rfl
      simp only [CSSCode.dimension] at hk
      omega
    obtain ⟨v, hv, hmin⟩ := V.exists_min_image (fun v => hammingNorm v) hne
    refine ⟨hammingNorm v, le_antisymm (iInf₂_le v (mem_filter.1 hv).2)
      (le_iInf₂ fun u hu => by exact_mod_cast hmin u (mem_filter.2 ⟨mem_univ _, hu⟩)), ?_⟩
    refine le_of_lt (not_le.1 fun hle => ?_)
    have key : ∀ {a b : ℕ} (H : Matrix (Fin a) (Fin (n (s j))) (ZMod 2))
        (H' : Matrix (Fin b) (Fin (n (s j))) (ZMod 2)), NLTS.IsClustering H H' c₁ c₂ →
        H *ᵥ v = 0 → v ∈ Submodule.span (ZMod 2) (Set.range H'.row) := fun H H' hcl h0 => by
      obtain ⟨u, hu⟩ := hcl v (by rwa [Fintype.card_fin])
      rw [h0, hammingNorm_zero, Nat.cast_zero, mul_zero, ← Nat.cast_zero, Nat.cast_le,
        Nat.le_zero, hammingNorm_eq_zero, add_eq_zero_iff_eq_neg] at hu
      rw [hu, ← range_vecMulLinear]
      exact Submodule.neg_mem _ ⟨u, rfl⟩
    rcases (mem_filter.1 hv).2 with ⟨h0, hnot⟩ | ⟨h0, hnot⟩
    · exact hnot (key _ _ (hclZ _) h0)
    · exact hnot (key _ _ (hclX _) h0)
  · refine (Set.ncard_le_ncard (C.support_term_subset t)).trans ?_
    obtain a | b := t
    · exact le_trans (le_of_eq (by simp [hammingNorm, Set.ncard_eq_toFinset_card']; rfl)) (hrX _ a)
    · exact le_trans (le_of_eq (by simp [hammingNorm, Set.ncard_eq_toFinset_card']; rfl)) (hrZ _ b)
  · refine (Set.ncard_le_ncard (t := ↑(({a | C.HX a q ≠ 0} : Finset _).disjSum
      ({b | C.HZ b q ≠ 0} : Finset _))) fun t ht => ?_).trans ?_
    · have := C.support_term_subset t ht
      obtain a | b := t <;> simpa using this
    · rw [Set.ncard_coe_finset, card_disjSum, two_mul]
      exact add_le_add (hcX _ q) (hcZ _ q)
  · change mX (s j) + mZ (s j) ≤ 2 * w * n (s j)
    have := hcount (s j)
    have : n (s j) ≤ 2 * w * n (s j) := Nat.le_mul_of_pos_left _ (by omega)
    omega

end Quantum
