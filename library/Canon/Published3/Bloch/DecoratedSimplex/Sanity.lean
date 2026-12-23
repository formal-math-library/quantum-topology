/-
Tests for decorated ideal simplices.
-/
import Canon.Published3.Bloch.DecoratedSimplex
import Canon.Hyperbolic.CompactCore.Sanity
import Canon.Lemmas.Links2.Ptolemy.Minor
import Canon.Published.Ptolemy.SquaredCoordinate
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Data.Fin.Parity

/-!
# Tests for decorated ideal simplices

* The vectors up to sign are the cosets of the upper unitriangular matrices in `PSL(2, ℂ)`; each has
  a horosphere.
* The real part of the logarithm at an edge is half the distance of the two horospheres.
* Logarithms for given vectors differ by integer multiples of `π i`; two proportional vectors have
  none.
* The generic tuples are those whose official Ptolemy coordinates are nonzero, in `PSL(2, ℂ)` and in
  `SL(2, ℂ)`. There are generic tuples of every length. Determinants of representatives determine a
  generic tuple up to the action of `SL(2, ℂ)`, and determinants up to sign do not.
* The chains have one generator for each generic tuple, whatever logarithms there are. The boundary
  of a boundary is zero, and the boundary of a pair is not. The complex of chains is acyclic.
-/

noncomputable section

open Complex Matrix

open scoped Real

namespace Published3.DecoratedSimplexSanity

open DecoratedSimplex Hyperbolic

/-! ### Vectors up to sign -/

/-- Every nonzero vector up to sign is the first column of a matrix. -/
theorem ofMatrix_surjective : Function.Surjective SignedVector.ofMatrix := by
  intro v
  induction v using Quotient.inductionOn with
  | h v =>
    obtain ⟨v, hv⟩ := v
    by_cases h : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun h' => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨⟨!![v 0, 0; v 1, (v 0)⁻¹], by simp [det_fin_two, h0]⟩, Quotient.sound (.inl (by
        funext i; fin_cases i <;> rfl))⟩
    · exact ⟨⟨!![v 0, -(v 1)⁻¹; v 1, 0], by simp [det_fin_two, h]⟩, Quotient.sound (.inl (by
        funext i; fin_cases i <;> rfl))⟩

/-- The first column of `g⁻¹ h`. -/
theorem inv_mul_apply_zero (g h : SpecialLinearGroup (Fin 2) ℂ) :
    (g⁻¹ * h).1 0 0 = g.1 1 1 * h.1 0 0 - g.1 0 1 * h.1 1 0 ∧
      (g⁻¹ * h).1 1 0 = g.1 0 0 * h.1 1 0 - g.1 1 0 * h.1 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨(mul_apply ..).trans (by simp [Fin.sum_univ_two, sub_eq_add_neg]),
    (mul_apply ..).trans (by simp [Fin.sum_univ_two, sub_eq_add_neg, add_comm])⟩

/-- Membership in the group `N`. -/
theorem mem_unipotentSubgroup_iff (g : SpecialLinearGroup (Fin 2) ℂ) :
    g ∈ Ptolemy.unipotentSubgroup 2 ↔ g.1 0 0 = 1 ∧ g.1 1 0 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨congrFun (MonoidHom.mem_ker.1 hx) 0, x.2 (show (0 : Fin 2) < 1 by decide)⟩
  · rintro ⟨h0, h1⟩
    have h2 : g.1 1 1 = 1 := by
      have := g.det_coe
      rw [det_fin_two, h0, h1] at this
      simpa using this
    refine ⟨⟨g, fun i j hij => ?_⟩, MonoidHom.mem_ker.2 (funext fun i => ?_), rfl⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i
      exacts [h0, h2]

/-- The vectors up to sign are the cosets of the group `N` in `PSL(2, ℂ)`. -/
theorem ofMatrix_eq_iff (g h : SpecialLinearGroup (Fin 2) ℂ) :
    SignedVector.ofMatrix g = SignedVector.ofMatrix h ↔
      g⁻¹ * h ∈ Ptolemy.unipotentSubgroup 2 ∨ -(g⁻¹ * h) ∈ Ptolemy.unipotentSubgroup 2 := by
  have d : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← det_fin_two]; exact g.2
  have n : ∀ i, (-(g⁻¹ * h)).1 i 0 = -(g⁻¹ * h).1 i 0 := fun i => rfl
  rw [mem_unipotentSubgroup_iff, mem_unipotentSubgroup_iff, n, n, (inv_mul_apply_zero g h).1,
    (inv_mul_apply_zero g h).2]
  refine Quotient.eq.trans ⟨?_, ?_⟩
  · rintro (H | H)
    · have h0 : g.1 0 0 = h.1 0 0 := congrFun H 0
      have h1 : g.1 1 0 = h.1 1 0 := congrFun H 1
      left
      rw [← h0, ← h1]
      exact ⟨by linear_combination d, by ring⟩
    · have h0 : g.1 0 0 = -h.1 0 0 := congrFun H 0
      have h1 : g.1 1 0 = -h.1 1 0 := congrFun H 1
      right
      rw [h0, h1] at d ⊢
      exact ⟨by linear_combination d, by ring⟩
  · rintro (⟨H0, H1⟩ | ⟨H0, H1⟩)
    · refine .inl (funext fun i => ?_)
      fin_cases i
      · change g.1 0 0 = h.1 0 0
        linear_combination -g.1 0 0 * H0 - g.1 0 1 * H1 + h.1 0 0 * d
      · change g.1 1 0 = h.1 1 0
        linear_combination -g.1 1 0 * H0 - g.1 1 1 * H1 + h.1 1 0 * d
    · refine .inr (funext fun i => ?_)
      fin_cases i
      · change g.1 0 0 = -h.1 0 0
        linear_combination -g.1 0 0 * H0 - g.1 0 1 * H1 - h.1 0 0 * d
      · change g.1 1 0 = -h.1 1 0
        linear_combination -g.1 1 0 * H0 - g.1 1 1 * H1 - h.1 1 0 * d

/-- The vector up to sign determines the horosphere. -/
theorem horosphere_eq_of_ofMatrix_eq (g h : SpecialLinearGroup (Fin 2) ℂ)
    (e : SignedVector.ofMatrix g = SignedVector.ofMatrix h) : horosphere g = horosphere h := by
  have key : (g⁻¹ * h).1 1 0 = 0 ∧ normSq ((g⁻¹ * h).1 0 0) = 1 := by
    rcases (ofMatrix_eq_iff g h).1 e with H | H <;> rw [mem_unipotentSubgroup_iff] at H
    · rw [H.1, H.2]
      simp
    · have h0 : -(g⁻¹ * h).1 0 0 = 1 := H.1
      have h1 : -(g⁻¹ * h).1 1 0 = 0 := H.2
      rw [neg_eq_iff_eq_neg.1 h0, neg_eq_zero.1 h1]
      simp
  have hk := horosphere_of_lower_left_eq_zero (g⁻¹ * h) key.1
  have hn : normSq ((g⁻¹ * h) 0 0) = 1 := key.2
  rw [hn, ← horosphere_one] at hk
  rw [show h = g * (g⁻¹ * h) by group, horosphere_mul, hk, ← horosphere_mul, mul_one]

/-! ### The logarithms at the edges -/

/-- The distance of the horosphere of height one and another disjoint one. -/
theorem isLeast_dist_horosphere_one (k : SpecialLinearGroup (Fin 2) ℂ) (hk : 1 ≤ normSq (k 1 0)) :
    IsLeast {d | ∃ p ∈ horosphere 1, ∃ q ∈ horosphere k, d = dist p q}
      (Real.log (normSq (k 1 0))) := by
  have hk0 : 0 < normSq (k 1 0) := one_pos.trans_le hk
  rw [horosphere_one, horosphere_of_lower_left_ne_zero k fun h => hk0.ne' (normSq_eq_zero.2 h)]
  generalize normSq (k 1 0) = N at hk hk0
  constructor
  · refine ⟨UpperHalfSpace.mk (k 0 0 / k 1 0) 1 one_pos, rfl,
      UpperHalfSpace.mk (k 0 0 / k 1 0) (1 / N) (by positivity), ?_, ?_⟩
    · change normSq (k 0 0 / k 1 0 - k 0 0 / k 1 0) + (1 / N - 1 / (2 * N)) ^ 2 = _
      rw [sub_self, map_zero]
      field_simp
      ring
    · apply Real.cosh_strictMonoOn.injOn (Real.log_nonneg hk) dist_nonneg
      rw [UpperHalfSpace.cosh_dist]
      change _ = 1 + (normSq (k 0 0 / k 1 0 - k 0 0 / k 1 0) + (1 - 1 / N) ^ 2) / (2 * 1 * (1 / N))
      rw [sub_self, map_zero, Real.cosh_log hk0]
      field_simp
      ring
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    have h1 := UpperHalfSpace.t_le_mul_exp_dist p q
    have hp' : p.t = 1 := hp
    have hq' : normSq (q.z - k 0 0 / k 1 0) + (q.t - 1 / (2 * N)) ^ 2 = (1 / (2 * N)) ^ 2 := hq
    have hqt := q.t_pos
    have h2 : q.t ≤ 1 / N := by
      have h3 := normSq_nonneg (q.z - k 0 0 / k 1 0)
      have h4 : q.t * (q.t - 1 / N) ≤ 0 := by
        have : (q.t - 1 / (2 * N)) ^ 2 = q.t * (q.t - 1 / N) + (1 / (2 * N)) ^ 2 := by
          field_simp
          ring
        linarith
      nlinarith
    rw [Real.log_le_iff_le_exp hk0]
    rw [hp'] at h1
    have h3 : 1 ≤ 1 / N * Real.exp (dist p q) := h1.trans (by gcongr)
    rwa [div_mul_eq_mul_div, one_mul, le_div_iff₀ hk0, one_mul] at h3

/-- The real part of the logarithm at an edge, where it is not negative, is half the distance of the
horospheres at the two ends. -/
theorem isLeast_dist_horosphere (S : DecoratedSimplex (Fin 2)) (g h : SpecialLinearGroup (Fin 2) ℂ)
    (hg : S.vertex 0 = SignedVector.ofMatrix g) (hh : S.vertex 1 = SignedVector.ofMatrix h)
    (h0 : 0 ≤ (S.edgeLog 0 1 (by decide)).re) :
    IsLeast {d | ∃ p ∈ horosphere g, ∃ q ∈ horosphere h, d = dist p q}
      (2 * (S.edgeLog 0 1 (by decide)).re) := by
  have e : normSq ((g⁻¹ * h) 1 0) = Real.exp (2 * (S.edgeLog 0 1 (by decide)).re) := by
    have h1 := S.exp_edgeLog 0 1 (by decide)
    have h2 : SignedVector.detSq (SignedVector.ofMatrix g) (SignedVector.ofMatrix h) =
      ((g⁻¹ * h).1 1 0) ^ 2 := by rw [(inv_mul_apply_zero g h).2]; rfl
    rw [hg, hh, h2] at h1
    have h3 := congrArg (fun z : ℂ => ‖z‖) h1
    simp only [norm_exp, norm_pow] at h3
    rw [normSq_eq_norm_sq]
    refine h3.symm.trans ?_
    simp
  have := isLeast_dist_horosphere_one (g⁻¹ * h) (by rw [e]; exact Real.one_le_exp (by positivity))
  rw [e, Real.log_exp] at this
  have h1 : horosphere g = (fun p => g • p) '' horosphere 1 := by rw [← horosphere_mul, mul_one]
  have h2 : horosphere h = (fun p => g • p) '' horosphere (g⁻¹ * h) := by
    rw [← horosphere_mul, mul_inv_cancel_left]
  rw [h1, h2]
  convert this using 1
  ext d
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨p, hp, q, hq, dist_smul _ _ _⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, (dist_smul _ _ _).symm⟩

/-- Two proportional vectors are never the ends of an edge. -/
theorem not_exists_of_proportional (g h : SpecialLinearGroup (Fin 2) ℂ) (c : ℂ)
    (hc : ∀ i, h.1 i 0 = c * g.1 i 0) :
    ¬ ∃ S : DecoratedSimplex (Fin 2),
      S.vertex 0 = SignedVector.ofMatrix g ∧ S.vertex 1 = SignedVector.ofMatrix h := by
  rintro ⟨S, h0, h1⟩
  refine exp_ne_zero _ ((S.exp_edgeLog 0 1 (by decide)).trans ?_)
  rw [h0, h1]
  change (g.1 0 0 * h.1 1 0 - g.1 1 0 * h.1 0 0) ^ 2 = 0
  rw [hc, hc]
  ring

/-- Logarithms for the same vectors differ by an integer multiple of `π i`, and every multiple
occurs. -/
theorem edgeLog_sub_mem (v : Fin 2 → SignedVector)
    (hv : SignedVector.IsGeneric v) (c : ℂ) :
    (∃ S : DecoratedSimplex (Fin 2), S.vertex = v ∧ S.edgeLog 0 1 (by decide) = c) ↔
      ∃ n : ℤ, c = (ofVertices v hv).edgeLog 0 1 (by decide) + n * π * I := by
  have h1 := (ofVertices v hv).exp_edgeLog 0 1 (by decide)
  constructor
  · rintro ⟨S, rfl, rfl⟩
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((S.exp_edgeLog 0 1 (by decide)).trans h1.symm)
    exact ⟨n, by linear_combination hn / 2⟩
  · rintro ⟨n, rfl⟩
    have h2 : exp (2 * ((ofVertices v hv).edgeLog 0 1 (by decide) + n * π * I)) =
        (v 0).detSq (v 1) := by
      refine Eq.trans ?_ h1
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨n, by ring⟩
    refine ⟨⟨v, fun _ _ _ => (ofVertices v hv).edgeLog 0 1 (by decide) + n * π * I,
      fun _ _ _ => rfl, fun i j h => ?_⟩, rfl, rfl⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact h2
    · exact h2.trans (SignedVector.detSq_comm _ _)
    · exact absurd rfl h

/-- The vectors `(1, 0)` and `(a, c)`, for `c > 0`, get the logarithm `log c`. -/
theorem ofVertices_edgeLog (v : Fin 2 → SignedVector)
    (hv : SignedVector.IsGeneric v) (k : SpecialLinearGroup (Fin 2) ℂ) (c : ℝ)
    (hc : 0 < c) (h0 : v 0 = SignedVector.ofMatrix 1) (h1 : v 1 = SignedVector.ofMatrix k)
    (hk : k.1 1 0 = c) : (ofVertices v hv).edgeLog 0 1 (by decide) = Real.log c := by
  have h : (v 0).detSq (v 1) = ((c ^ 2 : ℝ) : ℂ) := by
    rw [h0, h1]
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * k.1 1 0 -
      (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * k.1 0 0) ^ 2 = _
    rw [hk, one_apply_eq, one_apply_ne (by decide)]
    push_cast
    ring
  change Complex.log ((v 0).detSq (v 1)) / 2 = _
  rw [h, ← ofReal_log (by positivity), Real.log_pow]
  push_cast
  ring

/-- Restriction keeps vectors and logarithms: to all vertices it changes nothing, and a face of a
face is a face. -/
theorem comap_refl_and_trans (S : DecoratedSimplex (Fin 4)) (f : Fin 2 ↪ Fin 3)
    (g : Fin 3 ↪ Fin 4) :
    S.comap (Function.Embedding.refl _) = S ∧ (S.comap g).comap f = S.comap (f.trans g) :=
  ⟨rfl, rfl⟩

/-! ### Generic tuples -/

open MatrixGroups in
/-- A tuple is generic exactly if no two of its vectors are proportional. -/
theorem isGeneric_iff {ι : Type*} (a : ι → SL(2, ℂ)) :
    SignedVector.IsGeneric (fun i => SignedVector.ofMatrix (a i)) ↔
      ∀ i j, i ≠ j → ¬ ∃ r : ℂ, ∀ l, a j l 0 = r * a i l 0 := by
  have hd : ∀ i j, (SignedVector.ofMatrix (a i)).detSq (SignedVector.ofMatrix (a j)) =
      (a i 0 0 * a j 1 0 - a i 1 0 * a j 0 0) ^ 2 := fun _ _ => rfl
  constructor
  · rintro H i j hij ⟨r, hr⟩
    refine H hij ?_
    rw [hd, hr, hr]
    ring
  · intro H i j hij h
    have h0 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((hd i j).symm.trans h))
    have h1 : a i 0 0 * a i 1 1 - a i 0 1 * a i 1 0 = 1 := by rw [← det_fin_two]; exact (a i).2
    refine H i j hij ⟨a j 0 0 * a i 1 1 - a i 0 1 * a j 1 0, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · linear_combination -a j 0 0 * h1 + a i 0 1 * h0
    · linear_combination -a j 1 0 * h1 + a i 1 1 * h0

/-- There are generic tuples of every length. -/
theorem exists_isGeneric (k : ℕ) : ∃ v : Fin k → SignedVector, SignedVector.IsGeneric v :=
  ⟨fun i => SignedVector.ofMatrix ⟨!![((i : ℕ) : ℂ), -1; 1, 0], by simp⟩, fun i j hij => by
    change (((i : ℕ) : ℂ) * 1 - 1 * ((j : ℕ) : ℂ)) ^ 2 ≠ 0
    rw [mul_one, one_mul]
    exact pow_ne_zero _ (sub_ne_zero.2 fun h => hij (Fin.ext (Nat.cast_injective h)))⟩

section Official

open MatrixGroups Published.Ptolemy

/-- For `n = 2` a Ptolemy coordinate is, up to sign, the determinant of two columns. -/
theorem sq_detColumns {k : ℕ} (a : Fin k → SL(2, ℂ)) {t : Fin k → ℕ} (ht : ∑ i, t i = 2)
    {p q : Σ i, Fin (t i)} (h : p ≠ q) :
    detColumns a t ht ^ 2 = (initialColumns a t ht 0 p * initialColumns a t ht 1 q -
      initialColumns a t ht 1 p * initialColumns a t ht 0 q) ^ 2 := by
  let e := (finCongr ht.symm).trans (finSigmaFinEquiv (n := t)).symm
  obtain ⟨r, rfl⟩ := e.surjective p
  obtain ⟨s, rfl⟩ := e.surjective q
  rw [detColumns, det_fin_two]
  rcases (by decide : ∀ r s : Fin 2, r ≠ s → r = 0 ∧ s = 1 ∨ r = 1 ∧ s = 0) r s
    fun h' => h (congrArg e h') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [submatrix_apply, id, e]
    ring

/-- A tuple is generic exactly if all official Ptolemy coordinates of its cosets in `PSL(2, ℂ)` are
nonzero. -/
theorem isGeneric_iff_sqCoordinate {k : ℕ} (a : Fin k → SL(2, ℂ)) :
    SignedVector.IsGeneric (fun i => SignedVector.ofMatrix (a i)) ↔
      ∀ t ht, sqCoordinate (fun i => coset (a i)) t ht ≠ 0 := by
  simp only [sqCoordinate_coset]
  constructor
  · intro H t ht
    obtain ⟨p, q, hpq, hall⟩ : ∃ p q : Σ i, Fin (t i), p ≠ q ∧ ∀ s, s = p ∨ s = q := by
      let e := (finCongr ht.symm).trans (finSigmaFinEquiv (n := t)).symm
      refine ⟨e 0, e 1, fun h => zero_ne_one (e.injective h), fun s => ?_⟩
      obtain ⟨r, rfl⟩ := e.surjective s
      fin_cases r
      exacts [.inl rfl, .inr rfl]
    rw [sq_detColumns a ht hpq]
    obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    simp only [initialColumns, of_apply]
    by_cases hij : i = j
    · subst hij
      have hd := (a i).2
      rw [det_fin_two] at hd
      have h2 : t i ≤ 2 := le_of_sum_eq ht i
      have hxy : (x : ℕ) ≠ y := fun h => hpq (by rw [Fin.ext h])
      have : Fin.castLE h2 x = 0 ∧ Fin.castLE h2 y = 1 ∨
          Fin.castLE h2 x = 1 ∧ Fin.castLE h2 y = 0 := by
        simp only [Fin.ext_iff, Fin.val_castLE, Fin.val_zero, Fin.val_one]
        omega
      rcases this with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · rw [show a i 0 0 * a i 1 1 - a i 1 0 * a i 0 1 = 1 by linear_combination hd]
        norm_num
      · rw [show a i 0 1 * a i 1 0 - a i 1 1 * a i 0 0 = -1 by linear_combination -hd]
        norm_num
    · have hx : (x : ℕ) = 0 := by
        rcases hall ⟨i, ⟨0, (Nat.zero_le _).trans_lt x.2⟩⟩ with h | h
        · exact (congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)).symm
        · exact absurd (congrArg Sigma.fst h) hij
      have hy : (y : ℕ) = 0 := by
        rcases hall ⟨j, ⟨0, (Nat.zero_le _).trans_lt y.2⟩⟩ with h | h
        · exact absurd (congrArg Sigma.fst h).symm hij
        · exact (congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)).symm
      rw [show Fin.castLE (le_of_sum_eq ht i) x = 0 from Fin.ext hx,
        show Fin.castLE (le_of_sum_eq ht j) y = 0 from Fin.ext hy]
      exact H hij
  · intro H i j hij
    have ht : ∑ l, (Pi.single i 1 + Pi.single j 1 : Fin k → ℕ) l = 2 := by
      simp [Finset.sum_add_distrib]
    have h0 : 0 < (Pi.single i 1 + Pi.single j 1 : Fin k → ℕ) i := by simp
    have h1 : 0 < (Pi.single i 1 + Pi.single j 1 : Fin k → ℕ) j := by simp
    have h := H _ ht
    rwa [sq_detColumns a ht (p := ⟨i, ⟨0, h0⟩⟩) (q := ⟨j, ⟨0, h1⟩⟩)
      fun e => hij (congrArg Sigma.fst e)] at h

/-- A tuple is generic exactly if its lifts to cosets in `SL(2, ℂ)` are officially generic. -/
theorem isGeneric_iff_isGeneric {k : ℕ} (a : Fin (k + 1) → SL(2, ℂ)) :
    SignedVector.IsGeneric (fun i => SignedVector.ofMatrix (a i)) ↔
      Published2.Ptolemy.IsGeneric fun i => (a i : SL(2, ℂ) ⧸ Ptolemy.unipotentSubgroup 2) := by
  rw [isGeneric_iff_sqCoordinate]
  refine forall₂_congr fun t ht => ?_
  rw [sqCoordinate_coset, Published2.Ptolemy.coordinate_mk]
  exact pow_ne_zero_iff two_ne_zero

/-- A generic tuple is determined up to the diagonal action of `SL(2, ℂ)` by the determinants of
representatives of its vectors. -/
theorem exists_forall_mul_eq {k : ℕ} {a b : Fin (k + 2) → SL(2, ℂ)}
    (ha : SignedVector.IsGeneric fun i => SignedVector.ofMatrix (a i))
    (h : ∀ i j, a i 0 0 * a j 1 0 - a i 1 0 * a j 0 0 = b i 0 0 * b j 1 0 - b i 1 0 * b j 0 0) :
    ∃ g : SL(2, ℂ), ∀ i, SignedVector.ofMatrix (g * a i) = SignedVector.ofMatrix (b i) := by
  have hd : a 0 0 0 * a 1 1 0 - a 0 1 0 * a 1 0 0 ≠ 0 := fun h0 =>
    ha (show (0 : Fin (k + 2)) ≠ 1 by simp) ((pow_eq_zero_iff two_ne_zero).2 h0)
  generalize hD : a 0 0 0 * a 1 1 0 - a 0 1 0 * a 1 0 0 = D at hd
  have hD' : b 0 0 0 * b 1 1 0 - b 0 1 0 * b 1 0 0 = D := (h 0 1).symm.trans hD
  refine ⟨⟨!![
    (b 0 0 0 * a 1 1 0 - b 1 0 0 * a 0 1 0) / D, (b 1 0 0 * a 0 0 0 - b 0 0 0 * a 1 0 0) / D;
    (b 0 1 0 * a 1 1 0 - b 1 1 0 * a 0 1 0) / D, (b 1 1 0 * a 0 0 0 - b 0 1 0 * a 1 0 0) / D], ?_⟩,
    fun i => Quotient.sound (.inl (funext fun r => (mul_apply ..).trans ?_))⟩
  · rw [det_fin_two_of]
    field_simp
    linear_combination (b 0 0 0 * b 1 1 0 - b 0 1 0 * b 1 0 0) * hD + D * hD'
  · have h0 := h 0 i
    have h1 := h 1 i
    rw [Fin.sum_univ_two]
    fin_cases r
    · change (b 0 0 0 * a 1 1 0 - b 1 0 0 * a 0 1 0) / D * a i 0 0 +
        (b 1 0 0 * a 0 0 0 - b 0 0 0 * a 1 0 0) / D * a i 1 0 = b i 0 0
      field_simp
      linear_combination b 1 0 0 * h0 - b 0 0 0 * h1 + b i 0 0 * hD'
    · change (b 0 1 0 * a 1 1 0 - b 1 1 0 * a 0 1 0) / D * a i 0 0 +
        (b 1 1 0 * a 0 0 0 - b 0 1 0 * a 1 0 0) / D * a i 1 0 = b i 1 0
      field_simp
      linear_combination b 1 1 0 * h0 - b 0 1 0 * h1 + b i 1 0 * hD'

/-- The determinants up to sign do not determine a generic triple up to this action: multiplication
by `i` changes all three signs. -/
theorem exists_detSq_eq_and_not_exists_mul_eq : ∃ a b : Fin 3 → SL(2, ℂ),
    SignedVector.IsGeneric (fun i => SignedVector.ofMatrix (a i)) ∧
    (∀ i j, (SignedVector.ofMatrix (a i)).detSq (SignedVector.ofMatrix (a j)) =
      (SignedVector.ofMatrix (b i)).detSq (SignedVector.ofMatrix (b j))) ∧
    ¬ ∃ g : SL(2, ℂ), ∀ i, SignedVector.ofMatrix (g * a i) = SignedVector.ofMatrix (b i) := by
  refine ⟨fun i => ⟨!![((i : ℕ) : ℂ), -1; 1, 0], by simp⟩,
    fun i => ⟨!![I * ((i : ℕ) : ℂ), I; I, 0], by simp⟩, ?_, ?_, ?_⟩
  · intro i j hij
    change (((i : ℕ) : ℂ) * 1 - 1 * ((j : ℕ) : ℂ)) ^ 2 ≠ 0
    rw [mul_one, one_mul]
    exact pow_ne_zero _ (sub_ne_zero.2 fun h => hij (Fin.ext (Nat.cast_injective h)))
  · intro i j
    change (((i : ℕ) : ℂ) * 1 - 1 * ((j : ℕ) : ℂ)) ^ 2 =
      (I * ((i : ℕ) : ℂ) * I - I * (I * ((j : ℕ) : ℂ))) ^ 2
    linear_combination (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) ^ 2 * (1 - I ^ 2) * I_sq
  · rintro ⟨g, hg⟩
    have H : ∀ i : Fin 3, ∃ e : ℂ, e ^ 2 = 1 ∧ g 0 0 * (i : ℕ) + g 0 1 = e * (I * (i : ℕ)) ∧
        g 1 0 * (i : ℕ) + g 1 1 = e * I := fun i => by
      have h0 : ∀ r, (g.1 * !![((i : ℕ) : ℂ), -1; 1, 0]) r 0 = g r 0 * (i : ℕ) + g r 1 :=
        fun r => by simp [mul_apply, Fin.sum_univ_two]
      rcases Quotient.exact (hg i) with h | h
      · exact ⟨1, one_pow 2, (h0 0).symm.trans ((congrFun h 0).trans (one_mul _).symm),
          (h0 1).symm.trans ((congrFun h 1).trans (one_mul _).symm)⟩
      · exact ⟨-1, by norm_num, (h0 0).symm.trans ((congrFun h 0).trans (neg_one_mul _).symm),
          (h0 1).symm.trans ((congrFun h 1).trans (neg_one_mul _).symm)⟩
    obtain ⟨e, he, h0, h0'⟩ := H 0
    obtain ⟨f, -, h1, h1'⟩ := H 1
    obtain ⟨f', -, h2, h2'⟩ := H 2
    norm_num at h0 h0' h1 h1' h2 h2'
    have hf : f' = f := mul_right_cancel₀ I_ne_zero (by linear_combination h1 - h2 / 2 - h0 / 2)
    have hfe : f = e := mul_right_cancel₀ I_ne_zero (by
      rw [hf] at h2'
      linear_combination h2' - 2 * h1' + h0')
    have h3 : g 0 0 = e * I := by rw [← hfe, ← h1, h0, add_zero]
    have hg' := g.2
    rw [det_fin_two, h0, h0', h3] at hg'
    have : (-1 : ℂ) = 1 := by linear_combination hg' - I ^ 2 * he - I_sq
    norm_num at this

/-- Two matrices have the same official coset in `PSL(2, ℂ)` exactly if they have the same vector up
to sign. -/
theorem coset_eq_iff (a b : SL(2, ℂ)) :
    coset a = coset b ↔ SignedVector.ofMatrix a = SignedVector.ofMatrix b := by
  rw [ofMatrix_eq_iff]
  refine QuotientGroup.eq.trans ⟨?_, ?_⟩
  · rintro ⟨u, hu, hab⟩
    rcases QuotientGroup.eq.1 hab with h | h
    · left
      rwa [← show u = a⁻¹ * b from inv_mul_eq_one.1 (Subtype.ext h)]
    · right
      rwa [← show u = -(a⁻¹ * b) from inv_mul_eq_one.1 (Subtype.ext (by
        rw [mul_neg, SpecialLinearGroup.coe_neg, h, neg_neg]; rfl))]
  · rintro (h | h)
    · exact ⟨_, h, rfl⟩
    · exact ⟨_, h, QuotientGroup.eq.2 (.inr (by rw [inv_neg, neg_mul, inv_mul_cancel]; rfl))⟩

end Official

/-! ### Chains -/

/-- The `0`-chains are the formal combinations of vectors up to sign. -/
theorem nonempty_chain_zero : Nonempty (Chain 0 ≃+ (SignedVector →₀ ℤ)) :=
  ⟨Finsupp.domCongr
    { toFun := fun v => v.1 0
      invFun := fun u => ⟨fun _ => u, fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩
      left_inv := fun v => Subtype.ext (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0])
      right_inv := fun _ => rfl }⟩

/-- There are uncountably many `0`-chains. -/
theorem uncountable_chain_zero : Uncountable (Chain 0) := by
  obtain ⟨e⟩ := nonempty_chain_zero
  have h₀ : Uncountable ℂ := Set.not_countable_univ_iff.1 not_countable_complex
  let v : ℂ → SignedVector := fun z => SignedVector.ofMatrix ⟨!![z, -1; 1, 0], by simp⟩
  have hd : ∀ z w, (v z).detSq (v w) = (z * 1 - 1 * w) ^ 2 := fun _ _ => rfl
  have hv : Function.Injective v := fun z w h => by
    have h1 : (v z).detSq (v w) = (v w).detSq (v w) := by rw [h]
    simpa [hd, sub_eq_zero] using h1
  have h' : Uncountable SignedVector := hv.uncountable
  exact (e.symm.injective.comp (Finsupp.single_left_injective (one_ne_zero (α := ℤ)))).uncountable

/-- Logarithms do not matter for chains: there are different decorated simplices with the same
vectors, which give one generator only. -/
theorem exists_ne_and_single_eq : ∃ S T : DecoratedSimplex (Fin 2), S ≠ T ∧
    (Finsupp.single ⟨S.vertex, S.isGeneric⟩ 1 : Chain 1) =
      Finsupp.single ⟨T.vertex, T.isGeneric⟩ 1 := by
  obtain ⟨v, hv⟩ := exists_isGeneric 2
  obtain ⟨S, hS, h1⟩ := (edgeLog_sub_mem v hv _).2 ⟨1, rfl⟩
  refine ⟨S, ofVertices v hv, fun h => ?_, by simp only [hS]; rfl⟩
  rw [h, left_eq_add] at h1
  simp [Real.pi_ne_zero] at h1

/-- The boundary of a generic tuple is the alternating sum of its faces. -/
theorem boundary_single (k : ℕ) (v : Fin (k + 2) → SignedVector)
    (hv : SignedVector.IsGeneric v) :
    boundary k (Finsupp.single ⟨v, hv⟩ 1) = ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      Finsupp.single ⟨fun j => v (i.succAbove j),
        hv.comp i.succAbove_right_injective⟩ 1 := by
  simp [boundary]

/-- The boundary of a boundary is zero. -/
theorem boundary_boundary (k : ℕ) (c : Chain (k + 2)) : boundary k (boundary (k + 1) c) = 0 := by
  suffices h : (boundary k).comp (boundary (k + 1)) = 0 from DFunLike.congr_fun h c
  refine Finsupp.addHom_ext' fun ⟨v, hv⟩ => AddMonoidHom.ext_int ?_
  change boundary k (boundary (k + 1) (Finsupp.single ⟨v, hv⟩ 1)) = 0
  rw [boundary_single, map_sum]
  simp only [map_zsmul, boundary_single, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    simp only [Fin.succAbove_succAbove_succAbove_predAbove, Fin.neg_one_pow_succAbove_add_predAbove,
      neg_smul]
    exact add_neg_cancel _
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · simp
  · rintro ⟨i, j⟩ -
    exact Prod.ext (Fin.succAbove_succAbove_predAbove i j) (Fin.predAbove_predAbove_succAbove i j)

/-- The `0`-chain of a vector up to sign. -/
def point (u : SignedVector) : Chain 0 :=
  Finsupp.single ⟨fun _ => u, fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩ 1

/-- The boundary of a pair is its last vector minus its first one, so not zero. -/
theorem boundary_pair (v : Fin 2 → SignedVector)
    (hv : SignedVector.IsGeneric v) :
    boundary 0 (Finsupp.single ⟨v, hv⟩ 1) = point (v 1) - point (v 0) := by
  have h : ∀ i : Fin 2, Finsupp.single ⟨fun j : Fin 1 => v (i.succAbove j),
      hv.comp i.succAbove_right_injective⟩ 1 = point (v i.rev) := fun i => by
    refine congrArg (Finsupp.single · 1) (Subtype.ext (funext fun j => congrArg v ?_))
    fin_cases j
    fin_cases i <;> rfl
  rw [boundary_single, Fin.sum_univ_two, h, h, sub_eq_add_neg]
  simp

/-- For finitely many vectors there is one that is proportional to none of them. -/
theorem exists_detSq_ne_zero {s : Set SignedVector} (hs : s.Finite) :
    ∃ v : SignedVector, ∀ u ∈ s, v.detSq u ≠ 0 := by
  let V : ℂ → SignedVector := fun z => SignedVector.ofMatrix ⟨!![z, -1; 1, 0], by simp⟩
  have h : (⋃ u ∈ s, {z | (V z).detSq u = 0}).Finite := hs.biUnion fun u _ => by
    refine Set.Subsingleton.finite fun z hz w hw => ?_
    induction u using Quotient.inductionOn with
    | h u =>
      have hz' : z * u.1 1 - 1 * u.1 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hz
      have hw' : w * u.1 1 - 1 * u.1 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 hw
      by_cases h1 : u.1 1 = 0
      · rw [h1] at hz'
        exact absurd (funext fun i => by fin_cases i <;> simp_all) u.2
      · exact mul_right_cancel₀ h1 (by linear_combination hz' - hw')
  obtain ⟨z, hz⟩ := h.exists_notMem
  exact ⟨V z, fun u hu h0 => hz (Set.mem_biUnion hu h0)⟩

/-- The cone with the vertex `u`: it puts `u` in front of the tuples for which the result is
generic. -/
def cone (u : SignedVector) (k : ℕ) : Chain k →+ Chain (k + 1) := by
  classical
  exact Finsupp.liftAddHom fun v => zmultiplesHom _
    (if h : SignedVector.IsGeneric (Fin.cons (α := fun _ => SignedVector) u v.1) then
      Finsupp.single ⟨_, h⟩ 1 else 0)

/-- A vector in front of a generic tuple, proportional to none of its vectors. -/
theorem pairwise_cons {u : SignedVector} {k : ℕ} {v : Fin (k + 1) → SignedVector}
    (hv : SignedVector.IsGeneric v) (hu : ∀ i, u.detSq (v i) ≠ 0) :
    SignedVector.IsGeneric (Fin.cons (α := fun _ => SignedVector) u v) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact fun h => absurd rfl h
  · exact fun _ => hu j
  · exact fun _ => (SignedVector.detSq_comm _ _).trans_ne (hu i)
  · exact fun h => hv fun e => h (congrArg Fin.succ e)

theorem cone_single {u : SignedVector} {k : ℕ} {v : Fin (k + 1) → SignedVector}
    (hv : SignedVector.IsGeneric v) (hu : ∀ i, u.detSq (v i) ≠ 0) :
    cone u k (Finsupp.single ⟨v, hv⟩ 1) = Finsupp.single ⟨_, pairwise_cons hv hu⟩ 1 := by
  simp [cone, pairwise_cons hv hu]

theorem boundary_cone {u : SignedVector} {k : ℕ} {v : Fin (k + 2) → SignedVector}
    (hv : SignedVector.IsGeneric v) (hu : ∀ i, u.detSq (v i) ≠ 0) :
    boundary (k + 1) (cone u (k + 1) (Finsupp.single ⟨v, hv⟩ 1)) +
      cone u k (boundary k (Finsupp.single ⟨v, hv⟩ 1)) = Finsupp.single ⟨v, hv⟩ 1 := by
  rw [cone_single hv hu, boundary_single, boundary_single, Fin.sum_univ_succ, map_sum, add_assoc,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  · simp
  · intro i _
    rw [map_zsmul, cone_single _ fun j => hu _]
    have h : (fun j => Fin.cons (α := fun _ => SignedVector) u v (i.succ.succAbove j)) =
        Fin.cons (α := fun _ => SignedVector) u fun j => v (i.succAbove j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
    simp only [h, Fin.val_succ, pow_succ]
    simp

/-- A homomorphism that fixes the tuples of a chain fixes the chain. -/
theorem map_eq_self {k : ℕ} (φ : Chain k →+ Chain k) {c : Chain k}
    (h : ∀ v ∈ c.support, φ (Finsupp.single v 1) = Finsupp.single v 1) : φ c = c := by
  have h1 : ∀ v, Finsupp.single v (c v) = c v • (Finsupp.single v 1 : Chain k) := fun v => by simp
  conv_rhs => rw [← c.sum_single]
  conv_lhs => rw [← c.sum_single]
  rw [map_finsuppSum]
  exact Finset.sum_congr rfl fun v hv => by simp only [h1, map_zsmul, h v hv]

/-- There is a vector that is proportional to no vector of a chain. -/
theorem exists_cone {k : ℕ} (c : Chain k) :
    ∃ u : SignedVector, ∀ v ∈ c.support, ∀ i, u.detSq (v.1 i) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_detSq_ne_zero
    (c.support.finite_toSet.biUnion fun v _ => Set.finite_range v.1)
  exact ⟨u, fun v hv i => hu _ (Set.mem_biUnion hv ⟨i, rfl⟩)⟩

/-- The complex of chains is acyclic: in positive degree every cycle is a boundary. -/
theorem exists_boundary_eq {k : ℕ} {c : Chain (k + 1)} (hc : boundary k c = 0) :
    ∃ d, boundary (k + 1) d = c := by
  obtain ⟨u, hu⟩ := exists_cone c
  have h := map_eq_self ((boundary (k + 1)).comp (cone u (k + 1)) + (cone u k).comp (boundary k))
    fun v hv => boundary_cone v.2 (hu v hv)
  refine ⟨cone u (k + 1) c, ?_⟩
  rwa [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hc, map_zero,
    add_zero] at h

/-- In degree zero the boundaries are the chains with the sum zero of the coefficients. -/
theorem exists_boundary_zero_eq_iff (c : Chain 0) :
    (∃ d, boundary 0 d = c) ↔ c.sum (fun _ a => a) = 0 := by
  let ε : Chain 0 →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ
  change _ ↔ ε c = 0
  have hε : ∀ u, ε (point u) = 1 := fun u => by simp [ε, point]
  constructor
  · rintro ⟨d, rfl⟩
    suffices h : ε.comp (boundary 0) = 0 from DFunLike.congr_fun h d
    refine Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int ?_
    change ε (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_pair v.1 v.2, map_sub, hε, hε, sub_self]
  · intro hc
    obtain ⟨u, hu⟩ := exists_cone c
    have h := map_eq_self ((boundary 0).comp (cone u 0) +
      (zmultiplesHom (Chain 0) (point u)).comp ε) (c := c) fun v hv => by
        have hp : point (v.1 0) = Finsupp.single v 1 :=
          congrArg (Finsupp.single · 1) (Subtype.ext (funext fun i => by fin_cases i; rfl))
        rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          cone_single v.2 (hu v hv), boundary_pair, ← hp, hε]
        simp
    refine ⟨cone u 0 c, ?_⟩
    rwa [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hc, map_zero,
      add_zero] at h

end Published3.DecoratedSimplexSanity

end
