import Canon.RingTheory.NoncommutativeTorus.Groebner

open QuantumTorus

namespace QuantumTorus.GroebnerSanity

/-- Identity indexing of two edges: `(0, 5) ≺_I (1, 0)`, the first-indexed edge decides. -/
theorem indexedLex_refl_lt :
    (Pi.indexedLexOrder (α := ℤ) (Equiv.refl (Fin 2))).lt ![0, 5] ![1, 0] :=
  Exists.intro 0 ⟨fun j hj => absurd hj (Fin.not_lt_zero j), by simp [Pi.indexedLex]⟩

/-- Swapped indexing (`e₁ = 1`, `e₂ = 0`): `(5, 0) ≺_I (0, 1)`, edge `1` is compared first. -/
theorem indexedLex_swap_lt :
    (Pi.indexedLexOrder (α := ℤ) (Equiv.swap (0 : Fin 2) 1)).lt ![5, 0] ![0, 1] :=
  Exists.intro 0 ⟨fun j hj => absurd hj (Fin.not_lt_zero j), by simp [Pi.indexedLex]⟩

/-- The extension to `−∞` keeps the order on weights: `(5, 0) ≺_I (0, 1)` for the swapped
indexing, and `−∞` lies below every weight. -/
theorem indexedLexWithBot_swap :
    (Pi.indexedLexOrderWithBot (α := ℤ) (Equiv.swap (0 : Fin 2) 1)).lt
      ((![5, 0] : Fin 2 → ℤ) : WithBot (Fin 2 → ℤ)) ((![0, 1] : Fin 2 → ℤ) : WithBot (Fin 2 → ℤ)) ∧
    (Pi.indexedLexOrderWithBot (α := ℤ) (Equiv.swap (0 : Fin 2) 1)).lt
      ⊥ ((![0, 0] : Fin 2 → ℤ) : WithBot (Fin 2 → ℤ)) :=
  ⟨WithBot.coe_lt_coe.2 (Exists.intro 0
      ⟨fun j hj => absurd hj (Fin.not_lt_zero j), by simp [Pi.indexedLex]⟩),
    WithBot.bot_lt_coe _⟩

variable {k : Type*} [CommRing k] (t : kˣ)

/-- `regRep` sends `l` to the shift `δ_x ↦ t^{x₂} δ_{x+(1,0)}`. -/
theorem regRep_l : regRep t (l t : QuantumTorus k t) =
    ↑(regShift (1, 0) fun x : ℤ × ℤ => t ^ x.2) := by
  rw [show ((l t : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
    RingQuot.mkAlgHom k (rel k t) (MonoidAlgebra.single (FreeGroup.of 0) 1) from rfl]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- `regRep` sends `m` to the shift `δ_x ↦ t^{-x₁} δ_{x+(0,1)}`. -/
theorem regRep_m : regRep t (m t : QuantumTorus k t) =
    ↑(regShift (0, 1) fun x : ℤ × ℤ => t ^ (-x.1)) := by
  rw [show ((m t : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
    RingQuot.mkAlgHom k (rel k t) (MonoidAlgebra.single (FreeGroup.of 1) 1) from rfl]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- `regShift a w` on a basis vector. -/
theorem regShift_single (a : ℤ × ℤ) (w : ℤ × ℤ → kˣ) (x : ℤ × ℤ) (c : k) :
    (regShift a w : Module.End k (ℤ × ℤ →₀ k)) (Finsupp.single x c) =
      Finsupp.single (x + a) (c * w x) := by
  simp [regShift, Finsupp.smul_single]

/-- Coefficients of `1`. -/
theorem coeff_one : coeff t (1 : QuantumTorus k t) = Finsupp.single (0, 0) 1 := by
  rw [show ((0, 0) : ℤ × ℤ) = 0 from rfl]
  simp [coeff]

/-- Coefficients of `l`. -/
theorem coeff_l : coeff t (monomial t (1, 0) : QuantumTorus k t) = Finsupp.single (1, 0) 1 := by
  simp [coeff, monomial, regRep_l, regShift_single]

/-- Test (Rieffel normalisation): `lm = t e_{1,1}`, so the coefficients of `lm` are
`t δ_{(1,1)}`. -/
theorem coeff_lm :
    coeff t (monomial t (1, 1) : QuantumTorus k t) = Finsupp.single (1, 1) (t : k) := by
  simp [coeff, monomial, regRep_l, regRep_m, regShift_single, Module.End.mul_apply]

/-- Coefficients of `m²`. -/
theorem coeff_m2 : coeff t (monomial t (0, 2) : QuantumTorus k t) = Finsupp.single (0, 2) 1 := by
  simp [coeff, monomial, regRep_m, regShift_single, Module.End.mul_apply, pow_two]

/-- Coefficients of `l + m²`. -/
theorem coeff_l_add_m2 :
    coeff t ((monomial t (1, 0) + monomial t (0, 2) : quantumPlane t) : QuantumTorus k t) =
      Finsupp.single (1, 0) 1 + Finsupp.single (0, 2) 1 := by
  rw [← coeff_l t, ← coeff_m2 t]
  simp only [coeff, Subalgebra.coe_add, map_add, LinearMap.add_apply]

/-- The leading exponent is the lexicographically largest exponent with nonzero
coefficient. -/
theorem leadingExp_eq (f : quantumPlane t) (e : ℕ × ℕ) (he : coeff t f ((e.1 : ℤ), (e.2 : ℤ)) ≠ 0)
    (h : ∀ e' : ℕ × ℕ, coeff t f ((e'.1 : ℤ), (e'.2 : ℤ)) ≠ 0 → toLex e' ≤ toLex e) :
    leadingExp t f = ↑(toLex e) := by
  unfold leadingExp
  apply le_antisymm
  · refine Finset.max_le fun a ha => ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    have hb' : planeCoeff t f b ≠ 0 := Finsupp.mem_support_iff.1 hb
    exact WithBot.coe_le_coe.2 (h b hb')
  · exact Finset.le_max (Finset.mem_map_of_mem _
      (Finsupp.mem_support_iff.2 (show planeCoeff t f e ≠ 0 from he)))

/-- Leading exponent of an element with a single nonzero coefficient. -/
theorem leadingExp_of_single (f : quantumPlane t) (e : ℕ × ℕ) (c : k) (hc : c ≠ 0)
    (hf : coeff t f = Finsupp.single ((e.1 : ℤ), (e.2 : ℤ)) c) :
    leadingExp t f = ↑(toLex e) :=
  leadingExp_eq t f e (by simpa [hf] using hc) fun e' he' => by
    rw [hf, Finsupp.single_apply] at he'
    split_ifs at he' with h
    · obtain rfl : e = e' := by simp [Prod.ext_iff] at h; exact Prod.ext h.1 h.2
      exact le_rfl
    · exact absurd rfl he'

/-- Leading term of an element with a single nonzero coefficient. -/
theorem leadingTerm_of_single (f : quantumPlane t) (e : ℕ × ℕ) (c : k) (hc : c ≠ 0)
    (hf : coeff t f = Finsupp.single ((e.1 : ℤ), (e.2 : ℤ)) c) :
    leadingTerm t f = (c * ((t ^ (-((e.1 * e.2 : ℕ) : ℤ)) : kˣ) : k)) • monomial t e := by
  simp only [leadingTerm, leadingCoeff, leadingExp_of_single t f e c hc hf, WithBot.unbotD_coe,
    ofLex_toLex, planeCoeff, Finsupp.comapDomain_apply, hf, Finsupp.single_eq_same]

/-- Degenerate case: `0` has leading exponent `⊥` (`−∞`) and leading term `0`. -/
theorem leading_zero :
    leadingExp t (0 : quantumPlane t) = ⊥ ∧ leadingTerm t (0 : quantumPlane t) = 0 := by
  have h0 : planeCoeff t (0 : quantumPlane t) = 0 := by
    ext e; simp [planeCoeff, coeff]
  exact ⟨by simp [leadingExp, h0], by simp [leadingTerm, leadingCoeff, h0]⟩

variable [Nontrivial k]

/-- `lt(1) = 1`. -/
theorem leadingTerm_one : leadingTerm t (1 : quantumPlane t) = 1 := by
  rw [leadingTerm_of_single t 1 (0, 0) 1 one_ne_zero (by simpa using coeff_one t)]
  ext
  simp [monomial]

/-- `lt(l) = l`. -/
theorem leadingTerm_l : leadingTerm t (monomial t (1, 0)) = monomial t (1, 0) := by
  rw [leadingTerm_of_single t _ (1, 0) 1 one_ne_zero (by simpa using coeff_l t)]
  simp

/-- `lt(m²) = m²`. -/
theorem leadingTerm_m2 : leadingTerm t (monomial t (0, 2)) = monomial t (0, 2) := by
  rw [leadingTerm_of_single t _ (0, 2) 1 one_ne_zero (by simpa using coeff_m2 t)]
  simp

/-- Characterisation: in `C_t[l, m]` the `l`-exponent is compared first, and the leading power
product is the largest one: the leading power product of `l + m²` is `l`, not `m²`. -/
theorem leadingExp_l_add_m2 :
    leadingExp t (monomial t (1, 0) + monomial t (0, 2)) = ↑(toLex ((1, 0) : ℕ × ℕ)) := by
  unfold leadingExp
  apply le_antisymm
  · refine Finset.max_le fun a ha => ?_
    obtain ⟨⟨p, q⟩, hb, rfl⟩ := Finset.mem_map.1 ha
    have hne : planeCoeff t (monomial t (1, 0) + monomial t (0, 2)) (p, q) ≠ 0 :=
      Finsupp.mem_support_iff.1 hb
    refine WithBot.coe_le_coe.2 ?_
    rw [Equiv.toEmbedding_apply, Prod.Lex.toLex_le_toLex]
    by_contra hc
    apply hne
    change coeff t _ ((p : ℤ), (q : ℤ)) = 0
    rw [coeff_l_add_m2, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg,
      if_neg, add_zero]
    · simp only [Prod.mk.injEq]; omega
    · simp only [Prod.mk.injEq]; omega
  · refine Finset.le_max (Finset.mem_map_of_mem _ (Finsupp.mem_support_iff.2 ?_))
    change coeff t _ (((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ≠ 0
    rw [coeff_l_add_m2]
    simp

/-- Characterisation: the leading term of `l + m²` is `l`. -/
theorem leadingTerm_l_add_m2 :
    leadingTerm t (monomial t (1, 0) + monomial t (0, 2)) = monomial t (1, 0) := by
  simp only [leadingTerm, leadingCoeff, planeCoeff, leadingExp_l_add_m2, WithBot.unbotD_coe,
    ofLex_toLex, Finsupp.comapDomain_apply, coeff_l_add_m2]
  simp

/-- Test (normalisation): `lm = t e_{1,1}`, so the leading coefficient of `lm` is `t` (the
coefficient in Rieffel's basis) and its leading term is `lm` itself. -/
theorem leading_lm :
    leadingCoeff t (monomial t (1, 1)) = t ∧
      leadingTerm t (monomial t (1, 1)) = monomial t (1, 1) := by
  have hc : (t : k) ≠ 0 := t.ne_zero
  refine ⟨?_, ?_⟩
  · simp [leadingCoeff, planeCoeff,
      leadingExp_of_single t _ (1, 1) _ hc (by simpa using coeff_lm t), coeff_lm]
  · simp [leadingTerm, leadingCoeff, planeCoeff,
      leadingExp_of_single t _ (1, 1) _ hc (by simpa using coeff_lm t), coeff_lm]

/-- `m² ≠ 0`, `l ≠ 1` and `l ≠ l + m²`, read off from coefficients. -/
theorem l_ne : monomial t (1, 0) ≠ (1 : quantumPlane t) ∧
    monomial t (1, 0) ≠ monomial t (1, 0) + monomial t (0, 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun x : quantumPlane t => coeff t (x : QuantumTorus k t) (0, 0)) h
    simp only [coeff_l] at this
    simp [coeff_one] at this
  · have := congrArg (fun x : quantumPlane t => coeff t (x : QuantumTorus k t) (0, 2)) h
    simp only [coeff_l, coeff_l_add_m2] at this
    simp at this

omit [Nontrivial k] in
/-- `regRep` of an element of `C_t[l, m]` preserves the vectors supported on `r > 0`. -/
theorem regRep_supported (a : QuantumTorus k t) (ha : a ∈ quantumPlane t) :
    ∀ v ∈ Finsupp.supported k k {x : ℤ × ℤ | 0 < x.1},
      regRep t a v ∈ Finsupp.supported k k {x : ℤ × ℤ | 0 < x.1} := by
  have shift : ∀ (b : ℤ × ℤ) (w : ℤ × ℤ → kˣ), 0 ≤ b.1 →
      ∀ v ∈ Finsupp.supported k k {x : ℤ × ℤ | 0 < x.1},
        (regShift b w : Module.End k (ℤ × ℤ →₀ k)) v ∈
          Finsupp.supported k k {x : ℤ × ℤ | 0 < x.1} := by
    intro b w hb v hv
    have hle : Finsupp.supported k k {x : ℤ × ℤ | 0 < x.1} ≤
        (Finsupp.supported k k {x : ℤ × ℤ | 0 < x.1}).comap
          (regShift b w : Module.End k (ℤ × ℤ →₀ k)) := by
      conv_lhs => rw [Finsupp.supported_eq_span_single]
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, regShift_single]
      exact Finsupp.single_mem_supported k _ (by simp at hx ⊢; omega)
    exact hle hv
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [regRep_l]; exact shift _ _ (by simp)
    · rw [regRep_m]; exact shift _ _ (by simp)
  | algebraMap r => intro v hv; simpa using Submodule.smul_mem _ r hv
  | add x y _ _ hx hy => intro v hv; simpa using add_mem (hx v hv) (hy v hv)
  | mul x y _ _ hx hy => intro v hv; simpa [Module.End.mul_apply] using hx _ (hy v hv)

/-- Non-instance: `{l, l + m²}` generates its left ideal `I` but is not a Gröbner basis of it, since
`m² ∈ I` has leading term `m²`, which is not a left multiple of `l = lt(l) = lt(l + m²)`. -/
theorem not_isGroebnerBasis_l_l_add_m2 :
    ¬ IsGroebnerBasis t (Ideal.span {monomial t (1, 0), monomial t (1, 0) + monomial t (0, 2)})
      {monomial t (1, 0), monomial t (1, 0) + monomial t (0, 2)} := by
  rintro ⟨-, h⟩
  have hm : monomial t (0, 2) ∈
      Ideal.span {monomial t (1, 0), monomial t (1, 0) + monomial t (0, 2)} := by
    simpa using sub_mem (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Ideal.subset_span
        (Set.mem_insert (monomial t (1, 0)) {monomial t (1, 0) + monomial t (0, 2)}))
  have h2 := Ideal.subset_span (Set.mem_image_of_mem (leadingTerm t) hm)
  rw [← h, Set.image_pair, leadingTerm_l, leadingTerm_l_add_m2, Set.pair_eq_singleton,
    leadingTerm_m2] at h2
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h2
  have hv := regRep_supported t a a.2 (Finsupp.single (1, 0) 1)
    (Finsupp.single_mem_supported k _ (by simp))
  rw [Finsupp.mem_supported'] at hv
  have h0 := hv (0, 2) (by simp)
  have h1 := congrArg (fun x : quantumPlane t => coeff t (x : QuantumTorus k t) (0, 2)) ha
  simp only [coeff_m2, Finsupp.single_eq_same] at h1
  have h3 : coeff t ((a * monomial t (1, 0) : quantumPlane t) : QuantumTorus k t) (0, 2) = 0 := by
    simpa [coeff, monomial, regRep_l, regShift_single, Module.End.mul_apply] using h0
  exact zero_ne_one (h3.symm.trans h1)

/-- Leading terms of a set containing `1` span the unit ideal. -/
theorem span_leadingTerm_eq_top (S : Set (quantumPlane t)) (hS : (1 : quantumPlane t) ∈ S) :
    Ideal.span (leadingTerm t '' S) = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨1, hS, leadingTerm_one t⟩)

/-- Instance: `{1}` is a Gröbner basis of the unit ideal. -/
theorem isGroebnerBasis_top_one : IsGroebnerBasis t ⊤ {1} :=
  ⟨by simp, by rw [span_leadingTerm_eq_top t _ (by simp), span_leadingTerm_eq_top t _ (by simp)]⟩

omit [Nontrivial k] in
/-- Degenerate case: the empty set is a Gröbner basis of the zero ideal. -/
theorem isGroebnerBasis_bot_empty : IsGroebnerBasis t ⊥ ∅ := by
  refine ⟨Set.empty_subset _, ?_⟩
  simp [(leading_zero t).2]

/-- Non-instance: `{1, l, l + m²}` is a Gröbner basis of the unit ideal, but not a minimal one,
since `l` and `l + m²` have the same leading power product `l`. -/
theorem not_isMinimal_one_l_l_add_m2 :
    IsGroebnerBasis t ⊤ {1, monomial t (1, 0), monomial t (1, 0) + monomial t (0, 2)} ∧
    ¬ IsMinimalGroebnerBasis t ⊤ {1, monomial t (1, 0), monomial t (1, 0) + monomial t (0, 2)} := by
  have hG : IsGroebnerBasis t ⊤ {1, monomial t (1, 0), monomial t (1, 0) + monomial t (0, 2)} := by
    refine ⟨fun _ _ => Submodule.mem_top, ?_⟩
    rw [span_leadingTerm_eq_top t _ (by simp), span_leadingTerm_eq_top t _ (by simp)]
  refine ⟨hG, fun ⟨_, h⟩ => h (by simp) (by simp) (l_ne t).2 ?_⟩
  rw [leadingExp_l_add_m2, leadingExp_of_single t _ (1, 0) 1 one_ne_zero (by simpa using coeff_l t)]

/-- Instance: `{1}` is a minimal Gröbner basis of the unit ideal. -/
theorem isMinimal_top_one : IsMinimalGroebnerBasis t ⊤ {1} :=
  ⟨isGroebnerBasis_top_one t, Set.pairwise_singleton _ _⟩

/-- Non-instance: `{1, l}` is a minimal Gröbner basis of the unit ideal but not a reduced one: the
member `l` is a multiple of `1`, the leading power product of the other member. -/
theorem not_isReduced_one_l :
    IsMinimalGroebnerBasis t ⊤ {1, monomial t (1, 0)} ∧
    ¬ IsReducedGroebnerBasis t ⊤ {1, monomial t (1, 0)} := by
  have h1 : leadingExp t (1 : quantumPlane t) = ↑(toLex ((0, 0) : ℕ × ℕ)) :=
    leadingExp_of_single t 1 (0, 0) 1 one_ne_zero (by simpa using coeff_one t)
  have hl : leadingExp t (monomial t (1, 0)) = ↑(toLex ((1, 0) : ℕ × ℕ)) :=
    leadingExp_of_single t _ (1, 0) 1 one_ne_zero (by simpa using coeff_l t)
  have hG : IsGroebnerBasis t ⊤ {1, monomial t (1, 0)} := by
    refine ⟨fun _ _ => Submodule.mem_top, ?_⟩
    rw [span_leadingTerm_eq_top t _ (by simp), span_leadingTerm_eq_top t _ (by simp)]
  refine ⟨⟨hG, ?_⟩, fun ⟨_, h⟩ => ?_⟩
  · refine Set.pairwise_insert.2 ⟨Set.pairwise_singleton _ _, fun _ hb _ => ?_⟩
    rw [Set.mem_singleton_iff.1 hb, h1, hl]
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · refine h (by simp) (by simp) (l_ne t).1 (1, 0) ?_ (0, 0) h1 (Prod.mk_le_mk.2 ⟨by simp, le_rfl⟩)
    rw [Finsupp.mem_support_iff]
    simp [planeCoeff, coeff_l]

/-- Instance: `{1}` is a reduced Gröbner basis of the unit ideal. -/
theorem isReduced_top_one : IsReducedGroebnerBasis t ⊤ {1} :=
  ⟨isGroebnerBasis_top_one t, Set.pairwise_singleton _ _⟩

/-- Instance: `{1, l}` is a minimal Gröbner basis of the unit ideal; its two members have the
distinct leading power products `1` and `l`, so the pairwise clause is not vacuous. -/
theorem isMinimal_top_one_l : IsMinimalGroebnerBasis t ⊤ {1, monomial t (1, 0)} :=
  (not_isReduced_one_l t).1

/-- `{0, 1}` is a Gröbner basis of the unit ideal. -/
theorem isGroebnerBasis_top_zero_one : IsGroebnerBasis t ⊤ {0, 1} :=
  ⟨fun _ _ => Submodule.mem_top,
    by rw [span_leadingTerm_eq_top t _ (by simp), span_leadingTerm_eq_top t _ (by simp)]⟩

/-- Degenerate case: `{0, 1}` is a minimal Gröbner basis of the unit ideal, since the leading power
product `⊥` (`−∞`) of `0` differs from the leading power product `1` of `1`. -/
theorem isMinimal_top_zero_one : IsMinimalGroebnerBasis t ⊤ {0, 1} := by
  have h1 : leadingExp t (1 : quantumPlane t) = ↑(toLex ((0, 0) : ℕ × ℕ)) :=
    leadingExp_of_single t 1 (0, 0) 1 one_ne_zero (by simpa using coeff_one t)
  refine ⟨isGroebnerBasis_top_zero_one t, Set.pairwise_pair.2 fun _ => ?_⟩
  rw [(leading_zero t).1, h1]
  exact ⟨WithBot.bot_ne_coe, WithBot.coe_ne_bot⟩

/-- Degenerate case: `{0, 1}` is a reduced Gröbner basis of the unit ideal: `0` has no power
products, and no leading power product that could divide another. -/
theorem isReduced_top_zero_one : IsReducedGroebnerBasis t ⊤ {0, 1} := by
  refine ⟨isGroebnerBasis_top_zero_one t, Set.pairwise_pair.2 fun _ => ⟨?_, ?_⟩⟩
  · intro e he
    simp [planeCoeff, coeff] at he
  · intro _ _ d hd
    rw [(leading_zero t).1] at hd
    exact absurd hd WithBot.bot_ne_coe

omit [Nontrivial k] in
/-- Coefficients of `m`. -/
theorem coeff_m : coeff t (monomial t (0, 1) : QuantumTorus k t) = Finsupp.single (0, 1) 1 := by
  simp [coeff, monomial, regRep_m, regShift_single]

omit [Nontrivial k] in
/-- `regRep` of an element of `C_t[l, m]` preserves the vectors supported on
`ℕ² \ {(0, 0)}`. -/
theorem regRep_supported_ne_zero (a : QuantumTorus k t) (ha : a ∈ quantumPlane t) :
    ∀ v ∈ Finsupp.supported k k {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 < x.1 + x.2},
      regRep t a v ∈ Finsupp.supported k k {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 < x.1 + x.2} := by
  have shift : ∀ (b : ℤ × ℤ) (w : ℤ × ℤ → kˣ), 0 ≤ b.1 → 0 ≤ b.2 →
      ∀ v ∈ Finsupp.supported k k {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 < x.1 + x.2},
        (regShift b w : Module.End k (ℤ × ℤ →₀ k)) v ∈
          Finsupp.supported k k {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 < x.1 + x.2} := by
    intro b w hb₁ hb₂ v hv
    have hle : Finsupp.supported k k {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 < x.1 + x.2} ≤
        (Finsupp.supported k k {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 < x.1 + x.2}).comap
          (regShift b w : Module.End k (ℤ × ℤ →₀ k)) := by
      conv_lhs => rw [Finsupp.supported_eq_span_single]
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, regShift_single]
      exact Finsupp.single_mem_supported k _ (by simp at hx ⊢; omega)
    exact hle hv
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [regRep_l]; exact shift _ _ (by simp) (by simp)
    · rw [regRep_m]; exact shift _ _ (by simp) (by simp)
  | algebraMap r => intro v hv; simpa using Submodule.smul_mem _ r hv
  | add x y _ _ hx hy => intro v hv; simpa using add_mem (hx v hv) (hy v hv)
  | mul x y _ _ hx hy => intro v hv; simpa [Module.End.mul_apply] using hx _ (hy v hv)

omit [Nontrivial k] in
/-- Every element of the left ideal generated by `m` and `l + m²` has no constant term. -/
theorem planeCoeff_zero_of_mem_span_m_l_add_m2 (f : quantumPlane t)
    (hf : f ∈ Ideal.span {monomial t (0, 1), monomial t (1, 0) + monomial t (0, 2)}) :
    planeCoeff t f (0, 0) = 0 := by
  have key : coeff t (f : QuantumTorus k t) ∈
      Finsupp.supported k k {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 < x.1 + x.2} := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [coeff_m]; exact Finsupp.single_mem_supported k _ (by simp)
      · rw [coeff_l_add_m2]
        exact add_mem (Finsupp.single_mem_supported k _ (by simp))
          (Finsupp.single_mem_supported k _ (by simp))
    | zero => simp [coeff]
    | add x y _ _ hx hy =>
      simpa only [coeff, Subalgebra.coe_add, map_add, LinearMap.add_apply] using add_mem hx hy
    | smul a x _ hx =>
      simpa [coeff, Module.End.mul_apply] using regRep_supported_ne_zero t a a.2 _ hx
  change coeff t f (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) = 0
  simpa using (Finsupp.mem_supported' k _).1 key (0, 0) (by simp)

/-- `lt(m) = m`. -/
theorem leadingTerm_m : leadingTerm t (monomial t (0, 1)) = monomial t (0, 1) := by
  rw [leadingTerm_of_single t _ (0, 1) 1 one_ne_zero (by simpa using coeff_m t)]
  simp

/-- Non-instance separating reducedness from its weakening to leading power products: `{m, l + m²}`
is a minimal Gröbner basis of the left ideal `I` it generates (its leading terms `m` and `l` span
the leading terms of `I`), but not a reduced one: the lower power product `m²` of `l + m²` is a
multiple of the member `m`, although neither leading power product divides the other. -/
theorem isMinimal_not_isReduced_m_l_add_m2 :
    IsMinimalGroebnerBasis t (Ideal.span {monomial t (0, 1), monomial t (1, 0) + monomial t (0, 2)})
      {monomial t (0, 1), monomial t (1, 0) + monomial t (0, 2)} ∧
    ¬ IsReducedGroebnerBasis t
      (Ideal.span {monomial t (0, 1), monomial t (1, 0) + monomial t (0, 2)})
      {monomial t (0, 1), monomial t (1, 0) + monomial t (0, 2)} := by
  set I := Ideal.span {monomial t (0, 1), monomial t (1, 0) + monomial t (0, 2)}
  have hm : leadingExp t (monomial t (0, 1)) = ↑(toLex ((0, 1) : ℕ × ℕ)) :=
    leadingExp_of_single t _ (0, 1) 1 one_ne_zero (by simpa using coeff_m t)
  have hne : monomial t (0, 1) ≠ monomial t (1, 0) + monomial t (0, 2) := fun h => by
    have := congrArg (fun x : quantumPlane t => coeff t (x : QuantumTorus k t) (0, 1)) h
    simp only [coeff_m, coeff_l_add_m2] at this
    simp at this
  have hspan : Ideal.span (leadingTerm t ''
      {monomial t (0, 1), monomial t (1, 0) + monomial t (0, 2)}) =
      Ideal.span {monomial t (0, 1), monomial t (1, 0)} := by
    rw [Set.image_pair, leadingTerm_m, leadingTerm_l_add_m2]
  have hmon : ∀ e : ℕ × ℕ, e ≠ (0, 0) →
      monomial t e ∈ Ideal.span {monomial t (0, 1), monomial t (1, 0)} := by
    rintro ⟨p, _ | q⟩ h
    · cases p with
      | zero => exact absurd rfl h
      | succ p =>
        rw [show monomial t (p + 1, 0) = monomial t (p, 0) * monomial t (1, 0) from
          Subtype.ext (by simp [monomial, pow_succ])]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [show monomial t (p, q + 1) = monomial t (p, q) * monomial t (0, 1) from
        Subtype.ext (by simp [monomial, pow_succ, mul_assoc])]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hG : IsGroebnerBasis t I {monomial t (0, 1), monomial t (1, 0) + monomial t (0, 2)} := by
    refine ⟨Ideal.subset_span, le_antisymm (Ideal.span_mono (Set.image_mono Ideal.subset_span))
      (Ideal.span_le.2 ?_)⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, hspan]
    by_cases h0 : ofLex ((leadingExp t f).unbotD (toLex (0, 0))) = (0, 0)
    · have hc : leadingCoeff t f = 0 := by
        rw [leadingCoeff, h0]; exact planeCoeff_zero_of_mem_span_m_l_add_m2 t f hf
      simp [leadingTerm, hc]
    · simp only [leadingTerm]
      exact Submodule.smul_of_tower_mem _ _ (hmon _ h0)
  refine ⟨⟨hG, Set.pairwise_pair.2 fun _ => ?_⟩, fun ⟨_, h⟩ => ?_⟩
  · rw [hm, leadingExp_l_add_m2]
    exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · refine h (by simp) (by simp) hne.symm (0, 2) ?_ (0, 1) hm (Prod.mk_le_mk.2 ⟨le_rfl, by simp⟩)
    rw [Finsupp.mem_support_iff]
    change coeff t ((monomial t (1, 0) + monomial t (0, 2) : quantumPlane t) : QuantumTorus k t)
      (((0 : ℕ) : ℤ), ((2 : ℕ) : ℤ)) ≠ 0
    rw [coeff_l_add_m2]
    simp

end QuantumTorus.GroebnerSanity

/-! ### Minimal bases in the sense of other texts

Other texts call a Gröbner basis minimal if no leading power product divides that of another
member. -/

namespace ComplementaryLemmas.Groebner

variable {k : Type*} [CommRing k] {t : kˣ} {I : Ideal (quantumPlane t)} {G : Set (quantumPlane t)}

/-- In a reduced Gröbner basis no leading power product divides that of another member. -/
theorem pairwise_not_le_of_isReduced (hG : IsReducedGroebnerBasis t I G) :
    G.Pairwise fun f g => ∀ d e : ℕ × ℕ, leadingExp t f = ↑(toLex e) →
      leadingExp t g = ↑(toLex d) → ¬d ≤ e := by
  intro f hf g hg hfg d e he hd
  refine hG.2 hf hg hfg e ?_ d hd
  obtain ⟨e', he', h⟩ := Finset.mem_map.1 (Finset.mem_of_max he)
  rwa [← toLex.injective h]

/-- A Gröbner basis that is minimal in the sense of other texts is minimal. -/
theorem isMinimal_of_pairwise_not_le (hG : IsGroebnerBasis t I G)
    (h0 : ∀ f ∈ G, leadingExp t f ≠ ⊥)
    (h : G.Pairwise fun f g => ∀ d e : ℕ × ℕ, leadingExp t f = ↑(toLex e) →
      leadingExp t g = ↑(toLex d) → ¬d ≤ e) : IsMinimalGroebnerBasis t I G := by
  refine ⟨hG, fun f hf g hg hfg he => ?_⟩
  obtain ⟨e, h1⟩ := WithBot.ne_bot_iff_exists.1 (h0 f hf)
  exact h hf hg hfg (ofLex e) (ofLex e) h1.symm (he.symm.trans h1.symm) le_rfl

/-- A reduced Gröbner basis without the element `0` is minimal, in both senses. -/
theorem isMinimal_of_isReduced (hG : IsReducedGroebnerBasis t I G)
    (h0 : ∀ f ∈ G, leadingExp t f ≠ ⊥) : IsMinimalGroebnerBasis t I G :=
  isMinimal_of_pairwise_not_le hG.1 h0 (pairwise_not_le_of_isReduced hG)

end ComplementaryLemmas.Groebner
