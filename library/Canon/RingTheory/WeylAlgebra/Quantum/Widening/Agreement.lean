import Canon.RingTheory.WeylAlgebra.Quantum

noncomputable section

namespace QWeylAlgebra

open scoped Pointwise

variable {K : Type*} [Field K] {p : Kˣ} {ι : Type*}

/-- The printed degree filtration against `QWeylAlgebra.degFiltration`. The source prints `F_m` as
the subspace of `A_r` spanned by the polynomials in `Q_i, E_i` of total degree `≤ m`, that is the
`K`-span of the products of at most `m` of the generators `Q_i, E_i`; the definition is the
submodule power `(1 ⊔ span_K {Q_i, E_i}) ^ m`. The two are equal for every `m`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §2.1, unnumbered, p. 1259. -/
theorem degFiltration_eq_span_listProd (m : ℕ) :
    (degFiltration m : Submodule K (QWeylAlgebra K p ι)) =
      Submodule.span K {a | ∃ l : List (QWeylAlgebra K p ι), l.length ≤ m ∧
        (∀ x ∈ l, x ∈ Set.range Q ∪ Set.range E) ∧ l.prod = a} := by
  set S : Set (QWeylAlgebra K p ι) := Set.range Q ∪ Set.range E
  have hX : (1 ⊔ Submodule.span K S : Submodule K (QWeylAlgebra K p ι)) =
      Submodule.span K ({1} ∪ S) := by
    rw [Submodule.span_union {1} S, Submodule.one_eq_span]
  have hsub : ∀ n : ℕ, (({1} ∪ S) ^ n : Set (QWeylAlgebra K p ι)) ⊆
      {a | ∃ l : List (QWeylAlgebra K p ι), l.length ≤ n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = a} := by
    intro n
    induction n with
    | zero =>
      intro a ha
      rw [pow_zero, Set.mem_one] at ha
      exact ⟨[], ⟨le_rfl, ⟨fun _ hx => (nomatch hx),List.prod_nil.trans ha.symm⟩⟩⟩
    | succ n ih =>
      intro a ha
      rw [pow_succ] at ha
      obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp ha
      obtain ⟨l, hl, hlS, rfl⟩ := ih hb
      rcases hc with hc | hc
      · rw [Set.mem_singleton_iff] at hc
        exact ⟨l, by omega, hlS, by rw [hc, mul_one]⟩
      · refine ⟨l ++ [c], ?_, ?_, by rw [List.prod_append, List.prod_singleton]⟩
        · rw [List.length_append, List.length_singleton]
          omega
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hlS x hx
          · rw [List.mem_singleton.mp hx]
            exact hc
  have hsup : ∀ l : List (QWeylAlgebra K p ι), ∀ n : ℕ, l.length ≤ n → (∀ x ∈ l, x ∈ S) →
      l.prod ∈ (({1} ∪ S) ^ n : Set (QWeylAlgebra K p ι)) := by
    intro l
    induction l with
    | nil =>
      intro n _ _
      have h1 : (1 : QWeylAlgebra K p ι) ∈ ({1} ∪ S : Set (QWeylAlgebra K p ι)) :=
        Set.mem_union_left S (Set.mem_singleton 1)
      have h : (1 : QWeylAlgebra K p ι) ^ n ∈ ({1} ∪ S : Set (QWeylAlgebra K p ι)) ^ n :=
        Set.pow_mem_pow h1
      rw [one_pow] at h
      rw [List.prod_nil]
      exact h
    | cons x l ih =>
      intro n hn hxl
      rw [List.length_cons] at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [List.prod_cons, pow_succ']
      refine Set.mul_mem_mul (Set.mem_union_right _ (hxl x (List.mem_cons_self ..))) ?_
      exact ih k (by omega) (fun y hy => hxl y (List.mem_cons_of_mem x hy))
  have hset : (({1} ∪ S) ^ m : Set (QWeylAlgebra K p ι)) =
      {a | ∃ l : List (QWeylAlgebra K p ι), l.length ≤ m ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = a} := by
    refine Set.Subset.antisymm (hsub m) ?_
    rintro a ⟨l, hl, hlS, rfl⟩
    exact hsup l m hl hlS
  rw [degFiltration, hX, Submodule.span_pow, hset]

/-- The printed filtration is increasing: `F_m ⊆ F_{m+1}`, so `F_m ⊆ F_n` for `m ≤ n`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §2.1, unnumbered, p. 1259. -/
theorem degFiltration_mono :
    Monotone (degFiltration : ℕ → Submodule K (QWeylAlgebra K p ι)) := by
  refine monotone_nat_of_le_succ fun m => ?_
  intro x hx
  rw [degFiltration, pow_succ]
  have h1 : (1 : QWeylAlgebra K p ι) ∈
      (1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E) : Submodule K (QWeylAlgebra K p ι)) :=
    Submodule.mem_sup_left (Submodule.one_le.mp le_rfl)
  have h := Submodule.mul_mem_mul hx h1
  rw [mul_one] at h
  exact h

/-- The printed filtration is exhaustive: the `F_m` together exhaust `A_r`, since the `Q_i, E_i`
generate `A_r` as a `K`-algebra.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §2.1, unnumbered, p. 1259. -/
theorem iSup_degFiltration :
    ⨆ m, (degFiltration m : Submodule K (QWeylAlgebra K p ι)) = ⊤ := by
  have key : ∀ y : FreeAlgebra K (ι ⊕ ι), ∃ m : ℕ, RingQuot.mkAlgHom K (Rel K p ι) y ∈
      (degFiltration m : Submodule K (QWeylAlgebra K p ι)) := by
    intro y
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      refine ⟨0, ?_⟩
      rw [AlgHom.commutes, degFiltration, pow_zero, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.one_le.mp le_rfl)
    | grade1 i =>
      refine ⟨1, ?_⟩
      rw [degFiltration, pow_one]
      refine Submodule.mem_sup_right (Submodule.subset_span ?_)
      rcases i with i | i
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    | add a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      refine ⟨max m n, ?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (degFiltration_mono (le_max_left m n) hm)
        (degFiltration_mono (le_max_right m n) hn)
    | mul a b ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      refine ⟨m + n, ?_⟩
      rw [map_mul, degFiltration, pow_add]
      exact Submodule.mul_mem_mul hm hn
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel K p ι) x
  obtain ⟨m, hm⟩ := key y
  exact Submodule.mem_iSup_of_mem m hm

open scoped IsMulCommutative in
/-- The polynomials in the `Q_i` (not printed as such) against the subalgebra
`Algebra.adjoin K (range Q)` of `A_r` that `QWeylAlgebra.qPolynomialSubmonoid` is built from: it is
`K`-isomorphic to the polynomial ring `K[Q_1, …, Q_r]` (`MvPolynomial ι K`), `X_i ↦ Q_i`, for every
`p`. The proof lets `A_r` act on `K[x_i]` by `Q_i ↦ x_i ·` and `E_i ↦ (x_i ↦ p x_i)`; a polynomial
`P` in the `Q_i` then sends `1` to `P`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §5.1, unnumbered, p. 1270. -/
theorem exists_algEquiv_adjoin_Q :
    ∃ e : MvPolynomial ι K ≃ₐ[K] Algebra.adjoin K (Set.range (Q : ι → QWeylAlgebra K p ι)),
      ∀ i, (e (MvPolynomial.X i) : QWeylAlgebra K p ι) = Q i := by
  classical
  let σ : ι → MvPolynomial ι K →ₐ[K] MvPolynomial ι K := fun i =>
    MvPolynomial.aeval fun k => MvPolynomial.C (if k = i then (p : K) else 1) * MvPolynomial.X k
  have hσX : ∀ i k, σ i (MvPolynomial.X k) =
      MvPolynomial.C (if k = i then (p : K) else 1) * MvPolynomial.X k := fun i k => by
    simp only [σ, MvPolynomial.aeval_X]
  have hσC : ∀ i (a : K), σ i (MvPolynomial.C a) = MvPolynomial.C a := fun i a => by
    simp only [σ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hσσ : ∀ i j, (σ i).comp (σ j) = (σ j).comp (σ i) := fun i j => by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp only [AlgHom.comp_apply, hσX, map_mul, hσC]
    exact mul_left_comm _ _ _
  let ops : ι ⊕ ι → Module.End K (MvPolynomial ι K) :=
    Sum.elim (fun i => Algebra.lmul K (MvPolynomial ι K) (MvPolynomial.X i))
      (fun i => (σ i).toLinearMap)
  let ρ : QWeylAlgebra K p ι →ₐ[K] Module.End K (MvPolynomial ι K) :=
    RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K ops, fun _ _ h => by
      induction h with
      | QQ i j =>
        refine LinearMap.ext fun f => ?_
        simp only [ops, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Module.End.mul_apply,
          Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
        exact mul_left_comm _ _ _
      | EE i j =>
        refine LinearMap.ext fun f => ?_
        simp only [ops, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Module.End.mul_apply,
          AlgHom.toLinearMap_apply]
        exact DFunLike.congr_fun (hσσ i j) f
      | QE i j h =>
        refine LinearMap.ext fun f => ?_
        simp only [ops, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl,
          Module.End.mul_apply, AlgHom.toLinearMap_apply, Algebra.coe_lmul_eq_mul,
          LinearMap.mul_apply', hσX, if_neg h, map_one, one_mul]
      | EQ i =>
        refine LinearMap.ext fun f => ?_
        simp only [ops, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl,
          Module.End.mul_apply, AlgHom.toLinearMap_apply, Algebra.coe_lmul_eq_mul,
          LinearMap.mul_apply', hσX, if_pos, AlgHom.commutes, Module.algebraMap_end_apply,
          MvPolynomial.smul_eq_C_mul, mul_assoc]⟩
  have hcomm : ∀ a ∈ Set.range (Q : ι → QWeylAlgebra K p ι), ∀ b ∈ Set.range Q,
      a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp only [Q, ← map_mul]
    exact RingQuot.mkAlgHom_rel K (Rel.QQ i j)
  have := Algebra.isMulCommutative_adjoin K hcomm
  let g : ι → Algebra.adjoin K (Set.range (Q : ι → QWeylAlgebra K p ι)) :=
    fun i => ⟨Q i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let ψ := MvPolynomial.aeval (R := K) g
  have hρ : ∀ P : MvPolynomial ι K,
      ρ (ψ P : QWeylAlgebra K p ι) = Algebra.lmul K (MvPolynomial ι K) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [ψ, MvPolynomial.aeval_C, Subalgebra.coe_algebraMap, AlgHom.commutes]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    | add P P' h h' => simp only [map_add, Subalgebra.coe_add, h, h']
    | mul_X P i h =>
      have hX : ρ (ψ (MvPolynomial.X i) : QWeylAlgebra K p ι) =
          Algebra.lmul K (MvPolynomial ι K) (MvPolynomial.X i) := by
        simp only [ψ, MvPolynomial.aeval_X, g, Q, ρ, RingQuot.liftAlgHom_mkAlgHom_apply,
          FreeAlgebra.lift_ι_apply, ops, Sum.elim_inl]
      rw [map_mul, Subalgebra.coe_mul, map_mul, h, hX, map_mul]
  have hinj : Function.Injective ψ := fun P P' h => by
    have h1 := congrArg (fun x : Algebra.adjoin K (Set.range (Q : ι → QWeylAlgebra K p ι)) =>
      ρ (x : QWeylAlgebra K p ι) 1) h
    simpa only [hρ, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', mul_one] using h1
  have hsurj : Function.Surjective ψ := by
    rintro ⟨x, hx⟩
    suffices h : ∃ P, (ψ P : QWeylAlgebra K p ι) = x from
      h.imp fun P hP => Subtype.ext hP
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨MvPolynomial.X i, by simp only [ψ, MvPolynomial.aeval_X, g]⟩
    | algebraMap r =>
      exact ⟨MvPolynomial.C r, by
        simp only [ψ, MvPolynomial.aeval_C, Subalgebra.coe_algebraMap]⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨P', hP'⟩ := hy
      exact ⟨P + P', by rw [map_add, Subalgebra.coe_add, hP, hP']⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨P', hP'⟩ := hy
      exact ⟨P * P', by rw [map_mul, Subalgebra.coe_mul, hP, hP']⟩
  exact ⟨AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩, fun i =>
    congrArg Subtype.val (MvPolynomial.aeval_X g i)⟩

/-- `K[Q_1, …, Q_r]` (not printed) inside `A_r` is a domain: the subalgebra
`Algebra.adjoin K (range Q)` that `QWeylAlgebra.qPolynomialSubmonoid` is built from has no zero
divisors, for every `p`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §5.1, unnumbered, p. 1270. -/
theorem isDomain_adjoin_Q :
    IsDomain (Algebra.adjoin K (Set.range (Q : ι → QWeylAlgebra K p ι))) := by
  obtain ⟨e, -⟩ := exists_algEquiv_adjoin_Q (K := K) (p := p) (ι := ι)
  exact MulEquiv.isDomain (MvPolynomial ι K) e.symm.toMulEquiv

/-- The denominators of the printed `B_r` (an auxiliary device, not printed), the nonzero
polynomials in the `Q_i`, against `QWeylAlgebra.qPolynomialSubmonoid`: the submonoid generated by
the nonzero elements of `K[Q_1, …, Q_r]` is the set of those elements itself, so it does not contain
`0`. No condition on `p`. See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §5.1,
unnumbered, p. 1270. -/
theorem coe_qPolynomialSubmonoid :
    (qPolynomialSubmonoid (p := p) (ι := ι) : Set (QWeylAlgebra K p ι)) =
      (Algebra.adjoin K (Set.range (Q : ι → QWeylAlgebra K p ι)) : Set _) \ {0} := by
  obtain ⟨e, -⟩ := exists_algEquiv_adjoin_Q (K := K) (p := p) (ι := ι)
  have hmem : ∀ x, x ∈ (Algebra.adjoin K (Set.range (Q : ι → QWeylAlgebra K p ι)) : Set _) \ {0} ↔
      ∃ P : MvPolynomial ι K, P ≠ 0 ∧ (e P : QWeylAlgebra K p ι) = x := fun x => by
    constructor
    · rintro ⟨hx, hx0⟩
      refine ⟨e.symm ⟨x, hx⟩, fun h => hx0 (Set.mem_singleton_iff.mpr ?_),
        by rw [AlgEquiv.apply_symm_apply]⟩
      have h1 := congrArg (fun P => (e P : QWeylAlgebra K p ι)) h
      simpa only [AlgEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero] using h1
    · rintro ⟨P, hP, rfl⟩
      refine ⟨(e P).2, fun h => hP ?_⟩
      have h1 : e P = 0 := Subtype.ext (Set.mem_singleton_iff.mp h)
      rwa [map_eq_zero_iff e e.injective] at h1
  let S : Submonoid (QWeylAlgebra K p ι) :=
    { carrier := (Algebra.adjoin K (Set.range (Q : ι → QWeylAlgebra K p ι)) : Set _) \ {0}
      one_mem' := (hmem 1).2 ⟨1, one_ne_zero, by rw [map_one, OneMemClass.coe_one]⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨P, hP, rfl⟩ := (hmem a).1 ha
        obtain ⟨P', hP', rfl⟩ := (hmem b).1 hb
        exact (hmem _).2 ⟨P * P', mul_ne_zero hP hP', by rw [map_mul, Subalgebra.coe_mul]⟩ }
  refine Set.Subset.antisymm ?_ Submonoid.subset_closure
  exact (Submonoid.closure_le (S := S)).2 fun _ hx => hx

end QWeylAlgebra

namespace QTorusAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {ι : Type*}

/-- The printed generators `Q_i^{±1}, E_i^{±1}` of `T_r` against the doubled generators of
`QTorusAlgebra.Rel`: in `RingQuot (QTorusAlgebra.Rel R q ι)` the class of `inr g` is a two-sided
inverse of the class of `inl g`, so each `Q_i` and `E_i` is a unit of `T_r`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §2.1, unnumbered, p. 1259. -/
theorem mk_inr_inverse_mk_inl (g : ι ⊕ ι) :
    RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inr g)) *
        RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inl g)) = 1 ∧
      RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inl g)) *
        RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inr g)) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← map_mul, RingQuot.mkAlgHom_rel R (Rel.inv_left g), map_one]
  · rw [← map_mul, RingQuot.mkAlgHom_rel R (Rel.inv_right g), map_one]

/-- The printed presentation of `T_r`, `R⟨Q_i^{±1}, E_i^{±1}⟩/(Rel_q)`, against
`QTorusAlgebra.Rel`: `T_r = RingQuot (QTorusAlgebra.Rel R q ι)` is universal among `R`-algebras
with invertible `Q_i, E_i` satisfying (Rel_q). For every family `u` of units of an `R`-algebra `A`
on which the relations (Rel_q) hold, there is exactly one algebra map `T_r → A` sending the class
of `inl g` to `u g` (it sends the class of `inr g` to `(u g)⁻¹`).
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §2.1, unnumbered, p. 1259. -/
theorem existsUnique_algHom_of_units {A : Type*} [Ring A] [Algebra R A] (u : ι ⊕ ι → Aˣ)
    (hu : ∀ a b, QWeylAlgebra.Rel R q ι a b →
      FreeAlgebra.lift R (fun g => (u g : A)) a = FreeAlgebra.lift R (fun g => (u g : A)) b) :
    ∃! φ : QTorusAlgebra R q ι →ₐ[R] A,
      ∀ g, φ (RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inl g))) = u g := by
  let F : (ι ⊕ ι) ⊕ (ι ⊕ ι) → A := Sum.elim (fun g => (u g : A)) (fun g => ((u g)⁻¹ : Aˣ))
  have hF : (FreeAlgebra.lift R F).comp (FreeAlgebra.lift R (FreeAlgebra.ι R ∘ Sum.inl)) =
      FreeAlgebra.lift R (fun g => (u g : A)) :=
    FreeAlgebra.hom_ext (funext fun g => by
      simp only [F, AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl])
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R F, fun _ _ h => ?_⟩, fun g => ?_, ?_⟩
  · obtain ⟨a, b, h, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ := h
    · exact (DFunLike.congr_fun hF _).trans ((hu _ _ h).trans (DFunLike.congr_fun hF _).symm)
    · simp only [F, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, Units.inv_mul,
        map_one]
    · simp only [F, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl, Units.mul_inv,
        map_one]
  · simp only [F, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  · intro ψ hψ
    refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
    rcases g with g | g
    · simp only [F, AlgHom.coe_comp, Function.comp_apply, hψ, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, Sum.elim_inl]
    · simp only [F, AlgHom.coe_comp, Function.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply, Sum.elim_inr]
      refine Units.eq_inv_of_mul_eq_one_left ?_
      rw [← hψ g, ← map_mul, (mk_inr_inverse_mk_inl g).2, map_one]

/-- The printed presentation of `T_r` against `QTorusAlgebra.Rel`, in the form of a group algebra:
`RingQuot (QTorusAlgebra.Rel R q ι)` is isomorphic, as an `R`-algebra, to the quotient of the
group algebra over `R` of the free group on the `Q_i, E_i` modulo the relations (Rel_q), by an
isomorphism sending the class of `inl g` to the class of the free generator `g`.
See more: Garoufalidis–Lê, The colored Jones function is q-holonomic, §2.1, unnumbered, p. 1259. -/
theorem exists_algEquiv_freeGroupAlgebra :
    ∃ e : QTorusAlgebra R q ι ≃ₐ[R]
        RingQuot (fun x y : MonoidAlgebra R (FreeGroup (ι ⊕ ι)) => ∃ a b,
          QWeylAlgebra.Rel R q ι a b ∧
            FreeAlgebra.lift R (fun g => MonoidAlgebra.of R _ (FreeGroup.of g)) a = x ∧
            FreeAlgebra.lift R (fun g => MonoidAlgebra.of R _ (FreeGroup.of g)) b = y),
      ∀ g, e (RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inl g))) =
        RingQuot.mkAlgHom R _ (MonoidAlgebra.of R _ (FreeGroup.of g)) := by
  set r := fun x y : MonoidAlgebra R (FreeGroup (ι ⊕ ι)) => ∃ a b,
    QWeylAlgebra.Rel R q ι a b ∧
      FreeAlgebra.lift R (fun g => MonoidAlgebra.of R _ (FreeGroup.of g)) a = x ∧
      FreeAlgebra.lift R (fun g => MonoidAlgebra.of R _ (FreeGroup.of g)) b = y with hr
  let π := RingQuot.mkAlgHom R r
  let of := MonoidAlgebra.of R (FreeGroup (ι ⊕ ι))
  let u : ι ⊕ ι → (RingQuot r)ˣ := fun g =>
    ⟨π (of (FreeGroup.of g)), π (of (FreeGroup.of g)⁻¹),
      by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
      by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]⟩
  have hπ : FreeAlgebra.lift R (fun g => (u g : RingQuot r)) =
      π.comp (FreeAlgebra.lift R (fun g => of (FreeGroup.of g))) :=
    FreeAlgebra.hom_ext (funext fun g => by
      simp only [AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply]
      rfl)
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom_of_units (q := q) u fun a b h => by
    rw [hπ, AlgHom.comp_apply, AlgHom.comp_apply]
    exact RingQuot.mkAlgHom_rel R ⟨a, b, h, rfl, rfl⟩
  have hφinr : ∀ g, φ (RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inr g))) =
      π (of (FreeGroup.of g)⁻¹) := fun g =>
    Units.eq_inv_of_mul_eq_one_left (u := u g) (by
      rw [← hφ g, ← map_mul, (mk_inr_inverse_mk_inl g).2, map_one])
  let v : ι ⊕ ι → (QTorusAlgebra R q ι)ˣ := fun g =>
    ⟨RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inl g)),
      RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inr g)),
      (mk_inr_inverse_mk_inl g).2, (mk_inr_inverse_mk_inl g).1⟩
  let θ : MonoidAlgebra R (FreeGroup (ι ⊕ ι)) →ₐ[R] QTorusAlgebra R q ι :=
    MonoidAlgebra.lift R (QTorusAlgebra R q ι) (FreeGroup (ι ⊕ ι))
      ((Units.coeHom (QTorusAlgebra R q ι)).comp (FreeGroup.lift v))
  have hθ : ∀ g, θ (of (FreeGroup.of g)) =
      RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inl g)) := fun g => by
    simp only [θ, of, MonoidAlgebra.lift_of, MonoidHom.coe_comp, Function.comp_apply,
      FreeGroup.lift_apply_of, Units.coeHom_apply, v]
  have hθinv : ∀ g, θ (of (FreeGroup.of g)⁻¹) =
      RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inr g)) := fun g => by
    simp only [θ, of, MonoidAlgebra.lift_of, MonoidHom.coe_comp, Function.comp_apply, map_inv,
      FreeGroup.lift_apply_of, Units.coeHom_apply, v, Units.inv_mk]
  have hθr : θ.comp (FreeAlgebra.lift R (fun g => of (FreeGroup.of g))) =
      (RingQuot.mkAlgHom R (Rel R q ι)).comp
        (FreeAlgebra.lift R (FreeAlgebra.ι R ∘ Sum.inl)) :=
    FreeAlgebra.hom_ext (funext fun g => by
      simp only [AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply, hθ])
  let ψ : RingQuot r →ₐ[R] QTorusAlgebra R q ι := RingQuot.liftAlgHom R ⟨θ, fun _ _ h => by
    obtain ⟨a, b, h, rfl, rfl⟩ := h
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hθr, AlgHom.comp_apply, AlgHom.comp_apply]
    exact RingQuot.mkAlgHom_rel R (Rel.weyl h)⟩
  have hψ : ∀ x, ψ (π x) = θ x := fun x => RingQuot.liftAlgHom_mkAlgHom_apply R θ _ x
  have h1 : φ.comp ψ = AlgHom.id R (RingQuot r) := by
    refine RingQuot.ringQuot_ext' R _ _
      ((MonoidAlgebra.lift R (RingQuot r) (FreeGroup (ι ⊕ ι))).symm.injective
        (FreeGroup.ext_hom _ _ fun g => ?_))
    change φ (ψ (π (of (FreeGroup.of g)))) = π (of (FreeGroup.of g))
    rw [hψ, hθ, hφ g]
  have h2 : ψ.comp φ = AlgHom.id R (QTorusAlgebra R q ι) := by
    refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun g => ?_))
    rcases g with g | g
    · change ψ (φ (RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inl g)))) = _
      rw [hφ g]
      change ψ (π (of (FreeGroup.of g))) = _
      rw [hψ, hθ]
      rfl
    · change ψ (φ (RingQuot.mkAlgHom R (Rel R q ι) (FreeAlgebra.ι R (.inr g)))) = _
      rw [hφinr g, hψ, hθinv]
      rfl
  exact ⟨AlgEquiv.ofAlgHom φ ψ h1 h2, fun g => hφ g⟩

end QTorusAlgebra
