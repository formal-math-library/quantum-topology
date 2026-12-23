import Canon.Topology.ThreeManifold.HomologySphere.WeightSystem.TwistDomain
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing

open TensorProduct CompletedTensorProduct

noncomputable section

namespace TopologicalHopfAlgebra.TwistDomain

universe u v

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type v} [Ring H] [Algebra (PowerSeries k) H]
  {𝓗 : TopologicalHopfAlgebra k H} {R : H ⊗̂[k] H} {r : Hˣ} {X : Submodule (PowerSeries k) H}
  {T : ℤˣ → X →ₗ[PowerSeries k] PowerSeries k}

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥
local notation "𝐪" => Polynomial.toCyclotomicCompletion ℤ Polynomial.X

omit [Algebra ℚ k] in
/-- `k⟦h⟧` is h-adically separated: a power series in every `hᵐ k⟦h⟧` is `0`.
Catalogue: qt-con-the-module-k-n. -/
theorem eq_zero_of_forall_mem_pow {c : PowerSeries k} (h : ∀ m, c ∈ 𝔥 ^ m) : c = 0 := by
  ext i
  have hi := h (i + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hi
  simpa using hi i (Nat.lt_succ_self i)

/-- The embedding sends `(q)_m` into `hᵐ k⟦h⟧`: each factor `1 - exp(h)^i` lies in `h k⟦h⟧`.
Catalogue: qt-con-the-module-k-n. -/
theorem habiroEmbedding_qPochhammer_mem {n : ℕ} (K : 𝓗.TwistDomain R r X T n) (m : ℕ) :
    K.habiroEmbedding (Polynomial.toCyclotomicCompletion ℤ (Polynomial.qPochhammer ℤ m)) ∈
      𝔥 ^ m := by
  have hf : ∀ i ∈ Finset.range m, K.habiroEmbedding
      (Polynomial.toCyclotomicCompletion ℤ (1 - Polynomial.X ^ (i + 1))) ∈ 𝔥 := by
    intro i _
    rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow, K.habiroEmbedding_q,
      Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp only [map_sub, map_one, map_pow, PowerSeries.constantCoeff_exp, one_pow, sub_self]
  have := Ideal.prod_mem_prod hf
  rw [Finset.prod_const, Finset.card_range, ← map_prod, ← map_prod] at this
  exact this

omit [Algebra ℚ k] in
/-- A `Ẑ[q]`-linear form `f` on a `Ẑ[q]`-submodule `C` of `H^{⊗̂ n}` (`Ẑ[q]` acting through `e`):
if `y = s + e(a) • z` in `H^{⊗̂ n}` with `y, s, z ∈ C`, then `f y = f s + a f z`. Stated on the
underlying completion (the `Ẑ[q]`-action on `C` is never searched for).
Catalogue: qt-con-the-module-k-n. -/
theorem map_eq_add_mul_of_coe_eq {n : ℕ} (e : HabiroRing →+* PowerSeries k)
    (C : letI := Module.compHom (AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) e
      Submodule HabiroRing (AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)))
    (f : letI := Module.compHom (AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) e
      C →ₗ[HabiroRing] HabiroRing)
    (y s z : C) (a : HabiroRing)
    (hy : (y : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) =
      (s : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) +
        e a • (z : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H))) :
    f y = f s + a * f z := by
  let inst := Module.compHom (AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) e
  obtain ⟨w, hw1, hw2⟩ : ∃ w : C, f w = a • f z ∧
      (w : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) =
        e a • (z : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) :=
    ⟨_, f.map_smul a z, rfl⟩
  have hy' : y = s + w := Subtype.ext (hy.trans (by rw [← hw2]; rfl))
  rw [hy', map_add, hw1, smul_eq_mul]

/-- The twist of a limit in the carrier's own topology is the limit of the twists: if for every `m`
the element `y ∈ K̃ₙ` differs by an element of `(q)_m K̃ₙ` from a finite sum `∑ⱼ ⊗ᵢ xⱼᵢ ∈ K̃ₙ` of
pure tensors of elements of `X` whose twists `∑ⱼ ∏ᵢ T_{εᵢ}(xⱼᵢ)` tend h-adically to `c`, then the
twist of `y` is `c` (so `J_M = (T_{ε₁} ⊗ ⋯ ⊗ T_{εₙ})(J_T)` is determined by such approximations of
`J_T`). The approximation is `(q)_m`-adic in `K̃ₙ`, not h-adic in `H^{⊗̂ n}`; it is stated in
`H^{⊗̂ n}`, with the `Ẑ[q]`-action passed explicitly.
Catalogue: qt-con-the-module-k-n. -/
theorem habiroEmbedding_twist_eq_of_approx {n : ℕ} (K : 𝓗.TwistDomain R r X T n)
    (ε : Fin n → ℤˣ) (y : K.carrier) (c : PowerSeries k)
    (happrox : letI inst :=
        Module.compHom (AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) K.habiroEmbedding
      ∀ m, ∃ (N : ℕ) (x : Fin N → Fin n → X)
        (_ : ι _ (∑ j, PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) ∈ K.carrier)
        (z : K.carrier),
        (y : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) =
          ι _ (∑ j, PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) +
            @HSMul.hSMul _ _ _ (@instHSMul _ _ inst.toSMul)
              (Polynomial.toCyclotomicCompletion ℤ (Polynomial.qPochhammer ℤ m) : HabiroRing)
              (z : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) ∧
        ∑ j, ∏ i, T (ε i) (x j i) - c ∈ 𝔥 ^ m) :
    K.habiroEmbedding (K.twist ε y) = c := by
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_pow fun m => ?_)
  obtain ⟨N, x, h, z, hy, hc⟩ := happrox m
  rw [map_eq_add_mul_of_coe_eq K.habiroEmbedding K.carrier (K.twist ε) y ⟨_, h⟩ z _ hy,
    map_add, map_mul, K.twist_sum ε N x h]
  have hq := Ideal.mul_mem_right (K.habiroEmbedding (K.twist ε z)) _
    (habiroEmbedding_qPochhammer_mem K m)
  have := Ideal.add_mem _ hc hq
  rwa [sub_add_eq_add_sub] at this

/-- The twist is determined by `T` and the carrier: two `TwistDomain`s with the same embedding
`Ẑ[q] → k⟦h⟧` and the same carrier `K̃ₙ` have the same twist `T_{ε₁} ⊗ ⋯ ⊗ T_{εₙ}` on every
element, not only on finite sums of pure `X`-tensors (by the density law, `Ẑ[q]`-linearity and the
h-adic separatedness of `k⟦h⟧`).
Catalogue: qt-con-the-module-k-n. -/
theorem twist_eq_of_carrier_eq {n : ℕ} (K K' : 𝓗.TwistDomain R r X T n)
    (he : K.habiroEmbedding = K'.habiroEmbedding)
    (hc : ∀ y, y ∈ K.carrier ↔ y ∈ K'.carrier) (ε : Fin n → ℤˣ)
    (y : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) (hy : y ∈ K.carrier) :
    K.twist ε ⟨y, hy⟩ = K'.twist ε ⟨y, (hc y).1 hy⟩ := by
  have hq := habiroEmbedding_qPochhammer_mem K
  revert he hc hy hq
  obtain ⟨e, -, hinj, C, tw, -, hsum, hden, -⟩ := K
  obtain ⟨e', -, -, C', tw', -, hsum', -, -⟩ := K'
  intro he hc hy hq
  dsimp only at he hc ⊢
  subst he
  obtain rfl : C = C' := SetLike.ext hc
  let inst := Module.compHom (AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) e
  have hspan : ∀ s ∈ Submodule.span HabiroRing
      {w : C | ∃ (N : ℕ) (x : Fin N → Fin n → X),
        (w : AdicCompletion 𝔥 (⨂[PowerSeries k]^n H)) =
          ι _ (∑ j, PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H))},
      tw ε s = tw' ε s := by
    intro s hs
    refine (Submodule.span_le (p := LinearMap.eqLocus (tw ε) (tw' ε))).2 ?_ hs
    rintro w ⟨N, x, hw⟩
    have h : ι _ (∑ j, PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) ∈ C :=
      hw ▸ w.2
    obtain rfl : w = ⟨_, h⟩ := Subtype.ext hw
    exact hinj ((hsum ε N x h).trans (hsum' ε N x h).symm)
  apply hinj
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_pow fun m => ?_)
  obtain ⟨s, hs, z, hyz⟩ := hden ⟨y, hy⟩ m
  rw [map_eq_add_mul_of_coe_eq e C (tw ε) _ s z _ hyz,
    map_eq_add_mul_of_coe_eq e C (tw' ε) _ s z _ hyz, hspan s hs, ← map_sub,
    add_sub_add_left_eq_sub, ← mul_sub, map_mul]
  exact Ideal.mul_mem_right _ _ (hq m)

/-- A `0`-component bottom tangle diagram has no crossings.
Catalogue: qt-con-the-module-k-n. -/
theorem crossings_eq_nil_of_zero (D : BottomTangleDiagram 0) : D.crossings = [] := by
  have hc := D.covers
  simp only [List.ofFn_zero, List.sum_nil] at hc
  rw [BottomTangleDiagram.crossings, List.filter_eq_nil_iff]
  intro t ht h22
  have h22' : t.arity = (2, 2) := of_decide_eq_true h22
  have hv : t ≠ .vertical := by
    rintro rfl
    simp [FundamentalTangle.arity] at h22'
  have h0 := List.sum_eq_zero_iff.1 hc.symm _ (List.mem_map_of_mem ht)
  rw [if_neg hv, h22'] at h0
  exact absurd h0 (by norm_num)

omit [Algebra ℚ k] in
/-- `J_D = 1 ∈ H^{⊗̂ 0}` for every `0`-component bottom tangle diagram `D`.
Catalogue: qt-con-the-module-k-n. -/
theorem eq_of_isUniversalInvariant_zero (D : BottomTangleDiagram 0)
    (J : AdicCompletion 𝔥 (⨂[PowerSeries k]^0 H)) (hJ : 𝓗.IsUniversalInvariant R r D J)
    (f : Fin 0 → H) : J = ι _ (PiTensorProduct.tprod (PowerSeries k) f) := by
  have hc : D.crossings.length = 0 := by rw [crossings_eq_nil_of_zero]; rfl
  have : IsEmpty (Fin D.crossings.length) := ⟨fun c => absurd c.2 (by omega)⟩
  refine AdicCompletion.ext fun m => ?_
  obtain ⟨N, α, β, -, hm⟩ := hJ.2.2 m
  rw [← AdicCompletion.eval_apply, ← AdicCompletion.eval_apply, hm,
    Fintype.sum_subsingleton _ isEmptyElim]
  congr 3
  exact Subsingleton.elim _ _

/-- The twist is `1` on `J` of the empty bottom tangle: `J_{S³} = 1`.
Catalogue: qt-con-the-module-k-n. -/
theorem twist_universalInvariant_zero (K : 𝓗.TwistDomain R r X T 0) (ε : Fin 0 → ℤˣ)
    (D : BottomTangleDiagram 0)
    (hD : D.linkingMatrix = 0)
    (J : AdicCompletion 𝔥 (⨂[PowerSeries k]^0 H)) (hJ : 𝓗.IsUniversalInvariant R r D J) :
    K.twist ε ⟨J, K.universalInvariant_mem D hD J hJ⟩ = 1 := by
  have hmem := K.universalInvariant_mem D hD J hJ
  have hJ' := eq_of_isUniversalInvariant_zero D J hJ fun i => ((isEmptyElim i : X) : H)
  subst hJ'
  apply K.habiroEmbedding_injective
  rw [K.twist_tprod ε isEmptyElim hmem, map_one, Finset.univ_eq_empty, Finset.prod_empty]

omit [Algebra ℚ k] in
/-- `c • 1 ∈ hᵐ H^{⊗ 0}` only if `c ∈ hᵐ k⟦h⟧` (`H^{⊗ 0} = k⟦h⟧`).
Catalogue: qt-con-the-module-k-n. -/
theorem mem_pow_of_smul_tprod_mem (c : PowerSeries k) (m : ℕ) (f : Fin 0 → H)
    (h : c • PiTensorProduct.tprod (PowerSeries k) f ∈
      (𝔥 ^ m • ⊤ : Submodule (PowerSeries k) (⨂[PowerSeries k]^0 H))) : c ∈ 𝔥 ^ m := by
  have h' := Submodule.mem_map_of_mem
    (f := (PiTensorProduct.isEmptyEquiv (R := PowerSeries k) (s := fun _ : Fin 0 => H)
      (Fin 0)).toLinearMap) h
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, Ideal.smul_eq_mul,
    Ideal.mul_top] at h'
  simpa using h'

/-- The inhabitant `K̃₀ = Ẑ[q] · 1`, twist `a · 1 ↦ a`, for an embedding `e : Ẑ[q] → k⟦h⟧` with
`q ↦ exp h`, injective, a universal R-matrix `R` and a ribbon element `r` of it.
Catalogue: qt-con-the-module-k-n. -/
def ofEmbedding (e : HabiroRing →+* PowerSeries k) (he : e 𝐪 = PowerSeries.exp k)
    (hinj : Function.Injective e) (hR : 𝓗.IsQuasitriangularElement R) (hr : 𝓗.IsRibbonElement R r) :
    𝓗.TwistDomain R r X T 0 :=
  letI := Module.compHom (AdicCompletion 𝔥 (⨂[PowerSeries k]^0 H)) e
  let v : AdicCompletion 𝔥 (⨂[PowerSeries k]^0 H) :=
    ι _ (PiTensorProduct.tprod (PowerSeries k) (isEmptyElim : Fin 0 → H))
  have hv : ∀ (c : PowerSeries k) (m : ℕ), AdicCompletion.eval 𝔥 _ m (c • v) = 0 → c ∈ 𝔥 ^ m :=
    fun c m h => mem_pow_of_smul_tprod_mem c m _ (by
      rwa [← map_smul, AdicCompletion.eval_of, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at h)
  have hf : Function.Injective (LinearMap.toSpanSingleton HabiroRing _ v) := by
    intro a b hab
    refine hinj (sub_eq_zero.1 (eq_zero_of_forall_mem_pow fun m => hv _ m ?_))
    have hab' : e a • v = e b • v := hab
    rw [sub_smul, hab', sub_self, map_zero]
  { habiroEmbedding := e
    habiroEmbedding_q := he
    habiroEmbedding_injective := hinj
    carrier := LinearMap.range (LinearMap.toSpanSingleton HabiroRing _ v)
    twist := fun _ => (LinearEquiv.ofInjective _ hf).symm.toLinearMap
    twist_tprod := fun ε x h => by
      have hx : ι _ (PiTensorProduct.tprod (PowerSeries k) fun i => (x i : H)) =
          LinearMap.toSpanSingleton HabiroRing _ v 1 := by
        rw [LinearMap.toSpanSingleton_apply, one_smul]
        exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
      have h1 : (LinearEquiv.ofInjective _ hf).symm ⟨_, h⟩ = 1 :=
        (LinearEquiv.ofInjective _ hf).symm_apply_eq.2 (Subtype.ext hx)
      change e ((LinearEquiv.ofInjective _ hf).symm ⟨_, h⟩) = _
      rw [h1, map_one, Finset.univ_eq_empty, Finset.prod_empty]
    twist_sum := fun ε N x h => by
      have hsum : (∑ j, PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) =
          (N : PowerSeries k) •
            PiTensorProduct.tprod (PowerSeries k) (isEmptyElim : Fin 0 → H) := by
        have hj : ∀ j, (PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) =
            PiTensorProduct.tprod (PowerSeries k) (isEmptyElim : Fin 0 → H) :=
          fun j => congrArg _ (Subsingleton.elim _ _)
        simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_smul_eq_nsmul]
      have hx : ι _ (∑ j, PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) =
          LinearMap.toSpanSingleton HabiroRing _ v (N : HabiroRing) := by
        rw [LinearMap.toSpanSingleton_apply, hsum, map_smul]
        change _ = e (N : HabiroRing) • v
        rw [map_natCast]
      have h1 : (LinearEquiv.ofInjective _ hf).symm ⟨_, h⟩ = (N : HabiroRing) :=
        (LinearEquiv.ofInjective _ hf).symm_apply_eq.2 (Subtype.ext hx)
      change e ((LinearEquiv.ofInjective _ hf).symm ⟨_, h⟩) = _
      rw [h1, map_natCast]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    density := fun y m => by
      obtain ⟨a, ha⟩ := y.2
      let w : LinearMap.range (LinearMap.toSpanSingleton HabiroRing _ v) := ⟨v, 1, one_smul _ _⟩
      refine ⟨_, Submodule.smul_mem _ a
        (Submodule.subset_span (a := w) ⟨1, fun _ => isEmptyElim, ?_⟩), 0, ?_⟩
      · change ι _ (PiTensorProduct.tprod (PowerSeries k) (isEmptyElim : Fin 0 → H)) = _
        rw [Fin.sum_univ_one]
        exact congrArg _ (congrArg _ (funext fun i : Fin 0 => i.elim0))
      · change _ = e a • v + e _ • (0 : AdicCompletion 𝔥 (⨂[PowerSeries k]^0 H))
        rw [smul_zero, add_zero, ← ha]
        rfl
    universalInvariant_mem := fun D _ J hJ => by
      rw [eq_of_isUniversalInvariant_zero D J hJ isEmptyElim]
      exact ⟨1, one_smul _ _⟩
    universalRMatrix := hR
    isRibbonElement := hr }

/-- `K̃₀` exists exactly when `R` is a universal R-matrix, `r` a ribbon element of it, and an
injective embedding `Ẑ[q] → k⟦h⟧`, `q ↦ exp h`, exists.
Catalogue: qt-con-the-module-k-n. -/
theorem nonempty_zero_iff : Nonempty (𝓗.TwistDomain R r X T 0) ↔
    𝓗.IsQuasitriangularElement R ∧ 𝓗.IsRibbonElement R r ∧
    ∃ e : HabiroRing →+* PowerSeries k, e 𝐪 = PowerSeries.exp k ∧ Function.Injective e :=
  ⟨fun ⟨K⟩ => ⟨K.universalRMatrix, K.isRibbonElement, K.habiroEmbedding, K.habiroEmbedding_q,
      K.habiroEmbedding_injective⟩,
    fun ⟨hR, hr, e, he, hinj⟩ => ⟨ofEmbedding e he hinj hR hr⟩⟩

end TopologicalHopfAlgebra.TwistDomain

namespace TopologicalHopfAlgebra.TwistDomain

universe u v

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type v} [Ring H] [Algebra (PowerSeries k) H]
  {𝓗 : TopologicalHopfAlgebra k H} {R : H ⊗̂[k] H} {r : Hˣ} {X : Submodule (PowerSeries k) H}
  {T : ℤˣ → X →ₗ[PowerSeries k] PowerSeries k}

/-- Every `K̃ₙ`, at every `n`, carries an injective ring map `Ẑ[q] → k⟦h⟧` with `q ↦ exp h`. The
library only states that one exists (Habiro's injectivity theorem, catalogue entry
`qt-thm-injectivity-of-the-taylor-expansion-map`), so no term of `TwistDomain`, at any parameters,
can be built from it today.
Catalogue: qt-con-the-module-k-n. -/
theorem exists_embedding_of_nonempty {n : ℕ} (K : 𝓗.TwistDomain R r X T n) :
    ∃ e : HabiroRing →+* PowerSeries k,
      e (Polynomial.toCyclotomicCompletion ℤ Polynomial.X) = PowerSeries.exp k ∧
        Function.Injective e :=
  ⟨K.habiroEmbedding, K.habiroEmbedding_q, K.habiroEmbedding_injective⟩

end TopologicalHopfAlgebra.TwistDomain

namespace TopologicalHopfAlgebra.RibbonTwistDomain

universe u v

variable {k : Type u} [Field k] [Algebra ℚ k] {H : Type v} [Ring H] [Algebra (PowerSeries k) H]
  {𝓗 : TopologicalHopfAlgebra k H} {R : H ⊗̂[k] H} {r : Hˣ} {X : Submodule (PowerSeries k) H}
  {T : ℤˣ → X →ₗ[PowerSeries k] PowerSeries k}

/-- The twist forms are tied to the ribbon element: on every `K̃ₙ`, for each sign `ε` there is a
clasp element `c ∈ X ⊗̂ H` of `R`, `r` with `(T_ε ⊗̂ id)(c) = r^ε`, and `r^ε` is central in `H`.
Catalogue: qt-con-the-module-k-n. -/
theorem contract_eq_zpow_ribbon {n : ℕ} (K : 𝓗.RibbonTwistDomain R r X T n) (ε : ℤˣ) :
    ∃ c : X ⊗̂[k] H,
      (∃ D, (Quot.mk _ D : BottomTangle 2) = Quot.mk _ BottomTangleDiagram.cPlus ∧
        𝓗.IsUniversalInvariant R r D
          (map TensorPower.ofTmul (map (TensorProduct.map X.subtype .id) c))) ∧
      𝓗.ofCompletion (map ((TensorProduct.lid _ H).toLinearMap ∘ₗ
        TensorProduct.map (T ε) .id) c) = ((r ^ (ε : ℤ) : Hˣ) : H) ∧
      ∀ x : H, ((r ^ (ε : ℤ) : Hˣ) : H) * x = x * ((r ^ (ε : ℤ) : Hˣ) : H) := by
  obtain ⟨c, hc, hT⟩ := K.isTwistSystem.contract
  exact ⟨c, hc, hT ε, fun x => (Commute.units_zpow_left (K.ribbon_central x) (ε : ℤ)).eq⟩

/-- `K̃₀` with tied data exists exactly when an injective `Ẑ[q] → k⟦h⟧`, `q ↦ exp h`, exists, `R`
is a universal R-matrix, `r` satisfies the ribbon laws for `R`, and `(T_±, X)` is a twist system for
`R`, `r`: each tying law is asked, and none is more than asked.
Catalogue: qt-con-the-module-k-n. -/
theorem nonempty_zero_iff : Nonempty (𝓗.RibbonTwistDomain R r X T 0) ↔
    (∃ e : HabiroRing →+* PowerSeries k,
      e (Polynomial.toCyclotomicCompletion ℤ Polynomial.X) = PowerSeries.exp k ∧
        Function.Injective e) ∧
    𝓗.IsQuasitriangularElement R ∧ (∀ x : H, (r : H) * x = x * r) ∧
    (r : H) * r = 𝓗.drinfeldElement R * 𝓗.antipode (𝓗.drinfeldElement R) ∧
    𝓗.antipode r = r ∧ 𝓗.counit r = 1 ∧
    completedMul _ (𝓗.comul r) (completedMul _ (map (TensorProduct.comm _ H H).toLinearMap R) R) =
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ ((r : H) ⊗ₜ (r : H)) ∧
    𝓗.IsTwistSystem R r X T :=
  ⟨fun ⟨K⟩ => ⟨TopologicalHopfAlgebra.TwistDomain.exists_embedding_of_nonempty K.toTwistDomain,
      K.isUniversalRMatrix, K.ribbon_central, K.ribbon_sq, K.antipode_ribbon, K.counit_ribbon,
      K.comul_ribbon, K.isTwistSystem⟩,
    fun ⟨⟨e, he, hinj⟩, h1, h2, h3, h4, h5, h6, h7⟩ => by
      let := Module.compHom (AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)})
        (⨂[PowerSeries k]^0 H)) e
      let v : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)})
          (⨂[PowerSeries k]^0 H) :=
        AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _
          (PiTensorProduct.tprod (PowerSeries k) (isEmptyElim : Fin 0 → H))
      have hv : ∀ (c : PowerSeries k) (m : ℕ),
          AdicCompletion.eval (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ m (c • v) = 0 →
            c ∈ Ideal.span {(PowerSeries.X : PowerSeries k)} ^ m :=
        fun c m h => TopologicalHopfAlgebra.TwistDomain.mem_pow_of_smul_tprod_mem c m _ (by
          rwa [← map_smul, AdicCompletion.eval_of, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero] at h)
      have hf : Function.Injective (LinearMap.toSpanSingleton HabiroRing _ v) := by
        intro a b hab
        refine hinj (sub_eq_zero.1
          (TopologicalHopfAlgebra.TwistDomain.eq_zero_of_forall_mem_pow fun m => hv _ m ?_))
        have hab' : e a • v = e b • v := hab
        rw [sub_smul, hab', sub_self, map_zero]
      exact ⟨{
        habiroEmbedding := e
        habiroEmbedding_q := he
        habiroEmbedding_injective := hinj
        carrier := LinearMap.range (LinearMap.toSpanSingleton HabiroRing _ v)
        twist := fun _ => (LinearEquiv.ofInjective _ hf).symm.toLinearMap
        twist_tprod := fun ε x h => by
          have hx : AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _
              (PiTensorProduct.tprod (PowerSeries k) fun i => (x i : H)) =
              LinearMap.toSpanSingleton HabiroRing _ v 1 := by
            rw [LinearMap.toSpanSingleton_apply, one_smul]
            exact congrArg _ (congrArg _ (Subsingleton.elim _ _))
          have h1 : (LinearEquiv.ofInjective _ hf).symm ⟨_, h⟩ = 1 :=
            (LinearEquiv.ofInjective _ hf).symm_apply_eq.2 (Subtype.ext hx)
          change e ((LinearEquiv.ofInjective _ hf).symm ⟨_, h⟩) = _
          rw [h1, map_one, Finset.univ_eq_empty, Finset.prod_empty]
        twist_sum := fun ε N x h => by
          have hsum : (∑ j, PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) =
              (N : PowerSeries k) •
                PiTensorProduct.tprod (PowerSeries k) (isEmptyElim : Fin 0 → H) := by
            have hj : ∀ j, (PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) =
                PiTensorProduct.tprod (PowerSeries k) (isEmptyElim : Fin 0 → H) :=
              fun j => congrArg _ (Subsingleton.elim _ _)
            simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            rw [Nat.cast_smul_eq_nsmul]
          have hx : AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _
              (∑ j, PiTensorProduct.tprod (PowerSeries k) fun i => (x j i : H)) =
              LinearMap.toSpanSingleton HabiroRing _ v (N : HabiroRing) := by
            rw [LinearMap.toSpanSingleton_apply, hsum, map_smul]
            change _ = e (N : HabiroRing) • v
            rw [map_natCast]
          have h1 : (LinearEquiv.ofInjective _ hf).symm ⟨_, h⟩ = (N : HabiroRing) :=
            (LinearEquiv.ofInjective _ hf).symm_apply_eq.2 (Subtype.ext hx)
          change e ((LinearEquiv.ofInjective _ hf).symm ⟨_, h⟩) = _
          rw [h1, map_natCast]
          simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        density := fun y m => by
          obtain ⟨a, ha⟩ := y.2
          let w : LinearMap.range (LinearMap.toSpanSingleton HabiroRing _ v) :=
            ⟨v, 1, one_smul _ _⟩
          refine ⟨_, Submodule.smul_mem _ a
            (Submodule.subset_span (a := w) ⟨1, fun _ => isEmptyElim, ?_⟩), 0, ?_⟩
          · change AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _
              (PiTensorProduct.tprod (PowerSeries k) (isEmptyElim : Fin 0 → H)) = _
            rw [Fin.sum_univ_one]
            exact congrArg _ (congrArg _ (funext fun i : Fin 0 => i.elim0))
          · change _ = e a • v + e _ • (0 : AdicCompletion
              (Ideal.span {(PowerSeries.X : PowerSeries k)}) (⨂[PowerSeries k]^0 H))
            rw [smul_zero, add_zero, ← ha]
            rfl
        universalInvariant_mem := fun D _ J hJ => by
          rw [TopologicalHopfAlgebra.TwistDomain.eq_of_isUniversalInvariant_zero D J hJ
            isEmptyElim]
          exact ⟨1, one_smul _ _⟩
        universalRMatrix := h1
        isRibbonElement := ⟨h2, h3, h4, h5, h6⟩
        isUniversalRMatrix := h1
        ribbon_central := h2
        ribbon_sq := h3
        antipode_ribbon := h4
        counit_ribbon := h5
        comul_ribbon := h6
        isTwistSystem := h7 }⟩⟩

end TopologicalHopfAlgebra.RibbonTwistDomain

end
