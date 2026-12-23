import Canon.RingTheory.HopfAlgebra.Topological.Basic

namespace CompletedTensorProduct

open TensorProduct

variable {k : Type*} [Field k]
variable {M N P Q : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P] [AddCommGroup Q]
  [Module (PowerSeries k) Q]

/-- Helper lemma: on the completion `N̂`, the map induced by the completion map `N → N̂` is the
completion map of `N̂` itself (every element of `N̂` is a limit of images of `N`). -/
theorem map_completionMap_eq_of
    (y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) N) :
    map (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) N) y =
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
  change LinearMap.reduceModIdeal _ _ (y.val n) = _
  rw [← hm, AdicCompletion.of_apply, LinearMap.reduceModIdeal_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, AdicCompletion.pow_smul_top_eq_ker_eval
      (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k)),
    LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, AdicCompletion.eval_apply, ← hm,
    Submodule.mkQ_apply, sub_self]

/-- Helper lemma: the continuous extension of `ι ∘ g` is the map induced by `g`. -/
theorem extend_completionMap_comp (g : M →ₗ[PowerSeries k] N) :
    extend (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) N ∘ₗ g) = map g := by
  have := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  refine LinearMap.ext fun y => ?_
  change (AdicCompletion.ofLinearEquiv _ _).symm
    (AdicCompletion.map _ (AdicCompletion.of _ N ∘ₗ g) y) = _
  rw [← AdicCompletion.map_comp_apply]
  have h := map_completionMap_eq_of (k := k) (map g y)
  change AdicCompletion.map _ (AdicCompletion.of _ N) (AdicCompletion.map _ g y) = _ at h
  rw [h, AdicCompletion.ofLinearEquiv_symm_of]

/-- Helper lemma: `tensor` sends `ι x ⊗ ι y` to `ι (x ⊗ y)`. -/
theorem tensor_completionMap_tmul (x : M) (y : N) :
    tensor M N (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M x ⊗ₜ
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) N y) =
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ (x ⊗ₜ y) := by
  have := AdicCompletion.isAdicComplete (M := M ⊗[PowerSeries k] N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  exact AdicCompletion.ofLinearEquiv_symm_of _ _

/-- Helper lemma: `(ι ∘ f) ⊗̂ (ι ∘ g)` is the map of completions induced by `f ⊗ g`. -/
theorem tensorMap_completionMap_comp (f : M →ₗ[PowerSeries k] P) (g : N →ₗ[PowerSeries k] Q) :
    tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) P ∘ₗ f)
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) Q ∘ₗ g) =
      map (TensorProduct.map f g) := by
  have h : tensor P Q ∘ₗ TensorProduct.map
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) P ∘ₗ f)
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) Q ∘ₗ g) =
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ ∘ₗ
        TensorProduct.map f g :=
    TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, tensor_completionMap_tmul]
  unfold tensorMap
  rw [h, extend_completionMap_comp]

/-- Helper lemma: `ι ⊗̂ (ι ∘ g)` is the map of completions induced by `id ⊗ g`. -/
theorem tensorMap_completionMap_left (g : N →ₗ[PowerSeries k] Q) :
    tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M)
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) Q ∘ₗ g) =
      map (TensorProduct.map LinearMap.id g) := by
  simpa only [LinearMap.comp_id] using
    tensorMap_completionMap_comp (k := k) (LinearMap.id (M := M)) g

/-- Helper lemma: the maps of completions compose as the maps they are induced by. -/
theorem map_comp_map_eq_map_comp (f : M →ₗ[PowerSeries k] N) (g : N →ₗ[PowerSeries k] P) :
    map g ∘ₗ map f = map (g ∘ₗ f) :=
  LinearMap.ext fun x => AdicCompletion.map_comp_apply _ _ _ x

end CompletedTensorProduct

namespace TopologicalHopfAlgebra

open TensorProduct CompletedTensorProduct

variable {k : Type*} [Field k] {H : Type*} [Ring H] [Algebra (PowerSeries k) H]
  (𝓗 : TopologicalHopfAlgebra k H)

/-- `ofCompletion` undoes the completion map `ι : H → Ĥ`: `ofCompletion (ι x) = x` for every `x`
in `H`. The source has no counterpart to this map. It is the device through which the maps of
the source, which take values in the completion, land in `H`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem ofCompletion_of (x : H) :
    𝓗.ofCompletion (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) H x) = x := by
  have := 𝓗.isAdicComplete
  exact AdicCompletion.ofLinearEquiv_symm_of _ x

/-- `ofCompletion` composed with the completion map `ι : H → Ĥ` is the identity of `H`, as
linear maps; the composite form of `ofCompletion_of`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem ofCompletion_comp_of :
    𝓗.ofCompletion.toLinearMap ∘ₗ
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) H = LinearMap.id :=
  LinearMap.ext 𝓗.ofCompletion_of

/-- The preimage form of the clause `S⁻¹(H′) ⊂ H′` agrees with the inverse-image form: for the
bijective antipode `S`, `S x ∈ A → x ∈ A` for all `x` holds if and only if `S⁻¹ y ∈ A` for every
`y ∈ A`. The source states this clause as `S⁻¹(H′) ⊂ H′`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.14, unnumbered. -/
theorem antipode_mem_imp_mem_iff (A : Subalgebra (PowerSeries k) H) :
    (∀ x, 𝓗.antipode x ∈ A → x ∈ A) ↔
      ∀ y ∈ A, (LinearEquiv.ofBijective 𝓗.antipode 𝓗.antipode_bijective).symm y ∈ A := by
  constructor
  · intro h y hy
    refine h _ ?_
    have e := (LinearEquiv.ofBijective 𝓗.antipode 𝓗.antipode_bijective).apply_symm_apply y
    rw [LinearEquiv.ofBijective_apply] at e
    rwa [e]
  · intro h x hx
    have e := (LinearEquiv.ofBijective 𝓗.antipode 𝓗.antipode_bijective).symm_apply_apply x
    rw [LinearEquiv.ofBijective_apply] at e
    rw [← e]
    exact h _ hx

/-- `IsHopfSubalgebra` agrees with the source's definition, with `S⁻¹(H′) ⊂ H′` in inverse-image
form: `A` is topologically free, `Δ(A) ⊂ A ⊗̂ A` (the image of `A ⊗̂ A → H ⊗̂ H`), `S(A) ⊂ A` and
`S⁻¹(A) ⊂ A`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.14, unnumbered. -/
theorem isHopfSubalgebra_iff (A : Subalgebra (PowerSeries k) H) :
    𝓗.IsHopfSubalgebra A ↔ Module.TopologicallyFree k A ∧ (∀ x ∈ A, 𝓗.comul x ∈ LinearMap.range
      (map (M := A ⊗[PowerSeries k] A) (TensorProduct.map A.val.toLinearMap A.val.toLinearMap))) ∧
      (∀ x ∈ A, 𝓗.antipode x ∈ A) ∧
      ∀ y ∈ A, (LinearEquiv.ofBijective 𝓗.antipode 𝓗.antipode_bijective).symm y ∈ A := by
  rw [IsHopfSubalgebra, 𝓗.antipode_mem_imp_mem_iff]

/-- `μ[n]` on a pure tensor is the ordered product: `μ[n] (x₁ ⊗ ⋯ ⊗ xₙ) = x₁ ⋯ xₙ`. This is the
value (by associativity, not proved here) of the iterated product of the source
(for `n = 0` the empty product `1`).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem mulIter_of_tprod (n : ℕ) (x : Fin n → H) :
    𝓗.mulIter n (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _
      (PiTensorProduct.tprod (PowerSeries k) x)) = (List.ofFn x).prod := by
  simp only [mulIter, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change 𝓗.ofCompletion (AdicCompletion.of _ H _) = _
  rw [ofCompletion_of, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply]

/-- Helper lemma: `μ[n]` restricted to the uncompleted tensor power is the product map. -/
theorem mulIter_comp_of (n : ℕ) :
    𝓗.mulIter n ∘ₗ AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ =
      PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin (PowerSeries k) n H) := by
  refine LinearMap.ext fun x => ?_
  simp only [mulIter, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change 𝓗.ofCompletion (AdicCompletion.of _ H _) = _
  rw [ofCompletion_of]

/-- `μ[0] = η`: under `k⟦h⟧ ≅ k̂⟦h⟧ ≅ H^{⊗̂ 0}` (the completion map of the complete `k⟦h⟧`,
then `isEmptyEquiv`), `μ[0]` is the unit `η = algebraMap`. This is the zero case of the
iterated product of the source.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem mulIter_zero_eq_algebraMap :
    𝓗.mulIter 0 ∘ₗ map (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap ∘ₗ
      (AdicCompletion.ofLinearEquiv (Ideal.span {(PowerSeries.X : PowerSeries k)})
        (PowerSeries k)).toLinearMap = Algebra.linearMap (PowerSeries k) H := by
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AdicCompletion.ofLinearEquiv_apply]
  change 𝓗.mulIter 0 (AdicCompletion.of _ _ _) = _
  rw [← LinearMap.comp_apply (𝓗.mulIter 0), mulIter_comp_of]
  simp [Algebra.algebraMap_eq_smul_one]

/-- `μ[1] = id`: under `H ≅ Ĥ ≅ H^{⊗̂ 1}` (the inverse of `ofCompletion`, then
`subsingletonEquiv`), `μ[1]` is the identity of `H`. This is the case `n = 1` of the iterated
multiplication `μ[n]` described in the source.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem mulIter_one_eq_id :
    𝓗.mulIter 1 ∘ₗ
      map (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm.toLinearMap ∘ₗ
        𝓗.ofCompletion.symm.toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  have := 𝓗.isAdicComplete
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ofCompletion, LinearEquiv.symm_symm,
    AdicCompletion.ofLinearEquiv_apply]
  change 𝓗.mulIter 1 (AdicCompletion.of _ _ _) = _
  rw [← LinearMap.comp_apply (𝓗.mulIter 1), mulIter_comp_of]
  simp

/-- The printed nesting of `μ[n]`: `μ[n + 1] = μ (id ⊗̂ μ[n])`, with `H ⊗̂ H^{⊗̂ n}` identified
with `H^{⊗̂ (n + 1)}` by `subsingletonEquiv`, `TensorPower.mulEquiv` and `TensorPower.cast` (the
identification that `comulIter` uses), and `id ⊗̂ μ[n]` the map `ι ⊗̂ (ι ∘ μ[n] ∘ ι)`. Unrolled
(by functoriality of ⊗̂, not proved here), it gives the source's description of `μ[n]` as an
iterated multiplication; for `n = 0` it reads `μ[1] = μ (id ⊗̂ μ[0])`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem mulIter_succ (n : ℕ) :
    𝓗.mulIter (n + 1) ∘ₗ map ((TensorPower.cast (PowerSeries k) H
      (show 1 + n = n + 1 by omega)).toLinearMap ∘ₗ TensorPower.mulEquiv.toLinearMap ∘ₗ
        TensorProduct.map
          (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm.toLinearMap
          LinearMap.id) =
      𝓗.mul ∘ₗ tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) H)
        (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) H ∘ₗ 𝓗.mulIter n ∘ₗ
          AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _) := by
  rw [mulIter_comp_of, tensorMap_completionMap_left]
  unfold mulIter mul
  rw [LinearMap.comp_assoc, map_comp_map_eq_map_comp, LinearMap.comp_assoc,
    map_comp_map_eq_map_comp]
  congr 2
  refine TensorProduct.ext' fun a b => ?_
  induction b using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul]
    congr 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      PiTensorProduct.subsingletonEquiv_symm_apply', LinearMap.id_apply, LinearMap.mul'_apply,
      PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply]
    rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, TensorPower.cast_tprod,
      PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebraFin_apply, Fin.append_left_eq_cons,
      Function.comp_assoc, List.ofFn_succ]
    simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

/-- `μ[2] = μ`: under `H ⊗ H ≅ ⨂^2 H` (`subsingletonEquiv` on each factor, then
`TensorPower.mulEquiv`), completed, `μ[2]` is the multiplication `μ : H ⊗̂ H → H`: the case
`n = 2` of the source's iterated multiplication `μ[n]`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem mulIter_two_eq_mul :
    𝓗.mulIter 2 ∘ₗ map ((TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm).trans
        (TensorPower.mulEquiv (n := 1) (m := 1))).toLinearMap = 𝓗.mul := by
  unfold mulIter mul
  rw [LinearMap.comp_assoc, map_comp_map_eq_map_comp]
  congr 2
  refine TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, PiTensorProduct.subsingletonEquiv_symm_apply',
    LinearMap.mul'_apply]
  rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, PiTensorProduct.lift.tprod,
    MultilinearMap.mkPiAlgebraFin_apply]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- `Δ[2] = Δ`: `Δ[2]` is `Δ : H → H ⊗̂ H` followed by the completion of `H ⊗ H ≅ ⨂^2 H`
(`subsingletonEquiv` on each factor, then `TensorPower.mulEquiv`), the factors kept in order:
the case `n = 2` of the source's iterated comultiplication `Δ[n]`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem comulIter_two_eq_comul :
    𝓗.comulIter 2 = map ((TensorProduct.congr
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm
      (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm).trans
        (TensorPower.mulEquiv (n := 1) (m := 1))).toLinearMap ∘ₗ 𝓗.comul := by
  rw [comulIter, comulIter, tensorMap_completionMap_left, ← LinearMap.comp_assoc,
    map_comp_map_eq_map_comp]
  congr 2
  refine TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    PiTensorProduct.subsingletonEquiv_symm_apply']
  rw [← TensorPower.gMul_def, TensorPower.tprod_mul_tprod, TensorPower.cast_tprod]
  rfl

end TopologicalHopfAlgebra

namespace CompletedTensorProduct

open TensorProduct

variable {k : Type*} [Field k]
variable {M N P Q : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup P] [Module (PowerSeries k) P] [AddCommGroup Q]
  [Module (PowerSeries k) Q]

/-- Helper lemma: two linear maps out of the completion `M̂` into an h-adically separated module
agree once they agree on the image of the completion map `M → M̂`. -/
theorem linearMap_ext_completionMap [IsHausdorff (Ideal.span {(PowerSeries.X : PowerSeries k)}) N]
    {f g : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) M →ₗ[PowerSeries k] N}
    (h : f ∘ₗ AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M =
      g ∘ₗ AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M) : f = g := by
  refine LinearMap.ext fun x => sub_eq_zero.mp ?_
  refine IsHausdorff.haus ‹_› _ fun n => SModEq.zero.mpr ?_
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hx : x - AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M m ∈
      (Ideal.span {(PowerSeries.X : PowerSeries k)}) ^ n • (⊤ : Submodule (PowerSeries k) _) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval
      (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k)), LinearMap.mem_ker, map_sub,
      AdicCompletion.eval_of, AdicCompletion.eval_apply, ← hm, Submodule.mkQ_apply, sub_self]
  have hm' : f (AdicCompletion.of _ M m) = g (AdicCompletion.of _ M m) :=
    LinearMap.congr_fun h m
  have hmem := Submodule.mem_map_of_mem (f := f - g) hx
  rw [Submodule.map_smul''] at hmem
  have e : (f - g) (x - AdicCompletion.of _ M m) = f x - g x := by
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hm', sub_self, sub_zero]
  rw [← e]
  exact Submodule.smul_mono le_rfl le_top hmem

/-- Helper lemma: the continuous extension of `f : M → N̂` agrees with `f` on the image of `M`. -/
theorem extend_apply_completionMap (f : M →ₗ[PowerSeries k] AdicCompletion
    (Ideal.span {(PowerSeries.X : PowerSeries k)}) N) (x : M) :
    extend f (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M x) = f x := by
  have := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  change (AdicCompletion.ofLinearEquiv _ _).symm
    (AdicCompletion.map _ f (AdicCompletion.of _ M x)) = _
  rw [AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]

/-- Helper lemma: `f ⊗̂ g` sends `ι (x ⊗ y)` to `f x ⊗̂ g y`. -/
theorem tensorMap_apply_completionMap_tmul
    (f : M →ₗ[PowerSeries k] AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) P)
    (g : N →ₗ[PowerSeries k] AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) Q)
    (x : M) (y : N) :
    tensorMap f g (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _ (x ⊗ₜ y)) =
      tensor P Q (f x ⊗ₜ g y) := by
  unfold tensorMap
  rw [extend_apply_completionMap, LinearMap.comp_apply, TensorProduct.map_tmul]

/-- Helper lemma: for `m : M` and `y` in the `X`-adic completion of `N`, the image under `tensor`
of `of m ⊗ₜ y` is the image of `y` under the map of completions induced by `n ↦ m ⊗ n`. -/
theorem tensor_completionMap_tmul_eq_map (m : M)
    (y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) N) :
    tensor M N (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M m ⊗ₜ y) =
      map (TensorProduct.mk (PowerSeries k) M N m) y := by
  have := AdicCompletion.isAdicComplete (M := M ⊗[PowerSeries k] N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  have h : tensor M N ∘ₗ TensorProduct.mk (PowerSeries k) _ _
      (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M m) =
      map (TensorProduct.mk (PowerSeries k) M N m) := by
    refine linearMap_ext_completionMap (LinearMap.ext fun z => ?_)
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, tensor_completionMap_tmul]
    rfl
  exact LinearMap.congr_fun h y

/-- Helper lemma: the map induced by `f` sends `ι x` to `ι (f x)`. -/
theorem map_apply_completionMap (f : M →ₗ[PowerSeries k] N) (x : M) :
    map f (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M x) =
      AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) N (f x) :=
  rfl

/-- Helper lemma: the maps of completions compose, elementwise. -/
theorem map_map_eq_map_comp_apply (f : M →ₗ[PowerSeries k] N) (g : N →ₗ[PowerSeries k] P)
    (y : AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) M) :
    map g (map f y) = map (g ∘ₗ f) y :=
  LinearMap.congr_fun (map_comp_map_eq_map_comp f g) y

/-- Helper lemma: an exchange law for `ι ⊗̂ -` and maps of completions. Two composites
`H ⊗̂ X → Ŝ`, one through `ι ⊗̂ (ψ̂ (ι ⊗̂ F) α̂ g)` and then `φ̂`, the other through `ι ⊗̂ g`,
`φ̂'`, `α̂'`, `ι ⊗̂ F` and `ψ̂'`, agree when `α' (φ' (m ⊗ t)) = (γ m ⊗ id) (α t)` and
`φ (m ⊗ ψ (u ⊗ z)) = ψ' (γ m u ⊗ z)`. -/
theorem map_comp_tensorMap_exchange {M X N U B C P S T U' Y : Type*} [AddCommGroup M]
    [Module (PowerSeries k) M] [AddCommGroup X] [Module (PowerSeries k) X] [AddCommGroup N]
    [Module (PowerSeries k) N] [AddCommGroup U] [Module (PowerSeries k) U] [AddCommGroup B]
    [Module (PowerSeries k) B] [AddCommGroup C] [Module (PowerSeries k) C] [AddCommGroup P]
    [Module (PowerSeries k) P] [AddCommGroup S] [Module (PowerSeries k) S] [AddCommGroup T]
    [Module (PowerSeries k) T] [AddCommGroup U'] [Module (PowerSeries k) U'] [AddCommGroup Y]
    [Module (PowerSeries k) Y]
    (φ : M ⊗[PowerSeries k] P →ₗ[PowerSeries k] S)
    (ψ : U ⊗[PowerSeries k] C →ₗ[PowerSeries k] P)
    (F : B →ₗ[PowerSeries k] AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) C)
    (α : N →ₗ[PowerSeries k] U ⊗[PowerSeries k] B)
    (g : X →ₗ[PowerSeries k] AdicCompletion (Ideal.span {(PowerSeries.X : PowerSeries k)}) N)
    (d : Y →ₗ[PowerSeries k] M ⊗̂[k] X)
    (ψ' : U' ⊗[PowerSeries k] C →ₗ[PowerSeries k] S)
    (α' : T →ₗ[PowerSeries k] U' ⊗[PowerSeries k] B)
    (φ' : M ⊗[PowerSeries k] N →ₗ[PowerSeries k] T) (γ : M → U →ₗ[PowerSeries k] U')
    (h₁ : ∀ m t, α' (φ' (m ⊗ₜ t)) = TensorProduct.map (γ m) LinearMap.id (α t))
    (h₂ : ∀ m u z, φ (m ⊗ₜ ψ (u ⊗ₜ z)) = ψ' (γ m u ⊗ₜ z)) :
    map φ ∘ₗ tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M)
        (map ψ ∘ₗ
          tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) U) F ∘ₗ
          map α ∘ₗ g) ∘ₗ d =
      map ψ' ∘ₗ
        tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) U') F ∘ₗ
        map α' ∘ₗ map φ' ∘ₗ
          tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M) g ∘ₗ
            d := by
  have := AdicCompletion.isAdicComplete (M := S)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  have key₂ : ∀ m, map φ ∘ₗ map (TensorProduct.mk (PowerSeries k) M P m) ∘ₗ map ψ ∘ₗ
      tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) U) F ∘ₗ map α =
      map ψ' ∘ₗ
        tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) U') F ∘ₗ
        map α' ∘ₗ map φ' ∘ₗ map (TensorProduct.mk (PowerSeries k) M N m) := by
    intro m
    refine linearMap_ext_completionMap (LinearMap.ext fun t => ?_)
    simp only [LinearMap.comp_apply, map_apply_completionMap, TensorProduct.mk_apply]
    rw [h₁]
    generalize α t = s
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u b =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, tensorMap_apply_completionMap_tmul,
        tensor_completionMap_tmul_eq_map, map_map_eq_map_comp_apply]
      refine congrArg (fun f => map f (F b)) (LinearMap.ext fun z => ?_)
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, h₂]
    | add s₁ s₂ e₁ e₂ => simp only [map_add, e₁, e₂]
  have key : map φ ∘ₗ
      tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M)
        (map ψ ∘ₗ
          tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) U) F ∘ₗ
          map α ∘ₗ g) =
      map ψ' ∘ₗ
        tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) U') F ∘ₗ
        map α' ∘ₗ map φ' ∘ₗ
          tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) M) g := by
    refine linearMap_ext_completionMap (TensorProduct.ext' fun m x => ?_)
    simp only [LinearMap.comp_apply, tensorMap_apply_completionMap_tmul,
      tensor_completionMap_tmul_eq_map]
    simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (key₂ m) (g x)
  exact congrArg (fun e => e ∘ₗ d) key

/-- Helper lemma: the concatenation of tensor powers (`TensorPower.mulEquiv`) is associative
across a cast of the index, `A (u Z) = (A u) Z`. -/
theorem cast_mulEquiv_tmul_mulEquiv {V : Type*} [AddCommGroup V] [Module (PowerSeries k) V]
    {i j l p : ℕ} (h : i + (j + l) = p + l) (h' : i + j = p)
    (A : ⨂[PowerSeries k]^i V) (u : ⨂[PowerSeries k]^j V) (Z : ⨂[PowerSeries k]^l V) :
    TensorPower.cast (PowerSeries k) V h
        (TensorPower.mulEquiv (A ⊗ₜ TensorPower.mulEquiv (u ⊗ₜ Z))) =
      TensorPower.mulEquiv
        (TensorPower.cast (PowerSeries k) V h' (TensorPower.mulEquiv (A ⊗ₜ u)) ⊗ₜ Z) := by
  have e : (GradedMonoid.mk (p + l) (TensorPower.cast (PowerSeries k) V h
        (TensorPower.mulEquiv (A ⊗ₜ TensorPower.mulEquiv (u ⊗ₜ Z)))) :
        GradedMonoid fun n => ⨂[PowerSeries k]^n V) =
      GradedMonoid.mk (p + l) (TensorPower.mulEquiv
        (TensorPower.cast (PowerSeries k) V h' (TensorPower.mulEquiv (A ⊗ₜ u)) ⊗ₜ Z)) := by
    calc _ = GradedMonoid.mk i A * (GradedMonoid.mk j u * GradedMonoid.mk l Z) :=
          (TensorPower.gradedMonoid_eq_of_cast h rfl).symm
      _ = GradedMonoid.mk i A * GradedMonoid.mk j u * GradedMonoid.mk l Z :=
          (mul_assoc _ _ _).symm
      _ = GradedMonoid.mk p (TensorPower.cast (PowerSeries k) V h'
            (TensorPower.mulEquiv (A ⊗ₜ u))) * GradedMonoid.mk l Z :=
          congrArg (· * GradedMonoid.mk l Z) (TensorPower.gradedMonoid_eq_of_cast
            (a := GradedMonoid.mk (i + j) (TensorPower.mulEquiv (A ⊗ₜ u)))
            (b := GradedMonoid.mk p (TensorPower.cast (PowerSeries k) V h'
              (TensorPower.mulEquiv (A ⊗ₜ u)))) h' rfl)
      _ = _ := rfl
  exact eq_of_heq (Sigma.mk.inj e).2

end CompletedTensorProduct

namespace TopologicalHopfAlgebra

open TensorProduct CompletedTensorProduct

variable {k : Type*} [Field k] {H : Type*} [Ring H] [Algebra (PowerSeries k) H]
  (𝓗 : TopologicalHopfAlgebra k H)

/-- The printed nesting of `Δ[n]`, outermost factor first: `Δ[n + 2] = (id^{⊗ n} ⊗̂ Δ) Δ[n + 1]`
for every `n`, where `id^{⊗ n} ⊗̂ Δ : H^{⊗̂ (n + 1)} → H^{⊗̂ (n + 2)}` is `ι ⊗̂ Δ` on
`H^{⊗ n} ⊗̂ H`, with `H^{⊗ (n + 1)} ≅ H^{⊗ n} ⊗ H` (`TensorPower.mulEquiv`, then
`subsingletonEquiv` on the last factor) before it and `H^{⊗ n} ⊗ (H ⊗ H) ≅ H^{⊗ (n + 2)}`
(`subsingletonEquiv` on the two factors, then `TensorPower.mulEquiv` twice) after it; the factors
keep their order. Unrolled, it is the source's description of `Δ[n]` as an iterated
comultiplication; no coassociativity is used. For `n = 0` it reads `Δ[2] = Δ Δ[1]`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem comulIter_add_two (n : ℕ) :
    𝓗.comulIter (n + 2) =
      map ((TensorPower.mulEquiv (R := PowerSeries k) (M := H) (n := n) (m := 2)).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id ((TensorProduct.congr
            (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm
            (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm).trans
              (TensorPower.mulEquiv (n := 1) (m := 1))).toLinearMap) ∘ₗ
        tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _) 𝓗.comul ∘ₗ
        map (TensorProduct.map LinearMap.id
            (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).toLinearMap ∘ₗ
          (TensorPower.mulEquiv (R := PowerSeries k) (M := H) (n := n)
            (m := 1)).symm.toLinearMap) ∘ₗ
        𝓗.comulIter (n + 1) := by
  induction n with
  | zero =>
    refine LinearMap.ext fun x => ?_
    have h₁ : ∀ v : ⨂[PowerSeries k]^1 H, TensorPower.mulEquiv (n := 0) (m := 1)
        (@GradedMonoid.GOne.one ℕ (fun i => ⨂[PowerSeries k]^i H) _ _ ⊗ₜ v) = v := fun v => by
      have e := TensorPower.one_mul (R := PowerSeries k) (M := H) v
      rwa [TensorPower.cast_refl (R := PowerSeries k) (M := H) (i := 1) (zero_add 1),
        LinearEquiv.refl_apply] at e
    have h₂ : ∀ v : ⨂[PowerSeries k]^2 H, TensorPower.mulEquiv (n := 0) (m := 2)
        (@GradedMonoid.GOne.one ℕ (fun i => ⨂[PowerSeries k]^i H) _ _ ⊗ₜ v) = v := fun v => by
      have e := TensorPower.one_mul (R := PowerSeries k) (M := H) v
      rwa [TensorPower.cast_refl (R := PowerSeries k) (M := H) (i := 2) (zero_add 2),
        LinearEquiv.refl_apply] at e
    have h₃ : (TensorPower.mulEquiv (n := 0) (m := 1)).symm
        ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm x) =
        @GradedMonoid.GOne.one ℕ (fun i => ⨂[PowerSeries k]^i H) _ _ ⊗ₜ
          (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm x := by
      rw [LinearEquiv.symm_apply_eq, h₁]
    show 𝓗.comulIter 2 x = _
    rw [comulIter_two_eq_comul,
      show 𝓗.comulIter (0 + 1) = AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _
        ∘ₗ (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm.toLinearMap
        from rfl]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_apply_completionMap, h₃,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.apply_symm_apply,
      tensorMap_apply_completionMap_tmul, tensor_completionMap_tmul_eq_map,
      map_map_eq_map_comp_apply]
    refine congrArg (fun f => CompletedTensorProduct.map f (𝓗.comul x))
      (LinearMap.ext fun z => ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, h₂]
  | succ n ih =>
    conv_lhs => rw [comulIter]
    conv_rhs => rw [comulIter]
    rw [ih]
    refine map_comp_tensorMap_exchange _ _ _ _ _ _ _ _ _
      (fun a => (TensorPower.cast (PowerSeries k) H (show 1 + n = n + 1 by omega)).toLinearMap ∘ₗ
        (TensorPower.mulEquiv (n := 1) (m := n)).toLinearMap ∘ₗ TensorProduct.mk _ _ _
          ((PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm a)) ?_ ?_
    · intro a t
      rw [← (TensorPower.mulEquiv (n := n) (m := 1)).apply_symm_apply t]
      generalize (TensorPower.mulEquiv (n := n) (m := 1)).symm t = s
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.tmul_zero]
      | tmul u v =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
        rw [cast_mulEquiv_tmul_mulEquiv (p := n + 1) _ (show 1 + n = n + 1 by omega),
          LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        rfl
      | add s₁ s₂ e₁ e₂ => simp only [map_add, TensorProduct.tmul_add, e₁, e₂]
    · intro a u z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply,
        TensorProduct.map_tmul, LinearMap.id_apply]
      exact cast_mulEquiv_tmul_mulEquiv (p := n + 1) _ _ _ _ _

/-- The printed nesting of `Δ[n]` one step on: `Δ[n + 3] = (id^{⊗ (n + 1)} ⊗̂ Δ) Δ[n + 2]`, with
the identifications of `comulIter_add_two`, of which it is the case `n + 1`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §2.2, prose. -/
theorem comulIter_add_three (n : ℕ) :
    𝓗.comulIter (n + 3) =
      map ((TensorPower.mulEquiv (R := PowerSeries k) (M := H) (n := n + 1)
            (m := 2)).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id ((TensorProduct.congr
            (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm
            (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).symm).trans
              (TensorPower.mulEquiv (n := 1) (m := 1))).toLinearMap) ∘ₗ
        tensorMap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) _) 𝓗.comul ∘ₗ
        map (TensorProduct.map LinearMap.id
            (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => H) 0).toLinearMap ∘ₗ
          (TensorPower.mulEquiv (R := PowerSeries k) (M := H) (n := n + 1)
            (m := 1)).symm.toLinearMap) ∘ₗ
        𝓗.comulIter (n + 2) :=
  𝓗.comulIter_add_two (n + 1)

end TopologicalHopfAlgebra
