/-
Central group-like elements of semisimple Hopf algebras of prime power dimension.
-/
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.Hopf.IntegralField
import Canon.RingTheory.HopfAlgebra.Kaplansky.Proofs

/-!
# Central group-like elements in prime power dimension

For a semisimple Hopf algebra `H` with normalised integral `Λ`, the forms `g ⊗ Λ` make a left
ideal of the Drinfeld double of dimension `dim H`, with the trivial module on the integral on `H`.
If `dim H` is a power of a prime, another simple submodule has dimension one, as the dimensions of
the simple modules of the double divide `dim H`. Its line is that of a translate of the trace by a
central group-like element other than one.
-/

namespace ConjectureProofs.Kaplansky

open Coalgebra HopfAlgebra TensorProduct Module WithConv

universe u v w

attribute [local instance high] Module.Free.of_divisionRing

/-- A semisimple finite-dimensional module whose dimension is prime to `p` has a simple submodule
of dimension prime to `p`. -/
theorem exists_simple_not_dvd {k : Type u} [Field k] {D : Type v} [Ring D] [Algebra k D] {p : ℕ} :
    ∀ (n : ℕ) (V : Type w) [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
      [FiniteDimensional k V] [IsSemisimpleModule D V], finrank k V = n → ¬ p ∣ n →
      ∃ S : Submodule D V, IsSimpleModule D S ∧ ¬ p ∣ finrank k S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ _ _ hn hp
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (hn ▸ Nat.pos_of_ne_zero
      fun h => hp (h ▸ dvd_zero p))
    obtain ⟨U, hU⟩ := IsSemisimpleModule.exists_simple_submodule D V
    by_cases hd : p ∣ finrank k U
    · obtain ⟨U', hU'⟩ := exists_isCompl U
      have : FiniteDimensional k U :=
        FiniteDimensional.of_injective (U.subtype.restrictScalars k) Subtype.val_injective
      have : FiniteDimensional k U' :=
        FiniteDimensional.of_injective (U'.subtype.restrictScalars k) Subtype.val_injective
      have hsum : finrank k U + finrank k U' = n := by
        rw [← hn, ← Module.finrank_prod]
        exact ((Submodule.prodEquivOfIsCompl U U' hU').restrictScalars k).finrank_eq
      have hpos : 0 < finrank k U := by
        have := IsSimpleModule.nontrivial D U
        exact Module.finrank_pos
      obtain ⟨S, hS, hS'⟩ := ih (finrank k U') (by omega) U' rfl
        fun h => hp (hsum ▸ dvd_add hd h)
      let e := Submodule.equivMapOfInjective U'.subtype Subtype.val_injective S
      exact ⟨S.map U'.subtype, IsSimpleModule.congr e.symm,
        by rwa [← (e.restrictScalars k).finrank_eq]⟩
    · exact ⟨U, hU, hd⟩

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]

/-- A semisimple Hopf algebra has a symmetric linear form which is a two-sided integral and does
not vanish at one, the trace of left multiplication. -/
theorem exists_symmetric_integralOn : ∃ φ : H →ₗ[k] k, Hopf.IsLeftIntegralOn k φ ∧
    Hopf.IsRightIntegralOn k φ ∧ φ 1 ≠ 0 ∧ ∀ x y, φ (x * y) = φ (y * x) := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  have : Nontrivial H :=
    nontrivial_of_ne 1 0 fun h => by simpa using congrArg (Coalgebra.counit (R := k)) h
  have hd : (finrank k H : k) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine ⟨Hopf.traceFunctional k H, Hopf.rid_lTensor_traceFunctional_comul_of_field,
    Hopf.lid_rTensor_traceFunctional_comul_of_involutive hS hd,
    by rwa [Hopf.traceFunctional_one_of_involutive hS], fun x y => ?_⟩
  simp only [Hopf.traceFunctional_apply, Hopf.antipode_comp_antipode_of_involutive hS,
    LinearMap.comp_id]
  have h : ∀ x y : H, LinearMap.mulLeft k (x * y) =
      (LinearMap.mulLeft k x : Module.End k H) * LinearMap.mulLeft k y := fun x y =>
    LinearMap.mulLeft_mul k H x y
  rw [h, LinearMap.trace_mul_comm, ← h]

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k H] [IsSemisimpleRing H] in
/-- An element fixed up to the counit by the adjoint action is central. -/
theorem commute_of_forall_adjoint {b : H} {F : H ⊗[k] H →ₗ[k] H}
    (hF : ∀ x y, F (x ⊗ₜ y) = x * b * antipode k y)
    (hb : ∀ h, F (comul h) = counit (R := k) h • b) (h : H) : b * h = h * b := by
  have h1 : ∀ z : H ⊗[k] (H ⊗[k] H), LinearMap.mul' k H
      ((F.rTensor H) ((TensorProduct.assoc k H H H).symm z)) =
        LinearMap.mul' k H ((LinearMap.mulRight k b).rTensor H
          ((LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).lTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul x y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y w hy hw => simp only [TensorProduct.tmul_add, map_add, hy, hw]
      | tmul y w => simp [hF, mul_assoc]
  have h2 := h1 (comul.lTensor H (comul h))
  rw [Coalgebra.coassoc_symm_apply] at h2
  have h3 : F.rTensor H ((comul (R := k)).rTensor H (comul h)) = b ⊗ₜ[k] h := by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show F ∘ₗ comul = (LinearMap.toSpanSingleton k H b) ∘ₗ counit from LinearMap.ext hb,
      LinearMap.rTensor_comp, LinearMap.comp_apply, rTensor_counit_comul]
    simp
  have h4 : (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).lTensor H (comul.lTensor H (comul h)) =
      h ⊗ₜ[k] (1 : H) := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_assoc,
      mul_antipode_rTensor_comul, LinearMap.lTensor_comp, LinearMap.comp_apply,
      lTensor_counit_comul]
    simp
  rw [h3, h4] at h2
  simpa using h2

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] in
/-- The left ideal of the forms tensor a left integral `Λ` in the Drinfeld double: `f ⊗ h` sends
`g ⊗ Λ` to `(f * g (S⁻¹ h₂ * · * h₁)) ⊗ Λ`. -/
theorem mul_tmul_integral {Λ : H} (hΛ : ∀ x, x * Λ = counit (R := k) x • Λ)
    (f g : Hopf.Dual k H) (h : H) :
    Hopf.DrinfeldDouble.mul k H (f ⊗ₜ[k] h) (g ⊗ₜ[k] Λ) =
      ((f * Hopf.biTranslate k (Hopf.DrinfeldDouble.antipodeInv_antipode k H)
        (Hopf.DrinfeldDouble.antipode_antipodeInv k H) (comul h) g) ⊗ₜ[k] Λ :
          Hopf.Dual k H ⊗[k] H) := by
  let hT := Hopf.DrinfeldDouble.antipodeInv_antipode k H
  let hT' := Hopf.DrinfeldDouble.antipode_antipodeInv k H
  have key : ∀ z : H ⊗[k] (H ⊗[k] H),
      Hopf.tripleAct k hT hT' ((Algebra.TensorProduct.assoc k k k H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.comm k H H).toAlgHom z))
          (g ⊗ₜ[k] Λ) =
        Hopf.biTranslate k hT hT' ((TensorProduct.lid k H).toLinearMap.lTensor H
          ((counit.rTensor H).lTensor H z)) g ⊗ₜ[k] Λ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw, TensorProduct.add_tmul]
    | tmul x y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y w hy hw =>
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hy, hw,
          TensorProduct.add_tmul]
      | tmul y w => simp [hΛ, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  have h1 := key (comul.lTensor H (comul h))
  rw [show (TensorProduct.lid k H).toLinearMap.lTensor H
      ((counit.rTensor H).lTensor H (comul.lTensor H (comul (R := k) h))) = comul h by
    rw [← LinearMap.comp_apply (g := comul.lTensor H), ← LinearMap.lTensor_comp,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show (TensorProduct.lid k H).toLinearMap ∘ₗ counit.rTensor H ∘ₗ comul = LinearMap.id from
        LinearMap.ext fun y => by simp, LinearMap.lTensor_id, LinearMap.id_apply]] at h1
  have h2 : Hopf.doubleRight k hT hT' h (g ⊗ₜ[k] Λ) =
      Hopf.biTranslate k hT hT' (comul h) g ⊗ₜ[k] Λ := h1
  rw [Hopf.DrinfeldDouble.mul_eq_doubleMul]
  refine Eq.trans (congr($(Hopf.doubleMul_tmul hT hT' f h) (g ⊗ₜ[k] Λ))) ?_
  exact (congrArg (Hopf.doubleLeft k H f) h2).trans rfl

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] in
/-- The two-sided translation of a form `y ↦ μ φ (b * y)`, with `φ` symmetric, on an involutory
Hopf algebra. -/
theorem biTranslate_apply_of_symmetric (hS : Hopf.IsInvolutory k H) {φ : H →ₗ[k] k}
    (hφc : ∀ x y, φ (x * y) = φ (y * x)) {g : Hopf.Dual k H} {b : H} {μ : k}
    (hg : ∀ y, g y = μ * φ (b * y)) (z : H ⊗[k] H) (y : H) :
    Hopf.biTranslate k (Hopf.DrinfeldDouble.antipodeInv_antipode k H)
        (Hopf.DrinfeldDouble.antipode_antipodeInv k H) z g y =
      μ * φ (LinearMap.mul' k H
        (TensorProduct.map (LinearMap.mulRight k b) (antipode k) z) * y) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [Hopf.Dual.zero_apply]
  | add z w hz hw =>
    simp only [map_add, LinearMap.add_apply, Hopf.Dual.add_apply, hz, hw, add_mul, mul_add]
  | tmul u w =>
    have hw : Hopf.DrinfeldDouble.antipodeInv k H w = antipode k w := by
      conv_lhs => rw [← hS w]
      exact Hopf.DrinfeldDouble.antipodeInv_antipode k H _
    rw [Hopf.biTranslate_tmul_apply, hw, hg, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LinearMap.mulRight_apply, ← mul_assoc b, hφc _ u]
    simp only [mul_assoc]

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] in
/-- A linear form spanning a line stable under left multiplication in the dual is multiplied by
evaluation at a group-like element. -/
theorem exists_isGroupLikeElem_mul_eq {g₀ : Hopf.Dual k H} (hg₀ : g₀ ≠ 0)
    (heig : ∀ f, ∃ t : k, f * g₀ = t • g₀) :
    ∃ a : H, IsGroupLikeElem k a ∧ ∀ f : Hopf.Dual k H, f * g₀ = f a • g₀ := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one k hg₀
  obtain ⟨a, ha⟩ := Hopf.Dual.exists_eq_eval k H (ψ ∘ₗ LinearMap.mulRight k g₀)
  have hc : ∀ f : Hopf.Dual k H, f * g₀ = f a • g₀ := fun f => by
    obtain ⟨t, ht⟩ := heig f
    have h := LinearMap.congr_fun ha f
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, ht, map_smul, hψ, smul_eq_mul,
      mul_one, Hopf.Dual.eval_apply] at h
    rw [ht, h]
  have hinj : ∀ s t : k, s • g₀ = t • g₀ → s = t := fun s t h =>
    smul_left_injective k hg₀ h
  have hε : counit (R := k) a = 1 := by
    rw [← Hopf.Dual.one_apply]
    exact hinj _ _ (by rw [← hc, one_mul, one_smul])
  have hmul : ∀ f f' : Hopf.Dual k H, (f * f') a = f a * f' a := fun f f' =>
    hinj _ _ (by rw [← hc, mul_assoc, hc f', mul_smul_comm, hc f, smul_smul, mul_comm])
  refine ⟨a, ⟨hε, ?_⟩, hc⟩
  let b := Module.finBasis k H
  refine (b.tensorProduct b).ext_elem fun ⟨i, j⟩ => ?_
  have h := hmul ((Hopf.Dual.linearEquiv k H).symm (b.coord i))
    ((Hopf.Dual.linearEquiv k H).symm (b.coord j))
  rw [Hopf.Dual.mul_apply _ _ _ _ _ (ℛ k a).eq.symm] at h
  rw [Basis.tensorProduct_repr_tmul_apply, ← (ℛ k a).eq]
  simpa [Finsupp.finsetSum_apply, Basis.tensorProduct_repr_tmul_apply, mul_comm] using h

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] in
/-- A form on which the dual multiplies from the left by evaluation at a group-like element `a`
is a multiple of `y ↦ φ (S a * y)`, for a left integral `φ` on `H`. -/
theorem exists_eq_mul_of_mul_eq {φ : H →ₗ[k] k} (hφl : Hopf.IsLeftIntegralOn k φ) (hφ0 : φ ≠ 0)
    {g₀ : Hopf.Dual k H} {a : H} (ha : IsGroupLikeElem k a)
    (hc : ∀ f : Hopf.Dual k H, f * g₀ = f a • g₀) :
    ∃ μ : k, ∀ y, g₀ y = μ * φ (antipode k a * y) := by
  let g' : H →ₗ[k] k := Hopf.Dual.linearEquiv k H g₀ ∘ₗ LinearMap.mulLeft k a
  have hg' : Hopf.IsLeftIntegralOn k g' := by
    intro y
    refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun f => ?_
    let f' : Hopf.Dual k H :=
      (Hopf.Dual.linearEquiv k H).symm (f ∘ₗ LinearMap.mulLeft k (antipode k a))
    have h := congrArg (fun q : Hopf.Dual k H => q (a * y)) (hc f')
    have hcomul : comul (R := k) (a * y) =
        ∑ i ∈ (ℛ k y).index, (a * (ℛ k y).left i) ⊗ₜ[k] (a * (ℛ k y).right i) := by
      rw [Bialgebra.comul_mul, ha.comul_eq_tmul_self, ← (ℛ k y).eq, Finset.mul_sum]
      simp
    simp only [Hopf.Dual.mul_apply f' g₀ _ _ _ hcomul, Hopf.Dual.smul_apply] at h
    rw [← (ℛ k y).eq]
    simpa [f', g', ← mul_assoc, ha.antipode_mul_cancel, mul_comm] using h
  obtain ⟨μ, hμ⟩ := hφl.exists_eq_smul hφ0 hg'
  refine ⟨μ, fun y => ?_⟩
  have h := LinearMap.congr_fun hμ (antipode k a * y)
  simpa [g', ← mul_assoc, ha.mul_antipode_cancel] using h

/-- For a semisimple Hopf algebra of prime power dimension other than one, a form, not a multiple
of the symmetric integral `φ` on `H`, spans a line stable under the dual and the two-sided
translations by `H`. -/
theorem exists_eigenform {p m : ℕ} (hp : p.Prime) (hd : finrank k H = p ^ (m + 1))
    {φ : H →ₗ[k] k} (hφl : Hopf.IsLeftIntegralOn k φ) (hφ1 : φ 1 ≠ 0)
    (hφc : ∀ x y, φ (x * y) = φ (y * x)) :
    ∃ g₀ : Hopf.Dual k H, g₀ ∉ Submodule.span k {(Hopf.Dual.linearEquiv k H).symm φ} ∧
      ∀ f h, ∃ t : k, f * Hopf.biTranslate k (Hopf.DrinfeldDouble.antipodeInv_antipode k H)
        (Hopf.DrinfeldDouble.antipode_antipodeInv k H) (comul h) g₀ = t • g₀ := by
  classical
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  have hn : (finrank k H : k) ≠ 0 := by
    rw [hd]; exact Nat.cast_ne_zero.2 (pow_ne_zero _ hp.ne_zero)
  have : IsSemisimpleRing (Hopf.DrinfeldDouble k H) :=
    Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H hS hn
  obtain ⟨Λ, hΛ, -, hΛ1⟩ := Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  replace hΛ : ∀ x, x * Λ = counit (R := k) x • Λ := hΛ
  replace hΛ1 : counit (R := k) Λ = 1 := hΛ1
  let ι : Hopf.Dual k H →ₗ[k] Hopf.DrinfeldDouble k H :=
    (TensorProduct.mk k (Hopf.Dual k H) H).flip Λ
  have hι : Function.Injective ι := fun f g hfg => by
    have h : ((f ⊗ₜ[k] Λ : Hopf.Dual k H ⊗[k] H)) = g ⊗ₜ[k] Λ := hfg
    have h' := congrArg (fun z => TensorProduct.rid k (Hopf.Dual k H)
      ((counit (R := k)).lTensor (Hopf.Dual k H) z)) h
    simpa [hΛ1] using h'
  have hcollapse : ∀ f g h, Hopf.DrinfeldDouble.inl k H f * Hopf.DrinfeldDouble.inr k H h * ι g =
      ι (f * Hopf.biTranslate k (Hopf.DrinfeldDouble.antipodeInv_antipode k H)
        (Hopf.DrinfeldDouble.antipode_antipodeInv k H) (comul h) g) :=
    fun f g h => (congrArg (· * ι g) (Hopf.DrinfeldDouble.inl_mul_inr k H f h)).trans
      (mul_tmul_integral k H hΛ f g h)
  let mkSub : (P : Submodule k (Hopf.Dual k H)) →
      (∀ f h, ∀ g ∈ P, f * Hopf.biTranslate k (Hopf.DrinfeldDouble.antipodeInv_antipode k H)
        (Hopf.DrinfeldDouble.antipode_antipodeInv k H) (comul h) g ∈ P) →
      Submodule (Hopf.DrinfeldDouble k H) (Hopf.DrinfeldDouble k H) := fun P hP =>
    { carrier := P.map ι
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      smul_mem' := by
        rintro z _ ⟨g, hg, rfl⟩
        refine Hopf.DrinfeldDouble.induction_inl_mul_inr k H
          (p := fun z => z * ι g ∈ P.map ι) ?_ ?_ ?_ z
        · rw [zero_mul]; exact zero_mem _
        · intro x y hx hy; rw [add_mul]; exact add_mem hx hy
        · intro f h; exact ⟨_, hP f h g hg, (hcollapse f g h).symm⟩ }
  let φd : Hopf.Dual k H := (Hopf.Dual.linearEquiv k H).symm φ
  have hmulφ : ∀ f : Hopf.Dual k H, f * φd = f 1 • φd := fun f => by
    ext y
    rw [Hopf.Dual.mul_apply f φd _ _ _ (ℛ k y).eq.symm, Hopf.Dual.smul_apply]
    have h := congrArg (Hopf.Dual.linearEquiv k H f) (hφl.sum_comul _ _ _ (ℛ k y).eq)
    simpa [φd, mul_comm] using h
  have hactφ : ∀ h, Hopf.biTranslate k (Hopf.DrinfeldDouble.antipodeInv_antipode k H)
      (Hopf.DrinfeldDouble.antipode_antipodeInv k H) (comul h) φd =
        counit (R := k) h • φd := fun h => by
    ext y
    rw [biTranslate_apply_of_symmetric k H hS hφc (b := 1) (μ := 1) (fun y => by simp [φd]),
      LinearMap.mulRight_one, ← LinearMap.lTensor_def, mul_antipode_lTensor_comul_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, one_mul,
      Hopf.Dual.smul_apply, smul_eq_mul]
    simp [φd]
  let J := mkSub ⊤ fun _ _ _ _ => trivial
  let L := mkSub (Submodule.span k {φd}) fun f h g hg => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
    rw [map_smul, hactφ, mul_smul_comm, mul_smul_comm, hmulφ, smul_smul, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hφd : φd ≠ 0 := fun h => hφ1 (by
    simpa [φd] using congrArg (fun g : Hopf.Dual k H => g 1) h)
  obtain ⟨C₀, hC₀⟩ := exists_isCompl L
  let C := C₀ ⊓ J
  have hLJ : L ≤ J := fun z => by rintro ⟨g, -, rfl⟩; exact ⟨g, trivial, rfl⟩
  have hC : L ⊔ C = J := by
    change L ⊔ C₀ ⊓ J = J
    rw [← sup_inf_assoc_of_le C₀ hLJ, hC₀.sup_eq_top, top_inf_eq]
  have hC' : L ⊓ C = ⊥ := by
    change L ⊓ (C₀ ⊓ J) = ⊥
    rw [← inf_assoc, hC₀.inf_eq_bot, bot_inf_eq]
  have : FiniteDimensional k C :=
    FiniteDimensional.of_injective (C.subtype.restrictScalars k) Subtype.val_injective
  have hfin : finrank k C + 1 = p ^ (m + 1) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (L.restrictScalars k)
      (C.restrictScalars k)
    rw [← Submodule.restrictScalars_sup, ← Submodule.restrictScalars_inf, hC, hC',
      Submodule.restrictScalars_bot, finrank_bot, add_zero] at h
    have hJ : finrank k (J.restrictScalars k) = finrank k H := by
      change finrank k ((⊤ : Submodule k (Hopf.Dual k H)).map ι) = _
      rw [← (Submodule.equivMapOfInjective ι hι ⊤).finrank_eq, finrank_top,
        (Hopf.Dual.linearEquiv k H).finrank_eq, Subspace.dual_finrank_eq]
    have hL : finrank k (L.restrictScalars k) = 1 := by
      change finrank k ((Submodule.span k {φd}).map ι) = _
      rw [← (Submodule.equivMapOfInjective ι hι _).finrank_eq, finrank_span_singleton hφd]
    rw [hJ, hL, hd] at h
    rw [h]
    exact (add_comm _ _)
  obtain ⟨S, hSs, hSp⟩ := exists_simple_not_dvd (k := k) (D := Hopf.DrinfeldDouble k H) (p := p)
    (finrank k C) C rfl fun h => hp.not_dvd_one <| (Nat.dvd_add_right h).1 <| hfin ▸
      dvd_pow_self p m.succ_ne_zero
  have hS1 : finrank k S = 1 := by
    have h := HopfAlgebra.finrank_simple_drinfeldDouble_dvd k H S hSs
    rw [hd] at h
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 h
    rcases i with - | i
    · simpa using hi
    · exact absurd (hi ▸ dvd_pow_self p i.succ_ne_zero) hSp
  obtain ⟨⟨⟨z, hzC⟩, hzS⟩, hz0, hzgen⟩ := finrank_eq_one_iff'.1 hS1
  obtain ⟨g₀, -, rfl⟩ := hzC.2
  refine ⟨g₀, fun h => hz0 ?_, fun f h => ?_⟩
  · have h' : ι g₀ ∈ L ⊓ C := ⟨⟨g₀, h, rfl⟩, hzC⟩
    rw [hC'] at h'
    exact Subtype.ext (Subtype.ext ((Submodule.mem_bot _).1 h'))
  · obtain ⟨t, ht⟩ := hzgen ((Hopf.DrinfeldDouble.inl k H f *
      Hopf.DrinfeldDouble.inr k H h) • ⟨⟨ι g₀, hzC⟩, hzS⟩)
    refine ⟨t, hι ?_⟩
    rw [map_smul, ← hcollapse]
    exact (congrArg (fun x : S => ((x : C) : Hopf.DrinfeldDouble k H)) ht).symm

/-- A semisimple Hopf algebra over an algebraically closed field of characteristic zero whose
dimension is a power of a prime, other than one, has a central group-like element other than one. -/
theorem exists_central_isGroupLikeElem_ne_one {p m : ℕ} (hp : p.Prime)
    (hd : finrank k H = p ^ (m + 1)) :
    ∃ g : H, IsGroupLikeElem k g ∧ g ≠ 1 ∧ ∀ x, g * x = x * g := by
  have hS := Hopf.isInvolutory_of_isSemisimpleRing k H
  obtain ⟨φ, hφl, hφr, hφ1, hφc⟩ := exists_symmetric_integralOn k H
  have hφ0 : φ ≠ 0 := fun h => hφ1 (by simp [h])
  obtain ⟨g₀, hg₀L, heig⟩ := exists_eigenform k H hp hd hφl hφ1 hφc
  have hg₀ : g₀ ≠ 0 := fun h => hg₀L (h ▸ zero_mem _)
  obtain ⟨a, hag, hc⟩ := exists_isGroupLikeElem_mul_eq k H hg₀ fun f => by
    simpa using heig f 1
  obtain ⟨μ, hμ⟩ := exists_eq_mul_of_mul_eq k H hφl hφ0 hag hc
  have hμ0 : μ ≠ 0 := fun h => hg₀ (Hopf.Dual.ext fun y => by simp [hμ, h])
  refine ⟨antipode k a, hag.antipode, fun h1 => hg₀L ?_, ?_⟩
  · exact Submodule.mem_span_singleton.2 ⟨μ, Hopf.Dual.ext fun y => by simp [hμ, h1]⟩
  let F : H ⊗[k] H →ₗ[k] H := LinearMap.mul' k H ∘ₗ
    TensorProduct.map (LinearMap.mulRight k (antipode k a)) (antipode k)
  refine commute_of_forall_adjoint k H (F := F) (fun x y => by simp [F]) fun h => ?_
  obtain ⟨t, ht⟩ := heig 1 h
  rw [one_mul] at ht
  have hXe : F (comul h) = t • antipode k a := by
    have hinj := Hopf.dualAct_apply_injective (k := k) hφ0 hφr
    rw [← hS (F (comul h)), ← hS (t • antipode k a)]
    refine congrArg (antipode k) (hinj (LinearMap.ext fun y => ?_))
    simp only [Hopf.dualAct_apply, hS (F (comul h)), hS (t • antipode k a)]
    have h := congrArg (fun q : Hopf.Dual k H => q y) ht
    simp only [biTranslate_apply_of_symmetric k H hS hφc hμ, Hopf.Dual.smul_apply, hμ] at h
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    exact mul_left_cancel₀ hμ0 (h.trans (by ring))
  have hεF : ∀ z : H ⊗[k] H, counit (R := k) (F z) =
      counit (R := k) (LinearMap.mul' k H z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul u w => simp [F, hag.counit_eq_one]
  have hte := congrArg (counit (R := k)) hXe
  have hεm : counit (R := k) (LinearMap.mul' k H (comul h)) = counit (R := k) h := by
    rw [← (ℛ k h).eq]
    conv_rhs => rw [← sum_counit_smul (ℛ k h)]
    simp
  rw [hεF, hεm, map_smul, hag.antipode.counit_eq_one, smul_eq_mul, mul_one] at hte
  rw [hXe, hte]

end ConjectureProofs.Kaplansky
