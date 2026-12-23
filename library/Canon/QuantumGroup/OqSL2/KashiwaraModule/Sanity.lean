/-
Tests for Kashiwara's quantum group of `sl₂` and its integrable modules.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Integrable
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.PBWSpan
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.TypeOne
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.VermaRep
import Canon.QuantumGroup.OqSL2.KashiwaraModule

/-!
# Tests for Kashiwara's quantum group of `sl₂` and its integrable modules

* The Hopf algebra `U`: the coproduct, the counit, the antipode and its square. The structure is the
  one of `QuantumGroup.Uq` of type `A₁` at the parameter `v⁻¹`, and it is isomorphic to the
  co-opposite of the other structure of the library on the same algebra.
* The modules `V(n)` and their direct sum are integrable. Sums and quotients of integrable modules
  are integrable, and so are the trivial module, and the tensor products and the duals of
  finite-dimensional integrable modules.
* A finite-dimensional module is integrable if and only if it is of type 1. A module that is the sum
  of its weight spaces is integrable if and only if it is locally finite.
* The one-dimensional module with `t = -1` is not integrable, and neither is a Verma module of
  highest or of lowest weight.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumSlTwo

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

open kashiwaraSlTwo

namespace ModuleSanity

/-!
## The Hopf algebra `U`
-/

/-- Value. The coproduct of `U` is `Δ e = e ⊗ t⁻¹ + 1 ⊗ e`, `Δ f = f ⊗ 1 + t ⊗ f`, `Δ t = t ⊗ t` and
`Δ t⁻¹ = t⁻¹ ⊗ t⁻¹`. -/
theorem comul_generators :
    Coalgebra.comul (R := RatFunc ℚ) e = e ⊗ₜ tinv + 1 ⊗ₜ e ∧
      Coalgebra.comul (R := RatFunc ℚ) f = f ⊗ₜ 1 + t ⊗ₜ f ∧
      Coalgebra.comul (R := RatFunc ℚ) t = t ⊗ₜ t ∧
      Coalgebra.comul (R := RatFunc ℚ) tinv = tinv ⊗ₜ tinv :=
  ⟨comulHom_E (genericParameter ℚ), comulHom_F (genericParameter ℚ),
    comulHom_K (genericParameter ℚ), comulHom_Kinv (genericParameter ℚ)⟩

/-- Value. The counit of `U` kills `e` and `f` and is `1` at `t`. -/
theorem counit_generators : Coalgebra.counit (R := RatFunc ℚ) e = 0 ∧
    Coalgebra.counit (R := RatFunc ℚ) f = 0 ∧ Coalgebra.counit (R := RatFunc ℚ) t = 1 :=
  ⟨counitAlgHom_E (genericParameter ℚ), counitAlgHom_F (genericParameter ℚ),
    counitAlgHom_K (genericParameter ℚ)⟩

/-- Value. The antipode of `U` is `S e = -e t`, `S f = -t⁻¹ f`, `S t = t⁻¹`, `S t⁻¹ = t`. -/
theorem antipode_generators :
    HopfAlgebra.antipode (RatFunc ℚ) e = -(e * t) ∧
      HopfAlgebra.antipode (RatFunc ℚ) f = -(tinv * f) ∧
      HopfAlgebra.antipode (RatFunc ℚ) t = tinv ∧ HopfAlgebra.antipode (RatFunc ℚ) tinv = t :=
  ⟨congrArg MulOpposite.unop (antipodeHom_E (genericParameter ℚ)),
    congrArg MulOpposite.unop (antipodeHom_F (genericParameter ℚ)), antipode_t,
    congrArg MulOpposite.unop (antipodeHom_Kinv (genericParameter ℚ))⟩

/-- Property. The square of the antipode of `U` is the conjugation by `t⁻¹`. -/
theorem antipode_antipode (x : kashiwaraSlTwo) :
    HopfAlgebra.antipode (RatFunc ℚ) (HopfAlgebra.antipode (RatFunc ℚ) x) = tinv * x * t := by
  have ht : t * tinv = 1 := K_mul_Kinv (genericParameter ℚ)
  obtain ⟨he, hf, hk, hk'⟩ := antipode_generators
  have hx : ofAlgebra.symm x ∈ Algebra.adjoin (RatFunc ℚ) {E (genericParameter ℚ),
      F (genericParameter ℚ), K (genericParameter ℚ), Kinv (genericParameter ℚ)} :=
    adjoin_eq_top (genericParameter ℚ) ▸ trivial
  obtain ⟨y, rfl⟩ := ofAlgebra.surjective x
  rw [AlgEquiv.symm_apply_apply] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl | rfl | rfl | rfl := hy
    · change HopfAlgebra.antipode (RatFunc ℚ) (HopfAlgebra.antipode (RatFunc ℚ) e) = tinv * e * t
      rw [he, map_neg, HopfAlgebra.antipode_mul_antidistrib, he, hk, mul_neg, neg_neg, mul_assoc]
    · change HopfAlgebra.antipode (RatFunc ℚ) (HopfAlgebra.antipode (RatFunc ℚ) f) = tinv * f * t
      rw [hf, map_neg, HopfAlgebra.antipode_mul_antidistrib, hf, hk', neg_mul, neg_neg]
    · change HopfAlgebra.antipode (RatFunc ℚ) (HopfAlgebra.antipode (RatFunc ℚ) t) = tinv * t * t
      rw [hk, hk', tinv_mul_t, one_mul]
    · change HopfAlgebra.antipode (RatFunc ℚ) (HopfAlgebra.antipode (RatFunc ℚ) tinv) =
        tinv * tinv * t
      rw [hk', hk, mul_assoc, tinv_mul_t, mul_one]
  | algebraMap r =>
    rw [AlgEquiv.commutes, ← Algebra.commutes, mul_assoc, tinv_mul_t, mul_one]
    simp [Algebra.algebraMap_eq_smul_one]
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz, mul_add, add_mul]
  | mul y z _ _ hy hz =>
    rw [map_mul, HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, hy, hz]
    simp only [mul_assoc]
    rw [← mul_assoc t tinv, ht, one_mul]

/-- The quantum group of `sl₂` has an algebra automorphism with `E ↦ E K`, `F ↦ K⁻¹ F`, `K ↦ K`. -/
theorem exists_twist {k : Type*} [Field k] (q : kˣ) :
    ∃ θ : QuantumSlTwo q ≃ₐ[k] QuantumSlTwo q,
      θ (E q) = E q * K q ∧ θ (F q) = Kinv q * F q ∧ θ (K q) = K q ∧ θ (Kinv q) = Kinv q := by
  have h1 : K q * (E q * K q) * Kinv q = (q : k) ^ 2 • (E q * K q) := by
    rw [mul_assoc, mul_assoc (E q), K_mul_Kinv, mul_one, K_mul_E]
  have h2 : K q * (Kinv q * F q) * Kinv q = (q : k) ^ (-2 : ℤ) • (Kinv q * F q) := by
    rw [← mul_assoc, K_mul_Kinv, one_mul, F_mul_Kinv]
  have hKFE : K q * (F q * E q) = F q * E q * K q := by
    rw [← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, K_mul_E, mul_smul_comm, smul_smul,
      zpow_neg_two_mul_sq, one_smul, mul_assoc]
  have h3 : E q * K q * (Kinv q * F q) - Kinv q * F q * (E q * K q) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (K q - Kinv q) := by
    rw [← E_mul_F_sub_F_mul_E, mul_assoc, ← mul_assoc (K q), K_mul_Kinv, one_mul,
      mul_assoc (Kinv q), ← mul_assoc (F q), ← hKFE, ← mul_assoc, Kinv_mul_K, one_mul]
  have h1' : K q * (E q * Kinv q) * Kinv q = (q : k) ^ 2 • (E q * Kinv q) := by
    rw [← mul_assoc, K_mul_E_mul_Kinv, smul_mul_assoc]
  have h2' : K q * (K q * F q) * Kinv q = (q : k) ^ (-2 : ℤ) • (K q * F q) := by
    rw [mul_assoc, K_mul_F_mul_Kinv, mul_smul_comm]
  have h3' : E q * Kinv q * (K q * F q) - K q * F q * (E q * Kinv q) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (K q - Kinv q) := by
    rw [← E_mul_F_sub_F_mul_E, mul_assoc, ← mul_assoc (Kinv q), Kinv_mul_K, one_mul,
      mul_assoc (K q), ← mul_assoc (F q), ← mul_assoc, hKFE, mul_assoc _ (K q), K_mul_Kinv,
      mul_one]
  refine ⟨AlgEquiv.ofAlgHom
    (lift q (E q * K q) (Kinv q * F q) (K q) (Kinv q) (K_mul_Kinv q) (Kinv_mul_K q) h1 h2 h3)
    (lift q (E q * Kinv q) (K q * F q) (K q) (Kinv q) (K_mul_Kinv q) (Kinv_mul_K q) h1' h2' h3')
    (algHom_ext ?_ ?_ ?_) (algHom_ext ?_ ?_ ?_), lift_E .., lift_F .., lift_K .., lift_Kinv ..⟩
  · simp [mul_assoc, K_mul_Kinv]
  · simp [← mul_assoc, K_mul_Kinv]
  · simp
  · simp [mul_assoc, Kinv_mul_K]
  · simp [← mul_assoc, Kinv_mul_K]
  · simp

/-- Property (the other Hopf algebra structure of the library). `QuantumSlTwo.instHopfAlgebra` has
`Δ E = 1 ⊗ E + E ⊗ K` and `Δ F = K⁻¹ ⊗ F + F ⊗ 1` on the same algebra. Kashiwara's structure is
isomorphic to its co-opposite: the algebra isomorphism with `E ↦ e t`, `F ↦ t⁻¹ f`, `K ↦ t`
exchanges the two factors of the coproduct. -/
theorem exists_algEquiv_comm_comul :
    ∃ θ : QuantumSlTwo (genericParameter ℚ) ≃ₐ[RatFunc ℚ] kashiwaraSlTwo,
      θ (E (genericParameter ℚ)) = e * t ∧ θ (F (genericParameter ℚ)) = tinv * f ∧
        θ (K (genericParameter ℚ)) = t ∧
          ∀ x, Coalgebra.comul (R := RatFunc ℚ) (θ x) =
            TensorProduct.comm (RatFunc ℚ) _ _ (TensorProduct.map θ.toLinearMap θ.toLinearMap
              (Coalgebra.comul (R := RatFunc ℚ) x)) := by
  obtain ⟨θ, hE, hF, hK, hKi⟩ := exists_twist (genericParameter ℚ)
  refine ⟨θ.trans ofAlgebra, congrArg ofAlgebra hE, congrArg ofAlgebra hF, congrArg ofAlgebra hK,
    fun x => ?_⟩
  let Θ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] kashiwaraSlTwo :=
    (θ.trans ofAlgebra).toAlgHom
  have hE' : Θ (E (genericParameter ℚ)) = e * t := congrArg ofAlgebra hE
  have hF' : Θ (F (genericParameter ℚ)) = tinv * f := congrArg ofAlgebra hF
  have hK' : Θ (K (genericParameter ℚ)) = t := congrArg ofAlgebra hK
  have hKi' : Θ (Kinv (genericParameter ℚ)) = tinv := congrArg ofAlgebra hKi
  obtain ⟨he, hf, ht, hti⟩ := comul_generators
  have h : (Bialgebra.comulAlgHom (RatFunc ℚ) kashiwaraSlTwo).comp Θ =
      (Algebra.TensorProduct.comm (RatFunc ℚ) kashiwaraSlTwo kashiwaraSlTwo).toAlgHom.comp
        ((Algebra.TensorProduct.map Θ Θ).comp (comulAlgHom (genericParameter ℚ))) := by
    refine algHom_ext ?_ ?_ ?_
    · simp only [AlgHom.comp_apply, hE', comulAlgHom_E, Bialgebra.comulAlgHom_apply,
        Bialgebra.comul_mul, he, ht]
      simp [hE', hK', add_mul, tinv_mul_t]
    · simp only [AlgHom.comp_apply, hF', comulAlgHom_F, Bialgebra.comulAlgHom_apply,
        Bialgebra.comul_mul, hf, hti]
      simp [hF', hKi', mul_add, tinv_mul_t]
    · simp only [AlgHom.comp_apply, hK', comulAlgHom_K, Bialgebra.comulAlgHom_apply, ht]
      simp [hK']
  exact AlgHom.congr_fun h x

/-- Property (the quantum group `QuantumGroup.Uq`). The Hopf algebra `U` is the quantum group of
type `A₁` at the parameter `v⁻¹`: there is an isomorphism of bialgebras with `e ↦ E`, `f ↦ F` and
`t ↦ K⁻¹`. -/
theorem exists_bialgEquiv_uq :
    ∃ θ : kashiwaraSlTwo ≃ₐc[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹
        (RootDatum.rootLattice (CartanDatum.typeA 1)),
      θ e = Uq.E _ _ _ 0 ∧ θ f = Uq.F _ _ _ 0 ∧ θ t = Uq.K _ _ _ (-Finsupp.single 0 1) :=
  ⟨bialgEquivUq, lift_E .., lift_F .., lift_K ..⟩

/-!
## Integrable modules
-/

/-- Example. The simple module `V(n)` of dimension `n + 1` is integrable. -/
theorem isIntegrable_simple (n : ℕ) :
    IsIntegrable ((Matrix.toLinAlgEquiv' (R := RatFunc ℚ) (n := Fin n.succ)).toAlgHom.comp
      ((simpleRep n).comp ofAlgebra.symm.toAlgHom)) :=
  isIntegrable_simpleRep n

/-- Property. A finite-dimensional representation is integrable if and only if it is spanned by
weight vectors. -/
theorem isIntegrable_iff_span (M : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo) :
    IsIntegrable M.ρ ↔ Submodule.span (RatFunc ℚ)
      {w : M.V | ∃ m : ℤ, M.ρ t w = (RatFunc.X : RatFunc ℚ) ^ m • w} = ⊤ :=
  isIntegrable_iff

/-- Property (the modules of type 1). Under the isomorphism of `U` with the quantum group of type
`A₁` at the parameter `v⁻¹` the finite-dimensional integrable representations are the ones of
type 1. -/
theorem isIntegrable_iff_isTypeOne :
    ∃ θ : kashiwaraSlTwo ≃ₐc[RatFunc ℚ] Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹
        (RootDatum.rootLattice (CartanDatum.typeA 1)),
      θ e = Uq.E _ _ _ 0 ∧ θ f = Uq.F _ _ _ 0 ∧ θ t = Uq.K _ _ _ (-Finsupp.single 0 1) ∧
        ∀ M : Hopf.FDRep (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹
            (RootDatum.rootLattice (CartanDatum.typeA 1))),
          IsIntegrable (M.ρ.comp (θ : kashiwaraSlTwo →ₐ[RatFunc ℚ] _)) ↔
            IsTypeOne (genericParameter ℚ)⁻¹ (RootDatum.rootLattice (CartanDatum.typeA 1))
              (RepModule M.ρ) := by
  refine ⟨bialgEquivUq, lift_E .., lift_F .., lift_K .., fun M => ?_⟩
  refine Iff.trans ?_ (iSup_eigenspace_eq_top_iff (ρ := M.ρ))
  refine (isIntegrable_iff (M := { V := M.V, ρ := M.ρ.comp algEquivUq.toAlgHom })).trans ?_
  rw [← iSup_eigenspace_eq_span]
  rfl

/-- Property. The sum of the weight spaces of a representation is direct. -/
theorem iSupIndep_eigenspace {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    (ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V) :
    iSupIndep fun m : ℤ => Module.End.eigenspace (ρ t) ((RatFunc.X : RatFunc ℚ) ^ m) :=
  (Module.End.eigenspaces_iSupIndep (ρ t)).comp zpow_X_injective

/-- Property (local finiteness). A representation is integrable if and only if it is the sum of its
weight spaces and every vector lies in a subrepresentation of finite dimension. -/
theorem isIntegrable_iff_exists_finiteDimensional {V : Type*} [AddCommGroup V]
    [Module (RatFunc ℚ) V] (ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V) :
    IsIntegrable ρ ↔
      ⨆ m : ℤ, Module.End.eigenspace (ρ t) ((RatFunc.X : RatFunc ℚ) ^ m) = ⊤ ∧
        ∀ w : V, ∃ N : Submodule (RatFunc ℚ) V, FiniteDimensional (RatFunc ℚ) N ∧ w ∈ N ∧
          ∀ x, ∀ y ∈ N, ρ x y ∈ N := by
  constructor
  · intro h
    refine ⟨h.iSup_eigenspace, fun w => ?_⟩
    have hw : w ∈ ⨆ m : ℤ, Module.End.eigenspace (ρ t) ((RatFunc.X : RatFunc ℚ) ^ m) :=
      h.iSup_eigenspace ▸ trivial
    induction hw using Submodule.iSup_induction' with
    | zero => exact ⟨⊥, inferInstance, zero_mem _, fun x y hy => by
        rw [(Submodule.mem_bot _).1 hy, map_zero]; exact zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨N, _, hy, hN⟩ := hy
      obtain ⟨N', _, hz, hN'⟩ := hz
      refine ⟨N ⊔ N', inferInstance, Submodule.add_mem_sup hy hz, fun x y hy => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add]
      exact Submodule.add_mem_sup (hN x a ha) (hN' x b hb)
    | mem m w hw =>
      let σ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V :=
        ρ.comp ofAlgebra.toAlgHom
      let φ : QuantumSlTwo (genericParameter ℚ) →ₗ[RatFunc ℚ] V :=
        LinearMap.applyₗ w ∘ₗ σ.toLinearMap
      obtain ⟨J, hJ⟩ := h.exists_e_pow_apply w
      choose I hI using fun j : ℕ => h.exists_f_pow_apply ((ρ e ^ j) w)
      have hfin : (⋃ j ∈ Set.Iio J, (fun i => (ρ f ^ i) ((ρ e ^ j) w)) '' Set.Iio (I j)).Finite :=
        (Set.finite_Iio J).biUnion fun j _ => (Set.finite_Iio (I j)).image _
      have := FiniteDimensional.span_of_finite (RatFunc ℚ) hfin
      have hle : LinearMap.range φ ≤ Submodule.span (RatFunc ℚ)
          (⋃ j ∈ Set.Iio J, (fun i => (ρ f ^ i) ((ρ e ^ j) w)) '' Set.Iio (I j)) := by
        rw [LinearMap.range_eq_map, ← span_F_K_E, Submodule.map_span_le]
        rintro _ ⟨i, a, b, j, rfl⟩
        have h1 : σ (K (genericParameter ℚ)) w =
            ((genericParameter ℚ ^ m : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w := by
          rw [Units.val_zpow_eq_zpow_val]
          exact Module.End.mem_eigenspace_iff.1 hw
        have h2 : φ (wordFE (genericParameter ℚ) i a b j) =
            σ (F (genericParameter ℚ) ^ i) (σ (torus (genericParameter ℚ) a b)
              (σ (E (genericParameter ℚ) ^ j) w)) := by
          change σ (wordFE (genericParameter ℚ) i a b j) w = _
          rw [wordFE, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        rw [h2, torus_apply σ (K_apply_E_pow_apply σ h1 j), map_smul, map_pow, map_pow]
        refine Submodule.smul_mem _ _ ?_
        change (ρ f ^ i) ((ρ e ^ j) w) ∈ _
        have h0 {S : Module.End (RatFunc ℚ) V} {u : V} {c d : ℕ} (hcd : c ≤ d)
            (hc : (S ^ c) u = 0) : (S ^ d) u = 0 := by
          rw [← Nat.sub_add_cancel hcd, pow_add, Module.End.mul_apply, hc, map_zero]
        by_cases hj : j < J
        · by_cases hi : i < I j
          · exact Submodule.subset_span (Set.mem_biUnion hj ⟨i, hi, rfl⟩)
          · rw [h0 (not_lt.1 hi) (hI j)]
            exact zero_mem _
        · rw [h0 (not_lt.1 hj) hJ, map_zero]
          exact zero_mem _
      refine ⟨LinearMap.range φ, Submodule.finiteDimensional_of_le hle,
        ⟨1, LinearMap.congr_fun (map_one σ) w⟩, ?_⟩
      rintro x _ ⟨y, rfl⟩
      exact ⟨ofAlgebra.symm x * y, LinearMap.congr_fun (map_mul σ _ _) w⟩
  · rintro ⟨h, hN⟩
    refine isIntegrable_of_forall_exists ρ h fun w => ?_
    obtain ⟨N, h, hw, hN⟩ := hN w
    exact ⟨N, h, hw, fun y hy => ⟨hN e y hy, hN f y hy⟩⟩

/-- Property (sums and quotients). A representation is integrable if it is the sum of the images of
integrable representations under maps that commute with the actions. -/
theorem isIntegrable_of_sum {ι W : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (RatFunc ℚ) (V i)] [AddCommGroup W]
    [Module (RatFunc ℚ) W] {ρ : ∀ i, kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (V i)}
    {σ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) W} (φ : ∀ i, V i →ₗ[RatFunc ℚ] W)
    (hφ : ∀ i x w, φ i (ρ i x w) = σ x (φ i w)) (h : ∀ i, IsIntegrable (ρ i))
    (htop : ⨆ i, LinearMap.range (φ i) = ⊤) : IsIntegrable σ :=
  isIntegrable_of_iSup_range_eq_top φ hφ h htop

/-- Property. The trivial representation is integrable. -/
theorem isIntegrable_trivial : IsIntegrable (𝟙_ (Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo)).ρ :=
  isIntegrable_unit

/-- Property. The tensor product of two finite-dimensional integrable representations is
integrable. -/
theorem isIntegrable_tensorProduct (M N : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo)
    (hM : IsIntegrable M.ρ) (hN : IsIntegrable N.ρ) : IsIntegrable (M ⊗ N).ρ :=
  isIntegrable_tensor hM hN

/-- Property. The dual of a finite-dimensional integrable representation is integrable. -/
theorem isIntegrable_rightDual (M : Hopf.FDRep (RatFunc ℚ) kashiwaraSlTwo)
    (hM : IsIntegrable M.ρ) : IsIntegrable (Mᘁ).ρ :=
  isIntegrable_dual hM

/-- Example. The direct sum of the modules `V(n)` is integrable, although `f` is not nilpotent
on it. -/
theorem exists_isIntegrable_not_isNilpotent :
    ∃ ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ)
        (DirectSum ℕ fun n => Fin n.succ → RatFunc ℚ),
      IsIntegrable ρ ∧ ¬ IsNilpotent (ρ f) := by
  let r (n : ℕ) : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Fin n.succ → RatFunc ℚ) :=
    (Matrix.toLinAlgEquiv' (R := RatFunc ℚ) (n := Fin n.succ)).toAlgHom.comp
      ((simpleRep n).comp ofAlgebra.symm.toAlgHom)
  let ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ)
      (DirectSum ℕ fun n => Fin n.succ → RatFunc ℚ) :=
    { toFun := fun x => DirectSum.lmap fun n => r n x
      map_one' := by
        ext n w
        simp
      map_mul' := fun x y => by
        ext n w
        simp
      map_zero' := by
        ext n w
        simp
      map_add' := fun x y => by
        ext n w
        simp
      commutes' := fun c => by
        ext n w
        simp }
  refine ⟨ρ, isIntegrable_of_iSup_range_eq_top (fun n => DirectSum.lof (RatFunc ℚ) ℕ _ n)
    (fun n x w => (DirectSum.lmap_lof (fun n => r n x) n w).symm) isIntegrable_simpleRep
    DFinsupp.iSup_range_lsingle, ?_⟩
  rintro ⟨n, hn⟩
  have h1 := LinearMap.congr_fun ((map_pow ρ f n).trans hn)
    (DirectSum.lof (RatFunc ℚ) ℕ (fun n => Fin n.succ → RatFunc ℚ) n (Pi.single 0 1))
  have h2 : (simpleRep n (F (genericParameter ℚ) ^ n)).mulVec (Pi.single 0 1) = 0 :=
    DFinsupp.single_injective (((DirectSum.lmap_lof (fun m => r m (f ^ n)) n _).symm.trans h1).trans
      (DFinsupp.single_zero n).symm)
  have h3 := FDiv_mulVec_single_zero (genericParameter ℚ) n (Fin.last n)
  rw [Fin.val_last, ← genericWeylRep_dividedPower_F, dividedPowerB, map_smul, Matrix.smul_mulVec]
    at h3
  exact Pi.single_ne_zero_iff.2 one_ne_zero (h3.symm.trans ((congrArg _ h2).trans (smul_zero _)))

/-- Non-example. The one-dimensional representation on which `e` and `f` are zero and `t` is `-1` is
not integrable, because `-1` is no power of `v`. -/
theorem exists_not_isIntegrable_character :
    ∃ ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (RatFunc ℚ),
      ρ e = 0 ∧ ρ f = 0 ∧ ρ t = -1 ∧ ¬ IsIntegrable ρ := by
  let ρ : QuantumSlTwo (genericParameter ℚ) →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (RatFunc ℚ) :=
    lift (genericParameter ℚ) 0 0 (-1) (-1) (by simp) (by simp) (by simp) (by simp) (by simp)
  have he : ρ (E (genericParameter ℚ)) = 0 := lift_E ..
  have hf : ρ (F (genericParameter ℚ)) = 0 := lift_F ..
  have ht : ρ (K (genericParameter ℚ)) = -1 := lift_K ..
  refine ⟨ρ.comp ofAlgebra.symm.toAlgHom, he, hf, ht, fun h => ?_⟩
  have h1 (m : ℤ) : (RatFunc.X : RatFunc ℚ) ^ m ≠ -1 := fun hm => by
    have h2 : (RatFunc.X : RatFunc ℚ) ^ (m + m) = RatFunc.X ^ (0 : ℤ) := by
      rw [zpow_add₀ RatFunc.X_ne_zero, hm, neg_mul_neg, one_mul, zpow_zero]
    obtain rfl : m = 0 := by
      have := zpow_X_injective h2
      omega
    norm_num at hm
  refine bot_ne_top (h.iSup_eigenspace ▸ (iSup_eq_bot.2 fun m => ?_).symm)
  refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
  have h2 : -w = (RatFunc.X : RatFunc ℚ) ^ m • w :=
    (LinearMap.congr_fun ht w).symm.trans (Module.End.mem_eigenspace_iff.1 hw)
  by_contra hw0
  exact h1 m (mul_right_cancel₀ hw0 (h2.symm.trans (neg_one_mul w).symm))

/-- Non-example. The Verma module of highest weight `-1` is the sum of its weight spaces and `e` is
locally nilpotent on it, but it is not integrable. -/
theorem exists_not_isIntegrable_highest :
    ∃ ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (ℕ →₀ RatFunc ℚ),
      ⨆ m : ℤ, Module.End.eigenspace (ρ t) ((RatFunc.X : RatFunc ℚ) ^ m) = ⊤ ∧
        (∀ w, ∃ n : ℕ, (ρ e ^ n) w = 0) ∧ ¬ IsIntegrable ρ := by
  refine ⟨(vermaRep (genericParameter ℚ) (genericParameter ℚ)⁻¹).comp ofAlgebra.symm.toAlgHom,
    iSup_eigenspace_vermaRep, exists_vermaRep_E_pow_apply _ _, fun h => ?_⟩
  obtain ⟨n, hn⟩ := h.exists_f_pow_apply (Finsupp.single 0 1)
  exact vermaRep_F_pow_ne_zero n hn

/-- Non-example. The Verma module of lowest weight `1` is the sum of its weight spaces and `f` is
locally nilpotent on it, but it is not integrable. -/
theorem exists_not_isIntegrable_lowest :
    ∃ ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (ℕ →₀ RatFunc ℚ),
      ⨆ m : ℤ, Module.End.eigenspace (ρ t) ((RatFunc.X : RatFunc ℚ) ^ m) = ⊤ ∧
        (∀ w, ∃ n : ℕ, (ρ f ^ n) w = 0) ∧ ¬ IsIntegrable ρ := by
  let σ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (ℕ →₀ RatFunc ℚ) :=
    (vermaRep (genericParameter ℚ) (genericParameter ℚ)⁻¹).comp ofAlgebra.symm.toAlgHom
  let θ : kashiwaraSlTwo →ₐ[RatFunc ℚ] kashiwaraSlTwo :=
    ofAlgebra.toAlgHom.comp ((chevalley (genericParameter ℚ)).comp ofAlgebra.symm.toAlgHom)
  obtain ⟨he, hf, ht⟩ : θ e = f ∧ θ f = e ∧ θ t = tinv := chevalley_generators (genericParameter ℚ)
  refine ⟨σ.comp θ, ?_, ?_, fun h => ?_⟩
  · rw [AlgHom.comp_apply, ht, eq_top_iff]
    refine iSup_eigenspace_vermaRep.ge.trans (iSup_le fun m => le_iSup_of_le (-m) fun w hw => ?_)
    exact Module.End.mem_eigenspace_iff.2 (tinv_apply σ (Module.End.mem_eigenspace_iff.1 hw))
  · rw [AlgHom.comp_apply, hf]
    exact exists_vermaRep_E_pow_apply _ _
  · obtain ⟨n, hn⟩ := h.exists_e_pow_apply (Finsupp.single 0 1)
    rw [AlgHom.comp_apply, he] at hn
    exact vermaRep_F_pow_ne_zero n hn

end ModuleSanity

end ComparisonTheorems.KashiwaraBasis

end
