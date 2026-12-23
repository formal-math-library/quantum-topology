import Canon.RepresentationTheory.Smooth.LocalTraceFormula

noncomputable section

open MeasureTheory

namespace LocalTraceFormulaSanity

/-- `S₂`, discrete, with counting measures. -/
abbrev P2 := Equiv.Perm (Fin 2)

instance : TopologicalSpace P2 := ⊥
instance : DiscreteTopology P2 := ⟨rfl⟩
instance : MeasurableSpace P2 := ⊤
instance : BorelSpace P2 := ⟨borel_eq_top_of_discrete.symm⟩
instance : DiscreteMeasurableSpace P2 := ⟨fun _ => trivial⟩
instance : MeasurableMul P2 := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance (S : Subgroup P2) : Fintype S := Fintype.ofFinite _
instance (S : Subgroup P2) : DiscreteMeasurableSpace S := ⟨fun s => s.toFinite.measurableSet⟩
instance (S : Subgroup P2) : MeasurableMul S := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance (S : Subgroup P2) : Fintype (Quotient (QuotientGroup.rightRel S)) := Fintype.ofFinite _
instance (S : Subgroup P2) : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel S)) :=
  ⟨fun s => MeasurableSet.of_discrete (s := Quotient.mk _ ⁻¹' s)⟩

/-- `S₂` acts on `ℝ` through the sign. -/
instance : MulAction P2 ℝ where
  smul σ x := ((Equiv.Perm.sign σ : ℤ) : ℝ) * x
  one_smul x := by
    show ((Equiv.Perm.sign (1 : P2) : ℤ) : ℝ) * x = x
    simp
  mul_smul σ τ x := by
    show ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) * x =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (((Equiv.Perm.sign τ : ℤ) : ℝ) * x)
    rw [map_mul, Units.val_mul, Int.cast_mul, mul_assoc]

theorem smul_def (σ : P2) (x : ℝ) : σ • x = ((Equiv.Perm.sign σ : ℤ) : ℝ) * x := rfl

theorem univ_P2 : (Finset.univ : Finset P2) = {1, Equiv.swap 0 1} := by decide

theorem swap_ne_one : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide

theorem one_ne_swap : (1 : P2) ≠ Equiv.swap 0 1 := swap_ne_one.symm

theorem swap_smul (x : ℝ) : (Equiv.swap (0 : Fin 2) 1)⁻¹ • x = -x := by
  rw [Equiv.swap_inv, smul_def, Equiv.Perm.sign_swap (by decide)]
  simp

theorem isHaarMeasure_count (X : Type*) [Group X] [Finite X] [TopologicalSpace X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableMul X] :
    (Measure.count : Measure X).IsHaarMeasure :=
  { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _
    toIsMulLeftInvariant := inferInstance
    open_pos := fun _ _ h => Measure.count_ne_zero_iff.2 h }

theorem integral_count_fin {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (φ : X → ℂ) : ∫ x, φ x ∂Measure.count = ∑ x, φ x := by
  rw [integral_fintype .of_finite]
  simp

/-- `∫∫ a(p) b(q) c v(q) = c (∫ a) (∫ b v)` for Bochner integrals, without integrability. -/
theorem double_integral {Q : Type*} [MeasurableSpace Q] (ν : Measure Q) (a b v : Q → ℂ) (c : ℂ) :
    ∫ p, ∫ q, a p * b q * (c * v q) ∂ν ∂ν = c * ((∫ q, a q ∂ν) * ∫ q, b q * v q ∂ν) := by
  have h1 : ∀ p, ∫ q, a p * b q * (c * v q) ∂ν = a p * (c * ∫ q, b q * v q ∂ν) := by
    intro p
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1
    funext q
    ring
  simp only [h1]
  rw [integral_mul_const]
  ring

/-- For `A = 1`, `q ↦ q.out` is a bijection `1 \ S₂ ≃ S₂`. -/
def quotBotEquiv : Quotient (QuotientGroup.rightRel (⊥ : Subgroup P2)) ≃ P2 where
  toFun q := q.out
  invFun g := Quotient.mk _ g
  left_inv q := q.out_eq
  right_inv g := by
    have h := QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel ⊥) g)
    rw [Subgroup.mem_bot, mul_inv_eq_one] at h
    exact h.symm

theorem out_mk_bot (g : P2) : (Quotient.mk (QuotientGroup.rightRel ⊥) g).out = g :=
  quotBotEquiv.right_inv g

/-- Counting measures on `S₂`, on `1` and on `1 \ S₂`. -/
def haarDataBot : QuotientHaarData P2 ⊥ where
  dh := Measure.count
  isHaarMeasure_dh := isHaarMeasure_count P2
  dt := Measure.count
  isHaarMeasure_dt := isHaarMeasure_count _
  quot := Measure.count
  weil φ _ _ := by
    simp only [integral_count_fin]
    rw [← quotBotEquiv.sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_subsingleton _ 1]
    simp [quotBotEquiv]

theorem integral_quot_bot (Φ : Quotient (QuotientGroup.rightRel (⊥ : Subgroup P2)) → ℂ) :
    ∫ q, Φ q ∂haarDataBot.quot = Φ (Quotient.mk _ 1) + Φ (Quotient.mk _ (Equiv.swap 0 1)) := by
  simp only [haarDataBot, integral_count_fin]
  rw [← quotBotEquiv.symm.sum_comp, univ_P2, Finset.sum_pair swap_ne_one.symm]
  rfl

theorem weylGroupCard_bot_top : (⊥ : Subgroup P2).weylGroupCard ⊤ = 2 := by
  rw [Subgroup.weylGroupCard, Subgroup.relIndex_bot_left, Subgroup.normalizer_eq_top, inf_idem,
    Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

theorem weylGroupCard_bot_bot : (⊥ : Subgroup P2).weylGroupCard ⊥ = 1 := by
  rw [Subgroup.weylGroupCard, Subgroup.relIndex_bot_left, bot_inf_eq, Subgroup.card_bot]

theorem stabilizer_two : MulAction.stabilizer P2 (2 : ℝ) = ⊥ := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  have h := Finset.mem_univ σ
  rw [univ_P2, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · simp
  · rw [← Equiv.swap_inv, swap_smul]
    exact ⟨fun h => by norm_num at h, fun h => absurd h swap_ne_one⟩

theorem stabilizer_zero : MulAction.stabilizer P2 (0 : ℝ) = ⊤ := by
  ext σ
  simp [MulAction.mem_stabilizer_iff, smul_def]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ad_real (x : ℝ) : LieAlgebra.ad ℝ ℝ x = 0 :=
  LinearMap.ext fun y => by
    rw [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, mul_comm, sub_self]; rfl

theorem charpoly_ad_real (x : ℝ) : (LieAlgebra.ad ℝ ℝ x).charpoly = Polynomial.X := by
  rw [ad_real, LinearMap.charpoly_zero, Module.finrank_self, pow_one]

theorem rank_real : LieAlgebra.rank ℝ ℝ = 1 := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℝ ℝ
  rw [LieAlgebra.isRegular_def, charpoly_ad_real] at hx
  by_contra h
  exact hx (Polynomial.coeff_X_of_ne_one h)

theorem weylDiscriminant_real (x : ℝ) : LieAlgebra.weylDiscriminant ℝ x = 1 := by
  rw [LieAlgebra.weylDiscriminant, charpoly_ad_real, rank_real, Polynomial.coeff_X_one]

theorem isRegular_real (x : ℝ) : LieAlgebra.IsRegular ℝ x := by
  rw [LieAlgebra.isRegular_def, charpoly_ad_real, rank_real, Polynomial.coeff_X_one]
  exact one_ne_zero

/-- The root datum with no roots (`G` a torus), `X^*(A) = Hom(ℤ, ℤ)`, `X_*(A) = ℤ`. -/
def emptyPairing : RootPairing Empty ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := (Module.Dual.eval ℤ ℤ).flip
  root := ⟨fun i => i.elim, fun i => i.elim⟩
  coroot := ⟨fun i => i.elim, fun i => i.elim⟩
  root_coroot_two i := i.elim
  reflectionPerm i := i.elim
  reflectionPerm_root i := i.elim
  reflectionPerm_coroot i := i.elim

/-- Its base, with no simple roots. -/
def emptyBase : emptyPairing.Base where
  support := ∅
  linearIndepOn_root := by rw [Finset.coe_empty]; exact linearIndepOn_empty ℤ _
  linearIndepOn_coroot := by rw [Finset.coe_empty]; exact linearIndepOn_empty ℤ _
  root_mem_or_neg_mem i := i.elim
  coroot_mem_or_neg_mem i := i.elim

theorem mem_P_empty : (∅ : Set Empty) ∈ emptyPairing.parabolicRootSetsWithLevi ∅ :=
  ⟨⟨emptyBase, fun i => i.elim, fun i => i.elim⟩, Set.eq_empty_of_isEmpty _⟩

theorem kernel_eq_zero (z : emptyPairing.leviCorootKernel (∅ : Set Empty)) : z = 0 := by
  obtain ⟨x, hx⟩ := z
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [RootPairing.leviCorootKernel, LinearMap.mem_ker, ← Submodule.mkQ_apply,
    Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx
  subst hx
  exact Subtype.ext (Submodule.Quotient.mk_zero _)

instance : Subsingleton (emptyPairing.leviCorootKernel (∅ : Set Empty)) :=
  ⟨fun a b => (kernel_eq_zero a).trans (kernel_eq_zero b).symm⟩

/-- The empty basis of `Λ_G^0 = 0`. -/
def eE : Module.Basis Empty ℤ (emptyPairing.leviCorootKernel (∅ : Set Empty)) :=
  Module.Basis.empty _

theorem finrank_kernel : Module.finrank ℤ (emptyPairing.leviCorootKernel (∅ : Set Empty)) = 0 :=
  Module.finrank_zero_of_subsingleton

theorem card_dualDerivedCenter : Nat.card (emptyPairing.dualDerivedCenter (∅ : Set Empty)) = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => MonoidHom.ext fun x => ?_⟩, ⟨1⟩⟩
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (Multiplicative.toAdd x)
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz : z ∈ emptyPairing.rootVanishingSubspace ∅ := by
    simp only [RootPairing.rootVanishingSubspace, Set.mem_empty_iff_false, not_false_eq_true,
      iInf_neg, iInf_top, Submodule.mem_top]
  have h0 : Multiplicative.toAdd x = 0 := by
    rw [← hy]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem hz)
  rw [toAdd_eq_zero.1 h0, map_one, map_one]

theorem volume_hull_of_nonempty (S : Set (Empty → ℝ)) (hS : S.Nonempty) :
    volume (convexHull ℝ S) = 1 := by
  obtain ⟨w, hw⟩ := hS
  have hSu : S = Set.univ := Set.eq_univ_of_forall fun v => (Subsingleton.elim v w) ▸ hw
  rw [hSu, convexHull_univ, MeasureTheory.volume_pi, Measure.pi_of_empty, measure_univ]

theorem leviWeightFactor_empty {G : Type*} [Group G] (Mₗ K : Subgroup G)
    (U : Set Empty → Subgroup G)
    (H : Mₗ →* Multiplicative (ℤ ⧸ Submodule.span ℤ (emptyPairing.coroot '' (∅ : Set Empty))))
    (g : G) : emptyPairing.leviWeightFactor ∅ Mₗ K U H eE g = 1 := by
  rw [RootPairing.leviWeightFactor, RootPairing.convexHullVolume]
  refine volume_hull_of_nonempty _ ⟨fun k => k.elim, 0, ?_, funext fun k => k.elim⟩
  rw [ZeroMemClass.coe_zero, zero_add]
  exact Classical.epsilon_spec ⟨_, Set.mem_image_of_mem _ mem_P_empty⟩

theorem orbitalIntegral_two (f : ℝ → ℂ) : haarDataBot.orbitalIntegral (2 : ℝ) f = f 2 + f (-2) := by
  rw [QuotientHaarData.orbitalIntegral, integral_quot_bot]
  simp only [out_mk_bot, inv_one, one_smul, swap_smul]

theorem weightedOrbitalIntegral_two (H : (⊤ : Subgroup P2) →*
    Multiplicative (ℤ ⧸ Submodule.span ℤ (emptyPairing.coroot '' (∅ : Set Empty)))) (f : ℝ → ℂ) :
    haarDataBot.weightedOrbitalIntegral emptyPairing ∅ ⊤ ⊥ (fun _ => ⊥) H eE (2 : ℝ) f =
      f 2 + f (-2) := by
  rw [QuotientHaarData.weightedOrbitalIntegral]
  simp only [leviWeightFactor_empty, ENNReal.toReal_one, Complex.ofReal_one, mul_one]
  exact orbitalIntegral_two f

section Weighted

variable (K : Type*) [NormedField K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [Module.Finite K 𝔤]
  [MeasurableSpace 𝔤] {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [MulAction G 𝔤] (A : Subgroup G) (ℒ : Finset (Subgroup G))
  (Aₘ : Subgroup G → Subgroup G) (𝒯 : Subgroup G → Finset (Subgroup G))
  (μ : ∀ M, QuotientHaarData G (Aₘ M)) (dX : Subgroup G → Measure 𝔤)

/-- Agreement with the orbital integrals: for the trivial weights `w_M ≡ 1`, `T_w(f₁,f₂)` is the
Weyl-integrated product `Σ_M (|W_M|/|W|) Σ_T (1/n_M) ∫_{𝔱_reg} |D(X)| O_X(f₁) O_X(f₂) dX`,
with `O_X(f) = ∫_{A_M\G} f(g⁻¹Xg) dġ` (conjugation `g⁻¹Xg`, not `gXg⁻¹`).
Catalogue: nt-def-distribution-t-w-attached-to-a-family-of-weight-factors-sanity-2. -/
theorem weightedLocalTraceDistribution_one (f₁ f₂ : 𝔤 → ℂ) :
    LieAlgebra.weightedLocalTraceDistribution K A ℒ Aₘ 𝒯 μ dX (fun _ _ _ => 1) f₁ f₂ =
      ∑ M ∈ ℒ, ((A.weylGroupCard M : ℂ) / A.weylGroupCard ⊤) *
        ∑ T ∈ 𝒯 M, (T.weylGroupCard M : ℂ)⁻¹ *
          ∫ X in {X : 𝔤 | LieAlgebra.IsRegular K X ∧ MulAction.stabilizer G X = T},
            (‖LieAlgebra.weylDiscriminant K X‖ : ℂ) *
              ((μ M).orbitalIntegral X f₁ * (μ M).orbitalIntegral X f₂) ∂dX T := by
  simp only [LieAlgebra.weightedLocalTraceDistribution, QuotientHaarData.orbitalIntegral, mul_one,
    integral_const_mul, integral_mul_const]

/-- Independence of the coset representatives: if the integrand is left `A_M × A_M`-invariant
(as for weight factors left `A_M × A_M`-invariant and `X ∈ 𝔱`, `A_M ≤ T = G_X`), any sections
`s_M` of `G → A_M\G` compute `T_w`.
Catalogue: nt-def-distribution-t-w-attached-to-a-family-of-weight-factors-sanity-3. -/
theorem weightedLocalTraceDistribution_eq_of_section (w : Subgroup G → G → G → ℂ) (f₁ f₂ : 𝔤 → ℂ)
    (hinv : ∀ M, ∀ a ∈ Aₘ M, ∀ a' ∈ Aₘ M, ∀ (X : 𝔤) (h g : G),
      f₁ ((a * h)⁻¹ • X) * f₂ ((a' * g)⁻¹ • X) * w M (a * h) (a' * g) =
        f₁ (h⁻¹ • X) * f₂ (g⁻¹ • X) * w M h g)
    (s : ∀ M, Quotient (QuotientGroup.rightRel (Aₘ M)) → G)
    (hs : ∀ M q, Quotient.mk _ (s M q) = q) :
    LieAlgebra.weightedLocalTraceDistribution K A ℒ Aₘ 𝒯 μ dX w f₁ f₂ =
      ∑ M ∈ ℒ, ((A.weylGroupCard M : ℂ) / A.weylGroupCard ⊤) *
        ∑ T ∈ 𝒯 M, (T.weylGroupCard M : ℂ)⁻¹ *
          ∫ X in {X : 𝔤 | LieAlgebra.IsRegular K X ∧ MulAction.stabilizer G X = T},
            (‖LieAlgebra.weylDiscriminant K X‖ : ℂ) * ∫ p, ∫ q, f₁ ((s M p)⁻¹ • X) *
              f₂ ((s M q)⁻¹ • X) * w M (s M p) (s M q) ∂(μ M).quot ∂(μ M).quot ∂dX T := by
  have key : ∀ M (q : Quotient (QuotientGroup.rightRel (Aₘ M))), q.out * (s M q)⁻¹ ∈ Aₘ M :=
    fun M q => QuotientGroup.rightRel_apply.mp (Quotient.exact ((hs M q).trans q.out_eq.symm))
  have hfun : ∀ M (X : 𝔤), (∫ p, ∫ q, f₁ (p.out⁻¹ • X) * f₂ (q.out⁻¹ • X) * w M p.out q.out
      ∂(μ M).quot ∂(μ M).quot) = ∫ p, ∫ q, f₁ ((s M p)⁻¹ • X) * f₂ ((s M q)⁻¹ • X) *
        w M (s M p) (s M q) ∂(μ M).quot ∂(μ M).quot := by
    intro M X
    congr 1
    funext p
    congr 1
    funext q
    simpa only [inv_mul_cancel_right] using hinv M _ (key M p) _ (key M q) X (s M p) (s M q)
  simp only [LieAlgebra.weightedLocalTraceDistribution, hfun]

end Weighted

section Cuspidal

variable (K : Type*) [NormedField K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤] [Module.Finite K 𝔤]
  [MeasurableSpace 𝔤] {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [MulAction G 𝔤] (A : Subgroup G) (ℒ : Finset (Subgroup G))
  (Aₘ : Subgroup G → Subgroup G) (𝒯 : Subgroup G → Finset (Subgroup G))
  (μ : ∀ M, QuotientHaarData G (Aₘ M)) (dX : Subgroup G → Measure 𝔤)
  {ι Mr Nr : Type} [AddCommGroup Mr] [AddCommGroup Nr] (P : RootPairing ι ℤ Mr Nr)
  (Lr : Subgroup G → Set ι) (Kc : Subgroup G) (U : Set ι → Subgroup G)
  (H : ∀ M : Subgroup G, M →* Multiplicative (Nr ⧸ Submodule.span ℤ (P.coroot '' Lr M)))
  {κ : Subgroup G → Type*} [∀ M, Fintype (κ M)]
  (e : ∀ M, Module.Basis (κ M) ℤ (P.leviCorootKernel (Lr M)))

/-- `T_cusp(f₁,f₂)` depends on `f₁` only through its orbital integrals `O_X(f₁)` (the weight
`v_M` sits on the second argument).
Catalogue: nt-def-the-cuspidal-distribution-t-cusp-sanity-2. -/
theorem cuspidalLocalTraceDistribution_congr_orbital {f₁ f₁' : 𝔤 → ℂ} (f₂ : 𝔤 → ℂ)
    (h : ∀ M X, (μ M).orbitalIntegral X f₁ = (μ M).orbitalIntegral X f₁') :
    LieAlgebra.cuspidalLocalTraceDistribution K A ℒ Aₘ 𝒯 μ dX P Lr Kc U H e f₁ f₂ =
      LieAlgebra.cuspidalLocalTraceDistribution K A ℒ Aₘ 𝒯 μ dX P Lr Kc U H e f₁' f₂ := by
  simp only [LieAlgebra.cuspidalLocalTraceDistribution, h]

/-- Agreement of (24.10.9) with (24.1.1): `T_cusp` is `T_w` for the weight family
`w_M(h,g) = (-1)^{dim(A_M/A_G)} |Z_M|⁻¹ v_M(g)` (independent of `h`), with
`dim(A_M/A_G) = rank Λ_M^0`. Unconditional (Bochner's `∫ c f = c ∫ f`). It pins the sign, the
factor `|Z_M|⁻¹` and the weighted slot `WO_X(f₂)`.
Catalogue: nt-def-the-cuspidal-distribution-t-cusp-sanity-3. -/
theorem cuspidal_eq_weighted (f₁ f₂ : 𝔤 → ℂ) :
    LieAlgebra.cuspidalLocalTraceDistribution K A ℒ Aₘ 𝒯 μ dX P Lr Kc U H e f₁ f₂ =
      LieAlgebra.weightedLocalTraceDistribution K A ℒ Aₘ 𝒯 μ dX
        (fun M _ g => (-1) ^ Module.finrank ℤ (P.leviCorootKernel (Lr M)) *
          (Nat.card (P.dualDerivedCenter (Lr M)) : ℂ)⁻¹ *
          ((P.leviWeightFactor (Lr M) M Kc U (H M) (e M) g).toReal : ℂ)) f₁ f₂ := by
  simp only [LieAlgebra.cuspidalLocalTraceDistribution, LieAlgebra.weightedLocalTraceDistribution,
    QuotientHaarData.orbitalIntegral, QuotientHaarData.weightedOrbitalIntegral, double_integral]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  set c : ℂ := (-1) ^ Module.finrank ℤ (P.leviCorootKernel (Lr M)) *
    (Nat.card (P.dualDerivedCenter (Lr M)) : ℂ)⁻¹
  have hc : ∀ a b d : ℂ, d * (c * (a * b)) = c * (d * a * b) := fun a b d => by ring
  simp only [hc]
  rw [integral_const_mul]
  ring

/-- `I_φ(f) = 0` when every orbital integral `O_X(f)` vanishes: `I_φ` sees `f` only through its
orbital integrals (the easiest instance of its invariance).
Catalogue: nt-def-the-invariant-distribution-i-on-g-sanity-1. -/
theorem cuspFormInvariantDistribution_eq_zero {φ f : 𝔤 → ℂ}
    (h : ∀ M X, (μ M).orbitalIntegral X f = 0) :
    LieAlgebra.cuspFormInvariantDistribution K A ℒ Aₘ 𝒯 μ dX P Lr Kc U H e φ f = 0 := by
  simp only [LieAlgebra.cuspFormInvariantDistribution, LieAlgebra.cuspidalLocalTraceDistribution,
    h, mul_zero, zero_mul, integral_zero, Finset.sum_const_zero]

end Cuspidal

section Values

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The weight `w(h,g) = 1` if `h = 1` and `g = s` (the transposition), else `0`. -/
def wSign (_ : Subgroup P2) (h g : P2) : ℂ := if h = 1 ∧ g = Equiv.swap 0 1 then 1 else 0

/-- For `S₂` acting on `ℝ` by the sign, `L = {G}`, `A = A_G = T = 1`, `dX = δ_2`,
`f₁(x) = x`, `f₂ ≡ 1` and `w(1,s) = 1`, `w = 0` elsewhere:
`T_w = (|W_G|/|W|)(1/n_G) · f₁(2) f₂(-2) = 1 · ½ · 2 = 1` (with `w(h,g)` read as `w(g,h)` it is
`f₁(-2) f₂(2) / 2 = -1`; without `1/n_G` it is `2`; the fallback is `0`).
Catalogue: nt-def-distribution-t-w-attached-to-a-family-of-weight-factors-sanity-1. -/
theorem weightedLocalTraceDistribution_sign :
    LieAlgebra.weightedLocalTraceDistribution ℝ (⊥ : Subgroup P2) {⊤} (fun _ => ⊥)
      (fun _ => {⊥}) (fun _ => haarDataBot) (fun _ => Measure.dirac (2 : ℝ)) wSign
      (fun x => (x : ℂ)) (fun _ => 1) = 1 := by
  classical
  simp only [LieAlgebra.weightedLocalTraceDistribution, Finset.sum_singleton, setIntegral_dirac,
    Set.mem_ofPred_eq, isRegular_real, stabilizer_two, if_true, integral_quot_bot,
    out_mk_bot, wSign, weylGroupCard_bot_top, weylDiscriminant_real, inv_one, one_smul, swap_smul,
    swap_ne_one, one_ne_swap, and_true, true_and, and_false, if_false, norm_one]
  norm_num

/-- Degenerate: `dX = δ_0`, `w ≡ 1`, `f₁ = f₂ ≡ 1`. The centraliser of `0` is `S₂ ≠ 1 = T`, so
`0 ∉ 𝔱_reg` and `T_w = 0` (integrating over all of `𝔤`, or over the regular `X` without
`G_X = T`, gives `1 · ½ · 4 = 2`).
Catalogue: nt-def-distribution-t-w-attached-to-a-family-of-weight-factors-sanity-4. -/
theorem weightedLocalTraceDistribution_zero :
    LieAlgebra.weightedLocalTraceDistribution ℝ (⊥ : Subgroup P2) {⊤} (fun _ => ⊥)
      (fun _ => {⊥}) (fun _ => haarDataBot) (fun _ => Measure.dirac (0 : ℝ)) (fun _ _ _ => 1)
      (fun _ => 1) (fun _ => 1) = 0 := by
  classical
  simp only [LieAlgebra.weightedLocalTraceDistribution, Finset.sum_singleton, setIntegral_dirac,
    Set.mem_ofPred_eq, stabilizer_zero, top_ne_bot, and_false, if_false, mul_zero]

open scoped Classical in
/-- With a proper Levi: `L = {G, 1}`, `A = A_G = A_1 = 1`, `T_G = T_1 = {1}`, `dX = δ_2`,
`w ≡ 1`, `f₁ = f₂ ≡ 1`. The inner integral is `4`; `M = G` gives `(2/2) · ½ · 4 = 2` and
`M = 1` gives `|W_1|/|W| · (1/n_1) · 4 = ½ · 1 · 4 = 2`, so `T_w = 4` (without `|W_M|/|W|` it is
`6`, with `|W|/|W_M|` it is `10`; the fallback is `0`).
Catalogue: nt-def-distribution-t-w-attached-to-a-family-of-weight-factors-sanity-5. -/
theorem weightedLocalTraceDistribution_levi :
    LieAlgebra.weightedLocalTraceDistribution ℝ (⊥ : Subgroup P2) {⊤, ⊥} (fun _ => ⊥)
      (fun _ => {⊥}) (fun _ => haarDataBot) (fun _ => Measure.dirac (2 : ℝ)) (fun _ _ _ => 1)
      (fun _ => 1) (fun _ => 1) = 4 := by
  classical
  simp only [LieAlgebra.weightedLocalTraceDistribution, Finset.sum_pair top_ne_bot,
    Finset.sum_singleton, setIntegral_dirac, Set.mem_ofPred_eq, isRegular_real, stabilizer_two,
    and_self, if_true, integral_quot_bot, weylGroupCard_bot_top, weylGroupCard_bot_bot,
    weylDiscriminant_real, norm_one]
  norm_num

/-- In the same model with no roots (`M = G` a torus: `(-1)^{dim(A_G/A_G)} = 1`,
`|Z_G| = 1`, `v_G ≡ 1`), `f₁(x) = x + 3`, `f₂ ≡ 1`: `O_2(f₁) = 5 + 1 = 6`, `WO_2(f₂) = 2`, and
`T_cusp = ½ · 6 · 2 = 6` (the fallback is `0`; with the sign `(-1)^{dim + 1}` it is `-6`).
Catalogue: nt-def-the-cuspidal-distribution-t-cusp-sanity-1. -/
theorem cuspidalLocalTraceDistribution_sign :
    LieAlgebra.cuspidalLocalTraceDistribution ℝ (⊥ : Subgroup P2) {⊤} (fun _ => ⊥)
      (fun _ => {⊥}) (fun _ => haarDataBot) (fun _ => Measure.dirac (2 : ℝ)) emptyPairing
      (fun _ => (∅ : Set Empty)) ⊥ (fun _ => ⊥) (fun _ => 1) (fun _ => eE)
      (fun x => (x : ℂ) + 3) (fun _ => 1) = 6 := by
  classical
  simp only [LieAlgebra.cuspidalLocalTraceDistribution, Finset.sum_singleton, setIntegral_dirac,
    Set.mem_ofPred_eq, isRegular_real, stabilizer_two, and_self, if_true, weylGroupCard_bot_top,
    weylDiscriminant_real, norm_one, finrank_kernel, card_dualDerivedCenter, orbitalIntegral_two,
    weightedOrbitalIntegral_two]
  norm_num

/-- `I_φ(f) = T_cusp(f, φ)` in the same model, `φ ≡ 1`, `f(x) = x + 3`: `I_φ(f) = 6`.
Catalogue: nt-def-the-invariant-distribution-i-on-g-sanity-2. -/
theorem cuspFormInvariantDistribution_sign :
    LieAlgebra.cuspFormInvariantDistribution ℝ (⊥ : Subgroup P2) {⊤} (fun _ => ⊥)
      (fun _ => {⊥}) (fun _ => haarDataBot) (fun _ => Measure.dirac (2 : ℝ)) emptyPairing
      (fun _ => (∅ : Set Empty)) ⊥ (fun _ => ⊥) (fun _ => 1) (fun _ => eE)
      (fun _ => 1) (fun x => (x : ℂ) + 3) = 6 :=
  cuspidalLocalTraceDistribution_sign

end Values

section GLTwoModel

instance : MeasurableSpace (GL (Fin 2) ℚ) := ⊤
instance : MeasurableSpace (Matrix (Fin 2) (Fin 2) ℚ) := ⊤
instance : MeasurableSingletonClass (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance (S : Subgroup (GL (Fin 2) ℚ)) :
    MeasurableSingletonClass (Quotient (QuotientGroup.rightRel S)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The elliptic `Y₀ = !![0, -1; 1, 0]`, characteristic polynomial `t² + 1`. -/
def Y0 : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 0]

theorem not_conj_diagonal (Y : Matrix (Fin 2) (Fin 2) ℚ) (htr : Y.trace = 0) (hdet : Y.det = 1) :
    ¬ ∃ g : GL (Fin 2) ℚ, ((g : Matrix (Fin 2) (Fin 2) ℚ) * Y * (g⁻¹ : GL (Fin 2) ℚ)) ∈
      {X : Matrix (Fin 2) (Fin 2) ℚ | X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 ≠ X 1 1} := by
  rintro ⟨g, h01, h10, -⟩
  set X := (g : Matrix (Fin 2) (Fin 2) ℚ) * Y * (g⁻¹ : GL (Fin 2) ℚ)
  have ht : X.trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, htr]
  have hd : X.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, Units.inv_mul,
      Matrix.det_one, one_mul, hdet]
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two, h01, h10] at hd
  have h11 : X 1 1 = -X 0 0 := by linear_combination ht
  rw [h11] at hd
  nlinarith [sq_nonneg (X 0 0)]

theorem charpoly_Y0 : Y0.charpoly = Polynomial.X ^ 2 - Polynomial.C (-1) := by
  rw [Matrix.charpoly_fin_two, Y0, Matrix.trace_fin_two_of, Matrix.det_fin_two_of, map_neg, map_one]
  simp

theorem separable_Y0 : Y0.charpoly.Separable := by
  rw [charpoly_Y0]
  exact Polynomial.separable_X_pow_sub_C (-1) (by norm_num) (by norm_num)

theorem charpoly_zero_two : (0 : Matrix (Fin 2) (Fin 2) ℚ).charpoly = Polynomial.X ^ 2 := by
  rw [Matrix.charpoly_fin_two]
  simp

theorem not_separable_X_sq : ¬ (Polynomial.X ^ 2 : Polynomial ℚ).Separable := fun h =>
  Polynomial.not_isUnit_X (h.squarefree Polynomial.X ⟨1, by ring⟩)

end GLTwoModel

section GLTwo

variable (dg : Measure (Quotient (QuotientGroup.rightRel (BruhatTits.diagonalTorus ℚ))))

/-- For `dX = δ_{Y₀}` (`Y₀` elliptic), `dż` the Dirac mass at the coset of
`g₀ = !![1, 1; 0, 1]` (so `O_{Y₀}(φ) = φ(g₀⁻¹Y₀g₀)`), `φ ≡ 1` and `f = 1_{Y₀}`:
`I_φ(f) = f(Y₀) O_{Y₀}(φ) = 1`. With the roles of `f` and `φ` exchanged it is
`φ(Y₀) f(g₀⁻¹Y₀g₀) = 0` (`g₀⁻¹Y₀g₀ = !![-1, -2; 1, 1] ≠ Y₀`); the fallback is `0`.
Catalogue: nt-con-the-invariant-distribution-i-phi-on-g-associated-to-phi-in-c-sanity-1. -/
theorem ellipticInvariantDistribution_rat (g₀ : GL (Fin 2) ℚ) :
    BruhatTits.ellipticInvariantDistribution ℤ ℚ dg (Measure.dirac (Quotient.mk _ g₀))
      (Measure.dirac Y0) (fun _ => 1) (fun X => if X = Y0 then 1 else 0) = 1 := by
  rw [BruhatTits.ellipticInvariantDistribution, integral_dirac, if_pos rfl, one_mul,
    BruhatTits.invariantOrbitalFunction,
    dif_neg (not_conj_diagonal Y0 (by simp [Y0, Matrix.trace_fin_two_of])
      (by simp [Y0, Matrix.det_fin_two_of])),
    if_pos separable_Y0, integral_dirac]

/-- Degenerate: at the non-regular `X = 0` the function `F_φ` vanishes, so `I_φ(f) = 0` for
`dX = δ_0`, whatever `f` and `φ` (it is not `f(0) φ(0)`).
Catalogue: nt-con-the-invariant-distribution-i-phi-on-g-associated-to-phi-in-c-sanity-2. -/
theorem ellipticInvariantDistribution_zero
    (dz : Measure (Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) ℚ)))))
    (φ f : Matrix (Fin 2) (Fin 2) ℚ → ℂ) :
    BruhatTits.ellipticInvariantDistribution ℤ ℚ dg dz (Measure.dirac 0) φ f = 0 := by
  rw [BruhatTits.ellipticInvariantDistribution, integral_dirac,
    BruhatTits.invariantOrbitalFunction,
    dif_neg (not_conj_diagonal' : ¬ ∃ g : GL (Fin 2) ℚ, _), if_neg (by
      rw [charpoly_zero_two]; exact not_separable_X_sq), mul_zero]
where
  not_conj_diagonal' : ¬ ∃ g : GL (Fin 2) ℚ, ((g : Matrix (Fin 2) (Fin 2) ℚ) * 0 *
      (g⁻¹ : GL (Fin 2) ℚ)) ∈
        {X : Matrix (Fin 2) (Fin 2) ℚ | X 0 1 = 0 ∧ X 1 0 = 0 ∧ X 0 0 ≠ X 1 1} :=
    fun ⟨_, _, _, h⟩ => h (by simp)

end GLTwo

end LocalTraceFormulaSanity

