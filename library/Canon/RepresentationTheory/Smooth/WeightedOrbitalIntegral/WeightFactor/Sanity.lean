import Canon.RepresentationTheory.Smooth.WeightedOrbitalIntegral.WeightFactor

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TensorProduct MeasureTheory Opposite

namespace WeightFactorSanity

/-- `ℤˣ` acting on `W` through `s ↦ s^k`. -/
def signPowRep (W : Type) [AddCommGroup W] [Module ℂ W] (k : ℕ) : Representation ℂ ℤˣ W where
  toFun s := (((s ^ k : ℤˣ) : ℤ) : ℂ) • LinearMap.id
  map_one' := by
    ext w
    simp
  map_mul' s t := by
    ext w
    simp [mul_pow, smul_smul, mul_comm]

/-- The graded space `ℂ` in degrees `i ≤ n`, `0` above. -/
abbrev modelSpace (n i : ℕ) : Type := Fin (if i ≤ n then 1 else 0) → ℂ

/-- `ℤˣ` acting by `s^i` in degree `i`. -/
abbrev modelRep (n : ℕ) : ∀ i, Representation ℂ ℤˣ (modelSpace n i) :=
  fun i => signPowRep (modelSpace n i) i

theorem trace_modelRep (n i : ℕ) (s : ℤˣ) :
    LinearMap.trace ℂ (modelSpace n i) (modelRep n i s) =
      (((s ^ i : ℤˣ) : ℤ) : ℂ) * (if i ≤ n then 1 else 0) := by
  show LinearMap.trace ℂ (modelSpace n i) ((((s ^ i : ℤˣ) : ℤ) : ℂ) •
    (LinearMap.id : modelSpace n i →ₗ[ℂ] modelSpace n i)) = _
  rw [map_smul, LinearMap.trace_id, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    smul_eq_mul]
  split_ifs <;> simp

theorem lefschetzNumber_modelRep_one (s : ℤˣ) :
    Representation.lefschetzNumber (modelRep 1) s = 1 - ((s : ℤ) : ℂ) := by
  rw [Representation.lefschetzNumber, finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, trace_modelRep]
    ring
  · intro i hi
    rw [Function.mem_support] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hi (by rw [trace_modelRep, if_neg (by omega)]; simp)

theorem lefschetzNumber_modelRep_zero (s : ℤˣ) :
    Representation.lefschetzNumber (modelRep 0) s = 1 := by
  rw [Representation.lefschetzNumber, finsum_eq_single _ 0]
  · simp [trace_modelRep]
  · intro i hi
    simp [trace_modelRep, hi]

theorem harishChandraMap_top_bot {Λ : Type*} [AddCommGroup Λ] (g : Multiplicative Λ) :
    (⊤ : Subgroup (Multiplicative Λ)).harishChandraMap ⊥ ⊥ (⊤ : Subgroup _).subtype g =
      g.toAdd := by
  have h : ∃ m : (⊤ : Subgroup (Multiplicative Λ)), ∃ u ∈ (⊥ : Subgroup (Multiplicative Λ)),
      ∃ k ∈ (⊥ : Subgroup (Multiplicative Λ)), g = m * u * k :=
    ⟨⟨g, trivial⟩, 1, one_mem _, 1, one_mem _, by simp⟩
  rw [Subgroup.harishChandraMap, dif_pos h]
  obtain ⟨u, hu, k, hk, e⟩ := h.choose_spec
  rw [Subgroup.mem_bot] at hu hk
  subst hu hk
  simp only [mul_one] at e
  show Multiplicative.toAdd (h.choose : Multiplicative Λ) = _
  rw [← e]

theorem harishChandraMap_one' {Gp Λ : Type*} [Group Gp] [AddCommGroup Λ] (M U K : Subgroup Gp)
    (g : Gp) : M.harishChandraMap U K (1 : M →* Multiplicative Λ) g = 0 := by
  unfold Subgroup.harishChandraMap
  split_ifs <;> simp

theorem coherentKGroup_mk_shortExact {X : Scheme.{0}} (T : ShortComplex X.Modules)
    (hT : T.ShortExact)
    (h₁ : SheafOfModules.IsQuasicoherent T.X₁ ∧ SheafOfModules.IsFiniteType T.X₁)
    (h₂ : SheafOfModules.IsQuasicoherent T.X₂ ∧ SheafOfModules.IsFiniteType T.X₂)
    (h₃ : SheafOfModules.IsQuasicoherent T.X₃ ∧ SheafOfModules.IsFiniteType T.X₃) :
    Scheme.CoherentKGroup.mk T.X₂ h₂ = .mk T.X₁ h₁ + .mk T.X₃ h₃ := by
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨T, h₁, h₂, h₃, hT, rfl⟩)

/-- For `ℤˣ` acting trivially in degree `0` and by the sign in degree `1`,
`ũ_M = ½((1 - 1) + (1 + 1)) = 1` (the untwisted average gives `0`, the unnormalised sum `2`).
Catalogue: nt-def-weight-factor-m-sanity-1. -/
theorem averageLefschetzNumber_signModel :
    Representation.averageLefschetzNumber (modelRep 1) = 1 := by
  simp [Representation.averageLefschetzNumber, lefschetzNumber_modelRep_one,
    Fintype.card_units_int]

/-- For the trivial action, `ũ_M = EP(1, -) = EP`: averaging a constant over `Z_M`.
Catalogue: nt-def-weight-factor-m-sanity-2. -/
theorem averageLefschetzNumber_one {Γ : Type*} [Group Γ] [Fintype Γ] {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] :
    Representation.averageLefschetzNumber (fun i => (1 : Representation ℂ Γ (V i))) =
      Representation.lefschetzNumber (fun i => (1 : Representation ℂ Γ (V i))) 1 := by
  have h : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Representation.averageLefschetzNumber, Representation.lefschetzNumber,
    MonoidHom.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- For `ℤˣ` acting trivially on `ℂ` in degree `0`, `ṽ_M = EP / |ℤˣ| = 1/2`.
Catalogue: nt-def-weight-factor-m-scalar-trivial-character-version-sanity-1. -/
theorem normalizedEulerChar_model : Representation.normalizedEulerChar (modelRep 0) = 1 / 2 := by
  simp [Representation.normalizedEulerChar, lefschetzNumber_modelRep_zero, Fintype.card_units_int]

/-- For the trivial action, `ũ_M = |Z_M| ṽ_M`.
Catalogue: nt-def-weight-factor-m-scalar-trivial-character-version-sanity-2. -/
theorem averageLefschetzNumber_one_eq_card_mul {Γ : Type*} [Group Γ] [Fintype Γ] {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] :
    Representation.averageLefschetzNumber (fun i => (1 : Representation ℂ Γ (V i))) =
      Fintype.card Γ * Representation.normalizedEulerChar
        (fun i => (1 : Representation ℂ Γ (V i))) := by
  have h : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [averageLefschetzNumber_one, Representation.normalizedEulerChar]
  field_simp

section KTheory

variable {Y X : Scheme.{0}} {i : Y ⟶ X} [IsClosedImmersion i] (T : Scheme.KTheoryMaps i)
  (Γ : Type*) [Group Γ] [Fintype Γ] (Lb : X.Modules)
  (hL : SheafOfModules.IsQuasicoherent Lb ∧ SheafOfModules.IsFiniteType Lb)

/-- Normalisation: `|Z_M| · ṽ_M(g₁,g₂) = (i_M)_* i_M^* [L(g₁,g₂)]` in `K(V)_ℂ`.
Catalogue: nt-def-k-theoretic-weight-factor-m-g1-g2-k-v-c-sanity-1. -/
theorem card_smul_weightFactor :
    (Fintype.card Γ : ℂ) • T.weightFactor Γ Lb hL =
      1 ⊗ₜ T.pushforward (T.pullback (.mk Lb hL)) := by
  rw [Scheme.KTheoryMaps.weightFactor, smul_tmul', smul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

omit [Group Γ] in
/-- Degenerate: for `Z_M` trivial (e.g. `M = A`), `ṽ_M(g₁,g₂) = (i_M)_* i_M^* [L(g₁,g₂)]`.
Catalogue: nt-def-k-theoretic-weight-factor-m-g1-g2-k-v-c-sanity-2. -/
theorem weightFactor_of_unique [Unique Γ] :
    T.weightFactor Γ Lb hL = 1 ⊗ₜ T.pushforward (T.pullback (.mk Lb hL)) := by
  simp [Scheme.KTheoryMaps.weightFactor, Fintype.card_unique]

/-- `λ_P(c ⊗ x) = c · EP(x|_{V^P})`, a product in `ℂ`: `λ_P` is `ℂ`-linear, with the sign of `EP`.
Catalogue: nt-def-linear-functionals-p-on-k-v-c-associated-to-parabolic-subgro-sanity-1. -/
theorem parabolicFunctional_tmul {Z : Over (Spec (.of ℂ))} {j : Z.left ⟶ X} [IsClosedImmersion j]
    (S : Scheme.KTheoryMaps j) [EnoughInjectives (SheafOfModules.{0} Z.left.ringCatSheaf)]
    (EP : Scheme.EulerCharHom Z) (c : ℂ) (x : X.CoherentKGroup) :
    S.parabolicFunctional EP (c ⊗ₜ x) = c * (EP.toHom (S.pullback x) : ℂ) := by
  unfold Scheme.KTheoryMaps.parabolicFunctional
  simp [mul_comm]

/-- `λ_P(1 ⊗ x) = EP(i^* x)`: the pullback to `V^P` followed by the Euler characteristic.
Catalogue: nt-def-linear-functionals-p-on-k-v-c-associated-to-parabolic-subgro-sanity-2. -/
theorem parabolicFunctional_one_tmul {Z : Over (Spec (.of ℂ))} {j : Z.left ⟶ X}
    [IsClosedImmersion j] (S : Scheme.KTheoryMaps j)
    [EnoughInjectives (SheafOfModules.{0} Z.left.ringCatSheaf)] (EP : Scheme.EulerCharHom Z)
    (x : X.CoherentKGroup) :
    S.parabolicFunctional EP (1 ⊗ₜ x) = (EP.toHom (S.pullback x) : ℂ) := by
  rw [parabolicFunctional_tmul, one_mul]

variable {H : Type*} [CommRing H] [Algebra ℂ H] (ch : X.ChernCharacter H)

/-- Normalisation: `|Z_M| · v_M(g₁,g₂) = ch((i_M)_* i_M^* [L(g₁,g₂)])` in `H^•(V, ℂ)`.
Catalogue: nt-def-cohomological-weight-factor-v-m-g1-g2-h-v-c-sanity-1. -/
theorem card_smul_chernWeightFactor :
    (Fintype.card Γ : ℂ) • ch.weightFactor T Γ Lb hL =
      ch.toLinearEquiv (1 ⊗ₜ T.pushforward (T.pullback (.mk Lb hL))) := by
  rw [Scheme.ChernCharacter.weightFactor, ← map_smul, card_smul_weightFactor]

omit [Group Γ] in
/-- Degenerate: for `Z_M` trivial, `v_M(g₁,g₂) = ch((i_M)_* i_M^* [L(g₁,g₂)])`.
Catalogue: nt-def-cohomological-weight-factor-v-m-g1-g2-h-v-c-sanity-2. -/
theorem chernWeightFactor_of_unique [Unique Γ] :
    ch.weightFactor T Γ Lb hL = ch.toLinearEquiv (1 ⊗ₜ T.pushforward (T.pullback (.mk Lb hL))) := by
  rw [Scheme.ChernCharacter.weightFactor, weightFactor_of_unique]

omit [Group Γ] in
/-- On a class of pure top degree `2r`, `⟨λ, v_M⟩` is the orientation of `v_M`.
Catalogue: nt-def-scalar-weight-factor-v-m-g1-g2-via-top-degree-projection-sanity-1. -/
theorem topDegreeWeightFactor_of_mem (h : ch.weightFactor T Γ Lb hL ∈ ch.𝒜 (2 * ch.r)) :
    ch.topDegreeWeightFactor T Γ Lb hL = ch.ori ⟨_, h⟩ := by
  rw [Scheme.ChernCharacter.topDegreeWeightFactor]
  congr 1
  exact Subtype.ext (DirectSum.decompose_of_mem_same ch.𝒜 h)

omit [Group Γ] in
/-- On a class of pure degree `j ≠ 2r`, `⟨λ, v_M⟩ = 0`: only the top degree is read.
Catalogue: nt-def-scalar-weight-factor-v-m-g1-g2-via-top-degree-projection-sanity-2. -/
theorem topDegreeWeightFactor_of_mem_ne {j : ℕ} (hj : j ≠ 2 * ch.r)
    (h : ch.weightFactor T Γ Lb hL ∈ ch.𝒜 j) : ch.topDegreeWeightFactor T Γ Lb hL = 0 := by
  rw [Scheme.ChernCharacter.topDegreeWeightFactor,
    show DirectSum.decompose ch.𝒜 (ch.weightFactor T Γ Lb hL) (2 * ch.r) = 0 from
      Subtype.ext (DirectSum.decompose_of_mem_ne ch.𝒜 h hj), map_zero]

/-- `ch_M[𝒪] = 1`: the trivial line bundle has class `1` (not `-1`, not `0`).
Catalogue: nt-def-cohomology-classes-v-m-g-v-m-g-h-y-m-c-sanity-1. -/
theorem chernClass_unit (h : SheafOfModules.IsQuasicoherent (SheafOfModules.unit X.ringCatSheaf) ∧
    SheafOfModules.IsFiniteType (SheafOfModules.unit X.ringCatSheaf)) :
    ch.ofModule (SheafOfModules.unit X.ringCatSheaf) h = 1 :=
  ch.map_unit h

/-- `ch_M` is additive on short exact sequences of coherent sheaves.
Catalogue: nt-def-cohomology-classes-v-m-g-v-m-g-h-y-m-c-sanity-2. -/
theorem chernClass_shortExact (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : SheafOfModules.IsQuasicoherent S.X₁ ∧ SheafOfModules.IsFiniteType S.X₁)
    (h₂ : SheafOfModules.IsQuasicoherent S.X₂ ∧ SheafOfModules.IsFiniteType S.X₂)
    (h₃ : SheafOfModules.IsQuasicoherent S.X₃ ∧ SheafOfModules.IsFiniteType S.X₃) :
    ch.ofModule S.X₂ h₂ = ch.ofModule S.X₁ h₁ + ch.ofModule S.X₃ h₃ := by
  simp only [Scheme.ChernCharacter.ofModule, coherentKGroup_mk_shortExact S hS h₁ h₂ h₃,
    tmul_add, map_add]

/-- `ũ_A(g₁,g₂;µ) = Σ_n (-1)^n dim_ℂ Hⁿ(V, L(g₁,g₂;µ))`, with its sign.
Catalogue: nt-def-modified-smoothed-weight-factor-a-for-the-local-trace-formul-sanity-1. -/
theorem smoothedWeightFactor_eq_eulerChar {V : Over (Spec (.of ℂ))}
    [EnoughInjectives (SheafOfModules.{0} V.left.ringCatSheaf)] (EP : Scheme.EulerCharHom V)
    (F : V.left.Modules) (hF : SheafOfModules.IsQuasicoherent F ∧ SheafOfModules.IsFiniteType F) :
    EP.smoothedWeightFactor F hF =
      letI : (SheafOfModules.evaluation V.left.ringCatSheaf (op ⊤)).Additive :=
        inferInstanceAs (SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ (op ⊤)).Additive
      GradedObject.eulerChar (ComplexShape.up ℕ) fun n =>
        (ModuleCat.restrictScalars (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ V.hom.appTop).hom :
          ℂ →+* V.left.ringCatSheaf.obj.obj (op ⊤))).obj
          (((SheafOfModules.evaluation V.left.ringCatSheaf (op ⊤)).rightDerived n).obj F) :=
  EP.map_mk F hF

/-- `ũ_A` is additive on short exact sequences (it factors through `K(V)`).
Catalogue: nt-def-modified-smoothed-weight-factor-a-for-the-local-trace-formul-sanity-2. -/
theorem smoothedWeightFactor_shortExact {V : Over (Spec (.of ℂ))}
    [EnoughInjectives (SheafOfModules.{0} V.left.ringCatSheaf)] (EP : Scheme.EulerCharHom V)
    (S : ShortComplex V.left.Modules) (hS : S.ShortExact)
    (h₁ : SheafOfModules.IsQuasicoherent S.X₁ ∧ SheafOfModules.IsFiniteType S.X₁)
    (h₂ : SheafOfModules.IsQuasicoherent S.X₂ ∧ SheafOfModules.IsFiniteType S.X₂)
    (h₃ : SheafOfModules.IsQuasicoherent S.X₃ ∧ SheafOfModules.IsFiniteType S.X₃) :
    EP.smoothedWeightFactor S.X₂ h₂ = EP.smoothedWeightFactor S.X₁ h₁ +
      EP.smoothedWeightFactor S.X₃ h₃ := by
  simp only [Scheme.EulerCharHom.smoothedWeightFactor, coherentKGroup_mk_shortExact S hS h₁ h₂ h₃,
    map_add]

end KTheory

section LineBundles

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} {L : Set ι}
  [Module.Free ℤ (P.leviCorootKernel L)] [Module.Finite ℤ (P.leviCorootKernel L)]
  (F : P.LeviWeylFan L) [HasColimit (F.chartDiagram ℂ)]
  [∀ Y : Over (Spec (CommRingCat.of ℂ)), PreservesColimit (F.chartDiagramOver ℂ) (tensorLeft Y)]
  (E : EquivariantLineBundle (P.leviCenter L).X F.toricVariety)

/-- In the model `G = M = Λ_M`, `U = K = 1` (so `H_P(g) = H_{P̄}(g) = g`), `M_g` has fixed-point
character `+g` at every `P ∈ P(M)`.
Catalogue: nt-def-the-line-bundles-m-g-and-m-g-on-y-m-sanity-1. -/
theorem isOppositeHeightLineBundle_model_iff
    (g : Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) :
    F.IsOppositeHeightLineBundle E (Gp := Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L)))
      ⊤ ⊥ (fun _ => ⊥) (Subgroup.subtype ⊤) g ↔
      ∀ Ψ : Set ι, (∃ b : P.Base, b.IsParabolicRootSet Ψ) →
        Ψ ∩ (fun i => P.reflectionPerm i i) ⁻¹' Ψ = L → F.HasFixedPointCharacter E Ψ g.toAdd := by
  simp only [RootPairing.LeviWeylFan.IsOppositeHeightLineBundle, harishChandraMap_top_bot]

/-- In the same model, `M'_g` has fixed-point character `-g` at every `P ∈ P(M)`.
Catalogue: nt-def-the-line-bundles-m-g-and-m-g-on-y-m-sanity-2. -/
theorem isNegHeightLineBundle_model_iff
    (g : Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L))) :
    F.IsNegHeightLineBundle E (Gp := Multiplicative (N ⧸ Submodule.span ℤ (P.coroot '' L)))
      ⊤ ⊥ (fun _ => ⊥) (Subgroup.subtype ⊤) g ↔
      ∀ Ψ : Set ι, (∃ b : P.Base, b.IsParabolicRootSet Ψ) →
        Ψ ∩ (fun i => P.reflectionPerm i i) ⁻¹' Ψ = L →
          F.HasFixedPointCharacter E Ψ (-g.toAdd) := by
  simp only [RootPairing.LeviWeylFan.IsNegHeightLineBundle, harishChandraMap_top_bot]

/-- Degenerate: for `H_M = 1` both `M_g` and `M'_g` are the bundle with all characters `0`.
Catalogue: nt-def-the-line-bundles-m-g-and-m-g-on-y-m-sanity-3. -/
theorem isOppositeHeightLineBundle_one_iff {Gp : Type*} [Group Gp] (Mₗ K : Subgroup Gp)
    (U : Set ι → Subgroup Gp) (g : Gp) :
    F.IsOppositeHeightLineBundle E Mₗ K U 1 g ↔ F.IsNegHeightLineBundle E Mₗ K U 1 g := by
  simp only [RootPairing.LeviWeylFan.IsOppositeHeightLineBundle,
    RootPairing.LeviWeylFan.IsNegHeightLineBundle, harishChandraMap_one', neg_zero]

end LineBundles

section WeightedOrbitalIntegral

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {F : Type*} [NormedField F] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra F 𝔤] [Module.Finite F 𝔤]
  [MulAction G 𝔤] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {A : Subgroup G} (μ : QuotientHaarData G A)

/-- For a constant weight `v ≡ c`, `J_X(f) = (|D(X)|^{1/2} O_X(f)) • c`: the normalisation
`|D(X)|^{1/2}` and the orbital integral `O_X`.
Catalogue: nt-def-weighted-orbital-integral-2-sanity-1. -/
theorem cohomologicalWeightedOrbitalIntegral_const (c : H) (X : 𝔤) (f : 𝔤 → ℂ) :
    μ.cohomologicalWeightedOrbitalIntegral F (fun _ => c) X f =
      ((√‖LieAlgebra.weylDiscriminant F X‖ : ℂ) * μ.orbitalIntegral X f) • c := by
  rw [QuotientHaarData.cohomologicalWeightedOrbitalIntegral, integral_smul_const,
    QuotientHaarData.orbitalIntegral, smul_smul]

omit [CompleteSpace H] in
/-- Independence of the coset representatives: when `g ↦ f(g⁻¹Xg) v(g)` is left `A_M`-invariant,
any section `s` of `G → A_M\G` gives `J_X(f)`.
Catalogue: nt-def-weighted-orbital-integral-2-sanity-2. -/
theorem cohomologicalWeightedOrbitalIntegral_eq_of_section (v : G → H) (X : 𝔤) (f : 𝔤 → ℂ)
    (hinv : ∀ a ∈ A, ∀ g, f ((a * g)⁻¹ • X) • v (a * g) = f (g⁻¹ • X) • v g)
    (s : Quotient (QuotientGroup.rightRel A) → G)
    (hs : ∀ q, Quotient.mk (QuotientGroup.rightRel A) (s q) = q) :
    μ.cohomologicalWeightedOrbitalIntegral F v X f =
      (√‖LieAlgebra.weylDiscriminant F X‖ : ℂ) • ∫ q, f ((s q)⁻¹ • X) • v (s q) ∂μ.quot := by
  rw [QuotientHaarData.cohomologicalWeightedOrbitalIntegral]
  congr 2
  funext q
  have hq : QuotientGroup.rightRel A (s q) q.out := Quotient.exact ((hs q).trans q.out_eq.symm)
  simpa only [inv_mul_cancel_right] using hinv _ (QuotientGroup.rightRel_apply.mp hq) (s q)

end WeightedOrbitalIntegral

section CountModel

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

/-- `S₂` acts trivially on `ℝ`. -/
instance : MulAction P2 ℝ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_real (g : P2) (x : ℝ) : g • x = x := rfl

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

/-- Counting measures on `S₂`, on `A = 1` and on `1 \ S₂`: Weil's formula is the bijection
`q ↦ q.out`. -/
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

/-- On the abelian `ℝ`, `D ≡ 1`. -/
theorem weylDiscriminant_real (x : ℝ) : LieAlgebra.weylDiscriminant ℝ x = 1 := by
  rw [LieAlgebra.weylDiscriminant, charpoly_ad_real, rank_real, Polynomial.coeff_X_one]

end CountModel

section CountValue

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- For `S₂` acting trivially on the abelian `ℝ` (`|D(X)|^{1/2} = 1`), `A = 1`, counting
measures, `X = 2`, `f(Y) = Y + 1` and `v(1) = 1`, `v(s) = 2` (`s` the transposition),
`J_X(f) = f(2) v(1) + f(2) v(s) = 3 + 6 = 9`: the sum over both cosets `1 \ S₂`, each weighted by
`v` at its representative (the non-integrable fallback gives `0`, one coset `3` or `6`).
Catalogue: nt-def-weighted-orbital-integral-2-sanity-3. -/
theorem cohomologicalWeightedOrbitalIntegral_bot :
    haarDataBot.cohomologicalWeightedOrbitalIntegral ℝ
      (fun g : P2 => if g = 1 then (1 : ℂ) else 2) (2 : ℝ) (fun x => (x : ℂ) + 1) = 9 := by
  rw [QuotientHaarData.cohomologicalWeightedOrbitalIntegral, weylDiscriminant_real]
  simp only [haarDataBot, integral_count_fin]
  rw [← quotBotEquiv.symm.sum_comp]
  simp only [quotBotEquiv, Equiv.coe_fn_symm_mk, out_mk_bot, smul_real]
  simp [Finset.sum_ite, Finset.filter_ne', Finset.filter_eq', Fintype.card_perm]
  norm_num

end CountValue

end WeightFactorSanity

