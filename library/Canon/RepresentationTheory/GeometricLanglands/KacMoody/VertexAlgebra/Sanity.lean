import Canon.RepresentationTheory.GeometricLanglands.KacMoody.VertexAlgebra

open TensorProduct LieModule.Cohomology LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace KacMoodyVertexSanity

/-- In `ℚ ⧸ span (0 '' (g ⊗ tᴺℚ[[t]]))` the class of `y` vanishes only for `y = 0`. -/
theorem quot_mk_eq_zero_iff (N : ℕ) (y : ℚ) :
    (Submodule.Quotient.mk y : ℚ ⧸ Submodule.span ℚ
      ((0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) '' loopCongruence ℚ ℚ N)) = 0 ↔ y = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  have hs : (0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) '' (loopCongruence ℚ ℚ N : Set _) ⊆ {0} := by
    rintro _ ⟨u, _, rfl⟩; rfl
  refine ⟨fun h => ?_, fun h => h ▸ zero_mem _⟩
  have h' := Submodule.span_mono hs h
  rwa [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at h'

/-- `ℚ((t)) ⊗ ℚ` is abelian: `[f ⊗ a, h ⊗ b] = fh ⊗ (ab - ba) = 0`. -/
theorem formalLoop_rat_lie_eq_zero (u v : formalLoopAlgebra ℚ ℚ) : ⁅u, v⁆ = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => exact zero_lie (L := formalLoopAlgebra ℚ ℚ) (M := formalLoopAlgebra ℚ ℚ) v
  | tmul f a =>
    induction v using TensorProduct.induction_on with
    | zero => exact lie_zero (L := formalLoopAlgebra ℚ ℚ) (M := formalLoopAlgebra ℚ ℚ) _
    | tmul h b =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, Ring.lie_def, mul_comm a b, sub_self, tmul_zero]
    | add v w hv hw =>
      rw [lie_add (L := formalLoopAlgebra ℚ ℚ) (M := formalLoopAlgebra ℚ ℚ), hv, hw, add_zero]
  | add u w hu hw =>
    rw [add_lie (L := formalLoopAlgebra ℚ ℚ) (M := formalLoopAlgebra ℚ ℚ), hu, hw, add_zero]

/-- The Kac–Moody cocycle of the zero form on `ℚ` vanishes. -/
theorem kacMoodyCocycle_apply_eq_zero (Φ : LinearMap.BilinForm ℚ ℚ) (hΦ : Φ.lieInvariant ℚ)
    (hΦs : Φ.IsSymm) (h0 : Φ = 0) (u v : formalLoopAlgebra ℚ ℚ) :
    (kacMoodyCocycle ℚ ℚ Φ hΦ hΦs : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] formalLoopAlgebra ℚ ℚ →ₗ[ℚ]
      TrivialLieModule ℚ (formalLoopAlgebra ℚ ℚ) ℚ) u v = 0 := by
  subst h0
  change (((LaurentSeries.residuePairing ℚ).tmul 0).compr₂ _) u v = 0
  rw [LinearMap.BilinForm.tmul, tmul_zero, map_zero, LinearMap.compr₂_apply,
    LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- The critical form `-½ Tr(ad · ad)` of the abelian `ℚ` is zero. -/
theorem kacMoodyForm_rat : kacMoodyForm ℚ ℚ = 0 := by
  have : LieModule.IsTrivial ℚ ℚ := ⟨fun x m => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  rw [kacMoodyForm, killingForm, LieModule.traceForm_eq_zero_of_isTrivial, smul_zero]

/-- `ĝ_c` at `g = ℚ` is abelian (bracket and critical cocycle both zero). -/
theorem kacMoodyExtension_rat_lie_eq_zero (x y : KacMoodyExtension ℚ ℚ) : ⁅x, y⁆ = 0 := by
  rw [bracket_ofTwoCocycle, formalLoop_rat_lie_eq_zero, trivial_lie_zero, trivial_lie_zero,
    add_zero, sub_zero]
  erw [kacMoodyCocycle_apply_eq_zero _ _ _ kacMoodyForm_rat]
  rfl

/-- The linear map `ĝ_c → ℚ[X]`, `(u, λ) ↦ λ + Res(u)·X` at `g = ℚ`, `Res` the `t⁻¹`-coefficient. -/
def residueLinear : KacMoodyExtension ℚ ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun x := Polynomial.C (TrivialLieModule.equiv ℚ _ ℚ ((ofProd _).symm x).2) +
    Polynomial.C ((TensorProduct.rid ℚ (LaurentSeries ℚ) ((ofProd _).symm x).1).coeff (-1)) *
      Polynomial.X
  map_add' x y := by
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, HahnSeries.coeff_add]
    ring
  map_smul' r x := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, HahnSeries.coeff_smul,
      smul_eq_mul, Polynomial.C_mul, RingHom.id_apply, Polynomial.smul_eq_C_mul]
    ring

/-- `residueLinear` is a Lie map (both sides abelian). -/
def residueLie : KacMoodyExtension ℚ ℚ →ₗ⁅ℚ⁆ Polynomial ℚ :=
  { residueLinear with
    map_lie' := fun {x y} => by
      change residueLinear ⁅x, y⁆ = _
      rw [kacMoodyExtension_rat_lie_eq_zero, map_zero, Ring.lie_def, mul_comm, sub_self] }

/-- The algebra map `U⁰ = U(ĝ_c)/(1 - 1) → ℚ[X]` induced by `residueLie` (it sends `1` to `1`). -/
def residueAlgHom :
    NormalizedEnvelopingAlgebra ℚ (KacMoodyExtension.one ℚ ℚ) →ₐ[ℚ] Polynomial ℚ :=
  RingQuot.liftAlgHom ℚ ⟨UniversalEnvelopingAlgebra.lift ℚ residueLie, fun a b ⟨ha, hb⟩ => by
    rw [ha, hb, UniversalEnvelopingAlgebra.lift_ι_apply, map_one]
    change residueLinear (ofProd _ (0, (TrivialLieModule.equiv ℚ _ ℚ).symm 1)) = 1
    simp only [residueLinear, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply, map_zero, HahnSeries.coeff_zero, zero_mul,
      add_zero, Polynomial.C_1]⟩

/-- `g ⊗ k[[t]]` has no `t⁻¹`-coefficient. -/
theorem residue_eq_zero_of_mem (u : formalLoopAlgebra ℚ ℚ) (hu : u ∈ loopCongruence ℚ ℚ 0) :
    (TensorProduct.rid ℚ (LaurentSeries ℚ) u).coeff (-1) = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, a, hf, rfl⟩ := hu
    rw [TensorProduct.rid_tmul, HahnSeries.coeff_smul, hf (-1) (by norm_num), smul_zero]
  | zero => rw [map_zero, HahnSeries.coeff_zero]
  | add u w _ _ hu hw => rw [map_add, HahnSeries.coeff_add, hu, hw, add_zero]
  | smul r u _ hu => rw [map_smul, HahnSeries.coeff_smul, hu, smul_zero]

/-- `U` of the abelian Lie algebra `ℚ` is commutative on generators: `ι x ι y = ι y ι x`. -/
theorem universalEnveloping_abelian_comm (x y : ℚ) :
    UniversalEnvelopingAlgebra.ι ℚ x * UniversalEnvelopingAlgebra.ι ℚ y =
      UniversalEnvelopingAlgebra.ι ℚ y * UniversalEnvelopingAlgebra.ι ℚ x := by
  have h := (UniversalEnvelopingAlgebra.ι ℚ (L := ℚ)).map_lie x y
  rw [Ring.lie_def, Ring.lie_def, mul_comm x y, sub_self, map_zero] at h
  exact sub_eq_zero.mp h.symm

section Extended

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]
  (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g) (hΦs : Φ.IsSymm) (h : LieSubalgebra k g)

/-- `L₀ = (0, 1)` lies in the Cartan subalgebra. -/
theorem scaling_mem_cartan :
    (⟨0, 1⟩ : ExtendedKacMoody k Φ hΦ hΦs) ∈ ExtendedKacMoody.cartan k Φ hΦ hΦs h :=
  zero_mem (Submodule.map (TensorProduct.mk k (LaurentSeries k) g 1) h.toSubmodule)

/-- `h ⊗ 1` lies in the Cartan subalgebra. -/
theorem const_mem_cartan (y : g) (hy : y ∈ h) :
    (⟨ofProd _ (TensorProduct.mk k (LaurentSeries k) g 1 y, 0), 0⟩ : ExtendedKacMoody k Φ hΦ hΦs) ∈
      ExtendedKacMoody.cartan k Φ hΦ hΦs h :=
  (⟨y, hy, rfl⟩ : TensorProduct.mk k (LaurentSeries k) g 1 y ∈
    Submodule.map (TensorProduct.mk k (LaurentSeries k) g 1) h.toSubmodule)

/-- `δ(L₀) = 1`. -/
theorem delta_scaling :
    ExtendedKacMoody.delta k Φ hΦ hΦs h ⟨⟨0, 1⟩, scaling_mem_cartan Φ hΦ hΦs h⟩ = 1 := rfl

/-- `δ` vanishes on `h ⊗ 1`: `δ = (0, 1)` has `h`-component `0`. -/
theorem delta_const (y : g) (hy : y ∈ h) :
    ExtendedKacMoody.delta k Φ hΦ hΦs h ⟨_, const_mem_cartan Φ hΦ hΦs h y hy⟩ = 0 := rfl

/-- Degenerate `h = ⊥`: the Cartan subalgebra is `k1 ⊕ kL₀`, the elements with zero loop part. -/
theorem mem_cartan_bot_iff (x : ExtendedKacMoody k Φ hΦ hΦs) :
    x ∈ ExtendedKacMoody.cartan k Φ hΦ hΦs ⊥ ↔ ((ofProd _).symm (SemiDirectSum.left x)).1 = 0 := by
  change _ ∈ Submodule.map _ (⊥ : LieSubalgebra k g).toSubmodule ↔ _
  rw [LieSubalgebra.bot_toSubmodule, Submodule.map_bot, Submodule.mem_bot]

end Extended

/-- For `g = ℚ`, `h = ⊤`: the non-constant loop `(t ⊗ 1, 0)` is not in the Cartan subalgebra. -/
theorem t_not_mem_cartan (Φ : LinearMap.BilinForm ℚ ℚ) (hΦ : Φ.lieInvariant ℚ) (hΦs : Φ.IsSymm) :
    (⟨ofProd _ ((HahnSeries.single 1 1 : LaurentSeries ℚ) ⊗ₜ[ℚ] (1 : ℚ), 0), 0⟩ :
      ExtendedKacMoody ℚ Φ hΦ hΦs) ∉ ExtendedKacMoody.cartan ℚ Φ hΦ hΦs ⊤ := by
  rintro ⟨y, -, hy⟩
  have hy' : (1 : LaurentSeries ℚ) ⊗ₜ[ℚ] y = HahnSeries.single 1 1 ⊗ₜ[ℚ] (1 : ℚ) := hy
  have h := congrArg (fun v => (TensorProduct.rid ℚ (LaurentSeries ℚ) v).coeff 1) hy'
  simp only [TensorProduct.rid_tmul, HahnSeries.coeff_smul, HahnSeries.coeff_single_same,
    one_smul] at h
  rw [← HahnSeries.single_zero_one, HahnSeries.coeff_single_of_ne one_ne_zero, smul_zero] at h
  exact zero_ne_one h

section Level

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]
  (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- `1` is Center's `FormalAffineKacMoody.one` (agreement of the abbreviation). -/
theorem kacMoodyCentral_eq_one :
    kacMoodyCentral k κ hκ hκs = FormalAffineKacMoody.one k g κ hκ hκs :=
  rfl

/-- `U_κ(ĝ)` is Center's `FormalAffineKacMoody.Enveloping` (agreement of the abbreviation). -/
theorem kacMoodyEnvelopingAlgebra_eq :
    KacMoodyEnvelopingAlgebra k κ hκ hκs = FormalAffineKacMoody.Enveloping k g κ hκ hκs := rfl

/-- At `1`, `loop` is Center's `FormalAffineKacMoody.loop`. -/
theorem loop_eq_formalAffineKacMoody_loop (u : formalLoopAlgebra k g) :
    NormalizedEnvelopingAlgebra.loop k (kacMoodyCentral k κ hκ hκs) u =
      FormalAffineKacMoody.loop k g κ hκ hκs u := rfl

/-- In `ĝ_κ`, `[a ⊗ t, b ⊗ t⁻¹] = [a, b] ⊗ 1 + κ(a, b)·1`: the cocycle `Res(h df) κ(a, b)` at
`f = t`, `h = t⁻¹` is `κ(a, b)`, a multiple of the central element. -/
theorem lie_tmul_t_tmul_tinv (a b : g) :
    ⁅ofProd (kacMoodyCocycle k g κ hκ hκs) (HahnSeries.single 1 1 ⊗ₜ[k] a, 0),
      ofProd (kacMoodyCocycle k g κ hκ hκs) (HahnSeries.single (-1) 1 ⊗ₜ[k] b, 0)⁆ =
      ofProd (kacMoodyCocycle k g κ hκ hκs) (1 ⊗ₜ[k] ⁅a, b⁆, 0) +
        κ a b • (kacMoodyCentral k κ hκ hκs : ofTwoCocycle (kacMoodyCocycle k g κ hκ hκs)) := by
  have hE : LaurentSeries.eulerDerivation k (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
    ext n
    change (n : k) * (HahnSeries.single (1 : ℤ) (1 : k)).coeff n = _
    by_cases hn : n = 1
    · subst hn; rw [HahnSeries.coeff_single_same, Int.cast_one, one_mul]
    · rw [HahnSeries.coeff_single_of_ne hn, mul_zero]
  have hr :
      LaurentSeries.residuePairing k (HahnSeries.single 1 1) (HahnSeries.single (-1) 1) = 1 := by
    change (LaurentSeries.eulerDerivation k (HahnSeries.single 1 1) *
      HahnSeries.single (-1) 1).coeff 0 = 1
    rw [hE, HahnSeries.single_mul_single, one_mul, add_neg_cancel, HahnSeries.coeff_single_same]
  rw [bracket_ofTwoCocycle]
  change ofProd _ (_, _) =
    ofProd _ ((1 ⊗ₜ[k] ⁅a, b⁆, 0) + κ a b • (0, (TrivialLieModule.equiv k _ k).symm 1))
  congr 1
  refine Prod.ext ?_ ?_
  · change (HahnSeries.single 1 1 * HahnSeries.single (-1) 1 : LaurentSeries k) ⊗ₜ[k] ⁅a, b⁆ = _
    rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel, HahnSeries.single_zero_one]
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  · simp only [Equiv.symm_apply_apply, trivial_lie_zero, add_zero, sub_zero, Prod.snd_add,
      Prod.smul_snd, zero_add]
    change (TrivialLieModule.equiv k _ k).symm (κ a b * LaurentSeries.residuePairing k
      (HahnSeries.single 1 1) (HahnSeries.single (-1) 1)) = _
    rw [hr, mul_one]
    conv_lhs => rw [← mul_one (κ a b), ← smul_eq_mul]
    exact map_smul _ _ _

/-- In `U_κ(ĝ)` the central element `1` is the unit. -/
theorem kacMoodyEnveloping_central_eq_one :
    (NormalizedEnvelopingAlgebra.mk k (kacMoodyCentral k κ hκ hκs) (UniversalEnvelopingAlgebra.ι k
      (kacMoodyCentral k κ hκ hκs : ofTwoCocycle (kacMoodyCocycle k g κ hκ hκs))) :
        KacMoodyEnvelopingAlgebra k κ hκ hκs) = 1 := by
  rw [← map_one (NormalizedEnvelopingAlgebra.mk k (kacMoodyCentral k κ hκ hκs))]
  exact RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩

/-- `loop u` is the class of `ι(u, 0)`. -/
theorem loop_apply (u : formalLoopAlgebra k g) :
    NormalizedEnvelopingAlgebra.loop k (kacMoodyCentral k κ hκ hκs) u =
      NormalizedEnvelopingAlgebra.mk k (kacMoodyCentral k κ hκ hκs)
        (UniversalEnvelopingAlgebra.ι k (ofProd (kacMoodyCocycle k g κ hκ hκs) (u, 0))) := rfl

/-- In `Ũ_κ(ĝ)`, `J^a ⊗ f` with `f ∈ tᴺk[[t]]` vanishes modulo `U_κ(ĝ)·(g ⊗ tᴺk[[t]])`. -/
theorem completedKacMoody_of_loop_eq_zero (N : ℕ) (u : formalLoopAlgebra k g)
    (hu : u ∈ loopCongruence k g N) :
    (loopCompletion.of k (NormalizedEnvelopingAlgebra.loop k (kacMoodyCentral k κ hκ hκs))
      (NormalizedEnvelopingAlgebra.loop k (kacMoodyCentral k κ hκ hκs) u) :
        CompletedKacMoodyEnveloping k κ hκ hκs).1 N = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨u, hu, rfl⟩)

variable (g) [FiniteDimensional k g]

/-- In `U'`, `u ∈ g ⊗ 𝔪ᴺ` vanishes modulo `I_N`. -/
theorem twistedCompleted_of_loop_eq_zero (N : ℕ) (u : formalLoopAlgebra k g)
    (hu : u ∈ loopCongruence k g N) :
    (loopCompletion.of k (NormalizedEnvelopingAlgebra.loop k (KacMoodyExtension.one k g))
      (NormalizedEnvelopingAlgebra.loop k (KacMoodyExtension.one k g) u) :
        TwistedCompletedEnveloping k g).1 N = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨u, hu, rfl⟩)

/-- The image of `u ∈ g ⊗ K` lies in `U'_1`. -/
theorem loop_mem_twistedFiltration_one (u : formalLoopAlgebra k g) :
    (loopCompletion.of k (NormalizedEnvelopingAlgebra.loop k (KacMoodyExtension.one k g))
      (NormalizedEnvelopingAlgebra.loop k (KacMoodyExtension.one k g) u) :
        TwistedCompletedEnveloping k g) ∈ twistedEnvelopingFiltration k g 1 := by
  refine Submodule.mem_iInf _ |>.mpr fun n => ⟨_, ?_, rfl⟩
  rw [pow_one]; exact Submodule.mem_sup_right ⟨ofProd _ (u, 0), rfl⟩

/-- The filtration increases: `U'_i ⊆ U'_{i+1}` (as `1 ∈ k + ĝ_c`). -/
theorem twistedFiltration_mono (i : ℕ) :
    twistedEnvelopingFiltration k g i ≤ twistedEnvelopingFiltration k g (i + 1) :=
  iInf_mono fun _ => Submodule.comap_mono (Submodule.map_mono (by
    rw [pow_succ]
    exact (mul_one _).symm.le.trans (mul_le_mul' le_rfl le_sup_left)))

/-- `1 ∈ U'_0`: the unit lies in the closure of `U⁰_0 = k`. -/
theorem one_mem_twistedFiltration_zero :
    (loopCompletion.of k (NormalizedEnvelopingAlgebra.loop k (KacMoodyExtension.one k g)) 1 :
      TwistedCompletedEnveloping k g) ∈ twistedEnvelopingFiltration k g 0 :=
  Submodule.mem_iInf _ |>.mpr fun _ => ⟨1, by rw [pow_zero]; exact Submodule.one_le.mp le_rfl, rfl⟩

/-- `Ũ_κ(ĝ)` and `U'` are rings (the products exist). -/
theorem nonempty_ring_completed (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g)
    (hκs : κ.IsSymm) :
    Nonempty (Ring (CompletedKacMoodyEnveloping k κ hκ hκs)) ∧
      Nonempty (Algebra k (TwistedCompletedEnveloping k g)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

end Level

/-- Degenerate `U_κ(ĝ)`: for `g = ℚ` abelian and `κ = 0`, `ĝ_κ` is abelian and the generators
`mk(ι x)` of `U_κ(ĝ)` commute. -/
theorem kacMoodyEnveloping_abelian_comm (x y : ofTwoCocycle (kacMoodyCocycle ℚ ℚ
      (0 : LinearMap.BilinForm ℚ ℚ) (fun _ _ _ => by simp) LinearMap.BilinForm.isSymm_zero)) :
    (NormalizedEnvelopingAlgebra.mk ℚ _ (UniversalEnvelopingAlgebra.ι ℚ x) *
        NormalizedEnvelopingAlgebra.mk ℚ _ (UniversalEnvelopingAlgebra.ι ℚ y) :
        KacMoodyEnvelopingAlgebra ℚ (0 : LinearMap.BilinForm ℚ ℚ) (fun _ _ _ => by simp)
          LinearMap.BilinForm.isSymm_zero) =
      NormalizedEnvelopingAlgebra.mk ℚ _ (UniversalEnvelopingAlgebra.ι ℚ y) *
        NormalizedEnvelopingAlgebra.mk ℚ _ (UniversalEnvelopingAlgebra.ι ℚ x) := by
  have hxy : ⁅x, y⁆ = 0 := by
    rw [bracket_ofTwoCocycle, formalLoop_rat_lie_eq_zero, trivial_lie_zero, trivial_lie_zero,
      add_zero, sub_zero]
    erw [kacMoodyCocycle_apply_eq_zero _ _ _ rfl]
    rfl
  have h := (UniversalEnvelopingAlgebra.ι ℚ (L := ofTwoCocycle (kacMoodyCocycle ℚ ℚ
    (0 : LinearMap.BilinForm ℚ ℚ) (fun _ _ _ => by simp) LinearMap.BilinForm.isSymm_zero))).map_lie
    x y
  rw [hxy, map_zero, Ring.lie_def] at h
  rw [← map_mul (NormalizedEnvelopingAlgebra.mk ℚ _),
    ← map_mul (NormalizedEnvelopingAlgebra.mk ℚ _), sub_eq_zero.mp h.symm]

/-- At `g = ℚ`, `residueAlgHom` sends `loop u` to `Res(u)·X`. -/
theorem residueAlgHom_loop (u : formalLoopAlgebra ℚ ℚ) :
    residueAlgHom (NormalizedEnvelopingAlgebra.loop ℚ (KacMoodyExtension.one ℚ ℚ) u) =
      Polynomial.C ((TensorProduct.rid ℚ (LaurentSeries ℚ) u).coeff (-1)) * Polynomial.X := by
  change RingQuot.liftAlgHom ℚ _ (RingQuot.mkAlgHom ℚ _ (UniversalEnvelopingAlgebra.ι ℚ _)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  change UniversalEnvelopingAlgebra.lift ℚ residueLie (UniversalEnvelopingAlgebra.ι ℚ _) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  change residueLinear (ofProd _ (u, 0)) = _
  simp only [residueLinear, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, map_zero,
    zero_add]

/-- Exclusion for `U'_0`: at `g = ℚ`, `t⁻¹ ⊗ 1` is not in the closure of `U⁰_0 = k`. The algebra
map `U⁰ → ℚ[X]`, `(u, λ) ↦ λ + Res(u)·X`, kills `U⁰·(g ⊗ k[[t]])` and sends `t⁻¹ ⊗ 1 - r` to
`X - r ≠ 0`. -/
theorem loop_tinv_not_mem_twistedFiltration_zero :
    (loopCompletion.of ℚ (NormalizedEnvelopingAlgebra.loop ℚ (KacMoodyExtension.one ℚ ℚ))
      (NormalizedEnvelopingAlgebra.loop ℚ (KacMoodyExtension.one ℚ ℚ)
        ((HahnSeries.single (-1) 1 : LaurentSeries ℚ) ⊗ₜ[ℚ] (1 : ℚ))) :
        TwistedCompletedEnveloping ℚ ℚ) ∉ twistedEnvelopingFiltration ℚ ℚ 0 := by
  intro h
  obtain ⟨u, hu, hx⟩ := (Submodule.mem_iInf _).mp h 0
  rw [pow_zero, SetLike.mem_coe, Submodule.mem_one] at hu
  obtain ⟨r, rfl⟩ := hu
  have hmem := (Submodule.Quotient.eq _).mp hx
  have hker : loopIdeal ℚ (NormalizedEnvelopingAlgebra.loop ℚ (KacMoodyExtension.one ℚ ℚ)) 0 ≤
      RingHom.ker residueAlgHom := Submodule.span_le.mpr fun _ ⟨v, hv, e⟩ => by
    rw [← e, SetLike.mem_coe, RingHom.mem_ker, residueAlgHom_loop, residue_eq_zero_of_mem v hv,
      Polynomial.C_0, zero_mul]
  have h0 := hker hmem
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, residueAlgHom_loop, TensorProduct.rid_tmul,
    one_smul, HahnSeries.coeff_single_same] at h0
  have h1 := congrArg (Polynomial.coeff · 1) h0
  simp only [Polynomial.coeff_sub, Polynomial.algebraMap_apply, Polynomial.coeff_C,
    one_ne_zero, if_false, Polynomial.C_1, one_mul, Polynomial.coeff_X_one, zero_sub,
    Polynomial.coeff_zero, neg_eq_zero] at h1

/-- Exclusion for `Ũ_κ(ĝ)`: at `g = ℚ`, `κ = -½ Killing = 0`, the `0`-th component of the image of
`t⁻¹ ⊗ 1` is not the class of a scalar `r` (so, at `r = 0`, it is non-zero and `Ũ_κ(ĝ) ≠ 0`). The
algebra map `U_κ(ĝ) → ℚ[X]`, `(u, λ) ↦ λ + Res(u)·X`, kills `U_κ(ĝ)·(g ⊗ k[[t]])` and sends
`t⁻¹ ⊗ 1 - r` to `X - r ≠ 0`. -/
theorem completedKacMoody_of_loop_tinv_ne_scalar (hκ : (kacMoodyForm ℚ ℚ).lieInvariant ℚ)
    (hκs : (kacMoodyForm ℚ ℚ).IsSymm) (r : ℚ) :
    (loopCompletion.of ℚ (NormalizedEnvelopingAlgebra.loop ℚ
        (kacMoodyCentral ℚ (kacMoodyForm ℚ ℚ) hκ hκs))
      (NormalizedEnvelopingAlgebra.loop ℚ (kacMoodyCentral ℚ (kacMoodyForm ℚ ℚ) hκ hκs)
        ((HahnSeries.single (-1) 1 : LaurentSeries ℚ) ⊗ₜ[ℚ] (1 : ℚ))) :
        CompletedKacMoodyEnveloping ℚ (kacMoodyForm ℚ ℚ) hκ hκs).1 0 ≠
      Submodule.Quotient.mk
        (algebraMap ℚ (KacMoodyEnvelopingAlgebra ℚ (kacMoodyForm ℚ ℚ) hκ hκs) r) := by
  intro hx
  have hmem := (Submodule.Quotient.eq _).mp hx
  have hker : loopIdeal ℚ (NormalizedEnvelopingAlgebra.loop ℚ (KacMoodyExtension.one ℚ ℚ)) 0 ≤
      RingHom.ker residueAlgHom := Submodule.span_le.mpr fun _ ⟨v, hv, e⟩ => by
    rw [← e, SetLike.mem_coe, RingHom.mem_ker, residueAlgHom_loop, residue_eq_zero_of_mem v hv,
      Polynomial.C_0, zero_mul]
  have h0 : residueAlgHom (NormalizedEnvelopingAlgebra.loop ℚ (KacMoodyExtension.one ℚ ℚ)
      ((HahnSeries.single (-1) 1 : LaurentSeries ℚ) ⊗ₜ[ℚ] (1 : ℚ)) - algebraMap ℚ _ r) = 0 :=
    hker hmem
  rw [map_sub, AlgHom.commutes, residueAlgHom_loop, TensorProduct.rid_tmul,
    one_smul, HahnSeries.coeff_single_same] at h0
  have h1 := congrArg (Polynomial.coeff · 1) h0
  simp only [Polynomial.coeff_sub, Polynomial.algebraMap_apply, Polynomial.coeff_C,
    one_ne_zero, if_false, Polynomial.C_1, one_mul, Polynomial.coeff_X_one, sub_zero,
    Polynomial.coeff_zero] at h1

/-- The family `(n mod 0)_n` is not compatible, so not in the limit. -/
theorem natCast_family_not_mem_loopCompletion :
    (fun n : ℕ => (Submodule.Quotient.mk (n : ℚ) : ℚ ⧸ Submodule.span ℚ
      ((0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) '' loopCongruence ℚ ℚ n))) ∉
        loopCompletion ℚ (0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) := by
  intro hx
  have h : (Submodule.Quotient.mk ((1 : ℕ) : ℚ) : ℚ ⧸ Submodule.span ℚ
      ((0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) '' loopCongruence ℚ ℚ 0)) =
        Submodule.Quotient.mk ((0 : ℕ) : ℚ) := hx 0 1 zero_le_one
  rw [Nat.cast_zero, Submodule.Quotient.mk_zero, quot_mk_eq_zero_iff, Nat.cast_one] at h
  exact one_ne_zero h

/-- The image of `1` in the limit is non-zero. -/
theorem of_one_ne_zero : (loopCompletion.of ℚ (0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) 1).1 0 ≠ 0 :=
  fun h => one_ne_zero ((quot_mk_eq_zero_iff 0 1).mp h)

section Product

variable {A : Type*} [Ring A] {J : ℕ → Submodule A A} {hJ : Antitone J} [IsRightContinuousChain J]

/-- The `n`-th component of `x · y` is `x_m · b` for ANY lift `b` of `y_n`, any `m` with
`J_m·b ⊆ J_n` and any lift `c` of `x_m`: the choices in `mulAux` do not matter. -/
theorem leftIdealCompletion_mul_apply (x y : leftIdealCompletion J hJ) {n : ℕ} {b : A}
    (hb : Submodule.Quotient.mk b = y.1 n) {m : ℕ} (hm : ∀ j ∈ J m, j * b ∈ J n) {c : A}
    (hc : Submodule.Quotient.mk c = x.1 m) : (x * y).1 n = Submodule.Quotient.mk (c * b) := by
  change leftIdealCompletion.mulAux x y n = _
  set b' := (Submodule.Quotient.mk_surjective _ (y.1 n)).choose with hb'
  have eb' : Submodule.Quotient.mk b' = y.1 n :=
    (Submodule.Quotient.mk_surjective _ (y.1 n)).choose_spec
  obtain ⟨m', hm'⟩ := (IsRightContinuousChain.exists_mul_mem (J := J) b' n).choose_spec |> fun h =>
    (⟨_, h⟩ : ∃ m', ∀ j ∈ J m', j * b' ∈ J n)
  change Submodule.Quotient.mk ((Submodule.Quotient.mk_surjective _ (x.1 _)).choose * b') = _
  set c' := (Submodule.Quotient.mk_surjective _ (x.1
    (IsRightContinuousChain.exists_mul_mem (J := J) b' n).choose)).choose
  have ec' : Submodule.Quotient.mk c' = x.1 _ := (Submodule.Quotient.mk_surjective _ _).choose_spec
  have hm'' := (IsRightContinuousChain.exists_mul_mem (J := J) b' n).choose_spec
  set M := max m (IsRightContinuousChain.exists_mul_mem (J := J) b' n).choose
  obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (x.1 M)
  have low {l : ℕ} (hl : l ≤ M) : Submodule.Quotient.mk d = x.1 l := by
    rw [← x.2 l M hl, ← hd]; rfl
  have e₁ := (Submodule.Quotient.eq _).1 (ec'.trans (low (le_max_right _ _)).symm)
  have e₂ := (Submodule.Quotient.eq _).1 ((low (le_max_left _ _)).trans hc.symm)
  have e₃ := (Submodule.Quotient.eq _).1 (eb'.trans hb.symm)
  rw [Submodule.Quotient.eq, show c' * b' - c * b = (c' - d) * b' + d • (b' - b) + (d - c) * b
    by simp only [smul_eq_mul, sub_mul, mul_sub]; abel]
  exact add_mem (add_mem (hm'' _ e₁) (Submodule.smul_mem _ _ e₃)) (hm _ e₂)

end Product

/-- `loopCompletion.of` is multiplicative: `of (a b) = of a · of b`. -/
theorem loopCompletion_of_mul {k : Type*} [Field k] {g : Type*} [LieRing g] [LieAlgebra k g]
    {A : Type*} [Ring A] [Algebra k A] (φ : formalLoopAlgebra k g →ₗ[k] A)
    [IsRightContinuousChain (loopIdeal k φ)] (a b : A) :
    loopCompletion.of k φ (a * b) = loopCompletion.of k φ a * loopCompletion.of k φ b := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨m, hm⟩ := IsRightContinuousChain.exists_mul_mem (J := loopIdeal k φ) b n
  exact (leftIdealCompletion_mul_apply _ _ (b := b) rfl hm (c := a) rfl).symm

/-- In `lim_n ℚ/0`, `of 2 · of 3 = of 6`. -/
theorem of_two_mul_of_three :
    loopCompletion.of ℚ (0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) 2 *
      loopCompletion.of ℚ (0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) 3 =
        loopCompletion.of ℚ (0 : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] ℚ) 6 := by
  rw [← loopCompletion_of_mul]; norm_num

/-- `U_κ(ĝ)` at `g = ℚ`, `κ = 0` is right continuous along `U_κ(ĝ)·(g ⊗ tⁿℚ[[t]])`. -/
theorem isRightContinuousChain_loop_rat :
    IsRightContinuousChain (loopIdeal ℚ (NormalizedEnvelopingAlgebra.loop ℚ
      (kacMoodyCentral ℚ (0 : LinearMap.BilinForm ℚ ℚ) (fun _ _ _ => by simp)
        LinearMap.BilinForm.isSymm_zero))) :=
  NormalizedEnvelopingAlgebra.instIsRightContinuousChainLoop ℚ _ _ _ _

/-- Model: `U⁰ = U(ĝ_c)/(1 - 1)` at `g = gl₂` (critical level, `ĝ_c` non-abelian, `U⁰`
non-commutative) is right continuous along `U⁰·(g ⊗ tⁿℚ[[t]])`. -/
theorem isRightContinuousChain_loop_gl2 :
    IsRightContinuousChain (loopIdeal ℚ (NormalizedEnvelopingAlgebra.loop ℚ
      (KacMoodyExtension.one ℚ (Module.End ℚ (Fin 2 → ℚ))))) :=
  inferInstance

/-- The identity matrix has one non-zero diagonal: `1 ∈ gl̂_∞` (it is not in the naive `gl_∞`). -/
theorem one_mem_glInfinityHat : (1 : Module.End ℚ (ℤ →₀ ℚ)) ∈ glInfinityHat ℚ :=
  ⟨0, fun i j h => Finsupp.single_eq_of_ne (by rintro rfl; simp at h)⟩

/-- `e_j ↦ e_{2j}` has infinitely many non-zero diagonals: it is not in `gl̂_∞`. -/
theorem double_not_mem_glInfinityHat :
    Finsupp.lmapDomain ℚ ℚ (fun j : ℤ => 2 * j) ∉ glInfinityHat ℚ := by
  rintro ⟨N, hN⟩
  have h := hN (2 * ((N : ℤ) + 1)) ((N : ℤ) + 1) (by
    rw [show 2 * ((N : ℤ) + 1) - ((N : ℤ) + 1) = (N : ℤ) + 1 by ring, abs_of_pos (by positivity)]
    omega)
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_eq_same] at h
  exact one_ne_zero h

/-- `gl_∞ ⊆ gl̂_∞`: finitely many non-zero entries lie on finitely many diagonals. -/
theorem glInfinityFinitary_le_glInfinityHat : glInfinityFinitary ℚ ≤ glInfinityHat ℚ := by
  intro A hA
  refine ⟨hA.toFinset.sup fun p => (|p.1 - p.2|).toNat, fun i j h => ?_⟩
  by_contra hne
  have hmem : (i, j) ∈ hA.toFinset := hA.mem_toFinset.mpr hne
  have hle := Finset.le_sup (f := fun p : ℤ × ℤ => (|p.1 - p.2|).toNat) hmem
  have : (|i - j|).toNat ≤ hA.toFinset.sup fun p => (|p.1 - p.2|).toNat := hle
  omega

/-- `1 ∉ gl_∞`: the identity has infinitely many non-zero entries (while `1 ∈ gl̂_∞`). -/
theorem one_not_mem_glInfinityFinitary : (1 : Module.End ℚ (ℤ →₀ ℚ)) ∉ glInfinityFinitary ℚ := by
  intro h
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℤ => (j, j))
    (fun a b e => (Prod.ext_iff.mp e).1) (fun j => ?_) h
  change (1 : Module.End ℚ (ℤ →₀ ℚ)) (Finsupp.single j 1) j ≠ 0
  rw [Module.End.one_apply, Finsupp.single_eq_same]; exact one_ne_zero

/-- `J̄^1_{-2}(χ t) = χ(1) = 1` for `g = ℚ`, `χ = id`. -/
theorem coordinateFunction_test :
    coordinateFunction ℚ (1 : ℚ) 1 (HahnSeries.single 1 (LinearMap.id : Module.Dual ℚ ℚ)) = 1 := by
  change (HahnSeries.single (1 : ℕ) (LinearMap.id : Module.Dual ℚ ℚ)).coeff 1 1 = 1
  rw [HahnSeries.coeff_single_same, LinearMap.id_apply]

/-- `J̄^1_{-1}(χ t) = Res χ(1) dt = 0`. -/
theorem coordinateFunction_zero_test :
    coordinateFunction ℚ (1 : ℚ) 0 (HahnSeries.single 1 (LinearMap.id : Module.Dual ℚ ℚ)) = 0 := by
  change (HahnSeries.single (1 : ℕ) (LinearMap.id : Module.Dual ℚ ℚ)).coeff 0 1 = 0
  rw [HahnSeries.coeff_single_of_ne zero_ne_one, LinearMap.zero_apply]

/-- `J̄^a(z) = Σ_{m ≥ 0} J̄^a_{-m-1} z^m` is Mathlib's `PowerSeries.mk` of the coordinates. -/
theorem coordinateCurrent_eq_mk (a : ℚ) :
    coordinateCurrent ℚ a = PowerSeries.mk fun m => ⇑(coordinateFunction ℚ a m) := rfl

/-- The `z¹` coefficient of `J̄^1(z)` at `χ t` is `J̄^1_{-2}(χ t) = 1`. -/
theorem coordinateCurrent_coeff_one :
    PowerSeries.coeff (R := HahnSeries ℕ (Module.Dual ℚ ℚ) → ℚ) 1 (coordinateCurrent ℚ (1 : ℚ))
      (HahnSeries.single 1 (LinearMap.id : Module.Dual ℚ ℚ)) = 1 := by
  rw [coordinateCurrent, PowerSeries.coeff_mk]; exact coordinateFunction_test

/-- Degenerate `J̄^0(z) = 0`: every coordinate `φ ↦ φ_m(0)` vanishes. -/
theorem coordinateCurrent_zero : coordinateCurrent ℚ (0 : ℚ) = 0 := by
  ext m φ
  rw [coordinateCurrent, PowerSeries.coeff_mk, map_zero]
  exact map_zero (φ.coeff m)

end KacMoodyVertexSanity
