import Canon.RepresentationTheory.GeometricLanglands.KacMoody.LevelModule

noncomputable section

open LieModule.Cohomology TensorProduct UniversalEnvelopingAlgebra LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.ofTwoCocycle

/-- Induction on `U(L)` over `algebraMap`, `ι`, `*` and `+`. -/
@[elab_as_elim]
theorem uea_induction {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {C : UniversalEnvelopingAlgebra K L → Prop}
    (alg : ∀ r, C (algebraMap K _ r)) (hι : ∀ x, C (ι K x))
    (mul : ∀ a b, C a → C b → C (a * b)) (add : ∀ a b, C a → C b → C (a + b))
    (u : UniversalEnvelopingAlgebra K L) : C u := by
  let S : Subalgebra K (UniversalEnvelopingAlgebra K L) :=
    { carrier := {a | C a}, mul_mem' := @mul, add_mem' := @add, algebraMap_mem' := alg }
  let g : L →ₗ⁅K⁆ S :=
    { toFun := fun x ↦ ⟨ι K x, hι x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (ι K) x y)
      map_smul' := fun t x ↦ Subtype.ext (map_smul (ι K) t x)
      map_lie' := fun {x y} ↦ by
        apply Subtype.ext
        change ι K ⁅x, y⁆ =
          ((⟨ι K x, hι x⟩ : S) * ⟨ι K y, hι y⟩ - ⟨ι K y, hι y⟩ * ⟨ι K x, hι x⟩ : S).1
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
        rfl }
  have h : S.val.comp (lift K g) = AlgHom.id K _ := by
    ext x; simp [-ι_apply, lift_ι_apply, g]
  have hu : S.val (lift K g u) = u := congrArg (fun F ↦ F u) h
  rw [← hu]; exact (lift K g u).2

section Generic

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  (c : twoCocycle R (loopAlgebra R ℤ g) (TrivialLieModule R (loopAlgebra R ℤ g) R))

set_option hygiene false in
local notation "𝓤" => UniversalEnvelopingAlgebra R (ofTwoCocycle c)

/-- The counit `ε : U(ĝ) → R`, the lift of the zero Lie map. -/
abbrev counit : 𝓤 →ₐ[R] R := lift R 0

/-- An algebra map `φ : U(ĝ) → R` that kills a set kills the left ideal it generates. -/
theorem algHom_eq_zero_of_mem_span (φ : 𝓤 →ₐ[R] R) {S : Set 𝓤} (hS : ∀ u ∈ S, φ u = 0) {u : 𝓤}
    (hu : u ∈ Submodule.span 𝓤 S) : φ u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [smul_eq_mul, hx]

theorem counit_eq_zero_of_mem_span {S : Set 𝓤} (hS : ∀ u ∈ S, counit c u = 0) {u : 𝓤}
    (hu : u ∈ Submodule.span 𝓤 S) : counit c u = 0 :=
  algHom_eq_zero_of_mem_span c (counit c) hS hu

/-- For a Lie module `M` of `ĝ`, made a `U(ĝ)`-module through `lift R (toEnd R ĝ M)`, being of
level `k` is the upstream `LieAlgebra.HasLevel c M k`.
Catalogue: rt-def-representation-affine-kac-moody-algebra-level-k. -/
theorem isOfLevel_iff_hasLevel (M : Type*) [AddCommGroup M] [Module R M]
    [LieRingModule (ofTwoCocycle c) M] [LieModule R (ofTwoCocycle c) M] (k : R) :
    letI : Module 𝓤 M :=
      Module.compHom M (lift R (LieModule.toEnd R (ofTwoCocycle c) M)).toRingHom
    IsOfLevel c M k ↔ HasLevel c M k := by
  refine forall_congr' fun m => ?_
  show (lift R (LieModule.toEnd R (ofTwoCocycle c) M) (ι R (central c))) m =
      (lift R (LieModule.toEnd R (ofTwoCocycle c) M) (algebraMap R 𝓤 k)) m ↔ _
  rw [lift_ι_apply, AlgHom.commutes, LieModule.toEnd_apply_apply, Module.algebraMap_end_apply]

/-- The vacuum vector of `V_k` is killed by `g[t]`: `a_n |0⟩ = 0` for `n ≥ 0`.
Catalogue: rt-def-vacuum-module-3. -/
theorem vacuumModule_mode_smul (k : R) (a : g) (n : ℤ) (hn : 0 ≤ n) :
    ι R (mode c a n) • (Submodule.Quotient.mk 1 : VacuumModule c k) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨a, n, hn, rfl⟩)

/-- `𝟏` acts on the vacuum vector of `V_k` by `k`.
Catalogue: rt-def-vacuum-module-3. -/
theorem vacuumModule_central_smul (k : R) :
    ι R (central c) • (Submodule.Quotient.mk 1 : VacuumModule c k) =
      algebraMap R 𝓤 k • Submodule.Quotient.mk 1 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  exact Submodule.subset_span (Or.inr rfl)

/-- The vacuum module of level `0` is nonzero (it maps onto the trivial module).
Catalogue: rt-def-vacuum-module-3. -/
theorem vacuumModule_zero_ne_zero [Nontrivial R] :
    (Submodule.Quotient.mk 1 : VacuumModule c 0) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have := counit_eq_zero_of_mem_span c (u := 1) ?_ h
  · simp at this
  rintro u (⟨a, n, -, rfl⟩ | hu)
  · simp
  · rw [Set.mem_singleton_iff] at hu; subst hu; simp

/-- The highest weight vector of `M_{μ,k}` is a weight vector of weight `μ` for `𝔥 ⊗ 1`.
Catalogue: rt-def-verma-module-3. -/
theorem vermaModule_cartan_smul (𝔥 𝔫 : LieSubalgebra R g) (μ : 𝔥 →ₗ[R] R) (k : R) (h : 𝔥) :
    ι R (mode c (h : g) 0) • (Submodule.Quotient.mk 1 : VermaModule c 𝔥 𝔫 μ k) =
      algebraMap R 𝓤 (μ h) • Submodule.Quotient.mk 1 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one]
  exact Submodule.subset_span (Or.inl (Or.inr ⟨h, rfl⟩))

/-- The highest weight vector of `M_{μ,k}` is killed by `𝔟_{n+} = g ⊗ tR[t] ⊕ 𝔫₊ ⊗ 1`.
Catalogue: rt-def-verma-module-3. -/
theorem vermaModule_nilradical_smul (𝔥 𝔫 : LieSubalgebra R g) (μ : 𝔥 →ₗ[R] R) (k : R) :
    (∀ e ∈ 𝔫, ι R (mode c e 0) • (Submodule.Quotient.mk 1 : VermaModule c 𝔥 𝔫 μ k) = 0) ∧
      ∀ (a : g) (n : ℤ), 1 ≤ n →
        ι R (mode c a n) • (Submodule.Quotient.mk 1 : VermaModule c 𝔥 𝔫 μ k) = 0 := by
  refine ⟨fun e he => ?_, fun a n hn => ?_⟩ <;>
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  · exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨e, he, rfl⟩)))
  · exact Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨a, n, hn, rfl⟩)))

/-- The Verma module `M_{0,k}` maps onto the vacuum module `V_k`, highest weight vector to vacuum.
Catalogue: rt-def-verma-module-3. -/
theorem vermaModule_zero_surjects_vacuumModule (𝔥 𝔫 : LieSubalgebra R g) (k : R) :
    ∃ f : VermaModule c 𝔥 𝔫 0 k →ₗ[𝓤] VacuumModule c k,
      f (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1 ∧ Function.Surjective f := by
  refine ⟨Submodule.mapQ _ _ LinearMap.id (Submodule.span_le.mpr ?_), rfl, fun y => ?_⟩
  · rintro u (((⟨a, n, hn, rfl⟩ | ⟨e, -, rfl⟩) | ⟨h, rfl⟩) | hu)
    · exact Submodule.subset_span (Or.inl ⟨a, n, by omega, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨e, 0, le_rfl, rfl⟩)
    · simp only [LinearMap.zero_apply, map_zero, sub_zero]
      exact Submodule.subset_span (Or.inl ⟨h, 0, le_rfl, rfl⟩)
    · rw [Set.mem_singleton_iff] at hu; subst hu
      exact Submodule.subset_span (Or.inr rfl)
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk u, rfl⟩

theorem counit_eq_zero_of_vermaModule_mk (𝔥 𝔫 : LieSubalgebra R g) {u : 𝓤}
    (hu : (Submodule.Quotient.mk u : VermaModule c 𝔥 𝔫 0 0) = 0) : counit c u = 0 := by
  rw [Submodule.Quotient.mk_eq_zero] at hu
  refine counit_eq_zero_of_mem_span c ?_ hu
  rintro u (((⟨a, n, -, rfl⟩ | ⟨e, -, rfl⟩) | ⟨h, rfl⟩) | hu)
  · simp
  · simp
  · simp
  · rw [Set.mem_singleton_iff] at hu; subst hu; simp

/-- Over a ring with a nonzero non-unit `r` (e.g. `ℤ`, `r = 2`), the character `(0, 0)` is not
anti-dominant: `M_{0,0}` has the proper nonzero submodule of classes `[u]` with `r ∣ ε(u)`.
Catalogue: rt-def-anti-dominant-character. -/
theorem not_isAntiDominant_of_nonunit (𝔥 𝔫 : LieSubalgebra R g) {r : R} (hr0 : r ≠ 0)
    (hr : ¬ IsUnit r) : ¬ IsAntiDominant c 𝔥 𝔫 0 0 := by
  intro hs
  let J : Submodule 𝓤 𝓤 :=
    { carrier := {u | r ∣ counit c u}
      add_mem' := fun {a b} (ha : r ∣ counit c a) (hb : r ∣ counit c b) =>
        show r ∣ counit c (a + b) by rw [map_add]; exact dvd_add ha hb
      zero_mem' := show r ∣ counit c 0 by simp
      smul_mem' := fun a u (hu : r ∣ counit c u) =>
        show r ∣ counit c (a * u) by rw [map_mul]; exact dvd_mul_of_dvd_right hu _ }
  rcases hs.toIsSimpleOrder.eq_bot_or_eq_top (J.map (Submodule.mkQ _)) with hb | ht
  · have h2 : (Submodule.Quotient.mk (algebraMap R 𝓤 r) : VermaModule c 𝔥 𝔫 0 0) ∈
        J.map (Submodule.mkQ _) :=
      ⟨algebraMap R 𝓤 r, show r ∣ counit c (algebraMap R 𝓤 r) by simp, rfl⟩
    rw [hb, Submodule.mem_bot] at h2
    have := counit_eq_zero_of_vermaModule_mk c 𝔥 𝔫 h2
    exact hr0 (by simpa using this)
  · have h1 : (Submodule.Quotient.mk 1 : VermaModule c 𝔥 𝔫 0 0) ∈ J.map (Submodule.mkQ _) :=
      ht ▸ Submodule.mem_top
    obtain ⟨u, hu, hmk⟩ := h1
    have hu' : r ∣ counit c u := hu
    have := counit_eq_zero_of_vermaModule_mk c 𝔥 𝔫 (u := u - 1)
      (by rw [Submodule.Quotient.mk_sub]; exact sub_eq_zero.mpr hmk)
    rw [map_sub, map_one, sub_eq_zero] at this
    rw [this] at hu'
    exact hr (isUnit_of_dvd_one hu')

/-- `L_0` is nonzero: it maps onto the trivial representation.
Catalogue: rt-def-integrable-highest-weight-representation-affine-kac-moody-al. -/
theorem integrableModule_zero_ne_zero [Nontrivial R] (eθ : g) :
    (Submodule.Quotient.mk 1 : IntegrableModule c eθ 0) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have := counit_eq_zero_of_mem_span c (u := 1) ?_ h
  · simp at this
  rintro u (⟨a, n, -, rfl⟩ | hu | hu)
  · simp
  · subst hu; simp
  · rw [Set.mem_singleton_iff] at hu; subst hu; simp

/-- On `L_m`, `𝟏` acts by `m` and `e_{θ,-1}^{m+1}` kills the highest weight vector.
Catalogue: rt-def-integrable-highest-weight-representation-affine-kac-moody-al. -/
theorem integrableModule_highest_smul (eθ : g) (m : ℕ) :
    ι R (central c) • (Submodule.Quotient.mk 1 : IntegrableModule c eθ m) =
      algebraMap R 𝓤 (m : R) • Submodule.Quotient.mk 1 ∧
    ι R (mode c eθ (-1)) ^ (m + 1) • (Submodule.Quotient.mk 1 : IntegrableModule c eθ m) = 0 := by
  constructor
  · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one]
    exact Submodule.subset_span (Or.inr (Or.inl rfl))
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Or.inr (Or.inr rfl))

variable (V : Type*) [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V]

omit [LieModule R g V] in
/-- In the Weyl module, `a_0 (1 ⊗ v) = 1 ⊗ a v` and `𝟏 (1 ⊗ v) = 1 ⊗ k v`.
Catalogue: rt-def-weyl-module-4. -/
theorem weylModule_smul_one_tmul (k : R) (a : g) (v : V) :
    ι R (mode c a 0) • (Submodule.Quotient.mk (1 ⊗ₜ[R] v) : WeylModule c V k) =
      Submodule.Quotient.mk (1 ⊗ₜ[R] ⁅a, v⁆) ∧
    ι R (central c) • (Submodule.Quotient.mk (1 ⊗ₜ[R] v) : WeylModule c V k) =
      Submodule.Quotient.mk (1 ⊗ₜ[R] (k • v)) := by
  constructor <;>
    rw [← Submodule.Quotient.mk_smul, smul_tmul', smul_eq_mul, mul_one, ← sub_eq_zero,
      ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  · exact Submodule.subset_span (Or.inl (Or.inr ⟨a, v, rfl⟩))
  · exact Submodule.subset_span (Or.inr ⟨v, rfl⟩)

/-- The vacuum module maps to the Weyl module of the trivial representation, vacuum vector to
`1 ⊗ 1` (the relations of `V_k` hold on `1 ⊗ 1`).
Catalogue: rt-def-weyl-module-4. -/
theorem weylModule_trivial_of_vacuumModule (k : R) :
    ∃ f : VacuumModule c k →ₗ[𝓤] WeylModule c (TrivialLieModule R g R) k,
      f (Submodule.Quotient.mk 1) =
        Submodule.Quotient.mk (1 ⊗ₜ[R] (TrivialLieModule.equiv R g R).symm 1) := by
  set t₁ := (TrivialLieModule.equiv R g R).symm 1
  have hsm : ∀ u : 𝓤, LinearMap.toSpanSingleton 𝓤 _ ((1 : 𝓤) ⊗ₜ[R] t₁) u = u ⊗ₜ[R] t₁ :=
    fun u => by
      show u • ((1 : 𝓤) ⊗ₜ[R] t₁) = _
      rw [smul_tmul', smul_eq_mul, mul_one]
  refine ⟨Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ LinearMap.toSpanSingleton 𝓤 _ (1 ⊗ₜ[R] t₁))
    (Submodule.span_le.mpr ?_), ?_⟩
  · rintro u (⟨a, n, hn, rfl⟩ | hu)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hsm,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rcases eq_or_lt_of_le hn with h0 | h1
      · subst h0
        have : ι R (mode c a 0) ⊗ₜ[R] t₁ =
            ι R (mode c a 0) ⊗ₜ[R] t₁ - 1 ⊗ₜ[R] ⁅a, t₁⁆ := by
          rw [trivial_lie_zero, tmul_zero, sub_zero]
        rw [this]
        exact Submodule.subset_span (Or.inl (Or.inr ⟨a, t₁, rfl⟩))
      · exact Submodule.subset_span (Or.inl (Or.inl ⟨a, n, t₁, by omega, rfl⟩))
    · rw [Set.mem_singleton_iff] at hu; subst hu
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, hsm,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, sub_tmul,
        Algebra.algebraMap_eq_smul_one, smul_tmul]
      exact Submodule.subset_span (Or.inr ⟨t₁, rfl⟩)
  · rw [Submodule.liftQ_apply, LinearMap.comp_apply, hsm]; rfl

/-- `Vac_A` maps onto `V_k = Vac_A / (𝟏 - k) Vac_A`, vacuum vector to vacuum vector.
Catalogue: rt-def-vacuum-module-3. -/
theorem vacuumModuleUniv_surjects_vacuumModule (k : R) :
    ∃ f : VacuumModuleUniv c →ₗ[𝓤] VacuumModule c k,
      f (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1 ∧ Function.Surjective f := by
  refine ⟨Submodule.mapQ _ _ LinearMap.id (Submodule.span_le.mpr fun u hu =>
    Submodule.subset_span (Or.inl hu)), rfl, fun y => ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk u, rfl⟩

/-- `U(ĝ) ⊗_R R ≃ U(ĝ)` for the trivial representation `R` of `g`. -/
abbrev tensorTrivialEquiv : 𝓤 ⊗[R] TrivialLieModule R g R ≃ₗ[𝓤] 𝓤 :=
  (AlgebraTensorModule.congr (LinearEquiv.refl 𝓤 𝓤) (TrivialLieModule.equiv R g R)).trans
    (AlgebraTensorModule.rid R 𝓤 𝓤)

theorem tensorTrivialEquiv_tmul (u : 𝓤) (v : TrivialLieModule R g R) :
    tensorTrivialEquiv c (u ⊗ₜ[R] v) = TrivialLieModule.equiv R g R v • u := rfl

/-- The Weyl module of the trivial representation is the vacuum module, `1 ⊗ v ↦ v`. -/
def weylModuleTrivialEquiv (k : R) :
    WeylModule c (TrivialLieModule R g R) k ≃ₗ[𝓤] VacuumModule c k :=
  Submodule.Quotient.equiv _ _ (tensorTrivialEquiv c) <| by
    set t₁ := (TrivialLieModule.equiv R g R).symm 1
    have ht₁ : TrivialLieModule.equiv R g R t₁ = 1 := LinearEquiv.apply_symm_apply _ _
    rw [Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨w, ((⟨a, n, v, hn, rfl⟩ | ⟨a, v, rfl⟩) | ⟨v, rfl⟩), rfl⟩
      · rw [SetLike.mem_coe, LinearEquiv.coe_coe, tensorTrivialEquiv_tmul]
        exact Submodule.smul_of_tower_mem _ _
          (Submodule.subset_span (Or.inl ⟨a, n, by omega, rfl⟩))
      · rw [SetLike.mem_coe, LinearEquiv.coe_coe, trivial_lie_zero, tmul_zero, sub_zero,
          tensorTrivialEquiv_tmul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Or.inl ⟨a, 0, le_rfl, rfl⟩))
      · rw [SetLike.mem_coe, LinearEquiv.coe_coe, map_sub, tensorTrivialEquiv_tmul,
          tensorTrivialEquiv_tmul, map_smul, smul_eq_mul, mul_comm, ← smul_smul,
          ← Algebra.algebraMap_eq_smul_one, ← smul_sub]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Or.inr rfl))
    · rw [Submodule.span_le]
      rintro u (⟨a, n, hn, rfl⟩ | hu)
      · rcases eq_or_lt_of_le hn with h0 | h1
        · subst h0
          refine Submodule.subset_span
            ⟨ι R (mode c a 0) ⊗ₜ[R] t₁ - 1 ⊗ₜ[R] ⁅a, t₁⁆, Or.inl (Or.inr ⟨a, t₁, rfl⟩), ?_⟩
          rw [LinearEquiv.coe_coe, trivial_lie_zero, tmul_zero, sub_zero, tensorTrivialEquiv_tmul,
            ht₁, one_smul]
        · refine Submodule.subset_span
            ⟨ι R (mode c a n) ⊗ₜ[R] t₁, Or.inl (Or.inl ⟨a, n, t₁, by omega, rfl⟩), ?_⟩
          rw [LinearEquiv.coe_coe, tensorTrivialEquiv_tmul, ht₁, one_smul]
      · rw [Set.mem_singleton_iff] at hu; subst hu
        refine Submodule.subset_span
          ⟨ι R (central c) ⊗ₜ[R] t₁ - 1 ⊗ₜ[R] (k • t₁), Or.inr ⟨t₁, rfl⟩, ?_⟩
        rw [LinearEquiv.coe_coe, map_sub, tensorTrivialEquiv_tmul, tensorTrivialEquiv_tmul,
          map_smul, ht₁, one_smul, smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]

/-- The Weyl module of the trivial representation `R` is the vacuum module: `V_k ≅ Weyl_k(R)`.
Catalogue: rt-def-weyl-module-4. -/
theorem nonempty_vacuumModule_equiv_weylModule_trivial (k : R) :
    Nonempty (VacuumModule c k ≃ₗ[𝓤] WeylModule c (TrivialLieModule R g R) k) :=
  ⟨(weylModuleTrivialEquiv c k).symm⟩

/-- The Weyl module of the trivial representation at level `0` is nonzero: `1 ⊗ 1 ≠ 0`.
Catalogue: rt-def-weyl-module-4. -/
theorem weylModule_trivial_zero_ne_zero [Nontrivial R] :
    (Submodule.Quotient.mk (1 ⊗ₜ[R] (TrivialLieModule.equiv R g R).symm 1) :
      WeylModule c (TrivialLieModule R g R) 0) ≠ 0 := by
  intro h
  apply vacuumModule_zero_ne_zero c
  have h' := congrArg (weylModuleTrivialEquiv c 0) h
  rw [(weylModuleTrivialEquiv c 0).map_zero] at h'
  refine Eq.trans ?_ h'
  show _ = Submodule.Quotient.mk (tensorTrivialEquiv c _)
  rw [tensorTrivialEquiv_tmul, LinearEquiv.apply_symm_apply, one_smul]

end Generic

section Abelian

/-- The zero cocycle on `ℚ[t, t⁻¹]`, `ℚ` the abelian Lie algebra. -/
abbrev cQ : twoCocycle ℚ (loopAlgebra ℚ ℤ ℚ) (TrivialLieModule ℚ (loopAlgebra ℚ ℤ ℚ) ℚ) := 0

local notation "𝓤Q" => UniversalEnvelopingAlgebra ℚ (ofTwoCocycle cQ)

theorem lie_rat (a b : ℚ) : ⁅a, b⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

theorem lie_cQ (x y : ofTwoCocycle cQ) : ⁅x, y⁆ = 0 := by
  have hB : (LieModule.toEnd ℚ (loopAlgebra ℚ ℤ ℚ) (loopAlgebra ℚ ℤ ℚ) :
      loopAlgebra ℚ ℤ ℚ →ₗ[ℚ] Module.End ℚ (loopAlgebra ℚ ℤ ℚ)) = 0 := by
    refine TensorProduct.ext' fun s a => TensorProduct.ext' fun t b => ?_
    show (s * t) ⊗ₜ[ℚ] ⁅a, b⁆ = 0
    rw [lie_rat, tmul_zero]
  have h1 : ∀ f f' : loopAlgebra ℚ ℤ ℚ, ⁅f, f'⁆ = 0 := fun f f' =>
    LinearMap.congr_fun (LinearMap.congr_fun hB f) f'
  rw [bracket_ofTwoCocycle, ← of_zero]
  congr 1
  simp [h1, trivial_lie_zero]

/-- The character `χ_{w,k}` of `ĝ`, `a_n ↦ a w(n)`, `𝟏 ↦ k`. -/
def chi (w : ℤ → ℚ) (k : ℚ) : ofTwoCocycle cQ →ₗ⁅ℚ⁆ ℚ where
  toFun x := Finsupp.linearCombination ℚ w (LoopAlgebra.toFinsupp ℚ ℤ ℚ ((ofProd cQ).symm x).1) +
    k * TrivialLieModule.equiv _ _ _ ((ofProd cQ).symm x).2
  map_add' x y := by simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' r x := by
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
    ring
  map_lie' {x y} := by rw [lie_rat, lie_cQ]; simp

/-- The mode `a_n = a ⊗ tⁿ` sits in degree `n`: the character `χ_{w,k}` sends it to `a w(n)`.
Catalogue: rt-def-smooth-module. -/
theorem chi_mode (w : ℤ → ℚ) (k a : ℚ) (n : ℤ) : chi w k (mode cQ a n) = a * w n := by
  show Finsupp.linearCombination ℚ w (LoopAlgebra.toFinsupp ℚ ℤ ℚ
      (AddMonoidAlgebra.single n 1 ⊗ₜ[ℚ] a)) +
    k * TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ 0 = a * w n
  rw [LoopAlgebra.toFinsupp_single_tmul, Finsupp.linearCombination_single, map_zero, mul_zero,
    add_zero, smul_eq_mul]

theorem chi_central (w : ℤ → ℚ) (k : ℚ) : chi w k (central cQ) = k := by
  show Finsupp.linearCombination ℚ w (LoopAlgebra.toFinsupp ℚ ℤ ℚ 0) +
    k * TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ
      ((TrivialLieModule.equiv ℚ (loopAlgebra ℚ ℤ ℚ) ℚ).symm 1) = k
  rw [map_zero, map_zero, zero_add, LinearEquiv.apply_symm_apply, mul_one]

/-- The one-dimensional `ĝ`-module `ℚ_{w,k}`, `x` acting by `χ_{w,k}(x)`. -/
abbrev chiModule (w : ℤ → ℚ) (k : ℚ) : Module 𝓤Q ℚ :=
  Module.compHom ℚ (lift ℚ (chi w k)).toRingHom

theorem chiModule_smul (w : ℤ → ℚ) (k : ℚ) (u : 𝓤Q) (m : ℚ) :
    letI := chiModule w k; u • m = lift ℚ (chi w k) u * m := rfl

/-- `ℚ_{w,k}` with `w = δ_0` (only `g ⊗ 1` acts) is smooth although `g ⊗ 1` acts nontrivially.
Catalogue: rt-def-smooth-module. -/
theorem isSmooth_chiModule_coeffZero (k : ℚ) :
    letI := chiModule (fun n => if n = 0 then 1 else 0) k; IsSmooth cQ ℚ := by
  intro m
  refine ⟨1, fun a n hn => ?_⟩
  rw [chiModule_smul, lift_ι_apply, chi_mode]
  simp [show n ≠ 0 by omega]

/-- `ℚ_{w,0}` with `w = 1_{n ≥ 0}` (all `a_n`, `n ≥ 0`, act by `a`) is not smooth.
Catalogue: rt-def-smooth-module. -/
theorem not_isSmooth_chiModule_nonneg :
    letI := chiModule (fun n => if 0 ≤ n then 1 else 0) 0; ¬ IsSmooth cQ ℚ := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have := hN 1 N le_rfl
  rw [chiModule_smul, lift_ι_apply, chi_mode] at this
  simp at this

/-- `ℚ_{w,k}` is of level `k`.
Catalogue: rt-def-representation-affine-kac-moody-algebra-level-k. -/
theorem isOfLevel_chiModule (w : ℤ → ℚ) (k : ℚ) :
    letI := chiModule w k; IsOfLevel cQ ℚ k := by
  intro m
  rw [chiModule_smul, chiModule_smul, lift_ι_apply, chi_central, AlgHom.commutes]
  rfl

/-- `ℚ_{w,k}` is not of level `k'` for `k' ≠ k`.
Catalogue: rt-def-representation-affine-kac-moody-algebra-level-k. -/
theorem not_isOfLevel_chiModule (w : ℤ → ℚ) {k k' : ℚ} (hk : k ≠ k') :
    letI := chiModule w k; ¬ IsOfLevel cQ ℚ k' := by
  intro h
  have := h 1
  rw [chiModule_smul, chiModule_smul, lift_ι_apply, chi_central, AlgHom.commutes] at this
  exact hk (by simpa using this)

/-- `ℚ_{δ_0, k}` is an object of `ĝ-mod_k`.
Catalogue: rt-def-category-modules. -/
theorem exists_smoothModuleCat_coeffZero (k : ℚ) :
    ∃ X : SmoothModuleCat cQ k,
      X.obj = (letI := chiModule (fun n => if n = 0 then 1 else 0) k; ModuleCat.of 𝓤Q ℚ) :=
  ⟨⟨letI := chiModule (fun n => if n = 0 then 1 else 0) k; ModuleCat.of 𝓤Q ℚ,
    isSmooth_chiModule_coeffZero k, isOfLevel_chiModule _ k⟩, rfl⟩

/-- `ℚ_{δ_0, 1}` is not an object of `ĝ-mod_2` (wrong level).
Catalogue: rt-def-category-modules. -/
theorem not_exists_smoothModuleCat_wrongLevel :
    ¬ ∃ X : SmoothModuleCat cQ 2,
      X.obj = (letI := chiModule (fun n => if n = 0 then 1 else 0) 1; ModuleCat.of 𝓤Q ℚ) := by
  rintro ⟨⟨M, hM⟩, hX⟩
  obtain rfl : M = _ := hX
  exact not_isOfLevel_chiModule (fun n => if n = 0 then 1 else 0) (k := 1) (k' := 2)
    (by norm_num) hM.2

/-- The non-smooth `ℚ_{1_{n≥0}, 0}` is not an object of `ĝ-mod_0`, though it has level `0`.
Catalogue: rt-def-category-modules. -/
theorem not_exists_smoothModuleCat_nonneg :
    ¬ ∃ X : SmoothModuleCat cQ 0,
      X.obj = (letI := chiModule (fun n => if 0 ≤ n then 1 else 0) 0; ModuleCat.of 𝓤Q ℚ) := by
  rintro ⟨⟨M, hM⟩, hX⟩
  obtain rfl : M = _ := hX
  exact not_isSmooth_chiModule_nonneg hM.1

/-- The weight `h ↦ h` of `𝔥 = ⊤ ⊆ ℚ`. -/
abbrev wtQ : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ := ((⊤ : LieSubalgebra ℚ ℚ).incl : _ →ₗ[ℚ] ℚ)

/-- `ℚ_{δ_0, k}` (`h ⊗ 1` acting by the weight `h ↦ h`) is a `(ĝ, I)`-module for `Λ = {h ↦ h}`.
Catalogue: rt-def-module-3. -/
theorem isIwahoriIntegrable_chiModule_coeffZero (k : ℚ) :
    letI := chiModule (fun n => if n = 0 then 1 else 0) k
    IsIwahoriIntegrable cQ ℚ ⊤ ⊥ {wtQ} := by
  refine ⟨isSmooth_chiModule_coeffZero k,
    fun m => AddSubmonoid.subset_closure ⟨wtQ, rfl, fun h => ?_⟩, fun m => ⟨1, fun x hx => ?_⟩⟩
  · rw [chiModule_smul, chiModule_smul, lift_ι_apply, chi_mode, AlgHom.commutes]
    simp
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rcases hx 0 with ⟨e, he, h0⟩ | ⟨a, n, hn, h0⟩
    · rw [LieSubalgebra.mem_bot] at he
      rw [h0, he, chiModule_smul, lift_ι_apply, chi_mode]
      simp
    · rw [h0, chiModule_smul, lift_ι_apply, chi_mode]
      simp [show n ≠ 0 by omega]

/-- `ℚ_{δ_0, k}` is not a `(ĝ, I)`-module for `Λ = {0}`: its weight `h ↦ h` is not integral.
Catalogue: rt-def-module-3. -/
theorem not_isIwahoriIntegrable_chiModule_weight (k : ℚ) :
    letI := chiModule (fun n => if n = 0 then 1 else 0) k
    ¬ IsIwahoriIntegrable cQ ℚ ⊤ ⊥ {0} := by
  intro h
  have h1 := (AddSubmonoid.closure_le (S := ⊥)).mpr ?_ (h.2.1 1)
  · exact one_ne_zero (AddSubmonoid.mem_bot.mp h1)
  rintro v ⟨μ, hμ, hv⟩
  rw [Set.mem_singleton_iff] at hμ
  subst hμ
  have := hv ⟨1, LieSubalgebra.mem_top 1⟩
  rw [chiModule_smul, chiModule_smul, lift_ι_apply, chi_mode, AlgHom.commutes] at this
  exact AddSubmonoid.mem_bot.mpr (by simpa using this)

/-- `ℚ_{δ_1, k}` (`a ⊗ t` acting by `a`) is smooth of weight `0` but not a `(ĝ, I)`-module:
`𝔦⁺ ∋ 1 ⊗ t` does not act nilpotently.
Catalogue: rt-def-module-3. -/
theorem not_isIwahoriIntegrable_chiModule_nilpotent (k : ℚ) :
    letI := chiModule (fun n => if n = 1 then 1 else 0) k
    ¬ IsIwahoriIntegrable cQ ℚ ⊤ ⊥ {0} := by
  intro h
  obtain ⟨N, hN⟩ := h.2.2 1
  have := hN (fun _ => ι ℚ (mode cQ 1 1)) (fun _ => Or.inr ⟨1, 1, le_rfl, rfl⟩)
  rw [List.ofFn_const, List.prod_replicate, chiModule_smul, map_pow, lift_ι_apply,
    chi_mode] at this
  simp at this

theorem commute_ι_cQ (x : ofTwoCocycle cQ) (u : 𝓤Q) : Commute (ι ℚ x) u := by
  induction u using uea_induction with
  | alg r => exact (Algebra.commutes r _).symm
  | hι y =>
    have h := (ι ℚ : ofTwoCocycle cQ →ₗ⁅ℚ⁆ 𝓤Q).map_lie x y
    rw [lie_cQ, map_zero, LieRing.of_associative_ring_bracket] at h
    exact sub_eq_zero.mp h.symm
  | mul a b ha hb => exact ha.mul_right hb
  | add a b ha hb => exact ha.add_right hb

theorem smul_mk_cQ {P : Submodule 𝓤Q 𝓤Q} (x : ofTwoCocycle cQ) (u : 𝓤Q) :
    ι ℚ x • (Submodule.Quotient.mk u : 𝓤Q ⧸ P) = u • Submodule.Quotient.mk (ι ℚ x) := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
    (commute_ι_cQ x u).eq]

theorem weight_top (μ : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ) (h : (⊤ : LieSubalgebra ℚ ℚ)) :
    (h : ℚ) * μ ⟨1, LieSubalgebra.mem_top 1⟩ = μ h := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  apply Subtype.ext
  simp

/-- `χ_{w,k}` kills the defining left ideal of `M_{μ,k}` (`𝔥 = g = ℚ`, `𝔫₊ = 0`) when
`w` vanishes on `n ≥ 1` and `w(0)` is the weight `μ`. -/
theorem lift_chi_eq_zero_of_verma (w : ℤ → ℚ) (k : ℚ) (μ : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ)
    (hw : ∀ n : ℤ, 1 ≤ n → w n = 0) (hμ : ∀ h : (⊤ : LieSubalgebra ℚ ℚ), (h : ℚ) * w 0 = μ h)
    {u : 𝓤Q} (hu : (Submodule.Quotient.mk u : VermaModule cQ ⊤ ⊥ μ k) = 0) :
    lift ℚ (chi w k) u = 0 := by
  refine algHom_eq_zero_of_mem_span cQ _ ?_ ((Submodule.Quotient.mk_eq_zero _).mp hu)
  rintro u (((⟨a, n, hn, rfl⟩ | ⟨e, he, rfl⟩) | ⟨h, rfl⟩) | hu)
  · rw [lift_ι_apply, chi_mode, hw n hn, mul_zero]
  · rw [LieSubalgebra.mem_bot] at he
    rw [lift_ι_apply, he, chi_mode, zero_mul]
  · rw [map_sub, lift_ι_apply, chi_mode, AlgHom.commutes, hμ, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  · rw [Set.mem_singleton_iff] at hu; subst hu
    rw [map_sub, lift_ι_apply, chi_central, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]

/-- The highest weight vector of `M_{0,k}` is nonzero at every level `k` (`𝔥 = g = ℚ`, `c = 0`):
`M_{0,k}` maps onto `ℚ_{0,k}`.
Catalogue: rt-def-verma-module-3. -/
theorem highestWeightVector_ne_zero (k : ℚ) :
    VermaModule.highestWeightVector cQ ⊤ ⊥ 0 k ≠ 0 := by
  intro h
  have := lift_chi_eq_zero_of_verma 0 k 0 (fun _ _ => rfl) (fun _ => by simp) (u := 1) h
  simp at this

/-- The highest weight vector of `M_{μ,k}` (`𝔥 = g = ℚ`, `μ = (h ↦ h)`) is a weight vector of
weight `μ'` only for `μ' = μ`.
Catalogue: rt-def-verma-module-3. -/
theorem highestWeightVector_isWeight_iff (k : ℚ) (μ' : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ) :
    (∀ h : (⊤ : LieSubalgebra ℚ ℚ),
      ι ℚ (mode cQ (h : ℚ) 0) • VermaModule.highestWeightVector cQ ⊤ ⊥ wtQ k =
        algebraMap ℚ 𝓤Q (μ' h) • VermaModule.highestWeightVector cQ ⊤ ⊥ wtQ k) ↔ μ' = wtQ := by
  refine ⟨fun H => LinearMap.ext fun h => ?_, fun hμ h => hμ ▸ vermaModule_cartan_smul _ _ _ _ _ h⟩
  have hh := H h
  rw [VermaModule.highestWeightVector, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one] at hh
  have := lift_chi_eq_zero_of_verma (fun n => if n = 0 then 1 else 0) k wtQ
    (fun n hn => by simp [show n ≠ 0 by omega]) (fun h => by simp) hh
  rw [map_sub, lift_ι_apply, chi_mode, AlgHom.commutes] at this
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
  rw [sub_eq_zero] at this
  simp [← this]

/-- Over `ℚ`, no character is anti-dominant for `g = 𝔥 = ℚ` abelian, `c = 0`: the class of
`1 ⊗ t⁻¹` generates a proper nonzero submodule of `M(μ, k)`.
Catalogue: rt-def-anti-dominant-character. -/
theorem not_isAntiDominant_rat (μ : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ) (k : ℚ) :
    ¬ IsAntiDominant cQ ⊤ ⊥ μ k := by
  intro hs
  set x : VermaModule cQ ⊤ ⊥ μ k := Submodule.Quotient.mk (ι ℚ (mode cQ 1 (-1)))
  have hw : ∀ w : ℤ → ℚ, w 0 = μ ⟨1, LieSubalgebra.mem_top 1⟩ →
      ∀ h : (⊤ : LieSubalgebra ℚ ℚ), (h : ℚ) * w 0 = μ h :=
    fun w hw0 h => hw0 ▸ weight_top μ h
  have hx : x ≠ 0 := by
    intro hx
    let w : ℤ → ℚ := fun n => if n = 0 then μ ⟨1, LieSubalgebra.mem_top 1⟩ else
      if n = -1 then 1 else 0
    have := lift_chi_eq_zero_of_verma w k μ
      (fun n hn => by simp [w, show n ≠ 0 by omega, show n ≠ -1 by omega]) (hw w (by simp [w])) hx
    rw [lift_ι_apply, chi_mode] at this
    simp [w] at this
  have h1 : (Submodule.Quotient.mk 1 : VermaModule cQ ⊤ ⊥ μ k) ∉ Submodule.span 𝓤Q {x} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨a, ha⟩
    let w : ℤ → ℚ := fun n => if n = 0 then μ ⟨1, LieSubalgebra.mem_top 1⟩ else 0
    have := lift_chi_eq_zero_of_verma w k μ
      (fun n hn => by simp [w, show n ≠ 0 by omega]) (hw w (by simp [w]))
      (u := a * ι ℚ (mode cQ 1 (-1)) - 1)
      (by rw [Submodule.Quotient.mk_sub, ← smul_eq_mul, Submodule.Quotient.mk_smul, ha, sub_self])
    rw [map_sub, map_mul, lift_ι_apply, chi_mode, map_one] at this
    simp [w] at this
  rcases hs.toIsSimpleOrder.eq_bot_or_eq_top (Submodule.span 𝓤Q {x}) with hb | ht
  · exact hx (Submodule.span_singleton_eq_bot.mp hb)
  · exact h1 (ht ▸ Submodule.mem_top)

/-- `L_m` is nonzero at every level `m` (`g = ℚ`, `c = 0`, `e_θ = 1`): it maps onto `ℚ_{0,m}`.
Catalogue: rt-def-integrable-highest-weight-representation-affine-kac-moody-al. -/
theorem integrableModule_ne_zero_rat (m : ℕ) :
    (Submodule.Quotient.mk 1 : IntegrableModule cQ 1 m) ≠ 0 := by
  intro h
  have := algHom_eq_zero_of_mem_span cQ (lift ℚ (chi 0 m)) ?_
    ((Submodule.Quotient.mk_eq_zero _).mp h)
  · simp at this
  rintro u (⟨a, n, -, rfl⟩ | hu | hu)
  · rw [lift_ι_apply, chi_mode, Pi.zero_apply, mul_zero]
  · subst hu
    rw [map_sub, lift_ι_apply, chi_central, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  · rw [Set.mem_singleton_iff] at hu; subst hu
    rw [map_pow, lift_ι_apply, chi_mode, Pi.zero_apply, mul_zero, zero_pow (by omega)]

/-- The source's example: a Verma module of integral highest weight is a `(ĝ, I)`-module
(`g = 𝔥 = ℚ`, `𝔫₊ = 0`, `c = 0`, `μ = (h ↦ h)`, `Λ = {μ}`).
Catalogue: rt-def-module-3. -/
theorem isIwahoriIntegrable_vermaModule (k : ℚ) :
    IsIwahoriIntegrable cQ (VermaModule cQ ⊤ ⊥ wtQ k) ⊤ ⊥ {wtQ} := by
  have hz : ∀ (a : ℚ) (n : ℤ), 1 ≤ n → ∀ m : VermaModule cQ ⊤ ⊥ wtQ k,
      ι ℚ (mode cQ a n) • m = 0 := by
    intro a n hn m
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have h0 : (Submodule.Quotient.mk (ι ℚ (mode cQ a n)) : VermaModule cQ ⊤ ⊥ wtQ k) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨a, n, hn, rfl⟩))))
    rw [smul_mk_cQ, h0, smul_zero]
  refine ⟨fun m => ⟨1, fun a n hn => hz a n (by exact_mod_cast hn) m⟩,
    fun m => AddSubmonoid.subset_closure ⟨wtQ, rfl, fun h => ?_⟩, fun m => ⟨1, fun x hx => ?_⟩⟩
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have h0 := vermaModule_cartan_smul cQ ⊤ ⊥ wtQ k h
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h0
    rw [smul_mk_cQ, h0, algebraMap_smul, algebraMap_smul, smul_comm]
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rcases hx 0 with ⟨e, he, h0⟩ | ⟨a, n, hn, h0⟩
    · rw [LieSubalgebra.mem_bot] at he
      subst he
      have hm : ι ℚ (mode cQ (0 : ℚ) 0) = 0 := by
        have : mode cQ (0 : ℚ) 0 = 0 := by
          unfold mode
          rw [tmul_zero, show ((0 : loopAlgebra ℚ ℤ ℚ),
            (0 : TrivialLieModule ℚ (loopAlgebra ℚ ℤ ℚ) ℚ)) = 0 from Prod.mk_zero_zero, of_zero]
        rw [this, map_zero]
      simp only [h0, hm, zero_smul]
    · simp only [h0, hz a n hn m]

/-- The vacuum module `V_k` is nonzero at every level `k` (`g = ℚ`, `c = 0`).
Catalogue: rt-def-vacuum-module-3. -/
theorem vacuumModule_ne_zero_rat (k : ℚ) : (Submodule.Quotient.mk 1 : VacuumModule cQ k) ≠ 0 := by
  intro h
  have := algHom_eq_zero_of_mem_span cQ (lift ℚ (chi 0 k)) ?_
    ((Submodule.Quotient.mk_eq_zero _).mp h)
  · simp at this
  rintro u (⟨a, n, -, rfl⟩ | hu)
  · rw [lift_ι_apply, chi_mode, Pi.zero_apply, mul_zero]
  · rw [Set.mem_singleton_iff] at hu; subst hu
    rw [map_sub, lift_ι_apply, chi_central, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]

/-- On `Vac_A` the central element `𝟏` acts on the vacuum by no scalar (`g = ℚ`, `c = 0`):
no central character is imposed.
Catalogue: rt-def-vacuum-module-3. -/
theorem vacuumModuleUniv_central_smul_ne (k : ℚ) :
    ι ℚ (central cQ) • (Submodule.Quotient.mk 1 : VacuumModuleUniv cQ) ≠
      algebraMap ℚ 𝓤Q k • Submodule.Quotient.mk 1 := by
  intro h
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul, mul_one,
    mul_one] at h
  have := algHom_eq_zero_of_mem_span cQ (lift ℚ (chi 0 (k + 1))) ?_ h
  · rw [map_sub, lift_ι_apply, chi_central, AlgHom.commutes] at this
    simp at this
  rintro u ⟨a, n, -, rfl⟩
  rw [lift_ι_apply, chi_mode, Pi.zero_apply, mul_zero]

end Abelian

section Zero

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g] [Subsingleton g]
  (c : twoCocycle K (loopAlgebra K ℤ g) (TrivialLieModule K (loopAlgebra K ℤ g) K))

set_option hygiene false in
local notation "𝓤₀" => UniversalEnvelopingAlgebra K (ofTwoCocycle c)

omit [Subsingleton g] in
theorem lie_field (a b : K) : ⁅a, b⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

theorem loop_eq_zero_of_subsingleton (f : loopAlgebra K ℤ g) : f = 0 := by
  induction f using TensorProduct.induction_on with
  | zero => rfl
  | tmul s a => rw [Subsingleton.elim a 0, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

theorem lie_of_subsingleton (x y : ofTwoCocycle c) : ⁅x, y⁆ = 0 := by
  rw [bracket_ofTwoCocycle, ← of_zero]
  congr 1
  rw [loop_eq_zero_of_subsingleton ((ofProd c).symm x).1,
    loop_eq_zero_of_subsingleton ((ofProd c).symm y).1]
  simp [trivial_lie_zero]

/-- The character `χ₀` of `ĝ = K𝟏` (for `g = 0`), `𝟏 ↦ k`. -/
def chi₀ (k : K) : ofTwoCocycle c →ₗ⁅K⁆ K where
  toFun x := k * TrivialLieModule.equiv _ _ _ ((ofProd c).symm x).2
  map_add' x y := by rw [of_symm_add, Prod.snd_add, map_add, mul_add]
  map_smul' r x := by
    rw [of_symm_smul, Prod.smul_snd, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
      mul_left_comm]
  map_lie' {x y} := by rw [lie_field, lie_of_subsingleton]; simp

theorem chi₀_mode (k : K) (a : g) (n : ℤ) : chi₀ c k (mode c a n) = 0 := by
  show k * TrivialLieModule.equiv K (loopAlgebra K ℤ g) K 0 = 0
  rw [map_zero, mul_zero]

theorem chi₀_central (k : K) : chi₀ c k (central c) = k := by
  show k * TrivialLieModule.equiv K (loopAlgebra K ℤ g) K
    ((TrivialLieModule.equiv K (loopAlgebra K ℤ g) K).symm 1) = k
  rw [LinearEquiv.apply_symm_apply, mul_one]

theorem eq_smul_central_of_subsingleton (x : ofTwoCocycle c) :
    x = TrivialLieModule.equiv K _ K ((ofProd c).symm x).2 • central c := by
  apply (ofProd c).symm.injective
  rw [of_symm_smul, central, Equiv.symm_apply_apply]
  ext
  · exact loop_eq_zero_of_subsingleton _
  · change _ = TrivialLieModule.equiv K _ K ((ofProd c).symm x).2 •
      (TrivialLieModule.equiv K (loopAlgebra K ℤ g) K).symm 1
    rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- In `M(0, k)` for `g = 0`, every vector is a multiple of the highest weight vector. -/
theorem vermaModule_mk_eq_of_subsingleton (k : K) (u : 𝓤₀) :
    (Submodule.Quotient.mk u : VermaModule c ⊥ ⊥ 0 k) =
      lift K (chi₀ c k) u • Submodule.Quotient.mk 1 := by
  rw [← algebraMap_smul 𝓤₀, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  induction u using uea_induction with
  | alg r =>
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact zero_mem _
  | hι x =>
    rw [eq_smul_central_of_subsingleton c x, map_smul, map_smul, lift_ι_apply, chi₀_central,
      smul_eq_mul, Algebra.algebraMap_eq_smul_one (A := 𝓤₀) (_ * k), ← smul_smul,
      ← Algebra.algebraMap_eq_smul_one (A := 𝓤₀) k, ← smul_sub]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (Or.inr rfl))
  | mul a b ha hb =>
    have hB : a * algebraMap K 𝓤₀ (lift K (chi₀ c k) b) =
        algebraMap K 𝓤₀ (lift K (chi₀ c k) b) * a := (Algebra.commutes _ a).symm
    have hAB := Algebra.commutes (lift K (chi₀ c k) a) (algebraMap K 𝓤₀ (lift K (chi₀ c k) b))
    have e : a * b - algebraMap K 𝓤₀ (lift K (chi₀ c k) (a * b)) =
        a • (b - algebraMap K 𝓤₀ (lift K (chi₀ c k) b)) +
          lift K (chi₀ c k) b • (a - algebraMap K 𝓤₀ (lift K (chi₀ c k) a)) := by
      rw [map_mul, map_mul, smul_eq_mul, Algebra.smul_def, mul_sub, mul_sub, hB, hAB]
      abel
    rw [e]
    exact add_mem (Submodule.smul_mem _ a hb) (Submodule.smul_of_tower_mem _ _ ha)
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb

/-- For a zero Lie algebra `g` over a field `K` (so `ĝ = K𝟏`), every character `(0, k)` is
anti-dominant: `M(0, k) ≅ K` is simple.
Catalogue: rt-def-anti-dominant-character. -/
theorem isAntiDominant_of_subsingleton (k : K) : IsAntiDominant c ⊥ ⊥ 0 k := by
  have h1 : (Submodule.Quotient.mk 1 : VermaModule c ⊥ ⊥ 0 k) ≠ 0 := by
    intro h
    have := algHom_eq_zero_of_mem_span c (lift K (chi₀ c k)) ?_
      ((Submodule.Quotient.mk_eq_zero _).mp h)
    · simp at this
    rintro u (((⟨a, n, -, rfl⟩ | ⟨e, -, rfl⟩) | ⟨h, rfl⟩) | hu)
    · rw [lift_ι_apply, chi₀_mode]
    · rw [lift_ι_apply, chi₀_mode]
    · rw [map_sub, lift_ι_apply, chi₀_mode, AlgHom.commutes, LinearMap.zero_apply, map_zero,
        sub_zero]
    · rw [Set.mem_singleton_iff] at hu; subst hu
      rw [map_sub, lift_ι_apply, chi₀_central, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, sub_self]
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨⟨_, _, h1⟩, fun x hx y => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have ha : lift K (chi₀ c k) a ≠ 0 := fun h0 =>
    hx (by rw [vermaModule_mk_eq_of_subsingleton, h0, zero_smul])
  refine ⟨algebraMap K 𝓤₀ (lift K (chi₀ c k) b / lift K (chi₀ c k) a), ?_⟩
  rw [LinearMap.toSpanSingleton_apply, algebraMap_smul, vermaModule_mk_eq_of_subsingleton c k a,
    vermaModule_mk_eq_of_subsingleton c k b, smul_smul, div_mul_cancel₀ _ ha]

omit [LieAlgebra K g] [Subsingleton g] in
/-- The concrete positive instance: over `ℚ`, for the zero Lie algebra `g = ⊥ ⊆ ℚ` and `c = 0`,
`(0, k)` is anti-dominant for every `k`.
Catalogue: rt-def-anti-dominant-character. -/
theorem isAntiDominant_rat_bot (k : ℚ) :
    IsAntiDominant (g := (⊥ : LieSubalgebra ℚ ℚ)) 0 ⊥ ⊥ 0 k :=
  haveI := LieSubalgebra.subsingleton_bot (R := ℚ) (L := ℚ)
  isAntiDominant_of_subsingleton _ k

end Zero

end LieAlgebra.ofTwoCocycle
