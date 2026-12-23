import Canon.RingTheory.Bialgebra.Coaugmented
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div

open CategoryTheory Coalgebra TensorProduct

universe u v

namespace CoaugmentedSanity

variable (R : Type u) [CommRing R]

/-- The underlying coalgebra of a coaugmented coalgebra is cocommutative (`CoAlg_k` is
Hopkins–Lurie's category of cocommutative coalgebras). -/
theorem coaug_right_isCocomm (X : CoaugCocommCoalgCat R) : IsCocomm R X.right.obj :=
  X.right.property

/-- The coaugmentation `k → C` of a coaugmented coalgebra sends `1` to a grouplike element. -/
theorem coaug_point_isGroupLike (X : CoaugCocommCoalgCat R) :
    IsGroupLikeElem R (X.hom.hom.toCoalgHom (1 : R)) :=
  .map _ ((isGroupLikeElem_self (R := R)).2 rfl)

/-- A morphism `f : C → D` of coaugmented coalgebras sends the point `x_C` to `x_D`. -/
theorem coaug_hom_point {X Y : CoaugCocommCoalgCat R} (f : X ⟶ Y) :
    f.right.hom.toCoalgHom (X.hom.hom.toCoalgHom 1) = Y.hom.hom.toCoalgHom 1 :=
  congr(($(Under.w f)).hom.toCoalgHom 1)

/-- Degenerate case: `k` with the identity coaugmentation is initial in `CoAlg^aug_k`. -/
noncomputable def coaug_trivial_isInitial :
    Limits.IsInitial (Under.mk (𝟙 _) : CoaugCocommCoalgCat R) :=
  StructuredArrow.mkIdInitial (T := 𝟭 _)

/-- For `C = R` with the identity coaugmentation, `C₀ = 0`. -/
theorem augmentationSubmodule_self : augmentationSubmodule R R = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun r hr => by simpa [augmentationSubmodule] using hr

/-- For a coaugmentation `x`, `c - ε(c) x ∈ C₀`: the projection of the splitting `C ≃ k ⊕ C₀`. -/
theorem sub_counit_smul_mem_augmentationSubmodule {C : Type v} [AddCommGroup C] [Module R C]
    [Coalgebra R C] (u : R →ₗc[R] C) (c : C) :
    c - counit (R := R) c • u 1 ∈ augmentationSubmodule R C := by
  simp [augmentationSubmodule]

variable {C D : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- In `C ∧ D`, `[x ⊗ d] = ε(d) [x ⊗ y]`: the map `D → C ∧ D` through `x` factors through the
coaugmentation. -/
theorem smash_basepoint_tmul (u : R →ₗc[R] C) (w : R →ₗc[R] D) (d : D) :
    (Submodule.Quotient.mk (u 1 ⊗ₜ d) : SmashProduct u w) =
      counit (R := R) d • Submodule.Quotient.mk (u 1 ⊗ₜ[R] w 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact Submodule.subset_span (.inr ⟨d, rfl⟩)

/-- In `C ∧ D`, `[c ⊗ y] = ε(c) [x ⊗ y]`: the map `C → C ∧ D` through `y` factors through the
coaugmentation. -/
theorem smash_tmul_basepoint (u : R →ₗc[R] C) (w : R →ₗc[R] D) (c : C) :
    (Submodule.Quotient.mk (c ⊗ₜ w 1) : SmashProduct u w) =
      counit (R := R) c • Submodule.Quotient.mk (u 1 ⊗ₜ[R] w 1) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact Submodule.subset_span (.inl ⟨c, rfl⟩)

/-- The coaugmentation of `C ∧ D` sends `1` to the class `[x ⊗ y]`, and its point has counit
`1`. -/
theorem smash_coaugmentation_one (u : R →ₗc[R] C) (w : R →ₗc[R] D) :
    SmashProduct.coaugmentation u w 1 = Submodule.Quotient.mk (u 1 ⊗ₜ[R] w 1) ∧
      counit (R := R) (SmashProduct.coaugmentation u w 1) = 1 := by
  refine ⟨rfl, ?_⟩
  have hu := IsGroupLikeElem.map u ((isGroupLikeElem_self (R := R)).2 rfl)
  have hw := IsGroupLikeElem.map w ((isGroupLikeElem_self (R := R)).2 rfl)
  show counit (R := R) (u 1 ⊗ₜ[R] w 1) = 1
  simp [hu.counit_eq_one, hw.counit_eq_one]

/-- Degenerate case: `C ∧ k` (with `k` the one-point coaugmented coalgebra) is spanned by its
basepoint, as `X ∧ * = *` for pointed sets. -/
theorem smash_trivial_right {E : Type u} [AddCommGroup E] [Module R E] [Coalgebra R E]
    (u : R →ₗc[R] E) (t : SmashProduct u (CoalgHom.id R R)) :
    ∃ r : R, t = r • Submodule.Quotient.mk (u 1 ⊗ₜ[R] (1 : R)) := by
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul c r =>
    refine ⟨r * counit (R := R) c, ?_⟩
    have h : (Submodule.Quotient.mk (c ⊗ₜ[R] (1 : R)) : SmashProduct u (CoalgHom.id R R)) =
        counit (R := R) c • Submodule.Quotient.mk (u 1 ⊗ₜ[R] (1 : R)) :=
      smash_tmul_basepoint R u (CoalgHom.id R R) c
    calc (Submodule.Quotient.mk (c ⊗ₜ[R] r) : SmashProduct u (CoalgHom.id R R))
        = r • Submodule.Quotient.mk (c ⊗ₜ[R] (1 : R)) := by
          rw [← Submodule.Quotient.mk_smul, ← tmul_smul, smul_eq_mul, mul_one]
      _ = _ := by rw [h, smul_smul]
  | add x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r + s, by rw [Submodule.Quotient.mk_add, hr, hs, add_smul]⟩

/-- The coaugmentation of a bialgebra regarded as a coaugmented coalgebra is its unit: `1 ↦ 1`. -/
theorem toCoaug_point (H : CommCocommBialgCat.{u} R) :
    ((CommCocommBialgCat.toCoaugCocommCoalgCat R).obj H).hom.hom.toCoalgHom (1 : R) =
      (1 : H.obj) :=
  map_one (algebraMap R H.obj)

/-- The forgetful functor `BiAlg_k → CoAlg^aug_k` is faithful. -/
theorem toCoaug_faithful : (CommCocommBialgCat.toCoaugCocommCoalgCat R).Faithful := by
  refine ⟨fun {H H'} φ ψ h => ?_⟩
  apply ObjectProperty.hom_ext; apply CommBialgCat.hom_ext; apply BialgHom.ext; intro x
  exact congrArg (fun k => k.right.hom.toCoalgHom x) h

/-- In `Sym*_red(C)` the distinguished grouplike element `x` becomes `1`. -/
theorem reduced_point_eq_one (u : R →ₗc[R] C) :
    Ideal.Quotient.mk (SymmetricAlgebra.reducedIdeal u) (SymmetricAlgebra.ι R C (u 1)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The projection `Sym*(C) → Sym*_red(C)` (used without the local bialgebra instance on
`Sym*(C)`) sends the grouplike point `ι x` to `1`. -/
theorem reduced_mkBialgHom_point (u : R →ₗc[R] C) :
    SymmetricAlgebra.Reduced.mkBialgHom u (SymmetricAlgebra.ι R C (u 1)) = 1 :=
  reduced_point_eq_one R u

/-- The functor `Sym*_red` on a morphism `f : C → D` of coaugmented coalgebras sends the class of
a generator `[ι c]` to `[ι (f c)]`. -/
theorem reducedFunctor_map_mk_ι {X Y : CoaugCocommCoalgCat R} (f : X ⟶ Y) (c : X.right.obj) :
    ((SymmetricAlgebra.reducedFunctor R).map f).hom.hom
        (Ideal.Quotient.mk (SymmetricAlgebra.reducedIdeal X.hom.hom.toCoalgHom)
          (SymmetricAlgebra.ι R _ c)) =
      Ideal.Quotient.mk (SymmetricAlgebra.reducedIdeal Y.hom.hom.toCoalgHom)
        (SymmetricAlgebra.ι R _ (f.right.hom.toCoalgHom c)) :=
  congrArg _ (SymmetricAlgebra.lift_ι_apply _ c)

/-- Degenerate case: `Sym*_red(k) ≅ Sym*(0) = k` for `k` with the identity coaugmentation; the
unit `k → Sym*_red(k)` is surjective. -/
theorem reduced_trivial_surjective :
    Function.Surjective (algebraMap R (SymmetricAlgebra.Reduced (CoalgHom.id R R))) := by
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : Ideal.Quotient.mk (SymmetricAlgebra.reducedIdeal (CoalgHom.id R R))
      (SymmetricAlgebra.ι R R 1) = 1 := reduced_point_eq_one R (CoalgHom.id R R)
  refine SymmetricAlgebra.induction (R := R) (M := R)
    (motive := fun a => ∃ r, algebraMap R _ r = Ideal.Quotient.mk _ a) ?_ ?_ ?_ ?_ a
  · exact fun r => ⟨r, by rw [Ideal.Quotient.mk_algebraMap]⟩
  · intro x
    refine ⟨x, ?_⟩
    rw [show SymmetricAlgebra.ι R R x = algebraMap R _ x * SymmetricAlgebra.ι R R 1 by
      rw [← Algebra.smul_def, ← map_smul, smul_eq_mul, mul_one], map_mul, h1, mul_one,
      Ideal.Quotient.mk_algebraMap]
  · rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r * s, by rw [map_mul, map_mul, hr, hs]⟩
  · rintro a b ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, by rw [map_add, map_add, hr, hs]⟩

/-- Test, in its easiest instance: for `ℤ[X]` augmented by `X ↦ 0`, the class of the
polynomial generator `X` in `Q = I/I²` is nonzero. -/
theorem indecomposables_X_ne_zero :
    ((RingHom.ker (Polynomial.aeval (R := ℤ) (0 : ℤ))).toCotangent
      ⟨Polynomial.X, by simp [RingHom.mem_ker]⟩ :
        Algebra.Indecomposables (Polynomial.aeval (R := ℤ) (0 : ℤ))) ≠ 0 := by
  rw [Ne, Ideal.toCotangent_eq_zero]
  intro h
  have hI : RingHom.ker (Polynomial.aeval (R := ℤ) (0 : ℤ)) ≤ Ideal.span {Polynomial.X} :=
    fun p hp => by
      rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_aeval_zero]
      exact RingHom.mem_ker.1 hp
  rw [sq] at h
  have h2 := Ideal.mul_mono hI hI h
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, ← sq] at h2
  have h3 := Polynomial.X_pow_dvd_iff.1 h2 1 one_lt_two
  simp at h3

/-- Degenerate case: the trivial augmented algebra `id : R → R` has `Q = 0`. -/
theorem indecomposables_id_subsingleton :
    Subsingleton (Algebra.Indecomposables (AlgHom.id R R)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ a
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ b
  have hx' : x = 0 := by simpa [RingHom.mem_ker] using hx
  have hy' : y = 0 := by simpa [RingHom.mem_ker] using hy
  subst hx' hy'
  rfl

/-- Degenerate case: `coker(id_H) ≅ k`; every class is `ε(h) · 1`. -/
theorem cokernel_id_mk {H : Type v} [CommRing H] [Bialgebra R H] (h : H) :
    (Ideal.Quotient.mk (Bialgebra.cokernelIdeal (BialgHom.id R H)) h :
      Bialgebra.Cokernel (BialgHom.id R H)) = algebraMap R _ (counit h) := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨h - algebraMap R H (counit h), by simp [RingHom.mem_ker], by simp⟩

/-- Degenerate case: `coker(k → H) ≅ H`; the projection `H → coker(k → H)` is injective. -/
theorem cokernel_unit_injective {H : Type v} [CommRing H] [Bialgebra R H] :
    Function.Injective
      (Ideal.Quotient.mk (Bialgebra.cokernelIdeal (Bialgebra.unitBialgHom R H))) := by
  have hbot : Bialgebra.cokernelIdeal (Bialgebra.unitBialgHom R H) = ⊥ := by
    refine Ideal.span_eq_bot.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a = 0 := by simpa [RingHom.mem_ker] using ha
    simp [ha']
  intro a b h
  rwa [Ideal.Quotient.eq, hbot, Ideal.mem_bot, sub_eq_zero] at h

/-- For `φ : H → H'` a map of `BiAlg_k` (commutative cocommutative bialgebras), `coker φ` is again
an object of `BiAlg_k`, and the projection `π : H' → coker φ` is a map of `BiAlg_k` with
`π ∘ φ = η ∘ ε`. -/
theorem cokernel_commCocomm {H H' : CommCocommBialgCat.{u} R} (φ : H ⟶ H') :
    ∃ π : H' ⟶ (⟨CommBialgCat.of R (Bialgebra.Cokernel φ.hom.hom),
        haveI := H'.property; inferInstance⟩ : CommCocommBialgCat.{u} R),
      π.hom.hom.toAlgHom.comp φ.hom.hom.toAlgHom =
        (Algebra.ofId R _).comp (Bialgebra.counitAlgHom R H.obj) := by
  refine ⟨ObjectProperty.homMk (CommBialgCat.ofHom (Bialgebra.Quotient.mkBialgHom _)),
    AlgHom.ext fun h => ?_⟩
  show Ideal.Quotient.mk _ (φ.hom.hom h) = algebraMap R _ (counit (R := R) h)
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  refine Ideal.subset_span ⟨h - algebraMap R H.obj (counit h), ?_, ?_⟩
  · simp [RingHom.mem_ker]
  · simp [AlgHomClass.commutes]

end CoaugmentedSanity
