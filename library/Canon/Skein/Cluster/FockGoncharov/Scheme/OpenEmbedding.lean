import Canon.Skein.Cluster.FockGoncharov.Scheme
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod


noncomputable section

namespace AlgebraicGeometry

open CategoryTheory

universe u

theorem Scheme.Hom.flatFunctionFieldPullback_eq_functionFieldPullback {Z Y : Scheme.{u}}
    [IrreducibleSpace Z] [IrreducibleSpace Y] (f : Z ⟶ Y) [IsOpenImmersion f] :
    f.flatFunctionFieldPullback = f.functionFieldPullback :=
  rfl

theorem Scheme.Hom.apply_genericPoint_of_flat {Z Y : Scheme.{u}} [IrreducibleSpace Z]
    [IrreducibleSpace Y] (f : Z ⟶ Y) [Flat f] : f (genericPoint Z) = genericPoint Y := by
  obtain ⟨x, hx, hfx⟩ := Flat.generalizingMap f (genericPoint_specializes (f (genericPoint Z)))
  rw [← hfx, (hx.antisymm (genericPoint_specializes x)).eq]

theorem Scheme.Hom.germ_appTop_of_flat {Z Y : Scheme.{u}} [IrreducibleSpace Z]
    [IrreducibleSpace Y] (f : Z ⟶ Y) [Flat f] (x : Γ(Y, ⊤)) :
    Z.presheaf.germ ⊤ (genericPoint Z) trivial (f.appTop x) =
      f.flatFunctionFieldPullback.hom (Y.presheaf.germ ⊤ (genericPoint Y) trivial x) := by
  have h := f.germ_stalkMap ⊤ (genericPoint Z) (Set.mem_univ _)
  have h' := congrArg (fun k => k.hom x) h
  simp only [CommRingCat.comp_apply] at h'
  change Z.presheaf.germ (f ⁻¹ᵁ ⊤) _ _ (f.app ⊤ x) = _
  rw [← h', Scheme.Hom.flatFunctionFieldPullback, CommRingCat.comp_apply]
  congr 1
  simp only [TopCat.Presheaf.stalkCongr]
  exact congrArg (fun k => k.hom x) (Y.presheaf.germ_stalkSpecializes (U := ⊤) (Set.mem_univ _)
    (specializes_of_eq (Scheme.Hom.apply_genericPoint_of_flat f))).symm

theorem Scheme.Hom.flatFunctionFieldPullback_Spec_map {R K : CommRingCat.{0}} [IsDomain R]
    [IsDomain K] (σ : (Spec R).functionField →+* K)
    [Flat (Spec.map (CommRingCat.ofHom (σ.comp (algebraMap R (Spec R).functionField))))]
    (F : (Spec R).functionField) :
    (Scheme.Hom.flatFunctionFieldPullback
        (Spec.map (CommRingCat.ofHom (σ.comp (algebraMap R (Spec R).functionField))))).hom F =
      (Spec K).presheaf.germ ⊤ (genericPoint (Spec K)) trivial ((Scheme.ΓSpecIso K).inv (σ F)) := by
  have key := IsLocalization.ringHom_ext (nonZeroDivisors R) (S := (Spec R).functionField)
    (j := (Scheme.Hom.flatFunctionFieldPullback
      (Spec.map (CommRingCat.ofHom (σ.comp (algebraMap R (Spec R).functionField))))).hom)
    (k := ((Spec K).presheaf.germ ⊤ (genericPoint (Spec K)) trivial).hom.comp
      (((Scheme.ΓSpecIso K).inv).hom.comp σ))
    (RingHom.ext fun r => by
      simp only [RingHom.comp_apply]
      refine (Scheme.Hom.germ_appTop_of_flat _ ((Scheme.ΓSpecIso R).inv r)).symm.trans ?_
      congr 1
      exact (congrArg (fun g => g.hom r) (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (σ.comp (algebraMap R (Spec R).functionField))))).symm)
  exact DFunLike.congr_fun key F

theorem Spec.map_mono_of_epi {A B : CommRingCat.{u}} (f : A ⟶ B) [Epi f] : Mono (Spec.map f) :=
  show Mono (Scheme.Spec.map f.op) from inferInstance

namespace latticeTorus

theorem uniqueSums_of_free (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] : UniqueSums Λ :=
  UniqueSums.of_injective_addHom
    (Module.Free.chooseBasis ℤ Λ).repr.toLinearMap.toAddMonoidHom.toAddHom
    (Module.Free.chooseBasis ℤ Λ).repr.injective inferInstance

theorem exists_prime_ne_bot_not_mem {Λ : Type} [AddCommGroup Λ] [UniqueSums Λ]
    (r : AddMonoidAlgebra ℤ Λ) (hr : r ≠ 0) :
    ∃ q : PrimeSpectrum (AddMonoidAlgebra ℤ Λ), q.asIdeal ≠ ⊥ ∧ r ∉ q.asIdeal := by
  obtain ⟨v, hv⟩ : ∃ v, r.coeff v ≠ 0 := by
    by_contra h
    push Not at h
    exact hr (AddMonoidAlgebra.ext (Finsupp.ext fun v => by simp [h v]))
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes ((r.coeff v).natAbs + 1)
  have : Fact p.Prime := ⟨hpp⟩
  let φ := AddMonoidAlgebra.mapRingHom Λ (Int.castRingHom (ZMod p))
  refine ⟨⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩, fun h => ?_, fun h => ?_⟩
  · have hmem : (p : AddMonoidAlgebra ℤ Λ) ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_natCast, AddMonoidAlgebra.natCast_def, ZMod.natCast_self,
        AddMonoidAlgebra.single_zero]
    have h0 : (p : AddMonoidAlgebra ℤ Λ) = 0 := by
      change RingHom.ker φ = ⊥ at h
      rw [h] at hmem
      exact Ideal.mem_bot.mp hmem
    rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_eq_zero] at h0
    exact hpp.ne_zero (by exact_mod_cast h0)
  · have h1 : φ r = 0 := h
    have h2 := congrArg (fun s : AddMonoidAlgebra (ZMod p) Λ => s.coeff v) h1
    simp only [φ, AddMonoidAlgebra.coeff_mapRingHom, eq_intCast] at h2
    have h3 : ((p : ℤ)) ∣ r.coeff v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h2
    have h4 : p ∣ (r.coeff v).natAbs := Int.natCast_dvd.mp h3
    have h5 := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) h4
    omega

theorem isIntegral_of_isOpenImmersion {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
    {Z : Scheme.{0}} [Nonempty Z] (i : Z ⟶ torusScheme ℤ Λ) [IsOpenImmersion i] :
    IsIntegral Z :=
  AlgebraicGeometry.isIntegral_of_isOpenImmersion i

end latticeTorus

namespace PositiveSpace

theorem isCompatibleEmbedding_iff_of_isOpenImmersion (X : PositiveSpace.{u}) {α₀ : X.G}
    {Z : Scheme.{0}} [IsIntegral Z]
    (i : ∀ c : Σ α : X.G, α ⟶ α₀, Z ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ)
    [∀ c, IsOpenImmersion (i c)] :
    X.IsCompatibleEmbedding i ↔ ∀ c d F, (i c).functionFieldPullback.hom F =
      (i d).functionFieldPullback.hom ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F))) := by
  simp only [IsCompatibleEmbedding, Scheme.Hom.flatFunctionFieldPullback_eq_functionFieldPullback]

variable (X : PositiveSpace.{u}) (α₀ : X.G)

def chartFunctionFieldEquiv (c : Σ α : X.G, α ⟶ α₀) :
    (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField ≃+*
      (torusScheme ℤ (X.ψ.obj α₀).Λ).functionField :=
  ((latticeTorus.functionFieldEquiv _).trans (X.ψ.map c.2).pullback.symm).trans
    (latticeTorus.functionFieldEquiv _).symm

def genericEmbedding (c : Σ α : X.G, α ⟶ α₀) :
    Spec (torusScheme ℤ (X.ψ.obj α₀).Λ).functionField ⟶ torusScheme ℤ (X.ψ.obj c.1).Λ :=
  Spec.map (CommRingCat.ofHom ((X.chartFunctionFieldEquiv α₀ c).toRingHom.comp
    (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ)
      (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField)))

theorem flat_genericEmbedding (c : Σ α : X.G, α ⟶ α₀) : Flat (X.genericEmbedding α₀ c) := by
  have := functionField_isFractionRing_of_affine
    (CommRingCat.of (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ))
  exact Flat.SpecMap_iff.mpr (RingHom.Flat.comp
    (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat _ (nonZeroDivisors (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ))))
    (RingHom.Flat.of_bijective (X.chartFunctionFieldEquiv α₀ c).bijective))

theorem mono_genericEmbedding (c : Σ α : X.G, α ⟶ α₀) : Mono (X.genericEmbedding α₀ c) := by
  have := functionField_isFractionRing_of_affine
    (CommRingCat.of (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ))
  have h1 : Epi (CommRingCat.ofHom (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ)
      (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField)) :=
    IsLocalization.epi (nonZeroDivisors _) _
  have h2 : Epi (CommRingCat.ofHom (X.chartFunctionFieldEquiv α₀ c).toRingHom) :=
    inferInstanceAs (Epi (X.chartFunctionFieldEquiv α₀ c).toCommRingCatIso.hom)
  have h3 : Epi (CommRingCat.ofHom ((X.chartFunctionFieldEquiv α₀ c).toRingHom.comp
      (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ)
        (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField))) := by
    rw [CommRingCat.ofHom_comp]
    exact epi_comp _ _
  exact @Spec.map_mono_of_epi _ _ _ h3

theorem isCompatibleEmbedding_genericEmbedding :
    @IsCompatibleEmbedding X α₀ _ _ (X.genericEmbedding α₀) (X.flat_genericEmbedding α₀)
      (X.mono_genericEmbedding α₀) := by
  intro c d F
  have hc : Flat (Spec.map (CommRingCat.ofHom ((X.chartFunctionFieldEquiv α₀ c).toRingHom.comp
      (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ)
        (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField)))) := X.flat_genericEmbedding α₀ c
  have hd : Flat (Spec.map (CommRingCat.ofHom ((X.chartFunctionFieldEquiv α₀ d).toRingHom.comp
      (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj d.1).Λ)
        (torusScheme ℤ (X.ψ.obj d.1).Λ).functionField)))) := X.flat_genericEmbedding α₀ d
  refine (Scheme.Hom.flatFunctionFieldPullback_Spec_map
    (R := .of (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ))
    (X.chartFunctionFieldEquiv α₀ c).toRingHom F).trans ?_
  refine Eq.trans ?_ (Scheme.Hom.flatFunctionFieldPullback_Spec_map
    (R := .of (AddMonoidAlgebra ℤ (X.ψ.obj d.1).Λ))
    (X.chartFunctionFieldEquiv α₀ d).toRingHom _).symm
  congr 2
  have hinv : ∀ G, (X.ψ.map c.2).pullback.symm G = (X.ψ.map (Groupoid.inv c.2)).pullback G := by
    intro G
    rw [Groupoid.inv_eq_inv, Functor.map_inv, ← Groupoid.inv_eq_inv]
    rfl
  change (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map c.2).pullback.symm
      (latticeTorus.functionFieldEquiv _ F)) =
    (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map d.2).pullback.symm
      (latticeTorus.functionFieldEquiv _ ((latticeTorus.functionFieldEquiv _).symm
        ((X.ψ.map (d.2 ≫ Groupoid.inv c.2)).pullback (latticeTorus.functionFieldEquiv _ F)))))
  rw [RingEquiv.apply_symm_apply, X.ψ.map_comp]
  change _ = (latticeTorus.functionFieldEquiv _).symm ((X.ψ.map d.2).pullback.symm
    ((X.ψ.map d.2).pullback ((X.ψ.map (Groupoid.inv c.2)).pullback
      (latticeTorus.functionFieldEquiv _ F))))
  rw [RingEquiv.symm_apply_apply, hinv]

theorem not_isOpenImmersion_genericEmbedding (c : Σ α : X.G, α ⟶ α₀) :
    ¬ IsOpenImmersion (X.genericEmbedding α₀ c) := by
  intro h
  have : UniqueSums (X.ψ.obj c.1).Λ := latticeTorus.uniqueSums_of_free _
  have := functionField_isFractionRing_of_affine
    (CommRingCat.of (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ))
  have hinj : Function.Injective ((X.chartFunctionFieldEquiv α₀ c).toRingHom.comp
      (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ)
        (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField)) :=
    (X.chartFunctionFieldEquiv α₀ c).injective.comp (IsFractionRing.injective _ _)
  have hU := IsOpenImmersion.isOpen_range (X.genericEmbedding α₀ c)
  have hx : X.genericEmbedding α₀ c (genericPoint _) ∈ Set.range (X.genericEmbedding α₀ c) :=
    ⟨_, rfl⟩
  obtain ⟨_, ⟨r, rfl⟩, hxr, hrU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx hU
  have hr : r ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hxr (Ideal.zero_mem _)
  obtain ⟨q, hq, hrq⟩ := latticeTorus.exists_prime_ne_bot_not_mem r hr
  obtain ⟨x, hxq⟩ := hrU ((PrimeSpectrum.mem_basicOpen _ _).mpr hrq)
  apply hq
  rw [← hxq]
  let x' : PrimeSpectrum (torusScheme ℤ (X.ψ.obj α₀).Λ).functionField := x
  have hx' : x'.asIdeal = ⊥ := @Ideal.eq_bot_of_prime _ _ x'.asIdeal x'.isPrime
  change Ideal.comap ((X.chartFunctionFieldEquiv α₀ c).toRingHom.comp
    (algebraMap (AddMonoidAlgebra ℤ (X.ψ.obj c.1).Λ)
      (torusScheme ℤ (X.ψ.obj c.1).Λ).functionField)) x'.asIdeal = ⊥
  rw [hx', ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp hinj

end PositiveSpace

end AlgebraicGeometry
