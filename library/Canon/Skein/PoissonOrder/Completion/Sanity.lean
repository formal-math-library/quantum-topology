import Canon.AlgebraicGeometry.DModule.Transfer
import Canon.AlgebraicGeometry.PoissonScheme.Sanity
import Canon.Lemmas.ComplementaryLemmas.PoissonSheaf.FunctionAlgebra
import Canon.Lemmas.ComplementaryLemmas.PoissonSheaf.PuncturedPlane
import Canon.Skein.PoissonOrder.Completion
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits ZeroObject Opposite TopologicalSpace PowerSeries
  TensorProduct LaurentSeries

/-! ### Sheaves of Poisson orders -/

namespace ComplementaryLemmas.SheafPoissonOrderSanity

open AlgebraicGeometry PoissonSheaf

variable {k : Type u} [CommRing k]

/-- Over each affine open subset the functions are central, also those that come from a larger
one. -/
theorem commute_map_toAlgHom {X : PoissonScheme k} {A : TopCat.Sheaf (AlgCat.{u} k) X.toScheme}
    (S : SheafPoissonOrder X A) {U V : X.toScheme.affineOpens} (h : (V : X.toScheme.Opens) ≤ U)
    (f : Γ(X.toScheme, U)) (a : A.obj.obj (op (V : X.toScheme.Opens))) :
    letI := X.structureMap.sectionsAlgebra U
    Commute ((A.obj.map (homOfLE h).op).hom ((S.order U).toAlgHom f)) a := by
  let _ := X.structureMap.sectionsAlgebra V
  rw [S.map_toAlgHom h]
  exact (S.order V).commute _ a

/-- **The structure sheaf.**  The functions on a Poisson scheme are a Poisson order over themselves,
with the derivations `{f, ·}`. -/
def structureSheaf (X : PoissonScheme k) :
    SheafPoissonOrder X (pushforward (𝟙 X.toScheme) X.structureMap) where
  order U :=
    letI := X.structureMap.sectionsAlgebra U
    { toAlgHom := AlgHom.id k Γ(X.toScheme, U)
      injective := Function.injective_id
      commute := fun z a => Commute.all (S := Γ(X.toScheme, U)) z a
      finite := ⟨{1}, fun a => ⟨fun _ => a, by rw [Finset.sum_singleton, mul_one]; rfl⟩⟩
      derivation := (X.bracket U).bracket
      derivation_mul := (X.bracket U).leibniz
      derivation_toAlgHom := fun _ _ => rfl }
  map_toAlgHom _ _ := rfl
  map_derivation h f a := X.map_bracket h f a

/-- Finitely many elements generate the target of a finite ring map. -/
theorem exists_finset_of_finite {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (h : φ.Finite) : ∃ t : Finset S, ∀ a : S, ∃ c : S → R, a = ∑ x ∈ t, φ (c x) * x := by
  let _ : Algebra R S := φ.toAlgebra
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (self := h)
  refine ⟨t, fun a => ?_⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp
    (ht ▸ Submodule.mem_top : a ∈ Submodule.span R (t : Set S))
  exact ⟨c, hc.symm⟩

variable {X Y : Scheme.{u}}

/-- **Finite morphisms.**  Over a scheme with the zero bracket the functions on a finite scheme are
a Poisson order with zero derivations, if the functions below embed. -/
def ofFinite (s : X ⟶ Spec (.of k)) (f : Y ⟶ X) [IsFinite f]
    (hf : ∀ U : X.affineOpens, Function.Injective (f.app U).hom) :
    SheafPoissonOrder (zeroBracket s) (pushforward f (f ≫ s)) where
  order U :=
    letI := (zeroBracket s).structureMap.sectionsAlgebra U
    letI : Algebra k Γ(X, U.1) := s.sectionsAlgebra U.1
    letI : Algebra k Γ(Y, f ⁻¹ᵁ U.1) := (f ≫ s).sectionsAlgebra (f ⁻¹ᵁ U.1)
    { toAlgHom :=
        ({ toRingHom := (f.app U.1).hom, commutes' := app_sectionsAlgebra f s U.1 } :
          Γ(X, U.1) →ₐ[k] Γ(Y, f ⁻¹ᵁ U.1))
      injective := hf U
      commute := fun _ a => Commute.all (S := Γ(Y, f ⁻¹ᵁ U.1)) _ a
      finite := exists_finset_of_finite (φ := (f.app U.1).hom) (IsFinite.finite_app f U.1 U.2)
      derivation := (0 : Γ(X, U.1) →ₗ[k] Γ(Y, f ⁻¹ᵁ U.1) →ₗ[k] Γ(Y, f ⁻¹ᵁ U.1))
      derivation_mul := fun _ a b =>
        ((congrArg₂ (· + ·) (zero_mul b) (mul_zero a)).trans (add_zero 0)).symm
      derivation_toAlgHom := fun _ _ => (map_zero _).symm }
  map_toAlgHom h g := (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) g).symm
  map_derivation _ _ _ := map_zero _

/-- **The punctured plane.**  The functions on the plane and its line `y = 0`, side by side, are a
Poisson order over the plane with the zero bracket.  Over the plane without the origin, which is not
affine, they are not finitely generated. -/
theorem exists_order_fold (K : Type u) [Field K] (s : Spec (PlaneMinusOrigin.R K) ⟶ Spec (.of K)) :
    (∃ S : SheafPoissonOrder (zeroBracket s) (pushforward (fold K) (fold K ≫ s)),
      ∀ (U : (zeroBracket s).toScheme.affineOpens) (g : Γ((zeroBracket s).toScheme, U)),
        letI := (zeroBracket s).structureMap.sectionsAlgebra U
        (S.order U).toAlgHom g = ((fold K).app U.1).hom g) ∧
      ¬ ((fold K).app (PlaneMinusOrigin.punctured K)).hom.Finite :=
  ⟨⟨ofFinite s (fold K) fun U => fold_app_injective K U, fun _ _ => rfl⟩, not_finite_fold_app K⟩

/-- In the structure sheaf of affine four-space with the standard bracket the derivation of the
coordinate `x₁` sends `y₁` to `1`. -/
theorem structureSheaf_standard {K : Type u} [Field K]
    (U : (PoissonSchemeTest.standard K).toScheme.affineOpens) :
    letI := (PoissonSchemeTest.standard K).structureMap.sectionsAlgebra U
    ((structureSheaf (PoissonSchemeTest.standard K)).order U).derivation
        (SymplecticSpace.coord U.1 0) (SymplecticSpace.coord U.1 1) =
      (1 : Γ(SymplecticSpace.space K, U.1)) :=
  (PoissonSchemeTest.standard_bracket U.1).1

/-- Over the spectrum of a field a Poisson order is finite-dimensional. -/
theorem finite_of_field {K : Type u} [Field K]
    {A : TopCat.Sheaf (AlgCat.{u} K) (Spec (.of K)).toPresheafedSpace.carrier}
    (S : SheafPoissonOrder (zeroBracket (𝟙 (Spec (.of K)))) A) :
    Module.Finite K (A.obj.obj (op ⊤)) := by
  let X := zeroBracket (𝟙 (Spec (.of K)))
  let U : X.toScheme.affineOpens := ⟨⊤, isAffineOpen_top (Spec (.of K))⟩
  let _ := X.structureMap.sectionsAlgebra U
  have hs : Function.Surjective (algebraMap K Γ(X.toScheme, U)) := by
    have h (e) : Scheme.Hom.appLE (𝟙 (Spec (.of K))) ⊤ ⊤ e = 𝟙 Γ(Spec (.of K), ⊤) := by
      rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Spec (.of K)).presheaf.map_id _
    intro f
    refine ⟨(Scheme.ΓSpecIso (.of K)).hom f, ?_⟩
    exact (ConcreteCategory.congr_hom (h le_top) _).trans
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of K)).hom_inv_id f)
  obtain ⟨t, ht⟩ := (S.order U).finite
  refine ⟨⟨t, top_unique fun a _ => ?_⟩⟩
  obtain ⟨c, hc⟩ := ht a
  rw [hc]
  refine Submodule.sum_mem _ fun x hx => ?_
  obtain ⟨r, hr⟩ := hs (c x)
  rw [← hr, AlgHom.commutes, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

/-- The functions on the affine line are no Poisson order over the point: they are not finitely
generated. -/
theorem isEmpty_affineLine (K : Type u) [Field K] :
    IsEmpty (SheafPoissonOrder (zeroBracket (𝟙 (Spec (.of K))))
      (pushforward (Spec.map (CommRingCat.ofHom (Polynomial.C (R := K))))
        (Spec.map (CommRingCat.ofHom Polynomial.C)))) := by
  refine ⟨fun S => Polynomial.not_finite (R := K) ?_⟩
  have h1 := finite_of_field S
  let f := Spec.map (CommRingCat.ofHom (Polynomial.C (R := K)))
  let _ := f.sectionsAlgebra ⊤
  have h2 : (algebraMap K Γ(Spec (.of (Polynomial K)), ⊤)).Finite :=
    RingHom.finite_algebraMap.mpr h1
  have h3 : (Scheme.ΓSpecIso (.of (Polynomial K))).hom.hom.comp
      (algebraMap K Γ(Spec (.of (Polynomial K)), ⊤)) = Polynomial.C := by
    refine RingHom.ext fun r => ?_
    have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.C (R := K)))
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] at h
    exact (congrArg (Scheme.ΓSpecIso (.of (Polynomial K))).hom.hom
      (ConcreteCategory.congr_hom h r).symm).trans
        (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (Polynomial K))).inv_hom_id _)
  have h4 := (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (.of (Polynomial K))).hom).2).comp h2
  rw [h3] at h4
  exact RingHom.finite_algebraMap.mp h4

end ComplementaryLemmas.SheafPoissonOrderSanity

namespace TwoSidedIdeal

variable {A : Type*} [Ring A] (R : Type*) [CommRing R] [Algebra R A]

/-- The image of `a ∈ A` in every `A / Jⁿ` is a point of the completion `Â`.
Catalogue: qt-con-the-completion-of-a-along-l1-and-the-finitely-generated-modu. -/
theorem const_mem_adicCompletion (J : TwoSidedIdeal A) (a : A) :
    (fun n => Ideal.Quotient.mk (J.asIdeal ^ n) a) ∈ J.adicCompletion R :=
  fun _ => ⟨a, fun _ _ => rfl⟩

/-- Completing along `J = 0` changes nothing: a point of `Â` is the image of one `a ∈ A`.
Catalogue: qt-con-the-completion-of-a-along-l1-and-the-finitely-generated-modu. -/
theorem exists_eq_mk_of_mem_adicCompletion_bot
    {x : ∀ n : ℕ, A ⧸ (⊥ : TwoSidedIdeal A).asIdeal ^ n}
    (hx : x ∈ (⊥ : TwoSidedIdeal A).adicCompletion R) :
    ∃ a : A, ∀ n, 1 ≤ n → x n = Ideal.Quotient.mk _ a := by
  have hbot : (⊥ : TwoSidedIdeal A).asIdeal = ⊥ :=
    le_bot_iff.mp fun a ha => (TwoSidedIdeal.mem_asIdeal.mp ha : a ∈ (⊥ : TwoSidedIdeal A))
  have hpow : ∀ m, 1 ≤ m → (⊥ : TwoSidedIdeal A).asIdeal ^ m = ⊥ := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hbot, Submodule.pow_succ, Submodule.mul_bot]
  have hx' : ∀ n, ∃ a : A, ∀ m ≤ n, x m = Ideal.Quotient.mk _ a := hx
  obtain ⟨a, ha⟩ := hx' 1
  refine ⟨a, fun n hn => ?_⟩
  obtain ⟨b, hb⟩ := hx' n
  have h1 := (ha 1 le_rfl).symm.trans (hb 1 hn)
  rw [Ideal.Quotient.eq, hpow 1 le_rfl, Submodule.mem_bot] at h1
  have h2 : a = b := sub_eq_zero.mp h1
  rw [hb n le_rfl, h2]

end TwoSidedIdeal

namespace DeformationQuantization

variable {k : Type u} {A₀ : Type*} {A : Type*} [CommRing k] [CommRing A₀] [Algebra k A₀]
  [Ring A] [Algebra k⟦X⟧ A] (Q : DeformationQuantization k A₀ A) (I : Ideal A₀)

/-- `ħ ∈ J`: the ideal along `L₁` contains `ħ`, so `Â` is the `(ħ, I)`-adic completion of `A`.
Catalogue: qt-con-the-completion-of-a-along-l1-and-the-finitely-generated-modu. -/
theorem algebraMap_X_mem_idealAlong : algebraMap k⟦X⟧ A X ∈ Q.idealAlong I := by
  simp [idealAlong, TwoSidedIdeal.mem_ker, Q.reduction_algebraMap]

/-- Along the empty subscheme (`I = ⊤`, `J = A`) the completion is the zero ring.
Catalogue: qt-con-the-completion-of-a-along-l1-and-the-finitely-generated-modu. -/
theorem subsingleton_completionAlong_top : Subsingleton (Q.completionAlong ⊤) := by
  have htop : (Q.idealAlong ⊤).asIdeal = ⊤ := by
    rw [Ideal.eq_top_iff_one, TwoSidedIdeal.mem_asIdeal]
    rw [idealAlong, TwoSidedIdeal.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
  have h : ∀ n, Subsingleton (A ⧸ (Q.idealAlong ⊤).asIdeal ^ n) := fun n => by
    rw [Ideal.Quotient.subsingleton_iff, htop, Ideal.top_pow]
  exact ⟨fun x y => Subtype.ext (funext fun n => Subsingleton.elim _ _)⟩

/-- Along the empty subscheme (`L₁ = ∅`, `I = ⊤`) the lattice is all of `Â[ħ⁻¹]`.
Catalogue: qt-def-the-lattice-l1. -/
theorem latticeAlong_top : Q.latticeAlong ⊤ = ⊤ := by
  have := Q.subsingleton_completionAlong_top
  exact eq_top_iff.mpr fun x _ => Subsingleton.elim x 0 ▸ zero_mem _

/-- `ħ⁻¹ x` lies in the lattice `Â_{L₁}` for every `x ∈ Â` vanishing on `L₁`.
Catalogue: qt-def-the-lattice-l1. -/
theorem single_tmul_mem_latticeAlong (x : Q.completionAlong I) (hx : x.1 1 = 0) :
    HahnSeries.single (-1 : ℤ) (1 : k) ⊗ₜ[k⟦X⟧] x ∈ Q.latticeAlong I :=
  Algebra.subset_adjoin ⟨x, hx, rfl⟩

/-- `Â ⊆ Â_{L₁}`: `a = ħ⁻¹ (ħ a)` and `ħ a` vanishes on `L₁`.
Catalogue: qt-def-the-lattice-l1. -/
theorem one_tmul_mem_latticeAlong (a : Q.completionAlong I) :
    (1 : k⸨X⸩) ⊗ₜ[k⟦X⟧] a ∈ Q.latticeAlong I := by
  have hmem : ((X : k⟦X⟧) • a).1 1 = 0 := by
    obtain ⟨b, hb⟩ := (a.2 : ∀ n, ∃ b : A, ∀ m ≤ n, a.1 m = Ideal.Quotient.mk _ b) 1
    have h : ((X : k⟦X⟧) • a).1 1 = (X : k⟦X⟧) • a.1 1 := rfl
    rw [h, hb 1 le_rfl, Algebra.smul_def]
    show Ideal.Quotient.mk _ (algebraMap k⟦X⟧ A X) * Ideal.Quotient.mk _ b = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.pow_one, TwoSidedIdeal.mem_asIdeal]
    have hc : algebraMap k⟦X⟧ A X * b ∈ Q.idealAlong I := by
      simp only [DeformationQuantization.idealAlong, TwoSidedIdeal.mem_ker]
      simp [Q.reduction_algebraMap]
    exact hc
  have key : (1 : k⸨X⸩) ⊗ₜ[k⟦X⟧] a =
      HahnSeries.single (-1 : ℤ) (1 : k) ⊗ₜ[k⟦X⟧] ((X : k⟦X⟧) • a) := by
    rw [← TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def]
    show 1 = HahnSeries.ofPowerSeries ℤ k X * HahnSeries.single (-1) 1
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp
  rw [key]
  exact Algebra.subset_adjoin ⟨_, hmem, rfl⟩

end DeformationQuantization

namespace Algebra

/-- Multiplication by `r` is a differential operator of order `0`.
Catalogue: qt-con-rees-algebra-of-the-filtered-ring-of-differential-operators. -/
theorem mulLeft_mem_diffOps_zero (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] (r : R) :
    LinearMap.mulLeft k r ∈ diffOps k R 0 := by
  simp only [diffOps, Submodule.mem_iInf, LinearMap.mem_ker]
  intro s
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.zero_apply]
  ring

variable (k : Type u) [CommRing k]

/-- `d/dx` on `k[x]` is a differential operator of order `≤ 1`.
Catalogue: qt-con-rees-algebra-of-the-filtered-ring-of-differential-operators. -/
theorem derivative_mem_diffOps_one :
    (Polynomial.derivative : Module.End k (Polynomial k)) ∈ diffOps k (Polynomial k) 1 := by
  show _ ∈ diffOps k (Polynomial k) (0 + 1)
  simp only [diffOps, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker]
  intro r s
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.zero_apply, Polynomial.derivative_mul]
  ring

/-- `d/dx` on `k[x]` is not of order `0` (`[d/dx, x] = 1`).
Catalogue: qt-con-rees-algebra-of-the-filtered-ring-of-differential-operators. -/
theorem derivative_not_mem_diffOps_zero [Nontrivial k] :
    (Polynomial.derivative : Module.End k (Polynomial k)) ∉ diffOps k (Polynomial k) 0 := by
  simp only [diffOps, Submodule.mem_iInf, LinearMap.mem_ker, not_forall]
  refine ⟨Polynomial.X, fun h => ?_⟩
  have := LinearMap.congr_fun h 1
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, mul_one, Polynomial.derivative_X, Polynomial.derivative_one,
    mul_zero, sub_zero, LinearMap.zero_apply] at this
  exact one_ne_zero this

/-- `ħ d/dx ∈ D̂_ħ(k[x])`: the Rees algebra weights an order-`1` operator by `ħ`.
Catalogue: qt-con-rees-algebra-of-the-filtered-ring-of-differential-operators. -/
theorem monomial_derivative_mem_completedRees :
    PowerSeries.monomial 1 (Polynomial.derivative : Module.End k (Polynomial k)) ∈
      completedRees k (Polynomial k) := by
  refine Algebra.subset_adjoin fun n => ?_
  rw [PowerSeries.coeff_monomial]
  split_ifs with h
  · subst h
    exact derivative_mem_diffOps_one k
  · exact zero_mem _

/-- `ħ` acts on `D̂_ħ(R)` as `X · id`: `ħ • f` has the coefficients of `f` shifted up by one.
Catalogue: qt-con-rees-algebra-of-the-filtered-ring-of-differential-operators. -/
theorem coeff_X_smul_completedRees (R : Type*) [CommRing R] [Algebra k R]
    (f : completedRees k R) (n : ℕ) :
    coeff (n + 1) (((X : k⟦X⟧) • f : completedRees k R) : (Module.End k R)⟦X⟧) =
        coeff n (f : (Module.End k R)⟦X⟧) ∧
      coeff 0 (((X : k⟦X⟧) • f : completedRees k R) : (Module.End k R)⟦X⟧) = 0 := by
  have h : (((X : k⟦X⟧) • f : completedRees k R) : (Module.End k R)⟦X⟧) =
      X * (f : (Module.End k R)⟦X⟧) := by
    rw [Algebra.smul_def, Subalgebra.coe_mul]
    change PowerSeries.map (algebraMap k (Module.End k R)) X * _ = _
    rw [PowerSeries.map_X]
  rw [h]
  exact ⟨coeff_succ_X_mul _ _, by simp⟩

/-- Agreement with the library's Grothendieck filtration: `diffOps k R n` (order `≤ n`) is
`diffOpOrderLT (AlgHom.id k R) (n + 1)` (order `< n + 1`) of `Canon.AlgebraicGeometry.DModule`.
Catalogue: qt-con-rees-algebra-of-the-filtered-ring-of-differential-operators. -/
theorem coe_diffOps_eq_diffOpOrderLT (R : Type*) [CommRing R] [Algebra k R] (n : ℕ) :
    (diffOps k R n : Set (Module.End k R)) = diffOpOrderLT (AlgHom.id k R) (n + 1) := by
  have hc (P : Module.End k R) (r : R) : LinearMap.mulRight k (LinearMap.mulLeft k r) P -
      LinearMap.mulLeft k (LinearMap.mulLeft k r) P = diffOpCommutator (AlgHom.id k R) P r := by
    ext x
    simp [diffOpCommutator]
  induction n with
  | zero =>
    ext P
    simp only [SetLike.mem_coe, diffOps, Submodule.mem_iInf, LinearMap.mem_ker,
      mem_diffOpOrderLT_succ, diffOpOrderLT_zero, Submodule.mem_bot, LinearMap.sub_apply, hc]
  | succ n ih =>
    ext P
    simp only [SetLike.mem_coe, diffOps, Submodule.mem_iInf, Submodule.mem_comap,
      LinearMap.sub_apply, hc] at ih ⊢
    rw [mem_diffOpOrderLT_succ]
    exact forall_congr' fun r => Set.ext_iff.mp ih _

end Algebra

namespace DerivedCategory

variable (k : Type u) [CommRing k] [HasDerivedCategory.{w} (ModuleCat.{u} k⟦X⟧)]

/-- The zero complex is cohomologically complete.
Catalogue: qt-def-cohomological-completeness-kashiwara-schapira. -/
theorem isCohomologicallyComplete_zero : IsCohomologicallyComplete k 0 :=
  fun n _ => ((shiftFunctor _ n).map_isZero (isZero_zero _)).eq_of_tgt _ _

/-- `k((ħ))` itself is not cohomologically complete (`id ∈ Hom(k((ħ)), k((ħ)))`).
Catalogue: qt-def-cohomological-completeness-kashiwara-schapira. -/
theorem not_isCohomologicallyComplete_laurentSeries [Nontrivial k] :
    ¬ IsCohomologicallyComplete k
      ((singleFunctor (ModuleCat.{u} k⟦X⟧) 0).obj (ModuleCat.of k⟦X⟧ k⸨X⸩)) := by
  intro h
  have h0 := h 0 ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} k⟦X⟧)) ℤ).inv.app
    ((singleFunctor (ModuleCat.{u} k⟦X⟧) 0).obj (ModuleCat.of k⟦X⟧ k⸨X⸩)))
  have h1 := (shiftFunctorZero (DerivedCategory (ModuleCat.{u} k⟦X⟧)) ℤ).inv_hom_id_app
    ((singleFunctor (ModuleCat.{u} k⟦X⟧) 0).obj (ModuleCat.of k⟦X⟧ k⸨X⸩))
  rw [h0, zero_comp] at h1
  have hz : IsZero ((singleFunctor (ModuleCat.{u} k⟦X⟧) 0).obj (ModuleCat.of k⟦X⟧ k⸨X⸩)) :=
    (IsZero.iff_id_eq_zero _).mpr h1.symm
  have h2 : 𝟙 (ModuleCat.of k⟦X⟧ k⸨X⸩) = 0 :=
    (singleFunctor (ModuleCat.{u} k⟦X⟧) 0).map_injective (hz.eq_of_src _ _)
  obtain ⟨a, b, hab⟩ := exists_pair_ne k⸨X⸩
  have ha : a = 0 := by simpa using congrArg (fun g => g.hom a) h2
  have hb : b = 0 := by simpa using congrArg (fun g => g.hom b) h2
  exact hab (ha.trans hb.symm)

end DerivedCategory

/-- GJS Def. 3.1 (`ħ`-complete): a `k⟦ħ⟧`-module `M` is `ħ`-complete iff the natural map
`M → M̂ = lim_n M / ħⁿ M` is an isomorphism (a bijective linear map); Mathlib's
`IsAdicComplete (Ideal.span {ħ}) M`, which the module uses for it, is exactly this.
Catalogue: qt-def-adic-completeness. -/
theorem isAdicComplete_span_X_iff_bijective_of (k : Type u) [CommRing k] (M : Type*)
    [AddCommGroup M] [Module k⟦X⟧ M] :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) M ↔
      Function.Bijective (AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) M) :=
  AdicCompletion.of_bijective_iff.symm

