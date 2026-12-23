import Canon.RepresentationTheory.Lie.CategoryO.Projective
import Canon.RepresentationTheory.Lie.CategoryO.Basic.Sanity

universe u

open CategoryTheory UniversalEnvelopingAlgebra Polynomial

open scoped ModuleCat TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CategoryOSanity

variable {K : Type u} [Field K]

local notation "𝒰" => UniversalEnvelopingAlgebra K K

/-- `Γ_𝔭 K[X] = 0`: no nonzero vector of `K[X]` is locally finite. -/
theorem finitePart_polynomial : finitePart K[X] (⊤ : LieSubalgebra K K) = ⊥ := by
  unfold finitePart
  refine sSup_eq_bot.mpr fun N hN => (Submodule.eq_bot_iff N).mpr fun p hp => ?_
  have hN' : ∀ m ∈ N, IsFiniteVector (⊤ : LieSubalgebra K K) m := hN
  by_contra hp0
  exact polynomial_not_isFiniteVector hp0 (hN' p hp)

/-- `Γ_𝔭` of a finite-dimensional module is the whole module. -/
theorem finitePart_jordan : finitePart (Fin 2 → K) (⊤ : LieSubalgebra K K) = ⊤ := by
  unfold finitePart
  exact eq_top_iff.mpr (le_sSup (show ∀ m ∈ (⊤ : Submodule 𝒰 (Fin 2 → K)),
    IsFiniteVector (⊤ : LieSubalgebra K K) m from
      fun m _ => isLocallyFinite_of_finiteDimensional _ _ m))

/-- The Zuckerman functor kills `K[X]`. -/
theorem zuckermanFunctor_polynomial :
    Subsingleton ((zuckermanFunctor (⊤ : LieSubalgebra K K)).obj (ModuleCat.of 𝒰 K[X])) := by
  dsimp only [zuckermanFunctor]
  rw [moduleOfAlgebraModule_eq K[X], finitePart_polynomial]
  infer_instance

/-- Local finiteness passes to quotients. -/
theorem isLocallyFinite_quotient {L : Type*} [LieRing L] [LieAlgebra K L] {P : Type*}
    [AddCommGroup P] [Module K P] [Module (UniversalEnvelopingAlgebra K L) P]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) P] {𝔭 : LieSubalgebra K L}
    (hP : IsLocallyFinite P 𝔭) (N : Submodule (UniversalEnvelopingAlgebra K L) P) :
    IsLocallyFinite (P ⧸ N) 𝔭 := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    obtain ⟨V, hmV, hV, hst⟩ := hP m
    refine ⟨V.map (N.mkQ.restrictScalars K), ⟨m, hmV, rfl⟩, inferInstance, ?_⟩
    rintro y hy _ ⟨v, hv, rfl⟩
    exact ⟨_, hst y hy v hv, (N.mkQ.map_smul _ _)⟩

/-- A locally `U(𝔭)`-finite module is its own maximal locally finite quotient. -/
theorem finiteQuotientKernel_eq_bot {L : Type*} [LieRing L] [LieAlgebra K L] {P : Type*}
    [AddCommGroup P] {_ : Module K P} [Module (UniversalEnvelopingAlgebra K L) P]
    {_ : IsScalarTower K (UniversalEnvelopingAlgebra K L) P} {𝔭 : LieSubalgebra K L}
    (hP : IsLocallyFinite P 𝔭) : finiteQuotientKernel P 𝔭 = ⊥ :=
  eq_bot_iff.mpr (sInf_le (isLocallyFinite_quotient hP ⊥))

/-- The submodule `X ^ n · K[X]` of `K[X]`. -/
def xPowSubmodule (n : ℕ) : Submodule 𝒰 K[X] where
  carrier := {p | X ^ n ∣ p}
  add_mem' := dvd_add
  zero_mem' := dvd_zero _
  smul_mem' u p hp := by
    let S : Subalgebra K 𝒰 :=
      { carrier := {u | ∀ p : K[X], X ^ n ∣ p → X ^ n ∣ u • p}
        mul_mem' := fun ha hb p hp => by rw [mul_smul]; exact ha _ (hb p hp)
        add_mem' := fun ha hb p hp => by rw [add_smul]; exact dvd_add (ha p hp) (hb p hp)
        algebraMap_mem' := fun c p hp => by
          rw [algebraMap_smul, Polynomial.smul_eq_C_mul]; exact dvd_mul_of_dvd_right hp _ }
    refine mem_of_ι_mem S (fun x p hp => ?_) u p hp
    rw [poly_ι_smul, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _

/-- `K[X] ⧸ X ^ n` is finite-dimensional. -/
instance (n : ℕ) : FiniteDimensional K (K[X] ⧸ xPowSubmodule (K := K) n) := by
  have : Module.Finite K (degreeLT K n) := Module.Finite.equiv (degreeLTEquiv K n).symm
  refine Module.Finite.of_surjective
    (((xPowSubmodule n).mkQ.restrictScalars K).comp (degreeLT K n).subtype) fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H q =>
    have hdeg : q %ₘ X ^ n ∈ degreeLT K n := by
      rw [mem_degreeLT, ← degree_X_pow (R := K) n]
      exact degree_modByMonic_lt q (monic_X_pow n)
    refine ⟨⟨q %ₘ X ^ n, hdeg⟩, (Submodule.Quotient.eq _).mpr ⟨-(q /ₘ X ^ n), ?_⟩⟩
    change q %ₘ X ^ n - q = X ^ n * -(q /ₘ X ^ n)
    linear_combination modByMonic_add_div q (X ^ n)

/-- `K` acts on `K[X]` through `algebraMap K U` by the scalar multiplication of `K[X]`. -/
theorem poly_algebraMap_smul (c : K) (p : K[X]) : algebraMap K 𝒰 c • p = C c * p := by
  change lift K (lineHom (LinearMap.mulLeft K (X : K[X]))) (algebraMap K 𝒰 c) p = _
  rw [AlgHom.commutes, ← Polynomial.smul_eq_C_mul]
  rfl

/-- The kernel of `K[X] → Q_⊤ K[X]` is `0`: the quotients `K[X] ⧸ X ^ n` are finite-dimensional
and separate the points of `K[X]`. -/
theorem finiteQuotientKernel_polynomial :
    finiteQuotientKernel K[X] (⊤ : LieSubalgebra K K) = ⊥ := by
  refine eq_bot_iff.mpr fun p hp => (Submodule.mem_bot 𝒰).mpr ?_
  by_contra hp0
  have hdvd : X ^ (p.natDegree + 1) ∣ p := Submodule.mem_sInf.mp hp
    (xPowSubmodule (p.natDegree + 1)) (isLocallyFinite_of_finiteDimensional _ _)
  have := natDegree_le_of_dvd hdvd hp0
  rw [natDegree_X_pow] at this
  omega

/-- `finiteQuotientKernel_polynomial` for any `K`-structure on `K[X]` compatible with the
`U`-action (such as the one of `ModuleCat.of U K[X]`, through `algebraMap`). -/
theorem finiteQuotientKernel_polynomial' (iK : Module K K[X])
    (iT : @IsScalarTower K 𝒰 K[X] _ _ iK.toSMul) :
    @finiteQuotientKernel K _ K _ _ K[X] _ iK _ iT (⊤ : LieSubalgebra K K) = ⊥ := by
  have e : iK = Polynomial.module := Module.ext' _ _ fun c p => by
    rw [← @algebraMap_smul K _ 𝒰 _ _ K[X] _ _ iK iT c p, poly_algebraMap_smul,
      Polynomial.smul_eq_C_mul]
  subst e
  exact finiteQuotientKernel_polynomial

/-- `Q_⊤ K² ≠ 0`: a finite-dimensional module is its own maximal locally finite quotient. -/
theorem bernsteinFunctor_jordan :
    Nontrivial ((bernsteinFunctor (⊤ : LieSubalgebra K K)).obj (ModuleCat.of 𝒰 (Fin 2 → K))) := by
  dsimp only [bernsteinFunctor]
  rw [finiteQuotientKernel_eq_bot]
  · exact Submodule.Quotient.nontrivial_iff.mpr bot_ne_top
  · rw [moduleOfAlgebraModule_eq (Fin 2 → K)]
    exact isLocallyFinite_of_finiteDimensional _ _

/-- `Q_⊤ K[X] ≠ 0` although `Γ_⊤ K[X] = 0` and `K[X] ∉ O^⊤`: off `O` the maximal locally finite
quotient need not exist, and `Q_𝔭` is the quotient by the intersection, here `K[X]` itself. -/
theorem bernsteinFunctor_polynomial :
    Nontrivial ((bernsteinFunctor (⊤ : LieSubalgebra K K)).obj (ModuleCat.of 𝒰 K[X])) := by
  dsimp only [bernsteinFunctor]
  rw [finiteQuotientKernel_polynomial' _ _]
  exact Submodule.Quotient.nontrivial_iff.mpr bot_ne_top

theorem ι_one_mem_center : ι K (1 : K) ∈ Subalgebra.center K 𝒰 := by
  have hx : ∀ x : K, ι K x ∈ Subalgebra.centralizer K {ι K (1 : K)} := by
    intro x
    rw [Subalgebra.mem_centralizer_iff]
    rintro g rfl
    rw [show x = x • (1 : K) by simp, map_smul, mul_smul_comm, smul_mul_assoc]
  exact Subalgebra.mem_center_iff.mpr fun u =>
    (((Subalgebra.mem_centralizer_iff K).mp (mem_of_ι_mem _ hx u)) _ rfl).symm

/-- For `θ = (x)` (`x` central, acting on `K²` by the nilpotent `N ≠ 0`), `e₂` is killed by `θ²`
but not by `θ`: it lies in the `θ`-primary component. -/
theorem jordan_mem_primaryComponent :
    (Pi.single 1 1 : Fin 2 → K) ∈
      primaryComponent (Ideal.span {⟨ι K (1 : K), ι_one_mem_center⟩}) (Fin 2 → K) := by
  refine ⟨2, fun z hz => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hz
  obtain ⟨w, rfl⟩ := hz
  simp only [MulMemClass.coe_mul, pow_two, mul_smul]
  rw [jordan_ι_smul, jordan_ι_smul]
  simp [jordanEnd]

/-- `P_⊤ = 0`: the `⊤`-primary component of any module is zero. -/
theorem primaryProjection_top {L : Type*} [LieRing L] [LieAlgebra K L]
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :
    Subsingleton ((primaryProjection ⊤).obj M) := by
  refine ⟨fun ⟨a, n, ha⟩ ⟨b, k, hb⟩ => Subtype.ext ?_⟩
  have ha' := ha 1 (by rw [Ideal.top_pow]; exact Submodule.mem_top)
  have hb' := hb 1 (by rw [Ideal.top_pow]; exact Submodule.mem_top)
  simp only [OneMemClass.coe_one, one_smul] at ha' hb'
  change a = b
  rw [ha', hb']

/-- `K²` (finite-dimensional, centre acting through a non-semisimple quotient) lies in `C`. -/
theorem jordan_mem_zFiniteCategory : zFiniteCategory K K (ModuleCat.of 𝒰 (Fin 2 → K)) := by
  let φ : Subalgebra.center K 𝒰 →ₐ[K] Module.End K (Fin 2 → K) :=
    (lift K (lineHom (jordanEnd (K := K)))).comp (Subalgebra.center K 𝒰).val
  refine ⟨Module.Finite.of_restrictScalars_finite K 𝒰 (Fin 2 → K), RingHom.ker φ,
    Module.Finite.of_injective (Ideal.kerLiftAlg φ).toLinearMap (Ideal.kerLiftAlg_injective φ),
    fun z hz m => ?_⟩
  exact (LinearMap.congr_fun ((RingHom.mem_ker).mp hz) m :)

/-- `K²` as an object of `C`. -/
noncomputable abbrev jordanC : (zFiniteCategory.{u, u, u} K K).FullSubcategory :=
  ⟨ModuleCat.of 𝒰 (Fin 2 → K), jordan_mem_zFiniteCategory⟩

/-- `T_V` sends the zero morphism to zero. -/
theorem tensoringFunctor_map_zero {L : Type*} [LieRing L] [LieAlgebra K L]
    (V M N : ModuleCat.{u} (UniversalEnvelopingAlgebra K L))
    (y : (Bialgebra.tensoringFunctor K V).obj M) :
    ((Bialgebra.tensoringFunctor K V).map (0 : M ⟶ N)).hom y = 0 := by
  change (((0 : M ⟶ N).hom.restrictScalars K).lTensor V) y = 0
  rw [ModuleCat.hom_zero, LinearMap.restrictScalars_zero, LinearMap.lTensor_zero]
  rfl

/-- The constant functor at `K² ≠ 0` is not projective (a summand of `T_V` sends `0` to `0`). -/
theorem const_not_isProjectiveFunctor :
    ¬ IsProjectiveFunctor K K ((Functor.const _).obj (jordanC (K := K))) := by
  rintro ⟨V, -, ⟨R⟩⟩
  let Y := jordanC (K := K)
  let g : Y ⟶ Y := ObjectProperty.homMk 0
  have h : (𝟙 (ModuleCat.of 𝒰 (Fin 2 → K)) ≫ R.i.app Y) =
      R.i.app Y ≫ (Bialgebra.tensoringFunctor K V).map 0 := R.i.naturality g
  rw [Category.id_comp] at h
  have hi : ∀ x : Fin 2 → K, (R.i.app Y).hom x = 0 := fun x => by
    rw [h, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact tensoringFunctor_map_zero V _ _ _
  have hr : ∀ x : Fin 2 → K, (R.r.app Y).hom ((R.i.app Y).hom x) = x := fun x =>
    congrArg (fun f => ModuleCat.Hom.hom f x) (NatTrans.congr_app R.retract Y)
  have := hr (Pi.single 1 1)
  rw [hi, map_zero] at this
  have hne : (Pi.single 1 1 : Fin 2 → K) ≠ 0 := by simp
  exact hne this.symm

/-- The module `K` with `x` acting by `x`, as an object of `O^⊤` (`𝔥 = 𝔟 = 𝔭 = ⊤`). -/
noncomputable def scalarOP : ParabolicCategoryO.{u, u, u} (⊤ : LieSubalgebra K K) ⊤ ⊤ :=
  ⟨ModuleCat.of 𝒰 (Fin 1 → K), (parabolicCategoryO_of_iff _ _ _ _).mpr
    ⟨(categoryO_of_iff _ _ _).mp scalar_mem_categoryO, isLocallyFinite_of_finiteDimensional _ _⟩⟩

/-- `I_⊤` sends the object `K` of `O^⊤` to the module `K` and its zero endomorphism to the zero
map; a constant functor (which sends `0` to an identity) or a functor with another value on `K`
fails this.
Catalogue: qt-def-zuckerman-functor. -/
theorem parabolicInclusion_test :
    ((parabolicInclusion (⊤ : LieSubalgebra K K) ⊤ ⊤).obj scalarOP).obj =
        ModuleCat.of 𝒰 (Fin 1 → K) ∧
      ((parabolicInclusion (⊤ : LieSubalgebra K K) ⊤ ⊤).map
        (ObjectProperty.homMk 0 : scalarOP ⟶ scalarOP)).hom = 0 :=
  ⟨rfl, rfl⟩

/-- `Γ_⊤` is neither the zero functor nor the identity: it keeps the finite-dimensional `K² ≠ 0`
whole and kills `K[X]` (`zuckermanFunctor_polynomial`).
Catalogue: qt-def-zuckerman-functor. -/
theorem zuckermanFunctor_test :
    Nontrivial ((zuckermanFunctor (⊤ : LieSubalgebra K K)).obj (ModuleCat.of 𝒰 (Fin 2 → K))) ∧
      Subsingleton ((zuckermanFunctor (⊤ : LieSubalgebra K K)).obj (ModuleCat.of 𝒰 K[X])) := by
  refine ⟨?_, zuckermanFunctor_polynomial⟩
  dsimp only [zuckermanFunctor]
  rw [moduleOfAlgebraModule_eq (Fin 2 → K), finitePart_jordan]
  show Nontrivial ↥(⊤ : Submodule 𝒰 (Fin 2 → K))
  exact ⟨⟨⟨Pi.single 1 1, Submodule.mem_top⟩, 0, fun h => by
    simpa using congrArg Subtype.val h⟩⟩

/-- `P_θ` for `θ = (x)` keeps the nonzero vector `e₂` of `K²`, while `P_⊤ K² = 0`: the projection
is neither the zero functor nor the identity.
Catalogue: qt-def-projective-functor. -/
theorem primaryProjection_test :
    Nontrivial ((primaryProjection (Ideal.span {⟨ι K (1 : K), ι_one_mem_center⟩})).obj
        (ModuleCat.of 𝒰 (Fin 2 → K))) ∧
      Subsingleton ((primaryProjection (⊤ : Ideal (Subalgebra.center K 𝒰))).obj
        (ModuleCat.of 𝒰 (Fin 2 → K))) := by
  refine ⟨?_, primaryProjection_top _⟩
  dsimp only [primaryProjection]
  refine ⟨⟨⟨Pi.single 1 1, jordan_mem_primaryComponent⟩, 0, fun h => ?_⟩⟩
  have h' := congrArg Subtype.val h
  exact one_ne_zero (congrFun h' 1 : (Pi.single 1 1 : Fin 2 → K) 1 = 0)

/-- The zero module lies in `C` (the centre acts through `Z ⧸ Z = 0`). -/
theorem punit_mem_zFiniteCategory : zFiniteCategory K K (ModuleCat.of 𝒰 PUnit.{u + 1}) := by
  have : Subsingleton (Subalgebra.center K 𝒰 ⧸ (⊤ : Ideal (Subalgebra.center K 𝒰))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact ⟨inferInstance, ⊤, inferInstance, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The zero module as an object of `C`. -/
noncomputable abbrev zeroC : (zFiniteCategory.{u, u, u} K K).FullSubcategory :=
  ⟨ModuleCat.of 𝒰 PUnit.{u + 1}, punit_mem_zFiniteCategory⟩

/-- The constant functor at `0` is projective: it is a retract of `T_0`. -/
theorem const_zero_isProjectiveFunctor :
    IsProjectiveFunctor K K ((Functor.const _).obj (zeroC (K := K))) := by
  have h0 : ∀ {N : ModuleCat.{u} 𝒰} (f g : ModuleCat.of 𝒰 PUnit.{u + 1} ⟶ N), f = g :=
    fun f g => ModuleCat.hom_ext (LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero])
  have h1 : ∀ {N : ModuleCat.{u} 𝒰} (f g : N ⟶ ModuleCat.of 𝒰 PUnit.{u + 1}), f = g :=
    fun f g => ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  exact ⟨ModuleCat.of 𝒰 PUnit.{u + 1}, inferInstance,
    ⟨{ i := { app := fun _ => 0, naturality := fun _ _ _ => h0 _ _ }
       r := { app := fun _ => 0, naturality := fun _ _ _ => h1 _ _ }
       retract := NatTrans.ext (funext fun _ => h0 _ _) }⟩⟩

/-- `IsProjectiveFunctor` holds of the constant functor at `0` (a retract of `T_0`) and fails for
the constant functor at `K² ≠ 0`: it is neither always true nor always false.
Catalogue: qt-def-projective-functor. -/
theorem isProjectiveFunctor_test :
    IsProjectiveFunctor K K ((Functor.const _).obj (zeroC (K := K))) ∧
      ¬ IsProjectiveFunctor K K ((Functor.const _).obj (jordanC (K := K))) :=
  ⟨const_zero_isProjectiveFunctor, const_not_isProjectiveFunctor⟩

/-- The finitely-generated clause of `C` is Mathlib's `Module.Finite`, i.e. `⊤.FG`
(`Module.finite_def`), and its finite-dimensional quotient is `Module.Finite K`.
Catalogue: qt-def-projective-functor. -/
theorem zFiniteCategory_iff_fg {L : Type*} [LieRing L] [LieAlgebra K L]
    (M : ModuleCat.{u} (UniversalEnvelopingAlgebra K L)) :
    zFiniteCategory K L M ↔ (⊤ : Submodule (UniversalEnvelopingAlgebra K L) M).FG ∧
      ∃ I : Ideal (Subalgebra.center K (UniversalEnvelopingAlgebra K L)),
        Module.Finite K (Subalgebra.center K (UniversalEnvelopingAlgebra K L) ⧸ I) ∧
          ∀ z ∈ I, ∀ m : M, (z : UniversalEnvelopingAlgebra K L) • m = 0 :=
  and_congr Module.finite_def Iff.rfl

end CategoryOSanity
