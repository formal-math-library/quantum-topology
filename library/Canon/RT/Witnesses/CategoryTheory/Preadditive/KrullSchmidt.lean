import Canon.CategoryTheory.Preadditive.KrullSchmidt
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.SimpleModule.Basic

open CategoryTheory Limits Module

namespace RT.Witnesses.CategoryTheory.Preadditive.KrullSchmidt

attribute [local instance] Abelian.hasFiniteBiproducts

section General

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- In a preadditive category, an object with local endomorphism ring is indecomposable. -/
theorem indecomposable_of_isLocalRing {X : C} [IsLocalRing (End X)] : Indecomposable X := by
  refine ⟨fun hX => one_ne_zero (α := End X) (hX.eq_of_src _ _), fun Y Z i => ?_⟩
  let e₁ : End X := i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv
  let e₂ : End X := i.hom ≫ biprod.snd ≫ biprod.inr ≫ i.inv
  have hsum : e₁ + e₂ = 1 := by
    rw [End.one_def]
    change i.hom ≫ _ + i.hom ≫ _ = _
    rw [← Preadditive.comp_add, ← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
      ← Preadditive.add_comp, biprod.total]
    simp
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with h | h
  · rw [isUnit_iff_isIso] at h
    have h0 : e₁ ≫ e₂ = e₁ ≫ 0 := by simp [e₁, e₂]
    have he : e₂ = 0 := (cancel_epi e₁).1 h0
    right
    rw [IsZero.iff_id_eq_zero]
    have : biprod.inr ≫ i.inv ≫ e₂ ≫ i.hom ≫ biprod.snd = 𝟙 Z := by simp [e₂]
    rw [← this, he]
    simp
  · rw [isUnit_iff_isIso] at h
    have h0 : e₂ ≫ e₁ = e₂ ≫ 0 := by simp [e₁, e₂]
    have he : e₁ = 0 := (cancel_epi e₂).1 h0
    left
    rw [IsZero.iff_id_eq_zero]
    have : biprod.inl ≫ i.inv ≫ e₁ ≫ i.hom ≫ biprod.fst = 𝟙 Y := by simp [e₁]
    rw [← this, he]
    simp

end General

section Exact

variable {A : Type*} [Category A] [Abelian A]

theorem isInflation_iff_mono {X Y : A} (i : X ⟶ Y) :
    ExactCategory.IsInflation (fun S : ShortComplex A => S.ShortExact) i ↔ Mono i := by
  constructor
  · rintro ⟨Z, p, w, hS⟩
    exact hS.mono_f
  · intro _
    refine ⟨cokernel i, cokernel.π i, cokernel.condition i, ?_⟩
    exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }

theorem isDeflation_iff_epi {Y Z : A} (p : Y ⟶ Z) :
    ExactCategory.IsDeflation (fun S : ShortComplex A => S.ShortExact) p ↔ Epi p := by
  constructor
  · rintro ⟨X, i, w, hS⟩
    exact hS.epi_g
  · intro _
    refine ⟨kernel p, kernel.ι p, kernel.condition p, ?_⟩
    exact { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }

variable (A) in
/-- The exact structure of an abelian category: the conflations are the short exact sequences. -/
noncomputable def abelianExactCategory : ExactCategory A where
  conflation S := S.ShortExact
  kernel_cokernel S hS := by
    have := hS.mono_f
    have := hS.epi_g
    exact ⟨⟨hS.exact.fIsKernel⟩, ⟨hS.exact.gIsCokernel⟩⟩
  of_iso e hS := ShortComplex.shortExact_of_iso e hS
  of_split S r s hr hs hid :=
    (⟨r, s, hr, hs, hid⟩ : S.Splitting).shortExact
  inflation_comp i j hi hj := by
    rw [isInflation_iff_mono] at hi hj ⊢
    infer_instance
  deflation_comp p q hp hq := by
    rw [isDeflation_iff_epi] at hp hq ⊢
    infer_instance
  deflation_pullback p c hp := by
    rw [isDeflation_iff_epi] at hp
    exact ⟨pullback p c, pullback.fst p c, pullback.snd p c, IsPullback.of_hasPullback p c,
      (isDeflation_iff_epi _).2 inferInstance⟩
  inflation_pushout i c hi := by
    rw [isInflation_iff_mono] at hi
    exact ⟨pushout i c, pushout.inl i c, pushout.inr i c, IsPushout.of_hasPushout i c,
      (isInflation_iff_mono _).2 inferInstance⟩

end Exact

section FG

variable {K : Type} [Field K]

theorem finrank_eq_of_iso {V W : FGModuleCat.{0} K} (i : V ≅ W) :
    finrank K V = finrank K W :=
  (FGModuleCat.isoToLinearEquiv i).finrank_eq

theorem nonempty_iso_of_finrank_eq {V W : FGModuleCat.{0} K}
    (h : finrank K V = finrank K W) : Nonempty (V ≅ W) :=
  ⟨(ModuleCat.isFG K).isoMk (LinearEquiv.ofFinrankEq V W h).toModuleIso⟩

theorem isZero_iff_finrank_eq_zero (V : FGModuleCat.{0} K) :
    IsZero V ↔ finrank K V = 0 := by
  rw [IsZero.iff_id_eq_zero, Module.finrank_zero_iff]
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx : (𝟙 V : V ⟶ V).hom.hom x = (0 : V ⟶ V).hom.hom x := by rw [h]
    have hy : (𝟙 V : V ⟶ V).hom.hom y = (0 : V ⟶ V).hom.hom y := by rw [h]
    simp at hx hy
    rw [hx, hy]
  · intro h
    ext x
    exact Subsingleton.elim _ _

theorem finrank_biprod (Y Z : FGModuleCat.{0} K) :
    finrank K ↑(Y ⊞ Z) = finrank K Y + finrank K Z := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K))
  rw [← Module.finrank_prod]
  exact (((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).mapBiprod Y Z ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv).finrank_eq

theorem finrank_biproduct_line (n : ℕ) :
    finrank K ↑(⨁ fun _ : Fin n => FGModuleCat.of K K) = n := by
  have e := (((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).mapBiproduct
    (fun _ : Fin n => FGModuleCat.of K K) ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv)
  exact e.finrank_eq.trans (Module.finrank_fin_fun K)

theorem finrank_eq_one_of_indecomposable {V : FGModuleCat.{0} K} (h : Indecomposable V) :
    finrank K V = 1 := by
  have h0 : finrank K V ≠ 0 := fun h' => h.1 ((isZero_iff_finrank_eq_zero V).2 h')
  obtain ⟨m, hm⟩ : ∃ m, finrank K V = m + 1 := Nat.exists_eq_succ_of_ne_zero h0
  cases m with
  | zero => simpa using hm
  | succ m =>
    exfalso
    obtain ⟨i⟩ := nonempty_iso_of_finrank_eq (V := V)
      (W := FGModuleCat.of K K ⊞ FGModuleCat.of K (Fin (m + 1) → K))
      (by rw [hm, finrank_biprod]; simp [add_comm])
    rcases h.2 _ _ i with h1 | h1 <;> rw [isZero_iff_finrank_eq_zero] at h1 <;> simp at h1

theorem indecomposable_of_finrank_eq_one {V : FGModuleCat.{0} K} (h : finrank K V = 1) :
    Indecomposable V := by
  refine ⟨fun h' => by rw [isZero_iff_finrank_eq_zero] at h'; omega, fun Y Z i => ?_⟩
  have := finrank_eq_of_iso i
  rw [finrank_biprod, h] at this
  simp only [isZero_iff_finrank_eq_zero]
  omega

theorem isLocalRing_of_finrank_eq_one {V : FGModuleCat.{0} K} (h : finrank K V = 1) :
    IsLocalRing (End V) := by
  have hV : ¬ IsZero V := fun h' => by rw [isZero_iff_finrank_eq_zero] at h'; omega
  have : Nontrivial (End V) := ⟨⟨1, 0, fun h' => hV ((IsZero.iff_id_eq_zero V).2 h')⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  by_cases hf : f = 0
  · right
    rw [hf, sub_zero]
    exact isUnit_one
  · left
    have : IsSimpleModule K V :=
      (isSimpleModule_iff ..).mpr (is_simple_module_of_finrank_eq_one h)
    have hb : Function.Bijective f.hom.hom :=
      LinearMap.bijective_of_ne_zero fun h' => hf (FGModuleCat.hom_ext (h'.trans rfl))
    let e := LinearEquiv.ofBijective f.hom.hom hb
    rw [isUnit_iff_isIso]
    refine ⟨⟨(ModuleCat.isFG K).homMk (ModuleCat.ofHom e.symm.toLinearMap), ?_, ?_⟩⟩
    · ext x
      exact e.symm_apply_apply x
    · ext x
      exact e.apply_symm_apply x

/-- Finite-dimensional vector spaces over a field form a Krull–Schmidt category. -/
theorem isKrullSchmidt_fgModuleCat : IsKrullSchmidt (FGModuleCat.{0} K) where
  exists_iso_biproduct V :=
    ⟨finrank K V, fun _ => FGModuleCat.of K K,
      fun _ => indecomposable_of_finrank_eq_one (Module.finrank_self K),
      nonempty_iso_of_finrank_eq (finrank_biproduct_line _).symm⟩
  indecomposable_iff_isLocalRing _ :=
    ⟨fun h => isLocalRing_of_finrank_eq_one (finrank_eq_one_of_indecomposable h),
      fun _ => indecomposable_of_isLocalRing⟩

end FG

/-- The category of finite-dimensional `ℚ`-vector spaces is Krull–Schmidt; its
indecomposables are the lines, whose endomorphism ring `ℚ` is local. -/
theorem isKrullSchmidt_fgModuleCat_rat : IsKrullSchmidt (FGModuleCat.{0} ℚ) :=
  isKrullSchmidt_fgModuleCat

/-- The abelian exact structure on finite-dimensional `ℚ`-vector spaces, whose
conflations are the short exact sequences `0 → V₁ → V₂ → V₃ → 0`. -/
noncomputable def exactCategory_fgModuleCat_rat : ExactCategory (FGModuleCat.{0} ℚ) :=
  abelianExactCategory _

/-- On the free monoidal category on `Bool`, a monoidal groupoid, inversion of morphisms
is an antiinvolution. -/
noncomputable def antiInvolution_freeMonoidal_bool :
    AntiInvolution (FreeMonoidalCategory Bool) where
  map f := inv f
  map_id X := by simp
  map_comp f g := by simp
  map_map f := by simp
  map_tensorHom f g := by simp
  map_associator X Y Z := by simp
  map_leftUnitor X := by simp
  map_rightUnitor X := by simp

end RT.Witnesses.CategoryTheory.Preadditive.KrullSchmidt

