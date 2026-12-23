import Canon.CategoryTheory.Quotient.KrullSchmidt
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Simple


universe v u

namespace QT.Witnesses.CategoryTheory.Quotient.KrullSchmidt

open _root_.CategoryTheory _root_.CategoryTheory.Limits

noncomputable section

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C]

def push {K X : C} (ι : K ⟶ X) [Mono ι] (A : Subobject K) : Subobject X :=
  Subobject.mk (A.arrow ≫ ι)

def pushHom {K X : C} (ι : K ⟶ X) [Mono ι] :
    (Subobject.simpleQuotientRel K).Hom (Subobject.simpleQuotientRel X) where
  toFun := push ι
  map_rel' {A B} h := by
    obtain ⟨hAB, hs⟩ := h
    have w : Subobject.ofLE A B hAB ≫ (B.arrow ≫ ι) = A.arrow ≫ ι := by
      rw [← Category.assoc, Subobject.ofLE_arrow]
    refine ⟨Subobject.mk_le_mk_of_comm _ w, ?_⟩
    change Simple (cokernel (Subobject.ofLE _ _ (Subobject.mk_le_mk_of_comm _ w)))
    rw [Subobject.ofLE_mk_le_mk_of_comm _ w]
    exact Simple.of_iso (cokernelEpiComp _ _ ≪≫ cokernelCompIsIso _ _)

theorem nonempty_series_of_mono {K X : C} (ι : K ⟶ X) [Mono ι]
    (hK : Nonempty (JordanHolderSeries K)) (hS : Simple (cokernel ι)) :
    Nonempty (JordanHolderSeries X) := by
  obtain ⟨s⟩ := hK
  let t := s.toRelSeries.map (pushHom ι)
  have hlast : Subobject.simpleQuotientRel X (t.last, ⊤) := by
    have ht : t.last = Subobject.mk (s.last.arrow ≫ ι) := rfl
    rw [ht, s.last_eq_top, Subobject.top_eq_id]
    have w : ((⊤ : Subobject K).arrow ≫ ι) ≫ 𝟙 X = (⊤ : Subobject K).arrow ≫ ι :=
      Category.comp_id _
    refine ⟨Subobject.mk_le_mk_of_comm _ w, ?_⟩
    change Simple (cokernel (Subobject.ofLE _ _ (Subobject.mk_le_mk_of_comm _ w)))
    rw [Subobject.ofLE_mk_le_mk_of_comm _ w]
    exact Simple.of_iso (cokernelEpiComp _ _ ≪≫ cokernelCompIsIso _ _ ≪≫ cokernelEpiComp _ _)
  refine ⟨⟨t.snoc ⊤ hlast, ?_, by simp⟩⟩
  rw [RelSeries.head_snoc]
  change Subobject.mk (s.head.arrow ≫ ι) = ⊥
  rw [s.head_eq_bot, Subobject.mk_eq_bot_iff_zero, Subobject.bot_arrow, zero_comp]

theorem nonempty_series_of_isZero {X : C} (hX : IsZero X) : Nonempty (JordanHolderSeries X) := by
  have := Subobject.subsingleton_of_isZero hX
  exact ⟨⟨RelSeries.singleton _ ⊥, rfl, Subsingleton.elim _ _⟩⟩

end Generic

section FG

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

instance hasFiniteBiproducts_fg : HasFiniteBiproducts (FGModuleCat.{0} ℚ) :=
  Abelian.hasFiniteBiproducts

theorem finrank_eq_of_iso {X Y : FGModuleCat.{0} ℚ} (e : X ≅ Y) :
    Module.finrank ℚ X = Module.finrank ℚ Y :=
  (FGModuleCat.isoToLinearEquiv e).finrank_eq

theorem nonempty_iso_of_finrank_eq (X Y : FGModuleCat.{0} ℚ)
    (h : Module.finrank ℚ X = Module.finrank ℚ Y) : Nonempty (X ≅ Y) :=
  ⟨(LinearEquiv.ofFinrankEq X Y h).toFGModuleCatIso⟩

theorem isZero_iff_finrank_eq_zero (X : FGModuleCat.{0} ℚ) :
    IsZero X ↔ Module.finrank ℚ X = 0 := by
  rw [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    have : Subsingleton X := subsingleton_of_forall_eq 0 fun x => by
      simpa using congrArg (fun f : X ⟶ X => f.hom.hom x) h
    exact Module.finrank_zero_of_subsingleton
  · intro h
    have : Subsingleton X := Module.finrank_zero_iff.1 h
    ext x
    exact Subsingleton.elim _ _

theorem finrank_biprod (Y Z : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (Y ⊞ Z : FGModuleCat.{0} ℚ) = Module.finrank ℚ Y + Module.finrank ℚ Z := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have := preservesBinaryBiproduct_of_preservesBiproduct F Y Z
  have : Module.Finite ℚ (F.obj Y) := inferInstanceAs (Module.Finite ℚ Y)
  have : Module.Finite ℚ (F.obj Z) := inferInstanceAs (Module.Finite ℚ Z)
  refine ((F.mapBiprod Y Z ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq).trans ?_
  exact Module.finrank_prod

theorem finrank_biproduct {n : ℕ} (Y : Fin n → FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (⨁ Y : FGModuleCat.{0} ℚ) = ∑ i, Module.finrank ℚ (Y i) := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  have : ∀ i, Module.Finite ℚ ((F.obj ∘ Y) i) := fun i => inferInstanceAs (Module.Finite ℚ (Y i))
  refine ((F.mapBiproduct Y ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv.finrank_eq).trans ?_
  exact Module.finrank_pi_fintype ℚ

instance simple_self : Simple (FGModuleCat.of ℚ ℚ) := by
  have : Simple ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).obj (FGModuleCat.of ℚ ℚ)) :=
    (simple_iff_isSimpleModule' _).2 (inferInstanceAs (IsSimpleModule ℚ ℚ))
  exact Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) _

theorem indecomposable_iff_finrank_eq_one (X : FGModuleCat.{0} ℚ) :
    Indecomposable X ↔ Module.finrank ℚ X = 1 := by
  constructor
  · rintro ⟨h0, h⟩
    rw [isZero_iff_finrank_eq_zero] at h0
    by_contra h1
    set d := Module.finrank ℚ X
    let Y := FGModuleCat.of ℚ ℚ
    let Z := FGModuleCat.of ℚ (Fin (d - 1) → ℚ)
    have hY : Module.finrank ℚ Y = 1 := Module.finrank_self ℚ
    have hZ : Module.finrank ℚ Z = d - 1 := Module.finrank_fin_fun ℚ
    obtain ⟨e⟩ := nonempty_iso_of_finrank_eq X (Y ⊞ Z) (by rw [finrank_biprod, hY, hZ]; omega)
    rcases h Y Z e with hz | hz <;> rw [isZero_iff_finrank_eq_zero] at hz <;> omega
  · intro h1
    refine ⟨fun h0 => by rw [isZero_iff_finrank_eq_zero] at h0; omega, fun Y Z e => ?_⟩
    have := finrank_eq_of_iso e
    rw [finrank_biprod] at this
    simp only [isZero_iff_finrank_eq_zero]
    omega

theorem hasKrullSchmidtDecomposition_fgModuleCat :
    HasKrullSchmidtDecomposition (FGModuleCat.{0} ℚ) where
  exists_iso_biproduct X := by
    refine ⟨Module.finrank ℚ X, fun _ => FGModuleCat.of ℚ ℚ,
      fun _ => (indecomposable_iff_finrank_eq_one _).2 (Module.finrank_self ℚ), ?_⟩
    refine nonempty_iso_of_finrank_eq _ _ ?_
    rw [finrank_biproduct]
    simp [Module.finrank_self]
  exists_equiv_of_iso {m n} Y Z hY hZ := by
    rintro ⟨e⟩
    have hY1 := fun i => (indecomposable_iff_finrank_eq_one (Y i)).1 (hY i)
    have hZ1 := fun j => (indecomposable_iff_finrank_eq_one (Z j)).1 (hZ j)
    have hmn : m = n := by
      have := finrank_eq_of_iso e
      rw [finrank_biproduct, finrank_biproduct] at this
      simpa [hY1, hZ1] using this
    exact ⟨finCongr hmn, fun i => nonempty_iso_of_finrank_eq _ _ (by rw [hY1, hZ1])⟩

theorem isJordanHolderCategory_fgModuleCat : IsJordanHolderCategory (FGModuleCat.{0} ℚ) := by
  suffices h : ∀ d (X : FGModuleCat.{0} ℚ), Module.finrank ℚ X = d →
      Nonempty (JordanHolderSeries X) from ⟨fun X => h _ X rfl⟩
  intro d
  induction d with
  | zero => exact fun X hX => nonempty_series_of_isZero ((isZero_iff_finrank_eq_zero X).2 hX)
  | succ d ih =>
    intro X hX
    let K := FGModuleCat.of ℚ (Fin d → ℚ)
    let S := FGModuleCat.of ℚ ℚ
    have hK : Module.finrank ℚ K = d := Module.finrank_fin_fun ℚ
    obtain ⟨e⟩ := nonempty_iso_of_finrank_eq X (K ⊞ S)
      (by rw [finrank_biprod, hK, hX]; simp [S, Module.finrank_self])
    refine nonempty_series_of_mono (biprod.inl ≫ e.inv) (ih K hK) ?_
    have : Simple (biprod.inlCokernelCofork K S).pt := simple_self
    exact Simple.of_iso (cokernelCompIsIso _ _ ≪≫
      (cokernelIsCokernel _).coconePointUniqueUpToIso (biprod.isCokernelInlCokernelFork K S))

end FG

section LinearCongruence

variable {C : Type u} [Category.{v} C] [Preadditive C] (k : Type*) [CommRing k] [Linear k C]

theorem isLinearCongruence_linearIdealRel (S : MorphismProperty C) :
    HomRel.IsLinearCongruence k (S.linearIdealRel k) where
  toCongruence := inferInstance
  add _ _ _ _ _ _ hf hg r hr hS := hr.add _ _ _ _ (hf r hr hS) (hg r hr hS)
  smul a _ _ _ _ h r hr hS := hr.smul a _ _ (h r hr hS)

end LinearCongruence

def finiteRank : MorphismProperty (ModuleCat.{0} ℚ) :=
  fun _ _ f => FiniteDimensional ℚ (LinearMap.range f.hom)

theorem isLinearCongruence_finiteRank :
    HomRel.IsLinearCongruence ℚ (finiteRank.linearIdealRel ℚ) :=
  isLinearCongruence_linearIdealRel ℚ finiteRank

theorem finiteRank_id_rel_zero :
    finiteRank.linearIdealRel ℚ (𝟙 (ModuleCat.of ℚ ℚ)) 0 :=
  fun _ _ hS => hS _ (inferInstanceAs (FiniteDimensional ℚ (LinearMap.range _)))


end

end QT.Witnesses.CategoryTheory.Quotient.KrullSchmidt
