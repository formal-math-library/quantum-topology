import Canon.Skein.Teichmuller.Higher.Motivic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Data.Fin.Parity
import Mathlib.LinearAlgebra.Quotient.Basic

open Finsupp Module TensorProduct
open scoped MatrixGroups

noncomputable section

namespace HigherTeichmuller

universe u

section Configurations

variable (G X : Type u) [Group G] [MulAction G X]

abbrev ConfigurationChains (n : ℕ) : Type u :=
  MulAction.orbitRel.Quotient G (Fin n → X) →₀ ℤ

variable {G X}

def configuration {n : ℕ} (x : Fin n → X) : ConfigurationChains G X n :=
  Finsupp.single (Quotient.mk _ x) 1

variable (G X) in
def configurationBoundary (n : ℕ) :
    ConfigurationChains G X (n + 1) →+ ConfigurationChains G X n :=
  Finsupp.liftAddHom fun q => zmultiplesHom _ <| Quotient.liftOn q
    (fun x => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • configuration (G := G) (x ∘ i.succAbove))
    fun x y h => by
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
      refine Finset.sum_congr rfl fun i _ => ?_
      have hq : (Quotient.mk _ ((g • y) ∘ i.succAbove) : MulAction.orbitRel.Quotient G _) =
          Quotient.mk _ (y ∘ i.succAbove) := Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
      simp only [configuration, hq]

variable (G X) in
def configurationComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (ConfigurationChains G X n))
    (fun n => ModuleCat.ofHom (configurationBoundary G X n).toIntLinearMap) fun n => by
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      AddMonoidHom.coe_toIntLinearMap, ModuleCat.hom_zero, LinearMap.zero_apply]
    have hd : ∀ (k : ℕ) (y : Fin (k + 1) → X), configurationBoundary G X k (configuration y) =
        ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • configuration (G := G) (y ∘ i.succAbove) :=
      fun k y => by
        simp only [configurationBoundary, configuration, liftAddHom_apply_single,
          zmultiplesHom_apply, one_smul, Quotient.liftOn_mk]
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | single q k =>
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rw [show Finsupp.single (Quotient.mk _ x) k = k • configuration (G := G) x by
        simp only [configuration, smul_single, smul_eq_mul, mul_one], map_zsmul, map_zsmul]
      refine (congrArg (k • ·) ?_).trans (smul_zero k)
      rw [hd, map_sum]
      simp only [map_zsmul, hd, Finset.smul_sum, smul_smul, ← pow_add]
      rw [← Finset.sum_product']
      refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
        (fun p _ => ?_) (fun p _ _ h => Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h))
        (fun _ _ => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        fun p _ => Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
          (Fin.predAbove_predAbove_succAbove p.1 p.2)
      simp only [Function.comp_def, Fin.succAbove_succAbove_succAbove_predAbove,
        Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, add_neg_cancel]

variable (G) in
def configurationSpan (m : ℕ) (S : ∀ n, Set (Fin n → X)) (n : ℕ) :
    Submodule ℤ (ConfigurationChains G X n) :=
  Submodule.span ℤ (configuration (G := G) '' {x | m ≤ n ∧ x ∈ S n})

variable (G) in
def configurationSpanBoundary (m : ℕ) (S : ∀ n, Set (Fin n → X))
    (hS : ∀ n, m ≤ n → ∀ x ∈ S (n + 1), ∀ i : Fin (n + 1), x ∘ i.succAbove ∈ S n) (n : ℕ) :
    configurationSpan G m S (n + 1) →ₗ[ℤ] configurationSpan G m S n :=
  if h : m ≤ n then (configurationBoundary G X n).toIntLinearMap.restrict fun c hc => by
    refine (Submodule.span_le.2 ?_ : configurationSpan G m S (n + 1) ≤
      Submodule.comap (configurationBoundary G X n).toIntLinearMap (configurationSpan G m S n)) hc
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap,
      configurationBoundary, configuration, liftAddHom_apply_single, zmultiplesHom_apply,
      one_smul, Quotient.liftOn_mk]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, ⟨h, hS n h x hx i⟩, rfl⟩)
  else 0

variable (G) in
def configurationSubcomplex (m : ℕ) (S : ∀ n, Set (Fin n → X))
    (hS : ∀ n, m ≤ n → ∀ x ∈ S (n + 1), ∀ i : Fin (n + 1), x ∘ i.succAbove ∈ S n) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (configurationSpan G m S n))
    (fun n => ModuleCat.ofHom (configurationSpanBoundary G m S hS n)) fun n => by
    have h2 := congrArg ModuleCat.Hom.hom
      ((configurationComplex G X).d_comp_d (n + 1 + 1) (n + 1) n)
    simp only [configurationComplex, ChainComplex.of_d, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom] at h2
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, configurationSpanBoundary]
    split_ifs
    all_goals first
      | exact Subtype.ext (LinearMap.congr_fun h2 (c : ConfigurationChains G X (n + 1 + 1)))
      | simp only [LinearMap.zero_apply, map_zero]

end Configurations

section Vectors

variable (F : Type u) [Field F]

def genericConfigurations (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (n : ℕ) : Set (Fin n → V) :=
  {x | ∀ (k : ℕ) (e : Fin k ↪ Fin n), k ≤ finrank F V → LinearIndependent F (x ∘ e)}

def grassmannianComplex (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  configurationSubcomplex (V ≃ₗ[F] V) (finrank F V) (genericConfigurations F V)
    fun _ _ _ hx i => by intro k e hk; exact hx k (e.trans (Fin.succAboveEmb i)) hk

open Classical in
def transportedConfiguration (k : ℕ) {Q : Type u} [AddCommGroup Q] [Module F Q] {n : ℕ}
    (y : Fin n → Q) : ConfigurationChains ((Fin k → F) ≃ₗ[F] (Fin k → F)) (Fin k → F) n :=
  if h : Nonempty (Q ≃ₗ[F] (Fin k → F)) then configuration (h.some ∘ y) else 0

def bigrassmannianVertical (n : ℕ) :
    ConfigurationChains ((Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (Fin 3 → F) (n + 1) →+
      ConfigurationChains ((Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (Fin 2 → F) n :=
  Finsupp.liftAddHom fun q => zmultiplesHom _ <| Quotient.liftOn q
    (fun x => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
      transportedConfiguration F 2 ((F ∙ x i).mkQ ∘ x ∘ i.succAbove)) fun x y hxy => by
    obtain ⟨σ, rfl⟩ := MulAction.orbitRel_apply.1 hxy
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have hmap : (F ∙ y i).map (σ : (Fin 3 → F) →ₗ[F] (Fin 3 → F)) = F ∙ (σ • y) i := by
      rw [Submodule.map_span, Set.image_singleton]; rfl
    set τ := Submodule.Quotient.equiv _ _ σ hmap
    have hτ : (F ∙ (σ • y) i).mkQ ∘ (σ • y) ∘ i.succAbove =
        τ ∘ ((F ∙ y i).mkQ ∘ y ∘ i.succAbove) := by
      funext j
      simp only [τ, Function.comp_apply, Submodule.Quotient.equiv_apply, Submodule.mkQ_apply,
        Submodule.mapQ_apply, Pi.smul_apply, LinearEquiv.smul_def, LinearEquiv.coe_coe]
    rw [hτ]
    unfold transportedConfiguration
    by_cases h : Nonempty (((Fin 3 → F) ⧸ F ∙ y i) ≃ₗ[F] (Fin 2 → F))
    · have h' : Nonempty (((Fin 3 → F) ⧸ F ∙ (σ • y) i) ≃ₗ[F] (Fin 2 → F)) :=
        ⟨τ.symm.trans h.some⟩
      rw [dif_pos h, dif_pos h']
      refine congrArg (Finsupp.single · 1) (Quotient.sound (MulAction.orbitRel_apply.2
        ⟨(h.some.symm.trans τ).trans h'.some, funext fun j => ?_⟩))
      simp only [Pi.smul_apply, LinearEquiv.smul_def, LinearEquiv.trans_apply,
        Function.comp_apply, LinearEquiv.symm_apply_apply]
    · rw [dif_neg h, dif_neg fun ⟨e⟩ => h ⟨τ.trans e⟩]

local notation "S₃" => configurationSpan ((Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) 4
  (genericConfigurations F (Fin 3 → F))
local notation "S₂" => configurationSpan ((Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) 3
  (genericConfigurations F (Fin 2 → F))

def bigrassmannianComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (S₃ n × S₂ n)) (fun n => ModuleCat.ofHom <|
    let D₃ := configurationSpanBoundary _ _ _ (fun _ _ _ hx i => by
      intro k e hk; exact hx k (e.trans (Fin.succAboveEmb i)) hk) n
    let D₂ := configurationSpanBoundary _ _ _ (fun _ _ _ hx i => by
      intro k e hk; exact hx k (e.trans (Fin.succAboveEmb i)) hk) n
    let V : S₃ (n + 1) →ₗ[ℤ] S₂ n := (bigrassmannianVertical F n).toIntLinearMap.restrict
      fun c hc => by
      refine (Submodule.span_le.2 ?_ : S₃ (n + 1) ≤
        Submodule.comap (bigrassmannianVertical F n).toIntLinearMap (S₂ n)) hc
      rintro _ ⟨x, ⟨hm, hx⟩, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, AddMonoidHom.coe_toIntLinearMap,
        bigrassmannianVertical, configuration, liftAddHom_apply_single, zmultiplesHom_apply,
        one_smul, Quotient.liftOn_mk]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      unfold transportedConfiguration
      split_ifs with h
      · refine Submodule.subset_span ⟨_, ⟨by omega, fun k e hk => ?_⟩, rfl⟩
        have hk' : k + 1 ≤ finrank F (Fin 3 → F) := by
          simp only [finrank_fin_fun] at hk ⊢; omega
        have hli : LinearIndependent F (Fin.cons (x i) (x ∘ i.succAbove ∘ e)) := by
          have := hx (k + 1) ⟨Fin.cons i (i.succAbove ∘ e), Fin.cons_injective_iff.2
            ⟨fun ⟨j, hj⟩ => Fin.succAbove_ne i (e j) hj,
              Fin.succAbove_right_injective.comp e.injective⟩⟩ hk'
          rwa [Function.Embedding.coeFn_mk, Fin.comp_cons] at this
        obtain ⟨hv, hnot⟩ := linearIndependent_finCons.1 hli
        have hq := hv.map (f := (F ∙ x i).mkQ) (by
          rw [Submodule.ker_mkQ]
          exact Submodule.disjoint_span_singleton.2 fun hmem => absurd hmem hnot)
        exact hq.map' _ (LinearEquiv.ker _)
      · exact zero_mem _
    LinearMap.prod (D₃ ∘ₗ LinearMap.fst ℤ _ _)
      (V ∘ₗ LinearMap.fst ℤ _ _ + D₂ ∘ₗ LinearMap.snd ℤ _ _))
    fun n => by
    have h3 := congrArg ModuleCat.Hom.hom
      ((configurationSubcomplex ((Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) 4
        (genericConfigurations F (Fin 3 → F)) fun _ _ _ hx i => by
          intro k e hk; exact hx k (e.trans (Fin.succAboveEmb i)) hk).d_comp_d
        (n + 1 + 1) (n + 1) n)
    have h2 := congrArg ModuleCat.Hom.hom
      ((configurationSubcomplex ((Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) 3
        (genericConfigurations F (Fin 2 → F)) fun _ _ _ hx i => by
          intro k e hk; exact hx k (e.trans (Fin.succAboveEmb i)) hk).d_comp_d
        (n + 1 + 1) (n + 1) n)
    simp only [configurationSubcomplex, ChainComplex.of_d,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom] at h3 h2
    have hd : ∀ (k : ℕ) (y : Fin (k + 1) → (Fin 3 → F)),
        configurationBoundary _ _ k (configuration (G := (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) y) =
          ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • configuration (y ∘ i.succAbove) := fun k y => by
      simp only [configurationBoundary, configuration, liftAddHom_apply_single,
        zmultiplesHom_apply, one_smul, Quotient.liftOn_mk]
    have hv : ∀ (k : ℕ) (y : Fin (k + 1) → (Fin 3 → F)),
        bigrassmannianVertical F k (configuration y) = ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
          transportedConfiguration F 2 ((F ∙ y i).mkQ ∘ y ∘ i.succAbove) := fun k y => by
      simp only [bigrassmannianVertical, configuration, liftAddHom_apply_single,
        zmultiplesHom_apply, one_smul, Quotient.liftOn_mk]
    have hdt : ∀ {Q : Type u} [AddCommGroup Q] [Module F Q] (z : Fin (n + 1) → Q),
        configurationBoundary _ _ n (transportedConfiguration F 2 z) =
          ∑ l : Fin (n + 1),
            (-1 : ℤ) ^ (l : ℕ) • transportedConfiguration F 2 (z ∘ l.succAbove) := by
      intro Q _ _ z
      by_cases h : Nonempty (Q ≃ₗ[F] (Fin 2 → F))
      · simp only [transportedConfiguration, dif_pos h, configurationBoundary, configuration,
          liftAddHom_apply_single, zmultiplesHom_apply, one_smul, Quotient.liftOn_mk]; rfl
      · simp only [transportedConfiguration, dif_neg h, map_zero, smul_zero,
          Finset.sum_const_zero]
    have hanti : ∀ c : ConfigurationChains ((Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (Fin 3 → F) (n + 2),
        bigrassmannianVertical F n (configurationBoundary _ _ (n + 1) c) +
          configurationBoundary _ _ n (bigrassmannianVertical F (n + 1) c) = 0 := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp only [map_zero, add_zero]
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb, add_zero]
      | single q k =>
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        rw [show Finsupp.single (Quotient.mk _ x) k = k • configuration x by
          simp only [configuration, smul_single, smul_eq_mul, mul_one], map_zsmul, map_zsmul,
          map_zsmul, map_zsmul, ← smul_add]
        refine (congrArg (k • ·) ?_).trans (smul_zero k)
        rw [hd, hv, map_sum, map_sum]
        simp only [map_zsmul, hv, hdt, Finset.smul_sum, smul_smul, ← pow_add]
        rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
          add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
        have he : Function.Involutive fun p : Fin (n + 2) × Fin (n + 1) =>
            (p.1.succAbove p.2, p.2.predAbove p.1) := fun p =>
          Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
            (Fin.predAbove_predAbove_succAbove p.1 p.2)
        refine Fintype.sum_equiv (he.toPerm _) _ _ fun p => ?_
        simp only [Function.Involutive.coe_toPerm, Function.comp_def,
          Fin.succAbove_succAbove_succAbove_predAbove,
          Fin.neg_one_pow_succAbove_add_predAbove, neg_smul, neg_neg]
        rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun ⟨a, b⟩ => ?_)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, LinearMap.prod_apply, LinearMap.add_apply, LinearMap.coe_fst,
      LinearMap.coe_snd, Function.prod, map_add]
    refine Prod.ext (LinearMap.congr_fun h3 a) ?_
    have hb := LinearMap.congr_fun h2 b
    simp only [LinearMap.comp_apply] at hb
    change _ = 0 at hb
    simp only [hb, add_zero]
    simp only [configurationSpanBoundary]
    split_ifs <;> first
      | omega
      | (simp only [LinearMap.zero_apply, map_zero, add_zero, Prod.snd_zero]; done)
      | exact Subtype.ext (by
          simp only [Submodule.coe_add, LinearMap.coe_restrict_apply, Prod.snd_zero,
            ZeroMemClass.coe_zero]
          exact hanti a)

open AddCommGroup ExteriorSquare BlochGroup Additive

open Classical in
private def grassmannianBlochFormula3 :
    ConfigurationChains ((Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (Fin 2 → F) 3 →+
      ExteriorSquare (Additive Fˣ) ⊗[ℤ] ℚ :=
  Finsupp.liftAddHom fun q => zmultiplesHom _ <| Quotient.liftOn q
    (fun x => if h : det2 (x 0) (x 1) ≠ 0 ∧ det2 (x 1) (x 2) ≠ 0 ∧ det2 (x 2) (x 0) ≠ 0 then
      (wedge (ofMul (Units.mk0 _ h.1)) (ofMul (Units.mk0 _ h.2.1)) +
        wedge (ofMul (Units.mk0 _ h.2.1)) (ofMul (Units.mk0 _ h.2.2)) +
        wedge (ofMul (Units.mk0 _ h.2.2)) (ofMul (Units.mk0 _ h.1))) ⊗ₜ[ℤ] (1 : ℚ)
      else 0) fun x y hxy => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hxy
    obtain ⟨d, hd, hg⟩ : ∃ d : F, d ≠ 0 ∧ ∀ u w, det2 (g u) (g w) = det2 u w * d := by
      have hv : ∀ v : Fin 2 → F, g v = v 0 • g (Pi.single 0 1) + v 1 • g (Pi.single 1 1) :=
        fun v => by
          rw [← map_smul, ← map_smul, ← map_add]
          congr 1
          funext i
          fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply,
            smul_eq_mul] <;> norm_num
      have hg : ∀ u w : Fin 2 → F,
          det2 (g u) (g w) = det2 u w * det2 (g (Pi.single 0 1)) (g (Pi.single 1 1)) := by
        intro u w
        rw [hv u, hv w]
        simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      refine ⟨_, fun h0 => ?_, hg⟩
      have h1 := hg (g.symm (Pi.single 0 1)) (g.symm (Pi.single 1 1))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h0, mul_zero] at h1
      norm_num [det2] at h1
    have hgy : ∀ i j, det2 ((g • y) i) ((g • y) j) = det2 (y i) (y j) * d :=
      fun i j => hg _ _
    have hsym : ∀ a b : Additive Fˣ, wedge a b + wedge b a = 0 := fun a b => by
      show QuotientAddGroup.mk' _ (a ⊗ₜ b) + QuotientAddGroup.mk' _ (b ⊗ₜ a) = 0
      rw [← map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.subset_closure ⟨a, b, rfl⟩
    dsimp only
    by_cases h : det2 (y 0) (y 1) ≠ 0 ∧ det2 (y 1) (y 2) ≠ 0 ∧ det2 (y 2) (y 0) ≠ 0
    · have h' : det2 ((g • y) 0) ((g • y) 1) ≠ 0 ∧ det2 ((g • y) 1) ((g • y) 2) ≠ 0 ∧
          det2 ((g • y) 2) ((g • y) 0) ≠ 0 := by
        simp only [hgy]
        exact ⟨mul_ne_zero h.1 hd, mul_ne_zero h.2.1 hd, mul_ne_zero h.2.2 hd⟩
      rw [dif_pos h, dif_pos h']
      set D : Additive Fˣ := ofMul (Units.mk0 d hd)
      have hU : ∀ i j (h₁ : det2 ((g • y) i) ((g • y) j) ≠ 0) (h₂ : det2 (y i) (y j) ≠ 0),
          ofMul (Units.mk0 _ h₁) = ofMul (Units.mk0 _ h₂) + D := fun i j h₁ h₂ => by
        rw [← ofMul_mul]
        congr 1
        ext
        simp only [Units.val_mk0, Units.val_mul, hgy]
      rw [hU 0 1 _ h.1, hU 1 2 _ h.2.1, hU 2 0 _ h.2.2]
      have hs : ∀ a : Additive Fˣ, wedge a D = -wedge D a :=
        fun a => eq_neg_of_add_eq_zero_left (hsym a D)
      have hDD : ∀ t : ExteriorSquare (Additive Fˣ),
          (t + (3 : ℤ) • wedge D D) ⊗ₜ[ℤ] (1 : ℚ) = t ⊗ₜ[ℤ] (1 : ℚ) := by
        intro t
        have h2 : (2 : ℤ) • wedge D D = 0 := by rw [two_smul]; exact hsym D D
        have hq : wedge D D ⊗ₜ[ℤ] (1 : ℚ) = 0 := by
          rw [show (1 : ℚ) = (2 : ℤ) • (1 / 2 : ℚ) by norm_num, ← TensorProduct.smul_tmul, h2,
            TensorProduct.zero_tmul]
        rw [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', hq, smul_zero, add_zero]
      refine Eq.trans ?_ (hDD _)
      congr 1
      simp only [map_add, AddMonoidHom.add_apply, hs (ofMul (Units.mk0 _ h.1)),
        hs (ofMul (Units.mk0 _ h.2.1)), hs (ofMul (Units.mk0 _ h.2.2))]
      abel
    · have h' : ¬ (det2 ((g • y) 0) ((g • y) 1) ≠ 0 ∧ det2 ((g • y) 1) ((g • y) 2) ≠ 0 ∧
          det2 ((g • y) 2) ((g • y) 0) ≠ 0) := by
        simp only [hgy]
        exact fun h' => h ⟨left_ne_zero_of_mul h'.1, left_ne_zero_of_mul h'.2.1,
          left_ne_zero_of_mul h'.2.2⟩
      rw [dif_neg h, dif_neg h']

def grassmannianBlochMap3 : S₂ 3 →+ ExteriorSquare (Additive Fˣ) ⊗[ℤ] ℚ :=
  (grassmannianBlochFormula3 F).comp (S₂ 3).subtype.toAddMonoidHom

private def grassmannianBlochFormula4 :
    ConfigurationChains ((Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (Fin 2 → F) 4 →+ BlochGroup F :=
  Finsupp.liftAddHom fun q => zmultiplesHom _ <| Quotient.liftOn q
    (fun x => BlochGroup.symbol (BlochGroup.crossRatio (x 0) (x 1) (x 2) (x 3)))
    fun x y hxy => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 hxy
    obtain ⟨d, hd, hg⟩ : ∃ d : F, d ≠ 0 ∧ ∀ u w, det2 (g u) (g w) = det2 u w * d := by
      have hv : ∀ v : Fin 2 → F, g v = v 0 • g (Pi.single 0 1) + v 1 • g (Pi.single 1 1) :=
        fun v => by
          rw [← map_smul, ← map_smul, ← map_add]
          congr 1
          funext i
          fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply,
            smul_eq_mul] <;> norm_num
      have hg : ∀ u w : Fin 2 → F,
          det2 (g u) (g w) = det2 u w * det2 (g (Pi.single 0 1)) (g (Pi.single 1 1)) := by
        intro u w
        rw [hv u, hv w]
        simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      refine ⟨_, fun h0 => ?_, hg⟩
      have h1 := hg (g.symm (Pi.single 0 1)) (g.symm (Pi.single 1 1))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h0, mul_zero] at h1
      norm_num [det2] at h1
    dsimp only
    simp only [BlochGroup.crossRatio, Pi.smul_apply, LinearEquiv.smul_def, hg]
    rw [show ∀ a b c e d : F, a * d * (b * d) / (c * d * (e * d)) =
        a * b * (d * d) / (c * e * (d * d)) from fun _ _ _ _ _ => by ring,
      mul_div_mul_right _ _ (mul_ne_zero hd hd)]

def grassmannianBlochMap4 : S₂ 4 →+ BlochGroup F :=
  (grassmannianBlochFormula4 F).comp (S₂ 4).subtype.toAddMonoidHom

def bigrassmannianBlochMap3 : S₂ 3 →+ ExteriorSquare (Additive Fˣ) ⊗[ℤ] ℚ :=
  grassmannianBlochMap3 F

def bigrassmannianBlochMap4 : S₃ 4 × S₂ 4 →+ BlochGroup F :=
  (grassmannianBlochMap4 F).comp (AddMonoidHom.snd _ _)

end Vectors

end HigherTeichmuller
