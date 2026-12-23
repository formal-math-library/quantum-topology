import Canon.Algebra.Homology.SpectralSequence.Basic.Widening.Agreement
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LateTerms
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Order.Bounds.OrderIso

/-!
# Limits of the terms of a spectral sequence of modules

## Main results

* `Supplements.WebsterWilliamson.nonempty_limit_lateTerms_iso`: the limit of the terms is the
  module `E_∞`.
-/

open CategoryTheory Limits Opposite SpectralSequence.Agreement

universe v

namespace Supplements.WebsterWilliamson

variable {R : Type*} [Ring R]

/-- Quotients of subobjects of a module are quotients of submodules. -/
theorem nonempty_cokernel_equiv {M : ModuleCat.{v} R} {U V : Subobject M} (h : U ≤ V)
    {N₁ N₂ : Submodule R M} (h₁ : M.subobjectModule U = N₁) (h₂ : M.subobjectModule V = N₂) :
    Nonempty ((cokernel (U.ofLE V h) : ModuleCat.{v} R) ≃ₗ[R] N₂ ⧸ N₁.comap N₂.subtype) := by
  subst h₁ h₂
  let e : (V : ModuleCat.{v} R) ≃ₗ[R] M.subobjectModule V :=
    LinearEquiv.ofInjective V.arrow.hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have hv (u) : V.arrow.hom ((U.ofLE V h).hom u) = U.arrow.hom u :=
    congr($(Subobject.ofLE_arrow h).hom u)
  refine ⟨(ModuleCat.cokernelIsoRangeQuotient (U.ofLE V h)).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ e ?_)⟩
  ext x
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (hv u).symm⟩
  · rintro ⟨u, hu⟩
    exact ⟨_, ⟨u, rfl⟩, Subtype.ext ((hv u).trans hu)⟩

/-- Upper bounds of subobjects are upper bounds of submodules. -/
theorem isLUB_iff_iSup_eq_top {P L : Type*} [PartialOrder P] [OrderTop P] [CompleteLattice L]
    (s : P ≃o L) {F : ℤ → P} : IsLUB (Set.range F) ⊤ ↔ ⨆ p, s (F p) = ⊤ := by
  rw [← s.isLUB_image', s.map_top, ← Set.range_comp]
  exact ⟨IsLUB.iSup_eq, fun h ↦ h ▸ isLUB_iSup⟩

/-- Lower bounds of subobjects are lower bounds of submodules. -/
theorem isGLB_iff_iInf_eq_bot {P L : Type*} [PartialOrder P] [OrderBot P] [CompleteLattice L]
    (s : P ≃o L) {F : ℤ → P} : IsGLB (Set.range F) ⊥ ↔ ⨅ p, s (F p) = ⊥ :=
  isLUB_iff_iSup_eq_top s.dual

/-- The limit of a decreasing sequence of modules is its intersection. -/
theorem nonempty_limit_iso {G : ℕᵒᵖ ⥤ ModuleCat.{v} R}
    (hG : ∀ n : ℕ, Mono (G.map (homOfLE (n.le_add_right 1)).op)) {L : ModuleCat.{v} R}
    (f : ∀ n : ℕ, L ⟶ G.obj (op n)) (hf : ∀ n, f (n + 1) ≫ G.map (homOfLE (n.le_add_right 1)).op =
      f n) (h₀ : Mono (f 0)) (h : ∀ z : ∀ n : ℕ, G.obj (op n), (∀ n : ℕ,
        (G.map (homOfLE (n.le_add_right 1)).op).hom (z (n + 1)) = z n) → ∃ x, (f 0).hom x = z 0) :
    Nonempty (limit G ≅ L) := by
  have hπ (n : ℕ) : limit.π G (op (n + 1)) ≫ G.map (homOfLE (n.le_add_right 1)).op =
      limit.π G (op n) := limit.w G _
  have h₁ : Mono (limit.π G (op 0)) := ⟨fun a b hab ↦ limit.hom_ext fun ⟨n⟩ ↦ by
    induction n with
    | zero => exact hab
    | succ n ih => rwa [← cancel_mono (G.map (homOfLE (n.le_add_right 1)).op), Category.assoc,
        Category.assoc, hπ]⟩
  let ℓ : L ⟶ limit G := limit.lift G
    { pt := L
      π := NatTrans.ofOpSequence (F := (Functor.const _).obj L) f fun n ↦
        (Category.id_comp _).trans (hf n).symm }
  have hℓ : ℓ ≫ limit.π G (op 0) = f 0 := limit.lift_π _ _
  have : Mono ℓ := @mono_of_mono _ _ _ _ _ ℓ (limit.π G (op 0)) (hℓ ▸ h₀)
  have : Epi ℓ := (ModuleCat.epi_iff_surjective _).2 fun y ↦ by
    obtain ⟨x, hx⟩ := h (fun n ↦ (limit.π G (op n)).hom y) fun n ↦ congr($(hπ n).hom y)
    exact ⟨x, (ModuleCat.mono_iff_injective _).1 h₁ (congr($(hℓ).hom x).trans hx)⟩
  have := isIso_of_mono_of_epi ℓ
  exact ⟨(asIso ℓ).symm⟩

variable {r₀ : ℤ} {E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀}
  {i : ℤ × ℤ} {s : ℤ} (hs : r₀ ≤ s)
  (h : ∀ (r : ℤ) (hr : s ≤ r) (j : ℤ × ℤ), (E.page r).d j i = 0)

/-- The transition maps of the sequence send an element to the cycle that represents it. -/
theorem mem_nextPageRel_lateTerms_map (n : ℕ) (h₁ : r₀ ≤ s + n) (h₂ : r₀ ≤ s + (n + 1 : ℕ))
    (h₃ : s + n + 1 = s + (n + 1 : ℕ)) {y : (E.page (s + n) h₁).X i} {z : (E.page _ h₂).X i}
    (hy : ((lateTerms E i hs h).map (homOfLE (n.le_add_right 1)).op).hom z = y) :
    (y, z) ∈ E.nextPageRel i (s + n) (s + (n + 1 : ℕ)) h₃ h₁ := by
  rw [← hy, lateTerms_map]
  exact edgeMono_mem_nextPageRel_apply E h₁ i _ _ h₃ z

/-- The limit of the terms is the module `E_∞`. -/
theorem nonempty_limit_lateTerms_iso : Nonempty (limit (lateTerms E i hs h) ≅ E.eInfty i) := by
  obtain ⟨k, rfl⟩ := Int.le.dest hs
  have h' (n : ℕ) (r : ℤ) (hr : r₀ ≤ r) (hr' : r₀ + k + n ≤ r) :
      (E.page r).d ((ComplexShape.up' (r, 1 - r)).prev i) i = 0 := h r (by lia) _
  have e (n : ℕ) : r₀ + k + n = r₀ + (k + n : ℕ) := by push_cast; ring
  have e₁ (n : ℕ) : r₀ + k + n + 1 = r₀ + k + (n + 1 : ℕ) := by push_cast; ring
  have hr (n : ℕ) : r₀ ≤ r₀ + k + n := hs.trans (le_add_of_nonneg_right n.cast_nonneg)
  refine nonempty_limit_iso (fun n ↦ ?_)
    (fun n ↦ E.eInftyToPage i (k + n) (r₀ + k + n) (e n) (h' n)) (fun n ↦ ?_) ?_ fun z hz ↦ ?_
  · rw [lateTerms_map]
    have := mono_edgeMono E (hr n) i (h' n _ (hr n) le_rfl)
    exact @mono_comp _ _ _ _ _ (E.pageXIsoOfEq i (r₀ + k + (n + 1 : ℕ)) (r₀ + k + n + 1)).hom
      inferInstance _ this
  · ext a
    induction a using Submodule.Quotient.induction_on with | H x => ?_
    obtain ⟨z, hz⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E i (k + (n + 1)) _ (e (n + 1)) x.1
      ((Submodule.mem_iInf _).1 x.2 _)
    obtain ⟨y, hy, hyz⟩ := (mem_pageRel_add_one_iff E i (k + n) _ _ _ _ (e (n + 1)) (e n) _ _).1 hz
    obtain ⟨y', hy'⟩ : ∃ y' : (E.page _ (hr n)).X i,
      ((lateTerms E i hs h).map (homOfLE (n.le_add_right 1)).op).hom z = y' := ⟨_, rfl⟩
    have hyz' := sub_mem (mem_nextPageRel_lateTerms_map hs h n (hr n) (hr _) (e₁ n) hy') hyz
    rw [Prod.mk_sub_mk, sub_self] at hyz'
    obtain rfl := sub_eq_zero.1
      (eq_zero_of_mem_nextPageRel E i _ _ (e₁ n) (hr n) (h' n _ (hr n) le_rfl) _ hyz')
    refine Eq.trans (congrArg ((lateTerms E i hs h).map (homOfLE (n.le_add_right 1)).op).hom
      (eInftyToPage_mk E i _ _ (e (n + 1)) (h' (n + 1)) x z hz)) (hy'.trans ?_)
    exact (eInftyToPage_mk E i _ _ (e n) (h' n) x _ hy).symm
  · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun a ha ↦ ?_)
    induction a using Submodule.Quotient.induction_on with | H x => ?_
    obtain ⟨y, hy⟩ := exists_mem_pageRel_of_mem_cyclesSubmodule E i (k + 0) _ (e 0) x.1
      ((Submodule.mem_iInf _).1 x.2 _)
    have := (eInftyToPage_mk E i (k + 0) _ (e 0) (h' 0) x y hy).symm.trans ha
    subst this
    exact (Submodule.Quotient.mk_eq_zero _).2
      (le_iSup (fun j ↦ E.boundariesSubmodule i j) (k + 0)
        ((mem_boundariesSubmodule_iff E i _ _ (e 0) _).2 hy))
  · obtain ⟨w, hw⟩ := exists_mem_pageRel_of_snd E i (k + 0) r₀ _ le_rfl (e 0) (z 0)
    have hw (n : ℕ) : (w, z n) ∈ E.pageRel i (k + n) r₀ (r₀ + k + n) le_rfl (e n) := by
      induction n with
      | zero => exact hw
      | succ n ih =>
        have := mem_nextPageRel_lateTerms_map hs h n (hr n) (hr _) (e₁ n) (hz n)
        exact (mem_pageRel_add_one_iff E i (k + n) r₀ _ _ le_rfl (e (n + 1)) (e n) w _).2
          ⟨_, ih, this⟩
    have hw' : w ∈ E.infCycles i := (Submodule.mem_iInf _).2 fun j ↦
      cyclesSubmodule_antitone E i (Nat.le_add_left j k)
        ((mem_cyclesSubmodule_iff E i _ _ (e j) _).2 ⟨_, hw j⟩)
    exact ⟨Submodule.Quotient.mk ⟨w, hw'⟩,
      eInftyToPage_mk E i (k + 0) _ (e 0) (h' 0) ⟨w, hw'⟩ _ (hw 0)⟩

end Supplements.WebsterWilliamson
