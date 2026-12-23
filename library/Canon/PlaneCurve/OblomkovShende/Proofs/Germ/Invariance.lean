/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The series of a germ depends only on the curve

An automorphism of `ℂ{x, y}` keeps the ideal `(x, y)`, so it carries the truncations of one local
ring to those of the other, the Grassmannians of these homeomorphically to each other and the
nested Hilbert schemes onto the nested Hilbert schemes.  So the series of a germ does not change
under automorphisms, nor when the germ is multiplied by a unit.

## Main results

* `SkeinStructure.PlaneCurve.germSeries_of_associated`
* `SkeinStructure.PlaneCurve.germSeries_algEquiv`
-/

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace SkeinStructure.PlaneCurve

open Module AlgebraicTopology
open _root_.PlaneCurve

attribute [local instance] Module.Grassmannian.classicalTopology

section Grassmannian

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {c : ℕ}

/-- A map of Grassmannians that takes images under a linear equivalence is continuous. -/
theorem continuous_of_forall_toSubmodule_eq_map (φ : V ≃ₗ[ℂ] W)
    (G : Grassmannian ℂ V c → Grassmannian ℂ W c)
    (hG : ∀ P, (G P).toSubmodule = P.toSubmodule.map φ.toLinearMap) : Continuous G := by
  let _ : TopologicalSpace (Dual ℂ V) := moduleTopology ℂ (Dual ℂ V)
  have : IsModuleTopology ℂ (Dual ℂ V) := ⟨rfl⟩
  let _ : TopologicalSpace (Dual ℂ W) := moduleTopology ℂ (Dual ℂ W)
  have : IsModuleTopology ℂ (Dual ℂ W) := ⟨rfl⟩
  have : ContinuousAdd (Dual ℂ W) := IsModuleTopology.toContinuousAdd ℂ (Dual ℂ W)
  let Q : {a : Fin c → Dual ℂ V // LinearIndependent ℂ a} → Submodule ℂ V :=
    fun a => ⨅ i, LinearMap.ker (a.1 i)
  let Q' : {a : Fin c → Dual ℂ W // LinearIndependent ℂ a} → Submodule ℂ W :=
    fun a => ⨅ i, LinearMap.ker (a.1 i)
  let _ : TopologicalSpace (Submodule ℂ V) := .coinduced Q inferInstance
  let _ : TopologicalSpace (Submodule ℂ W) := .coinduced Q' inferInstance
  refine continuous_induced_rng.2 ?_
  rw [show (fun P : Grassmannian ℂ W c => P.toSubmodule) ∘ G =
    Submodule.map φ.toLinearMap ∘ fun P : Grassmannian ℂ V c => P.toSubmodule from funext hG]
  refine Continuous.comp (continuous_coinduced_dom.2 ?_) continuous_induced_dom
  let δ : {a : Fin c → Dual ℂ V // LinearIndependent ℂ a} →
      {a : Fin c → Dual ℂ W // LinearIndependent ℂ a} := fun a =>
    ⟨fun i => φ.symm.dualMap (a.1 i), a.2.map' φ.symm.dualMap.toLinearMap
      (LinearMap.ker_eq_bot.2 φ.symm.dualMap.injective)⟩
  have hδ : Continuous δ := Continuous.subtype_mk (continuous_pi fun i =>
    (IsModuleTopology.continuous_of_linearMap φ.symm.dualMap.toLinearMap).comp
      ((continuous_apply i).comp continuous_subtype_val)) _
  rw [show Submodule.map φ.toLinearMap ∘ Q = Q' ∘ δ from funext fun a => by
    ext x
    simp [Q, Q', δ, Submodule.mem_map_equiv]]
  exact continuous_coinduced_rng.comp hδ

/-- A linear equivalence carries a Grassmannian homeomorphically onto the other one. -/
theorem exists_homeomorph_grassmannian (φ : V ≃ₗ[ℂ] W) (c : ℕ) :
    ∃ h : Grassmannian ℂ V c ≃ₜ Grassmannian ℂ W c,
      ∀ P, (h P).toSubmodule = P.toSubmodule.map φ.toLinearMap := by
  have hex : ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (φ : V ≃ₗ[ℂ] W) (P : Grassmannian ℂ V c), ∃ P' : Grassmannian ℂ W c,
        P'.toSubmodule = P.toSubmodule.map φ.toLinearMap := fun φ P =>
    Grassmannian.exists_toSubmodule_eq _
      ((Submodule.Quotient.equiv P.toSubmodule _ φ rfl).rank_eq.symm.trans
        (Grassmannian.rank_quotient P))
  choose G hG using hex φ
  choose G' hG' using hex φ.symm
  refine ⟨⟨⟨G, G', fun P => Grassmannian.ext ?_, fun P => Grassmannian.ext ?_⟩,
    continuous_of_forall_toSubmodule_eq_map φ G hG,
    continuous_of_forall_toSubmodule_eq_map φ.symm G' hG'⟩, hG⟩
  · ext x
    simp [hG', hG, Submodule.mem_map_equiv]
  · ext x
    simp [hG', hG, Submodule.mem_map_equiv]

end Grassmannian

/-- An automorphism keeps the ideal `(x, y)`. -/
theorem map_origin (ρ : convergentSeries ≃ₐ[ℂ] convergentSeries) : origin.map ρ = origin := by
  have key : ∀ (ρ : convergentSeries ≃ₐ[ℂ] convergentSeries) a, a ∈ origin → ρ a ∈ origin := by
    intro ρ a ha
    refine mem_origin_of_constantCoeff_eq_zero ?_
    by_contra h
    have hu := (isUnit_of_constantCoeff_ne_zero h).map ρ.symm
    rw [AlgEquiv.symm_apply_apply] at hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have h0 := congrArg (fun g : convergentSeries => MvPowerSeries.constantCoeff g.1) hb
    simp [constantCoeff_eq_zero_of_mem_origin ha] at h0
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha => key ρ a ha) fun a ha => ?_
  simpa using Ideal.mem_map_of_mem ρ (key ρ.symm a ha)

section Transport

variable (ρ : convergentSeries ≃ₐ[ℂ] convergentSeries) {f g : convergentSeries}
  (h : Ideal.span {g} = (Ideal.span {f}).map ρ)

/-- The truncations of the two local rings. -/
def truncationEquiv (N : ℕ) : Truncation f N ≃ₐ[ℂ] Truncation g N :=
  Ideal.quotientEquivAlg _ _ ρ (by
    change _ = Ideal.map (ρ : convergentSeries →+* convergentSeries) _
    rw [Ideal.map_sup, Ideal.map_pow]
    exact congrArg₂ (fun I J => I ⊔ J ^ N) h (map_origin ρ).symm)

/-- The image of a point of the nested scheme is a point of that of the image curve. -/
theorem exists_mem_nestedPairs_map {l m N : ℕ} {p : Ideal (LocalRing f) × Ideal (LocalRing f)}
    (hp : p ∈ nestedPairs f l m) :
    ∃ q ∈ nestedPairs g l m,
      truncate g N q.1 = (truncate f N p.1).map (truncationEquiv ρ h N).toLinearEquiv.toLinearMap ∧
      truncate g N q.2 =
        (truncate f N p.2).map (truncationEquiv ρ h N).toLinearEquiv.toLinearMap := by
  let τ : LocalRing f ≃ₐ[ℂ] LocalRing g := Ideal.quotientEquivAlg _ _ ρ h
  have hm : (maximalIdeal f).map τ = maximalIdeal g := by
    change ((maximalIdeal f).map (τ : LocalRing f →+* LocalRing g)) = _
    rw [maximalIdeal, maximalIdeal, Ideal.map_map]
    show _ = origin.map (Ideal.Quotient.mk (Ideal.span {g}))
    conv_rhs => rw [← map_origin ρ]
    exact (Ideal.map_map (ρ : convergentSeries →+* convergentSeries)
      (Ideal.Quotient.mk (Ideal.span {g}))).symm
  have hr : ∀ I : Ideal (LocalRing f),
      Module.rank ℂ (LocalRing g ⧸ I.map τ) = Module.rank ℂ (LocalRing f ⧸ I) := fun I =>
    (Ideal.quotientEquivAlg I (I.map τ) τ rfl).symm.toLinearEquiv.rank_eq
  have ht : ∀ I : Ideal (LocalRing f), truncate g N (I.map τ) =
      (truncate f N I).map (truncationEquiv ρ h N).toLinearEquiv.toLinearMap := fun I => by
    have hcomp : ∀ a, toTruncation g N (τ a) = truncationEquiv ρ h N (toTruncation f N a) :=
      fun a => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        rfl
    ext x
    simp only [truncate_eq_map, Submodule.mem_map, Submodule.restrictScalars_mem,
      Ideal.mem_map_iff_of_surjective _ (toTruncation_surjective g N),
      Ideal.mem_map_iff_of_surjective _ (toTruncation_surjective f N)]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ τ.surjective).1 hb
      exact ⟨_, ⟨a, ha, rfl⟩, (hcomp a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨τ a, Ideal.mem_map_of_mem _ ha, hcomp a⟩
  refine ⟨(p.1.map τ, p.2.map τ), ⟨Ideal.map_mono hp.1, ?_, (hr _).trans hp.2.2.1,
    (hr _).trans hp.2.2.2⟩, ht _, ht _⟩
  rw [← hm, ← Ideal.map_mul]
  exact Ideal.map_mono hp.2.1

include h in
/-- The nested schemes of two curves one of which is the image of the other have the same Euler
characteristic. -/
theorem eulerCharacteristic_nestedHilbertSpace_eq (l m : ℕ) :
    eulerCharacteristic (nestedHilbertSpace g l m) =
      eulerCharacteristic (nestedHilbertSpace f l m) := by
  have h' : Ideal.span {f} = (Ideal.span {g}).map ρ.symm := by
    rw [h]
    exact (Ideal.map_of_equiv (ρ : convergentSeries ≃+* convergentSeries)).symm
  obtain ⟨e₁, he₁⟩ :=
    exists_homeomorph_grassmannian (truncationEquiv ρ h (l + m)).toLinearEquiv l
  obtain ⟨e₂, he₂⟩ :=
    exists_homeomorph_grassmannian (truncationEquiv ρ h (l + m)).toLinearEquiv (l + m)
  have himage : (e₁.prodCongr e₂) '' nestedHilbertImage f l m (l + m) =
      nestedHilbertImage g l m (l + m) := by
    refine Set.Subset.antisymm ?_ fun P hP =>
      ⟨(e₁.prodCongr e₂).symm P, ?_, (e₁.prodCongr e₂).apply_symm_apply P⟩
    · rintro _ ⟨P, ⟨p, hp, h₁, h₂⟩, rfl⟩
      obtain ⟨q, hq, hq₁, hq₂⟩ := exists_mem_nestedPairs_map ρ h (N := l + m) hp
      exact ⟨q, hq, by rw [hq₁, h₁]; exact (he₁ _).symm, by rw [hq₂, h₂]; exact (he₂ _).symm⟩
    · obtain ⟨p, hp, h₁, h₂⟩ := hP
      obtain ⟨q, hq, hq₁, hq₂⟩ := exists_mem_nestedPairs_map ρ.symm h' (N := l + m) hp
      have hinv : ∀ x, (truncationEquiv ρ h (l + m)) (truncationEquiv ρ.symm h' (l + m) x) = x :=
        fun x => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          exact congrArg (Ideal.Quotient.mk _) (ρ.apply_symm_apply a)
      have hmap : ∀ S : Submodule ℂ (Truncation g (l + m)),
          (S.map (truncationEquiv ρ.symm h' (l + m)).toLinearEquiv.toLinearMap).map
            (truncationEquiv ρ h (l + m)).toLinearEquiv.toLinearMap = S := fun S => by
        rw [← Submodule.map_comp, show (truncationEquiv ρ h (l + m)).toLinearEquiv.toLinearMap ∘ₗ
          (truncationEquiv ρ.symm h' (l + m)).toLinearEquiv.toLinearMap = LinearMap.id from
            LinearMap.ext fun x => hinv x, Submodule.map_id]
      refine ⟨q, hq, Submodule.map_injective_of_injective
        (truncationEquiv ρ h (l + m)).toLinearEquiv.injective ?_,
        Submodule.map_injective_of_injective
          (truncationEquiv ρ h (l + m)).toLinearEquiv.injective ?_⟩
      · show _ = ((e₁.symm P.1).toSubmodule).map _
        rw [← he₁, e₁.apply_symm_apply, hq₁, h₁]
        exact hmap _
      · show _ = ((e₂.symm P.2).toSubmodule).map _
        rw [← he₂, e₂.apply_symm_apply, hq₂, h₂]
        exact hmap _
  exact (eulerCharacteristic_eq_of_homeomorph
    (((e₁.prodCongr e₂).image _).trans (Homeomorph.setCongr himage))).symm

include h in
/-- The series of two curves one of which is the image of the other are equal. -/
theorem germSeries_eq_of_span_eq_map : germSeries g = germSeries f := by
  simp only [germSeries, eulerCharacteristic_nestedHilbertSpace_eq ρ h]

end Transport

/-- A unit factor does not change the series. -/
theorem germSeries_of_associated {f g : convergentSeries} (h : Associated f g) :
    germSeries f = germSeries g := by
  obtain ⟨u, rfl⟩ := h
  exact (germSeries_eq_of_span_eq_map AlgEquiv.refl (by
    rw [Ideal.span_singleton_mul_right_unit u.isUnit]
    exact (Ideal.map_id _).symm)).symm

/-- An automorphism of `ℂ{x, y}` does not change the series. -/
theorem germSeries_algEquiv (ρ : convergentSeries ≃ₐ[ℂ] convergentSeries) (f : convergentSeries) :
    germSeries (ρ f) = germSeries f :=
  germSeries_eq_of_span_eq_map ρ (by rw [Ideal.map_span, Set.image_singleton])

end SkeinStructure.PlaneCurve
