/-
The global form of asymptotic faithfulness, given the comparisons of skein modules.
-/
import Canon.Bridge.Proofs.Surface.HyperellipticCentre
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Central
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Local
import Canon.QuantumRep.AsymptoticFaithfulness.Proofs.Transfer
import Canon.Bridge.Proofs.Surface.ClosedModel

/-!
# The kernels of the quantum representations of a connected closed surface

A central mapping class of a connected closed oriented surface fixes the skein algebra at every
parameter, so it acts trivially; any other one moves a skein at the formal parameter, so it acts
non-trivially at all large levels.  Together with the centre in each genus this is the theorem of
Freedman, Walker and Wang, given a linear map from the skein module of each thickened surface of
the other part of the library to ours that sends links to their thickenings.

## Main results

* `QuantumRep.AsymptoticFaithfulness.rep_eq_one_of_mem_center`
* `QuantumRep.AsymptoticFaithfulness.exists_forall_rep_ne_one_of_notMem_center`
* `QuantumRep.AsymptoticFaithfulness.asymptotic_faithfulness_of_hom`
-/

open scoped Manifold ContDiff LaurentPolynomial
open Skein.OtherBridge

noncomputable section

namespace QuantumRep.AsymptoticFaithfulness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [BoundarylessManifold I S] {o : Manifold.Orientation I S}
  {T : Canon.ClosedOrientedManifold 2} [ConnectedSpace T.carrier]
  (hom : ∀ a : ℂˣ, Canon.SkeinModule
      (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)).toOther ℂ a →ₗ[ℂ]
    Skein.SkeinModule
      (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) ℂ a)
  (hhom : ∀ a L K, linkClass L = Quotient.mk _ K →
    hom a (Canon.SkeinModule.mk _ ℂ a L) = Skein.SkeinModule.mk _ ℂ a K)
  (Φ : S ≃ₘ^∞⟮I, 𝓡 2⟯ T.carrier)
  (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ)

omit [FiniteDimensional ℝ E] [ConnectedSpace T.carrier] [T2Space S] in
/-- The class of a diffeomorphism and that of its conjugate on `T` are central together. -/
theorem mem_center_iff_mk_conj_mem_center (f : Surface.diffeoGroup o (∅ : Set S)) :
    (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ∈
        Subgroup.center (Surface.Mod o (∅ : Set S)) ↔
      Canon.MappingClassGroup.mk T.orientation ∅
          (Surface.diffeoGroupEquivOther (Manifold.Orientation.ofOther T.orientation) ∅
            (Surface.diffeoGroupCongr Φ hΦ f)) ∈
        Subgroup.center (Canon.MappingClassGroup T.orientation (∅ : Set T.carrier)) :=
  (mem_center_iff_map_mem_center ((Surface.modCongr Φ hΦ).trans
    (Surface.modEquivOther (Manifold.Orientation.ofOther T.orientation))) _).symm

include hom hhom hΦ in
/-- A central mapping class of a connected closed surface acts trivially at every parameter. -/
theorem rep_eq_one_of_mem_center (A : ℂˣ) (φ : Surface.Mod o (∅ : Set S))
    (hφ : φ ∈ Subgroup.center (Surface.Mod o (∅ : Set S))) :
    rep o ∅ A 0 0 φ = 1 := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  refine rep_mk_eq_one_of_fixed hom hhom Φ hΦ f
    (Surface.diffeoGroupEquivOther (Manifold.Orientation.ofOther T.orientation) ∅
      (Surface.diffeoGroupCongr Φ hΦ f)) (fun x => ?_) A
    fun x => inducedMap_eq_self_of_mem_center T _
      ((mem_center_iff_mk_conj_mem_center Φ hΦ f).1 hφ) (RingHom.id ℂ) A x
  rw [Surface.coe_diffeoGroupEquivOther, Surface.diffeoGroupCongr_apply, Φ.symm_apply_apply]

include hom hhom hΦ in
/-- A mapping class of a connected closed surface outside the centre acts non-trivially at all
large levels. -/
theorem exists_forall_rep_ne_one_of_notMem_center (φ : Surface.Mod o (∅ : Set S))
    (hφ : φ ∉ Subgroup.center (Surface.Mod o (∅ : Set S))) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) → rep o ∅ A 0 0 φ ≠ 1 := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  set ψ := Surface.diffeoGroupEquivOther (Manifold.Orientation.ofOther T.orientation) ∅
    (Surface.diffeoGroupCongr Φ hΦ f) with hψ
  obtain ⟨x, hx⟩ := exists_isPairingSeparated_of_notMem_center T ψ
    (mt (mem_center_iff_mk_conj_mem_center Φ hΦ f).2 hφ)
  refine exists_forall_rep_ne_one_of_moved hom hhom Φ hΦ f ψ (fun x => ?_)
    LaurentPolynomial.C Canon.SkeinAlgebra.genericParameter ⟨x, fun h => ?_⟩
  · rw [hψ, Surface.coe_diffeoGroupEquivOther, Surface.diffeoGroupCongr_apply,
      Φ.symm_apply_apply]
  · obtain ⟨G, genera, c, hc, e, he, hei, heo, K, hK, hne⟩ := hx
    refine hne ?_
    rw [h, sub_self]
    erw [map_zero]

omit hom hhom Φ hΦ in
/-- The theorem of Freedman, Walker and Wang, given the comparison of the skein modules of
thickened closed surfaces. -/
theorem asymptotic_faithfulness_of_hom
    (hom : ∀ (T : Canon.ClosedOrientedManifold 2) (a : ℂˣ),
      ∃ Ψ : Canon.SkeinModule
          (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)).toOther ℂ a →ₗ[ℂ]
        Skein.SkeinModule
          (Skein.thickenedOrientation (Manifold.Orientation.ofOther T.orientation)) ℂ a,
        ∀ L K, linkClass L = Quotient.mk _ K →
          Ψ (Canon.SkeinModule.mk _ ℂ a L) = Skein.SkeinModule.mk _ ℂ a K)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : Surface.ClosedOriented S g) :
    (∀ r : ℕ, 3 ≤ r → ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      ∀ φ ∈ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)),
        rep Sg.orientation ∅ A 0 0 φ = 1) ∧
    (∀ h : Surface.Mod Sg.orientation (∅ : Set S),
      h ∉ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) →
        ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
          rep Sg.orientation ∅ A 0 0 h ≠ 1) ∧
    (∀ 𝒜 : Set ℂˣ, 𝒜.Infinite → (∀ A ∈ 𝒜, ∃ r : ℕ, 3 ≤ r ∧ IsPrimitiveRoot A (4 * r)) →
      ∀ φ : Surface.Mod Sg.orientation (∅ : Set S),
        (∀ A ∈ 𝒜, rep Sg.orientation ∅ A 0 0 φ = 1) ↔
          φ ∈ Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S))) ∧
    (g = 0 ∨ 3 ≤ g → Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) = ⊥) ∧
    (g = 1 ∨ g = 2 →
      (∃ ι : Surface.Mod Sg.orientation (∅ : Set S), Surface.IsHyperellipticInvolution Sg ι) ∧
      ∀ ι : Surface.Mod Sg.orientation (∅ : Set S), Surface.IsHyperellipticInvolution Sg ι →
        orderOf ι = 2 ∧
          Subgroup.center (Surface.Mod Sg.orientation (∅ : Set S)) = Subgroup.zpowers ι) := by
  have := Sg.isOfType.compactSpace
  obtain ⟨T, Φ, hΦ⟩ :=
    Sg.orientation.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  have := (Sg.isOfType.of_homeomorph Φ.toHomeomorph).connectedSpace
  choose homT hhomT using hom T
  have hker := fun A φ hφ => rep_eq_one_of_mem_center homT hhomT Φ hΦ A φ hφ
  have hout := fun φ hφ => exists_forall_rep_ne_one_of_notMem_center homT hhomT Φ hΦ φ hφ
  exact ⟨fun r _ A _ φ hφ => hker A φ hφ, hout, fun 𝒜 hinf hroot φ =>
    forall_mem_iff_mem_center (fun A => {ψ | rep Sg.orientation ∅ A 0 0 ψ = 1})
      (fun r _ A _ ψ hψ => hker A ψ hψ) hout 𝒜 hinf hroot φ,
    Sg.center_mod.1, Sg.center_mod.2⟩

end QuantumRep.AsymptoticFaithfulness

end
