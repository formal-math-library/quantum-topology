/-
The mapping class group of a closed surface read on a marked fundamental group.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.FundamentalGroup.InducedAutomorphism
import Canon.Lemmas.Surface.TypeCompact
import Canon.Surface.ClosedOriented
import Canon.Surface.Homeotopy

/-!
# The classes of a marked group

For a bijective marking of the fundamental group of a closed oriented surface of positive genus,
the automorphisms induced by orientation-preserving homeomorphisms form a group that maps onto
the mapping class group, an automorphism going to the class of any homeomorphism that induces it.
By the injectivity in the theorem of Dehn, Nielsen and Baer this is well defined, and its kernel
is the group of inner automorphisms.

## Main results

* `Surface.ClosedOriented.exists_markingHom`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.ClosedOriented

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} {π : Type*} [Group π]

/-- A homeomorphism inducing the identity in a bijective marking has the trivial mapping class. -/
theorem mk_eq_one_of_induces_one (Sg : ClosedOriented S g) (hg : 1 ≤ g) {x : S}
    {θ : π →* FundamentalGroup S x} (hθ : Bijective θ)
    {f : homeoGroup Sg.orientation (∅ : Set S)} (hf : (f : S ≃ₜ S).Induces θ 1) :
    (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) = 1 := by
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  obtain ⟨p, hp⟩ := hf
  refine (QuotientGroup.eq_one_iff f).2 (Homeomorph.mem_isotopicToOne.2
    (isotopicThrough_homeoGroup_of_top (Sg.isOfType.isotopicThrough_one_of_conj hg f p 1
      fun a => ?_)))
  obtain ⟨z, rfl⟩ := hθ.2 a
  rw [map_one MulAut.conj]
  exact (hp z).symm

/-- **The classes of a marked group.** The automorphisms induced by orientation-preserving
homeomorphisms map onto the mapping class group, with the inner automorphisms as kernel. -/
theorem exists_markingHom (Sg : ClosedOriented S g) (hg : 1 ≤ g) {x : S}
    (θ : π →* FundamentalGroup S x) (hθ : Bijective θ) :
    ∃ (Γ : Subgroup (MulAut π)) (Ψ : Γ →* HomeoMod Sg.orientation (∅ : Set S)),
      (∀ (f : homeoGroup Sg.orientation (∅ : Set S)) (φ : MulAut π),
        (f : S ≃ₜ S).Induces θ φ → ∃ h : φ ∈ Γ, Ψ ⟨φ, h⟩ = QuotientGroup.mk f) ∧
      Surjective Ψ ∧
      ∀ φ : Γ, Ψ φ = 1 ↔ (φ : MulAut π) ∈ (MulAut.conj : π →* MulAut π).range := by
  classical
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set G := homeoGroup Sg.orientation (∅ : Set S)
  have hex : ∀ f : S ≃ₜ S, ∃ φ : MulAut π, f.Induces θ φ := fun f => by
    obtain ⟨φ, hφ⟩ := Homeomorph.exists_induces (MulEquiv.ofBijective θ hθ) f
    exact ⟨φ, hφ⟩
  let Γ : Subgroup (MulAut π) :=
    { carrier := {φ | ∃ f : G, (f : S ≃ₜ S).Induces θ φ}
      one_mem' := ⟨1, Homeomorph.induces_one⟩
      mul_mem' := fun ⟨f, hf⟩ ⟨f', hf'⟩ => ⟨f * f', hf.mul hf'⟩
      inv_mem' := fun {φ} ⟨f, hf⟩ => by
        obtain ⟨ψ, hψ⟩ := hex ((f⁻¹ : G) : S ≃ₜ S)
        have h := hψ.mul hf
        simp only [Subgroup.coe_inv, inv_mul_cancel] at h
        obtain ⟨c, hc⟩ := Homeomorph.induces_one.exists_conj hθ h
        refine ⟨f⁻¹, ?_⟩
        have hinv : φ⁻¹ = MulAut.conj c⁻¹ * ψ := by
          rw [mul_one] at hc
          rw [map_inv, eq_inv_mul_iff_mul_eq, mul_inv_eq_iff_eq_mul]
          exact hc.symm
        rw [hinv]
        exact hψ.conj_mul c⁻¹ }
  choose F hF using fun φ : Γ => φ.2
  have huniq : ∀ φ : Γ, ∀ f : G, (f : S ≃ₜ S).Induces θ φ →
      (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) = QuotientGroup.mk (F φ) := by
    intro φ f hf
    have h1 : ∀ f : G, (f : S ≃ₜ S).Induces θ φ →
        (QuotientGroup.mk (F φ⁻¹ * f) : HomeoMod Sg.orientation (∅ : Set S)) = 1 := fun f hf =>
      Sg.mk_eq_one_of_induces_one hg hθ (by
        have := (hF φ⁻¹).mul hf
        rwa [show ((φ⁻¹ : Γ) : MulAut π) * φ = 1 from inv_mul_cancel _] at this)
    exact mul_left_cancel (a := (QuotientGroup.mk (F φ⁻¹) : HomeoMod Sg.orientation (∅ : Set S)))
      ((h1 f hf).trans (h1 _ (hF φ)).symm)
  let Ψ : Γ →* HomeoMod Sg.orientation (∅ : Set S) :=
    MonoidHom.mk' (fun φ => QuotientGroup.mk (F φ)) fun φ ψ =>
      (huniq _ (F φ * F ψ) ((hF φ).mul (hF ψ))).symm
  refine ⟨Γ, Ψ, fun f φ hf => ⟨⟨f, hf⟩, (huniq ⟨φ, ⟨f, hf⟩⟩ f hf).symm⟩, fun ξ => ?_,
    fun φ => ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective ξ
    obtain ⟨φ, hφ⟩ := hex (f : S ≃ₜ S)
    exact ⟨⟨φ, f, hφ⟩, (huniq ⟨φ, f, hφ⟩ f hφ).symm⟩
  · have hiso := Homeomorph.mem_isotopicToOne.1 ((QuotientGroup.eq_one_iff (F φ)).1 h)
    have h1 : (1 : S ≃ₜ S).Induces θ φ := (hF φ).of_homotopic hiso.homotopic.symm
    obtain ⟨c, hc⟩ := Homeomorph.induces_one.exists_conj hθ h1
    exact ⟨c, by rw [hc, mul_one]⟩
  · refine ((huniq φ 1 ?_).symm.trans (QuotientGroup.mk_one _))
    have := (Homeomorph.induces_one (θ := θ)).conj_mul c
    rwa [mul_one, hc] at this

end Surface.ClosedOriented

end
