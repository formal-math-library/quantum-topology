/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Proofs.ClassMaps
import Canon.Lemmas.Gauge.FlatHolonomy.BaseDiffeomorphism
import Canon.Lemmas.Gauge.FlatHolonomy.PuncturedSurface

/-!
# The action of mapping classes on flat connections

A diffeomorphism of a closed oriented surface that fixes a puncture carries along the flat
connections on the punctured surface.  On the moduli space this is the action of the automorphism of
the extended surface group that it induces.  So a mapping class induces the identity of the moduli
space exactly when some diffeomorphism in it carries every flat connection to one that is gauge
equivalent to it.

## Main definition

* `QuantumRep.SUn.puncturedDiffeo`: a diffeomorphism on the punctured surface.

## Main results

* `QuantumRep.SUn.hasHolonomy_mapBase_puncturedDiffeo`: the action on the moduli space.
* `QuantumRep.SUn.mem_moduliKernel_iff_exists_isGaugeEquivalent`
-/

open FlatConnection Surface Surface.PunctureMarking TopologicalSpace Topology
open CharacterVariety (HomConj)
open scoped Manifold ContDiff

noncomputable section

universe w

namespace QuantumRep.SUn

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} {Sg : ClosedOriented S g} {p : S}

/-- A diffeomorphism that fixes the point `p`, on the surface less `p`. -/
def puncturedDiffeo [T1Space S] (f : diffeoGroup Sg.orientation ({p} : Set S)) :
    (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S) ≃ₘ⟮𝓡 2, 𝓡 2⟯
      (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S) where
  toEquiv := (puncturedHomeo f).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((contMDiff_of_mem_diffeoGroup f.2).comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
    ((contMDiff_symm_of_mem_diffeoGroup f.2).comp contMDiff_subtype_val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {q : ({p}ᶜ : Set S)} {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {f : diffeoGroup Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut g}

/-- **The action on the moduli space.**  A diffeomorphism `f` that induces the automorphism `α`
carries the flat connections in the class of the representation `ρ` to those in the class of
`α • ρ`. -/
theorem hasHolonomy_mapBase_puncturedDiffeo [T2Space S] {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
    {z : Subgroup.center G} (hα : Mod.InducesExtensionAut Sg μ (QuotientGroup.mk f) α)
    {X : FlatBundle.{w} (𝓡 2) I G (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S)}
    {ρ : centralHolonomyVariety g G z} (h : X.HasHolonomy q (markedHolonomy μ ρ)) :
    (X.mapBase (puncturedDiffeo f)).HasHolonomy q (markedHolonomy μ (α • ρ)) := by
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  let γ : Path (puncturedHomeo f q) q := PathConnectedSpace.somePath _ _
  let A := puncturedExtensionAut (puncturedHomeo f) f (fun _ => rfl) γ
  obtain ⟨x, hx⟩ := QuotientGroup.eq.1 ((diffeoExtensionClass_eq Sg μ f γ).symm.trans hα)
  have hA (y : PuncturedExtension p q) : μ (A y) = α.1 (x⁻¹ * μ y * x) := by
    have h1 := DFunLike.congr_fun (eq_inv_mul_iff_mul_eq.1 hx) (x⁻¹ * μ y * x)
    rw [← h1]
    simp [MulAut.congr, mul_assoc, A]
  have hs (y : SurfaceGroupExtension g) : PresentedGroup.toGroup (α • ρ).2.1 (α.1 y) =
      PresentedGroup.toGroup ρ.2.1 y :=
    (PresentedGroup.toGroup.unique (α • ρ).2.1 ((PresentedGroup.toGroup ρ.2.1).comp
      (α⁻¹).1.toMonoidHom) fun _ => rfl).symm.trans (congrArg _ (α.1.symm_apply_apply y))
  refine (X.hasHolonomy_mapBase_iff (puncturedDiffeo f) γ).2 (h.iff_homConj_eq.2
    (Quotient.sound ⟨PresentedGroup.toGroup ρ.2.1 x, MonoidHom.ext fun y => ?_⟩))
  have h2 : PresentedGroup.toGroup (α • ρ).2.1 (μ (A (QuotientGroup.mk y))) = _ :=
    (congrArg _ (hA _)).trans (hs _)
  show PresentedGroup.toGroup ρ.2.1 (μ (QuotientGroup.mk y)) = PresentedGroup.toGroup ρ.2.1 x *
    PresentedGroup.toGroup (α • ρ).2.1 (μ (A (QuotientGroup.mk y))) *
      (PresentedGroup.toGroup ρ.2.1 x)⁻¹
  rw [h2, map_mul, map_mul, map_inv]
  group

/-- **A mapping class induces the identity of the moduli space** of the flat `SU(n)`-connections off
the point `p` with holonomy `exp(2πid/n)` along a positive circle `c` round `p` if and only if some
diffeomorphism in it that fixes `p` carries every such connection to one that is gauge equivalent
to it. -/
theorem mem_moduliKernel_iff_exists_isGaugeEquivalent [T2Space S] (hg : 2 ≤ g)
    (hμ : MarkingPreservesOrientation Sg.orientation μ) {D : EuclideanSpace ℝ (Fin 2) → S}
    (hD : IsOpenEmbedding D) (h0 : D 0 = p)
    (ho : (Manifold.Orientation.euclidean 2).PreservesAt Sg.orientation D 0)
    {c : C(Circle, ({p}ᶜ : Set S))} (hc : ∀ t, (c t : S) = D (circlePlane t)) (δ : Path (c 1) q)
    {n : ℕ} {d : ZMod n} [ChartedSpace H (Matrix.specialUnitaryGroup (Fin n) ℂ)]
    [LieGroup I ∞ (Matrix.specialUnitaryGroup (Fin n) ℂ)]
    {a : Mod Sg.orientation (∅ : Set S)} :
    a ∈ moduliKernel Sg μ n d ↔ ∃ (f : diffeoGroup Sg.orientation ({p} : Set S))
      (f₀ : diffeoGroup Sg.orientation (∅ : Set S)), (f₀ : S ≃ₜ S) = f ∧ QuotientGroup.mk f₀ = a ∧
        ∀ X : FlatBundle.{0} (𝓡 2) I (Matrix.specialUnitaryGroup (Fin n) ℂ)
          (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S),
            (∃ φ, X.HasHolonomy q φ ∧ φ (loopClass c δ) = specialUnitaryCentre n d) →
              (X.mapBase (puncturedDiffeo f)).IsGaugeEquivalent X := by
  have : CompactSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
    isCompact_iff_compactSpace.1 Gauge.isCompact_specialUnitaryGroup
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  have : ConnectedSpace (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S) :=
    inferInstanceAs (ConnectedSpace ({p}ᶜ : Set S))
  obtain ⟨D', c', δ', hD', h0', ho', hc', hμ'⟩ := hμ
  have hℓ := punctureKernel_eq_normalClosure hD h0 c hc δ
  have hμℓ : μ (QuotientGroup.mk (loopClass c δ)) = SurfaceGroupExtension.centre g :=
    (congrArg μ (mk_loopClass_eq_of_preservesAt hD h0 ho hD' h0' ho' hc hc' δ δ')).trans hμ'
  have hconj (ρ ρ' : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
      HomConj.mk (markedHolonomy μ ρ) = HomConj.mk (markedHolonomy μ ρ') ↔
        (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) = Quotient.mk'' ρ' := by
    let _ := Goldman.homConjTopology (FundamentalGroup.Concat ({p}ᶜ : Set S) q)
      (Matrix.specialUnitaryGroup (Fin n) ℂ)
    obtain ⟨e, he⟩ := exists_homeomorph_markedHolonomy (z := specialUnitaryCentre n d) hℓ hμℓ
    rw [← he, ← he, ← Subtype.ext_iff, e.injective.eq_iff]
  constructor
  · rintro ⟨_, ⟨f, f₀, hf, rfl, ha⟩, α, hα, h⟩
    refine ⟨f, f₀, hf, ha, fun X ⟨φ, hφ, hφc⟩ => ?_⟩
    obtain ⟨ρ, rfl⟩ := (exists_markedHolonomy_eq hℓ hμℓ φ).2 hφc
    exact FlatBundle.isGaugeEquivalent_of_hasHolonomy (hasHolonomy_mapBase_puncturedDiffeo hα hφ)
      (hφ.iff_homConj_eq.2 ((hconj _ _).2 (h (Quotient.mk'' ρ))))
  · rintro ⟨f, f₀, hf, ha, h⟩
    obtain ⟨m, hl⟩ := FurtherTheory.Faithful.exists_liesOver Sg hg μ
    obtain ⟨α, hα⟩ := FurtherTheory.Faithful.Marking.exists_inducesExtensionAut hl
      (QuotientGroup.mk f : Mod Sg.orientation ({p} : Set S))
    refine ⟨QuotientGroup.mk f, ⟨f, f₀, hf, rfl, ha⟩, α, hα, fun x => ?_⟩
    obtain ⟨ρ, rfl⟩ := Quotient.exists_rep x
    obtain ⟨X, hX⟩ := FlatBundle.exists_hasHolonomy_eq (IM := 𝓡 2) (I := I)
      (M := (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S)) (markedHolonomy μ ρ)
    exact (hconj _ _).1 (hX.iff_homConj_eq.1 ((h X ⟨_, hX, (exists_markedHolonomy_eq hℓ hμℓ _).1
      ⟨ρ, rfl⟩⟩).hasHolonomy_iff.1 (hasHolonomy_mapBase_puncturedDiffeo hα hX)))

end QuantumRep.SUn
