/-
Both values of the Arf invariant occur as parities of pairings of embedded surfaces.
-/
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.StableMappingClass.Bridge.CollarStraightening
import Canon.Lemmas.StableMappingClass.Closing.Proofs.Model
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.StableMappingClass.Gluing.Extend
import Canon.Lemmas.StableMappingClass.Gluing.Homotopy
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.RefinementFlip
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.MarkedPush
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinHom
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinResidue
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.Straightening

/-!
# Detection: both Arf invariants are realised

Let a surface with one boundary circle be glued into one of genus one more, itself glued into the
standard closed surface. The diffeomorphisms of the middle surface act on its classes by the whole
stabiliser of the word, which changes the Arf invariant of the refinement pulled back to the
small surface. So on a splitting of the sphere both values occur.

## Main results

* `StableMappingClass.exists_smoothMap_arfSum`: both values in a given collar;
* `StableMappingClass.exists_spinForm_arfSum`: both values on splittings of the sphere, with
  the residues among the spin values.
-/

noncomputable section

open Set Function Topology Matrix
open scoped Manifold ContDiff

namespace StableMappingClass

open StableMappingClass.Torelli (HandleFree)

open BirmanCraggs
open Surface (Mod torelliGroup IsBirmanCraggsValue)
open Surface.Johnson (Homology wordStabilizer)
open StableMappingClass.Johnson (homAction)
open StableMappingClass.TorelliAbelianisation (IsRefinement arfSum)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

/-- A base band makes the form of a smooth embedding a Seifert form up to sign. -/
theorem BaseBand.exists_units_isSeifertForm [NeZero g] {g' : ℕ}
    {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
    {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {μ : FundamentalGroup S x₀ ≃* HandleFree g}
    (B : BaseBand o hx₀ μ) (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    (htr : Torelli.IsPairTransitive g) {i : C(S, Surface.standard g')}
    (hi : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i)
    (hinj : Injective i) (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x))
    (c : Canon.LayerCollar (Surface.standard g')) :
    ∃ τ : ℤˣ, IsSeifertForm ((τ : ℤ) • markedForm i μ c) := by
  obtain ⟨R, -⟩ := B.exists_bandSystem hi hinj hbij honto
  obtain ⟨τ, hτ, -⟩ := R.exists_sign c htr (B.exists_markedFamily_ne_zero hi hinj hbij)
  exact ⟨τ, hτ⟩

/-- **Both Arf invariants in a given collar.**  If in the surfaces of genus one more every
automorphism fixing the word is a mapping class, then for each value some smooth embedding has
parities of that Arf invariant. -/
theorem exists_smoothMap_arfSum (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) [NeZero g] {x₀ : S}
    {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {μ : FundamentalGroup S x₀ ≃* HandleFree g}
    (B : BaseBand o hx₀ μ) (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    (htr : Torelli.IsPairTransitive g) (htr' : Torelli.IsPairTransitive (g + 1))
    (hmodel : ∀ (S' : Type) [TopologicalSpace S'] [T2Space S']
      [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
      (o' : Manifold.Orientation (𝓡∂ 2) S'),
      Surface.IsOfType S' (g + 1) 1 0 → ∃ (y₀ : S') (hy₀ : y₀ ∈ (𝓡∂ 2).boundary S')
        (ν : FundamentalGroup S' y₀ ≃* HandleFree (g + 1)),
        wordStabilizer (g + 1) ≤ (markedAction (o := o') hy₀ ν).range ∧
          Nonempty (BaseBand o' hy₀ ν))
    (c : Canon.LayerCollar (Surface.standard (g + 1))) (A : ZMod 2) :
    ∃ (i : C(S, Surface.standard (g + 1))) (τ : ℤˣ),
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i ∧ Injective i ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x)) ∧
      IsSeifertForm ((τ : ℤ) • markedForm i μ c) ∧
      arfSum (fun v : Homology g => qval ((τ : ℤ) • markedForm i μ c) ⇑v) = A := by
  obtain ⟨S', _, _, _, o', -, -, hS'⟩ := Closing.exists_oneBoundarySurface (g + 1)
  have := hS'.t2Space
  obtain ⟨y₀, hy₀, ν, honto', ⟨B'⟩⟩ := hmodel S' o' hS'
  have := hS'.compactSpace
  have := hS'.pathConnectedSpace
  obtain ⟨j, hjc, hjs, -, hjo, -⟩ := exists_isGluingOn_torus (o := o) o' hS hS'
  obtain ⟨i', hic, his, -, hio, -⟩ := exists_isGluingOn_disc (o := o')
    (Surface.standardOrientation (g + 1)) hS'
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _))
  let J : C(S, S') := ⟨j, hjs.continuous⟩
  let I' : C(S', Surface.standard (g + 1)) := ⟨i', his.continuous⟩
  have hed := bijective_mfderiv_of_preserves hio
  have : CompactSpace (Surface.standard (g + 1)) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard _)
  obtain ⟨τ', hτ'⟩ := B'.exists_units_isSeifertForm honto' htr' (i := I') his hic.injective hed c
  set Q' := (τ' : ℤ) • markedForm I' ν c with hQ'
  let q' : Homology (g + 1) → ZMod 2 := fun v => qval Q' ⇑v
  obtain ⟨P, hP⟩ := exists_hom_markedSum_comp I' J μ ν
  -- the parities of the composite, moved by an element of the stabiliser
  have main : ∀ σ ∈ wordStabilizer (g + 1), ∃ (i : C(S, Surface.standard (g + 1))) (τ : ℤˣ),
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ i ∧ Injective i ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) i x)) ∧
      IsSeifertForm ((τ : ℤ) • markedForm i μ c) ∧
      ∀ v : Homology g, qval ((τ : ℤ) • markedForm i μ c) ⇑v = q' (homAction (g + 1) σ (P v)) := by
    intro σ hσ
    obtain ⟨χ, hχ⟩ := honto' hσ
    obtain ⟨f, rfl⟩ := exists_mem_nearFixing_mk_eq χ
    let φ := extendHom his hic.injective hed hio f
    let Φ : C(Surface.standard (g + 1), Surface.standard (g + 1)) :=
      ((φ : Surface.standard (g + 1) ≃ₜ Surface.standard (g + 1)) :
        C(Surface.standard (g + 1), Surface.standard (g + 1)))
    have hΦ : ContMDiff (𝓡 2) (𝓡 2) ∞ Φ :=
      contMDiff_extendMap his hic.injective hed f.2.1.1.1.1 f.2.2
    have hΦd : ∀ y, Bijective (mfderiv (𝓡 2) (𝓡 2) Φ y) := fun y => by
      obtain ⟨D, hD, -⟩ :=
        preserves_extendMap his hic.injective hed hio f.2.1.1.1.1 f.2.1.1.1.2.2 f.2.2 y
      rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) Φ y) = ⇑D from funext fun v => (hD v).symm]
      exact D.bijective
    have hi : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Φ.comp (I'.comp J)) := hΦ.comp (his.comp hjs)
    have hinj : Injective (Φ.comp (I'.comp J)) :=
      (φ : Surface.standard (g + 1) ≃ₜ Surface.standard (g + 1)).injective.comp
        (hic.injective.comp hjc.injective)
    have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (Φ.comp (I'.comp J)) x) := fun x => by
      change Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (Φ ∘ (i' ∘ j)) x)
      rw [mfderiv_comp x (hΦ.mdifferentiableAt (by simp))
        ((his.comp hjs).mdifferentiableAt (by simp)),
        mfderiv_comp x (his.mdifferentiableAt (by simp)) (hjs.mdifferentiableAt (by simp))]
      exact (hΦd _).comp ((hed _).comp (bijective_mfderiv_of_preserves hjo x))
    obtain ⟨τ, hτ⟩ := B.exists_units_isSeifertForm honto htr hi hinj hbij c
    refine ⟨_, τ, hi, hinj, hbij, hτ, fun v => ?_⟩
    have h2 : markedSum (Φ.comp (I'.comp J)) μ ⇑v =
        markedSum I' ν ⇑(homAction (g + 1) σ (P v)) := by
      rw [markedSum_pushClass, hP, coe_homAction]
      refine pushClass_markedSum I' ν ((f : S' ≃ₜ S') : C(S', S'))
        ((nearFixing_le f.2).1.2 y₀ hy₀) Φ
        (fun s => extendMap_apply hic.injective (f : S' ≃ₜ S') s) σ (fun a => ?_) _
      rw [← hχ, markedAction_mk_apply]
    simp only [q', hQ', qval_units_smul, qval_markedForm, h2]
  have hq' : IsRefinement q' := isRefinement_qval hτ'
  have hqP : IsRefinement fun v => q' (P v) := by
    obtain ⟨i, τ, -, -, -, hτ, hv⟩ := main 1 (one_mem _)
    simpa only [hv, map_one, LinearEquiv.coe_one, id_eq] using isRefinement_qval hτ
  obtain ⟨σ, hσ, -, hA⟩ :=
    TorelliAbelianisation.exists_arfSum_pullback_eq (by omega) hg hq' hqP A
  obtain ⟨i, τ, hi, hinj, hbij, hτ, hv⟩ := main σ hσ
  exact ⟨i, τ, hi, hinj, hbij, hτ, by simpa only [hv] using hA⟩

/-- **Detection.**  For each value a splitting of the three-sphere and an embedding have their
residues in the spin values of a Seifert form of that Arf invariant. -/
theorem exists_spinForm_arfSum [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) [NeZero g] {x₀ : S}
    {hx₀ : x₀ ∈ (𝓡∂ 2).boundary S} {μ : FundamentalGroup S x₀ ≃* HandleFree g}
    (B : BaseBand o hx₀ μ) (honto : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    (htr : Torelli.IsPairTransitive g) (htr' : Torelli.IsPairTransitive (g + 1))
    (hmodel : ∀ (S' : Type) [TopologicalSpace S'] [T2Space S']
      [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
      (o' : Manifold.Orientation (𝓡∂ 2) S'),
      Surface.IsOfType S' (g + 1) 1 0 → ∃ (y₀ : S') (hy₀ : y₀ ∈ (𝓡∂ 2).boundary S')
        (ν : FundamentalGroup S' y₀ ≃* HandleFree (g + 1)),
        wordStabilizer (g + 1) ≤ (markedAction (o := o') hy₀ ν).range ∧
          Nonempty (BaseBand o' hy₀ ν))
    (hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    (hinjμ : Injective (markedAction (o := o) hx₀ μ)) (A : ZMod 2) :
    ∃ (g' : ℕ) (H₁ H₂ : Set Canon.SphereThree) (e : S → Canon.SphereThree)
      (Q : Matrix (Idx g) (Idx g) ℤ),
      Manifold3.IsHeegaardSplitting g' H₁ H₂ ∧ IsEmbedding e ∧ range e ⊆ H₁ ∩ H₂ ∧
      IsSeifertForm Q ∧ arfSum (fun v : Homology g => qval Q ⇑v) = A ∧
      ∀ (φ : torelliGroup o) (k : ZMod 2),
        (markedAction hx₀ μ (φ : Mod o (∅ : Set S)), k) ∈ spinValues Q →
          IsBirmanCraggsValue o H₁ H₂ e φ k := by
  obtain ⟨H₁, H₂, h⟩ := Manifold3.exists_isHeegaardSplitting_sphere (g + 1)
  obtain ⟨θ'⟩ := h.nonempty_homeomorph_inter_standard
  obtain ⟨T, c, hV, -, h0⟩ := exists_layerCollar_of_splitting h θ'.symm
  obtain ⟨i, τ, hi, hinj, hbij, hτ, hA⟩ :=
    exists_smoothMap_arfSum o hS hg B honto htr htr' hmodel c A
  have := hS.compactSpace
  have he : IsEmbedding fun x => (θ'.symm (i x) : Canon.SphereThree) :=
    ((continuous_subtype_val.comp (θ'.symm.continuous.comp i.continuous)).isClosedEmbedding
      (Subtype.val_injective.comp (θ'.symm.injective.comp hinj))).isEmbedding
  have hr : range (fun x => (θ'.symm (i x) : Canon.SphereThree)) ⊆ H₁ ∩ H₂ :=
    range_subset_iff.2 fun x => (θ'.symm (i x)).2
  obtain ⟨τ₁, hτ₁, hval⟩ := B.exists_sign_forall_spinValues hS htr hz hinjμ honto h he hr hV h0
    hi hinj hbij fun f _ ψ hψ => ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => rfl,
      fun y => by
        refine (?_ : _ = ψ (θ'.symm y))
        rw [hψ]
        by_cases hy : y ∈ range i
        · obtain ⟨s, rfl⟩ := hy
          rw [extendFun_apply hinj]
          exact (extendFun_apply (e := fun s => θ'.symm (i s)) (θ'.symm.injective.comp hinj)
            f s).symm
        · rw [extendFun_of_notMem f hy]
          refine (extendFun_of_notMem (e := fun s => θ'.symm (i s)) f ?_).symm
          rintro ⟨s, hs⟩
          exact hy ⟨s, θ'.symm.injective hs⟩⟩
  refine ⟨g + 1, H₁, H₂, _, _, h, he, hr, hτ₁, ?_, hval⟩
  simp only [qval_units_smul] at hA ⊢
  exact hA

end StableMappingClass
