/-
Finite generation of the Torelli group transferred from the word Torelli group.
-/
import Canon.Surface.BoundingPair
import Canon.Surface.JohnsonHomomorphism.Proofs.TauGlue
import Canon.Surface.PositiveDehnTwist
import Mathlib.GroupTheory.Finiteness

/-!
# Finite generation by bounding pair maps, read in a marking

Let a marking of the fundamental group make the mapping class group the stabiliser of the
surface word.  If one bounding pair map is a conjugate of an element `x` or of `x⁻¹`, conjugates
of bounding pair maps are bounding pair maps, and finitely many conjugates of `x` generate the
word Torelli group, then finitely many bounding pair maps generate the Torelli group.

## Main results

* `StableMappingClass.exists_boundingPairMaps_closure_eq_of_marking`
-/

open scoped Manifold ContDiff
open Surface (IsBoundingPair IsPositiveDehnTwist Mod torelliGroup)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass

/-- Generators pulled back along an injective homomorphism: if finitely many conjugates of `x`
by elements of the image generate `L`, some class `φ` maps to a conjugate of `x` or `x⁻¹`, and
`P` is kept by conjugation, then finitely many elements with `P` generate the preimage of `L`. -/
theorem exists_fin_family_closure_eq_comap {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) {L : Subgroup H} (hL : L ≤ f.range) {x : H}
    {A : Set H} (hA : A.Finite) (hAx : ∀ a ∈ A, ∃ σ ∈ f.range, a = σ * x * σ⁻¹)
    (hcl : Subgroup.closure A = L) {P : G → Prop} (hP : ∀ φ ψ : G, P φ → P (ψ * φ * ψ⁻¹))
    (hbase : ∃ φ α, P φ ∧ α ∈ f.range ∧ (f φ = α * x * α⁻¹ ∨ f φ = α * x⁻¹ * α⁻¹)) :
    ∃ (n : ℕ) (v : Fin n → G), (∀ i, P (v i)) ∧ Subgroup.closure (Set.range v) = L.comap f := by
  obtain ⟨φ, _, hφ, ⟨β, rfl⟩, hval⟩ := hbase
  have key : ∀ a ∈ A, ∃ y, P y ∧ (f y = a ∨ f y = a⁻¹) := by
    intro a ha
    obtain ⟨_, ⟨ψ, rfl⟩, rfl⟩ := hAx a ha
    refine ⟨ψ * β⁻¹ * φ * (ψ * β⁻¹)⁻¹, hP _ _ hφ, ?_⟩
    rcases hval with h | h
    · exact Or.inl (by simp only [map_mul, map_inv, h]; group)
    · exact Or.inr (by simp only [map_mul, map_inv, h]; group)
  choose y hy using key
  obtain ⟨n, e⟩ := hA.to_subtype |>.exists_equiv_fin
  obtain ⟨e⟩ := e
  refine ⟨n, fun i => y _ (e.symm i).2, fun i => (hy _ (e.symm i).2).1, ?_⟩
  apply Subgroup.map_injective hf
  rw [Subgroup.map_comap_eq_self hL, MonoidHom.map_closure, ← hcl]
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rcases (hy _ (e.symm i).2).2 with h | h <;> rw [h]
    · exact Subgroup.subset_closure (e.symm i).2
    · exact inv_mem (Subgroup.subset_closure (e.symm i).2)
  · intro a ha
    have hmem : f (y a ha) ∈ Subgroup.closure (f '' Set.range fun i => y _ (e.symm i).2) :=
      Subgroup.subset_closure ⟨_, ⟨e ⟨a, ha⟩, by simp⟩, rfl⟩
    rcases (hy a ha).2 with h | h <;> rw [h] at hmem
    · exact hmem
    · exact inv_mem_iff.1 hmem

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- **Finite generation read in a marking.**  Let the marked action be injective onto the
stabiliser of the surface word, let one bounding pair map act as a conjugate of `x` or `x⁻¹`,
let conjugates of bounding pair maps be bounding pair maps, and let finitely many conjugates of
`x` generate the word Torelli group.  Then finitely many bounding pair maps generate the Torelli
group, which is finitely generated. -/
theorem exists_boundingPairMaps_closure_eq_of_marking [PathConnectedSpace S]
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g)
    (hinj : Function.Injective (markedAction (o := o) hx₀ μ))
    (hrange : wordStabilizer g ≤ (markedAction (o := o) hx₀ μ).range)
    {x : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    (hbase : ∃ (a b : Set S) (Ta Tb : Mod o (∅ : Set S)) (α : MulAut (FreeGroup (Fin g ⊕ Fin g))),
      IsBoundingPair a b ∧ Disjoint (a ∪ b) ((𝓡∂ 2).boundary S) ∧
        IsPositiveDehnTwist o ∅ a Ta ∧ IsPositiveDehnTwist o ∅ b Tb ∧ α ∈ wordStabilizer g ∧
        (markedAction hx₀ μ (Ta * Tb⁻¹) = α * x * α⁻¹ ∨
          markedAction hx₀ μ (Ta * Tb⁻¹) = α * x⁻¹ * α⁻¹))
    (htransport : ∀ (φ : Mod o (∅ : Set S)) (a b : Set S) (Ta Tb : Mod o (∅ : Set S)),
      IsBoundingPair a b → Disjoint (a ∪ b) ((𝓡∂ 2).boundary S) →
      IsPositiveDehnTwist o ∅ a Ta → IsPositiveDehnTwist o ∅ b Tb →
      ∃ (a' b' : Set S) (Ta' Tb' : Mod o (∅ : Set S)),
        IsBoundingPair a' b' ∧ Disjoint (a' ∪ b') ((𝓡∂ 2).boundary S) ∧
          IsPositiveDehnTwist o ∅ a' Ta' ∧ IsPositiveDehnTwist o ∅ b' Tb' ∧
          Ta' * Tb'⁻¹ = φ * (Ta * Tb⁻¹) * φ⁻¹)
    (hmodel : ∃ A : Set (MulAut (FreeGroup (Fin g ⊕ Fin g))), A.Finite ∧
      A ⊆ (fun σ => σ * x * σ⁻¹) '' wordStabilizer g ∧
      Subgroup.closure A = Johnson.wordTorelli g) :
    (∃ (n : ℕ) (a b : Fin n → Set S) (Ta Tb : Fin n → Mod o (∅ : Set S)),
      (∀ i, IsBoundingPair (a i) (b i) ∧ Disjoint (a i ∪ b i) ((𝓡∂ 2).boundary S) ∧
        IsPositiveDehnTwist o ∅ (a i) (Ta i) ∧ IsPositiveDehnTwist o ∅ (b i) (Tb i)) ∧
      Subgroup.closure (Set.range fun i => Ta i * (Tb i)⁻¹) = torelliGroup o) ∧
    Group.FG (torelliGroup o) := by
  have hcomap : torelliGroup o = (Johnson.wordTorelli g).comap (markedAction hx₀ μ) :=
    Subgroup.ext fun φ => Johnson.mem_torelliGroup_iff hx₀ hz φ
  obtain ⟨A, hAf, hAx, hcl⟩ := hmodel
  obtain ⟨a₀, b₀, Ta₀, Tb₀, α, hp, hd, hta, htb, hα, hval⟩ := hbase
  obtain ⟨n, v, hv, hclv⟩ := exists_fin_family_closure_eq_comap hinj
    (le_trans Johnson.wordTorelli_le_wordStabilizer hrange) hAf
    (fun a ha => by
      obtain ⟨σ, hσ, rfl⟩ := hAx ha
      exact ⟨σ, hrange hσ, rfl⟩) hcl
    (P := fun φ => ∃ (a b : Set S) (Ta Tb : Mod o (∅ : Set S)), IsBoundingPair a b ∧
      Disjoint (a ∪ b) ((𝓡∂ 2).boundary S) ∧ IsPositiveDehnTwist o ∅ a Ta ∧
      IsPositiveDehnTwist o ∅ b Tb ∧ φ = Ta * Tb⁻¹)
    (by
      rintro _ ψ ⟨a, b, Ta, Tb, h₁, h₂, h₃, h₄, rfl⟩
      obtain ⟨a', b', Ta', Tb', g₁, g₂, g₃, g₄, g₅⟩ := htransport ψ a b Ta Tb h₁ h₂ h₃ h₄
      exact ⟨a', b', Ta', Tb', g₁, g₂, g₃, g₄, g₅.symm⟩)
    ⟨Ta₀ * Tb₀⁻¹, α, ⟨a₀, b₀, Ta₀, Tb₀, hp, hd, hta, htb, rfl⟩, hrange hα, hval⟩
  choose a b Ta Tb h₁ h₂ h₃ h₄ h₅ using hv
  rw [← hcomap] at hclv
  refine ⟨⟨n, a, b, Ta, Tb, fun i => ⟨h₁ i, h₂ i, h₃ i, h₄ i⟩, ?_⟩, ?_⟩
  · rw [← hclv, show v = fun i => Ta i * (Tb i)⁻¹ from funext h₅]
  · rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    exact ⟨Set.range v, hclv, Set.finite_range v⟩

end StableMappingClass
