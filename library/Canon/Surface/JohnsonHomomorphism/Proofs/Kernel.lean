/-
The kernel of the Johnson homomorphism read in a marking.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Kernel
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.Realisation
import Canon.Lemmas.StableMappingClass.Johnson.KernelClosure
import Canon.Surface.JohnsonHomomorphism.Proofs
import Canon.Surface.JohnsonHomomorphism.Proofs.Separating.Dictionary
import Canon.Surface.JohnsonHomomorphism.Proofs.TauGlue

/-!
# The kernel theorem, read in a marking

In a marking that makes the mapping class group the stabiliser of the surface word, the kernel of
the Johnson homomorphism is the subgroup of the separating twists, once every normal subgroup of
the stabiliser that holds the model separating twists holds the kernel of `tau`.

## Main results

* `StableMappingClass.existsUnique_isJohnsonHomomorphism_and_ker_eq_of_marking`
* `StableMappingClass.existsUnique_isJohnsonHomomorphism_and_ker_eq_of_model`
-/

open scoped Manifold ContDiff
open Surface (Mod torelliGroup IsJohnsonHomomorphism separatingTwistSubgroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Johnson (tau wordTorelli)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}

/-- Johnson's kernel theorem, from its model in the stabiliser of the surface word. -/
theorem existsUnique_isJohnsonHomomorphism_and_ker_eq_of_marking (hS : Surface.IsOfType S g 1 0)
    (hg : 3 ≤ g) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Function.Injective c)
    (hrange : Set.range c = (𝓡∂ 2).boundary S)
    (hμ : μ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop c).cast hc.symm hc.symm))) = Surface.surfaceRelator g)
    (hinj : Function.Injective (markedAction (o := o) hx₀ μ))
    (honto : (markedAction (o := o) hx₀ μ).range = wordStabilizer g)
    (hker : ∀ K : Subgroup (wordStabilizer g), K.Normal →
      (∀ p q (hq : q ≤ g), Torelli.sepTwist p q hq ∈ K) →
      ∀ α : wordTorelli g, tau g α = 1 → (⟨α, α.2.1⟩ : wordStabilizer g) ∈ K) :
    (∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
      ∀ τ, IsJohnsonHomomorphism o x₀ hx₀ τ →
        τ.ker.map (torelliGroup o).subtype = separatingTwistSubgroup o := by
  have := hS.pathConnectedSpace
  refine ⟨(Surface.existsUnique_isJohnsonHomomorphism_and_surjective_proved o hS hg x₀ hx₀).1,
    fun τ hτ => ?_⟩
  have hz : ∀ φ : Mod o (∅ : Set S), markedAction hx₀ μ φ ∈ wordStabilizer g :=
    fun φ => honto.le ⟨φ, rfl⟩
  let e : Mod o (∅ : Set S) ≃* wordStabilizer g :=
    MulEquiv.ofBijective ((markedAction hx₀ μ).codRestrict _ hz)
      ⟨fun φ ψ h => hinj (congrArg Subtype.val h), fun α =>
        let ⟨φ, hφ⟩ := honto.ge α.2
        ⟨φ, Subtype.ext hφ⟩⟩
  rw [Johnson.ker_eq_comap_ker_tau hx₀ hS c hc hci hrange hμ hz hτ]
  ext φ
  rw [mem_separatingTwistSubgroup_iff hS hx₀ μ c hc hci
    (fun z => hrange ▸ Set.mem_range_self z) hμ e (fun _ => rfl),
    Johnson.mem_closure_sepTwist_iff hker]
  constructor
  · rintro ⟨⟨ψ, hψ⟩, hk, rfl⟩
    exact ⟨(Johnson.mem_torelliGroup_iff hx₀ hz ψ).1 hψ, hk⟩
  · rintro ⟨h, hk⟩
    exact ⟨⟨φ, (Johnson.mem_torelliGroup_iff hx₀ hz φ).2 h⟩, hk, rfl⟩

/-- Johnson's kernel theorem from its model: every boundary point carries a marking in which the
mapping class group is the stabiliser of the surface word. -/
theorem existsUnique_isJohnsonHomomorphism_and_ker_eq_of_model (hS : Surface.IsOfType S g 1 0)
    (hg : 3 ≤ g) (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (hker : ∀ K : Subgroup (wordStabilizer g), K.Normal →
      (∀ p q (hq : q ≤ g), Torelli.sepTwist p q hq ∈ K) →
      ∀ α : wordTorelli g, tau g α = 1 → (⟨α, α.2.1⟩ : wordStabilizer g) ∈ K) :
    (∃! τ, IsJohnsonHomomorphism o x₀ hx₀ τ) ∧
      ∀ τ, IsJohnsonHomomorphism o x₀ hx₀ τ →
        τ.ker.map (torelliGroup o).subtype = separatingTwistSubgroup o := by
  have := hS.compactSpace
  obtain ⟨μ, c, hc, hci, hrange, hμ, -⟩ :=
    Surface.exists_boundaryWordBasis o (by omega : 1 ≤ g) hS hx₀
  exact existsUnique_isJohnsonHomomorphism_and_ker_eq_of_marking hS hg hx₀ μ c hc hci hrange hμ
    (injective_markedAction hS (by omega) hx₀ μ)
    (range_markedAction hS (by omega) hx₀ μ c hc hci hrange (ε := 1) (by simpa using hμ)) hker

end StableMappingClass
