import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# Algebra homomorphisms from stated skein algebras

An assignment to stated tangles that is invariant under isotopy, multiplicative for stacking and
compatible with the relations extends uniquely to an algebra homomorphism of the stated skein
algebra.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- An isotopy invariant multiplicative assignment is a homomorphism on the classes of tangles. -/
lemma exists_monoidHom_tangleClass {v : StatedTangle F → B}
    (hiso : ∀ α β, StatedTangle.IsotopyStep α β → v α = v β) (hone : v (.empty F) = 1)
    (hmul : ∀ α β, v (α.stack β) = v α * v β) :
    ∃ h : TangleClass F →* B, ∀ α, h (TangleClass.mk α) = v α := by
  have hclass : ∀ α β : StatedTangle F, α.IsIsotopic β → v α = v β := by
    intro α β h
    induction h with
    | rel a b h => exact hiso a b h
    | refl a => rfl
    | symm a b _ h => exact h.symm
    | trans a b c _ _ h h' => exact h.trans h'
  refine ⟨{ toFun := Quotient.lift v hclass, map_one' := hone, map_mul' := fun x y => ?_ },
    fun α => rfl⟩
  induction x using Quotient.inductionOn with
  | h α =>
  induction y using Quotient.inductionOn with
  | h β => exact hmul α β

namespace StatedSkeinAlgebra

variable {o : ManifoldOrientation (𝓡∂ 2) F} {u : Rˣ}

/-- Two homomorphisms of the stated skein algebra that agree on tangles are equal. -/
theorem algHom_ext {f g : StatedSkeinAlgebra o u →ₐ[R] B}
    (h : ∀ α, f (mk o u α) = g (mk o u α)) : f = g := by
  let q : TangleModule F R →ₐ[R] StatedSkeinAlgebra o u := Ideal.Quotient.mkₐ R _
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ : ∃ y, q y = x := Ideal.Quotient.mk_surjective x
  refine DFunLike.congr_fun (MonoidAlgebra.algHom_ext (φ₁ := f.comp q) (φ₂ := g.comp q)
    (fun c => ?_) (Subsingleton.elim _ _)) y
  induction c using Quotient.inductionOn with
  | h α => exact h α

/-- An assignment to stated tangles that is invariant under isotopy, multiplicative, and
compatible with the Kauffman and boundary relations extends uniquely to the algebra. -/
theorem existsUnique_algHom (v : StatedTangle F → B)
    (hiso : ∀ α β, StatedTangle.IsotopyStep α β → v α = v β) (hone : v (.empty F) = 1)
    (hmul : ∀ α β, v (α.stack β) = v α * v β)
    (hskein : ∀ α αA αB, IsStatedKauffmanTriple o α αA αB →
      v α = ((u ^ 2 : Rˣ) : R) • v αA + ((u ^ 2)⁻¹ : Rˣ).val • v αB)
    (hloop : ∀ β α, IsStatedTrivialLoop o β α →
      v α = -(((u ^ 2 : Rˣ) : R) ^ 2 + ((u ^ 2)⁻¹ : Rˣ).val ^ 2) • v β)
    (hcap : ∀ β α, IsCapExtension o 1 (-1) β α → v α = (↑u⁻¹ : R) • v β)
    (hcap_same : ∀ ε β α, IsCapExtension o ε ε β α → v α = 0)
    (htriple : ∀ α α' β, IsBoundaryTriple o α α' β →
      v α = ((u : R) ^ 4) • v α' + (↑u⁻¹ : R) • v β) :
    ∃! f : StatedSkeinAlgebra o u →ₐ[R] B, ∀ α, f (mk o u α) = v α := by
  obtain ⟨h, hh⟩ := exists_monoidHom_tangleClass hiso hone hmul
  let L := MonoidAlgebra.lift R B (TangleClass F) h
  have hL : ∀ α, L (freeClass R α) = v α := fun α => by
    simp [L, freeClass, MonoidAlgebra.lift_single, hh]
  have hker : Submodule.span R (kauffmanRelators o (u ^ 2) ∪ boundaryRelators o u) ≤
      LinearMap.ker L.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro x ((⟨α, αA, αB, ha, rfl⟩ | ⟨β, α, ha, rfl⟩) |
      ((⟨β, α, ha, rfl⟩ | ⟨ε, β, α, ha, rfl⟩) | ⟨α, α', β, ha, rfl⟩))
    · simp [hL, hskein α αA αB ha]
    · simp [hL, hloop β α ha]
      module
    · simp [hL, hcap β α ha]
    · simp [hL, hcap_same ε β α ha]
    · simp [hL, htriple α α' β ha]
  refine ⟨Ideal.Quotient.liftₐ (relatorIdeal (isStackClosed_statedRelators o u)) L
    fun _ hx => hker hx, hL, fun g hg => algHom_ext fun α => (hg α).trans (hL α).symm⟩

end StatedSkeinAlgebra

end Canon.Skein

end
