import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Components
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorRelation
import Canon.Other.Proofs.TQFT.CornerBordism.MappingCylinder
import Canon.Other.Proofs.TQFT.CornerBordism.SignatureBordism

/-!
# Three-dimensional bordisms with componentwise signature structure

A bordism with corners carries one integer on each connected component, the signature of its
bounding four-manifold. When two are glued, a component of the result gets the sum over the pieces
that make it up, corrected by the Maslov index of the three Lagrangians that meet there.

## Main definitions

* `Canon.SignatureCornerBordism A B`, with `IsEquivalent`, `vcomp`, `cylinder` and `idCylinder`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {X Y : ClosedOrientedManifold 1}

/-- A bordism with corners between bordisms with componentwise signature structure, with an
integer on each of its connected components, the signature of its bounding four-manifold.


-/
structure SignatureCornerBordism (A B : SignatureBordism X Y) : Type 1 where
  /-- The underlying bordism with corners. -/
  bordism : CornerBordism A.bordism B.bordism
  /-- The signature of each component. -/
  signature : ConnectedComponents bordism.carrier → ℤ

namespace SignatureCornerBordism

variable {A B C : SignatureBordism X Y}

/-- Two bordisms with corners with componentwise signature structure are equivalent if a
diffeomorphism relative to the boundary carries the signatures of components into each other.


-/
def IsEquivalent (M M' : SignatureCornerBordism A B) : Prop :=
  ∃ φ : M.bordism.carrier ≃ₘ^∞⟮cornerModel 1, cornerModel 1⟯ M'.bordism.carrier,
    IsOrientationPreserving M.bordism.orientation M'.bordism.orientation φ ∧
    (∀ w, φ ∘ M.bordism.botCollar =ᶠ[𝓝 (w, 0)] M'.bordism.botCollar) ∧
    (∀ w, φ ∘ M.bordism.topCollar =ᶠ[𝓝 (w, 0)] M'.bordism.topCollar) ∧
    (∀ x, φ ∘ M.bordism.inSide =ᶠ[𝓝 (x, 0)] M'.bordism.inSide) ∧
    (∀ y, φ ∘ M.bordism.outSide =ᶠ[𝓝 (y, 0)] M'.bordism.outSide) ∧
    ∀ p, M'.signature (ConnectedComponents.mk (φ p)) = M.signature (ConnectedComponents.mk p)

theorem IsEquivalent.bordism {M M' : SignatureCornerBordism A B} (h : IsEquivalent M M') :
    CornerBordism.IsEquivalent M.bordism M'.bordism :=
  h.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem IsEquivalent.refl (M : SignatureCornerBordism A B) : IsEquivalent M M :=
  ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl,
    fun _ ↦ .rfl, fun _ ↦ .rfl, fun _ ↦ rfl⟩

theorem IsEquivalent.symm {M M' : SignatureCornerBordism A B} (h : IsEquivalent M M') :
    IsEquivalent M' M := by
  obtain ⟨φ, hφ, hb, ht, hi, ho, hn⟩ := h
  refine ⟨φ.symm, hφ.symm_diffeomorph,
    fun w ↦ (hb w).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun w ↦ (ht w).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun x ↦ (hi x).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm,
    fun y ↦ (ho y).mono fun p hp ↦ φ.symm_apply_eq.2 hp.symm, fun p ↦ ?_⟩
  rw [← hn (φ.symm p), φ.apply_symm_apply]

theorem IsEquivalent.trans {M M' M'' : SignatureCornerBordism A B} (h : IsEquivalent M M')
    (h' : IsEquivalent M' M'') : IsEquivalent M M'' := by
  obtain ⟨φ, hφ, hb, ht, hi, ho, hn⟩ := h
  obtain ⟨ψ, hψ, hb', ht', hi', ho', hn'⟩ := h'
  refine ⟨φ.trans ψ, hψ.comp hφ (ψ.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
    fun w ↦ ?_, fun w ↦ ?_, fun x ↦ ?_, fun y ↦ ?_, fun p ↦ (hn' (φ p)).trans (hn p)⟩
  · filter_upwards [hb w, hb' w] with p hp hp'
    simp_all
  · filter_upwards [ht w, ht' w] with p hp hp'
    simp_all
  · filter_upwards [hi x, hi' x] with p hp hp'
    simp_all
  · filter_upwards [ho y, ho' y] with p hp hp'
    simp_all

/-- Equivalence, as a setoid. -/
instance setoid (A B : SignatureBordism X Y) : Setoid (SignatureCornerBordism A B) :=
  ⟨IsEquivalent, ⟨IsEquivalent.refl, IsEquivalent.symm, IsEquivalent.trans⟩⟩

/-- The interior classes of the middle surface that live on a component of a vertical composite. -/
def seamClasses (M : CornerBordism A.bordism B.bordism) (N : CornerBordism B.bordism C.bordism)
    (c : ConnectedComponents (M.vgluing N).Space) :
    Submodule ℝ B.bordism.interiorCohomology :=
  B.bordism.supportedClasses
    {w | ConnectedComponents.mk ((M.vgluing N).inl (M.topInclusion w)) = c}

/-- The correction on a component of a vertical composite: the Maslov index, on the classes of
the middle surface that live there, of the Lagrangian of the bottom pushed forwards, that of the
middle surface and that of the top pulled back. -/
def gluingDefect (M : CornerBordism A.bordism B.bordism) (N : CornerBordism B.bordism C.bordism)
    (c : ConnectedComponents (M.vgluing N).Space) : ℤ :=
  maslovIndex (V := B.bordism.interiorCohomology) B.bordism.interiorCupForm
    (relationImage (V := A.bordism.interiorCohomology) (W := B.bordism.interiorCohomology)
      M.interiorRelation A.lagrangian ⊓ seamClasses M N c)
    (B.lagrangian ⊓ seamClasses M N c)
    (relationPreimage (V := B.bordism.interiorCohomology) (W := C.bordism.interiorCohomology)
      N.interiorRelation C.lagrangian ⊓ seamClasses M N c)

/-- The vertical composite of bordisms with corners with componentwise signature structure: the
bordisms are glued, and a component of the result has as signature the sum of those of the
components in it, less the Maslov index of the three Lagrangians on the part of the middle
surface in it.


-/
def vcomp (M : SignatureCornerBordism A B) (N : SignatureCornerBordism B C) :
    SignatureCornerBordism A C where
  bordism := M.bordism.vcomp N.bordism
  signature c :=
    ((∑ᶠ a ∈ {a | (M.bordism.vgluing N.bordism).continuous_inl.connectedComponentsMap a = c},
        M.signature a) +
      ∑ᶠ b ∈ {b | (M.bordism.vgluing N.bordism).continuous_inr.connectedComponentsMap b = c},
        N.signature b) - gluingDefect M.bordism N.bordism c

/-- The mapping cylinder of a diffeomorphism of surfaces relative to the boundary, with all
signatures zero.


-/
def cylinder (φ : Bordism.Iso A.bordism B.bordism) : SignatureCornerBordism A B where
  bordism := CornerBordism.mappingCylinder_o φ
  signature := 0

/-- The identity: the cylinder with all signatures zero. -/
def idCylinder (A : SignatureBordism X Y) : SignatureCornerBordism A A where
  bordism := CornerBordism.refl A.bordism
  signature := 0

end SignatureCornerBordism

end Canon

end
