import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.FurtherNotions.PantsBundle.CoreCocycle
import Canon.Lemmas.StableMappingClass.Gluing.Existence
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom
import Canon.Lemmas.Surface.BorderedSymplecticBasis
import Canon.Lemmas.Surface.ClosedSymplecticBasis
import Canon.Lemmas.Surface.CoreCocycleBasis
import Canon.Lemmas.Surface.CoreCocycleIdentity
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Lemmas.Surface.TorusCoboundary
import Canon.Surface.CoreCocycle
import Canon.Surface.MeyerCocycle.Sanity
import Canon.Surface.SymplecticBasis.Sanity

/-!
# Tests for the cocycle of the core of the Casson invariant

On the torus with its intersection form and the basis of the two circles: the value `3` at two
Dehn twists for the zero crossed homomorphism, and `-8` at two quarter turns for the coboundary of
the first circle.  In general the value at the trivial class is zero, and where both classes act
trivially on the homology it is minus the intersection number of the values of `k`; it satisfies
the identity of a two-cocycle, in particular on the surfaces with one boundary circle, and it does
not depend on the symplectic basis.
The matrices on the homology are always symplectic, so the value is given by Meyer's signature
everywhere, which is minus the signature of the surface bundles over the pair of pants.
-/

noncomputable section

namespace Surface.CoreCocycleSanity

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

open Manifold Manifold.FlatTorus Surface.FlatTorusExample Surface.MeyerCocycleSanity

/-- With `k = 0` two twists of the torus have the value `3`: three times Meyer's formula, added. -/
theorem coreCocycle_zero_twist :
    ∀ (hQ : Manifold.IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1) homologyForm)
      (hb : IsSymplecticBasis (FlatTorus.orientation 2) circleBasis),
    coreCocycle (FlatTorus.orientation 2) hQ hb 0
      (QuotientGroup.mk smoothShearMember, QuotientGroup.mk smoothShearMember) = 3 := by
  intro hQ hb
  have h : HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis
      (Mod.toHomeoMod (FlatTorus.orientation 2) ∅ (QuotientGroup.mk smoothShearMember),
        Mod.toHomeoMod (FlatTorus.orientation 2) ∅ (QuotientGroup.mk smoothShearMember)) = 1 :=
    meyerCocycle_shear_shear
  rw [coreCocycle, h]
  simp [show ∀ φ, (0 : groupCohomology.cocycles₁ (Rep.of smoothHomologyAction)) φ = 0 from
    fun _ => rfl]

/-- With `k` the coboundary of the first circle two quarter turns have the value `-8`: the
intersection number `-2` of `k(φ⁻¹) = -b - a` and `k(φ) = b - a`, and three times Meyer's `-2`. -/
theorem coreCocycle_coboundary_quarterTurn :
    ∀ (hQ : Manifold.IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1) homologyForm)
      (hb : IsSymplecticBasis (FlatTorus.orientation 2) circleBasis),
    coreCocycle (FlatTorus.orientation 2) hQ hb circleCoboundary
      (QuotientGroup.mk smoothQuarterTurnMember, QuotientGroup.mk smoothQuarterTurnMember) =
        -8 := by
  intro hQ hb
  have h : HomeoMod.homologySignature (FlatTorus.orientation 2) circleBasis
      (Mod.toHomeoMod (FlatTorus.orientation 2) ∅ (QuotientGroup.mk smoothQuarterTurnMember),
        Mod.toHomeoMod (FlatTorus.orientation 2) ∅ (QuotientGroup.mk smoothQuarterTurnMember)) =
      -2 :=
    meyerCocycle_quarterTurn
  rw [coreCocycle, h, circleCoboundary_quarterTurn.1, circleCoboundary_quarterTurn.2,
    circleBasis_apply.1, circleBasis_apply.2]
  simp [homologyForm_self, homologyForm_circleOne_circleTwo, homologyForm_circleTwo_circleOne]

/-- The hypotheses hold on the torus. -/
theorem coreCocycle_torus_nonempty :
    ∃ (hQ : Manifold.IsHomologyIntersectionForm (FlatTorus.orientation 2) (k := 1) homologyForm)
      (hb : IsSymplecticBasis (FlatTorus.orientation 2) circleBasis),
    coreCocycle (FlatTorus.orientation 2) hQ hb 0
      (QuotientGroup.mk smoothShearMember, QuotientGroup.mk smoothShearMember) ≠ 0 :=
  ⟨HomologyIntersectionFormTest.torus, SymplecticBasisSanity.isSymplecticBasis_circleBasis, by
    rw [coreCocycle_zero_twist]
    norm_num⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {g : ℕ}
  {b : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  {Q : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
  (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : IsSymplecticBasis o b)
  (k : groupCohomology.cocycles₁
    (Rep.of ((HomeoMod.homologyAction o).comp (Mod.toHomeoMod o (∅ : Set S)))))

/-- The value at the trivial class is zero, a crossed homomorphism vanishing there. -/
theorem coreCocycle_one_left (ψ : Mod o (∅ : Set S)) : coreCocycle o hQ hb k (1, ψ) = 0 := by
  rw [coreCocycle]
  simp only [inv_one, map_one, groupCohomology.cocycles₁_map_one]
  erw [MeyerCocycleSanity.meyerCocycle_one_left]
  simp

/-- Where the classes act trivially on the homology it is `-(k φ · k ψ)`. -/
theorem coreCocycle_of_homologyAction_eq_one (φ ψ : Mod o (∅ : Set S))
    (h : HomeoMod.homologyAction o (Mod.toHomeoMod o ∅ φ) = 1) :
    coreCocycle o hQ hb k (φ, ψ) = -Q (k φ) (k ψ) := by
  have hk := (groupCohomology.mem_cocycles₁_iff k.1).1 k.2 φ φ⁻¹
  have h' : k φ⁻¹ = -k φ := by
    rw [mul_inv_cancel] at hk
    rw [show k.1 1 = 0 from groupCohomology.cocycles₁_map_one k] at hk
    change (0 : _) = HomeoMod.homologyAction o (Mod.toHomeoMod o ∅ φ) (k φ⁻¹) + k φ at hk
    rw [h, Module.End.one_apply] at hk
    exact eq_neg_of_add_eq_zero_left hk.symm
  rw [coreCocycle, h', MeyerCocycleSanity.meyerCocycle_eq_zero_of_homologyAction_eq_one o b h]
  simp

/-- The value does not depend on the symplectic basis. -/
theorem coreCocycle_eq_of_basis {b' : Module.Basis (Fin g ⊕ Fin g) ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb' : IsSymplecticBasis o b') : coreCocycle o hQ hb k = coreCocycle o hQ hb' k :=
  coreCocycle_eq_of_isSymplecticBasis hQ hb hb' k

/-- The identity of a two-cocycle with trivial coefficients, with or without boundary. -/
theorem coreCocycle_identity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {g : ℕ}
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁ (Rep.of ((HomeoMod.homologyAction o).comp
      (Mod.toHomeoMod o (∅ : Set S))))) (φ ψ χ : Mod o (∅ : Set S)) :
    coreCocycle o hQ hb k (φ * ψ, χ) + coreCocycle o hQ hb k (φ, ψ) =
      coreCocycle o hQ hb k (ψ, χ) + coreCocycle o hQ hb k (φ, ψ * χ) := by
  simpa using (groupCohomology.mem_cocycles₂_iff
    (A := Rep.trivial ℤ (Mod o (∅ : Set S)) ℤ) _).1
      (coreCocycle_mem_cocycles₂ hQ hb k) φ ψ χ

/-- **The setting of the theorem**: every oriented surface of genus `g` with one boundary circle
has an intersection form and a symplectic basis, and there the function is a two-cocycle for
every crossed homomorphism, equal to `-(k φ · k ψ)` on the Torelli group. -/
theorem coreCocycle_bordered {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}
    (hS : IsOfType S g 1 0) (o : Manifold.Orientation (𝓡∂ 2) S) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
      (b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))
      (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : IsSymplecticBasis o b),
      ∀ k : groupCohomology.cocycles₁ (Rep.of ((HomeoMod.homologyAction o).comp
          (Mod.toHomeoMod o (∅ : Set S)))),
        coreCocycle o hQ hb k ∈
            groupCohomology.cocycles₂ (Rep.trivial ℤ (Mod o (∅ : Set S)) ℤ) ∧
          ∀ φ ψ, φ ∈ torelliGroup o →
            coreCocycle o hQ hb k (φ, ψ) = -Q (k φ) (k ψ) := by
  obtain ⟨b, hb⟩ := hS.exists_isSymplecticBasis o hx₀
  obtain ⟨Q, hQ, -⟩ := id hb
  exact ⟨Q, b, hQ, hb, fun k => ⟨coreCocycle_mem_cocycles₂ hQ hb k, fun φ ψ hφ =>
    coreCocycle_of_homologyAction_eq_one o hQ hb k φ ψ
      ((SymplecticBasisSanity.mem_torelliGroup_iff_homologyAction_eq_one o φ).1 hφ)⟩⟩

/-- Such surfaces exist in every genus. -/
theorem exists_bordered (g : ℕ) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle),
      IsOfType W.carrier g 1 0 ∧ ∃ x₀, x₀ ∈ (𝓡∂ 2).boundary W.carrier := by
  obtain ⟨W, -, hW⟩ := StableMappingClass.exists_isOfType_one_circle g
  obtain ⟨p⟩ : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
  exact ⟨W, hW, _, W.outEnd_mem_boundary p⟩

/-- The matrices of two classes in the basis are symplectic over `ℝ`, so the value never takes the
default `0` of the signature: it is the intersection number plus three times Meyer's formula at
these two matrices. -/
theorem coreCocycle_eq_meyerSignature {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) {g : ℕ}
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁
      (Rep.of ((HomeoMod.homologyAction o).comp (Mod.toHomeoMod o (∅ : Set S)))))
    (φ ψ : Mod o (∅ : Set S)) :
    ∃ A B : Matrix.symplecticGroup (Fin g) ℝ,
      A.1 = (LinearMap.toMatrix b b
        (HomeoMod.homologyAction o (Mod.toHomeoMod o ∅ φ))).map (Int.cast : ℤ → ℝ) ∧
      B.1 = (LinearMap.toMatrix b b
        (HomeoMod.homologyAction o (Mod.toHomeoMod o ∅ ψ))).map (Int.cast : ℤ → ℝ) ∧
      coreCocycle o hQ hb k (φ, ψ) = Q (k φ⁻¹) (k ψ) + 3 * Matrix.meyerSignature A B := by
  have hJ : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
  have hM : ∀ θ : HomeoMod o (∅ : Set S),
      (LinearMap.toMatrix b b (HomeoMod.homologyAction o θ)).map (Int.cast : ℤ → ℝ) ∈
        Matrix.symplecticGroup (Fin g) ℝ := fun θ => by
    have h := congrArg (Int.castRingHom ℝ).mapMatrix
      (SymplecticGroup.mem_iff.1 (HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb θ))
    rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, Matrix.transpose_map, hJ] at h
    exact SymplecticGroup.mem_iff.2 h
  refine ⟨⟨_, hM _⟩, ⟨_, hM _⟩, rfl, rfl, ?_⟩
  rw [coreCocycle, MeyerCocycleSanity.meyerSignature_eq_of_eq o b
    (A := ⟨_, hM (Mod.toHomeoMod o ∅ φ)⟩) (B := ⟨_, hM (Mod.toHomeoMod o ∅ ψ)⟩)
    (Units.ext rfl) (Units.ext rfl)]
  ring

section Signature

open FurtherNotions.PantsBundle

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- The integer `σ` is the signature of a bundle over the pair of pants whose fibre is the closed
surface of genus `g` that arises from `S` by gluing a disc to the boundary circle, and whose
monodromies represent the extensions of `φ` and `ψ` by the identity. -/
def IsBundleSignature (o : Manifold.Orientation (𝓡∂ 2) S) (g : ℕ) (φ ψ : Mod o (∅ : Set S))
    (σ : ℤ) : Prop :=
  ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
    (_ : IsManifold (𝓡 2) ∞ F) (Sg : ClosedOriented F g) (e : S → F)
    (cap : Mod o (∅ : Set S) →* Mod Sg.orientation (∅ : Set F))
    (f h : diffeoGroup Sg.orientation (∅ : Set F)) (E : Type) (_ : TopologicalSpace E)
    (_ : T2Space E) (_ : CompactSpace E) (_ : ChartedSpace (EuclideanHalfSpace 4) E)
    (_ : IsManifold (𝓡∂ 4) ∞ E) (oE : Manifold.Orientation (𝓡∂ 4) E) (p : E → pants),
    StableMappingClass.IsGluingOn o Sg.orientation e 0 1 ∧
    StableMappingClass.IsExtensionHom o Sg.orientation e cap ∧
    cap φ = QuotientGroup.mk f ∧ cap ψ = QuotientGroup.mk h ∧
    IsPantsBundle Sg.orientation oE p (f : F ≃ₜ F) (h : F ≃ₜ F) ∧ Manifold.IsSignature 1 oE σ

/-- **Meyer's signature formula.** On a surface of genus `g` with one boundary circle the value at
`φ` and `ψ` is `k(φ⁻¹) · k(ψ) - 3σ`, where `σ` is the signature of the surface bundles over the pair
of pants with the monodromies `φ` and `ψ`. -/
theorem exists_coreCocycle_eq_sub_signature {g : ℕ} (hS : IsOfType S g 1 0)
    {o : Manifold.Orientation (𝓡∂ 2) S}
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (hb : IsSymplecticBasis o b)
    (k : groupCohomology.cocycles₁ (Rep.of ((HomeoMod.homologyAction o).comp
      (Mod.toHomeoMod o (∅ : Set S))))) (φ ψ : Mod o (∅ : Set S)) :
    (∃ σ, IsBundleSignature o g φ ψ σ) ∧ ∀ σ, IsBundleSignature o g φ ψ σ →
      coreCocycle o hQ hb k (φ, ψ) = Q (k φ⁻¹) (k ψ) - 3 * σ := by
  have := hS.compactSpace
  constructor
  · let Sg := Hyperelliptic.standardClosedOriented g
    obtain ⟨b', hb'⟩ := Sg.isOfType.exists_isSymplecticBasis_of_closed Sg.orientation
    obtain ⟨e, he⟩ := StableMappingClass.exists_isGluingOn_disc o Sg.orientation hS Sg.isOfType
    have := hS.t2Space
    have := hS.nonempty
    have := Sg.isOfType.t2Space
    have := Sg.isOfType.compactSpace
    have := Sg.isOfType.pathConnectedSpace
    obtain ⟨cap, hcap, -⟩ := he.existsUnique_isExtensionHom
    obtain ⟨f, h, E, _, _, _, _, _, oE, p, σ, hf, hh, H, hσ, -⟩ :=
      FurtherNotions.PantsBundle.exists_coreCocycle_eq_sub_signature he hcap hQ hb hb' k φ ψ
    exact ⟨σ, _, _, _, inferInstance, Sg, e, cap, f, h, E, _, inferInstance, inferInstance, _,
      inferInstance, oE, p, he, hcap, hf, hh, H, hσ⟩
  · rintro σ ⟨F, _, _, _, Sg, e, cap, f, h, E, _, _, _, _, _, oE, p, he, hcap, hf, hh, H, hσ⟩
    obtain ⟨b', hb'⟩ := Sg.isOfType.exists_isSymplecticBasis_of_closed Sg.orientation
    have := Sg.isOfType.t2Space
    have := Sg.isOfType.compactSpace
    have := Sg.isOfType.pathConnectedSpace
    exact FurtherNotions.PantsBundle.coreCocycle_eq_sub_signature he hcap hQ hb hb' k hf hh H hσ

end Signature

end Surface.CoreCocycleSanity

end
