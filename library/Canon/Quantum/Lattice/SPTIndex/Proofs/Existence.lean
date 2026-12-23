/-
Proof that the index of a symmetric split state on a spin chain exists.
-/
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Quantum.Lattice.SPTIndex.Statements

/-!
# The index of a symmetric split state: proof of existence

The half chain of a pure invariant split state generates a factor of type I, on which the
symmetry is a group of automorphisms implemented by projective unitaries with one class.
-/

open groupCohomology

universe u

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {G : Type} [Group G] [Finite G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

omit [Group G] [Finite G] in
/-- The canonical unitaries conjugate a representation of the half chain by the symmetry. -/
private theorem implements_canonical (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {Γ : Set ℤ}
    {β : G → A ≃⋆ₐ[ℂ] A}
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    {φ : hι.regionAlgebra Γ →ₗ[ℂ] ℂ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    (hπ : π.IsGNSTriple φ Ω) {V : G → unitary (H →L[ℂ] H)}
    (hV : ∀ (g : G) (a b : hι.regionAlgebra Γ),
      (b : A) = β g a → (V g : H →L[ℂ] H) (π a Ω) = π b Ω) :
    hι.Implements Γ β π V := by
  intro g a b hab
  obtain ⟨f, hf⟩ := exists_restrictAut (hι.regionAlgebra Γ) (β g) (hβ g)
  rw [show b = f a from Subtype.ext (hab.trans (hf a).symm)]
  exact (hπ.conj_apply (f := f) (fun c => hV g c (f c) (hf c)) a).symm

omit [Group G] [Finite G] in
/-- What an isomorphism of the generated algebra with all bounded operators makes of the
canonical unitaries. -/
private theorem implements_transported (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {Γ : Set ℤ}
    {β : G → A ≃⋆ₐ[ℂ] A} {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)} {V : G → unitary (H →L[ℂ] H)}
    (hV : hι.Implements Γ β π V)
    {e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)}
    {ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hρ : ∀ b, e ⟨π b, π.apply_mem_generatedVonNeumannAlgebra b⟩ = ρ b)
    {v : G → unitary (K →L[ℂ] K)}
    (hv : ∀ g, ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
      (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
        e y = v g * e x * star (v g : K →L[ℂ] K)) :
    hι.Implements Γ β ρ v := by
  intro g a b hab
  rw [← hρ, ← hρ]
  exact hv g _ _ (hV g a b hab)

set_option linter.unusedSectionVars false in
/-- **The index of a pure invariant split state exists.**

Route: the on-site action is the pointwise limit of the inner automorphisms of growing volumes
(`existsUnique_isOnSiteAction`, `IsOnSiteAction.image_regionAlgebra`). The type I factor, which
the source takes from Matsui's Proposition 2.2, is `IsSplit.isTypeI_generatedVonNeumannAlgebra`,
proved differently: the GNS representation of the pure state is irreducible
(`CStarAlgebra.IsPureState.isIrreducibleRep`), quasi-equivalence makes the product state a normal
functional on it (`StarAlgHom.exists_vecSum_eq_inner`), a normal product functional gives a
minimal projection (`VonNeumannAlgebra.IsFactorB.isTypeI_of_product`), and the factor is carried
to the representation of the restricted state (`IsSplit.isQuasiEquivalent_restrict`). That a type I
factor is some `B(K)`, cited from Takesaki, is the definition `VonNeumannAlgebra.IsTypeI`. The
extension of the symmetry to the factor is `StarAlgHom.IsGNSTriple.existsUnique_implementer` with
`StarAlgHom.image_conj_generatedVonNeumannAlgebra`; Wigner's theorem is used as
`StarAlgEquiv.exists_unitary_apply_eq_conj`; the phases come from Schur's lemma
(`StarAlgHom.IsIrreducibleRep.exists_eq_smul_one`) on the irreducible representation of
`StarAlgHom.exists_isIrreducibleRep_of_starAlgEquiv`; the independence of the class is
`eq_of_hasProjectiveClass`, where the source's unitary between two irreducible representations is
replaced by the isomorphism of `StarAlgHom.IsIrreducibleRep.exists_starAlgEquiv`. -/
theorem exists_index_of_isSplit_proved (_hn : 1 ≤ n) (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    (∃! β, hι.IsOnSiteAction U Set.univ β) ∧
    ∀ β, hι.IsOnSiteAction U Set.univ β →
    (∀ g, β g '' (hι.regionAlgebra (Set.Ici 0) : Set A) = hι.regionAlgebra (Set.Ici 0)) ∧
    ∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω → (∀ g a, ω (β g a) = ω a) →
      hι.IsSplit (Set.Ici 0) ω →
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
      π.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Ω →
      π.generatedVonNeumannAlgebra.IsTypeI ∧
      (∀ g, ∃! V : unitary (H →L[ℂ] H), ∀ a b : hι.regionAlgebra (Set.Ici 0),
        (b : A) = β g a → (V : H →L[ℂ] H) (π a Ω) = π b Ω) ∧
      ∀ V : G → unitary (H →L[ℂ] H),
        (∀ (g : G) (a b : hι.regionAlgebra (Set.Ici 0)),
          (b : A) = β g a → (V g : H →L[ℂ] H) (π a Ω) = π b Ω) →
        (∀ g, (fun x => (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H)) ''
          (π.generatedVonNeumannAlgebra : Set (H →L[ℂ] H)) = π.generatedVonNeumannAlgebra) ∧
        ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
          (e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
          (∀ g, ∃ v : unitary (K →L[ℂ] K), ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
            (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
              e y = v * e x * star (v : K →L[ℂ] K)) ∧
          (∀ (g : G) (v v' : unitary (K →L[ℂ] K)),
            (∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
              (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
                e y = v * e x * star (v : K →L[ℂ] K) ∧
                  e y = v' * e x * star (v' : K →L[ℂ] K)) →
            ∃ z : Circle, (v' : K →L[ℂ] K) = (z : ℂ) • (v : K →L[ℂ] K)) ∧
          ∀ v : G → unitary (K →L[ℂ] K),
            (∀ g, ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
              (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
                e y = v g * e x * star (v g : K →L[ℂ] K)) →
            ∃ c : G → G → Circle,
              (∀ g h, (v g : K →L[ℂ] K) * v h = (c g h : ℂ) • (v (g * h) : K →L[ℂ] K)) ∧
              ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k)) ∧
    ∃! κ : H2 (Rep.trivial ℤ G (Additive Circle)),
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H),
        π.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Ω →
      ∀ (V : G → unitary (H →L[ℂ] H)),
        (∀ (g : G) (a b : hι.regionAlgebra (Set.Ici 0)),
          (b : A) = β g a → (V g : H →L[ℂ] H) (π a Ω) = π b Ω) →
      ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (e : π.generatedVonNeumannAlgebra.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))
        (v : G → unitary (K →L[ℂ] K)),
        (∀ g, ∀ x y : π.generatedVonNeumannAlgebra.toStarSubalgebra,
          (y : H →L[ℂ] H) = (V g : H →L[ℂ] H) * x * star (V g : H →L[ℂ] H) →
            e y = v g * e x * star (v g : K →L[ℂ] K)) →
        Representation.HasProjectiveClass v κ := by
  refine ⟨hι.existsUnique_isOnSiteAction U Set.univ, fun β hβU => ?_⟩
  set Γ : Set ℤ := Set.Ici 0
  have hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ := fun g =>
    hβU.image_regionAlgebra g Γ
  have hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra Γ, β g (β h a) = β (g * h) a := fun g h a _ =>
    hβU.apply_apply g h a
  refine ⟨hβ, fun ω hω hinv hs => ?_⟩
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  choose f hf using fun g => exists_restrictAut (hι.regionAlgebra Γ) (β g) (hβ g)
  have hfω : ∀ g a, hι.restrictRegion Γ ω (f g a) = hι.restrictRegion Γ ω a := fun g a => by
    show ω (f g a : A) = ω (a : A)
    rw [hf, hinv]
  have hne : ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {π : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H},
      π.IsGNSTriple (hι.restrictRegion Γ ω) Ω → Nontrivial H := fun {H} _ _ _ {π Ω} hπ =>
    ⟨⟨Ω, 0, hπ.ne_zero (by exact hω.1.apply_one)⟩⟩
  refine ⟨fun H _ _ _ π Ω hπ => ⟨IsSplit.isTypeI_generatedVonNeumannAlgebra hs hω hπ,
    fun g => ?_, fun V hV => ⟨fun g => ?_, fun K _ _ _ e => ⟨fun g => ?_, fun g v v' h => ?_,
      fun v hv => ?_⟩⟩⟩, ?_⟩
  · obtain ⟨V, hV, huniq⟩ := hπ.existsUnique_implementer (f g) (hfω g)
    refine ⟨V, fun a b hab => ?_, fun V' hV' => huniq V' fun a => hV' a (f g a) (hf g a)⟩
    rw [show b = f g a from Subtype.ext (hab.trans (hf g a).symm)]
    exact hV a
  · exact StarAlgHom.image_conj_generatedVonNeumannAlgebra (f := f g)
      fun a => (implements_canonical hι hβ hπ hV g a (f g a) (hf g a)).symm
  · exact StarAlgHom.exists_unitary_of_starAlgEquiv (f := f g)
      (fun a => (implements_canonical hι hβ hπ hV g a (f g a) (hf g a)).symm) e
  · exact StarAlgHom.exists_circle_smul_of_starAlgEquiv (f := f g)
      (fun a => (implements_canonical hι hβ hπ hV g a (f g a) (hf g a)).symm) e h
  · have := hne hπ
    obtain ⟨ρ, hρ, hρi, -⟩ := StarAlgHom.exists_isIrreducibleRep_of_starAlgEquiv e
    have := hρi.1
    exact Representation.exists_cocycle v (Implements.exists_circle_smul_mul hβ hgrp hρi
      (implements_transported hι (implements_canonical hι hβ hπ hV) hρ hv))
  -- one representation with a choice of every datum
  obtain ⟨L, _, _, _, π₀, Ω₀, h₀⟩ := IsSplit.exists_isGNSTriple_of_isState hω.1
  obtain ⟨H₁, _, _, _, π₁, Ω₁, hπ₁⟩ := StarAlgHom.exists_isGNSTriple_of_vector
    (π₀.comp (hι.regionAlgebra Γ).subtype) Ω₀ (hι.restrictRegion Γ ω)
    fun b => h₀.inner_apply (b : A)
  have := hne hπ₁
  choose V₁ hV₁ using fun g => (hπ₁.existsUnique_implementer (f g) (hfω g)).exists
  have hV₁' : ∀ (g : G) (a b : hι.regionAlgebra Γ),
      (b : A) = β g a → (V₁ g : H₁ →L[ℂ] H₁) (π₁ a Ω₁) = π₁ b Ω₁ := fun g a b hab => by
    rw [show b = f g a from Subtype.ext (hab.trans (hf g a).symm)]
    exact hV₁ g a
  obtain ⟨-, K₁, _, _, _, ⟨e₁⟩⟩ := IsSplit.isTypeI_generatedVonNeumannAlgebra hs hω hπ₁
  choose v₁ hv₁ using fun g => StarAlgHom.exists_unitary_of_starAlgEquiv (f := f g)
    (hπ₁.conj_apply (hV₁ g)) e₁
  obtain ⟨ρ₁, hρ₁, hρ₁i, hρ₁e⟩ := StarAlgHom.exists_isIrreducibleRep_of_starAlgEquiv e₁
  have := hρ₁i.1
  have hw₁ : hι.Implements Γ β ρ₁ v₁ :=
    implements_transported hι (implements_canonical hι hβ hπ₁ hV₁') hρ₁ hv₁
  obtain ⟨κ, hκ⟩ := Representation.HasProjectiveClass.exists_class v₁
    (Implements.exists_circle_smul_mul hβ hgrp hρ₁i hw₁)
  refine ⟨κ, fun H _ _ _ π Ω hπ V hV K _ _ _ e v hv => ?_, fun κ' hκ' => ?_⟩
  · have := hne hπ
    obtain ⟨ρ, hρ, hρi, hρe⟩ := StarAlgHom.exists_isIrreducibleRep_of_starAlgEquiv e
    have := hρi.1
    have hw := implements_transported hι (implements_canonical hι hβ hπ hV) hρ hv
    obtain ⟨κ', hκ'⟩ := Representation.HasProjectiveClass.exists_class v
      (Implements.exists_circle_smul_mul hβ hgrp hρi hw)
    rwa [eq_of_hasProjectiveClass hβ hπ₁ hρ₁i hρ₁e hw₁ hκ hπ hρi hρe hw hκ']
  · exact (hκ' H₁ π₁ Ω₁ hπ₁ V₁ hV₁' K₁ e₁ v₁ hv₁).eq_of_smul hκ fun g => ⟨1, by simp⟩

end Quantum.Lattice.IsQuasiLocalAlgebra
