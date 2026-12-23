/-
A positive basis that lifts the bracelets, for triangulated marked surfaces.
-/
import Canon.Skein.MullerBracelet.Proofs.IntegralLift
import Canon.Skein.MullerBracelet.Proofs.Triangulated

/-!
# A positive basis that lifts the bracelets of a triangulated surface

For a triangulated marked surface every bracelet at `q = 1` is the value of a quantum bracelet. So
the positivity of the quantum bracelets gives a positive basis of the skein algebra over the
Laurent polynomials in `q` that the specialisation `q = 1` carries bijectively onto the bracelets.

## Main results

* `FurtherProofs.MullerBracelet.exists_isBraceletClass_baseChange_eq`: bracelets are values of
  quantum bracelets.
* `FurtherProofs.MullerBracelet.exists_positive_basis_lifting_bracelets_of_isTriangulation`: the
  positive basis.
-/

noncomputable section

open Set
open scoped Manifold ContDiff LaurentPolynomial

namespace FurtherProofs.MullerBracelet

open Canon.MarkedSurface _root_.Skein _root_.Skein.MullerSkein

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  (o : _root_.Manifold.Orientation (𝓡∂ 2) S) {U : TopologicalSpace.Opens S}
  {F E : Type*} [Fintype F] [Fintype E]

/-- **Bracelets are values of quantum bracelets.** In a triangulated marked surface every bracelet
class over a ring is the value of a bracelet class over any ring that maps to it. -/
theorem exists_isBraceletClass_baseChange_eq (hfin : (U : Set S)ᶜ.Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) (Δ : _root_.Surface.IdealTriangulation U F E)
    (hΔ : IsTriangulation o Δ) {R R' : Type*} [CommRing R] [CommRing R'] {v : Rˣ} {v' : R'ˣ}
    (f : R →+* R') (hv : f (v : R) = (v' : R')) {μ : Set S →₀ ℕ}
    {x : _root_.Skein.MullerSkein o (U : Set S)ᶜ R' (v' ^ 2)}
    (hμ : IsBraceletClass o (U : Set S)ᶜ R' v' μ x) :
    ∃ ν b, IsBraceletClass o (U : Set S)ᶜ R v ν b ∧
      baseChange o (U : Set S)ᶜ f (map_val_sq f hv) b = x := by
  obtain ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, hclock, hside, hface⟩ :=
    exists_model_triangulation o hfin hb Δ
  have hΔ₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside hface).2 hΔ
  obtain ⟨o', ho', hs⟩ := hΔ₀.2.2.2.1
  obtain ⟨T₂, -⟩ := Δ₀.exists_other ho' hs
  have hP : (M.punctured : Set M.carrier)ᶜ = (M.marked : Set M.carrier) := compl_compl _
  rw [hP] at hj hinv
  obtain ⟨ψ, -, hψ⟩ := T₂.exists_bijective_algHom_liftValue hM v
  obtain ⟨ψ', -, hψ'⟩ := T₂.exists_bijective_algHom_liftValue hM v'
  obtain ⟨X, rfl⟩ := (isBraceletClass_comparison hM T₂ (hasLiftExchange hM v') ψ' hψ'
    Φ.toHomeomorph hj hinv hclock hb).1 μ x hμ
  have hne := fun i j => X.not_ambientIsotopic_component hM T₂ (i := i) (j := j)
  have h := (X.isBraceletClass_weightedImage hM (hasLiftExchange hM v) ψ hψ hne).image
    Φ.toHomeomorph hj hinv hclock (by simp) hb
  have h' := (X.isBraceletClass_weightedImage hM (hasLiftExchange hM v') ψ' hψ' hne).image
    Φ.toHomeomorph hj hinv hclock (by simp) hb
  refine ⟨_, _, h, ?_⟩
  have h'' := h.baseChange o _ f hv
  obtain ⟨n, y, hy⟩ := h'.2.2.1
  exact (h''.2.2.2 n y hy).trans (h'.2.2.2 n y hy).symm

/-- **Thurston's conjecture on a positive basis that lifts the bracelets, for triangulated
surfaces**: the skein algebra of a triangulated marked surface over the Laurent polynomials in `q`
has a positive basis that the specialisation `q = 1` carries bijectively onto the bracelets. -/
theorem exists_positive_basis_lifting_bracelets_of_isTriangulation [DecidableEq E]
    (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    (Δ : _root_.Surface.IdealTriangulation U F E) (hΔ : IsTriangulation o Δ) :
    ∃ B : Set (mullerSkeinAlgebra o (U : Set S)ᶜ ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit),
      Algebra.IsLaurentPositiveBasis ℤ (fun b : B =>
        (b : mullerSkeinAlgebra o (U : Set S)ᶜ ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit)) ∧
      BijOn (specialize o (U : Set S)ᶜ (1 : ℤˣ)) B
        {x : mullerSkeinAlgebra o (U : Set S)ᶜ ℤ 1 |
          ∃ μ, IsBraceletClass o (U : Set S)ᶜ ℤ 1 μ x} :=
  exists_lift_of_isLaurentPositiveBasis o _
    (isLaurentPositiveBasis_of_isTriangulation o hfin hb Δ hΔ (IsUnit.unit_spec _))
    fun _ _ hμ => exists_isBraceletClass_baseChange_eq o hfin hb Δ hΔ _ eval₂_variable hμ

end FurtherProofs.MullerBracelet
