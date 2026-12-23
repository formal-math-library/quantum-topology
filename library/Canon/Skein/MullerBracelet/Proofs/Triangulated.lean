/-
The quantum bracelets of a triangulated marked surface are a positive basis.
-/
import Canon.Algebra.PositiveBasis
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Reduction
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Skein.MullerBracelet.Proofs.Independence
import Canon.Skein.MullerBracelet.Proofs.Positivity.BraceletPositivity
import Canon.Skein.MullerBracelet.Proofs.Spanning

/-!
# The quantum bracelets of a triangulated surface are a positive basis

The skein algebra of a triangulated marked surface is isomorphic to the algebra of links of a
model, by an isomorphism that carries the quantum bracelets of the laminations to the bracelet
classes. In the algebra of links the bracelets are a positive basis; so the bracelet classes are a
positive basis of the skein algebra.

The positivity is due to Mandel and Qin, *Bracelets bases are theta bases* (arXiv 2301.11101).

## Main results

* `FurtherProofs.MullerBracelet.exists_model_bracelets`: the isomorphism.
* `FurtherProofs.MullerBracelet.isLaurentPositiveBasis_of_isTriangulation`: the positive basis.
-/

noncomputable section

open Set
open scoped Manifold ContDiff LaurentPolynomial

namespace FurtherProofs.MullerBracelet

open Canon.MarkedSurface _root_.Skein _root_.Skein.MullerSkein

section Positive

variable {A B : Type*} [Ring A] [Ring B] [Algebra ℤ[T;T⁻¹] A] [Algebra ℤ[T;T⁻¹] B]

/-- An isomorphism of algebras carries bases to bases. -/
theorem basis_image {X : Set A} (φ : A →ₐ[ℤ[T;T⁻¹]] B) (hφ : Function.Bijective φ)
    (hli : LinearIndepOn ℤ[T;T⁻¹] id X) (hsp : Submodule.span ℤ[T;T⁻¹] X = ⊤) :
    LinearIndepOn ℤ[T;T⁻¹] id (φ '' X) ∧ Submodule.span ℤ[T;T⁻¹] (φ '' X) = ⊤ := by
  constructor
  · exact hli.id_imageₛ (f := φ.toLinearMap) hφ.1.injOn
  · rw [← AlgHom.coe_toLinearMap, ← Submodule.map_span, hsp, Submodule.map_top,
      LinearMap.range_eq_top.2 hφ.2]

/-- An isomorphism of algebras carries positive bases to positive bases. -/
theorem isLaurentPositiveBasis_image {X : Set A} (φ : A →ₐ[ℤ[T;T⁻¹]] B)
    (hφ : Function.Bijective φ) (hli : LinearIndepOn ℤ[T;T⁻¹] id X)
    (hsp : Submodule.span ℤ[T;T⁻¹] X = ⊤)
    (hmul : ∀ x y : X, ∃ m : X →₀ ℤ[T;T⁻¹], (∀ z, m z ∈ LaurentPolynomial.nonneg ℤ) ∧
      (x * y : A) = m.sum fun z c => c • z.1) :
    Algebra.IsLaurentPositiveBasis ℤ (fun y : φ '' X => (y : B)) := by
  classical
  obtain ⟨hli', hsp'⟩ := basis_image φ hφ hli hsp
  let e : X → φ '' X := fun x => ⟨φ x, x, x.2, rfl⟩
  have he : Function.Injective e := fun x y h => Subtype.ext (hφ.1 (Subtype.ext_iff.1 h))
  refine ⟨hli', by rwa [Subtype.range_coe], ?_⟩
  rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩
  obtain ⟨m, hm, hxy⟩ := hmul ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨m.mapDomain e, fun z => ?_, ?_⟩
  · obtain ⟨_, z, hz, rfl⟩ := z
    have : m.mapDomain e (e ⟨z, hz⟩) = m ⟨z, hz⟩ := Finsupp.mapDomain_apply he m _
    exact this ▸ hm _
  · refine Eq.trans ?_ (Finsupp.sum_mapDomain_index
      (h := fun (z : φ '' X) (c : ℤ[T;T⁻¹]) => c • (z : B)) (fun z => zero_smul _ (z : B))
      fun z a b => add_smul a b (z : B)).symm
    show φ x * φ y = _
    rw [← map_mul, hxy, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun z _ => map_smul φ _ _

end Positive

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  (o : _root_.Manifold.Orientation (𝓡∂ 2) S) {U : TopologicalSpace.Opens S}

/-- **The model.** The skein algebra of a triangulated marked surface is isomorphic to the algebra
of links of a triangulated model, and the isomorphism carries the quantum bracelets of laminations
to the bracelet classes. -/
theorem exists_model_bracelets (hfin : (U : Set S)ᶜ.Finite) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : _root_.Surface.IdealTriangulation U F E) (hΔ : IsTriangulation o Δ)
    (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ (M : Canon.MarkedSurface) (_ : Canon.IdealTriangulation M)
      (ψ : MullerAlgebra M R v →ₐ[R] _root_.Skein.MullerSkein o (U : Set S)ᶜ R (v ^ 2)),
      M.BoundaryMarked ∧ Function.Bijective ψ ∧
        {x | ∃ μ, IsBraceletClass o (U : Set S)ᶜ R v μ x} =
          ψ '' range fun X : IntegerLamination M => X.quantumBracelet R v := by
  obtain ⟨M, Φ, Δ₀, ho, himg, hM, hj, hinv, hclock, hside, hface⟩ :=
    exists_model_triangulation o hfin hb Δ
  have hΔ₀ := (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside hface).2 hΔ
  obtain ⟨o', ho', hs⟩ := hΔ₀.2.2.2.1
  obtain ⟨T₂, -⟩ := Δ₀.exists_other ho' hs
  obtain ⟨ψ, hψ, hψL⟩ := T₂.exists_bijective_algHom_liftValue hM v
  have hP : (M.punctured : Set M.carrier)ᶜ = (M.marked : Set M.carrier) := compl_compl _
  rw [hP] at hj hinv
  have hbij : Function.Bijective (map hj R (v ^ 2)) :=
    ⟨Function.LeftInverse.injective (map_leftInverse hj hinv Φ.symm_apply_apply _),
      Function.RightInverse.surjective (map_leftInverse hinv hj Φ.apply_symm_apply _)⟩
  obtain ⟨hclass, hbracelet⟩ := isBraceletClass_comparison hM T₂ (hasLiftExchange hM v)
    ψ hψL Φ.toHomeomorph hj hinv hclock hb
  refine ⟨M, T₂, (map hj R (v ^ 2)).comp ψ, hM, hbij.comp hψ, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨μ, hμ⟩
    obtain ⟨X, rfl⟩ := hclass μ x hμ
    exact ⟨_, ⟨X, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
    exact hbracelet X

variable {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]

/-- **Thurston's positivity conjecture for triangulated surfaces**: the quantum bracelets of a
triangulated marked surface are a positive basis of its skein algebra over the Laurent polynomials
in `v = q ^ (1 / 2)`. -/
theorem isLaurentPositiveBasis_of_isTriangulation (hfin : (U : Set S)ᶜ.Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) (Δ : _root_.Surface.IdealTriangulation U F E)
    (hΔ : IsTriangulation o Δ) {v : ℤ[T;T⁻¹]ˣ} (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    Algebra.IsLaurentPositiveBasis ℤ
      (fun b : {x | ∃ μ, IsBraceletClass o (U : Set S)ᶜ ℤ[T;T⁻¹] v μ x} =>
        (b : _root_.Skein.MullerSkein o (U : Set S)ᶜ ℤ[T;T⁻¹] (v ^ 2))) := by
  obtain rfl : v = halfVariable := Units.ext hv
  obtain ⟨M, T₂, ψ, hM, hψ, hset⟩ := exists_model_bracelets o hfin hb Δ hΔ ℤ[T;T⁻¹] halfVariable
  rw [hset]
  exact isLaurentPositiveBasis_image ψ hψ (linearIndepOn_quantumBracelet hM T₂)
    (span_quantumBracelet hM) fun x y =>
      FurtherProofs.exists_nonneg_quantumBracelet_mul hM T₂ rfl x y
        (by rw [span_quantumBracelet hM]; exact Submodule.mem_top)

end FurtherProofs.MullerBracelet
