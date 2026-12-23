import Canon.Other.Proofs.Lemmas.Algebra.CyclotomicLift
import Canon.Other.Proofs.Lemmas.Skein.Center.Superset
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CoefficientDescent
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadedKauffman
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.ThreadingHom
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Parameters

/-!
# Chebyshev–Frobenius homomorphisms over every field

At a root of unity `a` in a field of any characteristic, the skein algebra at `a` receives a
Chebyshev–Frobenius homomorphism from the one at `ε = a ^ (N²)`, `N` the order of `a⁴`, central when
the order of `a` is not divisible by four: the complex one descends to a ring of cyclotomic
integers and extends from there.
-/

noncomputable section

open scoped Manifold ContDiff
open Module

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

/-- The parameter of the source of a Chebyshev–Frobenius homomorphism at a root of unity is a
fourth root of unity. -/
theorem pow_sq_orderOf_pow_four_pow_four {G : Type*} [Monoid G] (a : G) :
    (a ^ (orderOf (a ^ 4) ^ 2)) ^ 4 = 1 := by
  rw [← pow_mul, show orderOf (a ^ 4) ^ 2 * 4 = 4 * orderOf (a ^ 4) * orderOf (a ^ 4) by ring,
    pow_mul, pow_mul a, pow_orderOf_eq_one, one_pow]

/-- Given bases of links over every ring, a Chebyshev–Frobenius homomorphism exists at every root
of unity in every field, with central values when the order is not divisible by four. -/
theorem exists_isChebyshevThreading_of_basis (hE : finrank ℝ E = 2) {ι : Type*}
    (L : ι → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (hbasis : ∀ (R : Type) [CommRing R] (A : Rˣ),
      ∃ b : Module.Basis ι R (SkeinAlgebra o R A), ∀ i, b i = SkeinAlgebra.mk o R A (L i))
    {k : Type*} [Field k] {a : kˣ} (ha : IsOfFinOrder a) :
    ∃ Ch : SkeinAlgebra o k (a ^ (orderOf (a ^ 4) ^ 2)) →ₐ[k] SkeinAlgebra o k a,
      IsChebyshevThreading (orderOf (a ^ 4)) Ch ∧
        (¬4 ∣ orderOf a → ∀ x, Ch x ∈ Subalgebra.center k (SkeinAlgebra o k a)) := by
  obtain ⟨R, _, φ, ψ, r, hφ, hψr, hord⟩ := exists_cyclotomic_lift ha
  set ζ : ℂˣ := Units.map (φ : R →* ℂ) r with hζdef
  have hζ : IsOfFinOrder ζ := orderOf_pos_iff.1 (hord ▸ ha.orderOf_pos)
  have hN : orderOf (a ^ 4) = orderOf (ζ ^ 4) := by
    rw [ha.orderOf_pow, hζ.orderOf_pow, hord]
  have hpos : 0 < orderOf (ζ ^ 4) := (hζ.pow).orderOf_pos
  obtain ⟨Ch, hCh, -⟩ := SkeinAlgebra.exists_chebyshevFrobenius_isThreading (o := o) hpos
    isPrimitiveRoot_pow_four_orderOf
    (SkeinModule.threaded_kauffmanTriple hpos isPrimitiveRoot_pow_four_orderOf)
  obtain ⟨b, hb⟩ := hbasis R r
  obtain ⟨b', hb'⟩ := hbasis ℂ ζ
  obtain ⟨Ch₀, hCh₀, hc₀⟩ := hCh.exists_descent (f := φ) (ε := r ^ (orderOf (ζ ^ 4) ^ 2))
    (map_pow (Units.map (φ : R →* ℂ)) r _) hζdef.symm hE
    (SkeinAlgebra.coeffMap_injective_of_basis hφ hζdef.symm b b' hb hb')
  rw [hN]
  obtain ⟨Ch₁, hCh₁, hc₁⟩ := hCh₀.exists_extension (f := ψ)
    ((map_pow (Units.map (ψ : R →* k)) r _).trans (by rw [hψr])) hψr
  exact ⟨Ch₁, hCh₁, fun h4 => hc₁ (hc₀ fun x =>
    hCh.adjoin_range_union_le_center hE hζ (hord ▸ h4) (Algebra.subset_adjoin (.inl ⟨x, rfl⟩)))⟩

end Canon

end
