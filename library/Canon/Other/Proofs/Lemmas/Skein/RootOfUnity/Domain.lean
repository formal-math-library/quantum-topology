import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Degree
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.FieldExistence
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Commutative
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.FiniteFieldReduction
import Canon.Other.Proofs.Lemmas.Skein.BandModel.SkeinStep
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.DiagramData
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Domain
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.KauffmanValue
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.SignEquiv
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.ReducedDomain
import Canon.Other.Proofs.Lemmas.Skein.Unicity.PlaneModels
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Skein algebras of surfaces have no zero divisors

At `±1` the skein algebra of a connected surface of finite type over an algebraically closed field
is commutative and reduced by its leading terms, so a domain by the trace map, and a
Chebyshev–Frobenius homomorphism passes this to every root of unity, through the quarter twist
when it starts at a square root of `-1`. A zero product over an integral domain survives over such
a field, so the skein algebra is a domain over every integral domain and at every parameter.

## Main results

* `Canon.Skein.BandModel.isDomain_of_isOfFinOrder`
* `Canon.IsFiniteTypeSurface.isDomain_skeinAlgebra`
-/

noncomputable section

open Module
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein.BandModel

open ChordCalculus StandardFaces

universe u

section Plane

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]

variable [ConnectedSpace X]

/-- The skein algebra of a connected plane model at a root of unity of an algebraically closed
field is a domain. -/
theorem isDomain_of_isOfFinOrder {o : ManifoldOrientation (𝓡 2) X}
    (hX : IsFiniteTypeSurface (𝓡 2) X)
    {k : Type u} [Field k] [IsAlgClosed k] {a : kˣ} (ha : IsOfFinOrder a) :
    IsDomain (SkeinAlgebra o k a) := by
  classical
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨hE⟩
  -- a parameter at which a trivial circle does not vanish
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
    (Polynomial.X * (Polynomial.X ^ 4 + 1) : Polynomial k).roots.toFinset
  have hp : (Polynomial.X * (Polynomial.X ^ 4 + 1) : Polynomial k) ≠ 0 :=
    mul_ne_zero Polynomial.X_ne_zero (Polynomial.monic_X_pow_add (by simp)).ne_zero
  simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, mul_eq_zero, not_or] at hx
  set a₀ : kˣ := Units.mk0 x hx.1
  have ha₀ : (a₀ : k) ^ 2 + (↑a₀⁻¹ : k) ^ 2 ≠ 0 := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    intro h
    field_simp at h
    exact hx.2 ((div_eq_zero_iff.1 h).resolve_right (pow_ne_zero _ hx.1))
  obtain ⟨G, hG, S, D, d, hd, hdA, -, -, -, hloops⟩ := exists_diagramData (o := o) hX k ha₀
    fun A G hG => hG.exists_rules k A hE
  -- the classical parameters
  have hclass : ∀ ε : kˣ, ε = 1 ∨ ε = -1 → IsDomain (SkeinAlgebra o k ε) := by
    intro ε hε
    have := (D (-1)).isReduced
    have := hX.isDomain_skeinAlgebra_neg_one_of_isReduced o (k := k)
    rcases hε with rfl | rfl
    · obtain ⟨e⟩ := SkeinAlgebra.nonempty_algEquiv_neg hE o k 1
      exact e.toMulEquiv.isDomain _
    · infer_instance
  -- threading
  have hbasis : ∀ (R : Type) [CommRing R] (A : Rˣ),
      ∃ b : Basis (Multicurve (𝓡 2) X) R (SkeinAlgebra o R A),
        ∀ q, b q = SkeinAlgebra.mk o R A (Quot.out q).flatLift := by
    intro R _ A
    obtain ⟨b, hb⟩ := exists_basis_flatLift_of_isFiniteTypeSurface o hX R A
    exact ⟨b, fun q => by rw [← hb]; exact congrArg b (Quot.out_eq q).symm⟩
  obtain ⟨Ch, hCh, -⟩ := exists_isChebyshevThreading_of_basis hE
    (fun q : Multicurve (𝓡 2) X => (Quot.out q).flatLift) hbasis ha
  set ε := a ^ (orderOf (a ^ 4) ^ 2) with hε
  have : NeZero (orderOf (a ^ 4)) := ⟨ha.pow.orderOf_pos.ne'⟩
  rcases eq_or_ne (ε ^ 2) 1 with h2 | h2
  · have hε1 : ε = 1 ∨ ε = -1 := by
      rcases sq_eq_one_iff.1 (show (ε : k) ^ 2 = 1 by rw [← Units.val_pow_eq_pow_val, h2]; rfl)
        with h | h
      exacts [Or.inl (Units.ext h), Or.inr (Units.ext h)]
    have := hclass ε hε1
    exact hCh.isDomain_of_loops (SkeinAlgebra.mul_comm_of_eq_one_or_neg_one hE hε1) (D ε) (D a)
      (hloops ε a)
  · have hi2 : (ε : k) ^ 2 = -1 := by
      refine ((sq_eq_one_iff (a := (ε : k) ^ 2)).1 ?_).resolve_left fun h =>
        h2 (Units.ext (by rw [Units.val_pow_eq_pow_val, h]; rfl))
      rw [← pow_mul, ← Units.val_pow_eq_pow_val, hε, pow_sq_orderOf_pow_four_pow_four a,
        Units.val_one]
    have hne : (-1 : k) ≠ 1 := fun h => h2 (Units.ext (by
      rw [Units.val_pow_eq_pow_val, hi2, h]; rfl))
    have := hclass (-1) (Or.inr rfl)
    obtain ⟨b, hb⟩ := exists_basis_flatLift_of_isFiniteTypeSurface o hX k (-1)
    have hone := eq_zero_of_smul_one_eq_zero o hX ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
    refine hG.isDomain_of_quarterTwist hne (A := -1) (B := ε) (ζ := a) (i := -(ε : k))
      (by rw [neg_mul_neg, ← sq, hi2]) (by simp)
      (SkeinAlgebra.mul_comm_of_eq_one_or_neg_one hE (Or.inr rfl)) b hb hone
      (hG.isKauffmanValue k (-1) hE) (hG.isKauffmanValue k ε hE) hCh (D (-1)) (D ε) (D a) d hd
      (hdA _) (hdA _) (hdA _) (hloops ε a)

/-- The skein algebra of a connected plane model over any integral domain is a domain. -/
theorem isDomain_skeinAlgebra_plane {o : ManifoldOrientation (𝓡 2) X}
    (hX : IsFiniteTypeSurface (𝓡 2) X) (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    IsDomain (SkeinAlgebra o R A) := by
  have hbasis : ∀ (S : Type _) [CommRing S] (B : Sˣ),
      ∃ b : Basis (Multicurve (𝓡 2) X) S (SkeinAlgebra o S B),
        ∀ q, b q = SkeinAlgebra.mk o S B (Quot.out q).flatLift := by
    intro S _ B
    obtain ⟨b, hb⟩ := exists_basis_flatLift_of_isFiniteTypeSurface o hX S B
    exact ⟨b, fun q => by rw [← hb]; exact congrArg b (Quot.out_eq q).symm⟩
  have := SkeinAlgebra.noZeroDivisors_of_rootOfUnity
    (fun q : Multicurve (𝓡 2) X => (Quot.out q).flatLift) hbasis
    (fun k _ _ B hB => by
      have := isDomain_of_isOfFinOrder (o := o) hX hB
      infer_instance) R A
  obtain ⟨b, -⟩ := hbasis R A
  have : Nontrivial (SkeinAlgebra o R A) :=
    ⟨⟨_, _, b.ne_zero (Multicurve.mk (SimpleDiagram.empty (𝓡 2) X))⟩⟩
  exact NoZeroDivisors.to_isDomain _

end Plane

end Canon.Skein.BandModel

namespace Canon

/-- **Skein algebras of surfaces are domains.** The skein algebra of a surface of finite type over
any integral domain, at any parameter, is a domain. -/
theorem IsFiniteTypeSurface.isDomain_skeinAlgebra
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
    (o : ManifoldOrientation I F) (hF : IsFiniteTypeSurface I F)
    (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) : IsDomain (SkeinAlgebra o R A) :=
  isDomain_of_plane (fun _ _ _ _ _ _ _ _ hX =>
    Skein.BandModel.isDomain_skeinAlgebra_plane hX R A) o hF

end Canon

end
