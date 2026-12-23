import Canon.Other.Proofs.Lemmas.Skein.Coefficients.GenericParameter
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Image
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Pairings at the generic parameter

A class with coefficients in Laurent polynomials whose bracket pairing with one outer link is not
zero leaves the radical of the pairing at all but finitely many parameters, in particular at the
primitive roots of unity of all large orders. For a surface this gives skeins that act as
non-zero operators at all large levels.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

/-- A non-zero Laurent polynomial vanishes at finitely many units. -/
theorem finite_setOf_eval₂_eq_zero {P : ℂ[T;T⁻¹]} (hP : P ≠ 0) :
    {a : ℂˣ | LaurentPolynomial.eval₂ (RingHom.id ℂ) a P = 0}.Finite := by
  obtain ⟨n, q, hq⟩ := P.exists_T_pow
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact hP ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero.1 hq.symm)
  refine ((Polynomial.finite_setOfPred_isRoot hq0).preimage Units.val_injective.injOn).subset
    fun a ha => ?_
  have : LaurentPolynomial.eval₂ (RingHom.id ℂ) a (Polynomial.toLaurent q) = 0 := by
    rw [hq, map_mul, show LaurentPolynomial.eval₂ (RingHom.id ℂ) a P = 0 from ha, zero_mul]
  rw [LaurentPolynomial.eval₂_toLaurent] at this
  exact this

/-- A finite set of units contains primitive roots of unity of finitely many orders only. -/
theorem exists_forall_isPrimitiveRoot_notMem {s : Set ℂˣ} (hs : s.Finite) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (4 * r) → a ∉ s := by
  obtain ⟨N, hN⟩ := (hs.image fun a : ℂˣ => orderOf (a : ℂ)).bddAbove
  refine ⟨N + 1, fun r hr a ha has => ?_⟩
  have := hN ⟨a, has, rfl⟩
  simp only [← ha.eq_orderOf] at this
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

open Skein.SpaceBracket

section Pairing

variable {f : M → EuclideanSpace ℝ (Fin 3)} (hf : ContMDiff I (𝓡 3) ∞ f) (hinj : Injective f)
  (ho : IsOrientationPreserving o (standardOrientation 3) f)

/-- The bracket in space commutes with changes of coefficients. -/
theorem spaceBracket_coeffMap {R S : Type*} [CommRing R] [CommRing S] {A : Rˣ} {B : Sˣ}
    (g : R →+* S) (h : Units.map (g : R →* S) A = B)
    (y : SkeinModule (standardOrientation 3) R A) :
    spaceBracket B (SkeinModule.coeffMap g h y) = g (spaceBracket A y) := by
  induction y using SkeinModule.induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [map_add, hu, hv]
  | hmk r L =>
    subst h
    simp only [map_smulₛₗ, SkeinModule.coeffMap_mk, spaceBracket_mk, smul_eq_mul,
      linkValue_map, map_mul]
    rfl

/-- A generic class with a non-zero pairing is outside the radical at all but finitely many
parameters. -/
theorem finite_setOf_coeffMap_mem_pairingRadical
    {x : SkeinModule o ℂ[T;T⁻¹] SkeinAlgebra.genericParameter}
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hK : Disjoint K.image (range f))
    (hx : spaceBracket _ (SkeinModule.unionMap _ _ hf hinj ho K hK x) ≠ 0) :
    {a : ℂˣ | SkeinModule.coeffMap (LaurentPolynomial.eval₂ (RingHom.id ℂ) a)
      (SkeinAlgebra.map_eval₂_genericParameter _ a) x ∈
        pairingRadical ℂ a hf hinj ho}.Finite := by
  refine (finite_setOf_eval₂_eq_zero hx).subset fun a ha => ?_
  have h := mem_pairingRadical.1 ha K hK
  rw [← SkeinModule.coeffMap_unionMap] at h
  show LaurentPolynomial.eval₂ (RingHom.id ℂ) a _ = 0
  rw [← spaceBracket_coeffMap _ (SkeinAlgebra.map_eval₂_genericParameter (RingHom.id ℂ) a), h,
    map_zero]

/-- A generic class with a non-zero pairing is outside the radical at the primitive roots of unity
of all large orders divisible by four. -/
theorem exists_forall_coeffMap_notMem_pairingRadical
    {x : SkeinModule o ℂ[T;T⁻¹] SkeinAlgebra.genericParameter}
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hK : Disjoint K.image (range f))
    (hx : spaceBracket _ (SkeinModule.unionMap _ _ hf hinj ho K hK x) ≠ 0) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (4 * r) →
      SkeinModule.coeffMap (LaurentPolynomial.eval₂ (RingHom.id ℂ) a)
        (SkeinAlgebra.map_eval₂_genericParameter _ a) x ∉ pairingRadical ℂ a hf hinj ho :=
  exists_forall_isPrimitiveRoot_notMem
    (finite_setOf_coeffMap_mem_pairingRadical hf hinj ho hK hx)

end Pairing

namespace QuantumRep

variable {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [Fact (Module.finrank ℝ E = 2)] [T2Space F] {oF : ManifoldOrientation I F}

/-- A generic skein of a surface that, moved next to the boundary of handlebodies, has a non-zero
pairing with an outer link is no null skein at the primitive roots of unity of all large orders
divisible by four. -/
theorem exists_forall_specialize_notMem_nullSkeinIdeal {G : ClosedOrientedManifold 2}
    {genera : List ℕ} {c : G.carrier × openUnitInterval → standardHandlebodyUnion genera}
    (hc : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
      (standardHandlebodyOrientation genera) c)
    {e : F → G.carrier} (he : ContMDiff I (𝓡 2) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving oF G.orientation e)
    {x : SkeinAlgebra oF ℂ[T;T⁻¹] SkeinAlgebra.genericParameter}
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : Disjoint K.image
      (range (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))))
    (hx : spaceBracket _ (SkeinModule.unionMap _ _
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera) K hK
      (SkeinModule.map _ _ (hc.contMDiff_upperEmbedding he) (hc.injective_upperEmbedding hei)
        (hc.isOrientationPreserving_upperEmbedding he heo) x)) ≠ 0) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (4 * r) →
      SkeinAlgebra.specialize (RingHom.id ℂ) a x ∉ nullSkeinIdeal oF ℂ a := by
  obtain ⟨r₀, h⟩ := exists_forall_coeffMap_notMem_pairingRadical
    (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera)) Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation genera) hK hx
  refine ⟨r₀, fun r hr a ha hnull => h r hr a ha ?_⟩
  refine Eq.subst (motive := fun z => z ∈ pairingRadical ℂ a _ _ _)
    (SkeinModule.coeffMap_map _ _ _ _ _ x).symm ?_
  exact IsBoundaryCollar.map_mem_pairingRadical_of_operator_eq_zero hc he hei heo
    (Φ := (bhmvRepresentation ℂ a hc).toLinearMap)
    (fun L => isTQFTOperator_bhmvRepresentation ℂ a hc L)
    ((mem_nullSkeinIdeal oF ℂ a).1 hnull G genera c hc e he hei heo)

end QuantumRep

end Canon
