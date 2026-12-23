import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.ReesAlgebra

noncomputable section

open CategoryTheory Limits Polynomial DirectSum

universe u v

namespace Ideal

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The associated graded ring `gr_I(R) = ⊕ₙ Iⁿ/Iⁿ⁺¹` of an ideal `I` of a commutative ring,
realised as the quotient `R[It]/I·R[It]` of the Rees algebra `R[It] = ⊕ₙ Iⁿtⁿ ⊆ R[t]` by the
extension of `I`. The degree-`n` part of `I·R[It]` is `Iⁿ⁺¹tⁿ`, so the degree-`n` part of the
quotient is `Iⁿ/Iⁿ⁺¹` and the class of `a tⁱ` times the class of `b tʲ` is the class of `ab tⁱ⁺ʲ`.
The grading is `Ideal.AssociatedGradedRing.gradedPiece I`, with its `GradedAlgebra` instance.
The associated graded ring `gr(A)` of a local ring `A` is
`(IsLocalRing.maximalIdeal A).AssociatedGradedRing`. No Noetherian hypothesis is needed for the
construction; `I = ⊤` gives the zero ring and `I = ⊥` gives `R` (in degree `0`).
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 18.
See more: Sharifi, Abstract Algebra, Example 8.6.6.
See more: milicic-d-modules-lectures, p. 6, prose, unnumbered.
Catalogue: nt-con-associated-graded-ring. -/
abbrev AssociatedGradedRing (I : Ideal R) : Type u :=
  reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))

namespace AssociatedGradedRing

/-- The class `[a tⁿ] ∈ gr_I(R)` of `a ∈ Iⁿ` in degree `n`, as an `R`-linear map `Iⁿ → gr_I(R)`.
Its kernel is `Iⁿ⁺¹`, so it induces `Iⁿ/Iⁿ⁺¹ ≅ gradedPiece I n`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 18.
See more: Sharifi, Abstract Algebra, Example 8.6.6.
See more: milicic-d-modules-lectures, p. 6, prose, unnumbered.
Catalogue: nt-con-associated-graded-ring. -/
def mk (I : Ideal R) (n : ℕ) : ↥(I ^ n) →ₗ[R] I.AssociatedGradedRing :=
  (Ideal.Quotient.mkₐ R _).toLinearMap ∘ₗ LinearMap.codRestrict (reesAlgebra I).toSubmodule
    (monomial n ∘ₗ (I ^ n).subtype) fun a => reesAlgebra.monomial_mem.2 a.2

/-- The degree-`n` piece `Iⁿ/Iⁿ⁺¹` of `gr_I(R)`: the image of `Iⁿtⁿ`, i.e. the range of `mk I n`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 18.
See more: Sharifi, Abstract Algebra, Example 8.6.6.
See more: milicic-d-modules-lectures, p. 6, prose, unnumbered.
Catalogue: nt-con-associated-graded-ring. -/
def gradedPiece (I : Ideal R) (n : ℕ) : Submodule R I.AssociatedGradedRing :=
  LinearMap.range (mk I n)

/-- The pieces `Iⁿ/Iⁿ⁺¹` multiply as a graded monoid: `1 = [1 t⁰]` and
`[a tⁱ] · [b tʲ] = [ab tⁱ⁺ʲ]`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 18.
See more: Sharifi, Abstract Algebra, Example 8.6.6.
See more: milicic-d-modules-lectures, p. 6, prose, unnumbered.
Catalogue: nt-con-associated-graded-ring. -/
instance (I : Ideal R) : SetLike.GradedMonoid (gradedPiece I) where
  one_mem := ⟨⟨1, by rw [pow_zero, one_eq_top]; trivial⟩, by
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ 1
    exact congrArg _ (Subtype.ext (monomial_zero_left.trans C_1))⟩
  mul_mem := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨⟨a * b, pow_add I i j ▸ mul_mem_mul a.2 b.2⟩, ?_⟩
    simp only [mk, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, ← map_mul]
    exact congrArg _ (Subtype.ext (monomial_mul_monomial i j (a : R) b).symm)

/-- The decomposition `gr_I(R) → ⊕ₙ Iⁿ/Iⁿ⁺¹` of the class of `p = Σ aₙtⁿ ∈ R[It]` into its
homogeneous components `[aₙtⁿ]`; it is well defined because the coefficients of `I·R[It]` in
degree `n` lie in `Iⁿ⁺¹`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 18.
See more: Sharifi, Abstract Algebra, Example 8.6.6.
See more: milicic-d-modules-lectures, p. 6, prose, unnumbered.
Catalogue: nt-con-associated-graded-ring. -/
def decompose (I : Ideal R) : I.AssociatedGradedRing →+ ⨁ n, gradedPiece I n :=
  let J := I.map (algebraMap R (reesAlgebra I))
  have hB : ∀ {p : reesAlgebra I}, p ∈ J → ∀ n, (p : R[X]).coeff n ∈ I ^ (n + 1) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := hx
      intro n
      show (C r : R[X]).coeff n ∈ _
      rcases n with _ | n
      · rw [coeff_C_zero, zero_add, pow_one]; exact hr
      · rw [coeff_C_succ]; exact zero_mem _
    | zero => intro n; rw [ZeroMemClass.coe_zero, coeff_zero]; exact zero_mem _
    | add x y _ _ hx hy => intro n; rw [AddMemClass.coe_add, coeff_add]; exact add_mem (hx n) (hy n)
    | smul a x _ hx =>
      intro n
      rw [smul_eq_mul, Subalgebra.coe_mul, coeff_mul]
      refine Ideal.sum_mem _ fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      have h := mul_mem_mul ((mem_reesAlgebra_iff I _).1 a.2 ij.1) (hx ij.2)
      rwa [← pow_add, ← add_assoc, hij] at h
  have hA : ∀ n (a : ↥(I ^ n)), (a : R) ∈ I ^ (n + 1) → mk I n a = 0 := by
    intro n a ha
    obtain ⟨a, ha'⟩ := a
    suffices a ∈ I ^ n ∧ ∀ h : monomial n a ∈ reesAlgebra I,
        (⟨monomial n a, h⟩ : reesAlgebra I) ∈ J from
      Ideal.Quotient.eq_zero_iff_mem.2 (this.2 _)
    replace ha : a ∈ I ^ n * I := by rw [← pow_succ]; exact ha
    clear ha'
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      refine ⟨mul_mem_right _ _ hx, fun _ => ?_⟩
      have hx' : monomial n x ∈ reesAlgebra I := reesAlgebra.monomial_mem.2 hx
      convert mul_mem_right (⟨monomial n x, hx'⟩ : reesAlgebra I) J
        (mem_map_of_mem (algebraMap R (reesAlgebra I)) hy) using 1
      exact Subtype.ext (by
        show monomial n (x * y) = _
        rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, algebraMap_eq, C_mul_monomial,
          mul_comm y x])
    | add x _ y _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, fun _ => ?_⟩
      convert add_mem (hx.2 (reesAlgebra.monomial_mem.2 hx.1))
        (hy.2 (reesAlgebra.monomial_mem.2 hy.1)) using 1
      exact Subtype.ext (by rw [AddMemClass.coe_add, ← map_add])
  let c : ∀ n, reesAlgebra I →ₗ[R] gradedPiece I n := fun n => (mk I n).rangeRestrict ∘ₗ
    LinearMap.codRestrict (I ^ n) (lcoeff R n ∘ₗ (reesAlgebra I).val.toLinearMap)
      fun p => (mem_reesAlgebra_iff I _).1 p.2 n
  let φ : reesAlgebra I →ₗ[R] ⨁ n, gradedPiece I n :=
    { toFun := fun p => ⟨fun n => c n p, Trunc.mk ⟨(p : R[X]).support.val, fun n => by
        by_cases h : n ∈ (p : R[X]).support
        · exact Or.inl h
        · refine Or.inr (Subtype.ext ?_)
          rw [mem_support_iff, not_not] at h
          exact (congrArg (mk I n) (Subtype.ext h : (⟨_, _⟩ : ↥(I ^ n)) = 0)).trans
            (map_zero _)⟩⟩
      map_add' := fun p q => DFinsupp.ext fun n => map_add (c n) p q
      map_smul' := fun r p => DFinsupp.ext fun n => map_smul (c n) r p }
  QuotientAddGroup.lift J.toAddSubgroup φ.toAddMonoidHom fun p hp =>
    DFinsupp.ext fun n => Subtype.ext (hA n _ (hB hp n))

/-- `gr_I(R)` decomposes as the direct sum of its graded pieces `Iⁿ/Iⁿ⁺¹`, with inverse
`decompose I`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 18.
See more: Sharifi, Abstract Algebra, Example 8.6.6.
See more: milicic-d-modules-lectures, p. 6, prose, unnumbered.
Catalogue: nt-con-associated-graded-ring. -/
instance (I : Ideal R) : DirectSum.Decomposition (gradedPiece I) :=
  have hF : ∀ n (a : ↥(I ^ n)), decompose I (Ideal.Quotient.mk _
      ⟨monomial n (a : R), reesAlgebra.monomial_mem.2 a.2⟩) =
      DirectSum.of (fun n => gradedPiece I n) n ⟨mk I n a, LinearMap.mem_range_self _ a⟩ := by
    intro n a
    refine DFinsupp.ext fun m => ?_
    by_cases h : m = n
    · subst h
      rw [DirectSum.of_eq_same]
      exact Subtype.ext (congrArg (mk I m) (Subtype.ext (coeff_monomial_same _ _)))
    · have hz := DirectSum.of_eq_of_ne (β := fun n => gradedPiece I n) n m
        ⟨mk I n a, LinearMap.mem_range_self _ a⟩ h
      refine Eq.trans (Subtype.ext ((congrArg (mk I m) (Subtype.ext ?_ :
        (⟨(monomial n (a : R)).coeff m, (mem_reesAlgebra_iff I _).1
          (reesAlgebra.monomial_mem.2 a.2) m⟩ : ↥(I ^ m)) = 0)).trans (map_zero _))) hz.symm
      show (monomial n (a : R)).coeff m = 0
      rw [coeff_monomial, if_neg (Ne.symm h)]
  { decompose' := decompose I
    left_inv := fun x => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp : p = ∑ n ∈ (p : R[X]).support, (⟨monomial n ((p : R[X]).coeff n),
          reesAlgebra.monomial_mem.2 ((mem_reesAlgebra_iff I _).1 p.2 n)⟩ : reesAlgebra I) :=
        Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact as_sum_support _)
      rw [hp, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hF n ⟨_, (mem_reesAlgebra_iff I _).1 p.2 n⟩, DirectSum.coeAddMonoidHom_of]
      rfl
    right_inv := fun x => by
      induction x using DirectSum.induction_on with
      | zero => rw [(DirectSum.coeAddMonoidHom _).map_zero, (decompose I).map_zero]
      | of n x =>
        obtain ⟨_, a, rfl⟩ := x
        rw [DirectSum.coeAddMonoidHom_of]
        exact hF n a
      | add x y hx hy =>
        rw [(DirectSum.coeAddMonoidHom _).map_add, (decompose I).map_add, hx, hy] }

/-- The `ℕ`-grading `gr_I(R) = ⊕ₙ Iⁿ/Iⁿ⁺¹` as a graded `R`-algebra.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 18.
See more: Sharifi, Abstract Algebra, Example 8.6.6.
See more: milicic-d-modules-lectures, p. 6, prose, unnumbered.
Catalogue: nt-con-associated-graded-ring. -/
instance (I : Ideal R) : GradedAlgebra (gradedPiece I) :=
  { (inferInstance : DirectSum.Decomposition (gradedPiece I)) with }

end AssociatedGradedRing

/-- The map `gr_I(R) → gr_J(S)` induced by a ring map `f : R → S` with `f(I) ⊆ J`: the class of
`a tⁿ` goes to the class of `f(a) tⁿ`, i.e. `mk I n a ↦ mk J n ⟨f a, _⟩`. It is a map of graded
rings: it sends `gradedPiece I n` into `gradedPiece J n`. `R` and `S` may lie in different
universes. For a local homomorphism `f` of local rings the hypothesis for the maximal ideals is
obtained from one of the equivalent characterisations of local homomorphisms (the `.out 0 3`
entry of that list for `f`), and this is the induced map `gr(A) → gr(B)` of graded rings.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 18.
See more: Sharifi, Abstract Algebra, Example 8.6.6.
See more: milicic-d-modules-lectures, p. 6, prose, unnumbered.
Catalogue: nt-con-associated-graded-ring. -/
def AssociatedGradedRing.map {I : Ideal R} {J : Ideal S} (f : R →+* S) (h : I ≤ J.comap f) :
    I.AssociatedGradedRing →+* J.AssociatedGradedRing :=
  quotientMap _ ((mapRingHom f).restrict (reesAlgebra I) (reesAlgebra J) fun p hp =>
      (mem_reesAlgebra_iff J _).2 fun i => by
        rw [coe_mapRingHom, coeff_map]
        have hi := mem_map_of_mem f ((mem_reesAlgebra_iff I p).1 hp i)
        rw [Ideal.map_pow] at hi
        exact Ideal.pow_right_mono (map_le_iff_le_comap.2 h) i hi)
    (map_le_iff_le_comap.2 fun r hr => by
      rw [mem_comap, mem_comap]
      convert mem_map_of_mem (algebraMap S (reesAlgebra J)) (mem_comap.1 (h hr)) using 1
      exact Subtype.ext (by
        simp only [RingHom.coe_restrict_apply, SubalgebraClass.coe_algebraMap, algebraMap_eq,
          coe_mapRingHom, map_C]))

end Ideal

namespace AlgebraicGeometry

/-- The formal completion `Ĝ` of a scheme `G` over `X = Spec R` along the closed subscheme
`V(I) ⊆ X`, as the ind-system of its infinitesimal neighbourhoods: level `n` is the closed
subscheme `G ×_X Spec (R/Iⁿ⁺¹)` of `G` (an object of `Over G`), and the transition maps are the
closed immersions induced by `R/Iⁿ⁺² → R/Iⁿ⁺¹`. Hartshorne's formal scheme (II.9) is the colimit
of this system in locally ringed spaces. The source's `Ĝ` is the case `R` a discrete valuation
ring, `I` its maximal ideal (the closed point `x`), `G` a group scheme over `X`; the group
structure of `Ĝ` is that of each level, which is functorial in `G`. `I = ⊤` gives the empty
system, `I = ⊥` the constant system `G`.
See more: milne-adt, p.324 (pdf p.332), prose, before Theorem C.15.
Catalogue: nt-not-formal-completion-along-a-closed-subscheme. -/
def formalCompletion {R : Type u} [CommRing R] (I : Ideal R)
    (G : Over (Spec (CommRingCat.of R))) : ℕ ⥤ Over G.left :=
  Functor.ofSequence (X := fun n => (Over.pullback G.hom).obj
      (Over.mk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))))))
    fun n => (Over.pullback G.hom).map (Over.homMk
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega)))))
      (by
        simp only [Over.mk_hom]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]))

end AlgebraicGeometry

namespace AnimatedAlgebra

variable (A : Type u) [CommRing A]

/-- The weak equivalences of simplicial commutative `A`-algebras: the maps `f : X → Y` whose
underlying map of simplicial abelian groups induces isomorphisms on all homotopy groups, i.e. is
a quasi-isomorphism of Moore (alternating face map) complexes. Simplicial groups are Kan
complexes and `πₙ(X, 0) = Hₙ` of the Moore complex, so these are exactly the maps inducing
isomorphisms on all homotopy groups of the underlying simplicial groups.
See more: fargues-scholze-geometrization, §I.13, unnumbered.
Catalogue: nt-def-animated-ring-animated-algebra. -/
def weakEquivalence : MorphismProperty (SimplicialObject (CommAlgCat.{u} A)) := fun _ _ f =>
  QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{u}).map
    (((SimplicialObject.whiskering _ _).obj (forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙
      forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).map f))

/-- The homotopy category `h(Ani_A)` of animated `A`-algebras: simplicial commutative
`A`-algebras with the weak equivalences inverted 1-categorically (Mathlib's localization). It is
not the `∞`-category of the source: its morphisms are `π₀` of the mapping spaces and its colimits
are not `∞`-colimits. The `∞`-category is the Dwyer–Kan localization of the same relative
category `(SimplicialObject (CommAlgCat A), AnimatedAlgebra.weakEquivalence A)`, which Mathlib
cannot form. A discrete `A`-algebra `B` is the constant simplicial algebra on `B`.
See more: fargues-scholze-geometrization, §I.13, unnumbered.
Catalogue: nt-def-animated-ring-animated-algebra. -/
abbrev HomotopyCategory (A : Type u) [CommRing A] : Type _ :=
  (weakEquivalence A).Localization

end AnimatedAlgebra

namespace Fin

/-- The repeated-entry tuple `(x₁^{a₁}, …, x_r^{a_r}) = (x₁, …, x₁, …, x_r, …, x_r)` of length
`a₁ + ⋯ + a_r`, with `xᵢ` repeated `aᵢ` times, in order. The source takes the `aᵢ` positive; a
zero `aᵢ` here omits `xᵢ`.
See more: clay-harmonic-analysis-trace-formula, §2.4, unnumbered.
Catalogue: nt-not-repeated-entry-tuple-abbreviation. -/
def repeatEach {α : Type*} {r : ℕ} (a : Fin r → ℕ) (x : Fin r → α) : Fin (∑ i, a i) → α :=
  fun j => x (finSigmaFinEquiv.symm j).1

end Fin
