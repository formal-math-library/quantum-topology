/-
Tests for the reduced skein algebra attached to a marked surface.
-/
import Canon.Skein.ReducedSkein.OfMarkedSurface
import Canon.Skein.ReducedSkein.Sanity
import Canon.Skein.MarkedSkein.Sanity
import Canon.Lemmas.Skein.MarkedStackingUnique
import Canon.Lemmas.Skein.HalfPlaneEmptyLink
import Canon.Lemmas.Skein.Augmentation

/-!
# Tests for the reduced skein algebra of a marked surface, from the marked surface

* The reduced skein algebra of a marked surface is the reduced skein algebra of
  `Skein.ReducedSkeinAlgebra` at the orientation of the marked surface, and the quotient map is
  its quotient map.
* The quotient: the quotient map is surjective, its kernel is the submodule spanned by the
  classes of the links with an arc parallel to the boundary, and a homomorphism of algebras out
  of the skein algebra which kills these classes factors in exactly one way through the reduced
  skein algebra.  The unit is the class of the empty link, the product of two classes is the
  class of the stack, and the classes of the links span.
* The order of the factors: the product of the classes of `L₁` and `L₂` is the class of every
  link made of a copy of `L₁` at the negative heights and a copy of `L₂` at the positive
  heights, and the product is the only bilinear map with these values.
* The skein algebra of the surface is a subalgebra: the map which sends the class of a framed
  link of the thickened surface to the image of its class as a link of the marked surface is an
  injective homomorphism to the opposite algebra.  The reduced skein algebra is the zero ring
  exactly when the empty link is zero in the skein module of the thickened surface; it is not
  when the ground ring has a nontrivial algebra in which `A ^ 3 = -1`, as for Laurent
  polynomials at `A = T`, nor when `A ^ 4 = -1`.
* Without marked points the quotient map is a bijection, and the reduced skein algebra is the
  opposite of the skein algebra of the surface.
* The closed half-plane with the two marked points `(0, -1)` and `(0, 1)` is a marked surface.
  Over every ring and at every unit `A` the ground ring embeds in its reduced skein algebra, so
  this algebra is not the zero ring unless the ground ring is.  The class of a trivial framed
  knot is `-(A² + A⁻²)`, the class of the kink is `A³ (A² + A⁻²)`; over the rational numbers
  at `A = 2` this is `34` and not the value `17 / 32` that `A⁻¹` would give.  The class of the
  semicircular band between the two marked points is zero; over the field with seven elements,
  when `A + A⁻¹ = 1`, it is not zero in the skein algebra, and the quotient map is not
  injective.
* In the half-plane with the four marked points `(0, ±1)` and `(0, ±2)`, the class of the
  semicircular band between `(0, -2)` and `(0, 2)` is zero, although the arc of the boundary
  under it contains two marked points.
* The half-plane slit along a segment of its boundary line, with one marked point on each of
  the two rays of its boundary, is a marked surface.  When `A + A⁻¹ = 1` the class of the arc
  which joins the two marked points around the slit is not zero in its reduced skein algebra.
-/

namespace Skein.MarkedSurface

open scoped Manifold ContDiff
open Set HalfPlaneBand

section General

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
  (S : MarkedSurface F B) (R : Type*) [CommRing R] (A : Rˣ)

/-- The reduced skein algebra of a marked surface is the reduced skein algebra of the surface
with its marked points, formed with the orientation of the marked surface. -/
theorem reducedSkeinAlgebra_eq :
    S.reducedSkeinAlgebra R A = ReducedSkeinAlgebra S.orientation B R A :=
  rfl

/-- The quotient map of a marked surface is the quotient map onto the reduced skein algebra of
the surface with its marked points. -/
theorem toReducedSkeinAlgebra_apply (x : MarkedSkeinModule S.orientation B R A) :
    S.toReducedSkeinAlgebra R A x = ReducedSkeinAlgebra.proj S.orientation B R A x :=
  rfl

/-- The quotient map from the skein algebra of a marked surface onto its reduced skein algebra
is surjective. -/
theorem toReducedSkeinAlgebra_surjective : Function.Surjective (S.toReducedSkeinAlgebra R A) :=
  ReducedSkeinSanity.proj_surjective S.orientation B R A

/-- An element of the skein algebra of a marked surface goes to zero in the reduced skein
algebra exactly when it is a combination of classes of links with an arc parallel to the
boundary. -/
theorem toReducedSkeinAlgebra_eq_zero_iff (x : MarkedSkeinModule S.orientation B R A) :
    S.toReducedSkeinAlgebra R A x = 0 ↔ x ∈ boundaryParallelSubmodule S.orientation B R A :=
  ReducedSkeinSanity.proj_eq_zero_iff S.orientation B R A x

/-- The kernel of the quotient map is the submodule `S'(F, B)`. -/
theorem ker_toReducedSkeinAlgebra :
    LinearMap.ker (S.toReducedSkeinAlgebra R A).toLinearMap =
      boundaryParallelSubmodule S.orientation B R A :=
  Submodule.ext fun x => toReducedSkeinAlgebra_eq_zero_iff S R A x

/-- The class of a link with an arc parallel to the boundary is zero in the reduced skein
algebra of a marked surface. -/
theorem toReducedSkeinAlgebra_mk_eq_zero {L : MarkedLink (𝓡∂ 2) B}
    (h : L.HasBoundaryParallelArc) :
    S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L) = 0 :=
  ReducedSkeinSanity.proj_mk_eq_zero S.orientation B R A h

/-- The unit of the reduced skein algebra of a marked surface is the class of the empty link. -/
theorem one_eq_toReducedSkeinAlgebra_mk :
    (1 : S.reducedSkeinAlgebra R A) =
      S.toReducedSkeinAlgebra R A
        (MarkedSkeinModule.mk S.orientation R A (MarkedLink.empty (𝓡∂ 2) B)) :=
  rfl

/-- In the reduced skein algebra of a marked surface the product of the classes of two links is
the class of the second stacked on top of the first. -/
theorem toReducedSkeinAlgebra_mk_mul (L₁ L₂ : MarkedLink (𝓡∂ 2) B) :
    S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L₁) *
        S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L₂) =
      S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A (L₁.stack L₂)) :=
  ReducedSkeinSanity.proj_mk_mul_proj_mk S.orientation B R A L₁ L₂

/-- The classes of the links span the reduced skein algebra of a marked surface. -/
theorem span_range_toReducedSkeinAlgebra_mk :
    Submodule.span R (Set.range fun L : MarkedLink (𝓡∂ 2) B =>
      S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L)) = ⊤ :=
  ReducedSkeinSanity.span_range_proj_mk S.orientation B R A

/-- **The order of the factors.**  In a product the second factor lies on top of the first: if
the points of the link `L` are those of `L₁` moved to the negative heights by
`(x, t) ↦ (x, -exp (-t))` together with those of `L₂` moved to the positive heights by
`(x, t) ↦ (x, exp t)`, then the product of the classes of `L₁` and `L₂`, in this order, is the
class of `L`. -/
theorem toReducedSkeinAlgebra_mk_mul_of_union (L₁ L₂ L : MarkedLink (𝓡∂ 2) B)
    (hL : L.1 = (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' L₁.1 ∪
      (fun p : F × ℝ => (p.1, Real.exp p.2)) '' L₂.1) :
    S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L₁) *
        S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L₂) =
      S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L) := by
  have e : L₁.stack L₂ = L :=
    Subtype.ext ((MarkedSkeinModule.stack_coe_eq_union B L₁ L₂).trans hL.symm)
  rw [toReducedSkeinAlgebra_mk_mul, e]

/-- The multiplication of the reduced skein algebra of a marked surface is the only bilinear
map whose value at the classes of two links `L₁` and `L₂` is the class of every link made of a
copy of `L₁` at the negative heights and a copy of `L₂` at the positive heights. -/
theorem existsUnique_bilinear_of_union :
    ∃! μ : S.reducedSkeinAlgebra R A →ₗ[R] S.reducedSkeinAlgebra R A →ₗ[R]
        S.reducedSkeinAlgebra R A,
      ∀ L₁ L₂ L : MarkedLink (𝓡∂ 2) B,
        L.1 = (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' L₁.1 ∪
          (fun p : F × ℝ => (p.1, Real.exp p.2)) '' L₂.1 →
        μ (S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L₁))
            (S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L₂)) =
          S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L) := by
  refine ⟨LinearMap.mul R (S.reducedSkeinAlgebra R A),
    fun L₁ L₂ L hL => toReducedSkeinAlgebra_mk_mul_of_union S R A L₁ L₂ L hL, fun ν hν => ?_⟩
  refine LinearMap.ext_on (span_range_toReducedSkeinAlgebra_mk S R A) ?_
  rintro _ ⟨L₁, rfl⟩
  refine LinearMap.ext_on (span_range_toReducedSkeinAlgebra_mk S R A) ?_
  rintro _ ⟨L₂, rfl⟩
  exact (hν L₁ L₂ _ (MarkedSkeinModule.stack_coe_eq_union B L₁ L₂)).trans
    (toReducedSkeinAlgebra_mk_mul S R A L₁ L₂).symm

/-- **The skein algebra of the surface is a subalgebra of the reduced skein algebra.**  There is
an injective homomorphism of algebras from the skein algebra of the surface to the opposite of
the reduced skein algebra of the marked surface which sends the class of every framed link of
the thickened surface to the image of its class as a link of the marked surface.  The opposite
appears because in the skein algebra of the surface the first factor of a product lies on top,
in the reduced skein algebra the second. -/
theorem exists_injective_algHom_skeinAlgebra :
    ∃ f : SkeinAlgebra S.orientation R A →ₐ[R] (S.reducedSkeinAlgebra R A)ᵐᵒᵖ,
      Function.Injective f ∧
        ∀ (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink (𝓡∂ 2) B),
          (K : Set (F × ℝ)) = L.1 →
            f (SkeinModule.mk (thickenedOrientation S.orientation) R A K) =
              MulOpposite.op (S.toReducedSkeinAlgebra R A
                (MarkedSkeinModule.mk S.orientation R A L)) := by
  obtain ⟨f, hf⟩ := ReducedSkeinSanity.exists_algHom_skeinAlgebra S.orientation B R A
  exact ⟨f, ReducedSkeinSanity.injective_algHom_skeinAlgebra S.orientation B R A hf, hf⟩

/-- The reduced skein algebra of a marked surface is the zero ring exactly when the class of the
empty link is zero in the skein module of the thickened surface. -/
theorem nontrivial_reducedSkeinAlgebra_iff :
    Nontrivial (S.reducedSkeinAlgebra R A) ↔
      SkeinModule.mk (thickenedOrientation S.orientation) R A
        (∅ : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) ≠ 0 := by
  obtain ⟨f, hf, -⟩ := exists_injective_algHom_skeinAlgebra S R A
  have h1 : (1 : SkeinAlgebra S.orientation R A) =
      SkeinModule.mk (thickenedOrientation S.orientation) R A ∅ :=
    SkeinAlgebra.one_def S.orientation R A
  constructor
  · intro hnt h0
    have h2 : (1 : (S.reducedSkeinAlgebra R A)ᵐᵒᵖ) = 0 := by
      rw [← map_one f, h1, h0, map_zero]
    exact one_ne_zero (MulOpposite.op_injective h2)
  · intro h0
    refine ⟨⟨1, 0, fun h => h0 (h1.symm.trans (hf ?_))⟩⟩
    rw [map_one, map_zero, ← MulOpposite.op_one, h, MulOpposite.op_zero]

/-- The reduced skein algebra of a marked surface is not the zero ring as soon as the ground
ring has a nontrivial algebra in which the image of `A` has cube `-1`. -/
theorem nontrivial_reducedSkeinAlgebra_of_algebra (R' : Type*) [CommRing R'] [Algebra R R']
    [Nontrivial R'] (hA : (algebraMap R R' (A : R)) ^ 3 = -1) :
    Nontrivial (S.reducedSkeinAlgebra R A) :=
  (nontrivial_reducedSkeinAlgebra_iff S R A).2
    (SkeinModule.mk_empty_ne_zero_of_algebra (thickenedOrientation S.orientation) R A R' hA)

/-- Over Laurent polynomials with coefficients in a nontrivial ring, at `A = T`, the reduced
skein algebra of a marked surface is not the zero ring. -/
theorem nontrivial_reducedSkeinAlgebra_laurent (k : Type*) [CommRing k] [Nontrivial k]
    (A : (LaurentPolynomial k)ˣ) (hA : (A : LaurentPolynomial k) = LaurentPolynomial.T 1) :
    Nontrivial (S.reducedSkeinAlgebra (LaurentPolynomial k) A) :=
  (nontrivial_reducedSkeinAlgebra_iff S (LaurentPolynomial k) A).2
    (SkeinModule.mk_empty_ne_zero_laurent (thickenedOrientation S.orientation) k A hA)

/-- The universal property of the reduced skein algebra of a marked surface: a homomorphism of
algebras out of the skein algebra which sends the class of every link with an arc parallel to
the boundary to zero factors through the quotient map, in exactly one way. -/
theorem existsUnique_algHom_comp_toReducedSkeinAlgebra {T : Type*} [Ring T] [Algebra R T]
    (f : MarkedSkeinModule S.orientation B R A →ₐ[R] T)
    (hf : ∀ L : MarkedLink (𝓡∂ 2) B, L.HasBoundaryParallelArc →
      f (MarkedSkeinModule.mk S.orientation R A L) = 0) :
    ∃! g : S.reducedSkeinAlgebra R A →ₐ[R] T, g.comp (S.toReducedSkeinAlgebra R A) = f := by
  have hker : ∀ x, S.toReducedSkeinAlgebra R A x = 0 → f x = 0 := by
    intro x hx
    have hx' := (toReducedSkeinAlgebra_eq_zero_iff S R A x).1 hx
    have hle : boundaryParallelSubmodule S.orientation B R A ≤ LinearMap.ker f.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro y ⟨L, hL, rfl⟩
      exact hf L hL
    exact hle hx'
  have hsurj := toReducedSkeinAlgebra_surjective S R A
  have hwd : ∀ x y, S.toReducedSkeinAlgebra R A x = S.toReducedSkeinAlgebra R A y →
      f x = f y := by
    intro x y hxy
    have h0 := hker (x - y) (by rw [map_sub, hxy, sub_self])
    rw [map_sub] at h0
    exact sub_eq_zero.1 h0
  choose s hs using hsurj
  have hfs : ∀ x, f (s (S.toReducedSkeinAlgebra R A x)) = f x := fun x =>
    hwd _ _ (hs _)
  have key : ∀ (u : S.reducedSkeinAlgebra R A) (x : MarkedSkeinModule S.orientation B R A),
      S.toReducedSkeinAlgebra R A x = u → f (s u) = f x := fun u x hx => by
    rw [← hx, hfs]
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun u => f (s u)
      map_add' := fun u v => by
        rw [key (u + v) (s u + s v) (by rw [map_add, hs, hs]), map_add]
      map_smul' := fun r u => by
        rw [key (r • u) (r • s u) (by rw [map_smul, hs]), map_smul, RingHom.id_apply] }
    (by
      show f (s 1) = 1
      rw [key 1 1 (map_one _), map_one])
    (fun u v => by
      show f (s (u * v)) = f (s u) * f (s v)
      rw [key (u * v) (s u * s v) (by rw [map_mul, hs, hs]), map_mul]), ?_, ?_⟩
  · exact AlgHom.ext fun x => hfs x
  · intro g hg
    refine AlgHom.ext fun u => ?_
    show g u = f (s u)
    rw [← hg, AlgHom.comp_apply, hs]

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the reduced skein algebra of a marked
surface is not the zero ring. -/
theorem nontrivial_reducedSkeinAlgebra [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    Nontrivial (S.reducedSkeinAlgebra R A) :=
  ReducedSkeinSanity.nontrivial_of_pow_four S.orientation B R A hA

/-- Without marked points the quotient map from the skein algebra of a marked surface to its
reduced skein algebra is a bijection. -/
theorem toReducedSkeinAlgebra_bijective_of_empty (S : MarkedSurface F ∅) :
    Function.Bijective (S.toReducedSkeinAlgebra R A) :=
  ReducedSkeinSanity.proj_bijective_of_empty S.orientation R A

/-- Without marked points the reduced skein algebra of a marked surface is the opposite of the
skein algebra of the surface: there is an isomorphism of algebras which sends the class of every
link to the class of the framed link of the thickened surface with the same points. -/
theorem exists_algEquiv_skeinAlgebra (S : MarkedSurface F ∅) :
    ∃ e : S.reducedSkeinAlgebra R A ≃ₐ[R] (SkeinAlgebra S.orientation R A)ᵐᵒᵖ,
      ∀ (L : MarkedLink (𝓡∂ 2) (∅ : Set F))
        (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)), (K : Set (F × ℝ)) = L.1 →
          e (S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A L)) =
            MulOpposite.op (SkeinModule.mk (thickenedOrientation S.orientation) R A K) :=
  ReducedSkeinSanity.exists_algEquiv_skeinAlgebra S.orientation R A

end General

section HalfPlane

/-- The closed half-plane is a Hausdorff space. -/
theorem t2Space_halfPlane : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The closed half-plane has a countable basis of open sets. -/
theorem secondCountableTopology_halfPlane : SecondCountableTopology (EuclideanHalfSpace 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

attribute [local instance] t2Space_halfPlane secondCountableTopology_halfPlane

/-- The two marked points `(0, -1)` and `(0, 1)` lie on the boundary line of the half-plane. -/
theorem markedPair_subset_boundary :
    markedPair ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  intro b hb
  simp only [markedPair, mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with rfl | rfl <;> exact pt_mem_boundary_iff.2 le_rfl

/-- **Example.**  The closed half-plane with the two marked points `(0, -1)` and `(0, 1)` is a
marked surface, with the standard orientation. -/
theorem exists_halfPlane :
    ∃ S : MarkedSurface (EuclideanHalfSpace 2) markedPair, S.orientation = halfPlaneOrientation :=
  ⟨⟨halfPlaneOrientation, (Set.finite_singleton _).insert _, markedPair_subset_boundary⟩, rfl⟩

/-- **Value.**  The class of the semicircular band between the two marked points of the
half-plane, at height `0`, is zero in the reduced skein algebra, over every ring and at every
unit: the band is parallel to the boundary. -/
theorem toReducedSkeinAlgebra_mk_arcBand (S : MarkedSurface (EuclideanHalfSpace 2) markedPair)
    (R : Type*) [CommRing R] (A : Rˣ)
    (h : IsMarkedLink (𝓡∂ 2) markedPair ((arcBand 1 fun _ => 0) '' bandRect)) :
    S.toReducedSkeinAlgebra R A
      (MarkedSkeinModule.mk S.orientation R A (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedPair)) = 0 := by
  refine toReducedSkeinAlgebra_mk_eq_zero S R A ?_
  have h' := ReducedSkeinSanity.hasBoundaryParallelArc_arcLink 0
  rw [ReducedSkeinSanity.arcLink_eq] at h'
  exact h'

/-- Over the field with seven elements, when `A + A⁻¹ = 1` (as for `A = 3`), the class of the
semicircular band is not zero in the skein algebra of the half-plane with two marked points, so
the quotient map onto the reduced skein algebra is not injective: the reduced skein algebra is
a proper quotient. -/
theorem not_injective_toReducedSkeinAlgebra_zmod_seven
    (S : MarkedSurface (EuclideanHalfSpace 2) markedPair) (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) :
    ¬ Function.Injective (S.toReducedSkeinAlgebra (ZMod 7) A) := by
  have : Fact (1 < 7) := ⟨by norm_num⟩
  intro hinj
  have h0 := toReducedSkeinAlgebra_mk_arcBand S (ZMod 7) A (isMarkedLink_arcBand_markedPair 0)
  rw [← map_zero (S.toReducedSkeinAlgebra (ZMod 7) A)] at h0
  exact MarkedSkeinModule.mk_ne_zero S.orientation (ZMod 7) hA _ (hinj h0)

/-- Over the field with seventeen elements, when `A ^ 4 = -1` (as for `A = 2`), the reduced
skein algebra of the half-plane with two marked points is not the zero ring. -/
theorem nontrivial_reducedSkeinAlgebra_zmod_seventeen
    (S : MarkedSurface (EuclideanHalfSpace 2) markedPair) (A : (ZMod 17)ˣ)
    (hA : (A : ZMod 17) ^ 4 = -1) :
    Nontrivial (S.reducedSkeinAlgebra (ZMod 17) A) :=
  have : Fact (1 < 17) := ⟨by norm_num⟩
  nontrivial_reducedSkeinAlgebra S (ZMod 17) A hA

/-- **The ground ring embeds.**  For the closed half-plane with its standard orientation,
whatever the marked points, the structure map from the ground ring to the reduced skein algebra
is injective, over every ring and at every unit `A`: the Kauffman bracket of the closed links,
read in `ℝ³`, is a functional which vanishes on the links with ends. -/
theorem algebraMap_injective_halfPlane {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) (hS : S.orientation = halfPlaneOrientation)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Injective (algebraMap R (S.reducedSkeinAlgebra R A)) := by
  obtain ⟨o, hfin, hbd⟩ := S
  change o = halfPlaneOrientation at hS
  subst hS
  obtain ⟨f, hf, -⟩ := exists_injective_algHom_skeinAlgebra
    (⟨halfPlaneOrientation, hfin, hbd⟩ : MarkedSurface (EuclideanHalfSpace 2) B) R A
  intro r s h
  have h1 : f (algebraMap R _ r) = f (algebraMap R _ s) := by
    rw [AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply,
      MulOpposite.algebraMap_apply, h]
  have h2 := hf h1
  rw [SkeinAlgebra.algebraMap_apply, SkeinAlgebra.algebraMap_apply] at h2
  exact smul_mk_empty_injective R A h2

/-- For the closed half-plane with its standard orientation, whatever the marked points, the
reduced skein algebra over a nontrivial ring is not the zero ring, at every unit `A`. -/
theorem nontrivial_reducedSkeinAlgebra_halfPlane {B : Set (EuclideanHalfSpace 2)}
    (S : MarkedSurface (EuclideanHalfSpace 2) B) (hS : S.orientation = halfPlaneOrientation)
    (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    Nontrivial (S.reducedSkeinAlgebra R A) :=
  (algebraMap_injective_halfPlane S hS R A).nontrivial

/-- **Value.**  In the reduced skein algebra of the half-plane with two marked points the class
of the trivial framed knot `Skein.MarkedSkeinSanity.loopLink` is the scalar `-(A² + A⁻²)`. -/
theorem toReducedSkeinAlgebra_mk_loopLink (S : MarkedSurface (EuclideanHalfSpace 2) markedPair)
    (hS : S.orientation = halfPlaneOrientation) (R : Type*) [CommRing R] (A : Rˣ) :
    S.toReducedSkeinAlgebra R A
        (MarkedSkeinModule.mk S.orientation R A MarkedSkeinSanity.loopLink) =
      algebraMap R (S.reducedSkeinAlgebra R A)
        (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) := by
  obtain ⟨o, hfin, hbd⟩ := S
  change o = halfPlaneOrientation at hS
  subst hS
  have h := congrArg (MarkedSurface.toReducedSkeinAlgebra
    (⟨halfPlaneOrientation, hfin, hbd⟩ : MarkedSurface (EuclideanHalfSpace 2) markedPair) R A)
    (MarkedSkeinSanity.mk_loopLink R A)
  rw [map_smul, map_one] at h
  exact h.trans (Algebra.algebraMap_eq_smul_one _).symm

/-- **Value: the framing relation.**  In the reduced skein algebra of the half-plane with two
marked points the class of the kink `Skein.MarkedSkeinSanity.kinkLink`, a trivial knot with one
more twist of the framing, is the scalar `A³ (A² + A⁻²)`, which is `-A³` times the class of
the trivial framed knot. -/
theorem toReducedSkeinAlgebra_mk_kinkLink (S : MarkedSurface (EuclideanHalfSpace 2) markedPair)
    (hS : S.orientation = halfPlaneOrientation) (R : Type*) [CommRing R] (A : Rˣ) :
    S.toReducedSkeinAlgebra R A
        (MarkedSkeinModule.mk S.orientation R A MarkedSkeinSanity.kinkLink) =
      algebraMap R (S.reducedSkeinAlgebra R A)
        ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) := by
  obtain ⟨o, hfin, hbd⟩ := S
  change o = halfPlaneOrientation at hS
  subst hS
  have h := congrArg (MarkedSurface.toReducedSkeinAlgebra
    (⟨halfPlaneOrientation, hfin, hbd⟩ : MarkedSurface (EuclideanHalfSpace 2) markedPair) R A)
    (MarkedSkeinSanity.mk_kinkLink R A).1
  rw [map_smul, map_one] at h
  exact h.trans (Algebra.algebraMap_eq_smul_one _).symm

/-- **Which of `A` and `A⁻¹`.**  Over the rational numbers at `A = 2`, in the reduced skein
algebra of the half-plane with two marked points the class of the kink is `34`, that is
`A³ (A² + A⁻²)`, and not `17 / 32`, the value `A⁻³ (A² + A⁻²)` that it would have with `A` and
`A⁻¹` exchanged. -/
theorem toReducedSkeinAlgebra_mk_kinkLink_rat
    (S : MarkedSurface (EuclideanHalfSpace 2) markedPair)
    (hS : S.orientation = halfPlaneOrientation) :
    S.toReducedSkeinAlgebra ℚ (Units.mk0 2 two_ne_zero)
          (MarkedSkeinModule.mk S.orientation ℚ (Units.mk0 2 two_ne_zero)
            MarkedSkeinSanity.kinkLink) =
        algebraMap ℚ (S.reducedSkeinAlgebra ℚ (Units.mk0 2 two_ne_zero)) 34 ∧
      S.toReducedSkeinAlgebra ℚ (Units.mk0 2 two_ne_zero)
          (MarkedSkeinModule.mk S.orientation ℚ (Units.mk0 2 two_ne_zero)
            MarkedSkeinSanity.kinkLink) ≠
        algebraMap ℚ (S.reducedSkeinAlgebra ℚ (Units.mk0 2 two_ne_zero)) (17 / 32) := by
  have h := toReducedSkeinAlgebra_mk_kinkLink S hS ℚ (Units.mk0 2 two_ne_zero)
  have hv : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ^ 3 *
      (((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) * ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) +
        (((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) : ℚ) *
          (((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) : ℚ)) = 34 := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num
  rw [hv] at h
  refine ⟨h, fun h' => ?_⟩
  have h2 := algebraMap_injective_halfPlane S hS ℚ (Units.mk0 2 two_ne_zero) (h.symm.trans h')
  norm_num at h2

end HalfPlane

section FourMarkedPoints

attribute [local instance] t2Space_halfPlane secondCountableTopology_halfPlane

/-- The four marked points `(0, ±1)` and `(0, ±2)` lie on the boundary line of the
half-plane. -/
theorem markedFour_subset_boundary :
    markedFour ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  intro b hb
  simp only [markedFour, mem_insert_iff, mem_singleton_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> exact pt_mem_boundary_iff.2 le_rfl

/-- **Example.**  The closed half-plane with the four marked points `(0, ±1)` and `(0, ±2)` is
a marked surface, with the standard orientation. -/
theorem exists_halfPlane_markedFour :
    ∃ S : MarkedSurface (EuclideanHalfSpace 2) markedFour,
      S.orientation = halfPlaneOrientation :=
  ⟨⟨halfPlaneOrientation, finite_markedFour, markedFour_subset_boundary⟩, rfl⟩

/-- **Value: the arc of the boundary may contain marked points.**  In the half-plane with the
four marked points `(0, ±1)` and `(0, ±2)` the semicircular band of scale `2` ends over
`(0, ±2)`, and the segment of the boundary line between its two ends contains the marked points
`(0, ±1)`.  The band is parallel to the boundary all the same, and its class is zero in the
reduced skein algebra. -/
theorem toReducedSkeinAlgebra_mk_arcBand_two
    (S : MarkedSurface (EuclideanHalfSpace 2) markedFour) (R : Type*) [CommRing R] (A : Rˣ)
    (h : IsMarkedLink (𝓡∂ 2) markedFour ((arcBand 2 fun _ => 0) '' bandRect)) :
    S.toReducedSkeinAlgebra R A
      (MarkedSkeinModule.mk S.orientation R A (⟨_, h⟩ : MarkedLink (𝓡∂ 2) markedFour)) = 0 :=
  toReducedSkeinAlgebra_mk_eq_zero S R A
    ⟨0, 1, Fin.elim0, fun _ => arcBand 2 fun _ => 0,
      ⟨isBandSystem_arcBand two_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
        fun _ _ ht => existsUnique_arcBand_two_end_markedFour _ ht,
        fun _ => exists_flat_deformation_arcBand two_pos contDiffOn_const⟩,
      (bandSystemSet_single _).symm, 0, -1, halfDisc 2 0, by simp,
      continuousOn_halfDisc two_pos 0, injOn_halfDisc two_pos 0, fun t _ => halfDisc_zero 2 0 t,
      fun p _ hp => halfDisc_mem_boundary 2 0 hp, image_halfDisc_inter two_pos 0⟩

end FourMarkedPoints

section Slit

open SlitHalfPlane

attribute [local instance] t2Space_halfPlane secondCountableTopology_halfPlane

/-- **Example.**  The half-plane slit along the segment of its boundary line between
`(0, -1/2)` and `(0, 1/2)`, with the marked points `(0, -1)` and `(0, 1)`, one on each ray of
its boundary, is a marked surface, with the orientation of the half-plane. -/
theorem exists_slit :
    ∃ S : MarkedSurface SlitHalfPlane.surface marks,
      S.orientation = SlitHalfPlane.orientation :=
  ⟨⟨SlitHalfPlane.orientation, finite_marks, marks_subset_boundary⟩, rfl⟩

/-- **Value.**  An arc which survives in the reduced skein algebra.  In the slit half-plane the
half-annulus around the slit joins the two marked points and is not parallel to the boundary.
When `A + A⁻¹ = 1` and the ground ring is not trivial (as for `A = 3` in the field with seven
elements), its class is not zero in the reduced skein algebra. -/
theorem toReducedSkeinAlgebra_mk_spanLink_ne_zero (S : MarkedSurface SlitHalfPlane.surface marks)
    {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (z : ℝ) :
    S.toReducedSkeinAlgebra R A (MarkedSkeinModule.mk S.orientation R A (spanLink z)) ≠ 0 := by
  classical
  intro h0
  have hmem := (toReducedSkeinAlgebra_eq_zero_iff S R A _).1 h0
  obtain ⟨ε, hε⟩ := exists_functional_simpleEnds finite_marks marks_subset_boundary
    S.orientation hA
  have hle : boundaryParallelSubmodule S.orientation marks R A ≤ LinearMap.ker ε := by
    refine Submodule.span_le.2 ?_
    rintro x ⟨L, hL, rfl⟩
    obtain ⟨b, hb, hb'⟩ := exists_not_subsingleton_of_hasBoundaryParallelArc hL
    show ε _ = 0
    rw [hε, if_neg fun h => hb' (h b hb)]
  have h1 : ε (MarkedSkeinModule.mk S.orientation R A (spanLink z)) = 0 := hle hmem
  rw [hε, if_pos fun b _ => subsingleton_over_spanLink z b] at h1
  exact one_ne_zero h1

end Slit

end Skein.MarkedSurface
