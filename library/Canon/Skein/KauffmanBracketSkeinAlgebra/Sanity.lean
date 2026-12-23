/-
Tests and examples for the Kauffman bracket skein algebra of a surface.
-/
import Canon.Skein.KauffmanBracketSkeinAlgebra
import Canon.Skein.Algebra.Sanity
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Lemmas.Skein.ChebyshevFrobenius.CharacterHom
import Canon.Lemmas.Skein.Domain.Genus0
import Canon.Lemmas.Skein.PuncturedTorusCommute

/-!
# Tests for `Skein.KauffmanBracketSkeinAlgebra`

* The link with the skein module and the stacking product.  The underlying module of the algebra
  is `Skein.SkeinModule` of the thickened surface, its product is `Skein.SkeinAlgebra.mul`, and
  the class of a framed link is its class in the skein module.
* The relations.  Isotopic framed links have the same class; `[L₊] = A [L₀] + A⁻¹ [L∞]` for
  every skein triple; `[L ⊔ O] = -(A² + A⁻²) [L]` for every union with a trivial framed knot; the
  classes of framed links span the algebra.
* The presentation.  The skein algebra is the algebra of the monoid of isotopy classes of framed
  links under stacking, divided by the two-sided ideal spanned by the crossing relators and the
  trivial loop relators.
* The product.  `[L₁] [L₂]` is the class of `L₁` stacked above `L₂`; it is the class of a link
  in `F × (0, 1)` with a copy of `L₁` in the upper half and a copy of `L₂` in the lower half; it
  is the class of the union when `L₁` lies above `L₂`; the unit is the class of the empty link
  and the scalars are its multiples; links over disjoint parts of the surface commute.
* Values.  In the thickened plane a trivial loop is the scalar `-(A² + A⁻²)`.  On the torus the
  two curves `{(z, 1)}` and `{(1, z)}`, which cross once, have the products
  `A [(z, z)] + A⁻¹ [(z, z⁻¹)]` and `A [(z, z⁻¹)] + A⁻¹ [(z, z)]` in the two orders, and the
  framed links of these values exist.  Hence the first relation of the presentation of Bullock
  and Przytycki: `A x y - A⁻¹ y x = (A² - A⁻²) z` for the classes `x`, `y`, `z` of the curves
  `{(z, 1)}`, `{(1, z)}`, `{(z, z)}`.
* What fails.  The skein algebra of the torus is not commutative: at a primitive twelfth root of
  unity the two curves do not commute, and their product is not the sum with the coefficients
  `A` and `A⁻¹` exchanged.  The algebra is not zero when `A + A⁻¹ = 1`: there is a homomorphism
  of algebras to the ring of coefficients with the value `1` on every framed link.
* Surfaces.  The skein algebra of the sphere, and of the sphere without a point, is the ring of
  coefficients, for every parameter.  The skein algebra of the annulus, the sphere without two
  points, is the algebra of polynomials in its core circle,
  so it is commutative for every parameter.  The skein algebra of the once-punctured torus is
  commutative exactly when `A = A⁻¹`: it is commutative at `A = -1`, and it is not commutative
  over the complex numbers at `A = i`.
* The parameter `A = -1`.  Over the complex numbers the skein algebra of every connected surface
  is commutative at `A = -1`, and every character `r` of a representation of the fundamental
  group in `SL₂(ℂ)` is a point of it: a homomorphism of algebras to `ℂ` with the value `-r g` on
  the class of a simple closed curve which represents `g`.
-/

namespace Skein.KauffmanBracketSkeinAlgebraSanity

open scoped Manifold ContDiff
open Skein.AlgebraSanity

noncomputable section

/-! ### On every surface -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (k : Type*) [CommRing k] (A : kˣ)

/-- The link with the skein module: the underlying type of the skein algebra is the skein module
of the thickened surface, and the class of a framed link is its class there. -/
theorem carrier_eq_and_mk_eq [T2Space F] (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ h : (KauffmanBracketSkeinAlgebra o k A : Type _) =
        SkeinModule (thickenedOrientation o) k A,
      cast h (KauffmanBracketSkeinAlgebra.mk o k A L) =
        SkeinModule.mk (thickenedOrientation o) k A L :=
  ⟨rfl, rfl⟩

/-- The link with the stacking product: the product of the skein algebra is the bilinear map
`Skein.SkeinAlgebra.mul`, and its scalar multiplication is that of the skein module. -/
theorem mul_eq_and_smul_eq [T2Space F] (r : k) (x y : SkeinModule (thickenedOrientation o) k A) :
    (show KauffmanBracketSkeinAlgebra o k A from x) *
          (show KauffmanBracketSkeinAlgebra o k A from y) = SkeinAlgebra.mul o k A x y ∧
      r • (show KauffmanBracketSkeinAlgebra o k A from x) = (r • x : SkeinModule _ k A) :=
  ⟨rfl, rfl⟩

/-- Isotopic framed links have the same class in the skein algebra. -/
theorem mk_eq_mk_of_isotopic [T2Space F] {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : L.IsotopicB L') :
    KauffmanBracketSkeinAlgebra.mk o k A L = KauffmanBracketSkeinAlgebra.mk o k A L' :=
  SkeinModule.mk_eq_of_isotopic _ k A h

/-- The crossing relation: `[L₊] = A [L₀] + A⁻¹ [L∞]` for every skein triple of the thickened
surface. -/
theorem mk_eq_of_isSkeinTriple [T2Space F] {Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation o) Lp L0 Li) :
    KauffmanBracketSkeinAlgebra.mk o k A Lp =
      (A : k) • KauffmanBracketSkeinAlgebra.mk o k A L0 +
        ((A⁻¹ : kˣ) : k) • KauffmanBracketSkeinAlgebra.mk o k A Li :=
  SkeinModule.mk_skeinTriple _ k A h

/-- The trivial loop relation: `[L ⊔ O] = -(A² + A⁻²) [L]` for every union of a framed link with
a trivial framed knot. -/
theorem mk_eq_of_isTrivialUnion [T2Space F] {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation o) L L') :
    KauffmanBracketSkeinAlgebra.mk o k A L' =
      -(((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) • KauffmanBracketSkeinAlgebra.mk o k A L) := by
  rw [pow_two, pow_two]
  exact SkeinModule.mk_trivialUnion _ k A h

/-- The classes of framed links span the skein algebra as a module over the coefficients. -/
theorem span_range_mk_eq_top [T2Space F] :
    Submodule.span k (Set.range (KauffmanBracketSkeinAlgebra.mk o k A)) = ⊤ :=
  SkeinModule.span_range_mk (thickenedOrientation o) k A

/-- The skein algebra by generators and relators.  Isotopy classes of framed links of the
thickened surface form a monoid under stacking, with the class of the empty link as unit.  The
skein algebra is the algebra of this monoid over `k` divided by the two-sided ideal spanned by
the crossing relators `L₊ - A L₀ - A⁻¹ L∞`, one for each skein triple, and the trivial loop
relators `L ⊔ O + (A² + A⁻²) L`, one for each union of a framed link with a trivial framed knot:
there is an isomorphism of algebras between the two under which the class of a framed link
corresponds to its generator. -/
theorem exists_algEquiv_quotient_span [T2Space F] :
    ∃ e : KauffmanBracketSkeinAlgebra o k A ≃ₐ[k]
        (TwoSidedIdeal.span
          ({x : MonoidAlgebra k (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) |
            ∃ Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
              IsSkeinTriple (thickenedOrientation o) Lp L0 Li ∧
              x = MonoidAlgebra.of k (LinkClass _ _) ⟦Lp⟧ -
                (A : k) • MonoidAlgebra.of k (LinkClass _ _) ⟦L0⟧ -
                ((A⁻¹ : kˣ) : k) • MonoidAlgebra.of k (LinkClass _ _) ⟦Li⟧} ∪
          {x | ∃ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
              IsTrivialUnion (thickenedOrientation o) L L' ∧
              x = MonoidAlgebra.of k (LinkClass _ _) ⟦L'⟧ +
                ((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) •
                  MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧})).ringCon.Quotient,
      ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        e (KauffmanBracketSkeinAlgebra.mk o k A L) =
          RingCon.mk' _ (MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧) := by
  generalize hS : ({x : MonoidAlgebra k (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) |
      ∃ Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        IsSkeinTriple (thickenedOrientation o) Lp L0 Li ∧
        x = MonoidAlgebra.of k (LinkClass _ _) ⟦Lp⟧ -
          (A : k) • MonoidAlgebra.of k (LinkClass _ _) ⟦L0⟧ -
          ((A⁻¹ : kˣ) : k) • MonoidAlgebra.of k (LinkClass _ _) ⟦Li⟧} ∪
    {x | ∃ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        IsTrivialUnion (thickenedOrientation o) L L' ∧
        x = MonoidAlgebra.of k (LinkClass _ _) ⟦L'⟧ +
          ((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) •
            MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧}) = S
  have hcross : ∀ {Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)},
      IsSkeinTriple (thickenedOrientation o) Lp L0 Li →
      MonoidAlgebra.of k (LinkClass _ _) ⟦Lp⟧ - (A : k) • MonoidAlgebra.of k (LinkClass _ _) ⟦L0⟧ -
        ((A⁻¹ : kˣ) : k) • MonoidAlgebra.of k (LinkClass _ _) ⟦Li⟧ ∈ S := by
    intro Lp L0 Li h
    rw [← hS]
    exact Or.inl ⟨Lp, L0, Li, h, rfl⟩
  have hloop : ∀ {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)},
      IsTrivialUnion (thickenedOrientation o) L L' →
      MonoidAlgebra.of k (LinkClass _ _) ⟦L'⟧ + ((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) •
        MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧ ∈ S := by
    intro L L' h
    rw [← hS]
    exact Or.inr ⟨L, L', h, rfl⟩
  -- the quotient map, which vanishes on the relators
  let π : MonoidAlgebra k (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) →ₐ[k]
      (TwoSidedIdeal.span S).ringCon.Quotient := RingCon.mkₐ k _
  have hπ : ∀ x ∈ S, π x = 0 := fun x hx =>
    (RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ x).1 (TwoSidedIdeal.subset_span hx))
  have hπ_mul : ∀ L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      π (MonoidAlgebra.of k (LinkClass _ _) ⟦L₁⟧) * π (MonoidAlgebra.of k (LinkClass _ _) ⟦L₂⟧) =
        π (MonoidAlgebra.of k (LinkClass _ _) ⟦L₁.stack L₂⟧) := fun L₁ L₂ =>
    ((map_mul π _ _).symm.trans
      (congrArg π (map_mul (MonoidAlgebra.of k (LinkClass _ _)) _ _).symm))
  -- from the skein algebra to the quotient
  let g : SkeinModule (thickenedOrientation o) k A →ₗ[k]
      (TwoSidedIdeal.span S).ringCon.Quotient :=
    SkeinModule.lift (thickenedOrientation o) k A
      (fun L => π (MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧))
      (fun L L' h => congrArg (fun c => π (MonoidAlgebra.of k (LinkClass _ _) c))
        (Quotient.sound h))
      (fun Lp L0 Li h => by
        have h0 := hπ _ (hcross h)
        rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at h0
        exact h0)
      (fun L L' h => by
        have h0 := hπ _ (hloop h)
        rw [map_add, map_smul, pow_two, pow_two] at h0
        exact eq_neg_of_add_eq_zero_left h0)
  have hg : ∀ L, g (SkeinModule.mk (thickenedOrientation o) k A L) =
      π (MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧) := fun L =>
    SkeinModule.lift_mk (thickenedOrientation o) k A _ _ _ _ L
  have hmul : ∀ x y : SkeinModule (thickenedOrientation o) k A, g (x * y) = g x * g y := by
    intro x y
    induction x using SkeinModule.induction_on with
    | hmk L₁ =>
      induction y using SkeinModule.induction_on with
      | hmk L₂ => rw [SkeinAlgebra.mk_mul_mk, hg, hg, hg, hπ_mul]
      | hadd y z hy hz => rw [mul_add, map_add, map_add, mul_add, hy, hz]
      | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
    | hadd x z hx hz => rw [add_mul, map_add, map_add, add_mul, hx, hz]
    | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  have hone : g 1 = 1 := by
    rw [SkeinAlgebra.one_def, hg]
    exact (congrArg π (map_one (MonoidAlgebra.of k (LinkClass _ _)))).trans (map_one π)
  -- from the quotient to the skein algebra
  let f : LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) →* SkeinModule (thickenedOrientation o) k A :=
    { toFun := Quotient.lift (SkeinModule.mk (thickenedOrientation o) k A)
        (fun L L' h => SkeinModule.mk_eq_of_isotopic _ k A h)
      map_one' := (SkeinAlgebra.one_def o k A).symm
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun L₁ L₂ =>
        (SkeinAlgebra.mk_mul_mk o k A L₁ L₂).symm }
  have hf : ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      MonoidAlgebra.lift k (SkeinModule (thickenedOrientation o) k A) (LinkClass _ _) f
        (MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧) = SkeinModule.mk (thickenedOrientation o) k A L :=
    fun L => MonoidAlgebra.lift_of _ _
  let b : (TwoSidedIdeal.span S).ringCon.Quotient →ₐ[k]
      SkeinModule (thickenedOrientation o) k A :=
    RingCon.liftₐ _ (MonoidAlgebra.lift k _ (LinkClass _ _) f) <| RingCon.le_def.2
      fun {x y} hxy => (TwoSidedIdeal.ker_ringCon _).1 <| TwoSidedIdeal.ringCon_le_iff.1
        (TwoSidedIdeal.span_le.2 fun x hx => by
          rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
          rw [← hS] at hx
          rcases hx with ⟨Lp, L0, Li, ht, rfl⟩ | ⟨L, L', ht, rfl⟩
          · show MonoidAlgebra.lift k _ (LinkClass _ _) f _ = 0
            rw [map_sub, map_sub, map_smul, map_smul, hf, hf, hf, sub_sub, sub_eq_zero]
            exact SkeinModule.mk_skeinTriple _ k A ht
          · show MonoidAlgebra.lift k _ (LinkClass _ _) f _ = 0
            rw [map_add, map_smul, hf, hf, pow_two, pow_two,
              SkeinModule.mk_trivialUnion _ k A ht, neg_add_cancel]) hxy
  have hb : ∀ L, b (π (MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧)) =
      SkeinModule.mk (thickenedOrientation o) k A L := hf
  let a : SkeinModule (thickenedOrientation o) k A →ₐ[k]
      (TwoSidedIdeal.span S).ringCon.Quotient := AlgHom.ofLinearMap g hone hmul
  have hab : a.comp b = AlgHom.id k _ := by
    apply RingCon.Quotient.hom_extₐ
    apply (MonoidAlgebra.lift k _ (LinkClass _ _)).symm.injective
    ext c
    obtain ⟨L, rfl⟩ := Quotient.exists_rep c
    show a (b (π (MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧))) =
      π (MonoidAlgebra.of k (LinkClass _ _) ⟦L⟧)
    rw [hb]
    exact hg L
  have hba : b.comp a = AlgHom.id k _ := by
    apply AlgHom.toLinearMap_injective
    apply SkeinModule.hom_ext
    intro L
    show b (g (SkeinModule.mk _ k A L)) = SkeinModule.mk _ k A L
    rw [hg, hb]
  exact ⟨AlgEquiv.ofAlgHom a b hab hba, hg⟩

/-- The product is stacking: the class of `L₁` times the class of `L₂` is the class of the
framed link made of `L₁` pushed to positive heights and `L₂` pushed to negative heights. -/
theorem mk_mul_mk [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    KauffmanBracketSkeinAlgebra.mk o k A L₁ * KauffmanBracketSkeinAlgebra.mk o k A L₂ =
      KauffmanBracketSkeinAlgebra.mk o k A (L₁.stack L₂) :=
  SkeinAlgebra.mk_mul_mk o k A L₁ L₂

/-- The product in the thickening by an interval: the class of `L₁` times the class of `L₂` is
the class of a framed link inside `F × (0, 1)` made of a copy of `L₁` in the upper half
`F × (1/2, 1)` and a copy of `L₂` in the lower half `F × (0, 1/2)`, the copies being the images
of the two links under increasing changes of height. -/
theorem mk_mul_mk_interval [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (h₁ h₂ : ℝ → ℝ),
      KauffmanBracketSkeinAlgebra.mk o k A L₁ * KauffmanBracketSkeinAlgebra.mk o k A L₂ =
        KauffmanBracketSkeinAlgebra.mk o k A L ∧
      StrictMono h₁ ∧ StrictMono h₂ ∧ Set.range h₁ = Set.Ioo (1 / 2) 1 ∧
        Set.range h₂ = Set.Ioo 0 (1 / 2) ∧
      (L : Set (F × ℝ)) = Prod.map id h₁ '' (L₁ : Set (F × ℝ)) ∪
        Prod.map id h₂ '' (L₂ : Set (F × ℝ)) :=
  mul_mk_mk_interval o k A L₁ L₂

/-- The product of the classes of two framed links of which the first lies above the second,
wherever both lie over the same point of the surface, is the class of their union. -/
theorem mk_mul_mk_of_above [T2Space F] {L₁ L₂ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : ∀ p ∈ (L₁ : Set (F × ℝ)), ∀ q ∈ (L₂ : Set (F × ℝ)), p.1 = q.1 → q.2 < p.2)
    (hU : (U : Set (F × ℝ)) = (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ))) :
    KauffmanBracketSkeinAlgebra.mk o k A L₁ * KauffmanBracketSkeinAlgebra.mk o k A L₂ =
      KauffmanBracketSkeinAlgebra.mk o k A U :=
  SkeinAlgebra.mk_mul_mk_of_above o k A hd hU

/-- The classes of two framed links lying over disjoint parts of the surface commute. -/
theorem mk_mul_mk_comm_of_disjoint [T2Space F] {L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ)))) :
    KauffmanBracketSkeinAlgebra.mk o k A L₁ * KauffmanBracketSkeinAlgebra.mk o k A L₂ =
      KauffmanBracketSkeinAlgebra.mk o k A L₂ * KauffmanBracketSkeinAlgebra.mk o k A L₁ :=
  SkeinAlgebra.commute_mk_of_disjoint o k A hd

/-- The unit of the skein algebra is the class of the empty link, and the structure map sends a
scalar to that multiple of it. -/
theorem one_eq_mk_empty_and_algebraMap_eq [T2Space F] (r : k) :
    (1 : KauffmanBracketSkeinAlgebra o k A) = KauffmanBracketSkeinAlgebra.mk o k A ∅ ∧
      algebraMap k (KauffmanBracketSkeinAlgebra o k A) r =
        r • KauffmanBracketSkeinAlgebra.mk o k A ∅ :=
  ⟨rfl, SkeinAlgebra.algebraMap_apply o k A r⟩

/-- For a parameter with `A + A⁻¹ = 1` the skein algebra has a homomorphism of algebras to the
ring of coefficients which takes the value `1` on the class of every framed link. -/
theorem exists_algHom_mk_eq_one [T2Space F] (hA : (A : k) + ((A⁻¹ : kˣ) : k) = 1) :
    ∃ ε : KauffmanBracketSkeinAlgebra o k A →ₐ[k] k,
      ∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        ε (KauffmanBracketSkeinAlgebra.mk o k A L) = 1 := by
  obtain ⟨ε, hε, hmul⟩ := exists_multiplicative_form o k A hA
  exact ⟨AlgHom.ofLinearMap ε (hε ∅) hmul, hε⟩

/-- The algebra is not zero for such a parameter: over a ring of coefficients which is not zero,
with `A + A⁻¹ = 1`, no product of classes of framed links vanishes. -/
theorem mk_mul_mk_ne_zero [T2Space F] [Nontrivial k] (hA : (A : k) + ((A⁻¹ : kˣ) : k) = 1)
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    KauffmanBracketSkeinAlgebra.mk o k A L₁ * KauffmanBracketSkeinAlgebra.mk o k A L₂ ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_algHom_mk_eq_one o k A hA
  intro h
  have h1 := map_mul ε (KauffmanBracketSkeinAlgebra.mk o k A L₁)
    (KauffmanBracketSkeinAlgebra.mk o k A L₂)
  rw [h, map_zero, hε, hε, mul_one] at h1
  exact zero_ne_one h1

end General

/-! ### Values in the plane and on the torus -/

section Values

/-- A trivial loop is a scalar.  In the skein algebra of the plane `ℝ × ℝ`, with any orientation,
some framed link has the round cylinder over the unit circle between the heights `-1` and `1`
as its underlying set, and the product of its class with any element `x` is `-(A² + A⁻²) x`. -/
theorem exists_mk_roundCylinder_mul (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (k : Type*)
    [CommRing k] (A : kˣ) :
    ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
      (L : Set ((ℝ × ℝ) × ℝ)) = {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = 1} ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ∀ x : KauffmanBracketSkeinAlgebra o k A,
        KauffmanBracketSkeinAlgebra.mk o k A L * x =
          -(((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) • x) := by
  obtain ⟨L, hL, h⟩ := exists_mul_mk_roundCylinder o k A
  refine ⟨L, hL, fun x => ?_⟩
  rw [pow_two, pow_two]
  exact h x

/-- Two curves of the torus `Circle × Circle` crossing once.  The class of the vertical annulus
over the curve `{(z, 1)}` times the class of the vertical annulus over the curve `{(1, z)}` is
`A` times the class of the annulus over the diagonal `{(z, z)}` plus `A⁻¹` times the class of the
annulus over the antidiagonal `{(z, z⁻¹)}`. -/
theorem mk_mul_mk_torus (k : Type*) [CommRing k] (A : kˣ)
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ *
        KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ =
      (A : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lp +
        ((A⁻¹ : kˣ) : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lm :=
  mul_mk_mk_torus k A h₁ h₂ hp hm

/-- The same two curves in the opposite order: the coefficients `A` and `A⁻¹` are exchanged. -/
theorem mk_mul_mk_torus_swap (k : Type*) [CommRing k] (A : kˣ)
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ *
        KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ =
      (A : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lm +
        ((A⁻¹ : kˣ) : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lp :=
  AlgebraSanity.mul_mk_mk_torus_swap k A h₁ h₂ hp hm

/-- The framed links of the two values exist: the vertical annuli of heights `[-1, 1]` over the
four curves `{(z, 1)}`, `{(1, z)}`, `{(z, z)}` and `{(z, z⁻¹)}` of the torus are framed links of
the thickened torus. -/
theorem exists_torus_links :
    ∃ L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm, -⟩ := exists_mul_mk_mk_torus ℤ 1
  exact ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm⟩

/-- The skein algebra of the torus is not commutative.  Over a domain of coefficients, for a
primitive twelfth root of unity `A`, the classes of the vertical annuli over the curves
`{(z, 1)}` and `{(1, z)}` do not commute. -/
theorem mk_mul_mk_torus_ne_swap {k : Type*} [CommRing k] [IsDomain k] {A : kˣ}
    (hA : IsPrimitiveRoot A 12)
    {L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ *
        KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ ≠
      KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ *
        KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ :=
  AlgebraSanity.mul_mk_mk_torus_ne_swap hA h₁ h₂

/-- The skein algebra tells `A` from `A⁻¹`, and the upper factor from the lower.  Over a domain
of coefficients, for a primitive twelfth root of unity `A`, the product of the classes of the
vertical annuli over the curves `{(z, 1)}` and `{(1, z)}` of the torus, the first above the
second, is not the sum with the two coefficients exchanged, `A⁻¹ [(z, z)] + A [(z, z⁻¹)]`: that
is the value of the product in the opposite order. -/
theorem mk_mul_mk_torus_ne_exchanged {k : Type*} [CommRing k] [IsDomain k] {A : kˣ}
    (hA : IsPrimitiveRoot A 12)
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ *
        KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ ≠
      ((A⁻¹ : kˣ) : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lp +
        (A : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lm := by
  intro h
  refine mk_mul_mk_torus_ne_swap hA h₁ h₂ ?_
  rw [mk_mul_mk_torus_swap k A h₁ h₂ hp hm, add_comm]
  exact h

/-- The values on the torus, with their framed links.  The thickened torus has framed links
which are the vertical annuli of heights `[-1, 1]` over the curves `{(z, 1)}`, `{(1, z)}`,
`{(z, z)}` and `{(z, z⁻¹)}`, and in the skein algebra of the torus the class of the first times
the class of the second is `A [(z, z)] + A⁻¹ [(z, z⁻¹)]`, while their product in the opposite
order is `A [(z, z⁻¹)] + A⁻¹ [(z, z)]`. -/
theorem exists_torus_mk_mul_mk (k : Type*) [CommRing k] (A : kˣ) :
    ∃ L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ =
        (A : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lp +
          ((A⁻¹ : kˣ) : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lm ∧
      KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ =
        (A : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lm +
          ((A⁻¹ : kˣ) : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lp := by
  obtain ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm⟩ := exists_torus_links
  exact ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm, mk_mul_mk_torus k A h₁ h₂ hp hm,
    mk_mul_mk_torus_swap k A h₁ h₂ hp hm⟩

/-- What fails on the torus, with its framed links.  Over a domain of coefficients, for a
primitive twelfth root of unity `A`, the thickened torus has framed links which are the vertical
annuli of heights `[-1, 1]` over the curves `{(z, 1)}`, `{(1, z)}`, `{(z, z)}` and `{(z, z⁻¹)}`,
such that the classes of the first two do not commute in the skein algebra, and such that their
product is not `A⁻¹ [(z, z)] + A [(z, z⁻¹)]`. -/
theorem exists_torus_mk_mul_mk_ne {k : Type*} [CommRing k] [IsDomain k] {A : kˣ}
    (hA : IsPrimitiveRoot A 12) :
    ∃ L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ ≠
        KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ ∧
      KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ ≠
        ((A⁻¹ : kˣ) : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lp +
          (A : k) • KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lm := by
  obtain ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm⟩ := exists_torus_links
  exact ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm, mk_mul_mk_torus_ne_swap hA h₁ h₂,
    mk_mul_mk_torus_ne_exchanged hA h₁ h₂ hp hm⟩

/-- There is a complex parameter for which the skein algebra of the torus is not commutative. -/
theorem exists_not_commutative_torus :
    ∃ (A : ℂˣ) (x y : KauffmanBracketSkeinAlgebra Surface.torusOrientation ℂ A), x * y ≠ y * x := by
  obtain ⟨A, L₁, L₂, -, -, h⟩ := exists_mul_mk_mk_torus_ne_swap
  exact ⟨A, KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ A L₁,
    KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ A L₂, h⟩

/-- The first relation of the presentation of Bullock and Przytycki of the skein algebra of the
torus: `A x y - A⁻¹ y x = (A² - A⁻²) z`, for the classes `x`, `y` and `z` of the vertical annuli
over the curves `{(z, 1)}`, `{(1, z)}` and `{(z, z)}`. -/
theorem torus_bullockPrzytycki_relation (k : Type*) [CommRing k] (A : kˣ)
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    (A : k) • (KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂) -
        ((A⁻¹ : kˣ) : k) • (KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₂ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A L₁) =
      ((A : k) ^ 2 - ((A⁻¹ : kˣ) : k) ^ 2) •
        KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation k A Lp := by
  rw [mk_mul_mk_torus k A h₁ h₂ hp hm, mk_mul_mk_torus_swap k A h₁ h₂ hp hm, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul, Units.mul_inv, Units.inv_mul, sub_smul, pow_two,
    pow_two]
  abel

end Values

/-! ### The annulus and the once-punctured torus -/

section Surfaces

open Polynomial

/-- The skein algebra of the sphere is the ring of coefficients.  For an oriented surface of type
`(0, 0, 0)`, a sphere, every ring of coefficients and every parameter, the structure map from the
coefficients to the skein algebra is bijective: every element of the skein algebra is one scalar
multiple of the class of the empty link. -/
theorem bijective_algebraMap_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) (hF : Surface.IsOfType F 0 0 0) (k : Type*) [CommRing k]
    (A : kˣ) : Function.Bijective (algebraMap k (KauffmanBracketSkeinAlgebra o k A)) :=
  SkeinAlgebra.bijective_algebraMap_of_isOfType_sphere o hF k A

/-- The skein algebra of the sphere without a point, the plane, is the ring of coefficients.  For
an oriented surface of type `(0, 0, 1)`, every ring of coefficients and every parameter, the
structure map from the coefficients to the skein algebra is bijective. -/
theorem bijective_algebraMap_puncturedSphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) (hF : Surface.IsOfType F 0 0 1)
    (k : Type*) [CommRing k] (A : kˣ) :
    Function.Bijective (algebraMap k (KauffmanBracketSkeinAlgebra o k A)) :=
  SkeinAlgebra.bijective_algebraMap_of_isOfType_plane o hF k A

/-- The skein algebra of the annulus `S¹ × ℝ` is the algebra of polynomials in its core.  The
thickened annulus has a framed link which is the vertical annulus of heights `[-1, 1]` over the
core circle `S¹ × 0`, and there is an isomorphism of algebras from the skein algebra of the
annulus onto the polynomials in one variable which takes the class of this framed link to the
variable. -/
theorem exists_algEquiv_annulus_polynomial (k : Type*) [CommRing k] (A : kˣ) :
    ∃ (L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ))
      (e : KauffmanBracketSkeinAlgebra annulusOrientation k A ≃ₐ[k] k[X]),
      (L : Set ((Circle × ℝ) × ℝ)) =
        (Set.range fun a : Circle => (a, (0 : ℝ))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      e (KauffmanBracketSkeinAlgebra.mk annulusOrientation k A L) = X := by
  obtain ⟨K, hK⟩ := exists_framedLink_prod_parallelStrip contMDiff_annulusCoreParam
    periodic_annulusCoreParam mfderiv_annulusCoreParam_ne_zero
    (fun t t' e => annulusCoreParam_eq e) (fun t => BoundarylessManifold.isInteriorPoint) 1
  have hK' : (K : Set ((Circle × ℝ) × ℝ)) =
      (Set.range fun a : Circle => (a, (0 : ℝ))) ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rw [hK, Skein.parallelStrip_one, range_annulusCoreParam]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  let e₀ : SkeinModule (thickenedOrientation annulusOrientation) k A ≃ₐ[k] k[X] :=
    (AlgEquiv.ofBijective (aeval (R := k)
      (curveClass annulusOrientation k A (Set.range fun a : Circle => (a, (0 : ℝ)))))
      (bijective_aeval_annulus_core k A)).symm
  have h₀ : e₀ (SkeinModule.mk (thickenedOrientation annulusOrientation) k A K) = X := by
    rw [← curveClass_eq_mk_of_coe_eq annulusOrientation k A hK', AlgEquiv.symm_apply_eq,
      AlgEquiv.ofBijective_apply, aeval_X]
  exact ⟨K, e₀, hK', h₀⟩

/-- The skein algebra of the annulus is commutative, for every ring of coefficients and every
parameter. -/
theorem mul_comm_annulus (k : Type*) [CommRing k] (A : kˣ)
    (x y : KauffmanBracketSkeinAlgebra annulusOrientation k A) : x * y = y * x := by
  obtain ⟨-, e, -, -⟩ := exists_algEquiv_annulus_polynomial k A
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

/-- The skein algebra of the once-punctured torus, the torus `S¹ × S¹` without the point
`(1, 1)`, is commutative exactly when `A = A⁻¹`, whatever its orientation and the ring of
coefficients. -/
theorem mul_comm_puncturedTorus_iff
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus) (k : Type*)
    [CommRing k] (A : kˣ) :
    (∀ x y : KauffmanBracketSkeinAlgebra o' k A, x * y = y * x) ↔
      (A : k) = ((A⁻¹ : kˣ) : k) := by
  constructor
  · intro h
    by_contra hA
    exact Skein.Punctured.slopeClass_one_zero_mul_ne o' k A hA (h _ _)
  · intro hA x y
    exact Skein.Punctured.mul_comm_of_eq_inv o' k A hA x y

/-- At `A = -1` the skein algebra of the once-punctured torus is commutative. -/
theorem mul_comm_puncturedTorus_neg_one
    (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus) (k : Type*)
    [CommRing k] (x y : KauffmanBracketSkeinAlgebra o' k (-1)) : x * y = y * x :=
  (mul_comm_puncturedTorus_iff o' k (-1)).2 (by simp) x y

/-- Over the complex numbers at `A = i` the skein algebra of the once-punctured torus, with the
orientation restricted from the torus, is not commutative. -/
theorem exists_not_commutative_puncturedTorus :
    ∃ x y : KauffmanBracketSkeinAlgebra
        (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) ℂ
        (Units.mk0 Complex.I Complex.I_ne_zero), x * y ≠ y * x := by
  by_contra h
  have h' : ∀ x y : KauffmanBracketSkeinAlgebra
      (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) ℂ
      (Units.mk0 Complex.I Complex.I_ne_zero), x * y = y * x := fun x y =>
    by_contra fun hxy => h ⟨x, y, hxy⟩
  have hI := (mul_comm_puncturedTorus_iff
    (Surface.torusOrientation.restrictOpens Surface.puncturedTorus) ℂ
    (Units.mk0 Complex.I Complex.I_ne_zero)).1 h'
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I] at hI
  have h2 := congrArg Complex.im hI
  norm_num at h2

/-- At `A = -1` the skein algebra of every connected oriented surface over the complex numbers is
commutative. -/
theorem mul_comm_neg_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    [ConnectedSpace F] (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F)
    (x y : KauffmanBracketSkeinAlgebra o ℂ (-1)) : x * y = y * x :=
  KCF.mul_comm_of_neg_one hE o x y

/-- At `A = -1` the characters of the fundamental group are points of the skein algebra.  Let `F`
be a connected oriented surface with a base point and `r` the character of a representation of
its fundamental group in `SL₂(ℂ)`.  There is a homomorphism of algebras from the skein algebra of
`F` over `ℂ` at `A = -1` to `ℂ` whose value on the class of the vertical annulus over a smooth
simple closed curve is `-r g`, for every element `g` of the fundamental group which the curve
represents. -/
theorem exists_algHom_neg_one_of_character {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    [ConnectedSpace F] (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F) (x₀ : F)
    (r : CharacterVariety.characterSet (FundamentalGroup F x₀)) :
    ∃ χ : KauffmanBracketSkeinAlgebra o ℂ (-1) →ₐ[ℂ] ℂ,
      ∀ (γ : C(Circle, F)) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        Function.Injective γ → ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)) →
        (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) →
        (∀ z, I.IsInteriorPoint (γ z)) →
        (L : Set (F × ℝ)) = Set.range γ ×ˢ Set.Icc (-1 : ℝ) 1 →
        ∀ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g γ →
          χ (KauffmanBracketSkeinAlgebra.mk o ℂ (-1) L) = -(r.1 g) := by
  obtain ⟨χ, hχ⟩ := KCF.exists_algHom_of_mem_characterSet hE o x₀ r
  refine ⟨χ, fun γ L hinj hsm himm hint hL g hg => ?_⟩
  rw [← hχ γ hinj hsm himm hint g hg, curveClass_eq_mk_of_coe_eq o ℂ (-1) hL]
  rfl

end Surfaces

end

end Skein.KauffmanBracketSkeinAlgebraSanity
