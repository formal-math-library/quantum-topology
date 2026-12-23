/-
Tests and examples for the framed link algebra of a surface.
-/
import Canon.Skein.FramedLinkAlgebra
import Canon.Skein.BonahonWongSkeinAlgebra.Sanity
import Canon.Lemmas.Skein.ArcHeightOrder

/-!
# Tests for `Skein.FramedLinkAlgebra`

* The basis.  Isotopic framed links give the same element, two framed links give the same
  element only if a chain of isotopies joins them, the isotopy classes are a basis of the
  algebra as a module over the coefficients, and a framed link has no other datum than its set
  of points: its ends carry no state.
* The product.  `[K₁] [K₂]` is the basis element of `K₁` moved to the negative heights together
  with `K₂` moved to the positive heights; when `K₁` lies below `K₂` it is the basis element of
  their union; the unit is the basis element of the empty link; a function on framed links
  which respects isotopy, sends the empty link to `1` and a link lying below another one,
  together with it, to the product of the two values, extends to exactly one homomorphism of
  algebras.  No relation holds between framed links: a link with a point is not a scalar.
* An example over the complex numbers.  The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of
  its right edge is a closed disc without three boundary points, an ideal triangle.  The
  vertical ribbon over the segment from `(0, 1)` to `(1, 1)` is a framed link with two ends, on
  two different boundary edges; its basis element is not a scalar multiple of the unit.  With
  the ribbon over the segment from `(0, 0)` to `(1, 0)` it shows the order of the product: the
  product of the lower ribbon by the upper one is the link in which the upper ribbon is raised,
  the product in the other order is another element, and the algebra is not commutative.
* The Kauffman skein algebra is a quotient.  There is a surjective homomorphism of algebras to
  `Skein.BonahonWongSkeinAlgebra` which sends the basis element of a framed link to its class;
  it kills the element `[K₁] - A⁻¹ [K₀] - A [K∞]` of every Kauffman triple and the element
  `[K ⊔ O] + (A² + A⁻²) [K]` of every union with a trivial loop.
* What fails.  In the half-plane the trivial loop is not a scalar multiple of the unit,
  although it is one in the Kauffman skein algebra: the quotient map is not injective.
-/

namespace Skein.FramedLinkAlgebraSanity

open scoped Manifold ContDiff
open Set Skein.TangleRelationsSanity

noncomputable section

/-! ### On every surface -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] (k : Type*) [CommRing k]

/-- Isotopic framed links give the same element of the algebra. -/
theorem mk_eq_mk_of_isotopic {K K' : StatedTangle I _ _} (h : K.IsotopicB K') :
    FramedLinkAlgebra.mk I S k K = FramedLinkAlgebra.mk I S k K' :=
  congrArg (fun c : StatedTangle.Class I (I.boundary S) Unit =>
    MonoidAlgebra.of k (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ (MulOpposite.op c))
    (Quot.sound h)

/-- **Nothing but isotopy is divided out.**  Over a ring of coefficients which is not zero, two
framed links give the same element of the algebra exactly when a finite chain of isotopies,
followed in either direction, joins them. -/
theorem mk_eq_mk_iff [Nontrivial k] {K K' : StatedTangle I _ _} :
    FramedLinkAlgebra.mk I S k K = FramedLinkAlgebra.mk I S k K' ↔
      Relation.EqvGen StatedTangle.IsotopicB K K' := by
  have key : FramedLinkAlgebra.mk I S k K = FramedLinkAlgebra.mk I S k K' ↔
      (Quot.mk _ K : StatedTangle.Class I (I.boundary S) Unit) = Quot.mk _ K' :=
    ⟨fun h => MulOpposite.op_injective (MonoidAlgebra.of_injective (R := k)
      (M := (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ) h), fun h => by
        rw [FramedLinkAlgebra.mk, h]
        rfl⟩
  exact key.trans Quot.eq

/-- **The isotopy classes are a basis.**  The algebra has a basis, as a module over the
coefficients, indexed by the isotopy classes of framed links, whose vector at the class of `K`
is the element `[K]`. -/
theorem exists_basis :
    ∃ b : Module.Basis (StatedTangle.Class I _ _) k (FramedLinkAlgebra I S k),
      ∀ K : StatedTangle I _ _, b (Quot.mk _ K) = FramedLinkAlgebra.mk I S k K :=
  ⟨(MonoidAlgebra.basis (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ k).reindex
    MulOpposite.opEquiv.symm, fun K =>
      (Module.Basis.reindex_apply
        (MonoidAlgebra.basis (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ k)
        MulOpposite.opEquiv.symm (Quot.mk _ K)).trans
        (MonoidAlgebra.basis_apply k (MulOpposite.op (Quot.mk _ K)))⟩

/-- **A framed link carries no state.**  Two framed links with the same set of points give the
same element of the algebra: the end points have no labels. -/
theorem mk_eq_mk_of_fst_eq (K K' : StatedTangle I _ Unit) (h : K.1.1 = K'.1.1) :
    FramedLinkAlgebra.mk I S k K = FramedLinkAlgebra.mk I S k K' := by
  rw [StatedTangle.ext_of_fst_eq h]

/-- The product is superposition with the first factor below: `[K₁] [K₂]` is the basis element of
the link whose points are those of `K₁`, moved to the negative heights by `t ↦ -exp (-t)`, and
those of `K₂`, moved to the positive heights by `t ↦ exp t`. -/
theorem mk_mul_mk (K₁ K₂ K : StatedTangle I _ _)
    (hK : K.1.1 = Prod.map id Real.exp '' K₂.1.1 ∪
      Prod.map id (fun t : ℝ => -Real.exp (-t)) '' K₁.1.1) :
    FramedLinkAlgebra.mk I S k K₁ * FramedLinkAlgebra.mk I S k K₂ =
      FramedLinkAlgebra.mk I S k K := by
  obtain rfl : K = K₂.stack K₁ := StatedTangle.ext_of_fst_eq hK
  exact (map_mul (MonoidAlgebra.of k (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ) _ _).symm

/-- The superposition of two framed links is a framed link: the link of the preceding test
exists. -/
theorem exists_mk_mul_mk (K₁ K₂ : StatedTangle I _ _) :
    ∃ K : StatedTangle I _ _,
      K.1.1 = Prod.map id Real.exp '' K₂.1.1 ∪
        Prod.map id (fun t : ℝ => -Real.exp (-t)) '' K₁.1.1 ∧
      FramedLinkAlgebra.mk I S k K₁ * FramedLinkAlgebra.mk I S k K₂ =
        FramedLinkAlgebra.mk I S k K :=
  ⟨K₂.stack K₁, rfl, mk_mul_mk k K₁ K₂ _ rfl⟩

/-- **The product as the source defines it.**  If every point of the framed link `K₁` is lower
than every point of the framed link `K₂`, and `U` is the framed link made of the two, then
`[K₁] [K₂] = [U]`: the first factor lies below the second. -/
theorem mk_mul_mk_of_below (K₁ K₂ U : StatedTangle I _ _)
    (h : ∀ p ∈ K₁.1.1, ∀ p' ∈ K₂.1.1, p.2 < p'.2) (hU : U.1.1 = K₁.1.1 ∪ K₂.1.1) :
    FramedLinkAlgebra.mk I S k K₁ * FramedLinkAlgebra.mk I S k K₂ =
      FramedLinkAlgebra.mk I S k U := by
  have hU' : ∀ l, U.1.2 l = K₂.1.2 l ∪ K₁.1.2 l := by
    intro l
    rw [StatedTangle.ends_eq_inter_boundary, StatedTangle.ends_eq_inter_boundary,
      StatedTangle.ends_eq_inter_boundary, hU, union_inter_distrib_right, union_comm]
  have hiso : (K₂.stack K₁).IsotopicB U := StatedTangle.stack_isotopic_union
    (fun p hp q hq _ => h q hq p hp) (fun p hp q hq _ _ _ => h q hq p hp)
    (Prod.ext (hU.trans (union_comm _ _)) (funext hU'))
  rw [mk_mul_mk k K₁ K₂ (K₂.stack K₁) rfl]
  exact mk_eq_mk_of_isotopic k hiso

/-- The unit of the algebra is the basis element of the framed link without points. -/
theorem one_eq_mk (K₀ : StatedTangle I _ _) (hK₀ : K₀.1.1 = ∅) :
    (1 : FramedLinkAlgebra I S k) = FramedLinkAlgebra.mk I S k K₀ := by
  obtain rfl := StatedTangle.eq_empty_of_fst_eq_empty hK₀
  exact (map_one (MonoidAlgebra.of k (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ)).symm

/-- **No relation between framed links.**  Over a ring of coefficients which is not zero, the
basis element of a framed link which has a point is not a scalar multiple of the unit. -/
theorem mk_ne_smul_one [Nontrivial k] {K : StatedTangle I _ _} (hK : K.1.1.Nonempty) (c : k) :
    FramedLinkAlgebra.mk I S k K ≠ c • (1 : FramedLinkAlgebra I S k) := by
  have hne : cls (StatedTangle.empty I (I.boundary S) Unit) ≠ cls K := by
    intro h
    have h1 := congrArg (Quot.lift (fun T : StatedTangle I (I.boundary S) Unit => T.1.1 = ∅)
      fun T T' hT => propext (eq_empty_iff_of_isotopic hT)) h
    exact hK.ne_empty (h1.mp rfl)
  intro h
  have h2 : (MonoidAlgebra.single (MulOpposite.op (cls K)) (1 : k) :
      MonoidAlgebra k (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ) =
      c • MonoidAlgebra.single (MulOpposite.op
        (cls (StatedTangle.empty I (I.boundary S) Unit))) (1 : k) := h
  have h3 := congrArg (fun x : MonoidAlgebra k (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ =>
    x.coeff (MulOpposite.op (cls K))) h2
  simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_apply,
    Finsupp.single_eq_same] at h3
  rw [Finsupp.single_eq_of_ne (fun e => hne (MulOpposite.op_injective e).symm), smul_zero] at h3
  exact one_ne_zero h3

/-- **Universal property.**  A function on framed links with values in an algebra which is
invariant under isotopy, has the value `1` on the link without points, and sends the union of a
link lying below another one with it to the product of the two values, in this order, extends
to exactly one homomorphism of algebras: the algebra is the free module on the isotopy classes
with the product given by superposition, the first factor below. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra k B]
    (f : StatedTangle I _ _ → B)
    (hiso : ∀ K K' : StatedTangle I _ _, K.IsotopicB K' → f K = f K')
    (hone : ∀ K₀ : StatedTangle I _ _, K₀.1.1 = ∅ → f K₀ = 1)
    (hmul : ∀ K₁ K₂ U : StatedTangle I _ _,
      (∀ p ∈ K₁.1.1, ∀ p' ∈ K₂.1.1, p.2 < p'.2) → U.1.1 = K₁.1.1 ∪ K₂.1.1 →
        f U = f K₁ * f K₂) :
    ∃! F : FramedLinkAlgebra I S k →ₐ[k] B,
      ∀ K, F (FramedLinkAlgebra.mk I S k K) = f K := by
  have hstack : ∀ K₁ K₂ : StatedTangle I (I.boundary S) Unit,
      f (K₂.stack K₁) = f K₁ * f K₂ := by
    intro K₁ K₂
    rw [← hiso _ _ (StatedTangle.empty_stack_isotopic K₁),
      ← hiso _ _ (StatedTangle.stack_empty_isotopic K₂)]
    refine hmul _ _ _ ?_ ?_
    · rintro p (⟨q, hq, rfl⟩ | ⟨q, -, rfl⟩) p' (⟨q', -, rfl⟩ | ⟨q', hq', rfl⟩)
      · exact absurd hq (notMem_empty q)
      · exact absurd hq (notMem_empty q)
      · exact (Height.down_neg q.2).trans (Height.up_pos q'.2)
      · exact absurd hq' (notMem_empty q')
    · show Prod.map id Height.up '' K₂.1.1 ∪ Prod.map id Height.down '' K₁.1.1 =
        (Prod.map id Height.up '' (∅ : Set (S × ℝ)) ∪ Prod.map id Height.down '' K₁.1.1) ∪
          (Prod.map id Height.up '' K₂.1.1 ∪ Prod.map id Height.down '' (∅ : Set (S × ℝ)))
      rw [image_empty, image_empty, empty_union, union_empty, union_comm]
  let g : (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ →* B :=
    { toFun := fun c => Quot.lift f hiso c.unop
      map_one' := hone _ rfl
      map_mul' := fun a b => by
        induction a using MulOpposite.rec' with | _ a =>
        induction b using MulOpposite.rec' with | _ b =>
        induction a using Quot.ind with | _ a =>
        induction b using Quot.ind with | _ b =>
        exact hstack a b }
  refine ⟨MonoidAlgebra.lift k B _ g, fun K => MonoidAlgebra.lift_of g _, fun F hF => ?_⟩
  refine (Equiv.symm_apply_eq (MonoidAlgebra.lift k B
    (StatedTangle.Class I (I.boundary S) Unit)ᵐᵒᵖ)).1 (MonoidHom.ext fun c => ?_)
  induction c using MulOpposite.rec' with | _ c =>
  induction c using Quot.ind with | _ K =>
  exact hF K

end General

/-! ### An arc of an ideal triangle -/

section Arc

/-- **An arc of the ideal triangle.**  The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of
its right edge is a closed disc without three boundary points; its boundary edges are the left
edge and the two parts of the right edge below and above the removed point.  The vertical
ribbon of half-width `1/4` at the height `0` over the segment `y = 1` of the strip is a framed
link; its ends are the two vertical segments over the points `(0, 1)` of the left edge and
`(1, 1)` of the upper right edge.  Its basis element in the framed link algebra over the
complex numbers is not a scalar multiple of the unit. -/
theorem exists_mk_arc_idealTriangle :
    ∃ K : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface) Unit,
      (∀ q : BigonTriangle.surface × ℝ, q ∈ K.1.1 ↔
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4) ∧
      (∀ q : BigonTriangle.surface × ℝ, q ∈ K.1.2 () ↔
        (((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∨ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4) ∧
      ∀ c : ℂ, FramedLinkAlgebra.mk ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface ℂ K ≠
        c • (1 : FramedLinkAlgebra ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface ℂ) := by
  have hb : ∀ q : BigonTriangle.surface × ℝ,
      q ∈ (BigonTriangle.arcTangle 1 fun _ => ()).1.1 ↔
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4 := fun q => by
    rw [BigonTriangle.mem_arcTangle_bands]
    simp
  refine ⟨BigonTriangle.arcTangle 1 fun _ => (), hb, fun q => ?_, fun c =>
    mk_ne_smul_one ℂ ?_ c⟩
  · rw [BigonTriangle.mem_arcTangle_ends, show (![0, 1] : Fin 2 → ℝ) 1 = 1 from rfl]
    tauto
  · have hmem : ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), (1 : ℝ)) ∈
        BigonTriangle.surface :=
      (BigonTriangle.mem_surface_iff _).2 fun h => absurd h zero_ne_one
    exact ⟨(⟨_, hmem⟩, 0), (hb _).2 ⟨rfl, by norm_num⟩⟩

/-- **The first factor lies below, and the order of the factors matters.**  In the ideal
triangle of the preceding test let `K₀` and `K₁` be the vertical ribbons at the height `0` over
the segments `y = 0` and `y = 1`: both begin on the left edge, `K₀` ends on the lower and `K₁`
on the upper right edge.  Let `U` be the framed link made of `K₀` and of `K₁` raised to the
height `1`.  Then `[K₀] [K₁] = [U]`, and `[K₁] [K₀] ≠ [U]`: in `[K₁] [K₀]` the ribbon over
`y = 0` is the upper one, and no isotopy changes the order of the heights of two ends over the
left edge.  So the algebra is not commutative. -/
theorem exists_mk_mul_mk_ne_idealTriangle :
    ∃ K₀ K₁ U : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary BigonTriangle.surface) Unit,
      FramedLinkAlgebra.mk ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface ℂ K₀ *
          FramedLinkAlgebra.mk ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface ℂ K₁ =
        FramedLinkAlgebra.mk ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface ℂ U ∧
      FramedLinkAlgebra.mk ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface ℂ K₁ *
          FramedLinkAlgebra.mk ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface ℂ K₀ ≠
        FramedLinkAlgebra.mk ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface ℂ U ∧
      (∀ q : BigonTriangle.surface × ℝ, q ∈ K₀.1.1 ↔
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧ |q.2| ≤ 1 / 4) ∧
      (∀ q : BigonTriangle.surface × ℝ, q ∈ K₁.1.1 ↔
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2| ≤ 1 / 4) ∧
      (∀ q : BigonTriangle.surface × ℝ, q ∈ U.1.1 ↔
        (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 0 ∧ |q.2| ≤ 1 / 4 ∨
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = 1 ∧ |q.2 - 1| ≤ 1 / 4) := by
  set σ : Fin 2 → Bool → Unit := fun _ _ => () with hσ
  have hflat : ((BigonTriangle.arcTangle 1 (σ 1)).stack
      (BigonTriangle.arcTangle 0 (σ 0))).IsotopicB
        (BigonTriangle.pairTangle ![0, 1] Bigon.separated_flat₂ ![0, 1] σ) :=
    BigonTriangle.isotopic_stack_arcTangle σ Bigon.separated_flat₂ (k₁ := 1) (k₂ := 0)
      (by decide) rfl rfl
  have htwist : ((BigonTriangle.arcTangle 0 (σ 0)).stack
      (BigonTriangle.arcTangle 1 (σ 1))).IsotopicB
        (BigonTriangle.pairTangle ![1, 0] Bigon.separated_twist₂ ![1, 0] σ) :=
    BigonTriangle.isotopic_stack_arcTangle σ Bigon.separated_twist₂ (k₁ := 0) (k₂ := 1)
      (by decide) rfl rfl
  refine ⟨BigonTriangle.arcTangle 0 (σ 0), BigonTriangle.arcTangle 1 (σ 1),
    BigonTriangle.pairTangle ![0, 1] Bigon.separated_flat₂ ![0, 1] σ, ?_, fun h => ?_,
    fun q => ?_, fun q => ?_, fun q => ?_⟩
  · rw [mk_mul_mk ℂ _ _ ((BigonTriangle.arcTangle 1 (σ 1)).stack
      (BigonTriangle.arcTangle 0 (σ 0))) rfl]
    exact mk_eq_mk_of_isotopic ℂ hflat
  · rw [mk_mul_mk ℂ _ _ ((BigonTriangle.arcTangle 0 (σ 0)).stack
      (BigonTriangle.arcTangle 1 (σ 1))) rfl, mk_eq_mk_iff] at h
    exact BigonTriangle.not_eqvGen_pairTangle Bigon.separated_flat₂ Bigon.separated_twist₂
      ![0, 1] ![1, 0] σ σ (by norm_num) (by norm_num)
      (h.symm.trans _ _ _ (Relation.EqvGen.rel _ _ htwist))
  · rw [BigonTriangle.mem_arcTangle_bands]
    simp
  · rw [BigonTriangle.mem_arcTangle_bands]
    simp
  · rw [BigonTriangle.mem_pairTangle_bands]
    simp [Fin.exists_fin_two]

end Arc

/-! ### The Kauffman skein algebra is a quotient -/

section Quotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (k : Type*) [CommRing k] (A : kˣ)

/-- **The Kauffman skein algebra is a quotient of the framed link algebra.**  For an oriented
surface there is a surjective homomorphism of algebras from the framed link algebra to the
Kauffman skein algebra `Skein.BonahonWongSkeinAlgebra` which sends the basis element of each
framed link to its class.  It kills the element `[K₁] - A⁻¹ [K₀] - A [K∞]` of every Kauffman
triple and the element `[K ⊔ O] + (A² + A⁻²) [K]` of every union of a link with a trivial
loop. -/
theorem exists_algHom_bonahonWongSkeinAlgebra :
    ∃ π : FramedLinkAlgebra I S k →ₐ[k] BonahonWongSkeinAlgebra o k A,
      (∀ K : StatedTangle I (I.boundary S) Unit,
        π (FramedLinkAlgebra.mk I S k K) = BonahonWongSkeinAlgebra.mk o k A K) ∧
      Function.Surjective π ∧
      (∀ K₁ Kinf K₀ : StatedTangle I (I.boundary S) Unit,
        StatedTangle.IsSkeinTriple o K₁ Kinf K₀ →
          π (FramedLinkAlgebra.mk I S k K₁ - ((A⁻¹ : kˣ) : k) • FramedLinkAlgebra.mk I S k K₀ -
            (A : k) • FramedLinkAlgebra.mk I S k Kinf) = 0) ∧
      ∀ K K' : StatedTangle I (I.boundary S) Unit, StatedTangle.IsTrivialLoopUnion o K K' →
        π (FramedLinkAlgebra.mk I S k K' +
          ((A : k) ^ 2 + ((A⁻¹ : kˣ) : k) ^ 2) • FramedLinkAlgebra.mk I S k K) = 0 := by
  obtain ⟨π, hπ, -⟩ := existsUnique_algHom (I := I) (S := S) k
    (BonahonWongSkeinAlgebra.mk o k A)
    (fun K K' h => BonahonWongSkeinAlgebraSanity.mk_eq_mk_of_isotopic o k A h)
    (fun K₀ hK₀ =>
      (BonahonWongSkeinAlgebraSanity.one_eq_mk_and_algebraMap_eq o k A K₀ hK₀ 0).1.symm)
    (fun K₁ K₂ U h hU =>
      (BonahonWongSkeinAlgebraSanity.mk_mul_mk_of_below o k A K₁ K₂ U h hU fun l => by
        rw [StatedTangle.ends_eq_inter_boundary, StatedTangle.ends_eq_inter_boundary,
          StatedTangle.ends_eq_inter_boundary, hU, union_inter_distrib_right]).symm)
  refine ⟨π, hπ, fun y => ?_, fun K₁ Kinf K₀ h => ?_, fun K K' h => ?_⟩
  · have hy : y ∈ Submodule.span k (Set.range (BonahonWongSkeinAlgebra.mk o k A)) := by
      rw [BonahonWongSkeinAlgebraSanity.span_range_mk_eq_top]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨K, rfl⟩ := hy
      exact ⟨_, hπ K⟩
    | zero => exact ⟨0, map_zero π⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨x₁, rfl⟩ := h₁
      obtain ⟨x₂, rfl⟩ := h₂
      exact ⟨x₁ + x₂, map_add π x₁ x₂⟩
    | smul r y _ h₁ =>
      obtain ⟨x, rfl⟩ := h₁
      exact ⟨r • x, map_smul π r x⟩
  · rw [map_sub, map_sub, map_smul, map_smul, hπ, hπ, hπ,
      BonahonWongSkeinAlgebraSanity.mk_eq_of_kauffmanTriple o k A h, add_sub_cancel_left,
      sub_self]
  · rw [map_add, map_smul, hπ, hπ,
      BonahonWongSkeinAlgebraSanity.mk_eq_of_isTrivialLoopUnion o k A h, neg_add_cancel]

end Quotient

/-! ### The trivial loop -/

section Loop

/-- **The trivial loop of the half-plane is not a scalar.**  The closed half-plane is a closed
disc without one boundary point.  The flat annulus at height `0` between two closed curves
around its interior point `(1, 0)` is a framed link without ends.  Its basis element in the
framed link algebra over the complex numbers is not a scalar multiple of the unit, while its
class in the Kauffman skein algebra is `-(A² + A⁻²)` times the unit: the quotient map of the
preceding test is not injective. -/
theorem exists_mk_trivialLoop_halfPlane :
    ∃ O : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) Unit,
      O.1.1 = {q | q.2 = 0 ∧ ∃ u : ℝ, q.1.1 0 = Real.exp u ∧
        1 ≤ u * u + q.1.1 1 * q.1.1 1 ∧ u * u + q.1.1 1 * q.1.1 1 ≤ 4} ∧
      (∀ c : ℂ, FramedLinkAlgebra.mk (𝓡∂ 2) (EuclideanHalfSpace 2) ℂ O ≠
        c • (1 : FramedLinkAlgebra (𝓡∂ 2) (EuclideanHalfSpace 2) ℂ)) ∧
      ∀ A : ℂˣ, BonahonWongSkeinAlgebra.mk HalfPlaneBand.halfPlaneOrientation ℂ A O =
        -(((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) •
          (1 : BonahonWongSkeinAlgebra HalfPlaneBand.halfPlaneOrientation ℂ A)) := by
  refine ⟨unknot _ Unit, unknot_bands _ Unit, fun c => mk_ne_smul_one ℂ ?_ c, fun A =>
    BonahonWongSkeinAlgebraSanity.mk_eq_of_isTrivialLoopUnion
      HalfPlaneBand.halfPlaneOrientation ℂ A (isTrivialLoopUnion_unknot _ Unit)⟩
  rw [unknot_bands]
  refine ⟨(⟨!₂[Real.exp 1, 0], by simp [(Real.exp_pos 1).le]⟩, 0), rfl, 1, rfl, ?_, ?_⟩ <;>
    norm_num

end Loop

end

end Skein.FramedLinkAlgebraSanity
