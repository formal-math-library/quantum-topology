import Canon.Published3.Manifold3.ProductFibration
import Canon.Lemmas.FundamentalGroup.CircleMapDegree
import Canon.Lemmas.Links3.Manifold3.DiscNeighbourhood
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Manifold3.FibredTube
import Canon.Manifold3.Models.SeifertSolidTorus

/-!
# Tests for the product Seifert fibration

* A surface `F`, possibly with boundary, whose product with the circle is orientable, has exactly
  one product fibration on `F × S¹`; so has every orientable surface, and the torus.
* The fibres are the circles `{x} × S¹`, and the space of fibres is `F`.
* All fibres are regular: every fibre has a trivially fibred solid torus as a neighbourhood, over
  an interior point of `F` it is the core of one, and every fibred solid torus in the product
  fibration has multiplicity 1.
* The solid torus: the product fibration is the one of type `(0, 1)`. The fibrations of the types
  `(1, 1)` and `(1, 2)` are none.
-/

namespace Published3

open Manifold3 Set Metric Topology
open scoped Manifold

variable {F : Type*} [TopologicalSpace F]

/-- Property. The fibres of the product fibration are the circles `{x} × S¹`, for the points `x`
of the surface. -/
theorem isProductFibration_iff_classes (S : SeifertFibration (F × Circle)) :
    IsProductFibration S ↔ S.fibres.classes = {c | ∃ x : F, c = {x} ×ˢ univ} := by
  constructor
  · intro hS
    have h : ∀ x : F × Circle, {y | S.fibres y x} = {x.1} ×ˢ univ := fun x => by
      ext y
      rw [mem_prod, mem_singleton_iff]
      exact ⟨fun hy => ⟨(hS y x).1 hy, mem_univ _⟩, fun hy => (hS y x).2 hy.1⟩
    ext c
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, h x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x, 1), (h (x, 1)).symm⟩
  · intro hS x y
    rw [Setoid.rel_iff_exists_classes, hS]
    constructor
    · rintro ⟨-, ⟨z, rfl⟩, hx, hy⟩
      exact hx.1.trans hy.1.symm
    · exact fun h => ⟨{x.1} ×ˢ univ, ⟨x.1, rfl⟩, ⟨rfl, mem_univ _⟩, ⟨h.symm, mem_univ _⟩⟩

/-- Property. The space `F × S¹` has at most one product fibration. -/
theorem IsProductFibration.eq {S T : SeifertFibration (F × Circle)} (hS : IsProductFibration S)
    (hT : IsProductFibration T) : S = T := by
  have h : S.fibres = T.fibres := Setoid.ext fun x y => (hS x y).trans (hT x y).symm
  cases S
  cases T
  cases h
  rfl

/-- Example. Let `F` be a surface, possibly with boundary, whose product with the circle is an
orientable 3-manifold. Then `F × S¹` has exactly one product fibration. -/
theorem existsUnique_isProductFibration [ChartedSpace (EuclideanHalfSpace 2) F]
    (h : IsOrientableManifold (F × Circle)) :
    ∃! S : SeifertFibration (F × Circle), IsProductFibration S := by
  refine ⟨SeifertFibration.ofLocalModels h (Setoid.ker Prod.fst) fun x => ?_, fun _ _ => Iff.rfl,
    fun T hT => hT.eq fun _ _ => Iff.rfl⟩
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_disc_mem_nhds x.1
  obtain ⟨g, -, hg⟩ := exists_solidTorus_over_disc e
  refine ⟨Prod.fst ⁻¹' D, 0, 1, g, ?_, fun a ha b hab => ?_, isCoprime_zero_left.2 isUnit_one,
    one_ne_zero, hg⟩
  · refine mem_nhdsSet_iff_forall.mpr fun y hy => continuous_fst.continuousAt.preimage_mem_nhds ?_
    rw [show y.1 = x.1 from hy]
    exact hD
  · rw [mem_preimage, ← show a.1 = b.1 from hab]
    exact ha

/-- Example. The product `F × S¹` of an orientable surface `F`, possibly with boundary, with the
circle has exactly one product fibration. -/
theorem existsUnique_isProductFibration_of_isOrientable [T2Space F] [SecondCountableTopology F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) 1 F]
    (h : Manifold.IsOrientableB (𝓡∂ 2) F) :
    ∃! S : SeifertFibration (F × Circle), IsProductFibration S :=
  existsUnique_isProductFibration
    ((isOrientableManifold_circle_prod h).of_homeomorph (Homeomorph.prodComm Circle F))

/-- Property. The space of fibres of the product fibration is the surface: sending a fibre
`{x} × S¹` to `x` is a homeomorphism. -/
theorem IsProductFibration.exists_homeomorph_quotient {S : SeifertFibration (F × Circle)}
    (hS : IsProductFibration S) :
    ∃ e : Quotient S.fibres ≃ₜ F, ∀ x, e (Quotient.mk S.fibres x) = x.1 := by
  have hker : S.fibres = Setoid.ker Prod.fst := Setoid.ext hS
  have hq : IsQuotientMap (⟨Prod.fst, continuous_fst⟩ : C(F × Circle, F)) :=
    isOpenMap_fst.isQuotientMap continuous_fst Prod.fst_surjective
  rw [hker]
  exact ⟨hq.homeomorph, fun _ => rfl⟩

/-- Property. All fibres of the product fibration are regular: each has a neighbourhood, a union
of fibres, that is a solid torus with the trivial fibration by the circles `{z} × S¹`. This holds
for the fibres on the boundary too. -/
theorem IsProductFibration.exists_trivial_nhds [ChartedSpace (EuclideanHalfSpace 2) F]
    {S : SeifertFibration (F × Circle)} (hS : IsProductFibration S) :
    ∀ c ∈ S.fibres.classes, ∃ (N : Set (F × Circle)) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ c ∧ (∀ d ∈ S.fibres.classes, (d ∩ N).Nonempty → d ⊆ N) ∧
        Setoid.comap Subtype.val S.fibres = Setoid.comap e (fibredSolidTorus 0 1) := by
  rintro c ⟨x, rfl⟩
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_disc_mem_nhds x.1
  obtain ⟨g, -, hg⟩ := exists_solidTorus_over_disc e
  refine ⟨Prod.fst ⁻¹' D, g, ?_, saturated_iff.2 fun a ha b hab => ?_,
    Setoid.ext fun a b => (hS a b).trans (hg a b)⟩
  · refine mem_nhdsSet_iff_forall.mpr fun y hy => continuous_fst.continuousAt.preimage_mem_nhds ?_
    rw [(hS y x).1 hy]
    exact hD
  · rw [mem_preimage, ← (hS a b).1 hab]
    exact ha

/-- Property. Over a point `x` of the surface off the boundary, the fibre `{x} × S¹` of the product
fibration is the core of a fibred solid torus of multiplicity 1. -/
theorem IsProductFibration.exists_fibredTube [ChartedSpace (EuclideanHalfSpace 2) F]
    {S : SeifertFibration (F × Circle)} (hS : IsProductFibration S) {x : F}
    (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ V : S.FibredTube, V.core = {x} ×ˢ univ ∧ V.α = 1 := by
  obtain ⟨D, hD, e, he⟩ := exists_disc_centred hx
  obtain ⟨g, hg, hrel⟩ := exists_solidTorus_over_disc e
  have : T2Space (F × Circle) := S.isOrientableManifold.1
  have hcore : (fun a => (g.symm a).1) '' {a | (a.1 : ℂ) = 0} = {x} ×ˢ univ := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(he ⟨(g.symm a).1.1, (g.symm a).2⟩).1 ?_, mem_univ _⟩
      have h := congrArg (fun b => (b.1 : ℂ)) (hg (g.symm a))
      rw [g.apply_symm_apply] at h
      exact h.symm.trans ha
    · rintro ⟨hy, -⟩
      have hyD : y ∈ (Prod.fst ⁻¹' D : Set (F × Circle)) := by
        rw [mem_preimage, mem_singleton_iff.1 hy]
        exact mem_of_mem_nhds hD
      refine ⟨g ⟨y, hyD⟩, ?_, congrArg Subtype.val (g.symm_apply_apply ⟨y, hyD⟩)⟩
      rw [hg]
      exact (he _).2 hy
  have hrange : range (fun a => (g.symm a).1) = Prod.fst ⁻¹' D := by
    rw [range_comp' Subtype.val g.symm, g.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  exact ⟨{
    toFun := fun a => (g.symm a).1
    p := 0
    α := 1
    isClosedEmbedding := (continuous_subtype_val.comp g.symm.continuous).isClosedEmbedding
      (Subtype.val_injective.comp g.symm.injective)
    isCoprime := isCoprime_zero_left.2 isUnit_one
    α_pos := one_pos
    comap_fibres := Setoid.ext fun a b => by
      rw [Setoid.comap_rel, hS, hrel, g.apply_symm_apply, g.apply_symm_apply]
    mem_range_of_rel := fun a b hab ha => by
      rw [hrange, mem_preimage] at ha ⊢
      rwa [← (hS a b).1 hab]
    range_mem_nhdsSet := by
      rw [hcore, hrange]
      refine mem_nhdsSet_iff_forall.mpr fun y hy =>
        continuous_fst.continuousAt.preimage_mem_nhds ?_
      rw [mem_singleton_iff.1 hy.1]
      exact hD }, hcore, rfl⟩

/-- Property. The product fibration has no exceptional fibres: every fibred solid torus in it has
multiplicity 1. -/
theorem IsProductFibration.multiplicity_eq_one {S : SeifertFibration (F × Circle)}
    (hS : IsProductFibration S) (V : S.FibredTube) : V.α = 1 := by
  have hrel : ∀ a b, (V.toFun a).1 = (V.toFun b).1 ↔ fibredSolidTorus V.p V.α a b := fun a b => by
    rw [← V.comap_fibres]
    exact (hS _ _).symm
  -- the curves that run round the fibres over a radius of the disc
  let c : unitInterval × Circle → closedBall (0 : ℂ) 1 × Circle := fun t =>
    (⟨(t.1 : ℂ) * ((t.2 ^ V.p : Circle) : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg t.1.2.1]
      exact t.1.2.2⟩, t.2 ^ (V.α : ℤ))
  have hc : Continuous c := by
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.mul ?_ ?_) _)
      ((continuous_zpow _).comp continuous_snd)
    · exact Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    · have hpow : Continuous fun w : Circle => w ^ V.p := continuous_zpow V.p
      exact continuous_subtype_val.comp (hpow.comp continuous_snd)
  let G : C(unitInterval × Circle, Circle) :=
    ⟨fun t => (V.toFun (c t)).2, continuous_snd.comp (V.isClosedEmbedding.continuous.comp hc)⟩
  let γ : C(Circle, Circle) :=
    ⟨fun w => (V.toFun (⟨0, mem_closedBall_self zero_le_one⟩, w)).2,
      continuous_snd.comp (V.isClosedEmbedding.continuous.comp (by fun_prop))⟩
  have hG : ContinuousMap.Homotopic (γ.comp ⟨fun θ => θ ^ (V.α : ℤ), continuous_zpow _⟩)
      ⟨fun θ => G (1, θ), by fun_prop⟩ := by
    refine ⟨⟨G, fun θ => ?_, fun _ => rfl⟩⟩
    change (V.toFun (c (0, θ))).2 = (V.toFun (_, θ ^ (V.α : ℤ))).2
    congr 2
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((0 : ℝ) : ℂ) * _ = 0
    rw [Complex.ofReal_zero, zero_mul]
  -- a fibre over the rim of the disc is mapped to the circle one-to-one
  have hinj : Function.Injective fun θ => G (1, θ) := by
    intro θ η h
    have h1 : (V.toFun (c (1, θ))).1 = (V.toFun (c (1, η))).1 := by
      rw [hrel]
      refine ⟨η / θ, ?_, ?_⟩
      · change ((1 : ℝ) : ℂ) * _ = _ * (((1 : ℝ) : ℂ) * _)
        rw [Complex.ofReal_one, one_mul, one_mul, ← Circle.coe_mul, div_zpow, div_mul_cancel]
      · change η ^ (V.α : ℤ) = (η / θ) ^ (V.α : ℤ) * θ ^ (V.α : ℤ)
        rw [div_zpow, div_mul_cancel]
    have h2 : c (1, θ) = c (1, η) := V.isClosedEmbedding.injective (Prod.ext h1 h)
    have h3 : θ ^ V.p = η ^ V.p := by
      have h4 : ((1 : ℝ) : ℂ) * ((θ ^ V.p : Circle) : ℂ) =
          ((1 : ℝ) : ℂ) * ((η ^ V.p : Circle) : ℂ) :=
        congrArg (fun a : closedBall (0 : ℂ) 1 × Circle => (a.1 : ℂ)) h2
      rw [Complex.ofReal_one, one_mul, one_mul] at h4
      exact Circle.coe_injective h4
    have h5 : θ ^ (V.α : ℤ) = η ^ (V.α : ℤ) := congrArg Prod.snd h2
    obtain ⟨a, b, hab⟩ := V.isCoprime
    rw [← zpow_one θ, ← zpow_one η, ← hab, zpow_add, zpow_add, mul_comm a, mul_comm b, zpow_mul,
      zpow_mul, zpow_mul, zpow_mul, h3, h5]
  have hdeg := Circle.degree_eq_of_homotopic hG
  rw [Circle.degree_comp, Circle.degree_zpow] at hdeg
  have hunit : IsUnit (V.α : ℤ) := by
    refine isUnit_of_dvd_unit ⟨_, hdeg.symm.trans (mul_comm _ _)⟩ (Int.isUnit_iff.2 ?_)
    exact Circle.degree_eq_one_or_neg_one_of_injective _ hinj
  exact Int.natAbs_of_isUnit hunit

/-- Value. On the solid torus the product fibration is the fibred solid torus of type `(0, 1)`. -/
theorem isProductFibration_solidTorus_iff
    (S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle)) :
    IsProductFibration S ↔ S.fibres = fibredSolidTorus 0 1 := by
  have h : ∀ x y : closedBall (0 : ℂ) 1 × Circle, fibredSolidTorus 0 1 x y ↔ x.1 = y.1 := by
    intro x y
    constructor
    · rintro ⟨θ, h, -⟩
      rw [zpow_zero, Circle.coe_one, one_mul] at h
      exact (Subtype.ext h).symm
    · intro h
      refine ⟨y.2 / x.2, ?_, ?_⟩
      · rw [h, zpow_zero, Circle.coe_one, one_mul]
      · rw [zpow_one, div_mul_cancel]
  exact ⟨fun hS => Setoid.ext fun x y => (hS x y).trans (h x y).symm, fun hS x y => by rw [hS, h]⟩

/-- The fibred solid torus of type `(p, q)` as a Seifert fibration. -/
theorem exists_seifertFibration_fibredSolidTorus {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus p q :=
  ⟨SeifertFibration.ofLocalModels isOrientableManifold_solidTorus (fibredSolidTorus p q) fun _ =>
    ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ _ _ => mem_univ _, hpq, hq,
      fun _ _ => Iff.rfl⟩, rfl⟩

/-- Example. The solid torus has a product fibration. -/
theorem exists_isProductFibration_solidTorus :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), IsProductFibration S := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_fibredSolidTorus (p := 0) (q := 1)
    (isCoprime_zero_left.2 isUnit_one) one_ne_zero
  exact ⟨S, (isProductFibration_solidTorus_iff S).2 hS⟩

/-- Non-example. The fibration of the solid torus of type `(1, 1)`, by the circles
`{(θ z, θ w)}`, is not the product fibration, although a homeomorphism of the solid torus carries
it to the product fibration. -/
theorem exists_not_isProductFibration_one_one :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle),
      S.fibres = fibredSolidTorus 1 1 ∧ ¬ IsProductFibration S ∧
      ∃ h : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
        ∀ x y, S.fibres x y ↔ (h x).1 = (h y).1 := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_fibredSolidTorus (p := 1) (q := 1) isCoprime_one_left
    one_ne_zero
  obtain ⟨T, hT⟩ := exists_isProductFibration_solidTorus
  refine ⟨S, hS, fun h => ?_, solidTorusTwist (-1), fun x y => ?_⟩
  · have h1 : S.fibres (⟨1, by simp⟩, 1) (⟨-1, by simp⟩, -1) := by
      rw [hS]
      exact ⟨-1, by simp, by simp⟩
    have h2 : (1 : ℂ) = -1 := congrArg Subtype.val ((h _ _).1 h1)
    norm_num at h2
  · rw [← hT, (isProductFibration_solidTorus_iff T).1 hT, hS, ← Setoid.comap_rel]
    have h := comap_solidTorusTwist 1 1 (-1)
    rw [show (1 : ℤ) + -1 * 1 = 0 by norm_num] at h
    rw [h]

/-- Non-example. The fibration of the solid torus of type `(1, 2)`, with an exceptional fibre of
multiplicity 2, is not carried to the product fibration by any homeomorphism. -/
theorem exists_not_isProductFibration_one_two :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle),
      S.fibres = fibredSolidTorus 1 2 ∧
      ∀ h : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
        ¬ ∀ x y, S.fibres x y ↔ (h x).1 = (h y).1 := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_fibredSolidTorus (p := 1) (q := 2) isCoprime_one_left
    two_ne_zero
  obtain ⟨T, hT⟩ := exists_isProductFibration_solidTorus
  refine ⟨S, hS, fun h hh => ?_⟩
  have h2 := hT.multiplicity_eq_one {
    toFun := h
    p := 1
    α := 2
    isClosedEmbedding := h.isClosedEmbedding
    isCoprime := isCoprime_one_left
    α_pos := two_pos
    comap_fibres := Setoid.ext fun x y => by
      rw [Setoid.comap_rel, hT, ← hh, hS]
    mem_range_of_rel := fun x y _ _ => h.surjective y
    range_mem_nhdsSet := by
      rw [h.surjective.range_eq]
      exact Filter.univ_mem }
  exact absurd h2 (by norm_num)

/-- Example. The open solid torus `ℂ × S¹` has exactly one product fibration. -/
theorem existsUnique_isProductFibration_openSolidTorus :
    ∃! S : SeifertFibration (ℂ × Circle), IsProductFibration S := by
  let e := (Complex.orthonormalBasisOneI.repr.toHomeomorph.trans
    (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) 1).toHomeomorph).symm
  let _ : ChartedSpace (EuclideanHalfSpace 2) ℂ := e.isLocalHomeomorph.chartedSpace e.surjective
  exact existsUnique_isProductFibration isOrientableManifold_complex_prod_circle

/-- Example. The 3-torus has exactly one product fibration over the 2-torus. -/
theorem existsUnique_isProductFibration_torus3 :
    ∃! S : SeifertFibration ((Circle × Circle) × Circle), IsProductFibration S := by
  let e := Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm
  let _ : ChartedSpace (EuclideanHalfSpace 2) (Circle × Circle) :=
    e.isLocalHomeomorph.chartedSpace e.surjective
  exact existsUnique_isProductFibration isOrientableManifold_torus3

end Published3
