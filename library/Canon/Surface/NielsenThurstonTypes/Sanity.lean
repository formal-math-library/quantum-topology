/-
Tests for periodic and reducible mapping classes and essential multicurves.
-/
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.CurveGraph.Sanity
import Canon.Surface.PseudoAnosovClass.Sanity
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Surface.CurveGraph.CopiesOfCurve
import Canon.Lemmas.Surface.CurveGraph.MulticurvePeriodic
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.FlatTorusExample
import Canon.Lemmas.Surface.PeripheralSimpleDiagram
import Canon.Lemmas.Topology.TorusAnosov

/-!
# Tests for the Nielsen–Thurston types

On the torus the meridian is an essential multicurve, and no essential multicurve of the torus
has two members; the empty set is none, nor are two curves that meet, nor, in the punctured
plane, a circle around the puncture.  The quarter turn is periodic and the identity is periodic
and reducible.  The Dehn twist along the meridian is reducible.  The class of the matrix with
rows `(2, 1)` and `(1, 1)`, which is pseudo-Anosov, is neither periodic nor reducible.  In the
plane less four points the two circles around disjoint pairs of them form an essential
multicurve.
-/

namespace Surface.NielsenThurstonTypesSanity

open Manifold Set FlatTorusExample PseudoAnosovClassSanity MeasuredFoliationSanity
open scoped Manifold

noncomputable section

/-- The meridian of the flat torus is essential. -/
theorem isEssentialCurve_meridian : IsEssentialCurve meridian := by
  have h := CurveGraphSanity.isEssentialCurve_meridian.image toCircles.symm
  rwa [Homeomorph.image_symm] at h

/-- The meridian alone is an essential multicurve. -/
theorem isEssentialMulticurve_meridian :
    IsEssentialMulticurve ({meridian} : Set (Set (FlatTorus 2))) :=
  ⟨singleton_nonempty _, finite_singleton _, fun _ hC => hC ▸ isEssentialCurve_meridian,
    pairwise_singleton _ _⟩

/-- The empty family is no essential multicurve. -/
theorem not_isEssentialMulticurve_empty :
    ¬ IsEssentialMulticurve (∅ : Set (Set (FlatTorus 2))) :=
  fun h => not_nonempty_empty h.1

/-- Value: an essential multicurve of the torus has one member only, disjoint essential curves
being parallel there. -/
theorem subsingleton_of_isEssentialMulticurve (𝒞 : Set (Set (FlatTorus 2)))
    (h : IsEssentialMulticurve 𝒞) : 𝒞.Subsingleton := by
  intro C hC D hD
  by_contra hne
  obtain ⟨hdisj, hiso⟩ := h.2.2.2 hC hD hne
  apply hiso
  have hC' := (h.2.2.1 C hC).image toCircles
  have hD' := (h.2.2.1 D hD).image toCircles
  have := (IsotopicB.of_ambientIsotopic
    (ambientIsotopic_torus_of_disjoint hC'.1 hC'.2.1 hD'.1 hD'.2.1
      ((disjoint_image_iff toCircles.injective).2 hdisj))).image toCircles.symm
  simpa [image_image] using this

/-- Non-example: a circle around a puncture is peripheral, so it is no multicurve. -/
theorem not_isEssentialMulticurve_unitCircle :
    ¬ IsEssentialMulticurve
      ({{z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1}} : Set (Set {z : ℂ // z ≠ 0})) :=
  fun h => (h.2.2.1 _ rfl).2.2 (isPeripheralLoop_punctured_plane_sphere one_pos)

/-- Non-example: infinitely many copies of the meridian, one in each of infinitely many tori,
are no essential multicurve. -/
theorem not_isEssentialMulticurve_copies :
    ¬ IsEssentialMulticurve (range fun n : ℕ => Prod.mk n '' meridian) :=
  fun h => (isEssentialCurve_meridian.copies (ι := ℕ)).2.1 h.2.1

/-- Non-example: the meridian and the longitude meet, so they form no multicurve. -/
theorem not_isEssentialMulticurve_meridian_longitude :
    ¬ IsEssentialMulticurve ({meridian, longitude} : Set (Set (FlatTorus 2))) := fun h =>
  disjoint_left.1 (h.2.2.2 (mem_insert _ _) (mem_insert_of_mem _ rfl)
      fun e => not_isotopicB_meridian_longitude (e ▸ IsotopicB.refl _)).1
    (mem_meridian.2 rfl : (0 : FlatTorus 2) ∈ meridian) (mem_longitude.2 rfl)

/-- The class of the quarter turn is periodic. -/
theorem isPeriodicClass_quarterTurn :
    IsPeriodicClass (QuotientGroup.mk quarterTurn :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) := by
  refine ⟨quarterTurn, rfl, 4, by norm_num, ?_⟩
  have hq : ∀ p : FlatTorus 2, quarterTurn.1 p 0 = -(p 1) ∧ quarterTurn.1 p 1 = p 0 := fun p =>
    ⟨show ∑ j, quarterMatrix.1 0 j • p j = _ by simp [quarterMatrix, Fin.sum_univ_two],
      show ∑ j, quarterMatrix.1 1 j • p j = _ by simp [quarterMatrix, Fin.sum_univ_two]⟩
  refine Subtype.ext (Homeomorph.ext fun p => funext fun i => ?_)
  show quarterTurn.1 (quarterTurn.1 (quarterTurn.1 (quarterTurn.1 p))) i = p i
  fin_cases i <;> simp [hq]

/-- A periodic class has finite order. -/
theorem isOfFinOrder_of_isPeriodicClass
    {f : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))} (h : IsPeriodicClass f) :
    IsOfFinOrder f := by
  obtain ⟨φ, rfl, m, hm, e⟩ := h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [← QuotientGroup.mk_pow, e, QuotientGroup.mk_one]⟩

/-- Non-example: the class of the matrix is not periodic. -/
theorem not_isPeriodicClass_cat :
    ¬ IsPeriodicClass (QuotientGroup.mk catMember :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :=
  fun h => not_isOfFinOrder_cat (isOfFinOrder_of_isPeriodicClass h)

/-- The identity class is periodic and reducible. -/
theorem isPeriodicClass_one_and_isReducibleClass_one :
    IsPeriodicClass (1 : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) ∧
      IsReducibleClass (1 : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :=
  ⟨⟨1, rfl, 1, le_rfl, one_pow 1⟩, 1, rfl, {meridian}, isEssentialMulticurve_meridian, by
    rw [sUnion_singleton, OneMemClass.coe_one]
    exact (show (1 : FlatTorus 2 ≃ₜ FlatTorus 2) '' meridian = meridian from image_id _).symm ▸
      IsotopicB.refl _⟩

/-- The class of the Dehn twist along the meridian is reducible. -/
theorem isReducibleClass_twist :
    IsReducibleClass (QuotientGroup.mk twist :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :=
  ⟨twist, rfl, {meridian}, isEssentialMulticurve_meridian, by
    rw [sUnion_singleton, twist_image_meridian]
    exact IsotopicB.refl _⟩

/-- In circle coordinates the matrix map is the monomial map of the matrix. -/
theorem toCircles_catMember (p : FlatTorus 2) :
    toCircles (catMember.1 p) = Torus.monomialMap catMatrix.1 (toCircles p) := by
  have h0 : catMember.1 p 0 = (2 : ℤ) • p 0 + (1 : ℤ) • p 1 :=
    show ∑ j, catMatrix.1 0 j • p j = _ by simp [catMatrix, Fin.sum_univ_two]
  have h1 : catMember.1 p 1 = (1 : ℤ) • p 0 + (1 : ℤ) • p 1 :=
    show ∑ j, catMatrix.1 1 j • p j = _ by simp [catMatrix, Fin.sum_univ_two]
  show (AddCircle.homeomorphCircle one_ne_zero (catMember.1 p 0),
      AddCircle.homeomorphCircle one_ne_zero (catMember.1 p 1)) = _
  have hp : toCircles p = (AddCircle.homeomorphCircle one_ne_zero (p 0),
      AddCircle.homeomorphCircle one_ne_zero (p 1)) := rfl
  rw [Torus.monomialMap_apply, h0, h1, hp]
  simp [catMatrix, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
    AddCircle.toCircle_zsmul]

/-- Non-example: the class of the matrix is not reducible. -/
theorem not_isReducibleClass_cat :
    ¬ IsReducibleClass (QuotientGroup.mk catMember :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) := by
  rintro ⟨φ, hφ, 𝒞, h𝒞, hiso⟩
  obtain ⟨C, rfl⟩ : ∃ C, 𝒞 = {C} :=
    ⟨_, (subsingleton_of_isEssentialMulticurve 𝒞 h𝒞).eq_singleton_of_mem h𝒞.1.some_mem⟩
  rw [sUnion_singleton] at hiso
  have hC := (h𝒞.2.2.1 C rfl).image toCircles
  obtain ⟨γ, hγ, hγr⟩ := hC.1
  obtain ⟨F, hFc, hFe, hF0, hF1⟩ := hiso.image toCircles
  obtain ⟨G, hG0, hG1, -⟩ :=
    Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 hφ)
  let ψ : C(Circle × Circle, Circle × Circle) :=
    ⟨fun x => toCircles (φ.1 (toCircles.symm x)), by fun_prop⟩
  have hψ : ψ.Homotopic (Torus.monomialMap catMatrix.1) := by
    refine ⟨{ toFun := fun q => toCircles (G (q.1, toCircles.symm q.2))
              continuous_toFun := by fun_prop
              map_zero_left := fun x => by simp [hG0, ψ]
              map_one_left := fun x => ?_ }⟩
    simp only [hG1, toCircles_catMember, Homeomorph.apply_symm_apply]
  let γ' : C(Circle, Circle × Circle) := ⟨γ, hγ.continuous⟩
  have hmem : ∀ z, ψ (γ z) ∈ toCircles '' (φ.1 '' C) := fun z => by
    obtain ⟨c, hc, hcz⟩ := hγr ▸ mem_range_self z
    exact ⟨φ.1 c, ⟨c, hc, rfl⟩, by rw [← hcz]; simp [ψ]⟩
  let κ : C(Circle, ↥(toCircles '' (φ.1 '' C))) :=
    ⟨fun z => ⟨ψ (γ z), hmem z⟩, (ψ.continuous.comp hγ.continuous).subtype_mk _⟩
  let γ₁ : C(Circle, Circle × Circle) := ⟨fun z => F (1, κ z), by fun_prop⟩
  have hhom : (ψ.comp γ').Homotopic γ₁ :=
    ⟨{ toFun := fun q => F (q.1, κ q.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => hF0 (κ z)
       map_one_left := fun z => rfl }⟩
  have hψinj : Function.Injective ψ :=
    toCircles.injective.comp (φ.1.injective.comp toCircles.symm.injective)
  have hemb : Topology.IsEmbedding γ₁ := (γ₁.continuous.isClosedEmbedding
    ((hFe 1).injective.comp fun z w hzw =>
      hγ.injective (hψinj (congrArg Subtype.val hzw)))).isEmbedding
  have hrange : range γ = range γ₁ := by
    rw [hγr, ← hF1]
    refine subset_antisymm ?_ (range_subset_iff.2 fun z => mem_range_self (κ z))
    rintro _ ⟨⟨_, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨z, hz⟩ : toCircles c ∈ range γ := hγr ▸ mem_image_of_mem _ hc
    exact ⟨z, congrArg (fun y => F (1, y)) (Subtype.ext (by simp [κ, ψ, hz]))⟩
  obtain ⟨s, hs⟩ := Circle.exists_homeomorph_of_range_eq hγ hemb hrange
  have hcomp : γ₁ = γ'.comp (s : C(Circle, Circle)) := by
    ext z : 1
    exact hs z
  have h1 : Torus.loopClass γ₁ = catMatrix.1.mulVec (Torus.loopClass γ') :=
    (Torus.loopClass_eq_of_homotopic hhom).symm.trans
      (Torus.loopClass_comp_of_homotopic hψ γ')
  have h2 := Torus.loopClass_comp_homeomorph γ' s
  rw [← hcomp, h1] at h2
  have h0 := Matrix.eq_zero_of_pow_mulVec_eq catMatrix.1 (by simp [catMatrix, Matrix.det_fin_two])
    (by simp [catMatrix, Matrix.trace_fin_two]) one_pos (by simpa using h2)
  exact hC.2.1 (IsContractibleCurve.boundsDisk_torus
    ⟨γ', hγ, hγr, Torus.loopClass_eq_zero_iff.1 h0⟩)

/-- Property. A representative of a reducible class carries each curve of its multicurve to a
curve isotopic to one of the multicurve, so it permutes the classes of the curves. -/
theorem exists_permutes_of_isReducibleClass {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)} (h : IsReducibleClass f) :
    ∃ φ : homeoGroup o (∅ : Set S), QuotientGroup.mk φ = f ∧
      ∃ 𝒞 : Set (Set S), IsEssentialMulticurve 𝒞 ∧
        ∀ C ∈ 𝒞, ∃ D ∈ 𝒞, IsotopicB (φ.1 '' C) D := by
  obtain ⟨φ, hφ, 𝒞, h𝒞, hiso⟩ := h
  exact ⟨φ, hφ, 𝒞, h𝒞, fun C hC => h𝒞.exists_isotopicB φ.1 hiso hC⟩

/-- Property. The image of an essential multicurve under a homeomorphism is one. -/
theorem isEssentialMulticurve_image {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {𝒞 : Set (Set S)} (h : IsEssentialMulticurve 𝒞) (e : S ≃ₜ T) :
    IsEssentialMulticurve (image e '' 𝒞) := by
  refine ⟨h.1.image _, h.2.1.image _, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact (h.2.2.1 C hC).image e
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    obtain ⟨hd, hiso⟩ := h.2.2.2 hC hD fun e' => hne (e' ▸ rfl)
    refine ⟨(disjoint_image_iff e.injective).2 hd, fun h' => hiso ?_⟩
    simpa [image_image] using h'.image e.symm

/-- Property. Reducibility is invariant under conjugation. -/
theorem isReducibleClass_conj {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {o : Manifold.Orientation (𝓡 2) S} {f k : HomeoMod o (∅ : Set S)} (h : IsReducibleClass f) :
    IsReducibleClass (k * f * k⁻¹) := by
  obtain ⟨φ, rfl, 𝒞, h𝒞, hiso⟩ := h
  obtain ⟨κ, rfl⟩ := QuotientGroup.mk_surjective k
  refine ⟨κ * φ * κ⁻¹, by simp, _, isEssentialMulticurve_image h𝒞 κ.1, ?_⟩
  have hsU : ⋃₀ (image κ.1 '' 𝒞) = κ.1 '' ⋃₀ 𝒞 := (image_sUnion).symm
  have hcomp : (κ * φ * κ⁻¹).1 '' (κ.1 '' ⋃₀ 𝒞) = κ.1 '' (φ.1 '' ⋃₀ 𝒞) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, image_image]
    refine image_congr fun x _ => ?_
    show κ.1 (φ.1 (κ.1.symm (κ.1 x))) = κ.1 (φ.1 x)
    rw [Homeomorph.symm_apply_apply]
  rw [hsU, hcomp]
  exact hiso.image κ.1

/-- Property. On a surface without boundary, the source's setting, every orientation-preserving
homeomorphism represents a mapping class, the condition on the boundary being empty. -/
theorem mem_homeoGroup_of_boundaryless {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    {o : Manifold.Orientation (𝓡 2) S} {φ : S ≃ₜ S} (h : o.HomeomorphPreserves o φ) :
    φ ∈ homeoGroup o (∅ : Set S) :=
  ⟨h, fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx,
    Set.image_empty _⟩

open CurveGraphSanity in
/-- Example: in the plane without `±1` and `±3` the circles around `1, 3` and around `-1, -3` form
an essential multicurve, so one may have two members. -/
theorem exists_isEssentialMulticurve_ncard_two :
    ∃ 𝒞 : Set (Set ↥(({-3, -1, 1, 3} : Set ℂ)ᶜ)), IsEssentialMulticurve 𝒞 ∧ 𝒞.ncard = 2 := by
  change ∃ 𝒞 : Set (Set ↥Five), IsEssentialMulticurve 𝒞 ∧ 𝒞.ncard = 2
  let R : Set ↥Five := roundCurve 2 (3 / 2)
  let L : Set ↥Five := roundCurve (-2) (3 / 2)
  have hR : IsEssentialCurve R := isEssentialCurve_right_pair
  have hL : IsEssentialCurve L := isEssentialCurve_left (by norm_num) (by norm_num)
  have hiso : ¬ IsotopicB R L := fun h => rightClass_ne_leftClass ((mk_eq_mk_iff hR hL).2 h)
  have hne : R ≠ L := fun h => hiso (h ▸ IsotopicB.refl _)
  refine ⟨{R, L}, ⟨insert_nonempty _ _, toFinite _, ?_, ?_⟩, ncard_pair hne⟩
  · rintro C (rfl | rfl)
    exacts [hR, hL]
  · rintro C (rfl | rfl) D (rfl | rfl) hCD
    exacts [absurd rfl hCD, ⟨disjoint_right_left, hiso⟩,
      ⟨disjoint_right_left.symm, fun h => hiso h.symm⟩, absurd rfl hCD]

/-! ### Two tori exchanged -/

/-- Two tori. -/
abbrev Tori : Type := FlatTorus 2 ⊕ FlatTorus 2

/-- Which of the two tori a point lies on. -/
def side : C(Tori, Bool) :=
  ⟨Sum.isLeft, continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩⟩

/-- A point joined to the other by a path lies on the same torus. -/
theorem side_eq_of_path {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] {p : Z → Tori}
    (hp : Continuous p) (a b : Z) : side (p a) = side (p b) :=
  PreconnectedSpace.constant inferInstance (side.continuous.comp hp) (x := a) (y := b)

/-- The exchange of the two tori. -/
def exchange :
    homeoGroup ((FlatTorus.orientation 2).sum (FlatTorus.orientation 2)) (∅ : Set Tori) :=
  ⟨(Diffeomorph.sumComm (𝓡 2) (FlatTorus 2) (⊤ : ℕ∞) (FlatTorus 2)).toHomeomorph,
    Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt
      (fun x _ => (Diffeomorph.sumComm (𝓡 2) (FlatTorus 2) (⊤ : ℕ∞) (FlatTorus 2)).mdifferentiable
        (by simp) x)
      (fun x _ => Manifold.Orientation.preserves_sumSwap _ _ x),
    fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx,
    Set.image_empty _⟩

/-- A summand embedded in the two tori keeps the meridian essential. -/
theorem isEssentialCurve_image_meridian {j : FlatTorus 2 → Tori} (b : Bool)
    (hj : Topology.IsClosedEmbedding j) (hb : ∀ x, x ∈ range j ↔ side x = b) :
    IsEssentialCurve (j '' meridian) := by
  have hm := isEssentialCurve_meridian
  refine ⟨hm.1.image hj.isEmbedding, ?_, ?_⟩
  · rintro ⟨f, hf, hC⟩
    have hone : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
    have hr : range f ⊆ range j := by
      rintro _ ⟨z, rfl⟩
      refine (hb _).2 ((side_eq_of_path hf.continuous z ⟨1, hone⟩).trans ((hb _).1 ?_))
      exact image_subset_range _ _ (hC ▸ mem_image_of_mem f (show ‖(1 : ℂ)‖ = 1 by simp))
    choose g hg using fun z => hr (mem_range_self z)
    have hfg : f = j ∘ g := funext fun z => (hg z).symm
    refine hm.2.1 ⟨g, hj.isEmbedding.of_comp_iff.1 (hfg ▸ hf), hj.injective.image_injective ?_⟩
    rw [← image_comp, ← hfg, hC]
  · rintro ⟨f, hf, hC⟩
    have hr : range f ⊆ range j := by
      rintro _ ⟨⟨z, hz, hz0⟩, rfl⟩
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      let c : unitInterval → ℝ := fun t => (1 - (t : ℝ)) + (t : ℝ) / ‖z‖
      have hc : ∀ t, 0 < c t ∧ c t * ‖z‖ ≤ 1 := fun t => by
        have h0 := t.2.1
        have h1 := t.2.2
        have he : c t * ‖z‖ = (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) := by
          simp only [c]; field_simp
        refine ⟨pos_of_mul_pos_left ?_ hn.le, ?_⟩ <;> rw [he] <;> nlinarith
      let p : unitInterval → ↥(Metric.closedBall (0 : ℂ) 1 \ {0}) := fun t =>
        ⟨(c t : ℂ) * z, mem_closedBall_zero_iff.2 (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc t).1.le]; exact (hc t).2),
          mul_ne_zero (Complex.ofReal_ne_zero.2 (hc t).1.ne') hz0⟩
      have hp : Continuous p := by fun_prop
      have hp0 : p 0 = ⟨z, hz, hz0⟩ := Subtype.ext (by simp [p, c])
      refine (hb _).2 (hp0 ▸ (side_eq_of_path (hf.continuous.comp hp) 0 1).trans ((hb _).1 ?_))
      refine image_subset_range _ _ (hC ▸ mem_image_of_mem f ?_)
      show ‖(c 1 : ℂ) * z‖ = 1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc 1).1.le]
      simp [c, hn.ne']
    choose g hg using fun z => hr (mem_range_self z)
    have hfg : f = j ∘ g := funext fun z => (hg z).symm
    refine hm.2.2 ⟨g, hj.of_comp_iff.1 (hfg ▸ hf),
      hj.injective.image_injective ?_⟩
    rw [← image_comp, ← hfg, hC]

/-- Example: the class exchanging two tori is reducible, by the two meridians, although its
representatives carry no connected set to an isotopic one: the curves may be permuted. -/
theorem exists_isReducibleClass_permuting :
    ∃ f : HomeoMod ((FlatTorus.orientation 2).sum (FlatTorus.orientation 2))
        (∅ : Set (FlatTorus 2 ⊕ FlatTorus 2)),
      IsReducibleClass f ∧
        ∀ φ : homeoGroup ((FlatTorus.orientation 2).sum (FlatTorus.orientation 2))
            (∅ : Set (FlatTorus 2 ⊕ FlatTorus 2)),
          QuotientGroup.mk φ = f → ∀ C, IsConnected C → ¬ IsotopicB (φ.1 '' C) C := by
  refine ⟨QuotientGroup.mk exchange, ⟨exchange, rfl,
    {Sum.inl '' meridian, Sum.inr '' meridian}, ?_, ?_⟩, ?_⟩
  · have hL := isEssentialCurve_image_meridian (j := Sum.inl) true
      Topology.IsClosedEmbedding.inl (by rintro (x | x) <;> simp [side])
    have hR := isEssentialCurve_image_meridian (j := Sum.inr) false
      Topology.IsClosedEmbedding.inr (by rintro (x | x) <;> simp [side])
    have hiso : ∀ j k : FlatTorus 2 → Tori, (∀ a b, side (j a) ≠ side (k b)) →
        Disjoint (j '' meridian) (k '' meridian) ∧ ¬ IsotopicB (j '' meridian) (k '' meridian) := by
      refine fun j k h => ⟨disjoint_left.2 ?_, ?_⟩
      · rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
        exact h a b (congrArg side e).symm
      · rintro ⟨F, hF, -, hF0, hF1⟩
        obtain ⟨x, hx⟩ : (j '' meridian).Nonempty := ⟨_, mem_image_of_mem j
          (mem_meridian.2 rfl : (0 : FlatTorus 2) ∈ meridian)⟩
        obtain ⟨a, ha', ha⟩ := hx
        obtain ⟨b, -, hb⟩ := hF1.subset (mem_range_self ⟨x, a, ha', ha⟩)
        have := side_eq_of_path (hF.comp (continuous_id.prodMk continuous_const)) 0 1
          (p := fun t => F (t, ⟨x, a, ha', ha⟩))
        rw [hF0, ← hb] at this
        subst ha
        exact h a b this
    refine ⟨insert_nonempty _ _, toFinite _, ?_, ?_⟩
    · rintro C (rfl | rfl)
      exacts [hL, hR]
    · rintro C (rfl | rfl) D (rfl | rfl) hCD
      exacts [absurd rfl hCD, hiso _ _ (by simp [side]), hiso _ _ (by simp [side]), absurd rfl hCD]
  · have h : exchange.1 '' ⋃₀ {Sum.inl '' meridian, Sum.inr '' meridian} =
        ⋃₀ {Sum.inl '' meridian, Sum.inr '' meridian} := by
      rw [sUnion_pair, image_union, image_image, image_image, union_comm]
      rfl
    rw [h]
    exact IsotopicB.refl _
  · rintro φ hφ C hC ⟨F, hF, -, hF0, hF1⟩
    obtain ⟨G, hG0, hG1, -⟩ :=
      Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 hφ)
    obtain ⟨c, hc⟩ := hC.nonempty
    have hφc : side (φ.1 c) = !side c := by
      have h := side_eq_of_path (p := fun t => G (t, c)) (by fun_prop) 0 1
      rw [hG0, hG1] at h
      rw [h]
      rcases c with a | a <;> rfl
    have : PreconnectedSpace C := Subtype.preconnectedSpace hC.isPreconnected
    let x : φ.1 '' C := ⟨φ.1 c, mem_image_of_mem _ hc⟩
    have hd : F (1, x) ∈ C := hF1.subset (mem_range_self x)
    have h1 := side_eq_of_path (p := fun t => F (t, x)) (by fun_prop) 0 1
    rw [hF0] at h1
    have h2 := side_eq_of_path (continuous_subtype_val (p := (· ∈ C))) ⟨c, hc⟩ ⟨_, hd⟩
    rw [hφc, ← h2] at h1
    simp at h1

end

end Surface.NielsenThurstonTypesSanity
