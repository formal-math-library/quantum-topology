/-
Tests for the action of the mapping class group on the curve graph.
-/
import Canon.Surface.CurveGraph.MappingClassAction
import Canon.Surface.CurveGraph.Sanity
import Canon.Lemmas.FurtherTheory.CurveGraphRotation
import Canon.Lemmas.Surface.FlatTorusExample
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Mathlib.LinearAlgebra.Determinant

/-!
# Tests for `Surface.curveGraphAction`

The class of a homeomorphism sends the class of a curve to the class of its image, and mapping
classes act as automorphisms of the graph, in the order of composition.  On the torus translations
act trivially, the quarter turn exchanges meridian and longitude, and a map of order six shows
that classes go to images and not to preimages.  The stabiliser of the meridian is infinite and
so is the orbit of the longitude: the powers of the shear carry it to different vertices.  On the
sphere with five punctures, where `3 g - 3 + n = 2`, the half turn exchanges the ends of an edge,
and so keeps their distance one, and the quarter rotation moves the circle around two punctures
to its image, which is not isotopic to its preimage.  The elliptic involution of the torus is
no trivial class and fixes meridian and longitude.
-/

namespace Surface.MappingClassActionSanity

open Manifold Set FlatTorusExample
open scoped Manifold ContDiff

noncomputable section

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] (o : Manifold.Orientation (𝓡 2) S)

/-- The value on a class of curves. -/
theorem curveGraphAction_mk (φ : homeoGroup o (∅ : Set S)) {C : Set S}
    (hC : IsEssentialCurve C) :
    curveGraphAction o (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) (EssentialCurveClass.mk C hC) =
      EssentialCurveClass.mk (φ.1 '' C) (hC.image φ.1) :=
  rfl

/-- The action restricts that of the homeomorphisms. -/
theorem curveGraphAction_eq_map (φ : homeoGroup o (∅ : Set S)) :
    curveGraphAction o (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = curveGraphMap S φ.1 :=
  rfl

/-- Mapping classes carry adjacent classes to adjacent classes. -/
theorem adj_curveGraphAction (f : HomeoMod o (∅ : Set S)) (a b : EssentialCurveClass S) :
    (curveGraph S).Adj (curveGraphAction o f a) (curveGraphAction o f b) ↔
      (curveGraph S).Adj a b :=
  (curveGraphAction o f).map_rel_iff'

/-- The mapping class group acts by isometries of the path metric of the curve graph. -/
theorem dist_curveGraphAction (f : HomeoMod o (∅ : Set S)) (a b : EssentialCurveClass S) :
    (curveGraph S).dist (curveGraphAction o f a) (curveGraphAction o f b) =
      (curveGraph S).dist a b := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective f
  exact CurveGraphSanity.dist_curveGraphMap φ.1 a b

/-- Isotopic homeomorphisms act equally: the value on a class depends on the mapping class
alone. -/
theorem mk_image_eq_mk_image (φ ψ : homeoGroup o (∅ : Set S))
    (h : (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = QuotientGroup.mk ψ) {C : Set S}
    (hC : IsEssentialCurve C) :
    EssentialCurveClass.mk (φ.1 '' C) (hC.image φ.1) =
      EssentialCurveClass.mk (ψ.1 '' C) (hC.image ψ.1) := by
  rw [← curveGraphAction_mk o φ hC, h, curveGraphAction_mk]

/-- The mapping classes that carry a vertex `a` to a vertex `b` form the left coset `g₀ Fix(a)`
of any one of them. -/
theorem setOf_curveGraphAction_eq (a b : EssentialCurveClass S) (g₀ : HomeoMod o (∅ : Set S))
    (h₀ : curveGraphAction o g₀ a = b) :
    {g : HomeoMod o (∅ : Set S) | curveGraphAction o g a = b} =
      (fun h => g₀ * h) '' {h | curveGraphAction o h a = a} := by
  ext g
  refine ⟨fun hg => ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left g₀ g⟩, ?_⟩
  · show curveGraphAction o (g₀⁻¹ * g) a = a
    rw [map_mul, RelIso.mul_apply, show curveGraphAction o g a = b from hg, ← h₀,
      ← RelIso.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  · rintro ⟨h, hh, rfl⟩
    show curveGraphAction o (g₀ * h) a = b
    rw [map_mul, RelIso.mul_apply, show curveGraphAction o h a = a from hh, h₀]

/-- A mapping class with a representative that maps a curve onto itself fixes its vertex. -/
theorem curveGraphAction_mk_eq_self (φ : homeoGroup o (∅ : Set S)) {C : Set S}
    (hC : IsEssentialCurve C) (h : φ.1 '' C = C) :
    curveGraphAction o (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) (EssentialCurveClass.mk C hC) =
      EssentialCurveClass.mk C hC :=
  Subtype.ext (congrArg (Quot.mk _) (Subtype.ext h))

/-- The inverse class sends the class of a curve to the class of its preimage. -/
theorem curveGraphAction_inv_mk (φ : homeoGroup o (∅ : Set S)) {C : Set S}
    (hC : IsEssentialCurve C) :
    curveGraphAction o (QuotientGroup.mk φ : HomeoMod o (∅ : Set S))⁻¹
        (EssentialCurveClass.mk C hC) =
      EssentialCurveClass.mk (φ.1.symm '' C) (hC.image φ.1.symm) :=
  rfl

/-- The action is by the automorphism of any representative. -/
theorem curveGraphAction_eq_curveGraphAut (f : HomeoMod o (∅ : Set S)) :
    curveGraphAction o f = HomeoMod.curveGraphAut o f :=
  rfl

end General

/-- The meridian of the flat torus is essential. -/
theorem isEssentialCurve_meridian : IsEssentialCurve meridian := by
  have h := CurveGraphSanity.isEssentialCurve_meridian.image toCircles.symm
  rwa [toCircles.image_symm] at h

/-- The longitude of the flat torus is essential. -/
theorem isEssentialCurve_longitude : IsEssentialCurve longitude := by
  have h := CurveGraphSanity.isEssentialCurve_longitude.image toCircles.symm
  rwa [toCircles.image_symm] at h

/-- The vertex of the meridian. -/
def meridianClass : EssentialCurveClass (FlatTorus 2) :=
  EssentialCurveClass.mk meridian isEssentialCurve_meridian

/-- The vertex of the longitude. -/
def longitudeClass : EssentialCurveClass (FlatTorus 2) :=
  EssentialCurveClass.mk longitude isEssentialCurve_longitude

/-- Translations are isotopic to the identity. -/
theorem mk_translation (a : FlatTorus 2) :
    (QuotientGroup.mk (translation a) :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) = 1 := by
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective a
  refine (QuotientGroup.eq_one_iff _).2 (Homeomorph.IsotopicThrough.symm
    (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p : unitInterval × FlatTorus 2 =>
      FlatTorus.proj ((p.1 : ℝ) • y) + p.2, ?_⟩, fun x => ?_, fun x => ?_, fun t =>
      ⟨_, (translation (FlatTorus.proj ((t : ℝ) • y))).2, fun x => rfl⟩⟩))
  · exact ((FlatTorus.continuous_proj (d := 2)).comp (by fun_prop)).add continuous_snd
  · show FlatTorus.proj (((0 : unitInterval) : ℝ) • y) + x = x
    simp [FlatTorus.proj_zero]
  · show FlatTorus.proj (((1 : unitInterval) : ℝ) • y) + x = FlatTorus.proj y + x
    simp

/-- Translations act trivially. -/
theorem curveGraphAction_translation (a : FlatTorus 2) :
    curveGraphAction (FlatTorus.orientation 2)
      (QuotientGroup.mk (translation a) :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) = 1 := by
  rw [mk_translation, map_one]

/-- The quarter turn sends the meridian to the longitude. -/
theorem curveGraphAction_quarterTurn :
    curveGraphAction (FlatTorus.orientation 2)
      (QuotientGroup.mk quarterTurn :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
        meridianClass = longitudeClass := by
  rw [meridianClass, curveGraphAction_mk]
  exact Subtype.ext (congrArg (Quot.mk _) (Subtype.ext quarterTurn_image))

/-- Meridian and longitude are different vertices. -/
theorem meridianClass_ne_longitudeClass : meridianClass ≠ longitudeClass := fun h =>
  not_isotopicB_meridian_longitude ((CurveGraphSanity.mk_eq_mk_iff _ _).1 h)

/-- The quarter turn is not isotopic to the identity. -/
theorem mk_quarterTurn_ne_one :
    (QuotientGroup.mk quarterTurn :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) ≠ 1 := fun h =>
  meridianClass_ne_longitudeClass (by
    rw [← curveGraphAction_quarterTurn, h, map_one]
    rfl)

/-- The action is nontrivial. -/
theorem curveGraphAction_ne_one : curveGraphAction (FlatTorus.orientation 2) ≠ 1 := fun h =>
  meridianClass_ne_longitudeClass (by
    rw [← curveGraphAction_quarterTurn, h]
    rfl)

/-- The linear map of order six sends the meridian to the longitude. -/
theorem curveGraphAction_sixthTurn :
    curveGraphAction (FlatTorus.orientation 2)
      (QuotientGroup.mk sixthTurn :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
        meridianClass = longitudeClass := by
  rw [meridianClass, curveGraphAction_mk]
  exact Subtype.ext (congrArg (Quot.mk _) (Subtype.ext sixthTurn_image))

/-- The action is by images, not by preimages: the linear map of order six does not send the
longitude back to the meridian. -/
theorem curveGraphAction_sixthTurn_longitude :
    curveGraphAction (FlatTorus.orientation 2)
      (QuotientGroup.mk sixthTurn :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
        longitudeClass ≠ meridianClass := by
  rw [longitudeClass, curveGraphAction_mk]
  exact fun h => not_isotopicB_sixthTurn_longitude ((CurveGraphSanity.mk_eq_mk_iff _ _).1 h)

/-! ### An infinite stabiliser and an infinite orbit -/

/-- The matrix with rows `(1, 1)` and `(0, 1)`. -/
def shearMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The shear `(x, y) ↦ (x + y, y)` of the torus, a Dehn twist along the meridian. -/
def shear : homeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  member (FlatTorus.matrixDiffeo shearMatrix) (FlatTorus.preserves_matrixDiffeo shearMatrix)

/-- The powers of the shear. -/
theorem shear_pow_apply (n : ℕ) (p : FlatTorus 2) :
    (shear ^ n).1 p 0 = p 0 + n • p 1 ∧ (shear ^ n).1 p 1 = p 1 := by
  induction n with
  | zero => exact ⟨by rw [zero_nsmul, add_zero]; rfl, rfl⟩
  | succ n ih =>
    have hp : (shear ^ (n + 1)).1 p = shear.1 ((shear ^ n).1 p) := by
      rw [pow_succ']
      rfl
    have hs : ∀ q : FlatTorus 2, shear.1 q 0 = q 0 + q 1 ∧ shear.1 q 1 = q 1 := fun q =>
      ⟨show ∑ j, shearMatrix.1 0 j • q j = _ by simp [shearMatrix, Fin.sum_univ_two],
        show ∑ j, shearMatrix.1 1 j • q j = _ by simp [shearMatrix, Fin.sum_univ_two]⟩
    rw [hp, (hs _).1, (hs _).2, ih.1, ih.2, succ_nsmul, add_assoc]
    exact ⟨rfl, rfl⟩

/-- The powers of the shear fix the meridian. -/
theorem curveGraphAction_shear_pow_meridian (n : ℕ) :
    curveGraphAction (FlatTorus.orientation 2)
      (QuotientGroup.mk (shear ^ n) :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
        meridianClass = meridianClass := by
  rw [meridianClass, curveGraphAction_mk]
  refine Subtype.ext (congrArg (Quot.mk _) (Subtype.ext ?_))
  show (shear ^ n).1 '' meridian = meridian
  ext q
  refine ⟨fun ⟨p, hp, e⟩ => mem_meridian.2 (by
    rw [← e, (shear_pow_apply n p).2, mem_meridian.1 hp]), fun hq => ?_⟩
  obtain ⟨p, rfl⟩ := (shear ^ n).1.surjective q
  exact ⟨p, mem_meridian.2 (by rw [← (shear_pow_apply n p).2, mem_meridian.1 hq]), rfl⟩

/-- Different powers of the shear carry the longitude to curves in different classes. -/
theorem injective_shear_pow_longitude :
    Function.Injective fun n : ℕ => curveGraphAction (FlatTorus.orientation 2)
      (QuotientGroup.mk (shear ^ n) :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) longitudeClass := by
  intro m n h
  have hm := curveGraphAction_mk (FlatTorus.orientation 2) (shear ^ m) isEssentialCurve_longitude
  have hn := curveGraphAction_mk (FlatTorus.orientation 2) (shear ^ n) isEssentialCurve_longitude
  have hiso := ((CurveGraphSanity.mk_eq_mk_iff _ _).1 (hm.symm.trans (h.trans hn))).image toCircles
  have hcirc : ∀ (k : ℕ) (p : FlatTorus 2),
      (toCircles ((shear ^ k).1 p)).1 = (toCircles p).1 * (toCircles p).2 ^ k ∧
        (toCircles ((shear ^ k).1 p)).2 = (toCircles p).2 := fun k p => by
    refine ⟨?_, ?_⟩
    · show AddCircle.homeomorphCircle one_ne_zero ((shear ^ k).1 p 0) =
        AddCircle.homeomorphCircle one_ne_zero (p 0) *
          AddCircle.homeomorphCircle one_ne_zero (p 1) ^ k
      rw [(shear_pow_apply k p).1]
      simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
        AddCircle.toCircle_nsmul]
    · show AddCircle.homeomorphCircle one_ne_zero ((shear ^ k).1 p 1) = _
      rw [(shear_pow_apply k p).2]
      rfl
  let γ : C(Circle, Circle × Circle) := ⟨fun z => (z ^ (m : ℤ), z), by fun_prop⟩
  obtain ⟨δ, hδ, hhom⟩ := hiso.exists_homotopic γ fun z => by
    refine ⟨_, ⟨toCircles.symm (1, z), ?_, rfl⟩, ?_⟩
    · show (toCircles (toCircles.symm (1, z))).1 = 1
      rw [toCircles.apply_symm_apply]
    · refine Prod.ext ?_ ?_
      · rw [(hcirc m _).1, toCircles.apply_symm_apply]
        simp [γ]
      · rw [(hcirc m _).2, toCircles.apply_symm_apply]
        rfl
  have hδ' : ∀ z, (δ z).1 = (δ z).2 ^ (n : ℤ) := fun z => by
    obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ := hδ z
    have hp : (toCircles p).1 = 1 := hp
    rw [← e, (hcirc n p).1, (hcirc n p).2, hp, one_mul, zpow_natCast]
  let fst : C(Circle × Circle, Circle) := ⟨Prod.fst, continuous_fst⟩
  let snd : C(Circle × Circle, Circle) := ⟨Prod.snd, continuous_snd⟩
  have h1 : Circle.degree (fst.comp δ) = m := by
    rw [← Circle.degree_zpow (m : ℤ)]
    exact (Circle.degree_eq_of_homotopic
      (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl fst) hhom)).symm
  have h2 : Circle.degree (snd.comp δ) = 1 := by
    rw [← Circle.degree_id]
    exact (Circle.degree_eq_of_homotopic
      (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl snd) hhom)).symm
  have h3 := Circle.degree_zpow_mul_zpow (snd.comp δ) (snd.comp δ) (n : ℤ) 0
  rw [h2] at h3
  simp only [mul_one, add_zero] at h3
  have h4 : Circle.degree (fst.comp δ) = n := by
    refine Eq.trans (congrArg Circle.degree (ContinuousMap.ext fun z => ?_)) h3
    show (δ z).1 = _
    rw [hδ']
    simp [snd]
  exact_mod_cast h1.symm.trans h4

/-- Products act by composition, the right factor first: the shear after the quarter turn moves
the meridian to another class than the quarter turn after the shear does. -/
theorem curveGraphAction_mul_order :
    curveGraphAction (FlatTorus.orientation 2)
        ((QuotientGroup.mk shear :
          HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))
            * QuotientGroup.mk quarterTurn)
        meridianClass ≠ longitudeClass ∧
      curveGraphAction (FlatTorus.orientation 2)
        ((QuotientGroup.mk quarterTurn :
          HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) * QuotientGroup.mk shear)
        meridianClass = longitudeClass := by
  refine ⟨fun h => one_ne_zero (injective_shear_pow_longitude (a₁ := 1) (a₂ := 0) ?_), ?_⟩
  · rw [map_mul] at h
    have hq := curveGraphAction_quarterTurn
    simp only [RelIso.mul_apply, hq] at h
    simp only [pow_one, pow_zero, QuotientGroup.mk_one, map_one]
    exact h
  · rw [map_mul]
    have hs := curveGraphAction_shear_pow_meridian 1
    rw [pow_one] at hs
    simp only [RelIso.mul_apply, hs]
    exact curveGraphAction_quarterTurn

/-- The stabiliser of the meridian is infinite. -/
theorem infinite_stabilizer_meridian :
    {f : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) |
      curveGraphAction (FlatTorus.orientation 2) f meridianClass = meridianClass}.Infinite := by
  refine infinite_of_injective_forall_mem (f := fun n : ℕ => (QuotientGroup.mk (shear ^ n) :
    HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)))) (fun m n h => ?_)
    curveGraphAction_shear_pow_meridian
  refine injective_shear_pow_longitude ?_
  exact congrArg (fun f : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) =>
    curveGraphAction (FlatTorus.orientation 2) f longitudeClass) h

/-- The orbit of the longitude is infinite. -/
theorem infinite_orbit_longitude :
    (range fun f : HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) =>
      curveGraphAction (FlatTorus.orientation 2) f longitudeClass).Infinite :=
  (infinite_range_of_injective injective_shear_pow_longitude).mono
    (range_subset_iff.2 fun _ => mem_range_self _)

/-- The shear carries the longitude to the curve of slope `1`, as the Dehn twist along a curve
`a` carries a curve `b` that crosses it once to the curve of class `a + b`. -/
theorem curveGraphAction_shear_longitude :
    curveGraphAction (FlatTorus.orientation 2)
      (QuotientGroup.mk shear :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) longitudeClass =
    EssentialCurveClass.mk (toCircles.symm '' {p | p.2 = p.1})
      (CurveGraphSanity.isEssentialCurve_diagonal.image toCircles.symm) := by
  rw [longitudeClass, curveGraphAction_mk]
  refine Subtype.ext (congrArg (Quot.mk _) (Subtype.ext ?_))
  show shear.1 '' longitude = toCircles.symm '' {p : Circle × Circle | p.2 = p.1}
  have hs : ∀ q : FlatTorus 2, shear.1 q 0 = q 0 + q 1 ∧ shear.1 q 1 = q 1 := fun q => by
    simpa using shear_pow_apply 1 q
  have hd : ∀ q : FlatTorus 2, (toCircles q).2 = (toCircles q).1 ↔ q 1 = q 0 := fun q =>
    (AddCircle.homeomorphCircle one_ne_zero).injective.eq_iff
  ext q
  rw [toCircles.image_symm, mem_preimage, mem_ofPred_eq, hd]
  refine ⟨fun ⟨p, hp, e⟩ => ?_, fun hq => ?_⟩
  · rw [← e, (hs p).1, (hs p).2, mem_longitude.1 hp, zero_add]
  · obtain ⟨p, rfl⟩ := shear.1.surjective q
    refine ⟨p, mem_longitude.2 ?_, rfl⟩
    rw [(hs p).1, (hs p).2] at hq
    exact right_eq_add.1 hq

/-! ### The elliptic involution -/

/-- The elliptic involution `(x, y) ↦ (-x, -y)` of the torus, the square of the quarter turn, is
not isotopic to the identity, and yet it fixes meridian and longitude. -/
theorem curveGraphAction_ellipticInvolution :
    (QuotientGroup.mk (quarterTurn * quarterTurn) :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) ≠ 1 ∧
      curveGraphAction (FlatTorus.orientation 2)
        (QuotientGroup.mk (quarterTurn * quarterTurn) :
        HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) meridianClass = meridianClass ∧
      curveGraphAction (FlatTorus.orientation 2)
        (QuotientGroup.mk (quarterTurn * quarterTurn) :
        HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) longitudeClass =
          longitudeClass := by
  have hq : ∀ p : FlatTorus 2, quarterTurn.1 p 0 = -(p 1) ∧ quarterTurn.1 p 1 = p 0 := fun p =>
    ⟨show ∑ j, quarterMatrix.1 0 j • p j = _ by simp [quarterMatrix, Fin.sum_univ_two],
      show ∑ j, quarterMatrix.1 1 j • p j = _ by simp [quarterMatrix, Fin.sum_univ_two]⟩
  have hn : ∀ (p : FlatTorus 2) (i : Fin 2), (quarterTurn * quarterTurn).1 p i = -(p i) := by
    intro p i
    show quarterTurn.1 (quarterTurn.1 p) i = -(p i)
    fin_cases i
    · exact (hq _).1.trans (congrArg Neg.neg (hq p).2)
    · exact (hq _).2.trans (hq p).1
  refine ⟨fun h => ?_, ?_, ?_⟩
  · obtain ⟨F, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1
      (Homeomorph.mem_isotopicToOne.1 ((QuotientGroup.eq_one_iff _).1 h))
    let γ : C(Circle, FlatTorus 2) :=
      ⟨fun z => toCircles.symm (z, 1), by fun_prop⟩
    let fst : C(FlatTorus 2, Circle) := ⟨fun p => (toCircles p).1, by fun_prop⟩
    have hdeg := Circle.degree_eq_of_homotopic
      (ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl fst)
        (⟨{ toFun := fun q => F (q.1, γ q.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun z => h0 (γ z)
            map_one_left := fun z => h1 (γ z) }⟩ :
          (⟨fun z => (quarterTurn * quarterTurn).1 (γ z), by fun_prop⟩ :
            C(Circle, FlatTorus 2)).Homotopic γ))
    have e1 : fst.comp γ = ContinuousMap.id Circle := ContinuousMap.ext fun z => by
      show (toCircles (toCircles.symm (z, 1))).1 = z
      rw [toCircles.apply_symm_apply]
    have e2 : fst.comp ⟨fun z => (quarterTurn * quarterTurn).1 (γ z), by fun_prop⟩ =
        (⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow _⟩ : C(Circle, Circle)) :=
      ContinuousMap.ext fun z => by
        show AddCircle.homeomorphCircle one_ne_zero ((quarterTurn * quarterTurn).1 (γ z) 0) =
          z ^ (-1 : ℤ)
        rw [hn, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_neg,
          ← AddCircle.homeomorphCircle_apply one_ne_zero, zpow_neg_one]
        exact congrArg Inv.inv (DFunLike.congr_fun e1 z)
    rw [e1, e2, Circle.degree_zpow, Circle.degree_id] at hdeg
    norm_num at hdeg
  · rw [meridianClass]
    refine curveGraphAction_mk_eq_self _ _ _ ?_
    ext q
    refine ⟨fun ⟨p, hp, e⟩ => mem_meridian.2 (by rw [← e, hn, mem_meridian.1 hp, neg_zero]),
      fun h => ?_⟩
    obtain ⟨p, rfl⟩ := (quarterTurn * quarterTurn).1.surjective q
    exact ⟨p, mem_meridian.2 (neg_eq_zero.1 ((hn p 1).symm.trans (mem_meridian.1 h))), rfl⟩
  · rw [longitudeClass]
    refine curveGraphAction_mk_eq_self _ _ _ ?_
    ext q
    refine ⟨fun ⟨p, hp, e⟩ => mem_longitude.2 (by rw [← e, hn, mem_longitude.1 hp, neg_zero]),
      fun h => ?_⟩
    obtain ⟨p, rfl⟩ := (quarterTurn * quarterTurn).1.surjective q
    exact ⟨p, mem_longitude.2 (neg_eq_zero.1 ((hn p 0).symm.trans (mem_longitude.1 h))), rfl⟩

/-! ### The sphere with five punctures -/

open CurveGraphSanity (Five negation negation_image roundCurve)

/-- The coordinates of the plane. -/
def planeCoord : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  (Complex.orthonormalBasisOneI.repr.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ).toHomeomorph

/-- The plane without the four points `±1`, `±3` as an open submanifold of the plane. -/
def fivePlane : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨planeCoord ⁻¹' Five, by
    have h : IsOpen Five := by
      simpa using CurveGraphSanity.finite_compl_five.isClosed.isOpen_compl
    exact h.preimage planeCoord.continuous⟩

/-- The submanifold is the example of the curve graph tests. -/
def toFive : ↥fivePlane ≃ₜ ↥Five :=
  planeCoord.subtype fun _ => Iff.rfl

/-- It is a surface of genus zero with five punctures, so `3 g - 3 + n = 2`. -/
theorem exists_isPuncturedSurface_fivePlane :
    ∃ ι : ↥fivePlane → standard 0, IsPuncturedSurface ι 0 5 := by
  obtain ⟨ι, hι⟩ := CurveGraphSanity.exists_isPuncturedSurface_five
  exact ⟨_, (PuncturedSanity.isPuncturedSurface_comp_homeomorph_iff toFive ι 0 5).2 hι⟩

/-- The orientation of the plane. -/
def planeOrientation : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
  Manifold.Orientation.ofModel (𝓡 2) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation

/-- The half turn of the example. -/
def halfTurn : ↥fivePlane ≃ₜ ↥fivePlane :=
  (toFive.trans negation).trans toFive.symm

/-- The half turn is negation. -/
theorem coe_halfTurn (x : ↥fivePlane) :
    (halfTurn x : EuclideanSpace ℝ (Fin 2)) = -(x : EuclideanSpace ℝ (Fin 2)) := by
  show planeCoord.symm (-(planeCoord x.1)) = -x.1
  refine (planeCoord.symm_apply_eq).2 ?_
  exact (map_neg
    (Complex.orthonormalBasisOneI.repr.symm : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) x.1).symm

/-- The half turn preserves the orientation of the plane. -/
theorem halfTurn_mem :
    halfTurn ∈ homeoGroup (planeOrientation.restrictOpens fivePlane) (∅ : Set ↥fivePlane) := by
  have hneg : ContMDiff (𝓡 2) (𝓡 2) ∞ fun y : EuclideanSpace ℝ (Fin 2) => -y :=
    contDiff_neg.contMDiff
  have hd : ∀ x, MDifferentiableAt (𝓡 2) (𝓡 2) halfTurn x := fun x => by
    have hsub : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : ↥fivePlane → EuclideanSpace ℝ (Fin 2)) :=
      contMDiff_subtype_val
    have heq : Subtype.val ∘ halfTurn = (fun y : EuclideanSpace ℝ (Fin 2) => -y) ∘ Subtype.val :=
      funext coe_halfTurn
    have this : ContMDiff (𝓡 2) (𝓡 2) ∞ halfTurn :=
      (ContMDiff.subtypeVal_comp_iff fivePlane _).1 (heq ▸ hneg.comp hsub)
    exact this.mdifferentiableAt (by simp)
  have hp : ∀ x, planeOrientation.PreservesAt planeOrientation
      (fun y : EuclideanSpace ℝ (Fin 2) => -y) x := fun x => by
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => -y)
        (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) x := (hasFDerivAt_id x).neg
    have hdet : (0 : ℝ) < LinearMap.det ((LinearEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      have e : ((LinearEquiv.neg ℝ :
          EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
          (-1 : ℝ) • LinearMap.id := by
        ext v
        simp
      rw [e, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
      norm_num
    have hmap := (_root_.Orientation.map_eq_iff_det_pos
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
      (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Fintype.card_fin _)).2 hdet
    refine ⟨(LinearEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)), fun v => ?_,
      (Manifold.Orientation.reindex_finCongr_self _ _).trans hmap⟩
    rw [mfderiv_eq_fderiv, hf.fderiv]
    rfl
  refine ⟨Manifold.Orientation.homeomorphPreserves_of_mdifferentiableAt (fun x _ => hd x)
    fun x _ => Manifold.Orientation.preserves_restrictOpens_of_comp coe_halfTurn hd
      (fun y _ => (hneg.mdifferentiableAt (by simp))) (fun y _ => hp y) x,
    fun x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx, image_empty _⟩

/-- The mapping class of the half turn. -/
def halfTurnClass : HomeoMod (planeOrientation.restrictOpens fivePlane) (∅ : Set ↥fivePlane) :=
  QuotientGroup.mk (⟨halfTurn, halfTurn_mem⟩ :
    homeoGroup (planeOrientation.restrictOpens fivePlane) (∅ : Set ↥fivePlane))

/-- The class of the circle around the punctures `1` and `3`. -/
def rightVertex : EssentialCurveClass ↥fivePlane :=
  EssentialCurveClass.mk _ (CurveGraphSanity.isEssentialCurve_right_pair.image toFive.symm)

/-- The class of the circle around the punctures `-1` and `-3`. -/
def leftVertex : EssentialCurveClass ↥fivePlane :=
  EssentialCurveClass.mk _ ((CurveGraphSanity.isEssentialCurve_left (r := 3 / 2) (by norm_num)
    (by norm_num)).image toFive.symm)

/-- The two vertices span an edge. -/
theorem adj_rightVertex_leftVertex : (curveGraph ↥fivePlane).Adj rightVertex leftVertex := by
  refine ⟨fun h => ?_, _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, CurveGraphSanity.disjoint_right_left.image
    toFive.symm.injective.injOn (subset_univ _) (subset_univ _)⟩
  have h' := ((CurveGraphSanity.mk_eq_mk_iff _ _).1 h).image toFive
  simp only [image_image, toFive.apply_symm_apply, image_id'] at h'
  exact CurveGraphSanity.rightClass_ne_leftClass ((CurveGraphSanity.mk_eq_mk_iff _ _).2 h')

/-- The half turn exchanges the two ends of the edge. -/
theorem curveGraphAction_halfTurn :
    curveGraphAction (planeOrientation.restrictOpens fivePlane) halfTurnClass rightVertex =
        leftVertex ∧
      curveGraphAction (planeOrientation.restrictOpens fivePlane) halfTurnClass leftVertex =
        rightVertex := by
  have key : ∀ c : ℂ, halfTurn '' (toFive.symm '' roundCurve c (3 / 2)) =
      toFive.symm '' roundCurve (-c) (3 / 2) := fun c => by
    rw [← negation_image c]
    simp [halfTurn, image_image]
  refine ⟨?_, ?_⟩ <;> rw [halfTurnClass, rightVertex, leftVertex, curveGraphAction_mk] <;>
    refine Subtype.ext (congrArg (Quot.mk _) (Subtype.ext ?_))
  · exact key 2
  · exact (key (-2)).trans (by rw [neg_neg])

/-- The half turn keeps the distance one of the two ends of the edge. -/
theorem dist_curveGraphAction_halfTurn :
    (curveGraph ↥fivePlane).dist
      (curveGraphAction (planeOrientation.restrictOpens fivePlane) halfTurnClass rightVertex)
      (curveGraphAction (planeOrientation.restrictOpens fivePlane) halfTurnClass leftVertex) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.2 ((adj_curveGraphAction _ _ _ _).2 adj_rightVertex_leftVertex)

/-! ### The quarter rotation of the sphere with five punctures -/

open FurtherTheory.CurveGraphRotation in
/-- The surface of the rotation is a sphere with five punctures, so `3 g - 3 + n = 2`. -/
theorem exists_isPuncturedSurface_rotation :
    ∃ ι : ↥surface → standard 0, IsPuncturedSurface ι 0 5 := by
  classical
  obtain ⟨ι, hι, -⟩ := PuncturedSanity.exists_isPuncturedSurface_plane
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph
  let V : Finset (EuclideanSpace ℝ (Fin 2)) :=
    ({1, Complex.I, -1, -Complex.I} : Finset ℂ).image e
  have hcard : V.card = 4 := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      norm_num [Complex.ext_iff]
  have h5 := PuncturedSanity.IsPuncturedSurface.compl_finset hι V
  rw [hcard] at h5
  have hmem : ∀ z : ℂ, z ∈ cornersᶜ ↔ e z ∉ V := fun z => by
    simp [corners, V, e.injective.eq_iff]
  exact ⟨_, (PuncturedSanity.isPuncturedSurface_comp_homeomorph_iff
    (toPlane.trans (e.subtype hmem)) _ 0 5).2 h5⟩

open FurtherTheory.CurveGraphRotation in
/-- The rotation `z ↦ i z` of the plane without `±1`, `±i`, which permutes the punctures, sends
the circle around `1` and `i` to the circle around `i` and `-1`. -/
theorem curveGraphAction_rotation :
    curveGraphAction orientation
        (QuotientGroup.mk (⟨rotation, rotation_mem⟩ : homeoGroup orientation (∅ : Set ↥surface)) :
          HomeoMod orientation (∅ : Set ↥surface))
        (EssentialCurveClass.mk (curve centre) isEssentialCurve_centre) =
      EssentialCurveClass.mk (curve (Complex.I * centre)) isEssentialCurve_next := by
  rw [curveGraphAction_mk]
  exact Subtype.ext (congrArg (Quot.mk _) (Subtype.ext (rotation_image centre)))

open FurtherTheory.CurveGraphRotation in
/-- That vertex differs from the vertex it came from and from the circle around `-i` and `1`, the
class of the preimage. -/
theorem rotation_vertices_ne :
    EssentialCurveClass.mk (curve (Complex.I * centre)) isEssentialCurve_next ≠
        EssentialCurveClass.mk (curve centre) isEssentialCurve_centre ∧
      EssentialCurveClass.mk (curve (Complex.I * centre)) isEssentialCurve_next ≠
        EssentialCurveClass.mk (curve (-Complex.I * centre)) isEssentialCurve_previous :=
  ⟨fun h => not_isotopicB_next.1 ((CurveGraphSanity.mk_eq_mk_iff _ _).1 h),
    fun h => not_isotopicB_next.2 ((CurveGraphSanity.mk_eq_mk_iff _ _).1 h)⟩

/-- The linear map of order six of the torus moves the longitude to its image, which is not the
meridian, its preimage. -/
theorem curveGraphAut_sixthTurn_longitude :
    HomeoMod.curveGraphAut (FlatTorus.orientation 2)
      (QuotientGroup.mk sixthTurn :
      HomeoMod (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) longitudeClass ≠ meridianClass :=
  curveGraphAction_sixthTurn_longitude

open FurtherTheory.CurveGraphRotation in
/-- A representative moves curves to images: the rotation takes the circle around `1` and `i` to
that around `i` and `-1`, and not to that around `-i` and `1`. -/
theorem curveGraphAut_rotation :
    HomeoMod.curveGraphAut orientation
        (QuotientGroup.mk (⟨rotation, rotation_mem⟩ : homeoGroup orientation (∅ : Set ↥surface)) :
          HomeoMod orientation (∅ : Set ↥surface))
        (EssentialCurveClass.mk (curve centre) isEssentialCurve_centre) =
      EssentialCurveClass.mk (curve (Complex.I * centre)) isEssentialCurve_next :=
  curveGraphAction_rotation

end

end Surface.MappingClassActionSanity
