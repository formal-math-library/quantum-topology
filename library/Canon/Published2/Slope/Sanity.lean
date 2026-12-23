/-
Tests for slopes on a torus.
-/
import Canon.Lemmas.Manifold3.SlopeCurve
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Manifold3.SlopeDistance
import Canon.Published2.Slope
import Canon.Surface.CurveClass
import Canon.Surface.TorusCurve.Sanity

/-!
# Tests for slopes on a torus

Two curves have the same slope exactly when they are ambient isotopic, so on a torus the slopes
are the classes of essential curves among all isotopy classes of curves.  The winding numbers of a
curve of slope `p / q` are `(p, q)` up to a common sign; hence different rational numbers give
different slopes, and the slope is the one read off from first homology.  Curves of the slopes
`p / q` and `r / s` meet in at least `|p s - q r|` points.  All slopes are images of the meridian
slope under homeomorphisms.  Among the slopes `p / q` the meridian slope is the one whose curve
bounds a disc in the solid torus.
-/

namespace Published2.SlopeSanity

open Published2.Slope Set Topology
open scoped OnePoint

variable {T : Type*} [TopologicalSpace T]

/-! ### Slopes and curves -/

/-- Two curves have the same slope exactly when they are ambient isotopic. -/
theorem ofCurve_eq_ofCurve_iff {C D : Set T} (hC : Surface.IsEssentialCurve C)
    (hD : Surface.IsEssentialCurve D) :
    ofCurve C hC = ofCurve D hD ↔ Knot.AmbientIsotopic C D :=
  @Quotient.eq _ (isotopySetoid T) ⟨C, hC⟩ ⟨D, hD⟩

/-- Every slope is the slope of an essential simple closed curve. -/
theorem exists_ofCurve (a : Slope T) : ∃ C hC, ofCurve C hC = a :=
  Quotient.inductionOn a fun C => ⟨C.1, C.2, rfl⟩

/-- Link with `Surface.curveSetoid`. On a compact surface the equivalence relation is the isotopy
with compact support of simple closed curves, for the essential ones. -/
theorem isotopySetoid_eq_comap [CompactSpace T] :
    isotopySetoid T = (Surface.curveSetoid T).comap fun C => ⟨C.1, C.2.1⟩ :=
  Setoid.ext fun _ _ => Surface.IsotopicWithCompactSupport.iff_ambientIsotopic.symm

/-- The circles `S¹ × {s}` of the torus are essential. -/
theorem isEssentialCurve_snd_eq (s : Circle) :
    Surface.IsEssentialCurve {x : Circle × Circle | x.2 = s} :=
  ⟨Surface.CurveSystem.isSimpleClosedCurve_torus_snd_eq s, fun h => by
    obtain ⟨e, he⟩ := (Surface.CurveSystem.ambientIsotopic_torus_snd_eq s 1).exists_homeomorph
    exact Surface.not_boundsDisk_torus_meridian
      (he ▸ (Surface.boundsDisk_image_homeomorph e _).2 h),
    Surface.not_isPeripheralLoop_of_compactSpace _⟩

/-- The circles `{s} × S¹` of the torus are essential. -/
theorem isEssentialCurve_fst_eq (s : Circle) :
    Surface.IsEssentialCurve {x : Circle × Circle | x.1 = s} := by
  have h := (isEssentialCurve_snd_eq s).image (Homeomorph.prodComm Circle Circle)
  rwa [(Homeomorph.prodComm Circle Circle).image_eq_preimage_symm] at h

/-- Example and non-example. On the torus the parallel circles `S¹ × {s}` are equivalent, and none
of them is equivalent to the circle `{1} × S¹`. -/
theorem isotopySetoid_torus (s : Circle) :
    isotopySetoid (Circle × Circle) ⟨_, isEssentialCurve_snd_eq s⟩ ⟨_, isEssentialCurve_snd_eq 1⟩ ∧
      ¬ isotopySetoid (Circle × Circle) ⟨_, isEssentialCurve_snd_eq s⟩
        ⟨_, isEssentialCurve_fst_eq 1⟩ :=
  ⟨Surface.CurveSystem.ambientIsotopic_torus_snd_eq s 1,
    Surface.CurveSystem.not_ambientIsotopic_torus_snd_eq_fst_eq s 1⟩

/-- Link with `Surface.CurveClass`. On a compact surface the slopes are the classes of the
essential curves among the isotopy classes of all simple closed curves. -/
theorem ofCurve_eq_iff_curveClass [CompactSpace T] {C D : Set T} (hC : Surface.IsEssentialCurve C)
    (hD : Surface.IsEssentialCurve D) :
    ofCurve C hC = ofCurve D hD ↔ Surface.CurveClass.mk C hC.1 = Surface.CurveClass.mk D hD.1 := by
  rw [ofCurve_eq_ofCurve_iff, Surface.CurveClass.mk_eq_mk_iff,
    Surface.IsotopicWithCompactSupport.iff_ambientIsotopic]

/-- Link with `Surface.EssentialCurveClass`. Curves of one slope are isotopic through
embeddings. -/
theorem essentialCurveClass_eq {C D : Set T} {hC : Surface.IsEssentialCurve C}
    {hD : Surface.IsEssentialCurve D} (h : ofCurve C hC = ofCurve D hD) :
    Surface.EssentialCurveClass.mk C hC = Surface.EssentialCurveClass.mk D hD :=
  Subtype.ext (Quot.sound (Surface.IsotopicB.of_ambientIsotopic ((ofCurve_eq_ofCurve_iff hC hD).1 h)))

/-! ### The slopes `p / q` of the standard torus -/

/-- An embedding of the circle whose image has the slope of `p` meridians plus `q` longitudes has
the winding numbers `(p, q)` or `(-p, -q)`. -/
theorem loopClass_eq_of_ofCurve_eq {γ : C(Circle, Circle × Circle)} (hγ : IsEmbedding γ)
    {hC : Surface.IsEssentialCurve (range γ)} {p q : ℤ} {h : IsCoprime p q}
    (he : ofCurve (range γ) hC = ofCoprime p q h) :
    Torus.loopClass γ = ![p, q] ∨ Torus.loopClass γ = -![p, q] := by
  obtain ⟨k, hk, hk0, hk1⟩ := (ofCurve_eq_ofCurve_iff _ _).1 he
  let δ : C(Circle, Circle × Circle) := ⟨fun z => k 1 (γ z), (k 1).continuous.comp γ.continuous⟩
  have hδ : Torus.loopClass γ = Torus.loopClass δ := Torus.loopClass_eq_of_homotopic
    ⟨{ toFun := fun x => k x.1 (γ x.2)
       continuous_toFun := hk.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
       map_zero_left := fun z => by rw [hk0]; rfl
       map_one_left := fun z => rfl }⟩
  rw [hδ, ← Torus.loopClass_slopeMap p q]
  exact Torus.loopClass_eq_or_eq_neg_of_range_eq (Torus.isEmbedding_slopeMap h)
    ((k 1).isEmbedding.comp hγ) ((range_comp (k 1) γ).trans hk1).symm

/-- Two coprime pairs give the same slope exactly when they are equal up to a common sign. -/
theorem ofCoprime_eq_ofCoprime_iff {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s) :
    ofCoprime p q h = ofCoprime r s h' ↔ (p = r ∧ q = s) ∨ (p = -r ∧ q = -s) := by
  constructor
  · intro he
    have := loopClass_eq_of_ofCurve_eq
      (γ := ⟨fun z => (z ^ p, z ^ q), Torus.continuous_slopeMap p q⟩)
      (Torus.isEmbedding_slopeMap h) he
    rw [Torus.loopClass_slopeMap] at this
    exact this.imp (fun e => ⟨congrFun e 0, congrFun e 1⟩) fun e => ⟨congrFun e 0, congrFun e 1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · refine (ofCurve_eq_ofCurve_iff _ _).2 ?_
      rw [Torus.range_slopeMap_neg]
      exact .refl _

/-- Every `r ∈ ℚ ∪ {∞}` is a fraction in lowest terms, whose slope is `ofRat r`. -/
theorem exists_ofRat_eq (r : OnePoint ℚ) :
    ∃ p q, ∃ h : IsCoprime p q, _root_.Slope.ofPair p q = r ∧ ofRat r = ofCoprime p q h := by
  induction r using OnePoint.rec with
  | infty => exact ⟨1, 0, isCoprime_one_left, _root_.Slope.ofPair_one_zero, rfl⟩
  | coe x =>
    refine ⟨x.num, x.den, Int.isCoprime_iff_gcd_eq_one.2 x.reduced, ?_, rfl⟩
    rw [_root_.Slope.ofPair_of_ne_zero _ _ (by exact_mod_cast x.den_ne_zero), Int.cast_natCast,
      Rat.num_div_den]

/-- The slope of the number `p / q`, for coprime `p` and `q`, is that of `p` meridians plus `q`
longitudes. -/
theorem ofRat_ofPair {p q : ℤ} (h : IsCoprime p q) :
    ofRat (_root_.Slope.ofPair p q) = ofCoprime p q h := by
  obtain ⟨a, b, hab, he, hr⟩ := exists_ofRat_eq (_root_.Slope.ofPair p q)
  rw [hr, ofCoprime_eq_ofCoprime_iff]
  exact (_root_.Slope.ofPair_eq_ofPair_iff_of_isCoprime a b p q hab h).1 he

/-- Different numbers give different slopes. -/
theorem ofRat_injective : Function.Injective ofRat := fun r r' hr => by
  obtain ⟨a, b, hab, rfl, h⟩ := exists_ofRat_eq r
  obtain ⟨c, d, hcd, rfl, h'⟩ := exists_ofRat_eq r'
  rw [h, h', ofCoprime_eq_ofCoprime_iff] at hr
  exact (_root_.Slope.ofPair_eq_ofPair_iff_of_isCoprime a b c d hab hcd).2 hr

/-- Link with `Surface.HasTorusSlope`. A curve of slope `r` has the slope `r` read off from first
homology. -/
theorem hasTorusSlope_of_ofCurve_eq {C : Set (Circle × Circle)} {hC : Surface.IsEssentialCurve C}
    {r : OnePoint ℚ} (h : ofCurve C hC = ofRat r) : Surface.HasTorusSlope C r := by
  obtain ⟨p, q, hpq, rfl, hr⟩ := exists_ofRat_eq r
  refine ⟨hC.1, p, q, hpq, rfl, ?_⟩
  rintro γ hγ rfl
  rw [← Surface.torusLoopHomology_torusCurve, ← Surface.torusLoopHomology_neg,
    Surface.torusLoopHomology_eq γ]
  exact (loopClass_eq_of_ofCurve_eq hγ (h.trans hr)).imp (fun e => by rw [e]; rfl)
    fun e => by rw [e]; rfl

/-- Link with `Manifold3.slopeDistance`. Curves of the slopes `p / q` and `r / s` meet in at least
`|p s - q r|` points, and this is the least number for curves isotopic to them. -/
theorem geometricIntersection_eq {C D : Set (Circle × Circle)} {hC : Surface.IsEssentialCurve C}
    {hD : Surface.IsEssentialCurve D} {p q r s : ℤ} {h : IsCoprime p q} {h' : IsCoprime r s}
    (hp : ofCurve C hC = ofCoprime p q h) (hr : ofCurve D hD = ofCoprime r s h') :
    Surface.geometricIntersection C D = Manifold3.slopeDistance (p, q) (r, s) := by
  rw [Surface.geometricIntersection_congr_left (Surface.IsotopicWithCompactSupport.iff_ambientIsotopic.2
      ((ofCurve_eq_ofCurve_iff _ _).1 hp)),
    Surface.geometricIntersection_congr_right _ (Surface.IsotopicWithCompactSupport.iff_ambientIsotopic.2
      ((ofCurve_eq_ofCurve_iff _ _).1 hr))]
  exact Surface.geometricIntersection_torus_slope h h'

/-- Every slope of the standard torus is the slope of the image of the meridian under a
homeomorphism of the torus. -/
theorem exists_homeomorph_ofCurve_eq (a : Slope (Circle × Circle)) :
    ∃ (e : Circle × Circle ≃ₜ Circle × Circle)
      (h : Surface.IsEssentialCurve (e '' {x | x.2 = 1})), ofCurve _ h = a := by
  obtain ⟨C, hC, rfl⟩ := exists_ofCurve a
  obtain ⟨e, rfl⟩ := hC.1.exists_homeomorph_image_torus hC.2.1
  exact ⟨e, hC, rfl⟩

/-! ### The meridian slope -/

/-- The meridian has the slope `∞`. -/
theorem meridian_eq : meridian = ofRat ∞ :=
  (ofCurve_eq_ofCurve_iff _ _).2 <| by
    have h : range torusMeridianLongitude.1 = range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)) :=
      congrArg range (funext fun z => by rw [zpow_one, zpow_zero]; rfl)
    exact h ▸ .refl _

/-- The boundary torus of the solid torus `D² × S¹`. -/
noncomputable def boundary (x : Circle × Circle) : Metric.closedBall (0 : ℂ) 1 × Circle :=
  (⟨x.1, mem_closedBall_zero_iff.2 (Circle.norm_coe x.1).le⟩, x.2)

/-- The boundary torus is embedded continuously. -/
theorem continuous_boundary : Continuous boundary :=
  (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk continuous_snd

/-- The boundary torus is embedded injectively. -/
theorem injective_boundary : Function.Injective boundary := fun _ _ h =>
  Prod.ext (Circle.ext (congrArg (fun u => (u.1 : ℂ)) h)) (congrArg (fun u => u.2) h)

/-- The curve of slope `p / q` bounds a disc in the solid torus exactly when this is the meridian
slope. -/
theorem boundsDisk_iff {p q : ℤ} (h : IsCoprime p q) :
    Surface.BoundsDisk (boundary '' range fun z : Circle => (z ^ p, z ^ q)) ↔
      ofCoprime p q h = meridian := by
  have hm : ofCoprime p q h = meridian ↔ q = 0 := by
    rw [meridian_eq]
    refine (ofCoprime_eq_ofCoprime_iff h isCoprime_one_left).trans ⟨by omega, ?_⟩
    rintro rfl
    simpa using Int.isUnit_iff.1 (isCoprime_zero_right.1 h)
  rw [hm]
  constructor
  · intro hd
    let γ : C(Circle, Metric.closedBall (0 : ℂ) 1 × Circle) :=
      ⟨fun z => boundary (z ^ p, z ^ q), continuous_boundary.comp (Torus.continuous_slopeMap p q)⟩
    have hγ : IsEmbedding γ := (γ.continuous.isClosedEmbedding
      (injective_boundary.comp (Torus.slopeMap_injective h))).isEmbedding
    have hn : γ.Nullhomotopic := ((Surface.isContractibleCurve_iff_forall_parametrisation _).1
      hd.isContractibleCurve).2 γ hγ (range_comp boundary _)
    have h0 := Circle.degree_eq_zero_iff_nullhomotopic.2 (hn.comp_right ContinuousMap.snd)
    exact (Circle.degree_zpow q).symm.trans h0
  · rintro rfl
    have hr : (range fun z : Circle => (z ^ p, z ^ (0 : ℤ))) = {x | x.2 = 1} := by
      rw [← Torus.range_slopeMap_one_zero]
      rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 h) with rfl | rfl
      · rfl
      · simpa using Torus.range_slopeMap_neg 1 0
    refine ⟨fun x => (x, 1), isEmbedding_prodMkLeft 1, ?_⟩
    rw [hr]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(⟨y, mem_sphere_zero_iff_norm.2 hy⟩, 1), rfl, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(boundary y).1, Circle.norm_coe y.1, Prod.ext rfl (Eq.symm hy)⟩

end Published2.SlopeSanity
