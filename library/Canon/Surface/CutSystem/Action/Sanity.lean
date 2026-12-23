/-
Tests for the action of mapping classes on cut systems.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Image
import Canon.Lemmas.Surface.WajnrybExamples
import Canon.Surface.CutSystem.Action
import Canon.Surface.CutSystem.Sanity
import Canon.Surface.ESurfaceCutSystem.Sanity
import Canon.Surface.GraphMarking

/-!
# Tests for the action of mapping classes on cut systems

* The class of the shear of the torus carries the system of slope `0` to that of slope `1`, so
  the action is not trivial; it respects simple moves.
* Its powers, negative ones included, add to the slope, and fix the system of infinite slope; the
  quarter turn exchanges the two ends of an edge; minus the identity fixes every slope, so the
  action is not faithful.
* The shear and the quarter turn do not commute on the systems: composites act right factor
  first.
* The class of a homeomorphism isotopic to the identity fixes every cut system.
* The action is that on all cut systems of an e-surface, restricted to the minimal ones with
  connected complement: the same image curves give both images.
* It is also the action on markings with the graph forgotten: an image of a marking has the image
  cuts.
* With the marked point `(1, 1)` of the torus the shear still moves slope `0` to slope `1`, and the
  class acts as its image under forgetting the point.
-/

namespace Surface.CutSystemActionSanity

open Set Topology CutSystemSanity

noncomputable section

/-- Example. The mapping class of the shear carries slope `0` to slope `1`. -/
theorem shear_smul_slopeSystem :
    (QuotientGroup.mk WajnrybExamples.shear : HomeoMod torusOrientation ∅) • slopeSystem 0 =
      slopeSystem 1 := by
  rw [CutSystem.mk_smul]
  refine CutSystem.ext ?_
  change CurveClass.map _ '' {slopeClass 0} = {slopeClass 1}
  rw [image_singleton]
  refine congrArg _ ?_
  rw [slopeClass, slopeClass, CurveClass.map_mk]
  refine CurveClass.mk_eq_mk_iff.2 ?_
  have h : WajnrybExamples.horizontal = slopeCircle 0 := by
    ext x
    constructor
    · intro hx
      exact ⟨x.1, Prod.ext (zpow_one _) ((zpow_zero _).trans (Eq.symm hx))⟩
    · rintro ⟨z, rfl⟩
      exact zpow_zero z
  rw [← h, WajnrybExamples.shear_image.1]
  exact .refl _

/-- Value. In terms of the curves alone: the image of the horizontal circle under the class of
the shear is the diagonal. -/
theorem exists_shear_image_curves :
    ∃ (s : CutSystem (Circle × Circle) 1)
      (hA : IsSimpleClosedCurve (range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ))))
      (hB : IsSimpleClosedCurve (range fun z : Circle => (z ^ (1 : ℤ), z ^ (1 : ℤ)))),
      s.curves = {CurveClass.mk _ hA} ∧
        (CutSystem.instMulActionHomeoMod.image
            (QuotientGroup.mk WajnrybExamples.shear : HomeoMod torusOrientation ∅) s).curves =
          {CurveClass.mk _ hB} :=
  ⟨slopeSystem 0, isSimpleClosedCurve_slopeCircle 0, isSimpleClosedCurve_slopeCircle 1, rfl,
    congrArg CutSystem.curves shear_smul_slopeSystem⟩

/-- Non-example. The action is not trivial. -/
theorem shear_not_fixes :
    (QuotientGroup.mk WajnrybExamples.shear : HomeoMod torusOrientation ∅) • slopeSystem 0 ≠
      slopeSystem 0 := by
  rw [shear_smul_slopeSystem]
  intro h
  have he : slopeClass 1 = slopeClass 0 := singleton_eq_singleton_iff.1 (congrArg
    CutSystem.curves h)
  have h2 := intersection_slope_slope 1 0
  rw [← he, intersection_slope_slope] at h2
  simp at h2

/-- Non-example. On the torus some mapping class moves some cut system. -/
theorem exists_mk_smul_ne :
    ∃ (f : homeoGroup torusOrientation (∅ : Set (Circle × Circle)))
      (s : CutSystem (Circle × Circle) 1),
      (QuotientGroup.mk f : HomeoMod torusOrientation ∅) • s ≠ s :=
  ⟨WajnrybExamples.shear, slopeSystem 0, shear_not_fixes⟩

/-- Property. A mapping class carries simple moves to simple moves. -/
theorem smul_isSimpleMove {s t : CutSystem (Circle × Circle) 1}
    (φ : HomeoMod torusOrientation (∅ : Set (Circle × Circle))) (h : s.IsSimpleMove t) :
    (φ • s).IsSimpleMove (φ • t) := by
  induction φ using QuotientGroup.induction_on with
  | H f =>
    rw [CutSystem.mk_smul, CutSystem.mk_smul]
    exact isSimpleMove_map _ h

/-- Property. A homeomorphism isotopic to the identity gives the trivial action. -/
theorem smul_of_isotopic (f : homeoGroup torusOrientation (∅ : Set (Circle × Circle)))
    (h : Homeomorph.IsotopicThrough (homeoGroup torusOrientation ∅) (f : Circle × Circle ≃ₜ _) 1)
    (s : CutSystem (Circle × Circle) 1) :
    (QuotientGroup.mk f : HomeoMod torusOrientation ∅) • s = s :=
  (CutSystem.mk_smul f s).trans (CutSystem.smul_eq_self_of_isotopicThrough h s)

open scoped Manifold in
/-- Property. Points in `P` play no part: a mapping class that preserves `P` moves cut systems as
the class that forgets `P`, which is one of the source's group. -/
theorem smul_eq_forget_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] [CompactSpace S]
    {o : Manifold.Orientation I S} {P : Set S} {g : ℕ} (φ : HomeoMod o P) (s : CutSystem S g) :
    φ • s = HomeoMod.forget o P φ • s := by
  induction φ using QuotientGroup.induction_on with
  | H f => rfl

open scoped Manifold ContDiff in
/-- Property. The action is the restriction of the action on all cut systems of an e-surface: if
curves represent a cut system that is a minimal one among all, their images represent both
images, and the second is minimal too. -/
theorem smul_restricts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] [CompactSpace S] [BoundarylessManifold I S] {g : ℕ}
    (X : ESurface I S) {P : Set S} (φ : HomeoMod X.orientation P) (s : CutSystem S g)
    {c : Fin g → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hs : s.curves = range fun i => CurveClass.mk (c i) (hc i)) (hC : X.IsCutSystem (range c))
    (hmin : (ESurface.CutSystem.mk _ hC).IsMinimal) :
    ∃ (d : Fin g → Set S) (hd : ∀ i, IsSimpleClosedCurve (d i)) (hD : X.IsCutSystem (range d)),
      (φ • s).curves = range (fun i => CurveClass.mk (d i) (hd i)) ∧
        φ • ESurface.CutSystem.mk _ hC = ESurface.CutSystem.mk _ hD ∧
        (ESurface.CutSystem.mk _ hD).IsMinimal := by
  induction φ using QuotientGroup.induction_on with
  | H f =>
    have hr : range (fun i => (f : S ≃ₜ S) '' c i) = (fun a => (f : S ≃ₜ S) '' a) '' range c :=
      range_comp (fun a => (f : S ≃ₜ S) '' a) c
    have hD : X.IsCutSystem (range fun i => (f : S ≃ₜ S) '' c i) :=
      hr ▸ hC.image _ (ESurface.image_boundary_of_mem_homeoGroup f)
    have hmk : (QuotientGroup.mk f : HomeoMod X.orientation P) • ESurface.CutSystem.mk _ hC =
        ESurface.CutSystem.mk _ hD :=
      congrArg (Quotient.mk _) (Subtype.ext hr.symm)
    refine ⟨_, fun i => (hc i).image (f : S ≃ₜ S).isEmbedding, hD, ?_, hmk,
      hmk ▸ ESurfaceCutSystemSanity.isMinimal_smul _ hmin⟩
    rw [CutSystem.mk_smul]
    change CurveClass.map _ '' s.curves = _
    rw [hs, ← range_comp]
    rfl

open scoped Manifold ContDiff in
/-- Link. Forgetting the graph of a marking respects the actions: if a homeomorphism carries the
marking `M` onto the marking `M'`, its class sends the cut system with the cuts of `M` to the one
with the cuts of `M'`. -/
theorem smul_of_isImage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [CompactSpace S] {g : ℕ}
    {X : ESurface I S} {P : Set S} {𝒢 : FurtherTheory.GraphFamily}
    {M M' : FurtherTheory.Marking X 𝒢} (f : homeoGroup X.orientation P)
    (h : FurtherTheory.Marking.IsImage (f : S ≃ₜ S) M M') {s s' : CutSystem S g}
    (hs : s.curves = range fun c : M.curves => .mk c.1 (M.isSimpleClosedCurve c.1 c.2))
    (hs' : s'.curves = range fun c : M'.curves => .mk c.1 (M'.isSimpleClosedCurve c.1 c.2)) :
    (QuotientGroup.mk f : HomeoMod X.orientation P) • s = s' := by
  refine CutSystem.ext ?_
  rw [CutSystem.mk_smul]
  change CurveClass.map _ '' s.curves = _
  rw [hs, hs', ← range_comp]
  ext a
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨_, h.1 ▸ mem_image_of_mem _ c.2⟩, rfl⟩
  · rintro ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨d, hd, rfl⟩ := h.1 ▸ hc
    exact ⟨⟨d, hd⟩, rfl⟩

/-- Example. A mapping class of the torus with a marked point acts, not trivially, as the class
that forgets the point. -/
theorem shear_smul_marked :
    ∃ f : homeoGroup torusOrientation ({((1 : Circle), (1 : Circle))} : Set (Circle × Circle)),
      (∀ s : CutSystem (Circle × Circle) 1,
        (QuotientGroup.mk f : HomeoMod torusOrientation {((1 : Circle), (1 : Circle))}) • s =
          HomeoMod.forget _ _ (QuotientGroup.mk f) • s) ∧
      (QuotientGroup.mk f : HomeoMod torusOrientation {((1 : Circle), (1 : Circle))}) •
        slopeSystem 0 = slopeSystem 1 := by
  have hfix : (WajnrybExamples.shear : Circle × Circle ≃ₜ Circle × Circle) (1, 1) = (1, 1) :=
    by simp [WajnrybExamples.shear_apply]
  refine ⟨⟨WajnrybExamples.shear, WajnrybExamples.shear.2.1, WajnrybExamples.shear.2.2.1,
    by simp [Homeomorph.preserving, hfix]⟩, fun s => rfl, ?_⟩
  exact shear_smul_slopeSystem

theorem slopeCircle_succ (m : ℤ) :
    (WajnrybExamples.shear : Circle × Circle ≃ₜ Circle × Circle) '' slopeCircle m =
      slopeCircle (m + 1) := by
  rw [slopeCircle, slopeCircle, ← range_comp]
  refine congrArg range (funext fun z => ?_)
  simp [WajnrybExamples.shear_apply, zpow_add_one, mul_comm]

theorem shear_smul_slope (m : ℤ) :
    (QuotientGroup.mk WajnrybExamples.shear : HomeoMod torusOrientation ∅) • slopeSystem m =
      slopeSystem (m + 1) := by
  rw [CutSystem.mk_smul]
  refine CutSystem.ext ?_
  change CurveClass.map _ '' {slopeClass m} = {slopeClass (m + 1)}
  rw [image_singleton]
  refine congrArg _ ?_
  rw [slopeClass, slopeClass, CurveClass.map_mk]
  exact CurveClass.mk_eq_mk_iff.2 (slopeCircle_succ m ▸ .refl _)

/-- Value. The `n`-th power of the shear, `n` of either sign, adds `n` to the slope. -/
theorem shear_zpow_smul (m n : ℤ) :
    (QuotientGroup.mk WajnrybExamples.shear : HomeoMod torusOrientation ∅) ^ n • slopeSystem m =
      slopeSystem (m + n) := by
  induction n using Int.induction_on generalizing m with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_smul, shear_smul_slope, ih, add_right_comm, add_assoc]
  | pred k ih =>
    have h := shear_smul_slope (m - 1)
    rw [sub_add_cancel] at h
    rw [zpow_sub_one, mul_smul, inv_smul_eq_iff.2 h.symm, ih]
    exact congrArg slopeSystem (by omega)

/-- Value. The shear fixes the system of infinite slope, so stabilisers may be infinite. -/
theorem shear_smul_longSystem :
    (QuotientGroup.mk WajnrybExamples.shear : HomeoMod torusOrientation ∅) • longSystem =
      longSystem := by
  rw [CutSystem.mk_smul]
  refine CutSystem.ext ?_
  change CurveClass.map _ '' {longClass} = {longClass}
  rw [image_singleton]
  refine congrArg _ ?_
  rw [longClass, CurveClass.map_mk]
  have h : (WajnrybExamples.shear : Circle × Circle ≃ₜ Circle × Circle) '' longitude =
      longitude := by
    rw [longitude, ← range_comp]
    exact congrArg range (funext fun z => by simp [WajnrybExamples.shear_apply])
  exact CurveClass.mk_eq_mk_iff.2 (by rw [h]; exact .refl _)

/-- The quarter turn `(z, w) ↦ (w⁻¹, z)`. -/
def quarterTurn : homeoGroup torusOrientation (∅ : Set (Circle × Circle)) :=
  Subgroup.inclusion (diffeoGroup_le_homeoGroup (∅ : Set (Circle × Circle)))
    (Torus.slDiffeo torusOrientation ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩)

theorem quarterTurn_apply (x : Circle × Circle) :
    (quarterTurn : Circle × Circle ≃ₜ Circle × Circle) x = (x.2⁻¹, x.1) := by
  refine (Torus.slDiffeo_apply torusOrientation _ x).trans ?_
  simp

/-- Example. The quarter turn exchanges the ends of the edge from slope `0` to infinite slope. -/
theorem quarterTurn_smul :
    (QuotientGroup.mk quarterTurn : HomeoMod torusOrientation ∅) • slopeSystem 0 = longSystem ∧
      (QuotientGroup.mk quarterTurn : HomeoMod torusOrientation ∅) • longSystem =
        slopeSystem 0 := by
  have h0 : (quarterTurn : Circle × Circle ≃ₜ Circle × Circle) '' slopeCircle 0 = longitude := by
    rw [slopeCircle, longitude, ← range_comp]
    exact congrArg range (funext fun z => by simp [quarterTurn_apply])
  have h1 : (quarterTurn : Circle × Circle ≃ₜ Circle × Circle) '' longitude = slopeCircle 0 := by
    ext x
    simp only [slopeCircle, longitude, mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z⁻¹, by simp [quarterTurn_apply]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z⁻¹, rfl⟩, by simp [quarterTurn_apply]⟩
  rw [CutSystem.mk_smul, CutSystem.mk_smul]
  constructor <;> refine CutSystem.ext ?_
  · change CurveClass.map _ '' {slopeClass 0} = {longClass}
    rw [image_singleton, slopeClass, longClass, CurveClass.map_mk]
    exact congrArg _ (CurveClass.mk_eq_mk_iff.2 (h0 ▸ .refl _))
  · change CurveClass.map _ '' {longClass} = {slopeClass 0}
    rw [image_singleton, slopeClass, longClass, CurveClass.map_mk]
    exact congrArg _ (CurveClass.mk_eq_mk_iff.2 (h1 ▸ .refl _))

/-- Minus the identity, `(z, w) ↦ (z⁻¹, w⁻¹)`. -/
def negOne : homeoGroup torusOrientation (∅ : Set (Circle × Circle)) :=
  Subgroup.inclusion (diffeoGroup_le_homeoGroup (∅ : Set (Circle × Circle)))
    (Torus.slDiffeo torusOrientation ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩)

/-- Value. Minus the identity fixes every slope: unoriented curves do not see it. -/
theorem negOne_smul (m : ℤ) :
    (QuotientGroup.mk negOne : HomeoMod torusOrientation ∅) • slopeSystem m = slopeSystem m := by
  have hap : ∀ x, (negOne : Circle × Circle ≃ₜ Circle × Circle) x = (x.1⁻¹, x.2⁻¹) := fun x =>
    (Torus.slDiffeo_apply torusOrientation _ x).trans (by simp)
  have h : (negOne : Circle × Circle ≃ₜ Circle × Circle) '' slopeCircle m = slopeCircle m := by
    ext x
    simp only [slopeCircle, mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z⁻¹, by simp [hap]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z⁻¹, rfl⟩, by simp [hap]⟩
  rw [CutSystem.mk_smul]
  refine CutSystem.ext ?_
  change CurveClass.map _ '' {slopeClass m} = {slopeClass m}
  rw [image_singleton, slopeClass, CurveClass.map_mk]
  exact congrArg _ (CurveClass.mk_eq_mk_iff.2 (by rw [h]; exact .refl _))

/-- Value. Composites act with the right-hand factor first: turning after shearing carries slope
`0` to slope `-1`, shearing after turning carries it to infinite slope. -/
theorem quarterTurn_shear_smul :
    ((QuotientGroup.mk quarterTurn : HomeoMod torusOrientation ∅) *
        QuotientGroup.mk WajnrybExamples.shear) • slopeSystem 0 = slopeSystem (-1) ∧
      ((QuotientGroup.mk WajnrybExamples.shear : HomeoMod torusOrientation ∅) *
        QuotientGroup.mk quarterTurn) • slopeSystem 0 = longSystem := by
  refine ⟨?_, by rw [mul_smul, quarterTurn_smul.1, shear_smul_longSystem]⟩
  rw [mul_smul, shear_smul_slopeSystem, CutSystem.mk_smul]
  have h : (quarterTurn : Circle × Circle ≃ₜ Circle × Circle) '' slopeCircle 1 =
      slopeCircle (-1) := by
    ext x
    simp only [slopeCircle, mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z⁻¹, by simp [quarterTurn_apply]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z⁻¹, rfl⟩, by simp [quarterTurn_apply]⟩
  refine CutSystem.ext ?_
  change CurveClass.map _ '' {slopeClass 1} = {slopeClass (-1)}
  rw [image_singleton, slopeClass, slopeClass, CurveClass.map_mk]
  exact congrArg _ (CurveClass.mk_eq_mk_iff.2 (h ▸ .refl _))

end

end Surface.CutSystemActionSanity
