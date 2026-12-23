/-
Tests for the action of the mapping class group on the fundamental group at a boundary point.
-/
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Twists
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Basic
import Canon.Published.MappingClass.BoundaryAction
import Canon.Surface.JohnsonFiltration

/-!
# Tests for the action of mapping classes on the fundamental group

* Values: the class of `f` sends the class of a loop `γ` to that of `f ∘ γ`; a marking `m` sends
  `f_* y` to the action on `m y`; another marking conjugates the action.
* Property: the classes of loops in the boundary are fixed.
* Links: for the surfaces with one boundary circle of `Surface.OneBoundary` the action is
  `Surface.OneBoundary.piMap`; the Johnson filtration consists of the classes that act as the
  identity modulo the lower central series.
* Example: on the one-holed torus a Dehn twist acts by an automorphism other than the identity.
-/

namespace Published.MappingClass

namespace BoundaryActionSanity

open Surface
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {x₀ : S} (hx₀ : x₀ ∈ I.boundary S)

/-- Value. The class of `f` sends the class of a loop `γ` to the class of `f ∘ γ`. -/
theorem boundaryAction_fromPath (f : diffeoGroup o (∅ : Set S)) (γ γ' : Path x₀ x₀)
    (h : ∀ t, γ' t = (f : S ≃ₜ S) (γ t)) :
    boundaryAction o hx₀ (QuotientGroup.mk f)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') := by
  have hf : (f : S ≃ₜ S) x₀ = x₀ := f.2.1.2 x₀ hx₀
  have hγ : (γ.map (f : S ≃ₜ S).continuous).cast hf.symm hf.symm = γ' :=
    Path.ext (funext fun t => (h t).symm)
  rw [← hγ]
  exact FundamentalGroup.mapOfEq_apply ((f : S ≃ₜ S) : C(S, S)) hf _

/-- Value. A marking carries the action on the fundamental group to the action on the group. -/
theorem markedAction_apply {G : Type*} [Group G] (m : FundamentalGroup S x₀ ≃* G)
    (φ : Mod o (∅ : Set S)) (y : FundamentalGroup S x₀) :
    markedAction o hx₀ m φ (m y) = m (boundaryAction o hx₀ φ y) := by
  simp [markedAction]

/-- Value. Marked by itself, the fundamental group has the action `boundaryAction`. -/
theorem markedAction_refl :
    markedAction o hx₀ (MulEquiv.refl (FundamentalGroup S x₀)) = boundaryAction o hx₀ := rfl

/-- Property. Two markings give actions that differ by conjugation. -/
theorem markedAction_trans {G G' : Type*} [Group G] [Group G'] (m : FundamentalGroup S x₀ ≃* G)
    (e : G ≃* G') (φ : Mod o (∅ : Set S)) (a : G) :
    markedAction o hx₀ (m.trans e) φ (e a) = e (markedAction o hx₀ m φ a) := by
  simp [markedAction]

/-- Property. The class of a loop that stays in the boundary is fixed. -/
theorem boundaryAction_of_boundary (φ : Mod o (∅ : Set S)) (γ : Path x₀ x₀)
    (h : ∀ t, γ t ∈ I.boundary S) :
    boundaryAction o hx₀ φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact boundaryAction_fromPath o hx₀ f γ γ fun t => (f.2.1.2 _ (h t)).symm

/-- Link. The `k`-th term of the Johnson filtration consists of the mapping classes that act as the
identity modulo the `k`-th term of the lower central series, the whole group being the `0`-th. -/
theorem mem_johnsonFiltration_iff (k : ℕ) (φ : Mod o (∅ : Set S)) :
    φ ∈ johnsonFiltration o x₀ hx₀ k ↔ ∀ y, (boundaryAction o hx₀ φ y)⁻¹ * y ∈
      (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries k := by
  have key (f : diffeoGroup o (∅ : Set S)) :
      QuotientGroup.map _ _ (loopMap o hx₀ f) (Group.lowerCentralSeries_le_comap _ k) =
          MonoidHom.id _ ↔ ∀ y, (boundaryAction o hx₀ (QuotientGroup.mk f) y)⁻¹ * y ∈
        (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries k :=
    ⟨fun h y => QuotientGroup.eq.1 (DFunLike.congr_fun h (QuotientGroup.mk y)), fun h =>
      QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun y => QuotientGroup.eq.2 (h y))⟩
  constructor
  · rintro ⟨f, rfl, hf⟩
    exact (key f).1 hf
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact fun h => ⟨f, rfl, (key f).2 h⟩

end General

/-- Link. On a surface with one boundary circle a diffeomorphism that fixes the boundary acts as it
does as a homeomorphism, in `Surface.OneBoundary.piMap`. -/
theorem coe_piMap_eq {g : ℕ} (F : OneBoundary g) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H F.carrier] [IsManifold I ∞ F.carrier]
    (o : Manifold.Orientation I F.carrier) (h : F.basepoint ∈ I.boundary F.carrier)
    (f : diffeoGroup o (∅ : Set F.carrier)) (f' : F.homeoGroup)
    (hf : (f' : F.carrier ≃ₜ F.carrier) = f) :
    (F.piMap (F.mappingClass f')).1 = boundaryAction o h (QuotientGroup.mk f) := by
  obtain ⟨f', hf'⟩ := f'
  obtain rfl : f' = f := hf
  rfl

section OneHoledTorus

open BordismPresentation.OneHoledTorus

/-- The angle whose cosine is `1 / 13`. -/
noncomputable def angle : Circle := Circle.exp (Real.arccos (1 / 13))

/-- The circle `{angle} × S¹` lies in the one-holed torus. -/
theorem level_angle (w : Circle) : level (coords (angle, w)) = 38 * (1 - (w : ℂ).re) := by
  have h : (angle : ℂ).re = 1 / 13 := by
    rw [angle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Real.cos_arccos (by norm_num) (by norm_num)]
  simp only [level, coords, h]
  ring

/-- The point of the one-holed torus over a point of this circle. -/
theorem toTorus_ofTorus_angle (w : Circle) : toTorus (ofTorus (angle, w)) = (angle, w) :=
  toTorus_ofTorus <| by
    rw [level_angle]
    linarith [(Complex.re_le_norm (w : ℂ)).trans_eq w.norm_coe]

/-- The circle `{angle} × S¹` as a loop in the one-holed torus. -/
noncomputable def touchingLoop : C(Circle, Body) where
  toFun w := ofTorus (angle, w)
  continuous_toFun := isEmbedding_toTorus.isInducing.continuous_iff.2 <|
    (continuous_const.prodMk continuous_id).congr fun w => (toTorus_ofTorus_angle w).symm

/-- The loop starts on the boundary. -/
theorem touchingLoop_one_mem : touchingLoop 1 ∈ (𝓡∂ 2).boundary Body := by
  rw [boundary_eq]
  change level (coords (toTorus (ofTorus (angle, 1)))) = 0
  rw [toTorus_ofTorus_angle, level_angle]
  simp

/-- A Dehn twist of the one-holed torus, seen in the torus. -/
theorem exists_twist : ∃ f : diffeoGroup orientation (∅ : Set Body), ∀ x,
    toTorus ((f : Body ≃ₜ Body) x) = TorusShear.shearFamily 1 (Real.pi / 2) 0 (toTorus x) := by
  set b := ofTorus ∘ TorusShear.band (Real.pi / 2) with hb
  have hbe : ∀ p, toTorus (b p) = TorusShear.band (Real.pi / 2) p := fun p =>
    toTorus_ofTorus (level_horizontalBand p)
  have hbsm := contMDiff_ofTorus_band (TorusShear.contMDiff_band _) level_horizontalBand
  have hbor := preserves_ofTorus_band (TorusShear.contMDiff_band _) (TorusShear.preserves_band _)
    level_horizontalBand
  have hbinj : Function.Injective b := fun p q h =>
    TorusShear.injective_band _ (by rw [← hbe p, ← hbe q, h])
  obtain ⟨f, hfe, hfo⟩ := AnnulusExtension.exists_twist orientation hbinj hbsm
    (fun p => AnnulusExtension.bijective_mfderiv_of_preserves hbor p)
    (Set.disjoint_empty (Set.range b))
  refine ⟨f, fun x => ?_⟩
  by_cases hx : x ∈ Set.range b
  · obtain ⟨p, rfl⟩ := hx
    rw [hfe, hbe, hbe, TorusShear.shearFamily_zero_band, Int.cast_one]
  · rw [hfo x hx, TorusShear.shearFamily_zero_of_notMem]
    rintro ⟨p, hp⟩
    exact hx ⟨p, injective_toTorus ((hbe p).trans hp)⟩

/-- Example. On the one-holed torus a Dehn twist acts on the fundamental group at a boundary point
by an automorphism other than the identity. -/
theorem exists_boundaryAction_ne_one :
    ∃ (x : Body) (hx : x ∈ (𝓡∂ 2).boundary Body) (φ : Mod orientation (∅ : Set Body)),
      boundaryAction orientation hx φ ≠ 1 := by
  obtain ⟨f, hf⟩ := exists_twist
  refine ⟨_, touchingLoop_one_mem, QuotientGroup.mk f, fun h => ?_⟩
  have h1 : touchingLoop.Homotopic (((f : Body ≃ₜ Body) : C(Body, Body)).comp touchingLoop) := by
    refine (FundamentalGroup.representsLoop_circleClass touchingLoop).homotopic_of_representsLoop ?_
    have := (FundamentalGroup.representsLoop_circleClass touchingLoop).map_of_eq
      ((f : Body ≃ₜ Body) : C(Body, Body)) (f.2.1.2 _ touchingLoop_one_mem)
    rwa [show FundamentalGroup.mapOfEq _ _ (FundamentalGroup.circleClass touchingLoop) = _ from
      MulEquiv.congr_fun h _] at this
  have h2 := Torus.loopClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl inclusion).comp h1)
  have h3 : inclusion.comp (((f : Body ≃ₜ Body) : C(Body, Body)).comp touchingLoop) =
      (TorusShear.shearFamily 1 (Real.pi / 2) 0 : C(Circle × Circle, Circle × Circle)).comp
        (inclusion.comp touchingLoop) := ContinuousMap.ext fun w => hf _
  have h4 : Torus.loopClass (inclusion.comp touchingLoop) = ![0, 1] := by
    have : inclusion.comp touchingLoop = ⟨fun w => (angle, w), by fun_prop⟩ :=
      ContinuousMap.ext toTorus_ofTorus_angle
    rw [this]
    have h5 : ContinuousMap.fst.comp (⟨fun w => (angle, w), by fun_prop⟩ :
        C(Circle, Circle × Circle)) = ContinuousMap.const Circle angle := rfl
    have h6 : ContinuousMap.snd.comp (⟨fun w => (angle, w), by fun_prop⟩ :
        C(Circle, Circle × Circle)) = ContinuousMap.id Circle := rfl
    rw [Torus.loopClass, h5, h6, Circle.degree_id, Circle.degree_const]
  rw [h3, Torus.loopClass_comp_of_homotopic (homotopic_shearFamily 1 _), h4] at h2
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h2 0

/-- Example. So it does for every marking of the fundamental group. -/
theorem exists_markedAction_ne_one :
    ∃ (x : Body) (hx : x ∈ (𝓡∂ 2).boundary Body) (φ : Mod orientation (∅ : Set Body)),
      ∀ (G : Type) [Group G] (m : FundamentalGroup Body x ≃* G),
        markedAction orientation hx m φ ≠ 1 := by
  obtain ⟨x, hx, φ, h⟩ := exists_boundaryAction_ne_one
  refine ⟨x, hx, φ, fun G _ m h1 => h (MulEquiv.ext fun y => m.injective ?_)⟩
  rw [← markedAction_apply, h1]
  rfl

end OneHoledTorus

end BoundaryActionSanity

end Published.MappingClass
