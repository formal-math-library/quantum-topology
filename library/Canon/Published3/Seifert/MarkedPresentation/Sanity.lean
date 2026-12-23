/-
Tests of the presentations marked at a regular fibre.
-/
import Canon.Lemmas.FurtherTheory.FibredTube.Orientation
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Links3.Seifert.FibreWinding
import Canon.Lemmas.Links3.Seifert.TwistedProduct
import Canon.Manifold3.SeifertInvariants.Sanity
import Canon.Published3.Seifert.MarkedPresentation

/-!
# Presentations marked at a regular fibre, tested

The fibration of type `(1, 2)` of the 3-sphere, with its one exceptional fibre, has standard
generators marked at the regular fibre `v = 0` exactly for `b = -1`.  For the product fibration of
`S² × S¹`, which has no exceptional fibre, this is so exactly for `b = 0`.  Another fibration of
this manifold shows that the marked fibre has to be regular.
-/

namespace Published3.MarkedPresentationSanity

open Manifold3 Manifold3.SphereOneTwo Published3.Seifert
open scoped Manifold unitInterval

/-! ### The classes of the boundary torus -/

section General

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M} (V : S.FibredTube)

/-- The loop of the class `(p, α)` on the boundary torus of a fibred solid torus of type `(p, α)`
runs in one fibre. -/
theorem fibres_torusLoop (s t : I) :
    S.fibres (boundaryTorus V (torusLoop V.p V.α s)) (boundaryTorus V (torusLoop V.p V.α t)) := by
  have h : ∀ a b, S.fibres (V.toFun a) (V.toFun b) ↔ fibredSolidTorus V.p V.α a b := fun a b => by
    rw [← V.comap_fibres]; rfl
  refine (h _ _).2 ⟨Circle.exp (2 * Real.pi * t - 2 * Real.pi * s), ?_, ?_⟩
  · rw [← Circle.exp_intCast_mul]
    refine (congrArg (fun x => (Circle.exp x : ℂ)) ?_).trans
      ((congrArg _ (Circle.exp_add _ (V.p * (2 * Real.pi * s)))).trans (Circle.coe_mul _ _))
    ring
  · rw [← Circle.exp_intCast_mul]
    refine (congrArg Circle.exp ?_).trans (Circle.exp_add _ (V.α * (2 * Real.pi * s)))
    push_cast
    ring

/-- The meridian of a fibred solid torus is trivial in the manifold. -/
theorem map_meridian :
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (boundaryTorus V 1)
      (torusClass V 1 0) = 1 := by
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hD : ∀ z : Circle, (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe z).le
  let γ : Path (⟨_, hD 1⟩ : Metric.closedBall (0 : ℂ) 1) ⟨_, hD 1⟩ :=
    { toFun := fun t => ⟨_, hD (torusLoop 1 0 t).1⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let F : C(Metric.closedBall (0 : ℂ) 1, M) :=
    ⟨fun z => V.toFun (z, 1), V.isClosedEmbedding.continuous.comp (by fun_prop)⟩
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 := Subsingleton.elim _ _
  have h1 := congrArg (FundamentalGroup.map F _) h
  rw [map_one] at h1
  refine Eq.trans ?_ h1
  refine congrArg (fun δ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
    (Path.ext (funext fun t => ?_))
  show V.toFun (⟨_, hD (torusLoop 1 0 t).1⟩, (torusLoop 1 0 t).2) =
    V.toFun (⟨_, hD (torusLoop 1 0 t).1⟩, 1)
  simp [torusLoop]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {V} {orientable : Bool} {g r : ℕ} {b : ℤ} {p : Fin r → ℕ × ℤ}
  {y : Generator g r orientable → FundamentalGroup ↥V.coreᶜ (boundaryTorus V 1)}

/-- In the manifold, where the meridian is trivial, the long relator of marked generators is the
power `h ^ b` of the fibre, the last relation of the standard presentation. -/
theorem map_long (h : IsMarkedPresentation o V b p y) :
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (boundaryTorus V 1)
      (FreeGroup.lift y (orbifoldWord g r orientable)) =
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (boundaryTorus V 1)
      (torusClass V V.p V.α) ^ b := by
  rw [h.long, map_mul, map_inv, map_meridian, inv_one, one_mul, map_zpow]

/-- The marked generators and the fibre generate the fundamental group of the manifold. -/
theorem closure_range (h : IsMarkedPresentation o V b p y) :
    Subgroup.closure (Set.range fun x : Option (Generator g r orientable) =>
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M)) (boundaryTorus V 1)
        (x.elim (torusClass V V.p V.α) y)) = ⊤ := by
  obtain ⟨e, he⟩ := h.exists_equiv
  have h1 := congrArg (Subgroup.map e.toMonoidHom)
    (PresentedGroup.closure_range_of (seifertRelators orientable g b p))
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective _ e.surjective] at h1
  exact (congrArg (fun f => Subgroup.closure (Set.range f)) (funext fun x => (he x).symm)).trans h1

/-- The marking sees the orientation of the manifold. -/
theorem not_isMarkedPresentation_neg (h : IsMarkedPresentation o V b p y) :
    ¬IsMarkedPresentation (-o) V b p y := fun h' =>
  (FurtherTheory.FibredTube.isPositive_neg_iff V).1 h'.isPositive h.isPositive

/-- The numbers `α_i` are the multiplicities of the exceptional fibres, so none of them is `1`. -/
theorem two_le_multiplicity (h : IsMarkedPresentation o V b p y) (i : Fin r) : 2 ≤ (p i).1 := by
  obtain ⟨-, k, W, s, β, hW, -, -, -, -, hp⟩ := h.hasInvariants
  have hi : p i ∈ Finset.univ.val.map p := Multiset.mem_map_of_mem p (Finset.mem_univ_val i)
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hp.le hi)
  exact (hW.2.2.1 j).trans_eq (congrArg Prod.fst hj)

end General

/-- The winding number of the second coordinate of the 3-sphere along a loop on the boundary torus
of the tube round the fibre `v = 0`. -/
theorem winding_torusClass (m n : ℤ) :
    SphereFibre.winding _ (torusClass SphereFibre.tube m n) = Multiplicative.ofAdd (m - 2 * n) :=
  SphereFibre.winding_boundary ((torusLoop m n).map (boundaryTorus SphereFibre.tube).continuous)
    ⟨fun t => m * (2 * Real.pi * t), by fun_prop⟩ ⟨fun t => n * (2 * Real.pi * t), by fun_prop⟩
    (fun _ => rfl) _ (by simp; ring)

/-- In the complement of the fibre `v = 0` of the 3-sphere the other fibres are twice its
meridian, run backwards. -/
theorem fibre_eq_zpow : torusClass SphereFibre.tube SphereFibre.tube.p SphereFibre.tube.α =
    torusClass SphereFibre.tube 1 0 ^ (-2 : ℤ) :=
  SphereFibre.winding_injective _ <| by
    rw [map_zpow, winding_torusClass, winding_torusClass]
    rfl

/-- The long word of a sphere with one cone point. -/
theorem lift_orbifoldWord {G : Type*} [Group G] (y : Generator 0 1 true → G) :
    FreeGroup.lift y (orbifoldWord 0 1 true) = y (.a 0) := by
  simp [orbifoldWord]

/-- For the fibration of type `(1, 2)` of the 3-sphere there are standard generators marked at the
fibre `v = 0` exactly for the invariants `(-1; (2, 1))`. -/
theorem exists_isMarkedPresentation_iff (b : ℤ) :
    (∃ y : Generator 0 1 true → _, IsMarkedPresentation (Manifold.sphereOrientation 3)
      SphereFibre.tube b ![(2, 1)] y) ↔ b = -1 := by
  constructor
  · rintro ⟨y, h⟩
    have hc := h.cone 0
    have hl := h.long
    rw [fibre_eq_zpow] at hc hl
    rw [lift_orbifoldWord] at hl
    let w := SphereFibre.winding (boundaryTorus SphereFibre.tube 1)
    have hm : w (torusClass SphereFibre.tube 1 0) = Multiplicative.ofAdd 1 := winding_torusClass 1 0
    replace hc := congrArg w hc
    replace hl := congrArg w hl
    rw [map_mul, map_pow, map_zpow, map_zpow, hm, map_one w] at hc
    rw [map_mul, map_inv, map_zpow, map_zpow, hm] at hl
    replace hc := congrArg Multiplicative.toAdd hc
    replace hl := congrArg Multiplicative.toAdd hl
    simp at hc hl
    lia
  · rintro rfl
    refine ⟨fun _ => torusClass SphereFibre.tube 1 0, SeifertTests.hasInvariants_example.1,
      isPositive_regular, rfl, fun x => ?_, fun i => ?_, ?_, ?_⟩
    · have hx : x.sign = 1 := by rcases x with i | i | i <;> rfl
      rw [fibre_eq_zpow, hx, Units.val_one, zpow_one]
      group
    · rw [fibre_eq_zpow, Subsingleton.elim i 0]
      show torusClass SphereFibre.tube 1 0 ^ 2 *
        (torusClass SphereFibre.tube 1 0 ^ (-2 : ℤ)) ^ 1 = 1
      group
    · rw [fibre_eq_zpow, lift_orbifoldWord]
      group
    · have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
      have := SphereFibre.subsingleton_seifertGroup
      exact ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩,
        fun _ => Subsingleton.elim _ _⟩

/-- **The orientation is that of the Seifert invariants**: standard generators are marked at the
fibre `v = 0` exactly for the number `b` that the oriented fibration has as its invariant. -/
theorem exists_isMarkedPresentation_iff_hasInvariants (b : ℤ) :
    (∃ y : Generator 0 1 true → _, IsMarkedPresentation (Manifold.sphereOrientation 3)
      SphereFibre.tube b ![(2, 1)] y) ↔
      fibration.HasInvariants (Manifold.sphereOrientation 3) ⟨b, true, 0, {(2, 1)}⟩ := by
  rw [exists_isMarkedPresentation_iff]
  refine ⟨fun h => h ▸ SeifertTests.hasInvariants_example.1, fun h => ?_⟩
  exact congrArg SeifertSymbol.b
    (SeifertTests.hasInvariants_normalised_eq ⟨b, true, 0, {(2, 1)}⟩
      (fun x hx => SeifertTests.isNormalised_two_one x hx) h)

/-- The meridian is positive: for the opposite orientation of the 3-sphere the tube marks no
generators. -/
theorem not_isMarkedPresentation_sphere_neg (b : ℤ) (y : Generator 0 1 true → _) :
    ¬IsMarkedPresentation (-Manifold.sphereOrientation 3) SphereFibre.tube b ![(2, 1)] y := fun h =>
  (FurtherTheory.FibredTube.isPositive_neg_iff _).1 h.isPositive isPositive_regular

/-! ### The product fibration -/

attribute [local instance] HeegaardFloer.SphereCircleModel.chartedSpace
  HeegaardFloer.SphereCircleModel.isManifold

/-- A loop on the boundary torus of a tube of the product fibration winds round the circle as often
as it runs along the tube. -/
theorem complWinding_torusClass (x : FurtherNotions.SphereCircle.S2) (m n : ℤ) :
    SphereProduct.complWinding (SphereProduct.core_tube x) _
      (torusClass (SphereProduct.tube x) m n) = Multiplicative.ofAdd n :=
  SphereProduct.complWinding_mk _ ((torusLoop m n).map (boundaryTorus _).continuous)
    ⟨fun t => n * (2 * Real.pi * t), by fun_prop⟩ (fun _ => rfl) n (by simp)

/-- For the product fibration of `S² × S¹` there are standard generators marked at a fibre exactly
for the number `b = 0`. -/
theorem exists_isMarkedPresentation_product_iff {x : FurtherNotions.SphereCircle.S2}
    {o : Manifold.Orientation (𝓡 3) (FurtherNotions.SphereCircle.S2 × Circle)}
    (hx : (SphereProduct.tube x).IsPositive o) (b : ℤ) :
    (∃ y : Generator 0 0 true → _, IsMarkedPresentation o (SphereProduct.tube x) b ![] y) ↔
      b = 0 := by
  have hl (y : Generator 0 0 true → FundamentalGroup ↥(SphereProduct.tube x).coreᶜ
      (boundaryTorus (SphereProduct.tube x) 1)) : FreeGroup.lift y (orbifoldWord 0 0 true) = 1 := by
    simp [orbifoldWord]
  constructor
  · rintro ⟨y, h⟩
    have h1 := h.long
    rw [hl] at h1
    replace h1 := congrArg (SphereProduct.complWinding (SphereProduct.core_tube x) _) h1
    rw [map_one, map_mul, map_inv, map_zpow, complWinding_torusClass, complWinding_torusClass] at h1
    simpa [SphereProduct.tube] using (congrArg Multiplicative.toAdd h1).symm
  · rintro rfl
    refine ⟨fun _ => 1, SphereProduct.hasInvariants o, hx, rfl, fun i => ?_, fun i => i.elim0, ?_,
      SphereProduct.groupEquiv.trans (SphereProduct.winding _).symm, fun i => ?_⟩
    · rcases i with i | i | i <;> exact i.elim0
    · refine (SphereProduct.complWinding (SphereProduct.core_tube x) _).injective ?_
      rw [hl, map_one, map_mul, map_inv, map_zpow, complWinding_torusClass, complWinding_torusClass]
      rfl
    · rcases i with _ | i | i | i
      · rw [MulEquiv.trans_apply, SphereProduct.groupEquiv_of, MulEquiv.symm_apply_eq]
        exact ((SphereProduct.winding_map (SphereProduct.core_tube x) _ _).trans
          (complWinding_torusClass x _ _)).symm
      all_goals exact i.elim0

/-- No generators are marked at an exceptional fibre of the fibration of `S² × S¹` with two of them,
although loops in its complement satisfy all the relations. -/
theorem not_isMarkedPresentation_exceptional
    (o : Manifold.Orientation (𝓡 3) (FurtherNotions.SphereCircle.S2 × Circle))
    (y : Generator 0 2 true → _) :
    ¬IsMarkedPresentation o SphereTwist.tube 0 ![(2, 1), (2, -1)] y := fun h =>
  absurd h.isRegular (by decide)

end Published3.MarkedPresentationSanity
