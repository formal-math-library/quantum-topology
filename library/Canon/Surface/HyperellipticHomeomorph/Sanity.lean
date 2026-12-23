/-
Tests for hyperelliptic involutions among homeomorphisms.
-/
import Canon.Surface.HyperellipticHomeomorph
import Canon.Surface.Hyperelliptic.Sanity
import Canon.Surface.TorelliGroup.Sanity
import Canon.Lemmas.Checks.SurfaceInvolution.Antipode
import Canon.Lemmas.Surface.ClosedSurfaceInvolution
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.HalfTurnGenerators
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Tests for `Surface.IsHyperellipticHomeomorph`

* The link with diffeomorphisms: on a closed oriented surface of genus `g` a diffeomorphism is
  hyperelliptic exactly when it is a hyperelliptic homeomorphism, and its class is then a
  hyperelliptic involution (`isHyperellipticHomeomorph_inclusion_iff`).
* Properties: it squares to the identity, has finitely many fixed points and at least one, keeps
  the notion under conjugation by homeomorphisms, and determines the genus parameter.
* Examples: every closed oriented surface has one; the half turn of the standard surface of genus
  `g`, with six fixed points in genus two, and the involution `q ↦ -q` of the flat torus, with four.
* The homology law: in genus two the half turn acts by minus one on `H₁`; in genus one the inversion
  of `S¹ × S¹` changes the sign of the classes of the two coordinate circles.
* Non-examples: the identity of an infinite surface; the half turn about the third axis, an
  involution with too few fixed points; the quarter turn of the sphere, with the right number of
  fixed points but not an involution; the antipodal map of the sphere, of order two, which reverses
  orientation.
-/

namespace Surface.HyperellipticHomeomorphSanity

open scoped Manifold ContDiff
open Surface.Hyperelliptic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Manifold.Orientation I S} {g : ℕ} {τ : homeoGroup o (∅ : Set S)}

/-- A hyperelliptic homeomorphism squares to the identity. -/
theorem mul_self (h : IsHyperellipticHomeomorph o g τ) : τ * τ = 1 :=
  Subtype.ext (Homeomorph.ext h.1)

/-- A hyperelliptic homeomorphism has finitely many fixed points, and at least one. -/
theorem finite_fixedPoints (h : IsHyperellipticHomeomorph o g τ) :
    (Function.fixedPoints (τ : S ≃ₜ S)).Finite ∧ ∃ x, (τ : S ≃ₜ S) x = x := by
  have hf := Set.finite_of_ncard_pos (s := Function.fixedPoints (τ : S ≃ₜ S)) (by rw [h.2.1]; omega)
  refine ⟨hf, (Set.ncard_pos hf).1 ?_⟩
  rw [h.2.1]
  omega

/-- The number of fixed points determines the genus parameter. -/
theorem genus_unique {g' : ℕ} (h : IsHyperellipticHomeomorph o g τ)
    (h' : IsHyperellipticHomeomorph o g' τ) : g = g' := by
  have := h.2.1.symm.trans h'.2.1
  omega

/-- Conjugation by an orientation-preserving homeomorphism keeps the notion. -/
theorem conj (h : IsHyperellipticHomeomorph o g τ) (k : homeoGroup o (∅ : Set S)) :
    IsHyperellipticHomeomorph o g (k * τ * k⁻¹) := by
  refine ⟨fun x => ?_, ?_, h.2.2⟩
  · change (k : S ≃ₜ S) ((τ : S ≃ₜ S) ((k : S ≃ₜ S).symm ((k : S ≃ₜ S) ((τ : S ≃ₜ S)
      ((k : S ≃ₜ S).symm x))))) = x
    rw [Homeomorph.symm_apply_apply, h.1, Homeomorph.apply_symm_apply]
  · have hfix : Function.fixedPoints ((k * τ * k⁻¹ : homeoGroup o (∅ : Set S)) : S ≃ₜ S) =
        (k : S ≃ₜ S) '' Function.fixedPoints (τ : S ≃ₜ S) := by
      ext x
      constructor
      · intro hx
        refine ⟨(k : S ≃ₜ S).symm x, ?_, Homeomorph.apply_symm_apply _ x⟩
        exact (k : S ≃ₜ S).injective (hx.trans (Homeomorph.apply_symm_apply _ x).symm)
      · rintro ⟨y, hy, rfl⟩
        change (k : S ≃ₜ S) ((τ : S ≃ₜ S) ((k : S ≃ₜ S).symm ((k : S ≃ₜ S) y))) = _
        rw [Homeomorph.symm_apply_apply, hy]
    rw [hfix, Set.ncard_image_of_injective _ (k : S ≃ₜ S).injective, h.2.1]

/-- Non-example: the identity of an infinite surface is not hyperelliptic. -/
theorem not_isHyperellipticHomeomorph_one [Infinite S] :
    ¬ IsHyperellipticHomeomorph o g 1 := fun h => by
  have huniv : Function.fixedPoints ((1 : homeoGroup o (∅ : Set S)) : S ≃ₜ S) = Set.univ :=
    Set.eq_univ_of_forall fun x => rfl
  have := h.2.1
  rw [huniv, Set.ncard_univ, Nat.card_eq_zero_of_infinite] at this
  omega

end General

/-- The smooth notion: on a closed oriented surface of genus `g` a diffeomorphism is hyperelliptic
exactly when it is a hyperelliptic homeomorphism. -/
theorem isHyperellipticHomeomorph_inclusion_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : ClosedOriented S g) (τ : diffeoGroup Sg.orientation (∅ : Set S)) :
    IsHyperellipticHomeomorph Sg.orientation g
        (Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := Sg.orientation) ∅) τ) ↔
      IsHyperellipticDiffeo Sg τ :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Sg.isOfType⟩⟩

/-- The smooth notion on mapping classes: the hyperelliptic involutions are the classes of the
diffeomorphisms that are hyperelliptic homeomorphisms. -/
theorem isHyperellipticInvolution_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : ClosedOriented S g) (c : Mod Sg.orientation (∅ : Set S)) :
    IsHyperellipticInvolution Sg c ↔ ∃ τ : diffeoGroup Sg.orientation (∅ : Set S),
      IsHyperellipticHomeomorph Sg.orientation g
          (Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := Sg.orientation) ∅) τ) ∧
        (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) = c :=
  exists_congr fun τ => and_congr (isHyperellipticHomeomorph_inclusion_iff Sg τ).symm Iff.rfl

/-! ### Examples -/

/-- Example: every closed oriented surface has a hyperelliptic homeomorphism. -/
theorem exists_isHyperellipticHomeomorph {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : ClosedOriented S g) :
    ∃ τ : homeoGroup Sg.orientation (∅ : Set S), IsHyperellipticHomeomorph Sg.orientation g τ := by
  obtain ⟨τ, h1, h2, -⟩ :=
    exists_involutive_ncard_fixedPoints_of_isOfType Sg.orientation Sg.isOfType
  exact ⟨Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := Sg.orientation) ∅) τ, h1, h2,
    Sg.isOfType⟩

/-- Example: the half turn of the standard surface of genus `g` is hyperelliptic, for every
`g`. -/
theorem isHyperellipticHomeomorph_standardRot (g : ℕ) :
    IsHyperellipticHomeomorph (standardClosedOriented g).orientation g
      (Subgroup.inclusion
        (diffeoGroup_le_homeoGroup (o := (standardClosedOriented g).orientation) ∅)
        (standardRotDiffeo g)) :=
  (isHyperellipticHomeomorph_inclusion_iff _ _).2 (isHyperellipticDiffeo_standardRot g)

/-- Example: the standard surface of genus two has a hyperelliptic homeomorphism with six fixed
points. -/
theorem exists_isHyperellipticHomeomorph_standard_two :
    ∃ τ : homeoGroup (standardClosedOriented 2).orientation (∅ : Set (standard 2)),
      IsHyperellipticHomeomorph (standardClosedOriented 2).orientation 2 τ ∧
        (Function.fixedPoints (τ : standard 2 ≃ₜ standard 2)).ncard = 6 :=
  ⟨_, isHyperellipticHomeomorph_standardRot 2, ncard_fixedPoints_standardRot 2⟩

/-- A map that inverts generators of the fundamental group acts by minus one on the first
homology. -/
private theorem map_eq_neg {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (f : C(X, X))
    {p : X} (h : f p = p) {S : Set (FundamentalGroup.Concat X p)} (hS : Subgroup.closure S = ⊤)
    (hf : ∀ b ∈ S, FundamentalGroup.Concat.map f h b = b⁻¹)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom x = -x := by
  let A₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let φ : A₀ ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (X := X) φ p x
  have key (y : X) (h : f p = y) :
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj A₀).map
        (TopCat.ofHom f)).hom (Hurewicz.loopClass φ p a) =
        Hurewicz.loopClass φ y (Additive.ofMul (FundamentalGroup.mapOfEq f h a.toMul)) := by
    subst h
    rw [FundamentalGroup.mapOfEq_rfl_apply]
    exact Hurewicz.loopClass_map φ f p a
  have hb (b : FundamentalGroup.Concat X p) :
      Hurewicz.loopClass φ p (Additive.ofMul (FundamentalGroup.Concat.map f h b).unop) =
        -Hurewicz.loopClass φ p (Additive.ofMul b.unop) := by
    have hb : b ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top b
    induction hb using Subgroup.closure_induction with
    | mem b hb => rw [hf b hb, MulOpposite.unop_inv, ofMul_inv, map_neg]
    | one => rw [map_one, MulOpposite.unop_one, ofMul_one, map_zero, neg_zero]
    | mul b c _ _ hb hc =>
      rw [map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, ofMul_mul, ofMul_mul, map_add,
        map_add, hb, hc, neg_add]
    | inv b _ hb => rw [map_inv, MulOpposite.unop_inv, MulOpposite.unop_inv, ofMul_inv, ofMul_inv,
        map_neg, map_neg, hb]
  exact (key p h).trans (hb (MulOpposite.op a.toMul))

/-- The homology law in genus two: the half turn of the standard surface is hyperelliptic, and it
acts by minus one on the first homology. -/
theorem standardRot_two_neg_homology :
    IsHyperellipticHomeomorph (standardClosedOriented 2).orientation 2
        (Subgroup.inclusion
          (diffeoGroup_le_homeoGroup (o := (standardClosedOriented 2).orientation) ∅)
          (standardRotDiffeo 2)) ∧
      ∀ x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (standard 2)),
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom ((standardRotDiffeo 2 : standard 2 ≃ₜ standard 2) :
              C(standard 2, standard 2)))).hom x = -x :=
  have : PathConnectedSpace (standard 2) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier 2)
  let ⟨_, _, _, _, hcl, _, hinv⟩ :=
    QuantisationTheory.HyperellipticKernel.exists_generators_inverted_by_halfTurn
  ⟨isHyperellipticHomeomorph_standardRot 2,
    map_eq_neg _ QuantisationTheory.HyperellipticKernel.standardRot_basePoint hcl hinv⟩

/-- Example: the map `q ↦ -q` of the flat torus, with four fixed points, is hyperelliptic in genus
one. -/
theorem isHyperellipticHomeomorph_flatSL_neg_one :
    IsHyperellipticHomeomorph flatTorusClosedOriented.orientation 1
      (Subgroup.inclusion
        (diffeoGroup_le_homeoGroup (o := flatTorusClosedOriented.orientation) ∅) (flatSL (-1))) :=
  (isHyperellipticHomeomorph_inclusion_iff _ _).2 isHyperellipticDiffeo_flatSL_neg_one

/-- The homology law in genus one: the inversion of the torus `S¹ × S¹` is hyperelliptic, and it
sends the class of each coordinate circle to its negative, read off by the coordinate
projections. -/
theorem torus_inv_neg_homology :
    IsHyperellipticHomeomorph torusOrientation 1
        (Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := torusOrientation) ∅)
          (Torus.slDiffeo torusOrientation (-1))) ∧
      ∀ (j k : Fin 2) (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)),
        Hurewicz.circleHomologyOneEquiv ULift.moduleEquiv
            ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Torus.coordProj j))).hom
              ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
                  ((Torus.slDiffeo torusOrientation (-1) : Circle × Circle ≃ₜ Circle × Circle) :
                    C(Circle × Circle, Circle × Circle)))).hom
                ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
                  (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (Torus.coordCircle k))).hom
                    x))) =
          if j = k then -Hurewicz.circleHomologyOneEquiv ULift.moduleEquiv x else 0 := by
  refine ⟨⟨fun x => ?_, ?_, isOfType_torus⟩, fun j k x => ?_⟩
  · change (Torus.slDiffeo torusOrientation (-1) : Circle × Circle ≃ₜ Circle × Circle)
      ((Torus.slDiffeo torusOrientation (-1) : Circle × Circle ≃ₜ Circle × Circle) x) = x
    rw [coe_slDiffeo_neg_one]
    exact inv_inv x
  · change (Function.fixedPoints
      (Torus.slDiffeo torusOrientation (-1) : Circle × Circle ≃ₜ Circle × Circle)).ncard = 4
    rw [coe_slDiffeo_neg_one, fixedPoints_inv_torus, ← Set.image_univ,
      Set.ncard_image_of_injective _ signPoint_injective, Set.ncard_univ, Nat.card_eq_fintype_card]
    rfl
  · refine Eq.trans (TorelliGroupSanity.action_modHom_coordCircle torusOrientation (-1) j k x) ?_
    fin_cases j <;> fin_cases k <;> simp

/-! ### Non-examples -/

/-- Non-example: the identity of the standard surface is not hyperelliptic, in any genus. -/
theorem not_isHyperellipticHomeomorph_one_standard (g : ℕ) :
    ¬ IsHyperellipticHomeomorph (standardClosedOriented g).orientation g 1 :=
  have := infinite_standard g
  not_isHyperellipticHomeomorph_one

/-- Non-example: the half turn about the third axis of the standard surface of genus two is an
involution with two fixed points, not six, so it is not hyperelliptic. -/
theorem not_isHyperellipticHomeomorph_standardSpin_two :
    ¬ IsHyperellipticHomeomorph (standardClosedOriented 2).orientation 2
      (Subgroup.inclusion
        (diffeoGroup_le_homeoGroup (o := (standardClosedOriented 2).orientation) ∅)
        (standardSpin 2)) :=
  fun h => (not_isHyperellipticDiffeo_standardSpin (g := 2) (by norm_num)).2
    ((isHyperellipticHomeomorph_inclusion_iff _ _).1 h)

/-- Non-example: on the surface of genus two the half turn about the third axis has the two fixed
points that genus zero asks for, but the surface is not of genus zero. -/
theorem not_isHyperellipticHomeomorph_standardSpin_genus_zero :
    ¬ IsHyperellipticHomeomorph (standardClosedOriented 2).orientation 0
      (Subgroup.inclusion
        (diffeoGroup_le_homeoGroup (o := (standardClosedOriented 2).orientation) ∅)
        (standardSpin 2)) :=
  fun h => absurd (h.2.2.genus_unique (standardClosedOriented 2).isOfType) (by norm_num)

/-- Non-example: on a part of a closed surface that is not compact no homeomorphism is hyperelliptic.
So the half turn without two points that it exchanges, an involution with as many fixed points as
asked, is none. -/
theorem not_isHyperellipticHomeomorph_of_not_compactSpace {g : ℕ}
    (U : TopologicalSpace.Opens (standard g))
    (σ : homeoGroup ((standardClosedOriented g).orientation.restrictOpens U) (∅ : Set U))
    (hU : ¬ CompactSpace U) :
    ¬ IsHyperellipticHomeomorph ((standardClosedOriented g).orientation.restrictOpens U) g σ :=
  fun h => hU h.2.2.compactSpace

/-- Non-example: the quarter turn of the sphere has two fixed points, as many as genus zero asks
for, but it is not an involution. -/
theorem not_isHyperellipticHomeomorph_quarterTurn :
    ¬ IsHyperellipticHomeomorph (standardClosedOriented 0).orientation 0
      (Subgroup.inclusion
        (diffeoGroup_le_homeoGroup (o := (standardClosedOriented 0).orientation) ∅)
        quarterTurn) :=
  fun h => not_isHyperellipticDiffeo_quarterTurn.2
    ((isHyperellipticHomeomorph_inclusion_iff _ _).1 h)

/-- Non-example: the antipodal map of the sphere has order two and no fixed point. It is not
hyperelliptic for any orientation, as it does not preserve one. -/
theorem not_exists_isHyperellipticHomeomorph_antipode
    (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)) :
    orderOf (Homeomorph.neg (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)) = 2 ∧
      ¬ ∃ τ : homeoGroup o (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)),
        (τ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 ≃ₜ _) = Homeomorph.neg _ ∧
          IsHyperellipticHomeomorph o 0 τ := by
  refine ⟨orderOf_eq_prime (Homeomorph.ext fun x => neg_neg x) fun h => ?_, ?_⟩
  · have hx := DFunLike.congr_fun h ⟨EuclideanSpace.single 0 1, by simp⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => v 0) (congrArg Subtype.val hx)
    norm_num at this
  · rintro ⟨τ, hτ, -⟩
    exact Checks.SurfaceInvolution.not_homeomorphPreserves_neg o (hτ ▸ τ.2.1)

end Surface.HyperellipticHomeomorphSanity
