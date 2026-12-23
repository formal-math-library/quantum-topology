/-
Two balls followed by the handle of a gluing, and their map onto a fused ball.
-/
import Canon.DGGPR.Proofs.Operations.Union
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Absorption
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueMor
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.UnionMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Relabel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Balls
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.BallPairing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Cob

/-!
# Two balls and a handle

Two balls with drawings side by side, followed by a handle cobordism which glues the last disc of
the row of the left ball to the first disc of the row of the right ball.  The two maps of a ball
onto the parts of a fused ball give a homeomorphism of the composite onto the ball.

## Main definitions

* `BordismPresentation.ModularFunctor.twoBalls`: two balls side by side, read through an
  isomorphism.
* `BordismPresentation.ModularFunctor.fusionIso`: the spheres of the two rows as the model of a
  disjoint union.
* `BordismPresentation.ModularFunctor.pairMap`: the two maps on the sum of two balls.

## Main results

* `BordismPresentation.ModularFunctor.unit_comp_twoBalls`: the two balls as a tensor product.
* `BordismPresentation.ModularFunctor.exists_pairHomeo`: the composite is a ball.
* `BordismPresentation.ModularFunctor.twoBalls_comp_glueMor`: two balls and a gluing are a gluing
  of two balls and a handle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold BordismB BordismB.ParametrizedSurface
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CGP.UnitBall.Model) {B₁ B₂ : Boundary C} (D₁ : Diagram (Boundary.empty : Boundary C) B₁)
  (D₂ : Diagram (Boundary.empty : Boundary C) B₂)

/-- Two balls with drawings side by side. -/
def ballSum : DecoratedCobordism
    ((DecoratedSurface.empty : DecoratedSurface C).sum DecoratedSurface.empty)
    ((faceSphere B₁).sum (faceSphere B₂)) :=
  ⟨M.W.sum M.W, (drawnGraph M D₁).juxtapose (drawnGraph M D₂)
    (show (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) from ⟨by norm_num, le_rfl⟩), 0⟩

/-- **Two balls with drawings side by side**, the outgoing spheres read through an isomorphism. -/
def twoBalls {R : DecoratedSurface C} (g : SurfaceIso ((faceSphere B₁).sum (faceSphere B₂)) R) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) R :=
  ((ballSum M D₁ D₂).relabelIn
    (SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)).symm).relabelOut g

/-- The two balls are admissible when both are. -/
theorem isAdmissible_ballSum (hA₁ : (drawnBall M D₁).IsAdmissible)
    (hA₂ : (drawnBall M D₂).IsAdmissible) : (ballSum M D₁ D₂).IsAdmissible := by
  have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  refine (DecoratedCobordism.isAdmissible_iff _).2 fun x _ => ?_
  rw [show (ballSum M D₁ D₂).graph.figure.1 = _ from
    (drawnGraph M D₁).figure_juxtapose_fst (drawnGraph M D₂)
      (show (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) from ⟨by norm_num, le_rfl⟩)]
  rcases x with a | b
  · obtain ⟨z, hz, hc, hP⟩ := (DecoratedCobordism.isAdmissible_iff _).1 hA₁ a
      (by rw [range_eq_empty]; exact disjoint_empty _)
    exact ⟨_, Or.inl ⟨z, hz, rfl⟩,
      continuous_inl.image_connectedComponent_subset a (mem_image_of_mem Sum.inl hc), hP⟩
  · obtain ⟨z, hz, hc, hP⟩ := (DecoratedCobordism.isAdmissible_iff _).1 hA₂ b
      (by rw [range_eq_empty]; exact disjoint_empty _)
    exact ⟨_, Or.inr ⟨z, hz, rfl⟩,
      continuous_inr.image_connectedComponent_subset b (mem_image_of_mem Sum.inr hc), hP⟩

variable {R : DecoratedSurface C} (g : SurfaceIso ((faceSphere B₁).sum (faceSphere B₂)) R)

/-- They stay admissible after reading their ends. -/
theorem isAdmissible_twoBalls (hA₁ : (drawnBall M D₁).IsAdmissible)
    (hA₂ : (drawnBall M D₂).IsAdmissible) : (twoBalls M D₁ D₂ g).IsAdmissible :=
  ((isAdmissible_ballSum M D₁ D₂ hA₁ hA₂).relabelIn _).relabelOut g

/-- The figure of the two balls is that of the two drawings. -/
theorem figure_twoBalls : (twoBalls M D₁ D₂ g).graph.figure.1 =
      ((drawnGraph M D₁).figure.map (Sum.inl : M.W.carrier → (M.W.sum M.W).carrier)).1 ∪
        ((drawnGraph M D₂).figure.map (Sum.inr : M.W.carrier → (M.W.sum M.W).carrier)).1 ∧
    (twoBalls M D₁ D₂ g).graph.figure.2 =
      ((drawnGraph M D₁).figure.map (Sum.inl : M.W.carrier → (M.W.sum M.W).carrier)).2 ∪
        ((drawnGraph M D₂).figure.map (Sum.inr : M.W.carrier → (M.W.sum M.W).carrier)).2 :=
  ⟨(drawnGraph M D₁).figure_juxtapose_fst (drawnGraph M D₂)
      (show (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) from ⟨by norm_num, le_rfl⟩),
    (drawnGraph M D₁).figure_juxtapose_snd (drawnGraph M D₂)
      (show (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) from ⟨by norm_num, le_rfl⟩)⟩

/-- **The two balls are a tensor product**, read through the unit and the isomorphism. -/
theorem unit_comp_twoBalls (hA₁ : (drawnBall M D₁).IsAdmissible)
    (hA₂ : (drawnBall M D₂).IsAdmissible) :
    (λ_ (𝟙_ (Cob (cobordismLaws C)))).inv ≫
        (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := ⟨faceSphere B₁⟩) (drawnBall M D₁) hA₁ ⊗ₘ
          Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := ⟨faceSphere B₂⟩) (drawnBall M D₂) hA₂) ≫
          Cob.ofIso (S := ⟨(faceSphere B₁).sum (faceSphere B₂)⟩) (T := ⟨R⟩) g =
      Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := ⟨R⟩) (twoBalls M D₁ D₂ g)
        (isAdmissible_twoBalls M D₁ D₂ g hA₁ hA₂) := by
  refine (whisker_eq _ (eq_whisker (Cob.homMk_tensor hA₁ hA₂
    (isAdmissible_ballSum M D₁ D₂ hA₁ hA₂)
    ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
      (drawnGraph M D₁).figure_juxtapose_fst (drawnGraph M D₂)
        (show (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) from ⟨by norm_num, le_rfl⟩),
      (drawnGraph M D₁).figure_juxtapose_snd (drawnGraph M D₂)
        (show (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) from ⟨by norm_num, le_rfl⟩),
      (add_zero _).symm⟩) _)).trans ?_
  refine (whisker_eq _ (homMk_comp_ofIso_eq_relabelOut
    (S := ⟨(DecoratedSurface.empty : DecoratedSurface C).sum DecoratedSurface.empty⟩)
    (T := ⟨(faceSphere B₁).sum (faceSphere B₂)⟩) (U := ⟨R⟩) _ g)).trans ?_
  exact ofIso_comp_homMk_eq_relabelIn (S := 𝟙_ (Cob (cobordismLaws C)))
    (T := ⟨(DecoratedSurface.empty : DecoratedSurface C).sum DecoratedSurface.empty⟩) (U := ⟨R⟩)
    _ (SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)).symm


variable {n m : ℕ} (π : BallPair n m)

/-- The two maps on the sum of two balls. -/
def pairMap : M.W.carrier ⊕ M.W.carrier → M.W.carrier :=
  Sum.elim (M.σ ∘ π.left ∘ M.ι) (M.σ ∘ π.right ∘ M.ι)

/-- The map `σ` of a model is continuous on the closed ball. -/
theorem continuousOn_σ : ContinuousOn M.σ (spaceBall 1) := by
  obtain ⟨hs, hi, hr, -⟩ := M.isSpaceModel
  have he := hs.continuous.isClosedEmbedding hi
  refine continuousOn_iff_continuous_domRestrict.2 (he.isInducing.continuous_iff.2 ?_)
  exact continuous_subtype_val.congr fun p =>
    (M.ι_σ (by simpa [spaceBall, sqRadius] using p.2)).symm

/-- The ball is the image of the model. -/
theorem ι_mem_spaceBall (w : M.W.carrier) : M.ι w ∈ spaceBall 1 := by
  have h : M.ι w ∈ range M.ι := mem_range_self w
  rw [M.isSpaceModel.2.2.1] at h
  simpa [spaceBall, sqRadius] using h

variable {π}

/-- The left map keeps the ball. -/
theorem BallPair.left_mem {v : ℝ × ℝ × ℝ} (hv : v ∈ spaceBall 1) : π.left v ∈ spaceBall 1 :=
  π.cover.subset (Or.inl ⟨v, hv, rfl⟩)

/-- The right map keeps the ball. -/
theorem BallPair.right_mem {v : ℝ × ℝ × ℝ} (hv : v ∈ spaceBall 1) : π.right v ∈ spaceBall 1 :=
  π.cover.subset (Or.inr ⟨v, hv, rfl⟩)

variable (π)

theorem continuous_pairMap : Continuous (pairMap M π) := by
  have hι : Continuous M.ι := M.isSpaceModel.1.continuous
  exact Continuous.sumElim
    ((continuousOn_σ M).comp_continuous (π.continuousOn_left.comp_continuous hι (ι_mem_spaceBall M))
      fun w => BallPair.left_mem (ι_mem_spaceBall M w))
    ((continuousOn_σ M).comp_continuous
      (π.continuousOn_right.comp_continuous hι (ι_mem_spaceBall M))
      fun w => BallPair.right_mem (ι_mem_spaceBall M w))

theorem surjective_pairMap : Surjective (pairMap M π) := fun w => by
  rcases π.cover.ge (ι_mem_spaceBall M w) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
  · refine ⟨Sum.inl (M.σ v), ?_⟩
    show M.σ (π.left (M.ι (M.σ v))) = w
    rw [M.ι_σ (by simpa [spaceBall, sqRadius] using hv), e, M.σ_ι]
  · refine ⟨Sum.inr (M.σ v), ?_⟩
    show M.σ (π.right (M.ι (M.σ v))) = w
    rw [M.ι_σ (by simpa [spaceBall, sqRadius] using hv), e, M.σ_ι]

/-- A point of the ball is a point of the sphere at `z` exactly when its place in space is. -/
theorem ι_eq_spacePoint_iff (w : M.W.carrier) (y : (ClosedOrientedManifold.sphere 2).carrier) :
    M.ι w = spacePoint y ↔ w = M.W.outEnd y :=
  ⟨fun h => M.isSpaceModel.2.1 (h.trans (M.ι_outEnd y).symm), fun h => h ▸ M.ι_outEnd y⟩

/-- **The identifications of the two maps**: the reflected points of the two glued discs. -/
theorem pairMap_eq_iff (w w' : M.W.carrier ⊕ M.W.carrier) :
    pairMap M π w = pairMap M π w' ↔ w = w' ∨
      (∃ z ∈ closedBall (0 : ℂ) 1,
        w = .inl (M.W.outEnd (spherePoint ((leftPlacement n).discMap (Nat.lt_succ_self n) z))) ∧
        w' = .inr (M.W.outEnd (spherePoint
          ((wordPlacement (m + 1)).discMap (Nat.succ_pos m) (seamReflection z))))) ∨
      ∃ z ∈ closedBall (0 : ℂ) 1,
        w' = .inl (M.W.outEnd (spherePoint ((leftPlacement n).discMap (Nat.lt_succ_self n) z))) ∧
        w = .inr (M.W.outEnd (spherePoint
          ((wordPlacement (m + 1)).discMap (Nat.succ_pos m) (seamReflection z)))) := by
  have hb := ι_mem_spaceBall M
  have hσ : ∀ {p p' : ℝ × ℝ × ℝ}, p ∈ spaceBall 1 → p' ∈ spaceBall 1 → (M.σ p = M.σ p' ↔ p = p') :=
    fun hp hp' => ⟨fun h => by
      have := congrArg M.ι h
      rwa [M.ι_σ (by simpa [spaceBall, sqRadius] using hp),
        M.ι_σ (by simpa [spaceBall, sqRadius] using hp')] at this, congrArg M.σ⟩
  have hmix : ∀ a b, M.σ (π.left (M.ι a)) = M.σ (π.right (M.ι b)) ↔ ∃ z ∈ closedBall (0 : ℂ) 1,
      a = M.W.outEnd (spherePoint ((leftPlacement n).discMap (Nat.lt_succ_self n) z)) ∧
      b = M.W.outEnd (spherePoint
        ((wordPlacement (m + 1)).discMap (Nat.succ_pos m) (seamReflection z))) := fun a b => by
    rw [hσ (BallPair.left_mem (hb a)) (BallPair.right_mem (hb b)), π.eq_iff _ (hb a) _ (hb b)]
    exact exists_congr fun z => and_congr_right fun _ =>
      and_congr (ι_eq_spacePoint_iff M a _) (ι_eq_spacePoint_iff M b _)
  rcases w with a | a <;> rcases w' with b | b <;>
    simp only [pairMap, Sum.elim_inl, Sum.elim_inr, comp_apply]
  · rw [hσ (BallPair.left_mem (hb a)) (BallPair.left_mem (hb b)),
      π.injOn_left.eq_iff (hb a) (hb b), M.isSpaceModel.2.1.eq_iff]
    simp
  · rw [hmix]
    simp
  · rw [eq_comm, hmix]
    simp
  · rw [hσ (BallPair.right_mem (hb a)) (BallPair.right_mem (hb b)),
      π.injOn_right.eq_iff (hb a) (hb b), M.isSpaceModel.2.1.eq_iff]
    simp

variable {S S' X T : ParametrizedSurface} (P : StandardSphere S (n + 1))
  (P' : StandardSphere S' (m + 1)) (U : Union S S' X)

/-- The model of the union of the two spheres to be fused. -/
abbrev fusionModel : SmoothModel X :=
  unionModel U ((leftPlacement n).model P) (wordModel P')

/-- The circle to be glued on the left sphere. -/
abbrev leftFoot : X.index :=
  U.indexEquiv.symm (.inl (P.order (Fin.last n)))

/-- The circle to be glued on the right sphere. -/
abbrev rightFoot : X.index :=
  U.indexEquiv.symm (.inr (P'.order 0))

/-- The spheres of the two rows are the model of the disjoint union. -/
def fusionIso {lS : S.index → C} {lS' : S'.index → C} {lX : X.index → C}
    (hn : lX = unionLab U lS lS') {E₁ E₂ : Boundary C}
    (h₁ : E₁.pts = range fun k : Fin (n + 1) =>
      ((((1 / 2 : ℝ), (leftPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (h₂ : E₂.pts = range fun k : Fin (m + 1) =>
      ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    SurfaceIso ((faceSphere E₁).sum (faceSphere E₂)) ((fusionModel P P' U).decorate lX) :=
  (((leftPlacement n).placeIso P E₁ lS h₁).sumCongr
    ((wordPlacement (m + 1)).placeIso P' E₂ lS' h₂)).trans (unionModelIso U _ _ hn).symm

variable {P P' U}

/-- The corresponding points of the two glued discs in the model of the union. -/
theorem capPair_fusionModel_iff {x y : (fusionModel P P' U).surface.carrier} :
    CapPair (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) x y ↔
      ∃ z ∈ closedBall (0 : ℂ) 1,
        x = .inl (spherePoint ((leftPlacement n).discMap (Nat.lt_succ_self n) z)) ∧
        y = .inr (spherePoint
          ((wordPlacement (m + 1)).discMap (Nat.succ_pos m) (seamReflection z))) := by
  refine exists_congr fun z => and_congr_right fun hz => ?_
  have hz' := seamReflection_mem_closedBall hz
  have e₁ : (fusionModel P P' U).disc (leftFoot P U) z =
      .inl (spherePoint ((leftPlacement n).discMap (Nat.lt_succ_self n) z)) :=
    (unionHomeo_disc_inl U _ _ _ hz).trans (congrArg Sum.inl
      ((leftPlacement n).model_disc P (Fin.last n) (mem_closedBall_zero_iff.1 hz)))
  have e₂ : (fusionModel P P' U).disc (rightFoot P' U) (seamReflection z) = .inr (spherePoint
      ((wordPlacement (m + 1)).discMap (Nat.succ_pos m) (seamReflection z))) :=
    (unionHomeo_disc_inr U _ _ _ hz').trans (congrArg Sum.inr
      ((wordPlacement (m + 1)).model_disc P' 0 (mem_closedBall_zero_iff.1 hz')))
  rw [e₁, e₂]

variable {G : Gluing X (leftFoot P U) (rightFoot P' U) T} {Y : SmoothModel T}
  {lS : S.index → C} {lS' : S'.index → C} {lX : X.index → C} {hn : lX = unionLab U lS lS'}
  {E₁ E₂ : Boundary C} {D₁ : Diagram (Boundary.empty : Boundary C) E₁}
  {D₂ : Diagram (Boundary.empty : Boundary C) E₂}
  {h₁ : E₁.pts = range fun k : Fin (n + 1) =>
    ((((1 / 2 : ℝ), (leftPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
      (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}
  {h₂ : E₂.pts = range fun k : Fin (m + 1) =>
    ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
      lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}
  {B : BordismB (fusionModel P P' U).surface Y.surface}
  {q : (fusionModel P P' U).surface.carrier × ℝ → B.carrier}
  {Z : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface Y.surface}
  {j₁ : (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.carrier → Z.carrier}
  {j₂ : B.carrier → Z.carrier} {δ : ℝ}

/-- **The composite is a ball**: on the two balls, their collars stretched through the handle,
the homeomorphism is the two maps. -/
theorem exists_pairHomeo
    (hg : BordismB.IsGluing (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB B Z j₁ j₂)
    (hq : IsHandleMap G (fusionModel P P' U) Y B q (1 / 4)) (hδ : 0 < δ) :
    ∃ F : Z.carrier ≃ₜ M.W.carrier, ∀ w : M.W.carrier ⊕ M.W.carrier,
      F (absorb (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB j₁ (j₂ ∘ q) δ w) =
        pairMap M π w := by
  let M₀ := (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB
  have hseam : ∀ y, (j₂ ∘ q) (y, 0) = j₁ (M₀.outEnd y) := fun y =>
    (congrArg j₂ (hq.bottom y)).trans ((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
  have hp : ∀ y, ∀ v ∈ Ioc (0 : ℝ) 1, (j₂ ∘ q) (y, v) ∉ range j₁ := by
    rintro y v hv ⟨u, hu⟩
    obtain ⟨y', -, hy'⟩ := (hg.eq_iff u _).1 hu
    have h := (hq.eq_iff (y, v) ⟨trivial, Ioc_subset_Icc_self hv⟩ (y', 0)
      ⟨trivial, le_rfl, zero_le_one⟩).1 (hy'.trans (hq.bottom y').symm)
    rcases h with h | ⟨-, h, -⟩
    · exact hv.1.ne' (congrArg Prod.snd h)
    · exact zero_ne_one h
  have hpp : ∀ y, ∀ v ∈ Ioc (0 : ℝ) 1, ∀ y', ∀ v' ∈ Ioc (0 : ℝ) 1,
      (j₂ ∘ q) (y, v) = (j₂ ∘ q) (y', v') → (y, v) = (y', v') ∨ v = 1 ∧ v' = 1 :=
    fun y v hv y' v' hv' h => ((hq.eq_iff (y, v) ⟨trivial, Ioc_subset_Icc_self hv⟩ (y', v')
      ⟨trivial, Ioc_subset_Icc_self hv'⟩).1 (hg.injective_right h)).imp_right
        fun h => ⟨h.1, h.2.1⟩
  have hsurj : Surjective (absorb M₀ j₁ (j₂ ∘ q) δ) := surjective_absorb hδ hseam fun z => by
    rcases hg.range_union.ge (mem_univ z) with h | ⟨b, rfl⟩
    · exact Or.inl h
    · obtain ⟨⟨y, v⟩, ⟨-, hv⟩, rfl⟩ := hq.surjOn (mem_univ b)
      exact Or.inr ⟨y, v, hv, rfl⟩
  have hcont : Continuous (absorb M₀ j₁ (j₂ ∘ q) δ) := continuous_absorb hδ hg.continuous_left
    (hg.continuous_right.comp_continuousOn hq.continuousOn) hseam
  obtain ⟨F, hF⟩ := exists_homeomorph_of_eq_iff hcont (continuous_pairMap M π) hsurj
    (surjective_pairMap M π) (Homeomorph.refl _) fun w w' => by
      refine (absorb_eq_iff hδ hg.injective_left hp hpp w w').trans
        (Iff.trans ?_ (pairMap_eq_iff M π w w').symm)
      constructor
      · rintro (rfl | ⟨y, y', rfl, rfl, h⟩)
        · exact Or.inl rfl
        rcases (hq.eq_iff (y, 1) ⟨trivial, zero_le_one, le_rfl⟩ (y', 1)
          ⟨trivial, zero_le_one, le_rfl⟩).1 (hg.injective_right h) with e | ⟨-, -, hc | hc⟩
        · obtain rfl : y = y' := congrArg Prod.fst e
          exact Or.inl rfl
        · obtain ⟨z, hz, rfl, rfl⟩ := capPair_fusionModel_iff.1 hc
          exact Or.inr (Or.inl ⟨z, hz, rfl, rfl⟩)
        · obtain ⟨z, hz, rfl, rfl⟩ := capPair_fusionModel_iff.1 hc
          exact Or.inr (Or.inr ⟨z, hz, rfl, rfl⟩)
      · have hpair : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ {x y},
            x = Sum.inl (spherePoint ((leftPlacement n).discMap (Nat.lt_succ_self n) z)) →
            y = Sum.inr (spherePoint
              ((wordPlacement (m + 1)).discMap (Nat.succ_pos m) (seamReflection z))) →
            (j₂ ∘ q) (x, 1) = (j₂ ∘ q) (y, 1) := fun z hz x y hx hy =>
          congrArg j₂ ((hq.eq_iff (x, 1) ⟨trivial, zero_le_one, le_rfl⟩ (y, 1)
            ⟨trivial, zero_le_one, le_rfl⟩).2 (Or.inr ⟨rfl, rfl, Or.inl
              (capPair_fusionModel_iff.2 ⟨z, hz, hx, hy⟩)⟩))
        rintro (rfl | ⟨z, hz, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨_, _, rfl, rfl, hpair z hz rfl rfl⟩
        · exact Or.inr ⟨_, _, rfl, rfl, (hpair z hz rfl rfl).symm⟩
  exact ⟨F, hF⟩

/-- Two composites side by side followed by a morphism and its inverse. -/
theorem tensor_comp_cancel {D : Type*} [Category D] [MonoidalCategory D]
    {A A₁ A₂ B₁ B₂ C₁ C₂ K K' W' E : D} (i : A ⟶ A₁ ⊗ A₂) (a : A₁ ⟶ B₁) (g₁ : B₁ ⟶ C₁)
    (b : A₂ ⟶ B₂) (g₂ : B₂ ⟶ C₂) (k : C₁ ⊗ C₂ ⟶ K) {w : K ⟶ W'} (e : W' ⟶ E) {c : K ⟶ K'}
    {c' : K' ⟶ K} (h : c ≫ c' = 𝟙 K) :
    i ≫ ((a ≫ g₁) ⊗ₘ (b ≫ g₂)) ≫ (k ≫ c) ≫ c' ≫ w ≫ e =
      ((i ≫ (a ⊗ₘ b) ≫ (g₁ ⊗ₘ g₂) ≫ k) ≫ w) ≫ e := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [Category.assoc, reassoc_of% h]

/-- **Two balls and a gluing**: the composite with the gluing morphism is any gluing of the two
balls and a handle cobordism, read in the chosen model. -/
theorem twoBalls_comp_glueMor {G : Gluing X (rightFoot P' U) (leftFoot P U) T} {l : T.index → C}
    {p p' : C} (ha : lX (rightFoot P' U) = p) (hb : lX (leftFoot P U) = p')
    (hl : ∀ j, lX (G.keep j) = l j) (c : p' ⊗ p ⟶ 𝟙_ C) (hA₁ : (drawnBall M D₁).IsAdmissible)
    (hA₂ : (drawnBall M D₂).IsAdmissible)
    {W : DecoratedCobordism ((fusionModel P P' U).decorate lX) (Y.decorate l)}
    (hW : IsHandle (swapGluing G) (fusionModel P P' U) Y
      (RibbonDiagramB.coupon (.of (p', true)) (.of (p, false)) (mate c)) W)
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (Y.decorate l)}
    (hZ : Z.IsAdmissible) (hgl : (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).IsGluing W Z) :
    (λ_ (𝟙_ (Cob (cobordismLaws C)))).inv ≫
        ((Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D₁) hA₁ ≫
            Cob.ofIso (S := ⟨faceSphere E₁⟩) (T := ⟨((leftPlacement n).model P).decorate lS⟩)
              ((leftPlacement n).placeIso P _ lS h₁)) ⊗ₘ
          (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D₂) hA₂ ≫
            Cob.ofIso (S := ⟨faceSphere E₂⟩) (T := ⟨(wordModel P').decorate lS'⟩)
              ((wordPlacement (m + 1)).placeIso P' _ lS' h₂))) ≫
        (unionCob U ((leftPlacement n).model P) (wordModel P') (model X) hn).inv ≫
          glueMor G ha hb hl c =
      Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) Z hZ ≫
        cylinderMor Y (model T) (Morphism.id T) l := by
  rw [← glueMor_eq G ha hb hl c hW,
    ← Cob.homMk_comp (S := 𝟙_ (Cob (cobordismLaws C)))
      (T := ⟨(fusionModel P P' U).decorate lX⟩) (U := ⟨Y.decorate l⟩)
      (isAdmissible_twoBalls M D₁ D₂ _ hA₁ hA₂) hW.isAdmissible hZ hgl,
    ← unit_comp_twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂) hA₁ hA₂]
  have e : Cob.ofIso (L := cobordismLaws C) (S := ⟨(faceSphere E₁).sum (faceSphere E₂)⟩)
      (T := ⟨(fusionModel P P' U).decorate lX⟩) (fusionIso P P' U hn h₁ h₂) =
      (Cob.ofIso (S := ⟨faceSphere E₁⟩) (T := ⟨((leftPlacement n).model P).decorate lS⟩)
          ((leftPlacement n).placeIso P _ lS h₁) ⊗ₘ
        Cob.ofIso (S := ⟨faceSphere E₂⟩) (T := ⟨(wordModel P').decorate lS'⟩)
          ((wordPlacement (m + 1)).placeIso P' _ lS' h₂)) ≫
        Cob.ofIso (S := ⟨(((leftPlacement n).model P).decorate lS).sum
            ((wordModel P').decorate lS')⟩) (T := ⟨(fusionModel P P' U).decorate lX⟩)
          (unionModelIso U _ _ hn).symm :=
    ((eq_whisker (Cob.sumHom_ofIso _ _) _).trans (Cob.ofIso_comp_ofIso _ _)).symm
  rw [e]
  show _ ≫ _ ≫ (Cob.ofIso (unionModelIso U _ _ hn).symm ≫
      cylinderMor (fusionModel P P' U) (model X) (Morphism.id X) lX) ≫
    cylinderMor (model X) (fusionModel P P' U) (Morphism.id X) lX ≫ _ ≫ _ = _
  exact tensor_comp_cancel _ _ _ _ _ _ _ (cylinderMor_id_comp_id _ _ lX)

end BordismPresentation.ModularFunctor

end
