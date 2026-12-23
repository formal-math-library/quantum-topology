/-
The ends of two fused balls match up to isotopy.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.DoubleMap
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Ends
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.HalfSphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.SphereIsotopy
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Surface.PinchCohomology

/-!
# Matching the ends of two fused balls

The map of two balls and a handle onto the fused ball, read on the placement of the fused row,
preserves orientation and both halves and rests near the places.  Hence it is isotopic to the
identity away from them and the composite is the drawing of the fused ball, once the graphs
agree.

## Main results

* `BordismPresentation.ModularFunctor.exists_endIsotopy`: the end map is isotopic to the change
  of model, resting near the places.
* `BordismPresentation.ModularFunctor.homMk_fusion_of_figure`: the fusion of two balls, from the
  regularity of the map along the graph and the equality of figures.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Metric Manifold BordismB BordismB.ParametrizedSurface
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning AlgebraicTopology

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {n m : ℕ} {S S' X T : ParametrizedSurface}

/-- The image of a short disc about a place is a neighbourhood of the mark. -/
theorem SmoothModel.eventually_eq_disc (Y : SmoothModel T) (j : T.index) {p : ℂ → Prop}
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), p z) : ∀ᶠ y in 𝓝 (Y.disc j 0), ∃ z, p z ∧ Y.disc j z = y := by
  obtain ⟨Φ, h0, hΦ⟩ := Y.smooth j 0 (mem_ball_self (by norm_num))
  obtain ⟨s, hs, hso, hs0⟩ := _root_.eventually_nhds_iff.1 hp
  have himg : Φ '' (Φ.source ∩ s) ∈ 𝓝 (Φ 0) :=
    (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hso)
      inter_subset_left).mem_nhds ⟨0, ⟨h0, hs0⟩, rfl⟩
  rw [← hΦ h0] at himg
  filter_upwards [himg] with y hy
  obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := hy
  exact ⟨z, hs z hz', hΦ hz⟩

/-- A homeomorphism of the sphere which keeps the orientation and the halves and rests near the
places of a row is isotopic to the identity, resting near them. -/
theorem exists_isotopy_of_row {k : ℕ} (ρ : Placement k)
    (h : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier)
    (hup : ∀ y, 0 ≤ (spacePoint y).2.2 → 0 ≤ (spacePoint (h y)).2.2)
    (hlow : ∀ y, (spacePoint y).2.2 ≤ 0 → (spacePoint (h y)).2.2 ≤ 0)
    (hp : (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation h)
    (hfix : ∀ i < k, h =ᶠ[𝓝 (spherePoint (ρ.pos i : ℂ))] id) :
    ∃ (H : C(I × (ClosedOrientedManifold.sphere 2).carrier,
        (ClosedOrientedManifold.sphere 2).carrier))
      (U : Set (ClosedOrientedManifold.sphere 2).carrier),
      (∀ s, Bijective fun x => H (s, x)) ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = h x) ∧
        IsOpen U ∧ (∀ i < k, spherePoint (ρ.pos i : ℂ) ∈ U) ∧ ∀ s, ∀ x ∈ U, H (s, x) = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨H, hb, h0, h1⟩ := exists_isotopy_of_preserves h hp
    exact ⟨H, ∅, hb, h0, h1, isOpen_empty, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun _ _ hx => hx.elim⟩
  · obtain ⟨himu, himl⟩ := image_halves h hup hlow
    obtain ⟨H, U, hb, h0, h1, hU, hE, hrest⟩ := exists_isotopy_of_halves h himu himl
      (E := ρ.pos '' Iio k) ⟨ρ.pos 0, 0, hk, rfl⟩ (by rintro _ ⟨i, hi, rfl⟩; exact hfix i hi)
    exact ⟨H, U, hb, h0, h1, hU, fun i hi => hE _ ⟨i, hi, rfl⟩, hrest⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : CGP.UnitBall.Model} {π : BallPair n m} {P : StandardSphere S (n + 1)}
  {P' : StandardSphere S' (m + 1)} {U : Union S S' X}
  {G : Gluing X (rightFoot P' U) (leftFoot P U) T} {Q : StandardSphere T (n + m)}
  {Y : SmoothModel T} {lS : S.index → C} {lS' : S'.index → C} {lX : X.index → C}
  {hn : lX = unionLab U lS lS'} {E₁ E₂ : Boundary C}
  {D₁ : Diagram (Boundary.empty : Boundary C) E₁} {D₂ : Diagram (Boundary.empty : Boundary C) E₂}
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
  {j₂ : B.carrier → Z.carrier} {δ : ℝ} {F : Z.carrier ≃ₜ M.W.carrier}

/-- **The end map is isotopic to the change of model.**  A diffeomorphism representing the
identity between the model of the handle and the placement of the fused row is carried by an
isotopy to the map of the outgoing ends, with collars respected where the isotopy rests. -/
theorem exists_endIsotopy
    (hg : BordismB.IsGluing (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB B Z j₁ j₂)
    (hq : IsHandleMap (swapGluing G) (fusionModel P P' U) Y B q (1 / 4)) (hδ : 0 < δ)
    (hF : ∀ w : M.W.carrier ⊕ M.W.carrier,
      F (absorb (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB j₁ (j₂ ∘ q) δ w) =
        pairMap M π w)
    (hlow : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (hupp : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (hleft : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (hright : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    {d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ ((fusedPlacement n m).model Q).surface.carrier}
    (hd : Y.Represents ((fusedPlacement n m).model Q) 
      (⟨Homeomorph.refl _, isDiscHomeo_refl⟩ : DiscHomeo (_root_.Equiv.refl T.index)) d) :
    IsEndMatched Z.outCollar M.W.outCollar F d (range fun j => Y.disc j 0) := by
  let Yf := (fusedPlacement n m).model Q
  obtain ⟨h₀, hh⟩ := exists_endHomeo hg hq hδ hF F.continuous F.injective
  let r := readHomeo Y Yf
    (⟨Homeomorph.refl _, isDiscHomeo_refl⟩ : DiscHomeo (_root_.Equiv.refl T.index))
  let h : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
    r.symm.trans h₀
  have hh' : ∀ y, F (Z.outEnd y) = M.W.outEnd (h (r y)) := fun y => by
    show _ = M.W.outEnd (h₀ (r.symm (r y)))
    rw [r.symm_apply_apply]
    exact hh y
  have hside : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → (∀ x ∈ X.body, 0 ≤ -ε * (Sum.elim spacePoint spacePoint
        ((fusionModel P P' U).homeo x)).2.2 →
      0 ≤ -ε * (spacePoint ((fusedPlacement n m).homeo Q (G.toFun x))).2.2) →
      ∀ y, 0 ≤ ε * (spacePoint y).2.2 → 0 ≤ ε * (spacePoint (h y)).2.2 := fun hε hG y hy =>
    end_nonneg hg hq hδ hF hh Q h₀.continuous hε hG y hy
  have hmodel : ∀ x, (fusionModel P P' U).homeo x =
      Homeomorph.sumCongr ((leftPlacement n).homeo P) ((wordPlacement (m + 1)).homeo P')
        (U.homeo x) := fun _ => rfl
  have hup : ∀ y, 0 ≤ (spacePoint y).2.2 → 0 ≤ (spacePoint (h y)).2.2 := fun y hy => by
    refine (one_mul (spacePoint (h y)).2.2) ▸ hside (Or.inl rfl) (fun x hx hs => ?_) y
      (by rwa [one_mul])
    rw [neg_mul, one_mul, Left.nonneg_neg_iff] at hs ⊢
    refine ((fusedPlacement n m).lower_iff Q _).2 (hlow ⟨x, ⟨?_, hx⟩, rfl⟩)
    rw [hmodel] at hs
    rw [mem_preimage]
    rcases hu : U.homeo x with a | a <;> rw [hu] at hs
    · exact Or.inl ⟨a, ((leftPlacement n).lower_iff P a).1 hs, rfl⟩
    · exact Or.inr ⟨a, ((wordPlacement (m + 1)).lower_iff P' a).1 hs, rfl⟩
  have hdown : ∀ y, (spacePoint y).2.2 ≤ 0 → (spacePoint (h y)).2.2 ≤ 0 := fun y hy => by
    have := hside (Or.inr rfl) (fun x hx hs => ?_) y (by linarith)
    · linarith
    rw [neg_neg, one_mul] at hs ⊢
    refine ((fusedPlacement n m).upper_iff Q _).2 (hupp ⟨x, ⟨?_, hx⟩, rfl⟩)
    rw [hmodel] at hs
    rw [mem_preimage]
    rcases hu : U.homeo x with a | a <;> rw [hu] at hs
    · exact Or.inl ⟨a, ((leftPlacement n).upper_iff P a).1 hs, rfl⟩
    · exact Or.inr ⟨a, ((wordPlacement (m + 1)).upper_iff P' a).1 hs, rfl⟩
  -- the collars near the marks
  have hev : ∀ᶠ p : ℂ × ℝ in 𝓝[univ ×ˢ Ico (0 : ℝ) 1] (0, 0), ∀ j,
      F (Z.outCollar (halfLineMk p.2, Y.disc j p.1)) =
        M.W.outCollar (halfLineMk p.2, Yf.disc j p.1) :=
    eventually_all.2 fun j => eventually_end_disc hg hq hδ hF Q hleft hright j
  obtain ⟨s, hs, η, hη, hcol⟩ : ∃ s ∈ 𝓝 (0 : ℂ), ∃ η > (0 : ℝ), ∀ z ∈ s, ∀ t ∈ Ico 0 η, ∀ j,
      F (Z.outCollar (halfLineMk t, Y.disc j z)) = M.W.outCollar (halfLineMk t, Yf.disc j z) := by
    rw [eventually_nhdsWithin_iff, nhds_prod_eq, eventually_prod_iff] at hev
    obtain ⟨p, hp, p', hp', hev⟩ := hev
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hp'
    refine ⟨{z | p z}, hp, min η 1, lt_min hη one_pos, fun z hz t ht => hev hz (hη' ?_)
      ⟨mem_univ _, ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_le (min_le_left _ _)
  have hrd : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, r (Y.disc j z) = Yf.disc j z := fun j z hz =>
    readHomeo_disc _ j hz
  have hpos : ∀ k : Fin (n + m), Yf.disc (Q.order k) 0 =
      spherePoint ((fusedPlacement n m).pos k : ℂ) := fun k => by
    rw [(fusedPlacement n m).model_disc Q k (by simp)]
    congr 1
    apply Complex.ext <;> simp [Placement.discMap_apply]
  have hhd : ∀ j, ∀ z ∈ s ∩ closedBall 0 1, h (Yf.disc j z) = Yf.disc j z := fun j z hz => by
    have e := hcol z hz.1 0 ⟨le_rfl, hη⟩ j
    have e' : F (Z.outEnd (Y.disc j z)) = M.W.outEnd (Yf.disc j z) := e
    rw [hh', hrd j z hz.2] at e'
    exact (Prod.ext_iff.1 (M.W.injective_outCollar e')).2
  have hfix : ∀ i < n + m, h =ᶠ[𝓝 (spherePoint ((fusedPlacement n m).pos i : ℂ))] id :=
    fun i hi => by
      rw [← hpos ⟨i, hi⟩]
      filter_upwards [Yf.eventually_eq_disc (Q.order ⟨i, hi⟩) (p := fun z => z ∈ s ∩ closedBall 0 1)
        (inter_mem hs (closedBall_mem_nhds _ one_pos))] with y ⟨z, hz, e⟩
      exact e ▸ hhd _ z hz
  -- the orientation
  have hpres : (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation h := by
    have hback := end_eq_near_back hg hq hδ hF hh
    rw [← Metric.cobounded_eq_cocompact] at hback
    obtain ⟨R, -, hR⟩ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hback
    let z₀ : ℂ := ((|R| + 1 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ (closedBall (0 : ℂ) R)ᶜ := by
      simp only [z₀, mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      linarith [le_abs_self R]
    let φ : ℂ → X.surface.carrier := fun z => U.homeo.symm (.inl (P.model (z : OnePoint ℂ)))
    have hφc : Continuous φ := U.homeo.symm.continuous.comp
      (continuous_inl.comp (P.model.continuous.comp OnePoint.continuous_coe))
    have hφ : Surface.PreservesOrientationAt X.surface.orientation φ z₀ :=
      Surface.PreservesOrientationAt.comp_homeomorph
        (show Surface.PreservesOrientationAt (S.surface.sum S'.surface).orientation
          (Sum.inl ∘ fun z : ℂ => P.model (z : OnePoint ℂ)) z₀ from (P.preserves z₀).inl)
        (continuous_inl.comp (P.model.continuous.comp OnePoint.continuous_coe)).continuousAt
        (U.preserves.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
    have hopen : φ z₀ ∈ X.openBody := (hR hz₀).1
    have hbody : X.openBody ⊆ X.body :=
      compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall)
    have hψc : ContinuousAt (G.toFun ∘ φ) z₀ := (G.continuousOn_toFun.continuousAt
      (mem_of_superset ((isOpen_openBody X).mem_nhds hopen) hbody)).comp hφc.continuousAt
    have hψ := (G.preserves φ z₀ hopen hφc.continuousAt hφ).comp_homeomorph hψc
      ((fusedPlacement n m).preserves_homeo Q)
    have : ConnectedSpace (ClosedOrientedManifold.sphere 2).carrier :=
      sphereModel.surjective.connectedSpace sphereModel.continuous
    refine homeomorphPreserves_of_preservesOrientationAt
      (((fusedPlacement n m).homeo Q).continuous.continuousAt.comp hψc) hψ ?_
    refine ((P.preserves z₀).comp_homeomorph
      (P.model.continuous.comp OnePoint.continuous_coe).continuousAt
      ((leftPlacement n).preserves_homeo P)).congr ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz₀] with z hz
    refine ((congrArg h₀ ?_).trans (hR hz).2).symm
    exact congrArg Y.homeo (((fusedPlacement n m).homeo Q).symm_apply_apply _)
  obtain ⟨H, U₀, hHb, hH0, hH1, hU₀, hmem, hrest⟩ :=
    exists_isotopy_of_row (fusedPlacement n m) h hup hdown hpres hfix
  obtain ⟨K, hKb, hK0, hK1, hKfix⟩ := hd
  have hK0' : ∀ y, K (0, y) = r y := hK0
  let V : Set Y.surface.carrier := {y | (∀ t, K (t, y) = K (0, y)) ∧ K (0, y) ∈ U₀ ∧
    ∀ t ∈ Ico 0 η, F (Z.outCollar (halfLineMk t, y)) = M.W.outCollar (halfLineMk t, K (0, y))}
  refine ⟨⟨fun p => H (p.1, K (unitInterval.symm p.1, p.2)), H.continuous.comp
      (continuous_fst.prodMk (K.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)))⟩,
    interior V, η, fun t => (hHb t).comp (hKb (unitInterval.symm t)), fun y => ?_,
    fun y => ?_, isOpen_interior,
    ?_, fun t y hy => ?_, hη, fun p hp hy => ?_⟩
  · show H (0, K (unitInterval.symm 0, y)) = d y
    rw [unitInterval.symm_zero]
    exact (hH0 _).trans (hK1 y)
  · show F (Z.outEnd y) = M.W.outCollar (halfLineMk 0, H (1, K (unitInterval.symm 1, y)))
    rw [unitInterval.symm_one, hK0']
    exact (hh' y).trans (congrArg M.W.outEnd (hH1 (r y)).symm)
  · rintro _ ⟨j, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    obtain ⟨k, rfl⟩ := Q.order.surjective j
    have hU : ∀ᶠ y in 𝓝 (Y.disc (Q.order k) 0), K (0, y) ∈ U₀ := by
      refine (K.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
        (hU₀.mem_nhds ?_)
      show K (0, Y.disc (Q.order k) 0) ∈ U₀
      rw [hK0', hrd _ _ (mem_closedBall_self zero_le_one), hpos]
      exact hmem k k.2
    filter_upwards [hKfix (Q.order k), hU, Y.eventually_eq_disc (Q.order k)
      (p := fun z => z ∈ s ∩ closedBall 0 1) (inter_mem hs (closedBall_mem_nhds _ one_pos))]
      with y hy hy' ⟨z, hz, e⟩
    subst e
    refine ⟨hy, hy', fun t ht => ?_⟩
    rw [hK0', hrd _ _ hz.2]
    exact hcol z hz.1 t ht _
  · obtain ⟨hy, hy', -⟩ := interior_subset hy
    show H (t, K (unitInterval.symm t, y)) = H (1, K (unitInterval.symm 1, y))
    rw [hy, hy (unitInterval.symm 1)]
    exact (hrest _ _ hy').trans (hrest _ _ hy').symm
  · obtain ⟨h1, h2, h3⟩ := interior_subset hy
    show F (Z.outCollar p) = M.W.outCollar (p.1, H (1, K (unitInterval.symm 1, p.2)))
    rw [unitInterval.symm_one]
    refine Eq.trans ?_ (congrArg (fun x => M.W.outCollar (p.1, x)) (hrest _ _ h2)).symm
    simpa only [halfLineMk_coord] using h3 (halfLineCoord p.1) ⟨halfLineCoord_nonneg _, hp⟩

variable {E : Boundary C} {D : Diagram (Boundary.empty : Boundary C) E} {l : T.index → C} {p p' : C}

/-- **Two balls and a gluing are the fused ball**, when the map of the composite onto the ball is
regular along the graph and carries its figure to the fused drawing. -/
theorem homMk_fusion_of_figure (ha : lX (rightFoot P' U) = p) (hb : lX (leftFoot P U) = p')
    (hl : ∀ j, lX (G.keep j) = l j) (c : p' ⊗ p ⟶ 𝟙_ C)
    (hA₁ : (drawnBall M D₁).IsAdmissible) (hA₂ : (drawnBall M D₂).IsAdmissible)
    (hA : (drawnBall M D).IsAdmissible)
    (hB : E.pts = range fun k : Fin (n + m) =>
      ((((1 / 2 : ℝ), (fusedPlacement n m).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l (Q.order k),
        true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    {W : DecoratedCobordism ((fusionModel P P' U).decorate lX) (Y.decorate l)}
    (hW : IsHandle (swapGluing G) (fusionModel P P' U) Y
      (RibbonDiagramB.coupon (.of (p', true)) (.of (p, false)) (mate c)) W)
    {q : (fusionModel P P' U).surface.carrier × ℝ → W.toBordismB.carrier}
    (hq : IsHandleMap (swapGluing G) (fusionModel P P' U) Y W.toBordismB q (1 / 4))
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (Y.decorate l)}
    (hgl : (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).IsGluing W Z)
    {j₁ : (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB.carrier → Z.toBordismB.carrier}
    {j₂ : W.toBordismB.carrier → Z.toBordismB.carrier}
    (hg : BordismB.IsGluing (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB W.toBordismB
      Z.toBordismB j₁ j₂) (hδ : 0 < δ) {F : Z.toBordismB.carrier ≃ₜ M.W.carrier}
    (hF : ∀ w : M.W.carrier ⊕ M.W.carrier,
      F (absorb (twoBalls M D₁ D₂ (fusionIso P P' U hn h₁ h₂)).toBordismB j₁ (j₂ ∘ q) δ w) =
        pairMap M π w)
    (hlow : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (hupp : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (hleft : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (hright : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (hreg : ∀ x ∈ Z.graph.support, (𝓡∂ (2 + 1)).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ F x)
    (hfig : Z.graph.figure.map F = (drawnGraph M D).figure) :
    (λ_ (𝟙_ (Cob (cobordismLaws C)))).inv ≫
        ((Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D₁) hA₁ ≫
            Cob.ofIso (S := ⟨faceSphere E₁⟩) (T := ⟨((leftPlacement n).model P).decorate lS⟩)
              ((leftPlacement n).placeIso P _ lS h₁)) ⊗ₘ
          (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D₂) hA₂ ≫
            Cob.ofIso (S := ⟨faceSphere E₂⟩) (T := ⟨(wordModel P').decorate lS'⟩)
              ((wordPlacement (m + 1)).placeIso P' _ lS' h₂))) ≫
        (unionCob U ((leftPlacement n).model P) (wordModel P') (ModularFunctor.model X) hn).inv ≫
          glueMor G ha hb hl c =
      (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D) hA ≫
          Cob.ofIso (S := ⟨faceSphere E⟩) (T := ⟨((fusedPlacement n m).model Q).decorate l⟩)
            ((fusedPlacement n m).placeIso Q _ l hB)) ≫
        cylinderMor ((fusedPlacement n m).model Q) (ModularFunctor.model T) (Morphism.id T) l := by
  have hZ : Z.IsAdmissible :=
    hgl.isAdmissible (isAdmissible_twoBalls M D₁ D₂ _ hA₁ hA₂) hW.isAdmissible
  rw [twoBalls_comp_glueMor M ha hb hl c hA₁ hA₂ hW hZ hgl,
    ← cylinderMor_comp_id Y ((fusedPlacement n m).model Q) (ModularFunctor.model T)
      (Morphism.id T) l]
  refine (Category.assoc _ _ _).symm.trans (eq_whisker ?_ _)
  refine Eq.trans ?_ (homMk_comp_ofIso_eq_relabelOut (S := 𝟙_ (Cob (cobordismLaws C)))
    (T := ⟨faceSphere E⟩) (U := ⟨((fusedPlacement n m).model Q).decorate l⟩) hA _).symm
  let M' := (drawnBall M D).relabelOut ((fusedPlacement n m).placeIso Q E l hB)
  have hM' : M'.IsAdmissible := hA.relabelOut _
  obtain ⟨e, B₀, he, hB₀⟩ := exists_cylinder_represents Y ((fusedPlacement n m).model Q)
     (⟨Homeomorph.refl _, isDiscHomeo_refl⟩ : DiscHomeo (_root_.Equiv.refl T.index)) 0 l
  let g := SurfaceIso.refl (DecoratedSurface.empty : DecoratedSurface C)
  obtain ⟨A, hA', hcyl⟩ := (cobordismLaws C).exists_cylinder g
  have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have : Subsingleton (singularCohomologyB ℝ
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
    singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
  have hAL : CarriesLagrangians A := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hin : IsEndMatched Z.toBordismB.inCollar M'.toBordismB.inCollar F g.toDiffeomorph
      (MarkedPoint.pt '' (DecoratedSurface.empty : DecoratedSurface C).marks) :=
    ⟨⟨Prod.snd, continuous_snd⟩, ∅, 1, fun _ => bijective_id, fun x => isEmptyElim x,
      fun x => isEmptyElim x, isOpen_empty, fun x _ => isEmptyElim x, fun _ _ h => h.elim, one_pos,
      fun _ _ h => h.elim⟩
  have hout : IsEndMatched Z.toBordismB.outCollar M'.toBordismB.outCollar F e
      (MarkedPoint.pt '' (Y.decorate l).marks) := by
    rw [SmoothModel.image_pt_marks]
    exact exists_endIsotopy hg hq hδ hF hlow hupp hleft hright he
  have hcomp : ∀ x : Z.toBordismB.carrier, ¬ Disjoint (connectedComponent x)
      (range Z.toBordismB.inEnd ∪ range Z.toBordismB.outEnd) := fun x => by
    have : PreconnectedSpace M.W.carrier :=
      (CGP.UnitBall.Model.connectedSpace M).toPreconnectedSpace
    have : PreconnectedSpace Z.toBordismB.carrier :=
      F.symm.surjective.denseRange.preconnectedSpace F.symm.continuous
    obtain ⟨y⟩ : Nonempty Y.surface.carrier :=
      ⟨Y.homeo (Q.model OnePoint.infty)⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ, univ_disjoint]
    exact (Set.nonempty_iff_ne_empty.1 ⟨_, Or.inr ⟨y, rfl⟩⟩)
  obtain ⟨ψ, hψ, hi, ho, hfigψ⟩ := exists_diffeomorph_over_ends Z M' F g.preserves he.preserves
    hin hout hreg hfig hcomp
  have hzero : Z.weight = 0 := by
    obtain ⟨-, -, -, hw, -⟩ := id hW
    rw [hW.carriesLagrangians.weight_isGluing_right hgl, hw]
    rfl
  have hAid : Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ (Cob (cobordismLaws C))) A hA' =
      𝟙 _ :=
    (Cob.ofIso_eq_homMk (S := 𝟙_ (Cob (cobordismLaws C))) (T := 𝟙_ (Cob (cobordismLaws C)))
      g hA' hcyl).symm.trans (Cob.ofIso_refl _)
  have key := homMk_square_of_diffeomorph_of_weight hZ hM' g.preserves g.image_marks he.preserves
    (he.image_marks l) ψ hψ hi ho hfigψ (IsWeightedCylinder.of_isMappingCylinder hcyl) hB₀
    fun P₀ Q₀ hP₀ hQ₀ => by
      rw [(carriesLagrangians_of_represents_id he hB₀).weight_isGluing_right hP₀,
        hAL.weight_isGluing_left hQ₀, hB₀.2,
        (IsWeightedCylinder.of_isMappingCylinder hcyl).2, hzero]
      rfl
  rw [cylinderMor_eq_homMk (Morphism.id T) l rfl he hB₀]
  exact key.symm.trans ((eq_whisker hAid _).trans (Category.id_comp _))

end BordismPresentation.ModularFunctor

end
