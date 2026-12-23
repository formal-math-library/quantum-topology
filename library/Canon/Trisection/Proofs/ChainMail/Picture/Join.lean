/-
Surgery on the rings joins the level model to one sphere.
-/
import Canon.Trisection.Proofs.ChainMail.Picture.Regular
import Canon.Trisection.Proofs.ChainMail.Picture.Rings
import Canon.Trisection.Proofs.ChainMail.Picture.Strands
import Canon.Trisection.Proofs.ChainMail.Picture.Torus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback

/-!
# Surgery on the rings joins the level model to a sphere

The pictures of the 4-simplices, after the cut map of the rings, and the extensions over the tori
map the level model less the caps onto the result of surgery less the image of what is outside
the stars.  Near the cores of the tori this is the tube of the strand turned by a quarter.

## Main results

* `HandleCalculus.ChainMail.isEmbedding_strandTorus`
* `HandleCalculus.ChainMail.isOpenEmbedding_disc`: the discs of the caps in the model
* `HandleCalculus.ChainMail.isSphereJoin_of_picture`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold OrientedCombinatorialFourManifold SphereThree SpatialFramedLink
  toSphereThree toSphereThree_injective ManifoldOrientation differential)
open Canon.CraneYetter Canon.Link Canon.Link.IsOpenTubeFamily Canon.OrderedSimplicialComplex

noncomputable section

namespace HandleCalculus.ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The boundary torus of the tube of a strand is embedded in the result of surgery on the
rings. -/
theorem isEmbedding_strandTorus {L : SpatialFramedLink} {κ : Type} {n : ℕ}
    {A : ArchSystem L.toLink κ} {e : Fin n ≃ κ} {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace E N] [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) N}
    {ψ : SphereThree → N} {σ : Fin n → ℝ × ℂ → N} (hA : L.toLink.IsOpenTubeFamily A.tube)
    (g : (L.selectComponents (ringEmbedding A e)).toLink.IsSurgeryGluing o
      (ringSystem A e).tube ψ σ) {j : Fin L.numComponents} (hj : j ∉ range A.ring) :
    IsEmbedding fun p : Circle × Circle => ψ (sphereTube A.tube j (p.1, (p.2 : ℂ))) := by
  refine (Continuous.isClosedEmbedding ?_ fun p q e => ?_).isEmbedding
  · refine continuous_iff_continuousAt.2 fun p => ?_
    exact ContinuousAt.comp (g := ψ)
      ((g.exterior_localDiffeomorph _
        (sphereTube_notMem_rings hA g.tubes hj _)).contMDiffAt.continuousAt)
      ((isOpenEmbedding_sphereTube hA j).continuous.comp (by fun_prop)).continuousAt
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hA.sphereTube_eq
      (g.exterior_injective (sphereTube_notMem_rings hA g.tubes hj _)
        (sphereTube_notMem_rings hA g.tubes hj _) e)).2
    exact Prod.ext h1 (Circle.ext h2)

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}
  {A : Bool → BlockArcs} (hend : ∀ b, (A b).endAt = arcEnd b) {L : SpatialFramedLink}
  {tube : Fin L.numComponents → ℝ × ℂ → E} {ring : W.Simplex 3 → Fin L.numComponents}
  {comp : (W.Simplex 3 × Bool) × Fin 4 → Fin L.numComponents}
  {T : IsPicturedTubes (blockRow W) (capRow W) strandUp (simplexPlace W)
    (fun ξ => A (isPositive W ξ)) (fingerSide W) L.toLink tube ring comp}
  {Y : ClosedOrientedManifold 3} {β : levelSet W.toAbstractSimplicialComplex level → Y.carrier}
  {torus : W.Simplex 2 → Circle × ℂ → Y.carrier}
  {t : W.Simplex 2 → Circle × ℂ → levelSet W.toAbstractSimplicialComplex level}
  (h : IsLevelModel W Y β torus)
  (S : IsPicturedSpace (fingerSide W) (fun ξ : W.Simplex 4 => levelPart W ξ.vertices)
    (fun τ : W.Simplex 3 => levelPart W τ.vertices) (fun ξ a => blockCoord ξ ⁻¹' blockRim a)
    (fun ξ a y => quarterTurn (meridian (arcSimplex ξ a).1 y.1)) t arcSimplex)
  (Q : StarPicture (T.archSystem (isBlockRow_level W hend).paired) (W.Simplex 4) (W.Simplex 2)
    (levelSet W.toAbstractSimplicialComplex level))
  (hregion : Q.region = fun ξ => levelPart W ξ.vertices)
  (hface : Q.face = fun τ => levelPart W τ.vertices) (htorus : Q.torus = t)

include hregion in
/-- The caps lie in the body. -/
theorem cap_mem_levelBody (i : W.Simplex 4) (v : E) : Q.cap i v ∈ levelBody W :=
  levelPart_subset_levelBody _
    (hregion ▸ Q.cap_mem i v : Q.cap i v ∈ (fun ξ => levelPart W ξ.vertices) i)

include hregion in
/-- The bodies of the regions lie in the body of the model. -/
theorem iUnion_body_subset : (⋃ i, Q.body i) ⊆ levelBody W := fun y hy => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  exact levelPart_subset_levelBody _ (hregion ▸ hi.1 : y ∈ (fun ξ => levelPart W ξ.vertices) i)

include h S hregion htorus in
/-- In the model the caps miss the tori. -/
theorem cap_ne_modelTorus (i : W.Simplex 4) (v : E) {Δ : W.Simplex 2} {p : Circle × ℂ}
    (hp : ‖p.2‖ ≤ 1) : β (Q.cap i v) ≠ torus Δ p := fun e => by
  rcases hp.lt_or_eq with hlt | heq
  · exact h.body_ne _ (cap_mem_levelBody hend Q hregion i v) Δ p hlt e
  · obtain ⟨-, hout, -⟩ := exists_picture_rim hend h S Q hregion htorus (ξ := i)
      ((h.rim_iff Δ _ (cap_mem_levelBody hend Q hregion i v)).2 ⟨p, heq, e⟩)
      (hregion ▸ Q.cap_mem i v : Q.cap i v ∈ (fun ξ => levelPart W ξ.vertices) i)
    exact hout ⟨v, (Q.picture_cap i v).symm⟩

include h S hregion htorus in
/-- The caps are open discs of the model. -/
theorem isOpenEmbedding_disc (i : W.Simplex 4) : IsOpenEmbedding fun v => β (Q.cap i v) := by
  have hcap := cap_mem_levelBody hend Q hregion i
  refine .of_continuous_injective_isOpenMap (h.continuousOn_body.comp_continuous
    (Q.continuous_cap i) hcap) (fun v w e => Q.injective_cap i (h.injOn_body (hcap v) (hcap w) e))
    fun U hU => ?_
  have hUo : IsOpen (Q.cap i '' U) := (Q.isOpenEmbedding_cap i).isOpenMap U hU
  have hcl : IsClosed (β '' (levelBody W \ Q.cap i '' U) ∪
      ⋃ Δ, torus Δ '' {p : Circle × ℂ | ‖p.2‖ ≤ 1}) :=
    ((isCompact_levelBody.diff hUo).image_of_continuousOn
      (h.continuousOn_body.mono sdiff_subset)).isClosed.union (isClosed_iUnion_of_finite fun Δ =>
        (isCompact_solidSet.image_of_continuousOn (h.continuousOn_torus Δ)).isClosed)
  convert hcl.isOpen_compl using 1
  refine Subset.antisymm (image_subset_iff.2 fun v hv => ?_) fun z hz => ?_
  · rintro (⟨y, ⟨hy, hyU⟩, e⟩ | hz)
    · exact hyU (h.injOn_body hy (hcap v) e ▸ mem_image_of_mem _ hv)
    · obtain ⟨Δ, p, hp, e⟩ := mem_iUnion.1 hz
      exact cap_ne_modelTorus hend h S Q hregion htorus i v hp e.symm
  · rcases h.cover z with ⟨y, hy, rfl⟩ | ⟨Δ, p, hp, e⟩
    · obtain ⟨v, hv, rfl⟩ : y ∈ Q.cap i '' U :=
        by_contra fun hn => hz (.inl ⟨y, ⟨hy, hn⟩, rfl⟩)
      exact ⟨v, hv, rfl⟩
    · exact absurd (.inr (mem_iUnion.2 ⟨Δ, p, hp.le, e⟩)) hz

include h hregion in
/-- A point of the model off the open discs is a body point or lies in an open torus. -/
theorem mem_body_or_modelTorus {z : Y.carrier}
    (hz : z ∈ (⋃ i, (fun v => β (Q.cap i v)) '' ball 0 1)ᶜ) :
    (∃ y ∈ ⋃ i, Q.body i, β y = z) ∨ ∃ Δ p, ‖(p : Circle × ℂ).2‖ < 1 ∧ torus Δ p = z := by
  rcases h.cover z with ⟨y, hy, rfl⟩ | ⟨Δ, p, hp, e⟩
  · obtain ⟨ξ, hξ⟩ := exists_levelPart_of_levelBody hy
    have hr : y ∈ Q.region ξ := by rw [hregion]; exact hξ
    refine .inl ⟨y, mem_iUnion.2 ⟨ξ, hr, fun ⟨v, hv, e⟩ => hz (mem_iUnion.2 ⟨ξ, v, hv, ?_⟩)⟩, rfl⟩
    show β (Q.cap ξ v) = β y
    rw [Q.cap_eq hr e.symm]
  · exact .inr ⟨Δ, p, hp, e⟩

include h in
/-- Maps of the body and of the tori that agree along the rims are one map of the model. -/
theorem exists_modelMap {X : Type} {F : levelSet W.toAbstractSimplicialComplex level → X}
    {G : W.Simplex 2 → Circle × ℂ → X}
    (hagree : ∀ Δ, ∀ y ∈ levelRim W Δ, ∀ p, ‖(p : Circle × ℂ).2‖ = 1 → β y = torus Δ p →
      F y = G Δ p) :
    ∃ f : Y.carrier → X, (∀ y ∈ levelBody W, f (β y) = F y) ∧
      ∀ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → f (torus Δ p) = G Δ p := by
  classical
  let f : Y.carrier → X := fun z => if hz : z ∈ β '' levelBody W then F hz.choose
    else G ((h.cover z).resolve_left hz).choose ((h.cover z).resolve_left hz).choose_spec.choose
  have hfB : ∀ y ∈ levelBody W, f (β y) = F y := fun y hy => by
    have hz : β y ∈ β '' levelBody W := mem_image_of_mem β hy
    simp only [f, dif_pos hz]
    rw [h.injOn_body hz.choose_spec.1 hy hz.choose_spec.2]
  refine ⟨f, hfB, fun Δ p hp => ?_⟩
  rcases hp.lt_or_eq with hlt | heq
  · have hz : torus Δ p ∉ β '' levelBody W := fun ⟨y, hy, e⟩ => h.body_ne y hy Δ p hlt e
    simp only [f, dif_neg hz]
    obtain ⟨hq, e⟩ := ((h.cover _).resolve_left hz).choose_spec.choose_spec
    obtain ⟨e1, e2⟩ := h.torus_inj _ Δ _ (show _ ≤ (1 : ℝ) from hq.le) p hp e
    rw [e2, e1]
  · obtain ⟨γ, -, hγ, -⟩ := exists_rimParam h Δ
    obtain ⟨a, w⟩ := p
    set c : Circle × Circle := (a, ⟨w, mem_sphere_zero_iff_norm.2 heq⟩)
    have hγc : β (γ c) = torus Δ (a, w) := (hγ c).2
    rw [← hγc, hfB _ (hγ c).1.1]
    exact hagree Δ _ (hγ c).1 (a, w) heq hγc

include h S hregion htorus in
/-- A map that is the cut map on the bodies and runs onto the tubes of the strands on the tori
glues the model less the discs to the sphere less the stars. -/
theorem joins_of_maps {N : Type} [TopologicalSpace N] {ψ : SphereThree → N}
    {σ' : Fin L.numComponents → ℝ × ℂ → N} {χ : SphereThree → N}
    (hχ : IsCutMap (T.archSystem (isBlockRow_level W hend).paired) χ ψ σ')
    {F : levelSet W.toAbstractSimplicialComplex level → N} (hFc : ContinuousOn F (⋃ i, Q.body i))
    (hFi : InjOn F (⋃ i, Q.body i)) (hF : ∀ i, ∀ y ∈ Q.region i, F y = χ (Q.picture i y))
    {G : W.Simplex 2 → Circle × ℂ → N} (hGc : ∀ Δ, Continuous (G Δ))
    (hGout : ∀ Δ p, ‖(p : Circle × ℂ).2‖ < 1 →
      G Δ p ∉ (T.archSystem (isBlockRow_level W hend).paired).cutImage ψ σ')
    (hGinj : ∀ Δ Δ' p p', G Δ p = G Δ' p' → Δ = Δ' ∧ p = p')
    (hGsur : ∀ z, z ∈ (T.archSystem (isBlockRow_level W hend).paired).cutImage ψ σ' ∨
      ∃ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 ∧ G Δ p = z)
    {f : Y.carrier → N} (hfB : ∀ y ∈ levelBody W, f (β y) = F y)
    (hfT : ∀ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → f (torus Δ p) = G Δ p) :
    let D := (⋃ i, (fun v => β (Q.cap i v)) '' ball 0 1)ᶜ
    let O := (⋃ i, Q.star i '' ball 0 1)ᶜ
    ContinuousOn f D ∧ f '' D ∪ χ '' O = univ ∧ InjOn f D ∧
      ∀ z ∈ D, ∀ q ∈ O, f z = χ q ↔
        ∃ i, ∃ v ∈ sphere (0 : E) 1, z = β (Q.cap i v) ∧ q = Q.star i v := by
  intro D O
  set B := ⋃ i, Q.body i
  have hBsub : B ⊆ levelBody W := iUnion_body_subset hend Q hregion
  have hcap := cap_mem_levelBody hend Q hregion
  have hcases : ∀ z ∈ D, _ := fun z hz => mem_body_or_modelTorus hend h Q hregion (z := z) hz
  have hDT : ∀ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → torus Δ p ∈ D := fun Δ p hp hd => by
    obtain ⟨i, v, -, e⟩ := mem_iUnion.1 hd
    exact cap_ne_modelTorus hend h S Q hregion htorus i v hp e
  have hFin : ∀ y ∈ B, F y ∈ (T.archSystem (isBlockRow_level W hend).paired).cutImage ψ σ' :=
    fun y hy => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      rw [hF i y hi.1, ← hχ.image_eq]
      exact mem_image_of_mem _ (Q.picture_mem_of_mem_body hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsolid : ∀ Δ, IsClosed (torus Δ '' {p : Circle × ℂ | ‖p.2‖ ≤ 1}) := fun Δ =>
      (isCompact_solidSet.image_of_continuousOn (h.continuousOn_torus Δ)).isClosed
    refine ContinuousOn.mono (s := β '' B ∪ ⋃ Δ, torus Δ '' {p : Circle × ℂ | ‖p.2‖ ≤ 1}) ?_
      fun z hz => ?_
    · have hBc : IsCompact B := isCompact_iUnion fun i =>
        (Q.isCompact_region i).of_isClosed_subset
          ((Q.continuousOn_picture i).preimage_isClosed_of_isClosed
            (Q.isCompact_region i).isClosed
            ((Q.isOpenEmbedding_outer i).isOpenMap _ isOpen_ball).isClosed_compl)
          inter_subset_left
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (hBc.image_of_continuousOn (h.continuousOn_body.mono hBsub)).isClosed
        (isClosed_iUnion_of_finite hsolid)
      · exact continuousOn_image_of_isCompact hBc (h.continuousOn_body.mono hBsub)
          (hFc.congr fun y hy => hfB y (hBsub hy))
      · exact LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) hsolid fun Δ =>
          continuousOn_image_of_isCompact isCompact_solidSet (h.continuousOn_torus Δ)
            ((hGc Δ).continuousOn.congr fun p hp => hfT Δ p hp)
    · rcases hcases z hz with ⟨y, hy, rfl⟩ | ⟨Δ, p, hp, e⟩
      exacts [.inl (mem_image_of_mem β hy), .inr (mem_iUnion.2 ⟨Δ, p, hp.le, e⟩)]
  · refine eq_univ_of_forall fun z => ?_
    rcases hGsur z with hz | ⟨Δ, p, hp, rfl⟩
    · rw [← hχ.image_eq] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      by_cases hs : q ∈ ⋃ i, Q.star i '' ball 0 1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
        obtain ⟨y, hy, rfl⟩ := Q.mem_cutExterior_iff.1 hq i
        have hb : y ∈ Q.body i := ⟨hy, fun h' => by
          rw [Q.image_outer i] at h'
          exact h' (image_mono ball_subset_closedBall hi)⟩
        have hyB : y ∈ B := mem_iUnion.2 ⟨i, hb⟩
        refine .inl ⟨β y, fun hd => ?_, (hfB y (hBsub hyB)).trans (hF i y hy)⟩
        obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 hd
        exact Q.body_subset hb
          (mem_iUnion.2 ⟨j, v, hv, h.injOn_body (hcap j v) (hBsub hyB) e⟩)
      · exact .inr ⟨q, hs, rfl⟩
    · exact .inl ⟨torus Δ p, hDT Δ p hp, hfT Δ p hp⟩
  · intro z hz z' hz' e
    rcases hcases z hz with ⟨y, hy, rfl⟩ | ⟨Δ, p, hp, rfl⟩ <;>
      rcases hcases z' hz' with ⟨y', hy', rfl⟩ | ⟨Δ', p', hp', rfl⟩
    · rw [hfB y (hBsub hy), hfB y' (hBsub hy')] at e
      rw [hFi hy hy' e]
    · rw [hfB y (hBsub hy), hfT Δ' p' hp'.le] at e
      exact absurd (e ▸ hFin y hy) (hGout Δ' p' hp')
    · rw [hfB y' (hBsub hy'), hfT Δ p hp.le] at e
      exact absurd (e.symm ▸ hFin y' hy') (hGout Δ p hp)
    · rw [hfT Δ p hp.le, hfT Δ' p' hp'.le] at e
      obtain ⟨rfl, rfl⟩ := hGinj _ _ _ _ e
      rfl
  · intro z hz q hq
    have hqC := Q.mem_cutExterior_of_notMem_stars hq
    constructor
    · intro e
      have he : f z ∈ (T.archSystem (isBlockRow_level W hend).paired).cutImage ψ σ' :=
        e ▸ hχ.image_eq ▸ mem_image_of_mem _ hqC
      rcases hcases z hz with ⟨y, hy, rfl⟩ | ⟨Δ, p, hp, rfl⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        rw [hfB y (hBsub hy), hF i y hi.1, hχ.eq_iff _ (Q.picture_mem_of_mem_body hi) _ hqC] at e
        rcases e with rfl | ⟨t', b, x, hx, -, rfl⟩
        · obtain ⟨v, hv, e⟩ := Q.exists_sphere_of_notMem (Q.mem_star_of_notMem_outer hi.2)
            fun h' => hq (mem_iUnion.2 ⟨i, h'⟩)
          exact ⟨i, v, hv, congrArg β
            (Q.cap_eq hi.1 (e.symm.trans (Q.outer_eq_star i v hv).symm)).symm, e.symm⟩
        · exact (hq (mem_iUnion.2 ⟨_, Q.cone_subset_ball t' (!b)
            (.inr (mem_image_of_mem _ (ArchSystem.archReflection_mem hx)))⟩)).elim
      · rw [hfT Δ p hp.le] at he
        exact absurd he (hGout Δ p hp)
    · rintro ⟨i, v, hv, rfl, rfl⟩
      rw [hfB _ (hcap i v), hF i _ (Q.cap_mem i v), Q.picture_cap, Q.outer_eq_star i v hv]

include h in
/-- Where a map is the tube of a strand turned by a quarter it is regular at the core of the torus
and frames the strand by the imaginary direction. -/
theorem regular_loop {n : ℕ} {e₃ : Fin n ≃ W.Simplex 3} {N : ClosedOrientedManifold 3}
    {ψ : SphereThree → N.carrier} {σ : Fin n → ℝ × ℂ → N.carrier}
    (g : (L.selectComponents (ringEmbedding (T.archSystem (isBlockRow_level W hend).paired)
      e₃)).toLink.IsSurgeryGluing N.orientation
        (ringSystem (T.archSystem (isBlockRow_level W hend).paired) e₃).tube ψ σ)
    {j : Fin L.numComponents} (hjr : j ∉ range ring) {ξ : W.Simplex 4} {a : Fin 10}
    (hj : comp (fingerSide W ξ ((A (isPositive W ξ)).endAt a false).1,
      ((A (isPositive W ξ)).endAt a false).2) = j)
    (hrun : L.toLink.RunsAlong
      (fun s => blockShift (simplexPlace W ξ) + (A (isPositive W ξ)).arc a s) (Ioo (-1) 2) true)
    {f : Y.carrier → N.carrier} {Δ : W.Simplex 2}
    (hf : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 / 2 →
      f (torus Δ p) = ψ (sphereTube tube j (p.1, Complex.I * p.2))) (u : ℝ) :
    let x := (torusBand W torus Δ u).proj
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧
      (Manifold.Orientation.ofOther Y.orientation).PreservesAt
        (Manifold.Orientation.ofOther N.orientation) f x ∧
      tangentMap (𝓡 3) (𝓡 3) f (torusBand W torus Δ u) =
        tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
          ⟨L.curve j u, normalField tube Complex.I j u⟩ := by
  intro x
  have hA : L.toLink.IsOpenTubeFamily tube := T.isOpenTubeFamily
  obtain ⟨r, hr, hcore⟩ := h.core Δ
  obtain ⟨hcd, hcp⟩ := hcore (u, 0) (by simpa using hr)
  let I' : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩
  have hturn := isOpenTubeFamily_turned hA I'
  let τ : ℝ × ℂ → E := fun q => tube j (q.1, (I' : ℂ) * q.2)
  have hτ0 : τ (u, 0) = L.curve j u := hturn.core j u
  have hlink : ∀ q : ℝ × ℂ, toSphereThree (τ q) = sphereTube tube j (tubeCover q |>.1,
      Complex.I * q.2) := fun q =>
    congrArg toSphereThree (onSolidTorus_tubeCover (hA.periodic j) (q.1, Complex.I * q.2)).symm
  have hx : τ (u, 0) ∈ ((L.selectComponents (ringEmbedding
      (T.archSystem (isBlockRow_level W hend).paired) e₃)).toLink.image)ᶜ := fun hm =>
    sphereTube_notMem_rings (A := T.archSystem (isBlockRow_level W hend).paired) hA g.tubes hjr _
      ⟨_, hm, hlink (u, 0)⟩
  have hd : ∀ z : ℂ, fderiv ℝ τ (u, 0) (0, z) =
      fderiv ℝ (tube j) (u, 0) (0, Complex.I * z) := fun z => by
    let M : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.mul ℝ ℂ (I' : ℂ))
    have : HasFDerivAt τ ((fderiv ℝ (tube j) (M (u, 0))).comp M) (u, 0) :=
      ((hA.smooth j).differentiable (by simp) _).hasFDerivAt.comp (u, (0 : ℂ)) M.hasFDerivAt
    simp [this.fderiv, M, I']
  have hd1 : fderiv ℝ τ (u, 0) (0, 1) = normalField tube Complex.I j u := by
    rw [hd, mul_one]; rfl
  have hdI : fderiv ℝ τ (u, 0) (0, Complex.I) = -normalField tube 1 j u := by
    rw [hd, Complex.I_mul_I, show ((0 : ℝ), (-1 : ℂ)) = -((0 : ℝ), (1 : ℂ)) by simp, map_neg]
    rfl
  have hd0 : fderiv ℝ τ (u, 0) (1, 0) = deriv (L.curve j) u := by
    have := hturn.fderiv_core j u
    rw [show fderiv ℝ τ (u, 0) = _ from this]
    simp [frameMap_apply]
  have hpos := frameDet_pos_of_ribbon hA (j := j) (A (isPositive W ξ)) a
    (blockShift (simplexPlace W ξ)) (hj ▸ T.block_tube ξ a) hrun u
  have hswap : frameDet (deriv (L.curve j) u) (normalField tube Complex.I j u)
      (-normalField tube 1 j u) = frameDet (deriv (L.curve j) u)
        (normalField tube 1 j u) (normalField tube Complex.I j u) := by
    simp [frameDet, Matrix.det_fin_three]
    ring
  have heq : f ∘ (torus Δ ∘ tubeCover) =ᶠ[𝓝 (u, 0)] (ψ ∘ toSphereThree) ∘ τ := by
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (show ‖(u, (0 : ℂ)).2‖ < (1 / 2 : ℝ) by simp)] with q hq
    show f (torus Δ (tubeCover q)) = ψ (toSphereThree (τ q))
    rw [hlink, hf (tubeCover q) (le_of_lt hq)]
    rfl
  obtain ⟨h1, h2, h3⟩ := regularAt_of_tube hcd hcp (g.isLocalDiffeomorphAt_comp_toSphereThree hx)
    (g.exterior_oriented _ hx) (hturn.smooth j) (hturn.deriv_bijective j _)
    (by rw [hd0, hd1, hdI, hswap]; exact hpos) heq
  refine ⟨h1, h2, Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)⟩
  · exact heq.self_of_nhds.trans (congrArg (ψ ∘ toSphereThree) hτ0)
  · rw [hd1, hτ0] at h3
    exact h3

include h S hregion hface htorus in
/-- **Surgery on the rings joins the level model to one sphere.** The loop at a triangle goes to
its strand, framed by the imaginary direction of the tube. -/
theorem isSphereJoin_of_picture (hstrand : ∀ z, Q.strand (strandTriangle W z.1 z.2) = comp z)
    (hrun : ∀ ξ a, L.toLink.RunsAlong
      (fun s => blockShift (simplexPlace W ξ) + (A (isPositive W ξ)).arc a s) (Ioo (-1) 2) true)
    {n : ℕ} (e₃ : Fin n ≃ W.Simplex 3) {N : ClosedOrientedManifold 3}
    {ψ : SphereThree → N.carrier} {σ : Fin n → ℝ × ℂ → N.carrier}
    (g : (L.selectComponents (ringEmbedding (T.archSystem (isBlockRow_level W hend).paired)
      e₃)).toLink.IsSurgeryGluing N.orientation
        (ringSystem (T.archSystem (isBlockRow_level W hend).paired) e₃).tube ψ σ)
    {m : ℕ} (e₂ : Fin m → W.Simplex 2) :
    IsSphereJoin (W.Simplex 4) Y (fun i => torusBand W torus (e₂ i)) N fun i u =>
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
        ⟨L.curve (Q.strand (e₂ i)) u, normalField tube Complex.I (Q.strand (e₂ i)) u⟩ := by
  have R := isBlockRow_level W hend
  let A₀ := T.archSystem R.paired
  have hA : L.toLink.IsOpenTubeFamily A₀.tube := T.isOpenTubeFamily
  have : Nonempty N.carrier := ⟨ψ (toSphereThree 0)⟩
  obtain ⟨σ', χ, hσ', hχ, hoff⟩ := exists_ringCutMap e₃ hA g
  obtain ⟨F, hFc, hFi, hF⟩ := Q.exists_regionMap hχ
  have hjr : ∀ Δ, Q.strand Δ ∉ range A₀.ring := fun Δ hm =>
    (Q.range_strand.subset (mem_range_self Δ) : Q.strand Δ ∈ (range A₀.ring)ᶜ) hm
  choose H hHc hHb hH2 hHnear hHrim using exists_torusExtension hend h S Q hregion hface htorus
    hstrand hrun hχ hoff (fun j hj => isEmbedding_strandTorus hA g hj) hFc hFi hF
  have hnotF : ∀ Δ p, sphereTube A₀.tube (Q.strand Δ) p ∉
      (L.selectComponents (ringEmbedding A₀ e₃)).toLink.sphereImage := fun Δ p =>
    sphereTube_notMem_rings hA g.tubes (hjr Δ) p
  let G : W.Simplex 2 → Circle × ℂ → N.carrier := fun Δ p =>
    ψ (sphereTube A₀.tube (Q.strand Δ) (H Δ p))
  have hnorm : ∀ Δ p, ‖(H Δ p).2‖ = ‖(p : Circle × ℂ).2‖ := fun Δ p => by
    rw [hH2, norm_mul, Complex.norm_I, one_mul]
  have hGinj : ∀ Δ Δ' p p', G Δ p = G Δ' p' → Δ = Δ' ∧ p = p' := fun Δ Δ' p p' e => by
    obtain ⟨hj, hp⟩ := hA.sphereTube_eq (g.exterior_injective (hnotF Δ _) (hnotF Δ' _) e)
    obtain rfl := Q.injective_strand hj
    exact ⟨rfl, (hHb Δ).1 hp⟩
  obtain ⟨f, hfB, hfT⟩ := exists_modelMap h (F := F) (G := G)
    fun Δ y hy p hp e => (hHrim Δ y hy p hp e).2
  obtain ⟨hc, hcov, hinj, hiff⟩ := joins_of_maps hend h S Q hregion htorus hχ hFc hFi hF (G := G)
    (fun Δ => continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := ψ)
      (f := fun p => sphereTube A₀.tube (Q.strand Δ) (H Δ p))
      ((g.exterior_localDiffeomorph _ (hnotF Δ (H Δ p))).contMDiffAt.continuousAt)
      ((isOpenEmbedding_sphereTube hA _).continuous.comp (hHc Δ)).continuousAt)
    (fun Δ p hp => strand_notMem_cutImage hA g hσ' (hjr Δ) (by rwa [hnorm]))
    hGinj (fun z => (exists_strand_or_mem_cutImage g hσ' z).imp_right
      fun ⟨j, hj, p, hp, e⟩ => by
        obtain ⟨Δ, rfl⟩ : j ∈ range Q.strand := by rw [Q.range_strand]; exact hj
        obtain ⟨p', rfl⟩ := (hHb Δ).2 p
        exact ⟨Δ, p', by rw [← hnorm Δ p']; exact hp.le, e⟩)
    hfB hfT
  refine ⟨fun i v => β (Q.cap i v), Q.star, f, χ,
    fun i => ⟨isOpenEmbedding_disc hend h S Q hregion htorus i, fun l u ⟨v, e⟩ => ?_⟩,
    Q.isOpenEmbedding_star, fun i j hij => ?_, Q.disjoint_star, hc,
    hχ.continuousOn.mono fun q hq => Q.mem_cutExterior_of_notMem_stars hq, hcov, hinj,
    Q.injOn_cutMap hχ, hiff, fun l u => ?_⟩
  · exact h.body_ne _ (cap_mem_levelBody hend Q hregion i v) _ _ (by simp [tubeCover]) e
  · refine disjoint_left.2 fun z ⟨v, _, hv⟩ ⟨w, _, hw⟩ => hij ?_
    have e := h.injOn_body (cap_mem_levelBody hend Q hregion i v)
      (cap_mem_levelBody hend Q hregion j w) (hv.trans hw.symm)
    exact Q.eq_of_cap_mem (i := i) (v := v) (j := j) (e ▸ Q.cap_mem j w)
  · obtain ⟨ξ, a, -, ha, -⟩ := h.sector (e₂ l)
    exact regular_loop hend h g (hjr (e₂ l)) (j := Q.strand (e₂ l)) (ξ := ξ) (a := a)
      (by rw [← hstrand (_, _), hend, strandTriangle_arcEnd, ha]) (hrun ξ a)
      (fun p hp => by
        show f (torus (e₂ l) p) = ψ (sphereTube A₀.tube (Q.strand (e₂ l)) _)
        rw [hfT _ p (hp.trans (by norm_num)), ← hHnear (e₂ l) p.1 p.2 hp]) u

end HandleCalculus.ChainMail

end
