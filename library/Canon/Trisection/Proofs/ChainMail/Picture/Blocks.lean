/-
Block pictures from maps of thin holes, with the turn of the meridional angles named.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.First
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockChain.Last
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEnds.Tubes
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockExteriorMap
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStartTurn
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockWaypointMap

/-!
# The block pictures with their map of angles

The other part of the library gives pictures of the blocks of both signs with some map of meridional angles.
The orientation of the level needs that map: it is the quarter turn.  Its construction is followed
here with the quarter turn in the statements.

## Main results

* `HandleCalculus.ChainMail.exists_endsMap_quarterTurn`
* `HandleCalculus.ChainMail.exists_blockPicture_of_maps`
-/

open Set Metric Function Topology Filter Real
open Canon (SphereThree toSphereThree)
open Canon.CraneYetter

noncomputable section

namespace HandleCalculus.ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A quarter turn of the circle of angles. -/
def quarterTurn : Circle ≃ₜ Circle :=
  Homeomorph.mulLeft (⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩ : Circle)

theorem coe_quarterTurn (a : Circle) : (quarterTurn a : ℂ) = Complex.I * a := rfl

/-- A thin tube enters the node regions beyond the times of their spheres. -/
private theorem endTube_mem_node (j : Fin 10) {R u : ℝ} (hR : R ≤ 1 / 4)
    (hu : u ∈ Icc 0 endLength) (hu' : u ∉ Icc R (endLength - R)) {w : ℂ} (hw : 3 * ‖w‖ < R) :
    ∃ k, endTube j (u, w) ∈ endNode k '' {x | nodeScale x < R} := by
  have key : ∀ m t, 0 ≤ t → t < R → nodeScale (t • legDir m + legSection m w) < R :=
      fun m t h0 h1 => by
    rcases le_or_gt ‖w‖ t with h | h
    · rwa [nodeScale_leg m h]
    · linarith [nodeScale_leg_le m h0 w]
  rw [mem_Icc, not_and_or, not_le, not_le] at hu'
  rcases hu' with h | h
  · exact ⟨_, _, key _ u hu.1 h, (endTube_of_le j (by linarith) w).symm⟩
  · exact ⟨_, _, key _ _ (by linarith [hu.2]) (by linarith),
      (endTube_of_ge j (by linarith) w).symm⟩

/-- A homeomorphism of space carries thin holes of the last waypoint onto the model of the positive
block, and along the tubes it is the quarter turn of the angles. -/
theorem exists_endsMap_quarterTurn :
    ∀ η > 0, ∃ R₁ > 0, ∀ R ∈ Ioc 0 R₁, ∃ r₁ > 0, ∀ r : Fin 10 → ℝ → ℝ,
    (∀ j, ContinuousOn (r j) (Icc 0 endLength) ∧ ∀ u ∈ Icc 0 endLength, r j u ∈ Ioc 0 r₁) →
    (∃ a b : ℝ, ∀ j, ∀ u ∈ Icc 0 η, r j u = a + b * u ∧ r j (endLength - u) = a + b * u) →
    ∃ (G : E ≃ₜ E) (h : E → ℂ × ℝ),
      G '' endHoles R r = (⋃ k, modelCone k) ∪ positiveArcs.cutTubes ∧
      (∀ k, ∀ z ∉ endHoles R r,
          z ∈ endNode k '' {x | nodeScale x = R} ↔ G z ∈ modelConeBoundary k) ∧
      (∀ k x, nodeScale x = R → endNode k x ∉ endHoles R r → G (endNode k x) =
        fingerPoint k (if fingerSign true k then h x else fingerMirror (h x))) ∧
      (∀ j, ∀ z ∉ endHoles R r,
        z ∈ endTube j '' {p | p.1 ∈ Icc 0 endLength ∧ ‖p.2‖ = r j p.1} ↔
          ∃ q : ℝ × ℂ, ‖q.2‖ = 1 ∧ ribbonTube (positiveArcs.arc j) q 1 ≤ 24 - 1 / 16 ∧
            G z = ribbonTube (positiveArcs.arc j) q) ∧
      ∀ j, ∀ u ∈ Icc 0 endLength, ∀ m : Circle, endTube j (u, r j u * m) ∉ endHoles R r →
        ∃ s, G (endTube j (u, r j u * m)) =
          ribbonTube (positiveArcs.arc j) (s, (quarterTurn m : ℂ)) := by
  obtain ⟨R₀, hR₀, hR₀', hB⟩ := exists_conicalTubes
  obtain ⟨δ₀, hδ₀, hΩ⟩ := exists_blockEnds
  intro η hη
  refine ⟨min (min R₀ δ₀) η, lt_min (lt_min hR₀ hδ₀) hη, fun R hR => ?_⟩
  set c : ℝ := 1 / 40000 with hc
  have hR0 := hR.1
  have hRR : R ≤ R₀ := hR.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hR4 : R ≤ 1 / 4 := hRR.trans hR₀'
  have hRη : R ≤ η := hR.2.trans (min_le_right _ _)
  refine ⟨c * R / 8, by positivity, fun r hr ⟨a, b₀, hab⟩ => ?_⟩
  obtain ⟨B, b, hBnode, hBb, hb, hBwall, hBtube⟩ := hB R ⟨hR0, hRR⟩ c ⟨by norm_num [hc], le_rfl⟩
    r hr ⟨a + b₀ * R, fun j => hab j R ⟨hR0.le, hRη⟩⟩
  obtain ⟨Ω, H, hΩH, hΩnode, hΩsphere, hΩline⟩ :=
    hΩ R ⟨hR0, hR.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩ c
      ⟨by norm_num [hc], by norm_num [hc]⟩
  have hrR : ∀ j, ∀ u ∈ Icc 0 endLength, ∀ w : ℂ, ‖w‖ ≤ r j u → 3 * ‖w‖ < R := fun j u hu w hw => by
    have := ((hr j).2 u hu).2
    simp only [hc] at this
    linarith
  -- outside the holes a point of a tube is between the node spheres
  have hmid : ∀ j, ∀ u ∈ Icc 0 endLength, ∀ w : ℂ, ‖w‖ = r j u →
      endTube j (u, w) ∉ endHoles R r → u ∈ Icc R (endLength - R) := fun j u hu w hw hz => by
    by_contra h
    exact hz (.inl (mem_iUnion.2 (endTube_mem_node j hR4 hu h (hrR j u hu w hw.le))))
  -- the holes are the nodes and the tubes between their spheres
  have hA : endHoles R r = (⋃ k, endNode k '' {x | nodeScale x < R}) ∪
      ⋃ j, endTube j '' {p | p.1 ∈ Icc R (endLength - R) ∧ ‖p.2‖ < r j p.1} := by
    refine subset_antisymm (union_subset subset_union_left (iUnion_subset fun j => ?_))
      (union_subset_union_right _ (iUnion_mono fun j => image_mono fun p hp =>
        ⟨⟨hR0.le.trans hp.1.1, by linarith [hp.1.2]⟩, hp.2⟩))
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    by_cases h : u ∈ Icc R (endLength - R)
    · exact .inr (mem_iUnion.2 ⟨j, _, ⟨h, hw⟩, rfl⟩)
    · exact .inl (mem_iUnion.2 (endTube_mem_node j hR4 hu h (hrR j u hu w hw.le)))
  -- a meridional circle goes to one of a ribbon
  have hwall : ∀ j, ∀ u ∈ Icc R (endLength - R), ∀ e : ℂ, ‖e‖ = 1 → ∃ s ∈ Icc (-23 / 16 : ℝ)
      (39 / 16),
      Ω (B (endTube j (u, r j u • e))) = ribbonTube (positiveArcs.arc j) (s, Complex.I * e) :=
    fun j u hu e he => by
      rw [hBwall j u hu e he]
      obtain ⟨s, hs, h⟩ := (hΩline j e he.le).subset
        (mem_image_of_mem Ω (mem_image_of_mem (endLine c j e) hu))
      exact ⟨s, hs, h.symm⟩
  refine ⟨B.trans Ω, H ∘ b, ?_, fun k z _ => ?_, fun k x hx _ => ?_, fun j z hz => ?_,
    fun j u hu m hz => ?_⟩
  · rw [hA, show ⇑(B.trans Ω) = Ω ∘ B from rfl, image_comp, image_union, image_union,
        cutTubes_positiveArcs]
    simp only [image_iUnion, hBtube, hBnode (fun s => s < R) (fun s hs => hs.le), hΩnode]
    refine congrArg _ (iUnion_congr fun j => iUnion_congr fun e => iUnion_congr fun he => ?_)
    exact hΩline j e (mem_ball_zero_iff.1 he).le
  · rw [← hΩsphere k, Homeomorph.trans_apply, Ω.injective.mem_set_image]
    conv_rhs => rw [← hBnode (fun s => s = R) (fun s hs => hs.le) k, B.injective.mem_set_image]
  · rw [Homeomorph.trans_apply, hBb k x hx, hΩH k _ (hb x hx)]
    rfl
  · constructor
    · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      have hr0 := ((hr j).2 u hu).1
      have he : ‖(r j u)⁻¹ • w‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, hw, inv_mul_cancel₀ hr0.ne']
      obtain ⟨s, hs, h⟩ := hwall j u (hmid j u hu w hw hz) _ he
      rw [smul_inv_smul₀ hr0.ne'] at h
      have hq : ‖Complex.I * (r j u)⁻¹ • w‖ = 1 := by rw [norm_mul, Complex.norm_I, one_mul, he]
      exact ⟨(s, _), hq, (ribbonTube_le_top_iff j s hq.le).2 hs, h⟩
    · rintro ⟨⟨s, v⟩, hv, hs, h⟩
      have hI : Complex.I * (-Complex.I * v) = v := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      have he : ‖-Complex.I * v‖ = 1 := by simpa using hv
      have hline := (hΩline j _ he.le).symm.subset
        (mem_image_of_mem _ ((ribbonTube_le_top_iff j s hv.le).1 hs))
      simp only [hI, ← h, Homeomorph.trans_apply, Ω.injective.mem_set_image] at hline
      obtain ⟨u, hu, hz'⟩ := hline
      have hu0 : u ∈ Icc 0 endLength := ⟨hR0.le.trans hu.1, by linarith [hu.2]⟩
      rw [← hBwall j u hu _ he] at hz'
      refine ⟨_, ⟨hu0, ?_⟩, B.injective hz'⟩
      rw [norm_smul, Real.norm_of_nonneg ((hr j).2 u hu0).1.le, he, mul_one]
  · rw [← Complex.real_smul] at hz ⊢
    have hw : ‖r j u • (m : ℂ)‖ = r j u := by
      rw [norm_smul, Real.norm_of_nonneg ((hr j).2 u hu).1.le, Circle.norm_coe, mul_one]
    obtain ⟨s, -, h⟩ := hwall j u (hmid j u hu _ hw hz) m (Circle.norm_coe m)
    exact ⟨s, h⟩

theorem exists_blockPicture_of_maps
    (hround : ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      ∃ (Ξ : (Fin 5 → ℝ) → Fin 5 → ℝ) (θ : (Fin 4 → ℝ) → E),
        ContinuousOn Ξ (blockExterior level corner) ∧ InjOn Ξ (blockExterior level corner) ∧
        Ξ '' blockExterior level corner =
          {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} \ roundHoles δ ε ∧
        (∀ k, ∀ y ∈ blockExterior level corner,
          y ∈ blockFaceSet true k ↔ Ξ y ∈ nodePoint (fingerFace true k) '' {x | nodeScale x = δ}) ∧
        (∀ k, ∀ y ∈ blockExterior level corner ∩ blockFaceSet true k,
          Ξ y = nodePoint (fingerFace true k) (δ • θ (y ∘ (fingerFace true k).succAbove))) ∧
        (∀ j, ∀ y ∈ blockExterior level corner,
          y ∈ blockRim j ↔ Ξ y ∈ arcTube j '' {p | p.1 ∈ Icc 0 1 ∧ ‖p.2‖ = ε}) ∧
        ∀ j, ∀ y ∈ blockExterior level corner ∩ blockRim j, ∃ s ∈ Icc (0 : ℝ) 1,
          Ξ y = arcTube j (s, (ε : ℂ) * meridian (arcTriangle j) y))
    (hwaypoint : ∃ (Φ : (Fin 5 → ℝ) → SphereThree) (κ η : ℝ) (σ ρ : Fin 10 → ℝ → ℝ),
      0 < κ ∧ 0 < η ∧
      ContinuousOn Φ {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} ∧
      BijOn Φ {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} univ ∧
      (∀ k x, ‖x‖ < η →
        Φ (nodePoint (fingerFace true k) (κ • x)) = toSphereThree (endNode k x)) ∧
      (∀ j, ContinuousOn (σ j) (Icc 0 endLength) ∧ StrictMonoOn (σ j) (Icc 0 endLength) ∧
        σ j 0 = 0 ∧ σ j endLength = 1 ∧ ContinuousOn (ρ j) (Icc 0 endLength) ∧
        (∀ u ∈ Icc 0 endLength, 0 < ρ j u) ∧
        ∀ u ∈ Icc 0 η, σ j u = 8 * κ * u / (1 + 10 * κ * u) ∧
          σ j (endLength - u) = 1 - 8 * κ * u / (1 + 10 * κ * u) ∧
          ρ j u = 20 * κ / (1 + 10 * κ * u) ∧ ρ j (endLength - u) = 20 * κ / (1 + 10 * κ * u)) ∧
      ∀ j, ∀ u ∈ Icc 0 endLength, ∀ w : ℂ, ‖w‖ < η →
        Φ (tubePoint (fingerFace true (arcEnd true j false).1)
            (fingerFace true (arcEnd true j true).1) (arcTriangle j) (σ j u, ρ j u • w)) =
          toSphereThree (endTube j (u, w)))
    (hends : ∀ η > 0, ∃ R₁ > 0, ∀ R ∈ Ioc 0 R₁, ∃ r₁ > 0, ∀ r : Fin 10 → ℝ → ℝ,
      (∀ j, ContinuousOn (r j) (Icc 0 endLength) ∧ ∀ u ∈ Icc 0 endLength, r j u ∈ Ioc 0 r₁) →
      (∃ a b : ℝ, ∀ j, ∀ u ∈ Icc 0 η, r j u = a + b * u ∧ r j (endLength - u) = a + b * u) →
      ∃ (G : E ≃ₜ E) (h : E → ℂ × ℝ),
        G '' endHoles R r = (⋃ k, modelCone k) ∪ positiveArcs.cutTubes ∧
        (∀ k, ∀ z ∉ endHoles R r,
            z ∈ endNode k '' {x | nodeScale x = R} ↔ G z ∈ modelConeBoundary k) ∧
        (∀ k x, nodeScale x = R → endNode k x ∉ endHoles R r → G (endNode k x) =
          fingerPoint k (if fingerSign true k then h x else fingerMirror (h x))) ∧
        (∀ j, ∀ z ∉ endHoles R r,
          z ∈ endTube j '' {p | p.1 ∈ Icc 0 endLength ∧ ‖p.2‖ = r j p.1} ↔
            ∃ q : ℝ × ℂ, ‖q.2‖ = 1 ∧ ribbonTube (positiveArcs.arc j) q 1 ≤ 24 - 1 / 16 ∧
              G z = ribbonTube (positiveArcs.arc j) q) ∧
        ∀ j, ∀ u ∈ Icc 0 endLength, ∀ m : Circle, endTube j (u, r j u * m) ∉ endHoles R r →
          ∃ s, G (endTube j (u, r j u * m)) =
            ribbonTube (positiveArcs.arc j) (s, (quarterTurn m : ℂ))) :
    ∃ H : (Fin 4 → ℝ) → ℂ × ℝ, ∀ b : Bool, ∃ B : BlockArcs,
      B.endAt = arcEnd b ∧ HasBlockShadow b B ∧
      Nonempty (BlockPicture B (blockExterior (ι := Fin 5) level corner) (blockFaceSet b)
        (fun k y => if fingerSign b k then H (y ∘ (fingerFace b k).succAbove)
          else fingerMirror (H (y ∘ (fingerFace b k).succAbove)))
        blockRim fun j y => quarterTurn (meridian (arcTriangle j) y)) := by
  set bdy : Set (Fin 5 → ℝ) := {y | y ∈ stdSimplex ℝ (Fin 5) ∧ ∃ i, y i = 0} with hbdy
  obtain ⟨Φ, κ, η, σ, ρ, hκ, hη, hΦc, hΦ, hnode, hσρ, htube⟩ := hwaypoint
  obtain ⟨δ₀, hδ₀, hround⟩ := hround
  obtain ⟨R₁, hR₁, hends⟩ := hends η hη
  -- the radius of the nodes
  set δ := min (min δ₀ (1 / 36)) (κ * min R₁ (η / 18)) with hδdef
  have hm : 0 < min R₁ (η / 18) := lt_min hR₁ (by linarith)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ (by norm_num)) (mul_pos hκ hm)
  obtain ⟨ε₀, hε₀, hround⟩ :=
    hround δ ⟨hδ, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hδ4 : δ ≤ 1 / 36 := (min_le_left _ _).trans (min_le_right _ _)
  set R := δ / κ with hRdef
  have hR : 0 < R := div_pos hδ hκ
  have hRm : R ≤ min R₁ (η / 18) := (div_le_iff₀' hκ).2 (min_le_right _ _)
  have hRη : 9 * R < η := by linarith [hRm.trans (min_le_right R₁ (η / 18))]
  obtain ⟨r₁, hr₁, hends⟩ := hends R ⟨hR, hRm.trans (min_le_left _ _)⟩
  -- the radius of the tubes
  have hL : (0 : ℝ) ≤ endLength := by norm_num [endLength]
  have hlow : ∀ j, ∃ c > 0, ∀ u ∈ Icc 0 endLength, c ≤ ρ j u := fun j =>
    isCompact_Icc.exists_forall_le' (hσρ j).2.2.2.2.1 (hσρ j).2.2.2.2.2.1
  choose low hlow0 hlow using hlow
  set c := Finset.univ.inf' Finset.univ_nonempty low with hcdef
  have hc : 0 < c := (Finset.lt_inf'_iff _).2 fun j _ => hlow0 j
  set ε := min ε₀ (min r₁ (η / 2) * c) with hεdef
  have hε : 0 < ε := lt_min hε₀ (mul_pos (lt_min hr₁ (by linarith)) hc)
  set r : Fin 10 → ℝ → ℝ := fun j u => ε / ρ j u with hrdef
  have hr : ∀ j, ∀ u ∈ Icc 0 endLength, 0 < r j u ∧ r j u ≤ min r₁ (η / 2) := fun j u hu => by
    have hρ := (hσρ j).2.2.2.2.2.1 u hu
    refine ⟨div_pos hε hρ, (div_le_iff₀ hρ).2 ((min_le_right _ _).trans ?_)⟩
    exact mul_le_mul_of_nonneg_left ((Finset.inf'_le low (Finset.mem_univ j)).trans (hlow j u hu))
      (le_min hr₁.le (by linarith))
  obtain ⟨G, h, hG, hGface, hGh, hGrim, hGg⟩ := hends r
    (fun j => ⟨continuousOn_const.div (hσρ j).2.2.2.2.1 fun u hu =>
        ((hσρ j).2.2.2.2.2.1 u hu).ne',
      fun u hu => ⟨(hr j u hu).1, (hr j u hu).2.trans (min_le_left _ _)⟩⟩)
    ⟨ε / (20 * κ), ε / 2, fun j u hu => by
      obtain ⟨-, -, h1, h2⟩ := (hσρ j).2.2.2.2.2.2 u hu
      simp only [hrdef, h1, h2, and_self]
      field_simp
      ring⟩
  obtain ⟨Ξ, θ, hΞc, hΞi, hΞ, hΞface, hΞθ, hΞrim, hΞm⟩ := hround ε ⟨hε, min_le_left _ _⟩
  -- what the waypoint map does to nodes and tubes
  have hΦnode : ∀ k x, nodeScale x ≤ δ → nodePoint (fingerFace true k) x ∈ bdy ∧
      Φ (nodePoint (fingerFace true k) x) = toSphereThree (endNode k (κ⁻¹ • x)) ∧
      nodeScale (κ⁻¹ • x) = nodeScale x / κ := fun k x hx => by
    have e : nodeScale (κ⁻¹ • x) = nodeScale x / κ := by
      rw [nodeScale_smul (inv_nonneg.2 hκ.le), inv_mul_eq_div]
    refine ⟨nodePoint_mem _ ((norm_le_nine_mul_nodeScale x).trans (by linarith)), ?_, e⟩
    rw [← hnode k _ ?_, smul_inv_smul₀ hκ.ne']
    refine lt_of_le_of_lt ((norm_le_nine_mul_nodeScale _).trans ?_) hRη
    rw [e, hRdef]
    gcongr
  have hΦtube : ∀ j u, u ∈ Icc 0 endLength → ∀ w : ℂ, ‖w‖ ≤ ε →
      Φ (arcTube j (σ j u, w)) = toSphereThree (endTube j (u, (ρ j u)⁻¹ • w)) ∧
        ‖(ρ j u)⁻¹ • w‖ = ‖w‖ / ρ j u := fun j u hu w hw => by
    have hρ := (hσρ j).2.2.2.2.2.1 u hu
    have e : ‖(ρ j u)⁻¹ • w‖ = ‖w‖ / ρ j u := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div]
    refine ⟨?_, e⟩
    rw [← htube j u hu _ ?_, smul_inv_smul₀ hρ.ne', arcTube]
    calc ‖(ρ j u)⁻¹ • w‖ = ‖w‖ / ρ j u := e
      _ ≤ r j u := by simp only [hrdef]; gcongr
      _ < η := lt_of_le_of_lt ((hr j u hu).2.trans (min_le_right _ _)) (by linarith)
  have hσ : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc 0 endLength, σ j u = s := fun j s hs => by
    have := intermediate_value_Icc hL (hσρ j).1
    rw [(hσρ j).2.2.1, (hσρ j).2.2.2.1] at this
    exact this hs
  have hσ' : ∀ j, ∀ u ∈ Icc 0 endLength, σ j u ∈ Icc (0 : ℝ) 1 := fun j u hu => by
    obtain ⟨-, hmono, h0, h1, -⟩ := hσρ j
    exact ⟨h0 ▸ hmono.monotoneOn (left_mem_Icc.2 hL) hu hu.1,
      h1 ▸ hmono.monotoneOn hu (right_mem_Icc.2 hL) hu.2⟩
  -- the composed picture
  obtain ⟨G', hG'⟩ := exists_sphereThree_extension G
  set X := blockExterior (ι := Fin 5) level corner with hX
  have hmem : ∀ y ∈ X, Ξ y ∈ bdy ∧ Ξ y ∉ roundHoles δ ε := fun y hy => by
    have : Ξ y ∈ bdy \ roundHoles δ ε := hΞ ▸ mem_image_of_mem Ξ hy
    exact this
  have hkey : ∀ y ∈ X, ∀ z, Φ (Ξ y) = toSphereThree z → z ∉ endHoles R r := by
    rintro y hy z e (hz | hz)
    · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hz
      have hx' : nodeScale (κ • x) < δ := by
        rw [nodeScale_smul hκ.le]
        exact (lt_div_iff₀' hκ).1 hx
      have := hΦ.injOn (hmem y hy).1 (hΦnode k _ hx'.le).1
        (by rw [e, (hΦnode k _ hx'.le).2.1, inv_smul_smul₀ hκ.ne'])
      exact (hmem y hy).2 (.inl (mem_iUnion.2 ⟨k, _, hx', this.symm⟩))
    · obtain ⟨j, ⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ := mem_iUnion.1 hz
      have hρ := (hσρ j).2.2.2.2.2.1 u hu
      have hw' : ‖ρ j u • w‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
        exact (lt_div_iff₀' hρ).1 hw
      have := hΦ.injOn (hmem y hy).1 (arcTube_mem j (σ j u, ρ j u • w))
        (by rw [e, (hΦtube j u hu _ hw'.le).1, inv_smul_smul₀ hρ.ne'])
      exact (hmem y hy).2 (.inr (mem_iUnion.2 ⟨j, _, ⟨hσ' j u hu, hw'⟩, this.symm⟩))
  have hpre : ∀ y ∈ X, ∀ w, G' (Φ (Ξ y)) = toSphereThree w →
      ∃ z ∉ endHoles R r, Φ (Ξ y) = toSphereThree z ∧ G z = w := fun y hy w e => by
    have hz : Φ (Ξ y) = toSphereThree (G.symm w) :=
      G'.injective (by rw [e, hG', G.apply_symm_apply])
    exact ⟨_, hkey y hy _ hz, hz, G.apply_symm_apply w⟩
  have himage : (fun y => G' (Φ (Ξ y))) '' X =
      (toSphereThree '' ((⋃ k, modelCone k) ∪ positiveArcs.cutTubes))ᶜ := by
    have hout : (fun y => Φ (Ξ y)) '' X = (toSphereThree '' endHoles R r)ᶜ := by
      refine Subset.antisymm ?_ fun q hq => ?_
      · rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
        exact hkey y hy z e.symm hz
      · obtain ⟨y, hy, rfl⟩ := hΦ.surjOn (mem_univ q)
        obtain ⟨x, hx, rfl⟩ : y ∈ Ξ '' X := by
          rw [hΞ]
          refine ⟨hy, ?_⟩
          rintro (h' | h')
          · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 h'
            obtain ⟨-, e, en⟩ := hΦnode k x (le_of_lt hx)
            exact hq ⟨_, .inl (mem_iUnion.2 ⟨k, _, en.trans_lt
              ((div_lt_div_iff_of_pos_right hκ).2 hx), rfl⟩), e.symm⟩
          · obtain ⟨j, ⟨s, w⟩, ⟨hs, hw⟩, rfl⟩ := mem_iUnion.1 h'
            obtain ⟨u, hu, rfl⟩ := hσ j s hs
            obtain ⟨e, en⟩ := hΦtube j u hu w hw.le
            exact hq ⟨_, .inr (mem_iUnion.2 ⟨j, _, ⟨hu, en.trans_lt
              ((div_lt_div_iff_of_pos_right ((hσρ j).2.2.2.2.2.1 u hu)).2 hw)⟩, rfl⟩), e.symm⟩
        exact mem_image_of_mem _ hx
    rw [← image_image G' (fun y => Φ (Ξ y)) X, hout, image_compl_eq G'.bijective, image_image,
      ← hG, image_image]
    simp only [hG']
  -- the face of a finger
  have hface : ∀ k, ∀ y ∈ X, y ∈ blockFaceSet true k ↔
      G' (Φ (Ξ y)) ∈ toSphereThree '' modelConeBoundary k := fun k y hy => by
    rw [hΞface k y hy]
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨-, e', en⟩ := hΦnode k x (le_of_eq hx)
      rw [e] at e'
      rw [e', hG']
      exact mem_image_of_mem _ ((hGface k _ (hkey y hy _ e')).1
        ⟨_, en.trans (congrArg (· / κ) hx), rfl⟩)
    · rintro ⟨w, hw, e⟩
      obtain ⟨z, hz, ez, rfl⟩ := hpre y hy w e.symm
      obtain ⟨x, hx, rfl⟩ := (hGface k z hz).2 hw
      have hx' : nodeScale (κ • x) = δ := by
        rw [nodeScale_smul hκ.le, show nodeScale x = R from hx, hRdef, mul_div_cancel₀ _ hκ.ne']
      exact ⟨κ • x, hx', (hΦ.injOn (hmem y hy).1
        (hΦnode k _ hx'.le).1
        (by rw [ez, (hΦnode k _ hx'.le).2.1, inv_smul_smul₀ hκ.ne'])).symm⟩
  -- the rim of an arc
  have hrim : ∀ j, ∀ y ∈ X, y ∈ blockRim j ↔ ∃ p : ℝ × ℂ, ‖p.2‖ = 1 ∧
      ribbonTube (positiveArcs.arc j) p 1 ≤ 24 - 1 / 16 ∧
      G' (Φ (Ξ y)) = toSphereThree (ribbonTube (positiveArcs.arc j) p) := fun j y hy => by
    rw [hΞrim j y hy]
    constructor
    · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, e⟩
      obtain ⟨u, hu, rfl⟩ := hσ j s hs
      obtain ⟨e', en⟩ := hΦtube j u hu w hw.le
      rw [e] at e'
      obtain ⟨q, hq, hq', eq⟩ := (hGrim j _ (hkey y hy _ e')).1
        ⟨_, ⟨hu, show ‖(ρ j u)⁻¹ • w‖ = ε / ρ j u by rw [en, hw]⟩, rfl⟩
      exact ⟨q, hq, hq', by rw [e', hG', eq]⟩
    · rintro ⟨q, hq, hq', e⟩
      obtain ⟨z, hz, ez, eG⟩ := hpre y hy _ e
      obtain ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ := (hGrim j z hz).2 ⟨q, hq, hq', eG⟩
      have hρ := (hσρ j).2.2.2.2.2.1 u hu
      have hw' : ‖ρ j u • w‖ = ε := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le,
          show ‖w‖ = ε / ρ j u from hw, mul_div_cancel₀ _ hρ.ne']
      exact ⟨(σ j u, ρ j u • w), ⟨hσ' j u hu, hw'⟩, (hΦ.injOn (hmem y hy).1
        (arcTube_mem j (σ j u, ρ j u • w))
        (by rw [ez, (hΦtube j u hu _ hw'.le).1, inv_smul_smul₀ hρ.ne'])).symm⟩
  have P : BlockPicture positiveArcs X (blockFaceSet true)
      (fun k y => if fingerSign true k then h (R • θ (y ∘ (fingerFace true k).succAbove))
        else fingerMirror (h (R • θ (y ∘ (fingerFace true k).succAbove))))
      blockRim fun j y => quarterTurn (meridian (arcTriangle j) y) := {
    picture := fun y => G' (Φ (Ξ y))
    continuousOn_picture := G'.continuous.comp_continuousOn
      (hΦc.comp hΞc fun y hy => (hmem y hy).1)
    injOn_picture := fun a ha b hb e =>
      hΞi ha hb (hΦ.injOn (hmem a ha).1 (hmem b hb).1 (G'.injective e))
    image_picture := himage
    mem_face_iff := hface
    picture_face := fun k y hy => by
      have e := hΞθ k y hy
      obtain ⟨x, hx, ex⟩ := (hΞface k y hy.1).1 hy.2
      obtain rfl : x = δ • θ (y ∘ (fingerFace true k).succAbove) :=
        nodePoint_injective _ (ex.trans e)
      rw [mem_ofPred_eq] at hx
      obtain ⟨-, e', en⟩ := hΦnode k _ hx.le
      rw [smul_smul, inv_mul_eq_div, ← hRdef] at e'
      rw [smul_smul, inv_mul_eq_div, ← hRdef, hx] at en
      rw [← e] at e'
      rw [e', hG', hGh k _ en (hkey y hy.1 _ e')]
    mem_rim_iff := hrim
    picture_rim := fun j y hy => by
      obtain ⟨s, hs, e⟩ := hΞm j y hy
      obtain ⟨u, hu, rfl⟩ := hσ j s hs
      obtain ⟨e', -⟩ := hΦtube j u hu ((ε : ℂ) * meridian (arcTriangle j) y)
        (by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le])
      have ew : (ρ j u)⁻¹ • ((ε : ℂ) * meridian (arcTriangle j) y) =
          (r j u : ℂ) * meridian (arcTriangle j) y := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_eq_div]
      rw [ew, ← e] at e'
      obtain ⟨t, ht⟩ := hGg j u hu _ (hkey y hy.1 _ e')
      exact ⟨t, by rw [e', hG', ht]⟩ }
  refine ⟨fun v => h (R • θ v), fun b => ?_⟩
  cases b
  · exact exists_negative_block rfl hasBlockShadow_positiveArcs (fun v => h (R • θ v)) P
  · exact ⟨positiveArcs, rfl, hasBlockShadow_positiveArcs, ⟨P⟩⟩

end HandleCalculus.ChainMail
