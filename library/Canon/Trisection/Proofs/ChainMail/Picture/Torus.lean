/-
The map of the rims into the tubes of the strands extends over the tori.
-/
import Canon.Trisection.Proofs.ChainMail.Picture.Blocks
import Canon.Trisection.Proofs.ChainMail.Picture.Rim
import Canon.Trisection.Proofs.ChainMail.Picture.Segments
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarRegions

/-!
# The tori of a level model in the picture

On the rim at a triangle the pictures of the 4-simplices, after the cut map, go to the boundary
of the tube of the strand with the meridional angle turned by a quarter.  A meridian inside one
4-simplex stays in one segment and the circle runs with the arc, so the map extends over the
solid torus, linear near the core.

## Main results

* `HandleCalculus.ChainMail.exists_picture_rim`
* `HandleCalculus.ChainMail.exists_torusExtension`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold OrientedCombinatorialFourManifold SphereThree)
open Canon.CraneYetter Canon.Link Canon.Link.IsOpenTubeFamily Canon.OrderedSimplicialComplex

noncomputable section

namespace HandleCalculus.ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

theorem quarterTurn_eq_mul (φ : Circle) : quarterTurn φ = quarterTurn 1 * φ :=
  Circle.ext (by simp [coe_quarterTurn])

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}
  {A : Bool → BlockArcs} (hend : ∀ b, (A b).endAt = arcEnd b) {K : Canon.Link}
  {tube : Fin K.numComponents → ℝ × ℂ → E} {ring : W.Simplex 3 → Fin K.numComponents}
  {comp : (W.Simplex 3 × Bool) × Fin 4 → Fin K.numComponents}
  {T : IsPicturedTubes (blockRow W) (capRow W) strandUp (simplexPlace W)
    (fun ξ => A (isPositive W ξ)) (fingerSide W) K tube ring comp}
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

include h S hregion htorus in
/-- In a 4-simplex a rim point is pictured on the boundary of the tube of its strand, off the
middles, with the meridional angle turned by a quarter. -/
theorem exists_picture_rim {Δ : W.Simplex 2} {ξ : W.Simplex 4}
    {y : levelSet W.toAbstractSimplicialComplex level} (hy : y ∈ levelRim W Δ)
    (hξ : y ∈ levelPart W ξ.vertices) :
    y ∈ Q.body ξ ∧ Q.picture ξ y ∉ range (Q.outer ξ) ∧
      Q.picture ξ y ∉ (T.archSystem (isBlockRow_level W hend).paired).middle ∧
      ∃ b : Circle, Q.picture ξ y =
        sphereTube tube (Q.strand Δ) (b, (quarterTurn (meridian Δ.1 y.1) : ℂ)) := by
  have hrim : ∀ p, ‖(p : Circle × ℂ).2‖ = 1 →
      t Δ p ∈ levelRim W Δ ∧ quarterTurn (meridian Δ.1 (t Δ p).1) = p.1 := fun p hp => by
    obtain ⟨η, hη⟩ := S.exists_region Δ p hp
    obtain ⟨-, a, rfl, hr, hang⟩ := S.torus_region η Δ p hp.le hη
    exact ⟨mem_levelRim_of_blockRim hη hr, hang⟩
  obtain ⟨p, hp, rfl⟩ := exists_boundary_eq h Δ (S.continuousOn_torus Δ)
    (fun p hp p' hp' e => (S.torus_eq_imp Δ Δ p hp p' hp' e).2) hrim hy
  have hmem : Q.torus Δ p ∈ Q.region ξ := by rw [htorus, hregion]; exact hξ
  obtain ⟨-, hout, hmid, b, hb⟩ := Q.picture_torus ξ Δ p hp.le hmem
  rw [htorus] at hmem hout hmid hb
  exact ⟨⟨hmem, fun h' => hout (image_subset_range _ _ h')⟩, hout, hmid, b, by
    rw [(hrim p hp).2]; exact hb⟩

include hregion hface in
/-- A point of a tetrahedral side is pictured on the boundary of a cone at its pair. -/
theorem exists_picture_face {ξ : W.Simplex 4} {k : Fin 5}
    {y : levelSet W.toAbstractSimplicialComplex level}
    (hy : y ∈ levelPart W (fingerSide W ξ k).1.vertices) :
    ∃ b, Q.picture ξ y ∈ (T.archSystem (isBlockRow_level W hend).paired).coneBoundary
      (fingerSide W ξ k).1 b := by
  set τ := (fingerSide W ξ k).1 with hτ
  have hξ : y ∈ Q.region ξ := by
    rw [hregion]
    refine simplexPiece_mono ?_ hy
    rw [hτ, fingerSide_eq, Simplex.vertices_face]
    exact Finset.erase_subset _ _
  have hf : y ∈ Q.face τ := by rw [hface]; exact hy
  obtain ⟨b, hb⟩ : ξ ∈ range (Q.side τ) := by
    rcases eq_or_ne ξ (Q.side τ true) with h | h
    · exact ⟨true, h.symm⟩
    obtain ⟨τ', hτ', hsub⟩ :=
      Q.mem_face_of_mem_inter ξ _ h y ⟨hξ, Q.face_subset τ true hf⟩
    rw [hface] at hτ'
    obtain rfl := tetrahedron_eq_of_mem hy hτ'
    exact hsub (mem_insert _ _)
  rw [← hb] at hξ ⊢
  exact ⟨b, (Q.mem_face_iff τ b y hξ).1 hf⟩

include h S hregion hface htorus in
/-- **The extension over a torus.** The pictures of the rim at a triangle, after the cut map,
extend to a bijection of the solid torus onto the tube of the strand which turns the disc by a
quarter and keeps the circle near the core. -/
theorem exists_torusExtension (hstrand : ∀ z, Q.strand (strandTriangle W z.1 z.2) = comp z)
    (hrun : ∀ ξ a, K.RunsAlong
      (fun s => blockShift (simplexPlace W ξ) + (A (isPositive W ξ)).arc a s) (Ioo (-1) 2) true)
    {N : Type} [TopologicalSpace N]
    {χ ψ : SphereThree → N} {σ' : Fin K.numComponents → ℝ × ℂ → N}
    (hχ : IsCutMap (T.archSystem (isBlockRow_level W hend).paired) χ ψ σ')
    (hoff : ∀ q,
      (∀ c, q ∉ (T.archSystem (isBlockRow_level W hend).paired).archMap c '' archWindow) →
      χ q = ψ q)
    (hψ : ∀ j ∉ range ring,
      IsEmbedding fun p : Circle × Circle => ψ (sphereTube tube j (p.1, (p.2 : ℂ))))
    {F : levelSet W.toAbstractSimplicialComplex level → N}
    (hFc : ContinuousOn F (⋃ i, Q.body i)) (hFi : InjOn F (⋃ i, Q.body i))
    (hF : ∀ i, ∀ y ∈ Q.region i, F y = χ (Q.picture i y)) (Δ : W.Simplex 2) :
    ∃ H : Circle × ℂ → Circle × ℂ, Continuous H ∧ Bijective H ∧
      (∀ p, (H p).2 = Complex.I * p.2) ∧
      (∀ a z, ‖z‖ ≤ 1 / 2 → H (a, z) = (a, Complex.I * z)) ∧
      ∀ y ∈ levelRim W Δ, ∀ p, ‖(p : Circle × ℂ).2‖ = 1 → β y = torus Δ p →
        y ∈ (⋃ i, Q.body i) ∧ F y = ψ (sphereTube tube (Q.strand Δ) (H p)) := by
  have R := isBlockRow_level W hend
  set j := Q.strand Δ
  have hj : j ∉ range ring := fun hm =>
    (Q.range_strand.subset (mem_range_self Δ) : j ∈ (range ring)ᶜ) hm
  set u := quarterTurn 1
  obtain ⟨γ, hγc, hγ, hγs⟩ := exists_rimParam h Δ
  have hnorm : ∀ c : Circle, ‖(c : ℂ)‖ = 1 := Circle.norm_coe
  have hmer : ∀ p, meridian Δ.1 (γ p).1 = p.2 := fun p =>
    (Circle.ext (h.angle Δ _ (hγ p).1.1 _ (hnorm p.2) (hγ p).2)).symm
  have hex : ∀ p, γ p ∈ (⋃ i, Q.body i) ∧
      ∃ b' : Circle, F (γ p) = ψ (sphereTube tube j (b', ((u * p.2 : Circle) : ℂ))) := fun p => by
    obtain ⟨ξ, hξ⟩ := exists_levelPart_of_levelBody (hγ p).1.1
    obtain ⟨hb, -, hmid, b, hq⟩ := exists_picture_rim hend h S Q hregion htorus (hγ p).1 hξ
    rw [hmer, quarterTurn_eq_mul] at hq
    refine ⟨mem_iUnion.2 ⟨ξ, hb⟩, ?_⟩
    rw [hF ξ _ hb.1]
    exact hχ.angle j hj _ (Q.picture_mem_of_mem_body hb) b _ hq hmid
  choose hbody b' hb' using hex
  have hFγ : Continuous fun p => F (γ p) := hFc.comp_continuous hγc hbody
  have hbc : Continuous b' := by
    refine continuous_fst.comp (?_ : Continuous fun p : Circle × Circle => (b' p, u * p.2))
    rw [(hψ j hj).continuous_iff]
    exact hFγ.congr hb'
  have hbi : ∀ φ, Injective fun a => b' (a, φ) := fun φ a a' e => by
    have e' : γ (a, φ) = γ (a', φ) :=
      hFi (hbody _) (hbody _) (by rw [hb', hb', show b' (a, φ) = _ from e])
    exact congrArg Prod.fst (h.torus_inj Δ Δ _ (hnorm φ).le _ (hnorm φ).le
      (((hγ (a, φ)).2.symm.trans (congrArg β e')).trans (hγ (a', φ)).2)).2
  choose G hG using R.exists_push
  choose U hUc hU hUlt using fun z : W.Simplex 4 × Fin 10 =>
    exists_segmentLift R T hG z (hrun z.1 z.2) hχ.continuousOn hχ.angle hoff
      (hψ _ (T.comp_notMem _))
  -- a connected set of parameters in one 4-simplex follows one segment
  have key : ∀ {X : Type} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
      (c : X → Circle × Circle), Continuous c → ∀ ξ : W.Simplex 4,
      (∀ x, γ (c x) ∈ levelPart W ξ.vertices) →
      ∃ z s, Continuous s ∧
        comp (blockEnd (fun ξ => A (isPositive W ξ)) (fingerSide W) z false) = j ∧
        ∀ x, s x ∈ segmentSpan ∧
          segmentMap (fun ξ => A (isPositive W ξ)) G z (s x, u * (c x).2) = Q.picture ξ (γ (c x)) ∧
          b' (c x) = Circle.exp (U z (s x, u * (c x).2)) := by
    intro X _ _ _ c hc ξ hξ
    have hrimx : ∀ x, γ (c x) ∈ Q.body ξ ∧
        Q.picture ξ (γ (c x)) ∉ (T.archSystem R.paired).middle ∧
        ∃ b : Circle, Q.picture ξ (γ (c x)) =
          sphereTube tube j (b, ((u * (c x).2 : Circle) : ℂ)) := fun x => by
      obtain ⟨h1, -, h2, h3⟩ := exists_picture_rim hend h S Q hregion htorus (hγ (c x)).1 (hξ x)
      rw [hmer, quarterTurn_eq_mul] at h3
      exact ⟨h1, h2, h3⟩
    have hqc : Continuous fun x => Q.picture ξ (γ (c x)) :=
      (Q.continuousOn_picture ξ).comp_continuous (hγc.comp hc) fun x => (hrimx x).1.1
    obtain ⟨z, p, hpc, hp⟩ := exists_segment_const R T hG hqc fun x => by
      obtain ⟨-, hmid, b, hb⟩ := hrimx x
      obtain ⟨z, s, hs, e, -⟩ := exists_segment_of_tube R T hG hj (hb ▸ hmid)
      exact ⟨z, (s, _), hs, e.trans hb.symm⟩
    have htube : ∀ x, comp (blockEnd (fun ξ => A (isPositive W ξ)) (fingerSide W) z false) = j ∧
        (p x).2 = u * (c x).2 := fun x => by
      obtain ⟨-, -, b, hb⟩ := hrimx x
      obtain ⟨⟨b₁, hb₁⟩, -⟩ := segmentMap_mem R T hG z (hp x).1
      obtain ⟨h1, h2⟩ := T.isOpenTubeFamily.sphereTube_eq ((hb₁.trans (hp x).2).trans hb)
      exact ⟨h1, Circle.ext (congrArg Prod.snd h2)⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨z, fun x => (p x).1, continuous_fst.comp hpc, (htube x₀).1, fun x => ?_⟩
    obtain ⟨hs, e⟩ := hp x
    have hp2 : ((p x).1, u * (c x).2) = p x := Prod.ext rfl (htube x).2.symm
    refine ⟨hs, by rw [hp2]; exact e, ?_⟩
    have h1 : F (γ (c x)) = ψ (sphereTube tube j (Circle.exp (U z (p x)),
        ((u * (c x).2 : Circle) : ℂ))) := by
      rw [hF ξ _ (hrimx x).1.1, ← e, hU z _ hs, (htube x).1, (htube x).2]
    rw [hp2]
    exact (congrArg Prod.fst ((hψ j hj).injective
      (show (fun q : Circle × Circle => ψ (sphereTube tube j (q.1, (q.2 : ℂ))))
          (b' (c x), u * (c x).2) =
        (fun q : Circle × Circle => ψ (sphereTube tube j (q.1, (q.2 : ℂ))))
          (Circle.exp (U z (p x)), u * (c x).2) from (hb' (c x)).symm.trans h1)) :)
  obtain ⟨ξ, a, t', ha, hloop, w, t₀, t₁, hw, ht₀, ht₁, -, harc, hend₀, hend₁⟩ := h.sector Δ
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hloop' : ∃ (a₀ : Circle) (g : Circle → ℝ), Continuous g ∧
      ∀ φ, b' (a₀, φ) = Circle.exp (g φ) := by
    obtain ⟨z, s, hs, -, hz⟩ := key (fun φ : Circle => (Circle.exp t', φ)) (by fun_prop) ξ
      fun φ => hloop _ (hγ _).1.1 _ (hnorm φ) (hγ _).2
    exact ⟨_, fun φ => U z (s φ, u * φ), (hUc z).comp (hs.prodMk (by fun_prop)),
      fun φ => (hz φ).2.2⟩
  have hup : ∃ (φ : Circle) (g : ℝ → ℝ) (r₀ r₁ : ℝ), r₀ < r₁ ∧ ContinuousOn g (Icc r₀ r₁) ∧
      (∀ r ∈ Icc r₀ r₁, b' (Circle.exp r, φ) = Circle.exp (g r)) ∧ g r₀ < g r₁ := by
    let φ : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    have hle : t₀ ≤ t₁ := (ht₀.trans ht₁).le
    have : PreconnectedSpace (Icc t₀ t₁) := Subtype.preconnectedSpace isPreconnected_Icc
    have : Nonempty (Icc t₀ t₁) := ⟨⟨t₀, left_mem_Icc.2 hle⟩⟩
    obtain ⟨z, s, hs, hzj, hz⟩ := key (fun r : Icc t₀ t₁ => (Circle.exp r.1, φ)) (by fun_prop) ξ
      fun r => harc _ (hγ _).1.1 _ r.2 (hγ _).2
    set r₀ : Icc t₀ t₁ := ⟨t₀, left_mem_Icc.2 hle⟩
    set r₁ : Icc t₀ t₁ := ⟨t₁, right_mem_Icc.2 hle⟩
    -- the endpoints are beyond the two ends of the arc
    have hside : ∀ (r : Icc t₀ t₁) (ε : Bool),
        γ (Circle.exp r.1, φ) ∈
          levelPart W (fingerSide W ξ (arcEnd (isPositive W ξ) a ε).1).1.vertices →
        (s r < 0 ∧ (fingerSide W z.1 (arcEnd (isPositive W z.1) z.2 false).1).1 =
            (fingerSide W ξ (arcEnd (isPositive W ξ) a ε).1).1) ∨
          (1 < s r ∧ (fingerSide W z.1 (arcEnd (isPositive W z.1) z.2 true).1).1 =
            (fingerSide W ξ (arcEnd (isPositive W ξ) a ε).1).1) := fun r ε hr => by
      obtain ⟨d, hd⟩ := exists_picture_face hend Q hregion hface hr
      rw [← (hz r).2.1] at hd
      have := segmentMap_mem_coneBoundary R T hG z (hz r).1 hd
      simpa only [blockEnd, hend] using this
    have hne : (fingerSide W ξ (arcEnd (isPositive W ξ) a false).1).1 ≠
        (fingerSide W ξ (arcEnd (isPositive W ξ) a true).1).1 :=
      R.side_fst_ne ξ _ _ (arcEnd_fst_ne _ a)
    have h₀ := hside r₀ false (hend₀ _ (hγ _).1.1 (hγ _).2)
    have h₁ := hside r₁ true (hend₁ _ (hγ _).1.1 (hγ _).2)
    obtain ⟨η, a'⟩ := z
    obtain rfl : η = ξ := by
      rcases h₀ with ⟨-, e₀⟩ | ⟨-, e₀⟩ <;> rcases h₁ with ⟨-, e₁⟩ | ⟨-, e₁⟩ <;>
        exact (simplex_eq_of_sides e₀.symm e₁.symm hne).symm
    obtain rfl : a' = a := by
      refine arcSimplex_injective η (Q.injective_strand ?_)
      rw [ha, ← strandTriangle_arcEnd η a' false, hstrand (_, _)]
      simpa [blockEnd, hend] using hzj
    have hs₀ : s r₀ < 0 := h₀.elim And.left fun e => absurd e.2.symm hne
    have hs₁ : 1 < s r₁ := h₁.elim (fun e => absurd e.2 hne) And.left
    set e : Circle := u * φ
    let sE : ℝ → ℝ := IccExtend hle s
    have hsE : Continuous sE := hs.Icc_extend'
    have hval : ∀ r (hr : r ∈ Icc t₀ t₁), sE r = s ⟨r, hr⟩ := fun r hr => IccExtend_of_mem hle s hr
    obtain ⟨θ₁, hθ₁, hθ₁e⟩ := intermediate_value_Icc hle hsE.continuousOn
      (show (0 : ℝ) ∈ Icc (sE t₀) (sE t₁) by
        rw [hval t₀ (left_mem_Icc.2 hle), hval t₁ (right_mem_Icc.2 hle)]
        exact ⟨hs₀.le, zero_le_one.trans hs₁.le⟩)
    obtain ⟨θ₂, hθ₂, hθ₂e⟩ := intermediate_value_Icc hθ₁.2 hsE.continuousOn
      (show (1 : ℝ) ∈ Icc (sE θ₁) (sE t₁) by
        rw [hθ₁e, hval t₁ (right_mem_Icc.2 hle)]
        exact ⟨zero_le_one, hs₁.le⟩)
    have hlt : θ₁ < θ₂ := lt_of_le_of_ne hθ₂.1 fun he => by
      rw [he, hθ₂e] at hθ₁e
      exact one_ne_zero hθ₁e
    refine ⟨φ, fun r => U (η, a') (sE r, e), θ₁, θ₂, hlt,
      ((hUc _).comp (hsE.prodMk continuous_const)).continuousOn, fun r hr => ?_, ?_⟩
    · have hr' : r ∈ Icc t₀ t₁ := ⟨hθ₁.1.trans hr.1, hr.2.trans hθ₂.2⟩
      show _ = Circle.exp (U (η, a') (sE r, e))
      rw [hval r hr']
      exact (hz ⟨r, hr'⟩).2.2
    · simpa only [hθ₁e, hθ₂e] using hUlt (η, a') e
  obtain ⟨D, hDc, hDb, hDmono⟩ := exists_angleShift hbc hbi hloop' hup
  obtain ⟨H, hHc, hHb, hH2, hHS, hHnear⟩ := exists_coreExtension hDc hDmono u
  have hu : (u : ℂ) = Complex.I := by simp [u, coe_quarterTurn]
  refine ⟨H, hHc, hHb, fun p => by rw [hH2, hu], fun a z hz => by rw [hHnear a z hz, hu],
    fun y hy p hp e => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, γ c = y := ⟨_, (hγs y hy).choose_spec⟩
  obtain ⟨-, rfl⟩ := h.torus_inj Δ Δ p hp.le (c.1, (c.2 : ℂ)) (hnorm c.2).le
    (by rw [← e, ← hc, (hγ c).2])
  subst hc
  refine ⟨hbody c, ?_⟩
  rw [hb', hHS c.1 c.2, ← hDb, Circle.coe_mul]

end HandleCalculus.ChainMail

end
