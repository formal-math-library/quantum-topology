import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BundleBlowUp
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundleExistence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DiscBundleFraming
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Substitution
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistedBundle

/-!
# Substitutions at a twisted bundle

A graph that meets the disc of the horizontal unit circle in a bundle is replaced there by its
chart, and the substitution in the cube compares it with the bundle given a full twist: one strand
takes up a twist scalar, and circles of Kirby colour round the bundle, their framings entering as
twist scalars, give the twisted bundle times `Δ±`.

## Main results

* `Canon.SpaceRibbonGraph.value_fullTwist_single`
* `Canon.SpaceRibbonGraph.sum_mul_value_encircling`
* `Canon.SpaceRibbonGraph.exists_unit_bundle`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule Skein Skein.Encircled

variable {r : ℕ} [r.AtLeastTwo]

/-- The inverse of an isomorphism that is a scalar is the inverse scalar. -/
lemma UnrolledWeightModule.inv_eq_smul {X : UnrolledWeightModule r} {e : X ≅ X} {θ : ℂ}
    (h : e.hom = θ • 𝟙 X) : e.inv = θ⁻¹ • 𝟙 X := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · have h1 : 𝟙 X = 0 := by
      rw [← e.hom_inv_id, h, zero_smul, Limits.zero_comp]
    rw [← Category.comp_id e.inv, h1, Limits.comp_zero, smul_zero]
  · have h1 : θ • e.inv = 𝟙 X := by
      rw [← e.hom_inv_id, h, Linear.smul_comp, Category.id_comp]
    rw [← h1, smul_smul, inv_mul_cancel₀ hθ, one_smul]

/-- A diagram isotopic to the full turn of a bundle evaluates as the full turn does. -/
lemma UnrolledWeightModule.eval_eq_of_wordIsotopic_fullTurnWord (o : Bool)
    {s : List (TangleEnd (UnrolledWeightModule r))}
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s s)
    (hw : SlicedTangle.WordIsotopic s s d.slices (RibbonLevel.fullTurnWord o s)) :
    d.eval id (fun _ _ f => f) =
      (⟨RibbonLevel.fullTurnWord o s, RibbonLevel.isPath_fullTurnWord o s⟩ :
        SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s s).eval id
          (fun _ _ f => f) :=
  congrArg (SlicedTangle.DiagramCategory.evaluation (SlicedTangle.respectsCouponMoves id
      (fun _ _ f => f : ∀ ⦃s t : List (TangleEnd (UnrolledWeightModule r))⦄,
        CouponColour (UnrolledWeightModule r) s t → (endsObject id s ⟶ endsObject id t)))).map
    (SlicedTangle.DiagramCategory.homMk_eq_of_wordIsotopic (X := ⟨s⟩) (Y := ⟨s⟩) (d := d)
      (e := ⟨RibbonLevel.fullTurnWord o s, RibbonLevel.isPath_fullTurnWord o s⟩) hw)

namespace SpaceRibbonGraph

/-- Pictures with the same part off the open cube have the same part off the closed one. -/
lemma restrict_closedBox_compl_congr {P Q : SpacePicture (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r))}
    (h : P.restrict modelBoxᶜ = Q.restrict modelBoxᶜ) :
    P.restrict closedBoxᶜ = Q.restrict closedBoxᶜ := by
  have key : ∀ A : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
      (A.restrict modelBoxᶜ).restrict closedBoxᶜ = A.restrict closedBoxᶜ := fun A =>
    Prod.ext (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩,
      fun hx => ⟨⟨hx.1, fun hm => hx.2 (RibbonTangle.modelBox_subset_closedBox hm)⟩, hx.2⟩⟩)
      (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩,
        fun hx => ⟨⟨hx.1,
          hx.2.imp fun _ hp hm => hp (RibbonTangle.modelBox_subset_closedBox hm)⟩, hx.2⟩⟩)
  rw [← key P, h, key Q]

/-- **A twisted strand.** One full twist of a bundle of one strand, of a projective colour with
twist scalar `θ`, multiplies the value by `θ` or, for the negative twist, by its inverse. -/
theorem value_fullTwist_single (o : Bool) {T T' : SpaceRibbonGraph r}
    {U : UnrolledWeightModule r} (h : T.1.IsDiscBundle 2 [(U, true)])
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧
        ((T.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then 1 else -1)) T.1 T'.1)
    (hU : Projective U) {θ : ℂ} (hθ : (RibbonCategory.twist U).hom = θ • 𝟙 U) :
    T'.value = (bif o then θ else θ⁻¹) * T.value := by
  obtain ⟨S, d, hiso, hsame, hid, hd, hword, hrow⟩ :=
    ClosedEmbeddedRibbonGraph.exists_twist_drawing o h hu hc
  have htw : (RibbonCategory.twist (endsObject id [(U, true)])).hom =
      θ • 𝟙 (endsObject id [(U, true)]) := by
    have e := RibbonCategory.twist_naturality (ρ_ U).hom
    show (RibbonCategory.twist (U ⊗ 𝟙_ (UnrolledWeightModule r))).hom = θ • 𝟙 (U ⊗ 𝟙_ _)
    rw [← cancel_mono (ρ_ U).hom, ← e, hθ, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
      Category.id_comp]
  have heval : d.eval id (fun _ _ f => f) = (bif o then θ else θ⁻¹) •
      𝟙 (endsObject id [(U, true)]) := by
    rw [eval_eq_of_wordIsotopic_fullTurnWord o d hword]
    cases o
    · rw [SlicedTangle.eval_fullTurn_neg]
      exact inv_eq_smul htw
    · rw [SlicedTangle.eval_fullTurn_pos]
      exact htw
  have hout : (RibbonPicture.ofGraph S.1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ :=
    restrict_closedBox_compl_congr hsame
  have key := sum_mul_value_eq_zero_of_substitution ![T.bundleCharted, S]
    ![(bif o then θ else θ⁻¹), -1] (s := [(U, true)])
    (t := [(U, true)]) ![SlicedTangle.id _, d]
    (fun i j => by
      fin_cases i <;> fin_cases j
      exacts [rfl, hout.symm, hout, rfl])
    (fun i => by
      fin_cases i
      exacts [hid, hd])
    (δ := 1 / 3) (by norm_num) (x := lane 1) (x' := lane 1)
    (fun i => by
      have h1 := hrow (-(1 + 1 / 3)) (-1) (by norm_num) (by norm_num) (.inl le_rfl)
      have h2 := hrow 1 (1 + 1 / 3) (by norm_num) (by norm_num) (.inr le_rfl)
      fin_cases i
      exacts [⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩])
    ⟨(U, true), by simp, hU⟩
    (by
      refine (Fin.sum_univ_two _).trans ?_
      show (bif o then θ else θ⁻¹) • (SlicedTangle.id [(U, true)]).eval id (fun _ _ f => f) +
        (-1 : ℂ) • d.eval id (fun _ _ f => f) = 0
      rw [heval, neg_smul, one_smul, SlicedTangle.eval_id]
      exact add_neg_cancel _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul] at key
  rw [value_eq_of_isIsotopic hiso, value_eq_of_isIsotopic T.isIsotopic_bundleCharted]
  linear_combination -key

/-- **Blowing down a circle of Kirby colour.** Let `T` be a bundle of degree `α`, no integer, with
a projective strand, and let the graphs `G U` show in the chart a circle of colour `U` round the
bundle, linking it with the sign `o`. Their values, weighted by the Kirby colour and by the twist
scalars of a circle of the opposite framing, give `Δ±` times the value of the bundle given a full
twist of sign `o`. -/
theorem sum_mul_value_encircling (o : Bool) {T T' : SpaceRibbonGraph r}
    {s : List (TangleEnd (UnrolledWeightModule r))} (h : T.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧
        ((T.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then 1 else -1)) T.1 T'.1)
    (hP : T.HasProjectiveStrand) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (hV : weightDegree (QuotientAddGroup.mk α) (endsObject id s))
    {θ : UnrolledWeightModule r → ℂ}
    (hθ : ∀ U ∈ (kirbyColour r α).support,
      (bif o then (RibbonCategory.twist U).inv else (RibbonCategory.twist U).hom) = θ U • 𝟙 U)
    (G : UnrolledWeightModule r → SpaceRibbonGraph r)
    (hout : ∀ U ∈ (kirbyColour r α).support,
      (RibbonPicture.ofGraph (G U).1).restrict closedBoxᶜ =
        (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ)
    (hin : ∀ U ∈ (kirbyColour r α).support,
      IsDrawing ((RibbonPicture.ofGraph (G U).1).restrict closedBox)
        (SlicedTangle.encircling o s U : SlicedTangle (UnrolledWeightModule r)
          (CouponColour (UnrolledWeightModule r)) s s))
    (hrows : ∀ U ∈ (kirbyColour r α).support,
      IsStraightRow (RibbonPicture.ofGraph (G U).1) s (lane s.length) (-(4 / 3)) (-1) ∧
        IsStraightRow (RibbonPicture.ofGraph (G U).1) s (lane s.length) 1 (4 / 3)) :
    ((kirbyColour r α).sum fun U c => c * θ U * (G U).value) =
      (bif o then deltaMinus r else deltaPlus r) * T'.value := by
  classical
  obtain ⟨S, d, hiso, hsame, hid, hd, hword, hrow⟩ :=
    ClosedEmbeddedRibbonGraph.exists_twist_drawing o h hu hc
  set Ω := kirbyColour r α
  set D : ℂ := bif o then deltaMinus r else deltaPlus r
  have heval : (Ω.sum fun U c => (c * θ U) •
      (SlicedTangle.encircling o s U : SlicedTangle (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) s s).eval id (fun _ _ f => f)) =
      D • d.eval id (fun _ _ f => f) := by
    rw [eval_eq_of_wordIsotopic_fullTurnWord o d hword]
    cases o
    · exact sum_eval_encircling_plus (col := id) hα hV (fun _ _ => rfl) hθ
    · exact sum_eval_encircling_minus (col := id) hα hV (fun _ _ => rfl) hθ
  -- the graphs of the substitution: the charted bundle, the turned one, one for each colour
  let GG : Option (Option ↥Ω.support) → SpaceRibbonGraph r
    | none => T.bundleCharted
    | some none => S
    | some (some U) => G U.1
  let a : Option (Option ↥Ω.support) → ℂ
    | none => 0
    | some none => -D
    | some (some U) => Ω U.1 * θ U.1
  let dd : Option (Option ↥Ω.support) →
      SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s s
    | none => SlicedTangle.id s
    | some none => d
    | some (some U) => SlicedTangle.encircling o s U.1
  let e := (Fintype.equivFin (Option (Option ↥Ω.support))).symm
  have hco : ∀ x, (RibbonPicture.ofGraph (GG x).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph T.bundleCharted.1).restrict closedBoxᶜ := by
    rintro (_ | _ | U)
    exacts [rfl, restrict_closedBox_compl_congr hsame, hout U.1 U.2]
  have hci : ∀ x, IsDrawing ((RibbonPicture.ofGraph (GG x).1).restrict closedBox) (dd x) := by
    rintro (_ | _ | U)
    exacts [hid, hd, hin U.1 U.2]
  have hcr : ∀ x,
      IsStraightRow (RibbonPicture.ofGraph (GG x).1) s (lane s.length) (-(1 + 1 / 3)) (-1) ∧
        IsStraightRow (RibbonPicture.ofGraph (GG x).1) s (lane s.length) 1 (1 + 1 / 3) := by
    have h1 := hrow (-(4 / 3)) (-1) le_rfl (by norm_num) (.inl le_rfl)
    have h2 := hrow 1 (4 / 3) (by norm_num) le_rfl (.inr le_rfl)
    rw [show -(1 + 1 / 3 : ℝ) = -(4 / 3) by norm_num, show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num]
    rintro (_ | _ | U)
    exacts [⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩, hrows U.1 U.2]
  have key := sum_mul_value_eq_zero_of_substitution_of_id (fun i => GG (e i)) (fun i => a (e i))
    (fun i => dd (e i)) (fun i j => (hco (e i)).trans (hco (e j)).symm) (fun i => hci (e i))
    (δ := 1 / 3) (by norm_num) (fun i => hcr (e i)) (i₀ := e.symm none)
    (by simp [dd, SlicedTangle.id])
    (by
      simp only [Equiv.apply_symm_apply, GG]
      exact (hasProjectiveStrand_iff_of_isIsotopic T.isIsotopic_bundleCharted).1 hP)
    (by
      rw [Equiv.sum_comp e fun x => a x • (dd x).eval id (fun _ _ f => f), Fintype.sum_option,
        Fintype.sum_option]
      show (0 : ℂ) • (SlicedTangle.id s).eval id (fun _ _ f => f) +
        ((-D) • d.eval id (fun _ _ f => f) + ∑ U : ↥Ω.support, (Ω U.1 * θ U.1) •
          (SlicedTangle.encircling o s U.1 : SlicedTangle (UnrolledWeightModule r)
            (CouponColour (UnrolledWeightModule r)) s s).eval id (fun _ _ f => f)) = 0
      rw [Finset.sum_coe_sort Ω.support fun U => (Ω U * θ U) •
          (SlicedTangle.encircling o s U : SlicedTangle (UnrolledWeightModule r)
            (CouponColour (UnrolledWeightModule r)) s s).eval id (fun _ _ f => f)]
      rw [zero_smul, zero_add, neg_smul, ← heval]
      exact neg_add_cancel _)
  rw [Equiv.sum_comp e fun x => a x * (GG x).value, Fintype.sum_option, Fintype.sum_option]
    at key
  rw [value_eq_of_isIsotopic hiso, Finsupp.sum,
    ← Finset.sum_coe_sort Ω.support fun U => Ω U * θ U * (G U).value]
  simp only [GG, a, zero_mul, zero_add] at key
  linear_combination key

/-- **A bundle in place of a graph.** A graph off the wall is isotopic beside the loops on the
horizontal unit circle to a bundle with unit framing, and what the twist makes of it is isotopic
to what the twist makes of the bundle. -/
theorem exists_unit_bundle {R R' : SpaceRibbonGraph r} (hR : Disjoint R.1.image twistWall) (k : ℤ)
    (hc : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) R.1 R'.1) :
    ∃ (s : List (TangleEnd (UnrolledWeightModule r))) (T T' : SpaceRibbonGraph r),
      T.1.IsDiscBundle 2 s ∧
      (∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
        ∃ b : ℝ, |b| = 1 ∧
          ((T.1.band a u).2 : EuclideanSpace ℝ (Fin 3)) = b • EuclideanSpace.single 0 1) ∧
      EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) T.1 T'.1 ∧ R'.IsIsotopic T' ∧
      (∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
        (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)),
        IsIsotopicToIdIn (𝓡 3) twistWallᶜ h ∧ (R.1.map hs hi hm).IsDiscBundle 2 s ∧
          EmbeddedRibbonGraph.IsCarriedBy id (R.1.map hs hi hm) T.1) ∧
      ∀ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L.image ⊆ horizontalUnitCircle →
        ∀ (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image R.1.image)
          (hd' : Disjoint L.image T.1.image),
          (R.withLoops L c hd).IsIsotopic (T.withLoops L c hd') := by
  obtain ⟨h, hs, hi, hm, s, hh, hb⟩ :=
    ClosedEmbeddedRibbonGraph.exists_isDiscBundle R hR (R := 2) one_lt_two
  let R₁ : SpaceRibbonGraph r := R.map hs hi hm
  obtain ⟨T, himg, hcar, hT, hu, hunion⟩ :=
    ClosedEmbeddedRibbonGraph.exists_unitFramed R₁ (R := 2) hb
  obtain ⟨T', -, hcT, -⟩ := T.exists_fullTwisted hT.disjoint_twistWall k
  obtain ⟨T₂, -, -, huniq⟩ :=
    ClosedEmbeddedRibbonGraph.exists_fullTwisted R₁ hb.disjoint_twistWall k
  have hWo : IsOpen twistWallᶜ :=
    ((isClosed_eq
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2)
      continuous_const).inter (isClosed_le
        (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |x 2|)
        continuous_const)).isOpen_compl
  have hTW : ∀ x ∈ R.1.image, x ∈ twistWallᶜ := fun x hx => disjoint_left.1 hR hx
  have hsm : ∀ x ∈ twistWallᶜ, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fullTwist k) x :=
    fun x hx => (contDiffAt_fullTwist k hx).contMDiffAt
  -- the moved image of the twisted graph
  obtain ⟨H, hH, hHh⟩ := exists_isIsotopicToIdIn_fullTwist k hh
  have hHm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) H x) := fun x => by
    obtain ⟨Φ, hΦ⟩ := hH.exists_diffeomorph
    rw [← hΦ]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  let R'' : SpaceRibbonGraph r := R'.map hH.contMDiff hH.bijective.injective hHm
  have hiso : R'.IsIsotopic R'' := by
    obtain ⟨Θ, hΘ, -, hΘ0, hΘ1, -⟩ := hH
    have h' := ClosedEmbeddedRibbonGraph.isIsotopic_map (g := fun s x => Θ s x) R' hΘ
      (fun s => (Θ s).injective)
      (fun s x => ((Θ s).mfderivToContinuousLinearEquiv (by simp) x).injective) hΘ0
    have key : ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (hv : ContMDiff (𝓡 3) (𝓡 3) ∞ v) (hvi : Injective v)
        (hvm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) v x)), v = H →
        R'.IsIsotopic (R'.map hv hvi hvm) → R'.IsIsotopic R'' := by
      rintro v hv hvi hvm rfl h'
      exact h'
    exact key _ _ _ _ hΘ1 h'
  have h₁ : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) R₁.1 R''.1 :=
    ((hc.comp_map hH.contMDiff hH.bijective.injective hHm fun x hx =>
      (hsm x (hTW x hx)).mdifferentiableAt (by simp)).congr fun x hx =>
        eventually_of_mem (hWo.mem_nhds (hTW x hx)) fun y hy => (hHh y hy).symm).map_source hs hi
      hm fun x hx => (hsm _ (hh.mapsTo (hTW x hx))).mdifferentiableAt (by simp)
  have h₂ : EmbeddedRibbonGraph.IsCarriedBy (fullTwist k) R₁.1 T'.1 :=
    hcar.trans_of_contMDiffOn (g := fullTwist k) (fun _ _ => mdifferentiableAt_id) hWo
      (fun x hx => disjoint_left.1 hT.disjoint_twistWall hx)
      (fun x hx => (hsm x hx).contMDiffWithinAt)
      (fun y hy => by
        rw [differential, mfderiv_eq_fderiv]
        exact fderiv_fullTwist_injective k (disjoint_left.1 hT.disjoint_twistWall hy)) hcT
  refine ⟨s, T, T', hT, hu, hcT, Relation.EqvGen.trans _ _ _ hiso (Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (huniq R'' h₁)) (huniq T' h₂)), ⟨h, hs, hi, hm, hh, hb, hcar⟩,
    fun L hL c hd hd' => ?_⟩
  have hLW : Disjoint L.image twistWallᶜ := disjoint_left.2 fun x hx hxW =>
    hxW ⟨(hL hx).1, by rw [(hL hx).2, abs_zero]; exact zero_le_one⟩
  have hd₁ : Disjoint L.image R₁.1.image := himg ▸ hd'
  refine Relation.EqvGen.trans _ _ _
    (R.isIsotopic_withLoops_map L hLW hh hs hi hm c hd hd₁) ?_
  exact (hunion (L.toRibbonGraph c) (by rw [FramedLink.image_toRibbonGraph]; exact hd₁.symm)
    (by rw [FramedLink.image_toRibbonGraph]; exact hd'.symm)).2

end SpaceRibbonGraph

end Canon

end
