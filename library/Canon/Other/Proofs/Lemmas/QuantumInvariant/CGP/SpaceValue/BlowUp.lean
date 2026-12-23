import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyDeletion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TwistScalar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BlowUpSubstitution
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.BundleDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DegreeProjective
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EncircledDrawing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KinkBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Reversal
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops

/-!
# Blowing down a circle round a bundle

A framed circle of Kirby colour with framing `±1` on the horizontal unit circle goes away, leaving
the graph with a full twist and the factor `Δ±`, when it runs in the direction in which the bundle
through it has the degree of the colour.

## Main results

* `Canon.SpaceRibbonGraph.valueWithLoops_kirbyColour_of_directed`
* `Canon.SpaceRibbonGraph.valueWithLoops_blowUp`
-/

noncomputable section

open CategoryTheory Set Function Real
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup Skein
open CylinderProfile (flat point)

variable {r : ℕ} [r.AtLeastTwo]

/-- A circle run backwards runs round the unit cylinder in the other direction. -/
lemma CylinderProfile.eq_not_of_reversed {o o' : Bool} {g g' : CircleReparam}
    (h : ∀ t, point o (2 * π * g.toFun (-t)) 0 = point o' (2 * π * g'.toFun t) 0) : o' = !o := by
  by_contra hne
  obtain rfl : o' = o := by cases o <;> cases o' <;> simp_all
  set k : ℝ → ℝ := fun t => g'.toFun t - g.toFun (-t)
  have hk : ∀ t, ∃ n : ℤ, k t = n := fun t => by
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (h t)
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) (h t)
    simp [point] at e0 e1
    have e1' := e1.resolve_right fun h0 => by simpa [h0] using Encircled.side_mul_self o'
    obtain ⟨n, hn⟩ := CylinderProfile.exists_int_of_strictMono (a := fun x : ℝ => 2 * π * x)
      (strictMono_id.const_mul two_pi_pos) (fun x => by ring) e0 e1'
    exact ⟨n, by simp only [k, hn]; ring⟩
  have hc : Continuous k := g'.smooth.continuous.sub (g.smooth.continuous.comp continuous_neg)
  have h1 : k 1 = k 0 + 2 := by
    have a := g'.map_add_one 0
    have b := g.map_add_one (-1)
    rw [zero_add] at a
    rw [show (-1 : ℝ) + 1 = -0 by norm_num] at b
    simp only [k]
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show k 0 + 1 / 2 ∈ Icc (k 0) (k 1) from ⟨by linarith, by linarith⟩)
  obtain ⟨n, hn⟩ := hk t
  obtain ⟨m, hm⟩ := hk 0
  have h2 : (2 * n : ℤ) = 2 * m + 1 := by
    have : ((2 * n : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

namespace UnrolledWeightModule

/-- The colours in a Kirby colour are typical. -/
lemma exists_eq_highestWeightModule_of_mem_kirbyColour {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    {U : UnrolledWeightModule r} (hU : U ∈ (kirbyColour r α).support) :
    ∃ a : ℂ, (∀ n : ℤ, a ≠ n) ∧ U = highestWeightModule r a := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hU)
  refine ⟨α + r - 1 - 2 * i, fun n h => hα (n - r + 1 + 2 * i) ?_,
    Finset.mem_singleton.1 (Finsupp.support_single_subset hi)⟩
  push_cast
  linear_combination h

end UnrolledWeightModule

namespace SpaceRibbonGraph

/-- One loop coloured by a formal combination expands along that combination. -/
lemma valueWithLoops_eq_finsuppSum (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL : L.numComponents = 1)
    (hd : Disjoint L.image G.1.image) (Ω : UnrolledWeightModule r →₀ ℂ) :
    G.valueWithLoops L (fun _ => Ω) =
      Ω.sum fun U c => c * (G.withLoops L (fun _ => U) hd).value := by
  classical
  have : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  let i₀ : Fin L.numComponents := ⟨0, by omega⟩
  have hc : ∀ c : Fin L.numComponents → UnrolledWeightModule r, (fun _ => c i₀) = c := fun c =>
    funext fun i => by rw [Subsingleton.elim i i₀]
  rw [valueWithLoops, dif_pos hd, Finsupp.sum]
  refine Finset.sum_nbij' (fun c => c i₀) (fun U _ => U) (fun c h => Fintype.mem_piFinset.1 h i₀)
    (fun U h => Fintype.mem_piFinset.2 fun _ => h) (fun c _ => hc c) (fun U _ => rfl) fun c _ => ?_
  rw [hc c, Fintype.prod_subsingleton _ i₀]

/-- **Blowing down a directed circle.** The circle runs in the direction `o` and has framing `-1`
or `+1` as `o` is true or false; its Kirby colour has the degree of every bundle to which an
isotopy off the wall brings the graph. Its value is `Δ±` times that of the graph with the opposite
full twist. -/
theorem valueWithLoops_kirbyColour_of_directed (o : Bool) (R R' : SpaceRibbonGraph r)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle)
    (g : CircleReparam)
    (hflat : ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hn : ∀ t, θ (t + 1) = θ t + (1 : ℤ) * (2 * π)) (i : Fin K.numComponents),
      (∀ t, K.curve i t = (flat θ 1 hθ hn).curve o (g.toFun t)) ∧
        AreFramingsHomotopic (K.curve i) (K.framing i)
          (fun t => (flat θ 1 hθ hn).field o (g.toFun t)))
    (hwall : Disjoint R.1.image twistWall) (hP : R.HasProjectiveStrand)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (bif o then 1 else -1)) R.1 R'.1)
    {α : ℂ} (hα : ∀ n : ℤ, α ≠ n)
    (hV : ∀ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Injective h)
      (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x))
      (s : List (TangleEnd (UnrolledWeightModule r))),
      IsIsotopicToIdIn (𝓡 3) twistWallᶜ h → (R.1.map hs hi hm).IsDiscBundle 2 s →
        weightDegree (QuotientAddGroup.mk α) (endsObject id s)) :
    R.valueWithLoops K.toFramedLink (fun _ => kirbyColour r α) =
      (bif o then deltaMinus r else deltaPlus r) * R'.value := by
  classical
  obtain ⟨s, T, T', hT, hu, hcT, hR'T, ⟨h, hs, hi, hm, hh, hb, hcar⟩, hmove⟩ :=
    exists_unit_bundle hwall _ hR'
  have hPT : T.HasProjectiveStrand :=
    (hasProjectiveStrand_iff_of_isCarriedBy (G := R.map hs hi hm) hcar).1 hP
  have hwT : Disjoint T.1.image twistWall := hT.disjoint_twistWall
  have hKimg : K.toFramedLink.image ⊆ horizontalUnitCircle := by
    rw [K.toFramedLink_image_eq]
    exact iUnion_subset fun i => (hcirc i).le
  have hKW : K.toFramedLink.image ⊆ twistWall := fun x hx =>
    ⟨(hKimg hx).1, by rw [(hKimg hx).2, abs_zero]; exact zero_le_one⟩
  have hdR : Disjoint K.toFramedLink.image R.1.image := hwall.symm.mono_left hKW
  have hdT : Disjoint K.toFramedLink.image T.1.image := hwT.symm.mono_left hKW
  -- the two flat circles
  set P := flat (fun _ => π) 0 contDiff_const (by simp)
  have hn : ∀ t : ℝ, (fun t : ℝ => 2 * π * t) (t + 1) = 2 * π * t + (1 : ℤ) * (2 * π) :=
    fun t => by push_cast; ring
  set Q := flat (fun t : ℝ => 2 * π * t) 1 (by fun_prop) hn
  have hPh : ∀ t, |P.height t| ≤ 1 := fun t => by simp [P, flat]
  have hQh : ∀ t, |Q.height t| ≤ 1 := fun t => by simp [Q, flat]
  have hdP := CylinderProfile.disjoint_of_wall o P hPh hwT
  have hdQ := CylinderProfile.disjoint_of_wall o Q hQh hwT
  -- for each colour, the twisted circle costs a scalar and leaves the circle of the drawing
  have : Nonempty (SpaceRibbonGraph r) := ⟨R⟩
  have key : ∀ U ∈ (kirbyColour r α).support, ∃ (S : SpaceRibbonGraph r) (θ : ℂ),
      (bif o then (RibbonCategory.twist U).inv else (RibbonCategory.twist U).hom) = θ • 𝟙 U ∧
      (R.withLoops K.toFramedLink (fun _ => U) hdR).value = θ * S.value ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph T.bundleCharted.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling o s U) ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) s (Encircled.lane s.length) a b := fun U hU => by
    obtain ⟨a, ha, rfl⟩ := exists_eq_highestWeightModule_of_mem_kirbyColour hα hU
    set V := highestWeightModule r a
    set x := qPow r ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)
    have hVP : Projective V := projective_highestWeightModule ha
    have hx : (RibbonCategory.twist V).hom = x • 𝟙 V := twist_hom_highestWeightModule a
    obtain ⟨S, hS, hout, hin, hrow⟩ := exists_encircled_drawing o T hT hu V hdP
    obtain ⟨T₁, T₂, hT₁, hu₁, hc₁, hiso₁, hiso₂⟩ := CylinderProfile.exists_kink_bundle o T hwT V
      (bif o then -1 else 1) P Q (fun t => by simp [P, flat, pi_pos])
      (fun t => by simp [Q, flat, pi_pos]) rfl (by cases o <;> rfl) hPh hQh
    have hcases : (bif o then -1 else 1 : ℤ) = bif !o then 1 else -1 := by cases o <;> rfl
    rw [hcases] at hc₁
    refine ⟨S, bif o then x⁻¹ else x, ?_, ?_, hout, hin, hrow⟩
    · cases o
      exacts [hx, inv_eq_smul hx]
    · have h₁ := hmove K.toFramedLink hKimg (fun _ => V) hdR hdT
      have h₂ : (T.withLoops K.toFramedLink (fun _ => V) hdT).IsIsotopic
          (T.withLoops (Q.toLink o).toFramedLink (fun _ => V) hdQ) := by
        refine withLoops_isIsotopic_of_motion K (Q.toLink o) (finCongr hK) .refl (fun i => ?_)
          (.of_tangentMap_eq (f := fun y => y) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i t => congrFun tangentMap_id _)
            (fun i t _ => congrFun tangentMap_id _) fun _ _ _ => rfl) (fun _ => V) hdT hdQ
        obtain ⟨hc, hf⟩ := hflat _ (by fun_prop) hn i
        refine ⟨g, hc, ?_⟩
        have hid : (fun t => fderiv ℝ (AmbientIsotopy.refl.toFun 1) (K.curve i t)
            (K.framing i t)) = K.framing i := funext fun t => by
          show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y) _ _ = _
          simp
        rw [hid]
        exact (funext fun t => hc t : K.curve i = _) ▸ hf
      rw [value_eq_of_isIsotopic (Relation.EqvGen.trans _ _ _ h₁
          (Relation.EqvGen.trans _ _ _ h₂ hiso₂)),
        value_fullTwist_single (!o) hT₁ hu₁ hc₁ hVP hx, ← value_eq_of_isIsotopic hiso₁,
        value_eq_of_isIsotopic hS]
      cases o <;> rfl
  choose! S θ hθ hval hout hin hrow using key
  rw [valueWithLoops_eq_finsuppSum R _ hK hdR, value_eq_of_isIsotopic hR'T,
    ← sum_mul_value_encircling o hT hu hcT hPT hα (hV h hs hi hm s hh hb) hθ S
      (fun U hU => restrict_closedBox_compl_congr (hout U hU)) hin
      (fun U hU => ⟨hrow U hU _ _ le_rfl (by norm_num) (.inl le_rfl),
        hrow U hU _ _ (by norm_num) le_rfl (.inr le_rfl)⟩)]
  exact Finset.sum_congr rfl fun U hU => by simp only [hval U hU, mul_assoc]

/-- A circle of Kirby colour run backwards has the Kirby colour of the opposite degree. -/
lemma valueWithLoops_kirbyColour_reverseComponents (R : SpaceRibbonGraph r) (K : SpatialFramedLink)
    (hK : K.numComponents = 1) (hd : Disjoint K.toFramedLink.image R.1.image)
    {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    R.valueWithLoops (K.reverseComponents fun _ => true).toFramedLink
        (fun _ => kirbyColour r (-α)) =
      R.valueWithLoops K.toFramedLink (fun _ => kirbyColour r α) := by
  classical
  have hd2 : Disjoint (K.reverseComponents fun _ => true).toFramedLink.image R.1.image := by
    rw [SpatialFramedLink.toFramedLink_image_eq]
    refine Eq.subst (motive := fun A => Disjoint A R.1.image) ?_ (K.toFramedLink_image_eq ▸ hd)
    exact (K.toLink.image_reverseComponents_eq fun _ => true).symm
  rw [valueWithLoops_eq_finsuppSum R _ hK hd2, valueWithLoops_eq_finsuppSum R _ hK hd]
  simp only [← smul_eq_mul]
  rw [kirbyColour_sum, kirbyColour_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  set a : ℂ := α + r - 1 - 2 * i
  have ha : ∀ n : ℤ, a ≠ n := fun n h => hα (n - r + 1 + 2 * i) (by
    push_cast; linear_combination h)
  have e : -α + r - 1 - 2 * ((r - 1 - i : ℕ) : ℂ) = -a := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (show 1 ≤ r by omega)]
    push_cast
    simp only [a]
    ring
  rw [e, modifiedDim_neg ha]
  have hproj : (R.withLoops K.toFramedLink (fun _ => highestWeightModule r a)
      hd).HasProjectiveStrand :=
    ⟨.inl (Fin.castAdd _ (⟨0, hK ▸ Nat.one_pos⟩ : Fin K.numComponents)), by
      show Projective (Fin.append _ R.1.loopColour (Fin.castAdd _ _))
      erw [Fin.append_left]
      exact projective_highestWeightModule ha⟩
  exact congrArg _ (R.value_withLoops_reverse K (fun _ => true) hd hd2 (fun _ => a) hproj)

/-- **The blow-up.** A graph that misses the wall, with a circle of framing `ε = ±1` on the
horizontal unit circle whose Kirby colour has the degree that the class on the complement of the
graph forces, has `Δ±` times the value of the graph with `-ε` full twists. -/
theorem valueWithLoops_blowUp (R R' : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (K : SpatialFramedLink) (hK : K.numComponents = 1)
    (hcirc : ∀ i, range (K.curve i) = horizontalUnitCircle) (hf : ∀ i, K.framingNumber i = ε)
    (hwall : Disjoint R.1.image twistWall)
    (hR' : EmbeddedRibbonGraph.IsCarriedBy (fullTwist (-ε)) R.1 R'.1)
    (gK : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hgK : ∀ m : ℤ, gK ≠ QuotientAddGroup.mk (m : ℂ))
    (γ : C(Circle, ↥R.inSphere.imageᶜ)) (i₀ : Fin K.numComponents)
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (K.curve i₀ t))
    (hrel : ε • gK + θ (loopHomologyClass γ) = 0)
    (Ω : Fin K.numComponents → UnrolledWeightModule r →₀ ℂ) (hΩ : ∀ i, IsKirbyColour r gK (Ω i)) :
    R.valueWithLoops K.toFramedLink Ω =
      (if ε = 1 then deltaPlus r else deltaMinus r) * R'.value := by
  classical
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  obtain ⟨α, hα, rfl, hΩα⟩ := hΩ i₀
  obtain rfl : Ω = fun _ => kirbyColour r α := funext fun i => Subsingleton.elim i₀ i ▸ hΩα
  set d := θ (loopHomologyClass γ)
  have hd : d = -(ε • QuotientAddGroup.mk α) := eq_neg_of_add_eq_zero_right hrel
  have hP : R.HasProjectiveStrand := R.hasProjectiveStrand_of_isCompatible θ hθ
    (loopHomologyClass γ) fun ⟨n, hn⟩ => by
      change (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = d at hn
      rw [hd] at hn
      rcases hε with rfl | rfl
      · rw [one_smul] at hn
        refine hgK (-n) ?_
        rw [Int.cast_neg, QuotientAddGroup.mk_neg, hn, neg_neg]
      · rw [neg_smul, one_smul, neg_neg] at hn
        exact hgK n hn.symm
  obtain ⟨o, g, hflat⟩ := CylinderProfile.exists_flat_of_range K i₀ (hcirc i₀) (hf i₀)
  have hdir : ∀ t, K.curve i₀ t = point o (2 * π * g.toFun t) 0 := (hflat
    (fun t => (bif o then -ε else ε : ℤ) * (2 * π) * t) (by fun_prop) fun t => by ring).1
  -- the degree of a bundle into which the graph is moved
  have hdeg : ∀ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h) (hi : Function.Injective h)
      (hm : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) h x))
      (s : List (TangleEnd (UnrolledWeightModule r))),
      IsIsotopicToIdIn (𝓡 3) twistWallᶜ h → (R.1.map hs hi hm).IsDiscBundle 2 s →
        weightDegree (bif o then d else -d) (endsObject id s) := fun h hs hi hm s hh hb => by
    have hmem : ∀ a : ℝ, toSphereThree (point o a 0) ∈ R.inSphere.imageᶜ := fun a hx => by
      rw [show R.inSphere.image = toSphereThree '' R.1.image from R.1.image_map
        contMDiff_toSphereThree toSphereThree_injective mfderiv_toSphereThree_injective,
        toSphereThree_injective.mem_set_image] at hx
      refine disjoint_left.1 hwall hx ⟨?_, by simp [point]⟩
      simp only [point, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination sin a ^ 2 * Encircled.side_mul_self o + cos_sq_add_sin_sq a
    have hcont : Continuous fun a : ℝ => toSphereThree (point o a 0) :=
      contMDiff_toSphereThree.continuous.comp (by unfold point; fun_prop)
    obtain ⟨γ₁, hγ₁⟩ := exists_circleLoop (f := fun t => toSphereThree (point o (2 * π * t) 0))
      (hcont.comp (continuous_const.mul continuous_id)) (fun t => by simp [point, mul_add])
      fun t => hmem _
    have e : loopHomologyClass γ = loopHomologyClass γ₁ :=
      loopHomologyClass_eq_of_periodic
        (H := fun u t => toSphereThree (point o (2 * π * ((1 - u) * g.toFun t + u * t)) 0))
        (hcont.comp (by have := g.smooth.continuous; fun_prop))
        (fun u t => by
          rw [g.map_add_one, show 2 * π * ((1 - u) * (g.toFun t + 1) + u * (t + 1)) =
            2 * π * ((1 - u) * g.toFun t + u * t) + 2 * π by ring]
          simp [point])
        (fun u _ t => hmem _) (fun t => by simpa [hdir] using hγ t) fun t => by simpa using hγ₁ t
    show weightDegree (bif o then θ (loopHomologyClass γ) else -θ (loopHomologyClass γ)) _
    rw [e]
    exact R.weightDegree_of_isDiscBundle θ hθ hh hs hi hm hb o γ₁ hγ₁
  by_cases ho : ε = bif o then -1 else 1
  · subst ho
    have hd' : (bif o then d else -d) = QuotientAddGroup.mk α := by
      rw [hd]; cases o <;> simp
    refine (valueWithLoops_kirbyColour_of_directed o R R' K hK hcirc g (fun φ hφ hn i => by
      obtain rfl := Subsingleton.elim i₀ i
      cases o <;> exact hflat φ hφ hn) hwall hP (by cases o <;> exact hR') hα
      fun h hs hi hm s hh hb => hd' ▸ hdeg h hs hi hm s hh hb).trans ?_
    cases o <;> simp
  · obtain rfl : ε = bif o then 1 else -1 := by
      rcases hε with rfl | rfl <;> cases o <;> simp_all
    have hd' : (bif o then d else -d) = QuotientAddGroup.mk (-α) := by
      rw [hd, QuotientAddGroup.mk_neg]; cases o <;> simp
    set K' := K.reverseComponents fun _ => true
    have hcirc' : ∀ i, range (K'.curve i) = horizontalUnitCircle := fun i => by
      show range (fun t => K.curve i (-t)) = _
      rw [← hcirc i]
      exact (neg_surjective (G := ℝ)).range_comp (K.curve i)
    have hf' : K'.framingNumber i₀ = bif o then 1 else -1 :=
      (K.framingNumber_reverseComponents _ i₀).trans (hf i₀)
    obtain ⟨o', g', hflat'⟩ := CylinderProfile.exists_flat_of_range K' i₀ (hcirc' i₀) hf'
    obtain rfl : o' = !o := CylinderProfile.eq_not_of_reversed (g := g) (g' := g') fun t =>
      (hdir (-t)).symm.trans ((hflat'
        (fun t => (bif o' then -(bif o then 1 else -1) else (bif o then 1 else -1) : ℤ) *
          (2 * π) * t) (by fun_prop) fun t => by ring).1 t)
    have hdK : Disjoint K.toFramedLink.image R.1.image := by
      refine hwall.symm.mono_left ?_
      rw [K.toFramedLink_image_eq]
      refine iUnion_subset fun i => (hcirc i).le.trans fun x hx => ⟨hx.1, ?_⟩
      rw [hx.2, abs_zero]
      exact zero_le_one
    refine ((valueWithLoops_kirbyColour_reverseComponents R K hK hdK hα).symm.trans
      (valueWithLoops_kirbyColour_of_directed (!o) R R' K' hK hcirc' g' (fun φ hφ hn i => by
        obtain rfl := Subsingleton.elim (α := Fin K.numComponents) i₀ i
        cases o <;> exact hflat' φ hφ hn) hwall hP (by cases o <;> exact hR')
        (fun n h => hα (-n) (by push_cast; linear_combination -h))
        fun h hs hi hm s hh hb => hd' ▸ hdeg h hs hi hm s hh hb)).trans ?_
    cases o <;> simp

end SpaceRibbonGraph

end Canon

end
