import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Modification.Presentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DirectSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopDegrees
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopParity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LoopUnit

/-!
# A loop shifted by a line

Tensoring the colour of a loop beside a graph with a line multiplies the value by the phase of
the shift in a drawing, which is read from the value of a compatible class on the loop, the
framing number and the sum of the turns of the loop.

## Main results

* `Canon.SpaceRibbonGraph.exists_value_withLoops_tensor_eq_exp`
* `Canon.SpaceRibbonGraph.value_withLoops_tensor_lineModule`
* `Canon.SpaceRibbonGraph.value_withLoops_lineModule`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule UnrolledQuantumGroup RenormalizedInvariant SlicedTangle WeightShift
  ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- A shift by nothing read at another name of zero is the identity. -/
lemma UnrolledWeightModule.toEquiv_cast_refl {X : UnrolledWeightModule r} :
    ∀ {j : ℤ} (h : 0 = j) (x : X.obj), (h ▸ WeightShift.refl X : WeightShift X X j).toEquiv x = x
  | _, rfl, _ => rfl

/-- A box read at equal lists of ends is the box between the equal objects. -/
lemma UnrolledWeightModule.transportBox_eq_eqToHom
    (a : CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    {s t : List (TangleEnd (UnrolledWeightModule r))} (hs : a.bottom = s) (ht : a.top = t) :
    a.transportBox hs ht =
      eqToHom (congrArg (endsObject _root_.id) hs.symm) ≫ a.box ≫
        eqToHom (congrArg (endsObject _root_.id) ht) := by
  subst hs ht
  simp [CouponLabel.transportBox]

namespace SpaceRibbonGraph

open Skein

variable (R : SpaceRibbonGraph r)

/-- Away from the loops the colours of the labels do not see the colour of the loops. -/
lemma labelBox_congr (V X : UnrolledWeightModule r)
    {s t : List (TangleEnd (Option R.1.Strand))} (b : R.1.RelabelledBox Option.some s t)
    (hs : endsObject (_root_.id ∘ R.labelColour V) s = endsObject (_root_.id ∘ R.labelColour X) s)
    (ht : endsObject (_root_.id ∘ R.labelColour V) t = endsObject (_root_.id ∘ R.labelColour X) t) :
    pullCoupon _root_.id (R.labelColour X) couponColour (R.labelBox X) b =
      eqToHom hs.symm ≫ pullCoupon _root_.id (R.labelColour V) couponColour (R.labelBox V) b ≫
        eqToHom ht := by
  simp only [pullCoupon, couponColour, labelBox, EmbeddedRibbonGraph.originalBox,
    transportBox_eq_eqToHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

variable {R} {U : SpatialFramedLink} {hd : Disjoint U.toFramedLink.image R.1.image}

/-- A projective strand stays projective when the loops are tensored. -/
lemma hasProjectiveStrand_withLoops_tensor {V Y : UnrolledWeightModule r}
    (h : (R.withLoops U.toFramedLink (fun _ => V) hd).HasProjectiveStrand) :
    (R.withLoops U.toFramedLink (fun _ => V ⊗ Y) hd).HasProjectiveStrand := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  rcases e with i | i
  · revert he
    refine Fin.addCases (m := U.numComponents) (n := R.1.numLoops) (fun j => ?_) (fun j => ?_) i
    · show Projective (Fin.append (fun _ => V) R.1.loopColour (Fin.castAdd _ j)) →
        Projective (Fin.append (fun _ => V ⊗ Y) R.1.loopColour (Fin.castAdd _ j))
      rw [Fin.append_left, Fin.append_left]
      intro hV
      exact projective_tensor V Y
    · show Projective (Fin.append (fun _ => V) R.1.loopColour (Fin.natAdd _ j)) →
        Projective (Fin.append (fun _ => V ⊗ Y) R.1.loopColour (Fin.natAdd _ j))
      rw [Fin.append_right, Fin.append_right]
      exact id
  · exact he

variable {W : ClosedEmbeddedRibbonGraph (Option R.1.Strand) (R.1.RelabelledBox Option.some) (𝓡 3)
    (EuclideanSpace ℝ (Fin 3))}
  {d : SlicedTangle (Option R.1.Strand) (R.1.RelabelledBox Option.some) [] []}

/-- **The loop tensored with a line, in a drawing**: the phase is that of the class on the loop,
the framing number and the turns of the loop. -/
theorem exists_value_withLoops_tensor_eq_exp
    (hW : (R.withLabelledLoop U hd).IsIsotopic W) (hdraw : IsDrawing (RibbonPicture.ofGraph W.1) d)
    (i₀ : Fin U.numComponents) (hU : U.numComponents = 1)
    {θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ : (R.sphereTriple θ).IsCompatible) {γ : C(Circle, ↥R.inSphere.imageᶜ)}
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (U.curve i₀ t))
    {z : ℂ} (hz : θ (loopHomologyClass γ) = QuotientAddGroup.mk z)
    {V : UnrolledWeightModule r} {v : ℂ} (hV : weightDegree (QuotientAddGroup.mk v) V)
    (hP : (R.withLoops U.toFramedLink (fun _ => V) hd).HasProjectiveStrand) (k : ℤ) :
    ∃ n : ℤ, (R.withLoops U.toFramedLink (fun _ => V ⊗ lineModule r k) hd).value =
      Complex.exp (π * Complex.I * (k * (z + U.framingNumber i₀ * v + 2 * n) +
        (k : ℂ) ^ 2 * r / 2 * U.framingNumber i₀ + k * ((r : ℂ) - 1) *
          ((d.slices.map fun x => turnTerm (fun c : Option R.1.Strand => c.elim 1 0) x.gen).sum :
            ℤ))) * (R.withLoops U.toFramedLink (fun _ => V) hd).value := by
  set X := V ⊗ lineModule r k
  have hPX := hasProjectiveStrand_withLoops_tensor (Y := lineModule r k) hP
  obtain ⟨g, hg, hμ⟩ := exists_meridian_degrees hθ
  by_cases heven : ∀ c, ∃ n : ℤ,
      netFlow (R.1.vertexAt · 0) (R.1.vertexAt · 1) g (some c) = 2 * n
  swap
  · obtain ⟨c, hc⟩ := not_forall.1 heven
    refine ⟨0, ?_⟩
    rw [value_withLoops_eq_zero_of_netFlow hg c (not_exists.1 hc) X hPX,
      value_withLoops_eq_zero_of_netFlow hg c (not_exists.1 hc) V hP, mul_zero]
  obtain ⟨n, hn⟩ := exists_sum_underDegree_eq hW hdraw i₀ hU hμ heven hγ hz v
  refine ⟨n, ?_⟩
  set δ : Option R.1.Strand → ℤ := fun c => c.elim 1 0
  set G : Option R.1.Strand → ℂ := fun c => c.elim v g
  let sh : ∀ c, WeightShift (R.labelColour V c) (R.labelColour X c) (k * δ c)
    | none => (mul_one k).symm ▸ WeightShift.tensorLine V k
    | some e => (mul_zero k).symm ▸ WeightShift.refl (R.1.strandColour e)
  have hfix : ∀ (a : Option R.1.Strand), (∃ e, a = some e) → k * δ a = 0 ∧
      ∃ h : R.labelColour V a = R.labelColour X a,
        ∀ x, (sh a).toEquiv x = linearMap (eqToHom h) x := by
    rintro a ⟨e, rfl⟩
    exact ⟨mul_zero k, rfl, fun x => toEquiv_cast_refl (mul_zero k).symm x⟩
  have hb : ∀ ⦃s t : List (TangleEnd (Option R.1.Strand))⦄
      (b : R.1.RelabelledBox Option.some s t),
      endsWinding (fun c => k * δ c) s = endsWinding (fun c => k * δ c) t ∧
        Intertwines (endsShift sh s) (endsShift sh t) 1
          (pullCoupon _root_.id (R.labelColour V) couponColour (R.labelBox V) b)
          (pullCoupon _root_.id (R.labelColour X) couponColour (R.labelBox X) b) := fun s t b => by
    obtain ⟨hs₀, hs, hxs⟩ := endsShift_of_eq sh (s := s) fun a ha =>
      hfix a.1 (exists_strand_of_mem_box b (List.mem_append_left _ ha))
    obtain ⟨ht₀, ht, hxt⟩ := endsShift_of_eq sh (s := t) fun a ha =>
      hfix a.1 (exists_strand_of_mem_box b (List.mem_append_right _ ha))
    exact ⟨hs₀.trans ht₀.symm,
      intertwines_of_toEquiv_eq hs ht hxs hxt (R.labelBox_congr V X b hs ht)⟩
  have hmem : ∀ c, rightIdealGeneratedBy (idealGenerator r) (R.labelColour V c) →
      rightIdealGeneratedBy (idealGenerator r) (R.labelColour X c)
    | none, h => (isObjectIdeal_rightIdealGeneratedBy _).tensor_right _ h
    | some _, h => h
  have hdeg : ∀ c, weightDegree (QuotientAddGroup.mk (G c)) (R.labelColour V c)
    | none => hV
    | some e => hg e
  have hd' : ∀ x ∈ d.slices, HasCrossingDegrees (fun c => k * δ c) G (R.labelColour V) x.gen :=
    fun x _ => by
      rcases x.gen with ⟨a, b, _ | _⟩ | _ | _ | _
      exacts [.inr (hdeg b.1), .inr (hdeg a.1), trivial, trivial, trivial]
  have hX := isLevelValue_mapColours_of_shift (k := fun c => k * δ c) (g := G) sh
    (isObjectIdeal_rightIdealGeneratedBy _) isModifiedTrace_typicalTrace (R.labelBox V)
    (R.labelBox X) hb hmem d hd' (isLevelValue_mapColours_labelColour hW hdraw V hP)
  rw [isLevelValue_unique isModifiedTrace_typicalTrace
    (isLevelValue_mapColours_labelColour hW hdraw X hPX) hX, shiftPhase_mul_eq_exp, hn,
    sum_underTerm_loop hW hdraw i₀ hU]

/-- In a drawing the label of a loop alone is on no coupon and forms one component, and it
occurs. -/
theorem labelledLoop_component (hW : (R.withLabelledLoop U hd).IsIsotopic W)
    (hdraw : IsDrawing (RibbonPicture.ofGraph W.1) d)
    (i₀ : Fin U.numComponents) (hU : U.numComponents = 1) :
    (∀ x ∈ d.slices, ∀ ⦃s t : List (TangleEnd (Option R.1.Strand))⦄
      (box : R.1.RelabelledBox Option.some s t), x.gen = .coupon box → ∀ a ∈ s ++ t, a.1 ≠ none) ∧
    (∀ Us ∈ ColourSplit.chains none d.slices, ColourSplit.IsChain [] d.slices Us →
      ∃ b, Us = ColourSplit.constChain none b d.slices) ∧
    ∃ x ∈ d.slices, ∃ a ∈ x.tgt, a.1 = none := by
  classical
  have hbox : ∀ x ∈ d.slices, ∀ ⦃s t : List (TangleEnd (Option R.1.Strand))⦄
      (box : R.1.RelabelledBox Option.some s t), x.gen = .coupon box → ∀ a ∈ s ++ t, a.1 ≠ none :=
    fun x _ s t box _ a ha e => by
      obtain ⟨_, he⟩ := exists_strand_of_mem_box box ha
      exact Option.some_ne_none _ (he.symm.trans e)
  obtain ⟨eL, eE, hcol⟩ := hW.exists_strandEquiv
  let i₁ : Fin W.1.numLoops := eL (Fin.castAdd R.1.numLoops i₀)
  have hi₁ : W.1.loopColour i₁ = none :=
    (hcol (.inl _)).trans (Fin.append_left (fun _ => none) _ i₀)
  have huniq : ∀ e, W.1.strandColour e = none → e = .inl i₁ := fun e he => by
    obtain ⟨e, rfl⟩ := (Equiv.sumCongr eL eE).surjective e
    rw [hcol] at he
    rcases e with i | i
    · refine congrArg (fun j => Sum.inl (eL j)) ?_
      revert he
      refine Fin.addCases (m := U.numComponents) (n := R.1.numLoops) (fun j _ => ?_)
        (fun j he => ?_) i
      · exact congrArg _ (Fin.ext (by omega))
      · change Fin.append (fun _ => none) (R.relabel Option.some).1.loopColour
          (Fin.natAdd _ j) = none at he
        erw [Fin.append_right] at he
        exact absurd he (Option.some_ne_none _)
    · have key : ∀ y : Fin 0 ⊕ Fin R.1.numEdges,
          Sum.elim (fun i => i.elim0) (R.relabel Option.some).1.edgeColour y ≠
            (none : Option R.1.Strand)
        | .inl j => j.elim0
        | .inr _ => Option.some_ne_none _
      exact absurd he (key (finSumFinEquiv.symm i))
  obtain ⟨hconn, hsep⟩ := isPreconnected_colourSet_loop i₁ hi₁ huniq
  refine ⟨hbox, fun Us => hdraw.exists_eq_constChain hbox hsep hconn, ?_⟩
  obtain ⟨x, hx, a, ha, e⟩ := RibbonLevel.exists_end_of_isDrawing hdraw (Sum.inl i₁)
  obtain ⟨s, p, q, hp, -, epq, has⟩ := d.exists_line_of_end hx ha
  rcases IsPath.eq_or_exists_tgt hp with rfl | ⟨y, hy, rfl⟩
  · simp at has
  · exact ⟨y, epq ▸ List.mem_append_left q hy, a, has, e.trans hi₁⟩

/-- **A loop tensored with an even line.** -/
theorem value_withLoops_tensor_lineModule (R : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible) (U : SpatialFramedLink) (hU : U.numComponents = 1)
    (hd : Disjoint U.toFramedLink.image R.1.image) (i₀ : Fin U.numComponents)
    (V : UnrolledWeightModule r) (v z : ℂ) (hV : weightDegree (QuotientAddGroup.mk v) V)
    (γ : C(Circle, ↥R.inSphere.imageᶜ))
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (U.curve i₀ t))
    (hz : θ (loopHomologyClass γ) = QuotientAddGroup.mk z)
    (h : (R.withLoops U.toFramedLink (fun _ => V) hd).HasProjectiveStrand) (m : ℤ) :
    (R.withLoops U.toFramedLink (fun _ => V ⊗ lineModule r (2 * m)) hd).value =
      Complex.exp (2 * π * Complex.I * m * (z + U.framingNumber i₀ * v)) *
        (R.withLoops U.toFramedLink (fun _ => V) hd).value := by
  obtain ⟨W, d, hW, hdraw, -⟩ := RibbonTangle.exists_isIsotopic_isDrawing (R.withLabelledLoop U hd)
  obtain ⟨n, hn⟩ := exists_value_withLoops_tensor_eq_exp hW hdraw i₀ hU hθ hγ hz hV h (2 * m)
  rw [hn]
  congr 1
  generalize (d.slices.map fun x => turnTerm (fun c : Option R.1.Strand => c.elim 1 0) x.gen).sum
    = T
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨2 * m * n + m ^ 2 * r * U.framingNumber i₀ + m * ((r : ℤ) - 1) * T, ?_⟩
  push_cast
  ring

/-- **A loop coloured by a line** multiplies the value by a sign and the phase of the class on
it. -/
theorem value_withLoops_lineModule (R : SpaceRibbonGraph r) (hR : R.HasProjectiveStrand)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible) (U : SpatialFramedLink) (hU : U.numComponents = 1)
    (hd : Disjoint U.toFramedLink.image R.1.image) (i₀ : Fin U.numComponents)
    (γ : C(Circle, ↥R.inSphere.imageᶜ))
    (hγ : ∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (U.curve i₀ t))
    (z : ℂ) (hz : θ (loopHomologyClass γ) = QuotientAddGroup.mk z) (hr : ¬ 4 ∣ r) (k : ℤ)
    (hk : Even ((r : ℤ) * k)) :
    (R.withLoops U.toFramedLink (fun _ => lineModule r k) hd).value =
      (-1 : ℂ) ^ (k * ((r : ℤ) - 1)) * Complex.exp (π * Complex.I * k * z) * R.value := by
  obtain ⟨W, d, hW, hdraw, -⟩ := RibbonTangle.exists_isIsotopic_isDrawing (R.withLabelledLoop U hd)
  have hP : (R.withLoops U.toFramedLink (fun _ => lineModule r 0) hd).HasProjectiveStrand :=
    hasProjectiveStrand_withLoops hR _ _ hd
  obtain ⟨n, hn⟩ := exists_value_withLoops_tensor_eq_exp hW hdraw i₀ hU hθ hγ hz (v := 0)
    ModifiedStrand.weightDegree_lineModule_zero hP k
  obtain ⟨hbox, hconn, hocc⟩ := labelledLoop_component hW hdraw i₀ hU
  obtain ⟨j, hj⟩ := UnrolledWeightModule.odd_sum_underTerm_add_turnTerm
    (δ := fun c : Option R.1.Strand => c.elim 1 0) rfl
    (fun c hc => by cases c with | none => exact absurd rfl hc | some e => rfl) d hbox hconn hocc
  rw [List.sum_map_add, sum_underTerm_loop hW hdraw i₀ hU] at hj
  rw [value_withLoops_iso R U.toFramedLink hd _ (fun _ => lineModule r 0 ⊗ lineModule r k)
      (fun _ => eqToIso (congrArg (lineModule r) (zero_add k).symm) ≪≫
        (lineModuleTensorIso 0 k).symm) (hasProjectiveStrand_withLoops hR _ _ hd),
    hn, R.value_withLoops_trivialLine hR U hU hd]
  congr 1
  obtain ⟨e, he⟩ : ∃ e : ℤ, k ^ 2 * r - 2 * k * ((r : ℤ) - 1) = 4 * e := by
    rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨l ^ 2 * r - l * (r - 1), by ring⟩
    · obtain ⟨s, hs⟩ : Even (r : ℤ) :=
        (Int.even_mul.1 hk).resolve_right fun h => absurd h (by simp [parity_simps])
      obtain ⟨t, ht⟩ : Odd s := by
        rcases Int.even_or_odd s with ⟨t, rfl⟩ | h
        · exact absurd (Int.natCast_dvd_natCast.1 ⟨t, by rw [hs]; push_cast; ring⟩) hr
        · exact h
      obtain rfl := ht
      exact ⟨4 * l ^ 2 * t + 2 * l ^ 2 + l - t, by rw [hs]; ring⟩
  have heC : (k : ℂ) ^ 2 * r - 2 * k * ((r : ℂ) - 1) = 4 * e := by exact_mod_cast he
  have hjC : (U.framingNumber i₀ : ℂ) +
      ((d.slices.map fun x => turnTerm (fun c : Option R.1.Strand => c.elim 1 0) x.gen).sum : ℤ) =
      2 * j + 1 := by exact_mod_cast hj
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  generalize (d.slices.map fun x => turnTerm (fun c : Option R.1.Strand => c.elim 1 0) x.gen).sum
    = T at hjC ⊢
  refine ⟨k * n + k * ((r : ℤ) - 1) * j + e * U.framingNumber i₀, ?_⟩
  push_cast
  linear_combination (π * Complex.I * U.framingNumber i₀ / 2) * heC +
    (π * Complex.I * k * ((r : ℂ) - 1)) * hjC

end SpaceRibbonGraph

end Canon

end
