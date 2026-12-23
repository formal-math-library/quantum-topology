import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Slide
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Class
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ClassErase
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ComponentSplit
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KirbyChoice
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LineLoop
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Motion

/-!
# Lifts of the degrees of a surgery link

A shift of the parameter of one loop by a multiple of `2 r` multiplies the value by a phase: the
class on the complement of the other loops, taken on the loop, plus the framing number times the
degree. A class that vanishes on the parallels of the loops makes this phase trivial, so that the
value with Kirby colours depends on their degrees only.

## Main results

* `Canon.SpaceRibbonGraph.exists_split_loop_class`
* `Canon.SpaceRibbonGraph.valueWithLoops_eq_of_parallel_eq_zero`
* `Canon.SpaceRibbonGraph.valueWithLoops_eq_of_isKirbyColour`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Real

namespace Canon

open UnrolledWeightModule Link.IsOpenTubeFamily

variable {r : ℕ} [r.AtLeastTwo]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace SpaceRibbonGraph

/-- Every added loop is a strand, with the colour given to it. -/
lemma exists_strand_withLoops_loop (G : SpaceRibbonGraph r) (L : FramedLink (𝓡 3) E3)
    (c : Fin L.numComponents → UnrolledWeightModule r) (hd : Disjoint L.image G.1.image)
    (j : Fin L.numComponents) :
    ∃ e : (G.withLoops L c hd).inSphere.Strand,
      (G.withLoops L c hd).inSphere.curve e = (fun t => toSphereThree (L.band j t).proj) ∧
      (G.withLoops L c hd).inSphere.domain e = univ ∧
      (G.withLoops L c hd).inSphere.strandColour e = c j := by
  refine ⟨.inl (Fin.castAdd G.1.numLoops j), funext fun t => ?_, rfl, ?_⟩
  · show toSphereThree ((Fin.append L.band G.1.loop (Fin.castAdd _ j)) t).proj = _
    erw [Fin.append_left]
  · show Fin.append c G.1.loopColour (Fin.castAdd _ j) = _
    erw [Fin.append_left]

/-- A compatible class is one also for a graph that covers the same points with strands that are
strands of the given one, of the same colours. -/
lemma isCompatible_comp_inclusion {R R' : SpaceRibbonGraph r}
    (himg : R'.inSphere.image = R.inSphere.image)
    (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hθ : (R.sphereTriple θ).IsCompatible)
    (hs : ∀ s : R'.inSphere.Strand, ∃ s' : R.inSphere.Strand,
      R.inSphere.curve s' = R'.inSphere.curve s ∧ R.inSphere.domain s' = R'.inSphere.domain s ∧
      R.inSphere.strandColour s' = R'.inSphere.strandColour s) :
    (R'.sphereTriple (θ.comp (singularHomologyMap 1
      (ContinuousMap.inclusion (compl_subset_compl.2 himg.ge) :
        C(↥R'.inSphere.imageᶜ, ↥R.inSphere.imageᶜ))))).IsCompatible := by
  intro s (γ : C(Circle, ↥R'.inSphere.imageᶜ)) hγ
  obtain ⟨s', hc, hd, hcol⟩ := hs s
  show weightDegree (θ (singularHomologyMap 1 _ (loopHomologyClass γ))) _
  rw [singularHomologyMap_loopHomologyClass]
  refine Eq.subst (motive := fun X => weightDegree (θ (loopHomologyClass _)) X) hcol
    (hθ s' _ ?_)
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ :=
    (show IsMeridianLoop (ManifoldOrientation.sphere 3) R'.inSphere.image (R'.inSphere.curve s)
      (R'.inSphere.domain s) γ from hγ)
  refine ⟨φ, h1, h2, h3, fun x => ?_, ?_, h6⟩
  · show φ x ∈ R.inSphere.image ↔ _
    rw [← himg]; exact h4 x
  · show ∃ q : ℝ → ℝ, StrictMono q ∧ Continuous q ∧
      ∀ z, q z ∈ R.inSphere.domain s' ∧ φ !₂[0, 0, z] = R.inSphere.curve s' (q z)
    rw [hc, hd]; exact h5

/-- A loop of the link split off from the others, with a class on their complement: its value
on the loop plus the framing number times the degree of the colour vanishes in `ℂ / 2ℤ` when a
class on the complement of all loops vanishes on the parallels of the loop. -/
theorem exists_split_loop_class (G : SpaceRibbonGraph r) (L : SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → E3} (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hd : Disjoint L.toFramedLink.image G.1.image) (a : Fin L.toFramedLink.numComponents → ℂ)
    (i : Fin L.toFramedLink.numComponents)
    {θA : singularHomology 1 ↥(G.withLoops L.toFramedLink
      (fun j => highestWeightModule r (a j)) hd).inSphere.imageᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθA : ((G.withLoops L.toFramedLink
      (fun j => highestWeightModule r (a j)) hd).sphereTriple θA).IsCompatible)
    (hpar : ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ,
      ∀ γ : C(Circle, ↥(G.withLoops L.toFramedLink
        (fun j => highestWeightModule r (a j)) hd).inSphere.imageᶜ),
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) =
          toSphereThree (τ i (t, (ρ : ℝ)))) → θA (loopHomologyClass γ) = 0) :
    ∃ (R : SpaceRibbonGraph r) (U : SpatialFramedLink) (u : Fin U.numComponents)
      (hU : Disjoint U.toFramedLink.image R.1.image),
      U.numComponents = 1 ∧
      (∀ W, (G.withLoops L.toFramedLink
          (Function.update (fun j => highestWeightModule r (a j)) i W) hd).value =
        (R.withLoops U.toFramedLink (fun _ => W) hU).value) ∧
      ∃ (θ : singularHomology 1 ↥R.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (γ : C(Circle, ↥R.inSphere.imageᶜ)) (z : ℂ) (k : ℤ),
        (R.sphereTriple θ).IsCompatible ∧
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (U.curve u t)) ∧
        θ (loopHomologyClass γ) = QuotientAddGroup.mk z ∧
        z + U.framingNumber u * (a i + r - 1) = 2 * k := by
  classical
  obtain ⟨L', U, e, u, hU1, -, hb, heiu, hcurve, hfr⟩ := L.exists_split_component i
  have huniq : ∀ v : Fin U.numComponents, v = u := fun v => Fin.ext (by omega)
  obtain ⟨h₂, hU'⟩ := disjoint_withLoops_parts (G := G) (L := L.toFramedLink)
    (L' := L'.toFramedLink) (U := U.toFramedLink) e hb hd
  have him := FramedLink.image_eq_union (L := L.toFramedLink) (L₁ := L'.toFramedLink)
    (L₂ := U.toFramedLink) e hb
  let V := fun b : ℂ => highestWeightModule r b
  let c : Fin L.numComponents → UnrolledWeightModule r := fun j => V (a j)
  let c₂ : Fin L'.numComponents → UnrolledWeightModule r := fun k => c (e.symm (.inl k))
  let R := G.withLoops L'.toFramedLink c₂ h₂
  have hU : Disjoint U.toFramedLink.image R.1.image := hU' _
  have hvalue : ∀ W : UnrolledWeightModule r,
      (G.withLoops L.toFramedLink (Function.update c i W) hd).value =
        (R.withLoops U.toFramedLink (fun _ => W) hU).value := fun W =>
    value_withLoops_update (L := L.toFramedLink) (L' := L'.toFramedLink) (U := U.toFramedLink)
      e hb hU1 heiu c W hd h₂ hU
  -- a class on the complement of the other loops
  let cU : Fin U.numComponents → UnrolledWeightModule r := fun _ => V (a i)
  let W := R.withLoops U.toFramedLink cU hU
  let A := G.withLoops L.toFramedLink c hd
  have hbl : ∀ k : Fin L'.numComponents,
      L.toFramedLink.band (e.symm (.inl k)) = L'.toFramedLink.band k := fun k =>
    (hb _).trans (congrArg _ (e.apply_symm_apply _))
  have himg : W.inSphere.image = A.inSphere.image := by
    rw [show W.inSphere.image = toSphereThree '' W.1.image from EmbeddedRibbonGraph.image_map ..,
      show A.inSphere.image = toSphereThree '' A.1.image from EmbeddedRibbonGraph.image_map ..,
      show W.1.image = _ from image_withLoops (L := U.toFramedLink) _ hU,
      show R.1.image = _ from image_withLoops (L := L'.toFramedLink) c₂ h₂,
      show A.1.image = _ from image_withLoops (L := L.toFramedLink) c hd, him, ← union_assoc,
      union_comm U.toFramedLink.image]
  let ι : C(↥W.inSphere.imageᶜ, ↥A.inSphere.imageᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 himg.ge)
  let θW := θA.comp (singularHomologyMap 1 ι)
  have hθW : (W.sphereTriple θW).IsCompatible :=
    isCompatible_comp_inclusion himg θA hθA fun s => by
      have hcur : ∀ (X : SpaceRibbonGraph r) (x : X.1.Strand),
          X.inSphere.curve x = fun t => toSphereThree (X.1.curve x t) := fun X x =>
        funext fun t => by rcases x <;> rfl
      rcases strand_withLoops_cases R U.toFramedLink _ hU s with ⟨v, h1, h2, h3⟩ | ⟨s₀, h1, h2, h3⟩
      · obtain ⟨s', h1', h2', h3'⟩ := exists_strand_withLoops_loop G L.toFramedLink c hd i
        refine ⟨s', ?_, h2'.trans h2.symm, h3'.trans h3.symm⟩
        rw [h1', h1, hb, heiu, huniq v]
        rfl
      rcases strand_withLoops_cases G L'.toFramedLink c₂ h₂ s₀ with
        ⟨k, k1, k2, k3⟩ | ⟨t, k1, k2, k3⟩
      · obtain ⟨s', h1', h2', h3'⟩ :=
          exists_strand_withLoops_loop G L.toFramedLink c hd (e.symm (.inl k))
        refine ⟨s', ?_, h2'.trans (h2.trans k2).symm, h3'.trans (h3.trans k3).symm⟩
        rw [h1', h1, ← hcur R s₀, show R.inSphere.curve s₀ = _ from k1]
        exact funext fun t => congrArg (fun b => toSphereThree b.proj) (congrFun (hbl k) t)
      · obtain ⟨s', h1', h2', h3'⟩ := exists_strand_withLoops G L.toFramedLink c hd t
        exact ⟨s', h1'.trans ((hcur G t).trans
          (h1.trans ((hcur R s₀).symm.trans k1)).symm), h2'.trans (h2.trans k2).symm,
          h3'.trans (h3.trans k3).symm⟩
  let vC : ℂ := a i + r - 1
  let v : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := QuotientAddGroup.mk vC
  obtain ⟨θ, hθ, herase⟩ := exists_class_erase R U hU1 cU hU θW hθW v
    fun u (γ : C(Circle, ↥W.inSphere.imageᶜ)) hγ => by
      obtain ⟨s, h1, h2, h3⟩ :=
        exists_strand_withLoops_loop R U.toFramedLink cU hU u
      have := hθW s γ (by
        show IsMeridianLoop (ManifoldOrientation.sphere 3) W.inSphere.image (W.inSphere.curve s)
          (W.inSphere.domain s) γ
        rw [h1, h2]; exact hγ)
      rw [show (W.sphereTriple θW).graph.strandColour s = V (a i) from h3] at this
      exact weightDegree_highestWeightModule_iff.1 this
  -- the loop and a parallel of it
  have hRimg : R.inSphere.image = toSphereThree '' R.1.image := EmbeddedRibbonGraph.image_map ..
  have hcore : ∀ t, L.curve i t ∉ R.1.image := fun t => Set.disjoint_left.1 hU (by
    rw [U.toFramedLink_image_eq]; exact mem_iUnion.2 ⟨u, t, congrFun hcurve t⟩)
  obtain ⟨δ, hδ, hthin⟩ := hτ.1.exists_thin i R.1.isCompact_image.isClosed hcore
  obtain ⟨δ', hδ', hzero⟩ := hpar
  obtain ⟨ρ, hρ, hρlt⟩ := exists_between (lt_min hδ hδ')
  have hst : ∀ (t : ℝ) (z : ℂ),
      sphereTube τ i (Circle.exp (2 * π * t), z) = toSphereThree (τ i (t, z)) := fun t z =>
    congrArg toSphereThree (Link.onSolidTorus_tubeCover (hτ.1.periodic i) (t, z))
  have hsurj : ∀ w : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = w := fun w =>
    ⟨Complex.arg w / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  have hoff : ∀ (x : unitInterval) (w : Circle),
      sphereTube τ i (w, (((1 - (x : ℝ)) * ρ : ℝ) : ℂ)) ∈ R.inSphere.imageᶜ := fun x w h => by
    obtain ⟨t, rfl⟩ := hsurj w
    rw [hRimg, hst, toSphereThree_injective.mem_set_image] at h
    refine hthin t _ ?_ h
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.2 x.2.2) hρ.le)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hρ.le (by linarith [x.2.1]))
      (hρlt.trans_le (min_le_left _ _))
  let H : C(unitInterval × Circle, ↥R.inSphere.imageᶜ) := ⟨fun p => ⟨_, hoff p.1 p.2⟩,
    ((hτ.1.isOpenEmbedding_sphereTube i).continuous.comp (continuous_snd.prodMk
      (by fun_prop))).subtype_mk _⟩
  let γp : C(Circle, ↥R.inSphere.imageᶜ) := H.comp ⟨fun w => (0, w), by fun_prop⟩
  let γc : C(Circle, ↥R.inSphere.imageᶜ) := H.comp ⟨fun w => (1, w), by fun_prop⟩
  have hhom : γp.Homotopic γc :=
    ⟨{ toContinuousMap := H, map_zero_left := fun w => rfl, map_one_left := fun w => rfl }⟩
  have hpar' : ∀ w, (γp w : SphereThree) ∈ W.inSphere.imageᶜ := fun w h => by
    rw [show W.inSphere.image = toSphereThree '' W.1.image from EmbeddedRibbonGraph.image_map ..,
      show W.1.image = _ from image_withLoops _ hU, image_union] at h
    refine h.elim (fun h => ?_) fun h => (γp w).2 (hRimg.symm.subset h)
    obtain ⟨t, rfl⟩ := hsurj w
    rw [U.toFramedLink_image_eq] at h
    obtain ⟨y, hy, hye⟩ := h
    obtain ⟨v, s, rfl⟩ := mem_iUnion.1 hy
    rw [huniq v, hcurve] at hye
    rw [show (γp _ : SphereThree) = _ from hst t _] at hye
    have := toSphereThree_injective hye
    simp only [sub_zero, one_mul, ContinuousMap.coe_mk, Icc.coe_zero] at this
    exact (hτ.1.areDisjointLoops i hρ.ne').apply_ne s t this
  let γW : C(Circle, ↥W.inSphere.imageᶜ) :=
    ⟨fun w => ⟨γp w, hpar' w⟩, (continuous_subtype_val.comp γp.continuous).subtype_mk _⟩
  have hγp : ∀ t : ℝ,
      (γp (Circle.exp (2 * π * t)) : SphereThree) = toSphereThree (τ i (t, (ρ : ℂ))) := fun t => by
    rw [show (γp _ : SphereThree) = _ from hst t _]
    simp
  have hlk : AreDisjointLoops (fun t => τ i (t, (ρ : ℂ))) (U.curve u) :=
    hcurve.symm ▸ (hτ.1.areDisjointLoops i hρ.ne').symm
  obtain ⟨hd₁, hl₁⟩ := hτ.2 i
  have hf : Canon.linkingNumber hlk = U.framingNumber u := by
    refine (linkingNumber_comm hlk).symm.trans ?_
    rw [hfr, ← hl₁, Canon.linkingNumber, Canon.linkingNumber, hcurve]
    show round (gaussLinkingIntegral (L.curve i) fun t => τ i (t, (ρ : ℂ))) =
      round (gaussLinkingIntegral (L.curve i) fun t => τ i (t, 1))
    rw [hτ.1.gaussLinkingIntegral_eq i hρ one_pos, Complex.ofReal_one]
  have h0 : θW (loopHomologyClass γW) = 0 := by
    show θA (singularHomologyMap 1 ι (loopHomologyClass γW)) = 0
    rw [singularHomologyMap_loopHomologyClass]
    exact hzero ρ ⟨hρ, hρlt.trans_le (min_le_right _ _)⟩ _ fun t => hγp t
  have hsum := herase _ γW γp u hlk hγp fun w => rfl
  replace hsum := h0.symm.trans hsum
  rw [loopHomologyClass_eq_of_homotopic hhom, hf] at hsum
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (θ (loopHomologyClass γc))
  rw [← hz, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add, eq_comm,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hsum
  obtain ⟨k, hk⟩ := hsum
  simp only [zsmul_eq_mul] at hk
  refine ⟨R, U, u, hU, hU1, hvalue, θ, γc, z, k, hθ, fun t => ?_, hz.symm, ?_⟩
  · rw [show (γc _ : SphereThree) = _ from hst t _]
    simp only [sub_self, zero_mul, Complex.ofReal_zero, ContinuousMap.coe_mk, Icc.coe_one]
    exact congrArg toSphereThree ((hτ.1.core i t).trans (congrFun hcurve t).symm)
  · linear_combination -hk

/-- If in every colouring of the given degrees some compatible class on the complement of the
graph and the link vanishes on the parallels of the link, the value with Kirby colours of these
degrees does not depend on their choice. -/
theorem valueWithLoops_eq_of_parallel_eq_zero (G : SpaceRibbonGraph r) (L : SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → E3} (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hclass : ∀ (c : Fin L.numComponents → UnrolledWeightModule r)
      (hd : Disjoint L.toFramedLink.image G.1.image), (∀ i, weightDegree (g i) (c i)) →
      ∃ θ, ((G.withLoops L.toFramedLink c hd).sphereTriple θ).IsCompatible ∧
        ∀ i, ∃ δ > 0, ∀ ρ ∈ Ioo 0 δ,
          ∀ γ : C(Circle, ↥(G.withLoops L.toFramedLink c hd).inSphere.imageᶜ),
          (∀ t : ℝ, (γ (Circle.exp (2 * π * t)) : SphereThree) =
            toSphereThree (τ i (t, (ρ : ℝ)))) → θ (loopHomologyClass γ) = 0)
    {Ω Ω' : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i)) (hΩ' : ∀ i, IsKirbyColour r (g i) (Ω' i)) :
    G.valueWithLoops L.toFramedLink Ω = G.valueWithLoops L.toFramedLink Ω' := by
  refine valueWithLoops_eq_of_shift G L.toFramedLink g (fun hd a i m ha hg => ?_) hΩ hΩ'
  obtain ⟨θA, hθA, hpar⟩ := hclass (fun j => highestWeightModule r (a j)) hd fun j =>
    weightDegree_highestWeightModule_iff.2 (hg j).symm
  obtain ⟨R, U, u, hU, hU1, hvalue, θ, γc, z, k, hθ, hγc, hz, hk⟩ :=
    exists_split_loop_class G L hτ hd a i hθA (hpar i)
  let V := fun b : ℂ => highestWeightModule r b
  let c : Fin L.numComponents → UnrolledWeightModule r := fun j => V (a j)
  let vC : ℂ := a i + r - 1
  -- the shift is seen by a trivial phase
  have hproj : (R.withLoops U.toFramedLink (fun _ => V (a i)) hU).HasProjectiveStrand := by
    refine ⟨.inl (Fin.castAdd R.1.numLoops u), ?_⟩
    show Projective (Fin.append (fun _ : Fin U.numComponents => V (a i)) R.1.loopColour
      (Fin.castAdd _ u))
    rw [Fin.append_left]
    exact projective_highestWeightModule (ha i)
  have hphase := value_withLoops_tensor_lineModule R θ hθ U hU1 hU u (V (a i)) vC z
    (weightDegree_highestWeightModule_iff.2 rfl) γc hγc hz hproj m
  obtain ⟨f⟩ := exists_shift_iso (r := r) (ha i) m
  calc _ = (G.withLoops L.toFramedLink
        (Function.update c i (V (a i + 2 * ((r * m : ℤ) : ℂ)))) hd).value :=
        congrArg (fun c => (G.withLoops L.toFramedLink c hd).value) (funext fun j => by
          by_cases h : j = i <;> simp [h, Function.update, c, V])
    _ = (R.withLoops U.toFramedLink (fun _ => V (a i + 2 * ((r * m : ℤ) : ℂ))) hU).value :=
        hvalue _
    _ = (R.withLoops U.toFramedLink (fun _ => V (a i) ⊗ lineModule r (2 * m)) hU).value :=
        R.value_withLoops_iso _ hU _ _ (fun _ => eqToIso (congrArg V (by push_cast; ring)) ≪≫ f)
          ⟨.inl (Fin.castAdd R.1.numLoops u), by
            show Projective (Fin.append (fun _ : Fin U.numComponents => V _) R.1.loopColour
              (Fin.castAdd _ u))
            rw [Fin.append_left]
            exact projective_highestWeightModule fun n h =>
              ha i (n - 2 * (r * m)) (by push_cast at h ⊢; linear_combination h)⟩
    _ = (R.withLoops U.toFramedLink (fun _ => V (a i)) hU).value := by
        rw [hphase, show Complex.exp (2 * π * Complex.I * m * (z + U.framingNumber u * vC)) = 1
          from Complex.exp_eq_one_iff.2 ⟨2 * m * k, by
            push_cast
            linear_combination (2 * π * Complex.I * m) * hk⟩, one_mul]
    _ = _ := (hvalue _).symm.trans
        (congrArg (fun c => (G.withLoops L.toFramedLink c hd).value)
          (Function.update_eq_self i c))

/-- A loop beside a link and a graph that a triple is read from gives one in the triple. -/
lemma exists_glue_loop {X : ColouredTriple r} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (γ : C(Circle, ↥(G.withLoops L.toFramedLink c hd).inSphere.imageᶜ)) :
    ∃ γ' : C(Circle, ↥X.graph.imageᶜ), ∀ w, (γ' w : X.manifold.carrier) = ψ (γ w) := by
  have himg := image_inSphere_withLoops G L c hd
  have hoff : ∀ w, (γ w : SphereThree) ∉ L.toLink.sphereImage := fun w h =>
    (γ w).2 (himg.symm.subset (image_mono subset_union_left h))
  have hmem : ∀ w, ψ (γ w) ∉ X.graph.image := fun w h => by
    rw [← hR.carried.image_eq] at h
    obtain ⟨x, hx, e⟩ := h
    have hxL : toSphereThree x ∉ L.toLink.sphereImage := fun h' =>
      Set.disjoint_left.1 hR.disjoint (toSphereThree_injective.mem_set_image.1 h') hx
    have := hg.exterior_injective hxL (hoff w) e
    exact (γ w).2 (himg.symm.subset ⟨x, .inr hx, this⟩)
  exact ⟨⟨fun w => ⟨ψ (γ w), hmem w⟩,
    (continuous_iff_continuousAt.2 fun w =>
      ContinuousAt.comp (f := fun w => (γ w : SphereThree))
        (hg.exterior_localDiffeomorph _ (hoff w)).contMDiffAt.continuousAt
        (continuous_subtype_val.comp γ.continuous).continuousAt).subtype_mk _⟩, fun _ => rfl⟩

/-- For a triple read from a surgery, the value with Kirby colours of the degrees of its class
does not depend on their choice. -/
theorem valueWithLoops_eq_of_isKirbyColour
    {X : ColouredTriple r} (hX : X.IsCompatible) {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.manifold.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {G : SpaceRibbonGraph r}
    {g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ) (hR : X.IsReadBy L ψ G g)
    {Ω Ω' : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ}
    (hΩ : ∀ i, IsKirbyColour r (g i) (Ω i)) (hΩ' : ∀ i, IsKirbyColour r (g i) (Ω' i)) :
    G.valueWithLoops L.toFramedLink Ω = G.valueWithLoops L.toFramedLink Ω' := by
  refine valueWithLoops_eq_of_parallel_eq_zero G L hτ g (fun c hd hc => ?_) hΩ hΩ'
  obtain ⟨θ, hθ, hθω⟩ := exists_class_withLoops hX hg hR c hc hd
  refine ⟨θ, hθ, fun i => ?_⟩
  obtain ⟨δ, hδ, hzero⟩ := hR.omega_parallel_eq_zero hg i
  refine ⟨δ, hδ, fun ρ hρ γ hγ => ?_⟩
  obtain ⟨γ', hγ'⟩ := exists_glue_loop hg hR c hd γ
  rw [hθω γ γ' hγ']
  exact hzero ρ hρ γ' fun t => (hγ' _).trans (congrArg ψ (hγ t))

end SpaceRibbonGraph

end Canon

end
