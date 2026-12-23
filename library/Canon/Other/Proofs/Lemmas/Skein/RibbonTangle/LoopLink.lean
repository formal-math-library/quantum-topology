import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.NumberedDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnConnected
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Value
import Canon.Other.Proofs.Knot.Framed.Sphere

/-!
# Numbered diagrams that are drawings

The loops of an isotopy of coloured closed graphs give an isotopy of framed links that keeps the
colours. So a framed link, each component in its number, is isotopic as a graph to a drawing in
general position, and the drawn diagram is a numbered diagram of the link.

## Main definitions

* `Canon.Skein.loopLink`: the framed link of the loops of a graph in space.

## Main results

* `Canon.Skein.exists_isIsotopicVia_loopLink`
* `Canon.SpatialFramedLink.exists_isIsotopic_isDrawing_isNumberedDiagram`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open WritheForm FrameParity RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The framed link of the loops of a graph in space. -/
def loopLink (T : Tangle κ Coupon) : SpatialFramedLink :=
  toSpatial ⟨T.numLoops, T.loop, T.isFramedLinkBand⟩

/-- Framed links with the same curves and framings, numbered otherwise, are isotopic. -/
theorem isIsotopicVia_of_band_eq {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) (hc : ∀ i t, G.curve (e i) t = F.curve i t)
    (hf : ∀ i t, G.framing (e i) t = F.framing i t) : F.IsIsotopicVia G e :=
  ⟨.refl, fun _ => .id, fun i t => (hc i t).symm, fun i => by
    simpa [AmbientIsotopy.refl, CircleReparam.id, hc, hf] using (F.isFraming i).homotopic_refl⟩

/-- An isotopy of closed graphs is one of the framed links of their loops, in the colours. -/
theorem exists_isIsotopicVia_loopLink {T T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    (h : T.IsIsotopic T') :
    T.1.numEdges = T'.1.numEdges ∧ ∃ σ : Fin T.1.numLoops ≃ Fin T'.1.numLoops,
      (∀ i, T'.1.loopColour (σ i) = T.1.loopColour i) ∧
        (loopLink T.1).IsIsotopicVia (loopLink T'.1) σ := by
  induction h with
  | refl T =>
    exact ⟨rfl, Equiv.refl _, fun _ => rfl, SpatialFramedLink.isIsotopicVia_refl (loopLink T.1)⟩
  | symm T T' _ ih =>
    obtain ⟨he, σ, hσ, hiso⟩ := ih
    exact ⟨he.symm, σ.symm, fun i => by rw [← hσ, Equiv.apply_symm_apply], hiso.symm⟩
  | trans T T' T'' _ _ ih ih' =>
    obtain ⟨he, σ, hσ, hiso⟩ := ih
    obtain ⟨he', τ, hτ, hiso'⟩ := ih'
    exact ⟨he.trans he', σ.trans τ, fun i => (hτ _).trans (hσ i), hiso.trans hiso'⟩
  | rel T T' hstep =>
    obtain ⟨loop, edge, coupon, hs, -, -, hfam, h0, -, -, h1⟩ := hstep
    have hb : ∀ s, IsFramedLinkBand fun i t => loop i (s, t) := fun s => by
      obtain ⟨S, eL, -, -, -, -, -, hl, -⟩ := hfam s
      have e : (fun i t => loop i (s, t)) = fun i => S.1.loop (eL i) :=
        funext fun i => funext fun t => (hl i t).symm
      rw [e]
      refine ⟨fun i => S.1.isFramedLinkBand.smooth (eL i),
        fun i => S.1.isFramedLinkBand.periodic (eL i), fun i j u w h => ?_,
        fun i => S.1.isFramedLinkBand.independent (eL i)⟩
      obtain ⟨h₁, h₂⟩ := S.1.isFramedLinkBand.injective _ _ u w h
      exact ⟨eL.injective h₁, h₂⟩
    obtain ⟨eL, eE, -, hc, -, -, hl, -⟩ := h1
    refine ⟨Fin.equiv_iff_eq.1 ⟨eE⟩, eL, hc, ?_⟩
    have hfirst : (loopLink T.1).IsIsotopicVia
        (toSpatial ⟨T.1.numLoops, fun i t => loop i (0, t), hb 0⟩) (Equiv.refl _) :=
      isIsotopicVia_of_band_eq _ (fun i t => congrArg Bundle.TotalSpace.proj (h0 i t))
        (fun i t => congrArg (fun p : TangentBundle (𝓡 3) Space => (p.2 : Space)) (h0 i t))
    have hlast : (toSpatial ⟨T.1.numLoops, fun i t => loop i (1, t), hb 1⟩).IsIsotopicVia
        (loopLink T'.1) eL :=
      isIsotopicVia_of_band_eq _ (fun i t => congrArg Bundle.TotalSpace.proj (hl i t))
        (fun i t => congrArg (fun p : TangentBundle (𝓡 3) Space => (p.2 : Space)) (hl i t))
    exact (hfirst.trans (SpaceBracket.toSpatial_isIsotopicVia_of_family hs hb)).trans hlast

/-- The velocity of a loop is the derivative of its curve. -/
theorem velocity_inl_eq_deriv (T : Tangle κ Coupon) (i : Fin T.numLoops) (t : ℝ) :
    (T.velocity (.inl i) t : Space) = deriv ((loopLink T).curve i) t := by
  refine (speed_eq_derivWithin T (.inl i) t).trans ?_
  show derivWithin _ univ t = _
  rw [derivWithin_univ]
  rfl

variable {T : Tangle κ Coupon}

/-- A framing to the left in the plane is equivalent to the blackboard framing. -/
theorem homotopic_blackboardField (hleft : IsLeftFramed T) (i : Fin T.numLoops) :
    AreFramingsHomotopic ((loopLink T).curve i) (blackboardField ((loopLink T).curve i))
      ((loopLink T).framing i) := by
  set γ := (loopLink T).curve i
  set w := (loopLink T).framing i
  have hw : ∀ t, w t 2 = 0 ∧ 0 < deriv γ t 0 * w t 1 - deriv γ t 1 * w t 0 := fun t => by
    have h := hleft (.inl i) t trivial
    have hv : ∀ j, coord j (ribbonPointAt T (.inl i) t).direction = deriv γ t j := fun j =>
      congrArg (fun v : Space => v j) (velocity_inl_eq_deriv T i t)
    obtain ⟨h2, hpos⟩ := h
    rw [hv, hv] at hpos
    exact ⟨h2, hpos⟩
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp ((loopLink T).smooth i)).2
  have hbs : ContDiff ℝ ∞ (blackboardField γ) := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [blackboardField] <;> fun_prop
  have hdp : Function.Periodic (deriv γ) 1 := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext ((loopLink T).periodic i))
  let σ : ℝ → ℝ := Real.smoothTransition
  refine ⟨fun u t => (1 - σ u) • blackboardField γ t + σ u • w t, ?_, fun u => ⟨?_, fun t => ?_,
    fun t c hc => ?_⟩, funext fun t => ?_, funext fun t => ?_⟩
  · exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (hbs.comp contDiff_snd)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        (((loopLink T).isFraming i).smooth.comp contDiff_snd))
  · exact (hbs.const_smul _).add (((loopLink T).isFraming i).smooth.const_smul _)
  · show _ • blackboardField γ (t + 1) + _ • w (t + 1) = _
    rw [show w (t + 1) = w t from ((loopLink T).isFraming i).periodic t]
    simp [blackboardField, hdp t]
  · obtain ⟨-, hpos⟩ := hw t
    have h₀ := congrArg (fun v : Space => v 0) hc
    have h₁ := congrArg (fun v : Space => v 1) hc
    simp [blackboardField] at h₀ h₁
    have hsq : 0 < deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 := by
      by_contra hn
      have e₀ : deriv γ t 0 = 0 := by nlinarith [sq_nonneg (deriv γ t 0), sq_nonneg (deriv γ t 1)]
      have e₁ : deriv γ t 1 = 0 := by nlinarith [sq_nonneg (deriv γ t 0), sq_nonneg (deriv γ t 1)]
      simp [e₀, e₁] at hpos
    have key : (1 - σ u) * (deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2) +
        σ u * (deriv γ t 0 * w t 1 - deriv γ t 1 * w t 0) = 0 := by
      linear_combination deriv γ t 0 * h₁ - deriv γ t 1 * h₀
    have hσ0 : 0 ≤ σ u := Real.smoothTransition.nonneg u
    have hσ1 : σ u ≤ 1 := Real.smoothTransition.le_one u
    rcases hσ1.lt_or_eq with hlt | heq
    · nlinarith [mul_pos (sub_pos.2 hlt) hsq, mul_nonneg hσ0 hpos.le]
    · rw [heq] at key
      linarith
  · simp [σ, Real.smoothTransition.zero_of_nonpos]
  · simp [σ, Real.smoothTransition.one_of_one_le]

/-- A graph in generic projection has a link in general position. -/
theorem isGeneric_loopLink (hgen : IsGenericProjection T) : (loopLink T).toLink.IsGeneric := by
  have hs : ∀ i t j, speed T (.inl i) t j = deriv ((loopLink T).curve i) t j := fun i t j =>
    congrArg (fun v : Space => v j) (velocity_inl_eq_deriv T i t)
  have hd : ∀ p q : Fin T.numLoops × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 → p ≠ q →
      (loopLink T).toLink.shadow p.1 p.2 = (loopLink T).toLink.shadow q.1 q.2 →
      RibbonTangle.IsDoublePoint T (.inl p.1, p.2) (.inl q.1, q.2) := fun p q hp hq hne he =>
    ⟨hp, hq, fun e => hne (Prod.ext (Sum.inl_injective (congrArg Prod.fst e))
      (congrArg (fun x : T.Strand × ℝ => x.2) e) :), congrArg Prod.fst he, congrArg Prod.snd he⟩
  refine ⟨fun i t h => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne he => ?_⟩
  · rw [Link.deriv_shadow] at h
    have := hgen.regular (.inl i) t trivial
    rcases this with h' | h'
    exacts [h' ((hs i t 0).trans (congrArg Prod.fst h)),
      h' ((hs i t 1).trans (congrArg Prod.snd h))]
  · by_contra hcon
    push Not at hcon
    obtain ⟨hpq', hpr', hqr'⟩ := hcon
    rcases hgen.double_ne _ _ _ _ (hd p q hp hq hpq' hpq) (hd p r hp hr hpr' hpr) rfl with
      ⟨-, e⟩ | ⟨e, -⟩
    · exact hqr' (Prod.ext (Sum.inl_injective (congrArg Prod.fst e))
        (congrArg (fun x : T.Strand × ℝ => x.2) e) :)
    · exact hpr' (Prod.ext (Sum.inl_injective (congrArg Prod.fst e))
        (congrArg (fun x : T.Strand × ℝ => x.2) e) :)
  · have := hgen.transversal _ _ (hd p q hp hq hne he)
    rw [Link.deriv_shadow, Link.deriv_shadow, Link.planeCross]
    simpa only [hs] using this

/-- The loops of a graph without arcs run along its ribbons in their colours. -/
theorem runsOnRibbons_loopLink (h0 : T.numEdges = 0) :
    RunsOnRibbons (loopLink T).toLink T.loopColour (RibbonPicture.ofGraph T) where
  image := by
    ext z
    constructor
    · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
      rcases e with i | i
      · exact mem_iUnion.2 ⟨i, t, rfl⟩
      · exact (Fin.cast h0 i).elim0
    · intro hz
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      exact ⟨_, ⟨.inl i, t, trivial, 1, one_pos, rfl⟩, rfl⟩
  point i t := by
    refine ⟨_, ⟨.inl i, t, trivial, 1, one_pos, rfl⟩, rfl, rfl, 1, one_pos, ?_⟩
    show EuclideanSpace.proj 1 ((1 : ℝ) • (T.velocity (.inl i) t : Space)) = _
    rw [one_smul, one_mul]
    exact congrArg (fun v : Space => v 1) (velocity_inl_eq_deriv T i t)

end Canon.Skein

namespace Canon.SpatialFramedLink

open Skein

/-- **A framed link is isotopic as a graph to a drawing whose diagram is numbered by it.** -/
theorem exists_isIsotopic_isDrawing_isNumberedDiagram (F : SpatialFramedLink) :
    ∃ (T : ClosedEmbeddedRibbonGraph (Fin F.numComponents)
        (SlicedTangle.NoCoupon (Fin F.numComponents)) (𝓡 3) RibbonTangle.Space)
      (d : SlicedTangle (Fin F.numComponents) (SlicedTangle.NoCoupon (Fin F.numComponents)) [] []),
      (F.toFramedLink.toRibbonGraph _root_.id).IsIsotopic T ∧
        IsDrawing (RibbonPicture.ofGraph T.1) d ∧ d.IsNumberedDiagram := by
  obtain ⟨T, d, hiso, hd, -, -, hleft, hgen⟩ :=
    RibbonTangle.exists_isIsotopic_isDrawing_isGenericProjection
      (F.toFramedLink.toRibbonGraph (Coupon := SlicedTangle.NoCoupon (Fin F.numComponents))
        _root_.id)
  refine ⟨T, d, hiso, hd, ?_⟩
  obtain ⟨h0, σ, hσ, hvia⟩ := exists_isIsotopicVia_loopLink hiso
  have hcol : ∀ j, T.1.loopColour j = σ.symm j := fun j => by
    conv_lhs => rw [← σ.apply_symm_apply j, hσ]
    rfl
  have hE : T.1.numEdges = 0 := h0.symm
  have hL := isGeneric_loopLink hgen
  have hrun : RunsOnRibbons (loopLink T.1).toLink σ.symm (RibbonPicture.ofGraph T.1) := by
    have h := runsOnRibbons_loopLink hE
    rwa [show T.1.loopColour = ⇑σ.symm from funext hcol] at h
  have hfirst : ((loopLink T.1).toLink.blackboard hL.immersed).IsIsotopicVia (loopLink T.1)
      (Equiv.refl _) :=
    ⟨.refl, fun _ => .id, fun _ _ => rfl, fun i => by
      simp only [AmbientIsotopy.refl, CircleReparam.id, Link.blackboard, fderiv_fun_id,
        ContinuousLinearMap.coe_id', id_eq]
      exact homotopic_blackboardField hleft i⟩
  have hlast : (loopLink (F.toFramedLink.toRibbonGraph
      (Coupon := SlicedTangle.NoCoupon (Fin F.numComponents)) _root_.id).1).IsIsotopicVia F
      (Equiv.refl _) := isIsotopicVia_of_band_eq _ (fun _ _ => rfl) fun _ _ => rfl
  refine hrun.isNumberedDiagram (e := σ.symm) hL hd (fun i => ?_)
    ((hfirst.trans hvia.symm).trans hlast)
  refine RibbonLevel.isConnected_coloured_of_isDrawing hd i ?_
  have hset : {p | ∃ e, T.1.strandColour e = i ∧ p ∈ T.1.curve e '' T.1.domain e} =
      T.1.curve (.inl (σ i)) '' univ := by
    ext p
    refine ⟨?_, fun hp => ⟨.inl (σ i), (hcol _).trans (σ.symm_apply_apply i), hp⟩⟩
    rintro ⟨e | e, he, hp⟩
    · obtain rfl : e = σ i := σ.symm_apply_eq.1 ((hcol e).symm.trans he)
      exact hp
    · exact (Fin.cast hE e).elim0
  rw [hset]
  exact isConnected_univ.image _ ((loopLink T.1).smooth (σ i)).continuous.continuousOn

end Canon.SpatialFramedLink
