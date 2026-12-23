import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.ColouredStep
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Value
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Vertically framed links

A link with immersed shadow and a vertical vector along it is a framed link whose bracket is that
of the code of the shadow. Moving the points vertically without changing the order of heights at
the double points is an isotopy of such links.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

lemma vertical_eq : vertical = !₂[(0 : ℝ), 0, 1] := by
  ext i; fin_cases i <;> simp [vertical]

variable (L : Link)

/-- The band of a link with the vertical vector of length `c`. -/
def verticalBand (c : ℝ) (i : Fin L.numComponents) (t : ℝ) : TangentBundle (𝓡 3) E3 :=
  ⟨L.curve i t, c • vertical⟩

variable {L}

/-- A smooth curve with a constant vector is smooth in the tangent bundle. -/
lemma contMDiff_mk_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → E3}
    (hg : ContDiff ℝ ∞ g) (v : E3) :
    ContMDiff 𝓘(ℝ, F) (𝓡 3).tangent ∞ fun x => (⟨g x, v⟩ : TangentBundle (𝓡 3) E3) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
    (hg.prodMk (contDiff_const (c := v))).contMDiff

/-- The vertical band of a link with immersed shadow is the band of a framed link. -/
lemma isFramedLinkBand_vertical (h : ∀ i t, deriv (L.shadow i) t ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    IsFramedLinkBand (verticalBand L c) where
  smooth i := contMDiff_mk_const (L.smooth i) (c • vertical)
  periodic i t := TotalSpace.ext (L.periodic i t) HEq.rfl
  injective i j s t e := L.eq_imp i j s t e
  independent i t := by
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    replace e : a • deriv (L.curve i) t + b • (c • vertical : E3) = 0 :=
      (congrArg (fun w : E3 => a • w + b • (c • vertical))
        (curveVelocity_eq_deriv (L.curve i) t)).symm.trans e
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp [vertical] at e0 e1 e2
    have ha : a = 0 := by
      by_contra ha
      apply h i t
      rw [L.deriv_shadow]
      exact Prod.ext (e0.resolve_left ha) (e1.resolve_left ha)
    exact ⟨ha, by simpa [ha, hc] using e2⟩

/-- A link with immersed shadow, framed by the vertical vector of length `c`. -/
def verticalLink (L : Link) (h : ∀ i t, deriv (L.shadow i) t ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    FramedLink (𝓡 3) E3 :=
  ⟨L.numComponents, verticalBand L c, isFramedLinkBand_vertical h hc⟩

variable {h : ∀ i t, deriv (L.shadow i) t ≠ 0} {c : ℝ} {hc : c ≠ 0}

lemma image_verticalLink : (verticalLink L h hc).image = ⋃ i, range (L.curve i) := by
  ext x
  simp [FramedLink.mem_image, verticalLink, verticalBand]

lemma support_verticalLink :
    (verticalLink L h hc).support =
      (fun x => (⟨x, c • vertical⟩ : TangentBundle (𝓡 3) E3)) '' (⋃ i, range (L.curve i)) := by
  rw [FramedLink.support, image_iUnion]
  exact iUnion_congr fun i =>
    range_comp (fun x => (⟨x, c • vertical⟩ : TangentBundle (𝓡 3) E3)) (L.curve i)

/-- The blackboard framed link is isotopic to the vertical link, component by component. -/
theorem isIsotopicVia_verticalLink :
    (L.blackboard h).IsIsotopicVia (toSpatial (verticalLink L h hc)) (Equiv.refl _) := by
  let γ := fun i => L.curve i
  have hi : ∀ i, IsShadowImmersed (γ i) := Link.isShadowImmersed h
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine SpatialFramedLink.isIsotopicVia_of_family (F := L.blackboard h)
    (G := toSpatial (verticalLink L h hc)) (Equiv.refl _)
    (H := fun i _ => γ i)
    (W := fun i u => normalField (γ i) (fun _ => 1 - σ u) fun _ => σ u * c)
    (fun i => (L.smooth i).comp contDiff_snd)
    (fun i => (hi i).contDiff_normalField (b := fun p => 1 - σ p.1) (c := fun p => σ p.1 * c)
      (contDiff_const.sub hσ) (hσ.mul contDiff_const))
    (fun i _ => L.periodic i) (fun i _ => L.deriv_ne_zero i) (fun _ => L.eq_imp)
    (fun i u => (hi i).isFraming_normalField contDiff_const contDiff_const
      (fun _ => rfl) (fun _ => rfl) fun _ => ?_)
    (fun _ => rfl) (fun i => funext fun t => ?_) (fun _ => rfl) (fun i => funext fun t => ?_)
  · rcases eq_or_ne (σ u) 1 with e | e
    · exact .inr (by simp [e, hc])
    · exact .inl (sub_ne_zero.2 e.symm)
  · show normalField (γ i) _ _ t = blackboardField (L.curve i) t
    simp [normalField, σ, γ]
  · show normalField (γ i) _ _ t = c • vertical
    simp [normalField, σ, γ, vertical_eq]

/-- The code of the shadow represents the vertical link. -/
theorem representsFramed_verticalLink {D : LinkDiagram} (hD : D.IsProjectionOf L) :
    D.RepresentsFramed (toSpatial (verticalLink L h hc)) :=
  ⟨L, hD, _, isIsotopicVia_verticalLink⟩

/-- The bracket of a vertical link is that of the code of its shadow. -/
theorem linkValue_verticalLink {R : Type*} [CommRing R] (A : Rˣ) {D : LinkDiagram}
    {U : UnorientedDiagram} (hD : D.IsProjectionOf L) (hU : D.toUnorientedDiagram.IsIso U) :
    linkValue A (verticalLink L h hc) = evalAt A U.kauffmanBracket := by
  have hU' : U.RepresentsFramed (toSpatial (verticalLink L h hc)) :=
    .of_linkDiagram (representsFramed_verticalLink hD) hU
  rw [linkValue_eq A hU', diagramValue_eq A hU'.isPlanar]

/-- Heights that keep the order at the double points are reached by a coloured step of vertical
links. -/
theorem exists_verticalLink_height (hg : L.IsGeneric) {f : Fin L.numComponents → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : ∀ i, Periodic (f i) 1)
    (hord : ∀ p q : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      L.shadow p.1 p.2 = L.shadow q.1 q.2 → L.curve p.1 p.2 2 < L.curve q.1 q.2 2 →
        f p.1 p.2 < f q.1 q.2) {κ : Type*} (k₀ : κ) (g : Fin L.numComponents → κ) :
    ∃ (L' : Link) (h' : ∀ i t, deriv (L'.shadow i) t ≠ 0)
      (e : Fin L.numComponents ≃ Fin L'.numComponents),
      (verticalLink L h hc).IsColouredStep k₀ g (verticalLink L' h' hc) (g ∘ e.symm) ∧
      ∀ i t, L'.curve (e i) t = modelPoint (L.curve i t 0) (L.curve i t 1) (f i t) := by
  let σ := Real.smoothTransition
  let F : ℝ → Fin L.numComponents → ℝ → ℝ := fun u i t =>
    (1 - σ u) * L.curve i t 2 + σ u * f i t
  have hsep : ∀ u, L.SeparatesDoublePoints (F u) := by
    intro u p q hpI hqI hs he
    by_contra hne
    have hz : L.curve p.1 p.2 2 ≠ L.curve q.1 q.2 2 := fun h0 => hne <| by
      refine L.eq_of_sameParam_of_mem hpI hqI (L.eq_imp _ _ _ _ ?_)
      simp only [Link.shadow, Prod.mk.injEq] at hs
      ext j; fin_cases j; exacts [hs.1, hs.2, h0]
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    simp only [F, σ] at he
    rcases hz.lt_or_gt with hlt | hlt
    · have := hord p q hpI hqI hs hlt
      rcases h0.eq_or_lt with e | e
      · rw [← e] at he; linarith
      · nlinarith [mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 h1)]
    · have := hord q p hqI hpI hs.symm hlt
      rcases h0.eq_or_lt with e | e
      · rw [← e] at he; linarith
      · nlinarith [mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 h1)]
  have hFs : ∀ u i, ContDiff ℝ ∞ (F u i) := fun u i =>
    (contDiff_const.mul (contDiff_euclidean.1 (L.smooth i) 2)).add (contDiff_const.mul (hf i))
  have hFp : ∀ u i, Periodic (F u i) 1 := fun u i t => by simp [F, L.periodic i t, hp i t]
  let M : ℝ → Link := fun u => L.withHeight hg (F u) (hFs u) (hFp u) (hsep u)
  have hM : ∀ u i t, deriv ((M u).shadow i) t ≠ 0 := fun u i t => by
    rw [show (M u).shadow = L.shadow from Link.shadow_withHeight]
    exact hg.immersed i t
  refine ⟨M 1, hM 1, Equiv.refl _, ?_, fun i t => ?_⟩
  · refine FramedLink.isColouredStep_of_family (Equiv.refl _)
      (Φ := fun i p => ⟨!₂[L.curve i p.2 0, L.curve i p.2 1, F p.1 i p.2], c • vertical⟩)
      ⟨fun i => contMDiff_mk_const ?_ _, fun u => isFramedLinkBand_vertical (hM u) hc⟩
      (fun i t => ?_) (fun i t => rfl) fun _ => rfl
    · refine contDiff_euclidean.2 fun j => ?_
      have hx := fun j => (contDiff_euclidean.1 (L.smooth i) j).comp
        (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
      have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      fin_cases j <;> simp [F]
      · exact hx 0
      · exact hx 1
      · exact ((contDiff_const.sub hu).mul (hx 2)).add (hu.mul ((hf i).comp contDiff_snd))
    · refine TotalSpace.ext ?_ HEq.rfl
      show !₂[L.curve i t 0, L.curve i t 1, F 0 i t] = L.curve i t
      ext j
      fin_cases j <;> simp [F, σ]
  · show !₂[L.curve i t 0, L.curve i t 1, F 1 i t] = _
    simp [modelPoint, F, σ]

end Canon.Skein.SpaceBracket
