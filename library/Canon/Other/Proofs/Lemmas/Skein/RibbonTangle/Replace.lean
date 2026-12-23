import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tangles with replaced strands

In space a strand is a curve with a field of vectors. A tangle whose strands are replaced by
other such pairs, with the same ends, is a tangle as soon as these are independent, disjoint and
off the coupons, and a segment of such replacements is a motion.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- The framing vector of a strand, as a vector of space. -/
def framing (G : Tangle κ Coupon) (e : G.Strand) (t : ℝ) : Space := (G.band e t).2

/-- The velocity of a strand is the derivative of its core within its parameters. -/
lemma speed_eq_derivWithin (G : Tangle κ Coupon) (e : G.Strand) (t : ℝ) :
    speed G e t = derivWithin (G.curve e) (G.domain e) t := by
  show (mfderivWithin 𝓘(ℝ) (𝓡 3) (G.curve e) (G.domain e) t (1 : ℝ) : Space) = _
  rw [mfderivWithin_eq_fderivWithin]
  rfl

/-- Two parameters stand for the same point of the strands. -/
def SameParam (G : Tangle κ Coupon) (a b : G.Strand × ℝ) : Prop :=
  a.1 = b.1 ∧ (a.2 = b.2 ∨ ∃ i, a.1 = Sum.inl i ∧ ∃ k : ℤ, b.2 = a.2 + k)

/-- The parameters of a strand form a set with unique derivatives. -/
lemma uniqueDiffOn_domain (G : Tangle κ Coupon) (e : G.Strand) :
    UniqueDiffOn ℝ (G.domain e) := by
  rcases e with i | i
  · exact uniqueDiffOn_univ
  · exact uniqueDiffOn_Icc zero_lt_one

/-- The cores of the strands are smooth. -/
lemma contDiffOn_curve (G : Tangle κ Coupon) (e : G.Strand) :
    ContDiffOn ℝ ∞ (G.curve e) (G.domain e) := by
  have hp : ContMDiff (𝓡 3).tangent (𝓡 3) ∞ fun b : TangentBundle (𝓡 3) Space => b.proj :=
    Bundle.contMDiff_proj (TangentSpace (𝓡 3) : Space → Type _)
  rcases e with i | i
  · exact contMDiffOn_iff_contDiffOn.1 (hp.comp (G.isFramedLinkBand.smooth i)).contMDiffOn
  · exact contMDiffOn_iff_contDiffOn.1 (hp.comp_contMDiffOn (G.smooth_edge i))

/-- The framings of the strands are smooth. -/
lemma contDiffOn_framing (G : Tangle κ Coupon) (e : G.Strand) :
    ContDiffOn ℝ ∞ (framing G e) (G.domain e) := by
  have hq : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Space) ∞
      fun b : TangentBundle (𝓡 3) Space => b.2 :=
    contMDiff_snd_tangentBundle_modelSpace Space (𝓡 3)
  rcases e with i | i
  · exact contMDiffOn_iff_contDiffOn.1 (hq.comp (G.isFramedLinkBand.smooth i)).contMDiffOn
  · exact contMDiffOn_iff_contDiffOn.1 (hq.comp_contMDiffOn (G.smooth_edge i))

/-- The velocities of the strands are continuous. -/
lemma continuousOn_speed (G : Tangle κ Coupon) (e : G.Strand) :
    ContinuousOn (speed G e) (G.domain e) :=
  ((contDiffOn_curve G e).continuousOn_derivWithin (uniqueDiffOn_domain G e)
    (by exact_mod_cast le_top)).congr fun t _ => speed_eq_derivWithin G e t

/-- A loop is periodic. -/
lemma periodic_curve (G : Tangle κ Coupon) (i : Fin G.numLoops) :
    Periodic (G.curve (Sum.inl i)) 1 := fun t =>
  congrArg Bundle.TotalSpace.proj (G.isFramedLinkBand.periodic i t)

/-- The framing of a loop is periodic. -/
lemma periodic_framing (G : Tangle κ Coupon) (i : Fin G.numLoops) :
    Periodic (framing G (Sum.inl i)) 1 := fun t =>
  congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space))
    (G.isFramedLinkBand.periodic i t)

/-- The velocity of a loop is periodic. -/
lemma periodic_speed (G : Tangle κ Coupon) (i : Fin G.numLoops) :
    Periodic (speed G (Sum.inl i)) 1 := fun t => by
  rw [speed_eq_derivWithin, speed_eq_derivWithin]
  show derivWithin (G.curve (Sum.inl i)) univ (t + 1) = derivWithin (G.curve (Sum.inl i)) univ t
  rw [derivWithin_univ, ← deriv_comp_add_const, funext (periodic_curve G i)]

/-- The velocity and the framing of a strand are independent. -/
lemma independent (G : Tangle κ Coupon) (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e) :
    LinearIndependent ℝ ![speed G e t, framing G e t] := by
  rcases e with i | i
  · have h : (curveVelocity (𝓡 3) (fun u => (G.loop i u).proj) t : Space) =
        speed G (Sum.inl i) t := by
      show _ = (mfderivWithin 𝓘(ℝ) (𝓡 3) (G.curve (Sum.inl i)) univ t (1 : ℝ) : Space)
      rw [mfderivWithin_univ]
      rfl
    exact h ▸ G.isFramedLinkBand.independent i t
  · exact G.independent_edge i t ht

/-- The core meets no coupon inside the parameters of a strand. -/
lemma curve_notMem_coupon (G : Tangle κ Coupon) (e : G.Strand) {t : ℝ}
    (ht : t ∈ interior (G.domain e)) (c : Fin G.numCoupons) :
    G.curve e t ∉ G.coupon c '' Icc (0 : ℝ × ℝ) 1 := by
  rcases e with i | i
  · exact G.loop_notMem_coupon i t c
  · exact G.edge_notMem_coupon i t (by simpa [EmbeddedRibbonGraph.domain] using ht) c

/-- The strands are embedded and disjoint. -/
lemma sameParam_of_curve_eq (G : Tangle κ Coupon) {a b : G.Strand × ℝ}
    (ha : a.2 ∈ G.domain a.1) (hb : b.2 ∈ G.domain b.1)
    (h : G.curve a.1 a.2 = G.curve b.1 b.2) : SameParam G a b := by
  rcases a with ⟨i | i, s⟩ <;> rcases b with ⟨j | j, t⟩
  · obtain ⟨rfl, hk⟩ := G.isFramedLinkBand.injective i j s t h
    exact ⟨rfl, Or.inr ⟨i, rfl, hk⟩⟩
  · exact absurd h (G.loop_ne_edge i j s t hb)
  · exact absurd h.symm (G.loop_ne_edge j i t s ha)
  · have := @G.injOn_edge (i, s) ha (j, t) hb h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, Or.inl rfl⟩

/-- Curves and fields fit to replace the strands of a tangle, with the same ends. -/
structure IsReplacement (G : Tangle κ Coupon) (p f : G.Strand → ℝ → Space) : Prop where
  smooth : ∀ e, ContDiffOn ℝ ∞ (p e) (G.domain e)
  smooth_field : ∀ e, ContDiffOn ℝ ∞ (f e) (G.domain e)
  periodic : ∀ i, Periodic (p (Sum.inl i)) 1
  periodic_field : ∀ i, Periodic (f (Sum.inl i)) 1
  independent : ∀ e, ∀ t ∈ G.domain e,
    LinearIndependent ℝ ![derivWithin (p e) (G.domain e) t, f e t]
  injective : ∀ a b : G.Strand × ℝ, a.2 ∈ G.domain a.1 → b.2 ∈ G.domain b.1 →
    p a.1 a.2 = p b.1 b.2 → SameParam G a b
  avoids : ∀ e, ∀ t ∈ interior (G.domain e), ∀ c, p e t ∉ G.coupon c '' Icc (0 : ℝ × ℝ) 1
  end_eq : ∀ i (b : Fin 2),
    p (Sum.inr i) ((b : ℕ) : ℝ) = G.curve (Sum.inr i) ((b : ℕ) : ℝ)
  attached : ∀ i (b : Fin 2), ¬IsFreeEnd G i b →
    derivWithin (p (Sum.inr i)) (Icc 0 1) ((b : ℕ) : ℝ) = speed G (Sum.inr i) ((b : ℕ) : ℝ) ∧
      f (Sum.inr i) ((b : ℕ) : ℝ) = framing G (Sum.inr i) ((b : ℕ) : ℝ)

/-- A point of space with a vector at it, as an element of the tangent bundle. -/
def bundlePoint (x v : Space) : TangentBundle (𝓡 3) Space := ⟨x, v⟩

/-- A curve with a field is smooth into the tangent bundle. -/
lemma contMDiffOn_bundlePoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set F}
    {p f : F → Space} (hp : ContDiffOn ℝ ∞ p s) (hf : ContDiffOn ℝ ∞ f s) :
    ContMDiffOn 𝓘(ℝ, F) (𝓡 3).tangent ∞ (fun x => bundlePoint (p x) (f x)) s :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp_contMDiffOn
    (contMDiffOn_iff_contDiffOn.2 (hp.prodMk hf) :
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, Space × Space) ∞ (fun x => (p x, f x)) s)

variable (G) in
/-- The tangle with the strands replaced. -/
def replace (p f : G.Strand → ℝ → Space) (h : IsReplacement G p f) : Tangle κ Coupon where
  numLoops := G.numLoops
  numEdges := G.numEdges
  numCoupons := G.numCoupons
  numEnds := G.numEnds
  loop i t := bundlePoint (p (Sum.inl i) t) (f (Sum.inl i) t)
  edge i t := bundlePoint (p (Sum.inr i) t) (f (Sum.inr i) t)
  coupon := G.coupon
  loopColour := G.loopColour
  edgeColour := G.edgeColour
  label := G.label
  endpoint := G.endpoint
  isFramedLinkBand :=
    { smooth := fun i => contMDiffOn_univ.1
        (contMDiffOn_bundlePoint (h.smooth (Sum.inl i)) (h.smooth_field (Sum.inl i)))
      periodic := fun i t => congrArg₂ bundlePoint (h.periodic i t) (h.periodic_field i t)
      injective := fun i j s t he => by
        obtain ⟨hij, hk⟩ := h.injective (Sum.inl i, s) (Sum.inl j, t) trivial trivial he
        refine ⟨Sum.inl.inj hij, ?_⟩
        rcases hk with rfl | ⟨_, _, hk⟩
        exacts [⟨0, by simp⟩, hk]
      independent := fun i t => by
        have := h.independent (Sum.inl i) t trivial
        simp only [EmbeddedRibbonGraph.domain, Sum.elim_inl, derivWithin_univ] at this
        show LinearIndependent ℝ (M := Space)
          ![(mfderiv 𝓘(ℝ) (𝓡 3) (p (Sum.inl i)) t (1 : ℝ) : Space), f (Sum.inl i) t]
        rw [mfderiv_eq_fderiv]
        exact this }
  smooth_edge i := contMDiffOn_bundlePoint (h.smooth (Sum.inr i)) (h.smooth_field (Sum.inr i))
  independent_edge i t ht := by
    show LinearIndependent ℝ (M := Space)
      ![(mfderivWithin 𝓘(ℝ) (𝓡 3) (p (Sum.inr i)) (Icc 0 1) t (1 : ℝ) : Space),
        f (Sum.inr i) t]
    rw [mfderivWithin_eq_fderivWithin]
    exact h.independent (Sum.inr i) t ht
  smooth_coupon := G.smooth_coupon
  immersed_coupon := G.immersed_coupon
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht he
    obtain ⟨hij, hk⟩ := h.injective (Sum.inr i, s) (Sum.inr j, t) hs ht he
    obtain rfl : i = j := Sum.inr.inj hij
    rcases hk with hst | ⟨k, hk, -⟩
    · exact Prod.ext rfl hst
    · exact absurd hk Sum.inr_ne_inl
  injOn_coupon := G.injOn_coupon
  loop_ne_edge i j s t ht he := by
    obtain ⟨hij, -⟩ := h.injective (Sum.inl i, s) (Sum.inr j, t) trivial ht he
    exact Sum.inl_ne_inr hij
  loop_notMem_coupon i s c := h.avoids (Sum.inl i) s (by simp [EmbeddedRibbonGraph.domain]) c
  edge_notMem_coupon i t ht c :=
    h.avoids (Sum.inr i) t (by simpa [EmbeddedRibbonGraph.domain] using ht) c
  end_notMem_coupon i b e he c := by
    show p (Sum.inr i) _ ∉ _
    rw [h.end_eq]
    exact G.end_notMem_coupon i b e he c
  attached i b c q hq := by
    have hb : ¬IsFreeEnd G i b := fun ⟨k, hk⟩ => by rw [hq] at hk; exact Sum.inl_ne_inr hk
    obtain ⟨hd, hf⟩ := h.attached i b hb
    obtain ⟨hcol, hdir, hpt, a, e, ha, hae, hv, hn⟩ := G.attached i b c q hq
    refine ⟨hcol, hdir, (h.end_eq i b).trans hpt, a, e, ha, hae, ?_, hf.trans hn⟩
    show (mfderivWithin 𝓘(ℝ) (𝓡 3) (p (Sum.inr i)) (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ) : Space) = _
    rw [mfderivWithin_eq_fderivWithin]
    exact hd.trans hv

/-- The curves on the segment from the cores of the strands to given ones. -/
def blendCurve (G : Tangle κ Coupon) (p : G.Strand → ℝ → Space) (σ : ℝ) (e : G.Strand) (t : ℝ) :
    Space :=
  G.curve e t + σ • (p e t - G.curve e t)

/-- The fields on the segment from the framings of the strands to given ones. -/
def blendField (G : Tangle κ Coupon) (f : G.Strand → ℝ → Space) (σ : ℝ) (e : G.Strand) (t : ℝ) :
    Space :=
  framing G e t + σ • (f e t - framing G e t)

/-- The segment begins at the cores. -/
lemma blendCurve_zero (G : Tangle κ Coupon) (p : G.Strand → ℝ → Space) (e : G.Strand) (t : ℝ) :
    blendCurve G p 0 e t = G.curve e t := by
  rw [blendCurve, zero_smul, add_zero]

/-- The segment begins at the framings. -/
lemma blendField_zero (G : Tangle κ Coupon) (f : G.Strand → ℝ → Space) (e : G.Strand) (t : ℝ) :
    blendField G f 0 e t = framing G e t := by
  rw [blendField, zero_smul, add_zero]

/-- The end of the segment is the given curve. -/
@[simp] lemma blendCurve_one (G : Tangle κ Coupon) (p : G.Strand → ℝ → Space) :
    blendCurve G p 1 = p := by
  funext e t; simp [blendCurve]

/-- The end of the segment is the given field. -/
@[simp] lemma blendField_one (G : Tangle κ Coupon) (f : G.Strand → ℝ → Space) :
    blendField G f 1 = f := by
  funext e t; simp [blendField]

/-- A segment of replacements inside the cube that is constant near the free ends is a motion. -/
def motionOfBlend {p f : G.Strand → ℝ → Space} (h : IsReplacement G p f)
    (hblend : ∀ σ ∈ Icc (0 : ℝ) 1, IsReplacement G (blendCurve G p σ) (blendField G f σ))
    (hcoupon : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c q ∈ modelBox)
    (hmem : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ e, ∀ t ∈ interior (G.domain e), blendCurve G p σ e t ∈ modelBox)
    (hfree : ∃ η > 0, ∀ i (b : Fin 2), IsFreeEnd G i b → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| < η →
        p (Sum.inr i) t = G.curve (Sum.inr i) t ∧ f (Sum.inr i) t = framing G (Sum.inr i) t) :
    Motion G (replace G p f h) :=
  have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hs : ∀ (e : G.Strand) {a b : ℝ → Space}, ContDiffOn ℝ ∞ a (G.domain e) →
      ContDiffOn ℝ ∞ b (G.domain e) →
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => a q.2 + Real.smoothTransition q.1 • (b q.2 - a q.2))
        (univ ×ˢ G.domain e) := fun e _ _ ha hb =>
    (ha.comp contDiffOn_snd fun _ hq => hq.2).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.smul
        ((hb.comp contDiffOn_snd fun _ hq => hq.2).sub (ha.comp contDiffOn_snd fun _ hq => hq.2)))
  { loop := fun i q => bundlePoint (blendCurve G p (Real.smoothTransition q.1) (Sum.inl i) q.2)
      (blendField G f (Real.smoothTransition q.1) (Sum.inl i) q.2)
    edge := fun i q => bundlePoint (blendCurve G p (Real.smoothTransition q.1) (Sum.inr i) q.2)
      (blendField G f (Real.smoothTransition q.1) (Sum.inr i) q.2)
    coupon := fun c q => G.coupon c q.2
    smooth_loop := fun i => contMDiffOn_univ.1 <| by
      rw [← univ_prod_univ]
      exact contMDiffOn_bundlePoint (hs (Sum.inl i) (contDiffOn_curve G _) (h.smooth _))
        (hs (Sum.inl i) (contDiffOn_framing G _) (h.smooth_field _))
    smooth_edge := fun i => contMDiffOn_bundlePoint
      (hs (Sum.inr i) (contDiffOn_curve G _) (h.smooth _))
      (hs (Sum.inr i) (contDiffOn_framing G _) (h.smooth_field _))
    smooth_coupon := fun c => (G.smooth_coupon c).comp contDiff_snd.contMDiff
    exists_tangle := fun s => ⟨replace G _ _ (hblend _ (hσ s)), rfl, Equiv.refl _, Equiv.refl _,
      Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩
    loop_zero := fun i t => by
      show bundlePoint (blendCurve G p (Real.smoothTransition 0) _ t)
        (blendField G f (Real.smoothTransition 0) _ t) = _
      rw [Real.smoothTransition.zero]
      exact congrArg₂ bundlePoint (blendCurve_zero G p _ t) (blendField_zero G f _ t)
    edge_zero := fun i t _ => by
      show bundlePoint (blendCurve G p (Real.smoothTransition 0) _ t)
        (blendField G f (Real.smoothTransition 0) _ t) = _
      rw [Real.smoothTransition.zero]
      exact congrArg₂ bundlePoint (blendCurve_zero G p _ t) (blendField_zero G f _ t)
    coupon_zero := fun _ _ _ => rfl
    numEnds_eq := rfl
    hasPieces_one := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun i t => by
        show bundlePoint _ _ = bundlePoint (blendCurve G p (Real.smoothTransition 1) _ t)
          (blendField G f (Real.smoothTransition 1) _ t)
        rw [Real.smoothTransition.one, blendCurve_one, blendField_one]
        rfl,
      fun i t _ => by
        show bundlePoint _ _ = bundlePoint (blendCurve G p (Real.smoothTransition 1) _ t)
          (blendField G f (Real.smoothTransition 1) _ t)
        rw [Real.smoothTransition.one, blendCurve_one, blendField_one]
        rfl,
      fun _ _ _ => rfl⟩
    loop_mem := fun i s t => hmem _ (hσ s) (Sum.inl i) t (by simp [EmbeddedRibbonGraph.domain])
    edge_mem := fun i s t ht =>
      hmem _ (hσ s) (Sum.inr i) t (by simpa [EmbeddedRibbonGraph.domain] using ht)
    coupon_mem := fun c _ q hq => hcoupon c q hq
    fixed_ends := by
      obtain ⟨η, hη, hfix⟩ := hfree
      refine ⟨η, hη, fun i b hb s t ht htb => ?_⟩
      obtain ⟨h1, h2⟩ := hfix i b hb t ht htb
      exact congrArg₂ bundlePoint (by rw [blendCurve, h1, sub_self, smul_zero, add_zero]; rfl)
        (by rw [blendField, h2, sub_self, smul_zero, add_zero]; rfl) }

end Canon.Skein.RibbonTangle
