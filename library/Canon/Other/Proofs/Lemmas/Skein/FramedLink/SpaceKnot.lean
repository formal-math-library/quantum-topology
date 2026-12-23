import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic.LinearCombination

/-!
# Framed knots in space given by a curve and a vector field

A closed curve in space with a vector field nowhere tangent to it is a framed knot. Smooth
families of these give isotopies, also beside a link that the curves avoid.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The framed point at `p` with the vector `w`. -/
def spaceFramedPoint (p w : EuclideanSpace ℝ (Fin 3)) :
    TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨p, w⟩

/-- A point and a vector varying smoothly give a smoothly varying framed point. -/
lemma contMDiff_spaceFramedPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p w : F → EuclideanSpace ℝ (Fin 3)} (hp : ContDiff ℝ ∞ p) (hw : ContDiff ℝ ∞ w) :
    ContMDiff 𝓘(ℝ, F) (𝓡 3).tangent ∞ fun t => spaceFramedPoint (p t) (w t) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
    (contMDiff_iff_contDiff.2 (hp.prodMk hw) :
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞
        fun t => (p t, w t))

/-- Two vectors in space with a nonzero minor are independent. -/
lemma linearIndependent_pair_of_minor {v w : EuclideanSpace ℝ (Fin 3)} (i j : Fin 3)
    (h : v i * w j - v j * w i ≠ 0) : LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hab
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x j) hab
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi hj
  exact ⟨(mul_eq_zero.1 (show a * (v i * w j - v j * w i) = 0 by
      linear_combination w j * hi - w i * hj)).resolve_right h,
    (mul_eq_zero.1 (show b * (v i * w j - v j * w i) = 0 by
      linear_combination v i * hj - v j * hi)).resolve_right h⟩

/-- A smooth closed curve in space, injective modulo the period, with a smooth periodic vector
field nowhere tangent to it. -/
structure IsSpaceKnot (p w : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ p
  smooth_framing : ContDiff ℝ ∞ w
  periodic : ∀ t, p (t + 1) = p t ∧ w (t + 1) = w t
  injective : ∀ s t, p s = p t → ∃ k : ℤ, t = s + k
  independent : ∀ t, LinearIndependent ℝ ![deriv p t, w t]

variable {p w : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The curve with the vector field is a framed link band. -/
lemma IsSpaceKnot.isFramedLinkBand (h : IsSpaceKnot p w) :
    IsFramedLinkBand fun (_ : Fin 1) t => spaceFramedPoint (p t) (w t) where
  smooth _ := contMDiff_spaceFramedPoint h.smooth h.smooth_framing
  periodic _ t := by
    show spaceFramedPoint (p (t + 1)) (w (t + 1)) = _
    rw [(h.periodic t).1, (h.periodic t).2]
  injective i j s t e := ⟨Subsingleton.elim i j, h.injective s t e⟩
  independent _ t := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) p t, w t]
    rw [curveVelocity_eq_deriv p t]
    exact h.independent t

/-- The framed knot of a curve with a vector field. -/
def spaceKnot (h : IsSpaceKnot p w) : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨1, fun _ t => spaceFramedPoint (p t) (w t), h.isFramedLinkBand⟩

/-- The framed points of the knot. -/
lemma support_spaceKnot (h : IsSpaceKnot p w) :
    (spaceKnot h).support = range fun t => spaceFramedPoint (p t) (w t) := by
  ext x
  simp only [FramedLink.support, spaceKnot, mem_iUnion, exists_const]

/-- The points of the knot. -/
lemma image_spaceKnot (h : IsSpaceKnot p w) : (spaceKnot h).image = range p := by
  rw [FramedLink.image, support_spaceKnot, ← range_comp]
  rfl

variable {p' w' : ℝ → EuclideanSpace ℝ (Fin 3)} {h : IsSpaceKnot p w} {h' : IsSpaceKnot p' w'}
  (P W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))

/-- A smooth family of knots for parameters in `[0, 1]`, made constant near the ends. -/
lemma isSmoothFamily_spaceKnot (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t)) :
    FramedLink.IsSmoothFamily fun (_ : Fin 1) (x : ℝ × ℝ) =>
      spaceFramedPoint (P (Real.smoothTransition x.1, x.2))
        (W (Real.smoothTransition x.1, x.2)) := by
  have ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => (Real.smoothTransition x.1, x.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨fun _ => contMDiff_spaceFramedPoint (hP.comp ha) (hW.comp ha), fun s =>
    (hknot _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩).isFramedLinkBand⟩

/-- A smooth family of knots joins isotopic knots. -/
lemma isIsotopic_spaceKnot (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t))
    (start : ∀ t, P (0, t) = p t ∧ W (0, t) = w t)
    (finish : ∀ t, P (1, t) = p' t ∧ W (1, t) = w' t) :
    (spaceKnot h).IsIsotopic (spaceKnot h') := by
  have hF := isSmoothFamily_spaceKnot P W hP hW hknot
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, _, hF.1, hF.2, fun _ t => ?_, fun _ t => ?_⟩
  · show spaceFramedPoint _ _ = spaceFramedPoint (p t) (w t)
    rw [Real.smoothTransition.zero, (start t).1, (start t).2]
  · show spaceFramedPoint _ _ = spaceFramedPoint (p' t) (w' t)
    rw [Real.smoothTransition.one, (finish t).1, (finish t).2]

/-- A smooth family of knots that avoid a link joins isotopic unions with that link. -/
lemma isIsotopic_spaceKnot_union {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t))
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∉ K.image)
    (start : ∀ t, P (0, t) = p t ∧ W (0, t) = w t)
    (finish : ∀ t, P (1, t) = p' t ∧ W (1, t) = w' t)
    (hd : Disjoint (spaceKnot h).image K.image) (hd' : Disjoint (spaceKnot h').image K.image) :
    ((spaceKnot h).union K hd).IsIsotopic ((spaceKnot h').union K hd') := by
  have hF := isSmoothFamily_spaceKnot P W hP hW hknot
  have hFK := hF.append (FramedLink.isSmoothFamily_const K) fun s => by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact havoid _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ t hx'
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, _, hFK.1, hFK.2, ?_, ?_⟩ <;>
    refine Fin.addCases (m := 1) (n := K.numComponents) (fun i t => ?_) fun i t => ?_
  · refine (congrFun (Fin.append_left ..) _).trans
      (Eq.trans ?_ (congrFun (Fin.append_left (spaceKnot h).band K.band i) t).symm)
    show spaceFramedPoint _ _ = spaceFramedPoint (p t) (w t)
    rw [Real.smoothTransition.zero, (start t).1, (start t).2]
  · exact (congrFun (Fin.append_right ..) _).trans (congrFun (Fin.append_right ..) _).symm
  · refine (congrFun (Fin.append_left ..) _).trans
      (Eq.trans ?_ (congrFun (Fin.append_left (spaceKnot h').band K.band i) t).symm)
    show spaceFramedPoint _ _ = spaceFramedPoint (p' t) (w' t)
    rw [Real.smoothTransition.one, (finish t).1, (finish t).2]
  · exact (congrFun (Fin.append_right ..) _).trans (congrFun (Fin.append_right ..) _).symm

end Canon.Skein

end
