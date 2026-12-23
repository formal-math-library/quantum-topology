import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.UnslideCurves
import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Properly embedded families of curves in a punctured surface

The curves of such a family are immersed, meet nowhere and are interior except for the ends of
the arcs, which lie transversely on the boundary. The shadow of an embedded diagram is one, a
diffeomorphism carries one to one, and with its ends on landing intervals it is a slid family.

## Main definitions

* `Canon.MarkedSurface.IsProperCurveFamily`
* `Canon.MarkedSurface.tangleShadow`

## Main results

* `Canon.MarkedSurface.isProperCurveFamily_tangleShadow`
* `Canon.MarkedSurface.IsProperCurveFamily.map`
* `Canon.MarkedSurface.IsProperCurveFamily.isSlidFamily`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein

variable {S : MarkedSurface} {Φ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured} {a : Bool}
  {γ : ℝ → S.punctured} {t : ℝ}

/-- The velocity of a curve carried by a diffeomorphism of the punctured surface. -/
lemma curveVelocityWithin_diffeomorph (ht : t ∈ paramDomain a)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (paramDomain a) t) :
    curveVelocityWithin S a (fun u => (Φ (γ u) : S.carrier)) t =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ (γ t) (curveVelocityWithin S a (fun u => (γ u : S.carrier)) t) := by
  have hs : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) Φ (γ t) := Φ.contMDiff.mdifferentiableAt (by simp)
  rw [show (fun u => (Φ (γ u) : S.carrier)) = fun u => ((Φ ∘ γ) u : S.carrier) from rfl,
    ← mfderivWithin_punctured ht (hs.comp_mdifferentiableWithinAt t hγ),
    mfderiv_comp_mfderivWithin t hs hγ (uniqueDiffOn_paramDomain _ t ht).uniqueMDiffWithinAt,
    ← mfderivWithin_punctured ht hγ]
  rfl

/-- A diffeomorphism keeps an immersed curve immersed. -/
lemma curveVelocityWithin_map_ne_zero (ht : t ∈ paramDomain a)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (paramDomain a) t)
    (hv : curveVelocityWithin S a (fun u => (γ u : S.carrier)) t ≠ 0) :
    curveVelocityWithin S a (fun u => (Φ (γ u) : S.carrier)) t ≠ 0 := by
  rw [curveVelocityWithin_diffeomorph ht hγ]
  intro h
  exact hv ((Φ.mfderivToContinuousLinearEquiv (by simp) (γ t)).injective
    (Eq.trans h (map_zero _).symm))

/-- A diffeomorphism keeps a curve transverse to the boundary. -/
lemma curveVelocityWithin_map_zero_ne_zero (ht : t ∈ paramDomain a)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (paramDomain a) t)
    (hx : (𝓡∂ 2).IsBoundaryPoint (γ t))
    (hv : curveVelocityWithin S a (fun u => (γ u : S.carrier)) t 0 ≠ 0) :
    curveVelocityWithin S a (fun u => (Φ (γ u) : S.carrier)) t 0 ≠ 0 := by
  rw [curveVelocityWithin_diffeomorph ht hγ]
  intro h0
  refine hv ?_
  set w := curveVelocityWithin S a (fun u => (γ u : S.carrier)) t
  set x := γ t
  have hy := (Skein.isBoundaryPoint_diffeomorph Φ x).2 hx
  have h1 := Skein.mfderiv_apply_zero_of_isBoundaryPoint (h := Φ.symm) (x := Φ x)
    (Φ.symm.contMDiff.mdifferentiableAt (by simp)) hy
    (by rw [Φ.symm_apply_apply]; exact hx) _ h0
  have h2 := mfderiv_comp x (Φ.symm.contMDiff.mdifferentiableAt (by simp) (x := Φ x))
    (Φ.contMDiff.mdifferentiableAt (by simp))
  rw [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, mfderiv_id] at h2
  refine Eq.trans ?_ h1
  exact congrArg (fun L => (L w : EuclideanSpace ℝ (Fin 2)) 0) h2

/-- Immersed curves in the punctured surface that meet nowhere and are interior except that the
arcs end transversely on the boundary. -/
structure IsProperCurveFamily {ι : Type*} (a : ι → Bool) (γ : ι → ℝ → S.punctured) : Prop where
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i) (paramDomain (a i))
  periodic : ∀ i, a i = false → Periodic (γ i) 1
  isInteriorPoint : ∀ i, ∀ t ∈ innerDomain (a i), (𝓡∂ 2).IsInteriorPoint (γ i t)
  isBoundaryPoint : ∀ i, a i = true → ∀ b, (𝓡∂ 2).IsBoundaryPoint (γ i (endParam b))
  velocity_ne_zero : ∀ i, ∀ t ∈ paramDomain (a i),
    curveVelocityWithin S (a i) (fun u => (γ i u : S.carrier)) t ≠ 0
  transverse : ∀ i, a i = true → ∀ b,
    curveVelocityWithin S true (fun u => (γ i u : S.carrier)) (endParam b) 0 ≠ 0
  meet : ∀ i j, ∀ u ∈ paramDomain (a i), ∀ t ∈ paramDomain (a j), γ i u = γ j t →
    i = j ∧ (∃ k : ℤ, t = u + k) ∧ (a i = true → t = u)

namespace IsProperCurveFamily

variable {ι κ : Type*} {a : ι → Bool} {γ : ι → ℝ → S.punctured}

/-- Some curves of a family form one. -/
lemma comp (h : IsProperCurveFamily a γ) {e : κ → ι} (he : Injective e) :
    IsProperCurveFamily (a ∘ e) (γ ∘ e) where
  contMDiffOn k := h.contMDiffOn (e k)
  periodic k := h.periodic (e k)
  isInteriorPoint k := h.isInteriorPoint (e k)
  isBoundaryPoint k := h.isBoundaryPoint (e k)
  velocity_ne_zero k := h.velocity_ne_zero (e k)
  transverse k := h.transverse (e k)
  meet k l u hu t ht e' :=
    have h' := h.meet (e k) (e l) u hu t ht e'
    ⟨he h'.1, h'.2⟩

/-- Two families that do not meet form one. -/
lemma sum (h : IsProperCurveFamily a γ) {a' : κ → Bool} {γ' : κ → ℝ → S.punctured}
    (h' : IsProperCurveFamily a' γ')
    (hd : ∀ i, ∀ u ∈ paramDomain (a i), ∀ k, ∀ t ∈ paramDomain (a' k), γ i u ≠ γ' k t) :
    IsProperCurveFamily (Sum.elim a a') (Sum.elim γ γ') where
  contMDiffOn := Sum.rec h.contMDiffOn h'.contMDiffOn
  periodic := Sum.rec h.periodic h'.periodic
  isInteriorPoint := Sum.rec h.isInteriorPoint h'.isInteriorPoint
  isBoundaryPoint := Sum.rec h.isBoundaryPoint h'.isBoundaryPoint
  velocity_ne_zero := Sum.rec h.velocity_ne_zero h'.velocity_ne_zero
  transverse := Sum.rec h.transverse h'.transverse
  meet := by
    rintro (i | i) (j | j) u hu t ht e
    · obtain ⟨rfl, h1⟩ := h.meet i j u hu t ht e
      exact ⟨rfl, h1⟩
    · exact absurd e (hd i u hu j t ht)
    · exact absurd e.symm (hd j t ht i u hu)
    · obtain ⟨rfl, h1⟩ := h'.meet i j u hu t ht e
      exact ⟨rfl, h1⟩

/-- A diffeomorphism carries a family to one. -/
lemma map (h : IsProperCurveFamily a γ) (Φ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured) :
    IsProperCurveFamily a fun i t => Φ (γ i t) where
  contMDiffOn i := Φ.contMDiff.comp_contMDiffOn (h.contMDiffOn i)
  periodic i hi t := congrArg Φ (h.periodic i hi t)
  isInteriorPoint i t ht := (Skein.isInteriorPoint_diffeomorph Φ _).2 (h.isInteriorPoint i t ht)
  isBoundaryPoint i hi b := (Skein.isBoundaryPoint_diffeomorph Φ _).2 (h.isBoundaryPoint i hi b)
  velocity_ne_zero i t ht := curveVelocityWithin_map_ne_zero ht
    ((h.contMDiffOn i t ht).mdifferentiableWithinAt (by simp)) (h.velocity_ne_zero i t ht)
  transverse i hi b := by
    have ht : endParam b ∈ paramDomain (a i) := by cases b <;> simp [hi, paramDomain, endParam]
    exact curveVelocityWithin_map_zero_ne_zero (hi ▸ ht)
      (hi ▸ (h.contMDiffOn i _ ht).mdifferentiableWithinAt (by simp)) (h.isBoundaryPoint i hi b)
      (h.transverse i hi b)
  meet i j u hu t ht e := h.meet i j u hu t ht (Φ.injective e)

/-- A family with its ends on landing intervals is, standing still, a slid family. -/
lemma isSlidFamily {n : ℕ} {a : Fin n → Bool} {γ : Fin n → ℝ → S.punctured} {B : ShiftBoxes S}
    {P : Fin n → Bool → S.carrier} (h : IsProperCurveFamily a γ)
    (hP : ∀ i, a i = true → ∀ b, ∃ hm : P i b ∈ S.marked,
      (γ i (endParam b) : S.carrier) ∈ B.landing ⟨_, hm⟩) :
    B.IsSlidFamily a P fun i _ t => γ i t where
  contMDiffOn i := contMDiff_subtype_val.comp_contMDiffOn
    ((h.contMDiffOn i).comp contMDiff_snd.contMDiffOn fun _ hq => hq.2)
  periodic i hi _ t := congrArg Subtype.val (h.periodic i hi t)
  notMem_boundary i t ht _ := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
    ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (h.isInteriorPoint i t ht))
  velocity_ne_zero i t ht _ := h.velocity_ne_zero i t ht
  transverse i hi b _ := h.transverse i hi b
  landing i hi b _ := hP i hi b
  meet i j u hu t ht _ e := h.meet i j u hu t ht (Subtype.ext e)

end IsProperCurveFamily

/-- The loops and then the arcs of a tangle over the punctured surface, seen from above. -/
def tangleShadow (α : Tangle S.punctured) : Fin α.numLoops ⊕ Fin α.numArcs → ℝ → S.punctured :=
  Sum.elim (fun i t => (α.loop i t).proj.1) fun i t => (α.arc i t).proj.1

/-- The shadow of an embedded diagram is a proper family of curves. -/
theorem isProperCurveFamily_tangleShadow {α : Tangle S.punctured} (hα : α.IsEmbeddedDiagram) :
    IsProperCurveFamily (S := S) Sum.isRight (tangleShadow α) := by
  have hx : ∀ i, ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t => (α.loop i t).proj.1 := fun i =>
    contMDiff_shadow.comp (α.isTangleBand.loops.smooth i)
  have hy : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => (α.arc i t).proj.1) (Icc 0 1) := fun i =>
    contMDiff_shadow.comp_contMDiffOn (α.isTangleBand.smooth i)
  have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arcVelocity (fun u => (α.arc i u).proj) t).1 =
      curveVelocityWithin S true (fun u => ((α.arc i u).proj.1 : S.carrier)) t := fun i t ht =>
    (arcVelocity_prodMk_fst ht ((hy i t ht).mdifferentiableWithinAt (by simp))
      (((contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth i)) t ht).mdifferentiableWithinAt
        (by simp))).trans (mfderivWithin_punctured (a := true) ht
          ((hy i t ht).mdifferentiableWithinAt (by simp)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    exacts [(hx i).contMDiffOn, hy i]
  · rintro (i | i) hi
    exacts [fun t => congrArg (fun z => z.proj.1) (α.isTangleBand.loops.periodic i t),
      absurd hi (by simp)]
  · rintro (i | i) t ht
    exacts [α.isTangleBand.loop_interior i t, α.isTangleBand.arc_interior i t ht]
  · rintro (i | i) hi b
    · exact absurd hi (by simp)
    · exact α.isTangleBand.end_boundary i b
  · rintro (i | i) t ht
    · obtain ⟨c, hc, e⟩ := hα.1 i t
      have hv := curveVelocity_prodMk_fst ((hx i).mdifferentiableAt (x := t) (by simp))
        ((contMDiff_height.comp (α.isTangleBand.loops.smooth i)).mdifferentiableAt (x := t)
          (by simp))
      have hne : curveVelocity (𝓡∂ 2) (fun t => (α.loop i t).proj.1) t ≠ 0 := by
        rw [← hv]
        refine fst_ne_zero_of_linearIndependent hc.ne' ?_
        rw [← e]
        exact α.isTangleBand.loops.independent i t
      have he := mfderivWithin_punctured (a := false) ht
        ((hx i).mdifferentiableAt (x := t) (by simp)).mdifferentiableWithinAt
      simp only [paramDomain, Bool.cond_false, mfderivWithin_univ] at he
      exact fun h0 => hne (he.trans h0)
    · obtain ⟨c, hc, e⟩ := hα.2.1 i t ht
      refine fun h0 => fst_ne_zero_of_linearIndependent hc.ne' ?_ ((hd i t ht).trans h0)
      rw [← e]
      exact α.isTangleBand.independent i t ht
  · rintro (i | i) hi b
    · exact absurd hi (by simp)
    · intro h0
      refine α.isTangleBand.transverse i b ?_
      rw [hd i _ (endTime_mem b)]
      exact h0
  · rintro (i | i) (j | j) u hu t ht e
    · obtain ⟨rfl, h1⟩ := hα.2.2.1 i j u t e
      exact ⟨rfl, h1, fun h => absurd h (by simp)⟩
    · exact absurd e (hα.2.2.2.1 i j u t ht)
    · exact absurd e.symm (hα.2.2.2.1 j i t u hu)
    · obtain ⟨rfl, rfl⟩ := hα.2.2.2.2 i j u hu t ht e
      exact ⟨rfl, ⟨0, by simp⟩, fun _ => rfl⟩

/-- The shadow of a tangle is the projection of its points. -/
lemma iUnion_tangleShadow (α : Tangle S.punctured) :
    ⋃ i, tangleShadow α i '' paramDomain i.isRight = Prod.fst '' α.image := by
  simp only [iUnion_sum, Tangle.image, Tangle.support, image_union, image_iUnion, image_image,
    ← range_comp, tangleShadow, Sum.elim_inl, Sum.elim_inr, Sum.isRight_inl, Sum.isRight_inr,
    paramDomain, Bool.cond_false, Bool.cond_true, image_univ, Function.comp_def]

end Canon.MarkedSurface

end
