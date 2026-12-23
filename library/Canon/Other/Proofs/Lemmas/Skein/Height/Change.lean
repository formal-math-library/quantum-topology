import Canon.Other.Proofs.Lemmas.Skein.Layers.FramingClass
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity

/-!
# Changing the heights of a link

Two links in a thickened surface with the same projection, whose components pass over one another
in the same order at every double point of the projection, differ at most by a framing: moving
the heights linearly from the first to the second keeps the curves embedded.
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold I ∞ F] in
/-- A curve in a thickening whose projection has non-zero velocity has non-zero velocity. -/
lemma curveVelocity_ne_zero_of_fst {γ : ℝ → F × openUnitInterval} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) γ t)
    (h : curveVelocity I (fun u => (γ u).1) t ≠ 0) :
    curveVelocity (I.prod 𝓘(ℝ)) γ t ≠ 0 := by
  intro h0
  refine h ?_
  show mfderiv 𝓘(ℝ) I (Prod.fst ∘ γ) t (1 : ℝ) = _
  rw [mfderiv_comp t mdifferentiableAt_fst hγ]
  show mfderiv (I.prod 𝓘(ℝ)) I _ (γ t) (curveVelocity (I.prod 𝓘(ℝ)) γ t) = _
  rw [h0]
  exact map_zero _

variable {α : Type*} {f : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) → α}
  (hiso : ∀ L L', L.IsIsotopic L' → f L = f L')
  (hfree : ∀ (L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (e : Fin L.numComponents ≃ Fin L'.numComponents),
    (∀ i t, L'.curve (e i) t = L.curve i t) → f L = f L')

include hiso hfree in
/-- Two links with the same projection and the same order of heights over every point of the
surface agree on every isotopy invariant that forgets the framing, if wherever the projection is
singular the heights of the two links rise or fall together. -/
theorem invariant_eq_of_heightChange (hE : finrank ℝ E = 2)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hproj : ∀ i t, (L'.curve (e i) t).1 = (L.curve i t).1)
    (hvel : ∀ i t, curveVelocity I (fun u => (L.curve i u).1) t ≠ 0 ∨
      0 < deriv (fun u => ((L.curve i u).2 : ℝ)) t *
        deriv (fun u => ((L'.curve (e i) u).2 : ℝ)) t)
    (horder : ∀ i j t u, (L.curve i t).1 = (L.curve j u).1 →
      (L.curve i t).2 < (L.curve j u).2 → (L'.curve (e i) t).2 < (L'.curve (e j) u).2) :
    f L = f L' := by
  let σ : ℝ → ℝ := Real.smoothTransition
  let h : Fin L.numComponents → ℝ → ℝ := fun i t => ((L.curve i t).2 : ℝ)
  let h' : Fin L.numComponents → ℝ → ℝ := fun i t => ((L'.curve (e i) t).2 : ℝ)
  let w : Fin L.numComponents → ℝ × ℝ → ℝ := fun i p =>
    (1 - σ p.1) * h i p.2 + σ p.1 * h' i p.2
  have hw : ∀ i p, w i p ∈ openUnitInterval := fun i p =>
    (convex_Ioo (0 : ℝ) 1) (L.curve i p.2).2.2 (L'.curve (e i) p.2).2.2
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _) (by ring)
  let pt : Fin L.numComponents → ℝ × ℝ → F × openUnitInterval := fun i p =>
    ((L.curve i p.2).1, ⟨w i p, hw i p⟩)
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun i p => TotalSpace.mk' (E × ℝ) (pt i p) 0
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hsw : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    ((contDiff_const.sub hσ).mul ((contDiff_height L i).comp contDiff_snd)).add
      (hσ.mul ((contDiff_height L' (e i)).comp contDiff_snd))
  have hpt : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) ∞ (pt i) := fun i =>
    ((contMDiff_fst.comp (FramedLink.contMDiff_curve L i)).comp
      (contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ))).prodMk
        (contMDiff_iff_val.2 (hsw i).contMDiff)
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (Φ i) := fun i =>
    (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (I.prod 𝓘(ℝ)) : F × openUnitInterval → Type _)).comp (hpt i)
  have hΦper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1 := fun i s t => by
    have h1 : L.curve i (t + 1) = L.curve i t := FramedLink.periodic_curve L i t
    have h2 : L'.curve (e i) (t + 1) = L'.curve (e i) t := FramedLink.periodic_curve L' _ t
    exact congrArg (fun x => TotalSpace.mk' (E × ℝ) x 0) (Prod.ext (congrArg Prod.fst h1 :)
      (Subtype.ext (show w i (s, t + 1) = w i (s, t) by simp [w, h, h', h1, h2])))
  have hlt : ∀ i j t u, (L.curve i t).1 = (L.curve j u).1 → h i t < h j u →
      ∀ s, w i (s, t) < w j (s, u) := by
    intro i j t u hp hh s
    have h2 : h' i t < h' j u := horder i j t u hp hh
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rcases h0.eq_or_lt with e0 | e0
    · simp only [w, σ, ← e0]; linarith
    · simp only [w, σ]; nlinarith
  have hemb : ∀ s ∈ uIcc (0 : ℝ) 1, ∀ i t, IsEmbeddedAt (I.prod 𝓘(ℝ)) Φ (i, s, t) := by
    intro s _ i t
    refine ⟨?_, fun j u heq => ?_⟩
    · show curveVelocity (I.prod 𝓘(ℝ)) (fun u => pt i (s, u)) t ≠ 0
      have hd : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => pt i (s, u)) t :=
        ((hpt i).comp ((contDiff_prodMk_right s).contMDiff)).mdifferentiableAt (by simp)
      rcases hvel i t with hv | hv
      · exact curveVelocity_ne_zero_of_fst hd hv
      · refine curveVelocity_ne_zero_of_deriv_height hd ?_
        show deriv (fun u => (1 - σ s) * h i u + σ s * h' i u) t ≠ 0
        have d1 := ((contDiff_height L i).differentiable (by simp) t).hasDerivAt
        have d2 := ((contDiff_height L' (e i)).differentiable (by simp) t).hasDerivAt
        have d : HasDerivAt (fun u => (1 - σ s) * h i u + σ s * h' i u)
            ((1 - σ s) * deriv (h i) t + σ s * deriv (h' i) t) t :=
          (d1.const_mul _).add (d2.const_mul _)
        rw [d.deriv]
        have h0 := Real.smoothTransition.nonneg s
        have h1 := Real.smoothTransition.le_one s
        intro he
        rcases h0.eq_or_lt with e0 | e0
        · simp only [σ, ← e0, zero_mul, sub_zero, one_mul, add_zero] at he
          rw [he, zero_mul] at hv
          exact lt_irrefl _ hv
        · have : 0 < σ s * (deriv (h' i) t * deriv (h' i) t) := mul_pos e0
            (mul_self_pos.2 (right_ne_zero_of_mul hv.ne'))
          have hmul := congrArg (· * deriv (h' i) t) he
          simp only [zero_mul, add_mul, mul_assoc] at hmul
          nlinarith [mul_nonneg (sub_nonneg.2 h1 : (0 : ℝ) ≤ 1 - σ s) hv.le]
    · change pt i (s, t) = pt j (s, u) at heq
      show i = j ∧ _
      have hp : (L.curve i t).1 = (L.curve j u).1 := (congrArg Prod.fst heq :)
      have hs : w i (s, t) = w j (s, u) := congrArg (fun x => ((x : F × openUnitInterval).2 : ℝ)) heq
      rcases lt_trichotomy (h i t) (h j u) with hh | hh | hh
      · exact absurd hs (hlt i j t u hp hh s).ne
      · exact L.isFramedLinkBand.injective i j t u (Prod.ext hp (Subtype.ext hh))
      · exact absurd hs (hlt j i u t hp.symm hh s).ne'
  refine invariant_eq_of_forall_isEmbeddedAt hiso hfree
    (by rw [finrank_prod, hE, finrank_self]) hΦ hΦper hemb
    (L := L) (L' := L') ⟨Equiv.refl _, fun i t => ?_⟩ ⟨e.symm, fun j t => ?_⟩
  · show L.curve i t = pt i (0, t)
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [pt, w, σ, h]
  · show L'.curve j t = pt (e.symm j) (1, t)
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    refine Prod.ext (hproj i t) (Subtype.ext ?_)
    simp [pt, w, σ, h']

variable {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- Two links with the same projection and the same crossing information have the same skein
class up to a power of `-A³`. -/
theorem mk_isFramingMultiple_of_heightChange (hE : finrank ℝ E = 2)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hproj : ∀ i t, (L'.curve (e i) t).1 = (L.curve i t).1)
    (hvel : ∀ i t, curveVelocity I (fun u => (L.curve i u).1) t ≠ 0 ∨
      0 < deriv (fun u => ((L.curve i u).2 : ℝ)) t *
        deriv (fun u => ((L'.curve (e i) u).2 : ℝ)) t)
    (horder : ∀ i j t u, (L.curve i t).1 = (L.curve j u).1 →
      (L.curve i t).2 < (L.curve j u).2 → (L'.curve (e i) t).2 < (L'.curve (e j) u).2) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A L)
      (SkeinAlgebra.mk o R A L') :=
  Quotient.exact (s := framingSetoid (thickeningOrientation o) R A) <| invariant_eq_of_heightChange
    (f := fun L => Quotient.mk (framingSetoid (thickeningOrientation o) R A) (SkeinAlgebra.mk o R A L))
    (fun _ _ h => congrArg _ (SkeinAlgebra.mk_eq_of_isIsotopic o R A h))
    (fun L L' e h => Quotient.sound (s := framingSetoid (thickeningOrientation o) R A)
      (mk_isFramingMultiple_of_curve_eq (thickeningOrientation o) R
        (by rw [finrank_prod, hE, finrank_self]) L L' e h))
    hE e hproj hvel horder

end Canon.Skein

end
