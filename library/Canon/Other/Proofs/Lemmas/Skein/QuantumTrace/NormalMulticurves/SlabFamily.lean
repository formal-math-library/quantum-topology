import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FamilyFraming
import Canon.Other.Proofs.Lemmas.Skein.Layers.CurveClass
import Canon.Other.Proofs.Lemmas.Skein.Height.Change
import Canon.Other.Proofs.Lemmas.Skein.Layers.SlabHomotopy
import Canon.Other.Proofs.Skein.SkeinAlgebra

/-!
# Families of projections with heights

A link with an embedded immersed projection may be given any heights. After that its projection
may move as long as no two points of the same height meet and each point has a velocity, in the
surface or in height: the skein class changes at most by a power of `-A³`.

## Main results

* `Canon.Skein.exists_framedLink_curve`: embedded immersed closed curves carry a framed link.
* `Canon.Skein.mk_isFramingMultiple_of_slabFamily`
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon.Skein

/-- Embedded immersed closed curves in a three-manifold are the curves of a framed link. -/
theorem exists_framedLink_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (hE : finrank ℝ E = 3)
    {n : ℕ} {c : Fin n → ℝ → M} (hc : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (c i))
    (hper : ∀ i, Periodic (c i) 1) (hvel : ∀ i t, curveVelocity I (c i) t ≠ 0)
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, t = s + k) :
    ∃ L : FramedLink I M, ∃ e : Fin L.numComponents ≃ Fin n, ∀ i t, L.curve i t = c (e i) t := by
  have hlift : ∀ i, ∃ b : ℝ → TangentBundle I M, ContMDiff 𝓘(ℝ) I.tangent ∞ b ∧
      Periodic b 1 ∧ (∀ t, (b t).proj = c i t) ∧
      ∀ t, LinearIndependent ℝ ![curveVelocity I (fun u => (b u).proj) t, (b t).2] := by
    intro i
    let b₀ : ℝ × ℝ → TangentBundle I M := fun q => ⟨c i q.2, 0⟩
    have hb₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b₀ :=
      (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp
        ((hc i).comp contDiff_snd.contMDiff)
    obtain ⟨b, hb, hbper, hproj, hind⟩ := exists_framing hE hb₀
      (fun _ t => congrArg (fun x : M => (⟨x, 0⟩ : TangentBundle I M)) (hper i t)) (s₀ := 0)
      (hvel i)
    have hcur : (fun u => (b (0, u)).proj) = c i := funext fun u => hproj _
    refine ⟨fun t => b (0, t), hb.comp (contDiff_const.prodMk contDiff_id).contMDiff, hbper 0,
      fun t => hproj _, fun t => ?_⟩
    rw [hcur]
    have hi := hind _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [hcur] at hi
    have hb2 : b (0, t) = b (0, Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      simpa using ((hbper 0).int_mul ⌊t⌋) (Int.fract t)
    have hv : (curveVelocity I (c i) t : E) = curveVelocity I (c i) (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      exact curveVelocity_add_intCast (hc i) (hper i) _ _
    have hw : ((b (0, t)).2 : E) = (b (0, Int.fract t)).2 :=
      congrArg (fun z : TangentBundle I M => (z.2 : E)) hb2
    show LinearIndependent ℝ (M := E) ![(curveVelocity I (c i) t : E), ((b (0, t)).2 : E)]
    rw [hv, hw]
    exact hi
  choose b hb hbper hproj hind using hlift
  refine ⟨⟨n, b, hb, hbper, fun i j s t e => ?_, hind⟩, Equiv.refl _, hproj⟩
  rw [hproj, hproj] at e
  exact hinj i j s t e

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {A : Rˣ}

/-- If the projection of `L` is embedded and immersed, then `L` may be given the heights `h` and
its projection moved by `g`, provided that no two points of equal heights meet and every point
moves in the surface or in height: up to a power of `-A³` this keeps the class. -/
theorem mk_isFramingMultiple_of_slabFamily (hE : finrank ℝ E = 2)
    {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {n : ℕ}
    (e : Fin L.numComponents ≃ Fin n) (e' : Fin L'.numComponents ≃ Fin n)
    {g : Fin n → ℝ × ℝ → F} {h : Fin n → ℝ → ℝ}
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i))
    (hgper : ∀ i s, Periodic (fun t => g i (s, t)) 1)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hhper : ∀ i, Periodic (h i) 1)
    (hmem : ∀ i t, h i t ∈ openUnitInterval)
    (hL : ∀ i t, (L.curve i t).1 = g (e i) (0, t))
    (himm₀ : ∀ i t, curveVelocity I (fun u => g i (0, u)) t ≠ 0)
    (hinj₀ : ∀ i j t u, g i (0, t) = g j (0, u) → i = j ∧ ∃ k : ℤ, u = t + k)
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t,
      curveVelocity I (fun u => g i (s, u)) t ≠ 0 ∨ deriv (h i) t ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j t u, g i (s, t) = g j (s, u) → h i t = h j u →
      i = j ∧ ∃ k : ℤ, u = t + k)
    (hL' : ∀ i t, (L'.curve i t).1 = g (e' i) (1, t) ∧
      ((L'.curve i t).2 : ℝ) = h (e' i) t) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinAlgebra.mk o R A L)
      (SkeinAlgebra.mk o R A L') := by
  let σ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s)
  let τ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hphase : ∀ s : ℝ, τ s = 0 ∨ σ s = 1 := fun s => by
    rcases le_total s (1 / 2) with hs | hs
    · exact .inl (Real.smoothTransition.zero_of_nonpos (by linarith))
    · exact .inr (Real.smoothTransition.one_of_one_le (by linarith))
  have hτmem : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let H₀ : Fin n → ℝ → ℝ := fun i t => ((L.curve (e.symm i) t).2 : ℝ)
  let w : Fin n → ℝ × ℝ → ℝ := fun i p => (1 - σ p.1) * H₀ i p.2 + σ p.1 * h i p.2
  have hw : ∀ i p, w i p ∈ openUnitInterval := fun i p =>
    (convex_Ioo (0 : ℝ) 1) (L.curve (e.symm i) p.2).2.2 (hmem i p.2)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _) (by ring)
  let γ : Fin n → ℝ × ℝ → F × openUnitInterval := fun i p =>
    (g i (τ p.1, p.2), ⟨w i p, hw i p⟩)
  have hsw : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    ((contDiff_const.sub (hσ.comp contDiff_fst)).mul
      ((contDiff_height L (e.symm i)).comp contDiff_snd)).add
      ((hσ.comp contDiff_fst).mul ((hh i).comp contDiff_snd))
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)) ∞ (γ i) := fun i =>
    ((hg i).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd).contMDiff).prodMk
      (contMDiff_iff_val.2 (hsw i).contMDiff)
  have hper : ∀ i s, Periodic (fun t => γ i (s, t)) 1 := fun i s t => by
    have h1 : L.curve (e.symm i) (t + 1) = L.curve (e.symm i) t := FramedLink.periodic_curve L _ t
    exact Prod.ext (hgper i (τ s) t) (Subtype.ext (show w i (s, t + 1) = w i (s, t) by
      simp [w, H₀, h1, hhper i t]))
  refine mk_isFramingMultiple_of_embedded (by rw [finrank_prod, hE, finrank_self]) hγ hper
    (a := 0) (b := 1) (fun s _ i t => ?_) (fun s _ i j t u he => ?_) e (fun i t => ?_) e'
    (fun i t => ?_)
  · have hd : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => γ i (s, u)) t :=
      ((hγ i).comp ((contDiff_prodMk_right s).contMDiff)).mdifferentiableAt (by simp)
    rcases hphase s with h0 | h1
    · refine curveVelocity_ne_zero_of_fst hd ?_
      show curveVelocity I (fun u => g i (τ s, u)) t ≠ 0
      rw [h0]
      exact himm₀ i t
    · rcases himm _ (hτmem s) i t with hv | hv
      · exact curveVelocity_ne_zero_of_fst hd hv
      · refine curveVelocity_ne_zero_of_deriv_height hd ?_
        show deriv (fun u => w i (s, u)) t ≠ 0
        simpa [w, h1] using hv
  · have hp : g i (τ s, t) = g j (τ s, u) := congrArg Prod.fst he
    rcases hphase s with h0 | h1
    · rw [h0] at hp
      exact hinj₀ i j t u hp
    · refine hinj _ (hτmem s) i j t u hp ?_
      have h2 : w i (s, t) = w j (s, u) :=
        congrArg (fun x : F × openUnitInterval => (x.2 : ℝ)) he
      simpa [w, h1] using h2
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [γ, τ, hL, Real.smoothTransition.zero_of_nonpos]
    · simp [γ, w, σ, H₀, Real.smoothTransition.zero_of_nonpos]
  · refine Prod.ext ?_ (Subtype.ext ?_)
    · have : Real.smoothTransition (2 * 1 - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by norm_num)
      simp [γ, τ, (hL' i t).1, this]
    · simp [γ, w, σ, (hL' i t).2,
        Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]

end Canon.Skein

end
