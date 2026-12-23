import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Evaluation
import Canon.Other.Proofs.Skein.VerticalFraming
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Links with embedded projection

A vertically framed link in a thickened manifold whose projection consists of disjoint simple
closed curves is isotopic to the flat lift of these curves, whatever its heights. Its class in the
skein algebra is the product of the classes of the curves.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- Curves with an injective union, lifted to moving heights with moving vertical vectors, form a
framed link. -/
theorem isFramedLinkBand_graphLift {n : ℕ} (c : Fin n → SimpleClosedCurve I F)
    (hd : Pairwise fun i j => Disjoint (c i).range (c j).range) {h w : Fin n → ℝ → ℝ}
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (hper : ∀ i, Function.Periodic (h i) 1) (wper : ∀ i, Function.Periodic (w i) 1)
    (hmem : ∀ i t, h i t ∈ Ioo (0 : ℝ) 1) (hpos : ∀ i t, 0 < w i t) :
    IsFramedLinkBand fun i t => (c i).verticalBand ⟨h i t, hmem i t⟩ (w i t) t := by
  refine ⟨fun i => contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp
        (c i).contMDiff_toFun).prodMk (contMDiff_height_tangent (hh i) (hw i) (hmem i))),
    fun i t => ?_, fun i j s t hst => ?_, fun i t => ?_⟩
  · have he : (⟨h i (t + 1), hmem i (t + 1)⟩ : openUnitInterval) = ⟨h i t, hmem i t⟩ :=
      Subtype.ext (hper i t)
    let g := fun (x : F) (z : openUnitInterval) (k : ℝ) =>
      (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm (⟨x, 0⟩, ⟨z, k⟩)
    show g _ _ _ = g _ _ _
    rw [(c i).periodic t, he, wper i t]
  · have h₁ : c i s = c j t := congrArg Prod.fst hst
    obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hd hij) ⟨s, rfl⟩ ⟨t, h₁.symm⟩
    exact ⟨rfl, (c i).injective_mod s t h₁⟩
  · have hη : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun u => (⟨h i u, hmem i u⟩ : openUnitInterval) :=
      contMDiff_iff_val.2 (hh i).contMDiff
    set W : ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun u => (⟨h i u, hmem i u⟩ : openUnitInterval)) t (1 : ℝ)
    have hv : curveVelocity (I.prod 𝓘(ℝ))
        (fun u => ((c i).verticalBand ⟨h i u, hmem i u⟩ (w i u) u).proj) t =
          ((mfderiv 𝓘(ℝ, ℝ) I (c i).toFun t (1 : ℝ), W) : E × ℝ) := by
      show mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ))
        (fun u => (c i u, (⟨h i u, hmem i u⟩ : openUnitInterval))) t (1 : ℝ) = _
      rw [mfderiv_prodMk ((c i).contMDiff_toFun.mdifferentiableAt (by simp))
        (hη.mdifferentiableAt (by simp))]
      rfl
    rw [hv]
    show LinearIndependent ℝ (M := E × ℝ)
      ![((mfderiv 𝓘(ℝ, ℝ) I (c i).toFun t (1 : ℝ), W) : E × ℝ), ((0 : E), w i t)]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
    obtain rfl : a = 0 := (smul_eq_zero.1 h1).resolve_right ((c i).immersion t)
    exact ⟨rfl, (mul_eq_zero.1 (by simpa using h2)).resolve_right (hpos i t).ne'⟩

namespace FramedLink

variable {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- A vertically framed link over disjoint simple closed curves is isotopic to their lift at any
given constant heights. -/
theorem isIsotopic_of_isVerticallyFramed_of_disjoint (hL : L.IsVerticallyFramed)
    (c : Fin L.numComponents → SimpleClosedCurve I F) (hc : ∀ i t, c i t = (L.curve i t).1)
    (hd : Pairwise fun i j => Disjoint (c i).range (c j).range)
    {L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (σ : Fin L.numComponents ≃ Fin L'.numComponents)
    {h : Fin L.numComponents → openUnitInterval} {w : Fin L.numComponents → ℝ}
    (hw : ∀ i, 0 < w i) (hL' : ∀ i, L'.band (σ i) = (c i).verticalBand (h i) (w i)) :
    L.IsIsotopic L' := by
  choose k hk hkL using hL
  let H₀ : Fin L.numComponents → ℝ → ℝ := fun i t => ((L.curve i t).2 : ℝ)
  have hband : ∀ i t, L.band i t = (c i).verticalBand (L.curve i t).2 (k i t) t := fun i t => by
    refine Bundle.TotalSpace.ext (Prod.ext (hc i t).symm rfl) (heq_of_eq ?_)
    exact hkL i t
  have hH₀ : ∀ i, ContDiff ℝ ∞ (H₀ i) := fun i => ((contMDiff_iff_val.1
    (contMDiff_snd.comp (L.isFramedLinkBand.contMDiff_proj i)))).contDiff
  have hk' : ∀ i, ContDiff ℝ ∞ (k i) := fun i => by
    have h₁ : ContMDiff 𝓘(ℝ) (𝓘(ℝ)).tangent ∞ fun t =>
        tangentMap 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ)
          ((equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval) (L.band i t)).2 :=
      ((contMDiff_subtype_val (n := ∞)).contMDiff_tangentMap (by simp)).comp
        (contMDiff_snd.comp
          (contMDiff_equivTangentBundleProd.comp (L.isFramedLinkBand.smooth i)))
    have h₂ := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).comp h₁
    refine ContMDiff.contDiff (h₂.congr fun t => ?_)
    show k i t = (tangentMap 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ)
      ((equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval) (L.band i t)).2).2
    erw [hband]
    show k i t = mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) (L.curve i t).2 (k i t)
    rw [mfderiv_opens_val]
    rfl
  have hper : ∀ i, Function.Periodic (H₀ i) 1 := fun i t =>
    congrArg (fun p => ((p.proj.2 : openUnitInterval) : ℝ)) (L.isFramedLinkBand.periodic i t)
  have kper : ∀ i, Function.Periodic (k i) 1 := fun i t => by
    have e := L.isFramedLinkBand.periodic i t
    rw [hband, hband] at e
    exact congrArg (fun p : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) =>
      (Prod.snd : E × ℝ → ℝ) p.2) e
  set τ := Real.smoothTransition
  have hmix : ∀ {x y : ℝ} (a : ℝ), 0 < x → 0 < y → 0 < (1 - τ a) * x + τ a * y := fun a hx hy => by
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one a) with h1 | h1
    · simp only [τ] at *; rw [h1]; simpa
    · have := Real.smoothTransition.nonneg a
      simp only [τ] at *
      nlinarith [mul_pos (sub_pos.2 h1) hx, mul_nonneg this hy.le]
  have hmem : ∀ i (p : ℝ × ℝ), (1 - τ p.1) * H₀ i p.2 + τ p.1 * (h i : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    fun i p => by
      refine ⟨hmix p.1 (L.curve i p.2).2.2.1 (h i).2.1, ?_⟩
      have := hmix p.1 (sub_pos.2 (L.curve i p.2).2.2.2) (sub_pos.2 (h i).2.2)
      simp only [H₀]
      linarith
  have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hsm : ∀ (f : ℝ → ℝ) (y : ℝ), ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - τ p.1) * f p.2 + τ p.1 * y := fun f y hf =>
    ((contDiff_const.sub hτ).mul (hf.comp contDiff_snd)).add (hτ.mul contDiff_const)
  refine .rel _ _ ⟨σ, fun _ => false, fun i p => (c i).verticalBand ⟨_, hmem i p⟩
      ((1 - τ p.1) * k i p.2 + τ p.1 * w i) p.2, fun i => ?_,
    fun a => isFramedLinkBand_graphLift c hd
      (h := fun i t => (1 - τ a) * H₀ i t + τ a * (h i : ℝ))
      (w := fun i t => (1 - τ a) * k i t + τ a * w i)
      (fun i => (hsm _ _ (hH₀ i)).comp (contDiff_const.prodMk contDiff_id))
      (fun i => (hsm _ _ (hk' i)).comp (contDiff_const.prodMk contDiff_id))
      (fun i t => by simp only [hper i t]) (fun i t => by simp only [kper i t])
      (fun i t => hmem i (a, t)) fun i t => hmix a (hk i t) (hw i),
    fun i t => ?_, fun i t => ?_⟩
  · exact contMDiff_equivTangentBundleProd_symm.comp
      ((((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp
        (c i).contMDiff_toFun).comp contDiff_snd.contMDiff).prodMk
        (contMDiff_height_tangent (hsm _ _ (hH₀ i)) (hsm _ _ (hk' i)) (hmem i)))
  · simp [hband, τ, H₀]
  · simp [hL', τ]

end FramedLink

variable [FiniteDimensional ℝ E] (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- A vertically framed link over disjoint simple closed curves is their product in the skein
algebra. -/
theorem SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsVerticallyFramed)
    (c : Fin L.numComponents → SimpleClosedCurve I F) (hc : ∀ i t, c i t = (L.curve i t).1)
    (hd : Pairwise fun i j => Disjoint (c i).range (c j).range) :
    SkeinAlgebra.mk o R A L =
      (List.ofFn fun i => SkeinAlgebra.mk o R A (c i).flatLift).prod := by
  obtain ⟨L₀, σ, h, w, -, hw, hband, hprod⟩ := exists_verticalBand_prod o R A (List.ofFn c)
  have hlen : L.numComponents = (List.ofFn c).length := by simp
  rw [show (List.ofFn fun i => SkeinAlgebra.mk o R A (c i).flatLift) =
      (List.ofFn c).map fun γ => SkeinAlgebra.mk o R A γ.flatLift from by
    simp [Function.comp_def], hprod]
  refine SkeinAlgebra.mk_eq_of_isIsotopic o R A
    (FramedLink.isIsotopic_of_isVerticallyFramed_of_disjoint hL c hc hd
      ((finCongr hlen).trans σ.symm) (h := fun i => h (finCongr hlen i))
      (w := fun i => w (finCongr hlen i)) (fun i => hw _) fun i => ?_)
  rw [Equiv.trans_apply, hband, Equiv.apply_symm_apply]
  simp

omit [FiniteDimensional ℝ E] in
/-- The components of a vertically framed link with an embedded projection project to disjoint
simple closed curves. -/
theorem FramedLink.exists_simpleClosedCurves_of_isVerticallyFramed
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsVerticallyFramed)
    (hinj : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m) :
    ∃ c : Fin L.numComponents → SimpleClosedCurve I F, (∀ i t, c i t = (L.curve i t).1) ∧
      Pairwise fun i j => Disjoint (c i).range (c j).range := by
  let c : Fin L.numComponents → SimpleClosedCurve I F := fun i =>
    { toFun := fun t => (L.curve i t).1
      contMDiff_toFun := contMDiff_fst.comp (L.isFramedLinkBand.contMDiff_proj i)
      periodic := fun t => congrArg (fun p => p.proj.1) (L.isFramedLinkBand.periodic i t)
      injective_mod := fun s t e => (hinj i i s t e).2
      immersion := fun t h0 => by
        obtain ⟨k, hk, hkL⟩ := hL i t
        have hd : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun u => (L.band i u).proj) t :=
          (L.isFramedLinkBand.contMDiff_proj i).mdifferentiableAt (by simp)
        set v : E × ℝ := curveVelocity (I.prod 𝓘(ℝ)) (fun u => (L.band i u).proj) t with hv
        have h1 : v.1 = 0 := by
          have hcomp := mfderiv_comp t
            (mdifferentiableAt_fst (I := I) (I' := 𝓘(ℝ)) (x := (L.band i t).proj)) hd
          rw [mfderiv_fst] at hcomp
          exact (DFunLike.congr_fun hcomp (1 : ℝ)).symm.trans h0
        have hind := L.isFramedLinkBand.independent i t
        rw [hkL] at hind
        have hind' : LinearIndependent ℝ ![v, ((0, k) : E × ℝ)] := hind
        have := (LinearIndependent.pair_iff.1 hind' k (-v.2) (Prod.ext (by simp [h1])
          (by simp [mul_comm]))).1
        exact hk.ne' this }
  have hd : Pairwise fun i j => Disjoint (c i).range (c j).range := fun i j hij =>
    Set.disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ => hij (hinj i j s t (hs.trans ht.symm)).1
  exact ⟨c, fun i t => rfl, hd⟩

/-- A vertically framed link with an embedded projection is the product of the simple closed
curves that its components project to. -/
theorem SkeinAlgebra.exists_mk_eq_prod_of_isVerticallyFramed
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsVerticallyFramed)
    (hinj : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m) :
    ∃ c : Fin L.numComponents → SimpleClosedCurve I F,
      SkeinAlgebra.mk o R A L =
        (List.ofFn fun i => SkeinAlgebra.mk o R A (c i).flatLift).prod := by
  obtain ⟨c, hc, hd⟩ := L.exists_simpleClosedCurves_of_isVerticallyFramed hL hinj
  exact ⟨c, mk_eq_prod_of_isVerticallyFramed o R A hL c hc hd⟩

/-- A vertically framed link with an embedded projection lies in the subalgebra generated by the
simple closed curves. -/
theorem SkeinAlgebra.mk_mem_adjoin_of_isVerticallyFramed
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsVerticallyFramed)
    (hinj : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m) :
    SkeinAlgebra.mk o R A L ∈ Algebra.adjoin R
      (range fun γ : SimpleClosedCurve I F => SkeinAlgebra.mk o R A γ.flatLift) := by
  obtain ⟨c, hc⟩ := exists_mk_eq_prod_of_isVerticallyFramed o R A hL hinj
  rw [hc]
  refine list_prod_mem fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact Algebra.subset_adjoin ⟨c i, rfl⟩

end Canon

end
