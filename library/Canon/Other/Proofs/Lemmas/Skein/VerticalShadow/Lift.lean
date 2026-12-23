import Canon.Other.Proofs.Lemmas.Manifold.OpensVal
import Canon.Other.Proofs.Lemmas.Skein.Layers.HeightMap

/-!
# Vertical lifts of immersed curves

Immersed closed curves on a surface, lifted to smooth heights that differ where they meet, with
the vertical vector, form a vertically framed link. Lifts of the same curves whose heights are in
the same order wherever they meet are isotopic.
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

variable (I) in
/-- The framed point over `x` at the height `z`, with the vertical vector `k`. -/
def liftPoint (x : F) (z : openUnitInterval) (k : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm (⟨x, 0⟩, ⟨z, k⟩)

@[simp] lemma proj_liftPoint (x : F) (z : openUnitInterval) (k : ℝ) :
    (liftPoint I x z k).proj = (x, z) := rfl

@[simp] lemma vector_liftPoint (x : F) (z : openUnitInterval) (k : ℝ) :
    (liftPoint I x z k).2 = ((0, k) : E × ℝ) := rfl

variable [IsManifold I ∞ F]

/-- Moving vertical points depend smoothly on their parameter. -/
lemma contMDiff_liftPoint {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {c : P → F}
    (hc : ContMDiff 𝓘(ℝ, P) I ∞ c) {h : P → openUnitInterval}
    (hh : ContDiff ℝ ∞ fun a => (h a : ℝ)) (k : ℝ) :
    ContMDiff 𝓘(ℝ, P) (I.prod 𝓘(ℝ)).tangent ∞ fun a => liftPoint I (c a) (h a) k :=
  contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp hc).prodMk
      (contMDiff_height_tangent hh contDiff_const fun a => (h a).2))

variable {n : ℕ} {c : Fin n → ℝ → F} {h : Fin n → ℝ → openUnitInterval}

omit [IsManifold I ∞ F] in
/-- The velocity of a lifted curve lies over that of the curve. -/
lemma curveVelocity_lift_fst {γ : ℝ → F} {η : ℝ → openUnitInterval} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hη : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) η t) :
    (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ u, η u)) t : E × ℝ).1 = curveVelocity I γ t :=
  congrArg Prod.fst ((DFunLike.congr_fun (mfderiv_prodMk hγ hη) (1 : ℝ)).trans rfl :
    (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ u, η u)) t : E × ℝ) =
      (curveVelocity I γ t, mfderiv 𝓘(ℝ) 𝓘(ℝ) η t (1 : ℝ)))

omit [IsManifold I ∞ F] in
/-- The velocity of a lifted curve has the rate of change of the height. -/
lemma curveVelocity_lift_snd {γ : ℝ → F} {η : ℝ → openUnitInterval} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hη : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) η t) :
    (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ u, η u)) t : E × ℝ).2 =
      deriv (fun u => (η u : ℝ)) t := by
  refine (congrArg Prod.snd ((DFunLike.congr_fun (mfderiv_prodMk hγ hη) (1 : ℝ)).trans rfl :
    (curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ u, η u)) t : E × ℝ) =
      (curveVelocity I γ t, mfderiv 𝓘(ℝ) 𝓘(ℝ) η t (1 : ℝ)))).trans ?_
  have hval : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) (η t) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
    show (fun u => (η u : ℝ)) = Subtype.val ∘ η from rfl, mfderiv_comp t hval hη,
    mfderiv_opens_val]
  rfl

omit [IsManifold I ∞ F] in
/-- A vertical vector is independent of the velocity of a lift of an immersed curve. -/
lemma linearIndependent_liftPoint {γ : ℝ → F} {η : ℝ → openUnitInterval} {t k : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ t) (hη : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) η t)
    (himm : curveVelocity I γ t ≠ 0) (hk : k ≠ 0) :
    LinearIndependent ℝ (M := E × ℝ)
      ![(curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ u, η u)) t : E × ℝ), ((0 : E), k)] := by
  obtain ⟨V, hV, hV'⟩ : ∃ V : E × ℝ,
      V = curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ u, η u)) t ∧ V.1 = curveVelocity I γ t :=
    ⟨_, rfl, curveVelocity_lift_fst hγ hη⟩
  refine hV ▸ (LinearIndependent.pair_iff.2 fun a b hab => ?_)
  have e1 := congrArg Prod.fst hab
  have e2 := congrArg Prod.snd hab
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero, hV'] at e1
  obtain rfl : a = 0 := (smul_eq_zero.1 e1).resolve_right himm
  exact ⟨rfl, by simpa [hk] using e2⟩

/-- Periodic immersed curves at heights that differ wherever they meet carry a vertically framed
link. -/
theorem isFramedLinkBand_liftPoint (hc : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (c i))
    (hcper : ∀ i, Periodic (c i) 1) (himm : ∀ i t, curveVelocity I (c i) t ≠ 0)
    (hh : ∀ i, ContDiff ℝ ∞ fun t => (h i t : ℝ)) (hper : ∀ i, Periodic (h i) 1)
    (hinj : ∀ i j s t, c i s = c j t → h i s = h j t → i = j ∧ ∃ m : ℤ, t = s + m)
    {k : ℝ} (hk : k ≠ 0) :
    IsFramedLinkBand fun i t => liftPoint I (c i t) (h i t) k := by
  refine ⟨fun i => contMDiff_liftPoint (hc i) (hh i) k,
    fun i t => by simp only [hcper i t, hper i t], fun i j s t e => ?_, fun i t => ?_⟩
  · exact hinj i j s t (congrArg Prod.fst e) (congrArg Prod.snd e)
  · exact linearIndependent_liftPoint ((hc i).mdifferentiableAt (by simp))
      ((contMDiff_iff_val.2 (hh i).contMDiff).mdifferentiableAt (by simp)) (himm i t) hk

end Canon.Skein

namespace Canon.FramedLink

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- The shadow of a component is smooth. -/
lemma contMDiff_curve_fst (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (i : Fin L.numComponents) : ContMDiff 𝓘(ℝ) I ∞ fun t => (L.curve i t).1 :=
  contMDiff_fst.comp (L.isFramedLinkBand.contMDiff_proj i)

/-- The height of a component is smooth. -/
lemma contDiff_curve_snd (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (i : Fin L.numComponents) : ContDiff ℝ ∞ fun t => ((L.curve i t).2 : ℝ) :=
  (contMDiff_subtype_val.comp
    (contMDiff_snd.comp (L.isFramedLinkBand.contMDiff_proj i))).contDiff

/-- A component has period one. -/
lemma periodic_band_proj (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (i : Fin L.numComponents) : Periodic (L.curve i) 1 := fun t =>
  congrArg TotalSpace.proj (L.isFramedLinkBand.periodic i t)

/-- The vertically framed links over the same curves with the same order of heights wherever two
points of the curves meet are isotopic. -/
theorem IsVerticallyFramed.isIsotopic_of_order_eq [FiniteDimensional ℝ E] [T2Space F]
    (hL : L.IsVerticallyFramed) (hL' : L'.IsVerticallyFramed)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (he : ∀ i t, (L'.curve (e i) t).1 = (L.curve i t).1)
    (hord : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → (L.curve i s).2 < (L.curve j t).2 →
      (L'.curve (e i) s).2 < (L'.curve (e j) t).2) :
    L.IsIsotopic L' := by
  let w : Fin L.numComponents → ℝ × ℝ → ℝ := fun i p =>
    (1 - Real.smoothTransition p.1) * (L.curve i p.2).2 +
      Real.smoothTransition p.1 * (L'.curve (e i) p.2).2
  have hwmem : ∀ i p, w i p ∈ Ioo (0 : ℝ) 1 := fun i p =>
    (convex_Ioo (0 : ℝ) 1) (L.curve i p.2).2.2 (L'.curve (e i) p.2).2.2
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _) (by ring)
  have hτ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hw : ∀ i, ContDiff ℝ ∞ (w i) := fun i =>
    ((contDiff_const.sub hτ).mul ((L.contDiff_curve_snd i).comp contDiff_snd)).add
      (hτ.mul ((L'.contDiff_curve_snd (e i)).comp contDiff_snd))
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun i p => liftPoint I (L.curve i p.2).1 ⟨w i p, hwmem i p⟩ 1
  have hband : ∀ a, IsFramedLinkBand fun i t => Φ i (a, t) := fun a =>
    isFramedLinkBand_liftPoint L.contMDiff_curve_fst
      (fun i t => congrArg Prod.fst (L.periodic_band_proj i t))
      (hL.curveVelocity_fst_ne_zero) (fun i => (hw i).comp (contDiff_prodMk_right a))
      (fun i t => Subtype.ext
        (by simp [w, L.periodic_band_proj i t, L'.periodic_band_proj (e i) t]))
      (fun i j s t hxy hz => by
        have hz' : w i (a, s) = w j (a, t) := congrArg Subtype.val hz
        have key : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 →
            (L.curve i s).2 < (L.curve j t).2 → w i (a, s) < w j (a, t) := fun i j s t hxy hlt => by
          have h2 : ((L'.curve (e i) s).2 : ℝ) < (L'.curve (e j) t).2 := hord i j s t hxy hlt
          have h1 : ((L.curve i s).2 : ℝ) < (L.curve j t).2 := hlt
          have h0 := Real.smoothTransition.nonneg a
          simp only [w]
          rcases h0.eq_or_lt with ha | ha
          · rw [← ha]; linarith
          · nlinarith [Real.smoothTransition.le_one a]
        rcases lt_trichotomy (L.curve i s).2 (L.curve j t).2 with hlt | heq | hgt
        · exact absurd hz' (key i j s t hxy hlt).ne
        · exact L.isFramedLinkBand.injective i j s t (Prod.ext hxy heq)
        · exact absurd hz' (key j i t s hxy.symm hgt).ne')
      one_ne_zero
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (Φ i) := fun i =>
    contMDiff_liftPoint (h := fun p : ℝ × ℝ => (⟨w i p, hwmem i p⟩ : openUnitInterval))
      ((L.contMDiff_curve_fst i).comp contDiff_snd.contMDiff) (hw i) 1
  let K : ℝ → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) := fun a => ⟨_, _, hband a⟩
  have hK : ∀ a, (K a).IsVerticallyFramed := fun a i t => ⟨1, one_pos, rfl⟩
  have h0 : L.image = (K 0).image := by
    ext x
    simp only [FramedLink.mem_image]
    have hc : ∀ i t, (K 0).curve i t = L.curve i t := fun i t =>
      Prod.ext rfl (Subtype.ext (by show w i (0, t) = _; simp [w]))
    exact exists_congr fun i => exists_congr fun t => (Eq.congr_left (hc i t)).symm
  have h1 : (K 1).image = L'.image := by
    have hc : ∀ i t, (K 1).curve i t = L'.curve (e i) t := fun i t =>
      Prod.ext (he i t).symm (Subtype.ext (by show w i (1, t) = _; simp [w]))
    ext x
    simp only [FramedLink.mem_image]
    refine ⟨fun ⟨i, t, h⟩ => ⟨e i, t, (hc i t).symm.trans h⟩, fun ⟨j, t, h⟩ => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, t, (hc i t).trans h⟩
  exact .trans _ _ _ (hL.isIsotopic_of_image_eq (hK 0) h0) (.trans _ _ _
    (.rel (K 0) (K 1)
      ⟨Equiv.refl _, fun _ => false, Φ, hΦ, hband, fun _ _ => rfl, fun _ _ => rfl⟩)
    ((hK 1).isIsotopic_of_image_eq hL' h1))

end Canon.FramedLink

end
