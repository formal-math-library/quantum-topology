import Mathlib.Analysis.Calculus.Deriv.Comp
import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceLink

/-!
# Every framed link in the thickened torus lifts to space

The angles of a component have smooth lifts, and its framing has smooth angle coordinates, read
from the complex coordinates of the two circles.
-/

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate
open Real Set

namespace Canon.Skein.Torus

/-- A smooth loop of the circle has a smooth lift, periodic up to whole turns. -/
lemma exists_smooth_angle {c : ℝ → Circle} (hc : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ c)
    (hper : Function.Periodic c 1) :
    ∃ (θ : ℝ → ℝ) (m : ℤ), ContDiff ℝ ∞ θ ∧ (∀ t, Circle.exp (θ t) = c t) ∧
      ∀ t, θ (t + 1) = θ t + m * (2 * π) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  obtain ⟨θ, hθc, hθ⟩ := exists_continuous_circleExp_lift hc.continuous
  have hcs : ContDiff ℝ ∞ fun t => (c t : ℂ) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hc)
  have hL : ContDiff ℝ ∞ fun t => (θ t : ℂ) * Complex.I :=
    contDiff_of_exp_eq (by fun_prop) hcs fun t => by rw [← hθ t, Circle.coe_exp]
  have hdiff : ∀ t, ∃ m : ℤ, θ (t + 1) - θ t = m * (2 * π) := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hθ (t + 1)).trans ((hper t).trans (hθ t).symm))
    exact ⟨m, by linarith⟩
  obtain ⟨m, hm⟩ := hdiff 0
  refine ⟨θ, m, by simpa [Function.comp_def] using Complex.imCLM.contDiff.comp hL, hθ, fun t => ?_⟩
  have := eq_of_forall_mem_two_pi_multiples (f := fun t => θ (t + 1) - θ t) (by fun_prop) hdiff t 0
  linarith

/-- The first or the second complex coordinate of the torus. -/
def complexCoord (k : Fin 2) (z : Torus) : ℂ := if k = 0 then (z.1 : ℂ) else (z.2 : ℂ)

lemma contMDiff_complexCoord (k : Fin 2) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ (complexCoord k) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  unfold complexCoord
  split_ifs
  · exact contMDiff_coe_sphere.comp contMDiff_fst
  · exact contMDiff_coe_sphere.comp contMDiff_snd

/-- The rate of change of a complex coordinate along a tangent vector of the torus. -/
def coordRate (k : Fin 2) (p : TangentBundle ((𝓡 1).prod (𝓡 1)) Torus) : ℂ :=
  (tangentMap ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (complexCoord k) p).2

/-- A vector of the plane of angles is read off its image in the torus by the complex
coordinates. -/
lemma im_conj_mul_mfderiv (k : Fin 2) (y w : ℝ × ℝ) :
    (conj (complexCoord k (angleMap 1 y)) *
      coordRate k ⟨angleMap 1 y,
        differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) y w⟩).im =
      ![w.1, w.2] k := by
  set π' : (ℝ × ℝ) →L[ℝ] ℝ :=
    if k = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  have he : complexCoord k ∘ angleMap 1 = fun x => Complex.exp ((π' x : ℂ) * Complex.I) := by
    funext x
    simp only [Function.comp_apply, complexCoord, π']
    split_ifs <;> simp [angleMap, Circle.coe_exp]
  have hd : HasFDerivAt (fun x => Complex.exp ((π' x : ℂ) * Complex.I))
      (Complex.exp ((π' y : ℂ) * Complex.I) • Complex.I • Complex.ofRealCLM.comp π') y :=
    (((Complex.ofRealCLM.comp π').hasFDerivAt (x := y)).mul_const Complex.I).cexp
  have h := mfderiv_comp y ((contMDiff_complexCoord k).mdifferentiableAt (by simp))
    ((contMDiff_angleMap 1).mdifferentiableAt (by simp))
  rw [he] at h
  have h' : fderiv ℝ (fun x => Complex.exp ((π' x : ℂ) * Complex.I)) y w =
      coordRate k ⟨angleMap 1 y,
        differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) y w⟩ := by
    rw [← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun h w
  have hz : complexCoord k (angleMap 1 y) = Complex.exp ((π' y : ℂ) * Complex.I) := congrFun he y
  rw [← h', hd.fderiv, hz]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  rw [ ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  fin_cases k <;> simp [π']

/-- The framed point with its vector sent to the real line along the height. -/
lemma tangentMap_height
    (p : TangentBundle (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    (tangentMap 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ)
      (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval p).2).2 = p.2.2 :=
  DFunLike.congr_fun (differential_height p.1.2) p.2.2

/-- Every framed link in the thickened torus is the link of some lifts to space. -/
theorem exists_isSpaceLink
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) :
    ∃ (V F : Fin L.numComponents → ℝ → (ℝ × ℝ) × ℝ) (h : IsSpaceLink V F), h.link = L := by
  have hγ : ∀ i, ContMDiff 𝓘(ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ∞ fun t => (L.band i t).proj :=
    fun i => L.isFramedLinkBand.contMDiff_proj i
  have hper : ∀ i t, L.band i (t + 1) = L.band i t := fun i => L.isFramedLinkBand.periodic i
  choose θ₁ m₁ hθ₁ e₁ p₁ using fun i => exists_smooth_angle
    (c := fun t => (L.band i t).proj.1.1) (contMDiff_fst.comp (contMDiff_fst.comp (hγ i)))
    (fun t => by simp only [hper])
  choose θ₂ m₂ hθ₂ e₂ p₂ using fun i => exists_smooth_angle
    (c := fun t => (L.band i t).proj.1.2) (contMDiff_snd.comp (contMDiff_fst.comp (hγ i)))
    (fun t => by simp only [hper])
  set V : Fin L.numComponents → ℝ → (ℝ × ℝ) × ℝ := fun i t =>
    ((θ₁ i t, θ₂ i t), ((L.band i t).proj.2 : ℝ))
  have hang : ∀ i t, angleMap 1 (V i t).1 = (L.band i t).proj.1 := fun i t => by
    simp only [V, angleMap, Prod.fst_one, Prod.snd_one, one_mul, e₁, e₂]
  set T := fun i t => tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod (𝓡 1))
    (Prod.fst : Torus × openUnitInterval → Torus) (L.band i t)
  set G : Fin L.numComponents → Fin 2 → ℝ → ℝ := fun i k t =>
    (conj (complexCoord k (T i t).1) * coordRate k (T i t)).im
  set F : Fin L.numComponents → ℝ → (ℝ × ℝ) × ℝ := fun i t =>
    ((G i 0 t, G i 1 t), (L.band i t).2.2)
  have hF : ∀ i t, spacePoint (V i t) (F i t) = L.band i t := fun i t => by
    obtain ⟨w, hw⟩ := (differential_angleMap_bijective (angleMap 1 (V i t).1)).surjective
      (show EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) from (L.band i t).2.1)
    rw [← differential_angleMap_eq] at hw
    have hG : ∀ k, G i k t = ![w.1, w.2] k := fun k => by
      rw [← im_conj_mul_mfderiv k (V i t).1 w, hw, hang i t]
      simp only [G, T, tangentMap, mfderiv_fst]
      rfl
    refine Bundle.TotalSpace.ext (Prod.ext (hang i t) (toHeight_coe _))
      (heq_of_eq (Prod.ext ?_ rfl))
    show differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t).1 (G i 0 t, G i 1 t) = _
    rw [hG 0, hG 1]
    exact hw
  have hh : ∀ i, ContDiff ℝ ∞ fun t => ((L.band i t).proj.2 : ℝ) := fun i =>
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp (contMDiff_snd.comp (hγ i)))
  have hsnd : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {g : ℝ → TangentBundle 𝓘(ℝ, E') E'},
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, E').tangent ∞ g → ContDiff ℝ ∞ fun t => (g t).2 :=
        fun {_} _ _ {g} hg => by
    have h := contMDiff_snd_tangentBundle_modelSpace (I := 𝓘(ℝ, _)) (n := ∞) _ |>.comp hg
    exact contMDiff_iff_contDiff.1 h
  have hG : ∀ i k, ContDiff ℝ ∞ (G i k) := fun i k => by
    have hT : ContMDiff 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)).tangent ∞ (T i) :=
      (contMDiff_fst.contMDiff_tangentMap (m := ∞) (n := ∞) (by simp)).comp
        (L.isFramedLinkBand.smooth i)
    have h1 : ContDiff ℝ ∞ fun t => complexCoord k (T i t).1 :=
      contMDiff_iff_contDiff.1 ((contMDiff_complexCoord k).comp
        ((Bundle.contMDiff_proj (TangentSpace ((𝓡 1).prod (𝓡 1)) : Torus → Type _)).comp hT))
    have h2 := hsnd
      (((contMDiff_complexCoord k).contMDiff_tangentMap (m := ∞) (n := ∞) (by simp)).comp hT)
    exact Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp h1).mul h2)
  have hc : ∀ i, ContDiff ℝ ∞ fun t => (L.band i t).2.2 := fun i => by
    have h := hsnd (((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := openUnitInterval)
      (n := ∞)).contMDiff_tangentMap (m := ∞) (n := ∞) (by simp)).comp
        (fun t => (contMDiff_equivTangentBundleProd.comp (L.isFramedLinkBand.smooth i) t).snd))
    simpa only [Function.comp_def, tangentMap_height] using h
  have hw : ∀ i, (((m₁ i : ℝ) * (2 * π), (m₂ i : ℝ) * (2 * π)), (0 : ℝ)) ∈ periods :=
    fun i => ⟨rfl, m₁ i, m₂ i, rfl⟩
  have hVper : ∀ i t, V i (t + 1) = V i t + (((m₁ i : ℝ) * (2 * π), (m₂ i : ℝ) * (2 * π)), 0) :=
    fun i t => by simp [V, p₁, p₂, hper i t]
  refine ⟨V, F, ⟨fun i => ((hθ₁ i).prodMk (hθ₂ i)).prodMk (hh i),
    fun i => ((hG i 0).prodMk (hG i 1)).prodMk (hc i), fun i t => (L.band i t).proj.2.2,
    fun i => ⟨_, hw i, hVper i⟩, fun i t => ?_, fun i j s t h => ?_, fun i t => ?_⟩, ?_⟩
  · let q := fun (k : Fin 2)
        (b : TangentBundle (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) =>
      (conj (complexCoord k b.1.1) * coordRate k (tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
        ((𝓡 1).prod (𝓡 1)) Prod.fst b)).im
    exact congrArg (fun b : TangentBundle (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (Torus × openUnitInterval) => (((q 0 b, q 1 b), b.2.2) : (ℝ × ℝ) × ℝ)) (hper i t)
  · obtain ⟨h1, h2⟩ := sub_mem_periods_iff.1 h
    refine L.isFramedLinkBand.injective i j s t (Prod.ext ?_ (Subtype.ext h2))
    rw [← hang i s, ← hang j t, h1]
  · have h := L.isFramedLinkBand.independent i t
    rw [show (fun u => (L.band i u).proj) = fun u => (spacePoint (V i u) (F i u)).proj from
      funext fun u => by rw [hF], curveVelocity_spacePoint (((hθ₁ i).prodMk (hθ₂ i)).prodMk (hh i))
        (fun u => (L.band i u).proj.2.2), ← hF i t] at h
    let D : (ℝ × ℝ) × ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ :=
      (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) (V i t).1).toLinearMap.prodMap
        LinearMap.id
    refine LinearIndependent.of_comp D ?_
    rw [show (D : _ → _) ∘ ![deriv (V i) t, F i t] = ![D (deriv (V i) t), D (F i t)] from
      funext fun j => by fin_cases j <;> rfl]
    exact h
  · show (⟨_, fun i t => spacePoint (V i t) (F i t), _⟩ :
      FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval)) = L
    obtain ⟨n, band, hb⟩ := L
    congr 1
    funext i t
    exact hF i t

end Canon.Skein.Torus
