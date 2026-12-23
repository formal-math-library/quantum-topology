import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Curves at one time in a product with the circle

A simple closed curve at one time in the product of a manifold with the circle is a framed link
with any constant non-zero framing in the direction of the circle, and an isotopy of curves is a
family of such links. A map of the first factor carries these framed points to one another.

## Main definitions

* `Canon.SimpleClosedCurve.sliceLink`

## Main results

* `Canon.SimpleClosedCurve.isSmoothFamily_slice`
* `Canon.SimpleClosedCurve.tangentMap_prodMap_id`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map of the first factor acts on tangent vectors of a product with the circle through its
differential. -/
theorem tangentMap_prodMap_id {f : M → N} {x : M} (hf : MDifferentiableAt I J f x) (z : Circle)
    (v : E) (w : EuclideanSpace ℝ (Fin 1)) :
    tangentMap (I.prod (𝓡 1)) (J.prod (𝓡 1)) (Prod.map f (id : Circle → Circle))
        ⟨(x, z), (v, w)⟩ =
      ⟨(f x, z), (mfderiv I J f x v, w)⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (I.prod (𝓡 1)) (J.prod (𝓡 1)) (Prod.map f (id : Circle → Circle)) (x, z) (v, w) = _
  rw [(hf.hasMFDerivAt.prodMap (p := (x, z)) (hasMFDerivAt_id (I := 𝓡 1) z)).mfderiv]
  simp [mfderiv_id]
  rfl

variable [IsManifold I ∞ M] {w : EuclideanSpace ℝ (Fin 1)}

/-- Smooth families of points at one time with a constant vector along the circle are smooth. -/
theorem contMDiff_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {γ : P → M}
    (hγ : ContMDiff 𝓘(ℝ, P) I ∞ γ) (τ : Circle) (w : EuclideanSpace ℝ (Fin 1)) :
    ContMDiff 𝓘(ℝ, P) (I.prod (𝓡 1)).tangent ∞
      fun p => (⟨(γ p, τ), ((0 : E), w)⟩ : TangentBundle (I.prod (𝓡 1)) (M × Circle)) :=
  (contMDiff_equivTangentBundleProd_symm (I := I) (I' := 𝓡 1) (M := M) (M' := Circle)).comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp hγ).prodMk
      (contMDiff_const (c := (⟨τ, w⟩ : TangentBundle (𝓡 1) Circle))))

/-- A curve at one time, framed along the circle, gives the bands of a framed link. -/
theorem isFramedLinkBand_slice (γ : SimpleClosedCurve I M) (τ : Circle) (hw : w ≠ 0) :
    IsFramedLinkBand fun (_ : Fin 1) (t : ℝ) =>
      (⟨(γ t, τ), ((0 : E), w)⟩ : TangentBundle (I.prod (𝓡 1)) (M × Circle)) := by
  refine ⟨fun _ => contMDiff_slice γ.contMDiff_toFun τ w, fun _ t => ?_, fun i j s t h => ?_,
    fun _ t => ?_⟩
  · exact congrArg (fun x : M => (⟨(x, τ), ((0 : E), w)⟩ : TangentBundle (I.prod (𝓡 1)) _))
      (γ.periodic t)
  · exact ⟨Subsingleton.elim i j, γ.injective_mod s t (congrArg Prod.fst h)⟩
  · have hv : curveVelocity (I.prod (𝓡 1)) (fun u => (γ u, τ)) t =
        ((mfderiv 𝓘(ℝ, ℝ) I γ.toFun t (1 : ℝ), 0) : E × EuclideanSpace ℝ (Fin 1)) := by
      show mfderiv 𝓘(ℝ, ℝ) (I.prod (𝓡 1)) (fun u => (γ u, τ)) t (1 : ℝ) = _
      rw [mfderiv_prodMk (γ.contMDiff_toFun.mdifferentiableAt (by simp)) mdifferentiableAt_const,
        mfderiv_const]
      rfl
    rw [hv]
    show LinearIndependent ℝ (M := E × EuclideanSpace ℝ (Fin 1))
      ![((mfderiv 𝓘(ℝ, ℝ) I γ.toFun t (1 : ℝ), 0) : E × EuclideanSpace ℝ (Fin 1)), ((0 : E), w)]
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_zero] at h2
    exact ⟨(smul_eq_zero.1 h1).resolve_right (γ.immersion t),
      (smul_eq_zero.1 h2).resolve_right hw⟩

/-- A curve at the time `τ` in the product with the circle, framed by `w` along the circle. -/
def sliceLink (γ : SimpleClosedCurve I M) (τ : Circle) (hw : w ≠ 0) :
    FramedLink (I.prod (𝓡 1)) (M × Circle) :=
  ⟨1, _, γ.isFramedLinkBand_slice τ hw⟩

/-- The framed points of a curve at one time. -/
theorem support_sliceLink (γ : SimpleClosedCurve I M) (τ : Circle) (hw : w ≠ 0) :
    (γ.sliceLink τ hw).support = (fun x : M =>
      (⟨(x, τ), ((0 : E), w)⟩ : TangentBundle (I.prod (𝓡 1)) (M × Circle))) '' γ.range := by
  refine (iUnion_const (ι := Fin 1) (Set.range fun t : ℝ =>
    (⟨(γ t, τ), ((0 : E), w)⟩ : TangentBundle (I.prod (𝓡 1)) (M × Circle)))).trans ?_
  exact Set.range_comp (fun x : M =>
    (⟨(x, τ), ((0 : E), w)⟩ : TangentBundle (I.prod (𝓡 1)) (M × Circle))) γ.toFun

/-- An isotopy of curves at one time is a family of framed links. -/
theorem isSmoothFamily_slice {Φ : ℝ → SimpleClosedCurve I M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ p.1 p.2) (τ : Circle)
    (hw : w ≠ 0) :
    FramedLink.IsSmoothFamily fun (_ : Fin 1) (p : ℝ × ℝ) =>
      (⟨(Φ p.1 p.2, τ), ((0 : E), w)⟩ : TangentBundle (I.prod (𝓡 1)) (M × Circle)) := by
  refine ⟨fun _ => contMDiff_slice ?_ τ w, fun s => (Φ s).isFramedLinkBand_slice τ hw⟩
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

end Canon.SimpleClosedCurve

end
