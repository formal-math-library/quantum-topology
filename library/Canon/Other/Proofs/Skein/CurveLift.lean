import Canon.Other.Proofs.Skein.Curves
import Canon.Other.Proofs.Skein.Stack

/-!
# Diagrams without crossings as framed links in the thickening

A simple closed curve, or a simple diagram, on `F` is regarded as a framed link in the thickening
`F × (0, 1)` by placing it at the middle height with the vertical framing.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The middle height `1/2` of the thickening. -/
def middleHeight : openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

namespace SimpleClosedCurve

/-- The framed point of the flat lift at the parameter `t`: the point of the curve at the middle
height, with the vertical unit vector. -/
def flatBand (γ : SimpleClosedCurve I F) (t : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
  (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
    (⟨γ t, 0⟩, ⟨middleHeight, (1 : ℝ)⟩)

variable [IsManifold I ∞ F]

theorem contMDiff_flatBand (γ : SimpleClosedCurve I F) :
    ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)).tangent ∞ γ.flatBand :=
  contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : F → Type _)).comp
      γ.contMDiff_toFun).prodMk contMDiff_const)

omit [IsManifold I ∞ F] in
theorem periodic_flatBand (γ : SimpleClosedCurve I F) : Function.Periodic γ.flatBand 1 := fun t =>
  congrArg (fun x : F => (equivTangentBundleProd I F 𝓘(ℝ) openUnitInterval).symm
    (⟨x, 0⟩, ⟨middleHeight, (1 : ℝ)⟩)) (γ.periodic t)

omit [IsManifold I ∞ F] in
theorem linearIndependent_flatBand (γ : SimpleClosedCurve I F) (t : ℝ) :
    LinearIndependent ℝ ![curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ.flatBand u).proj) t,
      (γ.flatBand t).2] := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ.toFun t :=
    γ.contMDiff_toFun.mdifferentiableAt (by simp)
  have hv : curveVelocity (I.prod 𝓘(ℝ)) (fun u => (γ.flatBand u).proj) t
      = ((mfderiv 𝓘(ℝ, ℝ) I γ.toFun t (1 : ℝ), (0 : ℝ)) : E × ℝ) := by
    show mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ)) (fun u => (γ u, middleHeight)) t (1 : ℝ) = _
    rw [mfderiv_prodMk hd mdifferentiableAt_const, mfderiv_const]
    rfl
  rw [hv]
  show LinearIndependent ℝ (M := E × ℝ)
    ![((mfderiv 𝓘(ℝ, ℝ) I γ.toFun t (1 : ℝ), (0 : ℝ)) : E × ℝ), ((0 : E), (1 : ℝ))]
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero] at h1
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_add,
    Prod.snd_zero] at h2
  exact ⟨(smul_eq_zero.1 h1).resolve_right (γ.immersion t), h2⟩

end SimpleClosedCurve

variable [IsManifold I ∞ F]

/-- Flat lifts of pairwise disjoint simple closed curves form a framed link band. -/
theorem isFramedLinkBand_flatBand {n : ℕ} (c : Fin n → SimpleClosedCurve I F)
    (h : Pairwise fun i j => Disjoint (c i).range (c j).range) :
    IsFramedLinkBand fun i => (c i).flatBand := by
  refine ⟨fun i => (c i).contMDiff_flatBand, fun i => (c i).periodic_flatBand,
    fun i j s t hst => ?_, fun i t => (c i).linearIndependent_flatBand t⟩
  have hst' : c i s = c j t := congrArg Prod.fst hst
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (h hij) ⟨s, rfl⟩ ⟨t, hst'.symm⟩
  exact ⟨rfl, (c i).injective_mod s t hst'⟩

/-- A simple closed curve as a framed knot in the thickening: at height `1/2`, with the vertical
framing.


-/
def SimpleClosedCurve.flatLift (γ : SimpleClosedCurve I F) :
    FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) where
  numComponents := 1
  band _ := γ.flatBand
  isFramedLinkBand := isFramedLinkBand_flatBand (fun _ : Fin 1 => γ)
    fun i j h => absurd (Subsingleton.elim i j) h

/-- A simple diagram as a framed link in the thickening: at height `1/2`, with the vertical
framing in the sense of Bonahon and Wong, everywhere parallel to the interval factor.


-/
def SimpleDiagram.flatLift (D : SimpleDiagram I F) :
    FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) where
  numComponents := D.numComponents
  band i := (D.component i).flatBand
  isFramedLinkBand := isFramedLinkBand_flatBand D.component D.disjoint

end Canon
