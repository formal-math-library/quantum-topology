import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FamilyFraming
import Canon.Other.Proofs.Skein.IntervalBundle

/-!
# Framed lifts of simple diagrams exist

In an interval bundle over a surface the zero section is an immersion into a three-manifold, so
the images of the curves of a simple diagram carry framings.
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- An interval bundle over a surface with a point is three-dimensional. -/
theorem IsIntervalBundleWithZeroSection.finrank_eq [FiniteDimensional ℝ E] {p : M → F}
    {s : F → M} (h : IsIntervalBundleWithZeroSection I J p s) (x : F) :
    finrank ℝ E' = finrank ℝ E + 1 := by
  obtain ⟨hp, -, hps, htriv⟩ := h
  obtain ⟨U, e, hx, -, -⟩ := htriv x
  have hsx : p (s x) ∈ U := by rw [hps]; exact hx
  let L := e.mfderivToContinuousLinearEquiv (by simp) ⟨s x, hsx⟩
  have hL : finrank ℝ E' = finrank ℝ (E × ℝ) := L.toLinearEquiv.finrank_eq
  simp [hL]

/-- The zero section of an interval bundle sends nonzero tangent vectors to nonzero ones. -/
theorem IsIntervalBundleWithZeroSection.mfderiv_section_ne_zero {p : M → F} {s : F → M}
    (h : IsIntervalBundleWithZeroSection I J p s) (x : F) {v : E} (hv : v ≠ 0) :
    mfderiv I J s x v ≠ 0 := by
  obtain ⟨hp, hs, hps, -⟩ := h
  intro h0
  have hc := mfderiv_comp (I := I) (I' := J) (I'' := I) x
    (hp.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp) (x := x))
  rw [show p ∘ s = id from funext hps, mfderiv_id] at hc
  have := congrArg (fun L => L v) hc
  exact hv (this.trans ((congrArg (mfderiv J I p (s x)) h0).trans (map_zero _)))

/-- In an interval bundle over a surface every simple diagram has a framed lift. -/
theorem SimpleDiagram.exists_isFramedLift [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold J ∞ M] (hE : finrank ℝ E = 2) {p : M → F} {s : F → M}
    (h : IsIntervalBundleWithZeroSection I J p s) (D : SimpleDiagram I F) :
    ∃ L : FramedLink J M, D.IsFramedLift s L := by
  have hlift : ∀ i, ∃ b : ℝ → TangentBundle J M, ContMDiff 𝓘(ℝ) J.tangent ∞ b ∧
      Periodic b 1 ∧ (∀ t, (b t).proj = s (D.component i t)) ∧
      ∀ t, LinearIndependent ℝ ![curveVelocity J (fun u => (b u).proj) t, (b t).2] := by
    intro i
    set γ := D.component i
    set c : ℝ → M := fun t => s (γ t)
    have hc : ContMDiff 𝓘(ℝ) J ∞ c := h.choose_spec.1.comp γ.contMDiff_toFun
    have hcper : Periodic c 1 := fun t => congrArg s (γ.periodic t)
    have hne : ∀ t, curveVelocity J c t ≠ 0 := fun t => by
      rw [curveVelocity, show c = s ∘ γ.toFun from rfl, mfderiv_comp t
        (h.choose_spec.1.mdifferentiableAt (by simp))
        (γ.contMDiff_toFun.mdifferentiableAt (by simp))]
      exact h.mfderiv_section_ne_zero _ (γ.immersion t)
    let b₀ : ℝ × ℝ → TangentBundle J M := fun q => ⟨c q.2, 0⟩
    have hb₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ b₀ :=
      (contMDiff_zeroSection ℝ (TangentSpace J : M → Type _)).comp
        (hc.comp contDiff_snd.contMDiff)
    have hE' : finrank ℝ E' = 3 := by rw [h.finrank_eq (γ 0), hE]
    obtain ⟨b, hb, hper, hproj, hind⟩ := Skein.exists_framing hE' hb₀
      (fun _ t => congrArg (fun x : M => (⟨x, 0⟩ : TangentBundle J M)) (hcper t))
      (s₀ := 0) hne
    have hcur : (fun u => (b (0, u)).proj) = c := funext fun u => hproj _
    refine ⟨fun t => b (0, t), hb.comp (contDiff_const.prodMk contDiff_id).contMDiff, hper 0,
      fun t => hproj _, fun t => ?_⟩
    rw [hcur]
    have hi := hind _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [hcur] at hi
    have hb2 : b (0, t) = b (0, Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      simpa using ((hper 0).int_mul ⌊t⌋) (Int.fract t)
    have hv : (curveVelocity J c t : E') = curveVelocity J c (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      exact Skein.curveVelocity_add_intCast hc hcper _ _
    have hw : ((b (0, t)).2 : E') = (b (0, Int.fract t)).2 :=
      congrArg (fun z : TangentBundle J M => (z.2 : E')) hb2
    show LinearIndependent ℝ (M := E') ![(curveVelocity J c t : E'), ((b (0, t)).2 : E')]
    rw [hv, hw]
    exact hi
  choose b hb hper hproj hind using hlift
  refine ⟨⟨D.numComponents, b, hb, hper, fun i j u t e => ?_, hind⟩, ⟨p, h⟩, Equiv.refl _,
    hproj⟩
  rw [hproj, hproj] at e
  have e' : D.component i u = D.component j t :=
    (LeftInverse.injective h.choose_spec.2.1) e
  obtain rfl : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (D.disjoint hij) ⟨u, rfl⟩ ⟨t, e'.symm⟩
  exact ⟨rfl, (D.component i).injective_mod u t e'⟩

end Canon
