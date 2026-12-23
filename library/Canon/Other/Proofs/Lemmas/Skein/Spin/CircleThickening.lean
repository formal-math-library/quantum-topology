import Canon.Other.Proofs.Lemmas.Skein.Spin.SimpleCurveSign
import Canon.Other.Proofs.Lemmas.Skein.Torus.AngleLink
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Frame

/-!
# The thickened surface in the product with the circle

The thickened surface lies in `F × S¹` as the complement of one time. A vertically framed knot is
isotopic there to the same knot with any field transverse to its shadow as framing; for a flat
simple curve this is the curve at one time.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Function Bundle

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The thickened surface in the product with the circle, with the middle height at time zero. -/
def circlePush (p : F × openUnitInterval) : F × Circle := (p.1, turnExp ((p.2 : ℝ) - 1 / 2))

lemma contMDiff_circlePush :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod (𝓡 1)) ∞ (circlePush (F := F)) :=
  contMDiff_fst.prodMk (contMDiff_turnExp.comp
    (((contDiff_id.sub contDiff_const).contMDiff).comp (contMDiff_subtype_val.comp contMDiff_snd)))

omit [TopologicalSpace F] in
lemma injective_circlePush : Injective (circlePush (F := F)) := by
  intro p q h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨k, hk⟩ := turnExp_eq_turnExp.1 h2
  have hp := p.2.2
  have hq := q.2.2
  simp only [openUnitInterval, TopologicalSpace.Opens.mem_mk, Set.mem_Ioo] at hp hq
  have h3 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
  have h4 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  norm_cast at h3 h4
  obtain rfl : k = 0 := by omega
  exact Prod.ext h1 (Subtype.ext (by simpa using hk))

lemma mfderiv_circlePush (p : F × openUnitInterval) (u : E) (a : ℝ) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod (𝓡 1)) circlePush p ((u, a) : E × ℝ) =
      ((u, a • mfderiv 𝓘(ℝ) (𝓡 1) turnExp ((p.2 : ℝ) - 1 / 2) (1 : ℝ)) :
        E × EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨x, h⟩ := p
  have hs : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => r - 1 / 2) (h : ℝ) :=
    (differentiableAt_id.sub_const _).mdifferentiableAt
  have hv : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) h :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ) (𝓡 1) turnExp ((h : ℝ) - 1 / 2) :=
    contMDiff_turnExp.mdifferentiableAt (by simp)
  show mfderiv (I.prod 𝓘(ℝ)) (I.prod (𝓡 1))
    (Prod.map id (turnExp ∘ (fun r : ℝ => r - 1 / 2) ∘ Subtype.val)) (x, h) ((u, a) : E × ℝ) = _
  rw [mfderiv_prodMap mdifferentiableAt_id (he.comp h (hs.comp h hv)), mfderiv_id]
  refine Prod.ext rfl ?_
  show mfderiv 𝓘(ℝ) (𝓡 1) (turnExp ∘ (fun r : ℝ => r - 1 / 2) ∘ Subtype.val) h a = _
  rw [mfderiv_comp h he (hs.comp h hv), mfderiv_comp h hs hv, Torus.differential_height]
  show mfderiv 𝓘(ℝ) (𝓡 1) turnExp ((h : ℝ) - 1 / 2)
    (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun r : ℝ => r - 1 / 2) (h : ℝ) a) = _
  have hd : fderiv ℝ (fun r : ℝ => r - 1 / 2) (h : ℝ) a = a • (1 : ℝ) := by simp
  rw [mfderiv_eq_fderiv]
  exact (congrArg (mfderiv 𝓘(ℝ) (𝓡 1) turnExp ((h : ℝ) - 1 / 2)) hd).trans
    (map_smul (mfderiv 𝓘(ℝ) (𝓡 1) turnExp ((h : ℝ) - 1 / 2)) a (1 : ℝ))

lemma injective_mfderiv_circlePush (p : F × openUnitInterval) :
    Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod (𝓡 1)) circlePush p) := by
  rintro ⟨u, a⟩ ⟨u', a'⟩ h
  rw [mfderiv_circlePush p u a, mfderiv_circlePush p u' a'] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext h1 (smul_left_injective ℝ (fun h0 => one_ne_zero (α := ℝ) ?_) h2)
  exact mfderiv_turnExp_injective _ (h0.trans (map_zero _).symm)

variable [IsManifold I ∞ F]

/-- A vertically framed knot in the product with the circle is isotopic to the same knot framed
by a horizontal field transverse to its shadow. -/
theorem isIsotopic_circlePush_liftPoint [FiniteDimensional ℝ E] {γ : ℝ → F}
    {η : ℝ → openUnitInterval}
    (hb : IsFramedLinkBand fun (_ : Fin 1) t => liftPoint I (γ t) (η t) 1)
    {W : ℝ → TangentBundle I F} {β : ℝ → ℝ} (hk : IsHorizontalKnot W β)
    (hproj : ∀ t, (W t).proj = γ t) (hβ : ∀ t, β t = (η t : ℝ) - 1 / 2)
    (hind : ∀ t, LinearIndependent ℝ ![curveVelocity I γ t, (W t).2]) :
    ((⟨1, fun _ t => liftPoint I (γ t) (η t) 1, hb⟩ :
        FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)).map contMDiff_circlePush
      injective_circlePush (injective_mfderiv_circlePush (I := I))).IsIsotopic hk.knot := by
  set a := Real.smoothTransition
  let e : ℝ → TangentBundle (𝓡 1) Circle := fun x =>
    tangentMap 𝓘(ℝ) (𝓡 1) turnExp ⟨x, (1 : ℝ)⟩
  have hes : ContMDiff 𝓘(ℝ) (𝓡 1).tangent ∞ e :=
    (contMDiff_turnExp.contMDiff_tangentMap (m := ∞) (by simp)).comp
      ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ)) (n := ∞)).comp
        (contDiff_id.prodMk (contDiff_const (c := (1 : ℝ)))).contMDiff)
  have hene : ∀ x, ((e x).2 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun x h =>
    one_ne_zero (α := ℝ) (mfderiv_turnExp_injective x
      ((show mfderiv 𝓘(ℝ) (𝓡 1) turnExp x (1 : ℝ) = _ from h).trans (map_zero _).symm))
  let band : ℝ × ℝ → TangentBundle (I.prod (𝓡 1)) (F × Circle) := fun p =>
    (equivTangentBundleProd I F (𝓡 1) Circle).symm
      (⟨(W p.2).proj, a p.1 • (W p.2).2⟩, ⟨turnExp (β p.2), (1 - a p.1) • (e (β p.2)).2⟩)
  have hband : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod (𝓡 1)).tangent ∞ band :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_smul_field (hk.smooth.comp contDiff_snd.contMDiff)
        (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk
      (contMDiff_smul_field (F := fun p : ℝ × ℝ => e (β p.2))
        (hes.comp (hk.smooth_time.comp contDiff_snd).contMDiff)
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst))))
  have hzero : ∀ t, band (0, t) =
      tangentMap (I.prod 𝓘(ℝ)) (I.prod (𝓡 1)) circlePush (liftPoint I (γ t) (η t) 1) :=
      fun t => by
    simp only [band, a, Real.smoothTransition.zero, zero_smul, sub_zero, one_smul]
    refine TotalSpace.ext (Prod.ext (hproj t) ?_) (heq_of_eq ?_)
    · show turnExp (β t) = turnExp ((η t : ℝ) - 1 / 2)
      rw [hβ]
    · show ((0 : E), (e (β t)).2) =
        mfderiv (I.prod 𝓘(ℝ)) (I.prod (𝓡 1)) circlePush (γ t, η t) ((0 : E), (1 : ℝ))
      rw [mfderiv_circlePush, one_smul, hβ]
      rfl
  have hone : ∀ t, band (1, t) = horizontalBand W β t := fun t => by
    simp only [band, a, Real.smoothTransition.one, one_smul, sub_self, zero_smul]
    rfl
  have hmem : ∀ s, IsFramedLinkBand fun (_ : Fin 1) t => band (s, t) := by
    refine fun s => ⟨fun _ => hband.comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun _ t => ?_, fun i j u t hut => ?_, fun _ t => ?_⟩
    · obtain ⟨k, hkt⟩ := hk.shift t
      have hz : e (β (t + 1)) = e (β t) := by
        rw [hkt]
        refine TotalSpace.ext (turnExp_eq_turnExp.2 ⟨k, rfl⟩) (heq_of_eq ?_)
        exact curveVelocity_add_intCast (I := 𝓡 1) contMDiff_turnExp
          (fun x => turnExp_eq_turnExp.2 ⟨1, by simp⟩) (β t) k
      exact congrArg (fun q : TangentBundle I F × TangentBundle (𝓡 1) Circle =>
        (equivTangentBundleProd I F (𝓡 1) Circle).symm
          (⟨q.1.proj, a s • q.1.2⟩, ⟨q.2.proj, (1 - a s) • q.2.2⟩))
        (a₁ := (W (t + 1), e (β (t + 1)))) (a₂ := (W t, e (β t))) (Prod.ext (hk.periodic t) hz)
    · exact hk.isFramedLinkBand.injective i j u t hut
    · rw [show curveVelocity (I.prod (𝓡 1)) (fun v => (band (s, v)).proj) t = _ from
        curveVelocity_horizontalBand hk.smooth hk.smooth_time t]
      refine LinearIndependent.pair_iff.2 fun x y h => ?_
      let U : E := curveVelocity I γ t
      let V : E := (W t).2
      let d : EuclideanSpace ℝ (Fin 1) := (e (β t)).2
      rw [show (fun v => (W v).proj) = γ from funext hproj] at h
      have h' : x • (U, deriv β t • d) + y • (a s • V, (1 - a s) • d) = 0 := h
      have h1 : x • U + (y * a s) • V = 0 := by
        rw [mul_smul]
        exact congrArg Prod.fst h'
      obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 (hind t) _ _ h1
      have h2 : (y * (1 - a s)) • d = 0 := by
        rw [mul_smul]
        simpa [hx] using congrArg Prod.snd h'
      exact ⟨hx, by linarith [(smul_eq_zero.1 h2).resolve_right (hene _)]⟩
  exact .rel _ _ ⟨Equiv.refl _, fun _ => false, fun _ => band, fun _ => hband, hmem,
    fun _ t => hzero t, fun _ t => hone t⟩

/-- A flat simple curve in the product with the circle is isotopic to the curve at one time
framed by a transverse field. -/
theorem isIsotopic_circlePush_flatLift [FiniteDimensional ℝ E] (γ : SimpleClosedCurve I F)
    {W : ℝ → TangentBundle I F} (hW : ContMDiff 𝓘(ℝ) I.tangent ∞ W) (hper : Periodic W 1)
    (hproj : ∀ t, (W t).proj = γ t) (hind : ∀ t, LinearIndependent ℝ ![γ.velocity t, (W t).2]) :
    (γ.flatLift.map contMDiff_circlePush injective_circlePush
        (injective_mfderiv_circlePush (I := I))).IsIsotopic
      (isHorizontalKnot_transverse γ hW hper hproj hind).knot :=
  isIsotopic_circlePush_liftPoint (η := fun _ => middleHeight)
    γ.flatLift.isFramedLinkBand (isHorizontalKnot_transverse γ hW hper hproj hind) hproj
    (fun _ => by norm_num [middleHeight]) hind

end Canon.Skein

end
