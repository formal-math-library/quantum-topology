import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.AngleChange
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnValue

/-!
# The half turns of the framing of a link over a surface

Along a band with immersed shadow the doubled angle of the framing against the fibre is a path in
the circle. Its number of turns counts the half turns of the framing. It is additive, does not
depend on the direction, is a whole number when the angles at the ends agree, and is kept by
families of bands with immersed shadows which keep the angles at the ends.
-/

noncomputable section

open Bundle Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {w : TurnForms o}
  {P Q : ℝ → TangentBundle J M} {a b c t : ℝ}

variable (J) in
/-- The velocity of the second variable, as a tangent vector. -/
def velocityPoint (g : ℝ × ℝ → M) (q : ℝ × ℝ) : TangentBundle J M :=
  ⟨g q, curveVelocity J (fun u => g (q.1, u)) q.2⟩

omit [FiniteDimensional ℝ E'] in
/-- The velocity of the second variable is continuous. -/
lemma continuousAt_velocityPoint {g : ℝ × ℝ → M} {q₀ : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J ∞ g q₀) : ContinuousAt (velocityPoint J g) q₀ := by
  refine (FiberBundle.continuousAt_totalSpace E' _).2 ⟨hg.continuousAt, ?_⟩
  have hD : ContinuousAt (inTangentCoordinates 𝓘(ℝ, ℝ × ℝ) J id g (mfderiv 𝓘(ℝ, ℝ × ℝ) J g) q₀)
      q₀ := (hg.mfderiv_const (m := 0) (by simp)).continuousAt
  refine (hD.clm_apply (continuousAt_const (y := ((0, 1) : ℝ × ℝ)))).congr ?_
  filter_upwards [eventually_inTangentCoordinates_eq (I := 𝓘(ℝ, ℝ × ℝ)) (J := J) hg.continuousAt,
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hg.of_le (by simp))] with q hq hd
  rw [hq]
  have hc : curveVelocity J (fun u => g (q.1, u)) q.2 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) J g q (0, 1) := by
    have hu : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (q.1, u)) q.2 :=
      (contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiableAt (n := 1) (by simp)
    have hf : HasFDerivAt (fun u : ℝ => (q.1, u)) (ContinuousLinearMap.inr ℝ ℝ ℝ) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    refine (DFunLike.congr_fun (mfderiv_comp q.2 (f := fun u : ℝ => (q.1, u))
      ((hd : ContMDiffAt _ _ _ _ _).mdifferentiableAt one_ne_zero) hu) (1 : ℝ)).trans ?_
    show mfderiv 𝓘(ℝ, ℝ × ℝ) J g q (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (q.1, u)) q.2 1) = _
    rw [hf.hasMFDerivAt.mfderiv]
    rfl
  show tangentCoordChange J (g q) (g q₀) (g q) (mfderiv 𝓘(ℝ, ℝ × ℝ) J g q
      (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) q₀ q q ((0 : ℝ), (1 : ℝ)))) =
    tangentCoordChange J (g q) (g q₀) (g q) (curveVelocity J (fun u => g (q.1, u)) q.2)
  rw [hc]
  simp [tangentCoordChange]

variable (I) in
/-- A band at a time whose shadow moves there. -/
structure IsShadowBandAt (p : M → F) (P : ℝ → TangentBundle J M) (t : ℝ) : Prop where
  band : IsBandAt P t
  shadow : differential J I p (P t).proj (curveVelocity J (fun u => (P u).proj) t) ≠ 0

variable (I) in
/-- The doubled angle of a band at a time against the fibre. -/
def bandTurn (w : TurnForms o) (p : M → F) (P : ℝ → TangentBundle J M) (t : ℝ) : Circle :=
  turnValue I w p (P t).proj (curveVelocity J (fun u => (P u).proj) t) (P t).2

variable (I) in
/-- The number of half turns of the framing of a band from `a` to `b`. -/
def framingTurn (w : TurnForms o) (p : M → F) (P : ℝ → TangentBundle J M) (a b : ℝ) : ℝ :=
  angleChange (bandTurn I w p P) a b

/-- The doubled angle only depends on the band near the time. -/
lemma bandTurn_congr (e : Q =ᶠ[𝓝 t] P) : bandTurn I w p Q t = bandTurn I w p P t := by
  have hp : (fun u => (Q u).proj) =ᶠ[𝓝 t] fun u => (P u).proj := e.fun_comp fun p => p.proj
  simp only [bandTurn, curveVelocity]
  erw [hp.mfderiv_eq (I := 𝓘(ℝ)) (I' := J)]
  rw [e.self_of_nhds]
  rfl

omit [FiniteDimensional ℝ E'] in
/-- The proj of a smooth path of framed points is smooth. -/
private lemma mdifferentiableAt_proj (hP : ContMDiffAt 𝓘(ℝ) J.tangent ∞ P t) :
    MDifferentiableAt 𝓘(ℝ) J (fun u => (P u).proj) t :=
  (((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)) _).comp _
    hP).mdifferentiableAt (n := ∞) (by simp)

/-- An increasing change of time keeps the doubled angle. -/
lemma bandTurn_comp {h : ℝ → ℝ} (hP : IsBandAt P (h t)) (hh : DifferentiableAt ℝ h t)
    (hd : 0 < deriv h t) : bandTurn I w p (P ∘ h) t = bandTurn I w p P (h t) := by
  have hv := curveVelocity_comp (mdifferentiableAt_proj hP.smooth) hh
  show turnValue I w p _ (curveVelocity J ((fun u => (P u).proj) ∘ h) t) _ = _
  rw [hv]
  exact turnValue_smul_velocity hd

/-- A decreasing change of time inverts the doubled angle. -/
lemma bandTurn_comp_of_neg {h : ℝ → ℝ} (hP : IsBandAt P (h t)) (hh : DifferentiableAt ℝ h t)
    (hd : deriv h t < 0) : bandTurn I w p (P ∘ h) t = (bandTurn I w p P (h t))⁻¹ := by
  have hv := curveVelocity_comp (mdifferentiableAt_proj hP.smooth) hh
  show turnValue I w p _ (curveVelocity J ((fun u => (P u).proj) ∘ h) t) _ = _
  rw [hv]
  refine (congrArg (fun ξ => turnValue I w p _ ξ _) ?_).trans
    ((turnValue_smul_velocity (neg_pos.2 hd)).trans turnValue_neg)
  exact (neg_smul_neg (deriv h t)
    (curveVelocity J (fun u => (P u).proj) (h t) : E')).symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (hp : IsLineFibred I J p)
include hp

/-- The angle of a family of bands is continuous. -/
lemma continuousAt_bandTurn_family {Φ : ℝ × ℝ → TangentBundle J M} {q₀ : ℝ × ℝ}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ Φ q₀)
    (h : IsShadowBandAt I p (fun u => Φ (q₀.1, u)) q₀.2) :
    ContinuousAt (fun q => bandTurn I w p (fun u => Φ (q.1, u)) q.2) q₀ :=
  continuousAt_turnValue (P := velocityPoint J fun q => (Φ q).proj) (Q := Φ) hp w
    (continuousAt_velocityPoint (g := fun q => (Φ q).proj)
      (((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)) _).comp _ hΦ))
    hΦ.continuousAt (fun _ => rfl) h.shadow h.band.independent

/-- The angle of a band is continuous. -/
lemma continuousOn_bandTurn (h : ∀ t ∈ uIcc a b, IsShadowBandAt I p P t) :
    ContinuousOn (bandTurn I w p P) (uIcc a b) := fun t ht =>
  ((continuousAt_bandTurn_family (w := w) hp (Φ := fun q => P q.2) (q₀ := ((0 : ℝ), t))
    ((h t ht).band.smooth.comp ((0 : ℝ), t) contDiff_snd.contMDiff.contMDiffAt) (h t ht)).comp
      (f := fun u : ℝ => ((0 : ℝ), u)) (by fun_prop)).continuousWithinAt

/-- A band turns additively. -/
lemma framingTurn_add (hab : a ≤ b) (hbc : b ≤ c) (h : ∀ t ∈ Icc a c, IsShadowBandAt I p P t) :
    framingTurn I w p P a b + framingTurn I w p P b c = framingTurn I w p P a c :=
  angleChange_add hab hbc (uIcc_of_le (hab.trans hbc) ▸
    continuousOn_bandTurn hp (by rwa [uIcc_of_le (hab.trans hbc)]))

/-- An increasing change of parameter moves the ends only. -/
lemma framingTurn_comp {h : ℝ → ℝ} (hh : ∀ t ∈ uIcc a b, DifferentiableAt ℝ h t)
    (hd : ∀ t ∈ uIcc a b, 0 < deriv h t)
    (hmaps : MapsTo h (uIcc a b) (uIcc (h a) (h b)))
    (hP : ∀ t ∈ uIcc (h a) (h b), IsShadowBandAt I p P t) :
    framingTurn I w p (P ∘ h) a b = framingTurn I w p P (h a) (h b) :=
  (angleChange_congr fun t ht => bandTurn_comp (hP _ (hmaps ht)).band (hh t ht) (hd t ht)).trans
    (angleChange_comp (fun t ht => (hh t ht).continuousAt.continuousWithinAt) hmaps
      (continuousOn_bandTurn hp hP))

/-- A decreasing change of parameter swaps the ends: the direction does not matter. -/
lemma framingTurn_comp_of_neg {h : ℝ → ℝ} (hh : ∀ t ∈ uIcc a b, DifferentiableAt ℝ h t)
    (hd : ∀ t ∈ uIcc a b, deriv h t < 0)
    (hmaps : MapsTo h (uIcc a b) (uIcc (h a) (h b)))
    (hP : ∀ t ∈ uIcc (h a) (h b), IsShadowBandAt I p P t) :
    framingTurn I w p (P ∘ h) a b = framingTurn I w p P (h b) (h a) := by
  have hc := continuousOn_bandTurn (w := w) hp hP
  have hcont : ContinuousOn h (uIcc a b) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  refine (angleChange_congr (g' := fun t => (bandTurn I w p P (h t))⁻¹) fun t ht =>
    bandTurn_comp_of_neg (hP _ (hmaps ht)).band (hh t ht) (hd t ht)).trans ?_
  rw [angleChange_inv (g := fun t => bandTurn I w p P (h t)) (hc.comp hcont hmaps),
    show angleChange (fun t => bandTurn I w p P (h t)) a b = _ from
      angleChange_comp (g := bandTurn I w p P) hcont hmaps hc]
  exact (angleChange_symm hc).symm

/-- A band with equal angles at its ends makes a whole number of half turns. -/
lemma exists_int_framingTurn_eq (h : ∀ t ∈ uIcc a b, IsShadowBandAt I p P t)
    (he : bandTurn I w p P a = bandTurn I w p P b) : ∃ n : ℤ, framingTurn I w p P a b = n :=
  exists_int_angleChange_eq (continuousOn_bandTurn hp h) he

/-- Along a family of bands with immersed shadows and fixed quotient of the angles at the ends
the turning is constant. -/
theorem framingTurn_eq_of_family {Φ : ℝ × ℝ → TangentBundle J M}
    (hΦ : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ Φ q)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ uIcc a b, IsShadowBandAt I p (fun u => Φ (s, u)) t)
    (he : ∀ s ∈ Icc (0 : ℝ) 1,
      bandTurn I w p (fun u => Φ (s, u)) b / bandTurn I w p (fun u => Φ (s, u)) a =
        bandTurn I w p (fun u => Φ (0, u)) b / bandTurn I w p (fun u => Φ (0, u)) a) :
    framingTurn I w p (fun u => Φ (0, u)) a b = framingTurn I w p (fun u => Φ (1, u)) a b := by
  refine angleChange_of_homotopy (a := a) (b := b)
    (G := fun q : ℝ × ℝ => bandTurn I w p (fun u => Φ (q.1, u)) q.2) (fun q hq => ?_) he
  exact (continuousAt_bandTurn_family (w := w) hp (hΦ q hq)
    (h q.1 hq.1 q.2 hq.2)).continuousWithinAt

end Canon.Skein
