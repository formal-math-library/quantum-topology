import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Double
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FieldAlong
import Canon.Other.Proofs.Lemmas.Skein.StatedTurn.Twisted
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Turning
import Canon.Other.Proofs.Lemmas.Skein.TangleFraming.Window
import Canon.Other.Proofs.Lemmas.Skein.UprightArc.Family

/-!
# Turns of the framing of one arc

An arc over a proper shadow has, up to isotopy, the framing that is vertical but for some turns in a
short window about the middle time, against a field transverse to the shadow. Such arcs follow a
regular homotopy that rests in the window. If the shadow is injective, the heights may be flat in
the window, and the turns taken away there multiply the class by a unit. So an arc over a shadow
regularly homotopic to an injective one, the middle resting, is a unit multiple of the upright arc
over that one.

## Main results

* `Canon.Skein.IsProperArc_o.exists_unit_mk_linearArc`
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

open LineKink (axis twistFrame oneTurn)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {x y : ℝ → F} {ν : ℝ → EuclideanSpace ℝ (Fin 2)} {J : Set ℝ}

/-- A smooth field along an arc, transverse to it at the given times. -/
structure IsTransverseField (x : ℝ → F) (J : Set ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop where
  smooth : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2).tangent ∞ (fun t => (⟨x t, ν t⟩ : TangentBundle (𝓡∂ 2) F)) J
  independent : ∀ t ∈ J, LinearIndependent ℝ ![shadowVelocity x t, ν t]

/-- A transverse field is one at fewer times. -/
lemma IsTransverseField.mono (h : IsTransverseField x J ν) {J' : Set ℝ} (hJ : J' ⊆ J) :
    IsTransverseField x J' ν :=
  ⟨h.smooth.mono hJ, fun t ht => h.independent t (hJ ht)⟩

/-- An arc that agrees at the times of an open set has the same transverse fields there. -/
lemma IsTransverseField.congr (h : IsTransverseField x J ν) (hJ : IsOpen J)
    (e : EqOn y x J) : IsTransverseField y J ν := by
  refine ⟨h.smooth.congr fun t ht => ?_, fun t ht => ?_⟩
  · show (⟨y t, ν t⟩ : TangentBundle (𝓡∂ 2) F) = _
    rw [e ht]
  · rw [show shadowVelocity y t = shadowVelocity x t from congrArg
      (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ))
      ((show y =ᶠ[𝓝[Icc (0 : ℝ) 1] t] x from eventually_nhdsWithin_of_eventually_nhds
        ((hJ.eventually_mem ht).mono fun u hu => e hu)).mfderivWithin_eq (e ht))]
    exact h.independent t ht

/-- A horizontal field turned from the vertical is smooth. -/
lemma contMDiffWithinAt_turnPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {p : E} {z : E → F} {w : E → EuclideanSpace ℝ (Fin 2)} {h l θ : E → ℝ}
    (hw : ContMDiffWithinAt 𝓘(ℝ, E) (𝓡∂ 2).tangent ∞
      (fun q => (⟨z q, w q⟩ : TangentBundle (𝓡∂ 2) F)) S p)
    (hh : ContDiffWithinAt ℝ ∞ h S p) (hl : ContDiffWithinAt ℝ ∞ l S p)
    (hθ : ContDiffWithinAt ℝ ∞ θ S p) :
    ContMDiffWithinAt 𝓘(ℝ, E) thickeningModel.tangent ∞
      (fun q => turnPoint (z q, h q) (w q) (l q) (θ q)) S p := by
  have h1 := contMDiffWithinAt_combination hw hw (fun _ _ => rfl) rfl
    (hl.mul (Real.contDiff_sin.comp_contDiffWithinAt hθ)) (contDiffWithinAt_const (c := (0 : ℝ)))
  have h2 : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ).tangent ∞
      (fun q => (⟨h q, l q * Real.cos (θ q)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) S p :=
    Bundle.contMDiffWithinAt_totalSpace.2 ⟨hh.contMDiffWithinAt, by
      simpa using (hl.mul (Real.contDiff_cos.comp_contDiffWithinAt hθ)).contMDiffWithinAt⟩
  refine ((contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := F)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).contMDiffAt.comp_contMDiffWithinAt p (h1.prodMk h2)).congr
      (fun q _ => ?_) ?_
  all_goals refine TotalSpace.ext rfl (heq_of_eq ?_)
  all_goals exact Prod.ext (by simp [turnPoint]) rfl

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Full turns give the vertical framing. -/
lemma turnPoint_eq_vertPoint (z : F) (h c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) {θ : ℝ}
    (hθ : ∃ k : ℤ, θ = k * (2 * π)) : turnPoint (z, h) u c θ = vertPoint z h c := by
  obtain ⟨k, rfl⟩ := hθ
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show ((c * Real.sin (k * (2 * π))) • u, c * Real.cos (k * (2 * π))) = (0, c)
  rw [show (k : ℝ) * (2 * π) = 0 + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi]
  simp

/-- The framing turned from the vertical towards a transverse vector is nowhere tangent. -/
lemma linearIndependent_turned {v u : EuclideanSpace ℝ (Fin 2)} (h : ℝ) {c θ : ℝ} (hc : c ≠ 0)
    (hv : v ≠ 0) (hu : Real.sin θ = 0 ∨ LinearIndependent ℝ ![v, u]) :
    LinearIndependent ℝ ![(v, h), ((c * Real.sin θ) • u, c * Real.cos θ)] := by
  refine LinearIndependent.pair_iff.2 fun α β e => ?_
  have e1 : α • v + (β * (c * Real.sin θ)) • u = 0 := by
    simpa [smul_smul] using congrArg Prod.fst e
  have e2 : α * h + β * (c * Real.cos θ) = 0 := by simpa using congrArg Prod.snd e
  obtain ⟨rfl, h2⟩ : α = 0 ∧ β * Real.sin θ = 0 := by
    rcases hu with h0 | hli
    · exact ⟨(smul_eq_zero.1 (by simpa [h0] using e1)).resolve_right hv, by simp [h0]⟩
    · obtain ⟨a, b⟩ := LinearIndependent.pair_iff.1 hli _ _ e1
      exact ⟨a, (mul_eq_zero.1 (show c * (β * Real.sin θ) = 0 by
        rw [← b]; ring)).resolve_left hc⟩
  refine ⟨rfl, ?_⟩
  have h3 : β * Real.cos θ = 0 := (mul_eq_zero.1 (show c * (β * Real.cos θ) = 0 by
    rw [← e2]; ring)).resolve_left hc
  linear_combination (Real.sin θ) * h2 + (Real.cos θ) * h3 - β * Real.sin_sq_add_cos_sq θ

variable {d : ℝ} {θ : ℝ → ℝ}

/-- A family of turned arcs that rests in the window is smooth. -/
lemma contMDiffOn_turnPoint_family (hν : IsTransverseField x (Ioo (1 / 2 - d) (1 / 2 + d)) ν)
    (hd : 0 < d) (hθ : ContDiff ℝ ∞ θ)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, d / 2 ≤ |t - 1 / 2| → ∃ k : ℤ, θ t = k * (2 * π))
    {g : ℝ × ℝ → F} {h l : ℝ × ℝ → ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1))
    (hh : ContDiffOn ℝ ∞ h (univ ×ˢ Icc 0 1)) (hl : ContDiffOn ℝ ∞ l (univ ×ˢ Icc 0 1))
    (hrest : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - 1 / 2| < d → g (s, t) = x t) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun q : ℝ × ℝ => turnPoint (g q, h q) (ν q.2) (l q) (θ q.2)) (univ ×ˢ Icc 0 1) := by
  intro q hq
  set D : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  have hc : Continuous fun p : ℝ × ℝ => |p.2 - 1 / 2| := by fun_prop
  rcases lt_or_ge |q.2 - 1 / 2| d with hlt | hge
  · have hin : ∀ p : ℝ × ℝ, |p.2 - 1 / 2| < d → p.2 ∈ Ioo (1 / 2 - d) (1 / 2 + d) := fun p hp =>
      ⟨by linarith [(abs_lt.1 hp).1], by linarith [(abs_lt.1 hp).2]⟩
    have hV : {p : ℝ × ℝ | |p.2 - 1 / 2| < d} ∈ 𝓝 q :=
      (isOpen_lt hc continuous_const).mem_nhds hlt
    have hw : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2).tangent ∞
        (fun p : ℝ × ℝ => (⟨x p.2, ν p.2⟩ : TangentBundle (𝓡∂ 2) F)) D q :=
      (ContMDiffWithinAt.comp (g := fun t => (⟨x t, ν t⟩ : TangentBundle (𝓡∂ 2) F)) q
        (hν.smooth q.2 (hin q hlt)) contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt
        fun p (hp : p ∈ D ∩ {p : ℝ × ℝ | |p.2 - 1 / 2| < d}) => hin p hp.2).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hV))
    refine (contMDiffWithinAt_turnPoint hw (hh q hq) (hl q hq)
      (hθ.comp contDiff_snd).contDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hV] with p hp hp'
      rw [← hrest p.1 p.2 hp.2 hp']
      rfl
    · rw [← hrest q.1 q.2 hq.2 hlt]
      rfl
  · have hV : {p : ℝ × ℝ | d / 2 < |p.2 - 1 / 2|} ∈ 𝓝 q :=
      (isOpen_lt continuous_const hc).mem_nhds (show d / 2 < |q.2 - 1 / 2| by linarith)
    refine (contMDiffWithinAt_vertPoint (hg q hq) (hh q hq).contMDiffWithinAt
      (hl q hq).contMDiffWithinAt).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hV] with p hp hp'
      exact turnPoint_eq_vertPoint _ _ _ _ (hout _ hp.2 (le_of_lt hp'))
    · exact turnPoint_eq_vertPoint _ _ _ _ (hout _ hq.2 (by linarith))

/-- A proper arc with heights that separate its points and the framing turned by an angle that
rests outside the window is a tangle. -/
theorem IsProperArc_o.isTangle_turnPoint (hx : IsProperArc_o x)
    (hν : IsTransverseField x (Ioo (1 / 2 - d) (1 / 2 + d)) ν)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hθ : ContDiff ℝ ∞ θ)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, d / 2 ≤ |t - 1 / 2| → ∃ k : ℤ, θ t = k * (2 * π))
    {h l : ℝ → ℝ} (hh : ContDiffOn ℝ ∞ h (Icc 0 1)) (hl : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hl0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < l t) (hm : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ Ioo (0 : ℝ) 1)
    (hinj : InjOn (fun t => (x t, h t)) (Icc 0 1))
    (hne : SameBoundaryEdge (x 0) (x 1) → h 0 ≠ h 1) :
    IsTangle (oneArc fun t => turnPoint (x t, h t) (ν t) (l t) (θ t)) := by
  have hs : MapsTo (fun q : ℝ × ℝ => q.2) (univ ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) := fun q hq => hq.2
  have hG := contMDiffOn_turnPoint_family hν hd hθ hout (g := fun q => x q.2)
    (h := fun q => h q.2) (l := fun q => l q.2)
    (hx.smooth.comp contDiff_snd.contMDiff.contMDiffOn hs) (hh.comp contDiff_snd.contDiffOn hs)
    (hl.comp contDiff_snd.contDiffOn hs) fun _ _ _ _ => rfl
  refine hx.isTangle_oneArc hh hm hinj hne (hG.comp (f := fun t : ℝ => ((0 : ℝ), t))
    ((contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn) fun t ht => ⟨trivial, ht⟩)
    (fun t ht => linearIndependent_turned _ (hl0 t ht).ne' (hx.immersed t ht) ?_) fun b => ?_
  · rcases lt_or_ge |t - 1 / 2| d with hlt | hge
    · exact .inr (hν.independent t
        ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩)
    · obtain ⟨k, hk⟩ := hout t ht (by linarith)
      exact .inl (by rw [hk, show (k : ℝ) * (2 * π) = 0 + k * (2 * π) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_zero])
  · refine ⟨l (endTime b), hl0 _ (endTime_mem b), ?_⟩
    obtain ⟨k, hk⟩ := hout (endTime b) (endTime_mem b)
      (by cases b <;> norm_num [endTime] <;> linarith)
    exact congrArg (fun P : FramedPoint F => P.vector)
      (turnPoint_eq_vertPoint (x (endTime b)) (h (endTime b)) _ (ν (endTime b)) ⟨k, hk⟩)

/-- A family of turned arcs that rests in the window is an isotopy. -/
theorem StatedTangle.isIsotopic_turnPoint_of_family (σ : Fin 1 × Bool → ℤˣ)
    (hν : IsTransverseField x (Ioo (1 / 2 - d) (1 / 2 + d)) ν)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hθ : ContDiff ℝ ∞ θ)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, d / 2 ≤ |t - 1 / 2| → ∃ k : ℤ, θ t = k * (2 * π))
    {g : ℝ × ℝ → F} {h l : ℝ × ℝ → ℝ}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1))
    (hh : ContDiffOn ℝ ∞ h (univ ×ˢ Icc 0 1)) (hl : ContDiffOn ℝ ∞ l (univ ×ˢ Icc 0 1))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, IsProperArc_o fun t => g (s, t))
    (hrest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - 1 / 2| < d → g (s, t) = x t)
    (hl0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < l (s, t))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, h (s, t) ∈ Ioo (0 : ℝ) 1)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t => (g (s, t), h (s, t))) (Icc 0 1))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, SameBoundaryEdge (g (s, 0)) (g (s, 1)) → h (s, 0) ≠ h (s, 1))
    {P Q : ℝ → FramedPoint F} (hP : IsTangle (oneArc P)) (hQ : IsTangle (oneArc Q))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, P t = turnPoint (g (0, t), h (0, t)) (ν t) (l (0, t)) (θ t))
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, Q t = turnPoint (g (1, t), h (1, t)) (ν t) (l (1, t)) (θ t)) :
    (ofStrands _ hP σ).IsIsotopic (ofStrands _ hQ σ) := by
  set S := Real.smoothTransition
  have hS : ∀ s, S s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => (S q.1, q.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hm' : MapsTo (fun q : ℝ × ℝ => (S q.1, q.2)) (univ ×ˢ Icc (0 : ℝ) 1) (univ ×ˢ Icc 0 1) :=
    fun q hq => ⟨trivial, hq.2⟩
  set G : ℝ × ℝ → FramedPoint F := fun q =>
    turnPoint (g (S q.1, q.2), h (S q.1, q.2)) (ν q.2) (l (S q.1, q.2)) (θ q.2)
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ G (univ ×ˢ Icc 0 1) :=
    contMDiffOn_turnPoint_family hν hd hθ hout (hg.comp hr.contMDiff.contMDiffOn hm')
      (hh.comp hr.contDiffOn hm') (hl.comp hr.contDiffOn hm') fun s => hrest _ (hS s)
  have hsec : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f (univ ×ˢ Icc 0 1) → ∀ s : ℝ,
      ContDiffOn ℝ ∞ (fun t => f (s, t)) (Icc 0 1) := fun hf s =>
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨trivial, ht⟩
  have hT : ∀ s, IsTangle (oneArc fun t => G (s, t)) := fun s =>
    (hp _ (hS s)).isTangle_turnPoint (hν.congr isOpen_Ioo fun t ht =>
        hrest _ (hS s) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
      hd hd1 hθ hout (hsec hh (S s)) (hsec hl (S s)) (hl0 _ (hS s)) (hm _ (hS s))
      (hinj _ (hS s)) (hne _ (hS s))
  exact ((isIsotopic_oneArc_of_eqOn hP (hT 0) σ fun t ht => by
    simp [G, S, h0 t ht, Real.smoothTransition.zero]).trans _ _ _
    (isIsotopic_oneArc_of_family σ G hG hT)).trans _ _ _
    (isIsotopic_oneArc_of_eqOn (hT 1) hQ σ fun t ht => by
      simp [G, S, h1 t ht, Real.smoothTransition.one])

/-- The middle angle rests outside half of its window. -/
lemma exists_middleTurns_eq (n : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∀ t ∈ Icc (0 : ℝ) 1, δ / 2 ≤ |t - 1 / 2| →
      ∃ k : ℤ, n * turnAngle (1 / 2) (δ / 2) t = k * (2 * π) := by
  intro t ht hlt
  have e := turnAngle_eq (t₀ := 1 / 2) (δ := δ / 2) (t := t) (half_pos hδ) (by linarith) (k := 0)
    (abs_lt.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩)
  rw [e]
  rcases le_abs'.1 hlt with hl | hl
  · refine ⟨0, ?_⟩
    rw [LineKink.oneTurn_of_le]
    · simp
    · push_cast
      rw [div_le_iff₀ (half_pos hδ)]
      linarith
  · refine ⟨n, ?_⟩
    rw [LineKink.oneTurn_of_ge]
    · simp
    · push_cast
      rw [le_div_iff₀ (half_pos hδ)]
      linarith

/-- A plane chart map or its mirror image is a positive chart. -/
lemma IsPlaneChartMap.isPositivePlaneChart_or [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    {χ : EuclideanSpace ℝ (Fin 2) → F} (hχ : IsPlaneChartMap χ) :
    IsPositivePlaneChart o χ ∨ IsPositivePlaneChart o (χ ∘ coordReflection 2) := by
  have hall : ∀ {o' : ManifoldOrientation (𝓡∂ 2) F},
      PreservesOrientationAt (standardOrientation 2) o' χ 0 →
        ∀ v, PreservesOrientationAt (standardOrientation 2) o' χ v := fun h v =>
    h.of_isPreconnected isPreconnected_univ
      (fun w _ => (hχ.smooth.of_le (by simp)).contMDiffAt) (fun w _ => hχ.bijective w) trivial
      trivial
  rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := o) (hχ.bijective 0)
    with h | h
  · exact .inl (StatedClosed.isPositivePlaneChart_of_isOrientationPreserving hχ.smooth
      hχ.isOpenEmbedding.injective (hall h))
  · refine .inr (StatedClosed.isPositivePlaneChart_of_isOrientationPreserving
      (hχ.smooth.comp (coordReflection 2).contDiff.contMDiff)
      (hχ.isOpenEmbedding.injective.comp (coordReflection 2).injective) fun v => ?_)
    refine PreservesOrientationAt.comp (o' := -standardOrientation 2) ?_ ?_
      (hχ.smooth.mdifferentiableAt (by simp))
      ((coordReflection 2).contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    · exact preservesOrientationAt_neg_left_iff.2 (hall h _)
    · unfold PreservesOrientationAt
      rw [show differential (𝓡 2) (𝓡 2) (coordReflection 2) v =
        (coordReflection 2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) from
        (mfderiv_eq_fderiv ..).trans (coordReflection 2).hasFDerivAt.fderiv]
      refine (preservesOrientation_or_neg (coordReflection 2).bijective _ _).resolve_left
        fun hp => ?_
      exact det_coordReflection.not_gt ((preservesOrientation_self_iff_det_pos _ _).1 hp)

/-- On an oriented surface there is a rule that gives each proper arc a transverse field, from the
point and the velocity. -/
theorem exists_transverseField [T2Space F] [SecondCountableTopology F]
    (o : ManifoldOrientation (𝓡∂ 2) F) :
    ∃ N : F → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ∀ {x : ℝ → F},
      IsProperArc_o x → IsTransverseField x (Icc 0 1) fun t => N (x t) (shadowVelocity x t) := by
  obtain ⟨K, hK⟩ := exists_isCrossField (J := thickeningModel) (M := F × ℝ) finrank_thickening
    (o.prod ManifoldOrientation.real)
  refine ⟨fun z v => (show EuclideanSpace ℝ (Fin 2) × ℝ from K (z, (1 / 2 : ℝ)) (v, (0 : ℝ))
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))).1, fun {x} hx => ⟨?_, fun t ht => ?_⟩⟩
  · have hz : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (x t, (1 / 2 : ℝ))) (Icc 0 1) :=
      hx.smooth.prodMk contMDiffOn_const
    have hone : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ => atPoint 𝓘(ℝ) t (1 : ℝ) := fun t =>
      Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_id, by simpa using contMDiffAt_const⟩
    have hv : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
        (fun t => (⟨(x t, 1 / 2), (shadowVelocity x t, (0 : ℝ))⟩ : FramedPoint F)) (Icc 0 1) := by
      refine (((hz.contMDiffOn_tangentMapWithin (by simp)
        (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one))).comp hone.contMDiffOn
          fun t ht => ht)).congr fun t ht => ?_
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      show _ = arcVelocity (fun u => (x u, (1 / 2 : ℝ))) t
      rw [arcVelocity_prodMk ht ((hx.smooth t ht).mdifferentiableWithinAt (by simp))
        (differentiableWithinAt_const _)]
      simp
    have hw : ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (fun t => (⟨(x t, 1 / 2),
        K (x t, (1 / 2 : ℝ)) (shadowVelocity x t, (0 : ℝ))
          ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ : FramedPoint F)) (Icc 0 1) := fun t ht =>
      ContMDiffWithinAt.clm_bundle_apply₂ ((hK.smooth _).comp_contMDiffWithinAt t (hz t ht))
        (hv t ht) (contMDiffOn_vertPoint hx.smooth contMDiffOn_const contMDiffOn_const t ht)
    exact (contMDiff_fst.comp contMDiff_equivTangentBundleProd).comp_contMDiffOn hw
  · set v : EuclideanSpace ℝ (Fin 2) × ℝ := (shadowVelocity x t, 0)
    obtain ⟨f, -, -, hf⟩ := hK.positive (x t, (1 / 2 : ℝ)) v
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
      (linearIndependent_vertical (hx.immersed t ht) one_ne_zero)
    set w : EuclideanSpace ℝ (Fin 2) × ℝ :=
      K (x t, (1 / 2 : ℝ)) v ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
    have hli : LinearIndependent ℝ ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)), w] :=
      (linearIndependent_equiv (finCongr finrank_thickening)
        (f := ![v, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)), w])).1
        (by_contra fun hn => hf.ne' (AlternatingMap.map_linearDependent f _ hn))
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h := Fintype.linearIndependent_iff.1 hli ![a, -(b * w.2), b] (by
      rw [Fin.sum_univ_three]
      refine Prod.ext ?_ ?_
      · simpa [v] using hab
      · simp [v])
    exact ⟨h 0, h 2⟩

/-- An arc over a proper shadow, the height at constant speed, is isotopic to the arcs with some
number of turns of the framing in any short middle window. -/
theorem IsProperArc_o.exists_turns [T2Space F] [SecondCountableTopology F] (hx : IsProperArc_o x)
    (hν : IsTransverseField x (Icc 0 1) ν) {P : ℝ → FramedPoint F} (hP : IsTangle (oneArc P))
    {a b : ℝ} (hproj : ∀ t ∈ Icc (0 : ℝ) 1, (P t).proj = (x t, a + t * (b - a)))
    (σ : Fin 1 × Bool → ℤˣ) :
    ∃ n : ℤ, ∀ δ ∈ Ioc (0 : ℝ) (1 / 4), ∃ hT : IsTangle (oneArc fun t =>
        turnPoint (x t, a + t * (b - a)) (ν t) 1 (n * turnAngle (1 / 2) (δ / 2) t)),
      (StatedTangle.ofStrands _ hP σ).IsIsotopic (.ofStrands _ hT σ) := by
  set T : Tangle F := (StatedTangle.ofStrands _ hP σ).toTangle
  have hcp : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs) t, T.compPath k t = P t := by
    rintro (i | i) t
    exacts [i.elim0, rfl]
  have htimes : ∀ k : Fin T.numLoops ⊕ Fin T.numArcs, times k = Icc (0 : ℝ) 1 := by
    rintro (i | i)
    exacts [i.elim0, rfl]
  have hhs : ∀ t : ℝ, DifferentiableWithinAt ℝ (fun u => a + u * (b - a)) (Icc 0 1) t := fun t =>
    by fun_prop
  have hvel : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs), ∀ t ∈ times k,
      (T.compVelocity k t).1 = shadowVelocity x t := fun k t ht => by
    rw [htimes] at ht
    have e := arcVelocity_prodMk ht ((hx.smooth t ht).mdifferentiableWithinAt (by simp)) (hhs t)
    rw [show T.compVelocity k t = arcVelocity (fun u => (x u, a + u * (b - a))) t from ?_, e]
    rw [Tangle.compVelocity, arcVelocity, htimes]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L (1 : ℝ))
      (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := thickeningModel)
        (fun u hu => by rw [hcp, hproj u hu]) (by rw [hcp, hproj t ht]))
  have hνs : ∀ k : Fin T.numLoops ⊕ Fin T.numArcs, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(T.compPath k t).proj, (ν t, (0 : ℝ))⟩ : FramedPoint F)) (times k) := fun k => by
    rw [htimes]
    have h2 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun t => (⟨a + t * (b - a), (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (Icc 0 1) := fun t _ =>
      Bundle.contMDiffWithinAt_totalSpace.2 ⟨(show ContDiff ℝ ∞ fun t : ℝ => a + t * (b - a) by
        fun_prop).contMDiff.contMDiffAt.contMDiffWithinAt, by simpa using contMDiffWithinAt_const⟩
    refine ((contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := F)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp_contMDiffOn (hν.smooth.prodMk h2)).congr fun t ht => ?_
    rw [hcp]
    exact TotalSpace.ext (hproj t ht) HEq.rfl
  obtain ⟨n, -, hn⟩ := Tangle.exists_isIsotopic_turned (T := T) (ν := fun _ => ν) hνs
    (fun k t ht => hvel k t ht ▸ hν.independent t (htimes k ▸ ht)) fun i => i.elim0
  refine ⟨n (.inr ⟨0, Nat.one_pos⟩), fun δ hδ => ?_⟩
  set N := n (.inr ⟨0, Nat.one_pos⟩)
  obtain ⟨hT₁, hiso⟩ := hn (fun k t => (n k : ℝ) * turnAngle (1 / 2) (δ / 2) t) (fun k => by
      obtain ⟨h1, h2⟩ := isAngle_turnAngle (t₀ := 1 / 2) (half_pos hδ.1) (by linarith [hδ.2])
      refine ⟨contDiff_const.mul h1, fun t => ?_⟩
      simp only [h2 t]
      push_cast
      ring)
    (fun i => exists_middleTurns_eq _ hδ.1 hδ.2 0 (left_mem_Icc.2 zero_le_one)
      (by norm_num; linarith [hδ.2]))
    1 one_pos σ
  have hx' : IsTransverseField x (Ioo (1 / 2 - δ) (1 / 2 + δ)) ν :=
    hν.mono fun t ht => ⟨by linarith [ht.1, hδ.2], by linarith [ht.2, hδ.2]⟩
  have hsm : ContDiff ℝ ∞ fun t => (N : ℝ) * turnAngle (1 / 2) (δ / 2) t :=
    contDiff_const.mul (isAngle_turnAngle (half_pos hδ.1) (by linarith [hδ.2])).1
  have hinj : InjOn (fun t => (x t, a + t * (b - a))) (Icc 0 1) := fun s hs t ht e => by
    obtain ⟨-, m, hm, hm0⟩ := T.isTangle_strands.sameTime_of_proj_eq (c := .inr ⟨0, Nat.one_pos⟩)
      (c' := .inr ⟨0, Nat.one_pos⟩) hs ht ((hproj s hs).trans (e.trans (hproj t ht).symm))
    obtain rfl : m = 0 := hm0 rfl
    simpa using hm.symm
  have hT := hx.isTangle_turnPoint (h := fun t => a + t * (b - a)) (l := fun _ => 1) hx' hδ.1
    (by linarith [hδ.2]) hsm (exists_middleTurns_eq _ hδ.1 hδ.2) (by fun_prop) contDiffOn_const
    (fun _ _ => one_pos)
    (fun t ht => by
      have h := T.isTangleBand.arc_height ⟨0, Nat.one_pos⟩ t ht
      exact (congrArg Prod.snd (hproj t ht)).subst (motive := (· ∈ Ioo (0 : ℝ) 1)) h)
    hinj fun e => by
      have h := T.isTangleBand.heights_ne (⟨0, Nat.one_pos⟩, false) (⟨0, Nat.one_pos⟩, true)
        (by simp) (by
          show SameBoundaryEdge (P 0).proj.1 (P 1).proj.1
          rwa [hproj 0 (by simp), hproj 1 (by simp)])
      exact fun e' => h ((congrArg Prod.snd (hproj 0 (by simp))).trans
        (e'.trans (congrArg Prod.snd (hproj 1 (by simp))).symm))
  refine ⟨hT, hiso.trans _ _ _ ?_⟩
  refine .rel _ _ (StatedTangle.isAdmissibleStep_ofStrands (ι := Empty) (b := nofun) (r := nofun)
    hT₁ hT (fun k t ht => ?_) fun e => e.elim).isotopyStep
  rcases k with i | i
  · exact i.elim0
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    show turnPoint (x t, a + t * (b - a)) (ν t) 1 _ = turnPoint (P t).proj (ν t) 1 _
    rw [hproj t ht', show i = ⟨0, Nat.one_pos⟩ from Fin.ext (Nat.lt_one_iff.1 i.isLt)]

/-- A number of turns in the middle quarter of a window is an angle of turning. -/
lemma isTurnAngle_middleTurns (m : ℤ) : IsTurnAngle fun σ => m * oneTurn (2 * σ) := by
  refine ⟨contDiff_const.mul (LineKink.contDiff_oneTurn.comp (contDiff_const.mul contDiff_id)),
    fun σ hσ => ?_⟩
  rcases le_abs'.1 hσ with hl | hl
  · exact ⟨0, by rw [LineKink.oneTurn_of_le (by linarith)]; simp⟩
  · exact ⟨m, by rw [LineKink.oneTurn_of_ge (by linarith)]⟩

section Column

variable [T2Space F] {o : ManifoldOrientation (𝓡∂ 2) F} {T : StatedTangle F}
  {χ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ} {R : Type*} [CommRing R] {u : Rˣ}

/-- Angles of turning that agree near both faces give isotopic tangles. -/
lemma IsColumnTrack.isIsotopic_twisted (W : IsColumnTrack χ c r modelBox axisCurve T.toTangle)
    {θ θ' : ℝ → ℝ} (hθ : IsTurnAngle θ) (hθ' : IsTurnAngle θ')
    (h : ∀ σ, 1 / 2 ≤ |σ| → θ σ = θ' σ) : (W.twisted hθ).IsIsotopic (W.twisted hθ') := by
  have hfam : LineKink.IsLocalFamily (LineKink.retwist θ θ') :=
    LineKink.isLocalFamily_retwist hθ.smooth hθ'.smooth fun σ hσ => ⟨h σ hσ, hθ.turns σ hσ⟩
  have hB : ∀ s σ, |σ| < 1 → (LineKink.retwist θ θ' (s, σ)).1 ∈ modelBox := fun s σ =>
    (hfam.mem_box_iff s σ).2
  have hstage : ∀ {φ : ℝ → ℝ} (hφ : IsTurnAngle φ) (s : ℝ),
      (∀ σ, LineKink.retwist φ φ (0, σ) = LineKink.retwist θ θ' (s, σ)) →
        (W.twisted hφ).IsIsotopic (W.moved hfam hB s) := fun hφ s e =>
    have hφ' := LineKink.isLocalFamily_retwist hφ.smooth hφ.smooth fun σ hσ =>
      ⟨rfl, hφ.turns σ hσ⟩
    W.moved_congr hφ' (fun s σ => (hφ'.mem_box_iff s σ).2) hfam hB e
  exact ((hstage hθ 0 fun σ => by simp [LineKink.retwist, Real.smoothTransition.zero]).trans _ _ _
    (W.isIsotopic_moved hfam hB)).trans _ _ _ ((hstage hθ' 1 fun σ => by
      simp [LineKink.retwist, Real.smoothTransition.zero, Real.smoothTransition.one]).symm)

/-- Turns of the framing in a column over a positive chart multiply the class by a unit. -/
theorem IsColumnTrack.exists_unit_mk_twisted
    (W : IsColumnTrack χ c r modelBox axisCurve T.toTangle) (hχ : IsPositivePlaneChart o χ)
    (m : ℤ) : ∃ v : Rˣ, StatedSkeinAlgebra.mk o u (W.twisted (isTurnAngle_middleTurns m)) =
      (v : R) • StatedSkeinAlgebra.mk o u T := by
  set f : Rˣ := -((u ^ 2) ^ 3)
  have hstep : ∀ k : ℤ, StatedSkeinAlgebra.mk o u (W.twisted (isTurnAngle_middleTurns (k + 1))) =
      (f : R) • StatedSkeinAlgebra.mk o u (W.twisted (isTurnAngle_middleTurns k)) := fun k => by
    set θ : ℝ → ℝ := fun σ => k * oneTurn (2 * σ) with hθd
    have hθ : IsTurnAngle θ := isTurnAngle_middleTurns k
    have hrest : ∀ σ, |σ - 3 / 8| < 1 / 128 → ∃ j : ℤ, θ σ = j * (2 * π) := fun σ hσ =>
      ⟨k, by rw [hθd]; simp only
             rw [LineKink.oneTurn_of_ge (by linarith [(abs_lt.1 hσ).1])]⟩
    set θ₁ : ℝ → ℝ := fun σ => θ σ + oneTurn (128 * (σ - 3 / 8))
    have hθ₁ : IsTurnAngle θ₁ := by
      refine ⟨hθ.smooth.add (LineKink.contDiff_oneTurn.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))), fun σ hσ => ?_⟩
      rcases le_abs'.1 hσ with hl | hl
      · exact ⟨0, by simp [θ₁, θ, LineKink.oneTurn_of_le (show 2 * σ ≤ -(1 / 2) by linarith),
          LineKink.oneTurn_of_le (show 128 * (σ - 3 / 8) ≤ -(1 / 2) by linarith)]⟩
      · refine ⟨k + 1, ?_⟩
        simp only [θ₁, θ, LineKink.oneTurn_of_ge (show 1 / 2 ≤ 2 * σ by linarith),
          LineKink.oneTurn_of_ge (show 1 / 2 ≤ 128 * (σ - 3 / 8) by linarith)]
        push_cast
        ring
    have hψ := hχ.comp_segmentPlane (3 / 8)
    have W' := W.subTrack hθ (σ₀ := 3 / 8) (by norm_num [abs_of_pos]) rfl hψ.isPlaneChartMap hrest
    rw [← W'.mk_turned hψ]
    refine StatedSkeinAlgebra.mk_congr (Relation.EqvGen.symm _ _ ?_)
    refine (StatedTangle.isIsotopic_of_statedEnds_eq
      (W.support_turned_subTrack hθ (by norm_num [abs_of_pos]) rfl W' hrest hθ₁ fun σ => rfl)
      ((W'.statedEnds_moved _ _ _).trans ((W.statedEnds_twisted hθ).trans
        (W.statedEnds_twisted hθ₁).symm))).trans _ _ _ ?_
    refine W.isIsotopic_twisted hθ₁ (isTurnAngle_middleTurns _) fun σ hσ => ?_
    rcases le_abs'.1 hσ with hl | hl
    · simp [θ₁, θ, LineKink.oneTurn_of_le (show 2 * σ ≤ -(1 / 2) by linarith),
        LineKink.oneTurn_of_le (show 128 * (σ - 3 / 8) ≤ -(1 / 2) by linarith)]
    · simp only [θ₁, θ, LineKink.oneTurn_of_ge (show 1 / 2 ≤ 2 * σ by linarith),
        LineKink.oneTurn_of_ge (show 1 / 2 ≤ 128 * (σ - 3 / 8) by linarith)]
      push_cast
      ring
  induction m using Int.induction_on with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_smul]
    exact StatedSkeinAlgebra.mk_congr (StatedTangle.isIsotopic_of_statedEnds_eq
      (W.support_twisted_of_forall _ fun σ _ => ⟨0, by simp⟩) (W.statedEnds_twisted _))
  | succ i ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨f * v, by rw [hstep, hv, smul_smul, Units.val_mul]⟩
  | pred i ih =>
    obtain ⟨v, hv⟩ := ih
    have h := hstep (-(i : ℤ) - 1)
    simp only [sub_add_cancel] at h
    refine ⟨f⁻¹ * v, ?_⟩
    rw [Units.val_mul, ← smul_smul, ← hv, h, smul_smul, Units.inv_mul, one_smul]

end Column

/-- The height from `a` to `b` that is flat at the middle times. -/
def plateauHeight (a b t : ℝ) : ℝ :=
  a + (Real.smoothTransition (4 * t) + Real.smoothTransition (4 * t - 3)) / 2 * (b - a)

/-- The flat heights are smooth. -/
lemma contDiff_plateauHeight (a b : ℝ) : ContDiff ℝ ∞ (plateauHeight a b) := by
  have := Real.smoothTransition.contDiff (n := ⊤)
  unfold plateauHeight
  fun_prop

/-- The values of the flat heights. -/
lemma plateauHeight_values (a b : ℝ) :
    plateauHeight a b 0 = a ∧ plateauHeight a b 1 = b ∧
      ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), plateauHeight a b t = (a + b) / 2 := by
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · simp [plateauHeight, Real.smoothTransition.zero_of_nonpos]
  · simp [plateauHeight, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 by norm_num),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 - 3 by norm_num)]
  · rw [plateauHeight, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
      Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]
    ring

/-- The flat heights stay between their ends. -/
lemma plateauHeight_mem {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    plateauHeight a b t ∈ Ioo (0 : ℝ) 1 :=
  linearHeight_mem ha hb ⟨div_nonneg (add_nonneg (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.nonneg _)) two_pos.le, (div_le_one two_pos).2 (by
      linarith [Real.smoothTransition.le_one (4 * t), Real.smoothTransition.le_one (4 * t - 3)])⟩

variable [T2Space F] {R : Type*} [CommRing R] (o : ManifoldOrientation (𝓡∂ 2) F) (u : Rˣ)

/-- Over an injective shadow the turns of the framing in a short middle window multiply the class
by a unit. -/
theorem IsProperArc_o.exists_unit_mk_turned (hx : IsProperArc_o x) (hxinj : InjOn x (Icc 0 1))
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≠ b)
    (hν : IsTransverseField x (Icc 0 1) ν) (σ : Fin 1 × Bool → ℤˣ)
    (hl : IsTangle (oneArc (linearPoints x a b))) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (n : ℤ) (hT : IsTangle (oneArc fun t =>
        turnPoint (x t, a + t * (b - a)) (ν t) 1 (n * turnAngle (1 / 2) (δ / 2) t))),
      ∃ v : Rˣ, StatedSkeinAlgebra.mk o u (.ofStrands _ hT σ) =
        (v : R) • StatedSkeinAlgebra.mk o u (.ofStrands _ hl σ) := by
  set c₀ := (a + b) / 2 with hc₀
  have hc₀m : c₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  set h₁ := plateauHeight a b
  obtain ⟨h10, h11, hmid⟩ : h₁ 0 = a ∧ h₁ 1 = b ∧ ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), h₁ t = c₀ :=
    plateauHeight_values a b
  -- the vertical tangle of unit length with flat heights
  have hinj : ∀ {h : ℝ → ℝ}, InjOn (fun t => (x t, h t)) (Icc 0 1) := by
    intro h s hs t ht e
    exact hxinj hs ht (congrArg Prod.fst e)
  have hvert : ∀ {l : ℝ}, 0 < l → IsTangle (oneArc fun t => vertPoint (x t) (h₁ t) l) :=
    fun {l} hl => hx.isTangle_vertPoint (l := fun _ => l) (contDiff_plateauHeight a b).contDiffOn
      contDiffOn_const (fun _ _ => hl) (fun t _ => plateauHeight_mem ha hb t) hinj
      fun _ => by rw [h10, h11]; exact hab
  set T : Tangle F := (StatedTangle.ofStrands _ (hvert one_pos) σ).toTangle
  set k₀ : Fin T.numLoops ⊕ Fin T.numArcs := .inr ⟨0, Nat.one_pos⟩
  have hcp : ∀ (k : Fin T.numLoops ⊕ Fin T.numArcs) t, T.compPath k t = vertPoint (x t) (h₁ t) 1
      := by
    rintro (i | i) t
    exacts [i.elim0, rfl]
  have htimes : ∀ k : Fin T.numLoops ⊕ Fin T.numArcs, times k = Icc (0 : ℝ) 1 := by
    rintro (i | i)
    exacts [i.elim0, rfl]
  have hνs : ∀ k : Fin T.numLoops ⊕ Fin T.numArcs, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨(T.compPath k t).proj, (ν t, (0 : ℝ))⟩ : FramedPoint F)) (times k) := fun k => by
    rw [htimes]
    have h2 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ).tangent ∞
        (fun t => (⟨h₁ t, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) (Icc 0 1) := fun t _ =>
      Bundle.contMDiffWithinAt_totalSpace.2 ⟨(contDiff_plateauHeight a
        b).contMDiff.contMDiffAt.contMDiffWithinAt, by simpa using contMDiffWithinAt_const⟩
    refine ((contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓡∂ 2) (M := F)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp_contMDiffOn (hν.smooth.prodMk h2)).congr fun t ht => ?_
    rw [hcp]
    exact TotalSpace.ext rfl HEq.rfl
  have hli : ∀ k : Fin T.numLoops ⊕ Fin T.numArcs, ∀ t ∈ times k,
      LinearIndependent ℝ ![(T.compVelocity k t).1, ν t] := fun k t ht => by
    rw [htimes] at ht
    have e : T.compVelocity k t = arcVelocity (fun u => (x u, h₁ u)) t := by
      rw [Tangle.compVelocity, arcVelocity, htimes]
      exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L (1 : ℝ))
        (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := thickeningModel)
          (fun v _ => by rw [hcp, proj_vertPoint]) (by rw [hcp, proj_vertPoint]))
    rw [e, arcVelocity_prodMk ht ((hx.smooth t ht).mdifferentiableWithinAt (by simp))
      (((contDiff_plateauHeight a b).differentiable (by simp) t).differentiableWithinAt)]
    exact hν.independent t ht
  have hfree : (T.compPath k₀ (1 / 2)).proj.1 ∉ T.shadowCrossings := by
    rintro ⟨y, hy, z, hz, hne, ey, ez⟩
    obtain ⟨i, s, hs, rfl⟩ := (Tangle.mem_image_iff_strands _).1 hy
    obtain ⟨j, t, ht, rfl⟩ := (Tangle.mem_image_iff_strands _).1 hz
    rcases i with i | i
    · exact i.elim0
    rcases j with j | j
    · exact j.elim0
    exact hne (congrArg (fun v => (x v, h₁ v)) (hxinj hs ht (ey.trans ez.symm :)))
  filter_upwards [Tangle.exists_windowChart (T := T) (ν := fun _ => ν) hνs hli (k := k₀)
      (t₀ := 1 / 2) (by norm_num) hfree univ_mem one_ne_zero,
    Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 8) (min c₀ (1 - c₀)) from
      lt_min (by norm_num) (lt_min hc₀m.1 (sub_pos.2 hc₀m.2)))] with δ hδχ hδ n hT
  obtain ⟨χ, hχ, -, haxis, honly⟩ := hδχ
  obtain ⟨hδ0, hδ'⟩ := hδ
  simp only [lt_min_iff] at hδ'
  obtain ⟨hδ8, hδc, hδc'⟩ := hδ'
  -- a positive chart along the window
  obtain ⟨φ, s, hs, hφ, hφaxis, hφbox⟩ : ∃ (φ : EuclideanSpace ℝ (Fin 2) → F) (s : ℤ),
      (s = 1 ∨ s = -1) ∧ IsPositivePlaneChart o φ ∧
      (∀ v : ℝ, |v| ≤ 1 → φ !₂[0, v] = x (1 / 2 + δ * v) ∧
        mfderiv (𝓡 2) (𝓡∂ 2) φ !₂[0, v] (EuclideanSpace.single 0 1) =
          (δ * s) • ν (1 / 2 + δ * v)) ∧
      φ '' (planePoint '' modelBox) ⊆ χ '' (planePoint '' modelBox) := by
    have hax : ∀ v : ℝ, |v| ≤ 1 → χ !₂[0, v] = x (1 / 2 + δ * v) ∧
        mfderiv (𝓡 2) (𝓡∂ 2) χ !₂[0, v] (EuclideanSpace.single 0 1) =
          (δ * 1) • ν (1 / 2 + δ * v) := fun v hv => ⟨(haxis v hv).1.trans (by
        rw [hcp, proj_vertPoint]), (haxis v hv).2⟩
    rcases hχ.isPositivePlaneChart_or o with h | h
    · exact ⟨χ, 1, .inl rfl, h, fun v hv => ⟨(hax v hv).1, by simpa using (hax v hv).2⟩,
        subset_rfl⟩
    · refine ⟨χ ∘ coordReflection 2, -1, .inr rfl, h, fun v hv => ?_, ?_⟩
      · have hfix : coordReflection 2 !₂[0, v] = !₂[0, v] := by
          ext i; fin_cases i <;> simp [coordReflection_apply]
        have hsingle : coordReflection 2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
            -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          ext i; fin_cases i <;> simp [coordReflection_apply]
        refine ⟨(congrArg χ hfix).trans (hax v hv).1, ?_⟩
        have hd : HasMFDerivAt (𝓡 2) (𝓡∂ 2) (χ ∘ coordReflection 2) !₂[0, v]
            ((mfderiv (𝓡 2) (𝓡∂ 2) χ !₂[0, v]).comp
              (coordReflection 2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) := by
          have h1 := (hχ.smooth.mdifferentiableAt (x := coordReflection 2 !₂[0, v])
            (by simp)).hasMFDerivAt
          rw [hfix] at h1
          exact HasMFDerivAt.comp (g := χ) !₂[0, v] (by rwa [hfix])
            (coordReflection 2).hasFDerivAt.hasMFDerivAt
        rw [hd.mfderiv]
        show mfderiv (𝓡 2) (𝓡∂ 2) χ !₂[0, v] (coordReflection 2 _) = _
        rw [hsingle]
        refine ((mfderiv (𝓡 2) (𝓡∂ 2) χ !₂[0, v]).map_neg _).trans ?_
        rw [(hax v hv).2]
        push_cast
        rw [mul_one, mul_neg_one]
        exact (neg_smul δ (ν (1 / 2 + δ * v))).symm
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨_, ⟨!₂[-p 0, p 1, p 2], fun i => ?_, rfl⟩, congrArg χ ?_⟩
        · fin_cases i
          · simpa using hp 0
          · simpa using hp 1
          · simpa using hp 2
        · ext i; fin_cases i <;> simp [planePoint, coordReflection_apply]
  have hφc := hφ.isPlaneChartMap
  -- the column over the window
  set T₁ : StatedTangle F := .ofStrands _ (hvert hδ0) σ
  have hin : ∀ v : ℝ, |v| ≤ 1 → 1 / 2 + δ * v ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun v hv => by
    obtain ⟨h1, h2⟩ := abs_le.1 hv
    constructor <;> nlinarith
  have haxisPt : ∀ v : ℝ, |v| < 1 → columnFramed φ c₀ δ (axisCurve v) =
      vertPoint (x (1 / 2 + δ * v)) (h₁ (1 / 2 + δ * v)) δ := fun v hv => by
    rw [axisCurve, columnFramed_vertical hφc, columnPoint, hmid _ (hin v hv.le),
      ← (hφaxis v hv.le).1]
    rw [show planePoint (axis v) = !₂[0, v] by ext i; fin_cases i <;> simp [planePoint, axis]]
    simp [axis]
  have hsupp : ∀ p, p ∈ T₁.support ↔
      ∃ t ∈ Icc (0 : ℝ) 1, vertPoint (x t) (h₁ t) δ = p := fun p => by
    rw [Tangle.mem_support_iff_strands]
    constructor
    · rintro ⟨i | i, t, ht, rfl⟩
      exacts [i.elim0, ⟨t, ht, rfl⟩]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨.inr ⟨0, Nat.one_pos⟩, t, ht, rfl⟩
  have hnear : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ φ '' (planePoint '' modelBox) →
      |(t - 1 / 2) / δ| < 1 := fun t ht hmem => by
    obtain ⟨-, m, hm⟩ := honly k₀ t ht (hφbox hmem)
    obtain ⟨h1, h2⟩ := abs_lt.1 hm
    obtain rfl : m = 0 := by
      have l1 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [ht.1]
      have l2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
      have := Int.cast_lt.1 l1
      have := Int.cast_lt.1 l2
      omega
    rw [abs_div, abs_of_pos hδ0, div_lt_one hδ0]
    simpa using hm
  have W : IsColumnTrack φ c₀ δ modelBox axisCurve T₁.toTangle :=
    { chart := hφc
      pos := hδ0
      bottom := by linarith
      top := by linarith
      isOpen := by
        simp only [modelBox, ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
      subset := subset_rfl
      smooth := by
        refine ContDiff.prodMk ?_ contDiff_const
        exact contDiff_euclidean.2 fun j => by fin_cases j <;> simp [LineKink.axis] <;> fun_prop
      coord := fun v => by simp [axisCurve, LineKink.axis]
      standard := fun _ _ => rfl
      mem_box := fun v hv => LineKink.axis_mem_modelBox.2 hv
      mem := fun v hv => (hsupp _).2 ⟨_, by
        obtain ⟨h1, h2⟩ := hin v hv.le
        exact ⟨by linarith, by linarith⟩, (haxisPt v hv).symm⟩
      only := fun p hp hpB => by
        obtain ⟨t, ht, rfl⟩ := (hsupp p).1 hp
        obtain ⟨q, hq, e⟩ := hpB
        have hlt := hnear t ht ⟨planePoint q, ⟨q, hq, rfl⟩, congrArg Prod.fst e⟩
        refine ⟨_, hlt, ?_⟩
        rw [haxisPt _ hlt, mul_div_cancel₀ _ hδ0.ne', add_sub_cancel] }
  obtain ⟨v, hv⟩ := W.exists_unit_mk_twisted (u := u) hφ (s * n)
  refine ⟨v, ?_⟩
  -- the tangles with flat heights
  have hx' : IsTransverseField x (Ioo (1 / 2 - δ) (1 / 2 + δ)) ν :=
    hν.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfam : ∀ (m : ℤ) {P Q : ℝ → FramedPoint F} (hP : IsTangle (oneArc P))
      (hQ : IsTangle (oneArc Q)),
      (∀ t ∈ Icc (0 : ℝ) 1,
        P t = turnPoint (x t, a + t * (b - a)) (ν t) 1 (m * turnAngle (1 / 2) (δ / 2) t)) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        Q t = turnPoint (x t, h₁ t) (ν t) δ (m * turnAngle (1 / 2) (δ / 2) t)) →
      (StatedTangle.ofStrands _ hP σ).IsIsotopic (.ofStrands _ hQ σ) := by
    intro m P Q hP hQ h0 h1
    refine StatedTangle.isIsotopic_turnPoint_of_family σ hx' hδ0 (by linarith)
      (contDiff_const.mul (isAngle_turnAngle (half_pos hδ0) (by linarith)).1)
      (exists_middleTurns_eq m hδ0 (by linarith)) (g := fun q => x q.2)
      (h := fun q => (1 - q.1) * (a + q.2 * (b - a)) + q.1 * h₁ q.2)
      (l := fun q => (1 - q.1) * 1 + q.1 * δ)
      (hx.smooth.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) ?_ (by fun_prop)
      (fun _ _ => hx) (fun _ _ _ _ _ => rfl)
      (fun r hr _ _ => Tangle.convexComb_pos hr one_pos hδ0)
      (fun r hr t ht => Tangle.convexComb_mem hr (linearHeight_mem ha hb ht)
        (plateauHeight_mem ha hb t))
      (fun _ _ => hinj) (fun r _ _ e => hab ?_) hP hQ
      (fun t ht => by simp [h0 t ht]) fun t ht => by simp [h1 t ht]
    · have := contDiff_plateauHeight a b
      exact (show ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * (a + q.2 * (b - a)) + q.1 * h₁ q.2 by
        fun_prop).contDiffOn
    · simp only [h₁, h10, h11] at e
      linear_combination e
  have hT₂ : IsTangle (oneArc fun t =>
      turnPoint (x t, h₁ t) (ν t) δ (n * turnAngle (1 / 2) (δ / 2) t)) :=
    hx.isTangle_turnPoint hx' hδ0 (by linarith)
      (contDiff_const.mul (isAngle_turnAngle (half_pos hδ0) (by linarith)).1)
      (exists_middleTurns_eq n hδ0 (by linarith)) (contDiff_plateauHeight a b).contDiffOn
      contDiffOn_const (fun _ _ => hδ0) (fun t _ => plateauHeight_mem ha hb t) hinj
      fun _ => by rw [h10, h11]; exact hab
  rw [StatedSkeinAlgebra.mk_congr (hfam n hT hT₂ (fun _ _ => rfl) fun _ _ => rfl),
    StatedSkeinAlgebra.mk_congr (hfam 0 hl (hvert hδ0) (fun t _ => by
      rw [turnPoint_eq_vertPoint _ _ _ _ ⟨0, by simp⟩]; rfl) fun t _ => by
      rw [turnPoint_eq_vertPoint _ _ _ _ ⟨0, by simp⟩]), ← hv]
  refine StatedSkeinAlgebra.mk_congr (StatedTangle.isIsotopic_of_statedEnds_eq ?_ ?_)
  · -- the framed points
    have hpt : ∀ w : ℝ, |w| < 1 →
        columnFramed φ c₀ δ (axis w, twistFrame ((s * n : ℤ) * oneTurn (2 * w))) =
          turnPoint (x (1 / 2 + δ * w), h₁ (1 / 2 + δ * w)) (ν (1 / 2 + δ * w)) δ
            (n * turnAngle (1 / 2) (δ / 2) (1 / 2 + δ * w)) := fun w hw => by
      obtain ⟨h1, h2⟩ := hin w hw.le
      rw [turnAngle_eq (half_pos hδ0) (by linarith) (k := 0)
        (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)]
      rw [show (1 / 2 + δ * w - 1 / 2 - ((0 : ℤ) : ℝ)) / (δ / 2) = 2 * w by
        push_cast; field_simp; ring]
      have hplane : planePoint (axis w) = !₂[0, w] := by
        ext i; fin_cases i <;> simp [planePoint, axis]
      refine TotalSpace.ext ?_ (heq_of_eq ?_)
      · rw [proj_columnFramed]
        refine Prod.ext ?_ ?_
        · show φ (planePoint (axis w)) = _
          rw [hplane, (hφaxis w hw.le).1]
          rfl
        · show c₀ + δ * axis w 2 = h₁ _
          rw [hmid _ (hin w hw.le)]
          simp [axis, c₀]
      refine (mfderiv_windowMap_apply hφc contDiff_const _ _).trans ?_
      have h3 : planePoint (twistFrame (((s * n : ℤ) : ℝ) * oneTurn (2 * w))) =
          Real.sin (((s * n : ℤ) : ℝ) * oneTurn (2 * w)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [planePoint, twistFrame]
      simp only [h3]
      refine Prod.ext ?_ ?_
      · refine ((mfderiv (𝓡 2) (𝓡∂ 2) φ !₂[0, w]).map_smul _ _).trans ?_
        rw [(hφaxis w hw.le).2]
        show Real.sin _ • (show EuclideanSpace ℝ (Fin 2) from (δ * s) • ν (1 / 2 + δ * w)) = _
        rw [smul_smul]
        simp only [turnPoint]
        congr 1
        rcases hs with h | h <;> simp [h, mul_comm]
      · rcases hs with h | h <;> simp [h, turnPoint, twistFrame]
    rw [W.support_twisted]
    ext p
    rw [Tangle.mem_support_iff_strands]
    constructor
    · rintro ⟨i | i, t, ht, rfl⟩
      · exact i.elim0
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      by_cases hw : |(t - 1 / 2) / δ| < 1
      · refine .inr ⟨_, abs_lt.1 hw, ?_⟩
        beta_reduce
        rw [hpt _ hw, mul_div_cancel₀ _ hδ0.ne', add_sub_cancel]
        rfl
      · have hout : turnPoint (x t, h₁ t) (ν t) δ (n * turnAngle (1 / 2) (δ / 2) t) =
            vertPoint (x t) (h₁ t) δ := turnPoint_eq_vertPoint _ _ _ _
          (exists_middleTurns_eq n hδ0 (by linarith) t ht' (by
            rw [not_lt, abs_div, abs_of_pos hδ0, one_le_div hδ0] at hw; linarith))
        refine .inl ⟨(hsupp _).2 ⟨t, ht', hout.symm⟩, fun ⟨q, hq, e⟩ => hw (hnear t ht' ?_)⟩
        exact ⟨planePoint q, ⟨q, hq, rfl⟩, congrArg Prod.fst e⟩
    · rintro (⟨hp, hpo⟩ | ⟨w, hw, rfl⟩)
      · obtain ⟨t, ht, rfl⟩ := (hsupp p).1 hp
        refine ⟨.inr ⟨0, Nat.one_pos⟩, t, ht, turnPoint_eq_vertPoint _ _ _ _
          (exists_middleTurns_eq n hδ0 (by linarith) t ht (le_of_not_gt fun hlt => hpo ?_))⟩
        have hw : |(t - 1 / 2) / δ| < 1 := by
          rw [abs_div, abs_of_pos hδ0, div_lt_one hδ0]; linarith
        refine ⟨axis ((t - 1 / 2) / δ), LineKink.axis_mem_modelBox.2 hw, ?_⟩
        have e := congrArg (fun P : FramedPoint F => P.proj) (haxisPt _ hw)
        rw [mul_div_cancel₀ _ hδ0.ne', add_sub_cancel] at e
        exact e
      · obtain ⟨h1, h2⟩ := hin w (abs_lt.2 hw).le
        exact ⟨.inr ⟨0, Nat.one_pos⟩, 1 / 2 + δ * w, ⟨by linarith, by linarith⟩,
          (hpt w (abs_lt.2 hw)).symm⟩
  · rw [W.statedEnds_twisted]
    refine congrArg range (funext fun p => Prod.ext ?_ rfl)
    rfl

/-- An arc over a shadow regularly homotopic to an injective one, the middle resting, with height at
constant speed, is a unit multiple of the upright arc over that one. -/
theorem IsProperArc_o.exists_unit_mk_linearArc [SecondCountableTopology F]
    (hy : IsProperArc_o y) (hyinj : InjOn y (Icc 0 1)) {g : ℝ × ℝ → F}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1))
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, IsProperArc_o fun t => g (s, t))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = x t) (h1 : ∀ t ∈ Icc (0 : ℝ) 1, g (1, t) = y t)
    {d : ℝ} (hd : 0 < d)
    (hrest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |t - 1 / 2| < d → g (s, t) = y t)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≠ b)
    {P : ℝ → FramedPoint F} (hP : IsTangle (oneArc P))
    (hproj : ∀ t ∈ Icc (0 : ℝ) 1, (P t).proj = (x t, a + t * (b - a)))
    (σ : Fin 1 × Bool → ℤˣ) (hl : IsTangle (oneArc (linearPoints y a b))) :
    ∃ v : Rˣ, StatedSkeinAlgebra.mk o u (.ofStrands _ hP σ) =
      (v : R) • StatedSkeinAlgebra.mk o u (.ofStrands _ hl σ) := by
  obtain ⟨N, hN⟩ := exists_transverseField o
  have hx : IsProperArc_o x := (hp 0 (left_mem_Icc.2 zero_le_one)).congr fun t ht => (h0 t ht).symm
  obtain ⟨n, hn⟩ := hx.exists_turns (hN hx) hP hproj σ
  obtain ⟨δ, hev, hδ⟩ := ((hy.exists_unit_mk_turned o u hyinj ha hb hab (hN hy) σ hl).and
    (Ioo_mem_nhdsGT (lt_min (show (0 : ℝ) < 1 / 4 by norm_num) hd))).exists
  obtain ⟨hδ0, hδ'⟩ := hδ
  simp only [lt_min_iff] at hδ'
  obtain ⟨hδ4, hδd⟩ := hδ'
  obtain ⟨hTx, hiso⟩ := hn δ ⟨hδ0, hδ4.le⟩
  have hθ : ContDiff ℝ ∞ fun t => (n : ℝ) * turnAngle (1 / 2) (δ / 2) t :=
    contDiff_const.mul (isAngle_turnAngle (half_pos hδ0) (by linarith)).1
  have hy' : IsTransverseField y (Ioo (1 / 2 - δ) (1 / 2 + δ))
      fun t => N (y t) (shadowVelocity y t) :=
    (hN hy).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlin : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    linearHeight_mem ha hb ht
  have hsep : ∀ {z : ℝ → F}, InjOn (fun t => (z t, a + t * (b - a))) (Icc 0 1) := by
    intro z s _ t _ e
    exact mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel (congrArg Prod.snd e))
  have hTy := hy.isTangle_turnPoint (h := fun t => a + t * (b - a)) (l := fun _ => 1) hy' hδ0
    (by linarith) hθ (exists_middleTurns_eq n hδ0 hδ4.le) (by fun_prop) contDiffOn_const
    (fun _ _ => one_pos) hlin hsep fun _ e => hab (by simpa using e)
  obtain ⟨v, hv⟩ := hev n hTy
  refine ⟨v, ?_⟩
  rw [StatedSkeinAlgebra.mk_congr hiso, ← hv]
  refine StatedSkeinAlgebra.mk_congr (StatedTangle.isIsotopic_turnPoint_of_family σ hy' hδ0
    (by linarith) hθ (exists_middleTurns_eq n hδ0 hδ4.le) (g := g)
    (h := fun q => a + q.2 * (b - a)) (l := fun _ => 1) hg (by fun_prop) contDiffOn_const hp
    (fun r hr t ht h => hrest r hr t ht (h.trans hδd)) (fun _ _ _ _ => one_pos)
    (fun _ _ => hlin) (fun _ _ => hsep) (fun _ _ _ e => hab (by simpa using e)) hTx hTy
    (fun t ht => ?_) fun t ht => ?_)
  · rw [h0 t ht]
    rcases lt_or_ge |t - 1 / 2| δ with hlt | hge
    · have hint : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
      have heq : x =ᶠ[𝓝[Icc (0 : ℝ) 1] t] y := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
            (show |id t - 1 / 2| < δ from hlt))] with r hr hr'
        rw [← h0 r hr]
        exact hrest 0 (left_mem_Icc.2 zero_le_one) r hr (lt_trans hr' hδd)
      rw [show shadowVelocity x t = shadowVelocity y t from congrArg
        (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ))
        (heq.mfderivWithin_eq (heq.self_of_nhdsWithin ht)), heq.self_of_nhdsWithin ht]
    · rw [turnPoint_eq_vertPoint _ _ _ _ (exists_middleTurns_eq n hδ0 hδ4.le t ht (by linarith)),
        turnPoint_eq_vertPoint _ _ _ _ (exists_middleTurns_eq n hδ0 hδ4.le t ht (by linarith))]
  · rw [h1 t ht]

end Canon.Skein

end
