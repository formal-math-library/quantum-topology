/-
Tests for framed tangles.
-/
import Canon.Topology.Knot.Kontsevich.FramedTangle
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations
import Canon.Lemmas.Kontsevich.GenericPushoff

/-!
# Tests for framed tangles

* The pushoff moves a point along the unit normal part of the framing, and a framed tangle whose
  height is in general position has small pushoffs in general position that do not meet it.
* A strand whose framing turns once has generic pushoffs at every positive distance and the
  coefficient `1 / 2` in degree one; the bead on a wire has generic small pushoffs, and a bead in a
  horizontal plane has none.  A pushoff by a fixed distance may meet another strand.
* A circle in a vertical plane, framed by the normal of the plane, has generic pushoffs, though the
  tops of the circle and of its pushoffs are equally high.
* Chord series act on the series of a component; in degree zero the empty diagram acts trivially.
* Associating families: two crossings on three strands, with an associating tangle that moves the
  middle end, and pieces of different widths.
-/

noncomputable section

section FramedTangleTests

open Set Filter Topology Real MeasureTheory

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Â " X:max => TangleSkeleton.CompletedChordModule ℂ X

namespace FramedTangle

section General

open GenericPushoff
open scoped ContDiff

variable {X : TangleSkeleton} (L : FramedTangle X)

/-- The pushoff moves a point along the unit normal vector. -/
theorem pushoff_eq (ε : ℝ) (c : X.Component) (s : ℝ) :
    L.pushoff ε c s = L.curve c s + ε • unitNormal (L.curve c) (L.frame c) s := by
  rw [unitNormal, smul_smul, ← div_eq_mul_inv]
  rfl

/-- The parameters of a component, with both ends. -/
def closedDomain (X : TangleSkeleton) : X.Component → Set ℝ
  | .inl _ => Icc 0 (2 * Real.pi)
  | .inr _ => Icc 0 1

/-- The closed domains are compact. -/
theorem isCompact_closedDomain (c : X.Component) : IsCompact (closedDomain X c) := by
  rcases c with i | j <;> exact isCompact_Icc

/-- They contain the domains. -/
theorem paramDomain_subset (c : X.Component) : X.paramDomain c ⊆ closedDomain X c := by
  rcases c with i | j
  exacts [Ico_subset_Icc_self, subset_rfl]

/-- A component and its frame are repeated after the time `p`. -/
def IsPeriod (c : X.Component) (p : ℝ) : Prop :=
  ∀ r, L.curve c (r + p) = L.curve c r ∧ L.frame c (r + p) = L.frame c r

/-- Circles have the periods of the exponential function. -/
theorem isPeriod_inl (i : Fin X.circles) {s t : ℝ} (h : Circle.exp t = Circle.exp s) :
    L.IsPeriod (.inl i) (t - s) := fun r => by
  have e : Circle.exp (r + (t - s)) = Circle.exp r := by
    rw [Circle.exp_add, Circle.exp_sub, h, div_self', mul_one]
  exact ⟨congrArg (L.circ i) e, congrArg (L.circFrame i) e⟩

/-- Zero is a period. -/
theorem isPeriod_zero (c : X.Component) : L.IsPeriod c 0 := fun r => by simp

/-- Every parameter is carried into the domain by a period. -/
theorem exists_isPeriod {c : X.Component} {s : ℝ} (hs : s ∈ closedDomain X c) :
    ∃ p, L.IsPeriod c p ∧ s + p ∈ X.paramDomain c := by
  rcases c with i | j
  · obtain ⟨t, ht, e⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos s
    exact ⟨t - s, L.isPeriod_inl i e.symm, (add_sub_cancel s t).symm ▸ ht⟩
  · exact ⟨0, L.isPeriod_zero _, (add_zero s).symm ▸ hs⟩

/-- A tangle is embedded: parameters of the same point differ by a period. -/
theorem eq_of_curve_eq {c c' : X.Component} {s t : ℝ} (hs : s ∈ closedDomain X c)
    (ht : t ∈ closedDomain X c') (h : L.curve c s = L.curve c' t) :
    c = c' ∧ L.IsPeriod c (t - s) := by
  rcases c with i | j <;> rcases c' with i' | j'
  · have e := @L.injective (.inl (i, Circle.exp s)) (.inl (i', Circle.exp t)) h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at e
    exact ⟨congrArg Sum.inl e.1, L.isPeriod_inl i e.2.symm⟩
  · have e := @L.injective (.inl (i, Circle.exp s)) (.inr (j', ⟨t, ht⟩)) h
    simp at e
  · have e := @L.injective (.inr (j, ⟨s, hs⟩)) (.inl (i', Circle.exp t)) h
    simp at e
  · have e := @L.injective (.inr (j, ⟨s, hs⟩)) (.inr (j', ⟨t, ht⟩)) h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at e
    have e' : s = t := congrArg Subtype.val e.2
    refine ⟨congrArg Sum.inr e.1, ?_⟩
    rw [e', sub_self]
    exact L.isPeriod_zero _

/-- The points of a tangle lie on its components. -/
theorem exists_curve_eq (p : X.Point) : ∃ c, ∃ t ∈ closedDomain X c, L.curve c t = L.toFun p := by
  rcases p with ⟨i, z⟩ | ⟨j, t⟩
  · obtain ⟨t, ht, e⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg z)
    exact ⟨.inl i, t, Ico_subset_Icc_self ht,
      congrArg (L.circ i) (e.symm.trans (Circle.exp_arg z))⟩
  · exact ⟨.inr j, t, t.2, rfl⟩

/-- The components are smooth curves, and their frames are smooth. -/
theorem contDiff_curve (c : X.Component) :
    ContDiff ℝ ∞ (L.curve c) ∧ ContDiff ℝ ∞ (L.frame c) := by
  rcases c with i | j
  exacts [⟨L.circ_contDiff i, L.circFrame_contDiff i⟩, ⟨L.arc_contDiff j, L.arcFrame_contDiff j⟩]

/-- The components are immersed, and their frames are nowhere tangent. -/
theorem regular {c : X.Component} {s : ℝ} (hs : s ∈ closedDomain X c) :
    deriv (L.curve c) s ≠ 0 ∧ ∀ a : ℝ, L.frame c s ≠ a • deriv (L.curve c) s := by
  rcases c with i | j
  exacts [⟨L.circ_deriv_ne_zero i s, L.circFrame_ne i s⟩,
    ⟨L.arc_deriv_ne_zero j s hs, L.arcFrame_ne j s hs⟩]

/-- The derivative of a function is repeated with the function. -/
theorem deriv_of_period {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {p : ℝ}
    (h : ∀ r, f (r + p) = f r) (r : ℝ) : deriv f (r + p) = deriv f r := by
  rw [← deriv_comp_add_const, funext h]

/-- A period repeats the pushoffs. -/
theorem IsPeriod.pushoff {L : FramedTangle X} {c : X.Component} {p : ℝ} (h : L.IsPeriod c p)
    (ε r : ℝ) : L.pushoff ε c (r + p) = L.pushoff ε c r := by
  simp only [pushoff_eq, unitNormal, (h r).1, (h r).2, deriv_of_period (fun r => (h r).1) r]

/-- The heights of a pushoff. -/
theorem pushoff_height (ε : ℝ) (c : X.Component) : (fun s => L.pushoff ε c s 2) =
    fun s => L.curve c s 2 + ε * unitNormal (L.curve c) (L.frame c) s 2 :=
  funext fun s => by simp [pushoff_eq]

/-- The heights of a component are smooth, and so are those of its unit normal vectors. -/
theorem contDiffAt_height {c : X.Component} {s : ℝ} (hs : s ∈ closedDomain X c) :
    ContDiffAt ℝ 2 (fun s => L.curve c s 2) s ∧
      ContDiffAt ℝ 2 (fun s => unitNormal (L.curve c) (L.frame c) s 2) s := by
  have h := L.contDiff_curve c
  have h' := L.regular hs
  have hp : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) => x 2) :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact ⟨hp.contDiffAt.comp s (contDiffAt_infty.1 h.1.contDiffAt 2),
    hp.contDiffAt.comp s (contDiffAt_infty.1 (contDiffAt_unitNormal h.1 h.2 h'.2 h'.1) 2)⟩

/-- The pushoffs depend continuously on the distance and on the point. -/
theorem tendsto_pushoff {c : X.Component} {s : ℝ} (hs : s ∈ closedDomain X c) {α : Type*}
    {l : Filter α} {u : α → ℝ × ℝ} (hu : Tendsto u l (𝓝 (0, s))) :
    Tendsto (fun a => L.pushoff (u a).1 c (u a).2) l (𝓝 (L.curve c s)) := by
  have h := L.contDiff_curve c
  have h' := L.regular hs
  have e : ContinuousAt (fun z : ℝ × ℝ => L.curve c z.2 +
      z.1 • unitNormal (L.curve c) (L.frame c) z.2) (0, s) :=
    (h.1.continuous.continuousAt.comp_of_eq continuousAt_snd rfl).add (continuousAt_fst.smul
      ((contDiffAt_unitNormal h.1 h.2 h'.2 h'.1).continuousAt.comp_of_eq continuousAt_snd rfl))
  simpa [pushoff_eq, Function.comp_def] using e.tendsto.comp hu

/-- General position holds at all parameters of the closed domains. -/
theorem strictMorse_closed (hL : L.IsStrictMorse) {c c' : X.Component} {s t : ℝ}
    (hs : s ∈ closedDomain X c) (ht : t ∈ closedDomain X c')
    (h0 : deriv (fun s => L.curve c s 2) s = 0) :
    deriv (deriv fun s => L.curve c s 2) s ≠ 0 ∧ (deriv (fun s => L.curve c' s 2) t = 0 →
      L.curve c s 2 = L.curve c' t 2 → L.curve c s = L.curve c' t) := by
  obtain ⟨p, hp, hsp⟩ := L.exists_isPeriod hs
  obtain ⟨p', hp', htp⟩ := L.exists_isPeriod ht
  have d {c p} (h : L.IsPeriod c p) (r) : deriv (fun s => L.curve c s 2) (r + p) =
      deriv (fun s => L.curve c s 2) r :=
    deriv_of_period (f := fun s => L.curve c s 2) (fun r => congrArg (· 2) (h r).1) r
  have h0' := (d hp s).trans h0
  refine ⟨fun h => hL.1 c _ hsp h0' ((deriv_of_period (d hp) s).trans h), fun h1 h2 => ?_⟩
  have e := hL.2 c _ hsp c' _ htp h0' ((d hp' t).trans h1) (by rw [(hp s).1, (hp' t).1, h2])
  rwa [(hp s).1, (hp' t).1] at e

/-- A framed tangle in general position stays so together with its small pushoffs. -/
theorem eventually_pushoff (hL : L.IsStrictMorse) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ c c', ∀ q ∈ closedDomain X c ×ˢ closedDomain X c',
      (deriv (fun s => L.pushoff ε c s 2) q.1 = 0 →
        deriv (deriv fun s => L.pushoff ε c s 2) q.1 ≠ 0) ∧
      (deriv (fun s => L.pushoff ε c s 2) q.1 = 0 → deriv (fun s => L.pushoff ε c' s 2) q.2 = 0 →
        L.pushoff ε c q.1 2 = L.pushoff ε c' q.2 2 → L.pushoff ε c q.1 = L.pushoff ε c' q.2) ∧
      (L.curve c' q.2 = L.pushoff ε c q.1 → ε = 0) := by
  refine eventually_all.2 fun c => eventually_all.2 fun c' => ((isCompact_closedDomain c).prod
    (isCompact_closedDomain c')).eventually_forall_of_forall_eventually fun q hq => ?_
  obtain ⟨hs, ht⟩ := hq
  obtain ⟨hf, hg⟩ := L.contDiffAt_height hs
  obtain ⟨hf', hg'⟩ := L.contDiffAt_height ht
  have t1 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (0, q)) (𝓝 (0, q.1)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have t2 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (0, q)) (𝓝 (0, q.2)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  refine .and ?_ (.and ?_ ?_)
  · simp only [pushoff_height]
    exact t1.eventually (eventually_nondegenerate hf hg fun h =>
      (L.strictMorse_closed hL hs ht h).1)
  · by_cases c1 : deriv (fun s => L.curve c s 2) q.1 = 0
    · by_cases c2 : deriv (fun s => L.curve c' s 2) q.2 = 0
      · by_cases c3 : L.curve c q.1 2 = L.curve c' q.2 2
        · obtain ⟨hnd, hst⟩ := L.strictMorse_closed hL hs ht c1
          obtain ⟨rfl, hp⟩ := L.eq_of_curve_eq hs ht (hst c2 c3)
          have t3 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2 - (q.2 - q.1))) (𝓝 (0, q))
              (𝓝 (0, q.1, q.1)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
          refine (t3.eventually (eventually_unique hf hg hnd)).mono fun z hz e1 e2 _ => ?_
          have e3 : z.2.2 = z.2.2 - (q.2 - q.1) + (q.2 - q.1) := (sub_add_cancel _ _).symm
          rw [e3, deriv_of_period (f := fun s => L.pushoff z.1 c s 2)
            (fun r => congrArg (· 2) (hp.pushoff z.1 r))] at e2
          rw [pushoff_height] at e1 e2
          rw [e3, hp.pushoff, hz e1 e2]
        · have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2 := by fun_prop
          have h := ((hc.tendsto _).comp (L.tendsto_pushoff hs t1)).prodMk_nhds
            ((hc.tendsto _).comp (L.tendsto_pushoff ht t2))
          exact (h.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds c3)).mono
            fun z hz _ _ h => (hz h).elim
      · simp only [pushoff_height]
        exact (t2.eventually (eventually_deriv_ne_zero hf' hg' c2)).mono
          fun z hz _ h => (hz h).elim
    · simp only [pushoff_height]
      exact (t1.eventually (eventually_deriv_ne_zero hf hg c1)).mono fun z hz h => (hz h).elim
  · by_cases c0 : L.curve c q.1 = L.curve c' q.2
    · obtain ⟨rfl, hp⟩ := L.eq_of_curve_eq hs ht c0
      have t3 : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2 - (q.2 - q.1))) (𝓝 (0, q))
          (𝓝 (0, q.1, q.1)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have h := L.regular hs
      refine (t3.eventually (eventually_ne_of_normal (L.contDiff_curve c).1 h.1
        (n := unitNormal (L.curve c) (L.frame c)) ?_)).mono fun z hz e => hz ?_
      · have hn := contDiffAt_unitNormal (L.contDiff_curve c).1 (L.contDiff_curve c).2 h.2 h.1
        exact (hn.continuousAt.eventually_ne (norm_ne_zero_iff.1 (by
          rw [norm_unitNormal h.2]
          exact one_ne_zero))).mono fun s h => ⟨inner_unitNormal _ _ _, h⟩
      · rw [← pushoff_eq, ← e, ← (hp _).1, sub_add_cancel]
    · have h := (L.tendsto_pushoff hs t1).prodMk_nhds
        (((L.contDiff_curve c').1.continuous.tendsto q.2).comp
          ((continuous_snd.tendsto (0, q.2)).comp t2))
      exact (h.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds c0)).mono
        fun z hz e => (hz e.symm).elim

/-- The hypothesis of the framed integral says no more than that the framed tangle itself is in
general position: then so are its pushoffs by small distances, and they do not meet it.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem isEventuallyGenericPushoff_iff : L.IsEventuallyGenericPushoff ↔ L.IsStrictMorse := by
  refine ⟨fun h => ?_, fun hL => ?_⟩
  · obtain ⟨ε, hε⟩ := Filter.Eventually.exists h
    exact hε.2.1
  · have h := (L.eventually_pushoff hL).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    refine (h.and self_mem_nhdsWithin).mono fun ε ⟨h, hε⟩ => ⟨hε, hL, ⟨?_, ?_⟩, ?_⟩
    · exact fun c s hs => (h c c (s, s) ⟨paramDomain_subset c hs, paramDomain_subset c hs⟩).1
    · exact fun c s hs c' t ht =>
        (h c c' (s, t) ⟨paramDomain_subset c hs, paramDomain_subset c' ht⟩).2.1
    · refine Set.disjoint_left.2 fun x hx hx' => hε.ne' ?_
      obtain ⟨c, s, hs, rfl⟩ := mem_iUnion.1 hx'
      obtain ⟨p, hp⟩ := hx
      obtain ⟨c', t, ht, e⟩ := L.exists_curve_eq p
      exact (h c c' (s, t) ⟨paramDomain_subset c hs, ht⟩).2.2 (e.trans hp)

end General

end FramedTangle

/-- The strand of `Tangle.signedStrands [1] 1` is `s ↦ (1, 0, s)`. -/
theorem signedStrands_one_arc (k : Fin (TangleSkeleton.signedStrands [1]).arcs) :
    (Tangle.signedStrands [1] 1 one_pos).arc k = fun s => !₂[1, 0, s] := by
  obtain ⟨k, hk⟩ := k
  obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
  have h1 : [(1 : ℤˣ)].get ⟨0, hk⟩ = 1 := rfl
  funext s
  simp [Tangle.signedStrands]
  exact fun h => absurd h1 h

/-- The velocity of the vertical strand. -/
theorem hasDerivAt_vertical (s : ℝ) :
    HasDerivAt (fun s : ℝ => (!₂[1, 0, s] : ℝ³)) !₂[0, 0, 1] s := by
  have hd : HasDerivAt (fun s : ℝ => ![(1 : ℝ), 0, s]) ![0, 0, 1] s :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [hasDerivAt_const s (1 : ℝ), hasDerivAt_const s (0 : ℝ), hasDerivAt_id' s]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s hd

/-- The vertical strand `s ↦ (1, 0, s)`, `0 ≤ s ≤ 1`, with the framing
`(-sin 2πs, cos 2πs, 0)`: one full twist, framing `+1`. -/
def twistedStrand : FramedTangle (TangleSkeleton.signedStrands [1]) where
  toTangle := Tangle.signedStrands [1] 1 one_pos
  circFrame i := i.elim0
  arcFrame _ s := !₂[-Real.sin (2 * π * s), Real.cos (2 * π * s), 0]
  circFrame_contDiff i := i.elim0
  arcFrame_contDiff _ := contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  circFrame_ne i := i.elim0
  arcFrame_ne j s _ c h := by
    rw [signedStrands_one_arc, (hasDerivAt_vertical s).deriv] at h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp at h0 h1
    have := sin_sq_add_cos_sq (2 * π * s)
    rw [h0, h1] at this
    norm_num at this
  arcFrame_end _ b := by cases b <;> simp

theorem twistedStrand_curve (k : Fin (TangleSkeleton.signedStrands [1]).arcs) (s : ℝ) :
    twistedStrand.curve (.inr k) s = !₂[1, 0, s] := by
  show (Tangle.signedStrands [1] 1 one_pos).arc k s = _
  rw [signedStrands_one_arc]

theorem twistedStrand_pushoff (ε : ℝ) (k : Fin (TangleSkeleton.signedStrands [1]).arcs)
    (s : ℝ) : pushoffCurves twistedStrand.curve twistedStrand.frame ε (.inr k) s =
      !₂[1 - ε * Real.sin (2 * π * s), ε * Real.cos (2 * π * s), s] := by
  have hf : twistedStrand.frame (.inr k) s =
    !₂[-Real.sin (2 * π * s), Real.cos (2 * π * s), 0] := rfl
  have hn : ‖(!₂[-Real.sin (2 * π * s), Real.cos (2 * π * s), 0] : ℝ³)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three, sin_sq_add_cos_sq]
  refine (twistedStrand.pushoff_eq ε (.inr k) s).trans ?_
  rw [GenericPushoff.unitNormal_of_inner_eq_zero, hf, hn, twistedStrand_curve]
  · ext i
    fin_cases i <;> simp; ring
  · rw [funext (twistedStrand_curve k), (hasDerivAt_vertical s).deriv, hf]
    simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- The feet of a single chord from a point to its own pushoff. -/
theorem framedPairingFoot_self {X : TangleSkeleton} (c : X.Component) (s : ℝ) (b : Bool) :
    framedPairingFoot (fun _ : Fin 1 => ((c, s), (c, s))) (0, b) = .foot c b.toNat := by
  simp only [framedPairingFoot, ite_self]
  congr 1
  cases b
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => by simp)
  · refine Finset.card_eq_one.2 ⟨(0, false), Finset.eq_singleton_iff_unique_mem.2
      ⟨by simp, fun i hi => ?_⟩⟩
    obtain ⟨i, b'⟩ := i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    cases b' <;> simp_all

theorem image_framedPairingFoot_self {X : TangleSkeleton} (c : X.Component) (s : ℝ) :
    Finset.univ.image (framedPairingFoot (fun _ : Fin 1 => ((c, s), (c, s)))) =
      {.foot c 0, .foot c 1} := by
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Fin.exists_fin_one,
    Bool.exists_bool, framedPairingFoot_self, Bool.toNat_false, Bool.toNat_true,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

/-- The one-chord diagram joining the feet `0` and `1` of the component `c`. -/
def selfChordDiagram {X : TangleSkeleton} (c : X.Component) : JacobiDiagram X Empty where
  ends := {.foot c 0, .foot c 1}
  pair := Equiv.swap (.foot c 0) (.foot c 1)
  pair_pair _ := Equiv.swap_apply_self _ _ _
  pair_eq_self e := by
    rw [← not_iff_not, not_not, ← ne_eq, Equiv.swap_apply_ne_self_iff]
    simp
  inner_mem v k k' h := by simp at h

/-- `selfChordDiagram c` as an order-`1` chord diagram. -/
def selfChord {X : TangleSkeleton} (c : X.Component) : X.ChordGenerator 1 :=
  ⟨selfChordDiagram c, fun e he => by
    simp only [selfChordDiagram, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    exacts [⟨c, 0, rfl⟩, ⟨c, 1, rfl⟩], by
    have h : (JacobiDiagram.HalfEdge.foot c 0 : JacobiDiagram.HalfEdge X Empty) ≠ .foot c 1 := by
      simp
    have hf : ∀ x ∈ (selfChordDiagram c).ends, x.isInner = false := fun x hx => by
      simp only [selfChordDiagram, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rfl
    rw [JacobiDiagram.degree, Finset.filter_false_of_mem fun x hx => by simp [hf x hx],
      Finset.filter_true_of_mem fun x hx => by simp [hf x hx]]
    simp [selfChordDiagram, Finset.card_pair h]⟩

theorem isFramedPairingDiagram_selfChordDiagram {X : TangleSkeleton} (c : X.Component) (s : ℝ) :
    IsFramedPairingDiagram (fun _ : Fin 1 => ((c, s), (c, s))) (selfChordDiagram c) := by
  refine ⟨by rw [image_framedPairingFoot_self]; rfl, fun j => ?_⟩
  obtain rfl := Subsingleton.elim j 0
  rw [framedPairingFoot_self, framedPairingFoot_self]
  exact Equiv.swap_apply_left _ _

/-- The chord from a point to its own pushoff gives exactly `selfChordDiagram`. -/
theorem eq_selfChordDiagram {X : TangleSkeleton} (c : X.Component) (s : ℝ)
    (D : JacobiDiagram X Empty)
    (hD : IsFramedPairingDiagram (fun _ : Fin 1 => ((c, s), (c, s))) D) :
    D = selfChordDiagram c := by
  have hends : D.ends = {.foot c 0, .foot c 1} := by rw [hD.1, image_framedPairingFoot_self]
  have h01 : D.pair (.foot c 0) = .foot c 1 := by
    have h := hD.2 0
    rwa [framedPairingFoot_self, framedPairingFoot_self] at h
  refine JacobiDiagram.ext hends (funext fun e => ?_)
  show D.pair e = Equiv.swap (.foot c 0) (.foot c 1) e
  by_cases e0 : e = .foot c 0
  · rw [e0, h01, Equiv.swap_apply_left]
  by_cases e1 : e = .foot c 1
  · rw [e1, Equiv.swap_apply_right, ← h01, D.pair_pair]
  rw [Equiv.swap_apply_of_ne_of_ne e0 e1, D.pair_eq_self, hends]
  simp [e0, e1]

/-- `K_ε` lies at distance exactly `|ε|` from `K`. Fails if the shift is `ε ν` with `ν`
unnormalised.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem FramedTangle.norm_pushoff_sub {X : TangleSkeleton} (L : FramedTangle X) (ε : ℝ)
    (c : X.Component) (s : ℝ) (hs : s ∈ X.paramDomain c) :
    ‖L.pushoff ε c s - L.curve c s‖ = |ε| := by
  rw [L.pushoff_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, GenericPushoff.norm_unitNormal
    (L.regular (FramedTangle.paramDomain_subset c hs)).2, mul_one]

/-- `K_ε` is moved at right angles to `K`. Fails for a shift along a vector that represents the
framing without being normal.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem FramedTangle.inner_pushoff_sub {X : TangleSkeleton} (L : FramedTangle X) (ε : ℝ)
    (c : X.Component) (s : ℝ) :
    inner ℝ (deriv (L.curve c) s) (L.pushoff ε c s - L.curve c s) = 0 := by
  rw [L.pushoff_eq, add_sub_cancel_left, inner_smul_right, GenericPushoff.inner_unitNormal,
    mul_zero]

/-- Frames of a tangle that represent the same framing, that is, are positive multiples of each
other up to tangent vectors, give the same pushoffs.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem FramedTangle.pushoff_congr {X : TangleSkeleton} {L L' : FramedTangle X}
    (h : L'.curve = L.curve) (hν : ∀ c s, ∃ a b : ℝ, 0 < a ∧
      L'.frame c s = a • L.frame c s + b • deriv (L.curve c) s) (ε : ℝ) :
    L'.pushoff ε = L.pushoff ε := by
  funext c s
  obtain ⟨a, b, ha, e⟩ := hν c s
  have hp : (ℝ ∙ deriv (L.curve c) s)ᗮ.starProjection (L'.frame c s) =
      a • (ℝ ∙ deriv (L.curve c) s)ᗮ.starProjection (L.frame c s) := by
    rw [e, map_add, map_smul, map_smul,
      Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
  rw [L'.pushoff_eq, L.pushoff_eq, h, GenericPushoff.unitNormal, GenericPushoff.unitNormal, hp,
    norm_smul, Real.norm_of_nonneg ha.le]
  congr 2
  rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]

/-- For positive `ε` the copy `K_ε` lies on the side of `K` to which the framing points. Fails for a
shift against the framing.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem FramedTangle.inner_frame_pushoff_sub_pos {X : TangleSkeleton} (L : FramedTangle X) {ε : ℝ}
    (hε : 0 < ε) {c : X.Component} {s : ℝ} (hs : s ∈ X.paramDomain c) :
    0 < inner ℝ (L.frame c s) (L.pushoff ε c s - L.curve c s) := by
  have h := GenericPushoff.starProjection_ne_zero
    (L.regular (FramedTangle.paramDomain_subset c hs)).2
  rw [L.pushoff_eq, add_sub_cancel_left, inner_smul_right, GenericPushoff.unitNormal,
    inner_smul_right, ← Submodule.starProjection_eq_self_iff.2
      (Submodule.starProjection_apply_mem _ (L.frame c s)),
    ← Submodule.inner_starProjection_left_eq_right, real_inner_self_eq_norm_sq,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  have := norm_pos_iff.2 h
  positivity

/-- At an end of an arc that leaves the box at right angles to the framing `(0, 1, 0)`, the copy
`K_ε` is the end moved by `+ε` in `y`. Fails for a shift against the framing or along another
vector.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem FramedTangle.pushoff_arc_end {X : TangleSkeleton} (L : FramedTangle X) (ε : ℝ)
    (j : Fin X.arcs) (b : Bool) (h : deriv (L.arc j) (if b then 1 else 0) 1 = 0) :
    L.pushoff ε (.inr j) (if b then 1 else 0) = L.arc j (if b then 1 else 0) + !₂[0, ε, 0] := by
  have hf : L.frame (.inr j) (if b then 1 else 0) = !₂[0, 1, 0] := L.arcFrame_end j b
  have hn : ‖(!₂[0, 1, 0] : ℝ³)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
  rw [L.pushoff_eq, GenericPushoff.unitNormal_of_inner_eq_zero, hf, hn]
  · refine congrArg₂ _ rfl ?_
    ext i
    fin_cases i <;> simp
  · rw [hf]
    change inner ℝ (deriv (L.arc j) _) _ = 0
    simpa [PiLp.inner_apply, Fin.sum_univ_three] using h

/-- The pushoff of the twisted strand is in general position exactly for `ε > 0`. Fails if the
sign condition or a Morse clause is changed.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem twistedStrand_isGenericPushoff_iff (ε : ℝ) : twistedStrand.IsGenericPushoff ε ↔ 0 < ε := by
  have h1 : ∀ c s, deriv (fun s => twistedStrand.curve c s 2) s ≠ 0 := by
    rintro (i | k) s
    · exact i.elim0
    simp [twistedStrand_curve]
  have h2 : ∀ c s, deriv (fun s => twistedStrand.pushoff ε c s 2) s ≠ 0 := by
    rintro (i | k) s
    · exact i.elim0
    simp [FramedTangle.pushoff, twistedStrand_pushoff]
  refine ⟨fun h => h.1, fun hε => ⟨hε, ⟨fun c s _ h => (h1 c s h).elim,
    fun c s _ _ _ _ h => (h1 c s h).elim⟩, ⟨fun c s _ h => (h2 c s h).elim,
    fun c s _ _ _ _ h => (h2 c s h).elim⟩, ?_⟩⟩
  refine Set.disjoint_left.2 fun p hp hq => ?_
  obtain ⟨(⟨i, _⟩ | ⟨k, s⟩), rfl⟩ := hp
  · exact i.elim0
  simp only [mem_iUnion, mem_image] at hq
  obtain ⟨(i | k'), s', -, e⟩ := hq
  · exact i.elim0
  rw [FramedTangle.pushoff, twistedStrand_pushoff] at e
  have e0 := congrArg (· 0) e
  have e1 := congrArg (· 1) e
  change _ = (Tangle.signedStrands [1] 1 one_pos).arc k s 0 at e0
  change _ = (Tangle.signedStrands [1] 1 one_pos).arc k s 1 at e1
  rw [signedStrands_one_arc] at e0 e1
  simp at e0 e1
  rcases e0 with h | h
  · exact hε.ne' h
  rcases e1 with h' | h'
  · exact hε.ne' h'
  have := sin_sq_add_cos_sq (2 * π * s')
  rw [h, h'] at this
  norm_num at this

/-- The twisted strand is in general position for the framed integral.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem twistedStrand_isEventuallyGenericPushoff : twistedStrand.IsEventuallyGenericPushoff :=
  twistedStrand.isEventuallyGenericPushoff_iff.2
    ((twistedStrand_isGenericPushoff_iff 1).2 one_pos).2.1

/-- The velocity of the round circle `θ ↦ (1 + cos θ / 2, 0, 1 / 2 + sin θ / 4)`. -/
theorem hasDerivAt_uprightCircle (t : ℝ) :
    HasDerivAt (fun t => (!₂[1 + cos t / 2, 0, 1 / 2 + sin t / 4] : ℝ³))
      !₂[-sin t / 2, 0, cos t / 4] t := by
  have hd : HasDerivAt (fun t => ![1 + cos t / 2, 0, 1 / 2 + sin t / 4])
      ![-sin t / 2, 0, cos t / 4] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [((hasDerivAt_cos t).div_const 2).const_add 1, hasDerivAt_const t (0 : ℝ),
        ((hasDerivAt_sin t).div_const 4).const_add (1 / 2)]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd

/-- An unknot in the vertical plane `y = 0` with the constant framing `(0, 1, 0)`. -/
def uprightCircle : FramedTangle ((TangleSkeleton.twist 0).withCircles 1) where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ _ z := !₂[1 + (z : ℂ).re / 2, 0, 1 / 2 + (z : ℂ).im / 4]
  arc j := j.elim0
  circ_contDiff _ := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero _ t h := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    rw [(hasDerivAt_uprightCircle t).deriv] at h
    have h0 := congrArg (· 0) h
    have h2 := congrArg (· 2) h
    simp at h0 h2
    nlinarith [sin_sq_add_cos_sq t]
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) h
    · obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
      have h0 := congrArg (· 0) h
      have h2 := congrArg (· 2) h
      simp at h0 h2
      rw [Circle.ext (Complex.ext h0 h2)]
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono k := k.elim0
  bottomX_strictMono k := k.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem _ z := by
    have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe z))
    have hi := abs_le.1 ((Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe z))
    simp only [tangleBoxInterior, mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hr.1, hr.2, hi.1, hi.2]
  arc_mem j := j.elim0
  circFrame _ _ := !₂[0, 1, 0]
  arcFrame j := j.elim0
  circFrame_contDiff _ := contDiff_const
  arcFrame_contDiff j := j.elim0
  circFrame_ne _ t c h := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    rw [(hasDerivAt_uprightCircle t).deriv] at h
    have h1 := congrArg (· 1) h
    simp at h1
  arcFrame_ne j := j.elim0
  arcFrame_end j := j.elim0

theorem uprightCircle_curve (i : Fin ((TangleSkeleton.twist 0).withCircles 1).circles) :
    uprightCircle.curve (.inl i) = fun t => !₂[1 + cos t / 2, 0, 1 / 2 + sin t / 4] := by
  funext t
  change (!₂[1 + ((Circle.exp t : Circle) : ℂ).re / 2, 0,
    1 / 2 + ((Circle.exp t : Circle) : ℂ).im / 4] : ℝ³) = _
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The pushoffs of the circle are its translates in the direction `y`. -/
theorem uprightCircle_pushoff (ε : ℝ) (i : Fin ((TangleSkeleton.twist 0).withCircles 1).circles) :
    uprightCircle.pushoff ε (.inl i) =
      fun t => !₂[1 + cos t / 2, ε, 1 / 2 + sin t / 4] := by
  funext t
  have hf : uprightCircle.frame (.inl i) t = !₂[0, 1, 0] := rfl
  have hn : ‖(!₂[0, 1, 0] : ℝ³)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
  rw [uprightCircle.pushoff_eq, GenericPushoff.unitNormal_of_inner_eq_zero, hf, hn,
    uprightCircle_curve]
  · ext k
    fin_cases k <;> simp
  · rw [uprightCircle_curve, (hasDerivAt_uprightCircle t).deriv, hf]
    simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- General position is asked of `K` and of `K_ε` one by one, not of the two together: the pushoffs
of the upright circle are in general position at every distance `ε > 0`, although each has its top
and its bottom as high as the circle itself.  Fails if the critical points of `K` and `K_ε` must lie
at different heights.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem uprightCircle_isGenericPushoff_iff (ε : ℝ) :
    (uprightCircle.IsGenericPushoff ε ↔ 0 < ε) ∧ ∀ c s,
      uprightCircle.pushoff ε c s 2 = uprightCircle.curve c s 2 := by
  have hh (δ t : ℝ) : (!₂[1 + cos t / 2, δ, 1 / 2 + sin t / 4] : ℝ³) 2 = 1 / 2 + sin t / 4 := rfl
  have hd : deriv (fun s => 1 / 2 + sin s / 4) = fun s => cos s / 4 :=
    funext fun s => (((hasDerivAt_sin s).div_const 4).const_add (1 / 2)).deriv
  have hd' (s : ℝ) : deriv (fun s => cos s / 4) s = -sin s / 4 :=
    ((hasDerivAt_cos s).div_const 4).deriv
  have key (δ : ℝ) (γ : ((TangleSkeleton.twist 0).withCircles 1).Component → ℝ → ℝ³)
      (hγ : ∀ i, γ (.inl i) = fun t => !₂[1 + cos t / 2, δ, 1 / 2 + sin t / 4]) :
      IsStrictMorseCurveFamily ((TangleSkeleton.twist 0).withCircles 1).paramDomain γ := by
    refine ⟨?_, ?_⟩
    · rintro (i | j) s _ h0 h1
      · simp only [hγ, hh, hd] at h0 h1
        rw [hd'] at h1
        nlinarith [sin_sq_add_cos_sq s]
      · exact j.elim0
    · rintro (i | j) s _ (i' | j') t _ h0 h1 h2
      · simp only [hγ, hh, hd] at h0 h1 h2 ⊢
        have e : cos s = cos t := by linarith
        have e' : sin s = sin t := by linarith
        rw [e, e']
      · exact j'.elim0
      · exact j.elim0
      · exact j.elim0
  refine ⟨⟨fun h => h.1, fun hε => ⟨hε, key 0 _ uprightCircle_curve,
    key ε _ (uprightCircle_pushoff ε), Set.disjoint_left.2 fun p hp hq => ?_⟩⟩, ?_⟩
  · obtain ⟨⟨i, z⟩ | ⟨j, _⟩, rfl⟩ := hp
    · simp only [mem_iUnion, mem_image] at hq
      obtain ⟨i' | j', s, -, e⟩ := hq
      · rw [uprightCircle_pushoff] at e
        exact hε.ne' (congrArg (fun v : ℝ³ => v 1) e)
      · exact j'.elim0
    · exact j.elim0
  · rintro (i | j) s
    · rw [uprightCircle_pushoff, uprightCircle_curve]
      rfl
    · exact j.elim0

/-- The height on the bead of the bead on a wire is `1 / 2 + 3 sin θ / 10`: not constant, with
critical points exactly where `cos θ = 0` (the top and the bottom of the bead). Fails if the bead
lies in the plane `z = 1 / 2`.
Catalogue: qt-con-the-bead-on-wire-tangle-a-z-x. -/
theorem beadOnWire_height (i : Fin TangleSkeleton.beadOnWire.circles) (θ : ℝ) :
    FramedTangle.beadOnWire.curve (.inl i) θ 2 = 1 / 2 + 3 * Real.sin θ / 10 := by
  show 1 / 2 + 3 * ((Circle.exp θ : Circle) : ℂ).im / 10 = _
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The bead on a wire is in general position: the heights of the bead have two critical points,
with different values and nondegenerate, and those of the wire have none. So the framed integral
can be taken of it. Fails if the bead lies in a horizontal plane.
Catalogue: qt-con-the-bead-on-wire-tangle-a-z-x. -/
theorem beadOnWire_isEventuallyGenericPushoff :
    FramedTangle.beadOnWire.IsEventuallyGenericPushoff := by
  have hb : ∀ i, (fun s => FramedTangle.beadOnWire.curve (.inl i) s 2) =
      fun s => 1 / 2 + 3 * Real.sin s / 10 := fun i => funext (beadOnWire_height i)
  have hd : deriv (fun s => 1 / 2 + 3 * Real.sin s / 10) = fun s => 3 * Real.cos s / 10 :=
    funext fun s => ((((hasDerivAt_sin s).const_mul 3).div_const 10).const_add (1 / 2)).deriv
  have hd' : ∀ s, deriv (fun s => 3 * Real.cos s / 10) s = 3 * -Real.sin s / 10 := fun s =>
    (((hasDerivAt_cos s).const_mul 3).div_const 10).deriv
  have hw : ∀ j s, deriv (fun s => FramedTangle.beadOnWire.curve (.inr j) s 2) s ≠ 0 :=
    fun j s => by
      rw [show (fun s => FramedTangle.beadOnWire.curve (.inr j) s 2) = fun s => s from rfl,
        deriv_id'']
      exact one_ne_zero
  refine FramedTangle.beadOnWire.isEventuallyGenericPushoff_iff.2 ⟨?_, ?_⟩
  · rintro (i | j) s _ h0 h1
    · rw [hb, hd] at h0 h1
      rw [hd'] at h1
      nlinarith [sin_sq_add_cos_sq s]
    · exact hw j s h0
  · rintro (i | j) s _ (i' | j') t _ h0 h1 h2
    · rw [hb, hd] at h0 h1
      rw [beadOnWire_height, beadOnWire_height] at h2
      refine congrArg₂ FramedTangle.beadOnWire.circ (Subsingleton.elim (α := Fin 1) i i')
        (Circle.ext (Complex.ext ?_ ?_))
      · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
        linarith
      · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        linarith
    · exact (hw j' t h1).elim
    · exact (hw j s h0).elim
    · exact (hw j s h0).elim

/-- A bead drawn in the horizontal plane `z = 1 / 2` around the wire `s ↦ (1, 0, s)`:
the circle of radius `1 / 2` centred at `(1, 0, 1 / 2)`, framed by `(0, 0, 1)`; the wire framed by
`(0, 1, 0)`. Every point of the bead is a critical point of the height. -/
def horizontalBead : FramedTangle TangleSkeleton.beadOnWire where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ _ z := !₂[1 + (z : ℂ).re / 2, (z : ℂ).im / 2, 1 / 2]
  arc _ s := !₂[1, 0, s]
  circ_contDiff _ := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
  arc_contDiff _ := contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
  circ_deriv_ne_zero _ t h := by
    have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        fun t => !₂[1 + cos t / 2, sin t / 2, (1 : ℝ) / 2] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have d0 := (PiLp.hasFDerivAt_apply 2 _ (0 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    have d1 := (PiLp.hasFDerivAt_apply 2 _ (1 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    rw [h, map_zero] at d0 d1
    have e0 := (((hasDerivAt_cos t).div_const 2).const_add 1).unique d0
    have e1 := ((hasDerivAt_sin t).div_const 2).unique d1
    nlinarith [sin_sq_add_cos_sq t]
  arc_deriv_ne_zero _ s _ h := by
    rw [(hasDerivAt_vertical s).deriv] at h
    have h2 := congrArg (· 2) h
    simp at h2
  injective := by
    rintro (⟨i, z⟩ | ⟨j, s, hs⟩) (⟨i', z'⟩ | ⟨j', s', hs'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h <;>
      have h0 := congrArg (· 0) h <;> have h1 := congrArg (· 1) h <;>
      have h2 := congrArg (· 2) h <;>
      simp only [Fin.isValue, one_div, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_right_inj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, div_left_inj', add_eq_left,
        div_eq_zero_iff, or_false, left_eq_add] at h0 h1 h2
    · obtain rfl : i = i' := Subsingleton.elim (α := Fin 1) i i'
      rw [Circle.ext (Complex.ext h0 h1)]
    · exact absurd (Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith)) z.coe_ne_zero
    · exact absurd (Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith)) z'.coe_ne_zero
    · obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) j j'
      subst h2; rfl
  topX _ := 1
  bottomX _ := 1
  topX_strictMono a b h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  bottomX_strictMono a b h :=
    absurd h (by rw [Subsingleton.elim (α := Fin 1) a b]; exact lt_irrefl _)
  topX_mem _ := ⟨one_pos, one_lt_two⟩
  bottomX_mem _ := ⟨one_pos, one_lt_two⟩
  arc_end j b := by cases b <;> rfl
  circ_mem _ z := by
    have hr := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq (Circle.norm_coe z))
    have hi := abs_le.1 ((Complex.abs_im_le_norm z).trans_eq (Circle.norm_coe z))
    simp only [tangleBoxInterior, mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hr.1, hr.2, hi.1, hi.2]
  arc_mem _ s hs := by
    simp only [tangleBoxInterior, mem_ofPred_eq, mem_Ioo, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨⟨one_pos, one_lt_two⟩, ⟨neg_one_lt_zero, one_pos⟩, hs⟩
  circFrame _ _ := !₂[0, 0, 1]
  arcFrame _ _ := !₂[0, 1, 0]
  circFrame_contDiff _ := contDiff_const
  arcFrame_contDiff _ := contDiff_const
  circFrame_ne _ t c h := by
    have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        fun t => !₂[1 + cos t / 2, sin t / 2, (1 : ℝ) / 2] :=
      contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        fun_prop
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have d := (PiLp.hasFDerivAt_apply 2 _ (2 : Fin 3)).comp_hasDerivAt t
      ((hc.differentiable (WithTop.coe_ne_zero.2 ENat.top_ne_zero)) t).hasDerivAt
    have d2 : deriv (fun t => !₂[1 + cos t / 2, sin t / 2, (1 : ℝ) / 2]) t 2 = 0 :=
      ((hasDerivAt_const t ((1 : ℝ) / 2)).unique d).symm
    have h2 :
        (1 : ℝ) = c * deriv (fun t => !₂[1 + cos t / 2, sin t / 2, (1 : ℝ) / 2]) t 2 := by
      simpa only [Fin.isValue, one_div, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] using
        congrArg (· 2) h
    rw [d2, mul_zero] at h2; exact one_ne_zero h2
  arcFrame_ne _ s _ c h := by
    rw [(hasDerivAt_vertical s).deriv] at h
    have h1 := congrArg (· 1) h
    simp at h1
  arcFrame_end _ _ := rfl

/-- A bead drawn in a horizontal plane is not in general position: the height is constant on it,
so every point of it is a degenerate critical point; no `ε` makes its pushoff generic, and the
framed integral cannot be taken of it. Fails if the hypothesis of the framed integral is dropped,
or asks only `ε > 0`, or asks Morse of the pushoff only where the height is not critical.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem horizontalBead_not_isGenericPushoff (ε : ℝ) : ¬ horizontalBead.IsGenericPushoff ε := by
  intro h
  have e : (fun s => horizontalBead.curve (.inl ⟨0, Nat.one_pos⟩) s 2) = fun _ => (1 : ℝ) / 2 :=
    rfl
  have hm := h.2.1.1 (.inl ⟨0, Nat.one_pos⟩) 0 ⟨le_refl 0, by positivity⟩
  rw [e] at hm
  simp at hm

/-- The same, for the hypothesis of the framed integral itself.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem horizontalBead_not_isEventuallyGenericPushoff :
    ¬ horizontalBead.IsEventuallyGenericPushoff := fun h => by
  obtain ⟨ε, hε⟩ := Filter.Eventually.exists h
  exact horizontalBead_not_isGenericPushoff ε hε

/-- The strand at `x = k + 1` of `Tangle.signedStrands [1, 1]`. -/
theorem signedStrands_two_arc (k : Fin (TangleSkeleton.signedStrands [1, 1]).arcs) (s : ℝ) :
    (Tangle.signedStrands [1, 1] 1 one_pos).arc k s = !₂[(k : ℝ) + 1, 0, s] := by
  obtain ⟨k, hk⟩ := k
  have hk' : k < 2 := hk
  have h1 : [(1 : ℤˣ), 1].get ⟨k, hk⟩ = 1 := by interval_cases k <;> rfl
  simp [Tangle.signedStrands]
  exact fun h => absurd h1 h

theorem hasDerivAt_vertical' (a s : ℝ) :
    HasDerivAt (fun s : ℝ => (!₂[a, 0, s] : ℝ³)) !₂[0, 0, 1] s := by
  have hd : HasDerivAt (fun s : ℝ => ![a, 0, s]) ![0, 0, 1] s :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [hasDerivAt_const s a, hasDerivAt_const s (0 : ℝ), hasDerivAt_id' s]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s hd

/-- Two upward strands at `x = 1, 2`: the left one framed by `(sin πs, cos 2πs, 0)`, which at
`s = 1/4` points at the right strand, the right one by `(0, 1, 0)`. -/
def pointingStrands : FramedTangle (TangleSkeleton.signedStrands [1, 1]) where
  toTangle := Tangle.signedStrands [1, 1] 1 one_pos
  circFrame i := i.elim0
  arcFrame j s := if (j : ℕ) = 0 then !₂[Real.sin (π * s), Real.cos (2 * π * s), 0]
    else !₂[0, 1, 0]
  circFrame_contDiff i := i.elim0
  arcFrame_contDiff j := by
    split_ifs
    · exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
    · exact contDiff_const
  circFrame_ne i := i.elim0
  arcFrame_ne j s _ c h := by
    have hd : deriv ((Tangle.signedStrands [1, 1] 1 one_pos).arc j) s = !₂[0, 0, 1] := by
      rw [show (Tangle.signedStrands [1, 1] 1 one_pos).arc j = fun s => !₂[(j : ℝ) + 1, 0, s] from
        funext (signedStrands_two_arc j), (hasDerivAt_vertical' _ s).deriv]
    change _ = c • deriv ((Tangle.signedStrands [1, 1] 1 one_pos).arc j) s at h
    rw [hd] at h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    split_ifs at h0 h1
    · simp at h0 h1
      have hc : Real.cos (2 * (π * s)) = 1 := by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (π * s), h0]
        ring
      rw [← mul_assoc] at hc
      rw [hc] at h1
      norm_num at h1
    · simp at h1
  arcFrame_end j b := by
    obtain ⟨j, hj⟩ := j
    have hj' : j < 2 := hj
    interval_cases j <;> cases b <;> simp

theorem pointingStrands_curve (k : Fin (TangleSkeleton.signedStrands [1, 1]).arcs) (s : ℝ) :
    pointingStrands.curve (.inr k) s = !₂[(k : ℝ) + 1, 0, s] :=
  signedStrands_two_arc k s

theorem pointingStrands_frame_two (c : (TangleSkeleton.signedStrands [1, 1]).Component) (s : ℝ) :
    pointingStrands.frame c s 2 = 0 := by
  rcases c with i | j
  · exact i.elim0
  show (if (j : ℕ) = 0 then _ else _ : ℝ³) 2 = 0
  split_ifs <;> simp

/-- The pushoffs of the pointing strands are moved along their horizontal frame. -/
theorem pointingStrands_pushoff (ε : ℝ) (k : Fin (TangleSkeleton.signedStrands [1, 1]).arcs)
    (s : ℝ) : pointingStrands.pushoff ε (.inr k) s = !₂[(k : ℝ) + 1, 0, s] +
      ε • ‖pointingStrands.frame (.inr k) s‖⁻¹ • pointingStrands.frame (.inr k) s := by
  rw [pointingStrands.pushoff_eq, GenericPushoff.unitNormal_of_inner_eq_zero, pointingStrands_curve]
  rw [funext (pointingStrands_curve k), (hasDerivAt_vertical' _ s).deriv]
  simp [PiLp.inner_apply, Fin.sum_univ_three, pointingStrands_frame_two]

/-- The general-position predicate is not just `ε > 0` and Morse: for the pointing strands at
`ε = 1` the strands and the pushoff are strict Morse, but the pushoff of the left strand meets the
right strand at height `1/4`. Fails if the disjointness clause is dropped.
Catalogue: qt-def-pushoff-of-a-framed-knot. -/
theorem pointingStrands_not_isGenericPushoff :
    (0 < (1 : ℝ) ∧ pointingStrands.IsStrictMorse ∧ IsStrictMorseCurveFamily
      (TangleSkeleton.signedStrands [1, 1]).paramDomain (pointingStrands.pushoff 1)) ∧
      ¬ pointingStrands.IsGenericPushoff 1 := by
  have h1 : ∀ c s, deriv (fun s => pointingStrands.curve c s 2) s ≠ 0 := by
    rintro (i | k) s
    · exact i.elim0
    simp [pointingStrands_curve]
  have h2 : ∀ c s, deriv (fun s => pointingStrands.pushoff 1 c s 2) s ≠ 0 := by
    rintro (i | k) s
    · exact i.elim0
    simp [pointingStrands_pushoff, pointingStrands_frame_two]
  refine ⟨⟨one_pos, ⟨fun c s _ h => (h1 c s h).elim, fun c s _ _ _ _ h => (h1 c s h).elim⟩,
    ⟨fun c s _ h => (h2 c s h).elim, fun c s _ _ _ _ h => (h2 c s h).elim⟩⟩, fun h => ?_⟩
  · have hν : pointingStrands.frame (.inr ⟨0, Nat.two_pos⟩) (1 / 4) = !₂[√2 / 2, 0, 0] := by
      show (if ((⟨0, Nat.two_pos⟩ : Fin (TangleSkeleton.signedStrands [1, 1]).arcs) : ℕ) = 0 then
        !₂[Real.sin (π * (1 / 4)), Real.cos (2 * π * (1 / 4)), 0] else !₂[0, 1, 0] : ℝ³) = _
      rw [if_pos rfl, show π * (1 / 4) = π / 4 by ring, show 2 * π * (1 / 4) = π / 2 by ring,
        Real.sin_pi_div_four, Real.cos_pi_div_two]
    have hn : ‖(!₂[√2 / 2, 0, 0] : ℝ³)‖ = √2 / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, norm_zero]
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, add_zero,
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √2 / 2)]
    have m1 : (!₂[2, 0, 1 / 4] : ℝ³) ∈ pointingStrands.image := by
      refine ⟨.inr (⟨1, Nat.one_lt_two⟩, ⟨1 / 4, by norm_num, by norm_num⟩), ?_⟩
      show (Tangle.signedStrands [1, 1] 1 one_pos).arc ⟨1, Nat.one_lt_two⟩ (1 / 4) = _
      rw [signedStrands_two_arc]
      norm_num
    refine Set.disjoint_left.1 h.2.2.2 m1 ?_
    · refine mem_iUnion.2 ⟨.inr ⟨0, Nat.two_pos⟩, 1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [pointingStrands_pushoff, hν, hn]
      ext i
      fin_cases i <;> simp
      rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]
      norm_num

/-- A chord from a point to its own pushoff gives an isolated chord in `D_P` (the framed
feature). Fails if the feet are ranked by position only (then `D_P` does not exist).
Catalogue: qt-def-preliminary-framed-kontsevich-integral-z-k-k. -/
theorem isFramedPairingDiagram_self_hasIsolatedChord {X : TangleSkeleton} (c : X.Component)
    (s : ℝ) (D : JacobiDiagram X Empty)
    (hD : IsFramedPairingDiagram (fun _ : Fin 1 => ((c, s), (c, s))) D) : D.HasIsolatedChord := by
  have h := hD.2 0
  rw [framedPairingFoot_self, framedPairingFoot_self] at h
  refine ⟨c, 0, 1, zero_lt_one, h, Or.inl fun t h0 h1 => ?_⟩
  omega

/-- The weight of the chord from a point of the twisted strand to its own pushoff is `2πi` for
every `ε ≠ 0` (`d log (z - z')` turns once per unit height); over the unit height, divided by
`4πi`, it gives the coefficient `1/2 = w/2` of `Θ` for the framing `w = 1`. Fails if `z'` is read on
`K` instead of `K_ε` (weight `0`), or if the pushoff or the weight changes sign.
Catalogue: qt-def-preliminary-framed-kontsevich-integral-z-k-k. -/
theorem framedPairingWeight_twistedStrand (ε : ℝ) (hε : ε ≠ 0) (s : ℝ) :
    framedPairingWeight twistedStrand.curve
      (pushoffCurves twistedStrand.curve twistedStrand.frame ε)
      (fun _ : Fin 1 => ((.inr ⟨0, Nat.zero_lt_one⟩, s), (.inr ⟨0, Nat.zero_lt_one⟩, s))) =
      2 * π * Complex.I := by
  have hz' : HasDerivAt
      (fun s : ℝ => (⟨1 - ε * Real.sin (2 * π * s), ε * Real.cos (2 * π * s)⟩ : ℂ))
      (-(2 * π * ε) * (Real.cos (2 * π * s) + Real.sin (2 * π * s) * Complex.I)) s := by
    have e : (fun s : ℝ => (⟨1 - ε * Real.sin (2 * π * s), ε * Real.cos (2 * π * s)⟩ : ℂ)) =
        fun s => ((1 - ε * Real.sin (2 * π * s) : ℝ) : ℂ) +
          ((ε * Real.cos (2 * π * s) : ℝ) : ℂ) * Complex.I := by
      funext s; exact Complex.mk_eq_add_mul_I _ _
    rw [e]
    have h1 := ((((hasDerivAt_id' s).const_mul (2 * π)).sin).const_mul ε).const_sub 1
    have h2 := (((hasDerivAt_id' s).const_mul (2 * π)).cos).const_mul ε
    refine (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).congr_deriv ?_
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hden : (⟨1, 0⟩ - ⟨1 - ε * Real.sin (2 * π * s), ε * Real.cos (2 * π * s)⟩ : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    rcases hr with hr | hr
    · exact hε hr
    rcases hi with hi | hi
    · exact hε hi
    have := sin_sq_add_cos_sq (2 * π * s)
    rw [hr, hi] at this
    norm_num at this
  have h10 : ¬ (1 : ℝ) < 0 := by norm_num
  simp only [framedPairingWeight, Fin.prod_univ_one, twistedStrand_curve, twistedStrand_pushoff,
    PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, deriv_id'', deriv_const, hz'.deriv, h10, if_false,
    Complex.ofReal_one, div_one, zero_sub, one_mul]
  rw [div_eq_iff hden]
  generalize Real.cos (2 * π * s) = c at *
  generalize Real.sin (2 * π * s) = sn at *
  apply Complex.ext <;> simp <;> ring

/-- The framed pairings of the twisted strand at the level `t`: the point at height `t₀` and its
own pushoff, if `t₀ ∈ [0, 1]`. -/
theorem twistedStrand_isFramedPairing_iff (ε : ℝ) (t : Fin 1 → ℝ)
    (P : Fin 1 → ((TangleSkeleton.signedStrands [1]).Component × ℝ) ×
      ((TangleSkeleton.signedStrands [1]).Component × ℝ)) :
    IsFramedPairing (TangleSkeleton.signedStrands [1]).paramDomain twistedStrand.curve
        (pushoffCurves twistedStrand.curve twistedStrand.frame ε) t P ↔
      t 0 ∈ Icc 0 1 ∧ P = fun _ => ((.inr ⟨0, Nat.zero_lt_one⟩, t 0),
        (.inr ⟨0, Nat.zero_lt_one⟩, t 0)) := by
  have hc : ∀ c : (TangleSkeleton.signedStrands [1]).Component,
      c = .inr ⟨0, Nat.zero_lt_one⟩ := by
    rintro (i | ⟨k, hk⟩)
    · exact i.elim0
    · obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      rfl
  constructor
  · intro h
    obtain ⟨h1, -, h3, h4⟩ := h 0
    rcases hP : P 0 with ⟨⟨c, s⟩, c', s'⟩
    rw [hP] at h1 h3 h4
    dsimp only at h1 h3 h4
    rw [hc c] at h1 h3
    rw [hc c'] at h4
    rw [twistedStrand_curve] at h3
    rw [twistedStrand_pushoff] at h4
    simp at h3 h4
    subst h3
    refine ⟨h1, funext fun j => ?_⟩
    rw [Subsingleton.elim j 0, hP, hc c, hc c', h4]
  · rintro ⟨ht, rfl⟩ j
    obtain rfl := Subsingleton.elim j 0
    refine ⟨ht, ht, ?_, ?_⟩
    · simp [twistedStrand_curve]
    · simp [twistedStrand_pushoff]

open Classical in
/-- The integrand of `Z(T, T_ε)₁` for the twisted strand. -/
theorem twistedStrand_integrand (ε : ℝ) (hε : ε ≠ 0)
    (D : (TangleSkeleton.signedStrands [1]).ChordGenerator 1) (t : Fin 1 → ℝ) :
    (∑ᶠ (P : Fin 1 → ((TangleSkeleton.signedStrands [1]).Component × ℝ) ×
        ((TangleSkeleton.signedStrands [1]).Component × ℝ))
      (_ : IsFramedPairing (TangleSkeleton.signedStrands [1]).paramDomain twistedStrand.curve
          (pushoffCurves twistedStrand.curve twistedStrand.frame ε) t P ∧
        IsFramedPairingDiagram P D.1),
      framedPairingWeight twistedStrand.curve
        (pushoffCurves twistedStrand.curve twistedStrand.frame ε) P) =
      if D = selfChord (.inr ⟨0, Nat.zero_lt_one⟩) ∧ t 0 ∈ Icc 0 1 then 2 * π * Complex.I
      else 0 := by
  set P₀ : Fin 1 → ((TangleSkeleton.signedStrands [1]).Component × ℝ) ×
      ((TangleSkeleton.signedStrands [1]).Component × ℝ) :=
    fun _ => ((.inr ⟨0, Nat.zero_lt_one⟩, t 0), (.inr ⟨0, Nat.zero_lt_one⟩, t 0)) with hP₀
  have hcond : ∀ P, (IsFramedPairing (TangleSkeleton.signedStrands [1]).paramDomain
      twistedStrand.curve (pushoffCurves twistedStrand.curve twistedStrand.frame ε) t P ∧
        IsFramedPairingDiagram P D.1) ↔
      P = P₀ ∧ (D = selfChord (.inr ⟨0, Nat.zero_lt_one⟩) ∧ t 0 ∈ Icc 0 1) := by
    intro P
    rw [twistedStrand_isFramedPairing_iff]
    constructor
    · rintro ⟨⟨ht, rfl⟩, hD⟩
      exact ⟨rfl, Subtype.ext (eq_selfChordDiagram _ _ _ hD), ht⟩
    · rintro ⟨rfl, rfl, ht⟩
      exact ⟨⟨ht, rfl⟩, isFramedPairingDiagram_selfChordDiagram _ _⟩
  simp_rw [hcond, finsum_eq_if]
  rw [finsum_eq_single _ P₀ fun P hP => by simp [hP]]
  simp only [true_and]
  split_ifs
  · exact framedPairingWeight_twistedStrand ε hε (t 0)
  · rfl

/-- The zero series acts as zero: `0 # z = 0` for every `z`, whatever representatives are chosen.
Fails for an action that ignores `u` (as `w = z`).
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem TangleSkeleton.isComponentSum_zero {X : TangleSkeleton} (x : X.Component) (z : Â X) :
    TangleSkeleton.IsComponentSum x 0 z 0 := by
  refine ⟨fun _ => 0, fun b => (Submodule.Quotient.mk_surjective _ (z b)).choose,
    fun a => by simp, fun b => (Submodule.Quotient.mk_surjective _ (z b)).choose_spec,
    fun m => by simp⟩

namespace TangleSkeleton

/-- A chord diagram of degree `0` has no half-edges: the empty diagram.

See more: cdm-vassiliev-book, §9.1.3, p. 263, prose.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem chordGenerator_zero_ends {X : TangleSkeleton} (D : X.ChordGenerator 0) :
    D.1.ends = ∅ := by
  obtain ⟨D, hc, hd⟩ := D
  show D.ends = ∅
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have hpe : D.pair e ∈ D.ends := by
    by_contra h
    exact (D.pair_eq_self e).1 (by rw [← (D.pair_eq_self _).2 h, D.pair_pair]) he
  have hne' : D.pair e ≠ e := fun h => (D.pair_eq_self e).1 h he
  have hni : ∀ f ∈ D.ends, f.isInner = false := fun f hf => by
    obtain ⟨j, t, rfl⟩ := hc f hf
    rfl
  have h2 : 2 ≤ (D.ends.filter (!·.isInner)).card := by
    rw [Finset.filter_true_of_mem fun f hf => by simp [hni f hf]]
    exact Finset.one_lt_card.2 ⟨e, he, D.pair e, hpe, hne'.symm⟩
  unfold JacobiDiagram.degree at hd
  omega

/-- There is one chord diagram of degree `0` on `X`: any two are equal.

See more: cdm-vassiliev-book, §9.1.3, p. 263, prose.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem chordGenerator_zero_eq {X : TangleSkeleton} (D D' : X.ChordGenerator 0) : D = D' :=
  Subtype.ext <| JacobiDiagram.ext
    ((chordGenerator_zero_ends D).trans (chordGenerator_zero_ends D').symm) <| funext fun e => by
      rw [(D.1.pair_eq_self e).2 (by simp [chordGenerator_zero_ends D]),
        (D'.1.pair_eq_self e).2 (by simp [chordGenerator_zero_ends D'])]

/-- The empty diagram is a chord diagram of degree `0` on `X`.

See more: cdm-vassiliev-book, §9.1.3, p. 263, prose.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem nonempty_chordGenerator_zero (X : TangleSkeleton) : Nonempty (X.ChordGenerator 0) :=
  ⟨⟨{ ends := ∅
      pair := id
      pair_pair := fun _ => rfl
      pair_eq_self := fun e => by simp
      inner_mem := fun v k k' h => by simp at h }, fun e he => by simp at he, by
    simp [JacobiDiagram.degree]⟩⟩

/-- The empty diagram on a line acts by `#` as the identity, on the free module of diagrams.

See more: cdm-vassiliev-book, §5.10.4.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem juxtapose_onComponent_single_empty {X : TangleSkeleton} {Y : Type*} (x : X.Component)
    (A : JacobiDiagram (linesCircles 1 0) Empty) (hA : A.ends = ∅)
    (f : JacobiDiagram X Y →₀ ℂ) :
    JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id (.single A 1) f = f := by
  classical
  have key : ∀ D : JacobiDiagram X Y,
      JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id (.single A 1) (.single D 1) = .single D 1 := by
    intro D
    let : Nonempty (JacobiDiagram.HalfEdge (linesCircles 1 0) Empty) := ⟨.inner 0 0⟩
    let : Nonempty (JacobiDiagram.HalfEdge X Y) := ⟨.inner 0 0⟩
    have hf₂ : JacobiDiagram.HalfEdge.place (X₁ := X) (Y₁ := Y) (X := X) (Y := Y)
        (fun j => (j, 0)) id (A.indexBound + D.indexBound) 0 = id :=
      funext fun e => by
        cases e <;> simp only [JacobiDiagram.HalfEdge.place, zero_mul, zero_add, id_eq]
    have H : ∀ (S : Finset (JacobiDiagram.HalfEdge X Y))
        (q : JacobiDiagram.HalfEdge X Y → JacobiDiagram.HalfEdge X Y), S = D.ends →
        (∀ e ∈ D.ends, q e = D.pair e) → JacobiDiagram.ofPairing ℂ S q = .single D 1 := by
      rintro S q rfl hq
      have hex : ∃ G : JacobiDiagram X Y, G.ends = D.ends ∧ ∀ e ∈ D.ends, G.pair e = q e :=
        ⟨D, rfl, fun e he => (hq e he).symm⟩
      rw [JacobiDiagram.ofPairing, dif_pos hex]
      congr 1
      obtain ⟨h1, h2⟩ := hex.choose_spec
      refine JacobiDiagram.ext h1 (funext fun e => ?_)
      by_cases he : e ∈ D.ends
      · rw [h2 e he, hq e he]
      · rw [(hex.choose.pair_eq_self e).2 (by rwa [h1]), (D.pair_eq_self e).2 he]
    simp only [JacobiDiagram.juxtapose,
      Finsupp.linearCombination_single, one_smul, hf₂, Finset.image_id]
    refine H _ _ (by rw [hA, Finset.image_empty, Finset.empty_union]) fun e he => ?_
    rw [if_neg (by rw [hA, Finset.image_empty]; exact Finset.notMem_empty e)]
    exact congrArg D.pair ((Set.injOn_id _).leftInvOn_invFunOn he)
  refine LinearMap.congr_fun (Finsupp.lhom_ext
    (φ := JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id (.single A 1)) (ψ := LinearMap.id)
    fun D c => ?_) f
  rw [← Finsupp.smul_single_one D c, map_smul, key, LinearMap.id_apply]

/-- Every combination of chord diagrams on a circle is the closure of one on a line
(`closeLine`, on the free modules, is onto).

Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem exists_closeLine_eq (a : ℕ) (f : (linesCircles 0 1).ChordGenerator a →₀ ℂ) :
    ∃ g, closeLine ℂ 0 0 0 a g = f := by
  set ψ := closeLineEquiv 0 0 0
  have hΦ : ∀ e : JacobiDiagram.HalfEdge (linesCircles 0 1) Empty,
      JacobiDiagram.HalfEdge.mapComponents ψ (JacobiDiagram.HalfEdge.mapComponents ψ.symm e) =
        e := fun e => by
    cases e <;> simp [JacobiDiagram.HalfEdge.mapComponents]
  have hΦ' : JacobiDiagram.HalfEdge.mapComponents (Y := Empty) ψ.symm =
      (JacobiDiagram.HalfEdge.mapComponents ψ).symm :=
    Equiv.ext fun e => by rw [Equiv.eq_symm_apply, hΦ]
  have hi : ∀ e : JacobiDiagram.HalfEdge (linesCircles 0 1) Empty,
      (JacobiDiagram.HalfEdge.mapComponents ψ.symm e).isInner = e.isInner := by
    rintro (_ | _ | _) <;> rfl
  let back : (linesCircles 0 1).ChordGenerator a → (linesCircles 1 0).ChordGenerator a :=
    fun D => ⟨D.1.mapComponents ψ.symm, fun e he => by
      obtain ⟨j, t, h⟩ := D.2.1 _ (Finset.mem_map_equiv.1 he)
      refine ⟨ψ.symm j, t, ?_⟩
      rw [← Equiv.apply_symm_apply (JacobiDiagram.HalfEdge.mapComponents (Y := Empty) ψ.symm) e,
        h]
      rfl, by
      simp only [JacobiDiagram.degree, JacobiDiagram.mapComponents, Finset.filter_map,
        Finset.card_map, Function.comp_def, Equiv.coe_toEmbedding, hi]
      exact D.2.2⟩
  refine ⟨f.mapDomain back, ?_⟩
  rw [closeLine, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  refine (congrArg (fun φ => Finsupp.mapDomain φ f) (funext fun D => ?_)).trans
    Finsupp.mapDomain_id
  refine Subtype.ext (JacobiDiagram.ext ?_ (funext fun e => ?_))
  · show ((D.1.ends.map (JacobiDiagram.HalfEdge.mapComponents ψ.symm).toEmbedding).map
      (JacobiDiagram.HalfEdge.mapComponents ψ).toEmbedding) = D.1.ends
    rw [Finset.map_map, hΦ']
    simp
  · show JacobiDiagram.HalfEdge.mapComponents ψ (JacobiDiagram.HalfEdge.mapComponents ψ.symm
      (D.1.pair ((JacobiDiagram.HalfEdge.mapComponents ψ.symm).symm
        ((JacobiDiagram.HalfEdge.mapComponents ψ).symm e)))) = D.1.pair e
    rw [hΦ, hΦ', Equiv.symm_symm, Equiv.apply_symm_apply]

/-- `w = u # z` can be solved for `z` when `u` starts with the empty diagram: for every `w` there
is a `z` with `IsComponentSum x u z w`. The representatives of `z` are built degree by degree,
`zₘ = wₘ - ∑_{a ≥ 1} uₐ # z_{m-a}`. Existence only: that `z` is unique (that `#` is well defined on
classes) is not claimed.
See more: cdm-vassiliev-book, §9.1.3, p. 263, prose.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem exists_isComponentSum {X : TangleSkeleton} (x : X.Component)
    (u : Â (linesCircles 0 1))
    (hu : ∀ D : (linesCircles 0 1).ChordGenerator 0,
      u 0 = Submodule.Quotient.mk (Finsupp.single D 1))
    (w : Â X) : ∃ z, IsComponentSum x u z w := by
  have hlift : ∀ a, ∃ g : (linesCircles 1 0).ChordGenerator a →₀ ℂ,
      Submodule.Quotient.mk (closeLine ℂ 0 0 0 a g) = u a := fun a => by
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (u a)
    obtain ⟨g, hg⟩ := exists_closeLine_eq a f
    exact ⟨g, by rw [hg, hf]⟩
  let e1 := (nonempty_chordGenerator_zero (linesCircles 1 0)).some
  let u' : ∀ a, (linesCircles 1 0).ChordGenerator a →₀ ℂ := fun a => match a with
    | 0 => Finsupp.single e1 1
    | a + 1 => (hlift (a + 1)).choose
  have hu' : ∀ a, Submodule.Quotient.mk (closeLine ℂ 0 0 0 a (u' a)) = u a := by
    rintro (_ | a)
    · show Submodule.Quotient.mk (closeLine ℂ 0 0 0 0 (Finsupp.single e1 1)) = u 0
      rw [closeLine, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hu]
    · exact (hlift (a + 1)).choose_spec
  let w' : ∀ b, X.ChordGenerator b →₀ ℂ := fun b =>
    (Submodule.Quotient.mk_surjective _ (w b)).choose
  let act : ∀ m, (∀ b, b < m → (X.ChordGenerator b →₀ ℂ)) → (X.ChordGenerator m →₀ ℂ) :=
    fun m ih => w' m - ((Finset.range m).sum fun a =>
        JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim (fun j => (j, 0)) id
      ((u' (a + 1)).mapDomain Subtype.val)
      ((if h : m - (a + 1) < m then ih (m - (a + 1)) h else 0).mapDomain Subtype.val)).subtypeDomain
        fun D => D.IsChordDiagram ∧ D.degree = m
  let z' : ∀ b, X.ChordGenerator b →₀ ℂ := Nat.strongRec act
  refine ⟨fun b => Submodule.Quotient.mk (z' b), u', z', hu', fun b => rfl, fun m => ?_⟩
  have hz : z' m = w' m - ((Finset.range m).sum fun a =>
        JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim (fun j => (j, 0)) id
      ((u' (a + 1)).mapDomain Subtype.val)
      ((if h : m - (a + 1) < m then z' (m - (a + 1)) else 0).mapDomain Subtype.val)).subtypeDomain
        fun D => D.IsChordDiagram ∧ D.degree = m :=
    Nat.strongRec_eq act m
  have hS : ((Finset.range m).sum fun a => JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id
      ((u' (a + 1)).mapDomain Subtype.val)
      ((if h : m - (a + 1) < m then z' (m - (a + 1)) else 0).mapDomain Subtype.val)) =
      (Finset.range m).sum fun a => JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id
        ((u' (a + 1)).mapDomain Subtype.val) ((z' (m - (a + 1))).mapDomain Subtype.val) :=
    Finset.sum_congr rfl fun a ha => by
      rw [dif_pos (by rw [Finset.mem_range] at ha; omega)]
  have h0 : JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id ((u' 0).mapDomain Subtype.val)
      ((z' (m - 0)).mapDomain Subtype.val) = (z' m).mapDomain Subtype.val := by
    show JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id ((Finsupp.single e1 1).mapDomain Subtype.val)
      ((z' m).mapDomain Subtype.val) = _
    rw [Finsupp.mapDomain_single]
    exact juxtapose_onComponent_single_empty x _ (chordGenerator_zero_ends e1) _
  have hsub : ((z' m).mapDomain Subtype.val).subtypeDomain
      (fun D => D.IsChordDiagram ∧ D.degree = m) = z' m := by
    ext d
    rw [Finsupp.subtypeDomain_apply, Finsupp.mapDomain_apply Subtype.val_injective]
  rw [Finset.sum_range_succ', h0, Finsupp.subtypeDomain_add, hsub, hz, hS, add_sub_cancel]
  exact (Submodule.Quotient.mk_surjective _ (w m)).choose_spec.symm

/-- `w = u # ⋯ # u # z` can be solved for `z`, for any list of components, when `u` starts with
the empty diagram. Existence only; uniqueness is not claimed.
See more: cdm-vassiliev-book, §9.1.3, p. 263, prose.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem exists_isIteratedComponentSum {X : TangleSkeleton} (u : Â (linesCircles 0 1))
    (hu : ∀ D : (linesCircles 0 1).ChordGenerator 0,
      u 0 = Submodule.Quotient.mk (Finsupp.single D 1))
    (l : List X.Component) (w : Â X) : ∃ z, IsIteratedComponentSum u l z w := by
  induction l generalizing w with
  | nil => exact ⟨w, rfl⟩
  | cons x l ih =>
    obtain ⟨v, hv⟩ := exists_isComponentSum x u hu w
    obtain ⟨z, hz⟩ := ih v
    exact ⟨z, v, hz, hv⟩

end TangleSkeleton

/-- A series that starts with the empty diagram leaves degree `0` alone: if `w = u # z` and
`u₀ = [∅]`, then `w₀ = z₀`. Fails for an action that scales `z` by a constant other than `1`.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem TangleSkeleton.IsComponentSum.apply_zero {X : TangleSkeleton} {x : X.Component}
    {u : Â (TangleSkeleton.linesCircles 0 1)} {z w : Â X}
    (hu : ∀ D : (TangleSkeleton.linesCircles 0 1).ChordGenerator 0,
      u 0 = Submodule.Quotient.mk (Finsupp.single D 1))
    (h : TangleSkeleton.IsComponentSum x u z w) : w 0 = z 0 := by
  obtain ⟨u', z', hu', hz', hw⟩ := h
  have hrel : ∀ Y : TangleSkeleton, TangleSkeleton.chordRelations ℂ Y 0 = ⊥ := fun Y => by
    rw [TangleSkeleton.chordRelations, Submodule.span_eq_bot]
    rintro r (⟨D, D', -, rfl⟩ | ⟨D, -, rfl⟩)
    · rw [TangleSkeleton.chordGenerator_zero_eq D D', sub_self]
    · rw [TangleSkeleton.chordGenerator_zero_eq (D 1) (D 0),
        TangleSkeleton.chordGenerator_zero_eq (D 2) (D 0),
        TangleSkeleton.chordGenerator_zero_eq (D 3) (D 0)]
      abel
  let e := (TangleSkeleton.nonempty_chordGenerator_zero (TangleSkeleton.linesCircles 1 0)).some
  let c := (TangleSkeleton.nonempty_chordGenerator_zero (TangleSkeleton.linesCircles 0 1)).some
  have hf : u' 0 = Finsupp.single e (u' 0 e) :=
    Finsupp.ext fun d => by rw [TangleSkeleton.chordGenerator_zero_eq d e, Finsupp.single_eq_same]
  have h1 := hu' 0
  rw [hu c, Submodule.Quotient.eq, hrel, Submodule.mem_bot, sub_eq_zero, hf,
    TangleSkeleton.closeLine, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h1
  have h2 := congrArg (fun f => f c) h1
  simp only [TangleSkeleton.chordGenerator_zero_eq _ c, Finsupp.single_eq_same] at h2
  rw [h2] at hf
  rw [hw 0, Finset.sum_range_one, ← hz' 0]
  show Submodule.Quotient.mk ((JacobiDiagram.juxtapose ℂ (fun _ => (x, 1)) Empty.elim
        (fun j => (j, 0)) id
    ((u' 0).mapDomain Subtype.val) ((z' 0).mapDomain Subtype.val)).subtypeDomain _) = _
  rw [hf, Finsupp.mapDomain_single, TangleSkeleton.juxtapose_onComponent_single_empty x _
    (TangleSkeleton.chordGenerator_zero_ends e)]
  congr 1
  ext d
  rw [Finsupp.subtypeDomain_apply, Finsupp.mapDomain_apply Subtype.val_injective]

/-- The same along a list of components: `w₀ = z₀` if `w = u # ⋯ # u # z` and `u₀ = [∅]`.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem TangleSkeleton.IsIteratedComponentSum.apply_zero {X : TangleSkeleton}
    {u : Â (TangleSkeleton.linesCircles 0 1)}
    (hu : ∀ D : (TangleSkeleton.linesCircles 0 1).ChordGenerator 0,
      u 0 = Submodule.Quotient.mk (Finsupp.single D 1)) :
    ∀ (l : List X.Component) {z w : Â X}, TangleSkeleton.IsIteratedComponentSum u l z w →
      w 0 = z 0
  | [], _, _, h => congrFun h 0
  | _ :: l, _, _, ⟨_, hv, hw⟩ => (hw.apply_zero hu).trans (apply_zero hu l hv)

/-- The bead of the bead on a wire has exactly one maximum of the height (at `θ = π / 2`; the
critical point `θ = 3π / 2` is a minimum). Fails if every critical point counts as a maximum.
Catalogue: qt-con-final-framed-kontsevich-integral-of-a-framed-tangle. -/
theorem beadOnWire_maxCount_bead (i : Fin TangleSkeleton.beadOnWire.circles) :
    FramedTangle.beadOnWire.maxCount (.inl i) = 1 := by
  have hh : (fun s => FramedTangle.beadOnWire.curve (.inl i) s 2) =
      fun s => 1 / 2 + 3 * Real.sin s / 10 := funext (beadOnWire_height i)
  have hd : deriv (fun s => 1 / 2 + 3 * Real.sin s / 10) = fun s => 3 * Real.cos s / 10 :=
    funext fun s => ((((hasDerivAt_sin s).const_mul 3).div_const 10).const_add (1 / 2)).deriv
  have hd2 : deriv (fun s => 3 * Real.cos s / 10) = fun s => 3 * -Real.sin s / 10 :=
    funext fun s => (((hasDerivAt_cos s).const_mul 3).div_const 10).deriv
  unfold Tangle.maxCount
  rw [hh, hd, hd2]
  have hset : {s ∈ TangleSkeleton.beadOnWire.paramDomain (.inl i) |
      3 * Real.cos s / 10 = 0 ∧ 3 * -Real.sin s / 10 < 0} = {π / 2} := by
    ext s
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h2π⟩, hc, hs⟩
      have hc' : Real.cos s = 0 := by linarith
      have hs' : 0 < Real.sin s := by linarith
      obtain ⟨k, rfl⟩ := Real.cos_eq_zero_iff.1 hc'
      have hk0 : (-1 : ℝ) < k := by nlinarith [pi_pos]
      have hk1 : (k : ℝ) < 2 := by nlinarith [pi_pos]
      have hk0' : -1 < k := by exact_mod_cast hk0
      have hk1' : k < 2 := by exact_mod_cast hk1
      interval_cases k
      · simp
      · exfalso
        have e : ((2 * ((1 : ℤ) : ℝ) + 1) * π / 2) = π / 2 + π := by push_cast; ring
        rw [e, Real.sin_add_pi, Real.sin_pi_div_two] at hs'
        norm_num at hs'
    · rintro rfl
      refine ⟨⟨by positivity, by linarith [pi_pos]⟩, ?_, ?_⟩
      · rw [Real.cos_pi_div_two]; norm_num
      · rw [Real.sin_pi_div_two]; norm_num
  rw [hset, ncard_singleton]

/-- A decomposition `K = T₁ ⋯ Tₙ` has `n ≥ 1` simple pieces (degenerate: there is no empty
product). Fails if the empty product is admitted as any tangle.
Catalogue: qt-con-family-of-knots-k-approximating-a-knot-via-associating-tangl. -/
theorem Tangle.AssociatingFamily.n_pos {X : TangleSkeleton} {K : Tangle X}
    (F : K.AssociatingFamily) : 0 < F.n := by
  have key : ∀ {l : List (Σ Y : TangleSkeleton, Tangle Y)} {Z : TangleSkeleton} {T : Tangle Z},
      T.IsProductOf l → l ≠ [] := by
    intro l Z T h
    cases h <;> simp
  by_contra hn
  have hnil : List.finRange F.n = [] := List.eq_nil_iff_forall_not_mem.2 fun i _ => by
    have := i.2
    omega
  have h := F.isFamily 1 ⟨one_pos, le_rfl⟩
  rw [hnil, List.flatMap_nil] at h
  exact key h rfl

/-- A leaf of the parenthesizing is a single elementary tangle. Fails if a leaf may carry any
word (then `Tᵢ^ε` is not parenthesized down to elementary tangles).
Catalogue: qt-con-family-of-knots-k-approximating-a-knot-via-associating-tangl. -/
theorem Tangle.isParenthesizedTensor_nil_iff (ε : ℝ) (w : List (TangleGenerator × Bool))
    {X : TangleSkeleton} (T : Tangle X) :
    T.IsParenthesizedTensor ε .nil w ↔ ∃ g, w = [g] ∧ T.IsSimpleModel [g] := by
  constructor
  · intro h
    cases h with
    | leaf g _ hg => exact ⟨g, rfl, hg⟩
  · rintro ⟨g, rfl, hg⟩
    exact .leaf g T hg

/-- Every point of the oriented image of a tangle lies on the tangle. -/
theorem Tangle.fst_mem_image_of_mem_orientedImage {X : TangleSkeleton} (T : Tangle X)
    {q : ℝ³ × ℝ³} (hq : q ∈ T.orientedImage) : q.1 ∈ T.image := by
  rcases hq with hq | hq
  · obtain ⟨i, θ, rfl⟩ := by simpa only [mem_iUnion, mem_range] using hq
    exact ⟨.inl (i, Circle.exp θ), rfl⟩
  · obtain ⟨j, s, hs, rfl⟩ := by simpa only [mem_iUnion, mem_image] using hq
    exact ⟨.inr (j, ⟨s, hs⟩), rfl⟩

/-- The two strands of a crossing pass over one point `(1, z₀)` of the diagram plane at the
distinct depths `y = 0` and `y = 1/4`. -/
theorem exists_crossing_points (g : TangleGenerator) (hg : g = .pos ∨ g = .neg) (b : Bool) :
    ∃ p ∈ Prod.fst '' TangleGenerator.tensorImage [(g, b)],
      ∃ q ∈ Prod.fst '' TangleGenerator.tensorImage [(g, b)],
        p 0 = q 0 ∧ p 2 = q 2 ∧ p ≠ q := by
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Icc (0 : ℝ) 1, smoothTransition x = 1 / 2 := by
    have h := intermediate_value_Icc (zero_le_one' ℝ) smoothTransition.continuous.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc (smoothTransition 0) (smoothTransition 1) by
        rw [smoothTransition.zero, smoothTransition.one]; norm_num)
    exact h
  set s₀ := (x + 1 / 2) / 2 with hs₀
  have harg : 2 * s₀ - 1 / 2 = x := by rw [hs₀]; ring
  have hs₀m : s₀ ∈ Icc (0 : ℝ) 1 := ⟨by rw [hs₀]; linarith [hx.1], by rw [hs₀]; linarith [hx.2]⟩
  have mem : ∀ f ∈ g.arcs, f s₀ ∈ Prod.fst '' TangleGenerator.tensorImage [(g, b)] := by
    intro f hf
    refine ⟨Tangle.unitTangent f s₀, Or.inl (mem_iUnion₂.2 ⟨f, ?_, mem_image_of_mem _ hs₀m⟩), rfl⟩
    rcases hg with rfl | rfl <;> simpa [TangleGenerator.orientedArcs] using hf
  have hσ : smoothTransition (2 * s₀ - 1 / 2) = 1 / 2 := by rw [harg, hx']
  have hσ' : smoothTransition (2 * s₀ - 2⁻¹) = 2⁻¹ := by rw [← one_div, hσ]
  rcases hg with rfl | rfl
  · refine ⟨_, mem _ List.mem_cons_self, _,
      mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, ?_, ?_⟩
    · simp [hσ']
      norm_num
    · simp
    · intro h
      have := congrArg (· 1) h
      simp [hσ'] at this
      norm_num at this
  · refine ⟨_, mem _ List.mem_cons_self, _,
      mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, ?_, ?_⟩
    · simp [hσ']
      norm_num
    · simp
    · intro h
      have := congrArg (· 1) h
      simp [hσ'] at this
      norm_num at this

/-- An associating tangle has no crossing: `Qᵢ^ε` is never an elementary crossing `X₊` or `X₋`
(whose strands pass over one point of the diagram plane). Fails if the associating tangles may
cross (the injectivity of the projection dropped).
Catalogue: qt-con-family-of-knots-k-approximating-a-knot-via-associating-tangl. -/
theorem Tangle.AssociatingFamily.not_isSimple_crossing {X : TangleSkeleton} {K : Tangle X}
    (F : K.AssociatingFamily) (ε : ℝ) (i : Fin F.n) (g : TangleGenerator)
    (hg : g = .pos ∨ g = .neg) (b : Bool) : ¬ (F.assoc ε i).IsSimpleModel [(g, b)] := by
  intro h
  obtain ⟨p, ⟨p', hp, rfl⟩, q, ⟨q', hq, rfl⟩, h0, h2, hne⟩ := exists_crossing_points g hg b
  rw [← h.2.2] at hp hq
  exact hne ((F.assoc_crossingless ε i).2.2 ((F.assoc ε i).fst_mem_image_of_mem_orientedImage hp)
    ((F.assoc ε i).fst_mem_image_of_mem_orientedImage hq) (Prod.ext h0 h2))

/-- The top ends of an arc-only skeleton whose arcs all run from the top to the bottom are as
many as its arcs. -/
theorem TangleSkeleton.arcs_eq_top_of_isLeft_ne (Y : TangleSkeleton)
    (h : ∀ j, (Y.ends (j, false)).isLeft ≠ (Y.ends (j, true)).isLeft) : Y.arcs = Y.top := by
  have e₁ : {q : Fin Y.arcs × Bool // (Y.ends q).isLeft} ≃ Fin Y.arcs :=
    { toFun := fun q => q.1.1
      invFun := fun j => ⟨(j, (Y.ends (j, true)).isLeft), by
        cases hb : (Y.ends (j, true)).isLeft
        · have := h j
          rw [hb] at this
          simpa using this
        · exact hb⟩
      left_inv := by
        rintro ⟨⟨j, b⟩, hb⟩
        refine Subtype.ext (Prod.ext rfl ?_)
        cases b
        · have := h j
          rw [hb] at this
          simpa using this
        · exact hb
      right_inv := fun j => rfl }
  have e₂ : {q : Fin Y.arcs × Bool // (Y.ends q).isLeft} ≃ Fin Y.top :=
    (Y.ends.subtypeEquiv (p := fun q => (Y.ends q).isLeft = true)
      (q := fun x : Fin Y.top ⊕ Fin Y.bottom => x.isLeft = true) fun _ => Iff.rfl).trans
      { toFun := fun x => x.1.getLeft x.2
        invFun := fun k => ⟨.inl k, rfl⟩
        left_inv := by
          rintro ⟨(k | k), hk⟩
          · rfl
          · simp at hk
        right_inv := fun k => rfl }
  simpa using Fintype.card_congr (e₁.symm.trans e₂)

/-- The associating tangle `Qᵢ^ε` has one arc for each bottom end of `Tᵢ^ε`: its arcs run from the
top to the bottom and its top ends are the bottom ends of `Tᵢ^ε`. Fails if an arc of `Qᵢ^ε` may
return to the line it starts on, or its ends are not those of `Tᵢ^ε`.
Catalogue: qt-con-family-of-knots-k-approximating-a-knot-via-associating-tangl. -/
theorem Tangle.AssociatingFamily.assoc_arcs {X : TangleSkeleton} {K : Tangle X}
    (F : K.AssociatingFamily) (ε : ℝ) (i : Fin F.n) :
    (F.assocSkel i).arcs = (F.skel i).bottom := by
  rw [TangleSkeleton.arcs_eq_top_of_isLeft_ne _ (F.assoc_crossingless ε i).2.1]
  have h := congrArg Set.ncard (F.assoc_ends ε i).1
  rw [Set.ncard_range_of_injective (F.assoc ε i).topX_strictMono.injective,
    Set.ncard_range_of_injective (F.piece ε i).bottomX_strictMono.injective] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

namespace AssociatingModel

open scoped ContDiff

/-- The skeleton of `m` arcs, the arc `k` from the bottom point `k` to the top point `σ k`. -/
def permSkel {m : ℕ} (σ : Equiv.Perm (Fin m)) : TangleSkeleton where
  circles := 0
  arcs := m
  top := m
  bottom := m
  ends :=
    { toFun := fun q => if q.2 then .inl (σ q.1) else .inr q.1
      invFun := Sum.elim (fun k => (σ.symm k, true)) fun k => (k, false)
      left_inv := by rintro ⟨k, _ | _⟩ <;> simp
      right_inv := by rintro (k | k) <;> simp }

/-- The curve `z ↦ (f z, g z, z)`. -/
def gc (f g : ℝ → ℝ) (z : ℝ) : ℝ³ := !₂[f z, g z, z]

theorem hasDerivAt_gc {f g : ℝ → ℝ} {z : ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : HasDerivAt (gc f g) !₂[deriv f z, deriv g z, 1] z := by
  have hd : HasDerivAt (fun t => ![f t, g t, t]) ![deriv f z, deriv g z, 1] z :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      exacts [hf.hasDerivAt, hg.hasDerivAt, hasDerivAt_id' z]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt z hd

theorem contDiff_gc {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (gc f g) :=
  contDiff_euclidean.2 fun i => by fin_cases i; exacts [hf, hg, contDiff_id]

/-- `m` strands `z ↦ (f k z, g k z, z)`, `0 ≤ z ≤ h`, in the box of width `w`, vertical in the
plane `y = 0` for `z ≤ 1/4` and `z ≥ h - 1/4`, the strand `k` from the bottom point `k` to the
top point `σ k`. -/
structure Strands {m : ℕ} (σ : Equiv.Perm (Fin m)) where
  f : Fin m → ℝ → ℝ
  g : Fin m → ℝ → ℝ
  w : ℝ
  h : ℝ
  top : Fin m → ℝ
  bot : Fin m → ℝ
  w_pos : 0 < w
  h_pos : 0 < h
  f_smooth : ∀ k, ContDiff ℝ ∞ (f k)
  g_smooth : ∀ k, ContDiff ℝ ∞ (g k)
  top_mono : StrictMono top
  bot_mono : StrictMono bot
  top_mem : ∀ k, top k ∈ Ioo 0 w
  bot_mem : ∀ k, bot k ∈ Ioo 0 w
  low : ∀ k z, z ≤ 1 / 4 → f k z = bot k ∧ g k z = 0
  high : ∀ k z, h - 1 / 4 ≤ z → f k z = top (σ k) ∧ g k z = 0
  mem : ∀ k, ∀ z ∈ Ioo 0 h, f k z ∈ Ioo 0 w ∧ g k z ∈ Ioo (-1) 1
  inj : ∀ k k', ∀ z ∈ Icc 0 h, f k z = f k' z → g k z = g k' z → k = k'

namespace Strands

variable {m : ℕ} {σ : Equiv.Perm (Fin m)} (S : Strands σ)

theorem differentiable_f (k : Fin m) : Differentiable ℝ (S.f k) :=
  (S.f_smooth k).differentiable (by simp)

theorem differentiable_g (k : Fin m) : Differentiable ℝ (S.g k) :=
  (S.g_smooth k).differentiable (by simp)

theorem hasDerivAt_arc (k : Fin m) (s : ℝ) :
    HasDerivAt (fun s => gc (S.f k) (S.g k) (S.h * s))
      (S.h • !₂[deriv (S.f k) (S.h * s), deriv (S.g k) (S.h * s), 1]) s := by
  have hl : HasDerivAt (fun s : ℝ => S.h * s) S.h s := by
    simpa using (hasDerivAt_id' s).const_mul S.h
  exact (hasDerivAt_gc (S.differentiable_f k _) (S.differentiable_g k _)).scomp s hl

/-- The tangle of the strands. -/
def tangle : Tangle (permSkel σ) where
  width := S.w
  height := S.h
  width_pos := S.w_pos
  height_pos := S.h_pos
  circ i := i.elim0
  arc k s := gc (S.f k) (S.g k) (S.h * s)
  circ_contDiff i := i.elim0
  arc_contDiff k :=
    (contDiff_gc (S.f_smooth k) (S.g_smooth k)).comp (contDiff_const.mul contDiff_id)
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero k s _ e := by
    have := congrArg (· 2) ((S.hasDerivAt_arc k s).deriv.symm.trans e)
    simp at this
    exact S.h_pos.ne' this
  injective := by
    rintro (⟨i, _⟩ | ⟨k, s⟩) (⟨i', _⟩ | ⟨k', s'⟩) e
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    have e' : gc (S.f k) (S.g k) (S.h * s) = gc (S.f k') (S.g k') (S.h * s') := e
    have h2 := congrArg (· 2) e'
    simp only [gc] at h2
    simp at h2
    have hs : s = s' := Subtype.ext (h2.resolve_right S.h_pos.ne')
    subst hs
    have h0 := congrArg (· 0) e'
    have h1 := congrArg (· 1) e'
    simp only [gc] at h0 h1
    simp at h0 h1
    obtain rfl := S.inj k k' _ ⟨mul_nonneg S.h_pos.le s.2.1,
      mul_le_of_le_one_right S.h_pos.le s.2.2⟩ h0 h1
    rfl
  topX := S.top
  bottomX := S.bot
  topX_strictMono := S.top_mono
  bottomX_strictMono := S.bot_mono
  topX_mem := S.top_mem
  bottomX_mem := S.bot_mem
  arc_end k b := by
    cases b
    · show gc (S.f k) (S.g k) (S.h * 0) = !₂[S.bot k, 0, 0]
      obtain ⟨h1, h2⟩ := S.low k 0 (by norm_num)
      simp only [gc, mul_zero, h1, h2]
    · show gc (S.f k) (S.g k) (S.h * 1) = !₂[S.top (σ k), 0, S.h]
      obtain ⟨h1, h2⟩ := S.high k S.h (by linarith)
      simp only [gc, mul_one, h1, h2]
  circ_mem i := i.elim0
  arc_mem k s hs := by
    have hz : S.h * s ∈ Ioo 0 S.h := ⟨mul_pos S.h_pos hs.1, by nlinarith [S.h_pos, hs.2]⟩
    exact ⟨(S.mem k _ hz).1, (S.mem k _ hz).2, hz⟩

theorem unitTangent_arc (k : Fin m) (s : ℝ) :
    Tangle.unitTangent (fun s => gc (S.f k) (S.g k) (S.h * s)) s =
      Tangle.unitTangent (gc (S.f k) (S.g k)) (S.h * s) := by
  have hF := hasDerivAt_gc (S.differentiable_f k (S.h * s)) (S.differentiable_g k (S.h * s))
  have e : (S.h * ‖(!₂[deriv (S.f k) (S.h * s), deriv (S.g k) (S.h * s), 1] : ℝ³)‖)⁻¹ * S.h =
      ‖(!₂[deriv (S.f k) (S.h * s), deriv (S.g k) (S.h * s), 1] : ℝ³)‖⁻¹ := by
    rw [mul_inv, mul_comm S.h⁻¹, mul_assoc, inv_mul_cancel₀ S.h_pos.ne', mul_one]
  rw [Tangle.unitTangent, Tangle.unitTangent, (S.hasDerivAt_arc k s).deriv, hF.deriv, norm_smul,
    smul_smul, Real.norm_eq_abs, abs_of_pos S.h_pos, e]

/-- The oriented image: the strands with their unit tangents, over the heights `[0, h]`. -/
theorem orientedImage_tangle :
    S.tangle.orientedImage = ⋃ k, Tangle.unitTangent (gc (S.f k) (S.g k)) '' Icc 0 S.h := by
  have : IsEmpty (Fin (permSkel σ).circles) := inferInstanceAs (IsEmpty (Fin 0))
  simp only [Tangle.orientedImage]
  rw [iUnion_of_empty, empty_union]
  refine iUnion_congr fun k => ?_
  have e : Tangle.unitTangent (fun s => gc (S.f k) (S.g k) (S.h * s)) =
      Tangle.unitTangent (gc (S.f k) (S.g k)) ∘ (S.h * ·) := funext (S.unitTangent_arc k)
  show Tangle.unitTangent (fun s => gc (S.f k) (S.g k) (S.h * s)) '' Icc 0 1 = _
  rw [e, image_comp, image_mul_left_Icc S.h_pos.le zero_le_one, mul_zero, mul_one]

theorem image_tangle :
    S.tangle.image = ⋃ k, gc (S.f k) (S.g k) '' Icc 0 S.h := by
  ext p
  simp only [Tangle.image, Tangle.toFun, mem_range, mem_iUnion, mem_image]
  constructor
  · rintro ⟨(⟨i, _⟩ | ⟨k, s, hs⟩), rfl⟩
    · exact i.elim0
    · exact ⟨k, S.h * s, ⟨mul_nonneg S.h_pos.le hs.1, by nlinarith [hs.2, S.h_pos]⟩, rfl⟩
  · rintro ⟨k, t, ht, rfl⟩
    refine ⟨.inr (k, ⟨t / S.h, div_nonneg ht.1 S.h_pos.le, (div_le_one S.h_pos).2 ht.2⟩), ?_⟩
    show gc (S.f k) (S.g k) (S.h * (t / S.h)) = _
    rw [mul_div_cancel₀ t S.h_pos.ne']

/-- The same strands, read with another (pointwise equal) permutation. -/
def withPerm (τ : Equiv.Perm (Fin m)) (hτ : ∀ k, σ k = τ k) : Strands τ where
  __ := S
  high k z hz := hτ k ▸ S.high k z hz

/-- The horizontal rescaling `(x, y, z) ↦ (e x, e y, z)`, `0 < e ≤ 1`. -/
def rescale (e : ℝ) (he : e ∈ Ioc 0 1) : Strands σ where
  f k z := e * S.f k z
  g k z := e * S.g k z
  w := e * S.w
  h := S.h
  top k := e * S.top k
  bot k := e * S.bot k
  w_pos := mul_pos he.1 S.w_pos
  h_pos := S.h_pos
  f_smooth k := contDiff_const.mul (S.f_smooth k)
  g_smooth k := contDiff_const.mul (S.g_smooth k)
  top_mono := S.top_mono.const_mul he.1
  bot_mono := S.bot_mono.const_mul he.1
  top_mem k := ⟨mul_pos he.1 (S.top_mem k).1, mul_lt_mul_of_pos_left (S.top_mem k).2 he.1⟩
  bot_mem k := ⟨mul_pos he.1 (S.bot_mem k).1, mul_lt_mul_of_pos_left (S.bot_mem k).2 he.1⟩
  low k z hz := by simp [S.low k z hz]
  high k z hz := by simp [S.high k z hz]
  mem k z hz := by
    obtain ⟨⟨a, b⟩, c, d⟩ := S.mem k z hz
    exact ⟨⟨mul_pos he.1 a, mul_lt_mul_of_pos_left b he.1⟩, by nlinarith [he.1, he.2],
      by nlinarith [he.1, he.2]⟩
  inj k k' z hz h1 h2 :=
    S.inj k k' z hz (mul_left_cancel₀ he.1.ne' h1) (mul_left_cancel₀ he.1.ne' h2)

theorem isRescale (e : ℝ) (he : e ∈ Ioc 0 1) : S.tangle.IsRescale e (S.rescale e he).tangle :=
  ⟨he.1, rfl, rfl, fun i => i.elim0, fun _ _ => rfl⟩

end Strands

theorem unitTangent_congr {F G : ℝ → ℝ³} {z : ℝ} (h : F =ᶠ[𝓝 z] G) :
    Tangle.unitTangent F z = Tangle.unitTangent G z := by
  rw [Tangle.unitTangent, Tangle.unitTangent, h.deriv_eq, h.eq_of_nhds]

theorem unitTangent_shift (F : ℝ → ℝ³) (c : ℝ) (v : ℝ³) (z : ℝ) :
    Tangle.unitTangent (fun u => F (u - c) + v) z =
      ((Tangle.unitTangent F (z - c)).1 + v, (Tangle.unitTangent F (z - c)).2) := by
  simp only [Tangle.unitTangent, deriv_add_const, deriv_comp_sub_const]

/-- `τ u = smoothTransition (2u - 1/2)`: `0` for `u ≤ 1/4`, `1` for `u ≥ 3/4`. -/
def sig (u : ℝ) : ℝ := smoothTransition (2 * u - 1 / 2)

theorem contDiff_sig : ContDiff ℝ ∞ sig :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem sig_nonneg (u : ℝ) : 0 ≤ sig u := smoothTransition.nonneg _
theorem sig_le_one (u : ℝ) : sig u ≤ 1 := smoothTransition.le_one _

theorem sig_of_le {u : ℝ} (hu : u ≤ 1 / 4) : sig u = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem sig_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : sig u = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem convex_mem {a c lo hi s : ℝ} (ha : a ∈ Ioo lo hi) (hc : c ∈ Ioo lo hi) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : a + (c - a) * s ∈ Ioo lo hi := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hc0, hc1⟩ := hc
  rcases le_total a c with h | h
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

theorem convex_lt {a a' c c' s : ℝ} (ha : a < a') (hc : c < c') (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    a + (c - a) * s < a' + (c' - a') * s := by
  rcases eq_or_lt_of_le hs1 with rfl | h
  · linarith
  · nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 h), mul_nonneg (sub_nonneg.2 hc.le) hs0]

namespace Strands

variable {m : ℕ} {σA σB : Equiv.Perm (Fin m)} (A : Strands σA) (B : Strands σB)

/-- The strand `k` of `A` stacked on `B`: `B`'s strand `k`, then `A`'s strand `σB k`. -/
def stackF (k : Fin m) (z : ℝ) : ℝ := B.f k z + A.f (σB k) (z - B.h) - A.bot (σB k)

/-- Its depth. -/
def stackG (k : Fin m) (z : ℝ) : ℝ := B.g k z + A.g (σB k) (z - B.h)

theorem stack_lower (k : Fin m) {z : ℝ} (hz : z ≤ B.h + 1 / 4) :
    stackF A B k z = B.f k z ∧ stackG A B k z = B.g k z := by
  obtain ⟨h1, h2⟩ := A.low (σB k) (z - B.h) (by linarith)
  simp only [stackF, stackG, h1, h2]
  constructor <;> ring

theorem stack_upper (hbt : ∀ k, B.top k = A.bot k) (k : Fin m) {z : ℝ} (hz : B.h - 1 / 4 ≤ z) :
    stackF A B k z = A.f (σB k) (z - B.h) ∧ stackG A B k z = A.g (σB k) (z - B.h) := by
  obtain ⟨h1, h2⟩ := B.high k z hz
  simp only [stackF, stackG, h1, h2, hbt]
  constructor <;> ring

/-- `A` stacked on `B` (`A` on top) in the box of the wider one, read with the permutation
`σ = σA ∘ σB`. -/
def stack (σ : Equiv.Perm (Fin m)) (hσ : ∀ k, σ k = σA (σB k))
    (hbt : ∀ k, B.top k = A.bot k) : Strands σ where
  f := stackF A B
  g := stackG A B
  w := max A.w B.w
  h := A.h + B.h
  top := A.top
  bot := B.bot
  w_pos := lt_max_of_lt_right B.w_pos
  h_pos := add_pos A.h_pos B.h_pos
  f_smooth k := ((B.f_smooth k).add ((A.f_smooth _).comp (contDiff_id.sub contDiff_const))).sub
    contDiff_const
  g_smooth k := (B.g_smooth k).add ((A.g_smooth _).comp (contDiff_id.sub contDiff_const))
  top_mono := A.top_mono
  bot_mono := B.bot_mono
  top_mem k := ⟨(A.top_mem k).1, lt_max_of_lt_left (A.top_mem k).2⟩
  bot_mem k := ⟨(B.bot_mem k).1, lt_max_of_lt_right (B.bot_mem k).2⟩
  low k z hz := by
    have hz' : z ≤ B.h + 1 / 4 := by linarith [B.h_pos]
    rw [(stack_lower A B k hz').1, (stack_lower A B k hz').2]
    exact B.low k z hz
  high k z hz := by
    rw [(stack_upper A B hbt k (by linarith [A.h_pos])).1,
      (stack_upper A B hbt k (by linarith [A.h_pos])).2, hσ]
    exact A.high _ _ (by linarith)
  mem k z hz := by
    rcases lt_or_ge z B.h with h | h
    · rw [(stack_lower A B k (by linarith)).1, (stack_lower A B k (by linarith)).2]
      obtain ⟨⟨a, b⟩, c⟩ := B.mem k z ⟨hz.1, h⟩
      exact ⟨⟨a, lt_max_of_lt_right b⟩, c⟩
    rw [(stack_upper A B hbt k (by linarith)).1, (stack_upper A B hbt k (by linarith)).2]
    rcases eq_or_lt_of_le h with rfl | h
    · rw [sub_self, (A.low _ 0 (by norm_num)).1, (A.low _ 0 (by norm_num)).2]
      exact ⟨⟨(A.bot_mem _).1, lt_max_of_lt_left (A.bot_mem _).2⟩, by norm_num, by norm_num⟩
    · obtain ⟨⟨a, b⟩, c⟩ := A.mem (σB k) (z - B.h) ⟨by linarith, by linarith [hz.2]⟩
      exact ⟨⟨a, lt_max_of_lt_left b⟩, c⟩
  inj k k' z hz h1 h2 := by
    rcases le_or_gt z B.h with h | h
    · rw [(stack_lower A B k (by linarith)).1, (stack_lower A B k' (by linarith)).1] at h1
      rw [(stack_lower A B k (by linarith)).2, (stack_lower A B k' (by linarith)).2] at h2
      exact B.inj k k' z ⟨hz.1, h⟩ h1 h2
    · rw [(stack_upper A B hbt k (by linarith)).1, (stack_upper A B hbt k' (by linarith)).1] at h1
      rw [(stack_upper A B hbt k (by linarith)).2, (stack_upper A B hbt k' (by linarith)).2] at h2
      exact σB.injective (A.inj _ _ _ ⟨by linarith, by linarith [hz.2]⟩ h1 h2)

theorem isPaddedStack_stack (σ : Equiv.Perm (Fin m)) (hσ : ∀ k, σ k = σA (σB k))
    (hbt : ∀ k, B.top k = A.bot k) :
    A.tangle.IsPaddedStack B.tangle (stack A B σ hσ hbt).tangle := by
  refine ⟨rfl, rfl, (congrArg range (funext hbt)).symm, ?_⟩
  simp only [orientedImage_tangle, image_iUnion]
  have hB : ∀ k, Tangle.unitTangent (gc (stackF A B k) (stackG A B k)) '' Icc 0 B.h =
      Tangle.unitTangent (gc (B.f k) (B.g k)) '' Icc 0 B.h := fun k => by
    refine image_congr fun z hz => unitTangent_congr ?_
    filter_upwards [Iio_mem_nhds (show z < B.h + 1 / 4 by linarith [hz.2])] with u hu
    simp only [gc, (stack_lower A B k (le_of_lt hu)).1, (stack_lower A B k (le_of_lt hu)).2]
  have hA : ∀ k, Tangle.unitTangent (gc (stackF A B k) (stackG A B k)) '' Icc B.h (A.h + B.h) =
      (fun q => (q.1 + !₂[0, 0, B.h], q.2)) ''
        (Tangle.unitTangent (gc (A.f (σB k)) (A.g (σB k))) '' Icc 0 A.h) := fun k => by
    rw [show Icc B.h (A.h + B.h) = (· + B.h) '' Icc 0 A.h by rw [image_add_const_Icc, zero_add],
      image_image, image_image]
    refine image_congr fun z hz => ?_
    have e : gc (stackF A B k) (stackG A B k) =ᶠ[𝓝 (z + B.h)]
        fun u => gc (A.f (σB k)) (A.g (σB k)) (u - B.h) + !₂[0, 0, B.h] := by
      filter_upwards [Ioi_mem_nhds (show B.h - 1 / 4 < z + B.h by linarith [hz.1])] with u hu
      rw [gc, gc, (stack_upper A B hbt k (le_of_lt hu)).1, (stack_upper A B hbt k (le_of_lt hu)).2]
      ext i
      fin_cases i <;> simp
    rw [unitTangent_congr e, unitTangent_shift, add_sub_cancel_right]
  show (⋃ k, Tangle.unitTangent (gc (stackF A B k) (stackG A B k)) '' Icc 0 (A.h + B.h)) = _
  rw [← Icc_union_Icc_eq_Icc B.h_pos.le (by linarith [A.h_pos] : B.h ≤ A.h + B.h)]
  simp only [image_union, iUnion_union_distrib, hB, hA]
  rw [union_comm]
  congr 1
  exact σB.surjective.iUnion_comp fun j => (fun q => (q.1 + !₂[0, 0, B.h], q.2)) ''
    (Tangle.unitTangent (gc (A.f j) (A.g j)) '' Icc 0 A.h)

/-- Strands sliding from the bottom positions `b` to the top positions `t`, with no crossing. -/
def slide (b t : Fin m → ℝ) (w : ℝ) (hw : 0 < w) (hb : StrictMono b) (ht : StrictMono t)
    (hbm : ∀ k, b k ∈ Ioo 0 w) (htm : ∀ k, t k ∈ Ioo 0 w) : Strands (1 : Equiv.Perm (Fin m)) where
  f k z := b k + (t k - b k) * sig z
  g _ _ := 0
  w := w
  h := 1
  top := t
  bot := b
  w_pos := hw
  h_pos := one_pos
  f_smooth _ := contDiff_const.add (contDiff_const.mul contDiff_sig)
  g_smooth _ := contDiff_const
  top_mono := ht
  bot_mono := hb
  top_mem := htm
  bot_mem := hbm
  low k z hz := ⟨by rw [sig_of_le hz]; ring, rfl⟩
  high k z hz := ⟨by rw [sig_of_ge (by linarith)]; simp, rfl⟩
  mem k z _ := ⟨convex_mem (hbm k) (htm k) (sig_nonneg z) (sig_le_one z), by norm_num⟩
  inj k k' z _ h _ := (show StrictMono fun k => b k + (t k - b k) * sig z from
    fun _ _ hk => convex_lt (hb hk) (ht hk) (sig_nonneg z) (sig_le_one z)).injective h

theorem slide_crossingless (b t : Fin m → ℝ) (w : ℝ) (hw : 0 < w) (hb : StrictMono b)
    (ht : StrictMono t) (hbm : ∀ k, b k ∈ Ioo 0 w) (htm : ∀ k, t k ∈ Ioo 0 w) :
    (permSkel (1 : Equiv.Perm (Fin m))).circles = 0 ∧
    (∀ j, ((permSkel (1 : Equiv.Perm (Fin m))).ends (j, false)).isLeft ≠
      ((permSkel (1 : Equiv.Perm (Fin m))).ends (j, true)).isLeft) ∧
    InjOn (fun p : ℝ³ => (p 0, p 2)) (slide b t w hw hb ht hbm htm).tangle.image := by
  refine ⟨rfl, fun _ => Bool.false_ne_true, ?_⟩
  rw [image_tangle]
  rintro _ hx _ hy e
  simp only [mem_iUnion, mem_image] at hx hy
  obtain ⟨k, z, -, rfl⟩ := hx
  obtain ⟨k', z', -, rfl⟩ := hy
  simp only [gc, Prod.mk.injEq] at e
  simp at e
  obtain ⟨e1, rfl⟩ := e
  obtain rfl := (show StrictMono fun k => b k + (t k - b k) * sig z from
    fun _ _ hk => convex_lt (hb hk) (ht hk) (sig_nonneg z) (sig_le_one z)).injective e1
  rfl

end Strands

open Strands

theorem cross_ne {e s : ℝ} (he : 0 < e) (h1 : e * (1 / 2 + s) = e * (3 / 2 - s)) :
    e * (s * (1 - s)) ≠ 0 := by
  have : 1 / 2 + s = 3 / 2 - s := mul_left_cancel₀ he.ne' h1
  obtain rfl : s = 1 / 2 := by linarith
  norm_num
  exact he.ne'

/-- The elementary crossing `X₊` of the library (`TangleGenerator.arcs .pos`). -/
def crossLeaf : Strands (Equiv.swap (0 : Fin 2) 1) where
  f := ![fun z => 1 / 2 + sig z, fun z => 3 / 2 - sig z]
  g := ![fun _ => 0, fun z => sig z * (1 - sig z)]
  w := 2
  h := 1
  top := ![1 / 2, 3 / 2]
  bot := ![1 / 2, 3 / 2]
  w_pos := two_pos
  h_pos := one_pos
  f_smooth k := by
    fin_cases k
    exacts [contDiff_const.add contDiff_sig, contDiff_const.sub contDiff_sig]
  g_smooth k := by
    fin_cases k
    exacts [contDiff_const, contDiff_sig.mul (contDiff_const.sub contDiff_sig)]
  top_mono := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num
  bot_mono := Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; norm_num
  top_mem k := by fin_cases k <;> norm_num
  bot_mem k := by fin_cases k <;> norm_num
  low k z hz := by fin_cases k <;> simp [sig_of_le hz]
  high k z hz := by fin_cases k <;> simp [sig_of_ge (show 3 / 4 ≤ z by linarith)] <;> norm_num
  mem k z _ := by
    have := sig_nonneg z
    have := sig_le_one z
    fin_cases k <;> simp <;> (repeat' constructor) <;> nlinarith
  inj k k' z _ h1 h2 := by
    fin_cases k <;> fin_cases k' <;> simp at h1 h2 ⊢
    all_goals rcases h2 with h | h <;> linarith

/-- The parameter `ε`, moved to `1` outside `(0, 1]`. -/
def clampε (ε : ℝ) : ℝ := if ε ∈ Ioc 0 1 then ε else 1

theorem clampε_mem (ε : ℝ) : clampε ε ∈ Ioc 0 1 := by
  unfold clampε
  split_ifs with h
  · exact h
  · exact ⟨one_pos, le_rfl⟩

theorem clampε_of_mem {ε : ℝ} (h : ε ∈ Ioc 0 1) : clampε ε = ε := if_pos h

theorem sig_bounds (z : ℝ) : 0 ≤ sig z ∧ sig z ≤ 1 ∧ 0 ≤ sig z * (1 - sig z) ∧
    sig z * (1 - sig z) ≤ 1 / 4 :=
  ⟨sig_nonneg z, sig_le_one z, mul_nonneg (sig_nonneg z) (sub_nonneg.2 (sig_le_one z)),
    by nlinarith [sq_nonneg (sig z - 1 / 2)]⟩

/-- `X₊ ⊗_ε id`: the crossing rescaled by `ε` at `x ∈ [0, 2ε]`, the strand at `x = 1 + 3ε/2`. -/
def crossId (ε : ℝ) : Strands (Equiv.swap (0 : Fin 3) 1) where
  f := ![fun z => clampε ε * (1 / 2 + sig z), fun z => clampε ε * (3 / 2 - sig z),
    fun _ => 1 + 3 * clampε ε / 2]
  g := ![fun _ => 0, fun z => clampε ε * (sig z * (1 - sig z)), fun _ => 0]
  w := 1 + 2 * clampε ε
  h := 1
  top := ![clampε ε / 2, 3 * clampε ε / 2, 1 + 3 * clampε ε / 2]
  bot := ![clampε ε / 2, 3 * clampε ε / 2, 1 + 3 * clampε ε / 2]
  w_pos := by linarith [(clampε_mem ε).1]
  h_pos := one_pos
  f_smooth k := by
    fin_cases k
    exacts [contDiff_const.mul (contDiff_const.add contDiff_sig),
      contDiff_const.mul (contDiff_const.sub contDiff_sig), contDiff_const]
  g_smooth k := by
    fin_cases k
    exacts [contDiff_const, contDiff_const.mul (contDiff_sig.mul (contDiff_const.sub contDiff_sig)),
      contDiff_const]
  top_mono := Fin.strictMono_iff_lt_succ.2 fun i => by
    have := (clampε_mem ε).1
    fin_cases i
    all_goals simp
    all_goals linarith
  bot_mono := Fin.strictMono_iff_lt_succ.2 fun i => by
    have := (clampε_mem ε).1
    fin_cases i
    all_goals simp
    all_goals linarith
  top_mem k := by
    have := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;> linarith [this.1, this.2]
  bot_mem k := by
    have := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;> linarith [this.1, this.2]
  low k z hz := by fin_cases k <;> simp [sig_of_le hz] <;> ring
  high k z hz := by
    fin_cases k <;> simp [sig_of_ge (show 3 / 4 ≤ z by linarith), Equiv.swap_apply_def] <;> ring
  mem k z _ := by
    obtain ⟨a, b, c, d⟩ := sig_bounds z
    obtain ⟨he, he'⟩ := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;>
      nlinarith [mul_le_mul_of_nonneg_left b he.le, mul_nonneg he.le a,
        mul_le_mul_of_nonneg_left d he.le, mul_nonneg he.le c]
  inj k k' z _ h1 h2 := by
    obtain ⟨a, b, c, d⟩ := sig_bounds z
    obtain ⟨he, he'⟩ := clampε_mem ε
    fin_cases k <;> fin_cases k' <;> simp at h1 h2 ⊢
    all_goals first
      | nlinarith [mul_le_mul_of_nonneg_left b he.le, mul_nonneg he.le a]
      | (rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> linarith)

/-- `id ⊗_ε X₊`: the strand at `x = ε/2`, the crossing rescaled by `ε` at `x ∈ [1, 1 + 2ε]`. -/
def idCross (ε : ℝ) : Strands (Equiv.swap (1 : Fin 3) 2) where
  f := ![fun _ => clampε ε / 2, fun z => 1 + clampε ε * (1 / 2 + sig z),
    fun z => 1 + clampε ε * (3 / 2 - sig z)]
  g := ![fun _ => 0, fun _ => 0, fun z => clampε ε * (sig z * (1 - sig z))]
  w := 1 + 2 * clampε ε
  h := 1
  top := ![clampε ε / 2, 1 + clampε ε / 2, 1 + 3 * clampε ε / 2]
  bot := ![clampε ε / 2, 1 + clampε ε / 2, 1 + 3 * clampε ε / 2]
  w_pos := by linarith [(clampε_mem ε).1]
  h_pos := one_pos
  f_smooth k := by
    fin_cases k
    exacts [contDiff_const,
      contDiff_const.add (contDiff_const.mul (contDiff_const.add contDiff_sig)),
      contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_sig))]
  g_smooth k := by
    fin_cases k
    exacts [contDiff_const, contDiff_const,
      contDiff_const.mul (contDiff_sig.mul (contDiff_const.sub contDiff_sig))]
  top_mono := Fin.strictMono_iff_lt_succ.2 fun i => by
    have := (clampε_mem ε).1
    fin_cases i
    all_goals simp
    all_goals linarith
  bot_mono := Fin.strictMono_iff_lt_succ.2 fun i => by
    have := (clampε_mem ε).1
    fin_cases i
    all_goals simp
    all_goals linarith
  top_mem k := by
    have := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;> linarith [this.1, this.2]
  bot_mem k := by
    have := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;> linarith [this.1, this.2]
  low k z hz := by fin_cases k <;> simp [sig_of_le hz] <;> ring
  high k z hz := by
    fin_cases k <;> simp [sig_of_ge (show 3 / 4 ≤ z by linarith), Equiv.swap_apply_def] <;> ring
  mem k z _ := by
    obtain ⟨a, b, c, d⟩ := sig_bounds z
    obtain ⟨he, he'⟩ := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;>
      nlinarith [mul_le_mul_of_nonneg_left b he.le, mul_nonneg he.le a,
        mul_le_mul_of_nonneg_left d he.le, mul_nonneg he.le c]
  inj k k' z _ h1 h2 := by
    obtain ⟨a, b, c, d⟩ := sig_bounds z
    obtain ⟨he, he'⟩ := clampε_mem ε
    fin_cases k <;> fin_cases k' <;> simp at h1 h2 ⊢
    all_goals first
      | nlinarith [mul_le_mul_of_nonneg_left b he.le, mul_nonneg he.le a]
      | (rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> linarith)

/-- The elementary strand `id`: `z ↦ (1/2, 0, z)`. -/
def idLeaf : Strands (1 : Equiv.Perm (Fin 1)) where
  f _ _ := 1 / 2
  g _ _ := 0
  w := 1
  h := 1
  top _ := 1 / 2
  bot _ := 1 / 2
  w_pos := one_pos
  h_pos := one_pos
  f_smooth _ := contDiff_const
  g_smooth _ := contDiff_const
  top_mono := Subsingleton.strictMono _
  bot_mono := Subsingleton.strictMono _
  top_mem _ := ⟨by norm_num, by norm_num⟩
  bot_mem _ := ⟨by norm_num, by norm_num⟩
  low _ _ _ := ⟨rfl, rfl⟩
  high _ _ _ := ⟨rfl, rfl⟩
  mem _ _ _ := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  inj _ _ _ _ _ _ := Subsingleton.elim _ _

theorem iUnion_fin_one {α : Type*} (A : Fin 1 → Set α) : ⋃ k, A k = A 0 := by
  ext; simp [Fin.exists_fin_one]

theorem iUnion_fin_two' {α : Type*} (A : Fin 2 → Set α) : ⋃ k, A k = A 0 ∪ A 1 := by
  ext; simp [Fin.exists_fin_two]

theorem iUnion_fin_three {α : Type*} (A : Fin 3 → Set α) : ⋃ k, A k = A 0 ∪ A 1 ∪ A 2 := by
  ext; simp [Fin.exists_fin_succ, or_assoc]

theorem shiftX_image (f g : ℝ → ℝ) (c : ℝ) (I : Set ℝ) :
    (fun q : ℝ³ × ℝ³ => (q.1 + !₂[c, 0, 0], q.2)) '' (Tangle.unitTangent (gc f g) '' I) =
      Tangle.unitTangent (gc (fun z => f z + c) g) '' I := by
  rw [image_image]
  refine image_congr fun z _ => ?_
  have e : gc (fun z => f z + c) g = fun u => gc f g (u - 0) + !₂[c, 0, 0] := by
    funext u
    simp only [gc, sub_zero]
    ext i
    fin_cases i <;> simp
  rw [e, unitTangent_shift, sub_zero]

theorem crossLeaf_isSimple : crossLeaf.tangle.IsSimpleModel [(.pos, false)] := by
  refine ⟨rfl, fun _ => by
    simp [TangleGenerator.width, TangleGenerator.bottom, TangleGenerator.top, crossLeaf,
      Strands.tangle], ?_⟩
  rw [orientedImage_tangle, iUnion_fin_two']
  simp only [TangleGenerator.tensorImage, TangleGenerator.orientedArcs, TangleGenerator.arcs,
    Bool.false_eq_true, false_and, ↓reduceIte, List.mem_cons, iUnion_iUnion_eq_or_left,
    List.not_mem_nil, iUnion_of_empty, iUnion_empty, image_empty, union_empty]
  rfl

theorem idLeaf_isSimple : idLeaf.tangle.IsSimpleModel [(.id, false)] := by
  refine ⟨rfl, fun _ => by
    simp [TangleGenerator.width, TangleGenerator.bottom, TangleGenerator.top, idLeaf,
      Strands.tangle], ?_⟩
  rw [orientedImage_tangle, iUnion_fin_one]
  simp only [TangleGenerator.tensorImage, TangleGenerator.orientedArcs, TangleGenerator.arcs,
    Bool.false_eq_true, false_and, ↓reduceIte, List.mem_singleton, iUnion_iUnion_eq_left,
    image_empty, union_empty]
  rfl

theorem crossId_isParamTensor {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    crossLeaf.tangle.IsParamTensor ε idLeaf.tangle (crossId ε).tangle := by
  have hc := clampε_of_mem hε
  refine ⟨hε.2, (crossLeaf.rescale ε hε).tangle, (idLeaf.rescale ε hε).tangle,
    crossLeaf.isRescale ε hε, idLeaf.isRescale ε hε, rfl, rfl, ?_, ?_⟩
  · show 1 + 2 * clampε ε = ε * 2 + (1 - ε) + ε * 1
    rw [hc]; ring
  rw [orientedImage_tangle, orientedImage_tangle, orientedImage_tangle, image_iUnion,
    iUnion_fin_three, iUnion_fin_two', iUnion_fin_one, shiftX_image]
  have f0 : (crossId ε).f 0 = (crossLeaf.rescale ε hε).f 0 := by
    funext z; simp [crossId, rescale, crossLeaf, hc]
  have f1 : (crossId ε).f 1 = (crossLeaf.rescale ε hε).f 1 := by
    funext z; simp [crossId, rescale, crossLeaf, hc]
  have g0 : (crossId ε).g 0 = (crossLeaf.rescale ε hε).g 0 := by
    funext z; simp [crossId, rescale, crossLeaf]
  have g1 : (crossId ε).g 1 = (crossLeaf.rescale ε hε).g 1 := by
    funext z; simp [crossId, rescale, crossLeaf, hc]
  have f2 : (crossId ε).f 2 = fun z => (idLeaf.rescale ε hε).f 0 z +
      ((crossLeaf.rescale ε hε).tangle.width + (1 - ε)) := by
    funext z; simp [crossId, rescale, idLeaf, crossLeaf, Strands.tangle, hc]; ring
  have g2 : (crossId ε).g 2 = (idLeaf.rescale ε hε).g 0 := by
    funext z; simp [crossId, rescale, idLeaf]
  rw [f0, f1, f2, g0, g1, g2]
  rfl

theorem idCross_isParamTensor {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    idLeaf.tangle.IsParamTensor ε crossLeaf.tangle (idCross ε).tangle := by
  have hc := clampε_of_mem hε
  refine ⟨hε.2, (idLeaf.rescale ε hε).tangle, (crossLeaf.rescale ε hε).tangle,
    idLeaf.isRescale ε hε, crossLeaf.isRescale ε hε, rfl, rfl, ?_, ?_⟩
  · show 1 + 2 * clampε ε = ε * 1 + (1 - ε) + ε * 2
    rw [hc]; ring
  rw [orientedImage_tangle, orientedImage_tangle, orientedImage_tangle, image_iUnion,
    iUnion_fin_three, iUnion_fin_two', iUnion_fin_one, shiftX_image, shiftX_image]
  have f0 : (idCross ε).f 0 = (idLeaf.rescale ε hε).f 0 := by
    funext z; simp [idCross, rescale, idLeaf, hc]; ring
  have g0 : (idCross ε).g 0 = (idLeaf.rescale ε hε).g 0 := by
    funext z; simp [idCross, rescale, idLeaf]
  have f1 : (idCross ε).f 1 = fun z => (crossLeaf.rescale ε hε).f 0 z +
      ((idLeaf.rescale ε hε).tangle.width + (1 - ε)) := by
    funext z; simp [idCross, rescale, idLeaf, crossLeaf, Strands.tangle, hc]; ring
  have g1 : (idCross ε).g 1 = (crossLeaf.rescale ε hε).g 0 := by
    funext z; simp [idCross, rescale, crossLeaf]
  have f2 : (idCross ε).f 2 = fun z => (crossLeaf.rescale ε hε).f 1 z +
      ((idLeaf.rescale ε hε).tangle.width + (1 - ε)) := by
    funext z; simp [idCross, rescale, idLeaf, crossLeaf, Strands.tangle, hc]; ring
  have g2 : (idCross ε).g 2 = (crossLeaf.rescale ε hε).g 1 := by
    funext z; simp [idCross, rescale, crossLeaf, hc]
  rw [f0, f1, f2, g0, g1, g2, union_assoc]
  rfl

/-- The permutations of the two pieces: `X₊ ⊗ id` swaps the ends `0, 1`, `id ⊗ X₊` the ends
`1, 2`. -/
def pieceσ : Fin 2 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 1 2]

/-- The pieces `T₁^ε = X₊ ⊗_ε id` and `T₂^ε = id ⊗_ε X₊`. -/
def pieceS (ε : ℝ) : (i : Fin 2) → Strands (pieceσ i)
  | 0 => (crossId ε).withPerm _ fun _ => rfl
  | 1 => (idCross ε).withPerm _ fun _ => rfl

/-- The associating tangle `Q₁^ε`: from `ε/2, 1 + ε/2, 1 + 3ε/2` (the top ends of `T₂^ε`) up to
`ε/2, 3ε/2, 1 + 3ε/2` (the bottom ends of `T₁^ε`); the middle strand moves by `1 - ε`. -/
def assocS (ε : ℝ) : Strands (1 : Equiv.Perm (Fin 3)) :=
  slide (idCross ε).top (crossId ε).bot (1 + 2 * clampε ε) (crossId ε).w_pos (idCross ε).top_mono
    (crossId ε).bot_mono (idCross ε).top_mem (crossId ε).bot_mem

/-- The vertical strands below `T₂^ε` (the unused last `Q₂^ε`). -/
def lastAssocS (ε : ℝ) : Strands (1 : Equiv.Perm (Fin 3)) :=
  slide (idCross ε).bot (idCross ε).bot (1 + 2 * clampε ε) (crossId ε).w_pos (idCross ε).bot_mono
    (idCross ε).bot_mono (idCross ε).bot_mem (idCross ε).bot_mem

/-- The permutation of `K`: the strand from the bottom point `k` ends at the top point
`σ₁ (σ₂ k)`. -/
def knotσ : Equiv.Perm (Fin 3) := pieceσ 0 * pieceσ 1

/-- `Q₁^ε · T₂^ε`. -/
def lowerS (ε : ℝ) : Strands (pieceσ 1) :=
  stack (assocS ε) (pieceS ε 1) (pieceσ 1) (fun _ => rfl) fun _ => rfl

/-- `K^ε = T₁^ε · Q₁^ε · T₂^ε`. -/
def familyS (ε : ℝ) : Strands knotσ :=
  stack (pieceS ε 0) (lowerS ε) knotσ (fun _ => rfl) fun _ => rfl

/-- `K = K^1 = (X₊ ⊗ id) · Q₁^1 · (id ⊗ X₊)`, `Q₁^1` three vertical strands. -/
def crossKnot : Tangle (permSkel knotσ) := (familyS 1).tangle

/-- Equivalence of tangles is reflexive: the constant family. -/
theorem equivalent_self {X : TangleSkeleton} (T : Tangle X) : T.Equivalent T :=
  ⟨fun _ => T, rfl, rfl, fun i => (T.circ_contDiff i).comp contDiff_snd,
    fun j => (T.arc_contDiff j).comp contDiff_snd⟩

/-- An associating family for `K = (X₊ ⊗ id) · (id ⊗ X₊)` (CDM §8.10) in which `Q₁^ε` moves an
end: `T₁^ε = X₊ ⊗_ε id` (parenthesized `(X₊)(id)`, bottom ends `ε/2, 3ε/2, 1 + 3ε/2`),
`T₂^ε = id ⊗_ε X₊` (parenthesized `(id)(X₊)`, top ends `ε/2, 1 + ε/2, 1 + 3ε/2`), and `Q₁^ε`
carries the middle end from `1 + ε/2` to `3ε/2`; `K^ε = T₁^ε · Q₁^ε · T₂^ε`, `K = K^1`. Both
pieces have width `1 + 2ε`; `widthAssociatingFamily` below has pieces of different widths.
Catalogue: qt-con-family-of-knots-k-approximating-a-knot-via-associating-tangl. -/
def crossAssociatingFamily : crossKnot.AssociatingFamily where
  n := 2
  word := ![[(.pos, false), (.id, false)], [(.id, false), (.pos, false)]]
  parens _ := .node () .nil .nil
  skel i := permSkel (pieceσ i)
  piece ε i := (pieceS ε i).tangle
  assocSkel _ := permSkel 1
  assoc ε := ![(assocS ε).tangle, (lastAssocS ε).tangle]
  family ε := (familyS ε).tangle
  isParenthesized ε hε i := by
    fin_cases i
    · exact .tensor _ _ _ (.leaf _ _ crossLeaf_isSimple) (.leaf _ _ idLeaf_isSimple)
        (crossId_isParamTensor hε)
    · exact .tensor _ _ _ (.leaf _ _ idLeaf_isSimple) (.leaf _ _ crossLeaf_isSimple)
        (idCross_isParamTensor hε)
  assoc_crossingless ε i := by
    fin_cases i
    exacts [slide_crossingless .., slide_crossingless ..]
  assoc_ends ε i := by
    fin_cases i
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun h => absurd h (by norm_num)⟩
  isFamily ε _ := by
    show (familyS ε).tangle.IsProductOf [⟨_, (pieceS ε 0).tangle⟩, ⟨_, (assocS ε).tangle⟩,
      ⟨_, (pieceS ε 1).tangle⟩]
    exact .cons _ _ (lowerS ε).tangle _ (.cons _ _ _ _ (.single _) (isPaddedStack_stack ..))
      (isPaddedStack_stack ..)
  isProduct := equivalent_self _

/-- `Q₁^ε` of `crossAssociatingFamily` moves the middle end for `ε < 1`: its bottom end
`1 + ε/2` is not its top end `3ε/2` (the family is not the all-identity one).
Catalogue: qt-con-family-of-knots-k-approximating-a-knot-via-associating-tangl. -/
theorem crossAssociatingFamily_assoc_moves {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    (crossAssociatingFamily.assoc ε ⟨0, two_pos⟩).bottomX ⟨1, by decide⟩ ≠
      (crossAssociatingFamily.assoc ε ⟨0, two_pos⟩).topX ⟨1, by decide⟩ := by
  have hc := clampε_of_mem (Ioo_subset_Ioc_self hε)
  show (idCross ε).top 1 ≠ (crossId ε).bot 1
  simp [idCross, crossId, hc]
  intro h
  linarith [hε.2]

/-- `id ⊗_ε id`: the strands at `x = ε/2` and `x = 1 + ε/2`, in a box of width `1 + ε`. -/
def idId (ε : ℝ) : Strands (1 : Equiv.Perm (Fin 2)) where
  f := ![fun _ => clampε ε / 2, fun _ => 1 + clampε ε / 2]
  g _ _ := 0
  w := 1 + clampε ε
  h := 1
  top := ![clampε ε / 2, 1 + clampε ε / 2]
  bot := ![clampε ε / 2, 1 + clampε ε / 2]
  w_pos := by linarith [(clampε_mem ε).1]
  h_pos := one_pos
  f_smooth k := by fin_cases k <;> exact contDiff_const
  g_smooth _ := contDiff_const
  top_mono := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    all_goals simp
  bot_mono := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    all_goals simp
  top_mem k := by
    have := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;> linarith [this.1, this.2]
  bot_mem k := by
    have := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;> linarith [this.1, this.2]
  low k z _ := by fin_cases k <;> simp
  high k z _ := by fin_cases k <;> simp
  mem k z _ := by
    have := clampε_mem ε
    fin_cases k <;> simp <;> (repeat' constructor) <;> linarith [this.1, this.2]
  inj k k' z _ h1 _ := by
    fin_cases k <;> fin_cases k' <;> simp at h1 ⊢

theorem idId_isParamTensor {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    idLeaf.tangle.IsParamTensor ε idLeaf.tangle (idId ε).tangle := by
  have hc := clampε_of_mem hε
  refine ⟨hε.2, (idLeaf.rescale ε hε).tangle, (idLeaf.rescale ε hε).tangle,
    idLeaf.isRescale ε hε, idLeaf.isRescale ε hε, rfl, rfl, ?_, ?_⟩
  · show 1 + clampε ε = ε * 1 + (1 - ε) + ε * 1
    rw [hc]; ring
  rw [orientedImage_tangle, orientedImage_tangle, image_iUnion,
    iUnion_fin_two', iUnion_fin_one, iUnion_fin_one, shiftX_image]
  have f0 : (idId ε).f 0 = (idLeaf.rescale ε hε).f 0 := by
    funext z; simp [idId, rescale, idLeaf, hc]; ring
  have g0 : (idId ε).g 0 = (idLeaf.rescale ε hε).g 0 := by
    funext z; simp [idId, rescale, idLeaf]
  have f1 : (idId ε).f 1 = fun z => (idLeaf.rescale ε hε).f 0 z +
      ((idLeaf.rescale ε hε).tangle.width + (1 - ε)) := by
    funext z; simp [idId, rescale, idLeaf, Strands.tangle, hc]; ring
  have g1 : (idId ε).g 1 = (idLeaf.rescale ε hε).g 0 := by
    funext z; simp [idId, rescale, idLeaf]
  rw [f0, f1, g0, g1]
  rfl

/-- The associating tangle `Q₁^ε`: from `ε/2, 1 + ε/2` (the top ends of `id ⊗_ε id`) up to
`1/2, 3/2` (the bottom ends of `X₊`), in a box of width `2`. -/
def wideAssocS (ε : ℝ) : Strands (1 : Equiv.Perm (Fin 2)) :=
  slide (idId ε).top crossLeaf.bot 2 two_pos (idId ε).top_mono crossLeaf.bot_mono
    (fun k => ⟨((idId ε).top_mem k).1, ((idId ε).top_mem k).2.trans_le
      (show 1 + clampε ε ≤ 2 by linarith [(clampε_mem ε).2])⟩) crossLeaf.bot_mem

/-- The vertical strands below `id ⊗_ε id` (the unused last `Q₂^ε`). -/
def lastWideAssocS (ε : ℝ) : Strands (1 : Equiv.Perm (Fin 2)) :=
  slide (idId ε).bot (idId ε).bot (1 + clampε ε) (idId ε).w_pos (idId ε).bot_mono
    (idId ε).bot_mono (idId ε).bot_mem (idId ε).bot_mem

/-- The permutations of the two pieces: `X₊` swaps its ends, `id ⊗ id` fixes them. -/
def widthσ : Fin 2 → Equiv.Perm (Fin 2) := ![Equiv.swap 0 1, 1]

/-- The pieces `T₁^ε = X₊` (one letter, width `2`) and `T₂^ε = id ⊗_ε id` (width `1 + ε`). -/
def widthPieceS (ε : ℝ) : (i : Fin 2) → Strands (widthσ i)
  | 0 => crossLeaf.withPerm _ fun _ => rfl
  | 1 => (idId ε).withPerm _ fun _ => rfl

/-- The permutation of `K`. -/
def widthKnotσ : Equiv.Perm (Fin 2) := widthσ 0 * widthσ 1

/-- `Q₁^ε · T₂^ε`, in the box of width `2` of `Q₁^ε`. -/
def wideLowerS (ε : ℝ) : Strands (widthσ 1) :=
  stack (wideAssocS ε) (widthPieceS ε 1) (widthσ 1) (fun _ => rfl) fun _ => rfl

/-- `K^ε = T₁^ε · Q₁^ε · T₂^ε`. -/
def widthFamilyS (ε : ℝ) : Strands widthKnotσ :=
  stack (widthPieceS ε 0) (wideLowerS ε) widthKnotσ (fun _ => rfl) fun _ => rfl

/-- `K = K^1 = X₊ · Q₁^1 · (id ⊗ id)`, `Q₁^1` two vertical strands. -/
def widthKnot : Tangle (permSkel widthKnotσ) := (widthFamilyS 1).tangle

/-- An associating family (CDM §8.10) whose pieces differ in width: `T₁^ε = X₊`, one elementary
tangle of width `2` with bottom ends `1/2, 3/2`, over `T₂^ε = id ⊗_ε id`, parenthesized
`(id)(id)`, of width `1 + ε` with top ends `ε/2, 1 + ε/2`; `Q₁^ε` carries the ends `ε/2, 1 + ε/2`
up to `1/2, 3/2` in a box of width `2`, and `K^ε = T₁^ε · Q₁^ε · T₂^ε` is a padded product, the
narrower `T₂^ε` extended by empty space on its right. `K = K^1`.
Catalogue: qt-con-family-of-knots-k-approximating-a-knot-via-associating-tangl. -/
def widthAssociatingFamily : widthKnot.AssociatingFamily where
  n := 2
  word := ![[(.pos, false)], [(.id, false), (.id, false)]]
  parens := ![.nil, .node () .nil .nil]
  skel i := permSkel (widthσ i)
  piece ε i := (widthPieceS ε i).tangle
  assocSkel _ := permSkel 1
  assoc ε := ![(wideAssocS ε).tangle, (lastWideAssocS ε).tangle]
  family ε := (widthFamilyS ε).tangle
  isParenthesized ε hε i := by
    fin_cases i
    · exact .leaf _ _ crossLeaf_isSimple
    · exact .tensor _ _ _ (.leaf _ _ idLeaf_isSimple) (.leaf _ _ idLeaf_isSimple)
        (idId_isParamTensor hε)
  assoc_crossingless ε i := by
    fin_cases i
    exacts [slide_crossingless .., slide_crossingless ..]
  assoc_ends ε i := by
    fin_cases i
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun h => absurd h (by norm_num)⟩
  isFamily ε _ := by
    show (widthFamilyS ε).tangle.IsProductOf [⟨_, (widthPieceS ε 0).tangle⟩,
      ⟨_, (wideAssocS ε).tangle⟩, ⟨_, (widthPieceS ε 1).tangle⟩]
    exact .cons _ _ (wideLowerS ε).tangle _ (.cons _ _ _ _ (.single _) (isPaddedStack_stack ..))
      (isPaddedStack_stack ..)
  isProduct := equivalent_self _

/-- The pieces of an associating family may differ in width: in `widthAssociatingFamily` the
piece `X₊` has width `2` and the piece `id ⊗_ε id` below it width `1 + ε`, and `Q₁^ε` (width `2`)
is stacked on `id ⊗_ε id` in a padded stack. Fails if products stack only factors of one width
(`Tangle.IsStack`), the obstruction that excluded CDM Fig. 8.10.0.1 (`max` of width `2` over
`(id ⊗_ε max) ⊗_ε id*` of width `4` at `ε = 1`).
Catalogue: qt-con-family-of-knots-k-approximating-a-knot-via-associating-tangl. -/
theorem widthAssociatingFamily_width_ne {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    (widthAssociatingFamily.piece ε ⟨0, two_pos⟩).width ≠
      (widthAssociatingFamily.piece ε ⟨1, one_lt_two⟩).width ∧
    (wideAssocS ε).tangle.width ≠ (widthPieceS ε 1).tangle.width ∧
    (wideAssocS ε).tangle.IsPaddedStack (widthPieceS ε 1).tangle (wideLowerS ε).tangle := by
  have hc := clampε_of_mem (Ioo_subset_Ioc_self hε)
  have hne : (2 : ℝ) ≠ 1 + clampε ε := by
    rw [hc]
    intro h
    linarith [hε.2]
  exact ⟨hne, hne, ⟨rfl, rfl, congrArg range (funext fun _ => rfl),
    (isPaddedStack_stack (wideAssocS ε) (widthPieceS ε 1) _ (fun _ => rfl)
      fun _ => rfl).2.2.2⟩⟩

end AssociatingModel

end FramedTangleTests
