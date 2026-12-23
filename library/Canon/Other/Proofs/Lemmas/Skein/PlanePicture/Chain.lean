import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Round

/-!
# Closed curves of a picture made of pieces

Finitely many pieces, each parametrised on the interval from `-4` to `4` and continued by the next
one, make a smooth closed curve. A system of closed curves of the picture carries a framed link,
framed by the normal of the picture.

## Main results

* `Canon.Skein.PlanePicture.IsChain.isCurveSystem`: a chain closes up to a loop;
* `Canon.Skein.PlanePicture.exists_link_of_curves`: the framed link on a system of loops.
-/

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.PlanePicture

open FrameParity

variable {n : ℕ}

/-- The curve that runs through the pieces in turn, eight units of time each. -/
def chain (p : ZMod n → ℝ → ℂ) (t : ℝ) : ℂ :=
  p (⌊t / 8 + 1 / 2⌋ : ℤ) (t - 8 * ⌊t / 8 + 1 / 2⌋)

/-- The closed curve of period one through the pieces. -/
def chainLoop (p : ZMod n → ℝ → ℂ) (t : ℝ) : ℂ := chain p (8 * n * t)

/-- Pieces that continue each other, meet nowhere else and never stop. -/
structure IsChain (p : ZMod n → ℝ → ℂ) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (p k)
  join : ∀ k s, |s| < 1 → p k (4 + s) = p (k + 1) (-4 + s)
  inj : ∀ k l a b, a ∈ Ico (-4 : ℝ) 4 → b ∈ Ico (-4 : ℝ) 4 → p k a = p l b → k = l ∧ a = b
  deriv_ne : ∀ k, ∀ u ∈ Ico (-4 : ℝ) 4, deriv (p k) u ≠ 0

lemma local_param_mem (t : ℝ) : t - 8 * ⌊t / 8 + 1 / 2⌋ ∈ Ico (-4 : ℝ) 4 := by
  have h1 := Int.floor_le (t / 8 + 1 / 2)
  have h2 := Int.lt_floor_add_one (t / 8 + 1 / 2)
  constructor <;> linarith

lemma chain_eventuallyEq {p : ZMod n → ℝ → ℂ} (hp : IsChain p) {k : ℤ} {t : ℝ}
    (ht : |t - 8 * k| < 5) : chain p =ᶠ[𝓝 t] fun x => p (k : ZMod n) (x - 8 * k) := by
  have hopen : IsOpen {x : ℝ | |x - 8 * k| < 5} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds ht] with x hx
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  rw [chain]
  rcases lt_or_ge (x - 8 * k) (-4) with h | h
  · have e : ⌊x / 8 + 1 / 2⌋ = k - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hj := hp.join ((k : ℤ) - 1 : ZMod n) (x - 8 * k + 4)
        (by rw [abs_lt]; constructor <;> linarith)
    rw [sub_add_cancel] at hj
    rw [e]
    push_cast
    rw [show x - 8 * ((k : ℝ) - 1) = 4 + (x - 8 * k + 4) by ring, hj]
    ring_nf
  · rcases lt_or_ge (x - 8 * k) 4 with h' | h'
    · have e : ⌊x / 8 + 1 / 2⌋ = k := by rw [Int.floor_eq_iff]; constructor <;> linarith
      rw [e]
    · have e : ⌊x / 8 + 1 / 2⌋ = k + 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hj := hp.join (k : ZMod n) (x - 8 * k - 4) (by rw [abs_lt]; constructor <;> linarith)
      rw [show 4 + (x - 8 * (k : ℝ) - 4) = x - 8 * k by ring] at hj
      rw [e, hj]
      push_cast
      ring_nf

lemma contDiff_chain {p : ZMod n → ℝ → ℂ} (hp : IsChain p) : ContDiff ℝ ∞ (chain p) :=
  contDiff_iff_contDiffAt.2 fun t => by
    have h := local_param_mem t
    refine (((hp.contDiff _).comp
        (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (chain_eventuallyEq hp (k := ⌊t / 8 + 1 / 2⌋) ?_)
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2]

lemma deriv_chain_ne {p : ZMod n → ℝ → ℂ} (hp : IsChain p) (t : ℝ) : deriv (chain p) t ≠ 0 := by
  have h := local_param_mem t
  rw [(chain_eventuallyEq hp (k := ⌊t / 8 + 1 / 2⌋)
    (abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩)).deriv_eq, deriv_comp_sub_const]
  exact hp.deriv_ne _ _ h

lemma periodic_chainLoop (p : ZMod n → ℝ → ℂ) : Periodic (chainLoop p) 1 := fun t => by
  have e : ⌊8 * (n : ℝ) * (t + 1) / 8 + 1 / 2⌋ = ⌊8 * (n : ℝ) * t / 8 + 1 / 2⌋ + (n : ℤ) := by
    rw [← Int.floor_add_intCast]; congr 1; push_cast; ring
  simp only [chainLoop, chain, e, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  congr 1
  ring

/-- The points of the closed curve through the pieces. -/
lemma range_chainLoop [NeZero n] (p : ZMod n → ℝ → ℂ) :
    range (chainLoop p) = ⋃ k, p k '' Ico (-4) 4 := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨_, mem_image_of_mem _ (local_param_mem _)⟩
  · refine iUnion_subset fun k => ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(8 * (k.val : ℝ) + a) / (8 * n), ?_⟩
    have e : ⌊(8 * (k.val : ℝ) + a) / 8 + 1 / 2⌋ = (k.val : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [chainLoop, mul_div_cancel₀ _ (by positivity), chain, e]
    simp

/-- Chains close up to disjoint loops. -/
theorem IsChain.isCurveSystem {ι : Type*} {m : ι → ℕ} [∀ i, NeZero (m i)]
    {p : ∀ i, ZMod (m i) → ℝ → ℂ} (hp : ∀ i, IsChain (p i))
    (hdisj : ∀ i j k l a b, a ∈ Ico (-4 : ℝ) 4 → b ∈ Ico (-4 : ℝ) 4 →
      p i k a = p j l b → i = j) :
    IsCurveSystem (fun _ : ι => (1 : ℝ)) fun i => chainLoop (p i) where
  contDiff i := (contDiff_chain (hp i)).comp (contDiff_const.mul contDiff_id)
  periodic i := periodic_chainLoop _
  deriv_ne i t := by
    have hn : (8 * (m i : ℝ)) ≠ 0 := by simp [NeZero.ne]
    have h := (((contDiff_chain (hp i)).differentiable (by simp) (8 * m i * t)).hasDerivAt.scomp t
      ((hasDerivAt_id t).const_mul (8 * (m i : ℝ)))).deriv
    rw [show chainLoop (p i) = fun x => chain (p i) (8 * m i * x) from rfl]
    simp only [comp_def] at h
    rw [h, mul_one]
    exact smul_ne_zero hn (deriv_chain_ne (hp i) _)
  inj i j s t h := by
    obtain rfl := hdisj i j _ _ _ _ (local_param_mem _) (local_param_mem _) h
    refine ⟨rfl, ?_⟩
    obtain ⟨hk, ha⟩ := (hp i).inj _ _ _ _ (local_param_mem _) (local_param_mem _) h
    obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hk
    refine ⟨l, ?_⟩
    have hl' := congrArg (fun z : ℤ => (z : ℝ)) hl
    push_cast at hl'
    have : (8 * (m i : ℝ)) * (t - (s + l)) = 0 := by linear_combination -ha + 8 * hl'
    have := (mul_eq_zero.1 this).resolve_left (by simp [NeZero.ne])
    rw [mul_one]
    linarith
  proper i C _ := ⟨Icc 0 1, isCompact_Icc, fun s _ => ⟨-⌊s⌋, by
    push_cast; constructor <;> linarith [Int.floor_le s, Int.lt_floor_add_one s]⟩⟩

/-- The point of space over a point of the picture, as a linear map. -/
def spacePointCLM : ℂ →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := spacePoint
      map_add' := fun v w => by ext k; fin_cases k <;> simp [spacePoint]
      map_smul' := fun r v => by ext k; fin_cases k <;> simp [spacePoint] }

lemma hasDerivAt_spacePoint {c : ℝ → ℂ} {v : ℂ} {t : ℝ} (h : HasDerivAt c v t) :
    HasDerivAt (fun u => spacePoint (c u)) (spacePoint v) t :=
  spacePointCLM.hasFDerivAt.comp_hasDerivAt t h

lemma contDiff_spacePoint : ContDiff ℝ ∞ spacePoint :=
  spacePointCLM.contDiff

/-- Loops of the picture carry a framed link, framed by the normal of the picture. -/
theorem exists_link_of_curves {m : ℕ} {c : Fin m → ℝ → ℂ}
    (hc : IsCurveSystem (fun _ => (1 : ℝ)) c) :
    ∃ L : FramedLink (𝓡 3) E3, L.numComponents = m ∧
      L.support = framedPoint '' ⋃ i, range (c i) := by
  refine ⟨⟨m, fun i t => framedPoint (c i t), fun i => ?_, fun i t => ?_, fun i j s t h => ?_,
    fun i t => ?_⟩, rfl, ?_⟩
  · exact ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp
      ((contDiff_spacePoint.comp (hc.contDiff i)).prodMk contDiff_const).contMDiff :)
  · exact congrArg framedPoint (hc.periodic i t)
  · obtain ⟨rfl, k, hk⟩ := hc.inj i j s t (by simpa using congrArg shadow h)
    exact ⟨rfl, k, by simpa using hk⟩
  · have e : (curveVelocity (𝓡 3) (fun u => (framedPoint (c i u)).proj) t : E3) =
        spacePoint (deriv (c i) t) :=
      (curveVelocity_eq_deriv _ t).trans
        (hasDerivAt_spacePoint ((hc.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
    refine e ▸ LinearIndependent.pair_iff.2 fun a b hab => ?_
    replace hab : a • spacePoint (deriv (c i) t) + b • normal = (0 : E3) := hab
    have h0 := congrArg (fun p : E3 => p 0) hab
    have h1 := congrArg (fun p : E3 => p 1) hab
    have h2 := congrArg (fun p : E3 => p 2) hab
    simp [spacePoint, normal] at h0 h1 h2
    refine ⟨?_, h1⟩
    by_contra ha
    exact hc.deriv_ne i t (Complex.ext (h0.resolve_left ha) (h2.resolve_left ha))
  · simp only [FramedLink.support, image_iUnion, ← range_comp]
    rfl

end Canon.Skein.PlanePicture

end
