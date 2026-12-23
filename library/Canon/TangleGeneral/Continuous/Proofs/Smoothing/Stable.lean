import Canon.Bridge.Proofs.HigherBord.Smoothing.Perturbation
import Canon.TangleGeneral.Continuous.Proofs.Smoothing.Approximation
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Open conditions on families survive approximations of high order

A condition on the points of manifolds which is local along the manifold and open in every
continuous family holds, on a compact set, for the zero sets of all equations close enough to a
given one in some finite order along the fibres: a sequence of equations converging in every
order is a family over the natural numbers with a point at infinity.

## Main results

* `TangleGeneral.Continuous.exists_order_forall_close`: the finite order and the bound.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology

namespace TangleGeneral.Continuous

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] {n : ℕ} {O : Set (E →L[ℝ] E)}
  {Q : (E →L[ℝ] E) → E →L[ℝ] E}

/-- A sequence of maps and its limit, as one map with the parameter at infinity for the limit. -/
def sequenceMap {F : Type} (g : E × V → F) (h : ℕ → E × V → F) (z : E × (V × OnePoint ℕ)) : F :=
  z.2.2.elim (g (z.1, z.2.1)) fun ν ↦ h ν (z.1, z.2.1)

omit [FiniteDimensional ℝ E] in
/-- A sequence converging in every order along the fibres is smooth along the fibres together
with its limit. -/
theorem isSmoothAlongFibres_sequenceMap {g : E × V → E} {h : ℕ → E × V → E} {U : Set (E × V)}
    (hg : IsSmoothAlongFibres g U) (hh : ∀ ν, IsSmoothAlongFibres (h ν) U)
    (hclose : ∀ ν, ∀ q ∈ U, ∀ i ≤ ν,
      ‖fibreIterate i (h ν) q - fibreIterate i g q‖ ≤ 1 / ((ν : ℝ) + 1)) :
    IsSmoothAlongFibres (sequenceMap g h) {z | (z.1, z.2.1) ∈ U} := by
  have hπ : Continuous fun z : E × (V × OnePoint ℕ) ↦ (z.1, z.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  refine ⟨fun z hz ↦ ?_, fun i ↦ fun z hz ↦ ?_⟩
  · obtain ⟨e, v, ν⟩ := z
    cases ν with
    | infty => exact hg.1 (e, v) hz
    | coe ν => exact (hh ν).1 (e, v) hz
  obtain ⟨e, v, ν⟩ := z
  cases ν with
  | coe ν =>
    have hev : ∀ᶠ y : E × (V × OnePoint ℕ) in 𝓝 (e, (v, (ν : OnePoint ℕ))), y.2.2 = ν :=
      continuous_snd.snd.continuousAt.eventually_mem
        (((OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete {ν}))).mem_nhds ⟨ν, rfl, rfl⟩)
      |>.mono fun y hy ↦ by
        obtain ⟨_, rfl, h⟩ := hy
        exact h.symm
    refine (ContinuousWithinAt.comp (g := fibreIterate i (h ν))
      (f := fun y : E × (V × OnePoint ℕ) ↦ (y.1, y.2.1)) (x := (e, (v, (ν : OnePoint ℕ))))
      ((hh ν).2 i (e, v) hz) hπ.continuousWithinAt fun y hy ↦ hy).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds (hev.mono fun y hy ↦ ?_)) rfl
    obtain ⟨e', v', ν'⟩ := y
    obtain rfl : ν' = (ν : OnePoint ℕ) := hy
    rfl
  | infty =>
    let d : OnePoint ℕ → ℝ := fun a ↦ a.elim 0 fun ν ↦ 1 / ((ν : ℝ) + 1)
    have hd : ContinuousAt d .infty := by
      refine OnePoint.continuousAt_infty'.2 ?_
      rw [Filter.coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun y : E × (V × OnePoint ℕ) ↦ fibreIterate i g (y.1, y.2.1))
        (𝓝[{y | (y.1, y.2.1) ∈ U}] (e, (v, (.infty : OnePoint ℕ)))) (𝓝 (fibreIterate i g (e, v))) :=
      ContinuousWithinAt.comp (g := fibreIterate i g)
        (f := fun y : E × (V × OnePoint ℕ) ↦ (y.1, y.2.1)) (x := (e, (v, (.infty : OnePoint ℕ))))
        (hg.2 i (e, v) hz) hπ.continuousWithinAt fun y hy ↦ hy
    have hrare : ∀ᶠ y : E × (V × OnePoint ℕ) in 𝓝 (e, (v, (.infty : OnePoint ℕ))),
        y.2.2 ∉ ((↑) : ℕ → OnePoint ℕ) '' Iio i :=
      continuous_snd.snd.continuousAt.eventually_mem
        (((finite_Iio i).image _).isClosed.compl_mem_nhds fun ⟨_, _, h⟩ ↦ OnePoint.coe_ne_infty _ h)
    have hbd : ∀ᶠ y : E × (V × OnePoint ℕ) in
        𝓝[{y | (y.1, y.2.1) ∈ U}] (e, (v, (.infty : OnePoint ℕ))),
        ‖fibreIterate i (sequenceMap g h) y - fibreIterate i g (y.1, y.2.1)‖ ≤ d y.2.2 := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hrare, self_mem_nhdsWithin]
        with y hy hyU
      obtain ⟨e', v', ν'⟩ := y
      cases ν' with
      | infty =>
        change ‖fibreIterate i g (e', v') - fibreIterate i g (e', v')‖ ≤ 0
        rw [sub_self, norm_zero]
      | coe ν => exact hclose ν (e', v') hyU i (not_lt.1 fun h ↦ hy ⟨ν, h, rfl⟩)
    have hdt : Tendsto (fun y : E × (V × OnePoint ℕ) ↦ d y.2.2)
        (𝓝 (e, (v, (.infty : OnePoint ℕ)))) (𝓝 0) :=
      hd.tendsto.comp ((continuous_snd.snd).tendsto (e, (v, (.infty : OnePoint ℕ))))
    have h0 := squeeze_zero_norm' hbd (hdt.mono_left nhdsWithin_le_nhds)
    have h1 := h0.add hlim
    simp only [sub_add_cancel, zero_add] at h1
    exact h1

/-- **An open condition needs finitely many derivatives.**  Near a compact set, for all maps close
enough in some finite order along the fibres to a given one, the open condition on jets holds and
the condition on points holds at the zeros of the projected equation. -/
theorem exists_order_forall_close (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) {g : E × V → E} {W : Set (E × V)}
    (hg : IsSmoothAlongFibres g W) (Good : Set E → E × V → Prop)
    (hloc : ∀ (M U : Set E) (q : E × V), IsOpen U → q.1 ∈ U → (Good (M ∩ U) q ↔ Good M q))
    (hopen : ∀ (P : Type) [TopologicalSpace P] (φ : P → V), Continuous φ → ∀ S : Set (E × P),
      IsFibrewiseSubmanifold n S → ∀ p ∈ S, Good {e | (e, p.2) ∈ S} (p.1, φ p.2) →
        ∀ᶠ y in 𝓝 p, y ∈ S → Good {e | (e, y.2) ∈ S} (y.1, φ y.2))
    {Ω : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)))} (hΩo : IsOpen Ω)
    (hΩO : ∀ x ∈ Ω, x.2.2.1 ∈ O) (hΩ : ∀ q ∈ W, (q, fibreJet g q) ∈ Ω)
    (hzero : ∀ q ∈ W, eqMap Q (fibreJet g q) = 0 → fibreJet g q ∈ regularJets n O Q ∧
      Good {e | (e, q.2) ∈ W ∧ eqMap Q (fibreJet g (e, q.2)) = 0} q)
    {K K' : Set (E × V)} (hK : IsCompact K) (hKK' : K ⊆ interior K') (hK'W : K' ⊆ W) :
    ∃ m : ℕ, ∃ ε > 0, ∀ h : E × V → E, IsSmoothAlongFibres h W →
      (∀ q ∈ K', ∀ i ≤ m, ‖fibreIterate i h q - fibreIterate i g q‖ ≤ ε) →
      ∀ q ∈ K, (q, fibreJet h q) ∈ Ω ∧ (eqMap Q (fibreJet h q) = 0 →
        Good {e | (e, q.2) ∈ W ∧ eqMap Q (fibreJet h (e, q.2)) = 0} q) := by
  by_contra! hcon
  choose h hh hclose q hqK hbad using fun ν : ℕ ↦
    hcon ν (1 / ((ν : ℝ) + 1)) Nat.one_div_pos_of_nat
  let π : E × (V × OnePoint ℕ) → E × V := fun z ↦ (z.1, z.2.1)
  have hπ : Continuous π := continuous_fst.prodMk continuous_snd.fst
  let U : Set (E × V) := interior K'
  let D : Set (E × (V × OnePoint ℕ)) := π ⁻¹' U
  have hD : IsOpen D := isOpen_interior.preimage hπ
  let H := sequenceMap g h
  have hUW : U ⊆ W := interior_subset.trans hK'W
  have hH : IsSmoothAlongFibres H D := isSmoothAlongFibres_sequenceMap (hg.mono hUW)
    (fun ν ↦ (hh ν).mono hUW) fun ν y hy i hi ↦ hclose ν y (interior_subset hy) i hi
  let good : OnePoint ℕ × (E × V) → Prop := fun x ↦
    let z : E × (V × OnePoint ℕ) := (x.2.1, (x.2.2, x.1))
    (x.2, fibreJet H z) ∈ Ω ∧ (eqMap Q (fibreJet H z) = 0 →
      Good {e | (e, x.2.2) ∈ W ∧ eqMap Q (fibreJet H (e, (x.2.2, x.1))) = 0} x.2)
  have key : ∀ y ∈ K, ∀ᶠ x in 𝓝 ((OnePoint.infty : OnePoint ℕ), y), good x := by
    intro y hy
    have hι : Continuous fun x : OnePoint ℕ × (E × V) ↦
        ((x.2.1, (x.2.2, x.1)) : E × (V × OnePoint ℕ)) :=
      continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)
    suffices hev : ∀ᶠ z in 𝓝 ((y.1, (y.2, (.infty : OnePoint ℕ))) : E × (V × OnePoint ℕ)),
        (π z, fibreJet H z) ∈ Ω ∧
        (eqMap Q (fibreJet H z) = 0 →
          Good {e | (e, z.2.1) ∈ W ∧ eqMap Q (fibreJet H (e, z.2)) = 0} (π z)) from
      (hι.tendsto (OnePoint.infty, y)).eventually hev
    have hyD : ((y.1, (y.2, (.infty : OnePoint ℕ))) : E × (V × OnePoint ℕ)) ∈ D := hKK' hy
    have hjet := (continuousOn_fibreJet hD hH).continuousAt (hD.mem_nhds hyD)
    refine ((hπ.continuousAt.prodMk hjet).eventually_mem
      (hΩo.mem_nhds (hΩ y (hUW (hKK' hy))))).and ?_
    by_cases h0 : eqMap Q (fibreJet g y) = 0
    swap
    · have hO' : IsOpen {J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) | J.2.1 ∈ O} :=
        hO.preimage continuous_snd.fst
      have hc := ((continuousOn_eqMap hQ).continuousAt
        (hO'.mem_nhds (hΩO _ (hΩ y (hUW (hKK' hy)))))).comp_of_eq (f := fibreJet H) hjet rfl
      exact (hc.eventually_ne h0).mono fun z hz h ↦ absurd h hz
    obtain ⟨hreg, hgood⟩ := hzero y (hUW (hKK' hy)) h0
    let D' : Set (E × (V × OnePoint ℕ)) := D ∩ fibreJet H ⁻¹' regularJets n O Q
    have hD' : IsOpen D' := (continuousOn_fibreJet hD hH).isOpen_inter_preimage hD
      (isOpen_regularJets hO hQ hidem)
    let S : Set (E × (V × OnePoint ℕ)) := {z ∈ D' | eqMap Q (fibreJet H z) = 0}
    obtain ⟨hS, -⟩ := isFibrewiseSubmanifold_eqMap hO hQ hidem hD'
      (hH.mono inter_subset_left) fun z hz ↦ hz.2
    have hslice : ∀ z ∈ D', Good {e | (e, z.2) ∈ S} (π z) ↔
        Good {e | (e, z.2.1) ∈ W ∧ eqMap Q (fibreJet H (e, z.2)) = 0} (π z) := by
      intro z hz
      have hU' : IsOpen {e | (e, z.2) ∈ D'} := hD'.preimage (Continuous.prodMk_left z.2)
      rw [← hloc {e | (e, z.2.1) ∈ W ∧ eqMap Q (fibreJet H (e, z.2)) = 0} _ (π z) hU' hz]
      rw [show {e | (e, z.2) ∈ S} =
        {e | (e, z.2.1) ∈ W ∧ eqMap Q (fibreJet H (e, z.2)) = 0} ∩ {e | (e, z.2) ∈ D'} from
        Set.ext fun e ↦ ⟨fun h ↦ ⟨⟨hUW h.1.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
    have hyD' : ((y.1, (y.2, (.infty : OnePoint ℕ))) : E × (V × OnePoint ℕ)) ∈ D' := ⟨hyD, hreg⟩
    filter_upwards [hD'.mem_nhds hyD', hopen _ _ continuous_fst S hS
      (y.1, (y.2, (.infty : OnePoint ℕ))) ⟨hyD', h0⟩ ((hslice _ hyD').2 hgood)] with z hzD hz hz0
    exact (hslice z hzD).1 (hz ⟨hzD, hz0⟩)
  have hev : ∀ᶠ a in 𝓝 (OnePoint.infty : OnePoint ℕ), ∀ y ∈ K, good (a, y) :=
    hK.eventually_forall_of_forall_eventually key
  have htend : Tendsto ((↑) : ℕ → OnePoint ℕ) atTop (𝓝 (OnePoint.infty : OnePoint ℕ)) := by
    rw [← Nat.cofinite_eq_atTop, ← cocompact_eq_cofinite, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  obtain ⟨ν, hν⟩ := (htend.eventually hev).exists
  obtain ⟨hΩν, hGν⟩ := hν (q ν) (hqK ν)
  obtain ⟨h0, hnot⟩ := hbad ν hΩν
  exact hnot (hGν h0)

end TangleGeneral.Continuous
