import Canon.TangleGeneral.Continuous.Proofs.Smoothing.Approximation
import Canon.Bridge.Proofs.HigherBord.Smoothing.Perturbation

/-!
# Zeros of equations with regular jets

The zeros of a projected equation form a family where its jets are regular, and this holds for the
defect map of a family at the family. Straight segments between two equations stay smooth along
the fibres and as close to their start as their end is, and equations equal near a point of a
fibre have the same jets there. A condition which holds near the parameter zero holds at a
smooth positive value of the parameter.

## Main results

* `TangleGeneral.Continuous.isFibrewiseSubmanifold_regularZeros`: the zeros form a family.
* `TangleGeneral.Continuous.isSmoothFamilyOn_regularZeros`: a smooth one for smooth equations.
* `TangleGeneral.Continuous.exists_contDiff_pos`: the smooth positive value.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology Manifold

namespace TangleGeneral.Continuous

/-- An open set holding a set which is closed in `B` holds the points in `B` of the closure of a
smaller open neighbourhood. -/
theorem exists_isOpen_closure_inter_subset {X : Type} [TopologicalSpace X]
    [CompletelyNormalSpace X] {S B W : Set X} (hW : IsOpen W) (hSW : S ⊆ W)
    (hcl : ∀ q ∈ closure S, q ∈ B → q ∈ S) :
    ∃ N, IsOpen N ∧ S ⊆ N ∧ ∀ q ∈ closure N, q ∈ B → q ∈ W := by
  have h1 : Disjoint (closure S) (B \ W) := disjoint_left.2 fun q hq hq' ↦
    hq'.2 (hSW (hcl q hq hq'.1))
  have h2 : Disjoint S (closure (B \ W)) := disjoint_left.2 fun q hq hq' ↦
    (closure_minimal (fun x hx ↦ hx.2) hW.isClosed_compl hq') (hSW hq)
  obtain ⟨N, M, hN, hM, hSN, hBM, hNM⟩ :=
    separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal h1 h2)
  refine ⟨N, hN, hSN, fun q hq hqB ↦ by_contra fun h ↦ ?_⟩
  exact (closure_minimal (fun x hx ↦ disjoint_left.1 hNM hx) hM.isClosed_compl hq)
    (hBM ⟨hqB, h⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Maps with the same slices near a point have the same jets there. -/
theorem fibreJet_eq_of_slice_eventuallyEq {F P P' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × P → F} {g : E × P' → F} {e : E} {p : P} {p' : P'}
    (h : (fun x ↦ f (x, p)) =ᶠ[𝓝 e] fun x ↦ g (x, p')) :
    fibreJet f (e, p) = fibreJet g (e, p') := by
  have h1 : (fun x ↦ fibreDeriv f (x, p)) =ᶠ[𝓝 e] fun x ↦ fibreDeriv g (x, p') :=
    h.eventuallyEq_nhds.mono fun x hx ↦ hx.fderiv_eq
  exact Prod.ext h.eq_of_nhds (Prod.ext h.fderiv_eq h1.fderiv_eq)

variable [FiniteDimensional ℝ E] {P : Type} [TopologicalSpace P] {O : Set (E →L[ℝ] E)}
  {Q : (E →L[ℝ] E) → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
/-- The segment between two maps smooth along fibres is smooth along fibres. -/
theorem isSmoothAlongFibres_segment {a b : E × P → E} {D : Set (E × P)} (hD : IsOpen D)
    (ha : IsSmoothAlongFibres a D) (hb : IsSmoothAlongFibres b D) {c : P → ℝ}
    (hc : Continuous c) : IsSmoothAlongFibres (fun z ↦ a z + c z.2 • (b z - a z)) D :=
  ha.add (isSmoothAlongFibres_smul hD
    (IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × ℝ ↦ x.2) contDiff_snd hc D)
    ((hb.add (ha.comp_left (-ContinuousLinearMap.id ℝ E))).congr hD
      fun z _ ↦ by simp [sub_eq_add_neg]))

omit [FiniteDimensional ℝ E] in
/-- Along a segment the derivatives along the fibres stay as near to those of its start as those
of its end are. -/
theorem norm_fibreIterate_segment_sub_le {a b : E × P → E} {D : Set (E × P)} (hD : IsOpen D)
    (ha : IsSmoothAlongFibres a D) (hb : IsSmoothAlongFibres b D) {c : P → ℝ}
    (hc : Continuous c) {q : E × P} (hq : q ∈ D) (h₀ : 0 ≤ c q.2) (h₁ : c q.2 ≤ 1) (i : ℕ)
    {ε : ℝ} (h : ‖fibreIterate i b q - fibreIterate i a q‖ ≤ ε) :
    ‖fibreIterate i (fun z ↦ a z + c z.2 • (b z - a z)) q - fibreIterate i a q‖ ≤ ε := by
  have hsub : IsSmoothAlongFibres (fun x ↦ b x - a x) D :=
    (hb.add (ha.comp_left (-ContinuousLinearMap.id ℝ E))).congr hD
      fun x _ ↦ by simp [sub_eq_add_neg]
  rw [← fibreIterate_sub (isSmoothAlongFibres_segment hD ha hb hc) ha hq,
    fibreIterate_congr hD (g := fun x ↦ c x.2 • (b x - a x))
      (fun x _ ↦ add_sub_cancel_left _ _) hq,
    fibreIterate_param_smul (c := c) (f := fun x ↦ b x - a x) hsub hq,
    fibreIterate_sub hb ha hq, norm_smul, Real.norm_of_nonneg h₀]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h

omit [FiniteDimensional ℝ E] [TopologicalSpace P] in
/-- A map which vanishes at a point with an idempotent derivative along the fibre has a regular
jet there, whose projection onto the zeros has the kernel of the derivative as range. -/
theorem regularJets_of_defect (hfix : ∀ A, IsIdempotentElem A → A ∈ O ∧ Q A = A)
    {g : E × P → E} {q : E × P} (hq : g q = 0) (hPi : IsIdempotentElem (fibreDeriv g q))
    (hn : Module.finrank ℝ (LinearMap.ker (fibreDeriv g q).toLinearMap) = n) :
    eqMap Q (fibreJet g q) = 0 ∧ fibreJet g q ∈ regularJets n O Q ∧
      IsIdempotentElem (eqProj Q (fibreJet g q)) ∧
      LinearMap.range (eqProj Q (fibreJet g q)).toLinearMap =
        LinearMap.ker (fibreDeriv g q).toLinearMap := by
  obtain ⟨hPO, hQP⟩ := hfix _ hPi
  have hmap : eqMap Q (fibreJet g q) = 0 := by
    change Q (fibreDeriv g q) (g q) = 0
    rw [hq, map_zero]
  have hframe : eqFrame Q (fibreJet g q) = 1 := by
    change (Q (fibreDeriv g q)).comp (fibreDeriv g q) +
      ((fderiv ℝ Q (fibreDeriv g q)).comp (fibreDeriv (fibreDeriv g) q)).flip (g q) +
        (1 - Q (fibreDeriv g q)) = 1
    rw [hq, map_zero, hQP, add_zero]
    exact (congrArg (· + (1 - fibreDeriv g q)) hPi.eq).trans (add_sub_cancel _ _)
  have hproj : eqProj Q (fibreJet g q) = 1 - fibreDeriv g q := by
    change Ring.inverse (eqFrame Q (fibreJet g q)) * (1 - Q (fibreDeriv g q)) = _
    rw [hframe, hQP, Ring.inverse_one, one_mul]
  refine ⟨hmap, ⟨hPO, hframe ▸ isUnit_one, ?_⟩, hproj ▸ hPi.one_sub, ?_⟩
  · change Module.finrank ℝ (LinearMap.ker (Q (fibreDeriv g q)).toLinearMap) = n
    rw [hQP, hn]
  · rw [hproj]
    refine le_antisymm ?_ fun x hx ↦ ⟨x, ?_⟩
    · rintro _ ⟨x, rfl⟩
      change fibreDeriv g q (x - fibreDeriv g q x) = 0
      rw [map_sub, show fibreDeriv g q (fibreDeriv g q x) = fibreDeriv g q x from
        DFunLike.congr_fun hPi.eq x, sub_self]
    · change x - fibreDeriv g q x = x
      rw [show fibreDeriv g q x = 0 from hx, sub_zero]

/-- **Zeros with regular jets form a family**, closed where the equation is defined, whose tangent
spaces are the ranges of the continuous projections. -/
theorem isFibrewiseSubmanifold_regularZeros (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) {h : E × P → E} {D : Set (E × P)} (hD : IsOpen D)
    (hh : IsSmoothAlongFibres h D) (hjetO : ∀ z ∈ D, (fibreJet h z).2.1 ∈ O)
    (hreg : ∀ z ∈ D, eqMap Q (fibreJet h z) = 0 → fibreJet h z ∈ regularJets n O Q) :
    IsFibrewiseSubmanifold n {z | z ∈ D ∧ eqMap Q (fibreJet h z) = 0} ∧
      ContinuousOn (fun z ↦ eqProj Q (fibreJet h z))
        {z | z ∈ D ∧ eqMap Q (fibreJet h z) = 0} ∧
      (∀ z ∈ {z | z ∈ D ∧ eqMap Q (fibreJet h z) = 0},
        IsIdempotentElem (eqProj Q (fibreJet h z)) ∧
          LinearMap.range (eqProj Q (fibreJet h z)).toLinearMap = Submodule.span ℝ (tangentConeAt ℝ
            {e | (e, z.2) ∈ {z | z ∈ D ∧ eqMap Q (fibreJet h z) = 0}} z.1)) ∧
      ∀ z ∈ closure {z | z ∈ D ∧ eqMap Q (fibreJet h z) = 0}, z ∈ D →
        z ∈ {z | z ∈ D ∧ eqMap Q (fibreJet h z) = 0} := by
  let D' : Set (E × P) := D ∩ fibreJet h ⁻¹' regularJets n O Q
  have hD' : IsOpen D' := (continuousOn_fibreJet hD hh).isOpen_inter_preimage hD
    (isOpen_regularJets hO hQ hidem)
  have hZ : {z | z ∈ D ∧ eqMap Q (fibreJet h z) = 0} =
      {z ∈ D' | eqMap Q (fibreJet h z) = 0} :=
    Set.ext fun z ↦ ⟨fun hz ↦ ⟨⟨hz.1, hreg z hz.1 hz.2⟩, hz.2⟩, fun hz ↦ ⟨hz.1.1, hz.2⟩⟩
  obtain ⟨hfib, hproj⟩ := isFibrewiseSubmanifold_eqMap hO hQ hidem hD'
    (hh.mono inter_subset_left) fun z hz ↦ hz.2
  rw [← hZ] at hfib hproj
  refine ⟨hfib, ?_, fun z hz ↦ hproj z ⟨hz.1, hreg z hz.1 hz.2⟩ hz.2, fun z hz hzD ↦ ⟨hzD, ?_⟩⟩
  · exact (contDiffOn_eqProj hO hQ).continuousOn.comp
      ((continuousOn_fibreJet hD hh).mono fun z hz ↦ hz.1)
      fun z hz ↦ ⟨(hreg z hz.1 hz.2).1, (hreg z hz.1 hz.2).2.1⟩
  · have hc : ContinuousAt (fun x ↦ eqMap Q (fibreJet h x)) z :=
      ((continuousOn_eqMap hQ).comp (continuousOn_fibreJet hD hh) hjetO).continuousAt
        (hD.mem_nhds hzD)
    have h0 := hc.continuousWithinAt.mem_closure hz (t := {0})
      fun x hx ↦ show _ ∈ ({0} : Set E) from hx.2
    rwa [closure_singleton] at h0

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The zeros with regular jets of a smooth equation form a smooth family. -/
theorem isSmoothFamilyOn_regularZeros (hO : IsOpen O)
    (hQ : ContDiffOn ℝ ∞ Q O) (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) {g : E × V → E}
    {W : Set (E × V)} (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (hreg : ∀ q ∈ W, eqMap Q (fibreJet g q) = 0 → fibreJet g q ∈ regularJets n O Q) :
    IsSmoothFamilyOn n {q | q ∈ W ∧ eqMap Q (fibreJet g q) = 0} univ := by
  have hgs : IsSmoothAlongFibres g W := isSmoothAlongFibres_of_contDiffOn hW hg
  let M : Set (E × V) := W ∩ fibreJet g ⁻¹' regularJets n O Q
  have hM : IsOpen M := (continuousOn_fibreJet hW hgs).isOpen_inter_preimage hW
    (isOpen_regularJets hO hQ hidem)
  rw [show {q | q ∈ W ∧ eqMap Q (fibreJet g q) = 0} = {q ∈ M | eqMap Q (fibreJet g q) = 0} from
    Set.ext fun q ↦ ⟨fun hq ↦ ⟨⟨hq.1, hreg q hq.1 hq.2⟩, hq.2⟩, fun hq ↦ ⟨hq.1.1, hq.2⟩⟩]
  have hgM : IsSmoothAlongFibres g M := hgs.mono inter_subset_left
  exact isSmoothFamilyOn_zeroSet (Qf := fun x ↦ Q (fibreDeriv g x)) hM
    (((hQ.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun J hJ ↦ hJ).clm_apply
      contDiff_fst.contDiffOn).comp ((contDiffOn_fibreJet hW hg).mono inter_subset_left)
        fun q hq ↦ hq.2.1)
    (hQ.continuousOn.comp (hgM.fibreDeriv hM).continuousOn fun x hx ↦ hx.2.1)
    (fun x hx ↦ hidem _ hx.2.1)
    (fun x hx ↦ DFunLike.congr_fun (hidem _ hx.2.1).eq (g x))
    (fun x hx h0 ↦ eqMap_zero_spec hO hQ hidem hM hgM (fun q hq ↦ hq.2) hx h0)

omit [FiniteDimensional ℝ E] in
/-- **A smooth positive value of the parameter.** A condition which holds near the value zero of a
parameter, near every point, holds at a smooth positive value. -/
theorem exists_contDiff_pos [FiniteDimensional ℝ V] {p : V → ℝ → Prop}
    (h : ∀ v, ∀ᶠ x in 𝓝 ((v, 0) : V × ℝ), p x.1 x.2) :
    ∃ τ : V → ℝ, ContDiff ℝ ∞ τ ∧ ∀ v, 0 < τ v ∧ p v (τ v) := by
  obtain ⟨τ, hτ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, V) (n := (⊤ : ℕ∞))
    (t := fun v ↦ {r : ℝ | 0 < r ∧ ∀ s ∈ Icc (0 : ℝ) r, p v s})
    (fun v ↦ OrdConnected.convex ⟨fun a ha b hb c hc ↦ ⟨ha.1.trans_le hc.1,
      fun s hs ↦ hb.2 s ⟨hs.1, hs.2.trans hc.2⟩⟩⟩) fun v ↦ by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (h v)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hB
    refine ⟨r / 2, mem_of_superset hA fun v' hv' ↦ ⟨half_pos hr, fun s hs ↦ ?_⟩⟩
    exact hAB (a := (v', s)) ⟨hv', hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (half_lt_self hr))⟩
  exact ⟨τ, τ.contMDiff.contDiff, fun v ↦ ⟨(hτ v).1, (hτ v).2 _ (right_mem_Icc.2 (hτ v).1.le)⟩⟩

end TangleGeneral.Continuous
