import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Grid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Deforming the simplices of a family so that the edges go to the base point

A map on the closed simplices of a family with values in a simply connected space is deformed,
compatibly with faces, until it is constant on the edges.

## Main results

* `Canon.PiTwo.exists_deformation`: the deformation, for the simplices of dimension at most three.
-/

open Set unitInterval

namespace Canon.PiTwo

variable {V : Type*}

/-- The weights of a closed simplex form a closed set. -/
theorem isClosed_cell (s : Finset V) : IsClosed (cell s) := by
  have h₁ : IsClosed {w : V → ℝ | ∀ v, 0 ≤ w v} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)
  have h₂ : IsClosed {w : V → ℝ | ∀ v ∉ s, w v = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply v) continuous_const
  exact h₁.inter (h₂.inter (isClosed_eq (continuous_finsetSum _ fun v _ ↦ continuous_apply v)
    continuous_const))

/-- The points of a closed simplex with some weight zero. -/
def cellBoundary (s : Finset V) : Set (V → ℝ) :=
  {w ∈ cell s | ∃ v ∈ s, w v = 0}

/-- A point of the boundary lies on a facet. -/
theorem cellBoundary_subset [DecidableEq V] (s : Finset V) :
    cellBoundary s ⊆ ⋃ v : s, cell (s.erase v) := by
  rintro w ⟨⟨h₁, h₂, h₃⟩, v, hv, hwv⟩
  refine mem_iUnion.2 ⟨⟨v, hv⟩, h₁, fun u hu ↦ ?_, (Finset.sum_erase _ hwv).trans h₃⟩
  by_cases huv : u = v
  · exact huv ▸ hwv
  · exact h₂ u fun h ↦ hu (Finset.mem_erase.2 ⟨huv, h⟩)

/-- A closed simplex on a non-empty set of vertices is needed for a point. -/
theorem nonempty_of_mem_cell {s : Finset V} {w : V → ℝ} (hw : w ∈ cell s) : s.Nonempty := by
  refine Finset.nonempty_iff_ne_empty.2 fun h ↦ ?_
  have := hw.2.2
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

variable {X : Type*} [TopologicalSpace X]

/-- A deformation of the boundary of a simplex extends to the simplex. -/
theorem exists_extension [DecidableEq V] {s : Finset V} (hs : s.Nonempty) {f : (V → ℝ) → X}
    {b : (V → ℝ) × I → X} (hf : ContinuousOn f (cell s))
    (hb : ContinuousOn b (cellBoundary s ×ˢ univ)) (hfb : ∀ w ∈ cellBoundary s, b (w, 0) = f w) :
    ∃ G : (V → ℝ) × I → X, ContinuousOn G (cell s ×ˢ univ) ∧
      (∀ w ∈ cell s, G (w, 0) = f w) ∧ ∀ w ∈ cellBoundary s, ∀ t, G (w, t) = b (w, t) := by
  let N : ℝ := (s.card : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 hs.card_pos
  let m : (V → ℝ) × I → ℝ := fun p ↦ N * s.inf' hs p.1
  have hm : Continuous m := continuous_const.mul (Continuous.finset_inf'_apply hs fun v _ ↦
    (continuous_apply v).comp continuous_fst)
  let d : (V → ℝ) × I → ℝ := fun p ↦ max (2 - (p.2 : ℝ)) (2 - 2 * m p)
  have hd1 : ∀ p, 1 ≤ d p := fun p ↦ le_max_of_le_left (by linarith [p.2.2.2])
  have hd : Continuous d := by fun_prop
  let q : (V → ℝ) × I → V → ℝ := fun p v ↦
    if v ∈ s then (1 - 2 / d p) / N + 2 / d p * p.1 v else 0
  have hlam : Continuous fun p ↦ 2 / d p :=
    continuous_const.div hd fun p ↦ (zero_lt_one.trans_le (hd1 p)).ne'
  have hq : Continuous q := continuous_pi fun v ↦ by
    by_cases hv : v ∈ s
    · simp only [q, if_pos hv]
      exact ((continuous_const.sub hlam).div_const N).add
        (hlam.mul ((continuous_apply v).comp continuous_fst))
    · simp only [q, if_neg hv]
      exact continuous_const
  let r : (V → ℝ) × I → I := fun p ↦
    projIcc 0 1 zero_le_one (2 + 2 / d p * ((p.2 : ℝ) - 2))
  have hr : Continuous r := continuous_projIcc.comp (by fun_prop)
  have hm₁ : ∀ p : (V → ℝ) × I, p.1 ∈ cell s → m p ≤ 1 := fun p hp ↦ by
    have h := Finset.card_nsmul_le_sum s p.1 (s.inf' hs p.1) fun v hv ↦ Finset.inf'_le _ hv
    rw [hp.2.2, nsmul_eq_mul] at h
    exact h
  have hmq : ∀ p : (V → ℝ) × I, p.1 ∈ cell s → q p ∈ cell s := fun p hp ↦ by
    refine ⟨fun v ↦ ?_, fun v hv ↦ if_neg hv, ?_⟩
    · by_cases hv : v ∈ s
      · simp only [q, if_pos hv]
        have h₁ : m p ≤ N * p.1 v := mul_le_mul_of_nonneg_left (Finset.inf'_le _ hv) hN.le
        have h₂ : 2 / d p * (1 - m p) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (zero_lt_one.trans_le (hd1 p))]
          linarith [le_max_right (2 - (p.2 : ℝ)) (2 - 2 * m p)]
        have h₃ : 0 ≤ 2 / d p := div_nonneg zero_le_two (zero_le_one.trans (hd1 p))
        rw [show (1 - 2 / d p) / N + 2 / d p * p.1 v = (1 - 2 / d p + 2 / d p * (N * p.1 v)) / N by
          field_simp]
        exact div_nonneg (by nlinarith) hN.le
      · simp [q, hv]
    · have : ∀ v ∈ s, q p v = (1 - 2 / d p) / N + 2 / d p * p.1 v := fun v hv ↦ if_pos hv
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
        hp.2.2, nsmul_eq_mul]
      show N * ((1 - 2 / d p) / N) + 2 / d p * 1 = 1
      field_simp
      ring
  have hside : ∀ p : (V → ℝ) × I, p.1 ∈ cell s → 2 * m p ≤ p.2 → q p ∈ cellBoundary s := by
    intro p hp hpm
    refine ⟨hmq p hp, ?_⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hs p.1
    have hne : d p = 2 * (1 - m p) := by
      simp only [d]
      rw [max_eq_right (by linarith)]
      ring
    have h1m : 1 - m p ≠ 0 := by linarith [p.2.2.2]
    refine ⟨v, hv, ?_⟩
    simp only [q, if_pos hv, hne]
    rw [← hmin]
    simp only [m] at h1m ⊢
    field_simp
    ring
  have hlow : ∀ p : (V → ℝ) × I, (p.2 : ℝ) ≤ 2 * m p → r p = 0 := fun p hpm ↦ by
    refine projIcc_of_le_left _ (le_of_eq ?_)
    have : (2 : ℝ) - p.2 ≠ 0 := by linarith [p.2.2.2]
    simp only [d]
    rw [max_eq_left (by linarith)]
    field_simp
    ring
  let A := {p : (V → ℝ) × I | p.1 ∈ cell s ∧ (p.2 : ℝ) ≤ 2 * m p}
  let B := {p : (V → ℝ) × I | p.1 ∈ cell s ∧ 2 * m p ≤ p.2}
  let G : (V → ℝ) × I → X := fun p ↦ if (p.2 : ℝ) ≤ 2 * m p then f (q p) else b (q p, r p)
  have hB : EqOn G (fun p ↦ b (q p, r p)) B := fun p hp ↦ by
    simp only [G]
    split_ifs with h
    · rw [hlow p h, hfb _ (hside p hp.1 hp.2)]
    · rfl
  refine ⟨G, ?_, fun w hw ↦ ?_, fun w hw t ↦ ?_⟩
  · have hcl : IsClosed {p : (V → ℝ) × I | p.1 ∈ cell s} :=
      (isClosed_cell s).preimage continuous_fst
    have hGA : ContinuousOn G A := (hf.comp hq.continuousOn fun p hp ↦ hmq p hp.1).congr
      fun p hp ↦ if_pos hp.2
    have hGB : ContinuousOn G B := (hb.comp (hq.prodMk hr).continuousOn
      fun p hp ↦ ⟨hside p hp.1 hp.2, mem_univ _⟩).congr hB
    refine (hGA.union_of_isClosed hGB
      (hcl.inter (isClosed_le (continuous_subtype_val.comp continuous_snd) (hm.const_mul 2)))
      (hcl.inter (isClosed_le (hm.const_mul 2) (continuous_subtype_val.comp continuous_snd)))).mono
      fun p hp ↦ ?_
    exact (le_total (p.2 : ℝ) (2 * m p)).imp (fun h ↦ ⟨hp.1, h⟩) fun h ↦ ⟨hp.1, h⟩
  · have hm0 : 0 ≤ m (w, 0) := mul_nonneg hN.le (Finset.le_inf' _ _ fun v _ ↦ hw.1 v)
    have hd2 : d (w, 0) = 2 := by
      simp only [d, Icc.coe_zero, sub_zero]
      exact max_eq_left (by linarith)
    simp only [G, Icc.coe_zero]
    rw [if_pos (by linarith)]
    refine congrArg f (funext fun v ↦ ?_)
    by_cases hv : v ∈ s
    · simp [q, hv, hd2]
    · simp [q, hv, hw.2.1 v hv]
  · obtain ⟨hw', v, hv, hwv⟩ := hw
    have hm0 : m (w, t) = 0 := by
      have : s.inf' hs w = 0 :=
        le_antisymm (hwv ▸ Finset.inf'_le _ hv) (Finset.le_inf' _ _ fun u _ ↦ hw'.1 u)
      simp [m, this]
    have hd2 : d (w, t) = 2 := by
      simp only [d, hm0, mul_zero, sub_zero]
      exact max_eq_right (by linarith [t.2.1])
    rw [hB ⟨hw', by simp [hm0, t.2.1]⟩]
    refine congrArg b (Prod.ext (funext fun u ↦ ?_) ?_)
    · by_cases hu : u ∈ s
      · simp [q, hu, hd2]
      · simp [q, hu, hw'.2.1 u hu]
    · simp [r, hd2, projIcc_val]

/-- A deformation of a map on the simplices with at most `k` vertices, ending constant at the edges,
resting at the vertices for the second half of the time and fixed at the base vertex. -/
structure IsDeformation [DecidableEq V] (faces : Set (Finset V)) (φ : (V → ℝ) → X) (x₀ : X)
    (v₀ : V) (k : ℕ) (H : (V → ℝ) × I → X) : Prop where
  continuousOn : ∀ s ∈ faces, s.card ≤ k → ContinuousOn H (cell s ×ˢ univ)
  start : ∀ s ∈ faces, s.card ≤ k → ∀ w ∈ cell s, H (w, 0) = φ w
  finish : ∀ s ∈ faces, s.card ≤ k → s.card ≤ 2 → ∀ w ∈ cell s, H (w, 1) = x₀
  rest : ∀ s ∈ faces, s.card ≤ k → s.card ≤ 1 → ∀ w ∈ cell s, ∀ t : I, 1 / 2 ≤ (t : ℝ) →
    H (w, t) = x₀
  base : ∀ t, H (Pi.single v₀ 1, t) = x₀

variable [SimplyConnectedSpace X] [DecidableEq V] {faces : Set (Finset V)} {φ : (V → ℝ) → X}
  {x₀ : X} {v₀ : V}

/-- The deformation of one simplex, given it on the boundary. -/
theorem IsDeformation.exists_cell {k : ℕ} {H : (V → ℝ) × I → X}
    (hH : IsDeformation faces φ x₀ v₀ k H)
    (hdown : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces) (hv₀ : φ (Pi.single v₀ 1) = x₀)
    {s : Finset V} (hs : s ∈ faces) (hsk : s.card = k + 1) (hφ : ContinuousOn φ (cell s)) :
    ∃ G : (V → ℝ) × I → X, ContinuousOn G (cell s ×ˢ univ) ∧ (∀ w ∈ cell s, G (w, 0) = φ w) ∧
      (∀ w ∈ cellBoundary s, ∀ t, G (w, t) = H (w, t)) ∧
      (s.card ≤ 2 → ∀ w ∈ cell s, G (w, 1) = x₀) ∧
      (s.card ≤ 1 → ∀ w ∈ cell s, ∀ t : I, 1 / 2 ≤ (t : ℝ) → G (w, t) = x₀) ∧
      (s = {v₀} → ∀ w ∈ cell s, ∀ t, G (w, t) = x₀) := by
  have hne : s.Nonempty := Finset.card_pos.1 (hsk ▸ k.succ_pos)
  have hfacet : ∀ v ∈ s, ∀ w ∈ cell (s.erase v), s.erase v ∈ faces ∧ (s.erase v).card ≤ k :=
    fun v hv w hw ↦ ⟨hdown s hs _ (Finset.erase_subset _ _) (nonempty_of_mem_cell hw),
      (Finset.card_erase_of_mem hv).trans_le (by omega)⟩
  have hbd : ContinuousOn H (cellBoundary s ×ˢ univ) := by
    refine ContinuousOn.mono (LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite
      fun v : s ↦ cell (s.erase v) ×ˢ (univ : Set I))
      (fun v ↦ (isClosed_cell _).prod isClosed_univ) fun v ↦ ?_) ?_
    · intro p hp
      obtain ⟨h₁, h₂⟩ := hfacet v v.2 p.1 hp.1
      exact hH.continuousOn _ h₁ h₂ p hp
    · rw [← iUnion_prod_const]
      exact prod_mono (cellBoundary_subset s) subset_rfl
  have hbd0 : ∀ w ∈ cellBoundary s, H (w, 0) = φ w := fun w hw ↦ by
    obtain ⟨v, hv⟩ := mem_iUnion.1 (cellBoundary_subset s hw)
    obtain ⟨h₁, h₂⟩ := hfacet v v.2 w hv
    exact hH.start _ h₁ h₂ w hv
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk | hk | hk
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (hsk.trans (by omega))
    have hw : ∀ w ∈ cell {v}, w = Pi.single v 1 := fun w hw ↦ funext fun u ↦ by
      by_cases h : u = v
      · subst h
        simpa using hw.2.2
      · rw [hw.2.1 u (by simpa using h), Pi.single_eq_of_ne h]
    obtain ⟨γ, hγ⟩ : ∃ γ : Path (φ (Pi.single v 1)) x₀, v = v₀ → ∀ t, γ t = x₀ := by
      by_cases h : v = v₀
      · subst h
        exact ⟨(Path.refl x₀).cast hv₀ rfl, fun _ _ ↦ rfl⟩
      · exact ⟨PathConnectedSpace.somePath _ _, fun h' ↦ absurd h' h⟩
    refine ⟨fun p ↦ γ (projIcc 0 1 zero_le_one (2 * p.2)), ?_, fun w hw' ↦ ?_, fun w hw' ↦ ?_,
      fun _ w _ ↦ ?_, fun _ w _ t ht ↦ ?_, fun h w _ t ↦ hγ (Finset.singleton_inj.1 h) _⟩
    · exact (γ.continuous.comp (continuous_projIcc.comp (by fun_prop))).continuousOn
    · simp [hw w hw']
    · obtain ⟨u, hu, hwu⟩ := hw'.2
      rw [Finset.mem_singleton] at hu
      subst hu
      simp [hw w hw'.1] at hwu
    · simp only
      rw [projIcc_of_right_le _ (by norm_num)]
      exact γ.target
    · simp only
      rw [projIcc_of_right_le _ (by linarith)]
      exact γ.target
  · obtain ⟨v, u, hvu, rfl⟩ := Finset.card_eq_two.1 (hsk.trans (by omega))
    obtain ⟨G, hG, hG₀, hGb⟩ := exists_extension hne hφ
      (b := fun p ↦ H (p.1, projIcc 0 1 zero_le_one ((p.2 : ℝ) / 2)))
      (hbd.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))).continuousOn
        fun p hp ↦ ⟨hp.1, mem_univ _⟩)
      fun w hw ↦ by simpa using hbd0 w hw
    let e : I → V → ℝ := fun r ↦ pushWeights ![v, u] ![1 - (r : ℝ), r]
    have he : ∀ r, e r ∈ cell {v, u} := fun r ↦ by
      have h := pushWeights_mem_cell ![v, u] (x := ![1 - (r : ℝ), r])
        ⟨fun c ↦ by fin_cases c <;> simp [r.2.1, r.2.2], by simp⟩
      have : (Finset.univ.image ![v, u]) = {v, u} := by ext; simp [Fin.exists_fin_two, eq_comm]
      rwa [this] at h
    have hev : ∀ r, e r v = 1 - r ∧ e r u = r := fun r ↦ by
      simp [e, pushWeights, hvu, hvu.symm]
    have hinv : ∀ w ∈ cell ({v, u} : Finset V), e (projIcc 0 1 zero_le_one (w u)) = w := by
      intro w hw
      have hsum : w v + w u = 1 := (Finset.sum_pair hvu).symm.trans hw.2.2
      have hu : (projIcc (0 : ℝ) 1 zero_le_one (w u) : ℝ) = w u := by
        rw [projIcc_of_mem _ ⟨hw.1 u, by linarith [hw.1 v]⟩]
      funext z
      by_cases hzv : z = v
      · rw [hzv, (hev _).1, hu]
        linarith
      by_cases hzu : z = u
      · rw [hzu, (hev _).2, hu]
      rw [(he _).2.1 z (by simp [hzv, hzu]), hw.2.1 z (by simp [hzv, hzu])]
    have hend : ∀ w ∈ cellBoundary ({v, u} : Finset V), ∀ t : I, 1 / 2 ≤ (t : ℝ) →
        H (w, t) = x₀ := fun w hw t ht ↦ by
      obtain ⟨z, hz⟩ := mem_iUnion.1 (cellBoundary_subset _ hw)
      obtain ⟨h₁, h₂⟩ := hfacet z z.2 w hz
      exact hH.rest _ h₁ h₂ (h₂.trans (le_of_eq hk)) w hz t ht
    have hhalf : (1 : ℝ) / 2 ≤ projIcc (0 : ℝ) 1 zero_le_one (((1 : I) : ℝ) / 2) := by
      rw [projIcc_of_mem _ (by constructor <;> norm_num)]
      simp
    have hloop : ∀ r : I, (r = 0 ∨ r = 1) → G (e r, 1) = x₀ := fun r hr ↦ by
      have hbr : e r ∈ cellBoundary {v, u} := ⟨he r, by
        rcases hr with rfl | rfl
        · exact ⟨u, by simp, by simp [(hev _).2]⟩
        · exact ⟨v, by simp, by simp [(hev _).1]⟩⟩
      rw [hGb _ hbr]
      exact hend _ hbr _ hhalf
    let ℓ : Path x₀ x₀ :=
      { toFun := fun r ↦ G (e r, 1)
        continuous_toFun := hG.comp_continuous
          (((continuous_pushWeights _).comp (continuous_pi fun c ↦ by
            fin_cases c <;> simp <;> fun_prop)).prodMk continuous_const)
          fun r ↦ ⟨he r, mem_univ _⟩
        source' := hloop 0 (Or.inl rfl)
        target' := hloop 1 (Or.inr rfl) }
    obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic ℓ (Path.refl x₀)
    let G' : (V → ℝ) × I → X := fun p ↦ if (p.2 : ℝ) ≤ 1 / 2
      then G (p.1, projIcc 0 1 zero_le_one (2 * p.2))
      else K (projIcc 0 1 zero_le_one (2 * p.2 - 1), projIcc 0 1 zero_le_one (p.1 u))
    have hG' : ContinuousOn G' (cell {v, u} ×ˢ univ) := by
      have hA : ContinuousOn G' {p | p.1 ∈ cell {v, u} ∧ (p.2 : ℝ) ≤ 1 / 2} :=
        (hG.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))).continuousOn
          fun p hp ↦ ⟨hp.1, mem_univ _⟩).congr fun p hp ↦ if_pos hp.2
      have hB : ContinuousOn G' {p | p.1 ∈ cell {v, u} ∧ (1 : ℝ) / 2 ≤ p.2} := by
        have h₁ : Continuous fun p : (V → ℝ) × I ↦ (2 * (p.2 : ℝ) - 1) := by fun_prop
        have h₂ : Continuous fun p : (V → ℝ) × I ↦ p.1 u := by fun_prop
        refine ((K.continuous.comp (((continuous_projIcc (h := zero_le_one)).comp h₁).prodMk
          ((continuous_projIcc (h := zero_le_one)).comp h₂))).continuousOn).congr fun p hp ↦ ?_
        simp only [G', Function.comp_apply]
        split_ifs with h
        · rw [le_antisymm h hp.2, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
          refine Eq.trans ?_ (K.apply_zero _).symm
          show _ = G (e _, 1)
          rw [hinv _ hp.1]
          rfl
        · rfl
      have hcl : IsClosed {p : (V → ℝ) × I | p.1 ∈ cell ({v, u} : Finset V)} :=
        (isClosed_cell _).preimage continuous_fst
      refine (hA.union_of_isClosed hB
        (hcl.inter (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const))
        (hcl.inter (isClosed_le continuous_const
          (continuous_subtype_val.comp continuous_snd)))).mono fun p hp ↦ ?_
      exact (le_total (p.2 : ℝ) (1 / 2)).imp (fun h ↦ ⟨hp.1, h⟩) fun h ↦ ⟨hp.1, h⟩
    refine ⟨G', hG', fun w hw ↦ ?_, fun w hw t ↦ ?_, fun _ w _ ↦ ?_,
      fun h ↦ absurd h (by simp [Finset.card_pair hvu]),
      fun h ↦ absurd (congrArg Finset.card h) (by simp [Finset.card_pair hvu])⟩
    · simp only [G', Icc.coe_zero, mul_zero, projIcc_left]
      rw [if_pos (by norm_num)]
      exact hG₀ w hw
    · simp only [G']
      split_ifs with h
      · rw [hGb w hw]
        refine congrArg H (Prod.ext rfl ?_)
        rw [projIcc_of_mem (a := (0 : ℝ)) _ (x := 2 * (t : ℝ)) ⟨by linarith [t.2.1], by linarith⟩,
          show 2 * (t : ℝ) / 2 = t by ring, projIcc_val]
      · rw [hend w hw t (not_le.1 h).le]
        have hr : projIcc (0 : ℝ) 1 zero_le_one (w u) = 0 ∨
            projIcc (0 : ℝ) 1 zero_le_one (w u) = 1 := by
          obtain ⟨hw', z, hz, hwz⟩ := hw
          have hsum : w v + w u = 1 := (Finset.sum_pair hvu).symm.trans hw'.2.2
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact Or.inr (projIcc_of_right_le _ (by linarith))
          · rw [Finset.mem_singleton] at hz
            exact Or.inl (projIcc_of_le_left _ (by rw [← hz, hwz]))
        rcases hr with hr | hr <;> rw [hr]
        · exact K.source _
        · exact K.target _
    · simp only [G', Icc.coe_one]
      rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
      exact K.apply_one _
  · obtain ⟨G, hG, hG₀, hGb⟩ := exists_extension hne hφ hbd hbd0
    exact ⟨G, hG, hG₀, hGb, fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega),
      fun h ↦ absurd (congrArg Finset.card h) (by simp; omega)⟩

/-- A map on the closed simplices of a family, constant at a vertex, deforms to one constant on
the edges, keeping that vertex. -/
theorem exists_deformation (hdown : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces) {k : ℕ}
    (hφ : ∀ s ∈ faces, s.card ≤ k → ContinuousOn φ (cell s)) (hv₀ : φ (Pi.single v₀ 1) = x₀) :
    ∃ H, IsDeformation faces φ x₀ v₀ k H := by
  induction k with
  | zero =>
    have he : ∀ s : Finset V, s.card ≤ 0 → cell s = ∅ := fun s hs ↦ eq_empty_of_forall_notMem
      fun w hw ↦ (nonempty_of_mem_cell hw).card_pos.not_ge hs
    exact ⟨fun _ ↦ x₀, ⟨fun _ _ _ ↦ continuousOn_const,
      fun s _ hc w hw ↦ absurd hw (by simp [he s hc]), fun _ _ _ _ _ _ ↦ rfl,
      fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
  | succ k ih =>
    obtain ⟨H, hH⟩ := ih fun s hs hc ↦ hφ s hs (hc.trans k.le_succ)
    choose! G hGc hG₀ hGb hG₁ hGr hGv using fun s (hs : s ∈ faces) (hc : s.card = k + 1) ↦
      hH.exists_cell hdown hv₀ hs hc (hφ s hs hc.le)
    classical
    let Inner : (V → ℝ) → Finset V → Prop :=
      fun w s ↦ s ∈ faces ∧ s.card = k + 1 ∧ w ∈ cell s ∧ ∀ v ∈ s, w v ≠ 0
    let H' : (V → ℝ) × I → X := fun p ↦
      if h : ∃ s, Inner p.1 s then G h.choose p else H p
    have hold : ∀ s ∈ faces, s.card ≤ k → ∀ p : (V → ℝ) × I, p.1 ∈ cell s → H' p = H p := by
      intro s _ hc p hp
      refine dif_neg ?_
      rintro ⟨s', -, hc', -, hs'⟩
      have hsub : s' ⊆ s := fun v hv ↦ by_contra fun h ↦ hs' v hv (hp.2.1 v h)
      have := Finset.card_le_card hsub
      omega
    have hnew : ∀ s ∈ faces, s.card = k + 1 → ∀ p : (V → ℝ) × I, p.1 ∈ cell s → H' p = G s p := by
      intro s hs hc p hp
      simp only [H']
      split_ifs with h
      · obtain ⟨-, hc', -, hs'⟩ := h.choose_spec
        have hsub : h.choose ⊆ s := fun v hv ↦ by_contra fun h' ↦ hs' v hv (hp.2.1 v h')
        rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
      · refine (hGb s hs hc p.1 ⟨hp, ?_⟩ p.2).symm
        by_contra h'
        exact h ⟨s, hs, hc, hp, fun v hv h0 ↦ h' ⟨v, hv, h0⟩⟩
    have hsplit : ∀ s : Finset V, s.card ≤ k + 1 → s.card ≤ k ∨ s.card = k + 1 := fun s h ↦ by
      omega
    refine ⟨H', fun s hs hc ↦ ?_, fun s hs hc w hw ↦ ?_, fun s hs hc hc' w hw ↦ ?_,
      fun s hs hc hc' w hw t ht ↦ ?_, fun t ↦ ?_⟩
    · rcases hsplit s hc with h | h
      · exact (hH.continuousOn s hs h).congr fun p hp ↦ hold s hs h p hp.1
      · exact (hGc s hs h).congr fun p hp ↦ hnew s hs h p hp.1
    · rcases hsplit s hc with h | h
      · exact (hold s hs h (w, 0) hw).trans (hH.start s hs h w hw)
      · exact (hnew s hs h (w, 0) hw).trans (hG₀ s hs h w hw)
    · rcases hsplit s hc with h | h
      · exact (hold s hs h (w, 1) hw).trans (hH.finish s hs h hc' w hw)
      · exact (hnew s hs h (w, 1) hw).trans (hG₁ s hs h hc' w hw)
    · rcases hsplit s hc with h | h
      · exact (hold s hs h (w, t) hw).trans (hH.rest s hs h hc' w hw t ht)
      · exact (hnew s hs h (w, t) hw).trans (hGr s hs h hc' w hw t ht)
    · simp only [H']
      split_ifs with h
      · obtain ⟨hs, hc, hw, hpos⟩ := h.choose_spec
        refine hGv _ hs hc ?_ _ hw t
        refine (Finset.eq_singleton_iff_nonempty_unique_mem).2 ⟨nonempty_of_mem_cell hw,
          fun v hv ↦ by_contra fun hne ↦ hpos v hv (Pi.single_eq_of_ne hne 1)⟩
      · exact hH.base t

end Canon.PiTwo
