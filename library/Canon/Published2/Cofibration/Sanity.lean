import Canon.Published2.Cofibration
import Canon.Topology.Homotopy.HCofibration
import Canon.Topology.Homotopy.NDRPair
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for cofibrations and NDR pairs

* Steenrod's theorem: the inclusion of a closed subset `A` of `X` is a cofibration exactly when
  `(X, A)` is an NDR pair.  One direction retracts `X × I` onto `X × 0 ∪ A × I`.
* Examples: the unit interval with its two end points, any space with the empty subset, any space
  with itself.
* The subset of an NDR pair is closed.  The rational numbers with the subset `{0}` are no NDR pair,
  and the inclusion of `0` is no cofibration.  The real line with a convergent sequence and its
  limit is no NDR pair either.
* Composites of cofibrations are cofibrations.
* Both notions are those that the library has for maps with the homotopy extension property and for
  representations of NDR pairs.
-/

namespace Published2.Cofibration.Tests

open unitInterval Topology

universe u v w

variable {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]

/-- The subset of an NDR pair is closed. -/
theorem isClosed_of_isNDRPair {S : Set X} (h : IsNDRPair S) : IsClosed S := by
  obtain ⟨u, -, rfl, -⟩ := h
  exact isClosed_singleton.preimage u.continuous

/-- For an NDR pair `(X, A)` the cylinder `X × I` retracts onto `X × 0 ∪ A × I`. -/
theorem exists_retraction {S : Set X} (hS : IsNDRPair S) :
    ∃ R : C(X × I, X × I), (∀ p, (R p).2 = 0 ∨ (R p).1 ∈ S) ∧
      ∀ p : X × I, p.2 = 0 ∨ p.1 ∈ S → R p = p := by
  obtain ⟨u, h, rfl, h0, hA, h1⟩ := hS
  let pr : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  have hpr0 : pr 0 = 0 := Set.projIcc_left zero_le_one
  have hpr1 : pr 1 = 1 := Set.projIcc_right zero_le_one
  let q : X × I → I := fun p ↦ pr ((p.2 : ℝ) / (u p.1 : ℝ))
  have hq : ContinuousOn (fun p : X × I ↦ h (p.1, q p)) {p | p.2 ≤ u p.1} := by
    rintro ⟨x, t⟩ (ht : t ≤ u x)
    by_cases hx : u x = 0
    · have ht0 : t = 0 := le_antisymm (ht.trans hx.le) t.2.1
      have hval : h (x, q (x, t)) = x := hA x hx _
      refine ContinuousAt.continuousWithinAt ?_
      change Filter.Tendsto _ _ (𝓝 (h (x, q (x, t))))
      rw [hval]
      intro N hN
      have key : ∀ᶠ y in 𝓝 x, ∀ s ∈ (Set.univ : Set I), h (y, s) ∈ N :=
        isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦
          h.continuous.continuousAt.eventually (by rw [hA x hx s]; exact hN)
      exact ((continuous_fst.tendsto (x, t)).eventually key).mono fun p hp ↦ hp _ trivial
    · have hne : ((u x : I) : ℝ) ≠ 0 := fun e ↦ hx (Subtype.ext e)
      refine ContinuousAt.continuousWithinAt ?_
      refine h.continuous.continuousAt.comp (continuousAt_fst.prodMk ?_)
      refine hpr.continuousAt.comp (ContinuousAt.div₀ ?_ ?_ hne)
      · exact (continuous_subtype_val.comp continuous_snd).continuousAt
      · exact (continuous_subtype_val.comp (u.continuous.comp continuous_fst)).continuousAt
  let R : X × I → X × I := fun p ↦
    if p.2 ≤ u p.1 then (h (p.1, q p), 0) else (h (p.1, 1), pr ((p.2 : ℝ) - (u p.1 : ℝ)))
  have hR : Continuous R := by
    refine continuous_if_le continuous_snd (u.continuous.comp continuous_fst)
      (hq.prodMk continuousOn_const) (Continuous.continuousOn ?_) ?_
    · exact (h.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
        (hpr.comp ((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp (u.continuous.comp continuous_fst))))
    · rintro ⟨x, t⟩ (rfl : t = u x)
      refine Prod.ext ?_ ?_
      · change h (x, pr _) = h (x, 1)
        by_cases hx : u x = 0
        · rw [hA x hx, hA x hx]
        · rw [div_self fun e ↦ hx (Subtype.ext e), hpr1]
      · change 0 = pr _
        rw [sub_self, hpr0]
  refine ⟨⟨R, hR⟩, fun p ↦ ?_, ?_⟩
  · change (R p).2 = 0 ∨ (R p).1 ∈ _
    by_cases hp : p.2 ≤ u p.1
    · left
      change (if _ then _ else _ : X × I).2 = 0
      rw [if_pos hp]
    · right
      change (if _ then _ else _ : X × I).1 ∈ _
      rw [if_neg hp]
      exact h1 _ ((not_le.1 hp).trans_le p.2.2.2)
  · rintro ⟨x, t⟩ hp
    change (if t ≤ u x then (h (x, pr ((t : ℝ) / (u x : ℝ))), (0 : I))
      else (h (x, 1), pr ((t : ℝ) - (u x : ℝ)))) = (x, t)
    rcases hp with (rfl : t = 0) | (hx : u x = 0)
    · rw [if_pos (show (0 : I) ≤ u x from (u x).2.1)]
      have e : ((0 : I) : ℝ) / (u x : ℝ) = 0 := zero_div _
      rw [e, hpr0, h0]
    · by_cases ht : t ≤ u x
      · have ht0 : t = 0 := le_antisymm (ht.trans hx.le) t.2.1
        rw [if_pos ht, hA x hx, ht0]
      · have e : (t : ℝ) - (u x : ℝ) = t := by
          rw [hx]
          exact sub_zero _
        rw [if_neg ht, hA x hx, e]
        exact Prod.ext rfl (Set.projIcc_val zero_le_one t)

/-- The inclusion of the subset of an NDR pair is a cofibration. -/
theorem isCofibration_of_isNDRPair {S : Set X} (hS : IsNDRPair S) :
    IsCofibration (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) := by
  classical
  intro Y _ f H hH
  obtain ⟨R, hR, hfix⟩ := exists_retraction hS
  let F : X × I → Y := fun p ↦ if hp : p.1 ∈ S then H (⟨p.1, hp⟩, p.2) else f p.1
  have F0 : ∀ p : X × I, p.2 = 0 → F p = f p.1 := by
    rintro ⟨x, t⟩ (rfl : t = 0)
    by_cases hx : x ∈ S
    · exact (dif_pos hx).trans (hH ⟨x, hx⟩)
    · exact dif_neg hx
  have FS : ∀ (a : S) t, F (a, t) = H (a, t) := fun a t ↦ dif_pos a.2
  have hS' : IsClosed {p : X × I | p.1 ∈ S} := (isClosed_of_isNDRPair hS).preimage continuous_fst
  have h0 : ContinuousOn F {p : X × I | p.2 = 0} :=
    (f.continuous.comp continuous_fst).continuousOn.congr F0
  have h1 : ContinuousOn F {p : X × I | p.1 ∈ S} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : Set.domRestrict {p : X × I | p.1 ∈ S} F = fun p ↦ H (⟨p.1.1, p.2⟩, p.1.2) :=
      funext fun p ↦ FS ⟨p.1.1, p.2⟩ p.1.2
    rw [e]
    exact H.continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val))
  have hF : ContinuousOn F ({p : X × I | p.2 = 0} ∪ {p | p.1 ∈ S}) :=
    h0.union_of_isClosed h1 (isClosed_singleton.preimage continuous_snd) hS'
  refine ⟨⟨fun p ↦ F (R p), hF.comp_continuous R.continuous hR⟩, fun x ↦ ?_, fun a t ↦ ?_⟩
  · exact (congrArg F (hfix (x, 0) (Or.inl rfl))).trans (F0 _ rfl)
  · exact (congrArg F (hfix (a, t) (Or.inr a.2))).trans (FS a t)

/-- If the inclusion of a closed subset is a cofibration, then the two spaces are an NDR pair.  The
function `u` measures how far a retraction of the cylinder moves the second coordinate. -/
theorem isNDRPair_of_isCofibration {S : Set X} (hS : IsClosed S)
    (h : IsCofibration (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))) : IsNDRPair S := by
  let C : Set (X × I) := {p | p.2 = 0 ∨ p.1 ∈ S}
  obtain ⟨K, hK0, hKS⟩ := h C ⟨fun x ↦ ⟨(x, 0), Or.inl rfl⟩, by fun_prop⟩
    ⟨fun p ↦ ⟨(p.1, p.2), Or.inr p.1.2⟩, by fun_prop⟩ fun a ↦ rfl
  let G : C(X × I, ℝ) := ⟨fun p ↦ (p.2 : ℝ) - ((K p).1.2 : ℝ), by fun_prop⟩
  have hG : ∀ p, |G p| ≤ 1 := fun p ↦
    abs_sub_le_iff.2 ⟨by linarith [p.2.2.2, (K p).1.2.2.1], by linarith [p.2.2.1, (K p).1.2.2.2]⟩
  have hu : ∀ x, ‖G.curry x‖ ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨norm_nonneg _, (ContinuousMap.norm_le _ zero_le_one).2 fun t ↦ hG (x, t)⟩
  have key : ∀ x t, G (x, t) < (t : ℝ) → (K (x, t)).1.1 ∈ S := fun x t hxt ↦ by
    refine (K (x, t)).2.resolve_left fun e ↦ ?_
    have e' : G (x, t) = (t : ℝ) - ((0 : I) : ℝ) := congrArg (fun s : I ↦ (t : ℝ) - (s : ℝ)) e
    exact hxt.ne (e'.trans (sub_zero _))
  refine ⟨⟨fun x ↦ ⟨‖G.curry x‖, hu x⟩, (continuous_norm.comp G.curry.continuous).subtype_mk _⟩,
    ⟨fun p ↦ (K p).1.1, by fun_prop⟩, ?_, fun x ↦ ?_, fun a ha t ↦ ?_, fun x hx ↦ ?_⟩
  · ext x
    constructor
    · intro hx
      refine Subtype.ext (norm_eq_zero.2 (ContinuousMap.ext fun t ↦ ?_))
      have e : (K (x, t)).1.2 = t := congrArg (fun z : C ↦ z.1.2) (hKS ⟨x, hx⟩ t)
      change (t : ℝ) - ((K (x, t)).1.2 : ℝ) = 0
      rw [e, sub_self]
    · intro hx
      have hz : G.curry x = 0 := norm_eq_zero.1 (congrArg Subtype.val hx)
      have hmem : ∀ t : I, 0 < t → (K (x, t)).1.1 ∈ S := fun t ht ↦
        key x t ((DFunLike.congr_fun hz t).trans_lt ht)
      have hcl : IsClosed {t : I | (K (x, t)).1.1 ∈ S} :=
        hS.preimage (continuous_fst.comp (continuous_subtype_val.comp
          (K.continuous.comp (continuous_const.prodMk continuous_id))))
      have h0 : (0 : I) ∈ closure (Set.Ioi (0 : I)) := by
        rw [closure_Ioi' ⟨1, zero_lt_one⟩]
        exact Set.self_mem_Ici
      have h1 : (K (x, 0)).1.1 ∈ S := hcl.closure_subset_iff.2 (fun t ht ↦ hmem t ht) h0
      rwa [hK0 x] at h1
  · exact congrArg (fun z : C ↦ z.1.1) (hK0 x)
  · exact congrArg (fun z : C ↦ z.1.1) (hKS ⟨a, ha⟩ t)
  · refine key x 1 ((le_abs_self _).trans_lt ?_)
    exact ((G.curry x).norm_coe_le_norm 1).trans_lt hx

/-- **Steenrod's theorem**: the inclusion of a closed subset is a cofibration exactly when the two
spaces are an NDR pair. -/
theorem isCofibration_iff_isNDRPair {S : Set X} (hS : IsClosed S) :
    IsCofibration (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) ↔ IsNDRPair S :=
  ⟨isNDRPair_of_isCofibration hS, isCofibration_of_isNDRPair⟩

/-- The unit interval with its two end points is an NDR pair: the middle third is stretched over the
interval, and the outer thirds are pushed to the ends. -/
theorem isNDRPair_endpoints : IsNDRPair ({0, 1} : Set I) := by
  let pr : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hpr : Continuous pr := continuous_projIcc
  have hpr0 : ∀ s ≤ 0, pr s = 0 := fun s hs ↦ Set.projIcc_of_le_left zero_le_one hs
  have hpr1 : ∀ s, 1 ≤ s → pr s = 1 := fun s hs ↦ Set.projIcc_of_right_le zero_le_one hs
  let e : I → ℝ := fun x ↦ min (3 * (x : ℝ)) (3 * (1 - (x : ℝ)))
  let w : I → I := fun x ↦ pr (3 * (x : ℝ) - 1)
  let d : I × I → ℝ := fun p ↦ (1 - (p.2 : ℝ)) * (p.1 : ℝ) + (p.2 : ℝ) * w p.1
  have w0 : w 0 = 0 := hpr0 _ (by norm_num)
  have w1 : w 1 = 1 := hpr1 _ (by norm_num)
  refine ⟨⟨fun x ↦ pr (e x), by fun_prop⟩, ⟨fun p ↦ pr (d p), by fun_prop⟩, ?_, fun x ↦ ?_, ?_,
    fun x hx ↦ ?_⟩
  · ext x
    have hx : pr (e x) = 0 ↔ e x ≤ 0 := Set.projIcc_eq_left zero_lt_one
    refine Iff.trans ?_ hx.symm
    rw [min_le_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine or_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h]
      norm_num
    · have h' : (x : ℝ) ≤ 0 := by linarith
      exact Subtype.ext (le_antisymm h' x.2.1)
    · rw [h]
      norm_num
    · have h' : 1 ≤ (x : ℝ) := by linarith
      exact Subtype.ext (le_antisymm x.2.2 h')
  · have hd : d (x, 0) = x := by simp [d]
    change pr (d (x, 0)) = x
    rw [hd]
    exact Set.projIcc_val zero_le_one x
  · rintro a (rfl | rfl) t
    · have hd : d (0, t) = 0 := by simp [d, w0]
      exact hpr0 _ hd.le
    · have hd : d (1, t) = 1 := by simp [d, w1]
      exact hpr1 _ hd.ge
  · have hd : d (x, 1) = w x := by simp [d]
    have hval : pr (d (x, 1)) = w x := by
      rw [hd]
      exact Set.projIcc_val zero_le_one (w x)
    change pr (d (x, 1)) ∈ _
    rw [hval]
    have he : e x < 1 := not_le.1 fun h ↦ absurd (hpr1 _ h) hx.ne
    rcases min_lt_iff.1 he with h | h
    · exact Or.inl (hpr0 _ (by linarith))
    · exact Or.inr (hpr1 _ (by linarith))

/-- Every space with the empty subset is an NDR pair. -/
theorem isNDRPair_empty : IsNDRPair (∅ : Set X) := by
  refine ⟨ContinuousMap.const X 1, ContinuousMap.fst, ?_, fun _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
  · exact (Set.eq_empty_of_forall_notMem fun x (hx : (1 : I) = 0) ↦ one_ne_zero hx).symm
  · exact fun x hx ↦ absurd hx (lt_irrefl _)

/-- Every space with itself is an NDR pair. -/
theorem isNDRPair_univ : IsNDRPair (Set.univ : Set X) :=
  ⟨ContinuousMap.const X 0, ContinuousMap.fst, (Set.eq_univ_of_forall fun _ ↦ rfl).symm,
    fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ trivial⟩

/-- In a totally disconnected space the subset of an NDR pair is open, since deformations do not
move any point. -/
theorem isOpen_of_isNDRPair [TotallyDisconnectedSpace X] {S : Set X} (h : IsNDRPair S) :
    IsOpen S := by
  obtain ⟨u, h, hu, h0, -, h1⟩ := h
  have hconst : ∀ x, h (x, 1) = x := fun x ↦ by
    have hc : Continuous fun t : I ↦ h (x, t) := by fun_prop
    exact ((isPreconnected_univ.image _ hc.continuousOn).subsingleton ⟨1, trivial, rfl⟩
      ⟨0, trivial, rfl⟩).trans (h0 x)
  have e : S = {x | u x < 1} := by
    ext x
    constructor
    · intro hx
      rw [hu] at hx
      have hx' : u x = 0 := hx
      change u x < 1
      rw [hx']
      exact zero_lt_one
    · intro hx
      rw [← hconst x]
      exact h1 x hx
  rw [e]
  exact isOpen_lt u.continuous continuous_const

/-- The rational numbers with the closed subset `{0}` are no NDR pair. -/
theorem not_isNDRPair_rat : ¬ IsNDRPair ({0} : Set ℚ) := fun h ↦
  not_isOpen_singleton (0 : ℚ) (isOpen_of_isNDRPair h)

/-- The real line with the closed subset of the points `0`, `1`, `1/2`, `1/3`, … is no NDR pair: no
neighbourhood of `0` retracts to this subset, although the line can be deformed to `0`. -/
theorem not_isNDRPair_sequence :
    ¬ IsNDRPair (insert 0 (Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))) := by
  rintro ⟨u, h, hu, -, hA, h1⟩
  have h0 : u 0 = 0 := hu.subset (Set.mem_insert _ _)
  have hU : {x | u x < 1} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt u.continuous continuous_const).mem_nhds (h0.trans_lt zero_lt_one)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hpos : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hsub : ∀ x ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)), u x < 1 := fun x hx ↦
    hball (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hx.1]; exact hx.2.trans_lt hn)
  have hc : Continuous fun x ↦ h (x, 1) := by fun_prop
  have hsingle := ((Set.countable_range fun n : ℕ ↦ 1 / ((n : ℝ) + 1)).insert 0).isTotallyDisconnected
    ((fun x ↦ h (x, 1)) '' Set.Icc 0 (1 / ((n : ℝ) + 1))) (by
      rintro _ ⟨x, hx, rfl⟩
      exact h1 x (hsub x hx)) (isPreconnected_Icc.image _ hc.continuousOn)
  have e := hsingle ⟨0, ⟨le_rfl, hpos.le⟩, hA 0 (Set.mem_insert _ _) 1⟩
    ⟨_, ⟨hpos.le, le_rfl⟩, hA _ (Set.mem_insert_of_mem _ ⟨n, rfl⟩) 1⟩
  exact hpos.ne e

/-- The inclusion of `0` in the rational numbers is no cofibration. -/
theorem not_isCofibration_rat :
    ¬ IsCofibration (⟨Subtype.val, continuous_subtype_val⟩ : C(({0} : Set ℚ), ℚ)) := fun h ↦
  not_isNDRPair_rat (isNDRPair_of_isCofibration isClosed_singleton h)

/-- The composite of two cofibrations is a cofibration. -/
theorem isCofibration_comp {B Z : Type u} [TopologicalSpace B] [TopologicalSpace Z]
    {B' : Type u} [TopologicalSpace B'] {i : C(B, Z)} {j : C(Z, B')} (hi : IsCofibration i)
    (hj : IsCofibration j) : IsCofibration (j.comp i) := by
  intro Y _ f H hH
  obtain ⟨K, hK0, hK⟩ := hi Y (f.comp j) H hH
  obtain ⟨L, hL0, hL⟩ := hj Y f K hK0
  exact ⟨L, hL0, fun a t ↦ (hL (i a) t).trans (hK a t)⟩

/-- The maps with the homotopy extension property of the library are the cofibrations. -/
theorem isCofibration_iff_isHCofibration (i : C(A, X)) : IsCofibration i ↔ i.IsHCofibration :=
  Iff.rfl

/-- A pair is an NDR pair exactly when it has a representation in the sense of the library. -/
theorem isNDRPair_iff_nonempty (S : Set X) : IsNDRPair S ↔ Nonempty (ContinuousMap.NDRPair S) := by
  constructor
  · rintro ⟨u, h, hu, h0, hS, h1⟩
    exact ⟨⟨u, h.comp ContinuousMap.prodSwap, hu.symm, h0, fun t a ha ↦ hS a ha t, h1⟩⟩
  · rintro ⟨R⟩
    exact ⟨R.u, R.h.comp ContinuousMap.prodSwap, R.preimage_u_zero.symm, R.h_zero,
      fun a ha t ↦ R.h_of_mem t a ha, R.h_one_mem⟩

end Published2.Cofibration.Tests
