import Canon.Published2.HigherTangle.Extremum
import Canon.Lemmas.Links2.SingleExtremum
import Canon.Lemmas.Tangle.Higher.FramedCup
import Canon.Tangle.Higher.Point
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tests of elementary minima and maxima

The framed cup of the library is an elementary minimum.  An elementary minimum that is cut twice has
no end point at the bottom and two at the top, which is what the elementary tangle `min` of
Chmutov–Duzhin–Mostovoy, §1.7.5, has.  No tangle is a minimum and a maximum, and a vertical strand
is neither.  An arc whose height has a single critical point, a nondegenerate one, is a minimum or a
maximum, by the sign of the second derivative.
-/

namespace Published2.HigherTangle.Tests

open scoped ContDiff Topology

open _root_.HigherTangle HigherBord

/-- The parametrisation of the arc `t = 1/2 + 2 v^2`, `t < 1`, by `v = arctan u / π`. -/
private noncomputable def cupCurve (u : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) :=
  WithLp.toLp 2 (Sum.elim (fun _ => Real.arctan u / Real.pi)
    fun _ => 1 / 2 + 2 * (Real.arctan u / Real.pi) ^ 2)

/-- The framed cup of the library, an arc of a parabola, is an elementary minimum. -/
theorem isExtremum_cup : IsExtremum 1 TangSimplex.cup := by
  intro s
  have hπ := Real.pi_pos
  have hm : StrictMono fun u => Real.arctan u / Real.pi := fun a b hab =>
    div_lt_div_of_pos_right (Real.arctan_strictMono hab) hπ
  have h₀ : Real.arctan 0 / Real.pi = 0 := by simp
  have hγ : ContDiff ℝ ∞ cupCurve := by
    rw [contDiff_euclidean]
    rintro (i | i)
    · exact Real.contDiff_arctan.div_const _
    · exact contDiff_const.add (contDiff_const.mul ((Real.contDiff_arctan.div_const _).pow 2))
  refine ⟨cupCurve, hγ, ?_, fun t ht => ?_, ?_, 0, fun a _ b hb hab => ?_, fun a ha b _ hab => ?_⟩
  · refine Topology.IsEmbedding.of_comp (f := cupCurve) (g := fun v => v (Sum.inl 0)) hγ.continuous
      (by fun_prop) ?_
    have : (Set.range fun u => Real.arctan u / Real.pi).OrdConnected :=
      (isPreconnected_range (Real.continuous_arctan.div_const Real.pi)).ordConnected
    exact hm.isEmbedding_of_ordConnected this
  · have h := (EuclideanSpace.proj (Sum.inl 0) :
      EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by norm_num) t).hasDerivAt
    rw [ht, map_zero] at h
    have h' := h.unique ((Real.hasDerivAt_arctan t).div_const Real.pi)
    have := div_pos (one_div_pos.2 (by positivity : 0 < 1 + t ^ 2)) hπ
    exact this.ne h'
  · change Set.range cupCurve = planeCup
    refine Set.ext fun v => ⟨?_, fun ⟨h₁, h₂⟩ => ⟨Real.tan (Real.pi * v (Sum.inl 0)), ?_⟩⟩
    · rintro ⟨u, rfl⟩
      refine ⟨rfl, ?_⟩
      change 1 / 2 + 2 * (Real.arctan u / Real.pi) ^ 2 < 1
      have h₃ : |Real.arctan u / Real.pi| < 1 / 2 := by
        rw [abs_div, abs_of_pos hπ, div_lt_iff₀ hπ, abs_lt]
        constructor <;> linarith [Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u]
      nlinarith [sq_abs (Real.arctan u / Real.pi), abs_nonneg (Real.arctan u / Real.pi)]
    · have h₃ : |v (Sum.inl 0)| < 1 / 2 := by
        by_contra h
        nlinarith [sq_abs (v (Sum.inl 0)), not_lt.1 h]
      have h₄ : Real.arctan (Real.tan (Real.pi * v (Sum.inl 0))) = Real.pi * v (Sum.inl 0) := by
        rw [abs_lt] at h₃
        exact Real.arctan_tan (by nlinarith) (by nlinarith)
      have h₅ : Real.arctan (Real.tan (Real.pi * v (Sum.inl 0))) / Real.pi = v (Sum.inl 0) := by
        rw [h₄, mul_div_cancel_left₀ _ hπ.ne']
      ext (i | i)
      · rw [Subsingleton.elim i 0]
        exact h₅
      · obtain rfl : i = 0 := Fin.ext (by simp)
        rw [h₁]
        exact congrArg (fun x => 1 / 2 + 2 * x ^ 2) h₅
  all_goals
    simp only [Units.val_one, Int.cast_one, one_mul]
  · refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ two_pos) _
    rw [← neg_sq (Real.arctan b / Real.pi), ← neg_sq (Real.arctan a / Real.pi)]
    exact pow_lt_pow_left₀ (neg_lt_neg (hm hab))
      (neg_nonneg.2 ((hm.monotone hb).trans_eq h₀)) two_ne_zero
  · exact add_lt_add_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hm hab)
      (h₀.symm.trans_le (hm.monotone ha)) two_ne_zero) two_pos) _

section Ends

variable {r e l : ℕ} {k : Fin (e + 1) → ℕ} {σ : TangSimplex r e 1 k l}

/-- A curve along a one-dimensional submanifold has a derivative that a submersion does not kill. -/
private theorem map_deriv_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [AddCommGroup G] [Module ℝ G] [Nontrivial G] {N : Set E}
    {p : E →ₗ[ℝ] G} {γ : ℝ → E} {v : E} {t : ℝ} (h : IsSubmersiveOnAt 1 N p ⊤ (γ t))
    (hγ : HasDerivAt γ v t) (hN : ∀ u, γ u ∈ N) (hv : v ≠ 0) : p v ≠ 0 := by
  obtain ⟨-, c, F, hc, hF, -, hp⟩ := h
  have hK : Module.finrank ℝ (LinearMap.ker (fderiv ℝ F (γ t) : E →ₗ[ℝ] Fin c → ℝ)) = 1 := by
    have := hF.finrank_ker_add
    omega
  obtain ⟨hF₁, -, U, hU, hxU, hNU⟩ := hF
  have hv₀ : fderiv ℝ F (γ t) v = 0 := by
    refine (((hF₁.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ).unique
      ((hasDerivAt_const t (0 : Fin c → ℝ)).congr_of_eventuallyEq ?_))
    filter_upwards [hγ.continuousAt.eventually (hU.mem_nhds hxU)] with u hu
    exact (hNU ▸ (⟨hN u, hu⟩ : γ u ∈ N ∩ U) : γ u ∈ F ⁻¹' {0} ∩ U).1
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨e, he, rfl⟩ := hp g trivial
  intro hpv
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨v, hv₀⟩ : LinearMap.ker (fderiv ℝ F (γ t) : E →ₗ[ℝ] Fin c → ℝ))
    fun h => hv (congrArg Subtype.val h)).1 hK ⟨e, he⟩
  have ha : a • v = e := congrArg Subtype.val ha
  exact hg (by rw [← ha, map_smul, hpv, smul_zero])

/-- The height of a tangle has no critical point over an interval of the last direction. -/
private theorem notMem_interval {s : ExtSimplex l}
    {γ : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1))} (hγ : ContDiff ℝ ∞ γ)
    (hd : ∀ t, deriv γ t ≠ 0) (hr : Set.range γ = fibre σ.M s) {t : ℝ}
    (ht : deriv (fun u => γ u (Sum.inr (Fin.last e))) t = 0) (j : Fin (k (Fin.last e) + 1)) :
    ¬ ((σ.I (Fin.last e)).a j s ≤ γ t (Sum.inr (Fin.last e)) ∧
      γ t (Sum.inr (Fin.last e)) ≤ (σ.I (Fin.last e)).b j s) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨τ, hI, hM⟩ := σ.toPBordSimplex.exists_fibre s
  have hγt := (hγ.differentiable (by norm_num) t).hasDerivAt
  let L : EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1)) →L[ℝ] (Fin r → ℝ) × (Fin (e + 1) → ℝ) :=
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Sum.inl i)).prod
      (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Sum.inr i))
  have hN : ∀ u, ((L (γ u)).1, (L (γ u)).2, ExtSimplex.vertex 0) ∈ τ.M := fun u => by
    rw [hM]
    exact (hr ▸ Set.mem_range_self u : γ u ∈ fibre σ.M s)
  have hs := τ.isSubmersiveOnAt_base (Fin.last e) j (L (γ t)) (hN t)
    ((hI _ j _).1.trans_le h₁) (h₂.trans_eq (hI _ j _).2.symm)
  refine map_deriv_ne_zero (γ := fun u => L (γ u)) hs (L.hasFDerivAt.comp_hasDerivAt t hγt) hN
    (fun hv => hd t ?_) (funext fun m => ?_)
  · ext (i | i)
    exacts [congrFun (congrArg Prod.fst hv) i, congrFun (congrArg Prod.snd hv) i]
  · obtain ⟨m, hm⟩ := m
    obtain rfl := le_antisymm (Fin.le_last m) hm
    have h := ((EuclideanSpace.proj (Sum.inr (Fin.last e)) :
      EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγt).deriv
    exact h.symm.trans ht

/-- In a direction that is not the last one a one-dimensional tangle meets no interval. -/
private theorem notMem_interval_of_ne {i : Fin (e + 1)} (hi : i ≠ Fin.last e)
    {x : Total r (e + 1) l} (hx : x ∈ σ.M) (j : Fin (k i + 1)) :
    ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) := fun h => by
  have := σ.card_le_of_mem_interval i j x hx h.1 h.2
  refine absurd (Fintype.card_le_one_iff.1 this ⟨i, le_rfl⟩ ⟨Fin.last e, Fin.le_last i⟩) ?_
  exact fun h' => hi (congrArg Subtype.val h')

/-- The part of an elementary minimum below a level inside the box is compact. -/
private theorem isCompact_le {s : ExtSimplex l} {γ : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1))}
    (hγ : Topology.IsEmbedding γ) (hr : Set.range γ = fibre σ.M s) {t₀ u : ℝ}
    (ht₀ : ∀ t, γ t₀ (Sum.inr (Fin.last e)) ≤ γ t (Sum.inr (Fin.last e)))
    (hu : u < (σ.I (Fin.last e)).b (Fin.last _) s) :
    IsCompact {t | γ t (Sum.inr (Fin.last e)) ≤ u} := by
  have hM : ∀ t, ((fun i => γ t (Sum.inl i), fun j => γ t (Sum.inr j), s) :
      Total r (e + 1) l) ∈ σ.M := fun t => (hr ▸ Set.mem_range_self t : γ t ∈ fibre σ.M s)
  let lo : Fin (e + 1) → ℝ := fun i =>
    if i = Fin.last e then γ t₀ (Sum.inr (Fin.last e)) else (σ.I i).b 0 s
  let hi : Fin (e + 1) → ℝ := fun i => if i = Fin.last e then u else (σ.I i).a (Fin.last _) s
  have lo_last : lo (Fin.last e) = γ t₀ (Sum.inr (Fin.last e)) := if_pos rfl
  have hi_last : hi (Fin.last e) = u := if_pos rfl
  have lo_ne {i : Fin (e + 1)} (h : i ≠ Fin.last e) : lo i = (σ.I i).b 0 s := if_neg h
  have hi_ne {i : Fin (e + 1)} (h : i ≠ Fin.last e) : hi i = (σ.I i).a (Fin.last _) s := if_neg h
  have hK : Set.Icc lo hi ×ˢ {s} ⊆ boxFamily σ.I := by
    rintro ⟨q, s'⟩ ⟨⟨h₁, h₂⟩, hs⟩ i
    obtain rfl : s' = s := hs
    by_cases h : i = Fin.last e
    · subst h
      exact ⟨(σ.subset_box _ (hM t₀) _).1.trans_le (lo_last.symm.trans_le (h₁ _)),
        ((h₂ _).trans_eq hi_last).trans_lt hu⟩
    · exact ⟨((σ.I i).lt 0 _).trans_le ((lo_ne h).symm.trans_le (h₁ i)),
        ((h₂ i).trans_eq (hi_ne h)).trans_lt ((σ.I i).lt _ _)⟩
  have hc := σ.proper _ hK (isCompact_Icc.prod isCompact_singleton)
  let φ : Total r (e + 1) l → EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1)) := fun x =>
    WithLp.toLp 2 (Sum.elim x.1 x.2.1)
  have hφ : Continuous φ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    rcases i with i | i
    exacts [(continuous_apply i).comp continuous_fst,
      (continuous_apply i).comp (continuous_fst.comp continuous_snd)]
  have key : γ '' {t | γ t (Sum.inr (Fin.last e)) ≤ u} =
      φ '' (σ.M ∩ Prod.snd ⁻¹' Set.Icc lo hi ×ˢ {s}) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨_, ⟨hM t, ⟨fun i => ?_, fun i => ?_⟩, rfl⟩, ?_⟩
      · by_cases h : i = Fin.last e
        · subst h
          exact lo_last.trans_le (ht₀ t)
        · rw [lo_ne h]
          exact le_of_not_ge fun h' => notMem_interval_of_ne h (hM t) 0
            ⟨(σ.subset_box _ (hM t) i).1.le, h'⟩
      · by_cases h : i = Fin.last e
        · subst h
          exact ht.trans_eq hi_last.symm
        · rw [hi_ne h]
          exact le_of_not_ge fun h' => notMem_interval_of_ne h (hM t) (Fin.last _)
            ⟨h', (σ.subset_box _ (hM t) i).2.le⟩
      · ext (i | i) <;> rfl
    · rintro _ ⟨⟨a, b, s'⟩, ⟨hx, ⟨-, h₂⟩, hs⟩, rfl⟩
      obtain rfl : s' = s := hs
      obtain ⟨t, ht⟩ : φ (a, b, s') ∈ Set.range γ := hr ▸ hx
      refine ⟨t, ?_, ht⟩
      rw [Set.mem_ofPred_eq, ht]
      exact (h₂ (Fin.last e)).trans_eq hi_last
  rw [hγ.isCompact_iff, key]
  exact hc.image hφ

/-- The height has a critical point where the arc of an elementary minimum or maximum turns. -/
private theorem exists_turning {ε : ℤˣ} (h : IsExtremum ε σ) (s : ExtSimplex l) :
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1))) (t₀ : ℝ), ContDiff ℝ ∞ γ ∧
      Topology.IsEmbedding γ ∧ (∀ t, deriv γ t ≠ 0) ∧ Set.range γ = fibre σ.M s ∧
      deriv (fun u => γ u (Sum.inr (Fin.last e))) t₀ = 0 ∧
      StrictMonoOn (fun u => (ε : ℤ) * γ u (Sum.inr (Fin.last e))) (Set.Ici t₀) ∧
      StrictAntiOn (fun u => (ε : ℤ) * γ u (Sum.inr (Fin.last e))) (Set.Iic t₀) ∧
      ∀ t, (ε : ℤ) * γ t₀ (Sum.inr (Fin.last e)) ≤ (ε : ℤ) * γ t (Sum.inr (Fin.last e)) := by
  obtain ⟨γ, h₁, h₂, h₃, h₄, t₀, h₅, h₆⟩ := h s
  have h₇ (t : ℝ) : (ε : ℤ) * γ t₀ (Sum.inr (Fin.last e)) ≤
      (ε : ℤ) * γ t (Sum.inr (Fin.last e)) := by
    rcases le_total t₀ t with h | h
    exacts [h₆.monotoneOn Set.self_mem_Ici h h, h₅.antitoneOn h Set.self_mem_Iic h]
  refine ⟨γ, t₀, h₁, h₂, h₃, h₄, ?_, h₆, h₅, h₇⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => by simpa using h₇ t)
  · exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun t => by simpa using h₇ t)

/-- An arc whose height has exactly one critical point, where the second derivative of the height is
positive, is an elementary minimum; if the second derivative is negative it is an elementary
maximum. -/
theorem isExtremum_of_iteratedDeriv (ε : ℤˣ)
    (h : ∀ s, ∃ (γ : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1))) (t₀ : ℝ), ContDiff ℝ ∞ γ ∧
      Topology.IsEmbedding γ ∧ (∀ t, deriv γ t ≠ 0) ∧ Set.range γ = fibre σ.M s ∧
      (∀ t, deriv (fun u => γ u (Sum.inr (Fin.last e))) t = 0 ↔ t = t₀) ∧
      0 < (ε : ℤ) * iteratedDeriv 2 (fun u => γ u (Sum.inr (Fin.last e))) t₀) :
    IsExtremum ε σ := by
  intro s
  obtain ⟨γ, t₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h s
  have h₇ := contDiff_infty.1 (contDiff_euclidean.1 h₁ (Sum.inr (Fin.last e))) 2
  have hε : ((ε : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.ne_zero
  have h₈ : ContDiff ℝ 2 fun u => (ε : ℤ) * γ u (Sum.inr (Fin.last e)) := contDiff_const.mul h₇
  have h₉ : ∀ t, deriv (fun u => (ε : ℤ) * γ u (Sum.inr (Fin.last e))) t = 0 ↔ t = t₀ := fun t => by
    rw [deriv_const_mul_field, mul_eq_zero_iff_left hε, h₅]
  have h₁₀ : 0 < iteratedDeriv 2 (fun u => (ε : ℤ) * γ u (Sum.inr (Fin.last e))) t₀ := by
    rwa [iteratedDeriv_const_mul_field]
  exact ⟨γ, h₁, h₂, h₃, h₄, t₀, strictAntiOn_of_deriv_eq_zero_iff h₈ h₉ h₁₀,
    strictMonoOn_of_deriv_eq_zero_iff h₈ h₉ h₁₀⟩

/-- The lowest point of an elementary minimum that is cut twice in the last direction lies between
the two intervals. -/
private theorem lowest_mem_Ioo {σ : TangSimplex r e 1 (fun _ => 1) l} {s : ExtSimplex l}
    {γ : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1))} (hγ : ContDiff ℝ ∞ γ)
    (hd : ∀ t, deriv γ t ≠ 0) (hr : Set.range γ = fibre σ.M s) {t₀ : ℝ}
    (ht₀ : deriv (fun u => γ u (Sum.inr (Fin.last e))) t₀ = 0) :
    γ t₀ (Sum.inr (Fin.last e)) ∈
      Set.Ioo ((σ.I (Fin.last e)).b 0 s) ((σ.I (Fin.last e)).a 1 s) := by
  have hM : ((fun i => γ t₀ (Sum.inl i), fun j => γ t₀ (Sum.inr j), s) : Total r (e + 1) l) ∈ σ.M :=
    (hr ▸ Set.mem_range_self t₀ : γ t₀ ∈ fibre σ.M s)
  have hb := σ.subset_box _ hM (Fin.last e)
  exact ⟨lt_of_not_ge fun h => notMem_interval hγ hd hr ht₀ 0 ⟨hb.1.le, h⟩,
    lt_of_not_ge fun h => notMem_interval hγ hd hr ht₀ 1 ⟨h, hb.2.le⟩⟩

/-- An elementary minimum that is cut twice in the last direction has no end point at the bottom: it
lies above the first interval. -/
theorem lt_of_isExtremum_one {σ : TangSimplex r e 1 (fun _ => 1) l} (h : IsExtremum 1 σ)
    (s : ExtSimplex l) {v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + 1))} (hv : v ∈ fibre σ.M s) :
    (σ.I (Fin.last e)).b 0 s < v (Sum.inr (Fin.last e)) := by
  obtain ⟨γ, t₀, h₁, -, h₃, h₄, h₅, h₆⟩ := exists_turning h s
  simp only [Units.val_one, Int.cast_one, one_mul] at h₆
  rw [← h₄] at hv
  obtain ⟨t, rfl⟩ := hv
  exact (lowest_mem_Ioo h₁ h₃ h₄ h₅).1.trans_le (h₆.2.2 t)

/-- An elementary minimum that is cut twice in the last direction has two end points at the top: it
meets every level over the last interval exactly twice. -/
theorem encard_eq_two_of_isExtremum_one {σ : TangSimplex r e 1 (fun _ => 1) l}
    (h : IsExtremum 1 σ) (s : ExtSimplex l) {u : ℝ} (hu₁ : (σ.I (Fin.last e)).a 1 s ≤ u)
    (hu₂ : u < (σ.I (Fin.last e)).b 1 s) :
    {v ∈ fibre σ.M s | v (Sum.inr (Fin.last e)) = u}.encard = 2 := by
  obtain ⟨γ, t₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_turning h s
  simp only [Units.val_one, Int.cast_one, one_mul] at h₆
  have h₇ := encard_preimage_eq_two_of_isCompact (contDiff_euclidean.1 h₁ _).continuous h₆.1 h₆.2.1
    ((lowest_mem_Ioo h₁ h₃ h₄ h₅).2.trans_le hu₁) (isCompact_le h₂ h₄ h₆.2.2 hu₂)
  rw [← h₇, ← h₂.injective.encard_image]
  congr 1
  rw [← h₄]
  ext v
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, ht⟩

/-- No tangle is an elementary minimum and an elementary maximum. -/
theorem not_isExtremum_neg_one (h : IsExtremum 1 σ) : ¬ IsExtremum (-1) σ := by
  intro h'
  obtain ⟨γ, t₀, -, -, -, h₁, -, -, -, h₂⟩ := exists_turning h' (ExtSimplex.vertex 0)
  obtain ⟨δ, u₀, -, -, -, h₃, -, h₄, h₅, -⟩ := exists_turning h (ExtSimplex.vertex 0)
  simp only [Units.val_one, Int.cast_one, one_mul] at h₄ h₅
  have key (u : ℝ) : δ u (Sum.inr (Fin.last e)) ≤ γ t₀ (Sum.inr (Fin.last e)) := by
    obtain ⟨t, ht⟩ : δ u ∈ Set.range γ := h₁.symm ▸ h₃ ▸ Set.mem_range_self u
    simpa [ht] using h₂ t
  obtain ⟨u, hu⟩ : γ t₀ ∈ Set.range δ := h₃.symm ▸ h₁ ▸ Set.mem_range_self t₀
  rw [← hu] at key
  rcases le_total u₀ u with h | h
  · exact (key (u + 1)).not_gt (h₄ h (h.trans (by simp)) (lt_add_one u))
  · exact (key (u - 1)).not_gt (h₅ (le_trans (by simp) h) h (sub_one_lt u))

/-- A vertical strand is neither an elementary minimum nor an elementary maximum. -/
theorem not_isExtremum_point (ε : ℤˣ) : ¬ IsExtremum ε (TangSimplex.point r e 1 k l) := by
  intro h
  obtain ⟨γ, t₀, hγ, -, hd, hr, h₀, -⟩ := exists_turning h (ExtSimplex.vertex 0)
  refine hd t₀ ?_
  have hM : ∀ t, γ t ∈ fibre (TangSimplex.point r e 1 k l).M (ExtSimplex.vertex 0) := fun t =>
    hr ▸ Set.mem_range_self t
  have key : γ = fun t => γ t (Sum.inr (Fin.last e)) •
      EuclideanSpace.single (Sum.inr (Fin.last e) : Fin r ⊕ Fin (e + 1)) (1 : ℝ) := by
    funext t
    ext (i | i)
    · simpa using congrFun (hM t).1 i
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · refine ((hM t).2.1 i).trans ?_
        simp [Fin.castSucc_ne_last]
  rw [key, deriv_smul_const (((contDiff_euclidean.1 hγ _).differentiable (by norm_num)) t₀),
    h₀, zero_smul]

end Ends

end Published2.HigherTangle.Tests
