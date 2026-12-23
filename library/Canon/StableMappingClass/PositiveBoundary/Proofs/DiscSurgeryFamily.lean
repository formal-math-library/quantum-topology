import Canon.StableMappingClass.PositiveBoundary.Proofs.DiscSurgery

/-!
# The surgery on weighted discs gives a family of long manifolds

The two stages of the surgery on a disc agree at weight one half, so the members after surgery
glue over the closed sets of parameters on which the discs in the first stage are fixed.  As the
discs have bounded height, the result stays confined.

## Main definitions

* `StableMappingClass.PositiveBoundary.DiscFamily.comap`: the discs over other parameters.

## Main results

* `StableMappingClass.PositiveBoundary.DiscFamily.isFamily_surgery`
* `StableMappingClass.PositiveBoundary.DiscFamily.isMember_confinedClass_surgery`
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open scoped Topology

noncomputable section

namespace StableMappingClass.PositiveBoundary

open Profile

section Congr

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E} {ι κ : Type*}
  {R : E →L[ℝ] E} {φ : ι → E → E} {U : ι → Set E} {ψ : κ → E → E} {V : κ → Set E} {μ : Member D}

/-- Sheets with the same germs give the same member. -/
theorem sheetsMember_eq (h : ∀ i, ∀ e ∈ carrier μ, e ∈ U i → ∃ j, e ∈ V j ∧ φ i =ᶠ[𝓝 e] ψ j)
    (h' : ∀ j, ∀ e ∈ carrier μ, e ∈ V j → ∃ i, e ∈ U i ∧ ψ j =ᶠ[𝓝 e] φ i)
    (hU : ∀ i i', ∀ e ∈ carrier μ, e ∈ U i → e ∈ U i' → φ i e = φ i' e → i = i')
    (hV : ∀ j j', ∀ e ∈ carrier μ, e ∈ V j → e ∈ V j' → ψ j e = ψ j' e → j = j') :
    sheetsMember R φ U μ = sheetsMember R ψ V μ := by
  funext p
  by_cases hp : R p ∈ carrier μ ∧ ∃ i, R p ∈ U i ∧ p = R p + φ i (R p)
  · obtain ⟨hc, i, hi, hpi⟩ := hp
    obtain ⟨j, hj, hij⟩ := h i _ hc hi
    rw [sheetsMember_apply hi hpi fun hc k hk e => hU k i _ hc hk hi e,
      sheetsMember_apply hj (hij.eq_of_nhds ▸ hpi) fun hc k hk e => hV k j _ hc hk hj e,
      hij.fderiv_eq]
  · have h₁ : p ∉ carrier (sheetsMember R φ U μ) := fun hm => hp (mem_carrier_sheetsMember.1 hm)
    have h₂ : p ∉ carrier (sheetsMember R ψ V μ) := fun hm => by
      obtain ⟨hc, j, hj, hpj⟩ := mem_carrier_sheetsMember.1 hm
      obtain ⟨i, hi, hji⟩ := h' j _ hc hj
      exact hp ⟨hc, i, hi, hji.eq_of_nhds ▸ hpj⟩
    rw [eq_none_of_notMem h₁, eq_none_of_notMem h₂]

end Congr

variable {r d : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin (r + 1)))} {P P' : Type}
  [TopologicalSpace P] [TopologicalSpace P'] {v : P → Member D} {ι : Type} (X : SpareAxes r)

namespace DiscFamily

/-- The discs over other parameters. -/
def comap (K : DiscFamily v ι) (φ : C(P', P)) : DiscFamily (v ∘ φ) ι where
  weight x s := K.weight x (φ s)
  level x s := K.level x (φ s)
  valid x := φ ⁻¹' K.valid x
  dom x := {q | (q.1, φ q.2) ∈ K.dom x}
  radius x q := K.radius x (q.1, φ q.2)
  continuous_weight x := (K.continuous_weight x).comp φ.continuous
  weight_mem x _ := K.weight_mem x _
  weight_eq_zero x _ := K.weight_eq_zero x _
  continuous_level x := (K.continuous_level x).comp φ.continuous
  isOpen_dom x := (K.isOpen_dom x).preimage
    (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  isSmooth_radius x := (K.isSmooth_radius x).pullback φ.continuous
  radius_nonneg x _ hq := K.radius_nonneg x _ hq
  isClosed_core x := (K.isClosed_core x).preimage
    (continuous_fst.prodMk (φ.continuous.comp continuous_snd))
  disjoint x y q hq hx hy := K.disjoint x y (q.1, φ q.2) hq hx hy

variable {K : DiscFamily v ι} {A A' : Set ι} [Fintype ι] {e : EuclideanSpace ℝ (Fin (r + 1))}
  {s : P} {x : ι}

omit [Fintype ι] in
/-- At weight one half the terms of the two stages agree beyond radius `2`. -/
theorem terms_eq_of_two_lt {q : EuclideanSpace ℝ (Fin (r + 1)) × P}
    (hw : K.weight x q.2 = 1 / 2) (hd : q ∈ K.dom x) (hσ : 2 < K.radius x q) :
    K.riseTerm A x q = K.riseTerm A' x q ∧ K.sideTerm A x q = K.sideTerm A' x q := by
  have hz : ∀ B : Set ι, K.sideTerm B x q = 0 := fun B => by
    unfold sideTerm
    split_ifs
    · simp [lateSide, not_lt.2 hσ.le]
    · rfl
  have hr : ∀ B : Set ι, K.riseTerm B x q = earlyUp (1, 1, 2) (K.radius x q) (K.gap x q) :=
    fun B => by
      rw [riseTerm, if_pos hd, hw]
      split_ifs
      · rw [dipParam_half]
      · rw [joinParam_half, lateUp_half_of_ge hσ.le]
  exact ⟨(hr A).trans (hr A').symm, (hz A).trans (hz A').symm⟩

/-- At weight one half the inner cylinder of the second stage is the trough of the first. -/
theorem sheet_none_eq_some {q : EuclideanSpace ℝ (Fin (r + 1)) × P} (hA : K.IsStaged A)
    (hw : K.weight x q.2 = 1 / 2) (hx : x ∉ A) (hx' : x ∈ A') (hd : q ∈ K.dom x)
    (hσ : K.radius x q < 2) (hoff : ∀ y, y ≠ x → q ∉ K.core y) :
    K.sheet X A none q = K.sheet X A' (some x) q := by
  simp only [sheet]
  rw [Finset.sum_eq_single x (fun y _ hy => riseTerm_eq_zero hA (hoff y hy))
      fun h => absurd (Finset.mem_univ x) h,
    Finset.sum_eq_single x (fun y _ hy => sideTerm_eq_zero hA (hoff y hy))
      fun h => absurd (Finset.mem_univ x) h]
  simp only [riseTerm, sideTerm, troughAt, if_pos hd, if_neg hx, if_pos hx',
    if_pos (show q ∈ K.dom x ∧ x ∉ A from ⟨hd, hx⟩), hw, joinParam_half, troughParam_half,
    lateUp_half_of_lt hσ, lateSide, if_pos hσ, sub_zero]

omit [Fintype ι] in
/-- A disc in different stages of two stagings has weight one half. -/
theorem weight_eq_half (hA : K.IsStaged A) (hA' : K.IsStaged A') (h : ¬ (x ∈ A ↔ x ∈ A')) (s : P) :
    K.weight x s = 1 / 2 := by
  by_cases hx : x ∈ A
  · have hx' : x ∉ A' := fun h' => h (iff_of_true hx h')
    exact le_antisymm ((hA x s).1 hx) ((hA' x s).2 hx')
  · have hx' : x ∈ A' := by_contra fun h' => h (iff_of_false hx h')
    exact le_antisymm ((hA' x s).1 hx') ((hA x s).2 hx)

omit [Fintype ι] in
/-- The squared radius is continuous along a member at a point of its domain. -/
theorem continuousAt_radius (hx : (e, s) ∈ K.dom x) :
    ContinuousAt (fun e' => K.radius x (e', s)) e :=
  ((K.isSmooth_radius x).continuousOn.continuousAt ((K.isOpen_dom x).mem_nhds hx)).comp
    (f := fun e' => (e', s)) (x := e) (Continuous.prodMk_left s).continuousAt

/-- The germ of the main sheet of one staging is among those of another. -/
theorem exists_sheet_eventuallyEq_none (hA : K.IsStaged A) (hA' : K.IsStaged A')
    (he : (e, s) ∈ familyGraph v) (hi : (e, s) ∈ K.domain A none) :
    ∃ j, (e, s) ∈ K.domain A' j ∧
      (fun e => K.sheet X A none (e, s)) =ᶠ[𝓝 e] fun e => K.sheet X A' j (e, s) := by
  classical
  by_cases hinner : ∃ x, ¬ (x ∈ A ↔ x ∈ A') ∧ (e, s) ∈ K.core x ∧ K.radius x (e, s) < 2
  · obtain ⟨x, hxne, hxc, hσ⟩ := hinner
    have hw := weight_eq_half hA hA' hxne s
    have hcond := hi x hxc
    have hxA : x ∉ A := fun hx => by
      simp only [mainCond, if_pos hx, hw, dipParam_half] at hcond
      linarith
    have hxA' : x ∈ A' := by_contra fun h => hxne (iff_of_false hxA h)
    refine ⟨some x, ⟨hxc.1, ?_⟩, ?_⟩
    · simp only [mainCond, if_neg hxA] at hcond
      simp only [troughCond, if_pos hxA', hw, troughParam_half]
      exact ⟨one_pos, hcond.1, by linarith, Or.inr hσ.ne⟩
    · filter_upwards [((Continuous.prodMk_left s).tendsto e).eventually
        (eventually_core_only he hxc),
        (continuousAt_radius hxc.1).eventually (gt_mem_nhds hσ)] with e' he' hσ'
      exact sheet_none_eq_some X hA hw hxA hxA' he'.1 hσ' he'.2
  · simp only [not_exists, not_and, not_lt] at hinner
    have houter : ∀ x, ¬ (x ∈ A ↔ x ∈ A') → (e, s) ∈ K.core x → 2 < K.radius x (e, s) := by
      intro x hxne hxc
      have hcond := hi x hxc
      have hw := weight_eq_half hA hA' hxne s
      rcases (hinner x hxne hxc).lt_or_eq with h | h
      · exact h
      · by_cases hx : x ∈ A
        · simp only [mainCond, if_pos hx, hw, dipParam_half] at hcond
          exact hcond
        · simp only [mainCond, if_neg hx, hw, joinParam_half] at hcond
          simp [← h] at hcond
    refine ⟨none, fun x hxc => ?_, ?_⟩
    · by_cases hxne : x ∈ A ↔ x ∈ A'
      · simpa [mainCond, hxne] using hi x hxc
      · have hσ := houter x hxne hxc
        unfold mainCond
        split_ifs
        · rw [weight_eq_half hA hA' hxne s, dipParam_half]
          exact hσ
        · exact ⟨by linarith, Or.inl hσ.ne'⟩
    · have hterm : ∀ x, ∀ᶠ e' in 𝓝 e, K.riseTerm A x (e', s) = K.riseTerm A' x (e', s) ∧
          K.sideTerm A x (e', s) = K.sideTerm A' x (e', s) := fun x => by
        by_cases hxne : x ∈ A ↔ x ∈ A'
        · exact Eventually.of_forall fun e' => by simp [riseTerm, sideTerm, hxne]
        have hw := weight_eq_half hA hA' hxne s
        by_cases hxc : (e, s) ∈ K.core x
        · filter_upwards [(continuousAt_radius hxc.1).eventually (lt_mem_nhds (houter x hxne hxc)),
            ((K.isOpen_dom x).preimage (Continuous.prodMk_left s)).mem_nhds hxc.1] with e' hσ hd
          exact terms_eq_of_two_lt hw hd hσ
        · filter_upwards [((K.isClosed_core x).isOpen_compl.preimage
            (Continuous.prodMk_left s)).mem_nhds hxc] with e' hc
          exact ⟨by rw [riseTerm_eq_zero hA hc, riseTerm_eq_zero hA' hc],
            by rw [sideTerm_eq_zero hA hc, sideTerm_eq_zero hA' hc]⟩
      filter_upwards [eventually_all.2 hterm] with e' h
      simp only [sheet]
      rw [Finset.sum_congr rfl fun x _ => (h x).1, Finset.sum_congr rfl fun x _ => (h x).2]

/-- The germ of a trough of one staging is among those of another. -/
theorem exists_sheet_eventuallyEq_some (hA : K.IsStaged A) (hA' : K.IsStaged A')
    (he : (e, s) ∈ familyGraph v) (hi : (e, s) ∈ K.domain A (some x)) :
    ∃ j, (e, s) ∈ K.domain A' j ∧
      (fun e => K.sheet X A (some x) (e, s)) =ᶠ[𝓝 e] fun e => K.sheet X A' j (e, s) := by
  classical
  by_cases hxne : x ∈ A ↔ x ∈ A'
  · refine ⟨some x, ⟨hi.1, by simpa [troughCond, hxne] using hi.2⟩,
      Eventually.of_forall fun e' => ?_⟩
    simp [sheet, troughAt, hxne]
  have hw := weight_eq_half hA hA' hxne s
  have hb : ∀ B : Set ι, K.troughAt B x s = 1 := fun B => by
    unfold troughAt
    split_ifs
    · rw [hw, troughParam_half]
    · rfl
  obtain ⟨-, -, h₁, h₃, h₂⟩ := troughAt_spec hi.2
  rw [hb A, sub_self, zero_add] at h₂
  have hne : K.radius x (e, s) ≠ 2 := fun h => by simp [h] at h₂
  rcases hne.lt_or_gt with hlt | hgt
  · have hxA : x ∈ A := by_contra fun h => by
      have := hi.2
      simp only [troughCond, if_neg h] at this
      linarith [this.1]
    have hxA' : x ∉ A' := fun h => hxne (iff_of_true hxA h)
    have hxc := core_of_troughCond hA hi.1 hi.2
    refine ⟨none, fun y hy => ?_, ?_⟩
    · obtain rfl := eq_of_core he hy hxc
      simp only [mainCond, if_neg hxA']
      exact ⟨h₁, Or.inl hne⟩
    · filter_upwards [((Continuous.prodMk_left s).tendsto e).eventually
        (eventually_core_only he hxc),
        (continuousAt_radius hxc.1).eventually (gt_mem_nhds hlt)] with e' he' hσ'
      exact (sheet_none_eq_some X hA' hw hxA' hxA he'.1 hσ' he'.2).symm
  · refine ⟨some x, ⟨hi.1, ?_⟩, Eventually.of_forall fun e' => ?_⟩
    · unfold troughCond
      split_ifs
      · rw [hw, troughParam_half]
        exact ⟨one_pos, h₁, h₃, Or.inr hne⟩
      · exact ⟨hgt, h₃⟩
    · simp only [sheet, hb]

/-- The germs of the sheets of one staging are among those of another. -/
theorem exists_sheet_eventuallyEq (hA : K.IsStaged A) (hA' : K.IsStaged A') (i : Option ι)
    (he : (e, s) ∈ familyGraph v) (hi : (e, s) ∈ K.domain A i) :
    ∃ j, (e, s) ∈ K.domain A' j ∧
      (fun e => K.sheet X A i (e, s)) =ᶠ[𝓝 e] fun e => K.sheet X A' j (e, s) := by
  cases i with
  | none => exact exists_sheet_eventuallyEq_none X hA hA' he hi
  | some x => exact exists_sheet_eventuallyEq_some X hA hA' he hi

/-- **The stages agree**: two stagings of the same weights give the same members. -/
theorem surgeryWith_eq (hA : K.IsStaged A) (hA' : K.IsStaged A') (s : P) :
    K.surgeryWith X A s = K.surgeryWith X A' s :=
  sheetsMember_eq (fun i _ he hi => exists_sheet_eventuallyEq X hA hA' i he hi)
    (fun i _ he hi => exists_sheet_eventuallyEq X hA' hA i he hi)
    (fun i j e he hi hj h => sheet_disjoint X hA i j (e, s) he hi hj h)
    fun i j e he hi hj h => sheet_disjoint X hA' i j (e, s) he hi hj h

omit [Fintype ι] in
/-- Over one parameter the discs of weight at most one half may be in the first stage. -/
theorem isStaged_at (s : P) :
    (K.comap (ContinuousMap.const PUnit.{1} s)).IsStaged {x | K.weight x s ≤ 1 / 2} :=
  fun _ _ => ⟨fun h => h, fun h => (not_le.1 h).le⟩

/-- Surgery commutes with changing the parameters. -/
theorem surgeryWith_comap (φ : C(P', P)) (A : Set ι) (t : P') :
    (K.comap φ).surgeryWith X A t = K.surgeryWith X A (φ t) := by
  have h₁ : (fun i e => (K.comap φ).sheet X A i (e, t)) =
      fun i e => K.sheet X A i (e, φ t) := funext fun i => by cases i <;> rfl
  have h₂ : (fun i => {e | (e, t) ∈ (K.comap φ).domain A i}) =
      fun i => {e | (e, φ t) ∈ K.domain A i} := funext fun i => by cases i <;> rfl
  simp only [surgeryWith, sheetsFamily, h₁, h₂, Function.comp_apply]

/-- The member after surgery is the member of any staging compatible with the weights there. -/
theorem surgery_eq_surgeryWith
    (h : ∀ x, (x ∈ A → K.weight x s ≤ 1 / 2) ∧ (x ∉ A → 1 / 2 ≤ K.weight x s)) :
    K.surgery X s = K.surgeryWith X A s := by
  have e := surgeryWith_eq (K := K.comap (ContinuousMap.const PUnit.{1} s)) X (isStaged_at s)
    (fun x _ => h x) PUnit.unit
  rwa [surgeryWith_comap, surgeryWith_comap] at e

/-- **Surgery keeps families.** -/
theorem isFamily_surgery (hv : IsFamily D d univ v)
    (hfix : ∀ s, ∀ e ∈ carrier (v s), X.proj e = e) : IsFamily D d univ (K.surgery X) := by
  classical
  let C : Set ι → Set P := fun A => ⋂ x,
    if x ∈ A then {s | K.weight x s ≤ 1 / 2} else {s | 1 / 2 ≤ K.weight x s}
  have hC : ∀ A, IsClosed (C A) := fun A => isClosed_iInter fun x => by
    split_ifs
    · exact isClosed_le (K.continuous_weight x) continuous_const
    · exact isClosed_le continuous_const (K.continuous_weight x)
  have hmem : ∀ A, ∀ s ∈ C A, ∀ x,
      (x ∈ A → K.weight x s ≤ 1 / 2) ∧ (x ∉ A → 1 / 2 ≤ K.weight x s) := fun A s hs x => by
    have hx := mem_iInter.1 hs x
    exact ⟨fun h => by rwa [if_pos h] at hx, fun h => by rwa [if_neg h] at hx⟩
  refine IsFamily.of_closedCover C hC (fun s => ⟨{x | K.weight x s ≤ 1 / 2}, mem_iInter.2 fun x =>
    ?_⟩) fun A => ?_
  · split_ifs with h
    · exact h
    · exact (not_le.1 (show ¬ K.weight x s ≤ 1 / 2 from h)).le
  let φ : C(C A, P) := ⟨Subtype.val, continuous_subtype_val⟩
  have hst : (K.comap φ).IsStaged A := fun x s => hmem A s.1 s.2 x
  have h := ((isSheets X hst fun s => hfix _).isFamily (hv.comp φ))
  have e : (fun s : C A => K.surgery X s) = (K.comap φ).surgeryWith X A :=
    funext fun s => (surgery_eq_surgeryWith X (hmem A s.1 s.2)).trans
      (surgeryWith_comap X φ A s).symm
  exact e ▸ h

/-- The points after surgery are moves of points of the member. -/
theorem exists_of_mem_surgery {p : EuclideanSpace ℝ (Fin (r + 1))}
    (hp : p ∈ carrier (K.surgery X s)) :
    ∃ a b, X.proj p ∈ carrier (v s) ∧ p = X.proj p + X.move a b ∧ |b| ≤ 1 ∧
      (a = 0 ∨ ∃ x, (X.proj p, s) ∈ K.core x) := by
  classical
  set A : Set ι := {x | K.weight x s ≤ 1 / 2}
  set K' := K.comap (ContinuousMap.const PUnit.{1} s)
  have hA : K'.IsStaged A := isStaged_at s
  obtain ⟨hc, i, hi, he⟩ := mem_carrier_sheetsMember.1
    (show p ∈ carrier (K'.surgeryWith X A PUnit.unit) by rw [surgeryWith_comap]; exact hp)
  have hgraph : (X.proj p, PUnit.unit) ∈ familyGraph (v ∘ ContinuousMap.const PUnit.{1} s) := hc
  rcases i with _ | x
  · by_cases hcore : ∃ x, (X.proj p, PUnit.unit.{1}) ∈ K'.core x
    · obtain ⟨x, hx⟩ := hcore
      refine ⟨K'.riseTerm A x (X.proj p, PUnit.unit), K'.sideTerm A x (X.proj p, PUnit.unit), hc,
        ?_, ?_, Or.inr ⟨x, hx⟩⟩
      · rw [← sum_sideTerm hA hgraph hx, ← sum_riseTerm hA hgraph hx]
        exact he
      · unfold sideTerm lateSide
        split_ifs <;> try simp
        rw [abs_le]
        constructor <;>
          linarith [(clamp_mem (4 * K'.weight x PUnit.unit - 2)).1,
            (clamp_mem (4 * K'.weight x PUnit.unit - 2)).2,
            show (joinParam (K'.weight x PUnit.unit)).1 = clamp (4 * K'.weight x PUnit.unit - 2)
              from rfl]
    · rw [not_exists] at hcore
      refine ⟨0, 0, hc, he.trans ?_, by simp, Or.inl rfl⟩
      simp only [sheet]
      rw [Finset.sum_eq_zero fun x _ => riseTerm_eq_zero (K := K') hA (hcore x),
        Finset.sum_eq_zero fun x _ => sideTerm_eq_zero (K := K') hA (hcore x)]
  · exact ⟨_, 1, hc, he, by simp, Or.inr ⟨x, core_of_troughCond (K := K') hA hi.1 hi.2⟩⟩

/-- **Surgery keeps long manifolds** when the discs have bounded height. -/
theorem isMember_confinedClass_surgery (hv : (confinedClass D d 1).IsMember v)
    (hfix : ∀ s, ∀ e ∈ carrier (v s), X.proj e = e) {H : ℝ}
    (hH : ∀ x, ∀ q ∈ familyGraph v, q ∈ K.core x → |q.1 0| ≤ H) :
    (confinedClass D d 1).IsMember (K.surgery X) := by
  refine ⟨isFamily_surgery X hv.1 hfix, fun s₀ R => ?_⟩
  obtain ⟨C, hC⟩ := hv.2 s₀ (max R H)
  refine ⟨C + ((|R| + |H|) * ‖X.rise‖ + ‖X.side‖), hC.mono fun s hs p hp hR i hi => ?_⟩
  obtain ⟨a, b, hc, he, hb, ha⟩ := exists_of_mem_surgery X hp
  set e := X.proj p
  have hp0 : p 0 = e 0 + a := by
    conv_lhs => rw [he]
    simp [X.move_zero_apply]
  have hR0 : |p 0| ≤ R := hR 0 (by simp)
  have he0 : |e 0| ≤ max R H ∧ |a| ≤ |R| + |H| := by
    rcases ha with rfl | ⟨x, hx⟩
    · rw [add_zero] at hp0
      exact ⟨(hp0 ▸ hR0).trans (le_max_left _ _),
        by simpa using add_nonneg (abs_nonneg R) (abs_nonneg H)⟩
    · have he := hH x (e, s) hc hx
      refine ⟨he.trans (le_max_right _ _), ?_⟩
      have : a = p 0 - e 0 := by rw [hp0]; ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add (hR0.trans (le_abs_self R))
        (he.trans (le_abs_self H)))
  have hei : |e i| ≤ C := hs e hc (fun j hj => by
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
    exact he0.1) i hi
  have hm : |X.move a b i| ≤ (|R| + |H|) * ‖X.rise‖ + ‖X.side‖ := by
    refine ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (X.move a b) i)).trans ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right he0.2 (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hb
  have hpi : p i = e i + X.move a b i := by
    conv_lhs => rw [he]
    simp
  rw [hpi]
  exact (abs_add_le _ _).trans (add_le_add hei hm)

end DiscFamily

end StableMappingClass.PositiveBoundary
