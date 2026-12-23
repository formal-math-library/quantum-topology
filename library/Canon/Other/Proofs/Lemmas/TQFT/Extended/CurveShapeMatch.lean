import Canon.Other.Proofs.Lemmas.TQFT.Extended.CurveMatch
import Canon.Other.Proofs.Lemmas.TQFT.Extended.CurveShape

/-!
# Bordisms of one shape have matching curves

If two bordisms between the same objects join the ends in the same pairs and their circles
correspond with the same signs, then their curves match: arcs at equal times, circles by a linear
change of time. The matched map moves each line over an end along itself by a constant.

## Main definitions

* `MooreBordism.IsPartner`: matched curves on corresponding components.

## Main results

* `MooreBordism.exists_curveMatch`: bordisms of one shape have matching curves.
* `MooreBordism.CurveMatch.exists_shift_source`, `MooreBordism.CurveMatch.exists_shift_target`:
  the matched map moves each line over an end by a constant.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

namespace MooreBordism

/-- The signs on a cylinder do not depend on the time. -/
theorem hasSign_cylinder_move (Z : BordismPoints ε) {s t : ℝ} {u : BordismAmbient}
    {v : Fin 1 → ℝ × BordismAmbient} {a : ε}
    (h : Z.toSubmanifold.cylinder.HasSign (s, u) v a) :
    Z.toSubmanifold.cylinder.HasSign (t, u) v a := by
  rw [← Z.toSubmanifold.hasSign_translate_cylinder (t - s),
    SignedSubmanifold.hasSign_translate]
  simpa using h

variable {M N : MooreBordism X Y} {γ δ : ℝ → ℝ × BordismAmbient} {α : ℝ → ℝ}

/-- Two periodic times of a curve with least period differ by multiples of it. -/
theorem eq_iff_of_periodic {T : ℝ} (hT : 0 < T) (hper : Periodic γ T) (hinj : InjOn γ (Ico 0 T))
    (s t : ℝ) : γ s = γ t ↔ ∃ n : ℤ, t = s + n * T := by
  constructor
  · intro h
    have hmem : ∀ x, toIcoMod hT 0 x ∈ Ico (0 : ℝ) T := fun x ↦ by
      simpa using toIcoMod_mem_Ico hT 0 x
    have hval : ∀ x, γ (toIcoMod hT 0 x) = γ x := fun x ↦ by
      rw [← self_sub_toIcoDiv_zsmul hT 0 x]
      exact hper.sub_zsmul_eq _
    have := hinj (hmem s) (hmem t) (by rw [hval, hval, h])
    rw [← self_sub_toIcoDiv_zsmul hT 0 s, ← self_sub_toIcoDiv_zsmul hT 0 t, zsmul_eq_mul,
      zsmul_eq_mul] at this
    exact ⟨toIcoDiv hT 0 t - toIcoDiv hT 0 s, by push_cast; linarith⟩
  · rintro ⟨n, rfl⟩
    exact ((hper.int_mul n) s).symm

/-- A curve whose image is a circle has a least period. -/
theorem IsCurve.periodic_of_mem_circles (hγ : M.IsCurve γ) (hC : range γ ∈ M.circles) :
    ∃ T > 0, Periodic γ T ∧ InjOn γ (Ico 0 T) := by
  rcases IsUnitCurve.periodic_or_injective (M.toSubmanifold.isSubmanifold.image_equiv _) hγ with
    hi | ⟨T, hT, hper, hinj⟩
  · obtain ⟨ρ, P, hρ, hP, hperρ, hr⟩ := hC
    have hK : IsCompact (range γ) := by
      rw [← hr, ← hperρ.image_Icc hP 0]
      exact isCompact_Icc.image hρ.contDiff.continuous
    obtain ⟨t, ht⟩ :=
      (((hγ.tendsto_cocompact (Injective.of_comp hi)).mono_left atTop_le_cocompact).eventually
        hK.compl_mem_cocompact).exists
    exact absurd (mem_range_self t) ht
  · exact ⟨T, hT, fun s ↦ timeSpaceEquiv.injective (hper s),
      fun a ha b hb hab ↦ hinj ha hb (congrArg timeSpaceEquiv hab)⟩

/-- Where two arcs run out over one end, the velocities have a common sign. -/
theorem exists_sign_of_endsAt {z : BordismAmbient ⊕ BordismAmbient} (hγ : M.IsCurve γ)
    (h : EndsAt γ z) (h' : EndsAt δ z) :
    ∃ t a, M.toSubmanifold.HasSign (γ t) (fun _ ↦ deriv γ t) a ∧
      N.toSubmanifold.HasSign (δ t) (fun _ ↦ deriv δ t) a := by
  rcases z with x | y <;> obtain ⟨c, hc⟩ := h <;> obtain ⟨d, hd⟩ := h' <;>
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.and hd)
  · set t := max T (max c d) + 1
    have hv : ∀ (ρ : ℝ → ℝ × BordismAmbient) (k : ℝ), (∀ s ≥ T, ρ s = (k - s, x)) →
        deriv ρ t = (-1, 0) := fun ρ k hρ ↦ by
      have h1 : HasDerivAt (fun s ↦ (k - s, x)) ((-1, 0) : ℝ × BordismAmbient) t :=
        ((hasDerivAt_id t).const_sub k).prodMk (hasDerivAt_const t x)
      exact (h1.congr_of_eventuallyEq (eventuallyEq_of_mem
        (Ioi_mem_nhds (show T < t by linarith [le_max_left T (max c d)]))
        fun s hs ↦ hρ s (mem_Ioi.1 hs).le)).deriv
    have hTt : T ≤ t := by linarith [le_max_left T (max c d)]
    have h₁ := hv γ c fun s hs ↦ (hT s hs).1
    have h₂ := hv δ d fun s hs ↦ (hT s hs).2
    obtain ⟨a, ha, -⟩ := M.toSubmanifold.existsUnique_hasSign
      (SignedSubmanifold.isTangentFrame_velocity (hγ.contDiff.differentiable (by simp)) hγ.mem
        (CurveMatch.deriv_source_ne_zero hγ) t)
    refine ⟨t, a, ha, ?_⟩
    rw [h₁, (hT t hTt).1] at ha
    rw [h₂, (hT t hTt).2]
    have hc0 : c - t ≤ 0 ∧ d - t ≤ 0 := by
      constructor <;> linarith [le_max_right T (max c d), le_max_left c d, le_max_right c d]
    exact ((N.mem_iff_of_neg hc0.2).2 _ _).2
      (hasSign_cylinder_move X (((M.mem_iff_of_neg hc0.1).2 _ _).1 ha))
  · set t := max T (max (M.length - c) (N.length - d)) + 1
    have hv : ∀ (ρ : ℝ → ℝ × BordismAmbient) (k : ℝ), (∀ s ≥ T, ρ s = (s + k, y)) →
        deriv ρ t = (1, 0) := fun ρ k hρ ↦ by
      have h1 : HasDerivAt (fun s ↦ (s + k, y)) ((1, 0) : ℝ × BordismAmbient) t :=
        ((hasDerivAt_id t).add_const k).prodMk (hasDerivAt_const t y)
      exact (h1.congr_of_eventuallyEq (eventuallyEq_of_mem
        (Ioi_mem_nhds (show T < t by linarith [le_max_left T (max (M.length - c) (N.length - d))]))
        fun s hs ↦ hρ s (mem_Ioi.1 hs).le)).deriv
    have hTt : T ≤ t := by linarith [le_max_left T (max (M.length - c) (N.length - d))]
    have h₁ := hv γ c fun s hs ↦ (hT s hs).1
    have h₂ := hv δ d fun s hs ↦ (hT s hs).2
    obtain ⟨a, ha, -⟩ := M.toSubmanifold.existsUnique_hasSign
      (SignedSubmanifold.isTangentFrame_velocity (hγ.contDiff.differentiable (by simp)) hγ.mem
        (CurveMatch.deriv_source_ne_zero hγ) t)
    refine ⟨t, a, ha, ?_⟩
    rw [h₁, (hT t hTt).1] at ha
    rw [h₂, (hT t hTt).2]
    have hc0 : M.length ≤ t + c ∧ N.length ≤ t + d := by
      constructor <;> linarith [le_max_right T (max (M.length - c) (N.length - d)),
        le_max_left (M.length - c) (N.length - d), le_max_right (M.length - c) (N.length - d)]
    exact ((N.mem_iff_of_length_le hc0.2).2 _ _).2
      (hasSign_cylinder_move Y (((M.mem_iff_of_length_le hc0.1).2 _ _).1 ha))

variable (M N) in
/-- Matched curves on corresponding components: arcs with the same ends at equal times, or
corresponding circles. -/
def IsPartner (e : M.circles ≃ N.circles) (γ δ : ℝ → ℝ × BordismAmbient) (α : ℝ → ℝ) : Prop :=
  M.IsCurve γ ∧ N.IsCurve δ ∧ ContDiff ℝ ∞ α ∧ (∀ t, deriv α t ≠ 0) ∧ Surjective α ∧
    (∀ s t, γ s = γ t ↔ δ (α s) = δ (α t)) ∧
    (∃ t a, M.toSubmanifold.HasSign (γ t) (fun _ ↦ deriv γ t) a ∧
      N.toSubmanifold.HasSign (δ (α t)) (fun _ ↦ deriv (fun x ↦ δ (α x)) t) a) ∧
    ((∃ z z', EndsAt γ z ∧ EndsAt (fun t ↦ γ (-t)) z' ∧ EndsAt δ z ∧
        EndsAt (fun t ↦ δ (-t)) z' ∧ α = id) ∨
      ∃ C : M.circles, range γ = C ∧ range δ = e C)

/-- Every component of `M` carries matched curves. -/
theorem exists_isPartner (h : ∀ z z', M.Linked z z' → N.Linked z z') (e : M.circles ≃ N.circles)
    (he : ∀ (C : M.circles) a, M.HasCircleSign C a → N.HasCircleSign (e C) a)
    {p : ℝ × BordismAmbient} (hp : p ∈ M.toSubmanifold.carrier) :
    ∃ γ δ α, IsPartner M N e γ δ α ∧
      range γ = connectedComponentIn M.toSubmanifold.carrier p := by
  rcases M.mem_circles_or_linked hp with hC | ⟨z, z', hl, hzp⟩
  · obtain ⟨γ, hγ, hγ0, hr, -⟩ := exists_isCurve hp
    obtain ⟨T, hT, hper, hinj⟩ := hγ.periodic_of_mem_circles (hr ▸ hC)
    obtain ⟨a, ha, -⟩ := M.toSubmanifold.existsUnique_hasSign
      (SignedSubmanifold.isTangentFrame_velocity (hγ.contDiff.differentiable (by simp)) hγ.mem
        (CurveMatch.deriv_source_ne_zero hγ) 0)
    obtain ⟨δ, hδ, hrδ, hb⟩ := he ⟨_, hC⟩ a ⟨γ, hγ, hr, ha⟩
    obtain ⟨T', hT', hper', hinj'⟩ := hδ.periodic_of_mem_circles (hrδ ▸ (e ⟨_, hC⟩).2)
    have hk : 0 < T' / T := div_pos hT' hT
    have hd : ∀ x, HasDerivAt (fun t ↦ T' / T * t) (T' / T) x := fun x ↦ by
      simpa using (hasDerivAt_id x).const_mul (T' / T)
    refine ⟨γ, δ, fun t ↦ T' / T * t, ⟨hγ, hδ, by fun_prop,
      fun t ↦ by rw [(hd t).deriv]; exact hk.ne', fun y ↦ ⟨y / (T' / T), by field_simp⟩,
      fun s t ↦ ?_, ⟨0, a, ha, ?_⟩, Or.inr ⟨⟨_, hC⟩, hr, hrδ⟩⟩, hr⟩
    · rw [eq_iff_of_periodic hT hper hinj, eq_iff_of_periodic hT' hper' hinj']
      refine exists_congr fun n ↦ ⟨fun hn ↦ by rw [hn]; field_simp, fun hn ↦ ?_⟩
      field_simp at hn
      linarith
    · have hρ : HasDerivAt (fun x ↦ δ (T' / T * x)) ((T' / T) • deriv δ (T' / T * 0)) 0 :=
        (hδ.contDiff.differentiable (by simp) _).hasDerivAt.scomp 0 (hd 0)
      rw [hρ.deriv]
      simp only [mul_zero]
      have hdet : (Matrix.diagonal fun _ : Fin 1 ↦ T' / T).det = T' / T := by simp
      have hA := N.toSubmanifold.hasSign_of_det_pos hb (hdet.symm ▸ hk)
      convert hA using 1
      funext i
      simp [frameComb, Fin.fin_one_eq_zero i]
  · obtain ⟨γ, hγ, h₁, h₂⟩ := hl
    obtain ⟨δ, hδ, k₁, k₂⟩ := h z z' ⟨γ, hγ, h₁, h₂⟩
    obtain ⟨t, ht⟩ := (h₁.isEnd hγ).2.2
    refine ⟨γ, δ, id, ⟨hγ, hδ, contDiff_id, fun t ↦ by simp, surjective_id, fun s t ↦ ?_, ?_,
      Or.inl ⟨z, z', h₁, h₂, k₁, k₂, rfl⟩⟩, ?_⟩
    · exact (h₁.isEnd hγ).1.eq_iff.trans (k₁.isEnd hδ).1.eq_iff.symm
    · exact exists_sign_of_endsAt hγ h₁ k₁
    · rw [hγ.range_eq_connectedComponentIn t, ht, ← connectedComponentIn_eq hzp]

/-- Partners of arcs end at the same ends at equal times. -/
theorem IsPartner.endsAt {e : M.circles ≃ N.circles} (hp : IsPartner M N e γ δ α)
    {w : BordismAmbient ⊕ BordismAmbient} :
    (EndsAt γ w → EndsAt δ w ∧ α = id) ∧
      (EndsAt (fun t ↦ γ (-t)) w → EndsAt (fun t ↦ δ (-t)) w ∧ α = id) := by
  obtain ⟨hγ, -, -, -, -, -, -, ⟨z, z', h₁, h₂, k₁, k₂, hα⟩ | ⟨C, hC, -⟩⟩ := hp
  · exact ⟨fun h ↦ ⟨h₁.unique h ▸ k₁, hα⟩, fun h ↦ ⟨h₂.unique h ▸ k₂, hα⟩⟩
  · obtain ⟨T, hT, hper, -⟩ := hγ.periodic_of_mem_circles (hC ▸ C.2)
    have hno : γ T = γ 0 := by simpa using hper 0
    constructor <;> intro h
    · exact absurd ((h.isEnd hγ).1 hno) hT.ne'
    · exact absurd ((h.isEnd hγ.comp_neg).1 (a₁ := -T) (a₂ := 0) (by simpa using hno))
        (neg_ne_zero.2 hT.ne')

/-- Partners pass through the times of the same ends. -/
theorem IsPartner.endPoint_mem {e : M.circles ≃ N.circles} (hp : IsPartner M N e γ δ α)
    {w : BordismAmbient ⊕ BordismAmbient} (hw : M.endPoint w ∈ range γ) :
    N.endPoint w ∈ range δ := by
  rcases hp.1.endsAt_or hw with h | h
  · exact ((hp.endsAt.1 h).1.isEnd hp.2.1).2.2
  · exact range_comp_neg δ ▸ ((hp.endsAt.2 h).1.isEnd hp.2.1.comp_neg).2.2

/-- Curves through one point have one image. -/
theorem IsCurve.range_eq_of_mem (hγ : M.IsCurve γ) (hδ : M.IsCurve δ) {p : ℝ × BordismAmbient}
    (h : p ∈ range γ) (h' : p ∈ range δ) : range γ = range δ := by
  obtain ⟨⟨t, rfl⟩, s, hs⟩ := h, h'
  rw [hγ.range_eq_connectedComponentIn t, hδ.range_eq_connectedComponentIn s, hs]

/-- Partners of one image come from one component. -/
theorem IsPartner.range_eq {e : M.circles ≃ N.circles} {γ' δ' : ℝ → ℝ × BordismAmbient}
    {α' : ℝ → ℝ} (hp : IsPartner M N e γ δ α) (hp' : IsPartner M N e γ' δ' α')
    (h : range δ = range δ') : range γ = range γ' := by
  obtain ⟨hγ, hδ, -, -, -, -, -, hk⟩ := hp
  obtain ⟨hγ', hδ', -, -, -, -, -, hk'⟩ := hp'
  have harc : ∀ {ρ : ℝ → ℝ × BordismAmbient} {C : N.circles} {z}, N.IsCurve ρ → EndsAt ρ z →
      range ρ = (C : Set _) → False := fun {ρ C z} hρ hz hr ↦ by
    obtain ⟨T, hT, hper, -⟩ := hρ.periodic_of_mem_circles (hr ▸ C.2)
    exact hT.ne' ((hz.isEnd hρ).1 (by simpa using hper 0))
  rcases hk with ⟨z, z', h₁, h₂, k₁, -, -⟩ | ⟨C, hC, hC'⟩ <;>
    rcases hk' with ⟨w, w', l₁, l₂, m₁, m₂, -⟩ | ⟨D, hD, hD'⟩
  · have hz : N.endPoint z ∈ range δ' := h ▸ (k₁.isEnd hδ).2.2
    refine hγ.range_eq_of_mem hγ' (h₁.isEnd hγ).2.2 ?_
    rcases hδ'.endsAt_or hz with q | q
    · exact m₁.unique q ▸ (l₁.isEnd hγ').2.2
    · exact m₂.unique q ▸ range_comp_neg γ' ▸ (l₂.isEnd hγ'.comp_neg).2.2
  · exact (harc hδ k₁ (h.trans hD')).elim
  · exact (harc hδ' m₁ (h.symm.trans hC')).elim
  · rw [hC, hD]
    exact congrArg Subtype.val (e.injective (Subtype.ext (hC'.symm.trans (h.trans hD'))))

/-- Bordisms of one shape have matching curves, with equal times on arcs. -/
theorem exists_curveMatch (h : ∀ z z', M.Linked z z' → N.Linked z z') (e : M.circles ≃ N.circles)
    (he : ∀ (C : M.circles) a, M.HasCircleSign C a → N.HasCircleSign (e C) a) :
    ∃ m : CurveMatch M N {C // C ∈ connectedComponentIn M.toSubmanifold.carrier ''
      M.toSubmanifold.carrier}, ∀ i, IsPartner M N e (m.source i) (m.target i) (m.time i) := by
  have hex : ∀ i : {C // C ∈ connectedComponentIn M.toSubmanifold.carrier ''
      M.toSubmanifold.carrier}, ∃ γ δ α, IsPartner M N e γ δ α ∧ range γ = i.1 := fun i ↦ by
    obtain ⟨p, hp, hpi⟩ := i.2
    obtain ⟨γ, δ, α, hP, hr⟩ := exists_isPartner h e he hp
    exact ⟨γ, δ, α, hP, hr.trans hpi⟩
  choose g d a hP hr using hex
  have hmem : ∀ p (hp : p ∈ M.toSubmanifold.carrier),
      p ∈ range (g ⟨_, mem_image_of_mem _ hp⟩) := fun p hp ↦ by
    rw [hr]
    exact mem_connectedComponentIn hp
  have heq : ∀ i j, range (d i) = range (d j) → i = j := fun i j hij ↦
    Subtype.ext ((hr i).symm.trans (((hP i).range_eq (hP j) hij).trans (hr j)))
  refine ⟨{ source := g
            target := d
            time := a
            isCurve_source := fun i ↦ (hP i).1
            isCurve_target := fun i ↦ (hP i).2.1
            contDiff_time := fun i ↦ (hP i).2.2.1
            deriv_time_ne_zero := fun i ↦ (hP i).2.2.2.1
            surjective_time := fun i ↦ (hP i).2.2.2.2.1
            exists_source := fun p hp ↦ ⟨_, hmem p hp⟩
            exists_target := ?_
            eq_iff := ?_
            exists_sign := fun i ↦ (hP i).2.2.2.2.2.2.1 }, hP⟩
  · intro q hq
    suffices ∃ i, q ∈ range (d i) by
      obtain ⟨i, t, ht⟩ := this
      exact ⟨i, t, ht⟩
    rcases N.mem_circles_or_linked hq with hC | ⟨z, z', hl, hzq⟩
    · obtain ⟨C, hC'⟩ := e.surjective ⟨_, hC⟩
      obtain ⟨ρ, T, hρ, -, -, hρC⟩ := C.2
      refine ⟨⟨_, mem_image_of_mem _ (hρ.mem 0)⟩, ?_⟩
      set i : {C // C ∈ connectedComponentIn M.toSubmanifold.carrier ''
        M.toSubmanifold.carrier} := ⟨_, mem_image_of_mem _ (hρ.mem 0)⟩
      have hi : range (g i) = (C : Set _) := by
        rw [hr, ← hρC, hρ.range_eq_connectedComponentIn 0]
      obtain ⟨hg, -, -, -, -, -, -, ⟨w, w', l₁, -, -, -, -⟩ | ⟨D, hD, hD'⟩⟩ := hP i
      · obtain ⟨T, hT, hper, -⟩ := hg.periodic_of_mem_circles (hi ▸ C.2)
        exact absurd ((l₁.isEnd hg).1 (by simpa using hper 0)) hT.ne'
      · rw [hD', show D = C from Subtype.ext (hD.symm.trans hi), hC']
        exact mem_connectedComponentIn hq
    · obtain ⟨ρ, hρ, hρz, -⟩ := hl
      have hz : M.IsEnd z := (hρz.isEnd hρ).2.1
      have hp : M.endPoint z ∈ M.toSubmanifold.carrier := by
        rcases z with x | y
        exacts [(M.mem_iff_of_neg le_rfl).1.2 ⟨trivial, hz⟩,
          (M.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hz⟩]
      refine ⟨⟨_, mem_image_of_mem _ hp⟩, ?_⟩
      obtain ⟨t, ht⟩ := (hP ⟨_, mem_image_of_mem _ hp⟩).endPoint_mem (hmem _ hp)
      rw [(hP _).2.1.range_eq_connectedComponentIn t, ht, ← connectedComponentIn_eq hzq]
      exact mem_connectedComponentIn hq
  · intro i j s t
    by_cases hij : i = j
    · subst hij
      exact (hP i).2.2.2.2.2.1 s t
    refine iff_of_false (fun hst ↦ hij ?_) fun hst ↦ hij (heq i j ?_)
    · exact Subtype.ext ((hr i).symm.trans
        (((hP i).1.range_eq_of_mem (hP j).1 ⟨s, hst⟩ (mem_range_self t)).trans (hr j)))
    · exact (hP i).2.1.range_eq_of_mem (hP j).2.1 ⟨a i s, hst⟩ (mem_range_self (a j t))

namespace CurveMatch

variable {e : M.circles ≃ N.circles} {ι : Type*} (m : CurveMatch M N ι)

/-- Far before the source the matched map moves each line by a constant. -/
theorem exists_shift_source (hm : ∀ i, IsPartner M N e (m.source i) (m.target i) (m.time i))
    {x : BordismAmbient} (hx : x ∈ X.toSubmanifold.carrier) :
    ∃ k, ∀ᶠ s in atBot, m.toFun (s, x) = (s + k, x) := by
  obtain ⟨i, t, ht⟩ := m.exists_source (0, x) ((M.mem_iff_of_neg le_rfl).1.2 ⟨trivial, hx⟩)
  obtain ⟨σ, hs₁, hs₂⟩ : ∃ σ : ℝ → ℝ, EndsAtSource (fun u ↦ m.source i (σ u)) x ∧
      EndsAtSource (fun u ↦ m.target i (m.time i (σ u))) x := by
    rcases (m.isCurve_source i).endsAtSource_or ⟨t, ht⟩ with h | h
    · obtain ⟨h', hid⟩ := ((hm i).endsAt (w := .inl x)).1 h
      exact ⟨id, h, by simpa [hid] using! h'⟩
    · obtain ⟨h', hid⟩ := ((hm i).endsAt (w := .inl x)).2 h
      exact ⟨Neg.neg, h, by simpa [hid] using! h'⟩
  obtain ⟨⟨c, hc⟩, d, hd⟩ := hs₁, hs₂
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.and hd)
  refine ⟨d - c, eventually_atBot.2 ⟨c - T, fun s hs ↦ ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := hT (c - s) (by linarith)
  dsimp only at h₁ h₂
  rw [show ((s, x) : ℝ × BordismAmbient) = (c - (c - s), x) by rw [sub_sub_cancel], ← h₁,
    m.toFun_source, h₂]
  exact Prod.ext (by simp only; ring) rfl

/-- Far after the target the matched map moves each line by a constant. -/
theorem exists_shift_target (hm : ∀ i, IsPartner M N e (m.source i) (m.target i) (m.time i))
    {y : BordismAmbient} (hy : y ∈ Y.toSubmanifold.carrier) :
    ∃ k, ∀ᶠ s in atTop, m.toFun (s, y) = (s + k, y) := by
  obtain ⟨i, t, ht⟩ :=
    m.exists_source (M.length, y) ((M.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hy⟩)
  obtain ⟨σ, hs₁, hs₂⟩ : ∃ σ : ℝ → ℝ, EndsAtTarget (fun u ↦ m.source i (σ u)) y ∧
      EndsAtTarget (fun u ↦ m.target i (m.time i (σ u))) y := by
    rcases (m.isCurve_source i).endsAtTarget_or ⟨t, ht⟩ with h | h
    · obtain ⟨h', hid⟩ := ((hm i).endsAt (w := .inr y)).1 h
      exact ⟨id, h, by simpa [hid] using! h'⟩
    · obtain ⟨h', hid⟩ := ((hm i).endsAt (w := .inr y)).2 h
      exact ⟨Neg.neg, h, by simpa [hid] using! h'⟩
  obtain ⟨⟨c, hc⟩, d, hd⟩ := hs₁, hs₂
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hc.and hd)
  refine ⟨d - c, eventually_atTop.2 ⟨T + c, fun s hs ↦ ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := hT (s - c) (by linarith)
  dsimp only at h₁ h₂
  rw [show ((s, y) : ℝ × BordismAmbient) = (s - c + c, y) by rw [sub_add_cancel], ← h₁,
    m.toFun_source, h₂]
  exact Prod.ext (by simp only; ring) rfl

end CurveMatch

end MooreBordism

end Canon
