/-
Isotopies of a fundamental slab of the annulus.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Annulus.Loops
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Crosscut
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.TwoPoints

/-!
# Slabs

A slab of width one in the strip is a square.  So a piecewise-affine bijection of a slab which
fixes its boundary is isotopic to the identity fixing it, an arc across the slab is the image of
a vertical one, parameter by parameter, and such isotopies go down to the annulus.

## Main results

* `Canon.MarkedSphere.exists_slab_move`: arcs across a slab.
* `Canon.MarkedSphere.isotopicToId_slab`: Alexander's isotopy.
* `Canon.MarkedSphere.IsLoopParam.exists_isotopicToId_annulus`: going down to the annulus.
-/

noncomputable section

open Set Topology Metric Function

namespace Canon.MarkedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {γ : ℝ → E}
  {a c : ℝ}

/-- The slab from `a` to `a + 1` in the strip. -/
def slab (a : ℝ) : Set (ℝ × ℝ) :=
  Icc a (a + 1) ×ˢ Icc 0 1

/-- The boundary of a slab. -/
def slabRim (a : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ slab a | z.1 = a ∨ z.1 = a + 1 ∨ z.2 = 0 ∨ z.2 = 1}

/-- A slab is compact. -/
theorem isCompact_slab : IsCompact (slab a) :=
  isCompact_Icc.prod isCompact_Icc

/-- A bijection of the square fixed on its boundary is isotopic to the identity fixing it. -/
theorem isotopicToId_plBall {e : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (he : IsPiecewiseAffineBijOn e (plBall 2) (plBall 2)) (hrim : EqOn e id (plSphere 1)) :
    IsotopicToId (plBall 2) (plSphere 1) e := by
  classical
  rw [plBall_eq_closedBall] at he ⊢
  set e' := (closedBall (0 : Fin 2 → ℝ) 1).piecewise e id
  have he' : EqOn e' e (closedBall 0 1) := fun x hx ↦ piecewise_eq_of_mem _ _ _ hx
  have hout : ∀ x : Fin 2 → ℝ, 1 ≤ ‖x‖ → e' x = x := fun x hx ↦ by
    rcases hx.eq_or_lt with h | h
    · rw [he' (mem_closedBall_zero_iff.2 h.ge)]
      exact hrim (by rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm]; exact h.symm)
    · exact piecewise_eq_of_notMem _ _ _ fun hm ↦ (mem_closedBall_zero_iff.1 hm).not_gt h
  obtain ⟨H, hH0, hH1, hHout, -, hHfam⟩ := exists_shrinking (he.congr he') hout one_pos
  refine ⟨H, hHfam 1 le_rfl, fun x _ ↦ hH0 x, fun x hx ↦ (hH1 x).trans (he' hx), ?_⟩
  intro x hx t ht
  refine hHout t ht x ?_
  rw [plSphere_eq_sphere, mem_inter_iff, mem_sphere_zero_iff_norm] at hx
  exact hx.1.ge

/-- The least of two piecewise-affine functions. -/
theorem affineOn_min {f g : E → ℝ} {s : Set E} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun x ↦ min (f x) (g x)) s := by
  refine ⟨continuous_min.comp_continuousOn (hf.1.prodMk hg.1), fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 x hx
  refine ⟨U ∩ V, Filter.inter_mem hU hV, A ∪ B, hA.union hB, fun y hy ↦ ?_⟩
  obtain ⟨p, hp, hpy⟩ := hUA y hy.1
  obtain ⟨q, hq, hqy⟩ := hVB y hy.2
  show ∃ g' ∈ A ∪ B, min (f y) (g y) = g' y
  rcases min_choice (f y) (g y) with h | h <;> rw [h]
  · exact ⟨p, Or.inl hp, hpy⟩
  · exact ⟨q, Or.inr hq, hqy⟩

/-- The larger of two piecewise-affine functions. -/
theorem affineOn_max {f g : E → ℝ} {s : Set E} (hf : IsPiecewiseAffineOn f s)
    (hg : IsPiecewiseAffineOn g s) : IsPiecewiseAffineOn (fun x ↦ max (f x) (g x)) s := by
  refine ⟨continuous_max.comp_continuousOn (hf.1.prodMk hg.1), fun x hx ↦ ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  obtain ⟨V, hV, B, hB, hVB⟩ := hg.2 x hx
  refine ⟨U ∩ V, Filter.inter_mem hU hV, A ∪ B, hA.union hB, fun y hy ↦ ?_⟩
  obtain ⟨p, hp, hpy⟩ := hUA y hy.1
  obtain ⟨q, hq, hqy⟩ := hVB y hy.2
  show ∃ g' ∈ A ∪ B, max (f y) (g y) = g' y
  rcases max_choice (f y) (g y) with h | h <;> rw [h]
  · exact ⟨p, Or.inl hp, hpy⟩
  · exact ⟨q, Or.inr hq, hqy⟩

/-- A slab is a square, with any interior line as its middle line. -/
theorem exists_slab_chart (hc : c ∈ Ioo a (a + 1)) :
    ∃ χ χ', IsPiecewiseAffineBijOn χ (plBall 2) (slab a) ∧
      IsPiecewiseAffineBijOn χ' (slab a) (plBall 2) ∧ InvOn χ' χ (plBall 2) (slab a) ∧
      (∀ y ∈ Icc (-1 : ℝ) 1, χ ![0, y] = (c, (y + 1) / 2)) ∧ χ '' plSphere 1 = slabRim a := by
  obtain ⟨hc₁, hc₂⟩ := hc
  have hl : (0 : ℝ) < c - a := sub_pos.2 hc₁
  have hr : (0 : ℝ) < a + 1 - c := sub_pos.2 hc₂
  set χ : (Fin 2 → ℝ) → ℝ × ℝ := fun x ↦
    (c + ((c - a) * min (x 0) 0 + (a + 1 - c) * max (x 0) 0), (x 1 + 1) / 2)
  have hpl : IsPiecewiseAffineOn χ (plBall 2) := by
    set p : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).toContinuousAffineMap
    set q : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).toContinuousAffineMap
    refine isPiecewiseAffineOn_of_selection (by fun_prop)
      ((fun k : ℝ ↦ (k • p + ContinuousAffineMap.const ℝ _ c).prod
        ((1 / 2 : ℝ) • (q + ContinuousAffineMap.const ℝ _ 1))) '' {c - a, a + 1 - c})
      (((finite_singleton _).insert _).image _) fun x _ ↦ ?_
    rcases le_total (x 0) 0 with h | h
    · refine ⟨_, mem_image_of_mem _ (mem_insert _ _), ?_⟩
      simp [χ, p, q, h]
      constructor <;> ring
    · refine ⟨_, mem_image_of_mem _ (mem_insert_of_mem _ rfl), ?_⟩
      simp [χ, p, q, h]
      constructor <;> ring
  have hbij : BijOn χ (plBall 2) (slab a) := by
    refine ⟨fun x hx ↦ ?_, fun x hx y hy he ↦ ?_, fun z hz ↦ ?_⟩
    · have h0 := abs_le.1 (hx 0)
      have h1 := abs_le.1 (hx 1)
      refine ⟨?_, ⟨by simp only [χ]; linarith, by simp only [χ]; linarith⟩⟩
      simp only [χ, mem_Icc]
      rcases le_total (x 0) 0 with h | h <;> simp only [h, min_eq_left, max_eq_right,
          min_eq_right, max_eq_left, mul_zero, add_zero, zero_add] <;>
        constructor <;> nlinarith
    · simp only [χ, Prod.mk.injEq] at he
      obtain ⟨he0, he1⟩ := he
      have h1 : x 1 = y 1 := by linarith
      have h0 : x 0 = y 0 := by
        rcases le_total (x 0) 0 with h | h <;> rcases le_total (y 0) 0 with h' | h' <;>
          simp only [h, h', min_eq_left, max_eq_right, min_eq_right, max_eq_left, mul_zero,
            add_zero, zero_add] at he0 <;>
          first
          | nlinarith
          | (have hx0 : x 0 = 0 := by nlinarith
             have hy0 : y 0 = 0 := by nlinarith
             rw [hx0, hy0])
      funext i
      fin_cases i <;> simpa
    · obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz
      refine ⟨![min (z.1 - c) 0 / (c - a) + max (z.1 - c) 0 / (a + 1 - c), 2 * z.2 - 1], ?_, ?_⟩
      · intro i
        fin_cases i
        · rcases le_total (z.1 - c) 0 with h | h <;>
            simp only [h, min_eq_left, max_eq_right, min_eq_right, max_eq_left, zero_div,
              add_zero, zero_add, Matrix.cons_val_zero, Fin.zero_eta] <;>
            rw [abs_le, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)] <;>
            constructor <;> linarith
        · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, abs_le]
          constructor <;> linarith
      · rcases le_total (z.1 - c) 0 with h | h
        · have : (z.1 - c) / (c - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hl.le
          refine Prod.ext ?_ ?_ <;> simp [χ, h, this] <;> field_simp <;> ring
        · have : 0 ≤ (z.1 - c) / (a + 1 - c) := div_nonneg h hr.le
          refine Prod.ext ?_ ?_ <;> simp [χ, h, this] <;> field_simp <;> ring
  obtain ⟨χ', hχ', hinv⟩ := (IsConvexUnion.of_convex (convex_plBall 2)
    (isCompact_plBall 2)).exists_inverse (F := ℝ × ℝ) ⟨hpl, hbij⟩
  refine ⟨χ, χ', ⟨hpl, hbij⟩, hχ', hinv, fun y _ ↦ by simp [χ], ?_⟩
  ext z
  constructor
  · rintro ⟨x, ⟨hx, i, hi⟩, rfl⟩
    refine ⟨hbij.mapsTo hx, ?_⟩
    rcases abs_eq (zero_le_one' ℝ) |>.1 hi with hi | hi <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one] at hi
    · exact Or.inr (Or.inl (by simp [χ, hi]))
    · exact Or.inr (Or.inr (Or.inr (by simp [χ, hi])))
    · exact Or.inl (by simp [χ, hi])
    · exact Or.inr (Or.inr (Or.inl (by simp [χ, hi])))
  · rintro ⟨hz, hor⟩
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hz
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    by_contra hno
    push Not at hno
    have h0 := abs_lt.1 (lt_of_le_of_ne (hx 0) (hno 0))
    have h1 := abs_lt.1 (lt_of_le_of_ne (hx 1) (hno 1))
    simp only [χ] at hor
    rcases le_total (x 0) 0 with h | h <;> simp only [h, min_eq_left, max_eq_right, min_eq_right,
      max_eq_left, mul_zero, add_zero, zero_add] at hor <;>
      rcases hor with h' | h' | h' | h' <;> nlinarith

/-- A bijection of a slab fixed on its boundary is isotopic to the identity fixing it. -/
theorem isotopicToId_slab {g : ℝ × ℝ → ℝ × ℝ} (hg : IsPiecewiseAffineBijOn g (slab a) (slab a))
    (hrim : EqOn g id (slabRim a)) : IsotopicToId (slab a) (slabRim a) g := by
  obtain ⟨χ, χ', hχ, hχ', hinv, -, hχS⟩ :=
    exists_slab_chart (a := a) (c := a + 1 / 2) ⟨by linarith, by linarith⟩
  have he : IsPiecewiseAffineBijOn (χ' ∘ g ∘ χ) (plBall 2) (plBall 2) := hχ'.comp (hg.comp hχ)
  have heid : EqOn (χ' ∘ g ∘ χ) id (plSphere 1) := fun x hx ↦ by
    simp only [comp_apply]
    rw [hrim (hχS.le (mem_image_of_mem χ hx))]
    exact hinv.1 hx.1
  refine ((isotopicToId_plBall he heid).transport hχ hχ' hinv (f' := g) fun x hx ↦ ?_).mono ?_
  · exact (hinv.2 (hg.bijOn.mapsTo (hχ.bijOn.mapsTo hx))).symm
  · rintro z ⟨hz, -⟩
    obtain ⟨x, hx, rfl⟩ := hχS.ge hz
    exact ⟨x, ⟨hx, hx.1⟩, rfl⟩

/-- **Arcs across a slab.**  An arc across the slab from `(0, 0)` to `(0, 1)` is the image, point
by point, of the vertical one under a bijection fixed on the boundary. -/
theorem exists_slab_move (ha : a < 0) (ha' : 0 < a + 1) {b : ℝ → ℝ × ℝ}
    (hb : IsPiecewiseAffineOn b (Icc 0 1)) (hbi : InjOn b (Icc 0 1)) (hb0 : b 0 = (0, 0))
    (hb1 : b 1 = (0, 1)) (hbin : MapsTo b (Ioo 0 1) (Ioo a (a + 1) ×ˢ Ioo 0 1)) :
    ∃ g, IsPiecewiseAffineBijOn g (slab a) (slab a) ∧ EqOn g id (slabRim a) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = b t := by
  obtain ⟨χ, χ', hχ, hχ', hinv, hmid, hχS⟩ := exists_slab_chart (a := a) (c := 0) ⟨ha, ha'⟩
  have hbmaps : MapsTo b (Icc 0 1) (slab a) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [hb0]; exact ⟨⟨ha.le, ha'.le⟩, le_rfl, zero_le_one⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [hb1]; exact ⟨⟨ha.le, ha'.le⟩, zero_le_one, le_rfl⟩
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hbin ⟨h0, h1⟩)
  let ℓ : (Fin 1 → ℝ) →ᴬ[ℝ] ℝ := (1 / 2 : ℝ) •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ 1)
  have hℓ : ∀ x, ℓ x = (x 0 + 1) / 2 := fun x ↦ by simp [ℓ]; ring
  have hℓm : MapsTo ℓ (plBall 1) (Icc 0 1) := fun x hx ↦ by
    rw [hℓ]
    have := abs_le.1 (hx 0)
    constructor <;> linarith
  set j : (Fin 1 → ℝ) → Fin 2 → ℝ := fun x ↦ χ' (b (ℓ x))
  have hjpl : IsPiecewiseAffineOn j (plBall 1) :=
    hχ'.isPiecewiseAffineOn.comp (hb.comp (isPiecewiseAffineOn_continuousAffineMap ℓ _) hℓm)
      fun x hx ↦ hbmaps (hℓm hx)
  have hji : InjOn j (plBall 1) := fun x hx y hy he ↦ by
    have h' := hbi (hℓm hx) (hℓm hy)
      (hχ'.bijOn.injOn (hbmaps (hℓm hx)) (hbmaps (hℓm hy)) he)
    rw [hℓ, hℓ] at h'
    funext i
    rw [Fin.fin_one_eq_zero i]
    linarith
  have hχ0 : ∀ y : ℝ, y ∈ Icc (-1 : ℝ) 1 → (![0, y] : Fin 2 → ℝ) ∈ plBall 2 := fun y hy i ↦ by
    fin_cases i <;> simp [abs_le, hy.1, hy.2]
  have hχ'0 : ∀ y : ℝ, y ∈ Icc (-1 : ℝ) 1 → χ' (0, (y + 1) / 2) = ![0, y] := fun y hy ↦ by
    rw [← hmid y hy]
    exact hinv.1 (hχ0 y hy)
  have hjneg : ∀ x : Fin 1 → ℝ, x 0 = -1 → j x = ![0, -1] := fun x hx ↦ by
    simp only [j, hℓ, hx, neg_add_cancel, zero_div, hb0]
    have := hχ'0 (-1) ⟨le_rfl, by norm_num⟩
    rwa [show ((-1 : ℝ) + 1) / 2 = 0 by norm_num] at this
  have hjpos : ∀ x : Fin 1 → ℝ, x 0 = 1 → j x = ![0, 1] := fun x hx ↦ by
    simp only [j, hℓ, hx]
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, hb1]
    have := hχ'0 1 ⟨by norm_num, le_rfl⟩
    rwa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at this
  have hsph : ∀ x : Fin 1 → ℝ, x ∈ plSphere 0 ↔ x 0 = 1 ∨ x 0 = -1 := fun x ↦ by
    constructor
    · rintro ⟨-, i, hi⟩
      rw [Fin.fin_one_eq_zero i] at hi
      exact abs_eq (zero_le_one' ℝ) |>.1 hi
    · intro h
      refine ⟨fun i ↦ ?_, 0, ?_⟩
      · rw [Fin.fin_one_eq_zero i]; rcases h with h | h <;> simp [h]
      · rcases h with h | h <;> simp [h]
  have hcell : Ends.IsPLCell 0 (j '' plBall 1) {![0, -1], ![0, 1]} := by
    refine ⟨j, ⟨hjpl, hji.bijOn_image⟩, subset_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rcases (hsph x).1 hx with h | h
      · exact Or.inr (hjpos x h)
      · exact Or.inl (hjneg x h)
    · rintro _ (rfl | rfl)
      · exact ⟨fun _ ↦ -1, (hsph _).2 (Or.inr rfl), hjneg _ rfl⟩
      · exact ⟨fun _ ↦ 1, (hsph _).2 (Or.inl rfl), hjpos _ rfl⟩
  have hin : j '' plBall 1 ⊆ interior (plBall 2) ∪ {![0, -1], ![0, 1]} := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx' : x ∈ plSphere 0
    · rcases (hsph x).1 hx' with h | h
      · exact Or.inr (Or.inr (hjpos x h))
      · exact Or.inr (Or.inl (hjneg x h))
    refine Or.inl (by_contra fun hi ↦ (?_ : j x ∉ plSphere 1)
      (frontier_plBall ▸ ⟨subset_closure (hχ'.bijOn.mapsTo (hbmaps (hℓm hx))), hi⟩))
    intro hs
    have h1 : ℓ x ∈ Ioo (0 : ℝ) 1 := by
      have h2 := abs_le.1 (hx 0)
      have h3 : x 0 ≠ 1 ∧ x 0 ≠ -1 := not_or.1 fun h ↦ hx' ((hsph x).2 h)
      rw [hℓ]
      constructor
      · linarith [lt_of_le_of_ne h2.1 (Ne.symm h3.2)]
      · linarith [lt_of_le_of_ne h2.2 h3.1]
    have h4 := hχS.le (mem_image_of_mem χ hs)
    simp only [j, hinv.2 (hbmaps (hℓm hx))] at h4
    obtain ⟨-, h5⟩ := h4
    obtain ⟨⟨h6, h7⟩, h8, h9⟩ := hbin h1
    rcases h5 with h | h | h | h <;> linarith
  obtain ⟨g₀, hg₀, hg₀rim, hg₀β⟩ := exists_straighten_crosscut hcell hin
  have hsegv : ∀ y : ℝ, y ∈ Icc (-1 : ℝ) 1 →
      (![0, y] : Fin 2 → ℝ) ∈ segment ℝ ![0, -1] ![0, 1] := fun y hy ↦ by
    rw [segment_eq_image']
    refine ⟨(y + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    funext i
    fin_cases i <;> simp
    ring
  -- the reparametrisation of the middle line
  obtain ⟨g₀', hg₀', hg₀inv⟩ :=
    (IsConvexUnion.of_convex (convex_plBall 2) (isCompact_plBall 2)).exists_inverse hg₀
  set one : ℝ → Fin 1 → ℝ := fun y _ ↦ y
  have hone : MapsTo one (Icc (-1) 1) (plBall 1) := fun y hy _ ↦ abs_le.2 hy
  set φ : ℝ → ℝ := fun y ↦ g₀' (j (one y)) 1
  have hkey : ∀ y ∈ Icc (-1 : ℝ) 1, g₀' (j (one y)) = ![0, φ y] ∧ φ y ∈ Icc (-1 : ℝ) 1 := by
    intro y hy
    obtain ⟨w, hw, hwe⟩ := hg₀β.ge (mem_image_of_mem j (hone hy))
    have hwb : w ∈ plBall 2 := (convex_plBall 2).segment_subset
      (hχ0 _ ⟨le_rfl, by norm_num⟩) (hχ0 _ ⟨by norm_num, le_rfl⟩) hw
    have hw' : g₀' (j (one y)) = w := by rw [← hwe, hg₀inv.1 hwb]
    rw [segment_eq_image'] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    have hv : φ y = 2 * s - 1 := by simp [φ, hw']; ring
    refine ⟨?_, by rw [hv]; constructor <;> linarith [hs.1, hs.2]⟩
    rw [hw', hv]
    funext i
    fin_cases i <;> simp
    ring
  have hφpl : IsPiecewiseAffineOn φ (Icc (-1) 1) := by
    refine affineOn_apply (hg₀'.isPiecewiseAffineOn.comp (hjpl.comp
      ((isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
        _).congr fun y _ ↦ rfl) hone) ?_) 1
    intro y hy
    exact hχ'.bijOn.mapsTo (hbmaps (hℓm (hone hy)))
  have hjm : ∀ y ∈ Icc (-1 : ℝ) 1, j (one y) ∈ plBall 2 := fun y hy ↦
    hχ'.bijOn.mapsTo (hbmaps (hℓm (hone hy)))
  have hφi : InjOn φ (Icc (-1) 1) := fun y hy y' hy' he ↦ by
    have h := hg₀'.bijOn.injOn (hjm y hy) (hjm y' hy')
      ((hkey y hy).1.trans ((congrArg (fun t ↦ (![0, t] : Fin 2 → ℝ)) he).trans (hkey y' hy').1.symm))
    exact congrFun (hji (hone hy) (hone hy') h) 0
  have hφ1 : φ (-1) = -1 ∧ φ 1 = 1 := by
    constructor
    · simp only [φ, hjneg (one (-1)) rfl]
      have : g₀' ![0, -1] = ![0, -1] := by
        have hs : (![0, -1] : Fin 2 → ℝ) ∈ plSphere 1 :=
          ⟨hχ0 _ ⟨le_rfl, by norm_num⟩, 1, by simp⟩
        have := hg₀inv.1 (hχ0 _ ⟨le_rfl, by norm_num⟩)
        rwa [show g₀ ![0, -1] = ![0, -1] from hg₀rim hs] at this
      simp [this]
    · simp only [φ, hjpos (one 1) rfl]
      have : g₀' ![0, 1] = ![0, 1] := by
        have hs : (![0, 1] : Fin 2 → ℝ) ∈ plSphere 1 :=
          ⟨hχ0 _ ⟨by norm_num, le_rfl⟩, 1, by simp⟩
        have := hg₀inv.1 (hχ0 _ ⟨by norm_num, le_rfl⟩)
        rwa [show g₀ ![0, 1] = ![0, 1] from hg₀rim hs] at this
      simp [this]
  have hmono : StrictMonoOn φ (Icc (-1) 1) :=
    hφpl.1.strictMonoOn_of_injOn_Icc (by norm_num) (by rw [hφ1.1, hφ1.2]; norm_num) hφi
  -- the spread of the reparametrisation
  set w : (Fin 2 → ℝ) → ℝ := fun x ↦ 2 * (1 - |x 0|)
  set ψ : (Fin 2 → ℝ) → ℝ := fun x ↦ max (x 1 - w x) (min (x 1 + w x) (φ (x 1)))
  set q : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0, ψ x]
  have hw : ∀ x ∈ plBall 2, 0 ≤ w x := fun x hx ↦ by simp only [w]; linarith [hx 0]
  have hqbij : BijOn q (plBall 2) (plBall 2) := by
    have hmem : ∀ x : Fin 2 → ℝ, x ∈ plBall 2 → x 1 ∈ Icc (-1 : ℝ) 1 := fun x hx ↦ abs_le.1 (hx 1)
    have hψm : ∀ x ∈ plBall 2, ψ x ∈ Icc (-1 : ℝ) 1 := fun x hx ↦ by
      have h1 := hmem x hx
      have h2 := (hkey _ h1).2
      have h3 := hw x hx
      simp only [ψ, mem_Icc, le_max_iff, max_le_iff, le_min_iff, min_le_iff]
      exact ⟨Or.inr ⟨by linarith [h1.1], h2.1⟩, by linarith [h1.2], Or.inr h2.2⟩
    refine ⟨fun x hx i ↦ ?_, fun x hx y hy he ↦ ?_, fun z hz ↦ ?_⟩
    · fin_cases i
      · simpa [q] using hx 0
      · simpa [q, abs_le] using hψm x hx
    · have h0 : x 0 = y 0 := by simpa [q] using congrFun he 0
      have h1 : ψ x = ψ y := by simpa [q] using congrFun he 1
      have hmon : ∀ u v : Fin 2 → ℝ, u ∈ plBall 2 → v ∈ plBall 2 → u 0 = v 0 → u 1 < v 1 →
          ψ u < ψ v := fun u v hu hv h0 h1 ↦ by
        have hwe : w u = w v := by simp only [w, h0]
        have hlt := hmono (hmem u hu) (hmem v hv) h1
        simp only [ψ, hwe]
        exact max_lt_max (by linarith) (min_lt_min (by linarith) hlt)
      funext i
      fin_cases i
      · exact h0
      · rcases lt_trichotomy (x 1) (y 1) with h | h | h
        · exact absurd h1 (hmon x y hx hy h0 h).ne
        · exact h
        · exact absurd h1 (hmon y x hy hx h0.symm h).ne'
    · have hz1 := abs_le.1 (hz 1)
      have hcont : ContinuousOn (fun t ↦ ψ ![z 0, t]) (Icc (-1) 1) := by
        simp only [ψ, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact continuous_max.comp_continuousOn ((continuousOn_id.sub continuousOn_const).prodMk
          (continuous_min.comp_continuousOn ((continuousOn_id.add continuousOn_const).prodMk
            hφpl.1)))
      have hw0 : 0 ≤ 2 * (1 - |z 0|) := by linarith [hz 0]
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont
        (show z 1 ∈ Icc (ψ ![z 0, -1]) (ψ ![z 0, 1]) by
          simp only [ψ, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            hφ1.1, hφ1.2, mem_Icc, max_le_iff, le_max_iff, le_min_iff, min_le_iff]
          exact ⟨⟨by linarith, Or.inr hz1.1⟩, Or.inr ⟨by linarith, hz1.2⟩⟩)
      refine ⟨![z 0, t], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simpa using hz 0
        · simpa [abs_le] using ht
      · funext i
        fin_cases i
        · simp [q]
        · simpa [q] using hte
  have hqpl : IsPiecewiseAffineOn q (plBall 2) := by
    have hp : ∀ i, IsPiecewiseAffineOn (fun x : Fin 2 → ℝ ↦ x i) (plBall 2) := fun i ↦
      affineOn_apply (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _) i
    have hwpl : IsPiecewiseAffineOn w (plBall 2) := by
      refine isPiecewiseAffineOn_of_selection (by fun_prop)
        ((fun k : ℝ ↦ ContinuousAffineMap.const ℝ _ 2 + k •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).toContinuousAffineMap) ''
            {2, -2}) (((finite_singleton _).insert _).image _) fun x _ ↦ ?_
      rcases le_total (x 0) 0 with h | h
      · exact ⟨_, mem_image_of_mem _ (mem_insert _ _), by simp [w, abs_of_nonpos h]; ring⟩
      · exact ⟨_, mem_image_of_mem _ (mem_insert_of_mem _ rfl),
          by simp [w, abs_of_nonneg h]; ring⟩
    have hψpl : IsPiecewiseAffineOn ψ (plBall 2) :=
      affineOn_max (affineOn_sub (hp 1) hwpl) (affineOn_min (affineOn_add (hp 1) hwpl)
        (hφpl.comp (hp 1) fun x hx ↦ abs_le.1 (hx 1)))
    refine ((isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearEquiv.piFinTwo ℝ fun _ : Fin 2 ↦ ℝ).symm.toContinuousLinearMap.toContinuousAffineMap
        univ).comp ((hp 0).prodMk hψpl) (mapsTo_univ _ _)).congr
          fun x _ ↦ ?_
    funext i
    fin_cases i <;> simp [q]
  have hqrim : EqOn q id (plSphere 1) := by
    rintro x ⟨hx, i, hi⟩
    funext k
    fin_cases k
    · simp [q]
    simp only [q, id, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one]
    have h1 := abs_le.1 (hx 1)
    have h3 := hw x hx
    fin_cases i
    · have : w x = 0 := by simp [w, show |x 0| = 1 from hi]
      rw [show ψ x = max (x 1 - w x) (min (x 1 + w x) (φ (x 1))) from rfl, this, sub_zero,
        add_zero, max_eq_left (min_le_left _ _)]
    · rcases abs_eq (zero_le_one' ℝ) |>.1 (show |x 1| = 1 from hi) with h | h <;>
        simp only [ψ, h, hφ1.1, hφ1.2] <;>
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  refine ⟨χ ∘ (g₀ ∘ q) ∘ χ', hχ.comp ((hg₀.comp ⟨hqpl, hqbij⟩).comp hχ'), fun z hz ↦ ?_,
    fun t ht ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hχS.ge hz
    simp only [comp_apply, hinv.1 hx.1, hqrim hx, id, hg₀rim hx]
  · have hy : 2 * t - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hχ'0 _ hy
    rw [show (2 * t - 1 + 1) / 2 = t by ring] at h1
    have h2 : q ![0, 2 * t - 1] = ![0, φ (2 * t - 1)] := by
      funext i
      fin_cases i
      · simp [q]
      · have h3 := (hkey _ hy).2
        simp only [q, ψ, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.mk_one, abs_zero, sub_zero, mul_one]
        rw [min_eq_right (by linarith [hy.1, h3.2]), max_eq_right (by linarith [hy.2, h3.1])]
    simp only [comp_apply, h1, h2, ← (hkey _ hy).1, hg₀inv.2 (hjm _ hy)]
    simp only [j, hℓ, one]
    rw [show (2 * t - 1 + 1) / 2 = t by ring, hinv.2 (hbmaps ht)]

/-- Points of a slab over one point of the annulus are equal or both on its boundary. -/
theorem IsLoopParam.eq_or_mem_slabRim (h : IsLoopParam γ S) {z z' : ℝ × ℝ} (hz : z ∈ slab a)
    (hz' : z' ∈ slab a) (he : annulusMap γ z = annulusMap γ z') :
    z = z' ∨ z ∈ slabRim a ∧ z' ∈ slabRim a := by
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  obtain ⟨k, hk⟩ := h.loopCover_eq_iff.1 he1
  obtain ⟨h1, h2⟩ := hz.1
  obtain ⟨h1', h2'⟩ := hz'.1
  have hk1 : ((-1 : ℤ) : ℝ) ≤ k := by push_cast; linarith
  have hk2 : (k : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨hk1, hk2⟩ := And.intro (Int.cast_le.1 hk1) (Int.cast_le.1 hk2)
  interval_cases k
  · push_cast at hk
    exact Or.inr ⟨⟨hz, Or.inl (by linarith)⟩, hz', Or.inr (Or.inl (by linarith))⟩
  · simp only [Int.cast_zero, add_zero] at hk
    exact Or.inl (Prod.ext hk he2)
  · push_cast at hk
    exact Or.inr ⟨⟨hz, Or.inr (Or.inl (by linarith))⟩, hz', Or.inl (by linarith)⟩

/-- A slab covers the annulus. -/
theorem IsLoopParam.image_slab (h : IsLoopParam γ S) :
    annulusMap γ '' slab a = S ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨y, t⟩
  constructor
  · rintro ⟨z, hz, he⟩
    rw [← he]
    exact ⟨h.loopCover_mem _, hz.2⟩
  · rintro ⟨hy, ht⟩
    obtain ⟨s, hs, rfl⟩ := h.image.ge hy
    refine ⟨(a + Int.fract (s - a), t), ⟨⟨le_add_of_nonneg_right (Int.fract_nonneg _),
      by linarith [Int.fract_lt_one (s - a)]⟩, ht⟩, Prod.ext ?_ rfl⟩
    show loopCover γ (a + Int.fract (s - a)) = γ s
    rw [← h.loopCover_eq hs]
    exact h.loopCover_eq_iff.2 ⟨-⌊s - a⌋, by rw [Int.fract]; push_cast; ring⟩

/-- Finitely many affine sections of the strip over the annulus on a slab. -/
theorem IsLoopParam.exists_slab_sections [FiniteDimensional ℝ E] (h : IsLoopParam γ S) :
    ∃ Sec : Set (E × ℝ →ᴬ[ℝ] ℝ × ℝ), Sec.Finite ∧
      ∀ z ∈ slab a, ∃ p ∈ Sec, p (annulusMap γ z) = z := by
  obtain ⟨Sec, hSec, hsec⟩ := h.exists_sections
  choose M hM using fun p : E →ᴬ[ℝ] ℝ ↦
    h.isCompact.exists_bound_of_continuousOn p.continuous.continuousOn
  obtain ⟨C, hC⟩ := (hSec.image M).bddAbove
  let mk : ℤ → (E →ᴬ[ℝ] ℝ) → (E × ℝ →ᴬ[ℝ] ℝ × ℝ) := fun k p ↦
    ((ContinuousAffineMap.const ℝ E (k : ℝ) + p).comp
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap).prod
        (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  refine ⟨image2 mk (Icc ⌊a - C⌋ ⌈a + 1 + C⌉) Sec, (finite_Icc _ _).image2 _ hSec, fun z hz ↦ ?_⟩
  obtain ⟨p, hp, k, hk⟩ := hsec z.1
  have h2 := abs_le.1 (Real.norm_eq_abs _ ▸ hM p (loopCover γ z.1) (h.loopCover_mem _))
  have h3 := hC (mem_image_of_mem M hp)
  obtain ⟨h4, h5⟩ := hz.1
  refine ⟨mk k p, mem_image2_of_mem ⟨?_, ?_⟩ hp, Prod.ext ?_ rfl⟩
  · have : ((⌊a - C⌋ : ℤ) : ℝ) ≤ k := (Int.floor_le _).trans (by linarith)
    exact Int.cast_le.1 this
  · have : (k : ℝ) ≤ ((⌈a + 1 + C⌉ : ℤ) : ℝ) := (show (k : ℝ) ≤ a + 1 + C by linarith).trans
      (Int.le_ceil _)
    exact Int.cast_le.1 this
  · simp [mk, annulusMap, ← hk]

/-- **Going down.**  An isotopy of a slab fixing its boundary goes down to an isotopy of the
annulus fixing both rims. -/
theorem IsLoopParam.exists_isotopicToId_annulus [FiniteDimensional ℝ E] (h : IsLoopParam γ S)
    {g : ℝ × ℝ → ℝ × ℝ} (hg : IsotopicToId (slab a) (slabRim a) g) :
    ∃ g', IsotopicToId (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ ({0, 1} : Set ℝ)) g' ∧
      ∀ z ∈ slab a, g' (annulusMap γ z) = annulusMap γ (g z) := by
  obtain ⟨H, hH, h0, h1, hrim⟩ := hg
  obtain ⟨Sec, hSec, hsec⟩ := h.exists_slab_sections (a := a)
  set A := S ×ˢ Icc (0 : ℝ) 1
  set X := slab a ×ˢ Icc (0 : ℝ) 1
  have hπ : IsPiecewiseAffineOn (annulusMap γ) (slab a) :=
    h.isPiecewiseAffineOn_annulusMap isCompact_slab
  set p : (ℝ × ℝ) × ℝ → (E × ℝ) × ℝ := fun w ↦ (annulusMap γ w.1, w.2)
  have hfst : IsPiecewiseAffineOn (fun w : (ℝ × ℝ) × ℝ ↦ w.1) X :=
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap _
  have hp : IsPiecewiseAffineOn p X := (hπ.comp hfst fun w hw ↦ hw.1).prodMk
    (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap _)
  have hpX : p '' X = A ×ˢ Icc 0 1 := by
    rw [show p = Prod.map (annulusMap γ) id from rfl, prodMap_image_prod, h.image_slab, image_id]
  have hlevel : ∀ t ∈ Icc (0 : ℝ) 1, BijOn (fun z ↦ H (z, t)) (slab a) (slab a) :=
    fun t ht ↦ hH.bijOn_level ht
  have hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ slab a, H (z, t) ∈ slabRim a → H (z, t) = z := by
    intro t ht z hz hr
    have := hrim _ ⟨hr, hr.1⟩ t ht
    exact (hlevel t ht).injOn hr.1 hz this ▸ this
  set k : (ℝ × ℝ) × ℝ → E × ℝ := fun w ↦ annulusMap γ (H w)
  have hk : IsPiecewiseAffineOn k X :=
    hπ.comp hH.isPiecewiseAffineOn fun w hw ↦ (hlevel w.2 hw.2).mapsTo hw.1
  let lift : (E × ℝ →ᴬ[ℝ] ℝ × ℝ) → ((E × ℝ) × ℝ →ᴬ[ℝ] (ℝ × ℝ) × ℝ) := fun q ↦
    (q.comp (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ).toContinuousAffineMap).prod
      (ContinuousLinearMap.snd ℝ (E × ℝ) ℝ).toContinuousAffineMap
  obtain ⟨G, hG, hGk⟩ := exists_descend (isCompact_slab.prod isCompact_Icc) hp hpX
    (hSec.image lift) (fun w hw ↦ by
      obtain ⟨q, hq, hqw⟩ := hsec w.1 hw.1
      exact ⟨lift q, mem_image_of_mem _ hq, Prod.ext hqw rfl⟩) hk (by
      rintro ⟨z, t⟩ ⟨hz, ht⟩ ⟨z', t'⟩ ⟨hz', -⟩ he
      obtain ⟨he1, rfl : t = t'⟩ := Prod.mk.inj he
      rcases h.eq_or_mem_slabRim hz hz' he1 with rfl | ⟨hr, hr'⟩
      · rfl
      · simp only [k]
        rw [hrim z ⟨hr, hz⟩ t ht, hrim z' ⟨hr', hz'⟩ t ht]
        exact he1)
  have hval : ∀ z ∈ slab a, ∀ t ∈ Icc (0 : ℝ) 1,
      G (annulusMap γ z, t) = annulusMap γ (H (z, t)) := fun z hz t ht ↦
    hGk (z, t) ⟨hz, ht⟩
  have hfam : IsFamily A G := by
    refine .of_levels hG fun t ht ↦ ⟨fun y hy ↦ ?_, fun y hy y' hy' he ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨z, hz, rfl⟩ := h.image_slab.ge hy
      simp only [hval z hz t ht]
      exact h.image_slab.le (mem_image_of_mem _ ((hlevel t ht).mapsTo hz))
    · obtain ⟨z, hz, rfl⟩ := h.image_slab.ge hy
      obtain ⟨z', hz', rfl⟩ := h.image_slab.ge hy'
      simp only [hval z hz t ht, hval z' hz' t ht] at he
      rcases h.eq_or_mem_slabRim ((hlevel t ht).mapsTo hz) ((hlevel t ht).mapsTo hz') he with
        he' | ⟨hr, hr'⟩
      · rw [(hlevel t ht).injOn hz hz' he']
      · rwa [hfix t ht z hz hr, hfix t ht z' hz' hr'] at he
    · obtain ⟨z, hz, rfl⟩ := h.image_slab.ge hy
      obtain ⟨z', hz', rfl⟩ := (hlevel t ht).surjOn hz
      exact ⟨_, h.image_slab.le (mem_image_of_mem _ hz'), hval z' hz' t ht⟩
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun y ↦ G (y, 1), ⟨G, hfam, fun y hy ↦ ?_, fun _ _ ↦ rfl, fun y hy t ht ↦ ?_⟩,
    fun z hz ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h.image_slab.ge hy
    rw [hval z hz 0 hI0, h0 z hz]
  · obtain ⟨z, hz, rfl⟩ := h.image_slab.ge hy.2
    have hr : z ∈ slabRim a := ⟨hz, Or.inr (Or.inr hy.1.2)⟩
    rw [hval z hz t ht, hrim z ⟨hr, hz⟩ t ht]
  · simp only [hval z hz 1 hI1, h1 z hz]

end Canon.MarkedSphere
