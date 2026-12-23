import Canon.Topology.Knot.StringLink.Monoid.Core

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {x : SurfaceMarking 𝓢 S n}

namespace SurfaceMarking.StringLink

open Set unitInterval
open scoped Manifold

/-- The map `h₀(y, t) = (y, t/2)` of `Σ × [0,1]` onto its lower half `Σ × [0, ½]`.
See more: habiro-claspers, p. 38, display (4).
Catalogue: qt-con-stacking-composition-of-string-links. -/
def stackBelow (p : S × Icc (0 : ℝ) 1) : S × Icc (0 : ℝ) 1 :=
  (p.1, ⟨(p.2 : ℝ) / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

/-- The map `h₁(y, t) = (y, 1/2 + t/2)` of `Σ × [0,1]` onto its upper half `Σ × [½, 1]`.
See more: habiro-claspers, p. 38, display (4).
Catalogue: qt-con-stacking-composition-of-string-links. -/
def stackAbove (p : S × Icc (0 : ℝ) 1) : S × Icc (0 : ℝ) 1 :=
  (p.1, ⟨(1 + (p.2 : ℝ)) / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)

/-- Every parameter `s ∈ [0,1]` of a composite strand is `t/2` or `(1 + t)/2` for some `t ∈ [0,1]`:
it runs over the lower factor or over the upper one.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem exists_half (s : I) : (∃ t : I, (s : ℝ) = t / 2) ∨ ∃ t : I, (s : ℝ) = (1 + t) / 2 := by
  rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
  · exact Or.inl ⟨⟨2 * s, by linarith [s.2.1], by linarith⟩, by
      change (s : ℝ) = 2 * (s : ℝ) / 2; ring⟩
  · exact Or.inr ⟨⟨2 * s - 1, by linarith, by linarith [s.2.2]⟩, by
      change (s : ℝ) = (1 + (2 * (s : ℝ) - 1)) / 2; ring⟩

/-- `h₀` is continuous.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem continuous_stackBelow : Continuous (stackBelow : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1) :=
  continuous_fst.prodMk (Continuous.subtype_mk
    (by fun_prop : Continuous fun p : S × Icc (0 : ℝ) 1 => (p.2 : ℝ) / 2) _)

/-- `h₁` is continuous.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem continuous_stackAbove : Continuous (stackAbove : S × Icc (0 : ℝ) 1 → S × Icc (0 : ℝ) 1) :=
  continuous_fst.prodMk (Continuous.subtype_mk
    (by fun_prop : Continuous fun p : S × Icc (0 : ℝ) 1 => (1 + (p.2 : ℝ)) / 2) _)

/-- A point of `Σ × [0,1]` lies in the interior exactly when its first coordinate lies in the
interior of `Σ` and its height is neither `0` nor `1`.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem mem_interior_prod_iff (q : S × Icc (0 : ℝ) 1) :
    q ∈ (𝓢.prod (𝓡∂ 1)).interior (S × Icc (0 : ℝ) 1) ↔
      q.1 ∈ 𝓢.interior S ∧ (q.2 : ℝ) ≠ 0 ∧ (q.2 : ℝ) ≠ 1 := by
  rw [ModelWithCorners.interior_prod, mem_prod]
  refine and_congr_right fun _ => ?_
  rw [← ModelWithCorners.compl_boundary, boundary_Icc]
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  refine and_congr (not_congr ?_) (not_congr ?_)
  · exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- NOT the existence of a composition `γγ'`: for any `γ`, `γ'` the library's double-speed
composite map exists (the page prints only the union of arcs), continuous on `⊔ᵢ [0,1]`,
with the ends `(xᵢ, 0)`, `(xᵢ, 1)`, in the interior away from
them, and running through `h₀ ∘ γᵢ` on `[0, ½]`, then `h₁ ∘ γ'ᵢ`: every field of a string link
but `tame` (the thickening of `δ` that the `Link` structure asks), which is not given here.
See more: habiro-claspers, p. 38, unnumbered.
Catalogue: qt-con-stacking-composition-of-string-links. -/
theorem exists_stackingMap (γ γ' : StringLink x) :
    ∃ f : C(x.pattern.Source, S × Icc (0 : ℝ) 1),
      (∀ e, f (x.pattern.boundaryPoint e) = x.pattern.endpoint e) ∧
      (∀ p ∉ x.pattern.sourceBoundary, f p ∈ (𝓢.prod (𝓡∂ 1)).interior (S × Icc (0 : ℝ) 1)) ∧
      ∀ i (s t : I), ((s : ℝ) = t / 2 → f (.inr ⟨i, s⟩) = stackBelow (γ.toFun (.inr ⟨i, t⟩))) ∧
        ((s : ℝ) = (1 + t) / 2 → f (.inr ⟨i, s⟩) = stackAbove (γ'.toFun (.inr ⟨i, t⟩))) := by
  have e0 : ∀ (β : StringLink x) (i : x.pattern.arcs), β.toFun (.inr ⟨i, 0⟩) = (x.point i, 0) :=
    fun β i => β.toFun_boundaryPoint (i, false)
  have e1 : ∀ (β : StringLink x) (i : x.pattern.arcs), β.toFun (.inr ⟨i, 1⟩) = (x.point i, 1) :=
    fun β i => β.toFun_boundaryPoint (i, true)
  have cs : ∀ (β : StringLink x) (i : x.pattern.arcs),
      Continuous fun t : I => β.toFun (.inr ⟨i, t⟩) :=
    fun β i => β.toFun.continuous.comp (continuous_inr.comp continuous_sigmaMk)
  have hj : ∀ i : x.pattern.arcs,
      stackBelow (γ.toFun (.inr ⟨i, 1⟩)) = stackAbove (γ'.toFun (.inr ⟨i, 0⟩)) := by
    intro i
    rw [e1, e0]
    refine Prod.ext rfl (Subtype.ext ?_)
    change ((1 : ℝ)) / 2 = (1 + 0) / 2
    norm_num
  let a : ∀ i : x.pattern.arcs, Path (stackBelow (γ.toFun (.inr ⟨i, 0⟩)))
      (stackBelow (γ.toFun (.inr ⟨i, 1⟩))) := fun i =>
    { toFun := fun t => stackBelow (γ.toFun (.inr ⟨i, t⟩))
      continuous_toFun := continuous_stackBelow.comp (cs γ i)
      source' := rfl
      target' := rfl }
  let b : ∀ i : x.pattern.arcs, Path (stackAbove (γ'.toFun (.inr ⟨i, 0⟩)))
      (stackAbove (γ'.toFun (.inr ⟨i, 1⟩))) := fun i =>
    { toFun := fun t => stackAbove (γ'.toFun (.inr ⟨i, t⟩))
      continuous_toFun := continuous_stackAbove.comp (cs γ' i)
      source' := rfl
      target' := rfl }
  let c : ∀ i : x.pattern.arcs, Path (stackBelow (γ.toFun (.inr ⟨i, 0⟩)))
      (stackAbove (γ'.toFun (.inr ⟨i, 1⟩))) := fun i => (a i).trans ((b i).cast (hj i) rfl)
  let f : C(x.pattern.Source, S × Icc (0 : ℝ) 1) :=
    ⟨Sum.elim (fun q => q.1.elim) fun q => c q.1 q.2,
      (continuous_sigma_iff.2 fun q => q.elim).sumElim
        (continuous_sigma_iff.2 fun i => (c i).continuous)⟩
  have hf : ∀ i (s : I), f (.inr ⟨i, s⟩) = c i s := fun _ _ => rfl
  have hst : ∀ i (s t : I),
      ((s : ℝ) = t / 2 → f (.inr ⟨i, s⟩) = stackBelow (γ.toFun (.inr ⟨i, t⟩))) ∧
        ((s : ℝ) = (1 + t) / 2 → f (.inr ⟨i, s⟩) = stackAbove (γ'.toFun (.inr ⟨i, t⟩))) := by
    intro i s t
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · have hle : (s : ℝ) ≤ 1 / 2 := by rw [hs]; linarith [t.2.2]
      rw [hf, Path.trans_apply, dif_pos hle]
      have ht : (⟨2 * s, (mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hle⟩⟩ : I) = t :=
        Subtype.ext (by change 2 * (s : ℝ) = t; rw [hs]; ring)
      rw [ht]
      rfl
    · rw [hf, Path.trans_apply]
      split_ifs with hle
      · have ht0 : (t : ℝ) = 0 := le_antisymm (by linarith) t.2.1
        have hs1 : (⟨2 * s, (mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hle⟩⟩ : I) = 1 :=
          Subtype.ext (by change 2 * (s : ℝ) = 1; rw [hs, ht0]; ring)
        have t0 : t = 0 := Subtype.ext ht0
        rw [hs1, t0]
        exact (a i).target.trans (hj i)
      · have ht : (⟨2 * s - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hle).le, s.2.2⟩⟩ : I) = t :=
          Subtype.ext (by change 2 * (s : ℝ) - 1 = t; rw [hs]; ring)
        rw [Path.cast_coe, ht]
        rfl
  refine ⟨f, fun ⟨i, e⟩ => ?_, ?_, hst⟩
  · cases e
    · change f (.inr ⟨i, 0⟩) = (x.point i, 0)
      rw [(hst i 0 0).1 (by simp), e0]
      exact Prod.ext rfl (Subtype.ext (by change (0 : ℝ) / 2 = 0; norm_num))
    · change f (.inr ⟨i, 1⟩) = (x.point i, 1)
      rw [(hst i 1 1).2 (by norm_num), e1]
      exact Prod.ext rfl (Subtype.ext (by change (1 + (1 : ℝ)) / 2 = 1; norm_num))
  · rintro (⟨q, _⟩ | ⟨i, s⟩) hp
    · exact q.elim
    have hs0 : (s : ℝ) ≠ 0 := fun h => hp ⟨(i, false), by
      change (Sum.inr ⟨i, 0⟩ : x.pattern.Source) = Sum.inr ⟨i, s⟩
      rw [show s = 0 from Subtype.ext h]⟩
    have hs1 : (s : ℝ) ≠ 1 := fun h => hp ⟨(i, true), by
      change (Sum.inr ⟨i, 1⟩ : x.pattern.Source) = Sum.inr ⟨i, s⟩
      rw [show s = 1 from Subtype.ext h]⟩
    have mi : ∀ (β : StringLink x) (t : I), (t : ℝ) ≠ 0 → (t : ℝ) ≠ 1 →
        β.toFun (.inr ⟨i, t⟩) ∈ (𝓢.prod (𝓡∂ 1)).interior (S × Icc (0 : ℝ) 1) := by
      intro β t h0 h1
      refine β.mem_interior _ ?_
      rintro ⟨⟨j, _ | _⟩, hj'⟩
      · exact h0 (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj hj')).2)).symm
      · exact h1 (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj hj')).2)).symm
    rw [mem_interior_prod_iff]
    rcases exists_half s with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [(hst i s t).1 ht]
      by_cases h1 : (t : ℝ) = 1
      · rw [show t = 1 from Subtype.ext h1, e1]
        refine ⟨x.point_mem_interior i, ?_, ?_⟩ <;> change (1 : ℝ) / 2 ≠ _ <;> norm_num
      · have h0 : (t : ℝ) ≠ 0 := fun h => hs0 (by rw [ht, h]; ring)
        obtain ⟨m1, m2, m3⟩ := (mem_interior_prod_iff _).1 (mi γ t h0 h1)
        refine ⟨m1, ?_, ?_⟩ <;> change (_ : ℝ) / 2 ≠ _
        · exact div_ne_zero m2 two_ne_zero
        · intro h; linarith [(γ.toFun (.inr ⟨i, t⟩)).2.2.2]
    · rw [(hst i s t).2 ht]
      have h1 : (t : ℝ) ≠ 1 := fun h => hs1 (by rw [ht, h]; ring)
      by_cases h0 : (t : ℝ) = 0
      · rw [show t = 0 from Subtype.ext h0, e0]
        refine ⟨x.point_mem_interior i, ?_, ?_⟩ <;> change (1 + (0 : ℝ)) / 2 ≠ _ <;> norm_num
      · obtain ⟨m1, m2, m3⟩ := (mem_interior_prod_iff _).1 (mi γ' t h0 h1)
        refine ⟨m1, ?_, ?_⟩ <;> change (1 + _ : ℝ) / 2 ≠ _
        · intro h; linarith [(γ'.toFun (.inr ⟨i, t⟩)).2.2.1]
        · intro h; exact m3 (by linarith)

end SurfaceMarking.StringLink
