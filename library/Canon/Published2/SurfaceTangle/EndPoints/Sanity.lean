/-
Tests for tangles with prescribed end points on the surface.
-/
import Canon.Lemmas.Links2.SurfaceTangle.EndPoints
import Canon.Lemmas.Skein.ArcTangle
import Canon.Published2.SurfaceTangle.EndPoints
import Canon.Skein.RelativeFramedLink

/-!
# Tests for tangles with prescribed end points

An arc across the strip has its ends over the two end points of its projection, and neither over one
of them alone nor over one of them taken twice.  The number of points is even, they lie on the
boundary, and a tangle has no end over any other point.

The tangles of a surface with marked points, which end over marked points, are those with their ends
over some list of marked points.  A tangle that is a relative framed link has one end over each marked
point.
-/

namespace Published2.EndPointsSanity

open scoped Manifold ContDiff
open Set Skein SurfaceTangle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {L : Type*} {T : SurfaceTangle I S L} {ι : Type*} {x : ι → S}

/-- The ends of a tangle lie over boundary points. -/
theorem mem_boundary (h : HasEndsOver T x) (i : ι) : x i ∈ I.boundary S := by
  obtain ⟨e, he⟩ := h
  obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe (e i)
  rw [← e.symm_apply_apply i, ← hp, ← he]
  exact p.2.2

/-- The tangle has no end over any other point. -/
theorem exists_eq_fst (h : HasEndsOver T x) {p : S × ℝ} (hp : p ∈ T.1.1)
    (hb : p.1 ∈ I.boundary S) : ∃ i, x i = p.1 := by
  obtain ⟨e, he⟩ := h
  exact ⟨_, (he ⟨p, hp, hb⟩).symm⟩

/-- The tangles of a surface with the set `P` of marked points, whose ends lie over `P`, are those
that have their ends over some list of points of `P`. -/
theorem exists_hasEndsOver_iff [T2Space S] {P : Set S} :
    (∃ (n : ℕ) (y : Fin n → P), HasEndsOver T fun i => (y i : S)) ↔
      ∀ p ∈ T.1.1, p.1 ∈ I.boundary S → p.1 ∈ P := by
  constructor
  · rintro ⟨n, y, hy⟩ p hp hb
    obtain ⟨i, hi⟩ := exists_eq_fst hy hp hb
    exact hi ▸ (y i).2
  · intro h
    obtain ⟨m, ⟨f⟩⟩ := exists_equiv_ends T
    have := Finite.of_equiv _ f.symm
    choose q hq using ConnectedComponents.surjective_coe
      (α := ↥(T.1.1 ∩ Prod.fst ⁻¹' I.boundary S))
    refine ⟨_, fun i => ⟨(q ((Finite.equivFin _).symm i)).1.1, h _ (q _).2.1 (q _).2.2⟩,
      (Finite.equivFin _).symm, fun p => fst_eq_of_mk_eq ?_⟩
    simp only [Equiv.symm_symm, Equiv.symm_apply_apply]
    exact (hq _).symm

/-- The number of points is even. -/
theorem even_card [T2Space S] (h : HasEndsOver T x) : Even (Nat.card ι) := by
  obtain ⟨e, -⟩ := h
  obtain ⟨m, ⟨f⟩⟩ := exists_equiv_ends T
  rw [Nat.card_congr (e.trans f), Nat.card_prod]
  exact ⟨m, by simp [mul_two]⟩

/-- The points may be listed in any order. -/
theorem hasEndsOver_comp_iff {κ : Type*} (f : κ ≃ ι) : HasEndsOver T (x ∘ f) ↔ HasEndsOver T x := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨f.symm.trans e, fun p => by simp [he p]⟩
  · rintro ⟨e, he⟩
    exact ⟨f.trans e, fun p => by simp [he p]⟩

/-- The empty tangle has its ends over no points. -/
theorem hasEndsOver_empty (x : Empty → S) : HasEndsOver (SurfaceTangle.empty I S L) x := by
  have : IsEmpty (ConnectedComponents
      ↥((SurfaceTangle.empty I S L).1.1 ∩ Prod.fst ⁻¹' I.boundary S)) :=
    ⟨fun c => by obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c; exact p.2.1⟩
  exact ⟨Equiv.equivOfIsEmpty _ _, fun p => p.2.1.elim⟩

/-- A tangle that is a relative framed link of the surface with the set `P` of marked points has
one end over each marked point. -/
theorem hasEndsOver_of_isRelativeFramedLink [T2Space S]
    {g : Bundle.RiemannianMetric fun x : S => TangentSpace I x} {P : Set S}
    (h : IsRelativeFramedLink I g P T.1.1) : HasEndsOver T ((↑) : P → S) := by
  obtain ⟨n, m, c, a, ⟨hsys, -, hend, hP, -⟩, hT⟩ := h
  have hmem : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (t, s) ∈ bandRect := by
    rintro t (rfl | rfl) s hs <;> exact ⟨by simp, hs⟩
  have hends : ∀ p ∈ T.1.1, p.1 ∈ I.boundary S →
      ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), ∃ s ∈ Icc (-1 : ℝ) 1, a j (t, s) = p := by
    intro p hp hb
    have hb' := TangleStack.mem_boundary_prod_real_iff.2 hb
    rw [hT] at hp
    rcases hp with hp | hp
    · exact absurd hb' (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint p).1
        (HalfPlaneBand.bandSet_subset_interior hsys.1 hp))
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact ⟨j, q.1, (hsys.2.2.2.2.1 j q hq).1 hb', q.2, hq.2, rfl⟩
  refine (hasEndsOver_iff_of_injective Subtype.val_injective).2 ⟨fun x => ?_, fun p hp hb => ?_⟩
  · obtain ⟨j, t, ht, he⟩ : (x.1, (0 : ℝ)) ∈ {q | ∃ j, ∃ t ∈ ({0, 1} : Set ℝ), a j (t, 0) = q} :=
      hP ▸ mem_image_of_mem _ x.2
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
    have hxb : x.1 ∈ I.boundary S := TangleStack.mem_boundary_prod_real_iff.1
      (he ▸ (hsys.2.2.2.2.1 j _ (hmem t ht 0 h0)).2 ht : (x.1, (0 : ℝ)) ∈ _)
    have hfib : T.1.1 ∩ Prod.fst ⁻¹' {x.1} = (fun s => a j (t, s)) '' Icc (-1) 1 := by
      ext p
      constructor
      · rintro ⟨hp, hpx⟩
        obtain ⟨j', t', ht', s, hs, rfl⟩ := hends p hp ((show p.1 = x.1 from hpx) ▸ hxb)
        have e1 : (a j' (t', 0)).1 = x.1 := ((hend j' t' ht').1 s hs).symm.trans hpx
        obtain ⟨y, hy, e2⟩ : a j' (t', 0) ∈ (fun p => (p, (0 : ℝ))) '' P := hP ▸ ⟨j', t', ht', rfl⟩
        have e3 : a j' (t', 0) = a j (t, 0) := by
          rw [he, ← e2, ← e1, ← e2]
        obtain ⟨rfl, e4⟩ := hsys.2.2.2.1 _ _ _ (hmem t' ht' 0 h0) _ (hmem t ht 0 h0) e3
        exact ⟨s, hs, by rw [(Prod.mk.inj e4).1]⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨hT ▸ .inr (mem_iUnion.2 ⟨j, _, hmem t ht s hs, rfl⟩), ?_⟩
        exact ((hend j t ht).1 s hs).trans (congrArg Prod.fst he)
    refine ⟨hxb, hfib ▸ (isConnected_Icc (by norm_num)).image _ ?_⟩
    exact (hsys.2.1 j).continuousOn.comp (by fun_prop) fun s hs => hmem t ht s hs
  · obtain ⟨j, t, ht, s, hs, rfl⟩ := hends p hp hb
    obtain ⟨y, hy, e⟩ : a j (t, 0) ∈ (fun p => (p, (0 : ℝ))) '' P := hP ▸ ⟨j, t, ht, rfl⟩
    exact ⟨⟨y, hy⟩, (congrArg Prod.fst e).trans ((hend j t ht).1 s hs).symm⟩

end General

section Examples

/-- The arc across the strip has its ends over the two ends of its projection. -/
theorem hasEndsOver_strip (h₀ h₁ : ℝ) :
    HasEndsOver (stripTangle h₀ h₁ 1 one_pos () ()) ![stripPath 0, stripPath 1] := by
  have h01 : (stripPath 0).1 ≠ (stripPath 1).1 := fun h => by
    have := congrArg Subtype.val h
    rw [stripPath_fst_coe (left_mem_Icc.2 zero_le_one),
      stripPath_fst_coe (right_mem_Icc.2 zero_le_one)] at this
    exact zero_ne_one this
  have hfib : ∀ t ∈ Icc (0 : ℝ) 1, IsConnected
      ((stripTangle h₀ h₁ 1 one_pos () ()).1.1 ∩ Prod.fst ⁻¹' {stripPath t}) := by
    intro t ht
    have : (stripTangle h₀ h₁ 1 one_pos () ()).1.1 ∩ Prod.fst ⁻¹' {stripPath t} =
        (fun s => (stripPath t, s)) '' Icc (h₀ + (h₁ - h₀) * t - 1) (h₀ + (h₁ - h₀) * t + 1) := by
      ext p
      constructor
      · rintro ⟨hp, hpt⟩
        have e : p.1 = stripPath t := hpt
        rw [mem_stripTangle_bands, e, stripPath_fst_coe ht, abs_le] at hp
        exact ⟨p.2, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, Prod.ext e.symm rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨?_, rfl⟩
        rw [mem_stripTangle_bands, stripPath_fst_coe ht, abs_le]
        exact ⟨rfl, by linarith [hs.1], by linarith [hs.2]⟩
    rw [this]
    exact (isConnected_Icc (by linarith)).image _ (by fun_prop)
  refine (hasEndsOver_iff_of_injective fun i j hij => ?_).2 ⟨fun i => ?_, fun p hp hb => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (congrArg Prod.fst hij) h01 |
      exact absurd (congrArg Prod.fst hij.symm) h01
  · fin_cases i
    · exact ⟨(stripPath_mem_boundary_iff (by simp)).2 (.inl rfl), hfib 0 (by simp)⟩
    · exact ⟨(stripPath_mem_boundary_iff (by simp)).2 (.inr rfl), hfib 1 (by simp)⟩
  · have h2 : p.1.2 = 0 := ((mem_stripTangle_bands _ _ _ _).1 hp).1
    have hp1 : p.1 = stripPath (p.1.1 : ℝ) :=
      Prod.ext (Subtype.ext (stripPath_fst_coe p.1.1.2).symm) h2
    rw [hp1] at hb ⊢
    rcases (stripPath_mem_boundary_iff p.1.1.2).1 hb with h | h
    · exact ⟨0, by rw [h]; rfl⟩
    · exact ⟨1, by rw [h]; rfl⟩

/-- It does not have a single end. -/
theorem not_hasEndsOver_strip (h₀ h₁ : ℝ) (x : Fin 1 → Icc (0 : ℝ) 1 × ℝ) :
    ¬ HasEndsOver (stripTangle h₀ h₁ 1 one_pos () ()) x := fun h => by
  have := even_card h
  simp at this

/-- It does not have both ends over the start of its projection. -/
theorem not_hasEndsOver_strip_twice (h₀ h₁ : ℝ) :
    ¬ HasEndsOver (stripTangle h₀ h₁ 1 one_pos () ()) fun _ : Fin 2 => stripPath 0 := fun h => by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hp : (stripPath 1, h₁) ∈ (stripTangle h₀ h₁ 1 one_pos () ()).1.1 := by
    rw [mem_stripTangle_bands, stripPath_fst_coe h1]
    exact ⟨rfl, by simp⟩
  obtain ⟨-, h2⟩ := exists_eq_fst h hp ((stripPath_mem_boundary_iff h1).2 (.inr rfl))
  have h3 := congrArg (fun q : Icc (0 : ℝ) 1 × ℝ => (q.1 : ℝ)) h2
  simp only [stripPath_fst_coe h1, stripPath_fst_coe (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)] at h3
  exact zero_ne_one h3

end Examples

end Published2.EndPointsSanity
