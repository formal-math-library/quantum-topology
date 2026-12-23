/-
A rectangle collapses onto the region inside a loop.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Orientable.LoopRegion
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.HeightCollapse
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.TreeBody

/-!
# Cutting down a rectangle

A convex body with some of its faces through one point collapses onto these faces, being a cone
from that point on the others.  So a rectangle round the region inside a loop collapses onto it,
one line of the border after the other, the two crossing ones last.

* `HandleCalculus.Shadow.polyhedronCollapses_cut`: the collapse onto faces through a point.
* `HandleCalculus.Shadow.IsLoopShape.polyhedronCollapses_rectangle`: the rectangle.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex
open Canon (coneOver halfSpaceInter)
open Canon.GluingSpines

namespace HandleCalculus.Shadow

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
/-- A convex body collapses onto its faces through a point at which the other inequalities are
strict. -/
theorem polyhedronCollapses_cut (L M : Finset (E →ᴬ[ℝ] ℝ)) {a : E} (hL : ∀ ℓ ∈ L, 0 < ℓ a)
    (hM : ∀ m ∈ M, m a = 0) (hne : M.Nonempty)
    (hb : Bornology.IsBounded (halfSpaceInter (L ∪ M))) :
    PolyhedronCollapses (halfSpaceInter (L ∪ M))
      {x ∈ halfSpaceInter (L ∪ M) | ∃ m ∈ M, m x = 0} := by
  set K := halfSpaceInter (L ∪ M)
  have hK : ∀ {x}, x ∈ K ↔ (∀ ℓ ∈ L, 0 ≤ ℓ x) ∧ ∀ m ∈ M, 0 ≤ m x := fun {x} => by
    simp [K, halfSpaceInter, or_imp, forall_and]
  set B : Set E := {x ∈ K | ∃ ℓ ∈ L, ℓ x = 0}
  set P : Set E := {x ∈ B | ∃ m ∈ M, m x = 0}
  have hline : ∀ (ℓ : E →ᴬ[ℝ] ℝ) (x : E) (t : ℝ),
      ℓ (a + t • (x - a)) = ℓ a + t * (ℓ x - ℓ a) := fun ℓ x t => by
    have h := (ℓ : E →ᵃ[ℝ] ℝ).map_vadd a (t • (x - a))
    simp only [vadd_eq_add, ContinuousAffineMap.coe_toAffineMap, map_smul, smul_eq_mul] at h
    rw [add_comm a, h, ← vsub_eq_sub x a, AffineMap.linearMap_vsub]
    simp [add_comm]
  have hsec : ∀ (N : Finset (E →ᴬ[ℝ] ℝ)), N ⊆ L ∪ M →
      IsCompactPolyhedron {x ∈ K | ∀ n ∈ N, n x = 0} := fun N hN => by
    have : {x ∈ K | ∀ n ∈ N, n x = 0} = halfSpaceInter (L ∪ M ∪ N.image fun n => -n) := by
      ext x
      simp only [K, halfSpaceInter, mem_ofPred_eq, Finset.mem_union, Finset.mem_image, or_imp,
        forall_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        ContinuousAffineMap.coe_neg, Pi.neg_apply, neg_nonneg]
      refine ⟨fun ⟨h, h'⟩ => ⟨h, fun n hn => (h' n hn).le⟩, fun ⟨h, h'⟩ => ⟨h, fun n hn => ?_⟩⟩
      refine le_antisymm (h' n hn) ?_
      exact (Finset.mem_union.1 (hN hn)).elim (h.1 n) (h.2 n)
    rw [this]
    exact isCompactPolyhedron_halfSpaceInter _ (hb.subset fun x hx n hn =>
      hx n (Finset.mem_union_left _ hn))
  have hBc : IsCompactPolyhedron B := by
    have : B = ⋃ ℓ : L, {x ∈ K | ∀ n ∈ ({(ℓ : E →ᴬ[ℝ] ℝ)} : Finset _), n x = 0} := by
      ext x
      simp [B]
    rw [this]
    exact isCompactPolyhedron_iUnion fun ℓ => hsec _ (by simp [ℓ.2])
  have hPc : IsCompactPolyhedron P := by
    have : P = ⋃ p : L × M,
        {x ∈ K | ∀ n ∈ ({(p.1 : E →ᴬ[ℝ] ℝ), (p.2 : E →ᴬ[ℝ] ℝ)} : Finset _), n x = 0} := by
      ext x
      simp [P, B]
      tauto
    rw [this]
    exact isCompactPolyhedron_iUnion fun p => hsec _ (by simp [Finset.insert_subset_iff, p.2.2])
  have hr : IsRadialBase a B := isRadialBase_boundary hL fun p hp =>
    ⟨fun ℓ hℓ => (hK.1 hp.1).1 ℓ hℓ, hp.2⟩
  have haK : a ∈ K := hK.2 ⟨fun ℓ hℓ => (hL ℓ hℓ).le, fun m hm => (hM m hm).ge⟩
  have hray : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ K := fun x hx t ht =>
    hK.2 ⟨fun ℓ hℓ => by
        rw [hline]
        nlinarith [mul_nonneg ht.1 ((hK.1 hx).1 ℓ hℓ), mul_nonneg (sub_nonneg.2 ht.2) (hL ℓ hℓ).le],
      fun m hm => by
        rw [hline, hM m hm]
        simpa using mul_nonneg ht.1 ((hK.1 hx).2 m hm)⟩
  have hexit : ∀ x ∈ K, x ≠ a → ∃ s : ℝ, 1 ≤ s ∧ a + s • (x - a) ∈ B := by
    intro x hx hxa
    set L' := L.filter fun ℓ => ℓ x < ℓ a
    have hne' : L'.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have hall : ∀ ℓ ∈ L, ℓ a ≤ ℓ x := fun ℓ hℓ => by
        by_contra hlt
        exact Finset.notMem_empty ℓ (h ▸ Finset.mem_filter.2 ⟨hℓ, not_le.1 hlt⟩)
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
      have hxa' : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
      let t : ℝ := (|R| + ‖a‖ + 1) / ‖x - a‖
      have ht : 0 ≤ t := by positivity
      have hmem : a + t • (x - a) ∈ K := hK.2 ⟨fun ℓ hℓ => by
          rw [hline]
          nlinarith [hall ℓ hℓ, hL ℓ hℓ, mul_nonneg ht (sub_nonneg.2 (hall ℓ hℓ))],
        fun m hm => by
          rw [hline, hM m hm]
          simpa using mul_nonneg ht ((hK.1 hx).2 m hm)⟩
      have h1 := hR _ hmem
      have h2 : t * ‖x - a‖ = |R| + ‖a‖ + 1 := div_mul_cancel₀ _ hxa'.ne'
      have h3 : ‖t • (x - a)‖ ≤ ‖a + t • (x - a)‖ + ‖a‖ := by
        simpa using norm_sub_le (a + t • (x - a)) a
      rw [norm_smul, Real.norm_of_nonneg ht, h2] at h3
      linarith [le_abs_self R]
    obtain ⟨ℓ₀, hℓ₀, hmin⟩ := L'.exists_min_image (fun ℓ => ℓ a / (ℓ a - ℓ x)) hne'
    obtain ⟨hℓ₀L, hlt⟩ := Finset.mem_filter.1 hℓ₀
    let s : ℝ := ℓ₀ a / (ℓ₀ a - ℓ₀ x)
    have hs1 : 1 ≤ s :=
      (one_le_div (by linarith)).2 (by linarith [(hK.1 hx).1 ℓ₀ hℓ₀L])
    refine ⟨s, hs1, hK.2 ⟨fun ℓ hℓ => ?_, fun m hm => ?_⟩, ℓ₀, hℓ₀L, ?_⟩
    · rw [hline]
      rcases lt_or_ge (ℓ x) (ℓ a) with h | h
      · have h1 := hmin ℓ (Finset.mem_filter.2 ⟨hℓ, h⟩)
        have h2 : s * (ℓ a - ℓ x) ≤ ℓ a := (le_div_iff₀ (by linarith)).1 h1
        linarith
      · nlinarith [hL ℓ hℓ, mul_nonneg (zero_le_one.trans hs1) (sub_nonneg.2 h)]
    · rw [hline, hM m hm]
      simpa using mul_nonneg (zero_le_one.trans hs1) ((hK.1 hx).2 m hm)
    · have hne'' : ℓ₀ a - ℓ₀ x ≠ 0 := (sub_pos.2 hlt).ne'
      rw [hline]
      simp only [s]
      field_simp
      ring
  have hback : ∀ (x : E) (s : ℝ), 1 ≤ s → x = a + s⁻¹ • (a + s • (x - a) - a) := fun x s hs => by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by linarith : s ≠ 0), one_smul,
      add_sub_cancel]
  have eK : K = insert a (coneOver a B) := by
    refine subset_antisymm (fun x hx => ?_) (insert_subset haK ?_)
    · rcases eq_or_ne x a with rfl | hxa
      · exact Or.inl rfl
      obtain ⟨s, hs, hsB⟩ := hexit x hx hxa
      exact Or.inr ⟨(_, s⁻¹), ⟨hsB, inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ hs⟩,
        (hback x s hs).symm⟩
    · rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      exact hray p hp.1 t ht
  have eP : {x ∈ K | ∃ m ∈ M, m x = 0} = insert a (coneOver a P) := by
    refine subset_antisymm ?_ (insert_subset ⟨haK, hne.choose, hne.choose_spec,
      hM _ hne.choose_spec⟩ ?_)
    · rintro x ⟨hx, m, hm, hmx⟩
      rcases eq_or_ne x a with rfl | hxa
      · exact Or.inl rfl
      obtain ⟨s, hs, hsB⟩ := hexit x hx hxa
      exact Or.inr ⟨(_, s⁻¹), ⟨⟨hsB, m, hm, by simp [hline, hM m hm, hmx]⟩,
        inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ hs⟩, (hback x s hs).symm⟩
    · rintro _ ⟨⟨p, t⟩, ⟨⟨hp, m, hm, hmp⟩, ht⟩, rfl⟩
      exact ⟨hray p hp.1 t ht, m, hm, by simp [hline, hM m hm, hmp]⟩
  rw [eP, eK]
  exact polyhedronCollapses_cone hBc hPc (fun _ h => h.1) hr

open Classical in
/-- A convex body collapses onto the part where one of some inequalities through a point holds,
provided the others are strict there. -/
theorem polyhedronCollapses_keep (L M : Finset (E →ᴬ[ℝ] ℝ)) {a : E} (hL : ∀ ℓ ∈ L, 0 < ℓ a)
    (hM : ∀ m ∈ M, m a = 0) (hne : M.Nonempty) (hb : Bornology.IsBounded (halfSpaceInter L)) :
    PolyhedronCollapses (halfSpaceInter L) {x ∈ halfSpaceInter L | ∃ m ∈ M, 0 ≤ m x} := by
  set M' := M.image fun m => -m
  have hsub : halfSpaceInter (L ∪ M') ⊆ halfSpaceInter L := fun x hx n hn =>
    hx n (Finset.mem_union_left _ hn)
  have hmem : ∀ {x}, x ∈ halfSpaceInter (L ∪ M') ↔
      x ∈ halfSpaceInter L ∧ ∀ m ∈ M, m x ≤ 0 := fun {x} => by
    simp [M', halfSpaceInter, or_imp, forall_and]
  have h := polyhedronCollapses_cut L M' hL (a := a) (by simpa [M'] using hM)
    (hne.image _) (hb.subset hsub)
  have hkeep : IsCompactPolyhedron {x ∈ halfSpaceInter L | ∃ m ∈ M, 0 ≤ m x} := by
    have : {x ∈ halfSpaceInter L | ∃ m ∈ M, 0 ≤ m x} =
        ⋃ m : M, halfSpaceInter (insert (m : E →ᴬ[ℝ] ℝ) L) := by
      ext x
      simp [halfSpaceInter]
      tauto
    rw [this]
    exact isCompactPolyhedron_iUnion fun m => isCompactPolyhedron_halfSpaceInter _
      (hb.subset fun x hx n hn => hx n (Finset.mem_insert_of_mem hn))
  have h' := collapse_union h hkeep fun x ⟨hx, _, m, hm, hmx⟩ =>
    ⟨hx, -m, Finset.mem_image_of_mem _ hm, by simp [le_antisymm ((hmem.1 hx).2 m hm) hmx]⟩
  convert h' using 1
  · refine subset_antisymm (fun x hx => ?_) (union_subset hsub fun x hx => hx.1)
    by_cases hcase : ∃ m ∈ M, 0 ≤ m x
    · exact Or.inr ⟨hx, hcase⟩
    · push Not at hcase
      exact Or.inl (hmem.2 ⟨hx, fun m hm => (hcase m hm).le⟩)
  · refine (union_eq_right.2 fun x hx => ?_).symm
    obtain ⟨hx, n, hn, hnx⟩ := hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact ⟨hsub hx, m, hm, by simp at hnx; linarith⟩

end Cut

/-- The four sides of a rectangle. -/
def rectangleSides (σ ρ : ℝ) : Fin 4 → ℝ × ℝ →ᴬ[ℝ] ℝ :=
  ![leftOf (σ, -ρ) (σ, ρ), leftOf (σ, ρ) (-σ, ρ), leftOf (-σ, ρ) (-σ, -ρ),
    leftOf (-σ, -ρ) (σ, -ρ)]

/-- The rectangle by its sides. -/
theorem mem_rectangle_iff {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {p : ℝ × ℝ} :
    (∀ k, 0 ≤ rectangleSides σ ρ k p) ↔ |p.1| ≤ σ ∧ |p.2| ≤ ρ := by
  obtain ⟨a, b⟩ := p
  simp only [Fin.forall_fin_succ, rectangleSides, Matrix.cons_val_zero, Matrix.cons_val_succ,
    leftOf_apply, Canon.Link.planeCross, abs_le, IsEmpty.forall_iff, and_true]
  simp only [Prod.fst_sub, Prod.snd_sub]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

open Classical in
/-- A rectangle round the loop collapses onto the region inside it. -/
theorem IsLoopShape.polyhedronCollapses_rectangle {c : Fin 7 → ℝ × ℝ} (hc : IsLoopShape c)
    {σ ρ : ℝ} (hσ : 9 / 10 ≤ σ) (hρ : 9 / 10 ≤ ρ) :
    PolyhedronCollapses {p : ℝ × ℝ | |p.1| ≤ σ ∧ |p.2| ≤ ρ} (loopRegion c) := by
  obtain ⟨h12, h22, h42, h23, h33, h04, h34, h44, h05, h15, h35⟩ := hc.corner
  obtain ⟨e0, e1, e2, e3, e4⟩ := loopSide_eq c
  set F : Finset (ℝ × ℝ →ᴬ[ℝ] ℝ) := Finset.univ.image (rectangleSides σ ρ) with hF
  have hFi : ∀ {p}, p ∈ halfSpaceInter F ↔ |p.1| ≤ σ ∧ |p.2| ≤ ρ := fun {p} => by
    rw [← mem_rectangle_iff (by linarith) (by linarith)]
    simp [hF, halfSpaceInter]
  have hin : ∀ p ∈ loopRegion c, ∀ ℓ ∈ F, 0 < ℓ p := fun p hp => by
    obtain ⟨a, b⟩ := hc.abs_lt hp
    rw [_root_.abs_lt] at a b
    intro ℓ hℓ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hℓ
    fin_cases k <;> simp [rectangleSides, leftOf_apply, Canon.Link.planeCross] <;> nlinarith
  have hb : ∀ L : Finset (ℝ × ℝ →ᴬ[ℝ] ℝ), F ⊆ L → Bornology.IsBounded (halfSpaceInter L) :=
    fun L hL => (Metric.isBounded_Icc ((-σ, -ρ) : ℝ × ℝ) (σ, ρ)).subset fun p hp => by
      obtain ⟨a, b⟩ := hFi.1 fun ℓ hℓ => hp ℓ (hL hℓ)
      rw [abs_le] at a b
      exact ⟨⟨a.1, b.1⟩, a.2, b.2⟩
  have z : ∀ (a b : ℝ × ℝ), leftOf a b a = 0 ∧ leftOf a b b = 0 := fun a b =>
    ⟨by simpa using leftOf_self a b 0, by simpa using leftOf_self a b 1⟩
  -- one line
  have step : ∀ (j : Fin 5) (L : Finset (ℝ × ℝ →ᴬ[ℝ] ℝ)) (a : ℝ × ℝ), F ⊆ L →
      a ∈ loopRegion c → loopSide c j a = 0 → (∀ ℓ ∈ L, ℓ ∉ F → 0 < ℓ a) →
      PolyhedronCollapses (halfSpaceInter L) (halfSpaceInter (insert (loopSide c j) L)) := by
    intro j L a hL ha h0 hpos
    have h := polyhedronCollapses_keep L {loopSide c j} (a := a)
      (fun ℓ hℓ => if hF' : ℓ ∈ F then hin a ha ℓ hF' else hpos ℓ hℓ hF')
      (by simpa using h0) (Finset.singleton_nonempty _) (hb L hL)
    have e : {x ∈ halfSpaceInter L | ∃ m ∈ ({loopSide c j} : Finset _), 0 ≤ m x} =
        halfSpaceInter (insert (loopSide c j) L) := by
      ext x
      simp [halfSpaceInter, and_comm]
    exact e ▸ h
  obtain ⟨x, hx, x3, x4, x0, x1, x2⟩ : ∃ x, x ∈ loopRegion c ∧ loopSide c 3 x = 0 ∧
      loopSide c 4 x = 0 ∧ 0 < loopSide c 0 x ∧ 0 < loopSide c 1 x ∧ 0 < loopSide c 2 x := by
    have u := hc.inner 4 (by decide)
    set t := loopSide c 4 (c 1) / (loopSide c 4 (c 1) - loopSide c 4 (c 2))
    have hd : 0 < loopSide c 4 (c 1) - loopSide c 4 (c 2) := by linarith
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos u hd, (div_lt_one hd).2 (by linarith)⟩
    have p3 : loopSide c 3 (c 1 + t • (c 2 - c 1)) = 0 := e3 ▸ leftOf_self _ _ _
    have p0 := pos_of_ends ht (hc.inner 0 (by decide)).le
      (e0 ▸ (z _ _).1 : loopSide c 0 (c 2) = 0).ge (Or.inl (hc.inner 0 (by decide)))
    have p1 := pos_of_ends ht (hc.inner 1 (by decide)).le h12.le (Or.inr h12)
    have p2 := pos_of_ends ht (hc.inner 2 (by decide)).le h22.le (Or.inr h22)
    refine ⟨_, ⟨p0.le, p1.le, p2.le, Or.inl p3.ge⟩, p3, ?_, p0, p1, p2⟩
    rw [apply_add_smul]
    simp only [t]
    field_simp
    ring
  have q2 : c 2 ∈ loopRegion c :=
    ⟨(e0 ▸ (z _ _).1 : loopSide c 0 (c 2) = 0).ge, h12.le, h22.le,
      Or.inl (e3 ▸ (z _ _).2 : loopSide c 3 (c 2) = 0).ge⟩
  have q4 : c 4 ∈ loopRegion c :=
    ⟨h04.le, (e1 ▸ (z _ _).2 : loopSide c 1 (c 4) = 0).ge,
      (e2 ▸ (z _ _).1 : loopSide c 2 (c 4) = 0).ge, Or.inl h34.le⟩
  have q5 : c 5 ∈ loopRegion c :=
    ⟨h05.le, h15.le, (e2 ▸ (z _ _).2 : loopSide c 2 (c 5) = 0).ge,
      Or.inr (e4 ▸ (z _ _).1 : loopSide c 4 (c 5) = 0).ge⟩
  have s0 := step 0 F (c 2) subset_rfl q2 (e0 ▸ (z _ _).1) fun ℓ hℓ h => absurd hℓ h
  have s1 := step 1 _ (c 4) (Finset.subset_insert _ F) q4 (e1 ▸ (z _ _).2) fun ℓ hℓ h => by
    obtain rfl := (Finset.mem_insert.1 hℓ).resolve_right h
    exact h04
  have s2 := step 2 _ (c 5) ((Finset.subset_insert _ F).trans (Finset.subset_insert _ _)) q5
    (e2 ▸ (z _ _).2) fun ℓ hℓ h => by
      simp only [Finset.mem_insert] at hℓ
      rcases hℓ with rfl | rfl | hℓ
      exacts [h15, h05, absurd hℓ h]
  set L := insert (loopSide c 2) (insert (loopSide c 1) (insert (loopSide c 0) F))
  have s3 := polyhedronCollapses_keep L {loopSide c 3, loopSide c 4} (a := x) (fun ℓ hℓ => by
      simp only [L, Finset.mem_insert] at hℓ
      rcases hℓ with rfl | rfl | rfl | hℓ
      exacts [x2, x1, x0, hin x hx ℓ hℓ])
    (by simp [x3, x4]) (by simp)
    (hb L fun ℓ hℓ => by simp [L, hℓ])
  convert polyhedronCollapses_trans s0 (polyhedronCollapses_trans s1
    (polyhedronCollapses_trans s2 s3)) using 1
  · ext p
    exact hFi.symm
  · ext p
    refine ⟨fun h => ⟨fun ℓ hℓ => ?_, ?_⟩, fun ⟨h, h'⟩ => ⟨h _ (by simp [L]), h _ (by simp [L]),
      h _ (by simp [L]), by simpa using h'⟩⟩
    · simp only [L, Finset.mem_insert] at hℓ
      rcases hℓ with rfl | rfl | rfl | hℓ
      exacts [h.2.2.1, h.2.1, h.1, (hin p h ℓ hℓ).le]
    · simpa using h.2.2.2

end HandleCalculus.Shadow
