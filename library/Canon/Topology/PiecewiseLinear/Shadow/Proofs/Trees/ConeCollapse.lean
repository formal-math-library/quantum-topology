/-
Collapses of cones and of convex bodies.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.HandleCalculus.Collapse.Matching
import Canon.Other.Proofs.Lemmas.Manifold.PL.ConeExtension
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LinkInvariance

/-!
# Collapses of cones

A cone on a polyhedron collapses onto the cone on any polyhedron in its base, by taking away the
joins of the apex and the other simplices of the base together with these simplices.  So a convex
body collapses from an inner point onto the cone on any polyhedron in its boundary.

## Main results

* `HandleCalculus.Shadow.exists_coneComplex`: the complex of a cone.
* `HandleCalculus.Shadow.polyhedronCollapses_cone`: the collapse of cones.
* `HandleCalculus.Shadow.polyhedronCollapses_convexBody`: the collapse of convex bodies.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Geometry Geometry.SimplicialComplex
open Canon (coneOver halfSpaceInter)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of a simplex with apex `v`. -/
theorem mem_convexHull_insert_iff [DecidableEq E] {v : E} {s : Finset E} (hs : s.Nonempty)
    {x : E} : x ∈ convexHull ℝ ((insert v s : Finset E) : Set E) ↔
      ∃ p ∈ convexHull ℝ (s : Set E), ∃ t ∈ Icc (0 : ℝ) 1, x = v + t • (p - v) := by
  rw [Finset.coe_insert, convexHull_insert hs, convexJoin_singleton_left, mem_iUnion₂]
  simp only [segment_eq_image', mem_image, exists_prop, eq_comm]

/-- An apex off which each ray meets a simplex once is affinely independent of it. -/
theorem affineIndependent_insert_of_radial [DecidableEq E] {v : E} {B : Set E}
    (hr : IsRadialBase v B) {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hne : s.Nonempty) (hsB : convexHull ℝ (s : Set E) ⊆ B) :
    AffineIndependent ℝ ((↑) : ↥(insert v s) → E) := by
  have hvs : v ∉ s := fun h => hr.1 (hsB (subset_convexHull ℝ _ h))
  have hv : v ∉ affineSpan ℝ (s : Set E) := by
    intro hv
    obtain ⟨w, hw, hvw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (p := fun i : s => (i : E)) (k := ℝ) (by simpa using hv)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hvw
    have hk : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    have hk1 : (1 : ℝ) = ∑ _i : s, (s.card : ℝ)⁻¹ := by
      simp [hk.ne']
    let M : ℝ := 1 + ∑ i : s, |(s.card : ℝ)⁻¹ - w i| * s.card
    have hMpos : 0 < M := by
      have : 0 ≤ ∑ i : s, |(s.card : ℝ)⁻¹ - w i| * (s.card : ℝ) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) hk.le
      positivity
    let δ : ℝ := M⁻¹
    have hδ : 0 < δ := inv_pos.2 hMpos
    let u : s → ℝ := fun i => (s.card : ℝ)⁻¹ + δ * ((s.card : ℝ)⁻¹ - w i)
    have hu0 : ∀ i, 0 ≤ u i := fun i => by
      have h1 : |(s.card : ℝ)⁻¹ - w i| * s.card ≤ M := by
        have := Finset.single_le_sum (fun j _ => mul_nonneg (abs_nonneg
          ((s.card : ℝ)⁻¹ - w j)) hk.le) (Finset.mem_univ i)
        simp only [M]
        linarith
      have h2 : δ * |(s.card : ℝ)⁻¹ - w i| ≤ (s.card : ℝ)⁻¹ := by
        rw [inv_eq_one_div (s.card : ℝ)] at h1 ⊢
        rw [le_div_iff₀ hk, mul_assoc, inv_mul_le_one₀ hMpos]
        exact h1
      have h3 := mul_le_mul_of_nonneg_left (neg_abs_le ((s.card : ℝ)⁻¹ - w i)) hδ.le
      simp only [u]
      linarith
    have hu1 : ∑ i, u i = 1 := by
      simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw, ← hk1]
      ring
    set b : E := ∑ i : s, (s.card : ℝ)⁻¹ • (i : E) with hb
    have hbmem : b ∈ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun _ _ => (inv_pos.2 hk).le) hk1.symm
        fun i _ => subset_convexHull ℝ _ i.2
    have hb'mem : ∑ i, u i • (i : E) ∈ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun i _ => hu0 i) hu1
        fun i _ => subset_convexHull ℝ _ i.2
    have hb' : (∑ i, u i • (i : E)) - v = (1 + δ) • (b - v) := by
      simp only [u, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, sub_smul,
        Finset.sum_sub_distrib, ← hb, ← hvw, one_smul]
      module
    have he := hr.2 b (hsB hbmem) _ (hsB hb'mem) (1 + δ) (by linarith) hb'
    rw [he, add_smul, one_smul, left_eq_add, smul_eq_zero] at hb'
    rcases hb' with h | h
    · exact hδ.ne' h
    · exact hr.1 (hsB (sub_eq_zero.1 h ▸ hbmem))
  refine AffineIndependent.affineIndependent_of_notMem_span
    (i := (⟨v, Finset.mem_insert_self v s⟩ : ↥(insert v s))) ?_ ?_
  · exact hs.comp_embedding ⟨fun y : { y : ↥(insert v s) // y ≠ ⟨v, Finset.mem_insert_self v s⟩ } =>
      (⟨y.1.1, (Finset.mem_insert.1 y.1.2).resolve_left fun h => y.2 (Subtype.ext h)⟩ : s),
      fun y z h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))⟩
  · refine fun h => hv (affineSpan_mono ℝ ?_ h)
    rintro _ ⟨y, hy, rfl⟩
    exact (Finset.mem_insert.1 y.2).resolve_left fun e => hy (Subtype.ext e)

/-- The complex of a cone: the base, the apex and the joins. -/
theorem exists_coneComplex [DecidableEq E] {T : SimplicialComplex ℝ E} {v : E}
    (hr : IsRadialBase v T.space) :
    ∃ C : SimplicialComplex ℝ E,
      C.faces = T.faces ∪ {t | ∃ s, (s ∈ T.faces ∨ s = ∅) ∧ t = insert v s} ∧
      C.space = insert v (coneOver v T.space) := by
  have hvs : ∀ {s}, s ∈ T.faces → v ∉ convexHull ℝ (s : Set E) := fun hs h =>
    hr.1 (T.convexHull_subset_space hs h)
  have hdecomp : ∀ {s t : Finset E}, (s ∈ T.faces ∨ s = ∅) → t ∈ T.faces →
      convexHull ℝ ((insert v s : Finset E) : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ (s : Set E) := by
    rintro s t (hs | rfl) ht x ⟨hx, hxt⟩
    · obtain ⟨p, hp, l, hl, rfl⟩ := (mem_convexHull_insert_iff (T.nonempty_of_mem_faces hs)).1 hx
      rcases hl.1.eq_or_lt with rfl | hl0
      · exact absurd (by simpa using hxt) (hvs ht)
      · rwa [hr.2 p (T.convexHull_subset_space hs hp) _ (T.convexHull_subset_space ht hxt) l hl0
          (by abel)]
    · exact absurd (by simpa using hx : x = v) (fun h => hvs ht (h ▸ hxt))
  have hmono : ∀ {A B : Finset E} {S : Set E}, (A : Set E) ∩ (B : Set E) ⊆ S →
      convexHull ℝ ((A : Set E) ∩ (B : Set E)) ⊆ convexHull ℝ S := fun h => convexHull_mono h
  let C : SimplicialComplex ℝ E :=
    { faces := T.faces ∪ {t | ∃ s, (s ∈ T.faces ∨ s = ∅) ∧ t = insert v s}
      isRelLowerSet_faces := ?_
      indep := ?_
      inter_subset_convexHull := ?_ }
  · refine ⟨C, rfl, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
      rcases hu with hu | ⟨s, hs | rfl, rfl⟩
      · have h := Canon.add_smul_mem_coneOver (v := v) (T.convexHull_subset_space hu hxu)
          (right_mem_Icc.2 zero_le_one)
        rw [one_smul, add_sub_cancel] at h
        exact Or.inr h
      · obtain ⟨p, hp, l, hl, rfl⟩ :=
          (mem_convexHull_insert_iff (T.nonempty_of_mem_faces hs)).1 hxu
        exact Or.inr (Canon.add_smul_mem_coneOver (T.convexHull_subset_space hs hp) hl)
      · exact Or.inl (by simpa using hxu)
    · rcases hx with rfl | ⟨⟨p, l⟩, ⟨hp, hl⟩, rfl⟩
      · exact mem_space_iff.2 ⟨{x}, Or.inr ⟨∅, Or.inr rfl, by simp⟩, by simp⟩
      · obtain ⟨s, hs, hps⟩ := mem_space_iff.1 hp
        exact mem_space_iff.2 ⟨insert v s, Or.inr ⟨s, Or.inl hs, rfl⟩,
          (mem_convexHull_insert_iff (T.nonempty_of_mem_faces hs)).2 ⟨p, hps, l, hl, rfl⟩⟩
  · rintro u (hu | ⟨s, hs, rfl⟩)
    · exact ⟨T.nonempty_of_mem_faces hu, fun w hw hne => Or.inl (T.down_closed hu hw hne)⟩
    · refine ⟨Finset.insert_nonempty v s, fun w hw hne => ?_⟩
      have hsub : w.erase v ⊆ s := fun y hy =>
        (Finset.mem_insert.1 (hw (Finset.mem_of_mem_erase hy))).resolve_left
          (Finset.ne_of_mem_erase hy)
      have hcases : w.erase v ∈ T.faces ∨ w.erase v = ∅ := by
        rcases (w.erase v).eq_empty_or_nonempty with h | h
        · exact Or.inr h
        · rcases hs with hs | rfl
          · exact Or.inl (T.down_closed hs hsub h)
          · exact absurd (Finset.subset_empty.1 hsub) h.ne_empty
      by_cases hv : v ∈ w
      · exact Or.inr ⟨w.erase v, hcases, (Finset.insert_erase hv).symm⟩
      · rw [Finset.erase_eq_of_notMem hv] at hcases
        exact Or.inl (hcases.resolve_right hne.ne_empty)
  · rintro u (hu | ⟨s, hs | rfl, rfl⟩)
    · exact T.indep hu
    · exact affineIndependent_insert_of_radial hr (T.indep hs) (T.nonempty_of_mem_faces hs)
        (T.convexHull_subset_space hs)
    · have : Subsingleton (↥(insert v (∅ : Finset E))) :=
        ⟨fun a b => Subtype.ext (by
          have ha := a.2
          have hb := b.2
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
          rw [ha, hb])⟩
      exact affineIndependent_of_subsingleton ℝ _
  · rintro A B (hA | ⟨s, hs, rfl⟩) (hB | ⟨t, ht, rfl⟩)
    · exact T.inter_subset_convexHull hA hB
    · intro x hx
      have hxt : x ∈ convexHull ℝ (t : Set E) := hdecomp ht hA ⟨hx.2, hx.1⟩
      rcases ht with ht | rfl
      · exact hmono (S := (A : Set E) ∩ ((insert v t : Finset E) : Set E))
          (fun y hy => ⟨hy.1, Finset.mem_insert_of_mem hy.2⟩)
          (T.inter_subset_convexHull hA ht ⟨hx.1, hxt⟩)
      · simp at hxt
    · intro x hx
      have hxs : x ∈ convexHull ℝ (s : Set E) := hdecomp hs hB hx
      rcases hs with hs | rfl
      · exact hmono (S := ((insert v s : Finset E) : Set E) ∩ (B : Set E))
          (fun y hy => ⟨Finset.mem_insert_of_mem hy.1, hy.2⟩)
          (T.inter_subset_convexHull hs hB ⟨hxs, hx.2⟩)
      · simp at hxs
    · intro x hx
      have hv : v ∈ convexHull ℝ (((insert v s : Finset E) : Set E) ∩
          ((insert v t : Finset E) : Set E)) :=
        subset_convexHull ℝ _ ⟨Finset.mem_insert_self v s, Finset.mem_insert_self v t⟩
      rcases hs with hs | rfl
      · rcases ht with ht | rfl
        · obtain ⟨p, hp, l, hl, rfl⟩ :=
            (mem_convexHull_insert_iff (T.nonempty_of_mem_faces hs)).1 hx.1
          obtain ⟨q, hq, m, hm, he⟩ :=
            (mem_convexHull_insert_iff (T.nonempty_of_mem_faces ht)).1 hx.2
          rcases hl.1.eq_or_lt with rfl | hl0
          · simpa using hv
          rcases hm.1.eq_or_lt with rfl | hm0
          · rw [zero_smul, add_right_inj, smul_eq_zero, sub_eq_zero] at he
            exact absurd (he.resolve_left hl0.ne' ▸ hp) (hvs hs)
          have he' : q - v = (l / m) • (p - v) := by
            rw [div_eq_inv_mul, mul_smul, add_left_cancel he, inv_smul_smul₀ hm0.ne']
          have hqp := hr.2 p (T.convexHull_subset_space hs hp) q
            (T.convexHull_subset_space ht hq) _ (div_pos hl0 hm0) he'
          have hpc := hmono (S := ((insert v s : Finset E) : Set E) ∩
              ((insert v t : Finset E) : Set E))
            (fun y hy => ⟨Finset.mem_insert_of_mem hy.1, Finset.mem_insert_of_mem hy.2⟩)
            (T.inter_subset_convexHull hs ht ⟨hp, hqp ▸ hq⟩)
          exact (convex_convexHull ℝ _).add_smul_sub_mem hv hpc hl
        · simp only [Finset.insert_empty, Finset.coe_singleton, convexHull_singleton] at hx
          exact hx.2 ▸ hv
      · simp only [Finset.insert_empty, Finset.coe_singleton, convexHull_singleton] at hx
        exact hx.1 ▸ hv

/-- A cone collapses onto the cone on a polyhedron in its base. -/
theorem polyhedronCollapses_cone {v : E} {B P : Set E} (hB : IsCompactPolyhedron B)
    (hP : IsCompactPolyhedron P) (hPB : P ⊆ B) (hr : IsRadialBase v B) :
    PolyhedronCollapses (insert v (coneOver v B)) (insert v (coneOver v P)) := by
  classical
  obtain ⟨TB, hTB, rfl⟩ := hB
  obtain ⟨TP, hTP, rfl⟩ := hP
  obtain ⟨M, A, hM, hMs, hA⟩ := exists_common_triangulation ![TB, TP]
    (fun i => by fin_cases i <;> assumption)
  have hMs' : M.space = TB.space := by
    rw [hMs]
    refine subset_antisymm (iUnion_subset fun i => ?_) (subset_iUnion_of_subset 0 subset_rfl)
    fin_cases i
    · exact subset_rfl
    · exact hPB
  have hA1 : (A 1).space = TP.space := (hA 1).2.1
  have hrA : IsRadialBase v (A 1).space :=
    ⟨fun h => hr.1 (hPB (hA1 ▸ h)), fun b hb b' hb' =>
      hr.2 b (hPB (hA1 ▸ hb)) b' (hPB (hA1 ▸ hb'))⟩
  obtain ⟨C, hC, hCs⟩ := exists_coneComplex (T := M) (v := v) (hMs'.symm ▸ hr)
  obtain ⟨L, hL, hLs⟩ := exists_coneComplex (T := A 1) (v := v) hrA
  rw [hMs'] at hCs
  rw [hA1] at hLs
  have hCfin : C.faces.Finite := by
    rw [hC]
    refine hM.union ((((hM.insert ∅).image (insert v))).subset ?_)
    rintro t ⟨s, hs, rfl⟩
    exact mem_image_of_mem _ (hs.symm.imp id id)
  refine ⟨C, L, hCfin, hCs, hLs, ?_⟩
  have hv : ∀ s ∈ M.faces, v ∉ s := fun s hs h =>
    hr.1 (hMs' ▸ M.convexHull_subset_space hs (subset_convexHull ℝ _ h))
  have hsub := (hA 1).1
  refine reflTransGen_collapse_of_matching C L
    (hM.toFinset.filter fun s => s ∉ (A 1).faces) (insert v) Finset.card ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro w
    simp only [hC, hL, Finset.mem_filter, Set.Finite.mem_toFinset, mem_union, mem_ofPred_eq]
    constructor
    · rintro (hw | ⟨s, hs | rfl, rfl⟩)
      · by_cases h : w ∈ (A 1).faces
        · exact Or.inl (Or.inl h)
        · exact Or.inr ⟨w, ⟨hw, h⟩, Or.inl rfl⟩
      · by_cases h : s ∈ (A 1).faces
        · exact Or.inl (Or.inr ⟨s, Or.inl h, rfl⟩)
        · exact Or.inr ⟨s, ⟨hs, h⟩, Or.inr rfl⟩
      · exact Or.inl (Or.inr ⟨∅, Or.inr rfl, rfl⟩)
    · rintro ((hw | ⟨s, hs | rfl, rfl⟩) | ⟨s, ⟨hs, -⟩, rfl | rfl⟩)
      · exact Or.inl (hsub hw)
      · exact Or.inr ⟨s, Or.inl (hsub hs), rfl⟩
      · exact Or.inr ⟨∅, Or.inr rfl, rfl⟩
      · exact Or.inl hs
      · exact Or.inr ⟨s, Or.inl hs, rfl⟩
  · intro s hs h
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hs
    rw [hL] at h
    rcases h with h | ⟨t, -, rfl⟩
    · exact hs.2 h
    · exact hv _ hs.1 (Finset.mem_insert_self v t)
  · exact fun s _ => Finset.subset_insert v s
  · intro s hs
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hs
    exact Finset.card_insert_of_notMem (hv s hs.1)
  · intro s _ t ht h
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at ht
    exact hv t ht.1 (h ▸ Finset.mem_insert_self v s)
  · intro s hs t ht h
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hs ht
    rw [← Finset.erase_insert (hv s hs.1), h, Finset.erase_insert (hv t ht.1)]
  · intro s hs w hw hsw
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hs
    rw [hC] at hw
    have hne : ∀ t ∈ M.faces, s ⊆ t → t ≠ s →
        ∃ τ' ∈ hM.toFinset.filter fun s => s ∉ (A 1).faces, s.card < τ'.card ∧ τ' = t :=
      fun t ht hst hts => ⟨t, by
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨ht, fun h => hs.2 ((A 1).down_closed h hst (M.nonempty_of_mem_faces hs.1))⟩,
        Finset.card_lt_card (hst.ssubset_of_ne (Ne.symm hts)), rfl⟩
    rcases hw with hw | ⟨t, ht | rfl, rfl⟩
    · by_cases h : w = s
      · exact Or.inl h
      · obtain ⟨τ', h1, h2, rfl⟩ := hne w hw hsw h
        exact Or.inr (Or.inr ⟨τ', h1, h2, Or.inl rfl⟩)
    · have hst : s ⊆ t := fun y hy => (Finset.mem_insert.1 (hsw hy)).resolve_left
        fun h => hv s hs.1 (h ▸ hy)
      by_cases h : t = s
      · exact Or.inr (Or.inl (h ▸ rfl))
      · obtain ⟨τ', h1, h2, rfl⟩ := hne t ht hst h
        exact Or.inr (Or.inr ⟨τ', h1, h2, Or.inr rfl⟩)
    · obtain ⟨y, hy⟩ := M.nonempty_of_mem_faces hs.1
      have := hsw hy
      rw [Finset.insert_empty, Finset.mem_singleton] at this
      exact absurd (this ▸ hy) (hv s hs.1)

/-- The part of a convex polyhedron where one of the inequalities is sharp. -/
def sharpSet (L M : Finset (E →ᴬ[ℝ] ℝ)) : Set E :=
  {x | (∀ ℓ ∈ L, 0 ≤ ℓ x) ∧ (∀ ℓ ∈ M, ℓ x = 0) ∧ ∃ ℓ ∈ L, ℓ x = 0}

/-- A bounded convex polyhedron, given by inequalities strict at `a` and equations holding at
`a`, collapses onto the cone from `a` on any compact polyhedron in the part of it where an
inequality is sharp. -/
theorem polyhedronCollapses_convexBody (L M : Finset (E →ᴬ[ℝ] ℝ)) {a : E}
    (hL : ∀ ℓ ∈ L, 0 < ℓ a) (hM : ∀ ℓ ∈ M, ℓ a = 0)
    (hbdd : Bornology.IsBounded {x | (∀ ℓ ∈ L, 0 ≤ ℓ x) ∧ ∀ ℓ ∈ M, ℓ x = 0})
    {P : Set E} (hP : IsCompactPolyhedron P) (hPK : P ⊆ sharpSet L M)
    [FiniteDimensional ℝ E] :
    PolyhedronCollapses {x | (∀ ℓ ∈ L, 0 ≤ ℓ x) ∧ ∀ ℓ ∈ M, ℓ x = 0}
      (insert a (coneOver a P)) := by
  classical
  set K := {x | (∀ ℓ ∈ L, 0 ≤ ℓ x) ∧ ∀ ℓ ∈ M, ℓ x = 0} with hK
  have hline : ∀ (ℓ : E →ᴬ[ℝ] ℝ) (x : E) (t : ℝ),
      ℓ (a + t • (x - a)) = ℓ a + t * (ℓ x - ℓ a) := fun ℓ x t => by
    have h := (ℓ : E →ᵃ[ℝ] ℝ).map_vadd a (t • (x - a))
    simp only [vadd_eq_add, ContinuousAffineMap.coe_toAffineMap, map_smul, smul_eq_mul] at h
    rw [add_comm a, h, ← vsub_eq_sub x a, AffineMap.linearMap_vsub]
    simp [add_comm]
  have hr : IsRadialBase a (sharpSet L M) := by
    refine ⟨fun ⟨_, _, ℓ, hℓ, h⟩ => (hL ℓ hℓ).ne' h, ?_⟩
    intro b hb b' hb' t ht he
    have hb'' : b' = a + t • (b - a) := by rw [← he]; abel
    obtain ⟨ℓ, hℓ, hℓb⟩ := hb.2.2
    obtain ⟨ℓ', hℓ', hℓb'⟩ := hb'.2.2
    have h1 := hb'.1 ℓ hℓ
    rw [hb'', hline, hℓb] at h1
    have h2 := hℓb'
    rw [hb'', hline] at h2
    have h3 := hb.1 ℓ' hℓ'
    have ht1 : t = 1 := by nlinarith [hL ℓ hℓ, hL ℓ' hℓ']
    rw [hb'', ht1, one_smul, add_sub_cancel]
  have hBpoly : IsCompactPolyhedron (sharpSet L M) := by
    have : sharpSet L M = ⋃ ℓ : L,
        halfSpaceInter (L ∪ M ∪ M.image (fun m => -m) ∪ {-(ℓ : E →ᴬ[ℝ] ℝ)}) := by
      ext x
      simp only [sharpSet, halfSpaceInter, mem_ofPred_eq, mem_iUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton, Subtype.exists]
      constructor
      · rintro ⟨h1, h2, ℓ, hℓ, h3⟩
        refine ⟨ℓ, hℓ, ?_⟩
        rintro m (((hm | hm) | ⟨m, hm, rfl⟩) | rfl)
        · exact h1 m hm
        · rw [h2 m hm]
        · simp [h2 m hm]
        · simp [h3]
      · rintro ⟨ℓ, hℓ, h⟩
        refine ⟨fun m hm => h m (Or.inl (Or.inl (Or.inl hm))), fun m hm => ?_, ℓ, hℓ, ?_⟩
        · have h1 := h m (Or.inl (Or.inl (Or.inr hm)))
          have h2 := h (-m) (Or.inl (Or.inr ⟨m, hm, rfl⟩))
          simp only [ContinuousAffineMap.coe_neg, Pi.neg_apply] at h2
          linarith
        · have h1 := h ℓ (Or.inl (Or.inl (Or.inl hℓ)))
          have h2 := h (-ℓ) (Or.inr rfl)
          simp only [ContinuousAffineMap.coe_neg, Pi.neg_apply] at h2
          linarith
    rw [this]
    refine Canon.GluingSpines.isCompactPolyhedron_iUnion fun ℓ =>
      Canon.GluingSpines.isCompactPolyhedron_halfSpaceInter _ (hbdd.subset ?_)
    intro x hx
    refine ⟨fun m hm => hx m (by simp [hm]), fun m hm => le_antisymm ?_ (hx m (by simp [hm]))⟩
    have h2 := hx (-m) (by simp [hm])
    simp only [ContinuousAffineMap.coe_neg, Pi.neg_apply] at h2
    linarith
  have hcone : K = insert a (coneOver a (sharpSet L M)) := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x = a
      · exact Or.inl hxa
      refine Or.inr ?_
      set L' := L.filter fun ℓ => ℓ x < ℓ a with hL'
      have hne : L'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have hall : ∀ ℓ ∈ L, ℓ a ≤ ℓ x := fun ℓ hℓ => by
          by_contra hlt
          exact Finset.notMem_empty ℓ (h ▸ Finset.mem_filter.2 ⟨hℓ, not_le.1 hlt⟩)
        obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hbdd
        have hxa' : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
        let t : ℝ := (|R| + ‖a‖ + 1) / ‖x - a‖
        have ht : 0 ≤ t := by positivity
        have hmem : a + t • (x - a) ∈ K := ⟨fun ℓ hℓ => by
            rw [hline]
            nlinarith [hall ℓ hℓ, hL ℓ hℓ, mul_nonneg ht (sub_nonneg.2 (hall ℓ hℓ))],
          fun m hm => by rw [hline, hx.2 m hm, hM m hm]; simp⟩
        have h1 := hR _ hmem
        have h2 : t * ‖x - a‖ = |R| + ‖a‖ + 1 := div_mul_cancel₀ _ hxa'.ne'
        have h3 : ‖t • (x - a)‖ ≤ ‖a + t • (x - a)‖ + ‖a‖ := by
          simpa using norm_sub_le (a + t • (x - a)) a
        rw [norm_smul, Real.norm_of_nonneg ht, h2] at h3
        linarith [le_abs_self R]
      obtain ⟨ℓ₀, hℓ₀, hmin⟩ := L'.exists_min_image (fun ℓ => ℓ a / (ℓ a - ℓ x)) hne
      obtain ⟨hℓ₀L, hlt⟩ := Finset.mem_filter.1 hℓ₀
      let s : ℝ := ℓ₀ a / (ℓ₀ a - ℓ₀ x)
      have hs1 : 1 ≤ s := (one_le_div (by linarith)).2 (by linarith [hx.1 ℓ₀ hℓ₀L])
      have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
      refine ⟨(a + s • (x - a), s⁻¹), ⟨⟨fun ℓ hℓ => ?_, fun m hm => ?_, ℓ₀, hℓ₀L, ?_⟩,
        ⟨inv_nonneg.2 hs0.le, inv_le_one_of_one_le₀ hs1⟩⟩, ?_⟩
      · rw [hline]
        rcases lt_or_ge (ℓ x) (ℓ a) with h | h
        · have h1 := hmin ℓ (Finset.mem_filter.2 ⟨hℓ, h⟩)
          have h2 : s * (ℓ a - ℓ x) ≤ ℓ a := (le_div_iff₀ (by linarith)).1 h1
          linarith
        · nlinarith [hL ℓ hℓ, mul_nonneg hs0.le (sub_nonneg.2 h)]
      · rw [hline, hx.2 m hm, hM m hm]
        simp
      · have hne' : ℓ₀ a - ℓ₀ x ≠ 0 := (sub_pos.2 hlt).ne'
        rw [hline]
        simp only [s]
        field_simp
        ring
      · simp [smul_smul, hs0.ne']
    · rintro (rfl | ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩)
      · exact ⟨fun ℓ hℓ => (hL ℓ hℓ).le, hM⟩
      · refine ⟨fun ℓ hℓ => ?_, fun m hm => ?_⟩
        · rw [hline]
          nlinarith [hp.1 ℓ hℓ, hL ℓ hℓ, mul_nonneg ht.1 (hp.1 ℓ hℓ),
            mul_nonneg (sub_nonneg.2 ht.2) (hL ℓ hℓ).le]
        · rw [hline, hp.2.1 m hm, hM m hm]
          simp
  rw [hcone]
  exact polyhedronCollapses_cone hBpoly hP hPK hr

end HandleCalculus.Shadow
