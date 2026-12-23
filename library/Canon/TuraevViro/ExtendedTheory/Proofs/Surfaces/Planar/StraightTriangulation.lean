/-
Straight triangulations of planar regions with given segments as edges.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.HandleCalculus.Collapse.Trail
import Canon.Lemmas.HandleCalculus.Collapse.Union
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ConedComplex
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.Diamonds

/-!
# Straight triangulations with given edges

A compact region of the plane whose frontier lies in finitely many segments with diamonds meeting
only in common ends has a straight triangulation in which every segment is one edge, no other
simplex has all its vertices among the ends and every simplex lies in a half diamond or outside
the open diamonds. The half diamonds are coned from inner points, and the rest is cut by a
subdivision in which the middles between two ends are vertices.

## Main results

* `TuraevViro.Surfaces.exists_straightTriangulation`
-/

open Set Geometry Geometry.SimplicialComplex HandleCalculus
open scoped Topology

noncomputable section

namespace TuraevViro.Surfaces

/-- The complex of a segment, degenerate or not. -/
theorem exists_segmentComplex (x y : ℂ) : ∃ T : SimplicialComplex ℝ ℂ, T.faces.Finite ∧
    T.space = segment ℝ x y ∧ (∀ s ∈ T.faces, s ⊆ {x, y}) ∧
      (x ≠ y → {x} ∈ T.faces ∧ {y} ∈ T.faces ∧ {x, y} ∈ T.faces) := by
  classical
  have hindep : AffineIndependent ℝ ((↑) : ↥({x, y} : Finset ℂ) → ℂ) := by
    rcases eq_or_ne x y with rfl | hxy
    · have : Subsingleton ↥({x, x} : Finset ℂ) :=
        ⟨fun a b => Subtype.ext ((by simpa using a.2 : (a : ℂ) = x).trans
          (by simpa using b.2 : (b : ℂ) = x).symm)⟩
      exact affineIndependent_of_subsingleton ℝ _
    · exact ((affineIndependent_of_ne ℝ hxy).range).mono (s := (({x, y} : Finset ℂ) : Set ℂ))
        (by rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty]; simp [pair_comm])
  obtain ⟨T, hT, hsp, hfaces⟩ := exists_simplexComplex hindep (Finset.insert_nonempty x {y})
  have hsp' : T.space = segment ℝ x y := by
    rw [hsp, Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
  refine ⟨T, hT, hsp', hfaces, fun hne => ?_⟩
  obtain ⟨σ, hσ, w, hw, hw1, hwz⟩ :=
    exists_positive_face (hsp' ▸ midpoint_mem_segment x y : midpoint ℝ x y ∈ T.space)
  have hfull : σ = {x, y} := by
    have hsub : ∀ v ∈ σ, v = x ∨ v = y := fun v hv =>
      (Finset.mem_insert.1 (hfaces σ hσ hv)).imp_right Finset.mem_singleton.1
    have key : ∀ v, (∀ u ∈ σ, u = v) → v = midpoint ℝ x y := fun v hv => by
      rw [← hwz, Finset.sum_congr rfl (g := fun u => w u • v) fun u hu => by rw [hv u hu],
        ← Finset.sum_smul, hw1, one_smul]
    refine Finset.Subset.antisymm (hfaces σ hσ)
      (Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_)) <;> by_contra h
    · exact hne ((right_eq_midpoint_iff ℝ).1 (key y fun u hu =>
        (hsub u hu).resolve_left fun e => h (e ▸ hu)))
    · exact hne ((left_eq_midpoint_iff ℝ).1 (key x fun u hu =>
        (hsub u hu).resolve_right fun e => h (e ▸ hu)))
  subst hfull
  exact ⟨T.down_closed hσ (by simp) (by simp), T.down_closed hσ (by simp) (by simp), hσ⟩

/-- Two complexes with a common subcomplex on their intersection are compatible. -/
theorem inter_subset_of_common {A B C : SimplicialComplex ℝ ℂ} (hA : C.faces ⊆ A.faces)
    (hB : C.faces ⊆ B.faces) (h : A.space ∩ B.space ⊆ C.space) {s t : Finset ℂ}
    (hs : s ∈ A.faces) (ht : t ∈ B.faces) :
    convexHull ℝ (s : Set ℂ) ∩ convexHull ℝ (t : Set ℂ) ⊆ convexHull ℝ ((s : Set ℂ) ∩ t) := by
  obtain ⟨U, hU, -⟩ := exists_union hA hB h
  exact U.inter_subset_convexHull (hU ▸ Or.inl hs) (hU ▸ Or.inr ht)

variable {k : ℕ}

/-- The two ends of a segment. -/
def endPoint (a b : Fin k → ℂ) (e : Fin k × Bool) : ℂ := if e.2 then b e.1 else a e.1

/-- The pieces to which the subdivision is adapted: free sides, segments and middles. -/
def pieceEnds (a b : Fin k → ℂ) (δ : ℝ) :
    Fin k × Bool ⊕ Fin k × Bool ⊕ Fin k ⊕ (Fin k × Bool) × (Fin k × Bool) → ℂ × ℂ :=
  Sum.elim (fun e => (a e.1, apex (a e.1) (b e.1) δ e.2)) <|
    Sum.elim (fun e => (apex (a e.1) (b e.1) δ e.2, b e.1)) <|
      Sum.elim (fun i => (a i, b i)) fun e =>
        (midpoint ℝ (endPoint a b e.1) (endPoint a b e.2),
          midpoint ℝ (endPoint a b e.1) (endPoint a b e.2))

/-- **A straight triangulation in which given segments are edges.** -/
theorem exists_straightTriangulation (a b : Fin k → ℂ) (hne : ∀ i, a i ≠ b i) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → ∀ h h', ∀ z ∈ halfDiamond (a i) (b i) δ h,
      z ∈ halfDiamond (a j) (b j) δ h' → (z = a i ∨ z = b i) ∧ (z = a j ∨ z = b j))
    {Ω : Set ℂ} (hc : IsCompact Ω) (hcl : closure (interior Ω) = Ω)
    (hseg : ∀ i, segment ℝ (a i) (b i) ⊆ Ω) (hfr : frontier Ω ⊆ ⋃ i, segment ℝ (a i) (b i)) :
    ∃ (T : TriangulationB Ω) (p : Fin T.numVertices → ℂ), Function.Injective p ∧
      (∀ y, (T.toHomeomorph y : ℂ) = ∑ v, (y : Fin T.numVertices → ℝ) v • p v) ∧
      (∀ s ∈ T.faces, s.card ≤ 3) ∧
      (∀ i, ∃ v w, p v = a i ∧ p w = b i ∧ {v, w} ∈ T.faces) ∧
      (∀ s ∈ T.faces, (∀ v ∈ s, ∃ i, p v = a i ∨ p v = b i) →
        s.card = 1 ∨ ∃ i, s.image p = {a i, b i}) ∧
      ∀ s ∈ T.faces, (∃ i h, convexHull ℝ (p '' (s : Set _)) ⊆ halfDiamond (a i) (b i) δ h) ∨
        convexHull ℝ (p '' (s : Set _)) ⊆ (⋃ i, openDiamond (a i) (b i) δ)ᶜ := by
  classical
  let D : Fin k → Bool → Set ℂ := fun i h => halfDiamond (a i) (b i) δ h
  let S : Fin k → Bool → Set ℂ := fun i h =>
    segment ℝ (a i) (apex (a i) (b i) δ h) ∪ segment ℝ (apex (a i) (b i) δ h) (b i)
  let O : Fin k → Set ℂ := fun i => openDiamond (a i) (b i) δ
  have hclosed : IsClosed Ω := hc.isClosed
  have hend : ∀ e, endPoint a b e = a e.1 ∨ endPoint a b e = b e.1 := fun ⟨i, h⟩ => by
    cases h <;> simp [endPoint]
  have hsegD : ∀ i h, segment ℝ (a i) (b i) ⊆ D i h := fun i h =>
    segment_subset_halfDiamond (hne i) hδ
  have hSD : ∀ i h, ∀ z ∈ S i h, z ∈ D i h ∧ z ∉ O i := fun i h z hz =>
    (halfDiamond_diff_openDiamond (hne i) hδ).2 hz
  have hOD : ∀ i, ∀ z ∈ O i, ∃ h, z ∈ D i h := fun i z hz =>
    exists_mem_halfDiamond ⟨hz.1.le, hz.2.le⟩
  have hendS : ∀ i h, a i ∈ S i h ∧ b i ∈ S i h := fun i h =>
    ⟨Or.inl (left_mem_segment ℝ _ _), Or.inr (right_mem_segment ℝ _ _)⟩
  have hendO : ∀ i j, a i ∉ O j ∧ b i ∉ O j := by
    intro i j
    have key : ∀ z, (z = a i ∨ z = b i) → z ∉ O j := fun z hz hO => by
      by_cases hij : i = j
      · subst hij
        rcases hz with rfl | rfl
        exacts [(hSD i true _ (hendS i true).1).2 hO, (hSD i true _ (hendS i true).2).2 hO]
      · obtain ⟨h, hh⟩ := hOD j z hO
        have hzi : z ∈ segment ℝ (a i) (b i) := by
          rcases hz with rfl | rfl
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
        rcases (hsep i j hij true h z (hsegD i true hzi) hh).2 with rfl | rfl
        exacts [(hSD j true _ (hendS j true).1).2 hO, (hSD j true _ (hendS j true).2).2 hO]
    exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩
  -- on each side the half diamond is in the region or outside
  let Kept : Fin k × Bool → Prop := fun e => D e.1 e.2 ⊆ Ω
  have hdich : ∀ i h, ¬ Kept (i, h) → ∀ z ∈ D i h, z ∈ Ω → z ∈ segment ℝ (a i) (b i) := by
    intro i h hnot z hz hzΩ
    by_contra hzs
    set P := {z ∈ D i h | 0 < sideSign h * chordIm (a i) (b i) z}
    have hconv : Convex ℝ P := by
      intro x hx y hy s t hs ht hst
      refine ⟨fun l => ?_, ?_⟩
      · rw [Convex.combo_affine_apply hst]
        exact add_nonneg (mul_nonneg hs (hx.1 l)) (mul_nonneg ht (hy.1 l))
      · rw [Convex.combo_affine_apply hst, smul_eq_mul, smul_eq_mul]
        rcases hs.eq_or_lt with e | e
        · have : t = 1 := by linarith
          rw [← e, this]; linarith [hy.2]
        · nlinarith [mul_pos e hx.2, mul_nonneg ht hy.2.le]
    have hoff : ∀ x ∈ P, x ∉ segment ℝ (a i) (b i) := fun x hx hxs => by
      have h2 := hx.2
      rw [((mem_segment_iff (hne i)).1 hxs).1, mul_zero] at h2
      exact h2.false
    have hzP : z ∈ P := by
      refine ⟨hz, (mem_halfDiamond_iff.1 hz).1.lt_of_ne' fun e => hzs ?_⟩
      obtain ⟨-, h1, h2⟩ := mem_halfDiamond_iff.1 hz
      rw [e] at h1 h2
      have hv : chordIm (a i) (b i) z = 0 := by
        rcases mul_eq_zero.1 e with e' | e'
        · exact absurd (sideSign_mul_self h) (by simp [e'])
        · exact e'
      exact (mem_segment_iff (hne i)).2 ⟨hv, by nlinarith, by nlinarith⟩
    have hsub : P ⊆ interior Ω ∪ Ωᶜ := by
      intro x hx
      by_contra hx'
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hx'
      obtain ⟨j, hj⟩ := mem_iUnion.1
        (hfr (by rw [hclosed.frontier_eq]; exact ⟨hx'.2, hx'.1⟩))
      by_cases hij : i = j
      · subst hij; exact hoff x hx hj
      · rcases (hsep i j hij h true x hx.1 (hsegD j true hj)).1 with rfl | rfl
        exacts [hoff _ hx (left_mem_segment ℝ _ _), hoff _ hx (right_mem_segment ℝ _ _)]
    rcases hconv.isPreconnected.subset_or_subset isOpen_interior hclosed.isOpen_compl
      ((disjoint_compl_right (a := Ω)).mono_left interior_subset) hsub with hin | hout
    · refine hnot fun x hx => ?_
      by_cases hxs : x ∈ segment ℝ (a i) (b i)
      · exact hseg i hxs
      · refine interior_subset (hin ⟨hx, (mem_halfDiamond_iff.1 hx).1.lt_of_ne' fun e => hxs ?_⟩)
        obtain ⟨-, h1, h2⟩ := mem_halfDiamond_iff.1 hx
        rw [e] at h1 h2
        have hv : chordIm (a i) (b i) x = 0 := by
          rcases mul_eq_zero.1 e with e' | e'
          · exact absurd (sideSign_mul_self h) (by simp [e'])
          · exact e'
        exact (mem_segment_iff (hne i)).2 ⟨hv, by nlinarith, by nlinarith⟩
    · exact hout hzP hzΩ
  have hexKept : ∀ i, ∃ h, Kept (i, h) := by
    intro i
    by_contra hno
    rw [not_exists] at hno
    set m := chordPoint (a i) (b i) (1 / 2) 0 with hm
    have hmO : m ∈ O i := by
      simp only [O, openDiamond, mem_ofPred_eq, hm, chordRe_chordPoint (hne i),
        chordIm_chordPoint (hne i), abs_zero]
      exact ⟨by linarith, by linarith⟩
    have hmΩ : m ∈ closure (interior Ω) := by
      rw [hcl]
      refine hseg i ((mem_segment_iff (hne i)).2 ?_)
      simp only [hm, chordRe_chordPoint (hne i), chordIm_chordPoint (hne i)]
      norm_num
    obtain ⟨z, hzO, hzΩ⟩ := mem_closure_iff.1 hmΩ _ isOpen_openDiamond hmO
    let g : ℝ → ℂ := fun ε => z + (ε : ℂ) * Complex.I * (b i - a i)
    have hg : Continuous g := by fun_prop
    have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε ∈ O i ∩ interior Ω :=
      hg.continuousAt.preimage_mem_nhds ((isOpen_openDiamond.inter isOpen_interior).mem_nhds
        (by simpa [g] using And.intro hzO hzΩ))
    obtain ⟨ε, ⟨hεO, hεΩ⟩, hε⟩ :=
      ((hmem.filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    have hseg0 : ∀ x ∈ O i, x ∈ Ω → chordIm (a i) (b i) x = 0 := fun x hx hxΩ => by
      obtain ⟨h, hh⟩ := hOD i x hx
      exact ((mem_segment_iff (hne i)).1 (hdich i h (hno h) x hh hxΩ)).1
    have e1 := hseg0 z hzO (interior_subset hzΩ)
    have e2 := hseg0 (g ε) hεO (interior_subset hεΩ)
    have hba : b i - a i ≠ 0 := sub_ne_zero.2 (hne i).symm
    rw [chordIm_apply] at e1 e2
    rw [show (g ε - a i) / (b i - a i) = (z - a i) / (b i - a i) + (ε : ℂ) * Complex.I by
      simp only [g]; field_simp; ring] at e2
    simp [e1] at e2
    exact hε e2
  -- the part outside the open diamonds
  let Y : Set ℂ := Ω ∩ (⋃ i, O i)ᶜ
  have hYclosed : IsClosed Y :=
    hclosed.inter (isOpen_iUnion fun i => isOpen_openDiamond).isClosed_compl
  have hYseg : ∀ i, ∀ z ∈ segment ℝ (a i) (b i), z ∈ Y → z = a i ∨ z = b i := fun i z hz hzY => by
    by_contra hc'
    rw [not_or] at hc'
    exact hzY.2 (mem_iUnion.2 ⟨i, mem_openDiamond_of_segment (hne i) hδ hz hc'.1 hc'.2⟩)
  have hSseg : ∀ i h, ∀ z ∈ S i h, z ∈ segment ℝ (a i) (b i) → z = a i ∨ z = b i := by
    intro i h z hz hzs
    by_contra hc'
    rw [not_or] at hc'
    exact (hSD i h z hz).2 (mem_openDiamond_of_segment (hne i) hδ hzs hc'.1 hc'.2)
  have hSY : ∀ i h, Kept (i, h) → S i h ⊆ Y := fun i h hk z hz => by
    refine ⟨hk (hSD i h z hz).1, fun hzO => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzO
    by_cases hij : i = j
    · subst hij; exact (hSD i h z hz).2 hj
    · obtain ⟨h', hh'⟩ := hOD j z hj
      rcases (hsep i j hij h h' z (hSD i h z hz).1 hh').2 with rfl | rfl
      exacts [(hendO j j).1 hj, (hendO j j).2 hj]
  have hYends : ∀ i h, ∀ z ∈ S i h, z ∈ Y → ¬ Kept (i, h) → z = a i ∨ z = b i :=
    fun i h z hz hzY hk => hSseg i h z hz (hdich i h hk z (hSD i h z hz).1 hzY.1)
  have hYfr : frontier Y ⊆ (⋃ i, segment ℝ (a i) (b i)) ∪ ⋃ i, ⋃ h, S i h := by
    intro z hz
    rcases frontier_inter_subset Ω (⋃ i, O i)ᶜ hz with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl (hfr h1)
    · rw [frontier_compl, (isOpen_iUnion fun i => isOpen_openDiamond).frontier_eq,
        closure_iUnion_of_finite] at h2
      obtain ⟨i, hi⟩ := mem_iUnion.1 h2.1
      have : z ∈ frontier (O i) := by
        rw [(isOpen_openDiamond : IsOpen (O i)).frontier_eq]
        exact ⟨hi, fun h => h2.2 (mem_iUnion.2 ⟨i, h⟩)⟩
      obtain ⟨h, hh⟩ := mem_iUnion.1 (frontier_openDiamond_subset (hne i) hδ this)
      exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨h, hh⟩⟩)
  -- the adapted subdivision
  obtain ⟨R₀, hR₀⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨K₀, hK₀fin, hK₀⟩ :=
    exists_simplex_superset_box 2 R₀
  let Φ : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ := Complex.basisOneI.equivFun.symm
  let Box := K₀.imageOfInjOn Φ.toLinearMap Φ.injective.injOn
  have hbox : Ω ⊆ Box.space := by
    intro z hz
    rw [space_imageOfInjOn]
    refine ⟨![z.re, z.im], hK₀ ?_, ?_⟩
    · have hn : ‖z‖ ≤ R₀ := by simpa using hR₀ hz
      have h1 := (Complex.abs_re_le_norm z).trans hn
      have h2 := (Complex.abs_im_le_norm z).trans hn
      rw [abs_le] at h1 h2
      have := le_abs_self R₀
      refine ⟨fun l => ?_, fun l => ?_⟩ <;> fin_cases l <;> simp <;> linarith
    · simp [Φ, Complex.coe_basisOneI]
  choose Tp hTpfin hTpsp hTpfaces hTpfull using fun c => exists_segmentComplex
    (pieceEnds a b δ c).1 (pieceEnds a b δ c).2
  obtain ⟨M, A, hMfin, hMsp, hA⟩ := exists_common_triangulation
    (fun o : Option _ => o.elim Box Tp) (fun o => by
      cases o
      exacts [finite_faces_imageOfInjOn K₀ Φ.toLinearMap Φ.injective.injOn hK₀fin, hTpfin _])
  have hΩM : Ω ⊆ M.space := fun z hz => hMsp ▸ mem_iUnion.2 ⟨none, hbox hz⟩
  -- a simplex at an inner point of a piece lies in it
  have hpiece : ∀ c, ∀ σ ∈ M.faces, ∀ w : ℂ → ℝ, (∀ v ∈ σ, 0 < w v) → ∑ v ∈ σ, w v = 1 →
      ∑ v ∈ σ, w v • v ∈ segment ℝ (pieceEnds a b δ c).1 (pieceEnds a b δ c).2 →
      convexHull ℝ (σ : Set ℂ) ⊆ segment ℝ (pieceEnds a b δ c).1 (pieceEnds a b δ c).2 := by
    intro c σ hσ w hw hw1 hz
    obtain ⟨hsub, hsp, -, -⟩ := hA (some c)
    rw [← hTpsp c] at hz ⊢
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 (hsp.superset hz)
    exact (convexHull_mono (Finset.coe_subset.2
      (subset_of_mem_convexHull hσ (hsub hs) hw hw1 hzs))).trans
        (((A (some c)).convexHull_subset_space hs).trans hsp.le)
  have hmid : ∀ e e', ∀ σ ∈ M.faces, ∀ w : ℂ → ℝ, (∀ v ∈ σ, 0 < w v) → ∑ v ∈ σ, w v = 1 →
      ∑ v ∈ σ, w v • v = midpoint ℝ (endPoint a b e) (endPoint a b e') →
      σ = {midpoint ℝ (endPoint a b e) (endPoint a b e')} := by
    intro e e' σ hσ w hw hw1 hz
    have := hpiece (.inr (.inr (.inr (e, e')))) σ hσ w hw hw1 (hz ▸ left_mem_segment ℝ _ _)
    simp only [pieceEnds, Sum.elim_inr, segment_same] at this
    refine Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨M.nonempty_of_mem_faces hσ, fun v hv => this (subset_convexHull ℝ _ hv)⟩
  have hvertex : ∀ e, {endPoint a b e} ∈ M.faces := fun e => by
    have hm : endPoint a b e ∈ M.space := hΩM (by
      rcases hend e with h | h <;> rw [h]
      exacts [hseg _ (left_mem_segment ℝ _ _), hseg _ (right_mem_segment ℝ _ _)])
    obtain ⟨σ, hσ, w, hw, hw1, hwz⟩ := exists_positive_face hm
    have := hmid e e σ hσ w hw hw1 (by rw [hwz, midpoint_self])
    rwa [this, midpoint_self] at hσ
  have hnoEdge : ∀ e e', endPoint a b e ≠ endPoint a b e' →
      ({endPoint a b e, endPoint a b e'} : Finset ℂ) ∉ M.faces := fun e e' hne' hmem => by
    have := hmid e e' _ hmem (fun _ => (2 : ℝ)⁻¹) (fun _ _ => by norm_num)
      (by rw [Finset.sum_pair hne']; norm_num)
      (by rw [Finset.sum_pair hne', midpoint_eq_smul_add, invOf_eq_inv, smul_add])
    have h := congrArg Finset.card this
    rw [Finset.card_pair hne', Finset.card_singleton] at h
    omega
  -- the outer part
  let R := restrictFaces M (fun s => convexHull ℝ (s : Set ℂ) ⊆ Y)
    fun s t hts hs => (convexHull_mono (Finset.coe_subset.2 hts)).trans hs
  have hRsp : R.space = Y := by
    refine Subset.antisymm (fun z hz => ?_) fun x hx => ?_
    · obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
      exact hs.2 hzs
    obtain ⟨σ, hσ, w, hw, hw1, hwx⟩ := exists_positive_face (hΩM hx.1)
    suffices hsub : convexHull ℝ (σ : Set ℂ) ⊆ Y by
      refine mem_space_iff.2 ⟨σ, ⟨hσ, hsub⟩, ?_⟩
      exact hwx ▸ Finset.mem_convexHull'.2 ⟨w, fun v hv => (hw v hv).le, hw1, rfl⟩
    intro y hy
    by_contra hyY
    obtain ⟨u, hu0, hu1, huy⟩ := Finset.mem_convexHull'.1 hy
    -- a point short of `y` outside
    have hcont : Continuous fun t : ℝ => AffineMap.lineMap x y t := AffineMap.lineMap_continuous
    obtain ⟨t₁, ht₁, ht₁0, ht₁1⟩ : ∃ t₁ : ℝ, AffineMap.lineMap x y t₁ ∉ Y ∧ 0 ≤ t₁ ∧ t₁ < 1 := by
      have hmem : ∀ᶠ t in 𝓝 (1 : ℝ), AffineMap.lineMap x y t ∈ Yᶜ :=
        hcont.continuousAt.preimage_mem_nhds (hYclosed.isOpen_compl.mem_nhds (by simpa using hyY))
      obtain ⟨t, ht, h0, h1⟩ :=
        ((hmem.filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
      exact ⟨t, ht, h0.le, h1⟩
    obtain ⟨q, ⟨t, ht, rfl⟩, hqfr⟩ : ∃ q ∈ AffineMap.lineMap x y '' Icc (0 : ℝ) t₁,
        q ∈ frontier Y := by
      by_contra hno
      push Not at hno
      have hsub' : AffineMap.lineMap x y '' Icc (0 : ℝ) t₁ ⊆ interior Y ∪ Yᶜ := fun q hq => by
        by_cases hqY : q ∈ Y
        · refine Or.inl (by_contra fun h => hno q hq ?_)
          rw [hYclosed.frontier_eq]
          exact ⟨hqY, h⟩
        · exact Or.inr hqY
      rcases ((isPreconnected_Icc).image _ hcont.continuousOn).subset_or_subset isOpen_interior
        hYclosed.isOpen_compl ((disjoint_compl_right (a := Y)).mono_left interior_subset)
          hsub' with h | h
      · exact ht₁ (interior_subset (h ⟨t₁, ⟨ht₁0, le_rfl⟩, rfl⟩))
      · exact h ⟨0, ⟨le_rfl, ht₁0⟩, AffineMap.lineMap_apply_zero x y⟩ hx
    have hqY : AffineMap.lineMap x y t ∈ Y := hYclosed.frontier_subset hqfr
    let W : ℂ → ℝ := fun v => (1 - t) * w v + t * u v
    have hW : ∀ v ∈ σ, 0 < W v := fun v hv => by
      have : 0 < 1 - t := by linarith [ht.2]
      exact add_pos_of_pos_of_nonneg (mul_pos this (hw v hv)) (mul_nonneg ht.1 (hu0 v hv))
    have hW1 : ∑ v ∈ σ, W v = 1 := by
      simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, hu1]; ring
    have hWq : ∑ v ∈ σ, W v • v = AffineMap.lineMap x y t := by
      simp only [W, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hwx, huy,
        AffineMap.lineMap_apply_module]
    -- a point at an end is a vertex
    have hendcase : ∀ e, AffineMap.lineMap x y t = endPoint a b e → False := fun e he => by
      have := hmid e e σ hσ W hW hW1 (by rw [hWq, he, midpoint_self])
      rw [midpoint_self] at this
      rw [this, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hy
      exact hyY (by rw [hy, ← he]; exact hqY)
    have hendcase' : ∀ i, AffineMap.lineMap x y t = a i ∨ AffineMap.lineMap x y t = b i → False :=
      fun i h => h.elim (fun h => hendcase (i, false) (by simpa [endPoint] using h))
        fun h => hendcase (i, true) (by simpa [endPoint] using h)
    rcases hYfr hqfr with hs | hs
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
      exact hendcase' i (hYseg i _ hi hqY)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
      obtain ⟨h, hh⟩ := mem_iUnion.1 hi
      by_cases hk : Kept (i, h)
      · rcases hh with hh' | hh'
        · exact hyY (hSY i h hk (Or.inl (hpiece (.inl (i, h)) σ hσ W hW hW1 (hWq ▸ hh') hy)))
        · exact hyY (hSY i h hk
            (Or.inr (hpiece (.inr (.inl (i, h))) σ hσ W hW hW1 (hWq ▸ hh') hy)))
      · exact hendcase' i (hYends i h _ hh hqY hk)
  -- the cones
  choose E hEfin hEsp hEfaces hEfull using fun i => exists_segmentComplex (a i) (b i)
  let G : Fin k × Bool → SimplicialComplex ℝ ℂ := fun e => restrictFaces M
    (fun s => convexHull ℝ (s : Set ℂ) ⊆ segment ℝ (a e.1) (apex (a e.1) (b e.1) δ e.2) ∨
      convexHull ℝ (s : Set ℂ) ⊆ segment ℝ (apex (a e.1) (b e.1) δ e.2) (b e.1))
    fun s t hts hs => hs.imp (convexHull_mono (Finset.coe_subset.2 hts)).trans
      (convexHull_mono (Finset.coe_subset.2 hts)).trans
  have hGsp : ∀ e, (G e).space = S e.1 e.2 := by
    intro e
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
      exact hs.2.imp (fun h => h hzs) fun h => h hzs
    · obtain ⟨c, hc', hside⟩ : ∃ c, z ∈ segment ℝ (pieceEnds a b δ c).1 (pieceEnds a b δ c).2 ∧
          ∀ s : Finset ℂ, convexHull ℝ (s : Set ℂ) ⊆
            segment ℝ (pieceEnds a b δ c).1 (pieceEnds a b δ c).2 →
              s ∈ M.faces → s ∈ (G e).faces := by
        rcases hz with hz | hz
        · exact ⟨.inl e, hz, fun s h hs => ⟨hs, Or.inl h⟩⟩
        · exact ⟨.inr (.inl e), hz, fun s h hs => ⟨hs, Or.inr h⟩⟩
      obtain ⟨hsub, hsp, -, -⟩ := hA (some c)
      rw [← hTpsp c] at hc' hside
      obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 (hsp.superset hc')
      exact mem_space_iff.2
        ⟨s, hside s (((A (some c)).convexHull_subset_space hs).trans hsp.le) (hsub hs), hzs⟩
  have hEndG : ∀ e, ∀ v, (v = a e.1 ∨ v = b e.1) → {v} ∈ (G e).faces := fun e v hv => by
    rcases hv with rfl | rfl
    · exact ⟨by simpa [endPoint] using hvertex (e.1, false),
        Or.inl (by simpa using left_mem_segment ℝ (a e.1) _)⟩
    · exact ⟨by simpa [endPoint] using hvertex (e.1, true),
        Or.inr (by simpa using right_mem_segment ℝ _ (b e.1))⟩
  have hcone : ∀ e : {e // Kept e}, ∃ K : SimplicialComplex ℝ ℂ, K.faces.Finite ∧
      (G e.1).faces ⊆ K.faces ∧ (E e.1.1).faces ⊆ K.faces ∧ K.space = D e.1.1 e.1.2 ∧
      ∀ s ∈ K.faces, s ∈ (G e.1).faces ∨ s ∈ (E e.1.1).faces ∨
        centre (a e.1.1) (b e.1.1) δ e.1.2 ∈ s := by
    rintro ⟨⟨i, h⟩, hk⟩
    let C₀ := restrictFaces (E i) (fun s => s.card ≤ 1)
      fun s t hts hs => (Finset.card_le_card hts).trans hs
    obtain ⟨C, hCf, hCsp⟩ := exists_union (A := G (i, h)) (B := E i) (C := C₀)
      (fun s hs => by
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
          (le_antisymm hs.2 ((E i).nonempty_of_mem_faces hs.1).card_pos)
        exact hEndG (i, h) v (by simpa using hEfaces i _ hs.1))
      (fun s hs => hs.1) (by
        rw [hGsp, hEsp]
        rintro z ⟨hz, hz'⟩
        have hmem : {z} ∈ (E i).faces := by
          rcases hSseg i h z hz hz' with rfl | rfl
          exacts [(hEfull i (hne i)).1, (hEfull i (hne i)).2.1]
        exact C₀.subset_space (s := {z}) ⟨hmem, (Finset.card_singleton z).le⟩ (by simp))
    obtain ⟨K, hKfin, hCK, hKsp, hKf⟩ := exists_coned_complex (halfBound (a i) (b i) δ h)
      (halfBound_centre_pos (hne i) hδ) (fun z hz => eq_centre_of_halfBound_le (hne i) hδ hz) C
      (hCf ▸ (hMfin.subset fun s hs => hs.1).union (hEfin i))
      (by rw [hCsp, hGsp, hEsp, boundary_halfDiamond (hne i) hδ, union_comm])
    rw [hCf] at hCK
    refine ⟨K, hKfin, fun s hs => hCK (Or.inl hs), fun s hs => hCK (Or.inr hs), hKsp,
      fun s hs => ?_⟩
    rcases hKf s hs with h' | h'
    · rw [hCf] at h'
      exact h'.imp_right Or.inl
    · exact Or.inr (Or.inr h')
  choose K hKfin hGK hEK hKsp hKf using hcone
  have hRK : ∀ e, ∀ s ∈ R.faces, ∀ t ∈ (K e).faces,
      convexHull ℝ (s : Set ℂ) ∩ convexHull ℝ (t : Set ℂ) ⊆ convexHull ℝ ((s : Set ℂ) ∩ t) :=
    fun e s hs t ht => inter_subset_of_common (A := R) (B := K e) (C := G e.1)
      (fun u hu => ⟨hu.1, hu.2.elim (fun h => h.trans fun z hz => hSY _ _ e.2 (Or.inl hz))
        fun h => h.trans fun z hz => hSY _ _ e.2 (Or.inr hz)⟩) (hGK e) (by
        rw [hRsp, hKsp, hGsp]
        exact fun z hz => (halfDiamond_diff_openDiamond (hne _) hδ).1
          ⟨hz.2, fun hO => hz.1.2 (mem_iUnion.2 ⟨_, hO⟩)⟩) hs ht
  have hKK : ∀ e e', e ≠ e' → ∀ s ∈ (K e).faces, ∀ t ∈ (K e').faces,
      convexHull ℝ (s : Set ℂ) ∩ convexHull ℝ (t : Set ℂ) ⊆ convexHull ℝ ((s : Set ℂ) ∩ t) := by
    rintro ⟨⟨i, h⟩, hk⟩ ⟨⟨j, h'⟩, hk'⟩ hne' s hs t ht
    by_cases hij : i = j
    · subst hij
      have hh : h' = !h := by
        cases h <;> cases h' <;> simp at hne' ⊢
      refine inter_subset_of_common (C := E i) (hEK ⟨(i, h), hk⟩) (hEK ⟨(i, h'), hk'⟩) ?_ hs ht
      rw [hKsp, hKsp, hEsp]
      subst hh
      exact fun z hz => halfDiamond_inter_subset (hne i) hδ hz.1 hz.2
    · let C₀ := restrictFaces M
        (fun u => u.card ≤ 1 ∧ ∀ v ∈ u, (v = a i ∨ v = b i) ∧ (v = a j ∨ v = b j))
        fun u u' hu hu' => ⟨(Finset.card_le_card hu).trans hu'.1, fun v hv => hu'.2 v (hu hv)⟩
      have hsingle : ∀ u ∈ C₀.faces, ∃ v, u = {v} ∧ (v = a i ∨ v = b i) ∧ (v = a j ∨ v = b j) := by
        intro u hu
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1
          (le_antisymm hu.2.1 (M.nonempty_of_mem_faces hu.1).card_pos)
        exact ⟨v, rfl, hu.2.2 v (Finset.mem_singleton_self v)⟩
      refine inter_subset_of_common (C := C₀) (fun u hu => ?_) (fun u hu => ?_) ?_ hs ht
      · obtain ⟨v, rfl, hv, -⟩ := hsingle u hu
        exact hGK _ (hEndG (i, h) v hv)
      · obtain ⟨v, rfl, -, hv⟩ := hsingle u hu
        exact hGK _ (hEndG (j, h') v hv)
      · rw [hKsp, hKsp]
        rintro z ⟨hz, hz'⟩
        have hzz := hsep i j hij h h' z hz hz'
        have hzM : {z} ∈ M.faces := by
          rcases hzz.1 with rfl | rfl
          exacts [(hEndG (i, h) _ (Or.inl rfl)).1, (hEndG (i, h) _ (Or.inr rfl)).1]
        exact C₀.subset_space (s := {z})
          ⟨hzM, (Finset.card_singleton z).le, fun v hv => Finset.mem_singleton.1 hv ▸ hzz⟩
          (by simp)
  let U : SimplicialComplex ℝ ℂ :=
    { faces := R.faces ∪ ⋃ e, (K e).faces
      isRelLowerSet_faces := fun s hs => by
        rcases hs with hs | hs
        · exact ⟨R.nonempty_of_mem_faces hs, fun t ht hn => Or.inl (R.down_closed hs ht hn)⟩
        · obtain ⟨e, he⟩ := mem_iUnion.1 hs
          exact ⟨(K e).nonempty_of_mem_faces he,
            fun t ht hn => Or.inr (mem_iUnion.2 ⟨e, (K e).down_closed he ht hn⟩)⟩
      indep := fun hs => hs.elim R.indep fun hs =>
        let ⟨e, he⟩ := mem_iUnion.1 hs
        (K e).indep he
      inter_subset_convexHull := fun {s t} hs ht => by
        rcases hs with hs | hs <;> rcases ht with ht | ht
        · exact R.inter_subset_convexHull hs ht
        · obtain ⟨e, he⟩ := mem_iUnion.1 ht
          exact hRK e s hs t he
        · obtain ⟨e, he⟩ := mem_iUnion.1 hs
          rw [inter_comm (convexHull ℝ (s : Set ℂ)), inter_comm (s : Set ℂ)]
          exact hRK e t ht s he
        · obtain ⟨e, he⟩ := mem_iUnion.1 hs
          obtain ⟨e', he'⟩ := mem_iUnion.1 ht
          by_cases hee : e = e'
          · subst hee; exact (K e).inter_subset_convexHull he he'
          · exact hKK e e' hee s he t he' }
  have hUsp : U.space = Ω := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨s, hs | hs, hzs⟩ := mem_space_iff.1 hz
      · exact (hs.2 hzs).1
      · obtain ⟨e, he⟩ := mem_iUnion.1 hs
        exact e.2 (hKsp e ▸ (K e).convexHull_subset_space he hzs)
    · by_cases hzO : z ∈ ⋃ i, O i
      swap
      · obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 (hRsp.superset ⟨hz, hzO⟩)
        exact mem_space_iff.2 ⟨s, Or.inl hs, hzs⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hzO
      obtain ⟨h, hh⟩ := hOD i z hi
      obtain ⟨h', hk, hzh⟩ : ∃ h', Kept (i, h') ∧ z ∈ D i h' := by
        by_cases hk : Kept (i, h)
        · exact ⟨h, hk, hh⟩
        · obtain ⟨h', hk'⟩ := hexKept i
          exact ⟨h', hk', hsegD i h' (hdich i h hk z hh hz)⟩
      obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 ((hKsp ⟨(i, h'), hk⟩).superset hzh)
      exact mem_space_iff.2 ⟨s, Or.inr (mem_iUnion.2 ⟨_, hs⟩), hzs⟩
  obtain ⟨T, p, hp, hhom, hTC, hCT⟩ := exists_triangulation_of_complex U
    ((hMfin.subset fun s hs => hs.1).union (finite_iUnion fun e => hKfin e)) hUsp
  refine ⟨T, p, hp, hhom, fun s hs => ?_, fun i => ?_, fun s hs hall => ?_, fun s hs => ?_⟩
  · obtain ⟨t, ht, hts, -⟩ := hTC s hs
    have := (U.indep ht).card_le_finrank_succ
    rw [Fintype.card_coe] at this
    have h2 := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : t → ℂ)))
    rw [Complex.finrank_real_complex] at h2
    omega
  · obtain ⟨h, hk⟩ := hexKept i
    obtain ⟨s, hs, hsim⟩ := hCT {a i, b i}
      (Or.inr (mem_iUnion.2 ⟨⟨(i, h), hk⟩, hEK _ (hEfull i (hne i)).2.2⟩))
    obtain ⟨v, hv, hva⟩ := hsim.superset (Finset.mem_coe.2 (Finset.mem_insert_self (a i) _))
    obtain ⟨w, hw, hwb⟩ := hsim.superset (Finset.mem_coe.2
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self (b i))))
    exact ⟨v, w, hva, hwb, T.down_closed s hs _
      (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _)⟩
  · obtain ⟨t, ht, hts, htim⟩ := hTC s hs
    have htends : ∀ v ∈ t, ∃ e, endPoint a b e = v := fun v hv => by
      obtain ⟨u, hu, rfl⟩ := htim.subset (Finset.mem_coe.2 hv)
      obtain ⟨i, hi | hi⟩ := hall u hu
      exacts [⟨(i, false), by simp [endPoint, hi]⟩, ⟨(i, true), by simp [endPoint, hi]⟩]
    rcases Nat.lt_or_ge s.card 2 with h1 | h2
    · exact Or.inl (by have := Finset.card_pos.2 (T.nonempty_of_mem s hs); omega)
    have hnoM : t ∉ M.faces := fun hM => by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < t.card by omega)
      obtain ⟨e, rfl⟩ := htends x hx
      obtain ⟨e', rfl⟩ := htends y hy
      exact hnoEdge e e' hxy
        (M.down_closed hM (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
          (Finset.insert_nonempty _ _))
    rcases ht with ht | ht
    · exact absurd ht.1 hnoM
    obtain ⟨⟨⟨i, h⟩, hk⟩, he⟩ := mem_iUnion.1 ht
    rcases hKf _ t he with h' | h' | h'
    · exact absurd h'.1 hnoM
    · refine Or.inr ⟨i, ?_⟩
      have : t = {a i, b i} := Finset.eq_of_subset_of_card_le (hEfaces i t h')
        ((Finset.card_pair (hne i)).le.trans (hts ▸ h2))
      rw [← this]
      exact Finset.coe_injective (by rw [Finset.coe_image, htim])
    · exfalso
      obtain ⟨e, he'⟩ := htends _ h'
      refine centre_notMem_segment (hne i) hδ (h := h) ?_
      have hje : centre (a i) (b i) δ h ∈ segment ℝ (a e.1) (b e.1) := by
        rcases hend e with h'' | h'' <;> rw [← he', h'']
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      by_cases hij : i = e.1
      · rwa [← hij] at hje
      · rcases (hsep i e.1 hij h true _ (fun l => (halfBound_centre_pos (hne i) hδ l).le)
          (hsegD e.1 true hje)).1 with h'' | h'' <;> rw [h'']
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  · obtain ⟨t, ht, -, htim⟩ := hTC s hs
    rw [← htim]
    rcases ht with ht | ht
    · exact Or.inr (ht.2.trans inter_subset_right)
    · obtain ⟨⟨⟨i, h⟩, hk⟩, he⟩ := mem_iUnion.1 ht
      exact Or.inl ⟨i, h, ((K _).convexHull_subset_space he).trans (hKsp _).le⟩

end TuraevViro.Surfaces
