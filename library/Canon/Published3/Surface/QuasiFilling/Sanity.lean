/-
Tests for quasi filling families of arcs.
-/
import Canon.Lemmas.Links3.Surface.DiscCut
import Canon.Lemmas.Manifold3.SeifertIsotopy.ArcExists
import Canon.Lemmas.TopManifold.FlatSide
import Canon.Published3.Surface.QuasiFilling

/-!
# Tests for `Published3.QuasiFills`

* No arc is needed in a disc with at most one puncture, and without arcs a disc with two punctures
  is not quasi filled.
* Horizontal chords quasi fill the disc exactly when no puncture is on them and there is at most one
  between neighbouring chords.  A second chord parallel to the first one changes nothing.
* A radius of the disc is no arc, and two diameters are not disjoint.
* A closed connected surface without an open disc and with finitely many punctures is quasi filled
  by some arcs: those of each `Manifold3.SeifertIsotopy.ArcSystem` do.
-/

namespace Published3.QuasiFillingSanity

open Set Metric Topology Manifold3.SeifertIsotopy

/-- **A disc without arcs is quasi filled exactly if it has at most one puncture inside.** -/
theorem disc_iff (P : Set Disc) (a : Fin 0 → C(unitInterval, Disc)) :
    QuasiFills P a ↔ (P \ TopManifold.boundary 2 Disc).Subsingleton := by
  have hU : arcComplement a = (TopManifold.boundary 2 Disc)ᶜ := by
    rw [arcComplement, iUnion_of_empty, union_empty]
  obtain ⟨hc, he⟩ := discInterior_spec
  have hne : ((TopManifold.boundary 2 Disc)ᶜ).Nonempty := by
    obtain ⟨e⟩ := he
    exact ⟨_, (e.symm 0).2⟩
  have hcomp : ∀ x ∈ arcComplement a,
      connectedComponentIn (arcComplement a) x = (TopManifold.boundary 2 Disc)ᶜ := fun x hx => by
    rw [hU] at hx ⊢
    exact hc.connectedComponentIn hx
  have hP : (TopManifold.boundary 2 Disc)ᶜ ∩ P = P \ TopManifold.boundary 2 Disc := by
    rw [inter_comm, sdiff_eq]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨x, hx⟩ := hne
    have := (h x (hU ▸ hx)).2
    rwa [hcomp x (hU ▸ hx), hP] at this
  · intro h
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun x hx => ?_⟩
    rw [hcomp x hx, hP]
    exact ⟨he, h⟩

/-- **A radius is no arc**: it ends inside the disc. -/
theorem not_areDisjointArcs_radius (P : Set Disc) (u : Circle) :
    ¬ AreDisjointArcs P ![radius u] := by
  intro h
  have h0 := (h.1 0 0).2 (Or.inl rfl)
  rw [TopManifold.boundary_complexClosedBall] at h0
  change ‖(((0 : unitInterval) : ℝ) : ℂ) * u‖ = 1 at h0
  simp at h0

/-- **Two diameters are not disjoint.** -/
theorem not_areDisjointArcs_diameters (P : Set Disc) (u v : Circle) :
    ¬ AreDisjointArcs P ![diameter u, diameter v] := by
  intro h
  have hc : ∀ w : Circle, diameter w ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨0, by simp⟩ := fun w =>
    Subtype.ext (by simp [diameter])
  have h1 := h.2.2 0 1 ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩
    ((hc u).trans (hc v).symm) (fun hb => by
      rcases (h.1 0 _).1 hb with h2 | h2 <;>
        exact absurd (congrArg Subtype.val h2) (by norm_num))
  exact absurd h1.1 (by decide)

/-- **Horizontal chords are disjoint arcs exactly if no puncture is on them.** -/
theorem areDisjointArcs_chord_iff (P : Set Disc) {n : ℕ} {h : Fin n → Ioo (-1 : ℝ) 1}
    (hh : Function.Injective h) :
    AreDisjointArcs P (fun i => chord (h i)) ↔ ∀ i t, chord (h i) t ∉ P := by
  refine ⟨fun H => H.2.1, fun H => ⟨fun i t => chord_mem_boundary_iff _ t, H,
    fun i j s t hst _ => ?_⟩⟩
  obtain rfl : i = j := hh (Subtype.ext (congrArg (fun z : Disc => (z : ℂ).im) hst))
  exact ⟨rfl, chord_injective _ hst⟩

/-- The part of the open disc between two heights. -/
def slab (u v : ℝ) : Set ℂ := ball 0 1 ∩ {z | u < z.im ∧ z.im < v}

/-- **Horizontal chords quasi fill the disc exactly if no puncture is on them and there is at most
one between neighbouring chords.**  The heights between neighbouring chords, or between a chord and
the top or bottom, are the intervals from `u k` to `v k`. -/
theorem chords_iff (P : Set Disc) {n : ℕ} {h : Fin n → Ioo (-1 : ℝ) 1}
    (hh : Function.Injective h) {κ : Type} {u v : κ → ℝ}
    (huv : ∀ k, -1 ≤ u k ∧ u k < v k ∧ v k ≤ 1)
    (hd : Pairwise fun j k => Disjoint (Ioo (u j) (v j)) (Ioo (u k) (v k)))
    (hc : ∀ y ∈ Ioo (-1 : ℝ) 1, (∀ i, y ≠ h i) ↔ ∃ k, y ∈ Ioo (u k) (v k)) :
    QuasiFills P (fun i => chord (h i)) ↔
      (∀ i t, chord (h i) t ∉ P) ∧ ∀ k, (Subtype.val ⁻¹' slab (u k) (v k) ∩ P).Subsingleton := by
  have hsub : ∀ k, slab (u k) (v k) ⊆ closedBall 0 1 := fun k =>
    inter_subset_left.trans ball_subset_closedBall
  have hspec : ∀ k, IsOpen (slab (u k) (v k)) ∧ Convex ℝ (slab (u k) (v k)) ∧
      (slab (u k) (v k)).Nonempty := fun k => by
    obtain ⟨h1, h2, h3⟩ := huv k
    refine ⟨isOpen_ball.inter ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)),
      (convex_ball 0 1).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)),
      ⟨0, (u k + v k) / 2⟩, ?_, by simp only; linarith, by simp only; linarith⟩
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    nlinarith
  have hU : arcComplement (fun i => chord (h i)) =
      ⋃ k, (Subtype.val ⁻¹' slab (u k) (v k) : Set Disc) := by
    ext z
    have hz := mem_closedBall_zero_iff.1 z.2
    simp only [arcComplement, TopManifold.boundary_complexClosedBall, mem_compl_iff, mem_union,
      mem_ofPred_eq, mem_iUnion, mem_preimage, not_or, not_exists, mem_range_chord_iff]
    have him : ‖(z : ℂ)‖ < 1 → (z : ℂ).im ∈ Ioo (-1 : ℝ) 1 := fun h =>
      abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h)
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := lt_of_le_of_ne hz h1
      obtain ⟨k, hk⟩ := (hc _ (him h3)).1 h2
      exact ⟨k, mem_ball_zero_iff.2 h3, hk⟩
    · rintro ⟨k, h1, hk⟩
      exact ⟨(mem_ball_zero_iff.1 h1).ne, (hc _ (him (mem_ball_zero_iff.1 h1))).2 ⟨k, hk⟩⟩
  have hcomp : ∀ k, ∀ x ∈ (Subtype.val ⁻¹' slab (u k) (v k) : Set Disc),
      connectedComponentIn (arcComplement fun i => chord (h i)) x =
        Subtype.val ⁻¹' slab (u k) (v k) :=
    fun k x hx => connectedComponentIn_eq_of_partition
      (fun k => (hspec k).1.preimage continuous_subtype_val)
      (fun k => isPreconnected_preimage (hsub k) (hspec k).2.1.isPreconnected)
      (fun j k hjk => disjoint_left.2 fun z hj hk => disjoint_left.1 (hd hjk) hj.2 hk.2) hU hx
  constructor
  · rintro ⟨H, H'⟩
    refine ⟨H.2.1, fun k => ?_⟩
    obtain ⟨z, hz⟩ := (hspec k).2.2
    have hz' : (⟨z, hsub k hz⟩ : Disc) ∈ (Subtype.val ⁻¹' slab (u k) (v k) : Set Disc) := hz
    have := (H' ⟨z, hsub k hz⟩ (hU ▸ mem_iUnion.2 ⟨k, hz'⟩)).2
    rwa [hcomp k _ hz'] at this
  · rintro ⟨H, H'⟩
    refine ⟨(areDisjointArcs_chord_iff P hh).2 H, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ▸ hx)
    rw [hcomp k x hk]
    exact ⟨nonempty_homeomorph_preimage (hsub k) (hspec k).1 (hspec k).2.1
      (hspec k).2.2 (isBounded_ball.subset inter_subset_left), H' k⟩

/-- **Parallel arcs have no part in the filling.**  If there is no puncture on two chords or between
them, they quasi fill the disc exactly if one of them does. -/
theorem parallel_iff (P : Set Disc) {h h' : Ioo (-1 : ℝ) 1} (hlt : (h : ℝ) < h')
    (hP : ∀ z ∈ P, (z : ℂ).im ∉ Icc (h : ℝ) h') :
    QuasiFills P (fun i => chord (![h, h'] i)) ↔ QuasiFills P (fun i => chord (![h] i)) := by
  obtain ⟨h1, h2⟩ := h.2
  obtain ⟨h3, h4⟩ := h'.2
  have hinj : Function.Injective ![h, h'] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  -- the three parts left by two chords
  have e₂ := chords_iff P hinj (κ := Fin 3) (u := ![-1, h, h']) (v := ![h, h', 1])
    (Fin.cons ⟨le_rfl, h1, h2.le⟩ (Fin.cons ⟨h1.le, hlt, h4.le⟩
      (Fin.cons ⟨h3.le, h4, le_rfl⟩ finZeroElim)))
    (fun j k hjk => disjoint_left.2 fun y hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk <;> linarith)
    (fun y hy => ⟨fun H => by
      rcases lt_or_gt_of_ne (show y ≠ h from H 0) with h5 | h5
      · exact ⟨0, hy.1, h5⟩
      rcases lt_or_gt_of_ne (show y ≠ h' from H 1) with h6 | h6
      · exact ⟨1, h5, h6⟩
      · exact ⟨2, h6, hy.2⟩, fun ⟨k, hk⟩ i hi => by
      fin_cases k <;> fin_cases i <;> simp at hk hi <;> linarith⟩)
  -- the two parts left by one chord
  have e₁ := chords_iff P (h := ![h]) (Function.injective_of_subsingleton _) (κ := Fin 2)
    (u := ![-1, h]) (v := ![h, 1])
    (Fin.cons ⟨le_rfl, h1, h2.le⟩ (Fin.cons ⟨h1.le, h2, le_rfl⟩ finZeroElim))
    (fun j k hjk => disjoint_left.2 fun y hj hk => by
      fin_cases j <;> fin_cases k <;> simp at hjk hj hk <;> linarith)
    (fun y hy => ⟨fun H => by
      rcases lt_or_gt_of_ne (show y ≠ h from H 0) with h5 | h5
      · exact ⟨0, hy.1, h5⟩
      · exact ⟨1, h5, hy.2⟩, fun ⟨k, hk⟩ i hi => by
      fin_cases k <;> fin_cases i <;> simp at hk hi <;> linarith⟩)
  rw [e₂, e₁]
  constructor
  · rintro ⟨H, H'⟩
    refine ⟨fun i => by fin_cases i; exact H 0, Fin.cons (H' 0) (Fin.cons ?_ finZeroElim)⟩
    have hup : ∀ z ∈ (Subtype.val ⁻¹' slab h 1 ∩ P : Set Disc), z ∈ Subtype.val ⁻¹' slab h' 1 ∩ P :=
      fun z hz => ⟨⟨hz.1.1, lt_of_not_ge fun h5 => hP z hz.2 ⟨hz.1.2.1.le, h5⟩, hz.1.2.2⟩, hz.2⟩
    exact fun z hz w hw => H' 2 (hup z hz) (hup w hw)
  · rintro ⟨H, H'⟩
    refine ⟨Fin.cons (H 0) (Fin.cons (fun t ht => hP _ ht ⟨hlt.le, le_rfl⟩) finZeroElim),
      Fin.cons (H' 0) (Fin.cons ?_ (Fin.cons ?_ finZeroElim))⟩
    · exact fun z hz => absurd ⟨hz.1.2.1.le, hz.1.2.2.le⟩ (hP z hz.2)
    · exact fun z hz w hw => H' 1 ⟨⟨hz.1.1, hlt.trans hz.1.2.1, hz.1.2.2⟩, hz.2⟩
        ⟨⟨hw.1.1, hlt.trans hw.1.2.1, hw.1.2.2⟩, hw.2⟩

variable {B : Type*} [TopologicalSpace B] [T2Space B] [ChartedSpace ℂ B] {J : ℂ → B} {C : Set B}

/-- The boundary of the outside of an open disc in a surface is the circle. -/
theorem boundary_outside (hJ : IsOpenEmbedding J) :
    TopManifold.boundary 2 ↥(J '' ball 0 1)ᶜ = Subtype.val ⁻¹' (J '' sphere 0 1) := by
  let c := Complex.orthonormalBasisOneI.repr
  have hf : frontier (J '' ball 0 1)ᶜ = J '' sphere 0 1 := by
    have hcl : closure (J '' ball 0 1) = J '' closedBall 0 1 := by
      refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
        ((isCompact_closedBall 0 1).image hJ.continuous).isClosed) ?_
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact image_closure_subset_closure_image hJ.continuous
    rw [frontier_compl, (hJ.isOpenMap _ isOpen_ball).frontier_eq, hcl, ← image_sdiff hJ.injective,
      closedBall_sdiff_ball]
  rw [TopManifold.boundary_of_flatSide (n := 1)
    (fun x => ⟨(chartAt ℂ x).transHomeomorph c.toHomeomorph, mem_chart_source ℂ x⟩), hf]
  rw [hf]
  rintro _ ⟨v, hv, rfl⟩
  have hp : (J ∘ c.symm) ⁻¹' (J '' ball 0 1)ᶜ = (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    ext w
    simp [hJ.injective.mem_set_image]
  have h := TopManifold.isFlatSideAt_compl_ball 1 (c v) (by
    rw [frontier_compl, frontier_ball _ one_ne_zero]
    simpa using hv)
  rw [← hp] at h
  simpa using h.of_isOpenEmbedding (hJ.comp c.symm.toHomeomorph.isOpenEmbedding)

/-- The arcs of an arc system, as arcs outside the disc. -/
def systemArcs (A : ArcSystem J C) (i : Fin A.arcs) : C(unitInterval, ↥(J '' ball 0 1)ᶜ) where
  toFun t := ⟨A.strip i (t, 0), fun h => (A.strip_mem_ball_iff i _).1 h t.2⟩
  continuous_toFun :=
    ((A.isOpenEmbedding_strip i).continuous.comp (by fun_prop)).subtype_mk _

/-- **The arcs of an arc system quasi fill the outside of the disc.** -/
theorem quasiFills_systemArcs (hJ : IsOpenEmbedding J) (A : ArcSystem J C) :
    QuasiFills (Subtype.val ⁻¹' C) (systemArcs A) := by
  have hinj : ∀ i j (s t : unitInterval), A.strip i (s, 0) = A.strip j (t, 0) → i = j ∧ s = t := by
    intro i j s t h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (A.disjoint_strip hij) ⟨_, ⟨s.2, mem_univ _⟩, rfl⟩
        ⟨_, ⟨t.2, mem_univ _⟩, h.symm⟩
    exact ⟨rfl, Subtype.ext (congrArg Prod.fst ((A.isOpenEmbedding_strip i).injective h))⟩
  have hend : ∀ i (t : unitInterval), A.strip i (t, 0) ∈ J '' sphere 0 1 ↔ t = 0 ∨ t = 1 := by
    intro i t
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 (A.arcSet_inter_subset hJ
        ⟨mem_iUnion.2 ⟨i, t, t.2, rfl⟩, image_mono sphere_subset_closedBall h⟩)
      exact hj.imp (fun h => (hinj i j t 0 h).2) fun h => (hinj i j t 1 h).2
    · obtain ⟨ε, hε, a, b, -, -, hab⟩ := A.radial i
      rintro (rfl | rfl)
      · have := (hab 0 0).1 ⟨le_rfl, hε.le⟩
        exact ⟨_, by simp [Circle.norm_coe], this.symm⟩
      · have := (hab 1 0).2 ⟨by linarith, le_rfl⟩
        exact ⟨_, by norm_num [Circle.norm_coe], this.symm⟩
  have hU : arcComplement (systemArcs A) =
      ⋃ j, (Subtype.val ⁻¹' (A.disc j '' ball 0 1) : Set ↥(J '' ball 0 1)ᶜ) := by
    ext x
    simp only [arcComplement, boundary_outside hJ, mem_compl_iff, mem_union, mem_preimage,
      mem_iUnion, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, v, hv, hx⟩ := mem_iUnion.1 (A.cover x.2)
      refine ⟨j, v, ?_, hx⟩
      by_contra hv'
      have hv1 : v ∈ sphere (0 : ℂ) 1 := by
        rw [← closedBall_sdiff_ball]
        exact ⟨hv, hv'⟩
      rcases A.sphere_subset j ⟨v, hv1, hx⟩ with h | h
      · rw [← ball_union_sphere, image_union] at h
        exact h.elim x.2 h1
      · obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 h
        exact h2 ⟨i, ⟨t, ht⟩, Subtype.ext hit⟩
    · rintro ⟨j, hj⟩
      have h := A.ball_subset j hj
      refine ⟨fun h' => h (Or.inl (image_mono sphere_subset_closedBall h')), ?_⟩
      rintro ⟨i, t, rfl⟩
      exact h (Or.inr (mem_iUnion.2 ⟨i, t, t.2, rfl⟩))
  have hout : ∀ j, A.disc j '' ball 0 1 ⊆ (J '' ball 0 1)ᶜ := fun j =>
    (A.ball_subset j).trans (compl_subset_compl.2 fun x hx =>
      Or.inl (image_mono ball_subset_closedBall hx))
  refine ⟨⟨fun i t => ?_, fun i t => A.strip_notMem i _, fun i j s t hst _ => ?_⟩, fun x hx => ?_⟩
  · rw [boundary_outside hJ]
    exact hend i t
  · exact hinj i j s t (congrArg Subtype.val hst)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hU ▸ hx)
    have hcomp : connectedComponentIn (arcComplement (systemArcs A)) x =
        Subtype.val ⁻¹' (A.disc j '' ball 0 1) :=
      connectedComponentIn_eq_of_partition
        (fun k => ((A.isOpenEmbedding_disc k).isOpenMap _ isOpen_ball).preimage
          continuous_subtype_val)
        (fun k => isPreconnected_preimage (hout k) ((convex_ball 0 1).isPreconnected.image _
          (A.isOpenEmbedding_disc k).continuous.continuousOn))
        (fun k l hkl => disjoint_left.2 fun z hk hl => A.ball_subset k hk (Or.inr
          (A.inter_subset hkl ⟨image_mono ball_subset_closedBall hk,
            image_mono ball_subset_closedBall hl⟩))) hU hj
    rw [hcomp]
    refine ⟨?_, ?_⟩
    · have h : Subtype.val '' (Subtype.val ⁻¹' (A.disc j '' ball 0 1) : Set ↥(J '' ball 0 1)ᶜ) =
          A.disc j '' ball 0 1 := by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (hout j)]
      exact ⟨((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h)).trans
        (((A.isOpenEmbedding_disc j).isEmbedding.homeomorphImage _).symm.trans
          Homeomorph.unitBall.symm)⟩
    · have h : ∀ y ∈ (Subtype.val ⁻¹' (A.disc j '' ball 0 1) ∩ Subtype.val ⁻¹' C :
          Set ↥(J '' ball 0 1)ᶜ), (y : B) = A.disc j 0 := by
        rintro y ⟨⟨v, -, hv⟩, hy⟩
        by_contra hne
        exact A.disc_notMem j v (fun h => hne (by rw [← hv, h])) (hv ▸ hy)
      exact fun y hy z hz => Subtype.ext ((h y hy).trans (h z hz).symm)

/-- **A closed connected surface less an open disc, with finitely many punctures, is quasi filled by
some family of arcs.** -/
theorem exists_quasiFills [CompactSpace B] [ConnectedSpace B] (hJ : IsOpenEmbedding J)
    (hC : C.Finite) (hd : Disjoint (J '' closedBall 0 1) C) :
    ∃ (n : ℕ) (a : Fin n → C(unitInterval, ↥(J '' ball 0 1)ᶜ)),
      QuasiFills (Subtype.val ⁻¹' C) a := by
  obtain ⟨A, -⟩ := exists_arcSystem hJ hC hd finite_empty
  exact ⟨A.arcs, systemArcs A, quasiFills_systemArcs hJ A⟩

end Published3.QuasiFillingSanity
