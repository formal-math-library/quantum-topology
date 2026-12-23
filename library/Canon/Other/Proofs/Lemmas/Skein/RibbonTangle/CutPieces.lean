import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OpenPiece
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Collar

/-!
# The pieces of a graph in an embedded cube

The circles in the open cube, the segments of strands between crossings and ends, and the coupons
in the open cube of a collared graph, read in space, are the pieces of a ribbon graph.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)

/-- A circle of the graph that lies in the image of the cube. -/
abbrev InsideLoop : Type :=
  {i : Fin T.1.numLoops // ∀ t, T.1.curve (Sum.inl i) t ∈ φ '' modelBox}

/-- A segment of a strand in the image of the cube, beginning in the first period. -/
abbrev CutSegment : Type :=
  {x : T.1.Strand × ℝ × ℝ // IsSegment φ T x.1 x.2.1 x.2.2 ∧ x.2.1 ∈ Ico (0 : ℝ) 1}

/-- A coupon of the graph that lies in the image of the cube. -/
abbrev InsideCoupon : Type :=
  {c : Fin T.1.numCoupons // ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' modelBox}

variable {φ T}

/-- The pieces `P` are those of the graph in the image of the cube, read in space. -/
structure IsCutPieces (P : RibbonPieces κ Coupon (𝓡 3) Space)
    (eL : Fin P.numLoops ≃ InsideLoop φ T) (eE : Fin P.numEdges ≃ CutSegment φ T)
    (eC : Fin P.numCoupons ≃ InsideCoupon φ T) : Prop where
  loop_eq : ∀ i, P.loop i = liftBand φ T (Sum.inl (eL i).1) 0 1
  edge_eq : ∀ j, P.edge j =
    liftBand φ T (eE j).1.1 (eE j).1.2.1 ((eE j).1.2.2 - (eE j).1.2.1)
  loopColour_eq : ∀ i, P.loopColour i = T.1.loopColour (eL i).1
  edgeColour_eq : ∀ j, P.edgeColour j = T.1.strandColour (eE j).1.1
  smooth_coupon : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (P.coupon c)
  coupon_eq : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, φ (P.coupon c p) = T.1.coupon (eC c).1 p
  label_eq : ∀ c, P.label c = T.1.label (eC c).1

/-- A segment can be moved by a period, that is by zero for an arc. -/
lemma IsSegment.shift_of {e : T.1.Strand} {a b : ℝ} (h : IsSegment φ T e a b) {k : ℤ}
    (hk : ∀ i, e = Sum.inr i → k = 0) : IsSegment φ T e (a + k) (b + k) := by
  rcases e with i | i
  · exact h.shift k
  · simpa [hk i rfl] using h

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {δ : ℝ}
  (hφ : IsPositiveEmbedding o φ) (hT : IsCollared φ T δ)

include hφ hT in
/-- A coupon that meets the image of the cube lies in it. -/
lemma IsCollared.coupon_mem_image [T2Space M] {c : Fin T.1.numCoupons} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (hm : T.1.coupon c p ∈ φ '' modelBox) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) : T.1.coupon c q ∈ φ '' modelBox := by
  have hsq : IsPreconnected (Icc (0 : ℝ × ℝ) 1) := by
    show IsPreconnected (Icc ((0, 0) : ℝ × ℝ) (1, 1))
    rw [← Icc_prod_Icc]
    exact isPreconnected_Icc.prod isPreconnected_Icc
  have hpre : IsPreconnected (T.1.coupon c '' Icc (0 : ℝ × ℝ) 1) :=
    hsq.image _ (T.1.smooth_coupon c).continuous.continuousOn
  refine hpre.subset_left_of_subset_union (hφ.1.isOpenMap _ isOpen_modelBox)
    ((isCompact_closedBox.image hφ.1.continuous).isClosed.isOpen_compl) ?_ ?_
    ⟨_, mem_image_of_mem _ hp, hm⟩ (mem_image_of_mem _ hq)
  · exact disjoint_compl_right.mono_left (image_mono modelBox_subset_closedBox)
  · rintro _ ⟨r, hr, rfl⟩
    by_cases h : T.1.coupon c r ∈ φ '' closedBox
    · obtain ⟨z, hz, he⟩ := h
      exact .inl ⟨z, (hT.coupon_mem c r hr z hz he.symm).1, he⟩
    · exact .inr h

include hφ hT in
/-- There are finitely many segments. -/
lemma finite_cutSegment [T2Space M] : Finite (CutSegment φ T) := by
  let A : Set (T.1.Strand × ℝ) := ⋃ e, ({e} : Set T.1.Strand) ×ˢ
    ({t ∈ Icc (0 : ℝ) 1 | T.1.curve e t ∈ φ '' closedBox ∧
      T.1.curve e t ∉ φ '' modelBox} ∪ {0})
  have hA : A.Finite := finite_iUnion fun e =>
    (finite_singleton e).prod ((hT.finite_crossings hφ e).union (finite_singleton 0))
  have := hA.to_subtype
  refine Finite.of_injective (β := A) (fun x => ⟨(x.1.1, x.1.2.1), ?_⟩) fun x y hxy => ?_
  · obtain ⟨hs, ha⟩ := x.2
    refine mem_iUnion.2 ⟨x.1.1, rfl, ?_⟩
    rcases hs.stop_left with hn | ⟨i, -, h0 | h1⟩
    · exact .inl ⟨⟨ha.1, ha.2.le⟩,
        hs.mem_closedBox hφ.1.continuous (left_mem_Icc.2 hs.lt.le), hn⟩
    · exact .inr h0
    · linarith [ha.2]
  · obtain ⟨he, ha⟩ := Prod.ext_iff.1 (congrArg Subtype.val hxy)
    obtain ⟨⟨e, a, b⟩, hs, hx⟩ := x
    obtain ⟨⟨e', a', b'⟩, hs', hy⟩ := y
    dsimp only at he ha hs hs'
    subst he ha
    obtain rfl := hs.right_unique hs'
    rfl

include hφ hT in
/-- The pieces in the image of the cube exist. -/
lemma exists_isCutPieces [T2Space M] :
    ∃ (P : RibbonPieces κ Coupon (𝓡 3) Space) (eL : Fin P.numLoops ≃ InsideLoop φ T)
      (eE : Fin P.numEdges ≃ CutSegment φ T) (eC : Fin P.numCoupons ≃ InsideCoupon φ T),
      IsCutPieces P eL eE eC := by
  have := finite_cutSegment hφ hT
  let eL := (Finite.equivFin (InsideLoop φ T)).symm
  let eE := (Finite.equivFin (CutSegment φ T)).symm
  let eC := (Finite.equivFin (InsideCoupon φ T)).symm
  choose ρ hρ hρid hρU using fun c => exists_square_clamp
    (hφ.1.isOpen_range.preimage (T.1.smooth_coupon (eC c).1).continuous)
    fun p hp => image_subset_range _ _ ((eC c).2 p hp)
  have hinv : ContMDiffOn I (𝓡 3) ∞ (invFun φ) (range φ) := fun x ⟨q, hq⟩ =>
    hq ▸ (contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv q)).contMDiffWithinAt
  refine ⟨⟨_, _, _, fun i => liftBand φ T (Sum.inl (eL i).1) 0 1,
    fun j => liftBand φ T (eE j).1.1 (eE j).1.2.1 ((eE j).1.2.2 - (eE j).1.2.1),
    fun c p => invFun φ (T.1.coupon (eC c).1 (ρ c p)), fun i => T.1.loopColour (eL i).1,
    fun j => T.1.strandColour (eE j).1.1, fun c => T.1.label (eC c).1⟩, eL, eE, eC,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun c => hinv.comp_contMDiff ((T.1.smooth_coupon (eC c).1).comp (hρ c).contMDiff) (hρU c),
    fun c p hp => ?_, fun _ => rfl⟩
  exact (invFun_eq (hρU c p)).trans (congrArg _ (hρid c p hp).self_of_nhds)

namespace IsCutPieces

variable {P : RibbonPieces κ Coupon (𝓡 3) Space} {eL : Fin P.numLoops ≃ InsideLoop φ T}
  {eE : Fin P.numEdges ≃ CutSegment φ T} {eC : Fin P.numCoupons ≃ InsideCoupon φ T}
  (hP : IsCutPieces P eL eE eC)

omit [FiniteDimensional ℝ E] in
/-- The parameters of a segment read affinely. -/
lemma param_mem (j : Fin P.numEdges) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * u ∈ Icc (eE j).1.2.1 (eE j).1.2.2 := by
  have := (eE j).2.1.lt
  constructor <;> nlinarith [hu.1, hu.2]

omit [FiniteDimensional ℝ E] in
/-- Inner parameters of a segment are read into its inside. -/
lemma param_mem_Ioo (j : Fin P.numEdges) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * u ∈ Ioo (eE j).1.2.1 (eE j).1.2.2 := by
  have := (eE j).2.1.lt
  constructor <;> nlinarith [hu.1, hu.2]

include hφ in
/-- A segment lies in the range of the embedding. -/
lemma curve_mem_range [T2Space M] (j : Fin P.numEdges) :
    ∀ u ∈ Icc (0 : ℝ) 1, T.1.curve (eE j).1.1
      ((eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * u) ∈ range φ := fun _ hu =>
  image_subset_range _ _ ((eE j).2.1.mem_closedBox hφ.1.continuous (param_mem j hu))

omit [FiniteDimensional ℝ E] in
/-- The parameters of a segment are parameters of its strand. -/
lemma mapsTo_param (j : Fin P.numEdges) :
    MapsTo (fun u => (eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * u) (Icc 0 1)
      (T.1.domain (eE j).1.1) := fun _ hu => (eE j).2.1.subset (param_mem j hu)

omit [FiniteDimensional ℝ E] in
/-- A circle in the cube lies in the range of the embedding. -/
lemma loop_mem_range (i : Fin P.numLoops) :
    ∀ t ∈ (univ : Set ℝ), T.1.curve (Sum.inl (eL i).1) (0 + 1 * t) ∈ range φ := fun _ _ =>
  image_subset_range _ _ ((eL i).2 _)

include hP in
omit [FiniteDimensional ℝ E] in
/-- A circle read in space lies over the circle. -/
lemma map_loop_proj (i : Fin P.numLoops) (t : ℝ) :
    φ (P.loop i t).proj = T.1.curve (Sum.inl (eL i).1) t := by
  rw [hP.loop_eq, map_liftBand_proj (loop_mem_range (eL := eL) i) (mem_univ t)]
  simp

include hφ hP in
/-- A segment read in space lies over the segment. -/
lemma map_edge_proj [T2Space M] (j : Fin P.numEdges) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    φ (P.edge j u).proj = T.1.curve (eE j).1.1
      ((eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * u) := by
  rw [hP.edge_eq, map_liftBand_proj (curve_mem_range (eE := eE) hφ j) hu]

include hφ hT hP in
/-- The segments do not meet. -/
lemma injOn_edge [T2Space M] :
    InjOn (fun p : Fin P.numEdges × ℝ => (P.edge p.1 p.2).proj) {p | p.2 ∈ Icc (0 : ℝ) 1} := by
  rintro ⟨j, u⟩ hu ⟨j', u'⟩ hu' heq
  have heq' := (hP.map_edge_proj hφ j hu).symm.trans
    ((congrArg φ heq).trans (hP.map_edge_proj hφ j' hu'))
  obtain ⟨he, k, hk, hk0, -⟩ :=
    T.1.exists_shift_of_curve_eq (mapsTo_param j hu) (mapsTo_param j' hu') heq'
  obtain ⟨hs, ha⟩ := (eE j).2
  obtain ⟨hs', ha'⟩ := (eE j').2
  set a := (eE j).1.2.1
  set b := (eE j).1.2.2
  set a' := (eE j').1.2.1
  set b' := (eE j').1.2.2
  have hsk := hs.shift_of hk0
  rw [← he] at hs'
  have hab : a + k = a' := by
    by_cases hi : a + (b - a) * u + k ∈ Ioo (a + k) (b + k) ∧
        a + (b - a) * u + k ∈ Ioo a' b'
    · exact (hsk.eq_of_mem hs' hi.1 hi.2).1
    -- an end of one segment is an end of the other
    have ht' : a + (b - a) * u + k ∈ Icc a' b' := hk ▸ param_mem j' hu'
    have ht : a + (b - a) * u + k ∈ Icc (a + k) (b + k) := by
      obtain ⟨h1, h2⟩ : a + (b - a) * u ∈ Icc a b := param_mem j hu
      constructor <;> linarith
    have hmem : ∀ {x A B : ℝ}, x ∈ Icc A B → x ∉ Ioo A B → x = A ∨ x = B := fun {x A B} h h' => by
      rcases eq_or_lt_of_le h.1 with e | e
      · exact .inl e.symm
      · exact .inr (eq_of_le_of_not_lt h.2 fun e' => h' ⟨e, e'⟩)
    generalize a + (b - a) * u + k = x at hi ht ht'
    have hboth : (x = a + k ∨ x = b + k) ∧ (x = a' ∨ x = b') := by
      by_cases h1 : x ∈ Ioo (a + k) (b + k)
      · rcases hmem ht' (fun h2 => hi ⟨h1, h2⟩) with rfl | rfl
        exacts [absurd hs'.stop_left (hsk.not_isStop h1),
          absurd hs'.stop_right (hsk.not_isStop h1)]
      · refine ⟨hmem ht h1, hmem ht' fun h2 => ?_⟩
        rcases hmem ht h1 with rfl | rfl
        exacts [hs'.not_isStop h2 hsk.stop_left, hs'.not_isStop h2 hsk.stop_right]
    rcases hboth with ⟨h1 | h1, h2 | h2⟩
    · exact h1.symm.trans h2
    · exact (hT.false_of_adjacent hφ hs' ((h1.symm.trans h2) ▸ hsk)).elim
    · exact (hT.false_of_adjacent hφ hsk ((h1.symm.trans h2).symm ▸ hs')).elim
    · exact hsk.left_unique ((h1.symm.trans h2).symm ▸ hs')
  have hk' : k = 0 := by
    have h1 : ((k : ℤ) : ℝ) < 1 ∧ (-1 : ℝ) < k := ⟨by linarith [ha.1, ha'.2],
      by linarith [ha.2, ha'.1]⟩
    have h2 : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  subst hk'
  simp only [Int.cast_zero, add_zero] at hab hk hsk
  have hbb : b = b' := hsk.right_unique (hab.symm ▸ hs')
  obtain rfl : j = j' := eE.injective (Subtype.ext (Prod.ext he (Prod.ext hab hbb)))
  have hlt := hs.lt
  exact Prod.ext rfl (mul_left_cancel₀ (sub_ne_zero.2 hlt.ne') (add_left_cancel hk.symm))

include hφ hP in
/-- A point of a segment on a coupon is an end of an arc of the graph and of the segment. -/
lemma exists_port_of_edge_eq [T2Space M] {j : Fin P.numEdges} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {c : Fin P.numCoupons} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (h : (P.edge j u).proj = P.coupon c p) :
    ∃ (i : Fin T.1.numEdges) (b : Fin 2) (q : (T.1.label (eC c).1).Port),
      (eE j).1.1 = Sum.inr i ∧ u = ((b : ℕ) : ℝ) ∧
      (eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * u = ((b : ℕ) : ℝ) ∧
      T.1.endpoint (i, b) = Sum.inl ⟨(eC c).1, q⟩ ∧
      p = (T.1.label (eC c).1).portPoint q := by
  obtain ⟨i, b, q, hei, ht, hq, hpq⟩ := T.1.exists_port_of_curve_eq_coupon (mapsTo_param j hu) hp
    ((hP.map_edge_proj hφ j hu).symm.trans ((congrArg φ h).trans (hP.coupon_eq c p hp)))
  dsimp only at ht
  refine ⟨i, b, q, hei, ?_, ht, hq, hpq⟩
  obtain ⟨hs, ha⟩ := (eE j).2
  have hlt := hs.lt
  have hstop : IsStop φ T (eE j).1.1
      ((eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * u) := by
    refine .inr ⟨i, hei, ?_⟩
    rw [ht]
    fin_cases b <;> simp
  have hni : u ∉ Ioo (0 : ℝ) 1 := fun hu' => hs.not_isStop (param_mem_Ioo j hu') hstop
  have hsub := hs.subset
  rw [hei] at hsub
  have h2 := (hsub (right_mem_Icc.2 hlt.le)).2
  rcases eq_or_lt_of_le hu.1 with rfl | h0
  · rw [mul_zero, add_zero] at ht
    fin_cases b
    · simp
    · simp only [Nat.cast_one] at ht
      linarith [ha.2]
  · obtain rfl : u = 1 := eq_of_le_of_not_lt hu.2 fun h1 => hni ⟨h0, h1⟩
    rw [mul_one, add_sub_cancel] at ht
    fin_cases b
    · simp only [Nat.cast_zero] at ht
      linarith [ha.1]
    · simp

include hP in
omit [FiniteDimensional ℝ E] in
/-- Each place of a coupon of the pieces is a place of the coupon of the graph. -/
lemma exists_label_port {c : Fin P.numCoupons} (q : (T.1.label (eC c).1).Port) :
    ∃ p : (P.label c).Port, (P.label c).portPoint p = (T.1.label (eC c).1).portPoint q ∧
      (P.label c).portEnd p = (T.1.label (eC c).1).portEnd q ∧
      (P.label c).arrives p = (T.1.label (eC c).1).arrives q :=
  (by rintro _ rfl; exact ⟨q, rfl, rfl, rfl⟩ : ∀ a, T.1.label (eC c).1 = a → ∃ p : a.Port,
    a.portPoint p = (T.1.label (eC c).1).portPoint q ∧
      a.portEnd p = (T.1.label (eC c).1).portEnd q ∧
      a.arrives p = (T.1.label (eC c).1).arrives q) _ (hP.label_eq c).symm

include hφ hT hP in
/-- An end of a segment in the open cube is attached. -/
lemma isAttached_of_mem [T2Space M] {j : Fin P.numEdges} {b : Fin 2}
    (hm : φ (P.edge j ((b : ℕ) : ℝ)).proj ∈ φ '' modelBox) : P.IsAttached (j, b) := by
  rw [hP.map_edge_proj hφ j (arcEnd_mem_Icc b)] at hm
  obtain ⟨hs, ha⟩ := (eE j).2
  set t := (eE j).1.2.1 + ((eE j).1.2.2 - (eE j).1.2.1) * ((b : ℕ) : ℝ) with htd
  have hstop : IsStop φ T (eE j).1.1 t := by
    fin_cases b <;> simp [t, hs.stop_left, hs.stop_right]
  obtain ⟨i, hei, hti⟩ := hstop.resolve_left (not_not.2 hm)
  obtain ⟨b', hb'⟩ : ∃ b' : Fin 2, t = ((b' : ℕ) : ℝ) := by
    rcases hti with h | h
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
  rw [hei, hb'] at hm
  obtain ⟨⟨c', q⟩, hq⟩ := T.1.exists_endpoint_eq_inl T.2 (i, b')
  have hat := (T.1.attached i b' c' q hq).2.2.1
  have hins : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c' p ∈ φ '' modelBox := fun p hp =>
    hT.coupon_mem_image hφ ((T.1.label c').portPoint_mem q) (hat ▸ hm) hp
  obtain ⟨c, hc⟩ := eC.surjective ⟨c', hins⟩
  obtain rfl : (eC c).1 = c' := congrArg Subtype.val hc
  obtain ⟨p, hp, -, -⟩ := hP.exists_label_port q
  refine ⟨⟨c, p⟩, hφ.1.injective ?_⟩
  show φ (P.edge j _).proj = φ (P.coupon c _)
  rw [hP.map_edge_proj hφ j (arcEnd_mem_Icc b), hp,
    hP.coupon_eq c _ ((T.1.label (eC c).1).portPoint_mem q), ← hat, hei, ← htd, hb']
  rfl

include hφ hP in
/-- The differential of a coupon read in space. -/
lemma differential_coupon (c : Fin P.numCoupons) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (w : ℝ × ℝ) :
    (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon (eC c).1) p w : E) =
      mfderiv (𝓡 3) I φ (P.coupon c p)
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (P.coupon c) p w) := by
  have hu := EmbeddedRibbonGraph.uniqueMDiffOn_unitSquare p hp
  have hd := (hφ.2.1.comp (hP.smooth_coupon c)).mdifferentiableAt (x := p) (by simp)
  have h1 := mfderivWithin_eq_mfderiv hu hd
  have h2 := mfderivWithin_eq_mfderiv hu
    ((T.1.smooth_coupon (eC c).1).mdifferentiableAt (x := p) (by simp))
  have h3 := mfderiv_comp p (hφ.2.1.mdifferentiable (by simp) (P.coupon c p))
    ((hP.smooth_coupon c).mdifferentiableAt (by simp))
  have h4 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (φ ∘ P.coupon c) (Icc 0 1) p =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon (eC c).1) (Icc 0 1) p :=
    mfderivWithin_congr (hP.coupon_eq c) (hP.coupon_eq c p hp)
  exact DFunLike.congr_fun (h2.symm.trans (h4.symm.trans (h1.trans h3))) w

include hφ hT hP in
/-- The pieces are those of a ribbon graph. -/
lemma isValid [T2Space M] : P.IsValid where
  isFramedLinkBand :=
    { smooth := fun i => by
        rw [hP.loop_eq]
        exact contMDiffOn_univ.1 (contMDiffOn_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv
          (fun _ _ => mem_univ _) (loop_mem_range (eL := eL) i))
      periodic := fun i t => by
        rw [hP.loop_eq]
        show tangentMap I (𝓡 3) (invFun φ) (T.1.band (Sum.inl (eL i).1) (0 + 1 * (t + 1))) = _
        rw [show (0 : ℝ) + 1 * (t + 1) = 0 + 1 * t + ((1 : ℤ) : ℝ) by push_cast; ring,
          T.1.band_inl_add_int]
        rfl
      injective := fun i i' s t h => by
        have h' := (hP.map_loop_proj i s).symm.trans
          ((congrArg φ h).trans (hP.map_loop_proj i' t))
        obtain ⟨he, hk⟩ := T.1.isFramedLinkBand.injective _ _ s t h'
        exact ⟨eL.injective (Subtype.ext he), hk⟩
      independent := fun i t => by
        have := linearIndependent_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv
          (fun _ _ => mem_univ _) (loop_mem_range (eL := eL) i) one_ne_zero (mem_univ t)
          (uniqueMDiffWithinAt_univ 𝓘(ℝ))
        simp only [mfderivWithin_univ] at this
        rw [hP.loop_eq]
        exact this }
  smooth_edge j := by
    rw [hP.edge_eq]
    exact contMDiffOn_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv (mapsTo_param j)
      (curve_mem_range (eE := eE) hφ j)
  independent_edge j t ht := by
    rw [hP.edge_eq]
    exact linearIndependent_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv (mapsTo_param j)
      (curve_mem_range (eE := eE) hφ j) (sub_ne_zero.2 (eE j).2.1.lt.ne') ht
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)
  smooth_coupon := hP.smooth_coupon
  immersed_coupon c p hp v w h := T.1.immersed_coupon (eC c).1 p hp (by
    rw [hP.differential_coupon hφ c hp, hP.differential_coupon hφ c hp, h])
  injOn_edge := hP.injOn_edge hφ hT
  injOn_coupon x hx y hy h := by
    have := T.1.injOn_coupon (x₁ := ((eC x.1).1, x.2)) (x₂ := ((eC y.1).1, y.2)) hx hy
      ((hP.coupon_eq _ _ hx).symm.trans ((congrArg φ h).trans (hP.coupon_eq _ _ hy)))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 this
    exact Prod.ext (eC.injective (Subtype.ext h1)) h2
  loop_ne_edge i j s t ht h := by
    obtain ⟨he, -⟩ := T.1.exists_shift_of_curve_eq (mem_univ s) (mapsTo_param j ht)
      ((hP.map_loop_proj i s).symm.trans ((congrArg φ h).trans (hP.map_edge_proj hφ j ht)))
    have hs := (eE j).2.1.stop_left
    rw [← he] at hs
    exact hs.elim (fun hn => hn ((eL i).2 _)) fun ⟨_, hj, _⟩ => Sum.inl_ne_inr hj
  loop_notMem_coupon i s c := by
    rintro ⟨p, hp, h⟩
    exact T.1.loop_notMem_coupon (eL i).1 s (eC c).1 ⟨p, hp,
      ((hP.coupon_eq c p hp).symm.trans ((congrArg φ h).trans (hP.map_loop_proj i s)))⟩
  edge_notMem_coupon j t ht c := by
    rintro ⟨p, hp, h⟩
    obtain ⟨-, b, -, -, hb, -⟩ := hP.exists_port_of_edge_eq hφ (Ioo_subset_Icc_self ht) hp h.symm
    fin_cases b <;> simp at hb <;> linarith [ht.1, ht.2]
  free_notMem q hq c := by
    rintro ⟨p, hp, h⟩
    refine hq (hP.isAttached_of_mem hφ hT ?_)
    rw [show (P.edge q.1 ((q.2 : ℕ) : ℝ)).proj = P.coupon c p from h.symm, hP.coupon_eq c p hp]
    exact (eC c).2 p hp
  port_used := by
    rintro ⟨c, p⟩
    obtain ⟨q, hpq⟩ := (by rintro _ rfl p; exact ⟨p, rfl⟩ : ∀ a, T.1.label (eC c).1 = a →
      ∀ p : a.Port, ∃ q : (T.1.label (eC c).1).Port,
        (T.1.label (eC c).1).portPoint q = a.portPoint p) _ (hP.label_eq c).symm p
    have hmem := (P.label c).portPoint_mem p
    obtain ⟨⟨i, b⟩, hq⟩ := T.1.endpoint.surjective (Sum.inl ⟨(eC c).1, q⟩)
    have hat : T.1.curve (Sum.inr i) ((b : ℕ) : ℝ) =
        T.1.coupon (eC c).1 ((P.label c).portPoint p) :=
      hpq ▸ (T.1.attached i b (eC c).1 q hq).2.2.1
    obtain ⟨a, a', hs, hb⟩ := IsCollared.exists_segment_end hφ b (i := i)
      (hat ▸ (eC c).2 _ hmem)
    have ha : a ∈ Ico (0 : ℝ) 1 := ⟨(hs.subset (left_mem_Icc.2 hs.lt.le)).1,
      hs.lt.trans_le (hs.subset (right_mem_Icc.2 hs.lt.le)).2⟩
    obtain ⟨j, hj⟩ := eE.surjective ⟨(Sum.inr i, a, a'), hs, ha⟩
    refine ⟨(j, b), hφ.1.injective ?_⟩
    show φ (P.edge j _).proj = φ (P.coupon c _)
    rw [hP.map_edge_proj hφ j (arcEnd_mem_Icc b), hP.coupon_eq c _ hmem, ← hat, hj]
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  attached j b c p h := by
    obtain ⟨i, b', q, hei, hb, ht, hq, hpq⟩ := hP.exists_port_of_edge_eq hφ (arcEnd_mem_Icc b)
      ((P.label c).portPoint_mem p) h
    obtain rfl : b = b' := Fin.ext (Nat.cast_injective hb)
    obtain ⟨p', hp', hend, harr⟩ := hP.exists_label_port q
    obtain rfl : p = p' := (P.label c).portPoint_injective (hpq.trans hp'.symm)
    obtain ⟨hcol, hdir, -, a, e, hsgn, hae, hv, hfr⟩ := T.1.attached i b (eC c).1 q hq
    rw [hend, harr]
    set d := (eE j).1.2.2 - (eE j).1.2.1
    have hd : 0 < d := sub_pos.2 (eE j).2.1.lt
    refine ⟨(hP.edgeColour_eq j).trans ((congrArg T.1.strandColour hei).trans hcol), hdir,
      d * a, e, ?_, ?_, ?_, ?_⟩
    · split_ifs at hsgn ⊢
      exacts [mul_pos hd hsgn, by rw [← mul_neg]; exact mul_pos hd hsgn]
    · rw [mul_assoc]
      exact mul_neg_of_pos_of_neg hd hae
    all_goals
      set x := (P.label c).portPoint p with hx
      have hxm : x ∈ Icc (0 : ℝ × ℝ) 1 := (P.label c).portPoint_mem p
      have hpt : (P.edge j ((b : ℕ) : ℝ)).proj = P.coupon c x := h
      let L : Space →L[ℝ] E := differential (𝓡 3) I φ (P.coupon c x)
      have hL : differential (𝓡 3) I φ (P.edge j ((b : ℕ) : ℝ)).proj = L :=
        congrArg (differential (𝓡 3) I φ) hpt
      have hinj : Injective L := (hφ.bijective_mfderiv _).1
      have hD : ∀ w, (differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon (eC c).1) x w : E) =
          L (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (P.coupon c) x w) :=
        hP.differential_coupon hφ c hxm
      rw [← hpq] at hv hfr
    · rw [hP.edge_eq] at hL ⊢
      set g : Space := mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (liftBand φ T (eE j).1.1 (eE j).1.2.1
        ((eE j).1.2.2 - (eE j).1.2.1) u).proj) (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ)
      have hg : (d • (T.1.velocity (eE j).1.1 ((b : ℕ) : ℝ) : E) : E) = L g := by
        rw [← hL]
        have := smul_velocity_eq hφ.2.1 hφ.1 hφ.bijective_mfderiv (mapsTo_param (eE := eE) j)
          (curve_mem_range (eE := eE) hφ j) (arcEnd_mem_Icc b)
          ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ (arcEnd_mem_Icc b))
        rw [ht] at this
        exact this
      have hv' : (T.1.velocity (eE j).1.1 ((b : ℕ) : ℝ) : E) =
          a • L (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (P.coupon c) x (0, 1)) := by
        rw [hei, ← hD]
        exact hv
      refine hinj ?_
      rw [map_smul, ← hg, hv', smul_smul]
    · set w : Space := (P.edge j ((b : ℕ) : ℝ)).2
      have hb2 : tangentMap (𝓡 3) I φ (P.edge j ((b : ℕ) : ℝ)) =
          T.1.band (eE j).1.1 ((b : ℕ) : ℝ) := by
        rw [hP.edge_eq, tangentMap_liftBand hφ.2.1 hφ.1 hφ.bijective_mfderiv
          (curve_mem_range (eE := eE) hφ j) (arcEnd_mem_Icc b), ht]
      have hw : L w = ((T.1.band (eE j).1.1 ((b : ℕ) : ℝ)).2 : E) := by
        rw [← hL]
        exact congrArg (fun q : TangentBundle I M => (q.2 : E)) hb2
      refine hinj ?_
      rw [map_smul, hw, ← hD, hei]
      exact hfr

end IsCutPieces

end Canon.Skein.RibbonTangle

end
