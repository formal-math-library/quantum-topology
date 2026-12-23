import Canon.Bordism.PreCob
import Canon.Published5.CircleManifold
import Canon.Published5.ManifoldCuts
import Canon.Published5.ManifoldSpectrum
import Canon.Published5.ManifoldStabilisation.Sanity
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Tests of the long manifolds with cuts

* The critical values of a circle of radius `r` are `r` and `-r`; the line has none, and on points
  each value is critical. So a circle is cut at `-1`, `0` and `1` into two half circles.
* Two regular levels of one manifold are joined by one edge, from the lower to the upper one: the
  simplicial space is the nerve of a poset.
* Without the tangential structure the long manifolds with cuts are simplices of the space of
  non-compact bordisms in `ℝ^q × ℝ`, and they are all those over a long manifold.
* In the realisation the cuts and the manifolds move: a point moves off to infinity away from a cut.
-/

namespace Published5.ManifoldCutsSanity

open Bundle CategoryTheory HigherBord Opposite Set StabilisationSanity
open scoped Simplicial

variable {X F : Type} {E : X → Type} [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d q p : ℕ}

/-! ### Critical values -/

/-- The numbers `a_0 ≤ ⋯ ≤ a_p` cut a circle of radius `r` unless one of them is `r` or `-r`. -/
theorem exists_cut_circle_iff {r : ℝ} (hr : 0 < r)
    (h : ManifoldSpace.circle hr ∈ longManifolds _ _ 1 (1 + 1) 1) {a : Fin (p + 1) → ℝ}
    (ha : Monotone a) : (∃ x : CutManifold ℝ (Trivial Unit ℝ) 1 1 p, x.manifold = ⟨_, h⟩ ∧
      x.level = a) ↔ ∀ i, |a i| ≠ r := by
  have hn (x : EuclideanSpace ℝ (Fin 2)) (hx : x 1 = 0) : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hx]
    simp [Real.sqrt_sq_eq_abs]
  constructor
  · rintro ⟨x, hx, rfl⟩ i hi
    have hc : ‖!₂[x.level i, 0]‖ = r := (hn _ rfl).trans hi
    have hx' := x.isRegularLevel_level i
    rw [hx] at hx'
    obtain ⟨v, hv, hv0⟩ := hx' _ hc rfl
    have := (mem_tangentSpace_circle hr hc).1 hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero] at this
    exact (mul_ne_zero (abs_pos.1 (hi ▸ hr)) hv0) this
  · refine fun h' => ⟨⟨⟨_, h⟩, a, ha, fun i x hx hxa => ?_⟩, rfl, rfl⟩
    refine ⟨!₂[-x 1, x 0], (mem_tangentSpace_circle hr hx).2 (by simp; ring), ?_⟩
    exact neg_ne_zero.2 fun h1 => h' i (hxa ▸ (hn x h1).symm.trans hx)

/-- The circle of radius `1/2` is cut at `-1`, `0` and `1`: a bordism from the empty manifold to two
points and one back. -/
theorem exists_cut_circle : ∃ x : CutManifold ℝ (Trivial Unit ℝ) 1 1 2,
    x.manifold.1 = .circle one_half_pos ∧ x.level = ![-1, 0, 1] := by
  have h : ManifoldSpace.circle (one_half_pos (α := ℝ)) ∈ longManifolds _ _ 1 (1 + 1) 1 :=
    fun x hx i _ => ((PiLp.norm_apply_le x i).trans hx.le).trans_lt one_half_lt_one
  obtain ⟨x, hx, hx'⟩ := (exists_cut_circle_iff one_half_pos h (a := ![-1, 0, 1])
    (Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))).2
      fun i => by fin_cases i <;> norm_num
  exact ⟨x, congrArg Subtype.val hx, hx'⟩

/-- The line is cut at any numbers `a_0 ≤ ⋯ ≤ a_p`. -/
theorem exists_cut_flat {a : Fin (p + 1) → ℝ} (ha : Monotone a) :
    ∃ x : CutManifold _ _ 1 0 p, x.manifold.1 = .flat 1 ∧ x.level = a :=
  ⟨⟨⟨.flat 1, longManifolds_self.ge trivial⟩, a, ha, fun i x _ _ =>
    ⟨EuclideanSpace.single 0 1, by
      change _ ∈ tangentSpace (univ : Set (EuclideanSpace ℝ (Fin 1))) x
      rw [tangentSpace_eq_top_of_mem_nhds Filter.univ_mem]
      trivial, by simp⟩⟩, rfl, rfl⟩

/-- On points the first coordinate has only critical values: the cuts miss the points. -/
theorem ne_level (x : CutManifold F E 0 q p) (i : Fin (p + 1)) :
    ∀ y ∈ x.manifold.1.manifold.1, y 0 ≠ x.level i := fun y hy h => by
  obtain ⟨v, hv, hv0⟩ := x.isRegularLevel_level i y hy h
  have := Submodule.finrank_eq_zero.1 (finrank_tangentSpace x.manifold.1.manifold.2.2.2 hy)
  rw [this, Submodule.mem_bot] at hv
  exact hv0 (by rw [hv, PiLp.zero_apply])

/-! ### The simplicial space -/

/-- The face `i` forgets the cut `i`. -/
theorem level_δ (x : (cutSets F E d q) _⦋p + 1⦌) (i : Fin (p + 2)) (j : Fin (p + 1)) :
    ((cutSets F E d q).δ i x).level j = x.level (i.succAbove j) :=
  rfl

/-- The edges go upwards. -/
theorem level_le_level (e : (cutSets F E d q) _⦋1⦌) :
    ((cutSets F E d q).δ 1 e).level 0 ≤ ((cutSets F E d q).δ 0 e).level 0 :=
  e.monotone_level (Fin.zero_le 1)

/-- Two regular levels `a ≤ b` of one long manifold are joined by exactly one edge, from `a` to
`b`. -/
theorem existsUnique_edge (x y : (cutSets F E d q) _⦋0⦌) (h : x.manifold = y.manifold)
    (hxy : x.level 0 ≤ y.level 0) :
    ∃! e : (cutSets F E d q) _⦋1⦌, (cutSets F E d q).δ 1 e = x ∧ (cutSets F E d q).δ 0 e = y := by
  let e : CutManifold F E d q 1 :=
    { manifold := x.manifold
      level := ![x.level 0, y.level 0]
      monotone_level := Fin.monotone_iff_le_succ.2 fun i => by
        rw [Subsingleton.elim i 0]
        exact hxy
      isRegularLevel_level := Fin.forall_fin_two.2
        ⟨x.isRegularLevel_level 0, h ▸ y.isRegularLevel_level 0⟩ }
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · exact CutManifold.ext rfl (funext (Fin.forall_fin_one.2 rfl))
  · exact CutManifold.ext h (funext (Fin.forall_fin_one.2 rfl))
  · rintro e' ⟨rfl, rfl⟩
    exact CutManifold.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-! ### The simplicial space of non-compact bordisms -/

/-- The coordinates of `ℝ^(1+q)` other than the first, and the first. -/
noncomputable def splitFirst (q : ℕ) :
    EuclideanSpace ℝ (Fin (1 + q)) →L[ℝ] EuclideanSpace ℝ (Fin q) × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.toLp 2 fun i => x (Fin.natAdd 1 i), x 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem splitFirst_injective (q : ℕ) : Function.Injective (splitFirst q) := by
  intro x y h
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.fin_one_eq_zero j]
    exact congrArg Prod.snd h
  · exact congrFun (congrArg (fun p => WithLp.ofLp p.1) h) j

/-- Numbers cut a long manifold exactly if they form with it a simplex of the space of non-compact
bordisms in `ℝ^q × ℝ`. -/
theorem isPreCobPair_iff (M : longManifolds F E d (1 + q) 1) (a : Fin (p + 1) → ℝ) :
    IsPreCobPair (EuclideanSpace ℝ (Fin q)) d
      (a, M.1.manifold.push (splitFirst q) (splitFirst_injective q)) ↔
        ∃ x : CutManifold F E d q p, x.manifold = M ∧ x.level = a := by
  have hx : (∃ x : CutManifold F E d q p, x.manifold = M ∧ x.level = a) ↔
      Monotone a ∧ ∀ i, IsRegularLevel M (a i) :=
    ⟨by rintro ⟨x, rfl, rfl⟩; exact ⟨x.monotone_level, x.isRegularLevel_level⟩,
      fun h => ⟨⟨M, a, h.1, h.2⟩, rfl, rfl⟩⟩
  have hp : IsProperMap fun x : splitFirst q '' M.1.manifold.1 => x.1.2 := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_snd.comp continuous_subtype_val,
      fun K hK => Subtype.isCompact_iff.2 ?_⟩
    have hcl : IsClosed (splitFirst q '' M.1.manifold.1) := closure_subset_iff_isClosed.1 <| by
      simpa using (M.1.manifold.push (splitFirst q) (splitFirst_injective q)).2.2.1
    have hB : IsCompact (WithLp.toLp 2 '' Set.pi univ fun _ : Fin q => Icc (-1 : ℝ) 1) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    refine (hB.prod hK).of_isClosed_subset (s := _) ?_ ?_
    · exact (Subtype.image_preimage_coe _ (Prod.snd ⁻¹' K)).symm ▸
        hcl.inter (hK.isClosed.preimage continuous_snd)
    · rintro _ ⟨⟨_, x, hx, rfl⟩, hyK, rfl⟩
      exact ⟨⟨_, fun i _ => abs_le.1 (M.2 x hx _ (by simp)).le, rfl⟩, hyK⟩
  refine .trans (and_congr_right fun _ => (and_iff_right hp).trans (forall_congr' fun i => ?_))
    hx.symm
  refine forall_mem_image.trans (forall₃_congr fun x hx _ => ?_)
  have h : tangentSpace (splitFirst q '' M.1.manifold.1) (splitFirst q x) = _ :=
    tangentSpace_image M.1.manifold.2.2.2 _ (splitFirst_injective q) hx
  change (∃ v ∈ tangentSpace (splitFirst q '' M.1.manifold.1) (splitFirst q x), v.2 ≠ 0) ↔ _
  rw [h]
  exact exists_mem_image

/-- Without the tangential structure the long manifolds with cuts form a part of the simplicial set
of non-compact bordisms in `ℝ^q × ℝ`. -/
noncomputable def toPreCob : cutSets F E d q ⋙ CategoryTheory.forget TopCat ⟶
    preCob (EuclideanSpace ℝ (Fin q)) d ⋙ CategoryTheory.forget TopCat where
  app p := ↾fun x : CutManifold F E d q p.unop.len =>
    (⟨_, (isPreCobPair_iff x.manifold x.level).2 ⟨x, rfl, rfl⟩⟩ :
      PreCobPoint (EuclideanSpace ℝ (Fin q)) d p.unop.len)
  naturality _ _ _ := rfl

/-! ### The sequence of the realisations -/

/-- The simplices of degree `p` are the continuous families of long manifolds with `p + 1` cuts over
the standard simplex of the same degree. -/
noncomputable def simplexEquiv : ((cutsSeq F E d).obj q) _⦋p⦌ ≃
    C(stdSimplex ℝ (Fin (p + 1)), CutManifold F E d q p) :=
  TopCat.toSSetObjEquiv (TopCat.of (CutManifold F E d q p)) (op ⦋p⦌)

/-- Stabilisation keeps the cuts and stabilises the manifolds. -/
theorem simplexEquiv_map (x : ((cutsSeq F E d).obj q) _⦋p⦌) (t : stdSimplex ℝ (Fin (p + 1))) :
    let y := simplexEquiv (((cutsSeq F E d).map (homOfLE q.le_succ)).app _ x) t
    y.manifold = stabiliseLong F E d (1 + q) 1 (simplexEquiv x t).manifold ∧
      y.level = (simplexEquiv x t).level := by
  have h : (cutsSeq F E d).map (homOfLE q.le_succ) = _ := Functor.ofSequence_map_homOfLE_succ _ _
  rw [h]
  exact ⟨rfl, rfl⟩

/-- Edges with the same ends may differ, because the cuts may move in between. -/
theorem exists_edges_ne : ∃ e e' : ((cutsSeq F E d).obj q) _⦋1⦌, e ≠ e' ∧
    ((cutsSeq F E d).obj q).δ 0 e = ((cutsSeq F E d).obj q).δ 0 e' ∧
      ((cutsSeq F E d).obj q).δ 1 e = ((cutsSeq F E d).obj q).δ 1 e' := by
  let f (g : C(stdSimplex ℝ (Fin 2), ℝ)) : C(stdSimplex ℝ (Fin 2), CutManifold F E d q 1) :=
    ⟨fun t => ⟨⟨.empty, fun x hx => hx.elim⟩, fun _ => g t, monotone_const, fun _ x hx => hx.elim⟩,
      continuous_induced_rng.2 (continuous_const.prodMk (continuous_pi fun _ => g.continuous))⟩
  let g : C(stdSimplex ℝ (Fin 2), ℝ) := ⟨fun t => t.1 0 * t.1 1,
    ((continuous_apply 0).comp continuous_subtype_val).mul
      ((continuous_apply 1).comp continuous_subtype_val)⟩
  have hg (t : stdSimplex ℝ (Fin 1)) (φ : Fin 1 → Fin 2) : g (stdSimplex.map φ t) = 0 := by
    rw [Subsingleton.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex]
    change (Pi.single (φ 0) 1 : Fin 2 → ℝ) 0 * (Pi.single (φ 0) 1 : Fin 2 → ℝ) 1 = 0
    generalize φ 0 = i
    fin_cases i <;> simp
  refine ⟨simplexEquiv.symm (f g), simplexEquiv.symm (f 0), fun h => ?_,
    simplexEquiv.injective (ContinuousMap.ext fun t =>
      CutManifold.ext rfl (funext fun _ => hg t _)),
    simplexEquiv.injective (ContinuousMap.ext fun t =>
      CutManifold.ext rfl (funext fun _ => hg t _))⟩
  have : g stdSimplex.barycenter = 0 :=
    congrArg (fun f => (f stdSimplex.barycenter).level 0) (simplexEquiv.symm.injective h)
  simp [g, stdSimplex.barycenter_apply] at this

/-- The long manifolds with a fixed regular level, as a part of the space of long manifolds with
cuts. -/
noncomputable def constCut (a : ℝ) :
    TopCat.toSSet.obj (TopCat.of {M : longManifolds F E d (1 + q) 1 // IsRegularLevel M a}) ⟶
      (cutsSeq F E d).obj q where
  app p := (TopCat.toSSet.map (TopCat.ofHom ⟨fun M =>
      (⟨M.1, fun _ => a, monotone_const, fun _ => M.2⟩ : CutManifold F E d q p.unop.len),
    continuous_induced_rng.2 (continuous_subtype_val.prodMk continuous_const)⟩)).app p
  naturality _ _ _ := rfl

/-- From the middle of the interval on the structure map of the spectrum of manifolds moves a
manifold upwards. -/
theorem nonneg_of_mem_suspendManifold {N : ℕ} {M : ManifoldSpace F E d (EuclideanSpace ℝ (Fin N))}
    {t : unitInterval} (ht : unitInterval.sigmoid 0 ≤ t) {y : EuclideanSpace ℝ (Fin (N + 1))}
    (hy : y ∈ (suspendManifold F E d N (t, M)).manifold.1) : 0 ≤ y (Fin.last N) := by
  change y ∈ ((stabilise F E d N M).translate (lastAxis N (loopCoordinate t))).manifold.1 at hy
  by_cases h : t ∈ range unitInterval.sigmoid
  · obtain ⟨c, rfl⟩ := h
    rw [loopCoordinate_sigmoid] at hy
    have : (y - EuclideanSpace.single (Fin.last N) c) (Fin.last N) = 0 := (mem_stabilise_iff.1 hy).2
    rw [PiLp.sub_apply, PiLp.single_eq_same, sub_eq_zero] at this
    exact this ▸ unitInterval.sigmoid_le_iff.1 ht
  · rw [show loopCoordinate t = .infty from collapse_of_notMem h] at hy
    exact hy.elim

/-- The manifolds move too: a point moves off to infinity along the long direction, away from a
cut. -/
theorem exists_escaping_point : ∃ v w : ((cutsSeq Unit (Trivial Unit Unit) 0).obj 0) _⦋0⦌,
    (simplexEquiv v (stdSimplex.vertex 0)).manifold.1.manifold.1.Nonempty ∧
      (simplexEquiv w (stdSimplex.vertex 0)).manifold.1.manifold.1 = ∅ ∧
        SSet.π₀.mk v = SSet.π₀.mk w := by
  let S := {M : longManifolds Unit (Trivial Unit Unit) 0 (1 + 0) 1 // IsRegularLevel M (-1)}
  let f (t : unitInterval) : S :=
    ⟨⟨suspendManifold _ _ 0 0 (max t (unitInterval.sigmoid 0), .point 0),
      longManifolds_self.ge trivial⟩, fun y hy h => by
        have := nonneg_of_mem_suspendManifold (le_max_right _ _) hy
        rw [show y (Fin.last 0) = -1 from h] at this
        norm_num at this⟩
  have hf : Continuous f := (((suspendManifold _ _ 0 0).continuous.comp
    ((continuous_id.max continuous_const).prodMk continuous_const)).subtype_mk _).subtype_mk _
  refine ⟨(constCut (-1)).app _ (TopCat.toSSetObj₀Equiv.symm (f 0)),
    (constCut (-1)).app _ (TopCat.toSSetObj₀Equiv.symm (f 1)), ?_, ?_, ?_⟩
  · change ((stabilise _ _ 0 0 (.point 0)).translate (lastAxis 0
      (loopCoordinate (max 0 (unitInterval.sigmoid 0))))).manifold.1.Nonempty
    rw [max_eq_right unitInterval.nonneg', loopCoordinate_sigmoid]
    exact ⟨_, 0, rfl, (sub_self _).symm⟩
  · change ((stabilise _ _ 0 0 (.point 0)).translate (lastAxis 0
      (loopCoordinate (max 1 (unitInterval.sigmoid 0))))).manifold.1 = ∅
    rw [max_eq_left unitInterval.le_one', loopCoordinate_one]
    rfl
  · have h : SSet.π₀.mk (X := TopCat.toSSet.obj (TopCat.of S)) (TopCat.toSSetObj₀Equiv.symm (f 0)) =
        SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm (f 1)) :=
      SSet.π₀.sound (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm ⟨⟨f, hf⟩, rfl, rfl⟩))
    exact congrArg (SSet.mapπ₀ (constCut (-1))) h

end Published5.ManifoldCutsSanity
