/-
Tests of smoothings of an oriented boundary.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing
import Canon.Lemmas.Topology.PiecewiseLinear.FanModel

/-!
# Tests of smoothings of an oriented boundary

The boundary of the fan over the integers, oriented as a part of the plane, is the line; the
coordinate on it is a smoothing for the standard orientation of the line and none for the opposite
one, and for the reversed fan it is the other way round.

In general an oriented smoothing is smooth on each simplex of the boundary, determines the
orientation of the manifold, is kept when both orientations are reversed, and in dimension zero
gives the sign `+` to the end points that an edge leaves by and `-` to those that it enters by.
-/

namespace BoundarySmoothingSanity

open Set Topology Filter Module Geometry Geometry.SimplicialComplex FanModel
open scoped Manifold ContDiff

/-- The coordinate smooths the boundary of the fan. -/
theorem isBoundarySmoothing_fan :
    (euclideanOrientation complex).IsBoundarySmoothing lineHomeo lineOrientation := by
  refine ⟨finrank_self ℝ, fun a u hu ha x _ => ?_⟩
  obtain ⟨k, hk⟩ := exists_eq_points hu
  refine ⟨fun y => y 0, univ, univ_mem, (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn,
    fun y _ => ⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq]⟩, ?_⟩
  have hne : u 1 0 - u 0 0 ≠ 0 := by
    rcases hk with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h', point]
  let b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    lineBasis.unitsSMul fun _ => Units.mk0 (u 1 0 - u 0 0) hne
  have hb : ∀ i, b i = u 1 0 - u 0 0 := fun i => by
    simp [b, Basis.unitsSMul_apply, lineBasis_apply, Units.smul_def]
  refine ⟨b, fun i => ?_, ?_⟩
  · rw [show (Fin.cast (finrank_self ℝ) i).succ = (1 : Fin 2) from
      Fin.ext (by simp), (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (x : Fin 2 → ℝ)).fderiv]
    exact hb i
  · by_cases hpos : (euclideanOrientation complex).toFun (Fin.cons a u) = 1
    · rw [if_pos hpos]
      exact (orientation_eq_iff b hb).2 (sub_pos.2 ((toFun_cons hu ha).1 hpos))
    · rw [if_neg hpos]
      refine (orientation_eq_neg_iff b hb).2 (lt_of_le_of_ne (sub_nonpos.2 ?_) hne)
      exact not_lt.1 ((toFun_cons hu ha).not.1 hpos)

/-- It does not smooth it for the opposite orientation of the line. -/
theorem not_isBoundarySmoothing_fan_neg :
    ¬(euclideanOrientation complex).IsBoundarySmoothing lineHomeo (-lineOrientation) := by
  rintro ⟨hn, h⟩
  obtain ⟨hu, ha, hx⟩ := edge_listing ![point 0, point 1] (Or.inl rfl)
  obtain ⟨g, U, hU, hg, hval, b, hb, hor⟩ := h apex _ hu ha middle hx
  have hd : fderiv ℝ g middle (point 1 - point 0) = 1 := fderiv_edge hU hg fun y hy => by
    simpa [chartAt_self_eq] using (hval y ⟨hy.1, by simpa [Set.pair_comm] using hy.2⟩).2
  have hb' : ∀ i, b i = (1 : ℝ) := fun i => by
    rw [hb i, show (Fin.cast hn i).succ = (1 : Fin 2) from Fin.ext (by simp)]
    exact hd
  rw [if_pos ((toFun_cons hu ha).2 (by simp [point]))] at hor
  have := (orientation_eq_neg_iff b hb').1 hor
  norm_num at this

/-! ### General properties -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ G H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {W : SimplicialComplex ℝ E} {n : ℕ} {oW : W.Orientation (n + 1)}
  {h : (W.boundary (n + 1)).space ≃ₜ M} {o o' : Manifold.Orientation I M}

omit [NormedAddCommGroup G] in
/-- Every point of the boundary lies in a simplex of it with a listing `u` that a vertex `a`
completes to a simplex of `W`. -/
theorem exists_listing (x : (W.boundary (n + 1)).space) :
    ∃ (a : E) (u : Fin (n + 1) → E), (W.boundary (n + 1)).IsOrderedFace u ∧
      W.IsOrderedFace (Fin.cons a u : Fin (n + 2) → E) ∧ (x : E) ∈ convexHull ℝ (range u) := by
  obtain ⟨t, ⟨-, v, hv, htv, hvc, w, ⟨hw, hvw, hwc⟩, huniq⟩, hxt⟩ := mem_space_iff.1 x.2
  obtain ⟨a, ha⟩ : ∃ a, w \ v = {a} := Finset.card_eq_one.1 (by
    rw [Finset.card_sdiff_of_subset hvw, hwc, hvc]; omega)
  have hav : a ∈ w ∧ a ∉ v := Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)
  set e := (v.equivFinOfCardEq hvc).symm
  set u : Fin (n + 1) → E := fun i => (e i : E)
  have hu : Function.Injective u := Subtype.val_injective.comp e.injective
  have himg : Finset.univ.image u = v := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
  refine ⟨a, u, ⟨hu, himg ▸ ⟨hv, v, hv, subset_rfl, hvc, w, ⟨hw, hvw, hwc⟩, huniq⟩⟩,
    ⟨Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hav.2 (hi ▸ (e i).2), hu⟩, ?_⟩, ?_⟩
  · have : Finset.univ.image (Fin.cons a u : Fin (n + 2) → E) = insert a v := by
      rw [← himg]; ext y; simp [Fin.exists_fin_succ, eq_comm]
    rw [this]
    exact W.down_closed hw (Finset.insert_subset hav.1 hvw) (Finset.insert_nonempty _ _)
  · refine convexHull_mono (fun y hy => ?_) hxt
    have hy' := htv hy
    rw [← himg, Finset.mem_image] at hy'
    obtain ⟨i, -, hi⟩ := hy'
    exact ⟨i, hi⟩

/-- A sign which is not `1` at a listing of a simplex is `-1`, so reversing both orientations
changes nothing. -/
theorem isBoundarySmoothing_reverse_iff :
    oW.reverse.IsBoundarySmoothing h (-o) ↔ oW.IsBoundarySmoothing h o := by
  have key : ∀ (a : E) (u : Fin (n + 1) → E), W.IsOrderedFace (Fin.cons a u : Fin (n + 2) → E) →
      ∀ y, (if oW.reverse.toFun (Fin.cons a u : Fin (n + 2) → E) = 1 then (-o).toFun y
        else -(-o).toFun y) =
          if oW.toFun (Fin.cons a u : Fin (n + 2) → E) = 1 then o.toFun y else -o.toFun y := by
    intro a u ha y
    show (if -oW.toFun _ = 1 then -o.toFun y else -(-o.toFun y)) = _
    rcases oW.toFun_eq_one_or _ ha with e | e <;> rw [e]
    · simp only [reduceCtorEq, ↓reduceIte, Int.reduceNeg]
      exact neg_neg (o.toFun y)
    · simp only [neg_neg, reduceCtorEq, ↓reduceIte, Int.reduceNeg]
  constructor <;> rintro ⟨hn, hsm⟩ <;> refine ⟨hn, fun a u hu ha x hx => ?_⟩ <;>
    obtain ⟨g, U, hU, hg, hval, b, hb, hor⟩ := hsm a u hu ha x hx <;>
    refine ⟨g, U, hU, hg, hval, b, hb, ?_⟩
  · rw [hor, key a u ha]
  · rw [hor, key a u ha]

/-- The oriented smoothing determines the orientation of the manifold. -/
theorem orientation_unique (ho : oW.IsBoundarySmoothing h o)
    (ho' : oW.IsBoundarySmoothing h o') : o = o' := by
  suffices ∀ m, o.toFun m = o'.toFun m by
    obtain ⟨f, hf⟩ := o
    obtain ⟨f', hf'⟩ := o'
    obtain rfl : f = f' := funext this
    rfl
  intro m
  obtain ⟨x, rfl⟩ := h.surjective m
  obtain ⟨hn, ho⟩ := ho
  obtain ⟨_, ho'⟩ := ho'
  obtain ⟨a, u, hu, ha, hx⟩ := exists_listing x
  obtain ⟨g, U, hU, hg, hval, b, hb, hor⟩ := ho a u hu ha x hx
  obtain ⟨g', U', hU', hg', hval', b', hb', hor'⟩ := ho' a u hu ha x hx
  have hd : ∀ y ∈ convexHull ℝ (range u),
      fderiv ℝ g x (y - x) = fderiv ℝ g' x (y - x) := fun y hy => by
    let γ : ℝ → E := fun s => (x : E) + s • (y - x)
    have hγ : HasDerivWithinAt γ (y - x) (Icc 0 1) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add (x : E)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
      rwa [one_smul] at this
    have h0 : γ 0 = x := by simp [γ]
    have hf : ∀ {f : E → G} {V : Set E}, V ∈ 𝓝 (x : E) → ContDiffOn ℝ ∞ f V →
        HasDerivWithinAt (f ∘ γ) (fderiv ℝ f x (y - x)) (Icc 0 1) 0 := fun hV hfV =>
      ((hfV.contDiffAt hV).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivWithinAt_of_eq
        (0 : ℝ) hγ h0.symm
    have hev : g ∘ γ =ᶠ[𝓝[Icc 0 1] (0 : ℝ)] g' ∘ γ := by
      filter_upwards [hγ.continuousWithinAt.preimage_mem_nhdsWithin
          (h0.symm ▸ Filter.inter_mem hU hU'), self_mem_nhdsWithin] with s hs hI
      have hmem : γ s ∈ convexHull ℝ (range u) :=
        (convex_convexHull ℝ _).add_smul_sub_mem hx hy hI
      have hsp : γ s ∈ (W.boundary (n + 1)).space := convexHull_subset_space hu.2 (by
        simpa [Finset.coe_image, image_univ] using hmem)
      exact (hval ⟨γ s, hsp⟩ ⟨hs.1, hmem⟩).2.trans (hval' ⟨γ s, hsp⟩ ⟨hs.2, hmem⟩).2.symm
    exact (uniqueDiffOn_Icc zero_lt_one _ ⟨le_rfl, zero_le_one⟩).eq_deriv _
      (hf hU hg) ((hf hU' hg').congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin ⟨le_rfl, zero_le_one⟩))
  have hbb : b = b' := Basis.eq_of_apply_eq fun i => by
    have hvert : ∀ k, u k ∈ convexHull ℝ (range u) := fun k =>
      subset_convexHull ℝ _ (mem_range_self k)
    have e : ∀ k, u k - u 0 = (u k - (x : E)) - (u 0 - (x : E)) := fun k => by abel
    refine (hb i).trans (Eq.trans ?_ (hb' i).symm)
    show fderiv ℝ g x _ = fderiv ℝ g' x _
    rw [e]
    exact (map_sub _ _ _).trans ((congrArg₂ (· - ·) (hd _ (hvert _)) (hd _ (hvert _))).trans
      (map_sub _ _ _).symm)
  rw [hbb] at hor
  rw [hor'] at hor
  split_ifs at hor
  · exact hor.symm
  · exact (neg_injective hor).symm

/-- An oriented smoothing is smooth on every closed simplex of the boundary. -/
theorem contMDiffOn_simplex (ho : oW.IsBoundarySmoothing h o) {a : E} {u : Fin (n + 1) → E}
    (hu : (W.boundary (n + 1)).IsOrderedFace u)
    (ha : W.IsOrderedFace (Fin.cons a u : Fin (n + 2) → E)) {f : E → M}
    (hf : ∀ y : (W.boundary (n + 1)).space, (y : E) ∈ convexHull ℝ (range u) → f y = h y) :
    ContMDiffOn 𝓘(ℝ, E) I ∞ f (convexHull ℝ (range u)) := by
  have hsub : convexHull ℝ (range u) ⊆ (W.boundary (n + 1)).space := fun y hy =>
    convexHull_subset_space hu.2 (by simpa [Finset.coe_image, image_univ] using hy)
  intro y hy
  obtain ⟨_, ho⟩ := ho
  obtain ⟨g, U, hU, hg, hval, -⟩ := ho a u hu ha ⟨y, hsub hy⟩ hy
  rw [contMDiffWithinAt_iff]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousOn f (convexHull ℝ (range u)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (h.continuous.comp (continuous_subtype_val.subtype_mk fun z => hsub z.2)).congr
        fun z => (hf ⟨z, hsub z.2⟩ z.2).symm
    exact hc y hy
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ, modelWithCornersSelf_coe]
    have hev : ∀ᶠ z in 𝓝[convexHull ℝ (range u)] y, (extChartAt I (f y) ∘ f) z = g z := by
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with z hzU hz
      show extChartAt I (f y) (f z) = g z
      rw [hf ⟨y, hsub hy⟩ hy, hf ⟨z, hsub hz⟩ hz, (hval ⟨z, hsub hz⟩ ⟨hzU, hz⟩).2]
    exact (hg.contDiffAt hU).contDiffWithinAt.congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin hy)

/-- In dimension zero a smoothing is a matching of signs: at a point of the boundary the
orientation is the positive one exactly when the edge that arrives there is a positive listing
(the point first comes second), as `∂[p, q] = q - p` asks. -/
theorem isBoundarySmoothing_zero_iff [FiniteDimensional ℝ G] {W : SimplicialComplex ℝ E}
    {oW : W.Orientation 1}
    {h : (W.boundary 1).space ≃ₜ M} (hG : finrank ℝ G = 0) :
    oW.IsBoundarySmoothing h o ↔
      ∀ (a : E) (u : Fin 1 → E), (W.boundary 1).IsOrderedFace u →
        W.IsOrderedFace (Fin.cons a u : Fin 2 → E) → ∀ hx : u 0 ∈ (W.boundary 1).space,
          ∀ b : Basis (Fin (finrank ℝ G)) ℝ (TangentSpace I (h ⟨u 0, hx⟩)),
            o.toFun (h ⟨u 0, hx⟩) =
              if oW.toFun (Fin.cons a u : Fin 2 → E) = 1 then b.orientation
              else -b.orientation := by
  have he : IsEmpty (Fin (finrank ℝ G)) := by rw [hG]; infer_instance
  constructor
  · rintro ⟨hn, ho⟩ a u hu ha hx b
    obtain ⟨g, U, -, -, -, b', -, hor⟩ := ho a u hu ha ⟨u 0, hx⟩
      (subset_convexHull ℝ _ (mem_range_self 0))
    rw [show b' = b from Basis.eq_of_apply_eq fun i => he.elim i] at hor
    rw [hor]
    split_ifs
    · rfl
    · exact (neg_neg (o.toFun (h ⟨u 0, hx⟩))).symm
  · intro hall
    refine ⟨hG, fun a u hu ha x hx => ?_⟩
    have hru : range u = {u 0} := by
      ext z
      simp [Fin.exists_fin_one, eq_comm]
    rw [hru, convexHull_singleton, mem_singleton_iff] at hx
    refine ⟨fun _ => extChartAt I (h x) (h x), univ, Filter.univ_mem, contDiffOn_const,
      fun y hy => ?_, ?_⟩
    · obtain rfl : y = x := Subtype.ext (by
        have := hy.2
        rw [hru, convexHull_singleton, mem_singleton_iff] at this
        rw [this, hx])
      exact ⟨mem_extChartAt_source _, rfl⟩
    · obtain ⟨x, hx'⟩ := x
      simp only at hx
      subst hx
      let b : Basis (Fin (finrank ℝ G)) ℝ (TangentSpace I (h ⟨u 0, hx'⟩)) := finBasis ℝ G
      refine ⟨b, fun i => he.elim i, ?_⟩
      rw [hall a u hu ha hx' b]
      split_ifs
      · rfl
      · exact (neg_neg b.orientation).symm

/-- On the boundary of a union of segments of the line the orientation is positive at a right end
point and negative at a left one. -/
theorem isBoundarySmoothing_line_iff [FiniteDimensional ℝ G]
    {W : SimplicialComplex ℝ (Fin 1 → ℝ)} {h : (W.boundary 1).space ≃ₜ M} (hG : finrank ℝ G = 0) :
    (euclideanOrientation W).IsBoundarySmoothing h o ↔
      ∀ (a : Fin 1 → ℝ) (u : Fin 1 → Fin 1 → ℝ), (W.boundary 1).IsOrderedFace u →
        W.IsOrderedFace (Fin.cons a u : Fin 2 → Fin 1 → ℝ) →
          ∀ hx : u 0 ∈ (W.boundary 1).space,
            ∀ b : Basis (Fin (finrank ℝ G)) ℝ (TangentSpace I (h ⟨u 0, hx⟩)),
              o.toFun (h ⟨u 0, hx⟩) = if a 0 < u 0 0 then b.orientation else -b.orientation := by
  rw [isBoundarySmoothing_zero_iff hG]
  refine forall₄_congr fun a u _ ha => forall₂_congr fun hx b => ?_
  have hdet : rowsDet (Fin.cons a u : Fin 2 → Fin 1 → ℝ) = u 0 0 - a 0 := by
    rw [rowsDet, Matrix.det_fin_two]
    simp
  have hsign : (euclideanOrientation W).toFun (Fin.cons a u : Fin 2 → Fin 1 → ℝ) = 1 ↔
      a 0 < u 0 0 := by
    have := euclideanOrientation_apply ha
    rw [hdet] at this
    rcases (euclideanOrientation W).toFun_eq_one_or _ ha with e | e <;> rw [e] at this ⊢ <;>
      push_cast at this
    · exact iff_of_true rfl (by linarith)
    · exact iff_of_false (by decide) (by linarith)
  simp only [hsign]

end BoundarySmoothingSanity
