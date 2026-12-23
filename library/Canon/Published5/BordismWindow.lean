import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.TangleGeneral.SmoothPreimage
import Canon.Published5.ManifoldContinuity
import Canon.Published5.SliceFamily
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The window of a family of bordisms

A `q`-simplex of the realisation of the bordism category is a family of bordisms in `ℝ^r × ℝ^d` over
a simplex, with `q + 1` intervals `[a_j, b_j]` in each of the `d` directions of cutting. At a point
`s` of the simplex one looks at the part of the bordism in the box with the sides
`(∑ s_j a_j, ∑ s_j b_j)`, its window, and stretches this box to `ℝ^d`. The result is a submanifold
of `ℝ^(d+r)`, closed as a subset. At the `j`-th vertex the window is the box of the `j`-th
intervals, and the windows respect the simplicial operators. Over the standard simplex they form a
continuous family.

## Main definitions

* `Published5.windowPoint I s y`: the point of `ℝ^r × ℝ^d` that is seen at the point `y` of
  `ℝ^(d+r)`.
* `Published5.window σ s`: the part of the family `σ` of bordisms that is seen at `s`.
-/

open Bundle Filter Function HigherBord Set
open scoped ContDiff Topology

noncomputable section

namespace Published5

variable {d r n q : ℕ}

/-- The mean of the end points `c j s`, with the barycentric coordinates of `s` as weights. -/
def meanEnd (c : Fin (q + 1) → ExtSimplex q → ℝ) (s : ExtSimplex q) : ℝ :=
  ∑ j, s.1 j * c j s

/-- The point of `ℝ^r × ℝ^d` seen at the point `y` of `ℝ^(d+r)` through the window over `s`: the
last `r` coordinates of `y` are kept, and each `x` of the first `d` coordinates goes to the point
`a + (b - a) sigmoid x` of the side `(a, b)` of the window. -/
def windowPoint (I : Fin d → IntSimplex q q) (s : ExtSimplex q)
    (y : EuclideanSpace ℝ (Fin (d + r))) : (Fin r → ℝ) × (Fin d → ℝ) :=
  (fun j => y (Fin.natAdd d j), fun i =>
    AffineMap.lineMap (meanEnd (I i).a s) (meanEnd (I i).b s) (Real.sigmoid (y (Fin.castAdd r i))))

/-- The point that is seen at `y` over `s`, as a point of the total space over the simplex. -/
def windowTotal (I : Fin d → IntSimplex q q) (s : ExtSimplex q)
    (y : EuclideanSpace ℝ (Fin (d + r))) : Total r d q :=
  ((windowPoint I s y).1, (windowPoint I s y).2, s)

section Window

variable (I : Fin d → IntSimplex q q)

/-- The derivative of the window. -/
theorem hasFDerivAt_windowPoint (s : ExtSimplex q) (y : EuclideanSpace ℝ (Fin (d + r))) :
    HasFDerivAt (windowPoint I s)
      ((ContinuousLinearMap.pi fun j => EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd d j)).prod
        (ContinuousLinearMap.pi fun i => (deriv Real.sigmoid (y (Fin.castAdd r i)) *
          (meanEnd (I i).b s - meanEnd (I i).a s)) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd r i))) y := by
  refine (hasFDerivAt_pi.2 fun j => (EuclideanSpace.proj (𝕜 := ℝ) _).hasFDerivAt).prodMk
    (hasFDerivAt_pi.2 fun i => ?_)
  have h := ((differentiableAt_sigmoid (x := y (Fin.castAdd r i))).hasDerivAt.mul_const
    (meanEnd (I i).b s - meanEnd (I i).a s)).add_const (meanEnd (I i).a s)
  simpa [AffineMap.lineMap_apply_ring', Function.comp_def] using
    h.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd r i)).hasFDerivAt

/-- The value of the derivative of the window at a vector. -/
theorem fderiv_windowPoint_apply (s : ExtSimplex q) (y e : EuclideanSpace ℝ (Fin (d + r))) :
    fderiv ℝ (windowPoint I s) y e =
      (fun j => e (Fin.natAdd d j), fun i => deriv Real.sigmoid (y (Fin.castAdd r i)) *
        (meanEnd (I i).b s - meanEnd (I i).a s) * e (Fin.castAdd r i)) := by
  rw [(hasFDerivAt_windowPoint I s y).fderiv]
  rfl

/-- The window depends smoothly on the point of the simplex. -/
theorem exists_contDiff_windowTotal (r : ℕ) :
    ∃ Φ : EuclideanSpace ℝ (Fin (d + r)) × (Fin (q + 1) → ℝ) → Ambient r d q, ContDiff ℝ ∞ Φ ∧
      (∀ z, (Φ z).2.2 = z.2) ∧
      (∀ y (s : ExtSimplex q), Φ (y, s.1) = (windowTotal I s y).toAmbient) ∧
      ∀ y (s : ExtSimplex q) e, fderiv ℝ Φ (y, s.1) (e, 0) =
        ((fderiv ℝ (windowPoint I s) y e).1, (fderiv ℝ (windowPoint I s) y e).2, 0) := by
  choose A hA hAI using fun i j => (I i).smooth_a j
  choose B hB hBI using fun i j => (I i).smooth_b j
  have hcoord (i : Fin (d + r)) :
      ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (d + r)) × (Fin (q + 1) → ℝ) => z.1 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hmean (C : Fin (q + 1) → (Fin (q + 1) → ℝ) → ℝ) (hC : ∀ j, ContDiff ℝ ∞ (C j)) :
      ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (d + r)) × (Fin (q + 1) → ℝ) =>
        ∑ j, z.2 j * C j z.2 :=
    ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).mul (hC j)).comp contDiff_snd
  let Φ : EuclideanSpace ℝ (Fin (d + r)) × (Fin (q + 1) → ℝ) → Ambient r d q := fun z =>
    (fun j => z.1 (Fin.natAdd d j), fun i => Real.sigmoid (z.1 (Fin.castAdd r i)) *
      (∑ j, z.2 j * B i j z.2 - ∑ j, z.2 j * A i j z.2) + ∑ j, z.2 j * A i j z.2, z.2)
  have hΦ : ContDiff ℝ ∞ Φ := by
    refine (contDiff_pi.2 fun j => hcoord _).prodMk
      ((contDiff_pi.2 fun i => ?_).prodMk contDiff_snd)
    exact (((contDiff_sigmoid.of_le le_top).comp (hcoord _)).mul
      ((hmean _ (hB i)).sub (hmean _ (hA i)))).add (hmean _ (hA i))
  have hΦI : ∀ y (s : ExtSimplex q), Φ (y, s.1) = (windowTotal I s y).toAmbient := fun y s => by
    simp only [Φ, hAI, hBI]
    exact Prod.ext rfl (Prod.ext (funext fun i => (AffineMap.lineMap_apply_ring' _ _ _).symm) rfl)
  refine ⟨Φ, hΦ, fun z => rfl, hΦI, fun y s e => ?_⟩
  have h := HasFDerivAt.comp (f := fun y => (y, s.1)) y
    (hΦ.differentiable (by simp) _).hasFDerivAt
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s.1 y))
  have hw := (hasFDerivAt_windowPoint I s y).differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (h.unique ((hw.fst.prodMk (hw.snd.prodMk
    (hasFDerivAt_const s.1 y))).congr_of_eventuallyEq (Eventually.of_forall fun y => hΦI y s))) e

/-- The window depends continuously on the point of the simplex. -/
theorem continuous_windowTotal :
    Continuous fun p : ExtSimplex q × EuclideanSpace ℝ (Fin (d + r)) => windowTotal I p.1 p.2 := by
  obtain ⟨Φ, hΦ, -, hΦI, -⟩ := exists_contDiff_windowTotal I r
  refine Total.isInducing_toAmbient.continuous_iff.2 ?_
  exact (hΦ.continuous.comp (continuous_snd.prodMk
    (continuous_subtype_val.comp continuous_fst))).congr fun p => hΦI _ _

/-- The derivative of the window depends continuously on the point of the simplex. -/
theorem continuous_fderiv_windowPoint : Continuous fun p : ExtSimplex q ×
    (EuclideanSpace ℝ (Fin (d + r)) × EuclideanSpace ℝ (Fin (d + r))) =>
      fderiv ℝ (windowPoint I p.1) p.2.1 p.2.2 := by
  obtain ⟨Φ, hΦ, -, -, hΦ'⟩ := exists_contDiff_windowTotal I r
  have h : Continuous fun p : ExtSimplex q × (EuclideanSpace ℝ (Fin (d + r)) ×
      EuclideanSpace ℝ (Fin (d + r))) => fderiv ℝ Φ (p.2.1, p.1.1) (p.2.2, 0) :=
    (hΦ.continuous_fderiv_apply (by simp)).comp (((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))
  refine (h.fst.prodMk h.snd.fst).congr fun p => ?_
  rw [hΦ']

/-- The means of selected end points at a point are those of all end points at its image. -/
theorem meanEnd_map {q' : ℕ} (f : Fin (q' + 1) → Fin (q + 1)) (c : Fin (q + 1) → ExtSimplex q → ℝ)
    (s : ExtSimplex q') :
    meanEnd (fun j s => c (f j) (ExtSimplex.map f s)) s = meanEnd c (ExtSimplex.map f s) := by
  have h (i : Fin (q + 1)) : (ExtSimplex.map f s).1 i = ∑ j with f j = i, s.1 j := by
    simp [ExtSimplex.map, ExtSimplex.pushforward]
  simp only [meanEnd, h, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (g := f)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
    rw [(Finset.mem_filter.1 hj).2]

/-- The windows respect the simplicial operators. -/
theorem windowPoint_map {q' : ℕ} (f : Fin (q' + 1) →o Fin (q + 1)) (s : ExtSimplex q') :
    windowPoint (r := r) (fun i => ((I i).spatial f).reindex f) s =
      windowPoint I (ExtSimplex.map f s) := by
  funext y
  refine Prod.ext rfl (funext fun i => ?_)
  exact congrArg₂ (fun a b => AffineMap.lineMap a b (Real.sigmoid (y (Fin.castAdd r i))))
    (meanEnd_map f (I i).a s) (meanEnd_map f (I i).b s)

variable {s : ExtSimplex q} (hs : ∀ j, 0 ≤ s.1 j)

include hs

/-- The window has a positive width over the points of the standard simplex. -/
theorem meanEnd_lt (I : IntSimplex q q) : meanEnd I.a s < meanEnd I.b s := by
  obtain ⟨j, hj⟩ : ∃ j, s.1 j ≠ 0 := by
    by_contra! h
    simpa [h] using s.2
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (I.lt j s).le (hs j))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (I.lt j s) ((hs j).lt_of_ne' hj)⟩

/-- Over the standard simplex the window lies in the box of the family. -/
theorem windowTotal_mem_boxFamily (y : EuclideanSpace ℝ (Fin (d + r))) :
    (windowTotal I s y).2 ∈ boxFamily I := fun i => by
  have h1 : (I i).a 0 s ≤ meanEnd (I i).a s := by
    rw [← one_mul ((I i).a 0 s), ← s.2, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((I i).a_mono 0 j (Fin.zero_le j) s) (hs j)
  have h2 : meanEnd (I i).b s ≤ (I i).b (Fin.last q) s := by
    rw [← one_mul ((I i).b (Fin.last q) s), ← s.2, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((I i).b_mono j _ (Fin.le_last j) s) (hs j)
  have h3 := meanEnd_lt hs (I i)
  exact ⟨h1.trans_lt (left_lt_lineMap_iff_lt (Real.sigmoid_pos _) |>.2 h3),
    (lineMap_lt_right_iff_lt (Real.sigmoid_lt_one _) |>.2 h3).trans_le h2⟩

/-- Over the standard simplex the derivative of the window is bijective. -/
theorem bijective_fderiv_windowPoint (y : EuclideanSpace ℝ (Fin (d + r))) :
    Bijective (fderiv ℝ (windowPoint I s) y) := by
  have hpos (i : Fin d) : 0 < deriv Real.sigmoid (y (Fin.castAdd r i)) *
      (meanEnd (I i).b s - meanEnd (I i).a s) := by
    rw [Real.deriv_sigmoid]
    exact mul_pos (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)))
      (sub_pos.2 (meanEnd_lt hs (I i)))
  refine ⟨(injective_iff_map_eq_zero _).2 fun e he => ?_, fun w => ?_⟩
  · rw [fderiv_windowPoint_apply] at he
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact (mul_eq_zero.1 (congrFun (congrArg Prod.snd he) i)).resolve_left (hpos i).ne'
    · exact congrFun (congrArg Prod.fst he) j
  · refine ⟨WithLp.toLp 2 (Fin.append (fun i => (deriv Real.sigmoid (y (Fin.castAdd r i)) *
      (meanEnd (I i).b s - meanEnd (I i).a s))⁻¹ * w.2 i) w.1), ?_⟩
    rw [fderiv_windowPoint_apply]
    refine Prod.ext (funext fun j => ?_) (funext fun i => ?_)
    · simp
    · simpa using mul_inv_cancel_left₀ (hpos i).ne' (w.2 i)

end Window

section Family

variable (σ : PBordSimplex r n d (fun _ => q) q)

/-- The part of a family of bordisms that is seen through the window over `s`, a subset of
`ℝ^(d+r)`. -/
def window (s : ExtSimplex q) : Set (EuclideanSpace ℝ (Fin (d + r))) :=
  {y | windowTotal σ.I s y ∈ σ.M}

variable {σ} {s : ExtSimplex q} {y : EuclideanSpace ℝ (Fin (d + r))}

/-- The windows are the slices of a submanifold that submerses onto the simplex, and the tangent
vectors of a slice are the vectors that the derivative of the window sends to vertical tangent
vectors of the family. -/
theorem exists_windowFamily (hs : ∀ j, 0 ≤ s.1 j) (hy : y ∈ window σ s) :
    ∃ N : Set (EuclideanSpace ℝ (Fin (d + r)) × (Fin (q + 1) → ℝ)),
      (∀ s : ExtSimplex q, {y | (y, s.1) ∈ N} = window σ s) ∧
      (∀ z ∈ N, z.2 - s.1 ∈ simplexDirection q) ∧
      IsSubmersiveOnAt (n + q) N (LinearMap.snd ℝ _ _) (simplexDirection q) (y, s.1) ∧
      ∀ e, (e, 0) ∈ tangentSpace N (y, s.1) ↔
        fderiv ℝ (windowPoint σ.I s) y e ∈ verticalSpace σ.M (windowTotal σ.I s y) := by
  obtain ⟨Φ, hΦ, hΦ2, hΦI, hΦ'⟩ := exists_contDiff_windowTotal σ.I r
  have h2 (e) : (fderiv ℝ Φ (y, s.1) e).2.2 = e.2 := by
    have h := (hΦ.differentiable (by simp) (y, s.1)).hasFDerivAt.snd.snd
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_snd.congr_of_eventuallyEq
      (Eventually.of_forall hΦ2))) e
  have hsurj : Surjective (fderiv ℝ Φ (y, s.1)) := fun w => by
    obtain ⟨e, he⟩ := (bijective_fderiv_windowPoint σ.I hs y).2
      ((w - fderiv ℝ Φ (y, s.1) (0, w.2.2)).1, (w - fderiv ℝ Φ (y, s.1) (0, w.2.2)).2.1)
    refine ⟨(e, 0) + (0, w.2.2), ?_⟩
    rw [map_add, ← eq_sub_iff_add_eq, hΦ', he]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change 0 = w.2.2 - (fderiv ℝ Φ (y, s.1) (0, w.2.2)).2.2
    rw [h2, sub_self]
  have hx := σ.submersion _ hy
  rw [← hΦI] at hx
  have htop : LinearMap.range (fderiv ℝ Φ (y, s.1)).toLinearMap ⊔
      tangentSpace (Total.toAmbient '' σ.M) (Φ (y, s.1)) = ⊤ := by
    rw [LinearMap.range_eq_top.2 hsurj, top_sup_eq]
  refine ⟨Φ ⁻¹' (Total.toAmbient '' σ.M), fun s => ?_, ?_, ?_, fun e => ?_⟩
  · ext y
    change Φ (y, s.1) ∈ Total.toAmbient '' σ.M ↔ _
    rw [hΦI, Total.toAmbient_injective.mem_set_image]
    rfl
  · rintro z ⟨x, -, hx⟩
    rw [mem_simplexDirection, ← hΦ2 z, ← hx]
    simp [Total.toAmbient, x.2.2.2, s.2]
  · refine TangleGeneral.isSubmersiveOnAt_preimage hΦ (by simp; omega) hx htop (fun v hv => ?_)
      fun w hw => ⟨w, hw, fun τ hτ => ?_⟩
    · exact (congrArg (· ∈ simplexDirection q) (h2 v)).mp hv
    · obtain ⟨v, rfl⟩ := hsurj τ
      exact ⟨v, rfl, (h2 v).symm.trans hτ⟩
  · obtain ⟨c, F, -, hF, -⟩ := hx.2
    rw [tangentSpace_preimage_of_transverse hΦ hx.1 hF htop]
    change fderiv ℝ Φ (y, s.1) (e, 0) ∈ tangentSpace (Total.toAmbient '' σ.M) (Φ (y, s.1)) ↔ _
    rw [hΦ', hΦI]
    rfl

/-- The tangent vectors of a window are the preimages of the vertical tangent vectors of the
family. -/
theorem tangentSpace_window (hs : ∀ j, 0 ≤ s.1 j) (hy : y ∈ window σ s) :
    tangentSpace (window σ s) y = (verticalSpace σ.M (windowTotal σ.I s y)).comap
        (fderiv ℝ (windowPoint σ.I s) y).toLinearMap := by
  obtain ⟨N, hN, hN', h, hT⟩ := exists_windowFamily hs hy
  rw [← hN, (exists_isLocalEquation_slice h hN').1]
  exact Submodule.ext hT

/-- The windows are submanifolds. -/
theorem isSubmanifold_window (hs : ∀ j, 0 ≤ s.1 j) : IsSubmanifold n (window σ s) := fun y hy => by
  obtain ⟨N, hN, hN', h, -⟩ := exists_windowFamily hs hy
  obtain ⟨-, c, F, hF, hc⟩ := exists_isLocalEquation_slice h hN'
  rw [hN] at hF hc
  refine ⟨c, F, ?_, hF⟩
  have hn := ((LinearEquiv.ofBijective (fderiv ℝ (windowPoint σ.I s) y).toLinearMap
    (bijective_fderiv_windowPoint σ.I hs y)).ofSubmodule'
      (verticalSpace σ.M (windowTotal σ.I s y))).finrank_eq
  rw [σ.finrank_verticalSpace hy] at hn
  rw [← hc, tangentSpace_window hs hy]
  exact congrArg (c + ·) hn.symm

/-- Near each of their points the windows are a continuous family of graphs. -/
theorem isGraphFamilyAt_window {s₀ : stdSimplex ℝ (Fin (q + 1))}
    (hy : y ∈ window σ (.ofStdSimplex s₀)) : IsGraphFamilyAt
      (fun s : stdSimplex ℝ (Fin (q + 1)) => window σ (.ofStdSimplex s)) s₀ y := by
  obtain ⟨N, hN, hN', h, -⟩ := exists_windowFamily s₀.2.1 hy
  have h' := isGraphFamilyAt_slice (b := fun s : stdSimplex ℝ (Fin (q + 1)) => s.1)
    continuous_subtype_val.continuousAt h hN' fun s => by
      rw [mem_simplexDirection]
      simp [s.2.2, s₀.2.2]
  exact (funext fun s => hN (.ofStdSimplex s)) ▸ h'

/-- A point that is not seen through a window is not seen, with the points near it, through the
nearby windows. -/
theorem eventually_notMem_window {s₀ : stdSimplex ℝ (Fin (q + 1))}
    (hy : y ∉ window σ (.ofStdSimplex s₀)) :
    ∀ᶠ p : stdSimplex ℝ (Fin (q + 1)) × EuclideanSpace ℝ (Fin (d + r)) in 𝓝 (s₀, y),
      p.2 ∉ window σ (.ofStdSimplex p.1) := by
  have hc : Continuous fun p : stdSimplex ℝ (Fin (q + 1)) × EuclideanSpace ℝ (Fin (d + r)) =>
      windowTotal σ.I (.ofStdSimplex p.1) p.2 := (continuous_windowTotal σ.I).comp
    ((ExtSimplex.continuous_ofStdSimplex.comp continuous_fst).prodMk continuous_snd)
  have h : windowTotal σ.I (.ofStdSimplex s₀) y ∉ closure σ.M := fun h =>
    hy (σ.isClosed _ h (windowTotal_mem_boxFamily σ.I s₀.2.1 y))
  have h' : (closure σ.M)ᶜ ∈ 𝓝 (windowTotal σ.I (.ofStdSimplex s₀) y) :=
    isClosed_closure.isOpen_compl.mem_nhds h
  filter_upwards [hc.tendsto (s₀, y) h'] with p hp hpM using hp (subset_closure hpM)

end Family

end Published5
