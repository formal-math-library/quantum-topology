import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ModelFunctions
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PlaneWindow
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionMove
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.ValueLemmas

/-!
# Crossings of two graphs in coordinates onto the plane

In coordinates whose target is the plane the graphs of a function and of its negative cross where
the function vanishes. Near a zero at which it is affine of slope `±1` there is a window whose two
smoothings are given by the width of a smoothing, and graphs move by isotopies inside rectangles.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The graphs of a function and of its negative. -/
def crossedGraphs (m : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 1| = |m (z 0)|}

/-- The crossed graphs, smoothed to two graphs one over the other. -/
def parallelGraphs (m : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 1| = bendWidth (m (z 0))}

/-- The crossed graphs, smoothed to turning back strands. -/
def turnedGraphs (m : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |m (z 0)| = bendWidth (z 1)}

/-- The affine window at the point `e` of the axis, with the crossing on the diagonals. -/
def diagonalWindow (e σ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (e + σ * (p 0 + p 1) / 8) ((p 0 - p 1) / 8)

lemma parallel_iff_crossed {a b : ℝ} (h : 1 / 8 ≤ |a|) : |b| = bendWidth a ↔ |b| = |a| := by
  rw [bendWidth_of_le_abs (by linarith)]

lemma turned_iff_crossed {a b : ℝ} (h : 1 / 4 ≤ |a|) : |a| = bendWidth b ↔ |b| = |a| := by
  constructor <;> intro e
  · rw [e, bendWidth_of_le_abs]
    by_contra hb
    linarith [bendWidth_le b, not_le.1 hb]
  · rw [bendWidth_of_le_abs (by linarith), e]

lemma crossingShape_swap : swapPlane '' (crossingShape ∩ modelSquare) =
    crossingShape ∩ modelSquare ∧
    swapPlane '' (smoothingShapeA ∩ modelSquare) = smoothingShapeA ∩ modelSquare ∧
    swapPlane '' (smoothingShapeB ∩ modelSquare) = smoothingShapeB ∩ modelSquare ∧
    swapPlane '' modelSquare = modelSquare := by
  have key : ∀ T : Set (EuclideanSpace ℝ (Fin 2)), (∀ z, swapPlane z ∈ T ↔ z ∈ T) →
      swapPlane '' T = T := fun T hT => by
    ext z
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ (hT y).2 hy, fun hz => ⟨swapPlane z, (hT z).2 hz, by simp⟩⟩
  have hsq : ∀ z, swapPlane z ∈ modelSquare ↔ z ∈ modelSquare := fun z => by
    simp [modelSquare, swapPlane, Fin.forall_fin_two, and_comm]
  refine ⟨key _ fun z => ?_, key _ fun z => ?_, key _ fun z => ?_, key _ hsq⟩ <;>
    refine and_congr ?_ (hsq z)
  · simp [crossingShape, swapPlane, or_comm]
  · simp [smoothingShapeA, swapPlane, mul_comm, add_comm]
  · simp only [smoothingShapeB, swapPlane, mem_ofPred_eq, planePoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_comm, show z 1 - z 0 = -(z 0 - z 1) by ring, neg_sq]

section Window

variable {m : ℝ → ℝ} {e σ : ℝ} (hσ : σ * σ = 1) (hm : ∀ t, |t| < 1 / 4 → m (e + σ * t) = t)

include hσ

lemma diagonalWindow_eq_iff {p z : EuclideanSpace ℝ (Fin 2)} :
    diagonalWindow e σ p = z ↔
      p 0 + p 1 = 8 * σ * (z 0 - e) ∧ p 0 - p 1 = 8 * z 1 := by
  constructor
  · rintro rfl
    simp only [diagonalWindow, planePoint_apply_zero, planePoint_apply_one]
    constructor
    · linear_combination -(p 0 + p 1) * hσ
    · ring
  · rintro ⟨h1, h2⟩
    ext k; fin_cases k
    · show e + σ * (p 0 + p 1) / 8 = z 0
      rw [h1]; linear_combination (z 0 - e) * hσ
    · show (p 0 - p 1) / 8 = z 1
      rw [h2]; ring

/-- The window is a bijection of the plane. -/
lemma bijective_diagonalWindow : Function.Bijective (diagonalWindow e σ) := by
  constructor
  · intro p q h
    obtain ⟨h1, h2⟩ := (diagonalWindow_eq_iff hσ).1 h
    obtain ⟨h3, h4⟩ := (diagonalWindow_eq_iff hσ (p := q)).1 rfl
    ext k; fin_cases k
    · show p 0 = q 0; linarith
    · show p 1 = q 1; linarith
  · intro z
    refine ⟨planePoint (4 * σ * (z 0 - e) + 4 * z 1) (4 * σ * (z 0 - e) - 4 * z 1),
      (diagonalWindow_eq_iff hσ).2 ⟨?_, ?_⟩⟩ <;> simp <;> ring

include hm

/-- A smoothing of the crossing of two graphs, in its window, is the smoothing of the graphs. -/
lemma sdiff_window_union {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : ∀ z, |z 0 - e| < 1 / 4 → (z ∈ X ↔ z ∈ crossedGraphs m)) :
    X \ diagonalWindow e σ '' modelSquare ∪
        diagonalWindow e σ '' (smoothingShapeA ∩ modelSquare) =
      {z | |z 0 - e| < 1 / 4 ∧ z ∈ parallelGraphs m ∨ ¬|z 0 - e| < 1 / 4 ∧ z ∈ X} ∧
    X \ diagonalWindow e σ '' modelSquare ∪
        diagonalWindow e σ '' (smoothingShapeB ∩ modelSquare) =
      {z | |z 0 - e| < 1 / 4 ∧ z ∈ turnedGraphs m ∨ ¬|z 0 - e| < 1 / 4 ∧ z ∈ X} ∧
    X ∩ diagonalWindow e σ '' modelSquare =
      diagonalWindow e σ '' (crossingShape ∩ modelSquare) := by
  set Ψ := diagonalWindow e σ
  have hb := bijective_diagonalWindow (e := e) hσ
  -- everything is read at a point of the window
  have hcoord : ∀ p, Ψ p 0 - e = σ * ((p 0 + p 1) / 8) ∧ Ψ p 1 = (p 0 - p 1) / 8 := fun p => by
    simp [Ψ, diagonalWindow, mul_div_assoc]
  have hnear : ∀ p, |Ψ p 0 - e| < 1 / 4 ↔ |p 0 + p 1| < 2 := fun p => by
    have h1 : |σ| = 1 := by
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
    rw [(hcoord p).1, abs_mul, h1, one_mul, abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num),
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 8)]
    norm_num
  have hmX : ∀ p, |p 0 + p 1| < 2 → m (Ψ p 0) = (p 0 + p 1) / 8 := fun p hp => by
    rw [show Ψ p 0 = e + σ * ((p 0 + p 1) / 8) by linarith [(hcoord p).1]]
    exact hm _ (by rw [abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num)]; linarith)
  have hbw : ∀ x : ℝ, bendWidth (x / 8) = Skein.smoothingWidth x / 8 := fun x => by
    rw [bendWidth, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]
  have hsw : ∀ x y : ℝ, |y / 8| = Skein.smoothingWidth x / 8 ↔
      y ^ 2 = x ^ 2 + 4 * Skein.bend (x ^ 2) := fun x y => by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 8 by norm_num), div_left_inj' (by norm_num),
      ← abs_of_pos (Skein.smoothingWidth_pos x), ← sq_eq_sq_iff_abs_eq_abs,
      Skein.sq_smoothingWidth]
  have hA : ∀ p, |p 0 + p 1| < 2 → (Ψ p ∈ parallelGraphs m ↔ p ∈ smoothingShapeA) := fun p hp => by
    rw [parallelGraphs, mem_ofPred_eq, hmX p hp, (hcoord p).2, hbw, hsw, smoothingShapeA,
      mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hB : ∀ p, |p 0 + p 1| < 2 → (Ψ p ∈ turnedGraphs m ↔ p ∈ smoothingShapeB) := fun p hp => by
    rw [turnedGraphs, mem_ofPred_eq, hmX p hp, (hcoord p).2, hbw, hsw, smoothingShapeB,
      mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hC : ∀ p, |p 0 + p 1| < 2 → (Ψ p ∈ crossedGraphs m ↔ p ∈ crossingShape) := fun p hp => by
    rw [crossedGraphs, mem_ofPred_eq, hmX p hp, (hcoord p).2, ← sq_eq_sq_iff_abs_eq_abs,
      crossingShape, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  -- outside the square the smoothings are the crossing
  have hout : ∀ p, |p 0 + p 1| < 2 → p ∉ modelSquare →
      (p ∈ smoothingShapeA ↔ p ∈ crossingShape) ∧ (p ∈ smoothingShapeB ↔ p ∈ crossingShape) := by
    intro p hp hsq
    have hbig : 1 ≤ |p 0| ∨ 1 ≤ |p 1| := by
      simpa [modelSquare, Fin.forall_fin_two, or_iff_not_imp_left] using hsq
    simp only [smoothingShapeA, smoothingShapeB, crossingShape, mem_ofPred_eq]
    constructor
    · rcases lt_or_ge ((p 0 + p 1) ^ 2) (1 / 4) with h | h
      · refine iff_of_false (fun e => ?_) (fun e => ?_)
        · have := Skein.bend_le ((p 0 + p 1) ^ 2)
          have := Skein.bend_nonneg ((p 0 + p 1) ^ 2)
          rcases hbig with h1 | h1
          · nlinarith [sq_abs (p 0), sq_abs (p 1)]
          · nlinarith [sq_abs (p 0), sq_abs (p 1)]
        · rcases mul_eq_zero.1 e with h0 | h0 <;> rw [h0] at h hbig <;>
            norm_num at hbig <;> nlinarith [sq_abs (p 0), sq_abs (p 1)]
      · rw [Skein.bend_eq_zero h, neg_zero]
    · rcases lt_or_ge ((p 0 - p 1) ^ 2) (1 / 4) with h | h
      · refine iff_of_false (fun e => ?_) (fun e => ?_)
        · have := Skein.bend_le ((p 0 - p 1) ^ 2)
          rcases hbig with h1 | h1
          · nlinarith [sq_abs (p 0), sq_abs (p 1)]
          · nlinarith [sq_abs (p 0), sq_abs (p 1)]
        · rcases mul_eq_zero.1 e with h0 | h0 <;> rw [h0] at h hbig <;>
            norm_num at hbig <;> nlinarith [sq_abs (p 0), sq_abs (p 1)]
      · rw [Skein.bend_eq_zero h]
  have hsmall : ∀ p ∈ modelSquare, |p 0 + p 1| < 2 := fun p hp =>
    (abs_add_le _ _).trans_lt (by linarith [hp 0, hp 1])
  have hmem : ∀ (p) (T : Set (EuclideanSpace ℝ (Fin 2))), Ψ p ∈ Ψ '' T ↔ p ∈ T := fun p T =>
    hb.1.mem_set_image
  have key : ∀ (sh : Set (EuclideanSpace ℝ (Fin 2))) (G : Set (EuclideanSpace ℝ (Fin 2))),
      (∀ p, |p 0 + p 1| < 2 → (Ψ p ∈ G ↔ p ∈ sh)) →
      (∀ p, |p 0 + p 1| < 2 → p ∉ modelSquare → (p ∈ sh ↔ p ∈ crossingShape)) →
      X \ Ψ '' modelSquare ∪ Ψ '' (sh ∩ modelSquare) =
        {z | |z 0 - e| < 1 / 4 ∧ z ∈ G ∨ ¬|z 0 - e| < 1 / 4 ∧ z ∈ X} := by
    intro sh G hG hsh
    ext z
    obtain ⟨p, rfl : Ψ p = z⟩ := hb.2 z
    rw [mem_union, Set.mem_sdiff, hmem, hmem, mem_ofPred_eq, mem_inter_iff, hnear]
    by_cases hp : |p 0 + p 1| < 2
    · rw [hX (Ψ p) ((hnear p).2 hp), hC p hp, hG p hp]
      by_cases hq : p ∈ modelSquare
      · simp [hp, hq]
      · simp [hp, hq, hsh p hp hq]
    · have hq : p ∉ modelSquare := fun h => hp (hsmall p h)
      simp [hp, hq]
  refine ⟨key _ _ hA fun p hp hq => (hout p hp hq).1, key _ _ hB fun p hp hq => (hout p hp hq).2,
    ?_⟩
  ext z
  obtain ⟨p, rfl : Ψ p = z⟩ := hb.2 z
  rw [mem_inter_iff, hmem, hmem, mem_inter_iff]
  by_cases hq : p ∈ modelSquare
  · have hp := hsmall p hq
    simp [hq, hX (Ψ p) ((hnear p).2 hp), hC p hp]
  · simp [hq]

end Window

namespace PlaneCoords

variable {κ : PlaneCoords S} (ht : κ.target = univ)

include ht

/-- Coordinates onto the plane are injective on all of it in the other direction. -/
lemma injective_invFun : Function.Injective κ.invFun := fun z w h =>
  κ.symm.injOn (by simp [ht]) (by simp [ht]) h

lemma invFun_mem_source (z : EuclideanSpace ℝ (Fin 2)) : κ.invFun z ∈ κ.source :=
  κ.map_target (by simp [ht])

lemma contMDiff_invFun : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ κ.invFun :=
  contMDiffOn_univ.1 (ht ▸ κ.contMDiffOn_invFun)

/-- The diagonal window at a point of the first axis, as a planar window of the surface. -/
theorem exists_diagonal_window (hfree : κ.source ⊆ S.freePoints) {e σ : ℝ} (hσ : σ * σ = 1) :
    ∃ φ, IsPlanarWindow S φ ∧
      (∀ T, swapPlane '' T = T → φ '' T = κ.invFun '' (diagonalWindow e σ '' T)) ∧
      φ 0 = κ.invFun (planePoint e 0) := by
  set Ψ := diagonalWindow e σ
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_euclidean.2 fun k => by
    have hp : ∀ k : Fin 2, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z k := fun k =>
      contDiff_euclidean.1 contDiff_id k
    fin_cases k
    · simpa [Ψ, diagonalWindow] using contDiff_const.add
        ((contDiff_const.mul ((hp 0).add (hp 1))).div_const 8)
    · simpa [Ψ, diagonalWindow] using ((hp 0).sub (hp 1)).div_const 8
  have hb := bijective_diagonalWindow (e := e) hσ
  set ψ := κ.invFun ∘ Ψ
  have hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ := (contMDiff_invFun ht).comp hΨ.contMDiff
  have himm : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) ψ z) := fun z => by
    have hd := ((κ.hasMFDerivAt (invFun_mem_source ht (Ψ z))).comp z
      ((hψ z).mdifferentiableAt (by simp)).hasMFDerivAt)
    have he : (κ ∘ ψ) = Ψ := funext fun p => κ.right_inv (by simp [ht])
    rw [he] at hd
    have hd' : HasFDerivAt Ψ (_ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) z :=
      hasMFDerivAt_iff_hasFDerivAt.1 hd
    have hinj : Function.Injective (fderiv ℝ Ψ z) := by
      intro v w hvw
      have hlin : ∀ v, fderiv ℝ Ψ z v = Ψ v - Ψ 0 := fun v => by
        have h1 : HasDerivAt (fun t : ℝ => Ψ (z + t • v)) (Ψ v - Ψ 0) 0 := by
          have e1 : (fun t : ℝ => Ψ (z + t • v)) = fun t => Ψ z + t • (Ψ v - Ψ 0) := by
            funext t; ext k; fin_cases k <;> simp [Ψ, diagonalWindow, planePoint] <;> ring
          rw [e1]
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Ψ v - Ψ 0)).const_add (Ψ z)
        have h2 := ((hΨ.differentiable (by simp) (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z))
        simpa using h2.unique h1
      rw [hlin, hlin, sub_left_inj] at hvw
      exact hb.1 hvw
    intro v w hvw
    refine hinj ?_
    rw [hd'.fderiv]
    exact congrArg (κ.differential (ψ z)) hvw
  have hz : ψ 0 = κ.invFun (planePoint e 0) :=
    congrArg κ.invFun (by ext k; fin_cases k <;> simp [Ψ, diagonalWindow, planePoint])
  rcases isPlanarWindow_or_swap hψ ((injective_invFun ht).comp hb.1) himm
      (fun z => hfree (invFun_mem_source ht _)) with h | h
  · exact ⟨ψ, h, fun T _ => image_comp _ _ _, hz⟩
  · refine ⟨ψ ∘ swapPlane, h, fun T hT => by rw [image_comp, hT, image_comp], ?_⟩
    rw [Function.comp_apply, show swapPlane 0 = 0 by ext k; fin_cases k <;> simp [swapPlane], hz]

/-- Diagrams that are, in the coordinates, the two smoothings of the crossed graphs and agree
outside are a resolution. -/
theorem exists_isResolution (hfree : κ.source ⊆ S.freePoints)
    {D DA DB : CurveDiagram S} {m : ℝ → ℝ} {e σ : ℝ} (hσ : σ * σ = 1)
    (hm : ∀ t, |t| < 1 / 4 → m (e + σ * t) = t) {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : ∀ z, |z 0 - e| < 1 / 4 → (z ∈ X ↔ z ∈ crossedGraphs m))
    (hD : D.image ∩ κ.source = κ.invFun '' X)
    (hA : DA.image ∩ κ.source = κ.invFun '' {z | |z 0 - e| < 1 / 4 ∧ z ∈ parallelGraphs m ∨
      ¬|z 0 - e| < 1 / 4 ∧ z ∈ X})
    (hA' : DA.image \ κ.source = D.image \ κ.source)
    (hB : DB.image ∩ κ.source = κ.invFun '' {z | |z 0 - e| < 1 / 4 ∧ z ∈ turnedGraphs m ∨
      ¬|z 0 - e| < 1 / 4 ∧ z ∈ X})
    (hB' : DB.image \ κ.source = D.image \ κ.source) :
    ∃ φ, CurveDiagram.IsResolution φ D DA DB := by
  obtain ⟨φ, hφ, himg, -⟩ := exists_diagonal_window ht hfree (e := e) hσ
  obtain ⟨kA, kB, kC⟩ := sdiff_window_union hσ hm hX
  obtain ⟨s1, s2, s3, s4⟩ := crossingShape_swap
  have hsrc : φ '' modelSquare ⊆ κ.source := by
    rw [himg _ s4]; rintro _ ⟨z, -, rfl⟩; exact invFun_mem_source ht z
  have hinj := injective_invFun ht
  set Ψ := diagonalWindow e σ
  have inside : ∀ {Y : CurveDiagram S} {W sh : Set (EuclideanSpace ℝ (Fin 2))},
      swapPlane '' (sh ∩ modelSquare) = sh ∩ modelSquare →
      Y.image ∩ κ.source = κ.invFun '' W → W ∩ Ψ '' modelSquare = Ψ '' (sh ∩ modelSquare) →
      Y.image ∩ φ '' modelSquare = φ '' (sh ∩ modelSquare) := by
    intro Y W sh hs hY hW
    rw [← inter_eq_self_of_subset_right hsrc, ← inter_assoc, hY, himg _ s4, himg _ hs,
      ← image_inter hinj, hW]
  have outside : ∀ {Y : CurveDiagram S} {W : Set (EuclideanSpace ℝ (Fin 2))},
      Y.image ∩ κ.source = κ.invFun '' W → W \ Ψ '' modelSquare = X \ Ψ '' modelSquare →
      Y.image \ κ.source = D.image \ κ.source →
      Y.image \ φ '' modelSquare = D.image \ φ '' modelSquare := by
    intro Y W hY hW hY'
    have h : ∀ U : Set S.carrier,
        U \ φ '' modelSquare = U \ κ.source ∪ (U ∩ κ.source) \ φ '' modelSquare := fun U => by
      ext x
      have := @hsrc x
      simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
      tauto
    rw [h Y.image, h D.image, hY', hY, hD, himg _ s4, ← image_sdiff hinj, ← image_sdiff hinj, hW]
  have hsub : ∀ sh : Set (EuclideanSpace ℝ (Fin 2)),
      Ψ '' (sh ∩ modelSquare) ⊆ Ψ '' modelSquare := fun _ => image_mono inter_subset_right
  refine ⟨φ, hφ, inside s1 hD kC, inside s2 hA ?_, inside s3 hB ?_, outside hA ?_ hA',
    outside hB ?_ hB'⟩
  all_goals first | rw [← kA] | rw [← kB]
  · rw [union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_self_of_subset_left (hsub _)]
  · rw [union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_self_of_subset_left (hsub _)]
  · rw [union_sdiff_distrib, sdiff_eq_empty.2 (hsub _), union_empty, Set.sdiff_sdiff, union_self]
  · rw [union_sdiff_distrib, sdiff_eq_empty.2 (hsub _), union_empty, Set.sdiff_sdiff, union_self]

/-- Resolving the crossing of two graphs at a zero with slope `±1` gives the smoothed graphs. -/
theorem exists_smoothings (hS : CrossingCalculus S) (hfree : κ.source ⊆ S.freePoints)
    {D : CurveDiagram S} {m : ℝ → ℝ} {e σ : ℝ} (hσ : σ * σ = 1)
    (hm : ∀ t, |t| < 1 / 4 → m (e + σ * t) = t) {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hX : ∀ z, |z 0 - e| < 1 / 4 → (z ∈ X ↔ z ∈ crossedGraphs m))
    (hD : D.image ∩ κ.source = κ.invFun '' X)
    (hc : κ.invFun (planePoint e 0) ∈ D.crossingPoints) :
    ∃ DA DB : CurveDiagram S, D.value = DA.value + DB.value ∧
      DA.image ∩ κ.source =
        κ.invFun '' {z | |z 0 - e| < 1 / 4 ∧ z ∈ parallelGraphs m ∨
          ¬|z 0 - e| < 1 / 4 ∧ z ∈ X} ∧
      DB.image ∩ κ.source =
        κ.invFun '' {z | |z 0 - e| < 1 / 4 ∧ z ∈ turnedGraphs m ∨
          ¬|z 0 - e| < 1 / 4 ∧ z ∈ X} ∧
      DA.image \ κ.source = D.image \ κ.source ∧ DB.image \ κ.source = D.image \ κ.source ∧
      DA.crossingPoints = D.crossingPoints \ {κ.invFun (planePoint e 0)} ∧
      DB.crossingPoints = D.crossingPoints \ {κ.invFun (planePoint e 0)} := by
  obtain ⟨hA, hB, hC⟩ := sdiff_window_union hσ hm hX
  set Ψ := diagonalWindow e σ
  obtain ⟨φ, hφ, himg, h0⟩ := exists_diagonal_window ht hfree (e := e) hσ
  obtain ⟨s1, s2, s3, s4⟩ := crossingShape_swap
  have hsrc : φ '' modelSquare ⊆ κ.source := by
    rw [himg _ s4]; rintro _ ⟨z, -, rfl⟩; exact invFun_mem_source ht z
  have hwin : D.IsCrossingWindow φ := by
    refine ⟨hφ, ?_⟩
    rw [← inter_eq_self_of_subset_right hsrc, ← inter_assoc, hD, himg _ s4, himg _ s1,
      ← image_inter (injective_invFun ht), hC]
  obtain ⟨DA, DB, h⟩ := hS.exists_resolution hwin
  rw [← h0] at hc ⊢
  obtain ⟨cA, cB⟩ := hS.crossingPoints_resolution h hc
  have hin : ∀ {Y : CurveDiagram S} {sh : Set (EuclideanSpace ℝ (Fin 2))},
      swapPlane '' (sh ∩ modelSquare) = sh ∩ modelSquare →
      Y.image = D.image \ φ '' modelSquare ∪ φ '' (sh ∩ modelSquare) →
      Y.image ∩ κ.source = κ.invFun '' (X \ Ψ '' modelSquare ∪ Ψ '' (sh ∩ modelSquare)) ∧
        Y.image \ κ.source = D.image \ κ.source := by
    intro Y sh hs hY
    have hsub : φ '' (sh ∩ modelSquare) ⊆ κ.source :=
      (image_mono inter_subset_right).trans hsrc
    constructor
    · rw [hY, union_inter_distrib_right, inter_eq_self_of_subset_left hsub, sdiff_inter_right_comm,
        hD, himg _ s4, himg _ hs, ← image_sdiff (injective_invFun ht), ← image_union]
    · rw [hY, union_sdiff_distrib, sdiff_eq_empty.2 hsub, union_empty, Set.sdiff_sdiff,
        union_eq_right.2 hsrc]
  obtain ⟨iA, oA⟩ := hin s2 h.image_left
  obtain ⟨iB, oB⟩ := hin s3 h.image_right
  exact ⟨DA, DB, hS.value_eq_add h hc, iA.trans (by rw [hA]), iB.trans (by rw [hB]), oA, oB, cA, cB⟩

/-- A graph that is alone in a rectangle moves to one with the same germs at its sides. -/
theorem exists_isIsotopic_graph (hfree : κ.source ⊆ S.freePoints) {a b : ℝ} (hab : a < b)
    {lo hi F F' : ℝ → ℝ} (hlo : ContDiff ℝ ∞ lo) (hhi : ContDiff ℝ ∞ hi) (hF : ContDiff ℝ ∞ F)
    (hF' : ContDiff ℝ ∞ F') (hmem : ∀ u ∈ Icc a b, F u ∈ Ioo (lo u) (hi u))
    (hmem' : ∀ u ∈ Icc a b, F' u ∈ Ioo (lo u) (hi u)) (ha : F =ᶠ[𝓝 a] F') (hb : F =ᶠ[𝓝 b] F')
    {D : CurveDiagram S} {X : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : D.image ∩ κ.source = κ.invFun '' X)
    (hX : ∀ z ∈ bandRegion a b lo hi, z ∈ X ↔ z 1 = F (z 0)) :
    ∃ D' : CurveDiagram S, D.IsIsotopic D' ∧
      D'.image ∩ κ.source = κ.invFun ''
        {z | z ∈ bandRegion a b lo hi ∧ z 1 = F' (z 0) ∨ z ∉ bandRegion a b lo hi ∧ z ∈ X} ∧
      D'.image \ κ.source = D.image \ κ.source := by
  have hlt : ∀ u ∈ Icc a b, lo u < hi u := fun u hu => (hmem u hu).1.trans (hmem u hu).2
  let R : GraphRegion S :=
    { coords := κ, a := a, b := b, lo := lo, hi := hi, lt := hab
      contDiffOn_lo := hlo.contDiffOn
      contDiffOn_hi := hhi.contDiffOn
      lo_lt_hi := fun u hu => hlt u (Ioc_subset_Icc_self hu)
      mem_target := fun u _ v _ => by simp [ht]
      interior := fun u _ v _ _ => hfree (invFun_mem_source ht _)
      left_end := .inl (hlt a (left_mem_Icc.2 hab.le)) }
  have hsec : ∀ {G : ℝ → ℝ}, ContDiff ℝ ∞ G → (∀ u ∈ Icc a b, G u ∈ Ioo (lo u) (hi u)) →
      R.IsSection G := fun hG hm => ⟨hG.contDiffOn, fun u hu => hm u (Ioc_subset_Icc_self hu),
    fun _ => hm a (left_mem_Icc.2 hab.le),
    fun h => absurd h (hlt a (left_mem_Icc.2 hab.le)).ne⟩
  have hgraph : ∀ {G : ℝ → ℝ}, (∀ u ∈ Icc a b, G u ∈ Ioo (lo u) (hi u)) →
      R.graph G = κ.invFun '' {z | z ∈ bandRegion a b lo hi ∧ z 1 = G (z 0)} := fun hm => by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨⟨by simpa using hu, by simpa using hm u (Ioo_subset_Icc_self hu)⟩, by simp⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz1⟩, rfl⟩
      exact ⟨z 0, hz.1, congrArg κ.invFun (by
        show planePoint (z 0) _ = z
        rw [← hz1, GraphRegion.planePoint_eta])⟩
  have hsub : R.carrier ⊆ κ.source := by
    rintro _ ⟨z, -, rfl⟩; exact invFun_mem_source ht z
  have hcar : D.image ∩ R.carrier = R.graph F := by
    rw [hgraph hmem, ← inter_eq_self_of_subset_right hsub, ← inter_assoc, hD, GraphRegion.carrier,
      ← image_inter (injective_invFun ht)]
    congr 1
    ext z
    exact ⟨fun h => ⟨h.2, (hX z h.2).1 h.1⟩, fun h => ⟨(hX z h.1).2 h.2, h.1⟩⟩
  obtain ⟨D', hiso, hin, hout⟩ := GraphRegion.exists_isIsotopic_section (hsec hF hmem)
    (hsec hF' hmem') (hb.filter_mono nhdsWithin_le_nhds)
    (fun _ => ha.filter_mono nhdsWithin_le_nhds) hcar
  refine ⟨D', hiso, ?_, ?_⟩
  · rw [← inter_union_sdiff D'.image R.carrier, hin, hout, union_inter_distrib_right,
      inter_eq_self_of_subset_left (show R.graph F' ⊆ κ.source by
        rintro _ ⟨u, -, rfl⟩; exact invFun_mem_source ht _),
      sdiff_inter_right_comm, hD, GraphRegion.carrier,
      ← image_sdiff (injective_invFun ht), hgraph hmem', ← image_union]
    congr 1
    ext z
    exact or_congr Iff.rfl ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  · rw [← union_eq_right.2 hsub, ← Set.sdiff_sdiff, ← Set.sdiff_sdiff, hout]

omit ht in
/-- Coordinates onto the plane composed with a smooth involution of it. -/
def involute (κ : PlaneCoords S) (ht : κ.target = univ)
    (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hT : ContDiff ℝ ∞ T)
    (hTT : Function.Involutive T) : PlaneCoords S where
  toFun := T ∘ κ
  invFun := κ.invFun ∘ T
  source := κ.source
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := invFun_mem_source ht (T z)
  left_inv' x hx := by
    show κ.invFun (T (T (κ x))) = x
    rw [hTT]; exact κ.left_inv hx
  right_inv' z _ := by
    show T (κ (κ.invFun (T z))) = z
    rw [show κ (κ.invFun (T z)) = T z from κ.right_inv (by simp [ht]), hTT]
  open_source := κ.open_source
  contMDiffOn_toFun := hT.contMDiff.comp_contMDiffOn κ.contMDiffOn_toFun
  contMDiffOn_invFun := ((contMDiff_invFun ht).comp hT.contMDiff).contMDiffOn

/-- Points of a set read in the composed coordinates. -/
lemma image_involute {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : ContDiff ℝ ∞ T) (hTT : Function.Involutive T) (X : Set (EuclideanSpace ℝ (Fin 2))) :
    κ.invFun '' X = (κ.involute ht T hT hTT).invFun '' (T ⁻¹' X) := by
  show κ.invFun '' X = (κ.invFun ∘ T) '' (T ⁻¹' X)
  rw [image_comp, image_preimage_eq _ hTT.surjective]

end PlaneCoords

end Canon.MarkedSurface

end
