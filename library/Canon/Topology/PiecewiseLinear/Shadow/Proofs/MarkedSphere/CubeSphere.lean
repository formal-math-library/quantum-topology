/-
Discs in piecewise-linear two-spheres.
-/
import Canon.Bridge.Proofs.PL.Orientable
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellDouble
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CubeMoves
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.InteriorChart
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.TetrahedronSide
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.Isotopy
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Discs in piecewise-linear two-spheres

A piecewise-linear two-sphere has a disc about each point, inside any given neighbourhood, and the
open disc is open in the sphere.  The complement of a smaller concentric disc is a cell: the disc is
shrunk into one affine piece, carried to the middle of a face of the cube, and there the rest of
the face with the other faces is a cell.

## Main results

* `Canon.MarkedSphere.exists_disc`: the disc about a point.
* `Canon.MarkedSphere.image_mem_nhdsWithin`: its interior is open.
* `Canon.MarkedSphere.isPLCell_compl`: the complementary cell.
-/

noncomputable section

open Set Topology Metric Filter Geometry

namespace Canon.MarkedSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The space of a finite complex is a finite union of compact convex sets. -/
theorem isConvexUnion_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    IsConvexUnion K.space := by
  have := hK.fintype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin K.faces
  refine ⟨m, fun i ↦ convexHull ℝ ((e.symm i : Finset E) : Set E), fun _ ↦ convex_convexHull ℝ _,
    fun i ↦ (Finset.finite_toSet _).isCompact_convexHull ℝ, ?_⟩
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦
    K.convexHull_subset_space (e.symm i).2)
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact mem_iUnion.2 ⟨e ⟨s, hs⟩, by simpa using hxs⟩

variable [FiniteDimensional ℝ E] {S D : Set E} {φ : (Fin 3 → ℝ) → E}
  (hφ : IsPiecewiseAffineBijOn φ (plSphere 2) S)

include hφ

/-- A two-sphere is a finite union of compact convex sets. -/
theorem isConvexUnion_sphere : IsConvexUnion S := by
  obtain ⟨K, hK, hKs⟩ := Ends.exists_complex_plSphere 2
  obtain ⟨K₁, -, hK₁, hK₁s, -, -⟩ := exists_inverse_of_injOn hK
    (hKs.symm ▸ hφ.isPiecewiseAffineOn) (hKs.symm ▸ hφ.bijOn.injOn)
  have hS : φ '' K.space = S := by rw [hKs]; exact hφ.bijOn.image_eq
  exact hS ▸ hK₁s ▸ isConvexUnion_space hK₁

omit [FiniteDimensional ℝ E] in
/-- A two-sphere is preconnected. -/
theorem isPreconnected_sphere_image : IsPreconnected S := by
  rw [← hφ.bijOn.image_eq]
  refine IsPreconnected.image ?_ _ hφ.isPiecewiseAffineOn.1
  rw [plSphere_eq_sphere]
  exact isPreconnected_sphere (by simp) _ _

/-- The image of an open set of the plane is open in the sphere. -/
theorem image_mem_nhdsWithin {j : (Fin 2 → ℝ) → E} {O : Set (Fin 2 → ℝ)} (hO : IsOpen O)
    (hc : ContinuousOn j O) (hi : InjOn j O) (hm : MapsTo j O S) {z : Fin 2 → ℝ} (hz : z ∈ O) :
    j '' O ∈ 𝓝[S] j z := by
  obtain ⟨U, f, hf, hzU, -⟩ := Ends.exists_interior_chart_of_plSphere hφ (hm hz)
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hc U hf.isOpen
  have hzV : z ∈ V ∩ O := ⟨(hVeq.subset ⟨hzU, hz⟩).1, hz⟩
  exact Filter.mem_of_superset ((hf.openEmbedded (hV.inter hO) (hc.mono inter_subset_right)
    (hi.mono inter_subset_right) (fun w hw ↦ ⟨hm hw.2, (hVeq.superset hw).1⟩) hzV).2)
    (image_mono inter_subset_right)

/-- The complement of the image of an open set of the plane is closed. -/
theorem isClosed_sdiff_image {j : (Fin 2 → ℝ) → E} {O : Set (Fin 2 → ℝ)} (hO : IsOpen O)
    (hc : ContinuousOn j O) (hi : InjOn j O) (hm : MapsTo j O S) : IsClosed (S \ j '' O) := by
  refine isClosed_of_closure_subset fun x hx ↦ ⟨?_, ?_⟩
  · exact ((isConvexUnion_sphere hφ).isCompact.isClosed).closure_subset
      (closure_mono sdiff_subset hx)
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin.1 (image_mem_nhdsWithin hφ hO hc hi hm hz)
    obtain ⟨y, hyV, hyS, hy⟩ := mem_closure_iff.1 hx V hV hVsub.1
    exact hy (hVsub.2 ⟨hyV, hyS⟩)

/-- **A disc about a point.** -/
theorem exists_disc {r : E} (hr : r ∈ S) {V : Set E} (hV : IsOpen V) (hrV : r ∈ V) :
    ∃ j D, IsPiecewiseAffineBijOn j (plBall 2) D ∧ D ⊆ S ∩ V ∧ j 0 = r := by
  obtain ⟨U, f, hf, hrU, h0⟩ := Ends.exists_interior_chart_of_plSphere hφ hr
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((hf.isOpen.inter hV).mem_nhds ⟨hrU, hrV⟩)
  obtain ⟨m, C, hC, hCc, hS⟩ := isConvexUnion_sphere hφ
  set K := S ∩ closedBall r δ
  have hK : IsConvexUnion K := ⟨m, fun i ↦ C i ∩ closedBall r δ,
    fun i ↦ (hC i).inter (convex_closedBall r δ),
    fun i ↦ (hCc i).inter_right isClosed_closedBall, by simp only [K, hS, iUnion_inter]⟩
  have hsub : K ⊆ S ∩ U := fun x hx ↦ ⟨hx.1, (hball hx.2).1⟩
  obtain ⟨g, hg, hgf⟩ := hK.exists_inverse
    (⟨hf.isPiecewiseAffineOn.mono hsub, (hf.injOn.mono hsub).bijOn_image⟩ :
      IsPiecewiseAffineBijOn f K (f '' K))
  -- the image contains a neighbourhood
  obtain ⟨W, hW, hWeq⟩ := hf.exists_isOpen
  obtain ⟨O, hO, hOeq⟩ := hf.isEmbedding.isInducing.isOpen_iff.1
    (isOpen_ball.preimage (continuous_subtype_val (p := (· ∈ S ∩ U)) ) :
      IsOpen (Subtype.val ⁻¹' ball r δ : Set (S ∩ U : Set E)))
  have hrO : f r ∈ O := by
    have := hOeq.superset (show (⟨r, hr, hrU⟩ : (S ∩ U : Set E)) ∈ Subtype.val ⁻¹' ball r δ from
      mem_ball_self hδ)
    exact this
  have hnhds : W ∩ O ∩ {y | 0 < y 0} ∈ 𝓝 (f r) := ((hW.inter hO).inter
    (isOpen_lt continuous_const (continuous_apply 0))).mem_nhds
      ⟨⟨(hWeq.subset (mem_image_of_mem f ⟨hr, hrU⟩)).1, hrO⟩, h0⟩
  have hfK : W ∩ O ∩ {y | 0 < y 0} ⊆ f '' K := by
    rintro y ⟨⟨hyW, hyO⟩, hy0⟩
    obtain ⟨x, hx, rfl⟩ := hWeq.superset ⟨hyW, le_of_lt (show 0 < y 0 from hy0)⟩
    have hxb : (⟨x, hx⟩ : (S ∩ U : Set E)) ∈ Subtype.val ⁻¹' ball r δ := hOeq.subset hyO
    exact mem_image_of_mem f ⟨hx.1, ball_subset_closedBall hxb⟩
  obtain ⟨η, hη, hηsub⟩ := nhds_basis_closedBall.mem_iff.1 hnhds
  let a : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ :=
    (η • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ _ (f r)
  have ha : ∀ x, a x = η • x + f r := fun x ↦ by simp [a]
  have hmaps : MapsTo a (plBall 2) (f '' K) := fun x hx ↦ hfK (hηsub (by
    rw [plBall_eq_closedBall, mem_closedBall_zero_iff] at hx
    rw [mem_closedBall_iff_norm, ha, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hη.le]
    exact mul_le_of_le_one_right hη.le hx))
  refine ⟨g ∘ a, (g ∘ a) '' plBall 2, ⟨hg.isPiecewiseAffineOn.comp
    (isPiecewiseAffineOn_continuousAffineMap a _) hmaps, InjOn.bijOn_image ?_⟩, ?_, ?_⟩
  · refine hg.bijOn.injOn.comp (fun x _ y _ h ↦ ?_) hmaps
    rw [ha, ha, add_left_inj] at h
    exact smul_right_injective _ hη.ne' h
  · rintro _ ⟨x, hx, rfl⟩
    have := hg.bijOn.mapsTo (hmaps hx)
    exact ⟨this.1, (hball this.2).2⟩
  · rw [Function.comp_apply, ha, smul_zero, zero_add]
    exact hgf.1 ⟨hr, mem_closedBall_self hδ.le⟩

end Canon.MarkedSphere

namespace Canon.MarkedSphere

/-- A disc in the cube surface has, inside a given smaller square, an affine piece in one face. -/
theorem exists_flat_piece {j : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hj : IsPiecewiseAffineOn j (plBall 2)) (hi : InjOn j (plBall 2))
    (hm : MapsTo j (plBall 2) (plSphere 2)) :
    ∃ (g : (Fin 3 → ℝ) →ᴬ[ℝ] Fin 3 → ℝ) (q c : Fin 2 → ℝ) (L : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)),
      IsPiecewiseAffineBijOn g (plSphere 2) (plSphere 2) ∧ ‖q‖ < 1 ∧ ‖c‖ < 1 ∧
      ∀ᶠ y in 𝓝 0, g (j (q + L y)) = Ends.wallPoint 1 (c + y, 1 / 2) := by
  classical
  obtain ⟨A, hA, hAj⟩ := hj.exists_finite_selection (isCompact_plBall 2)
  set B := ball (0 : Fin 2 → ℝ) 1
  have hBsub : B ⊆ plBall 2 := plBall_eq_closedBall 2 ▸ ball_subset_closedBall
  obtain ⟨a, -, W, hWB, hW, hWne, hja⟩ := PL.exists_open_eqOn_of_selection
    (fun a : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 3 → ℝ ↦ (a : (Fin 2 → ℝ) → Fin 3 → ℝ)) hA.toFinset
    (fun a _ ↦ a.continuous) isOpen_ball ⟨0, mem_ball_self one_pos⟩ (hj.1.mono hBsub)
    fun x hx ↦ by
      obtain ⟨b, hb, hxb⟩ := hAj x (hBsub hx)
      exact ⟨b, hA.mem_toFinset.2 hb, hxb⟩
  obtain ⟨⟨k, s⟩, hks, W', hW'W, hW', ⟨q, hq⟩, hflat⟩ := PL.exists_open_eqOn_of_selection
    (fun p : Fin 3 × ℝ ↦ fun x ↦ Function.update (a x) p.1 p.2)
    (Finset.univ ×ˢ ({1, -1} : Finset ℝ))
    (fun p _ ↦ a.continuous.update p.1 continuous_const) hW hWne
    (hj.1.mono (hWB.trans hBsub)) fun x hx ↦ by
      obtain ⟨-, i, hi'⟩ := hm (hBsub (hWB hx))
      rcases eq_or_eq_neg_of_abs_eq hi' with h | h
      · exact ⟨(i, 1), by simp, by rw [← hja hx, ← h, Function.update_eq_self]⟩
      · exact ⟨(i, -1), by simp, by rw [← hja hx, ← h, Function.update_eq_self]⟩
  have hs : s * s = 1 := by
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hks
    rcases hks.2 with rfl | rfl <;> norm_num
  -- the face is turned to the top
  set τ := Equiv.swap k (Fin.last 2)
  let σ : Fin 3 → ℝ := fun l ↦ if l = Fin.last 2 then s else 1
  have hσ : ∀ l, σ l * σ l = 1 := fun l ↦ by simp only [σ]; split_ifs <;> simp [hs]
  have hσabs : ∀ l, |σ l| = 1 := fun l ↦ by
    rcases mul_self_eq_one_iff.1 (hσ l) with h | h <;> simp [h]
  let g : (Fin 3 → ℝ) →ᴬ[ℝ] Fin 3 → ℝ := (ContinuousLinearMap.pi fun l ↦
    σ l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (τ l)).toContinuousAffineMap
  have hg : ∀ x l, g x l = σ l * x (τ l) := fun x l ↦ by simp [g]
  have hgbij : IsPiecewiseAffineBijOn g (plSphere 2) (plSphere 2) := by
    refine .of_affine g ⟨fun x hx ↦ ?_, fun x _ y _ h ↦ funext fun l ↦ ?_, fun y hy ↦ ?_⟩
    · refine ⟨fun l ↦ by rw [hg, abs_mul, hσabs, one_mul]; exact hx.1 _, ?_⟩
      obtain ⟨i, hi'⟩ := hx.2
      exact ⟨τ i, by rw [hg, abs_mul, hσabs, one_mul, Equiv.swap_apply_self]; exact hi'⟩
    · have := congrFun h (τ l)
      rw [hg, hg, Equiv.swap_apply_self] at this
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hσ _)) this
    · refine ⟨fun l ↦ σ (τ l) * y (τ l), ⟨fun l ↦ ?_, ?_⟩, funext fun l ↦ ?_⟩
      · rw [abs_mul, hσabs, one_mul]
        exact hy.1 _
      · obtain ⟨i, hi'⟩ := hy.2
        exact ⟨τ i, by rw [abs_mul, hσabs, one_mul, Equiv.swap_apply_self]; exact hi'⟩
      · rw [hg, Equiv.swap_apply_self, ← mul_assoc, hσ, one_mul]
  -- the plane coordinates
  let pr : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i.castSucc
  let f : (Fin 2 → ℝ) →ᴬ[ℝ] Fin 2 → ℝ := (pr.toContinuousAffineMap.comp g).comp a
  have hf : ∀ x ∈ W', g (j x) = Ends.wallPoint 1 (f x, 1 / 2) := fun x hx ↦ by
    have hjk : j x k = s := by rw [hflat hx]; exact Function.update_self ..
    rw [Ends.wallPoint_apply]
    funext l
    refine Fin.lastCases ?_ (fun i ↦ ?_) l
    · rw [Fin.snoc_last, hg, Equiv.swap_apply_right, hjk]
      simp only [σ, if_true, hs]
      norm_num
    · rw [Fin.snoc_castSucc]
      show g (j x) i.castSucc = pr (g (a x)) i
      rw [hja (hW'W hx)]
      rfl
  have hinjW : InjOn f W' := fun x hx y hy h ↦ hi (hBsub (hWB (hW'W hx))) (hBsub (hWB (hW'W hy)))
    (hgbij.bijOn.injOn (hm (hBsub (hWB (hW'W hx)))) (hm (hBsub (hWB (hW'W hy))))
      (by rw [hf x hx, hf y hy, h]))
  set ℓ : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ := f.contLinear.toLinearMap
  have hfℓ : ∀ x y, f (x + y) = f x + ℓ y := fun x y ↦ by
    rw [congrFun f.decomp (x + y), congrFun f.decomp x]
    simp only [Pi.add_apply, Function.const_apply, map_add, ℓ, ContinuousLinearMap.coe_coe]
    abel
  have hℓ : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    by_contra hw0
    have ht : Tendsto (fun t : ℝ ↦ q + t • w) (𝓝[≠] 0) (𝓝 q) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 q
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((ht.eventually (hW'.mem_nhds hq)).and self_mem_nhdsWithin).exists
    have := hinjW ht hq (by rw [hfℓ, map_smul, hw, smul_zero, add_zero])
    rw [add_eq_left, smul_eq_zero] at this
    exact this.elim ht0 hw0
  set e := LinearEquiv.ofInjectiveEndo ℓ hℓ
  refine ⟨g, q, f q, e.symm, hgbij, mem_ball_zero_iff.1 (hWB (hW'W hq)), ?_, ?_⟩
  · have hopen : IsOpen (f '' W') :=
      isOpen_image_of_continuousOn_injOn hW' f.continuous.continuousOn hinjW
    have hsub : f '' W' ⊆ closedBall 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      have hgj := hgbij.bijOn.mapsTo (hm (hBsub (hWB (hW'W hx))))
      rw [hf x hx, Ends.wallPoint_apply] at hgj
      refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_)
      simpa using hgj.1 i.castSucc
    have := interior_maximal hsub hopen (mem_image_of_mem f hq)
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
  · have ht : Tendsto (fun y ↦ q + e.symm y) (𝓝 0) (𝓝 q) :=
      (continuous_const.add (e.symm.toLinearMap.continuous_of_finiteDimensional)).tendsto' 0 q
        (by simp)
    filter_upwards [ht.eventually (hW'.mem_nhds hq)] with y hy
    rw [hf _ hy, hfℓ]
    congr 3
    exact e.apply_symm_apply y

end Canon.MarkedSphere
