import Canon.Other.Proofs.Lemmas.Analysis.SlitDisc
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ProductWindow

/-!
# Windows over a region seen as a plane with two punctures

A region of a surface charted by the plane without `-1` and `1` carries, off the two slits, windows
of the thickened surface whose unit circle lies over a circle of the disc model. For a compact set
that misses the slits and consists near the three ends of given straight rays, all circles of
radius close to one meet it in these rays alone.

## Main definitions

* `Canon.IsSlitPicture`: such a set;
* `Canon.IsSlitRadius`: a radius beyond which it consists of rays.

## Main results

* `Canon.exists_slitWindow`
* `Canon.IsSlitPicture.exists_isSlitRadius`
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {ψ : ℂ → F}

/-- The base of the window is the chart, injective off `-1` and `1`, after the slit coordinates of
the radius `c`. -/
structure IsSlitWindow {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    {o : ManifoldOrientation J M} {p : M → F} (ψ : ℂ → F) (c ε : ℝ)
    (W : FibreWindow I o p) : Prop where
  pos : 0 < c
  lt_one : c < 1
  sq_eq : ε ^ 2 = 1
  injOn : InjOn ψ {-1, 1}ᶜ
  base_eq : W.base = ψ ∘ slitCoord c ε

section Window

open Skein (thickeningOrientation)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [I.Boundaryless]

/-- **The window of a region.** Over a region charted by the plane without two points there is for
every radius a window over a chart of the surface whose base is the chart after the slit coordinates,
direct or mirrored. -/
theorem exists_slitWindow (hE : Module.finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (hψ : ∀ z, z ≠ -1 → z ≠ 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ ψ z)
    (hinj : InjOn ψ {-1, 1}ᶜ) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ∃ (ε : ℝ) (W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)),
      IsSlitWindow ψ c ε W ∧ W.space = productChart W.base := by
  have hloc : ∀ ε z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ ψ (slitCoord c ε z) := fun ε z => by
    have h := doubleSlitPlane_subset_compl (slitCoord_mem c ε z)
    exact hψ _ (fun e => h (Or.inl e)) fun e => h (Or.inr e)
  have hsmooth : ∀ ε, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (ψ ∘ slitCoord c ε) := fun ε z =>
    (hloc ε z).contMDiffAt.comp z ((contDiff_slitCoord c ε).contMDiff z)
  have hd : ∀ {ε : ℝ}, ε ^ 2 = 1 → ∀ z,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (ψ ∘ slitCoord c ε) z) := fun {ε} hε z => by
    rw [mfderiv_comp z ((hloc ε z).mdifferentiableAt (by simp))
      ((contDiff_slitCoord c ε).contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv]
    exact ((hloc ε z).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (injective_fderiv_slitCoord hc hc1 hε z)
  have hi : ∀ {ε : ℝ}, ε ^ 2 = 1 → Injective ((ψ ∘ slitCoord c ε) ∘ id) := fun hε a b e =>
    injective_slitCoord hc hc1 hε (hinj (doubleSlitPlane_subset_compl (slitCoord_mem _ _ _))
      (doubleSlitPlane_subset_compl (slitCoord_mem _ _ _)) e)
  have hflip : (ψ ∘ slitCoord c 1) ∘ planeMirror = ψ ∘ slitCoord c (-1) := by
    funext z
    simp [slitCoord]
  have key : ∀ {ε : ℝ}, ε ^ 2 = 1 → PreservesOrientationAt (standardOrientation 3)
      (thickeningOrientation o) (productChart (ψ ∘ slitCoord c ε)) 0 →
      ∃ (ε : ℝ) (W : FibreWindow I (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)),
        IsSlitWindow ψ c ε W ∧ W.space = productChart W.base := fun {ε} hε h0 => by
    obtain ⟨W, hW, hWs⟩ := exists_fibreWindow_productChart (hsmooth ε) (hd hε) hE o h0 contDiff_id
      (hi hε) (fun z => by simp [fderiv_id, injective_id]) (by simp)
    exact ⟨ε, W, ⟨hc, hc1, hε, hinj, hW⟩, by rw [hWs, hW]⟩
  rcases preservesOrientationAt_productChart_or (hsmooth 1) (hd (one_pow 2)) hE o with h0 | h0
  · exact key (one_pow 2) h0
  · exact key (by norm_num) (hflip ▸ h0)

end Window

/-- A set that in the chart misses the slits and consists, to depth `ρ` at each end, of the rays at
the given angles, which are closer than an eighth of a turn to the middle direction. -/
structure IsSlitPicture (ψ : ℂ → F) (ρ : ℝ) {n : Fin 3 → ℕ} (a : ∀ l, Fin (n l) → ℝ)
    (X : Set F) : Prop where
  pos : 0 < ρ
  le : ρ ≤ 1 / 200
  isClosed : IsClosed X
  abs_lt : ∀ l j, |a l j| < 1 / 8
  injective : ∀ l, Injective (a l)
  mem_plane : ∀ z, z ≠ -1 → z ≠ 1 → ψ z ∈ X → z ∈ doubleSlitPlane
  ends : ∀ l r t, 0 < r → r ≤ ρ →
    (ψ (slitEnd l r t) ∈ X ↔ ∃ j, ∃ m : ℤ, t = a l j + m)

/-- A radius of the disc model: inside it lie the directions of the ends from depth `ρ / 4` to `ρ`,
and beyond it the set consists of the rays at smaller depths. -/
structure IsSlitRadius (ψ : ℂ → F) (ρ : ℝ) {n : Fin 3 → ℕ} (a : ∀ l, Fin (n l) → ℝ)
    (X : Set F) (c : ℝ) : Prop where
  pos : 0 < c
  lt_one : c < 1
  inner : ∀ l t, |t| ≤ 1 / 8 → ∀ r ∈ Icc (ρ / 4) ρ, ‖slitMap.symm (slitEnd l r t)‖ < c
  outer : ∀ z ∈ doubleSlitPlane, ψ z ∈ X → c ≤ ‖slitMap.symm z‖ →
    ∃ l j, ∃ r ∈ Ioo 0 (ρ / 4), z = slitEnd l r (a l j)

variable {ρ : ℝ} {n : Fin 3 → ℕ} {a : ∀ l, Fin (n l) → ℝ} {X : Set F}

/-- A point close to an end has polar coordinates there. -/
lemma exists_slitEnd_eq {z : ℂ} (h1 : z ≠ -1) (h2 : z ≠ 1) {δ : ℝ} (hδ : 0 < δ)
    (h : ‖z + 1‖ < δ ∨ ‖z - 1‖ < δ ∨ δ⁻¹ < ‖z‖) :
    ∃ l t, ∃ r ∈ Ioo 0 δ, z = slitEnd l r t := by
  have turn : ∀ w : ℂ, (‖w‖ : ℂ) * exp ((2 * π * (arg w / (2 * π)) : ℝ) * I) = w := fun w => by
    rw [mul_div_cancel₀ _ (by positivity), norm_mul_exp_arg_mul_I]
  rcases h with h | h | h
  · refine ⟨0, arg (z + 1) / (2 * π), ‖z + 1‖,
      ⟨norm_pos_iff.2 fun e => h1 (eq_neg_of_add_eq_zero_left e), h⟩, ?_⟩
    simp only [slitEnd, Matrix.cons_val, turn]
    ring
  · refine ⟨1, arg (1 - z) / (2 * π), ‖1 - z‖,
      ⟨norm_pos_iff.2 fun e => h2 (sub_eq_zero.1 e).symm, norm_sub_rev z 1 ▸ h⟩, ?_⟩
    simp only [slitEnd, Matrix.cons_val, turn]
    ring
  · have hz : 0 < ‖z‖ := (inv_pos.2 hδ).trans h
    refine ⟨2, arg z / (2 * π) - 1 / 4, ‖z‖⁻¹,
      ⟨inv_pos.2 hz, (inv_lt_comm₀ hz hδ).2 h⟩, ?_⟩
    simp only [slitEnd, Matrix.cons_val, inv_inv, sub_add_cancel, turn]

/-- **Radii close to one.** All large radii are radii of the picture. -/
theorem IsSlitPicture.exists_isSlitRadius (h : IsSlitPicture ψ ρ a X)
    (hψ : ∀ z, z ≠ -1 → z ≠ 1 → ContinuousAt ψ z) :
    ∃ c₀, 0 < c₀ ∧ c₀ < 1 ∧ ∀ c, c₀ < c → c < 1 → IsSlitRadius ψ ρ a X c := by
  set δ := ρ / 4 with hδdef
  have hρ := h.pos
  have hρ1 := h.le
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hδ1 : δ ≤ 1 / 200 := by rw [hδdef]; linarith
  set K := {z : ℂ | δ ≤ ‖z + 1‖ ∧ δ ≤ ‖z - 1‖ ∧ ‖z‖ ≤ δ⁻¹}
  have hKcl : IsClosed K :=
    (isClosed_le (f := fun _ : ℂ => δ) (g := fun z => ‖z + 1‖) (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (f := fun _ : ℂ => δ) (g := fun z => ‖z - 1‖) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun z : ℂ => ‖z‖) (g := fun _ => δ⁻¹) (by fun_prop) (by fun_prop)))
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) δ⁻¹).of_isClosed_subset hKcl
    fun z hz => mem_closedBall_zero_iff.2 hz.2.2
  have hKne : ∀ z ∈ K, z ≠ -1 ∧ z ≠ 1 := fun z hz =>
    ⟨fun e => by subst e; simpa [hδ.not_ge] using hz.1,
      fun e => by subst e; simpa [hδ.not_ge] using hz.2.1⟩
  have hKX : IsCompact (K ∩ ψ ⁻¹' X) := hKc.of_isClosed_subset
    ((show ContinuousOn ψ K from fun z hz =>
      (hψ z (hKne z hz).1 (hKne z hz).2).continuousWithinAt).preimage_isClosed_of_isClosed
        hKcl h.isClosed) inter_subset_left
  set f : ℂ → ℝ := fun z => ‖slitMap.symm z‖
  have hf : ContinuousOn f doubleSlitPlane := slitMap.symm.continuousOn.norm
  have hf1 : ∀ z ∈ doubleSlitPlane, f z < 1 := fun z hz =>
    mem_ball_zero_iff.1 (slitMap.map_target hz)
  have hsub : K ∩ ψ ⁻¹' X ⊆ doubleSlitPlane := fun z hz =>
    h.mem_plane z (hKne z hz.1).1 (hKne z hz.1).2 hz.2
  set U : Set ℝ := insert (1 / 2) (f '' (K ∩ ψ ⁻¹' X) ∪
    ⋃ l : Fin 3, (fun t => f (slitEnd l δ t)) '' Icc (-(1 / 8)) (1 / 8))
  have hU : IsCompact U := ((hKX.image_of_continuousOn (hf.mono hsub)).union
    (isCompact_iUnion fun l => isCompact_Icc.image_of_continuousOn
      (((continuousOn_slitMap_symm_slitEnd l).norm).comp (f := fun t => (δ, t))
        (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨⟨hδ, hδ1⟩, ht⟩))).insert _
  obtain ⟨c₀, hc₀, hmax⟩ := hU.exists_isGreatest (insert_nonempty _ _)
  have hU1 : ∀ x ∈ U, x < 1 := by
    rintro x (rfl | ⟨z, hz, rfl⟩ | hx)
    · norm_num
    · exact hf1 z (hsub hz)
    · obtain ⟨l, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact hf1 _ (slitEnd_mem l (abs_le.2 ht) hδ hδ1)
  refine ⟨c₀, lt_of_lt_of_le (by norm_num) (hmax (mem_insert _ _)), hU1 _ hc₀, fun c hc hc1 =>
    ⟨lt_trans (lt_of_lt_of_le (by norm_num) (hmax (mem_insert _ _))) hc, hc1, ?_, ?_⟩⟩
  · intro l t ht r hr
    refine lt_of_le_of_lt (le_trans ?_ (hmax (mem_insert_of_mem _
      (Or.inr (mem_iUnion.2 ⟨l, t, abs_le.1 ht, rfl⟩))))) hc
    exact (strictAntiOn_norm_slitEnd l ht).antitoneOn ⟨hδ, hδ1⟩
      ⟨hδ.trans_le hr.1, hr.2.trans hρ1⟩ hr.1
  · intro z hz hzX hzc
    by_cases hK : z ∈ K
    · exact absurd (hmax (mem_insert_of_mem _ (Or.inl ⟨z, ⟨hK, hzX⟩, rfl⟩)))
        (not_le.2 (hc.trans_le hzc))
    have hne := doubleSlitPlane_subset_compl hz
    simp only [K, mem_ofPred_eq, not_and_or, not_le] at hK
    obtain ⟨l, t, r, hr, rfl⟩ :=
      exists_slitEnd_eq (fun e => hne (Or.inl e)) (fun e => hne (Or.inr e)) hδ hK
    obtain ⟨j, m, rfl⟩ := (h.ends l r t hr.1 (by rw [hδdef] at hr; linarith [hr.2])).1 hzX
    exact ⟨l, j, r, hr, slitEnd_add_int l r (a l j) m⟩

end Canon

end
