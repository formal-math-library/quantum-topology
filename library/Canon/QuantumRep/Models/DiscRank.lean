/-
The operator space of the closed unit disc at a twelfth root of unity is spanned by the class
of the empty link.
-/
import Canon.QuantumRep.Models.Disc
import Canon.Lemmas.QuantumRep.DiscBand
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Surface.SmoothCurveTopology
import Canon.Lemmas.Jordan.InnermostDisc

/-!
# The operator space of the closed disc is spanned by the empty link

The skein module of the thickened closed unit disc is spanned by the classes of the vertical
bands over finite families of pairwise disjoint smooth simple closed curves of the disc.  Among
such curves there is an innermost one: it bounds a closed disc that meets no other curve of the
family.  When `A ^ 12 = 1`, the band over the boundary of a disc that the rest of a framed link
does not meet is a trivial component, worth `-(A² + A⁻²)` in the operator space.  So the curves
are removed one at a time, and every element of the operator space of the closed disc is a
multiple of the class of the empty link, whatever the colour of the boundary circle.

## Main definitions and results

* `QuantumRep.discOfPlane`: the closed unit disc of `ℂ` read in the closed unit disc.
* `QuantumRep.exists_innermost_disc_closedBall`: the innermost curve and its disc.
* `QuantumRep.OperatorSpace.mk_halfCircle_disc_of_pow_twelve`: the band over the circle of
  radius `1 / 2` is `-(A² + A⁻²)` times the class of the empty link.
* `QuantumRep.OperatorSpace.mk_curves_disc_of_pow_twelve`: the class of the vertical bands over
  `n` disjoint curves of the disc is `(-(A² + A⁻²)) ^ n` times the class of the empty link.
* `QuantumRep.OperatorSpace.exists_smul_mk_empty_disc_of_pow_twelve`: the class of the empty
  link spans the operator space of the closed disc.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Manifold (ClosedBall)

/-- The point of the closed unit disc `Manifold.ClosedBall 2` over a point `w` of the closed
unit disc of `ℂ`; the points `w` outside the closed unit disc are sent to the centre. -/
def discOfPlane (w : ℂ) : ClosedBall 2 :=
  if h : ‖w‖ ≤ 1 then
    ClosedBall.mk (ClosedBall.planeEquiv w) (by rw [LinearIsometryEquiv.norm_map]; exact h)
  else ClosedBall.mk 0 (by simp)

/-- On the closed unit disc of `ℂ` the map is the identification of `ℂ` with the plane. -/
theorem val_discOfPlane {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (discOfPlane w).val = ClosedBall.planeEquiv w := by
  rw [discOfPlane, dif_pos hw]
  rfl

/-- The map is continuous on the closed unit disc of `ℂ`. -/
theorem continuousOn_discOfPlane : ContinuousOn discOfPlane (closedBall 0 1) :=
  ClosedBall.isEmbedding_val.isInducing.continuousOn_iff.2
    (ClosedBall.planeEquiv.continuous.continuousOn.congr fun _ hw =>
      val_discOfPlane (mem_closedBall_zero_iff.1 hw))

/-- The map is injective on the closed unit disc of `ℂ`. -/
theorem injOn_discOfPlane : InjOn discOfPlane (closedBall 0 1) := fun z hz w hw h => by
  have h1 := congrArg ClosedBall.val h
  rw [val_discOfPlane (mem_closedBall_zero_iff.1 hz),
    val_discOfPlane (mem_closedBall_zero_iff.1 hw)] at h1
  exact ClosedBall.planeEquiv.injective h1

/-- **An innermost curve of the disc and the disc that it bounds.**  Among finitely many
pairwise disjoint smooth simple closed curves of the closed unit disc, at least one, there is a
curve that is the boundary circle of a closed disc, a continuous injective image of the closed
unit disc of `ℂ`, which meets no other curve of the family. -/
theorem exists_innermost_disc_closedBall {n : ℕ}
    {k : Fin (n + 1) → Set (punctured (∅ : Set (ClosedBall 2)))}
    (hk : ∀ i, Surface.IsSmoothSimpleClosedCurve (k i))
    (hd : Pairwise (Function.onFun Disjoint k)) :
    ∃ (i₀ : Fin (n + 1)) (e : ℂ → ClosedBall 2), ContinuousOn e (closedBall 0 1) ∧
      InjOn e (closedBall 0 1) ∧ e '' sphere 0 1 = Subtype.val '' k i₀ ∧
      ∀ j, j ≠ i₀ → Disjoint (e '' closedBall 0 1) (Subtype.val '' k j) := by
  -- the disc in the plane
  set φ : ClosedBall 2 → ℂ := fun x => ClosedBall.planeEquiv.symm x.val with hφ
  have hφc : Continuous φ :=
    ClosedBall.planeEquiv.symm.continuous.comp ClosedBall.continuous_val
  have hφi : Injective φ := fun x y h =>
    ClosedBall.ext (ClosedBall.planeEquiv.symm.injective h)
  have hφn : ∀ x : ClosedBall 2, ‖φ x‖ = ‖x.val‖ := fun x =>
    ClosedBall.planeEquiv.symm.norm_map x.val
  have hvi : Injective (fun x : punctured (∅ : Set (ClosedBall 2)) => φ x.val) :=
    hφi.comp Subtype.val_injective
  -- the curves in the plane
  have hK : ∀ i, Jordan.IsJordanCurve (φ '' (Subtype.val '' k i)) := fun i => by
    obtain ⟨γ, hγ, hr⟩ := (hk i).isSimpleClosedCurve
    refine ⟨fun ζ => φ (γ ζ).val, hφc.comp (continuous_subtype_val.comp hγ.continuous),
      hvi.comp hγ.injective, ?_⟩
    rw [← hr, ← range_comp, ← range_comp]
    rfl
  have hdK : Pairwise (Function.onFun Disjoint fun i => φ '' (Subtype.val '' k i)) :=
    fun i j hij => (disjoint_image_iff hφi).2
      ((disjoint_image_iff Subtype.val_injective).2 (hd hij))
  have hball : ∀ i, φ '' (Subtype.val '' k i) ⊆ ball 0 1 := by
    rintro i _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h1 : (𝓡∂ 2).IsInteriorPoint (x : ClosedBall 2) :=
      (Skein.isInteriorPoint_opens_iff x).1 ((hk i).isInteriorPoint hx)
    rw [mem_ball_zero_iff, hφn]
    exact (ClosedBall.isInteriorPoint_iff _).1 h1
  obtain ⟨i₀, e₀, hc, hi, hsph, hsub, hdis⟩ := Jordan.exists_innermost_disc hK hdK hball
  -- back to the disc
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖e₀ z‖ ≤ 1 := fun z hz =>
    (mem_ball_zero_iff.1 (hsub ⟨z, hz, rfl⟩)).le
  have hφe : ∀ z ∈ closedBall (0 : ℂ) 1, φ (discOfPlane (e₀ z)) = e₀ z := fun z hz => by
    rw [hφ]
    simp only [val_discOfPlane (hle z hz), LinearIsometryEquiv.symm_apply_apply]
  have himg : ∀ s : Set ℂ, s ⊆ closedBall 0 1 →
      φ '' ((fun z => discOfPlane (e₀ z)) '' s) = e₀ '' s := fun s hs => by
    rw [image_image]
    exact image_congr fun z hz => hφe z (hs hz)
  refine ⟨i₀, fun z => discOfPlane (e₀ z), ?_, ?_, ?_, fun j hj => ?_⟩
  · exact continuousOn_discOfPlane.comp hc fun z hz => mem_closedBall_zero_iff.2 (hle z hz)
  · intro z hz w hw h
    exact hi hz hw (by rw [← hφe z hz, ← hφe w hw]; exact congrArg φ h)
  · apply hφi.image_injective
    rw [himg _ sphere_subset_closedBall, hsph]
  · rw [← disjoint_image_iff hφi, himg _ Subset.rfl]
    exact hdis j hj

variable (o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)) {A : ℂˣ}
  (c : ConnectedComponents ((𝓡∂ 2).boundary (ClosedBall 2)) → ℕ) (d : ClosedBall 2 → ℕ)

/-- **Bands over disjoint curves of the disc are trivial components.**  Let `A ^ 12 = 1`.  In
the operator space of the closed unit disc without marked points, the class of the framed link
made of the bands of height `[-1, 1]` over `n` pairwise disjoint smooth simple closed curves is
`(-(A² + A⁻²)) ^ n` times the class of the empty link, whatever the colour of the boundary
circle: an innermost curve bounds a disc that the other bands do not meet. -/
theorem OperatorSpace.mk_curves_disc_of_pow_twelve (hA : A ^ 12 = 1) :
    ∀ (n : ℕ) (k : Fin n → Set (punctured (∅ : Set (ClosedBall 2))))
      (L : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (ClosedBall 2)) × ℝ)),
      (∀ i, Surface.IsSmoothSimpleClosedCurve (k i)) → Pairwise (Function.onFun Disjoint k) →
      (L : Set (punctured (∅ : Set (ClosedBall 2)) × ℝ)) = (⋃ i, k i) ×ˢ Icc (-1 : ℝ) 1 →
      OperatorSpace.mk o ∅ A c d L =
        (-((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ))) ^ n •
          OperatorSpace.mk o ∅ A c d ∅ := by
  intro n
  induction n with
  | zero =>
    intro k L _ _ hL
    have hL0 : L = ∅ := Skein.FramedLink.ext (by
      rw [hL, Skein.FramedLink.coe_empty, iUnion_of_empty, empty_prod])
    rw [hL0, pow_zero, one_smul]
  | succ n ih =>
    intro k L hk hd hL
    obtain ⟨i₀, e, hec, hei, hsph, hdis⟩ := exists_innermost_disc_closedBall hk hd
    have hd₀ : Pairwise (Function.onFun Disjoint fun j => k (i₀.succAbove j)) :=
      fun j j' hjj' => hd fun h => hjj' (Fin.succAbove_right_injective h)
    obtain ⟨L₀, hL₀, -⟩ := Skein.exists_framedLink_isFramingOf_prod_Icc
      (c := fun j => k (i₀.succAbove j)) (fun j => hk _) hd₀
    have hsplit : (⋃ i, k i) = (⋃ j, k (i₀.succAbove j)) ∪ k i₀ := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hx⟩
        by_cases hi : i = i₀
        · exact Or.inr (hi ▸ hx)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact Or.inl ⟨j, hx⟩
      · rintro (⟨j, hx⟩ | hx)
        · exact ⟨_, hx⟩
        · exact ⟨i₀, hx⟩
    have hshL : shadow L = (Subtype.val '' ⋃ i, k i) ×ˢ Icc (-1 : ℝ) 1 := by
      rw [shadow, hL, prodMap_image_prod, image_id]
    have hshL₀ : shadow L₀ = (Subtype.val '' ⋃ j, k (i₀.succAbove j)) ×ˢ Icc (-1 : ℝ) 1 := by
      rw [shadow, hL₀, prodMap_image_prod, image_id]
    have key := OperatorSpace.mk_band_disc_of_pow_twelve o hA c d (L := L₀) (L' := L) hec hei
      (by rw [closure_empty]; exact disjoint_empty _)
      (by
        rw [hshL₀, Set.disjoint_left]
        rintro ⟨x, t⟩ ⟨hx, -⟩ ⟨hx', -⟩
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨j, hyj⟩ := mem_iUnion.1 hy
        exact Set.disjoint_left.1 (hdis _ (Fin.succAbove_ne i₀ j)) hx' ⟨y, hyj, rfl⟩)
      (by rw [hshL, hshL₀, hsph, hsplit, image_union, union_prod])
    rw [key, ih _ L₀ (fun j => hk _) hd₀ hL₀, pow_succ, smul_smul, ← neg_smul]
    congr 1
    ring

/-- **The band over the circle of radius one half is a trivial component.**  Let `A ^ 12 = 1`.
In the operator space of the closed unit disc without marked points, the band of height
`[-1, 1]` over the circle of radius `1 / 2` is `-(A² + A⁻²)` times the class of the empty link,
whatever the colour of the boundary circle: the circle bounds the disc of radius `1 / 2`. -/
theorem OperatorSpace.mk_halfCircle_disc_of_pow_twelve (hA : A ^ 12 = 1)
    {K : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (ClosedBall 2)) × ℝ)}
    (hK : shadow K = {x : ClosedBall 2 | ‖x.val‖ = 1 / 2} ×ˢ Icc (-1 : ℝ) 1) :
    OperatorSpace.mk o ∅ A c d K =
      -(((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) •
        OperatorSpace.mk o ∅ A c d ∅) := by
  have hhalf : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z / 2‖ ≤ 1 := fun z hz => by
    rw [norm_div, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hz]
  have hempty : shadow (∅ : Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (ClosedBall 2)) × ℝ)) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  refine OperatorSpace.mk_band_disc_of_pow_twelve o hA c d (e := fun z => discOfPlane (z / 2))
    (continuousOn_discOfPlane.comp (continuous_id.div_const 2).continuousOn fun z hz =>
      mem_closedBall_zero_iff.2 (hhalf z hz))
    (fun z hz w hw h => by
      have h1 := injOn_discOfPlane (mem_closedBall_zero_iff.2 (hhalf z hz))
        (mem_closedBall_zero_iff.2 (hhalf w hw)) h
      exact (div_left_inj' (two_ne_zero' ℂ)).1 h1)
    (by rw [closure_empty]; exact disjoint_empty _)
    (by rw [hempty]; exact empty_disjoint _) ?_
  rw [hempty, hK, empty_union]
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨2 * ClosedBall.planeEquiv.symm x.val, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_ofNat,
        LinearIsometryEquiv.norm_map, show ‖x.val‖ = 1 / 2 from hx]
      norm_num
    · have h2 : (2 * ClosedBall.planeEquiv.symm x.val) / 2 = ClosedBall.planeEquiv.symm x.val :=
        mul_div_cancel_left₀ _ (two_ne_zero' ℂ)
      refine ClosedBall.ext ?_
      show (discOfPlane (2 * ClosedBall.planeEquiv.symm x.val / 2)).val = x.val
      rw [h2, val_discOfPlane (by
        rw [LinearIsometryEquiv.norm_map]; exact ClosedBall.norm_val_le x),
        LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨z, hz, rfl⟩
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    show ‖(discOfPlane (z / 2)).val‖ = 1 / 2
    rw [val_discOfPlane (hhalf z (sphere_subset_closedBall hz)), LinearIsometryEquiv.norm_map,
      norm_div, Complex.norm_ofNat, h1]

/-- **The empty link spans the operator space of the closed disc.**  Let `A ^ 12 = 1`.  Every
element of the operator space of the closed unit disc without marked points is a multiple of the
class of the empty link, whatever the colour of the boundary circle: the skein module of the
thickened disc is spanned by the bands over families of disjoint curves, and these are trivial
components. -/
theorem OperatorSpace.exists_smul_mk_empty_disc_of_pow_twelve (hA : A ^ 12 = 1)
    (w : OperatorSpace o (∅ : Set (ClosedBall 2)) A c d) :
    ∃ a : ℂ, a • OperatorSpace.mk o ∅ A c d ∅ = w := by
  obtain ⟨b, hb⟩ := Skein.exists_basis_curveClass_smoothMulticurveClass
    (o.restrictOpens (punctured (∅ : Set (ClosedBall 2)))) ℂ A
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective
    (relations (Skein.thickenedOrientation
      (o.restrictOpens (punctured (∅ : Set (ClosedBall 2))))) A c d) w
  have hy : y ∈ Submodule.span ℂ (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨cl, rfl⟩ := hx
    obtain ⟨C, hC⟩ := cl.exists_mem
    obtain ⟨n, k, hk, hd, rfl⟩ := Surface.SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
    obtain ⟨L, hL, -⟩ := Skein.exists_framedLink_isFramingOf_prod_Icc (fun i => (hk i).1) hd
    rw [hb cl _ hC, Skein.curveClass_eq_mk_of_coe_eq _ ℂ A hL]
    exact ⟨_, (OperatorSpace.mk_curves_disc_of_pow_twelve o c d hA n k L
      (fun i => (hk i).1) hd hL).symm⟩
  | zero => exact ⟨0, by rw [zero_smul]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨a', ha'⟩ := hy
    exact ⟨a + a', by rw [add_smul, ha, ha']; rfl⟩
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨r * a, by rw [mul_smul, ha]; rfl⟩

end QuantumRep
