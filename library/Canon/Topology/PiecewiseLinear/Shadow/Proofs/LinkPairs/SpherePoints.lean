/-
Three marked points of a piecewise-linear two-sphere.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellDouble

/-!
# Three points of a 2-sphere

The boundary of the cube is homogeneous: a linear map followed by radial projection carries any of
its points to any other.  A disc is homogeneous for pairs of an inner centre and another inner
point, so the sphere is homogeneous for ordered triples of points, and a bijection between at most
three points of two combinatorial 2-spheres extends to the spheres.

## Main results

* `HandleCalculus.exists_sphere_move`: one point.
* `HandleCalculus.exists_sphere_three`: three points.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {n : ℕ}

/-- A linear map followed by radial projection moves a point of the boundary of the cube to any
other. -/
theorem exists_sphere_move {a b : Fin (n + 1) → ℝ} (ha : a ∈ sphere 0 1) (hb : b ∈ sphere 0 1) :
    ∃ q : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ,
      IsPiecewiseAffineBijOn q (sphere 0 1) (sphere 0 1) ∧ q a = b := by
  classical
  -- a functional which vanishes at neither point
  obtain ⟨ℓ, hla, hlb⟩ : ∃ ℓ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ, ℓ a ≠ 0 ∧ ℓ b ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! h
      rw [show a = 0 from funext h] at ha
      simp at ha
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra! h
      rw [show b = 0 from funext h] at hb
      simp at hb
    let π : Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun k ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) k
    by_cases hbi : b i = 0
    · by_cases haj : a j = 0
      · exact ⟨π i + π j, by simp [π, haj, hi], by simp [π, hbi, hj]⟩
      · exact ⟨π j, haj, hj⟩
    · exact ⟨π i, hi, hbi⟩
  let L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ + ((ℓ a)⁻¹ • ℓ).smulRight (b - a)
  let L' : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ - ((ℓ b)⁻¹ • ℓ).smulRight (b - a)
  have hL : ∀ x, L x = x + ((ℓ a)⁻¹ * ℓ x) • (b - a) := fun x ↦ by simp [L]
  have hL' : ∀ x, L' x = x - ((ℓ b)⁻¹ * ℓ x) • (b - a) := fun x ↦ by simp [L']
  have hLa : L a = b := by rw [hL, inv_mul_cancel₀ hla, one_smul, add_sub_cancel]
  have hl' : ∀ x, L' (L x) = x := fun x ↦ by
    rw [hL', hL, map_add, map_smul, map_sub, smul_eq_mul, add_sub_assoc, ← sub_smul]
    convert add_zero x using 2
    refine (congrArg (· • (b - a)) ?_).trans (zero_smul ℝ _)
    field_simp
    ring
  obtain ⟨q₀, hq₀⟩ := exists_bijOn_sphereModel n
  let Lc : (Fin (n + 1) → ℝ) →ᴬ[ℝ] (Fin (n + 1) → ℝ) := L.toContinuousAffineMap
  have hLi : Function.Injective L := fun x y h ↦ by rw [← hl' x, h, hl']
  have hLb : IsPiecewiseAffineBijOn Lc (sphere 0 1) (L '' sphere 0 1) :=
    .of_affine Lc hLi.injOn.bijOn_image
  obtain ⟨T₀, hT₀, hT₀s⟩ : IsCompactPolyhedron (L '' sphere 0 1) := by
    rw [← hLb.bijOn.image_eq]
    exact GluingSpines.isCompactPolyhedron_image (hq₀.bijOn.image_eq ▸
      GluingSpines.isCompactPolyhedron_image ⟨_, finite_properFaceComplex, rfl⟩
        hq₀.isPiecewiseAffineOn) hLb.isPiecewiseAffineOn
  obtain ⟨T, hT, hTs', hbT⟩ := exists_subdivision_vertex hT₀
    (show b ∈ T₀.space from hT₀s.symm ▸ ⟨a, ha, hLa⟩)
  have hTs : T.space = L '' sphere 0 1 := hTs'.trans hT₀s
  have hr : IsRadialBase 0 T.space := by
    rw [hTs]
    refine ⟨fun ⟨x, hx, hx0⟩ ↦ ?_, ?_⟩
    · rw [hLi (hx0.trans (map_zero L).symm)] at hx
      simp at hx
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ t ht he
      rw [sub_zero, sub_zero, ← map_smul] at he
      rw [(isRadialBase_of_subset_sphere subset_rfl).2 x hx y hy t ht (by simpa using hLi he)]
  obtain ⟨q, hq, hray⟩ := exists_bijOn_cone_inter_sphere_ray (R := univ) convex_univ
    (fun _ _ _ _ ↦ mem_univ _) hT hr (subset_univ _) fun y _ hy ↦ by
      have hy' : L' y ≠ 0 := fun h ↦ hy <| by
        have hs : Function.Surjective L :=
          (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hLi
        obtain ⟨x, rfl⟩ := hs y
        rw [hl'] at h
        rw [h, map_zero]
      obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hLi y
      have hx : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ hy (by simp [h])
      exact ⟨‖x‖⁻¹, inv_pos.2 hx, hTs ▸ ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx.ne'],
        map_smul L _ x⟩⟩
  rw [univ_inter, hTs] at hq
  refine ⟨q ∘ Lc, hq.comp hLb, ?_⟩
  obtain ⟨x', hx', t, ht, he⟩ := hray {b} hbT b (by rw [openFace_singleton]; rfl)
  rw [openFace_singleton, mem_singleton_iff] at hx'
  have hn := hq.bijOn.mapsTo (⟨a, ha, hLa⟩ : b ∈ L '' sphere 0 1)
  show q (L a) = b
  rw [he, hx', mem_sphere_zero_iff_norm, norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one,
    Real.norm_of_nonneg ht.le] at hn
  rw [hLa, he, hx', hn, one_smul]

/-- A point of the open cube other than the centre is carried to the middle of the radius to a
given point of the boundary by a bijection of the cube which keeps the centre. -/
theorem exists_ball_move {c e : Fin (n + 1) → ℝ} (hc : ‖c‖ < 1) (hc0 : c ≠ 0)
    (he : e ∈ sphere 0 1) :
    ∃ g : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ,
      IsPiecewiseAffineBijOn g (plBall (n + 1)) (plBall (n + 1)) ∧
        IsPiecewiseAffineBijOn g (plSphere n) (plSphere n) ∧ g 0 = 0 ∧
        g c = (1 / 2 : ℝ) • e := by
  classical
  set s := ‖c‖ with hs
  have hs0 : 0 < s := norm_pos_iff.2 hc0
  have hy : s⁻¹ • c ∈ sphere (0 : Fin (n + 1) → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, hs, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hc0)]
  obtain ⟨ψ, hψ, hψy⟩ := exists_sphere_move hy he
  obtain ⟨q₀, hq₀⟩ := exists_bijOn_sphereModel n
  obtain ⟨T, hT, hTs⟩ : IsCompactPolyhedron (sphere (0 : Fin (n + 1) → ℝ) 1) :=
    hq₀.bijOn.image_eq ▸ GluingSpines.isCompactPolyhedron_image ⟨_, finite_properFaceComplex, rfl⟩
      hq₀.isPiecewiseAffineOn
  obtain ⟨f, hf, hval⟩ := exists_bijOn_coneOver hT
    (hTs.symm ▸ isRadialBase_of_subset_sphere subset_rfl) (isRadialBase_of_subset_sphere subset_rfl)
    (φ := ψ) (B := sphere 0 1) (by rw [hTs]; exact hψ)
  have hball : coneOver (0 : Fin (n + 1) → ℝ) (sphere 0 1) = plBall (n + 1) := by
    rw [plBall_eq_closedBall]
    simpa using coneOver_inter_sphere (R := univ) (fun _ _ _ _ ↦ mem_univ _)
      (by simp [NormedSpace.sphere_nonempty])
  rw [hTs, hball] at hf
  have hfc : f c = s • e := by
    have := hval _ (hTs.symm ▸ hy) s ⟨hs0.le, hc.le⟩
    rwa [sub_zero, zero_add, sub_zero, zero_add, smul_inv_smul₀ hs0.ne', hψy] at this
  have hf0 : f 0 = 0 := by simpa using hval _ (hTs.symm ▸ hy) 0 ⟨le_rfl, zero_le_one⟩
  have hfs : EqOn f ψ (sphere 0 1) := fun y hy ↦ by
    simpa using hval y (hTs.symm ▸ hy) 1 ⟨zero_le_one, le_rfl⟩
  -- the radial move
  obtain ⟨σ, τ, hσ, hτ, hinv, hσ0, hσn⟩ := exists_shell_chart (m := n) hs0 hc
  obtain ⟨σ', τ', hσ', -, -, hσ0', hσn'⟩ := exists_shell_chart (m := n)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  let k : ℝ := (1 - 1 / 2) / (1 - s)
  have hk : 0 < k := div_pos (by norm_num) (by linarith)
  let A : (Fin (n + 1) → ℝ) × ℝ →ᴬ[ℝ] (Fin (n + 1) → ℝ) × ℝ :=
    ((ContinuousLinearMap.fst ℝ _ ℝ).prod (k • ContinuousLinearMap.snd ℝ _ ℝ)).toContinuousAffineMap
  have hA : ∀ p, A p = (p.1, k * p.2) := fun p ↦ rfl
  have hAb : IsPiecewiseAffineBijOn A (plSphere n ×ˢ Icc 0 (1 - s))
      (plSphere n ×ˢ Icc 0 (1 - 1 / 2)) := by
    have hk' : k * (1 - s) = 1 - 1 / 2 := div_mul_cancel₀ _ (by linarith)
    refine .of_affine A ⟨fun p hp ↦ ⟨hp.1, ?_, ?_⟩, fun p _ p' _ h ↦ ?_, fun p hp ↦ ?_⟩
    · exact mul_nonneg hk.le hp.2.1
    · exact (mul_le_mul_of_nonneg_left hp.2.2 hk.le).trans hk'.le
    · rw [hA, hA, Prod.mk.injEq] at h
      exact Prod.ext h.1 (mul_left_cancel₀ hk.ne' h.2)
    · refine ⟨(p.1, p.2 / k), ⟨hp.1, div_nonneg hp.2.1 hk.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hk, mul_comm, hk']
        exact hp.2.2
      · rw [hA, mul_div_cancel₀ _ hk.ne']
  let S : (Fin (n + 1) → ℝ) →ᴬ[ℝ] (Fin (n + 1) → ℝ) :=
    (((1 / 2 : ℝ) / s) • ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).toContinuousAffineMap
  have hS : ∀ x, S x = ((1 / 2 : ℝ) / s) • x := fun x ↦ rfl
  have hSb : IsPiecewiseAffineBijOn S (closedBall 0 s) (closedBall 0 (1 / 2)) := by
    refine .of_affine S ⟨fun x hx ↦ ?_, fun x _ x' _ h ↦ ?_, fun x hx ↦
      ⟨(s / (1 / 2)) • x, ?_, ?_⟩⟩
    · rw [mem_closedBall_zero_iff] at hx ⊢
      rw [hS, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ hs0]
      linarith
    · rw [hS, hS] at h
      exact smul_right_injective _ (by positivity : (1 / 2 : ℝ) / s ≠ 0) h
    · rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc s / (1 / 2) * ‖x‖ ≤ s / (1 / 2) * (1 / 2) := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = s := div_mul_cancel₀ _ (by norm_num)
    · rw [hS, smul_smul, div_mul_div_cancel₀ hs0.ne', div_self (by norm_num), one_smul]
  have hmeet : EqOn (S : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (σ' ∘ A ∘ τ)
      (closedBall 0 s ∩ cubeShell n s) := fun x ⟨hx, hx'⟩ ↦ by
    rw [mem_closedBall_zero_iff] at hx
    have hxs : ‖x‖ = s := le_antisymm hx hx'.1
    have hy' : s⁻¹ • x ∈ plSphere n := by
      rw [plSphere_eq_sphere, mem_sphere_zero_iff_norm, norm_smul, hxs,
        Real.norm_of_nonneg (inv_nonneg.2 hs0.le), inv_mul_cancel₀ hs0.ne']
    have h0 := hinv.1 (x := (s⁻¹ • x, (0 : ℝ))) ⟨hy', le_rfl, by linarith⟩
    rw [hσ0 _ hy', smul_inv_smul₀ hs0.ne'] at h0
    simp only [Function.comp, h0, hA, mul_zero, hσ0' _ hy', smul_smul, hS, div_eq_mul_inv]
  obtain ⟨r, hr, hrS, hrσ⟩ := IsPiecewiseAffineBijOn.exists_union isClosed_closedBall
    isCompact_cubeShell.isClosed hSb (hσ'.comp (hAb.comp hτ)) hmeet (by
      rintro y ⟨hy, hy'⟩
      rw [mem_closedBall_zero_iff] at hy
      have hyn : ‖y‖ = 1 / 2 := le_antisymm hy hy'.1
      have hxn : ‖(s / (1 / 2)) • y‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hyn, div_mul_cancel₀ _ (by norm_num)]
      refine ⟨_, ⟨mem_closedBall_zero_iff.2 hxn.le, hxn.ge, hxn.le.trans hc.le⟩, ?_⟩
      rw [hS, smul_smul, div_mul_div_cancel₀ hs0.ne', div_self (by norm_num), one_smul])
  have hun : ∀ ε : ℝ, ε ≤ 1 → closedBall (0 : Fin (n + 1) → ℝ) ε ∪ cubeShell n ε = plBall (n + 1) :=
    fun ε hε ↦ by
    ext x
    simp only [plBall_eq_closedBall, mem_union, cubeShell, mem_ofPred_eq, mem_closedBall_zero_iff]
    exact ⟨fun h ↦ h.elim (fun h ↦ h.trans hε) (·.2),
      fun h ↦ (le_total ‖x‖ ε).imp id fun h' ↦ ⟨h', h⟩⟩
  rw [hun s hc.le, hun (1 / 2) (by norm_num)] at hr
  have hrs : ∀ x ∈ plBall (n + 1), (r x ∈ plSphere n ↔ x ∈ plSphere n) := fun x hx ↦ by
    rw [← hun s hc.le] at hx
    simp only [plSphere_eq_sphere, mem_sphere_zero_iff_norm]
    rcases hx with hx | hx
    · rw [mem_closedBall_zero_iff] at hx
      rw [hrS (mem_closedBall_zero_iff.2 hx), hS, norm_smul, Real.norm_of_nonneg (by positivity)]
      have : (1 / 2 : ℝ) / s * ‖x‖ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hs0]; linarith
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · rw [hrσ hx]
      have hτx := hτ.bijOn.mapsTo hx
      have hAx : A (τ x) ∈ plSphere n ×ˢ Icc 0 (1 - 1 / 2) := hAb.bijOn.mapsTo hτx
      have hnx : ‖x‖ = s + (τ x).2 := by rw [← hσn _ hτx, hinv.2 hx]
      rw [Function.comp_apply, Function.comp_apply, hσn' _ hAx, hA, hnx]
      have h1 : k * (1 - s) = 1 - 1 / 2 := div_mul_cancel₀ _ (by linarith)
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [show (τ x).2 = 1 - s by linarith]; linarith⟩
      have : k * (τ x).2 = k * (1 - s) := by linarith
      linarith [mul_left_cancel₀ hk.ne' this]
  have hfS : IsPiecewiseAffineBijOn f (plSphere n) (plSphere n) := by
    rw [plSphere_eq_sphere]; exact hψ.congr hfs
  have hrS' : IsPiecewiseAffineBijOn r (plSphere n) (plSphere n) := by
    refine ⟨hr.isPiecewiseAffineOn.mono (plSphere_subset_plBall n), fun x hx ↦
      (hrs x (plSphere_subset_plBall n hx)).2 hx, hr.bijOn.injOn.mono (plSphere_subset_plBall n),
      fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hr.bijOn.surjOn (plSphere_subset_plBall n hy)
    exact ⟨x, (hrs x hx).1 hy, rfl⟩
  refine ⟨r ∘ f, hr.comp hf, hrS'.comp hfS, ?_, ?_⟩
  · rw [Function.comp_apply, hf0, hrS (mem_closedBall_zero_iff.2 (by simp [hs0.le])), hS,
      smul_zero]
  · have hse : ‖s • e‖ = s := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 he, mul_one, Real.norm_of_nonneg hs0.le]
    rw [Function.comp_apply, hfc, hrS (mem_closedBall_zero_iff.2 hse.le), hS, smul_smul,
      div_mul_cancel₀ _ hs0.ne']

/-- The top of the boundary of the cube over a square. -/
def topPoint : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 3 → ℝ) :=
  (wallPoint 1).comp ((ContinuousAffineMap.id ℝ (Fin 2 → ℝ)).prod
    (ContinuousAffineMap.const ℝ (Fin 2 → ℝ) (1 / 2 : ℝ)))

theorem topPoint_apply (w : Fin 2 → ℝ) : topPoint w = wallPoint 1 (w, 1 / 2) := rfl

/-- The boundary of the cube is a small square on top and the cell left by it. -/
theorem exists_top_split {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ D : Set (Fin 3 → ℝ), IsPLCell 1 D (topPoint '' sphere 0 ε) ∧
      IsPLCell 1 (topPoint '' closedBall 0 ε) (topPoint '' sphere 0 ε) ∧
      D ∪ topPoint '' closedBall 0 ε = sphere 0 1 ∧
      D ∩ topPoint '' closedBall 0 ε = topPoint '' sphere 0 ε ∧ IsClosed D ∧
      wallPoint 1 (0, 0) ∈ D ∧ wallPoint 1 (0, 0) ∉ topPoint '' sphere 0 ε := by
  set cup := wallPoint 1 '' (plBall 2 ×ˢ {0} ∪ plSphere 1 ×ˢ Icc 0 (1 / 2)) with hcup
  have hi : Function.Injective topPoint := fun x y h ↦ by
    simpa using congrArg Prod.fst (wallPoint_injective h)
  have hrim : wallPoint 1 '' (plSphere 1 ×ˢ {1 / 2}) = topPoint '' plSphere 1 := by
    rw [prod_singleton, image_image]
    rfl
  have hmeet : cup ∩ topPoint '' plBall 2 ⊆ topPoint '' plSphere 1 := by
    rintro _ ⟨⟨p, hp, he⟩, w, hw, rfl⟩
    obtain rfl : p = (w, 1 / 2) := wallPoint_injective (he.trans (topPoint_apply w))
    rcases hp with ⟨-, h⟩ | ⟨h, -⟩
    · simp at h
    · exact ⟨w, h, rfl⟩
  have hD := exists_cell_cap_shell (hrim ▸ isPLCell_cup 1) hi.injOn hmeet hε hε1
  have hsmall : IsPLCell 1 (topPoint '' closedBall 0 ε) (topPoint '' sphere 0 ε) := by
    let a : (Fin 2 → ℝ) →ᴬ[ℝ] (Fin 2 → ℝ) :=
      (ε • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).toContinuousAffineMap
    have ha : ∀ x, a x = ε • x := fun x ↦ rfl
    have h1 : a '' closedBall 0 1 = closedBall 0 ε := by
      show (fun x ↦ ε • x) '' closedBall 0 1 = _
      rw [image_smul, _root_.smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_of_nonneg hε.le,
        mul_one]
    have h2 : a '' sphere 0 1 = sphere 0 ε := by
      show (fun x ↦ ε • x) '' sphere 0 1 = _
      rw [image_smul, smul_sphere' hε.ne', smul_zero, Real.norm_of_nonneg hε.le, mul_one]
    refine ⟨topPoint.comp a, ?_, ?_⟩
    · rw [plBall_eq_closedBall, ← h1, ← image_comp]
      exact .of_affine _ ((hi.comp (smul_right_injective _ hε.ne')).injOn.bijOn_image)
    · rw [plSphere_eq_sphere, ← h2, ← image_comp]
      rfl
  refine ⟨_, hD, hsmall, ?_, ?_, hD.isCompact.isClosed, .inl ⟨(0, 0), .inl ⟨?_, mem_singleton _⟩, rfl⟩, ?_⟩
  · rw [union_assoc, ← image_union, ← plSphere_eq_sphere, ← wallPoint_image_union, union_comm]
    congr 1
    have : cubeShell 1 ε ∪ closedBall 0 ε = plBall 2 := by
      ext x
      simp only [plBall_eq_closedBall, mem_union, cubeShell, mem_ofPred_eq,
        mem_closedBall_zero_iff]
      exact ⟨fun h ↦ h.elim (·.2) fun h ↦ h.trans hε1.le,
        fun h ↦ (le_total ‖x‖ ε).symm.imp (fun h' ↦ ⟨h', h⟩) id⟩
    rw [this, prod_singleton, image_image]
    rfl
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, w, hw, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      rcases hx with hx | ⟨u, hu, he⟩
      · obtain ⟨u, hu, he⟩ := hmeet ⟨hx, w, by
          rw [plBall_eq_closedBall, mem_closedBall_zero_iff]; linarith, rfl⟩
        rw [hi he, plSphere_eq_sphere, mem_sphere_zero_iff_norm] at hu
        linarith
      · rw [hi he] at hu
        exact ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm hw hu.1), rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hn := mem_sphere_zero_iff_norm.1 hw
      exact ⟨.inr ⟨w, ⟨hn.ge, hn.le.trans hε1.le⟩, rfl⟩, w, sphere_subset_closedBall hw, rfl⟩
  · simp [plBall]
  · rintro ⟨w, -, he⟩
    simpa using congrArg Prod.snd (wallPoint_injective he)

/-- Any ordered triple of points of the boundary of the cube of `ℝ³` goes to any other. -/
theorem exists_sphere_three {f g : Fin 3 → Fin 3 → ℝ} (hf : Function.Injective f)
    (hfs : ∀ i, f i ∈ sphere 0 1) (hg : Function.Injective g) (hgs : ∀ i, g i ∈ sphere 0 1) :
    ∃ h : (Fin 3 → ℝ) → Fin 3 → ℝ, IsPiecewiseAffineBijOn h (sphere 0 1) (sphere 0 1) ∧
      ∀ i, h (f i) = g i := by
  classical
  obtain ⟨D₀, hD₀, hT₀, hun₀, hint₀, hcl₀, hb₀, hb₀'⟩ :=
    exists_top_split (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  obtain ⟨j₀, hj₀⟩ := hD₀
  have hball : IsPLCell 1 (plBall 2) (plSphere 1) :=
    ⟨id, ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _, bijOn_id _⟩,
      image_id _⟩
  obtain ⟨J, hJ, hJR, hJ0⟩ := hball.exists_extend ⟨j₀, hj₀⟩ (φ := j₀) (x₀ := 0)
    ⟨hj₀.1.isPiecewiseAffineOn.mono (plSphere_subset_plBall 1),
      hj₀.2 ▸ (hj₀.1.bijOn.injOn.mono (plSphere_subset_plBall 1)).bijOn_image⟩
    (zero_mem_plBall_sdiff 1).1 (zero_mem_plBall_sdiff 1).2 hb₀ hb₀'
  let e : Fin 2 → ℝ := fun _ ↦ 1
  have he : e ∈ sphere (0 : Fin 2 → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]
  have htop : topPoint 0 ∈ sphere (0 : Fin 3 → ℝ) 1 :=
    hun₀ ▸ Or.inr (mem_image_of_mem _ (mem_closedBall_self (by norm_num)))
  suffices key : ∀ f : Fin 3 → Fin 3 → ℝ, Function.Injective f → (∀ i, f i ∈ sphere 0 1) →
      ∃ h : (Fin 3 → ℝ) → Fin 3 → ℝ, IsPiecewiseAffineBijOn h (sphere 0 1) (sphere 0 1) ∧
        ∀ i, h (f i) = ![topPoint 0, wallPoint 1 (0, 0), J ((1 / 2 : ℝ) • e)] i by
    obtain ⟨a, ha, haf⟩ := key f hf hfs
    obtain ⟨b, hb, hbg⟩ := key g hg hgs
    obtain ⟨T, hT, hTs⟩ : IsCompactPolyhedron (sphere (0 : Fin 3 → ℝ) 1) := by
      obtain ⟨q, hq⟩ := exists_bijOn_sphereModel 2
      exact hq.bijOn.image_eq ▸ GluingSpines.isCompactPolyhedron_image
        ⟨_, finite_properFaceComplex, rfl⟩ hq.isPiecewiseAffineOn
    obtain ⟨k, hk, hik⟩ := exists_symm_space hT (f := b) (t := sphere (0 : Fin 3 → ℝ) 1)
      (by rw [hTs]; exact hb)
    rw [hTs] at hk hik
    exact ⟨k ∘ a, hk.comp ha, fun i ↦ by
      rw [Function.comp_apply, haf, ← hbg, hik.1 (hgs i)]⟩
  intro f hf hfs
  obtain ⟨q, hq, hq0⟩ := exists_sphere_move (hfs 0) htop
  have hne : ∀ i, i ≠ 0 → q (f i) ≠ topPoint 0 := fun i hi h ↦
    hi (hf (hq.bijOn.injOn (hfs i) (hfs 0) (h.trans hq0.symm)))
  -- a square on top which misses the other two points
  have hclose : ∀ p, p ≠ topPoint 0 → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      p ∉ topPoint '' closedBall 0 ε := fun p hp ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 topPoint.continuous.continuousAt
      (dist p (topPoint 0)) (dist_pos.2 hp)
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall] at hw
    exact lt_irrefl _ (hball (lt_of_le_of_lt hw hε.2))
  obtain ⟨ε, ⟨h1, h2⟩, hε, hε1⟩ := (((hclose _ (hne 1 (by decide))).and
    (hclose _ (hne 2 (by decide)))).and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  obtain ⟨D, hD, hT, hun, hint, hcl, -, -⟩ := exists_top_split hε hε1
  have hmem : ∀ i, q (f i) ∉ topPoint '' closedBall 0 ε →
      q (f i) ∈ D ∧ q (f i) ∉ topPoint '' sphere 0 ε := fun i hi ↦
    ⟨((hun.symm ▸ hq.bijOn.mapsTo (hfs i) : q (f i) ∈ D ∪ _)).resolve_right hi,
      fun h ↦ hi (image_mono sphere_subset_closedBall h)⟩
  obtain ⟨j, p, hj, hp, hpj, hjs, hps⟩ := hD.exists_chart
  obtain ⟨P, hP, hPR, hP1⟩ := hD.exists_extend hball hps (hmem 1 h1).1 (hmem 1 h1).2
    (zero_mem_plBall_sdiff 1).1 (zero_mem_plBall_sdiff 1).2
  have hcball := hP.bijOn.mapsTo (hmem 2 h2).1
  have hcs : P (q (f 2)) ∉ plSphere 1 := fun h ↦ by
    obtain ⟨x, hx, hxe⟩ := hps.bijOn.surjOn h
    exact (hmem 2 h2).2 (hP.bijOn.injOn (hD.subset hx) (hmem 2 h2).1 ((hPR hx).trans hxe) ▸ hx)
  obtain ⟨G, hG, hGS, hG0, hGc⟩ := exists_ball_move (c := P (q (f 2))) (e := e)
    (lt_of_le_of_ne (by rwa [plBall_eq_closedBall, mem_closedBall_zero_iff] at hcball)
      fun h ↦ hcs (by rw [plSphere_eq_sphere]; exact mem_sphere_zero_iff_norm.2 h))
    (fun h ↦ (show (2 : Fin 3) ≠ 1 by decide) (hf (hq.bijOn.injOn (hfs 2) (hfs 1)
      (hP.bijOn.injOn (hmem 2 h2).1 (hmem 1 h1).1 (h.trans hP1.symm))))) he
  have hH : IsPiecewiseAffineBijOn (J ∘ G ∘ P) D D₀ := hJ.comp (hG.comp hP)
  have hHR : IsPiecewiseAffineBijOn (J ∘ G ∘ P) (topPoint '' sphere 0 ε)
      (topPoint '' sphere 0 (1 / 2)) := by
    refine IsPiecewiseAffineBijOn.comp (t := plSphere 1) ?_ ?_
    · refine IsPiecewiseAffineBijOn.congr ?_ hJR
      exact ⟨hj₀.1.isPiecewiseAffineOn.mono (plSphere_subset_plBall 1),
        hj₀.2 ▸ (hj₀.1.bijOn.injOn.mono (plSphere_subset_plBall 1)).bijOn_image⟩
    · exact hGS.comp (hps.congr hPR)
  have hc0 : ∀ {r : ℝ}, 0 < r → topPoint 0 ∈ topPoint '' closedBall (0 : Fin 2 → ℝ) r ∧
      topPoint 0 ∉ topPoint '' sphere (0 : Fin 2 → ℝ) r := fun {r} hr ↦
    ⟨mem_image_of_mem _ (mem_closedBall_self hr.le), fun ⟨w, hw, he⟩ ↦ by
      obtain rfl : w = 0 := congrArg Prod.fst (wallPoint_injective he)
      simp at hw
      linarith⟩
  obtain ⟨U, hU, hUR, hU0⟩ := hT.exists_extend hT₀ hHR (hc0 hε).1 (hc0 hε).2
    (hc0 (by norm_num : (0 : ℝ) < 1 / 2)).1 (hc0 (by norm_num : (0 : ℝ) < 1 / 2)).2
  obtain ⟨k, hk, hkD, hkT⟩ := IsPiecewiseAffineBijOn.exists_union hcl hT.isCompact.isClosed hH hU
    (by rw [hint]; exact fun x hx ↦ (hUR hx).symm)
    (by rw [hint₀, hint]; exact hHR.bijOn.surjOn)
  rw [hun, hun₀] at hk
  refine ⟨k ∘ q, hk.comp hq, fun i ↦ ?_⟩
  fin_cases i
  · show k (q (f 0)) = topPoint 0
    rw [hq0, hkT (hc0 hε).1, hU0]
  · show k (q (f 1)) = wallPoint 1 (0, 0)
    rw [hkD (hmem 1 h1).1, Function.comp_apply, Function.comp_apply, hP1, hG0, hJ0]
  · show k (q (f 2)) = J ((1 / 2 : ℝ) • e)
    rw [hkD (hmem 2 h2).1, Function.comp_apply, Function.comp_apply, hGc]

end HandleCalculus
