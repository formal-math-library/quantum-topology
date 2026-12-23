/-
General position with respect to the open book of the torus knot of type (4, 3).
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.UnknotComplement.GeneralPosition
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.OpenBook
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.PagePush

/-!
# Every skein of the complement lies in the thickened twice-punctured disc

A framed link of the complement of the knot is moved off the circle `w z̄ = -1/2`, which meets the
knot in one point, and then off the page `w z̄ ≤ 0`.

## Main results

* `ConjectureProofs.DAHA.surjective_map_of_forall_exists_core_family`.
* `ConjectureProofs.DAHA.surjective_map_bookMap`.
-/

open Set Function Metric Knot.SphereTube Manifold3.UnknotSurgery Skein
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M'] [BoundarylessManifold I' M']

/-- A map onto an open set into which the cores of every family of bands are carried by an ambient
family induces a surjection of skein modules. -/
theorem surjective_map_of_forall_exists_core_family {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j)
    (hmove : ∀ {n : ℕ} (b : Fin n → ℝ × ℝ → M'), IsBandFamily I' b → ∃ F G : ℝ → M' → M',
      ContMDiff (𝓘(ℝ, ℝ).prod I') I' ∞ (fun p : ℝ × M' => F p.1 p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ContMDiff I' I' ∞ (G u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, G u (F u x) = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, F u (G u y) = y) ∧ (∀ x, F 0 x = x) ∧
      ∀ i s, F 1 (b i (s, 0)) ∈ range j)
    (R : Type*) [CommRing R] (A : Rˣ) : Surjective (SkeinModule.map o o' R A j) := by
  have hbij : ∀ x, Bijective (mfderiv I I' j x) := fun x =>
    ⟨injective_mfderiv_of_preservesAt (ho x), surjective_mfderiv_of_preservesAt (ho x)⟩
  have hopen : IsOpen (range j) :=
    IsLocalDiffeomorph.isOpen_range fun x =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hj y) (hbij x)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← SkeinModule.span_range_mk o' R A,
    Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set M') = bandSet b := hL
  obtain ⟨F, G, hF, hG, hGF, hFG, hF0, hFb⟩ := hmove b hb
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF1 : ContMDiff I' I' ∞ (F 1) := hF.comp (contMDiff_const.prodMk contMDiff_id)
  have hc : IsBandFamily I' fun i p => F 1 (b i p) :=
    hb.comp_of_injOn hF1 (LeftInverse.injective (hGF 1 h1)).injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hF1.mdifferentiableAt (by simp))
        ((hG 1 h1).mdifferentiableAt (by simp)) (hGF 1 h1))
      fun _ _ => BoundarylessManifold.isInteriorPoint
  let L₁ : FramedLink I' M' := ⟨bandSet fun i p => F 1 (b i p), n, _, hc, rfl⟩
  have h01 : L.BandIsotopic L₁ := by
    refine FramedLink.bandIsotopic_of_inverse_families (L := L) F G hF hG hGF hFG ?_ ?_
    · rw [(funext hF0 : F 0 = id), image_id]
    · rw [hL]
      exact bandSet_comp (F 1) b
  obtain ⟨w, hw, hw1, hwU⟩ := hc.exists_pos_forall_thinBand_mem hopen hFb
  let L₂ : FramedLink I' M' :=
    ⟨bandSet (thinBand w fun i p => F 1 (b i p)), n, _, hc.thinBand hw hw1, rfl⟩
  have h12 : L₁.BandIsotopic L₂ := FramedLink.bandIsotopic_thinBand hc hw hw1 rfl rfl
  have : T2Space M := T2Space.of_injective_continuous hinj hj.continuous
  obtain ⟨K, hK⟩ := (hc.thinBand hw hw1).exists_framedLink_image_eq hj hinj hbij (by
    rintro _ ⟨i, s, t, ht, rfl⟩
    exact hwU i s t ht)
  refine ⟨SkeinModule.mk o R A K, ?_⟩
  rw [SkeinModule.map_mk_of_coe_eq hj hinj ho (L' := L₂) hK.symm]
  exact (SkeinModule.mk_eq_of_isotopic o' R A
    (Relation.EqvGen.trans _ _ _ h01.isotopic h12.isotopic)).symm

end Criterion

/-- The unit sphere of four-space. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The Euclidean four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The complement of the knot and of the circle `w z̄ = -1/2`, in the complement of the knot. -/
def offCircle : TopologicalSpace.Opens knot43.complement :=
  ⟨{x | pageRatio ((x : S3) : E4) ≠ -1 / 2},
    isOpen_ne_fun (by
      simp only [pageRatio]
      have hc : Continuous fun x : knot43.complement => ((x : S3) : E4) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact (contDiff_wCoord.continuous.comp hc).mul
        (Complex.continuous_conj.comp (contDiff_zCoord.continuous.comp hc))) continuous_const⟩

/-- The parametrised neighbourhood of the circle `w z̄ = -1/2`. -/
def circleTube (p : ℝ × ℂ) : S3 := tube 1 0 (p.1 + π, -1 + p.2)

/-- The circle is the axis of its parametrised neighbourhood. -/
theorem exists_circleTube_eq {x : S3} (hx : pageRatio (x : E4) = -1 / 2) :
    ∃ θ ∈ Ico 0 (2 * π), circleTube (θ, 0) = x := by
  set z := zCoord (x : E4)
  set w := wCoord (x : E4)
  have hs := norm_sq_coords x
  have hn : ‖w‖ * ‖z‖ = 1 / 2 := by
    have h := congrArg norm hx
    rw [pageRatio, norm_mul, Complex.norm_conj] at h
    rw [h]
    norm_num
  have hzw : ‖z‖ = ‖w‖ := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  have hz : ‖z‖ = (√2)⁻¹ := by
    rw [← Real.sqrt_inv, eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)]
    rw [← hzw] at hn
    linarith
  have hw : w = -z := by
    have hz0 : conj z ≠ 0 := by
      intro h
      rw [pageRatio, h, mul_zero] at hx
      norm_num at hx
    refine mul_right_cancel₀ hz0 (hx.trans ?_)
    rw [neg_mul, Complex.mul_conj', hz, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  refine ⟨toIcoMod Real.two_pi_pos 0 (z.arg - π),
    by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 _, Subtype.ext ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, toIcoMod Real.two_pi_pos 0 (z.arg - π) + π = z.arg + k * (2 * π) :=
    ⟨-toIcoDiv Real.two_pi_pos 0 (z.arg - π), by
      rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
  rw [← ofCoords_zCoord_wCoord (x : E4)]
  show tubeFun 1 _ = _
  rw [← ofCoords_zCoord_wCoord (tubeFun 1 _), zCoord_tubeFun, wCoord_tubeFun, twist, rho]
  have he : Complex.exp (((z.arg + k * (2 * π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((z.arg : ℂ) * Complex.I) := by
    rw [show (((z.arg + k * (2 * π) : ℝ) : ℂ) * Complex.I) =
      (z.arg : ℂ) * Complex.I + (k : ℂ) * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hzz := Complex.norm_mul_exp_arg_mul_I z
  simp only [add_zero, norm_neg, norm_one, hk]
  rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, ← hz, Int.cast_one, one_mul, he, hzz,
    ← mul_assoc, hzz, mul_neg_one]
  exact congrArg (ofCoords z) hw.symm

/-- The base point of the circle lies on the knot. -/
theorem circleTube_zero_mem : circleTube (0, 0) ∈ knot43.carrier := by
  rw [mem_carrier_knot43_iff]
  show ‖zCoord (tubeFun 1 _)‖ = ‖wCoord (tubeFun 1 _)‖ ∧
    phase (zCoord (tubeFun 1 _)) ^ 4 = phase (wCoord (tubeFun 1 _)) ^ 3
  rw [zCoord_tubeFun, wCoord_tubeFun, twist, phase_real_mul (inv_pos.2 (rho_pos _)),
    phase_real_mul (inv_pos.2 (rho_pos _))]
  simp [phase]
  norm_num

/-- A family of bands of the complement is moved so that its cores miss the circle. -/
theorem exists_family_core_mem_offCircle {n : ℕ} (b : Fin n → ℝ × ℝ → knot43.complement)
    (hb : IsBandFamily (𝓡 3) b) :
    ∃ F G : ℝ → knot43.complement → knot43.complement,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × knot43.complement => F p.1 p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ContMDiff (𝓡 3) (𝓡 3) ∞ (G u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, G u (F u x) = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, F u (G u y) = y) ∧ (∀ x, F 0 x = x) ∧
      ∀ i s, F 1 (b i (s, 0)) ∈ offCircle := by
  have hπ := Real.two_pi_pos
  set c : Fin n → ℝ → S3 := fun i s => (b i (s, 0) : S3)
  have hcs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) := fun i =>
    (contMDiff_subtype_val.comp (hb.1 i)).comp (contMDiff_id.prodMk_space contMDiff_const)
  set Γ : Set S3 := ⋃ i, c i '' Icc 0 1 with hΓ_def
  have hΓ : IsCompact Γ := isCompact_iUnion fun i => isCompact_Icc.image (hcs i).continuous
  have hcΓ : ∀ i s, c i s ∈ Γ := fun i s => mem_iUnion.2 ⟨i, Int.fract s,
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, by
      have h := hb.apply_add_int i (Int.fract s) 0 ⌊s⌋
      rw [Int.fract_add_floor] at h
      exact congrArg Subtype.val h.symm⟩
  have hΓK : ∀ x ∈ Γ, x ∈ knot43.complement := fun x hx => by
    obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hx
    exact (b i (s, 0)).2
  -- near the knot the circle misses the cores
  have hq : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ circleTube :=
    ((tube 1).contMDiff_self 0).comp
      ((contDiff_fst.add contDiff_const).prodMk (contDiff_const.add contDiff_snd)).contMDiff
  have hax : Continuous fun θ : ℝ => circleTube (θ, 0) :=
    hq.continuous.comp (continuous_id.prodMk continuous_const)
  have hper : ∀ θ, circleTube (θ + 2 * π, 0) = circleTube (θ, 0) := fun θ => by
    rw [circleTube, show θ + 2 * π + π = θ + π + 2 * π by ring, (tube 1).periodic, circleTube]
  have h0 : (0 : ℝ) ∈ (fun θ => circleTube (θ, 0)) ⁻¹' Γᶜ := fun h =>
    hΓK _ h circleTube_zero_mem
  obtain ⟨ε, hε, hεΓ⟩ := Metric.isOpen_iff.1 (hΓ.isClosed.isOpen_compl.preimage hax) 0 h0
  set δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  set K₀ : Set S3 := (fun θ => circleTube (θ, 0)) '' Icc (-δ) δ
  have hK₀ : Disjoint K₀ Γ := by
    refine disjoint_left.2 fun x ⟨θ, hθ, hx⟩ hx' => hεΓ (?_ : θ ∈ ball 0 ε) (hx.symm ▸ hx')
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2]
  set W : Set (ℝ × ℂ) := Ioo 0 (2 * π) ×ˢ univ ∩ circleTube ⁻¹' knot43.complement
  have hW : IsOpen W :=
    (isOpen_Ioo.prod isOpen_univ).inter (knot43.complement.isOpen.preimage hq.continuous)
  set L : Set (ℝ × ℂ) := Icc δ (2 * π - δ) ×ˢ {0}
  have hinjI : InjOn circleTube (Ioo 0 (2 * π) ×ˢ univ) := by
    rintro ⟨θ, ζ⟩ ⟨hθ, -⟩ ⟨θ', ζ'⟩ ⟨hθ', -⟩ e
    obtain ⟨-, hw, k, hk⟩ := (tube 1).injective e
    obtain ⟨h1, h2⟩ := hθ
    obtain ⟨h3, h4⟩ := hθ'
    simp only at h1 h2 h3 h4
    have hk0 : k = 0 := by
      have h5 : (k : ℝ) < 1 := by nlinarith
      have h6 : (-1 : ℝ) < k := by nlinarith
      have h5' : k < 1 := by exact_mod_cast h5
      have h6' : -1 < k := by exact_mod_cast h6
      omega
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    exact Prod.ext (by linarith) (add_left_cancel hw)
  have hLW : L ⊆ W := by
    rintro ⟨θ, ζ⟩ ⟨hθ, rfl : ζ = 0⟩
    have hmem : θ ∈ Ioo 0 (2 * π) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine ⟨⟨hmem, mem_univ _⟩, fun hK => ?_⟩
    -- only the base point of the circle is on the knot
    obtain ⟨hn, hp⟩ := (mem_carrier_knot43_iff _).1 hK
    simp only [circleTube, show ∀ p, ((tube 1) 0 p : E4) = tubeFun 1 p from fun _ => rfl,
      zCoord_tubeFun, wCoord_tubeFun, twist, phase_real_mul (inv_pos.2 (rho_pos _))] at hp
    simp [phase, Complex.norm_exp] at hp
    have he : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      have hne := Complex.exp_ne_zero (((θ + π : ℝ) : ℂ) * Complex.I)
      have h7 : Complex.exp (((θ + π : ℝ) : ℂ) * Complex.I) = -1 :=
        mul_left_cancel₀ (pow_ne_zero 3 hne) (by push_cast at hp ⊢; linear_combination hp)
      push_cast at h7
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I] at h7
      linear_combination -h7
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 he
    have hk' : θ = k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    obtain ⟨h1, h2⟩ := hmem
    rw [hk'] at h1 h2
    have h5 : 0 < k := by exact_mod_cast (pos_of_mul_pos_left h1 hπ.le : (0 : ℝ) < k)
    have h6 : k < 1 := by exact_mod_cast (lt_of_mul_lt_mul_right (by linarith) hπ.le : (k : ℝ) < 1)
    omega
  obtain ⟨T, hT, hT0, hTfix, hToff⟩ := Manifold.exists_push_avoid (I := 𝓡 3) (P := ℝ × ℂ)
    (by rw [Manifold3.finrank_real_prod_complex]; norm_num) hW
    (q := circleTube) (fun z _ => by
      have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun p : ℝ × ℂ => p + (π, -1)) z :=
        Diffeomorph.isLocalDiffeomorph
          { toEquiv := Equiv.addRight ((π : ℝ), (-1 : ℂ))
            contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
            contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff } z
      refine (h2.comp _ _
        ((tube 1).isLocalDiffeomorphAt_self 0 (z + (π, -1)))).congr_of_eventuallyEq ?_
      exact Filter.Eventually.of_forall fun p => by
        show circleTube p = tube 1 0 (p + (π, -1))
        rw [circleTube, Prod.add_def, add_comm p.2])
    (hinjI.mono inter_subset_left) (L := L) (isCompact_Icc.prod isCompact_singleton) hLW
    (σ := fun t => (t, 0)) (contDiff_id.prodMk contDiff_const)
    (by rintro ⟨t, w⟩ ⟨-, rfl⟩; exact ⟨t, rfl⟩)
    (ι := Fin n) hΓ.isClosed (c := c) (D := fun _ => univ) (fun _ => isOpen_univ)
    (fun i => (hcs i).contMDiffOn) (fun x hx => by
      obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hx.1
      exact mem_iUnion.2 ⟨i, s, trivial, rfl⟩)
    (K := K₀) (isCompact_Icc.image hax) hK₀
  -- restricted to the complement
  have hfix : ∀ x ∈ knot43.carrier, ∀ t, T t x = x := fun x hx t => hTfix x
    (fun ⟨z, hz, he⟩ => hz.2 (he ▸ hx)) t
  have hmap : ∀ t (x : knot43.complement), T t x ∈ knot43.complement := fun t x h =>
    x.2 ((T t).injective (hfix _ h t) ▸ h)
  have hmap' : ∀ t (x : knot43.complement), (T t).symm x ∈ knot43.complement := fun t x h =>
    x.2 (by rwa [← (T t).apply_symm_apply (x : S3), hfix _ h t])
  refine ⟨fun t x => ⟨(T t).symm x, hmap' t x⟩, fun t x => ⟨T t x, hmap t x⟩, ?_, fun t _ => ?_,
    fun t _ x => Subtype.ext ((T t).apply_symm_apply _),
    fun t _ x => Subtype.ext ((T t).symm_apply_apply _), fun x => Subtype.ext ?_, fun i s h => ?_⟩
  · refine (ContMDiff.subtypeVal_comp_iff _ _).1 fun p => ?_
    exact ContMDiffAt.comp (g := fun q : ℝ × S3 => (T q.1).symm q.2)
      (f := fun q : ℝ × knot43.complement => (q.1, (q.2 : S3))) p
      (Manifold.contMDiffAt_symm_family hT BoundarylessManifold.isInteriorPoint)
      ((contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)) p)
  · exact (ContMDiff.subtypeVal_comp_iff _ _).1 ((T t).contMDiff.comp contMDiff_subtype_val)
  · show (T 0).symm x = x
    rw [hT0]
    rfl
  · obtain ⟨θ, hθ, hθx⟩ := exists_circleTube_eq (x := (T 1).symm (c i s)) h
    have hc1 : T 1 (circleTube (θ, 0)) = c i s := by rw [hθx, (T 1).apply_symm_apply]
    refine hToff (circleTube (θ, 0)) ?_ (hc1 ▸ hcΓ i s)
    rcases le_or_gt δ θ with h1 | h1
    · rcases le_or_gt θ (2 * π - δ) with h2 | h2
      · exact Or.inl ⟨(θ, 0), ⟨⟨h1, h2⟩, rfl⟩, rfl⟩
      · refine Or.inr ⟨θ - 2 * π, ⟨by linarith, by linarith [hθ.2]⟩, ?_⟩
        show circleTube (θ - 2 * π, 0) = _
        rw [← hper (θ - 2 * π), sub_add_cancel]
    · exact Or.inr ⟨θ, ⟨by linarith [hθ.1], h1.le⟩, rfl⟩

/-- The push of parameter `s` of the complement of the knot and the circle. -/
theorem exists_family_image_slit {K : Set offCircle} (hK : IsCompact K) :
    ∃ F G : ℝ → offCircle → offCircle,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × offCircle => F p.1 p.2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ContMDiff (𝓡 3) (𝓡 3) ∞ (G u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, G u (F u x) = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y, F u (G u y) = y) ∧ (∀ x, F 0 x = x) ∧
      ∀ x ∈ F 1 '' K, pageRatio (((x : knot43.complement) : S3) : E4) ∈ Complex.slitPlane := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set v : offCircle → E4 := fun x => (((x : knot43.complement) : S3) : E4)
  have hvs : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ v :=
    (contMDiff_coe_sphere (n := 3)).comp (contMDiff_subtype_val.comp contMDiff_subtype_val)
  have hn : ∀ x, ‖v x‖ = 1 := fun x => norm_coe_S3 _
  -- the parameter
  obtain ⟨s₀, hs0, hs1, hs⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ < 1 ∧ ∀ x ∈ K, (pageRatio (v x)).im ≠ 0 ∨
      -s₀ / (1 + s₀ ^ 2) < (pageRatio (v x)).re := by
    have hg : Continuous fun x => pageRatio (v x) :=
      (contDiff_wCoord.continuous.comp hvs.continuous).mul
        (Complex.continuous_conj.comp (contDiff_zCoord.continuous.comp hvs.continuous))
    set S := K ∩ {x | (pageRatio (v x)).im = 0}
    have hS : IsCompact S :=
      hK.inter_right (isClosed_eq (Complex.continuous_im.comp hg) continuous_const)
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, fun x hx => Or.inl fun h =>
        (he ▸ (⟨hx, h⟩ : x ∈ S) : x ∈ (∅ : Set offCircle))⟩
    obtain ⟨x₀, ⟨-, hx₀⟩, hmin⟩ :=
      hS.exists_isMinOn hne (Complex.continuous_re.comp hg).continuousOn
    have hgt : -1 / 2 < (pageRatio (v x₀)).re := by
      have h1 := (Complex.abs_re_le_norm (pageRatio (v x₀))).trans (norm_pageRatio_le (hn x₀))
      refine lt_of_le_of_ne (by linarith [(abs_le.1 h1).1]) fun e => x₀.2 ?_
      exact Complex.ext (e.symm.trans (by norm_num)) (hx₀.trans (by norm_num))
    set ε := min 1 ((pageRatio (v x₀)).re + 1 / 2)
    have hε : 0 < ε := lt_min one_pos (by linarith)
    refine ⟨1 - ε, by linarith [min_le_left 1 ((pageRatio (v x₀)).re + 1 / 2)], by linarith,
      fun x hx => ?_⟩
    refine (ne_or_eq (pageRatio (v x)).im 0).imp_right fun h => ?_
    have h3 : (pageRatio (v x₀)).re ≤ (pageRatio (v x)).re := hmin ⟨hx, h⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [min_le_left 1 ((pageRatio (v x₀)).re + 1 / 2),
      min_le_right 1 ((pageRatio (v x₀)).re + 1 / 2)]
  set σ : ℝ → ℝ := fun u => s₀ * Real.sin (π / 2 * u)
  have hσ : ∀ u, |σ u| < 1 := fun u => by
    rw [abs_mul, abs_of_nonneg hs0]
    nlinarith [Real.abs_sin_le_one (π / 2 * u), abs_nonneg (Real.sin (π / 2 * u))]
  have hpush : ∀ u (x : offCircle), ∃ y : offCircle, v y = pushVec (σ u) (v x) := fun u x => by
    refine ⟨⟨⟨⟨pushVec (σ u) (v x), by simpa using norm_pushVec (hσ u) (hn x)⟩, fun h =>
      x.1.2 ((mem_carrier_knot43_iff _).2
        ((pushVec_knot_iff (hσ u) (hn x)).1 ((mem_carrier_knot43_iff _).1 h)))⟩,
      fun h => x.2 ((pageRatio_pushVec_eq_iff (hσ u) (hn x)).1 h)⟩, rfl⟩
  have hpull : ∀ u (x : offCircle), ∃ y : offCircle, v y = pullVec (σ u) (v x) := fun u x => by
    have hm := norm_pullVec (hσ u) (hn x)
    have he := pushVec_pullVec (hσ u) (hn x)
    refine ⟨⟨⟨⟨pullVec (σ u) (v x), by simpa using hm⟩, fun h =>
      x.1.2 ((mem_carrier_knot43_iff _).2 ?_)⟩, fun h => x.2 ?_⟩, rfl⟩
    · have h' := (pushVec_knot_iff (hσ u) hm).2 ((mem_carrier_knot43_iff _).1 h)
      rwa [he] at h'
    · have h' := (pageRatio_pushVec_eq_iff (hσ u) hm).2 h
      rwa [he] at h'
  choose F hF using hpush
  choose G hG using hpull
  have hv : Injective v := fun x y h => Subtype.ext (Subtype.ext (Subtype.ext h))
  refine ⟨F, G, (ContMDiff.subtypeVal_comp_iff _ _).1 ((ContMDiff.subtypeVal_comp_iff _ _).1 ?_),
    fun u _ => (ContMDiff.subtypeVal_comp_iff _ _).1 ((ContMDiff.subtypeVal_comp_iff _ _).1 ?_),
    fun u _ x => hv (by rw [hG, hF, pullVec_pushVec (hσ u) (hn x)]),
    fun u _ y => hv (by rw [hF, hG, pushVec_pullVec (hσ u) (hn y)]),
    fun x => hv (by
      rw [hF, show σ 0 = 0 by simp [σ]]
      simp [pushVec, pushPhase, mixVec, mixScale, phase, scaleVec_one, ofCoords_zCoord_wCoord,
        ← Manifold3.UnknotSurgery.norm_sq_eq, hn]), ?_⟩
  · have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E4) ∞ fun q : ℝ × offCircle => v (F q.1 q.2) := by
      rw [show (fun q : ℝ × offCircle => v (F q.1 q.2)) = (fun q : ℝ × E4 => pushVec q.1 q.2) ∘
        fun q : ℝ × offCircle => (σ q.1, v q.2) from funext fun q => hF q.1 q.2]
      exact fun p => (contDiffAt_pushVec (hσ p.1) (hn p.2)).contMDiffAt.comp p
        ((((contDiff_const.mul (Real.contDiff_sin.comp
          (contDiff_const.mul contDiff_id))).contMDiff.comp
          contMDiff_fst).prodMk_space (hvs.comp contMDiff_snd)) p)
    exact h.codRestrict_sphere fun q => ((F q.1 q.2 : knot43.complement) : S3).2
  · have h : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ fun x => v (G u x) := by
      rw [show (fun x => v (G u x)) = (fun q : ℝ × E4 => pullVec q.1 q.2) ∘
        fun x : offCircle => (σ u, v x) from funext fun x => hG u x]
      exact fun x => (contDiffAt_pullVec (hσ u) (hn x)).contMDiffAt.comp x
        ((contMDiff_const.prodMk_space hvs) x)
    exact h.codRestrict_sphere fun x => ((G u x : knot43.complement) : S3).2
  · rintro _ ⟨x, hx, rfl⟩
    show pageRatio (v (F 1 x)) ∈ _
    rw [hF]
    refine mem_slitPlane_of_gt (hσ 1) (hn x) ?_
    simpa [σ] using hs x hx

/-- **Every skein of the complement of the knot comes from the thickened twice-punctured disc.** -/
theorem surjective_map_bookMap
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) Canon.Skein.twicePuncturedDisc}
    (ho : (thickenedOrientation o).Preserves
      ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) bookMap) (A : ℂˣ) :
    Surjective (SkeinModule.map (thickenedOrientation o)
      ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) ℂ A bookMap) := by
  set oK := (Manifold.sphereOrientation 3).restrictOpens knot43.complement
  have hmem : ∀ q, bookMap q ∈ offCircle := fun q h => by
    have h' : bookMap q ∈ range bookMap := mem_range_self q
    rw [range_bookMap, mem_ofPred_eq] at h'
    rw [show wCoord _ * conj (zCoord _) = pageRatio _ from rfl, h, Complex.mem_slitPlane_iff] at h'
    norm_num at h'
  set j : Canon.Skein.twicePuncturedDisc × ℝ → offCircle := fun q => ⟨bookMap q, hmem q⟩
  have hjs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 contMDiff_bookMap
  have hji : Injective j := fun a b h => injective_bookMap (congrArg Subtype.val h)
  have hval := oK.restrictOpens_preserves offCircle
  have hjo : (thickenedOrientation o).Preserves (oK.restrictOpens offCircle) j := fun q =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val) (hval (j q)) (ho q)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hjs.mdifferentiableAt (by simp))
  have h1 :
      Surjective (SkeinModule.map (thickenedOrientation o) (oK.restrictOpens offCircle) ℂ A j) := by
    refine SkeinModule.surjective_map_of_forall_exists_family hjs hji hjo (fun K hK => ?_) ℂ A
    obtain ⟨F, G, hF, hG, hGF, hFG, hF0, hslit⟩ := exists_family_image_slit hK
    refine ⟨F, G, hF, hG, hGF, hFG, hF0, fun x hx => ?_⟩
    have h := hslit x hx
    have hr : (x : knot43.complement) ∈ range bookMap := by rw [range_bookMap]; exact h
    obtain ⟨q, hq⟩ := hr
    exact ⟨q, Subtype.ext hq⟩
  have h2 : Surjective (SkeinModule.map (oK.restrictOpens offCircle) oK ℂ A Subtype.val) :=
    surjective_map_of_forall_exists_core_family contMDiff_subtype_val Subtype.val_injective hval
      (fun b hb => by
        obtain ⟨F, G, hF, hG, hGF, hFG, hF0, hoff⟩ := exists_family_core_mem_offCircle b hb
        exact ⟨F, G, hF, hG, hGF, hFG, hF0, fun i s => ⟨⟨_, hoff i s⟩, rfl⟩⟩) ℂ A
  have e := SkeinModule.map_comp (R := ℂ) (A := A) contMDiff_subtype_val Subtype.val_injective hval
    hjs hji hjo
  rw [show bookMap = Subtype.val ∘ j from rfl, e]
  exact h2.comp h1

end ConjectureProofs.DAHA

end
