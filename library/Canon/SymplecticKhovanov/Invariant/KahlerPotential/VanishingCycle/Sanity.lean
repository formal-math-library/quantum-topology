import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport.Sanity
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Product
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Pullback
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatCycles
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.VanishingCycle

/-!
# Tests of relative vanishing cycles for a Kähler potential

For the flat potential the cycles are those of the Hermitian metric.  For the local model
`a² + b² + c²` and a product of any Kähler metric on the critical set with the flat one, the cycle
is a product with the real sphere, as in the source.  Biholomorphic maps carry cycles to cycles, so
that a sheared metric has a sheared cycle.  The time must be so near to the last one that no point
is lost.
-/

namespace KahlerPotential.VanishingCycleSanity

open Set Filter EmbeddedKahler EmbeddedKahler.TransportSanity
open scoped ContDiff InnerProductSpace Topology

section Flat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → Set E} {K L : Set E} {s₀ : ℝ}

/-- For the flat potential the relative vanishing cycles are those of the Hermitian metric, at the
times at which no line is lost. -/
theorem isRelativeVanishingCycle_flat_iff :
    KahlerPotential.IsRelativeVanishingCycle (fun y => ‖y‖ ^ 2 / 4) F K s₀ L ↔
      EmbeddedKahler.IsRelativeVanishingCycle F K s₀ L ∧
        ∀ s ∈ Ico s₀ 1, ∀ y ∈ EmbeddedKahler.vanishingSet F K s,
          ∃ u : ℝ → E, u s = y ∧ EmbeddedKahler.IsTransportLine F 0 u (Ico s₀ 1) :=
  KahlerPotential.isRelativeVanishingCycle_flat_iff

end Flat

section Product

variable {f : ℂ → ℝ}

/-- The potential of the product of a Kähler metric on `ℂ` with the flat one on `ℂ³`. -/
noncomputable def product (f : ℂ → ℝ) (p : C4) : ℝ :=
  f (p 0) + ∑ i : Fin 3, ‖p i.succ‖ ^ 2 / 4

theorem product_eq (f : ℂ → ℝ) : product f = fun p : C4 =>
    ∑ i, Fin.cons (α := fun _ => ℂ → ℝ) f (fun _ z => ‖z‖ ^ 2 / 4) i (p i) :=
  funext fun p => by simp [product, Fin.sum_univ_succ (n := 3)]

theorem isKahlerPotential_product (hf : IsKahlerPotential f) : IsKahlerPotential (product f) := by
  rw [product_eq]
  exact isKahlerPotential_sum (Fin.cases hf fun _ => isKahlerPotential_flat)

theorem kahlerForm_product (hf : IsKahlerPotential f) (p v w : C4) :
    kahlerForm (product f) p v w =
      kahlerForm f (p 0) (v 0) (w 0) + ∑ i : Fin 3, symplecticForm (v i.succ) (w i.succ) := by
  rw [product_eq, kahlerForm_sum (Fin.cases (contDiff_infty.1 hf.contDiff 2) fun _ =>
    contDiff_infty.1 isKahlerPotential_flat.contDiff 2), Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, kahlerForm_flat]

theorem kahlerForm_zero_left (f : ℂ → ℝ) (z w : ℂ) : kahlerForm f z 0 w = 0 := by
  simp [kahlerForm, liouvilleForm]

theorem symplecticForm_eq_sum (v w : C4) :
    symplecticForm v w = ∑ i, symplecticForm (v i) (w i) := by
  simp [symplecticForm, PiLp.inner_apply]

/-- Before the collision the horizontal lines for the product metric are the flat ones. -/
theorem isTransportLine_product_iff (hf : IsKahlerPotential f) {u : ℝ → C4} {I : Set ℝ}
    (hI : ∀ s ∈ I, s < 1) : KahlerPotential.IsTransportLine (product f) quadricFibre 0 u I ↔
      EmbeddedKahler.IsTransportLine quadricFibre 0 u I := by
  refine forall₂_congr fun s hs => and_congr_right fun hu => exists_congr fun V =>
    and_congr_right fun _ => ?_
  have hT : ∀ v ∈ tangent (quadricFibre s) (u s), ∀ c : ℂ, c • v ∈ tangent (quadricFibre s) (u s) :=
    fun v hv c => (isSmoothFamilyAt_quadricFibre (I := univ) (hI s hs).ne hu).smul_mem_tangent
      (mem_univ s) hu hv c
  have h0 (c : ℂ) := hT _ (single_zero_mem_tangent hu) c
  simp only [zero_mul, add_zero, zero_div, Complex.ofReal_zero, zero_smul]
  rw [← forall_symplecticForm_iff fun v hv => hT v hv _]
  have key (hV : V 0 = 0) (w : C4) : kahlerForm (product f) (u s) V w = symplecticForm V w := by
    rw [kahlerForm_product hf, symplecticForm_eq_sum, Fin.sum_univ_succ (n := 3), hV,
      kahlerForm_zero_left]
    simp [symplecticForm]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hV : V 0 = 0 := by
      by_contra hV
      have h1 := h _ (h0 (Complex.I • V 0))
      rw [kahlerForm_product hf] at h1
      refine (hf.pos (u s 0) _ hV).ne' ?_
      simpa [Fin.succ_ne_zero, symplecticForm] using h1
    exact fun w hw => (key hV w).symm.trans (h w hw)
  · have hV : V 0 = 0 := by
      simpa [EuclideanSpace.inner_single_right] using
        (forall_symplecticForm_iff fun v hv => hT v hv _).1 h _ (single_zero_mem_tangent hu)
    exact fun w hw => (key hV w).trans (h w hw)

/-- **The example of the source.**  For `a² + b² + c²` and the product of any Kähler metric on the
critical set `ℂ` with the flat metric on `ℂ³`, the cycle of a compact part `K` of the critical set
is the product of `K` with the real two-sphere of radius `√(1 - s₀)`. -/
theorem isRelativeVanishingCycle_product_iff (hf : IsKahlerPotential f) {K : Set ℂ}
    (hK : IsCompact K) {s₀ : ℝ} (h₀ : s₀ < 1) {L : Set C4} :
    KahlerPotential.IsRelativeVanishingCycle (product f) quadricFibre
      (EuclideanSpace.single 0 '' K) s₀ L ↔ L = sphereBundle K (1 - s₀) := by
  have h1 (s : ℝ) (hs : s < 1) : KahlerPotential.vanishingSet (product f) quadricFibre
      (EuclideanSpace.single 0 '' K) s = sphereBundle K (1 - s) := by
    rw [(isRelativeVanishingCycle_quadric hK hs).eq_vanishingSet]
    exact Set.ext fun y => exists_congr fun u => and_congr_right fun _ => and_congr_left fun _ =>
      isTransportLine_product_iff hf fun r hr => hr.2
  refine ⟨fun h => h.eq_vanishingSet.trans (h1 s₀ h₀), fun h => ?_⟩
  have h2 := isRelativeVanishingCycle_quadric hK h₀
  refine ⟨isKahlerPotential_product hf, h₀, h2.isSmoothFamilyAt, h2.isCompact, h2.isCriticalAt,
    fun s hs y hy => ⟨quadricLine s y, quadricLine_self hs.2 y, ?_⟩, h.trans (h1 s₀ h₀).symm⟩
  exact (isTransportLine_product_iff hf fun r hr => hr.2).2
    (isTransportLine_quadricLine hs.2 (h1 s hs.2 ▸ hy) fun r hr => hr.2)

end Product

section Biholomorphic

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] {Φ : E' → ℝ} {g : E ≃ E'} {F : ℝ → Set E'} {K L : Set E'} {s₀ : ℝ}

theorem preimage_vanishingSet (hΦ : IsKahlerPotential Φ) (hg : ContDiff ℂ ∞ g)
    (hg' : ContDiff ℂ ∞ g.symm) : g ⁻¹' KahlerPotential.vanishingSet Φ F K s₀ =
      KahlerPotential.vanishingSet (fun y => Φ (g y)) (fun s => g ⁻¹' F s) (g ⁻¹' K) s₀ := by
  ext y
  constructor
  · rintro ⟨u, hu, hl, k, hk, hlim⟩
    refine ⟨g.symm ∘ u, by simp [hu], (isTransportLine_comp_iff hg hg' hΦ.contDiff).2 ?_, g.symm k,
      by simpa, (hg'.continuous.tendsto k).comp hlim⟩
    rwa [← Function.comp_assoc, g.self_comp_symm, Function.id_comp]
  · rintro ⟨u, rfl, hl, k, hk, hlim⟩
    exact ⟨g ∘ u, rfl, (isTransportLine_comp_iff hg hg' hΦ.contDiff).1 hl, g k, hk,
      (hg.continuous.tendsto k).comp hlim⟩

theorem isRelativeVanishingCycle_comp (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm)
    (h : KahlerPotential.IsRelativeVanishingCycle Φ F K s₀ L) :
    KahlerPotential.IsRelativeVanishingCycle (fun y => Φ (g y)) (fun s => g ⁻¹' F s) (g ⁻¹' K) s₀
      (g ⁻¹' L) where
  isKahlerPotential := h.isKahlerPotential.comp hg hg'
  lt_one := h.lt_one
  isSmoothFamilyAt s hs y hy := isSmoothFamilyAt_comp hg hg' (h.isSmoothFamilyAt s hs _ hy)
  isCompact := g.image_symm_eq_preimage K ▸ h.isCompact.image hg'.continuous
  isCriticalAt y hy := isCriticalAt_comp hg hg' (h.isCriticalAt _ hy)
  exists_isTransportLine s hs y hy := by
    rw [← preimage_vanishingSet h.isKahlerPotential hg hg'] at hy
    obtain ⟨u, hu, hl⟩ := h.exists_isTransportLine s hs _ hy
    refine ⟨g.symm ∘ u, by simp [hu],
      (isTransportLine_comp_iff hg hg' h.isKahlerPotential.contDiff).2 ?_⟩
    rwa [← Function.comp_assoc, g.self_comp_symm, Function.id_comp]
  eq_vanishingSet := by
    rw [h.eq_vanishingSet, preimage_vanishingSet h.isKahlerPotential hg hg']

/-- **Relative vanishing cycles do not depend on the coordinates**: biholomorphic maps carry them,
with the potential, the family and the critical set. -/
theorem isRelativeVanishingCycle_comp_iff (hg : ContDiff ℂ ∞ g) (hg' : ContDiff ℂ ∞ g.symm) :
    KahlerPotential.IsRelativeVanishingCycle (fun y => Φ (g y)) (fun s => g ⁻¹' F s) (g ⁻¹' K) s₀
      (g ⁻¹' L) ↔ KahlerPotential.IsRelativeVanishingCycle Φ F K s₀ L := by
  refine ⟨fun h => ?_, isRelativeVanishingCycle_comp hg hg'⟩
  simpa using isRelativeVanishingCycle_comp (g := g.symm) hg' hg h

/-- The shear of `ℂ × ℂ³` that adds the second coordinate to the first one. -/
noncomputable def shear : C4 ≃ C4 where
  toFun p := p + p 1 • EuclideanSpace.single 0 1
  invFun p := p - p 1 • EuclideanSpace.single 0 1
  left_inv p := by simp
  right_inv p := by simp

/-- **The metric matters.**  The shear keeps the fibres of `a² + b² + c²` and the critical set, but
not the metric.  For the sheared metric the cycle is the sheared sphere bundle. -/
theorem isRelativeVanishingCycle_shear_iff {f : ℂ → ℝ} (hf : IsKahlerPotential f) {K : Set ℂ}
    (hK : IsCompact K) {s₀ : ℝ} (h₀ : s₀ < 1) {L : Set C4} :
    KahlerPotential.IsRelativeVanishingCycle (fun p => product f (shear p)) quadricFibre
      (EuclideanSpace.single 0 '' K) s₀ L ↔ L = {p | shear p ∈ sphereBundle K (1 - s₀)} := by
  have hs (p : C4) (i : Fin 3) : shear p i.succ = p i.succ := by
    simp [shear, Fin.succ_ne_zero]
  have h1 : (fun s => shear ⁻¹' quadricFibre s) = quadricFibre := funext fun s => by
    simp [quadricFibre, hs, preimage]
  have h2 : shear ⁻¹' (EuclideanSpace.single 0 '' K) = EuclideanSpace.single 0 '' K := by
    rw [← Equiv.image_symm_eq_preimage, image_image]
    simp [shear]
  have h3 := isRelativeVanishingCycle_comp_iff (Φ := product f) (g := shear) (F := quadricFibre)
    (K := EuclideanSpace.single 0 '' K) (L := shear '' L) (s₀ := s₀)
    (show ContDiff ℂ ∞ fun p : C4 => p + p 1 • EuclideanSpace.single 0 (1 : ℂ) by fun_prop)
    (show ContDiff ℂ ∞ fun p : C4 => p - p 1 • EuclideanSpace.single 0 (1 : ℂ) by fun_prop)
  rw [h1, h2, preimage_image_eq L shear.injective,
    isRelativeVanishingCycle_product_iff hf hK h₀] at h3
  exact h3.trans (shear.eq_preimage_iff_image_eq L _).symm

end Biholomorphic

section Lost

/-- The two roots of `z² = 1 - s`, as long as they lie in the disc of radius `r`. -/
def narrowRoots (r s : ℝ) : Set ℂ :=
  {z ∈ roots s | ‖z‖ < r}

theorem mem_narrowRoots_iff {r s : ℝ} (hs : s ≤ 1) {z : ℂ} (hz : z ∈ roots s) :
    z ∈ narrowRoots r s ↔ √(1 - s) < r := by
  have h : ‖z‖ = √(1 - s) := by
    rcases (mem_roots hs).1 hz with rfl | rfl <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  simp [narrowRoots, hz, h]

theorem isEquationAt_narrowRoots {r : ℝ} {I : Set ℝ} {s : ℝ} {y : ℂ} (hy : ‖y‖ < r) {k : ℕ}
    {g : ℝ × ℂ → Fin k → ℂ} (h : IsEquationAt roots I s y g) :
    IsEquationAt (narrowRoots r) I s y g := by
  have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, y), ‖p.2‖ < r :=
    (continuous_norm.comp continuous_snd).continuousAt.eventually (gt_mem_nhds hy)
  exact (h.and h1).mono fun p hp => ⟨hp.1.1, hp.1.2.1, fun hI =>
    (and_iff_left hp.2).trans (hp.1.2.2 hI)⟩

theorem isTransportLine_narrowRoots (Φ : ℂ → ℝ) {r : ℝ} {I : Set ℝ}
    (hI : ∀ s ∈ I, s < 1 ∧ √(1 - s) < r) {ε : ℂ} (hε : ε ^ 2 = 1) :
    KahlerPotential.IsTransportLine Φ (narrowRoots r) 0 (fun s => ε * (√(1 - s) : ℝ)) I := by
  intro s hs
  obtain ⟨h1, V, hV, -⟩ := isTransportLine_root (fun s hs => (hI s hs).1) ε hε s hs
  refine ⟨(mem_narrowRoots_iff (hI s hs).1.le h1).2 (hI s hs).2, V, hV, fun w hw => ?_⟩
  have hf : (narrowRoots r s).Finite :=
    (toFinite {((√(1 - s) : ℝ) : ℂ), -((√(1 - s) : ℝ) : ℂ)}).subset fun z hz =>
      (mem_roots (hI s hs).1.le).1 hz.1
  rw [tangent_of_finite hf, Submodule.mem_bot] at hw
  simp [hw, kahlerForm, liouvilleForm]

/-- **No point may be lost.**  Roots that leave the family before the time `s₀`, going back from
their collision, have no vanishing cycle at that time. -/
theorem exists_isRelativeVanishingCycle_narrowRoots_iff {Φ : ℂ → ℝ} (hΦ : IsKahlerPotential Φ)
    {r s₀ : ℝ} (hr : 0 < r) (h₀ : s₀ < 1) :
    (∃ L, KahlerPotential.IsRelativeVanishingCycle Φ (narrowRoots r) {0} s₀ L) ↔
      √(1 - s₀) < r := by
  have hc : Tendsto (fun s : ℝ => √(1 - s)) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun s : ℝ => √(1 - s)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  have hl (ε : ℂ) : Tendsto (fun s : ℝ => ε * (√(1 - s) : ℝ)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp hc |>.const_mul ε
  constructor
  · rintro ⟨L, h⟩
    have h1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ico s₀ 1 := Ico_mem_nhdsLT h₀
    obtain ⟨s, hs, hsr⟩ := (h1.and (hc.eventually (gt_mem_nhds hr))).exists
    obtain ⟨u, -, hu⟩ := h.exists_isTransportLine s hs _ ⟨_, rfl, isTransportLine_narrowRoots Φ
      (fun t ht => ⟨ht.2, (Real.sqrt_le_sqrt (by linarith [ht.1])).trans_lt hsr⟩) (one_pow 2), 0,
      rfl, hl 1⟩
    have h2 := (hu s₀ ⟨le_rfl, h₀⟩).1
    exact (mem_narrowRoots_iff h₀.le h2.1).1 h2
  · intro h
    have hI : ∀ s ∈ Ico s₀ 1, s < 1 ∧ √(1 - s) < r := fun s hs =>
      ⟨hs.2, (Real.sqrt_le_sqrt (by linarith [hs.1])).trans_lt h⟩
    refine ⟨_, hΦ, h₀, fun s hs y hy => ?_, isCompact_singleton, ?_, fun s hs y hy => ?_, rfl⟩
    · obtain ⟨k, g, hg, h1⟩ := isSmoothFamilyAt_roots (I := Ico s₀ 1) hs.2.ne hy.1
      exact ⟨k, g, isEquationAt_narrowRoots hy.2 hg, h1⟩
    · rintro _ rfl
      have h0 : ‖(0 : ℂ)‖ < r := by simpa
      obtain ⟨h1, k, g, hg, h2, h3⟩ := isCriticalAt_roots (I := Icc s₀ 1)
      exact ⟨⟨h1, h0⟩, k, g, isEquationAt_narrowRoots h0 hg, h2, h3.mono fun p hp h4 h5 h6 =>
        hp h4 h5 h6.1⟩
    · obtain ⟨u, rfl, hu, -⟩ := hy
      obtain ⟨ε, hε, h1⟩ : ∃ ε : ℂ, ε ^ 2 = 1 ∧ u s = ε * (√(1 - s) : ℝ) := by
        rcases (mem_roots hs.2.le).1 (hu s ⟨le_rfl, hs.2⟩).1.1 with h1 | h1
        · exact ⟨1, one_pow 2, h1.trans (one_mul _).symm⟩
        · exact ⟨-1, by ring, h1.trans (neg_one_mul _).symm⟩
      exact ⟨_, h1.symm, isTransportLine_narrowRoots Φ hI hε⟩

end Lost

section Conditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {F : ℝ → Set E}
  {K L : Set E} {s₀ : ℝ}

/-- The family, the time and the critical set are restricted as for the Hermitian metric. -/
theorem exists_isRelativeVanishingCycle_flat
    (h : KahlerPotential.IsRelativeVanishingCycle Φ F K s₀ L) :
    ∃ L', EmbeddedKahler.IsRelativeVanishingCycle F K s₀ L' :=
  ⟨_, h.lt_one, h.isSmoothFamilyAt, h.isCompact, h.isCriticalAt, rfl⟩

/-- A part of the critical set that is not compact has no cycle. -/
theorem not_isRelativeVanishingCycle_line (f : ℂ → ℝ) :
    ¬ ∃ L, KahlerPotential.IsRelativeVanishingCycle (product f) quadricFibre
      (EuclideanSpace.single 0 '' univ) 0 L :=
  fun ⟨_, h⟩ => TransportSanity.not_isRelativeVanishingCycle_line
    (exists_isRelativeVanishingCycle_flat h)

/-- A regular point of the last fibre has no cycle. -/
theorem not_isRelativeVanishingCycle_regular (Φ : ℂ → ℝ) :
    ¬ ∃ L, KahlerPotential.IsRelativeVanishingCycle Φ (fun _ => univ) {0} 0 L :=
  fun ⟨_, h⟩ => TransportSanity.not_isRelativeVanishingCycle_regular
    (exists_isRelativeVanishingCycle_flat h)

/-- The time of the collision itself is not allowed. -/
theorem not_isRelativeVanishingCycle_singularTime (Φ : ℂ → ℝ) :
    ¬ KahlerPotential.IsRelativeVanishingCycle Φ roots ∅ 1 ∅ :=
  fun h => lt_irrefl _ h.lt_one

/-- The zero function gives no metric, so it is no potential. -/
theorem not_isRelativeVanishingCycle_zero :
    ¬ ∃ L, KahlerPotential.IsRelativeVanishingCycle (fun _ => 0) roots {0} 0 L := fun ⟨_, h⟩ => by
  simpa [kahlerForm, liouvilleForm] using h.isKahlerPotential.pos 0 1 one_ne_zero

end Conditions

end KahlerPotential.VanishingCycleSanity
