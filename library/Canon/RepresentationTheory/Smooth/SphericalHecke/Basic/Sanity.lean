import Canon.RepresentationTheory.Smooth.Admissible
import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Canon.RepresentationTheory.Smooth.SphericalHecke.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Connected.TotallyDisconnected

universe u

namespace CocharacterLattice

/-- The power cocharacter `z ↦ zⁿ` of the circle. -/
noncomputable def circlePow (n : ℤ) : CocharacterLattice Circle :=
  ⟨zpowGroupHom n, continuous_zpow n⟩

/-- `cochar(S¹) = ℤ`, injective half: the power cocharacters `z ↦ zⁿ`, `n ∈ ℤ`, of the
circle are pairwise distinct, so `ℤ` embeds in `cochar(S¹)`. -/
theorem circlePow_injective : Function.Injective circlePow := by
  intro m n h
  by_contra hmn
  have hd : ((m - n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmn
  have h1 : (Circle.exp (Real.pi / (m - n : ℤ))) ^ m = (Circle.exp (Real.pi / (m - n : ℤ))) ^ n :=
    congrArg (fun c : CocharacterLattice Circle => c (Circle.exp (Real.pi / (m - n : ℤ)))) h
  have h2 : ((m - n : ℤ) : ℝ) * (Real.pi / (m - n : ℤ)) = Real.pi := by field_simp
  apply Circle.exp_pi_ne_one
  rw [← h2, Circle.exp_intCast_mul, zpow_sub, h1, mul_inv_cancel]

/-- A discrete group has only the trivial cocharacter (the circle is connected). Fails for
characters `H → S¹`: `ℤ` has the nontrivial characters `n ↦ e^{int}`. -/
theorem subsingleton_multiplicativeInt : Subsingleton (CocharacterLattice (Multiplicative ℤ)) := by
  refine ⟨fun f g => ContinuousMonoidHom.ext fun z => ?_⟩
  have hf : f z = f 1 := PreconnectedSpace.constant inferInstance (map_continuous f)
  have hg : g z = g 1 := PreconnectedSpace.constant inferInstance (map_continuous g)
  rw [hf, hg, map_one, map_one]

end CocharacterLattice

namespace Subgroup

variable {G : Type u} [Group G] (K : Subgroup G) (R : Type*) [CommRing R]

private theorem out_inv_mul_mem_iff (y : G ⧸ K) (g : G) : y.out⁻¹ * g ∈ K ↔ y = g := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']

/-- `1_K ∈ H(G, K)`: the characteristic function of `K` is `K`-bi-invariant and supported on a
single coset. -/
theorem indicator_mem_heckeAlgebra : (K : Set G).indicator (1 : G → R) ∈ K.heckeAlgebra R := by
  refine ⟨fun k hk g => ?_, fun k hk g => ?_,
    (Set.finite_singleton ((1 : G) : G ⧸ K)).subset ?_⟩
  · by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem (s := (K : Set G)) (K.mul_mem hk hg),
        Set.indicator_of_mem (s := (K : Set G)) hg]
      rfl
    · rw [Set.indicator_of_notMem (s := (K : Set G)) (mt (mul_mem_cancel_left hk).mp hg),
        Set.indicator_of_notMem (s := (K : Set G)) hg]
  · by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem (s := (K : Set G)) (K.mul_mem hg hk),
        Set.indicator_of_mem (s := (K : Set G)) hg]
      rfl
    · rw [Set.indicator_of_notMem (s := (K : Set G)) (mt (mul_mem_cancel_right hk).mp hg),
        Set.indicator_of_notMem (s := (K : Set G)) hg]
  · rintro _ ⟨g, hg, rfl⟩
    have hgK : g ∈ K := by
      by_contra h
      exact hg (Set.indicator_of_notMem (s := (K : Set G)) h _)
    exact Set.mem_singleton_iff.mpr (QuotientGroup.eq.mpr (by simpa using inv_mem hgK))

/-- Non-instance: for the trivial subgroup of the infinite group `ℤ`, the constant function `1`
(bi-invariant, but not supported on finitely many cosets) is not in the Hecke algebra. -/
theorem one_not_mem_heckeAlgebra_bot :
    (1 : Multiplicative ℤ → ℤ) ∉ (⊥ : Subgroup (Multiplicative ℤ)).heckeAlgebra ℤ := by
  rintro ⟨-, -, hfin⟩
  rw [Function.support_one] at hfin
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  exact Set.infinite_univ (hfin.of_finite_image fun a _ b _ h => by
    rwa [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at h)

/-- Characterisation: for `K = ⊤` the Hecke algebra is the constant functions (`G ⧸ ⊤` is a
point, so the finiteness condition is empty and bi-invariance is constancy). -/
theorem mem_heckeAlgebra_top_iff (f : G → R) :
    f ∈ (⊤ : Subgroup G).heckeAlgebra R ↔ ∀ g, f g = f 1 := by
  refine ⟨fun hf g => by simpa only [mul_one] using hf.1 g (mem_top g) 1, fun hf => ?_⟩
  exact ⟨fun k _ g => by rw [hf (k * g), hf g], fun k _ g => by rw [hf (g * k), hf g],
    (Set.finite_singleton ((1 : G) : G ⧸ ⊤)).subset fun _ ⟨_, _, hg⟩ =>
      hg ▸ Set.mem_singleton_iff.mpr (QuotientGroup.eq.mpr (mem_top _))⟩

/-- Non-instance: for `G` nontrivial, the point mass at `1` is finitely supported but not
`⊤`-bi-invariant, so it is not in `H(G, G)`. -/
theorem indicator_one_not_mem_heckeAlgebra_top [Nontrivial G] [Nontrivial R] :
    ({1} : Set G).indicator (1 : G → R) ∉ (⊤ : Subgroup G).heckeAlgebra R := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  intro h
  have := (mem_heckeAlgebra_top_iff R _).mp h g
  rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hg),
    Set.indicator_of_mem (Set.mem_singleton 1), Pi.one_apply] at this
  exact zero_ne_one this

/-- Instance with `K` infinite: for `K = ⊤` in `ℤ`, the constant function `1 = 1_K` lies in the
Hecke algebra although its support is infinite; finiteness is imposed on `G ⧸ K`, not on `G`. -/
theorem one_mem_heckeAlgebra_top_multiplicativeInt :
    (1 : Multiplicative ℤ → ℤ) ∈ (⊤ : Subgroup (Multiplicative ℤ)).heckeAlgebra ℤ :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
    (Set.finite_singleton ((1 : Multiplicative ℤ) : Multiplicative ℤ ⧸ ⊤)).subset
      fun _ ⟨_, _, hg⟩ => hg ▸ Set.mem_singleton_iff.mpr (QuotientGroup.eq.mpr (mem_top _))⟩

open Equiv in
/-- Non-instance on the left: in `S₃` with `K = ⟨(0 1)⟩` (not normal), the indicator of the left
coset `(1 2)K` is right `K`-invariant and finitely supported but not left `K`-invariant, so it is
not in `H(S₃, K)`. -/
theorem indicator_leftCoset_not_mem_heckeAlgebra :
    ({swap 1 2, swap 1 2 * swap 0 1} : Set (Perm (Fin 3))).indicator (1 : Perm (Fin 3) → ℤ) ∉
      (zpowers (swap (0 : Fin 3) 1)).heckeAlgebra ℤ := by
  rintro ⟨hl, -, -⟩
  have := hl (swap 0 1) (mem_zpowers _) (swap 1 2)
  rw [Set.indicator_of_mem (Set.mem_insert _ _), Set.indicator_of_notMem (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide), Pi.one_apply] at this
  exact zero_ne_one this

open Equiv in
/-- Non-instance on the right: in `S₃` with `K = ⟨(0 1)⟩`, the indicator of the right coset
`K(1 2)` is left `K`-invariant and finitely supported but not right `K`-invariant, so it is not
in `H(S₃, K)`. -/
theorem indicator_rightCoset_not_mem_heckeAlgebra :
    ({swap 1 2, swap 0 1 * swap 1 2} : Set (Perm (Fin 3))).indicator (1 : Perm (Fin 3) → ℤ) ∉
      (zpowers (swap (0 : Fin 3) 1)).heckeAlgebra ℤ := by
  rintro ⟨-, hr, -⟩
  have := hr (swap 0 1) (mem_zpowers _) (swap 1 2)
  rw [Set.indicator_of_mem (Set.mem_insert _ _), Set.indicator_of_notMem (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide), Pi.one_apply] at this
  exact zero_ne_one this

/-- `1_K` is a left unit for convolution, `1_K * f = f` for left `K`-invariant `f`. -/
theorem heckeConv_indicator_left (f : G → R) (hf : ∀ k ∈ K, ∀ g, f (k * g) = f g) (x : G) :
    K.heckeConv R ((K : Set G).indicator 1) f x = f x := by
  have h1 : ((1 : G) : G ⧸ K).out ∈ (K : Set G) := by
    simpa using (out_inv_mul_mem_iff K _ 1).mpr rfl
  unfold heckeConv
  rw [finsum_eq_single _ ((1 : G) : G ⧸ K)]
  · rw [Set.indicator_of_mem h1, Pi.one_apply, one_mul, hf _ (inv_mem h1)]
  · intro y hy
    have : y.out ∉ (K : Set G) := fun h => hy ((out_inv_mul_mem_iff K y 1).mp (by simpa using h))
    rw [Set.indicator_of_notMem this, zero_mul]

/-- `1_K` is a right unit for convolution, `f * 1_K = f` for right `K`-invariant `f`. -/
theorem heckeConv_indicator_right (f : G → R) (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) (x : G) :
    K.heckeConv R f ((K : Set G).indicator 1) x = f x := by
  have h1 : ((x : G ⧸ K).out)⁻¹ * x ∈ (K : Set G) := (out_inv_mul_mem_iff K _ x).mpr rfl
  unfold heckeConv
  rw [finsum_eq_single _ (x : G ⧸ K)]
  · rw [Set.indicator_of_mem h1, Pi.one_apply, mul_one]
    calc f (x : G ⧸ K).out = f (x * ((x : G ⧸ K).out⁻¹ * x)⁻¹) := by
          rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
      _ = f x := hf _ (inv_mem h1) x
  · intro y hy
    have : y.out⁻¹ * x ∉ (K : Set G) := fun h => hy ((out_inv_mul_mem_iff K y x).mp h)
    rw [Set.indicator_of_notMem this, mul_zero]

private theorem mem_doubleCoset_iff_mk_eq {A : Type*} [CommGroup A] (L : Subgroup A) (a x : A) :
    x ∈ DoubleCoset.doubleCoset a (L : Set A) (L : Set A) ↔ (x : A ⧸ L) = a := by
  rw [DoubleCoset.mem_doubleCoset, QuotientGroup.eq]
  constructor
  · rintro ⟨k, hk, k', hk', rfl⟩
    rw [mul_comm k a, mul_assoc, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem (mul_mem hk hk')
  · intro h
    exact ⟨1, L.one_mem, (x⁻¹ * a)⁻¹, inv_mem h, by
      rw [one_mul, mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩

/-- Test for `GL₁` (`H_G = ℤ[X_•(T)]` with `c_μ ↦ t^μ`): for a commutative group the basis
functions multiply like the cocharacters, `c_ν * c_μ = c_{νμ}`. -/
theorem heckeConv_cocharacterIndicator {A : Type u} [CommGroup A] (L : Subgroup A)
    {F : Type*} [Monoid F] (ν μ : Fˣ →* A) (ϖ : Fˣ) :
    L.heckeConv R (L.cocharacterIndicator R ν ϖ) (L.cocharacterIndicator R μ ϖ) =
      L.cocharacterIndicator R (ν * μ) ϖ := by
  funext x
  have h1 : ((((ν ϖ : A) : A ⧸ L).out : A) : A ⧸ L) = ν ϖ := QuotientGroup.out_eq' _
  unfold heckeConv cocharacterIndicator
  rw [finsum_eq_single _ ((ν ϖ : A) : A ⧸ L)]
  · rw [Set.indicator_of_mem ((mem_doubleCoset_iff_mk_eq L (ν ϖ) _).mpr h1), Pi.one_apply, one_mul]
    have key : ((ν ϖ : A) : A ⧸ L).out⁻¹ * x ∈
        DoubleCoset.doubleCoset (μ ϖ) (L : Set A) (L : Set A) ↔
        x ∈ DoubleCoset.doubleCoset ((ν * μ) ϖ) (L : Set A) (L : Set A) := by
      rw [mem_doubleCoset_iff_mk_eq, mem_doubleCoset_iff_mk_eq, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, h1, MonoidHom.mul_apply, QuotientGroup.mk_mul, inv_mul_eq_iff_eq_mul]
    by_cases hx : x ∈ DoubleCoset.doubleCoset ((ν * μ) ϖ) (L : Set A) (L : Set A)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (key.mpr hx)]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt key.mp hx)]
  · intro y hy
    simp only [mem_doubleCoset_iff_mk_eq, Quotient.out_eq, hy, not_false_eq_true,
      Set.indicator_of_notMem, zero_mul]

/-- `c_0`, for the trivial cocharacter, is the characteristic function of `K`. -/
theorem cocharacterIndicator_one {F : Type*} [Monoid F] (ϖ : Fˣ) :
    K.cocharacterIndicator R (1 : Fˣ →* G) ϖ = (K : Set G).indicator 1 := by
  unfold cocharacterIndicator
  congr 1
  ext x
  simp only [MonoidHom.one_apply, DoubleCoset.mem_doubleCoset, mul_one, SetLike.mem_coe]
  constructor
  · rintro ⟨k, hk, k', hk', rfl⟩
    exact mul_mem hk hk'
  · intro hx
    exact ⟨x, hx, 1, K.one_mem, (mul_one x).symm⟩

/-- `c_ν` is left `K`-invariant: it is the characteristic function of a double coset, not of
the left coset `ν(ϖ)K`. -/
theorem cocharacterIndicator_mul_left {F : Type*} [Monoid F] (ν : Fˣ →* G) (ϖ : Fˣ)
    (k : G) (hk : k ∈ K) (g : G) :
    K.cocharacterIndicator R ν ϖ (k * g) = K.cocharacterIndicator R ν ϖ g := by
  have key : k * g ∈ DoubleCoset.doubleCoset (ν ϖ) (K : Set G) (K : Set G) ↔
      g ∈ DoubleCoset.doubleCoset (ν ϖ) (K : Set G) (K : Set G) := by
    simp only [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      refine ⟨k⁻¹ * k₁, mul_mem (inv_mem hk) hk₁, k₂, hk₂, ?_⟩
      rw [mul_assoc k⁻¹ k₁, mul_assoc k⁻¹ (k₁ * ν ϖ), ← h, inv_mul_cancel_left]
    · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
      exact ⟨k * k₁, mul_mem hk hk₁, k₂, hk₂, by simp only [mul_assoc]⟩
  unfold cocharacterIndicator
  by_cases h : g ∈ DoubleCoset.doubleCoset (ν ϖ) (K : Set G) (K : Set G)
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (key.mpr h)]
    rfl
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt key.mp h)]

/-- Agreement: `Subgroup.heckeConv` is `Subgroup.sphericalConvolution`
(`nt-def-spherical-hecke-algebra`), the same sum over `G ⧸ K`, for any topology on `G`. -/
theorem heckeConv_eq_sphericalConvolution [TopologicalSpace G] :
    K.heckeConv R = K.sphericalConvolution (Ω := R) :=
  rfl

/-- Agreement: for `K` compact open in a topological group, the Hecke algebra (bi-invariant,
supported on finitely many cosets `gK`) is `Subgroup.sphericalHeckeAlgebra K R`, the
`K`-bi-invariant part of `C_c^∞(G)`. A finite union of cosets of `K` is compact and closed; a
compact support meets finitely many cosets, `G ⧸ K` being discrete; smoothness is right
`K`-invariance. -/
theorem heckeAlgebra_eq_sphericalHeckeAlgebra [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G)) :
    K.heckeAlgebra R = K.sphericalHeckeAlgebra R := by
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology ho
  ext f
  constructor
  · rintro ⟨hl, hr, hfin⟩
    set C := ⋃ c ∈ (QuotientGroup.mk : G → G ⧸ K) '' Function.support f,
      (c.out * ·) '' (K : Set G)
    have hCc : IsCompact C :=
      hfin.isCompact_biUnion fun c _ => hc.image (continuous_const_mul c.out)
    have hCcl : IsClosed C := hfin.isClosed_biUnion fun c _ =>
      isClosedMap_mul_left c.out _ (K.isClosed_of_isOpen ho)
    have hsub : Function.support f ⊆ C := fun x hx =>
      Set.mem_biUnion (Set.mem_image_of_mem _ hx)
        ⟨(QuotientGroup.mk x : G ⧸ K).out⁻¹ * x,
          QuotientGroup.leftRel_apply.mp (Quotient.exact (QuotientGroup.out_eq' _)),
          mul_inv_cancel_left _ _⟩
    exact ⟨⟨hCc.of_isClosed_subset isClosed_closure (closure_minimal hsub hCcl),
      K, ho, fun g k hk => hr k hk g⟩, hl, hr⟩
  · rintro ⟨⟨hcs, -⟩, hl, hr⟩
    exact ⟨hl, hr, ((hcs.image QuotientGroup.continuous_mk).finite_of_discrete).subset
      (Set.image_mono (subset_tsupport f))⟩

/-- Agreement: over `ℂ`, `c_ν` is `doubleCosetIndicator K (ν ϖ)`
(`nt-not-double-coset-indicator-notation-1`), the indicator of `K ν(ϖ) K`. -/
theorem cocharacterIndicator_eq_doubleCosetIndicator {F : Type*} [Monoid F] (ν : Fˣ →* G)
    (ϖ : Fˣ) : K.cocharacterIndicator ℂ ν ϖ = doubleCosetIndicator K (ν ϖ) :=
  rfl

end Subgroup

