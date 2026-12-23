/-
Tests for `Canon.Published2.RileyGroup.OrbitSpace`: the hyperbolic figure-eight knot complement.
-/
import Canon.Hyperbolic.CuspShape
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspShapeModel
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Closed
import Canon.Lemmas.Links2.Knot.FigureEightFibration
import Canon.Published2.RileyGroup.Cusp.Sanity
import Canon.Published2.RileyGroup.OrbitSpace

/-!
# Tests for the hyperbolic figure-eight knot complement

* The group acts freely and properly discontinuously, so the orbit space is a complete hyperbolic
  manifold (`completeStructure`).
* Its fundamental group is the group of the figure-eight knot.
* Its cusp has the shape `2 + 4 σ` (`exists_isCuspShape`).
-/

namespace Published2.RileyGroup.OrbitSpaceSanity

open Hyperbolic Matrix
open scoped MatrixGroups

/-! ### The complete structure -/

/-- Only finitely many elements of the group move a given point by at most a given distance. -/
theorem finite_setOf_dist_le {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) (p : UpperHalfSpace) (r : ℝ) :
    {g ∈ kleinianGroup σ | dist p (g p) ≤ r}.Finite := by
  let o := UpperHalfSpace.mk 0 1 one_pos
  refine (IsometriesSanity.finite_setOf_dist_le hσ (2 * dist o p + r)).subset ?_
  rintro g ⟨hg, hr⟩
  refine ⟨hg, ?_⟩
  have h1 := dist_triangle4 o p (g p) (g o)
  have h2 : dist (g p) (g o) = dist o p := (g.dist_eq p o).trans (dist_comm p o)
  change dist o (g o) ≤ _
  linarith

/-- The group of the knot acts faithfully. -/
theorem knotHom_injective {σ : ℂ} (h : σ ^ 2 + σ + 1 = 0) :
    Function.Injective (CuspSanity.knotHom h) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  apply FigureEightPresentation.Faithful.eq_one_of_eq_one_or_eq_neg_one
  have key : ∀ g : SL(2, FigureEightPresentation.Faithful.EInt),
      Matrix.SpecialLinearGroup.map (Sanity.toComplex h) (FigureEightPresentation.Faithful.hom k) =
        Matrix.SpecialLinearGroup.map (Sanity.toComplex h) g →
      FigureEightPresentation.Faithful.hom k = g := fun g hg =>
    Matrix.SpecialLinearGroup.ext _ _ fun i j =>
      Sanity.toComplex_injective h (congrArg (fun A : SL(2, ℂ) => A i j) hg)
  rcases (moebius_eq_one_iff _).1 hk with h' | h'
  · exact Or.inl (key 1 (h'.trans (map_one _).symm))
  · refine Or.inr (key (-1) (h'.trans ?_))
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The group acts freely. -/
theorem eq_one_of_apply_eq {σ : ℂ} (hσ : IsPrimitiveRoot σ 3)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ kleinianGroup σ) {p : UpperHalfSpace}
    (hp : g p = p) : g = 1 := by
  have h := (Sanity.isPrimitiveRoot_iff σ).1 hσ
  have hfin : IsOfFinOrder g := by
    rw [← finite_powers]
    refine (finite_setOf_dist_le hσ p 0).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨pow_mem hg n, ?_⟩
    have hn : (g ^ n) p = p := by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, IsometryEquiv.mul_apply, hp, ih]
    change dist p ((g ^ n) p) ≤ 0
    rw [hn, dist_self]
  rw [← CuspSanity.range_knotHom h] at hg
  obtain ⟨k, rfl⟩ := hg
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  rw [← map_pow] at h1
  rw [FigureEightPresentation.eq_one_of_pow_eq_one hn.ne'
    (knotHom_injective h (h1.trans (map_one _).symm)), map_one]

/-- The complete hyperbolic structure of the orbit space. -/
noncomputable def completeStructure {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    CompleteStructure (OrbitSpace σ) where
  Γ := kleinianGroup σ
  free _ hg _ hp := eq_one_of_apply_eq hσ hg hp
  properlyDiscontinuous c r := by
    refine (finite_setOf_dist_le hσ c (2 * r)).subset ?_
    rintro g ⟨hg, _, ⟨x, hx, rfl⟩, hgx⟩
    refine ⟨hg, ?_⟩
    have h1 := dist_triangle c (g x) (g c)
    have h2 : dist (g x) (g c) = dist x c := g.dist_eq x c
    have h3 : dist x c ≤ r := hx
    have h4 : dist (g x) c ≤ r := hgx
    rw [dist_comm c (g x)] at h1
    change dist c (g c) ≤ _
    linarith
  homeomorph := Homeomorph.refl _

/-- **The orbit space is a complete hyperbolic manifold** with the Kleinian group of the knot as its
group. -/
theorem exists_completeStructure {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    ∃ S : CompleteStructure (OrbitSpace σ), S.Γ = kleinianGroup σ :=
  ⟨completeStructure hσ, rfl⟩

/-- **Its fundamental group is the group of the figure-eight knot**, which has the generators `a`,
`b` and the relation `y a y⁻¹ = b` with `y = a⁻¹ b a b⁻¹`. -/
theorem nonempty_fundamentalGroup_mulEquiv {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) (x : OrbitSpace σ) :
    let a : FreeGroup (Fin 2) := .of 0
    let b : FreeGroup (Fin 2) := .of 1
    let y := a⁻¹ * b * a * b⁻¹
    Nonempty (FundamentalGroup (OrbitSpace σ) x ≃* PresentedGroup {y * a * y⁻¹ * b⁻¹}) := by
  obtain ⟨e, -⟩ := IsometriesSanity.exists_mulEquiv_kleinianGroup hσ
  obtain ⟨f⟩ := (completeStructure hσ).nonempty_mulEquiv_fundamentalGroup x
  exact ⟨f.trans e.symm⟩

/-! ### The cusp -/

/-- The meridian and the longitude generate the peripheral isometries. -/
theorem closure_peripheral (σ : ℂ) :
    Subgroup.closure {peripheral σ (.ofAdd (1, 0)), peripheral σ (.ofAdd (0, 1))} =
      (peripheral σ).range := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ (rfl | rfl) <;> exact ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x = Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ x.toAdd.1 *
        Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ x.toAdd.2 := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      simp
    rw [hx, map_mul, map_zpow, map_zpow]
    refine mul_mem (zpow_mem ?_ _) (zpow_mem ?_ _)
    · exact Subgroup.subset_closure (Or.inl rfl)
    · exact Subgroup.subset_closure (Or.inr rfl)

/-- The elements of the group either are peripheral and preserve the horoball above the height two,
or move it off itself. -/
theorem image_horoball {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ kleinianGroup σ) :
    γ ∈ (peripheral σ).range ∧ γ '' {p | 2 ≤ p.t} = {p | 2 ≤ p.t} ∨
      γ ∉ (peripheral σ).range ∧ Disjoint (γ '' {p | 2 ≤ p.t}) {p | 2 ≤ p.t} := by
  by_cases hp : γ ∈ (peripheral σ).range
  · refine Or.inl ⟨hp, ?_⟩
    obtain ⟨x, rfl⟩ := hp
    refine image_setOf_le_t_of_forall_t_eq _ (fun p => ?_) _
    change (peripheral σ (.ofAdd (x.toAdd.1, x.toAdd.2)) p).t = p.t
    rw [CuspSanity.peripheral_apply, UpperHalfSpace.mk_t]
  · refine Or.inr ⟨hp, ?_⟩
    have h := (CuspSanity.isPreciselyInvariant_horoball hσ).disjoint_smul () ⟨γ, hγ⟩ hp
    have hsub : {p : UpperHalfSpace | 2 ≤ p.t} ⊆ {p | 1 < p.t} := fun p (hp : 2 ≤ p.t) =>
      lt_of_lt_of_le one_lt_two hp
    exact h.mono (Set.image_mono hsub) hsub

/-- **The shape of its cusp is `2 + 4 σ`**, that is `2 √3 i` or `-2 √3 i`. -/
theorem exists_isCuspShape {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    ∃ C, (completeStructure hσ).IsCuspShape C (longitude σ) := by
  let g := dilationMatrix 2 two_pos
  have hB : closedHoroball g = {p | 2 ≤ p.t} := by
    rw [closedHoroball, image_dilationMatrix_smul_setOf_le_t, mul_one]
  have hstab : ∀ γ, γ ∈ (completeStructure hσ).Γ ∧ γ '' closedHoroball g = closedHoroball g ↔
      γ ∈ Subgroup.closure {peripheral σ (.ofAdd (1, 0)), peripheral σ (.ofAdd (0, 1))} := by
    intro γ
    rw [closure_peripheral, hB]
    constructor
    · rintro ⟨hγ, h⟩
      rcases image_horoball hσ hγ with h' | h'
      · exact h'.1
      · have h2 : UpperHalfSpace.mk 0 2 two_pos ∈ {p : UpperHalfSpace | 2 ≤ p.t} := le_refl (2 : ℝ)
        exact absurd h2 (Set.disjoint_left.1 h'.2 (h.symm ▸ h2))
    · rintro ⟨x, rfl⟩
      have hx := CuspSanity.peripheral_mem hσ x
      rcases image_horoball hσ hx with h' | h'
      · exact ⟨hx, h'.2⟩
      · exact absurd ⟨x, rfl⟩ h'.1
  have h1 : ∀ p, peripheral σ (.ofAdd (1, 0)) ((1 : SL(2, ℂ)) • p) =
      (1 : SL(2, ℂ)) • UpperHalfSpace.shift 1 p := fun p => by
    rw [one_smul, one_smul, CuspSanity.peripheral_apply]
    simp [UpperHalfSpace.shift]
  have h2 : ∀ p, peripheral σ (.ofAdd (0, 1)) ((1 : SL(2, ℂ)) • p) =
      (1 : SL(2, ℂ)) • UpperHalfSpace.shift (longitude σ) p := fun p => by
    rw [one_smul, one_smul, CuspSanity.peripheral_apply]
    simp [UpperHalfSpace.shift]
  have hg : g = 1 * g := (one_mul g).symm
  refine ⟨_, g, ⟨fun γ hγ => ?_, peripheral σ (.ofAdd (1, 0)), peripheral σ (.ofAdd (0, 1)),
    1 / (2 : ℝ), longitude σ / (2 : ℝ), ?_, ?_, ?_, hstab⟩, rfl, 1, 2, peripheral σ (.ofAdd (1, 0)),
    peripheral σ (.ofAdd (0, 1)), ?_, h1, h2, hstab⟩
  · rw [hB]
    exact (image_horoball hσ hγ).imp And.right And.right
  · rw [hg]
    exact apply_mul_dilationMatrix_smul h1 2 two_pos
  · rw [hg]
    exact apply_mul_dilationMatrix_smul h2 2 two_pos
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have hre := congrArg Complex.re hst
    have him := congrArg Complex.im hst
    simp [CuspSanity.longitude_re hσ] at hre him
    have h0 : (longitude σ).im ≠ 0 := fun h0 => by
      have h12 := CuspSanity.longitude_sq hσ
      rw [Complex.ext (CuspSanity.longitude_re hσ) h0 (w := 0)] at h12
      norm_num at h12
    exact ⟨hre, him.resolve_right h0⟩
  · rw [hB]
    simp

end Published2.RileyGroup.OrbitSpaceSanity
