/-
Collars of the open top facets of the four-cells.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Cones
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Moves
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Pieces
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Collars of top facets

The chart of a four-cell carries the cube, and the straight collar of the open top facet of the
cube becomes a collar of the image of that facet: the point at depth `h` under a point of it is
`collar φ y h`.

## Main definitions and results

* `HandleCalculus.Shadow.openTop`, `HandleCalculus.Shadow.collar`.
* `HandleCalculus.Shadow.eq_of_collar_eq`, `HandleCalculus.Shadow.collar_mem_iff`.
* `HandleCalculus.Shadow.isPiecewiseAffineOn_collar`.
* `HandleCalculus.Shadow.eventually_exists_collar_eq`: a collar over an open set of the facet
  covers a neighbourhood in the cell.
* `HandleCalculus.Shadow.ModelCone.isLocalModel_image`: model charts from injective PA maps.
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Ends Geometry Geometry.SimplicialComplex

namespace HandleCalculus.Shadow

variable {E P : Type*}

/-- The open top facet of the four-cube. -/
def openTop : Set (Fin 4 → ℝ) :=
  {p ∈ Icc (-1) 1 | p 3 = 1 ∧ ∀ i, i ≠ 3 → |p i| < 1}

/-- The point at depth `h` under a point `y` of the image of the top facet. -/
def collar (φ : (Fin 4 → ℝ) → E) (y : E) (h : ℝ) : E :=
  φ (Fin.snoc (Fin.init (invFunOn φ (Icc (-1) 1) y)) (1 - h))

/-- A point moved down from the top stays in the cube. -/
theorem snoc_init_mem_cube {p : Fin 4 → ℝ} (hp : p ∈ Icc (-1 : Fin 4 → ℝ) 1) {h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 2) :
    (Fin.snoc (Fin.init p) (1 - h) : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> induction i using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.neg_apply, Pi.one_apply]
  · linarith [hh.2]
  · exact hp.1 _
  · linarith [hh.1]
  · exact hp.2 _

/-- A point of the top facet is determined by its first three coordinates. -/
theorem snoc_init_openTop {p : Fin 4 → ℝ} (hp : p ∈ openTop) :
    (Fin.snoc (Fin.init p) 1 : Fin 4 → ℝ) = p := by
  have := hp.2.1
  rw [show (1 : ℝ) = p (Fin.last 3) from this.symm]
  exact Fin.snoc_init_self p

variable {φ : (Fin 4 → ℝ) → E} {y y' : E} {h h' d : ℝ}

/-- The collar under the image of a point of the top facet. -/
theorem collar_apply (hφ : InjOn φ (Icc (-1) 1)) {p : Fin 4 → ℝ} (hp : p ∈ openTop) :
    collar φ (φ p) h = φ (Fin.snoc (Fin.init p) (1 - h)) := by
  rw [collar, hφ.leftInvOn_invFunOn hp.1]

/-- At depth zero the collar is the facet. -/
theorem collar_zero (hφ : InjOn φ (Icc (-1) 1)) (hy : y ∈ φ '' openTop) : collar φ y 0 = y := by
  obtain ⟨p, hp, rfl⟩ := hy
  rw [collar_apply hφ hp, sub_zero, snoc_init_openTop hp]

/-- The collar lies in the cell. -/
theorem collar_mem_image (hφ : InjOn φ (Icc (-1) 1)) (hy : y ∈ φ '' openTop)
    (hh : h ∈ Icc (0 : ℝ) 2) : collar φ y h ∈ φ '' Icc (-1) 1 := by
  obtain ⟨p, hp, rfl⟩ := hy
  exact collar_apply hφ hp ▸ mem_image_of_mem φ (snoc_init_mem_cube hp.1 hh)

/-- The collar is injective. -/
theorem eq_of_collar_eq (hφ : InjOn φ (Icc (-1) 1)) (hy : y ∈ φ '' openTop)
    (hy' : y' ∈ φ '' openTop) (hh : h ∈ Icc (0 : ℝ) 2) (hh' : h' ∈ Icc (0 : ℝ) 2)
    (he : collar φ y h = collar φ y' h') : y = y' ∧ h = h' := by
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨q, hq, rfl⟩ := hy'
  rw [collar_apply hφ hp, collar_apply hφ hq] at he
  have he' := hφ (snoc_init_mem_cube hp.1 hh) (snoc_init_mem_cube hq.1 hh') he
  rw [Fin.snoc_inj] at he'
  refine ⟨?_, by linarith [he'.2]⟩
  rw [← snoc_init_openTop hp, he'.1, snoc_init_openTop hq]

/-- The collar meets the facet at depth zero only. -/
theorem eq_zero_of_collar_mem (hφ : InjOn φ (Icc (-1) 1)) (hy : y ∈ φ '' openTop)
    (hh : h ∈ Icc (0 : ℝ) 2) (hm : collar φ y h ∈ φ '' openTop) : h = 0 :=
  (eq_of_collar_eq hφ hy hm hh ⟨le_rfl, zero_le_two⟩ (collar_zero hφ hm).symm).2

/-- Where a set is a product along the collar, the collar follows it. -/
theorem collar_mem_iff (hφ : InjOn φ (Icc (-1) 1)) {X : Set E}
    (hX : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (φ p ∈ X ↔ φ (Fin.snoc (Fin.init p) 1) ∈ X))
    (hy : y ∈ φ '' openTop) (hh : h ∈ Icc (0 : ℝ) 2) (hd : h ≤ d) :
    collar φ y h ∈ X ↔ y ∈ X := by
  obtain ⟨p, hp, rfl⟩ := hy
  rw [collar_apply hφ hp, hX _ (snoc_init_mem_cube hp.1 hh)
    (by rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]; linarith),
    Fin.init_snoc, snoc_init_openTop hp]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Forgetting the last coordinate is piecewise affine. -/
theorem isPiecewiseAffineOn_init (S : Set (Fin 4 → ℝ)) :
    IsPiecewiseAffineOn (fun z : Fin 4 → ℝ => (Fin.init z : Fin 3 → ℝ)) S :=
  isPiecewiseAffineOn_pi fun i => isPiecewiseAffineOn_coord (Fin.castSucc i)

/-- A collar of a piecewise-affine family of points at piecewise-affine depths is piecewise
affine. -/
theorem isPiecewiseAffineOn_collar [FiniteDimensional ℝ E]
    (hφ : IsPLEmbeddingOn (Icc (-1) 1) φ) {S : Set P} {J : P → E} {H : P → ℝ}
    (hJ : IsPiecewiseAffineOn J S) (hH : IsPiecewiseAffineOn H S)
    (hJm : MapsTo J S (φ '' openTop)) (hHm : MapsTo H S (Icc 0 2)) :
    IsPiecewiseAffineOn (fun z => collar φ (J z) (H z)) S := by
  have hpa := isPiecewiseAffineOn_of_isPLEmbeddingOn hφ
  have hinj := hφ.1
  have hJ' : MapsTo J S (φ '' Icc (-1) 1) := hJm.mono_right (image_mono (sep_subset _ _))
  have hsym : IsPiecewiseAffineOn (fun z => invFunOn φ (Icc (-1) 1) (J z)) S :=
    (isPiecewiseAffineOn_invFunOn (isCompactPolyhedron_Icc _ _) hpa hinj).comp hJ hJ'
  refine hpa.comp ?_ fun z hz => ?_
  · refine isPiecewiseAffineOn_pi fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact isPiecewiseAffineOn_sub (isPiecewiseAffineOn_const 1 _) hH
    | cast i =>
      simp only [Fin.snoc_castSucc, Fin.init]
      exact (isPiecewiseAffineOn_coord i.castSucc).comp hsym (mapsTo_univ _ _)
  · obtain ⟨p, hp, he⟩ := hJm hz
    rw [← he, hinj.leftInvOn_invFunOn hp.1]
    exact snoc_init_mem_cube hp.1 (hHm hz)

/-- The collar over an open set of the facet covers a neighbourhood in the cell. -/
theorem eventually_exists_collar_eq (hφ : IsPLEmbeddingOn (Icc (-1) 1) φ)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {J : (Fin 3 → ℝ) → E} (hJc : ContinuousOn J U)
    (hJi : InjOn J U) (hJm : MapsTo J U (φ '' openTop)) {c : Fin 3 → ℝ} (hc : c ∈ U) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[φ '' Icc (-1) 1] (J c), ∃ q ∈ U, ∃ h ∈ Icc 0 ε, collar φ (J q) h = y := by
  set inv := invFunOn φ (Icc (-1) 1)
  have hsub : φ '' openTop ⊆ φ '' Icc (-1) 1 := image_mono (sep_subset _ _)
  have hinv : ∀ q ∈ U, inv (J q) ∈ openTop ∧ φ (inv (J q)) = J q := fun q hq => by
    obtain ⟨p, hp, he⟩ := hJm hq
    have : inv (J q) = p := by rw [← he]; exact hφ.1.leftInvOn_invFunOn hp.1
    exact ⟨this.symm ▸ hp, this.symm ▸ he⟩
  have hinvc := hφ.continuousOn_invFunOn isCompact_Icc
  set Ω : Set (Fin 4 → ℝ) := {z | Fin.init z ∈ U ∧ |z 3| < ε}
  have hinit : Continuous fun z : Fin 4 → ℝ => (Fin.init z : Fin 3 → ℝ) :=
    continuous_pi fun i => continuous_apply (Fin.castSucc i)
  have hΩ : IsOpen Ω :=
    (hU.preimage hinit).inter
      (isOpen_lt (continuous_apply (A := fun _ => ℝ) (3 : Fin 4)).abs continuous_const)
  set Ψ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z =>
    Fin.snoc (Fin.init (inv (J (Fin.init z)))) (1 - z 3)
  have hΨc : ContinuousOn Ψ Ω := by
    have h1 : ContinuousOn (fun z : Fin 4 → ℝ => inv (J (Fin.init z))) Ω :=
      hinvc.comp (hJc.comp hinit.continuousOn fun z hz => hz.1) fun z hz => hsub (hJm hz.1)
    refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [Ψ, Fin.snoc_last]
      fun_prop
    | cast i =>
      simp only [Ψ, Fin.snoc_castSucc, Fin.init]
      exact continuousOn_pi.1 h1 _
  have hΨi : InjOn Ψ Ω := fun z hz w hw he => by
    simp only [Ψ, Fin.snoc_inj] at he
    have h1 : inv (J (Fin.init z)) = inv (J (Fin.init w)) := by
      rw [← snoc_init_openTop (hinv _ hz.1).1, he.1, snoc_init_openTop (hinv _ hw.1).1]
    have h2 : (Fin.init z : Fin 3 → ℝ) = Fin.init w :=
      hJi hz.1 hw.1 (by rw [← (hinv _ hz.1).2, h1, (hinv _ hw.1).2])
    rw [← Fin.snoc_init_self z, ← Fin.snoc_init_self w, h2]
    congr 1
    simpa using he.2
  have hopen : IsOpen (Ψ '' Ω) := isOpen_image_of_continuousOn_injOn hΩ hΨc hΨi
  have hmem : inv (J c) ∈ Ψ '' Ω := by
    refine ⟨Fin.snoc c 0, ⟨by rwa [Fin.init_snoc], ?_⟩, ?_⟩
    · rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
      simpa using hε
    · simp only [Ψ, Fin.init_snoc, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last, sub_zero]
      exact snoc_init_openTop (hinv c hc).1
  filter_upwards [(hinvc _ (hsub (hJm hc))).eventually (hopen.mem_nhds hmem),
    self_mem_nhdsWithin] with y hy hyc
  obtain ⟨z, ⟨hzU, hzε⟩, he⟩ := hy
  obtain ⟨p, hp, rfl⟩ := hyc
  replace he : Ψ z = p := he.trans (hφ.1.leftInvOn_invFunOn hp)
  have h3 : 1 - z 3 = p 3 := by
    rw [← congrFun he 3]
    exact (Fin.snoc_last (α := fun _ => ℝ) _ _).symm
  refine ⟨_, hzU, z 3, ⟨by linarith [show p 3 ≤ 1 from hp.2 3], ?_⟩, ?_⟩
  · exact (le_abs_self _).trans hzε.le
  · exact congrArg φ he

/-- An injective piecewise-affine map of a neighbourhood onto one in the ambient set carries a
germ on a cone to a model chart. -/
theorem ModelCone.isLocalModel_image [FiniteDimensional ℝ E] {C m : Set (Fin 3 → ℝ)}
    (hC : ModelCone C m) {X W : Set E} {K : Set (Fin 4 → ℝ)} {F : (Fin 4 → ℝ) → E}
    {x : Fin 4 → ℝ} (hK : IsCompactPolyhedron K) (hn : K ∈ 𝓝 x)
    (hF : IsPiecewiseAffineOn F K) (hFi : InjOn F K) (hFW : F '' K ⊆ W)
    (hFn : F '' K ∈ 𝓝[W] (F x)) (h : HasGerm (F ⁻¹' X) x C) : IsLocalModel X W m (F x) := by
  have h₁ : IsLocalModel (K ∩ F ⁻¹' X) K m x :=
    (hC.isLocalModel h hn).enlarge subset_rfl self_mem_nhdsWithin fun z hz =>
      and_iff_right hz
  refine (h₁.image (GluingSpines.isPLEmbeddingOn_of_injOn hK hF hFi) inter_subset_left
    (mem_of_mem_nhds hn)).enlarge hFW hFn ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨fun hX => ⟨z, ⟨hz, hX⟩, rfl⟩, fun ⟨w, ⟨_, hw⟩, he⟩ => he ▸ hw⟩

end HandleCalculus.Shadow
