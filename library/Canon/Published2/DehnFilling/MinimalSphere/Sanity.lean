/-
Tests for surfaces in filled 3-manifolds and minimal reducing spheres.
-/
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Lemmas.Surgery.UnknotSphereFilling
import Canon.Lemmas.TopManifold.Boundary
import Canon.Published2.DehnFilling
import Canon.Published2.DehnFilling.MinimalSphere
import Canon.Published2.SolidTori.Core
import Canon.Published2.ThreeManifold.ReducingSphere.Sanity

/-!
# Tests for minimal reducing spheres

The number of meridian discs is well defined, and it is the number of punctures.  A reducing sphere
of a filling of an irreducible 3-manifold meets the solid tori.  The product `S¹ × S²` is the
surgery on the unknot with coefficient zero, and there the sphere `{1} × S²` is minimal: it meets
the new solid torus in one disc, and its punctured surface lies off one point.
-/

namespace Published2.DehnFilling.MinimalSphereSanity

open Metric Topology Set

section Properties

variable {ι M : Type*} {g : ι → closedBall (0 : ℂ) 1 × Circle → M} {S : Set M} {m n : ℕ}

/-- Comparison. The punctured surface is the part of the surface in the complement of the cores. -/
theorem puncturedSurface_eq_inter_coresComplement :
    puncturedSurface g S = S ∩ SolidTori.coresComplement fun i => g i ∘ Prod.swap :=
  sdiff_eq _ _

/-- Uniqueness. The number of meridian discs in which a surface meets the solid tori is well
defined. -/
theorem eq_of_meetsInDiscs (hm : MeetsInDiscs g S m) (hn : MeetsInDiscs g S n) : m = n := by
  obtain ⟨F, rfl, hF⟩ := hm
  obtain ⟨G, rfl, hG⟩ := hn
  congr 1
  ext ⟨i, z⟩
  exact (hF i (0, z)).symm.trans (hG i (0, z))

/-- Property. If the solid tori are embedded and disjoint, the punctures of a surface are as many as
its meridian discs. -/
theorem ncard_diff_puncturedSurface (hg : Function.Injective fun p : ι × _ => g p.1 p.2)
    (h : MeetsInDiscs g S n) : (S \ puncturedSurface g S).ncard = n := by
  obtain ⟨F, rfl, hF⟩ := h
  have e : S \ puncturedSurface g S = (fun p : ι × Circle => g p.1 (0, p.2)) '' F := by
    rw [puncturedSurface, sdiff_sdiff_right_self]
    ext x
    constructor
    · rintro ⟨hx, hc⟩
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hc
      exact ⟨(i, z), (hF i (0, z)).1 hx, rfl⟩
    · rintro ⟨⟨i, z⟩, hp, rfl⟩
      exact ⟨(hF i (0, z)).2 hp, mem_iUnion.2 ⟨i, z, rfl⟩⟩
  rw [e, ncard_image_of_injective _ fun p q h => ?_, ncard_coe_finset]
  have := hg (a₁ := (p.1, (0, p.2))) (a₂ := (q.1, (0, q.2))) h
  simp only [Prod.mk.injEq, true_and] at this
  exact Prod.ext this.1 this.2

/-- Property. If some reducing sphere lies off the solid tori, then so does every minimal one. -/
theorem notMem_of_isMinimalReducingSphere [TopologicalSpace M] (h : IsMinimalReducingSphere g S)
    {S' : Set M} (hS' : ThreeManifold.IsReducingSphere S') (hd : ∀ i x, g i x ∉ S') (i : ι)
    (x : closedBall (0 : ℂ) 1 × Circle) : g i x ∉ S := by
  obtain ⟨-, n, ⟨F, rfl, hF⟩, hmin⟩ := h
  have h0 := hmin S' 0 hS' ⟨∅, rfl, fun i x => by simp [hd i x]⟩
  rw [hF, Finset.card_eq_zero.1 (Nat.le_zero.1 h0)]
  exact Finset.notMem_empty _

end Properties

section Irreducible

/-- A collar of a compact set can be shrunk into any neighbourhood of the set. -/
private theorem exists_collar_subset {X M : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace M] {c : X × ℝ → M} (hc : IsOpenEmbedding c) {U : Set M} (hU : IsOpen U)
    (h : ∀ x, c (x, 0) ∈ U) :
    ∃ c' : X × ℝ → M, IsOpenEmbedding c' ∧ (∀ x, c' (x, 0) = c (x, 0)) ∧ range c' ⊆ U := by
  obtain ⟨V, W, -, hW, hXV, hW0, hVW⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hc.continuous)
    (by rintro ⟨x, t⟩ ⟨-, rfl⟩; exact h x)
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW 0 (hW0 rfl)
  let φ : ℝ → ℝ := fun t => ε * (Homeomorph.unitBall t : ℝ)
  have hφ : IsOpenEmbedding φ := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  refine ⟨c ∘ Prod.map id φ, hc.comp (IsOpenEmbedding.id.prodMap hφ), fun x => by simp [φ], ?_⟩
  rintro _ ⟨⟨x, t⟩, rfl⟩
  refine hVW (show (x, φ t) ∈ V ×ˢ W from ⟨hXV (mem_univ x), hεW ?_⟩)
  have h1 : ‖(Homeomorph.unitBall t : ℝ)‖ < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall t).2
  rw [mem_ball_zero_iff, norm_mul, Real.norm_of_nonneg hε.le]
  nlinarith

/-- The open ball inside an embedded closed ball is the image of an open embedding of `ℝ³`. -/
private theorem exists_isOpenEmbedding_range_eq {N : Type*} [TopologicalSpace N]
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})) :
    ∃ e : EuclideanSpace ℝ (Fin 3) → N, IsOpenEmbedding e ∧
      range e = f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
  let i : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    inclusion ball_subset_closedBall
  have hi : IsEmbedding i := IsEmbedding.inclusion ball_subset_closedBall
  have her : range (f ∘ i ∘ Homeomorph.unitBall) =
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    rw [range_comp, range_comp, Homeomorph.unitBall.surjective.range_eq, image_univ]
    congr 1
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact mem_ball_zero_iff.1 y.2
    · exact fun hx => ⟨⟨x, mem_ball_zero_iff.2 hx⟩, rfl⟩
  exact ⟨f ∘ i ∘ Homeomorph.unitBall, ⟨hf.comp (hi.comp Homeomorph.unitBall.isEmbedding),
    her ▸ hfo⟩, her⟩

variable {ι : Type*} [Finite ι] {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]
  {T : ι → Set N} {c : ι → Circle → N} {j : N → M} {g : ι → closedBall (0 : ℂ) 1 × Circle → M}
  {S : Set M} {n : ℕ}

/-- Property. Every reducing sphere of a filling of an irreducible 3-manifold meets one of the new
solid tori. -/
theorem exists_mem_of_isIrreducible (h : IsFillingBy T c j g) (hN : Manifold3.IsIrreducible N)
    (hS : ThreeManifold.IsReducingSphere S) : ∃ i x, g i x ∈ S := by
  obtain ⟨hM, hT, hj, hg, -, hcov, hint, -, -⟩ := h
  obtain ⟨⟨c, hc, rfl⟩, hS⟩ := hS
  by_contra! hd
  let U : Set M := (⋃ i, range (g i))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun i => (hg i).isClosed_range).isOpen_compl
  have hUj : U ⊆ range j := fun y hy => (hcov.ge (mem_univ y)).resolve_right hy
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨c', hc', hc0, hcU⟩ := exists_collar_subset hc hU fun x hx => by
    obtain ⟨i, y, hy⟩ := mem_iUnion.1 hx
    exact hd i y ⟨x, hy.symm⟩
  choose k hk using fun p => hUj (hcU (mem_range_self p))
  have hjk : j ∘ k = c' := funext hk
  have hkc : Continuous k := hj.isInducing.continuous_iff.2 (hjk ▸ hc'.continuous)
  have hkr : range k = j ⁻¹' range c' := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, (hk p).symm⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, hj.injective ((hk p).trans hp)⟩
  have hko : IsOpenEmbedding k := ⟨IsEmbedding.of_comp hkc hj.continuous (hjk ▸ hc'.isEmbedding),
    hkr ▸ hc'.isOpen_range.preimage hj.continuous⟩
  obtain ⟨f, hf, hfo, hfS⟩ := hN k hko
  refine hS ⟨j ∘ f, hj.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    obtain ⟨e, he, her⟩ := exists_isOpenEmbedding_range_eq hf hfo
    obtain ⟨O, hO, hOB⟩ := hj.isInducing.isOpen_iff.1 hfo
    have hB : j '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) = O ∩ U := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩
        refine ⟨hOB.ge hb, fun hy => ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        obtain ⟨t, ht, htb⟩ := (hint i).le ⟨mem_range_self b, hi⟩
        obtain ⟨x, -, hx⟩ := hT i
        have hbT : b ∈ T i := hj.injective htb ▸ ht
        rw [← her] at hb
        exact TopManifold.notMem_boundary_of_mem_source he.toOpenPartialHomeomorph.symm
          (by simpa using hb) (connectedComponentIn_subset _ _ (hx ▸ hbT))
      · rintro ⟨hy, hyU⟩
        obtain ⟨b, rfl⟩ := hUj hyU
        exact ⟨b, hOB.le hy, rfl⟩
    exact hB ▸ hO.inter hU
  · rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun x => (hk _).trans (hc0 x))

end Irreducible

section Examples

/-- The exterior of the unknot and the new solid torus, in the surgery `S¹ × S²` on the unknot with
coefficient zero. -/
theorem isFillingBy_unknot :
    IsFillingBy (fun _ : Fin 1 => Surgery.Unknot.boundaryTorus)
      (fun _ => Surgery.Unknot.longitude) Surgery.Unknot.extEmb
      (fun _ => Surgery.Unknot.torusEmb) :=
  ⟨Surgery.Unknot.isDehnFilling_exterior_longitude.1,
    Surgery.Unknot.isDehnFilling_exterior_longitude.2.1,
    Surgery.Unknot.isDehnFillingGluing_extEmb_torusEmb⟩

/-- Example. In the surgery `S¹ × S²` on the unknot, the sphere `{u} × S²` meets the new solid torus
in one meridian disc. -/
theorem meetsInDiscs_unknot (u : Circle) :
    MeetsInDiscs (fun _ : Fin 1 => Surgery.Unknot.torusEmb)
      (({u} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) 1 := by
  refine ⟨{(0, u)}, Finset.card_singleton _, fun i x => ?_⟩
  have h : (Surgery.Unknot.torusEmb x).1 = x.2 := rfl
  simp [h, Subsingleton.elim i 0]

/-- Example. In the surgery `S¹ × S²` on the unknot with coefficient zero, the sphere `{1} × S²` is
a minimal reducing sphere: no reducing sphere lies off the new solid torus. -/
theorem isMinimalReducingSphere_unknot :
    IsMinimalReducingSphere (fun _ : Fin 1 => Surgery.Unknot.torusEmb)
      (({1} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  refine ⟨ThreeManifold.ReducingSphereSanity.isReducingSphere_singleton_prod 1, 1,
    meetsInDiscs_unknot 1, fun S' m hS' ⟨F, hm, hF⟩ => ?_⟩
  obtain ⟨i, x, hx⟩ := exists_mem_of_isIrreducible isFillingBy_unknot
    (Manifold3.isIrreducible_closedBall_prod_circle.of_homeomorph
      Surgery.Unknot.exteriorSolidTorus) hS'
  exact hm ▸ Finset.card_pos.2 ⟨_, (hF i x).1 hx⟩

/-- Example. Without the core of the new solid torus, the sphere `{u} × S²` of `S¹ × S²` lacks only
its north pole. -/
theorem puncturedSurface_unknot (u : Circle) :
    puncturedSurface (fun _ : Fin 1 => Surgery.Unknot.torusEmb)
      (({u} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) =
    ({u} : Set Circle) ×ˢ {⟨EuclideanSpace.single 2 1, by simp⟩}ᶜ := by
  have h (z : Circle) : Surgery.Unknot.torusEmb (0, z) =
      (z, ⟨EuclideanSpace.single 2 1, by simp⟩) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    ext k
    fin_cases k <;> simp [Surgery.Unknot.torusEmb, Surgery.Unknot.fillEmb, Surgery.Unknot.fillFun,
      Surgery.Unknot.nsq]
  ext ⟨z, v⟩
  simp only [puncturedSurface, mem_sdiff, h, mem_prod, mem_singleton_iff, mem_univ, and_true,
    mem_iUnion, mem_range, Prod.mk.injEq, exists_eq_left', exists_const,
    mem_compl_iff, eq_comm]

/-- Non-example. The solid torus in `S¹ × S²` that a small circle of revolution bounds meets the
sphere `{1} × S²` in two meridian discs and lies off the sphere `{-1} × S²`. For it the sphere
`{1} × S²` is not minimal. -/
theorem not_isMinimalReducingSphere_revolution :
    ∃ g : closedBall (0 : ℂ) 1 × Circle → Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsClosedEmbedding g ∧
      MeetsInDiscs (fun _ : Fin 1 => g) (({1} : Set Circle) ×ˢ univ) 2 ∧
      ¬ IsMinimalReducingSphere (fun _ : Fin 1 => g) (({1} : Set Circle) ×ˢ univ) := by
  let t : closedBall (0 : ℂ) 1 × Circle → ℝ := fun x => (2 + (x.1 : ℂ).re) * (x.2 : ℂ).im / 4
  let g : closedBall (0 : ℂ) 1 × Circle → Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun x => Surgery.Unknot.fillEmb
      (((2 + (x.1 : ℂ).re) * (x.2 : ℂ).re : ℝ) + ((x.1 : ℂ).im : ℝ) * Complex.I, Circle.exp (t x))
  have hre (x : closedBall (0 : ℂ) 1 × Circle) : 1 ≤ 2 + (x.1 : ℂ).re ∧ 2 + (x.1 : ℂ).re ≤ 3 := by
    have := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 x.1.2))
    constructor <;> linarith [this.1, this.2]
  have hz (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  have ht (x : closedBall (0 : ℂ) 1 × Circle) : t x ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨h1, h3⟩ := hre x
    have hs : (x.2 : ℂ).im ^ 2 ≤ 1 := by nlinarith [hz x.2, sq_nonneg (x.2 : ℂ).re]
    have hs' := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hs)
    constructor <;> simp only [t] <;> nlinarith [hs'.1, hs'.2]
  have hinj : InjOn Circle.exp (Icc (-1 : ℝ) Real.pi) :=
    Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])
  have ht' (x : closedBall (0 : ℂ) 1 × Circle) : t x ∈ Icc (-1 : ℝ) Real.pi :=
    ⟨(ht x).1, (ht x).2.trans (by linarith [Real.two_le_pi])⟩
  have hmem (x : closedBall (0 : ℂ) 1 × Circle) (u : Circle) :
      g x ∈ ({u} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ↔
        Circle.exp (t x) = u := by
    have h : (g x).1 = Circle.exp (t x) := rfl
    simp [h]
  have h2 : MeetsInDiscs (fun _ : Fin 1 => g)
      (({1} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) 2 := by
    classical
    refine ⟨{(0, 1), (0, -1)}, ?_, fun i x => (hmem x 1).trans ?_⟩
    · refine Finset.card_pair fun h => ?_
      have := congrArg (fun p : Fin 1 × Circle => (p.2 : ℂ)) h
      norm_num at this
    · have h0 : Circle.exp (t x) = 1 ↔ (x.2 : ℂ).im = 0 := by
        rw [← Circle.exp_zero, hinj.eq_iff (ht' x) ⟨by norm_num, Real.pi_pos.le⟩]
        simp [t, (zero_lt_one.trans_le (hre x).1).ne']
      rw [h0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      simp only [Subsingleton.elim i 0, true_and]
      constructor
      · intro hs
        have hc : (x.2 : ℂ).re * (x.2 : ℂ).re = 1 := by simpa [hs, sq] using hz x.2
        rcases mul_self_eq_one_iff.1 hc with hc | hc
        · exact Or.inl (Circle.ext (Complex.ext hc hs))
        · exact Or.inr (Circle.ext (Complex.ext (by simpa using hc) (by simpa using hs)))
      · rintro (h | h) <;> simp [h]
  have h0 : MeetsInDiscs (fun _ : Fin 1 => g)
      (({-1} : Set Circle) ×ˢ (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) 0 := by
    refine ⟨∅, rfl, fun _ x => (hmem x (-1)).trans ⟨fun h => ?_, by simp⟩⟩
    have hpi : Circle.exp Real.pi = -1 := Circle.ext (by simp)
    have := hinj (ht' x) ⟨by linarith [Real.pi_pos], le_rfl⟩ (h.trans hpi.symm)
    linarith [(ht x).2, Real.two_le_pi]
  refine ⟨g, ?_, h2, fun ⟨_, n, hn, hmin⟩ => ?_⟩
  · have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    refine Continuous.isClosedEmbedding (Surgery.Unknot.isOpenEmbedding_fillEmb.continuous.comp
      (by fun_prop)) fun x y hxy => ?_
    have h := Surgery.Unknot.isOpenEmbedding_fillEmb.injective hxy
    have h1 := congrArg (fun p => (p.1 : ℂ).re) h
    have h2 := congrArg (fun p => (p.1 : ℂ).im) h
    have h3 := hinj (ht' x) (ht' y) (congrArg Prod.snd h)
    simp only [t, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im] at h1 h2 h3
    have hab : 2 + (x.1 : ℂ).re = 2 + (y.1 : ℂ).re := by
      refine (sq_eq_sq₀ (zero_le_one.trans (hre x).1) (zero_le_one.trans (hre y).1)).1 ?_
      linear_combination (2 + (x.1 : ℂ).re) ^ 2 * -hz x.2 + (2 + (y.1 : ℂ).re) ^ 2 * hz y.2 +
        ((2 + (x.1 : ℂ).re) * (x.2 : ℂ).re + (2 + (y.1 : ℂ).re) * (y.2 : ℂ).re) * h1 +
        4 * ((2 + (x.1 : ℂ).re) * (x.2 : ℂ).im + (2 + (y.1 : ℂ).re) * (y.2 : ℂ).im) * h3
    have hne : 2 + (y.1 : ℂ).re ≠ 0 := (zero_lt_one.trans_le (hre y).1).ne'
    rw [hab] at h1 h3
    refine Prod.ext (Subtype.ext (Complex.ext (by linarith) (by linarith)))
      (Circle.ext (Complex.ext (mul_left_cancel₀ hne (by linarith))
        (mul_left_cancel₀ hne (by linarith))))
  · have := hmin _ 0 (ThreeManifold.ReducingSphereSanity.isReducingSphere_singleton_prod (-1)) h0
    have := eq_of_meetsInDiscs hn h2
    omega

end Examples

end Published2.DehnFilling.MinimalSphereSanity
