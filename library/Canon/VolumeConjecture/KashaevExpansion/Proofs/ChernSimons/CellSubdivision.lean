/-
Subdivision of a cell into small pieces and the integral over the cell.
-/
import Canon.Lemmas.ExtendedBloch.CuspChains
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.AffinePieces
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedIntegrals

/-!
# Subdivision of a cell

The chain of small simplices of a singular simplex `σ` is a chain of the simplices `σ ∘ a` with
`a` affine, and the signed integrals of an integrable function over the pieces `a` add up to its
integral over the simplex. For a cell of hyperbolic space with ideal vertices and a density that
vanishes in the balls at the ideal points, the simplices of its relative chain are smooth and their
integrals add up to the integral over the cell.

Route: the chain is computed for the identity of the standard simplex and the pulled back cover,
where a tuple is recovered from its affine simplex, and is then pushed forward.

## Main results

* `VolumeConjecture.Expansion.exists_toSmall_eq_real`
* `VolumeConjecture.Expansion.isSmoothOnSimplex_of_mem_toRelative`
* `VolumeConjecture.Expansion.sum_simplexIntegral_toRelative`
-/

noncomputable section

open MeasureTheory Set Finsupp SingularSubdivision
open TupleComplex (Chain bdry)
open Manifold (affineSimplex)

namespace VolumeConjecture.Expansion

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed integrals over a boundary add up to zero. -/
theorem linearCombination_pieceIntegral_bdry {f : (Fin n → ℝ) → E}
    (hf : IntegrableOn f (affineSimplex n)) (c : Chain (Splx n) (n + 2)) :
    linearCombination ℤ (pieceIntegral f) (bdry (Splx n) (n + 1) c) = 0 := by
  suffices h : linearCombination ℤ (pieceIntegral f) ∘ₗ bdry (Splx n) (n + 1) = 0 from
    LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simpa [TupleComplex.bdry_single, linearCombination_single] using sum_pieceIntegral_eq_zero hf w

/-- The signed integrals over a chain in a facet vanish. -/
theorem linearCombination_pieceIntegral_map_face (f : (Fin (n + 1) → ℝ) → E) (i : Fin (n + 2))
    (c : Chain (Splx n) (n + 2)) :
    linearCombination ℤ (pieceIntegral f) (TupleComplex.map (face n i) (n + 2) c) = 0 := by
  suffices h : linearCombination ℤ (pieceIntegral f) ∘ₗ TupleComplex.map (face n i) (n + 2) = 0
    from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, TupleComplex.map_single, linearCombination_single, one_smul,
    LinearMap.zero_apply]
  refine pieceIntegral_eq_zero_of_apply_eq_zero f i fun k => ?_
  change (stdSimplex.map i.succAbove (w k)) i = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [Fin.succAbove_ne]

/-- A tuple is recovered from its affine simplex. -/
theorem affine_injective {k : ℕ} :
    Function.Injective fun w : Fin (k + 1) → Splx n => affine w := fun v w h =>
  funext fun i => by rw [← affine_vertex v i, ← affine_vertex w i]; exact DFunLike.congr_fun h _

/-- The small pieces of the standard simplex and the integrals over them. -/
theorem exists_toSmall_id_eq_real {𝒰 : Set (Set (Splx (n + 1)))}
    (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ) :
    ∃ c : Chain (Splx (n + 1)) (n + 2),
      toSmall 𝒰 (n + 1) (single (ContinuousMap.id _) 1)
          = real (ContinuousMap.id _) (n + 1) c ∧
      (∀ w ∈ c.support, IsSmall 𝒰 (affine w)) ∧
      ∀ f : (Fin (n + 1) → ℝ) → E, IntegrableOn f (affineSimplex (n + 1)) →
        linearCombination ℤ (pieceIntegral f) c = ∫ x in affineSimplex (n + 1), f x := by
  classical
  set ι := ContinuousMap.id (Splx (n + 1))
  let G : ∀ m, ℕ → Chain (Splx m) (m + 2) := fun m D => ∑ j ∈ Finset.range D,
    TupleComplex.hty bary (m + 1) ((TupleComplex.sd bary (m + 1))^[j] (single (vertices m) 1))
  have hhop : ∀ (m : ℕ) (σ : C(Splx m, Splx (n + 1))),
      hop 𝒰 m (single σ 1) = real σ (m + 1) (G m (depth 𝒰 σ)) := fun m σ => by
    simp only [hop_single, Dsum_apply, Sd_iterate_single, Th_real, G, map_sum]
  set c : Chain (Splx (n + 1)) (n + 2) :=
    single (vertices (n + 1)) 1 - bdry _ (n + 2) (G (n + 1) (depth 𝒰 ι))
      - ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          TupleComplex.map (face n i) (n + 2) (G n (depth 𝒰 (ι.comp (face n i))))
  have hc : toSmall 𝒰 (n + 1) (single ι 1) = real ι (n + 1) c := by
    simp only [c, toSmall, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub,
      map_sum, map_smul, sbdry_single, real_vertices, hhop, sbdry_real, face_eq_affine,
      real_comp_affine]
  refine ⟨c, hc, fun w hw => ?_, fun f hf => ?_⟩
  · have hs := smallSupp_toSmall h𝒰 (single ι 1)
    rw [hc] at hs
    refine hs _ ?_
    have hinj : Function.Injective fun w : Fin (n + 2) → Splx (n + 1) => ι.comp (affine w) :=
      fun v w h => affine_injective (by simpa [ι] using h)
    rw [real, lmapDomain_apply, mapDomain_support_of_injective hinj]
    exact Finset.mem_image.2 ⟨w, hw, by simp [ι]⟩
  · simp only [c, map_sub, map_sum, map_smul, linearCombination_pieceIntegral_bdry hf,
      linearCombination_pieceIntegral_map_face, linearCombination_single, one_smul, smul_zero,
      Finset.sum_const_zero, sub_zero, pieceIntegral_vertices]

variable {X : Type*} [TopologicalSpace X]

/-- **Subdivision of a cell**: the small pieces of a simplex are its affine pieces, and the
signed integrals over them add up to the integral over the simplex. -/
theorem exists_toSmall_eq_real {𝒰 : Set (Set X)} (h𝒰 : ⋃ U ∈ 𝒰, interior U = univ)
    (σ : C(Splx (n + 1), X)) :
    ∃ c : Chain (Splx (n + 1)) (n + 2),
      toSmall 𝒰 (n + 1) (single σ 1) = real σ (n + 1) c ∧
      (∀ w ∈ c.support, IsSmall 𝒰 (σ.comp (affine w))) ∧
      ∀ f : (Fin (n + 1) → ℝ) → E, IntegrableOn f (affineSimplex (n + 1)) →
        linearCombination ℤ (pieceIntegral f) c = ∫ x in affineSimplex (n + 1), f x := by
  set 𝒱 := preimage σ '' 𝒰
  have hsmall : ∀ (k : ℕ) (τ : C(Splx k, Splx (n + 1))),
      IsSmall 𝒰 (σ.comp τ) ↔ IsSmall 𝒱 τ := fun k τ => by
    simp only [IsSmall, 𝒱, exists_mem_image, ← image_subset_iff, ← range_comp]
    rfl
  have h𝒱 : ⋃ V ∈ 𝒱, interior V = univ := by
    refine eq_univ_of_forall fun t => ?_
    have ht : σ t ∈ ⋃ U ∈ 𝒰, interior U := h𝒰 ▸ mem_univ _
    obtain ⟨U, hU, htU⟩ := mem_iUnion₂.1 ht
    exact mem_iUnion₂.2 ⟨_, mem_image_of_mem _ hU,
      preimage_interior_subset_interior_preimage σ.continuous htU⟩
  obtain ⟨c, hc, hsupp, hint⟩ := exists_toSmall_id_eq_real (E := E) h𝒱
  refine ⟨c, ?_, fun w hw => (hsmall _ _).2 (hsupp w hw), hint⟩
  have h := congrArg (push σ (n + 1)) hc
  rwa [push_toSmall σ hsmall, push_single, push_real, ContinuousMap.comp_id] at h

/-! ### Cells of hyperbolic space with ideal vertices -/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold Topology
open scoped ContDiff

/-- The coordinate determinant of a composite is multiplicative in the inner map. -/
theorem coordinateBasis_det_comp (A : (Fin 3 → ℝ) →L[ℝ] ℂ × ℝ)
    (L : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) :
    coordinateBasis.det (fun j => A (L (Pi.single j 1))) =
      L.det * coordinateBasis.det fun j => A (Pi.single j 1) := by
  let e := Pi.basisFun ℝ (Fin 3)
  have he : (⇑e : Fin 3 → Fin 3 → ℝ) = fun j => Pi.single j 1 :=
    funext fun j => Pi.basisFun_apply ℝ (Fin 3) j
  have h := congrArg (· fun j => L (Pi.single j 1))
    ((coordinateBasis.det.compLinearMap A.toLinearMap).eq_smul_basis_det e)
  have hL : e.det (fun j => L (Pi.single j 1)) = L.det := by
    have h' := e.det_comp L.toLinearMap e
    rw [e.det_self, mul_one, he] at h'
    exact h'
  simp only [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, hL, he, smul_eq_mul]
    at h
  exact h.trans (mul_comm _ _)

/-- A point of the standard simplex has two nonzero weights or is a vertex. -/
theorem exists_pair_ne_zero_or_eq_vertex (t : Splx n) :
    (∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0) ∨ ∃ i, t = stdSimplex.vertex i := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra h0
    simp only [not_exists, not_not] at h0
    simpa [h0] using stdSimplex.sum_eq_one t
  have hne : ∀ j, j ≠ i → t j = 0 := fun j hj => by_contra fun h0 => h ⟨i, j, hj.symm, hi, h0⟩
  refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
  change t j = stdSimplex.vertex (S := ℝ) i j
  rcases eq_or_ne j i with rfl | hj
  · have := stdSimplex.sum_eq_one t
    rw [Finset.sum_eq_single j (fun k _ hk => hne k hk) (by simp)] at this
    simp [this]
  · simp [hne j hj, hj]

variable {G P : Type*} [Group G] [MulAction G UpperHalfSpace] [MulAction G P]
  {B : CuspChains.BallSystem G UpperHalfSpace P}
  {σ : C(Splx 3, B.Hat)} {f : ℂ × ℝ → ℂ}

/-- The density of a cell: the pull back of `f` by the cell read in coordinates. -/
def cellDensity (f : ℂ × ℝ → ℂ) (σ : C(Splx 3, B.Hat)) : (Fin 3 → ℝ) → ℂ :=
  simplexPullback f (simplexCoords (completedCoords ∘ σ))

/-- The density of a cell at a point of the simplex. -/
theorem cellDensity_of_mem (f : ℂ × ℝ → ℂ) (σ : C(Splx 3, B.Hat)) {x : Fin 3 → ℝ}
    (hx : x ∈ affineSimplex 3) :
    cellDensity f σ x = (coordinateBasis.det fun j =>
      fderivWithin ℝ (simplexCoords (completedCoords ∘ σ)) (affineSimplex 3) x (Pi.single j 1)) •
        f (completedCoords (σ (affineSimplex.toStdSimplex ⟨x, hx⟩))) := by
  simp only [cellDensity, simplexPullback, simplexCoords, dif_pos hx]
  rfl

/-- A point of the cell in hyperbolic space is not a vertex. -/
theorem exists_pair_ne_zero_of_mem_range (hvert : ∀ i, ∃ p, σ (stdSimplex.vertex i) = B.ideal p)
    {t : Splx 3} (ht : σ t ∈ range B.incl) : ∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0 := by
  refine (exists_pair_ne_zero_or_eq_vertex t).resolve_right ?_
  rintro ⟨i, rfl⟩
  obtain ⟨p, hp⟩ := hvert i
  obtain ⟨x, hx⟩ := ht
  exact Sum.inl_ne_inr (hx.trans hp)

/-- The points with two nonzero weights, in the coordinates of the simplex. -/
theorem isOpen_exists_pair_ne_zero :
    IsOpen {x : Fin n → ℝ | ∃ a b, a ≠ b ∧ baryCoords x a ≠ 0 ∧ baryCoords x b ≠ 0} := by
  have hcont : ∀ a, IsOpen {x : Fin n → ℝ | baryCoords x a ≠ 0} := fun a =>
    (isOpen_ne (x := (0 : ℝ))).preimage
      ((continuous_apply a).comp (AffineSimplex.contDiff_cons n).continuous)
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact isOpen_iUnion fun a => isOpen_iUnion fun b =>
    isOpen_const.inter ((hcont a).inter (hcont b))

/-- A cell smooth off its vertices is, in the coordinates of the simplex, a smooth map of an open
set containing the simplex without the vertices. -/
theorem exists_contDiffOn_cell (hσ : IsSmoothOffVertices (completedCoords ∘ σ)) :
    ∃ (V : Set (Fin 3 → ℝ)) (g : (Fin 3 → ℝ) → ℂ × ℝ), IsOpen V ∧ ContDiffOn ℝ ∞ g V ∧
      ∀ x (hx : x ∈ affineSimplex 3), (∃ a b, a ≠ b ∧ baryCoords x a ≠ 0 ∧ baryCoords x b ≠ 0) →
        x ∈ V ∧ completedCoords (σ (affineSimplex.toStdSimplex ⟨x, hx⟩)) = g x ∧
          ∀ f, cellDensity f σ x =
            (coordinateBasis.det fun j => fderiv ℝ g x (Pi.single j 1)) • f (g x) := by
  obtain ⟨U, c, hU, hc, heq⟩ := hσ
  have hb : ContDiff ℝ ∞ (baryCoords (n := 3)) := AffineSimplex.contDiff_cons 3
  refine ⟨baryCoords ⁻¹' U, c ∘ baryCoords, hU.preimage hb.continuous,
    hc.comp hb.contDiffOn fun _ h => h, fun x hx hx' => ?_⟩
  obtain ⟨hxU, hxc⟩ := heq (affineSimplex.toStdSimplex ⟨x, hx⟩) hx'
  have hd : DifferentiableAt ℝ (c ∘ baryCoords) x :=
    ((hc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)).comp x
      ((hb.differentiable (by simp)) x)
  have hev : fderivWithin ℝ (simplexCoords (completedCoords ∘ σ)) (affineSimplex 3) x =
      fderiv ℝ (c ∘ baryCoords) x := by
    rw [← hd.fderivWithin (uniqueDiffOn_convex (AffineSimplex.convex 3)
      (AffineSimplex.interior_nonempty 3) x hx)]
    refine Filter.EventuallyEq.fderivWithin_eq_of_mem ?_ hx
    filter_upwards [nhdsWithin_le_nhds (isOpen_exists_pair_ne_zero.mem_nhds hx'),
      self_mem_nhdsWithin] with y hy hyK
    rw [simplexCoords, dif_pos hyK]
    exact (heq (affineSimplex.toStdSimplex ⟨y, hyK⟩) hy).2
  refine ⟨hxU, hxc, fun f => ?_⟩
  rw [cellDensity_of_mem f σ hx, hev]
  exact congrArg (fun z => _ • f z) hxc

/-- The density of a cell vanishes at the points of hyperbolic space over a ball. -/
theorem cellDensity_eq_zero (hf : ∀ p, ∀ x ∈ B.ball p, f (coords x) = 0) {x : Fin 3 → ℝ}
    (hx : x ∈ affineSimplex 3) (hi : σ (affineSimplex.toStdSimplex ⟨x, hx⟩) ∈ range B.incl) {p : P}
    (hp : σ (affineSimplex.toStdSimplex ⟨x, hx⟩) ∈ B.hatBall p) : cellDensity f σ x = 0 := by
  obtain ⟨y, hy⟩ := hi
  rw [← hy] at hp
  rw [cellDensity_of_mem f σ hx, show completedCoords (σ (affineSimplex.toStdSimplex ⟨x, hx⟩)) =
    coords y by rw [← hy]; rfl, hf p y (B.incl_mem_hatBall.1 hp), smul_zero]

/-- In coordinates, the vertices of the simplex form a finite set. -/
theorem finite_not_exists_pair_ne_zero :
    {x : Fin n → ℝ | x ∈ affineSimplex n ∧
      ¬ ∃ a b, a ≠ b ∧ baryCoords x a ≠ 0 ∧ baryCoords x b ≠ 0}.Finite := by
  refine (finite_range fun i => Fin.tail (stdSimplex.vertex (S := ℝ) i : Fin (n + 1) → ℝ)).subset
    fun x ⟨hx, h⟩ => ?_
  obtain ⟨i, hi⟩ :=
    (exists_pair_ne_zero_or_eq_vertex (affineSimplex.toStdSimplex ⟨x, hx⟩)).resolve_left h
  refine ⟨i, ?_⟩
  change Fin.tail (stdSimplex.vertex (S := ℝ) i : Fin (n + 1) → ℝ) = x
  rw [← hi]
  exact Fin.tail_cons _ _

/-- A completed ball is a neighbourhood of its ideal point. -/
theorem hatBall_mem_nhds_ideal (p : P) : B.hatBall p ∈ 𝓝 (B.ideal p) := by
  obtain ⟨U, hU, hpU⟩ := mem_iUnion₂.1 (B.iUnion_interior_cover.ge (mem_univ (B.ideal p)))
  rcases hU with rfl | ⟨q, rfl⟩
  · obtain ⟨x, hx⟩ := interior_subset hpU
    exact (Sum.inl_ne_inr hx).elim
  · obtain rfl := B.ideal_mem_hatBall.1 (interior_subset hpU)
    exact mem_interior_iff_mem_nhds.1 hpU

/-- Near a vertex the density of a cell is zero off the vertices. -/
theorem eventually_cellDensity_eq_zero
    (hoff : ∀ t, (∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0) → σ t ∈ range B.incl)
    (hvert : ∀ i, ∃ p, σ (stdSimplex.vertex i) = B.ideal p)
    (hf : ∀ p, ∀ x ∈ B.ball p, f (coords x) = 0) {x : Fin 3 → ℝ} (hx : x ∈ affineSimplex 3)
    (hxv : ¬ ∃ a b, a ≠ b ∧ baryCoords x a ≠ 0 ∧ baryCoords x b ≠ 0) :
    ∀ᶠ z in 𝓝[affineSimplex 3] x, (∃ a b, a ≠ b ∧ baryCoords z a ≠ 0 ∧ baryCoords z b ≠ 0) →
      cellDensity f σ z = 0 := by
  obtain ⟨i, hi⟩ :=
    (exists_pair_ne_zero_or_eq_vertex (affineSimplex.toStdSimplex ⟨x, hx⟩)).resolve_left hxv
  obtain ⟨p, hp⟩ := hvert i
  have hcont : Continuous fun z : affineSimplex 3 => σ (affineSimplex.toStdSimplex z) :=
    σ.continuous.comp (Continuous.subtype_mk
      ((AffineSimplex.contDiff_cons 3).continuous.comp continuous_subtype_val) _)
  have hmem := hcont.continuousAt.preimage_mem_nhds (x := ⟨x, hx⟩) (t := B.hatBall p)
    (by rw [hi, hp]; exact hatBall_mem_nhds_ideal p)
  have hW : {z : Fin 3 → ℝ | ∀ hz : z ∈ affineSimplex 3,
      σ (affineSimplex.toStdSimplex ⟨z, hz⟩) ∈ B.hatBall p} ∈ 𝓝[affineSimplex 3] x :=
    (preimage_coe_mem_nhds_subtype (a := ⟨x, hx⟩)).1
      (Filter.mem_of_superset hmem fun _ hz _ => hz)
  filter_upwards [hW, self_mem_nhdsWithin] with z hz hzK hzO
  exact cellDensity_eq_zero hf hzK (hoff _ hzO) (hz hzK)

/-- The density of a cell is integrable. -/
theorem integrableOn_cellDensity (hσ : IsSmoothOffVertices (completedCoords ∘ σ))
    (hoff : ∀ t, (∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0) → σ t ∈ range B.incl)
    (hvert : ∀ i, ∃ p, σ (stdSimplex.vertex i) = B.ideal p)
    (hfc : ContinuousOn f {y | 0 < y.2}) (hf : ∀ p, ∀ x ∈ B.ball p, f (coords x) = 0) :
    IntegrableOn (cellDensity f σ) (affineSimplex 3) := by
  classical
  obtain ⟨V, g, hV, hg, hval⟩ := exists_contDiffOn_cell hσ
  set O := {x : Fin 3 → ℝ | ∃ a b, a ≠ b ∧ baryCoords x a ≠ 0 ∧ baryCoords x b ≠ 0}
  let d : (Fin 3 → ℝ) → ℂ := fun x => if x ∈ O then cellDensity f σ x else 0
  have hcont : ContinuousOn d (affineSimplex 3) := by
    intro x hx
    by_cases hxO : x ∈ O
    · obtain ⟨hxV, hxg, -⟩ := hval x hx hxO
      obtain ⟨y, hy⟩ := hoff (affineSimplex.toStdSimplex ⟨x, hx⟩) hxO
      have hpos : 0 < (g x).2 := by
        rw [← hxg, ← hy]
        exact y.2
      have hd : ContinuousAt (fun z => fderiv ℝ g z) x :=
        (hg.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt (hV.mem_nhds hxV)
      have hdet : ContinuousAt
          (fun z => coordinateBasis.det fun j => fderiv ℝ g z (Pi.single j 1)) x := by
        simp only [Module.Basis.det_apply]
        refine (continuous_id.matrix_det).continuousAt.comp (g := Matrix.det)
          (f := fun z => coordinateBasis.toMatrix fun j => fderiv ℝ g z (Pi.single j 1)) ?_
        refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
        exact ((coordinateBasis.coord i).toContinuousLinearMap.continuous.continuousAt).comp
          (hd.clm_apply continuousAt_const)
      have hfg : ContinuousAt (fun z => f (g z)) x :=
        (hfc.continuousAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hpos)).comp
          (hg.continuousOn.continuousAt (hV.mem_nhds hxV))
      refine (hdet.smul hfg).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (isOpen_exists_pair_ne_zero.mem_nhds hxO),
          self_mem_nhdsWithin] with z hz hzK
        exact (if_pos hz).trans ((hval z hzK hz).2.2 f)
      · exact (if_pos hxO).trans ((hval x hx hxO).2.2 f)
    · refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq ?_ (if_neg hxO)
      filter_upwards [eventually_cellDensity_eq_zero hoff hvert hf hx hxO] with z hz
      by_cases hzO : z ∈ O
      · exact (if_pos hzO).trans (hz hzO)
      · exact if_neg hzO
  refine (hcont.integrableOn_compact (AffineSimplex.isCompact 3)).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_affineSimplex, ae_restrict_of_ae
    (measure_eq_zero_iff_ae_notMem.1
      ((finite_not_exists_pair_ne_zero (n := 3)).measure_zero volume))]
    with x hx hx'
  exact if_pos (by_contra fun h => hx' ⟨hx, h⟩)

/-- A piece of the cell in hyperbolic space is smooth and has as integral the signed integral of
the density of the cell. -/
theorem isSmoothOnSimplex_and_simplexIntegral_eq
    (hσ : IsSmoothOffVertices (completedCoords ∘ σ))
    (hvert : ∀ i, ∃ p, σ (stdSimplex.vertex i) = B.ideal p) (w : Fin 4 → Splx 3)
    (hw : range ⇑(σ.comp (affine w)) ⊆ range B.incl) :
    IsSmoothOnSimplex 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) 3 (coords ∘ B.restrict (σ.comp (affine w)) hw) ∧
      ∀ f, simplexIntegral f (coords ∘ B.restrict (σ.comp (affine w)) hw) =
        pieceIntegral (cellDensity f σ) w := by
  have hpair : ∀ t, ∃ a b, a ≠ b ∧ affine w t a ≠ 0 ∧ affine w t b ≠ 0 := fun t =>
    exists_pair_ne_zero_of_mem_range hvert (hw ⟨t, rfl⟩)
  have hcoords : ∀ t, coords (B.restrict (σ.comp (affine w)) hw t) =
      completedCoords (σ (affine w t)) := fun t => by
    have h := B.incl_restrict (σ.comp (affine w)) hw t
    rw [ContinuousMap.comp_apply] at h
    rw [← h]
    rfl
  refine ⟨?_, fun f => ?_⟩
  · obtain ⟨U, c, hU, hc, heq⟩ := hσ
    have hA : ContDiff ℝ ∞ fun (s : Fin 4 → ℝ) (l : Fin 4) => ∑ k, s k * w k l :=
      contDiff_pi.2 fun l => ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).mul contDiff_const
    refine ⟨(fun s l => ∑ k, s k * w k l) ⁻¹' U, c ∘ fun s l => ∑ k, s k * w k l,
      hU.preimage hA.continuous, fun s hs => (heq (affine w ⟨s, hs⟩) (hpair ⟨s, hs⟩)).1,
      (hc.comp hA.contDiffOn fun _ h => h).contMDiffOn, fun t => ?_⟩
    exact ((heq (affine w t) (hpair t)).2.symm.trans (hcoords t).symm)
  · obtain ⟨V, g, hV, hg, hval⟩ := exists_contDiffOn_cell hσ
    have hmem : ∀ x (hx : x ∈ affineSimplex 3),
        ∃ a b, a ≠ b ∧ baryCoords (pieceMap w x) a ≠ 0 ∧ baryCoords (pieceMap w x) b ≠ 0 :=
      fun x hx => by simpa only [baryCoords_pieceMap w hx] using hpair _
    have heq : ∀ x (hx : x ∈ affineSimplex 3),
        simplexCoords (coords ∘ B.restrict (σ.comp (affine w)) hw) x = g (pieceMap w x) := by
      intro x hx
      rw [simplexCoords, dif_pos hx, Function.comp_apply, hcoords, affine_toStdSimplex w hx]
      exact (hval _ (pieceMap_mem w hx) (hmem x hx)).2.1
    rw [simplexIntegral, pieceIntegral, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_affineSimplex fun x hx => ?_
    obtain ⟨hxV, -, hxd⟩ := hval _ (pieceMap_mem w hx) (hmem x hx)
    have hd : fderivWithin ℝ (simplexCoords (coords ∘ B.restrict (σ.comp (affine w)) hw))
        (affineSimplex 3) x = (fderiv ℝ g (pieceMap w x)).comp (pieceLinear w) :=
      ((((hg.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hxV)).hasFDerivAt.comp x
        (hasFDerivAt_pieceMap w x)).hasFDerivWithinAt.congr heq (heq x hx)).fderivWithin
          (uniqueDiffOn_convex (AffineSimplex.convex 3) (AffineSimplex.interior_nonempty 3) x hx)
    simp only [simplexPullback, hd, hxd, heq x hx, ContinuousLinearMap.comp_apply,
      coordinateBasis_det_comp, det_pieceLinear, smul_smul]

/-- The signed integral of the density of a cell over a piece in a completed ball is zero. -/
theorem pieceIntegral_cellDensity_eq_zero
    (hoff : ∀ t, (∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0) → σ t ∈ range B.incl)
    (hf : ∀ p, ∀ x ∈ B.ball p, f (coords x) = 0) (w : Fin 4 → Splx 3) {p : P}
    (hp : range ⇑(σ.comp (affine w)) ⊆ B.hatBall p) :
    pieceIntegral (cellDensity f σ) w = 0 := by
  rw [pieceIntegral_eq_sign_smul, setIntegral_eq_zero_of_ae_eq_zero, smul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    ((finite_not_exists_pair_ne_zero (n := 3)).measure_zero volume)] with y hy hyw
  obtain ⟨x, hx, rfl⟩ := hyw
  refine cellDensity_eq_zero hf (pieceMap_mem w hx)
    (hoff _ (by_contra fun h => hy ⟨pieceMap_mem w hx, h⟩)) (p := p) ?_
  rw [← affine_toStdSimplex w hx]
  exact hp ⟨_, rfl⟩

/-- **The simplices of the relative chain of a cell are smooth.** -/
theorem isSmoothOnSimplex_of_mem_toRelative (hσ : IsSmoothOffVertices (completedCoords ∘ σ))
    (hvert : ∀ i, ∃ p, σ (stdSimplex.vertex i) = B.ideal p)
    {τ : {τ : C(Splx 3, UpperHalfSpace) // ∀ p, ¬ range τ ⊆ B.ball p}}
    (hτ : Sum.inl τ ∈ (B.toRelative 3 (single σ 1)).support) :
    IsSmoothOnSimplex 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) 3 (coords ∘ τ.1) := by
  classical
  obtain ⟨c, hc, -, -⟩ := exists_toSmall_eq_real (E := ℂ) B.iUnion_interior_cover σ
  rw [CuspChains.BallSystem.toRelative, LinearMap.comp_apply, hc, real, lmapDomain_apply,
    linearCombination_mapDomain] at hτ
  obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 (support_apply_subset _ _ hτ)
  rw [linearCombination_single, one_smul, Function.comp_apply,
    CuspChains.BallSystem.reduceHat] at hw
  by_cases hi : range ⇑(σ.comp (affine w)) ⊆ range B.incl
  · rw [dif_pos hi] at hw
    by_cases hb : ∀ p, ¬ range ⇑(B.restrict _ hi) ⊆ B.ball p
    · rw [B.reduce_of_forall hb] at hw
      rw [Sum.inl.inj (Finset.mem_singleton.1 (support_single_subset hw))]
      exact (isSmoothOnSimplex_and_simplexIntegral_eq hσ hvert w hi).1
    · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 hb
      simp [B.reduce_succ_of_subset hp] at hw
  · rw [dif_neg hi, dif_neg (by simp), Finsupp.support_zero] at hw
    exact absurd hw (Finset.notMem_empty _)

/-- **The integrals over the relative chain of a cell add up to the integral over the cell.** -/
theorem sum_simplexIntegral_toRelative (hσ : IsSmoothOffVertices (completedCoords ∘ σ))
    (hoff : ∀ t, (∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0) → σ t ∈ range B.incl)
    (hvert : ∀ i, ∃ p, σ (stdSimplex.vertex i) = B.ideal p)
    (hfc : ContinuousOn f {y | 0 < y.2}) (hf : ∀ p, ∀ x ∈ B.ball p, f (coords x) = 0) :
    ((B.toRelative 3 (single σ 1)).sum fun s k =>
        k • Sum.elim (fun τ => simplexIntegral f (coords ∘ τ.1)) (fun _ => 0) s) =
      simplexIntegral f (completedCoords ∘ σ) := by
  classical
  obtain ⟨c, hc, hsmall, hint⟩ := exists_toSmall_eq_real (E := ℂ) B.iUnion_interior_cover σ
  rw [show simplexIntegral f (completedCoords ∘ σ) = ∫ x in affineSimplex 3, cellDensity f σ x
    from rfl, ← hint _ (integrableOn_cellDensity hσ hoff hvert hfc hf), ← linearCombination_apply,
    CuspChains.BallSystem.toRelative, LinearMap.comp_apply, hc, real, lmapDomain_apply,
    linearCombination_mapDomain, linearCombination_linearCombination, linearCombination_apply ℤ c,
    linearCombination_apply ℤ c]
  refine Finset.sum_congr rfl fun w hw => congrArg (c w • ·) ?_
  set val : B.Simplex 3 → ℂ :=
    Sum.elim (fun τ => simplexIntegral f (coords ∘ τ.1)) fun _ => 0
  by_cases hi : range ⇑(σ.comp (affine w)) ⊆ range B.incl
  · rw [Function.comp_apply, CuspChains.BallSystem.reduceHat, dif_pos hi]
    by_cases hb : ∀ p, ¬ range ⇑(B.restrict _ hi) ⊆ B.ball p
    · rw [B.reduce_of_forall hb, linearCombination_single, one_smul]
      exact (isSmoothOnSimplex_and_simplexIntegral_eq hσ hvert w hi).2 f
    · obtain ⟨p, hp⟩ := _root_.not_forall_not.1 hb
      rw [B.reduce_succ_of_subset hp, map_zero]
      refine (pieceIntegral_cellDensity_eq_zero hoff hf w (p := p) ?_).symm
      rintro _ ⟨t, rfl⟩
      rw [← B.incl_restrict _ hi t]
      exact B.incl_mem_hatBall.2 (hp ⟨t, rfl⟩)
  · obtain ⟨U, hU, hwU⟩ := hsmall w hw
    rcases hU with rfl | ⟨p, rfl⟩
    · exact absurd hwU hi
    · rw [Function.comp_apply, B.reduceHat_succ_of_subset hwU, map_zero]
      exact (pieceIntegral_cellDensity_eq_zero hoff hf w hwU).symm

end VolumeConjecture.Expansion

end
