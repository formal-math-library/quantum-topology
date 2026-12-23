/-
Tests for surfaces with coloured banded points and their vector spaces.
-/
import Canon.WRT.BandedPoints
import Canon.Lemmas.WRT.CollarArch
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Checks.PointStateSpace.EmptySurface
import Canon.Lemmas.Supplements.BandedPoints.TurnedInterval
import Canon.Lemmas.WRT.OnceDifferentiable
import Canon.Lemmas.WRT.SurfaceArc
import Canon.Lemmas.WRT.PointStateSpace.Basic
import Canon.Lemmas.WRT.PointStateSpace.Carried
import Canon.Lemmas.WRT.PointStateSpace.EmptyFilling
import Canon.Lemmas.WRT.PointStateSpace.Vectors
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing
import Canon.Lemmas.WRT.PointStateSpace.TorusGluing
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs
import Canon.Lemmas.WRT.SphereLinkPairValue
import Canon.Lemmas.WRT.NonemptyLinkVanishing
import Canon.Lemmas.FurtherTheory.PointStateSpace.SphereValues
import Canon.Lemmas.Skein.Relative.EitherWayModule
import Canon.WRT.TQFT.Sanity

/-!
# Tests for `WRT.BandedPoints` and `WRT.PointStateSpace`

* Every surface with a point has a banded point of every colour; two banded points are disjoint.
* A banded point of colour one has one strand, the middle half of its interval; the strands of a
  cable of two are centred at `-1/2` and `1/2`.
* Without banded points a tangle is the same as a framed link, and the space is `V_p` of the
  surface, vectors going to vectors.  So the space of the surface without points is not zero and
  the 3-sphere has the vector zero where `η` vanishes.
* A 3-manifold whose tangle turns back at a cable has the vector zero; this needs a colour `≥ 2`.
  Such a 3-manifold exists: a ball with a banded point of colour two and a flat arch in the collar,
  while an arch which leaves the interval between the two strands does not turn back.
* Dividing out the turnbacks gives the space of the construction with the Jones–Wenzl idempotents.
* Along a strand of a cable a tangle goes straight into the manifold, and two tangles at the
  same cables glue to a framed link: two arches make a loop in the 3-sphere.
* The directions of the intervals count: a tangle between two banded points of colour one is none
  any more when one of the two intervals is run through backwards, and two tangles make a framed
  link where they meet in equal directions but not if one of two intervals is turned on one side.
* The sphere with one point of colour zero has a space that is not zero where `η` is not zero,
  with one point of colour one the zero space; with two points of colour one, at `p = 3`, a
  vector that is not zero.
* The space depends only on the colours and the intervals with their directions, not on the
  parametrisations or the numbering, and an orientation-preserving diffeomorphism carrying one
  collection onto another identifies the spaces.  Points of colour zero are as good as none.
* The collections of the sources are the ones here with colours in `0, …, p - 2` and an even sum
  on every component: they are exactly given by disjoint arcs with such colours; all even colours
  at most `p - 3` qualify, a single point of odd colour does not, and on a connected surface the
  collections without the parity have the zero space.
* The Jones–Wenzl quotient leaves a colour two: at every odd `p ≥ 5` and primitive `2p`-th root
  the sphere with points of colours two, one and one has a vector which is not zero, although a
  turnback gives zero there.
* The torus, of genus one, has at `p = 3` a solid torus whose vector is not zero: it pairs to
  `1` with the other solid torus of the 3-sphere.
* Where `η`, `δ` and `δ + A⁴ + A⁻⁴` are not zero, as at every primitive tenth root for `p = 5`,
  the torus has two independent vectors, a solid torus without and with its core, with no
  hypothesis on the existence or uniqueness of values; the first glues with the other solid
  torus to the value `η`.
* At every primitive `2p`-th root the torus has at least `d = (p - 1) / 2` independent vectors, and
  two tori have `d ^ 2`.  Every diffeomorphism keeps the surface without points.
* The vectors span, and an assignment of glued values which vanishes on turnbacks is a linear
  functional.
* The module over a ring `R` maps onto the `R`-span of the vectors in the complex space, and where
  no colour is above one it is this span.
* Where `θ_p` has one value on every closed manifold, which holds at `p = 3`, `A = exp (π i / 3)`
  and where `η` vanishes, each test manifold gives one functional: the space is the quotient by
  the radical of one pairing and the turnbacks, and the weight only counts powers of `κ`.
* Dimensions: odd numbers of strands give zero; where `η` vanishes a surface with a point gives
  zero; where values are unique, as at `p = 3`, the empty surface gives a line, and where values
  exist as well so does at `p = 3` every surface with colours at most one that carries a filling,
  the torus among them.
* Upper bounds: at `p = 3`, with values, the sphere with one point of colour two has the zero
  space; with no hypothesis, so has the sphere with one point of colour three at `p = 5`, and at
  `p = 2`, where a circle has the value zero, every surface whose cables have a strand.
-/

namespace WRT.BandedPointsSanity

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

variable {S : ExtendedSurface}

/-! ### Banded points -/

/-- Example. Through every point `x` of the surface there is a banded point of any colour. -/
theorem exists_bandedPoint (x : S.surface.carrier) (c : ℕ) :
    ∃ P : BandedPoints S, P.count = 1 ∧
      ∀ i, P.colour i = c ∧ P.interval i 0 = x ∧ InjOn (P.interval i) (Icc (-1) 1) := by
  obtain ⟨γ, h0, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  exact ⟨⟨1, fun _ => γ, fun _ => c, fun _ => h1, fun _ => h2,
    fun i j t ht s hs h => ⟨Subsingleton.elim i j, h3 ht hs h⟩⟩, rfl,
    fun _ => ⟨rfl, h0, h3⟩⟩

/-- Property. Different banded points are disjoint. -/
theorem disjoint_interval (P : BandedPoints S) {i j : Fin P.count} (h : i ≠ j) :
    Disjoint (P.interval i '' Icc (-1) 1) (P.interval j '' Icc (-1) 1) :=
  Set.disjoint_left.2 fun _ ⟨t, ht, ht'⟩ ⟨s, hs, hs'⟩ =>
    h (P.interval_injective i j t ht s hs (ht'.trans hs'.symm)).1

/-- Property. A banded point is an embedded interval. -/
theorem injOn_interval (P : BandedPoints S) (i : Fin P.count) :
    InjOn (P.interval i) (Icc (-1) 1) :=
  fun t ht s hs h => (P.interval_injective i i t ht s hs h).2

/-- Non-example. A banded point reparametrised so that it starts with velocity zero, by
`t ↦ (t + 1) ^ 2 / 2 - 1`, is no banded point, although it runs once through the same arc in
the same direction. -/
theorem interval_ne_slow_start (P Q : BandedPoints S) (i : Fin P.count) (j : Fin Q.count) :
    P.interval i ≠ Q.interval j ∘ fun t => (t + 1) ^ 2 / 2 - 1 := by
  intro e
  set φ : ℝ → ℝ := fun t => (t + 1) ^ 2 / 2 - 1 with hφ
  have left : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have unique : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) (-1) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc (by norm_num) _ left)
  have maps : Icc (-1 : ℝ) 1 ⊆ φ ⁻¹' Icc (-1) 1 := fun t ht => by
    constructor <;> simp only [hφ] <;> nlinarith [ht.1, ht.2]
  have deriv : HasDerivWithinAt φ 0 (Icc (-1) 1) (-1) := by
    simpa [hφ] using
      (((hasDerivAt_id (-1 : ℝ)).add_const 1).pow 2 |>.div_const 2 |>.sub_const 1).hasDerivWithinAt
  refine P.mfderivWithin_interval_ne_zero i (-1) left ?_
  rw [e, mfderivWithin_comp (-1 : ℝ)
    ((Q.contMDiffOn_interval j).mdifferentiableOn (by simp) (φ (-1)) (maps left))
    deriv.hasFDerivWithinAt.hasMFDerivWithinAt.mdifferentiableWithinAt maps unique,
    deriv.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin unique,
    ContinuousLinearMap.toSpanSingleton_zero]
  exact ContinuousLinearMap.comp_zero _

/-- Non-example. A banded point reparametrised by `t ↦ (t + t |t|) / 2`, an increasing change of
parameter with a continuous derivative that vanishes nowhere and with no second derivative at `0`,
is no banded point, although it is an embedded interval with the same points and direction. -/
theorem interval_ne_once_differentiable (P Q : BandedPoints S) (i : Fin P.count)
    (j : Fin Q.count) : P.interval i ≠ Q.interval j ∘ fun t => (t + t * |t|) / 2 := by
  intro e
  have hI : Icc (-1 : ℝ) 1 ∈ nhds 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  have hP := (P.contMDiffOn_interval i).contMDiffAt hI
  have hQ := (Q.contMDiffOn_interval j).contMDiffAt hI
  have h0 : P.interval i 0 = Q.interval j 0 := by simpa using congrFun e 0
  set ψ := extChartAt (𝓡 2) (Q.interval j 0)
  have hψ : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ψ (Q.interval j 0) :=
    contMDiffAt_extChartAt
  have hd : deriv (ψ ∘ Q.interval j) 0 ≠ 0 := fun hd => by
    refine Q.mfderivWithin_interval_ne_zero j 0 ⟨by norm_num, by norm_num⟩ ?_
    rw [mfderivWithin_of_mem_nhds hI]
    have hc := mfderiv_comp (0 : ℝ) (hψ.mdifferentiableAt (by simp))
      (hQ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, hd, ContinuousLinearMap.toSpanSingleton_zero]
      at hc
    obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 2)
      (mem_extChartAt_source (I := 𝓡 2) (Q.interval j 0))
    rw [← hA] at hc
    refine ContinuousLinearMap.ext fun v => A.injective ?_
    exact (DFunLike.congr_fun hc v).symm.trans (map_zero A).symm
  obtain ⟨k, hk⟩ : ∃ k, deriv (ψ ∘ Q.interval j) 0 k ≠ 0 := by
    by_contra h
    exact hd (PiLp.ext fun k => not_not.1 (not_exists.1 h k))
  have hG : ContDiffAt ℝ ∞ (ψ ∘ Q.interval j) 0 := (hψ.comp (0 : ℝ) hQ).contDiffAt
  have hH : ContDiffAt ℝ ∞ (ψ ∘ P.interval i) 0 :=
    (ContMDiffAt.comp (0 : ℝ) (h0 ▸ hψ) hP).contDiffAt
  refine OnceDifferentiable.not_contDiffAt_comp_param (G := fun t => (ψ ∘ Q.interval j) t k)
    ((contDiffAt_euclidean.1 hG k).of_le (WithTop.coe_le_coe.2 le_top)) ?_ ?_
  · exact fun h => hk (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hG.differentiableAt (by simp)).hasDerivAt).deriv.symm.trans h)
  · rw [e] at hH
    exact (contDiffAt_euclidean.1 hH k).of_le (WithTop.coe_le_coe.2 le_top)

/-- Value. The surface without points has no banded points and no strands. -/
theorem empty_count : (BandedPoints.empty S).count = 0 ∧
    (BandedPoints.empty S).strandCount = 0 ∧ (BandedPoints.empty S).cableSet = ∅ := by
  refine ⟨rfl, rfl, ?_⟩
  ext x
  simp only [BandedPoints.cableSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨j, -⟩
  exact Fin.elim0 ((finSigmaFinEquiv.symm j).1 : Fin 0)

/-- Value. The one strand of a cable of one is centred in the middle and covers half of the
interval; the two strands of a cable of two are centred at `-1/2` and `1/2`. -/
theorem cableCentre_values :
    Skein.cableCentre 1 0 = 0 ∧ (∀ t, Skein.cableStrand 1 0 t = t / 2) ∧
      Skein.cableCentre 2 0 = -(1 / 2) ∧ Skein.cableCentre 2 1 = 1 / 2 := by
  refine ⟨?_, fun t => ?_, ?_, ?_⟩ <;>
    simp [Skein.cableStrand, Skein.cableCentre] <;> norm_num

/-- Property. The strands of a cable lie inside the interval, and neighbouring ones are
disjoint. -/
theorem cableStrand_mem {n : ℕ} (k : Fin n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Skein.cableStrand n k t ∈ Icc (-1 : ℝ) 1 ∧
      ∀ k' : Fin n, (k : ℕ) + 1 = k' → ∀ t' ∈ Icc (-1 : ℝ) 1,
        Skein.cableStrand n k t < Skein.cableStrand n k' t' := by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hrw : ∀ (j : Fin n) (u : ℝ),
      Skein.cableStrand n j u = -1 + ((4 : ℝ) * j + 2 + u) / (2 * n) := fun j u => by
    simp only [Skein.cableStrand, Skein.cableCentre]
    field_simp
    ring
  refine ⟨⟨?_, ?_⟩, fun k' hk' t' ht' => ?_⟩
  · rw [hrw, le_add_iff_nonneg_right]
    have := k.1.cast_nonneg (α := ℝ)
    exact div_nonneg (by linarith [ht.1]) (by linarith)
  · rw [hrw, neg_add_le_iff_le_add, div_le_iff₀ (by linarith)]
    linarith [ht.2]
  · rw [hrw, hrw, add_lt_add_iff_left, div_lt_div_iff_of_pos_right (by linarith)]
    have hkk : ((k' : ℕ) : ℝ) = k + 1 := by exact_mod_cast hk'.symm
    linarith [ht.2, ht'.1]

/-! ### Tangles without points -/

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- Property. A tangle without banded points is a framed link, a finite family of disjoint
embedded annuli in the interior. -/
theorem isTangle_empty_imp {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X}
    (h : (BandedPoints.empty S).IsTangle c L) :
    ∃ Λ : Skein.FramedLink (𝓡∂ (2 + 1)) X, (Λ : Set X) = L := by
  obtain ⟨⟨-, n, m, b, a, ⟨hb, -, -, -, -, -, -, hend, -⟩, rfl⟩, -⟩ := h
  have hm : IsEmpty (Fin m) := ⟨fun j => by
    obtain ⟨i, -⟩ := hend j
    exact Fin.elim0 ((finSigmaFinEquiv.symm i).1 : Fin 0)⟩
  refine ⟨⟨Skein.bandSet b ∪ Skein.arcSet a, n, b, hb, ?_⟩, rfl⟩
  rw [Set.union_eq_left]
  rintro x ⟨j, -⟩
  exact isEmptyElim j

/-- Property. Bands which end at the strands of the cables, along their directions, and are
products near the boundary form a tangle: they are transverse to the boundary by themselves. -/
theorem isTangle_of_product {P : BandedPoints S} {E : ExtendedSurface} (M : ExtendedBordismB E S)
    {L : Set M.toBordismB.carrier} {n m : ℕ} {b : Fin n → ℝ × ℝ → M.toBordismB.carrier}
    {a : Fin m → ℝ × ℝ → M.toBordismB.carrier}
    (h : Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun j t => M.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t)) b a)
    (hL : L = Skein.bandSet b ∪ Skein.arcSet a) {ε : ℝ} (hε : 0 < ε)
    (h' : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < ε →
      (M.toBordismB.outCollar q ∈ L ↔ q.2 ∈ P.cableSet)) :
    P.IsTangle M.toBordismB.outCollar L :=
  .of_outCollar ⟨n, m, b, a, h, hL⟩ hε h'

/-- Property. A framed link in a 3-manifold with boundary the surface is a tangle without banded
points: it keeps away from a thinner collar. -/
theorem isTangle_empty_of_framedLink {E : ExtendedSurface} (M : ExtendedBordismB E S)
    (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    (BandedPoints.empty S).IsTangle M.toBordismB.outCollar
      (Λ : Set M.toBordismB.carrier) := by
  obtain ⟨n, b, hb, hK⟩ := Λ.exists_bands
  have hK' : (Λ : Set M.toBordismB.carrier) = Skein.bandSet b := hK
  refine ⟨Λ.isDirectedRelLink_univ _, ?_⟩
  have hcompact : IsCompact (Λ : Set M.toBordismB.carrier) := by
    have hsweep : Skein.bandSet b =
        ⋃ i, b i '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      ext x
      simp only [Skein.bandSet, mem_ofPred_eq, mem_iUnion, mem_image]
      constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        refine ⟨i, (Int.fract s, t), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
          abs_le.1 ht⟩, ?_⟩
        have hper : Function.Periodic (fun u => b i (u, t)) 1 := fun u => hb.2.1 i u t
        have h1 := hper.sub_int_mul_eq (x := s) ⌊s⌋
        rw [mul_one] at h1
        exact h1
      · rintro ⟨i, ⟨s, t⟩, ⟨-, ht⟩, rfl⟩
        exact ⟨i, s, t, abs_le.2 ht, rfl⟩
    rw [hK', hsweep]
    exact isCompact_iUnion fun i =>
      (isCompact_Icc.prod isCompact_Icc).image (hb.1 i).continuous
  set c := M.toBordismB.outCollar
  have hc : Continuous c := M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous
  have hopen : IsOpen (c ⁻¹' (Λ : Set M.toBordismB.carrier)ᶜ) :=
    hcompact.isClosed.isOpen_compl.preimage hc
  have hsub : ({Manifold.halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ
      (univ : Set S.surface.carrier) ⊆ c ⁻¹' (Λ : Set M.toBordismB.carrier)ᶜ := by
    rintro ⟨h, y⟩ ⟨hh : h = _, -⟩ hmem
    subst hh
    rw [hK'] at hmem
    obtain ⟨i, s, t, ht, hst⟩ := hmem
    refine (ModelWithCorners.disjoint_interior_boundary (M := M.toBordismB.carrier)
      (I := 𝓡∂ (2 + 1))).le_bot ⟨hb.2.2.2.2 i s t ht, ?_⟩
    rw [hst, M.toBordismB.boundary_eq]
    exact Or.inr ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩
  obtain ⟨u, v, hu, -, hu0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  obtain ⟨w, hw, rfl⟩ := isOpen_induced_iff.1 hu
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hw.mem_nhds (hu0 rfl))
  refine ⟨δ, hδ, fun q hq => iff_of_false (fun hmem => huv ⟨hball ?_, hv trivial⟩ hmem) ?_⟩
  · rw [Metric.mem_ball]
    have hq0 : (0 : ℝ) ≤ q.1.1 0 := q.1.2
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs,
      Real.sqrt_sq_eq_abs]
    simpa [Manifold.halfLineMk, abs_of_nonneg hq0, Manifold.halfLineCoord] using hq
  · rw [empty_count.2.2]
    exact id

/-! ### The vector space -/

/-- The generators without banded points are those of `WRT.StateSpace`. -/
def fillingEquiv (S : ExtendedSurface) : Filling S ≃ PointFilling (BandedPoints.empty S) where
  toFun F := ⟨F.1, F.2.1, F.2.2, isTangle_empty_of_framedLink F.2.1 F.2.2⟩
  invFun F := ⟨F.1, F.2.1, (isTangle_empty_imp F.2.2.2).choose⟩
  left_inv := fun ⟨E, M, L⟩ => by
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    exact Skein.FramedLink.ext
      (isTangle_empty_imp (isTangle_empty_of_framedLink M L)).choose_spec
  right_inv := fun ⟨E, M, L⟩ => by
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))))
    exact (isTangle_empty_imp L.2).choose_spec

/-- Property. No banded point, no turnback. -/
theorem not_hasTurnback_empty (F : PointFilling (BandedPoints.empty S)) : ¬ F.HasTurnback :=
  fun ⟨i, _⟩ => Fin.elim0 i

/-- Property. A turnback needs a point of colour at least two. -/
theorem exists_two_le_colour {P : BandedPoints S} {F : PointFilling P} (h : F.HasTurnback) :
    ∃ i, 2 ≤ P.colour i := by
  obtain ⟨i, k, k', δ, hk, -⟩ := h
  exact ⟨i, by omega⟩

/-- Property. With no banded points the space is `V_p` of the surface: there is a linear
isomorphism which carries the vector of every 3-manifold with framed link to its vector. -/
theorem exists_linearEquiv_stateSpace (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) :
    ∃ e : StateSpace p A S ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S),
      ∀ (F : ExtendedSurface) [IsEmpty F.surface.carrier] (M : ExtendedBordismB F S)
        (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
        (hL : (BandedPoints.empty S).IsTangle M.toBordismB.outCollar
          (L : Set M.toBordismB.carrier)),
        e (StateSpace.mk p A M L) =
          PointStateSpace.mk p A ⟨⟨F, inferInstance⟩, M, L, hL⟩ := by
  let d : (Filling S →₀ ℂ) ≃ₗ[ℂ] (PointFilling (BandedPoints.empty S) →₀ ℂ) :=
    Finsupp.domLCongr (fillingEquiv S)
  have hlin : ∀ (z : PointFilling (BandedPoints.empty S) → ℂ) (a : Filling S →₀ ℂ),
      Finsupp.linearCombination ℂ z (d a) =
        Finsupp.linearCombination ℂ (z ∘ fillingEquiv S) a := fun z a => by
    simp [d, Finsupp.domLCongr_apply, Finsupp.linearCombination_mapDomain,
      Finsupp.equivMapDomain_eq_mapDomain]
  have hbot : turnbackSpan (BandedPoints.empty S) = ⊥ := by
    rw [turnbackSpan, show {F : PointFilling (BandedPoints.empty S) | F.HasTurnback} = ∅ from
      eq_empty_iff_forall_notMem.2 not_hasTurnback_empty, Finsupp.supported_empty]
  have hkey : (stateKernel p A S).map d.toLinearMap =
      pointKernel p A (BandedPoints.empty S) ⊔ turnbackSpan (BandedPoints.empty S) := by
    rw [hbot, sup_bot_eq]
    ext x
    rw [Submodule.mem_map_equiv]
    obtain ⟨a, rfl⟩ := d.surjective x
    simp only [LinearEquiv.symm_apply_apply, stateKernel, pointKernel, Submodule.mem_iInf,
      LinearMap.mem_ker, hlin]
    constructor
    · rintro h E' N ⟨K, hK⟩ z
      obtain ⟨K', rfl⟩ := isTangle_empty_imp hK
      exact h E' N K' ⟨z.1 ∘ fillingEquiv S, fun F => z.2 (fillingEquiv S F)⟩
    · intro h E' N K z
      have hK : (BandedPoints.empty S).IsTangle N.reverse.toBordismB.outCollar
          (K : Set N.toBordismB.carrier) := isTangle_empty_of_framedLink N.reverse K
      have hz : (z.1 ∘ (fillingEquiv S).symm) ∘ fillingEquiv S = z.1 := by
        funext F
        simp
      rw [← hz]
      refine h E' N ⟨(K : Set N.toBordismB.carrier), hK⟩ ⟨_, fun G => ?_⟩
      obtain ⟨F, rfl⟩ := (fillingEquiv S).surjective G
      have hz' := z.2 F
      simp only [Equiv.symm_apply_apply]
      exact hz'
  refine ⟨Submodule.Quotient.equiv _ _ d hkey, fun F _ M L hL => ?_⟩
  change Submodule.Quotient.mk (d (Finsupp.single _ 1)) = Submodule.Quotient.mk _
  congr 1
  exact Finsupp.domLCongr_single (fillingEquiv S) _ 1

/-- Property. The vectors of the 3-manifolds with tangles span the space. -/
theorem span_mk_eq_top (p : ℕ) (A : ℂˣ) (P : BandedPoints S) :
    Submodule.span ℂ (range (PointStateSpace.mk p A (P := P))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction a using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | single F c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨F, rfl⟩)

/-- Property. A 3-manifold whose tangle turns back between neighbours of a cable has the vector
zero, as `f_c` kills turnbacks. -/
theorem mk_eq_zero_of_hasTurnback (p : ℕ) (A : ℂˣ) {P : BandedPoints S} (F : PointFilling P)
    (h : F.HasTurnback) : PointStateSpace.mk p A F = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.mem_sup_right <|
    Finsupp.single_mem_supported _ _ h

/-- Property. **The Jones–Wenzl idempotents give the same space.**  Let the linear map `e` put an
idempotent next to every cable: it changes combinations by turnbacks only, it kills turnbacks, and
it keeps what `θ_p` cannot tell from zero, all up to what `θ_p` cannot tell from zero.  Then the
combinations with the vector zero are those that `θ_p` cannot tell from zero once the idempotents
are put in.  For odd primes `p` and colours up to `p - 2` there is such a map, by
`FurtherTheorems.IntegralForm.exists_idempotents`. -/
theorem sum_eq_zero_iff_of_idempotents (p : ℕ) (A : ℂˣ) (P : BandedPoints S)
    (e : (PointFilling P →₀ ℂ) →ₗ[ℂ] PointFilling P →₀ ℂ)
    (h₁ : ∀ x, x - e x ∈ pointKernel p A P ⊔ turnbackSpan P)
    (h₂ : ∀ T : PointFilling P, T.HasTurnback → e (Finsupp.single T 1) ∈ pointKernel p A P)
    (h₃ : ∀ x ∈ pointKernel p A P, e x ∈ pointKernel p A P) (x : PointFilling P →₀ ℂ) :
    (x.sum fun F c => c • PointStateSpace.mk p A F) = 0 ↔ e x ∈ pointKernel p A P := by
  have hx : (x.sum fun F c => c • PointStateSpace.mk p A F) =
      (pointKernel p A P ⊔ turnbackSpan P).mkQ x := by
    conv_rhs => rw [← Finsupp.sum_single x, map_finsuppSum]
    refine Finset.sum_congr rfl fun F _ => ?_
    beta_reduce
    rw [← mul_one (x F), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
    rfl
  have ht : turnbackSpan P ≤ (pointKernel p A P).comap e := by
    rw [turnbackSpan, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨T, hT, rfl⟩
    exact h₂ T hT
  rw [hx]
  refine (Submodule.Quotient.mk_eq_zero _).trans
    ⟨fun h => sup_le (fun y hy => h₃ y hy) ht h, fun h => ?_⟩
  rw [← sub_add_cancel x (e x)]
  exact add_mem (h₁ x) (Submodule.mem_sup_left h)

/-- Property. The pairing with a 3-manifold `N` and a tangle `K`: an assignment of glued values
which is zero on the turnbacks is a linear functional on the space. -/
theorem exists_linearMap_apply_mk (p : ℕ) (A : ℂˣ) {P : BandedPoints S} {E' : ExtendedSurface}
    [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E') (K : Set N.toBordismB.carrier)
    (hK : P.IsTangle N.toBordismB.inCollar K) (z : PointFilling P → ℂ)
    (hz : ∀ F : PointFilling P, F.IsGluedValue p A N K (z F) ∨
      ((¬ ∃ v, F.IsGluedValue p A N K v) ∧ z F = 0))
    (h0 : ∀ F : PointFilling P, F.HasTurnback → z F = 0) :
    ∃ φ : PointStateSpace p A P →ₗ[ℂ] ℂ, ∀ F, φ (PointStateSpace.mk p A F) = z F := by
  refine ⟨(pointKernel p A P ⊔ turnbackSpan P).liftQ (Finsupp.linearCombination ℂ z)
    (sup_le ?_ ?_), fun F => ?_⟩
  · intro a ha
    simp only [pointKernel, Submodule.mem_iInf] at ha
    exact ha ⟨E', inferInstance⟩ N ⟨K, hK⟩ ⟨z, hz⟩
  · rw [turnbackSpan, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨F, hF, rfl⟩
    simp [h0 F hF]
  · exact (Finsupp.linearCombination_single ℂ 1 F).trans (one_smul _ _)

/-- Value. The pairing `⟨[N₁], [N₂]⟩ = ⟨N₁ ∪ -N₂⟩` of the source: where no colour is above one, the
values on the gluings with a second 3-manifold, its orientation and its weight reversed, along the
surface and with both tangles are a linear functional of the vector of the first. -/
theorem exists_linearMap_reverse (p : ℕ) (A : ℂˣ) {P : BandedPoints S}
    (hP : ∀ i, P.colour i ≤ 1) (F₂ : PointFilling P) :
    ∃ φ : PointStateSpace p A P →ₗ[ℂ] ℂ, ∀ F₁ : PointFilling P,
      (∃ v, F₁.IsGluedValue p A F₂.2.1.reverse F₂.2.2.1 v) →
        F₁.IsGluedValue p A F₂.2.1.reverse F₂.2.2.1 (φ (PointStateSpace.mk p A F₁)) := by
  classical
  have : IsEmpty F₂.1.1.surface.carrier := F₂.1.2
  let z : PointFilling P → ℂ := fun F =>
    if h : ∃ v, F.IsGluedValue p A F₂.2.1.reverse F₂.2.2.1 v then h.choose else 0
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk p A F₂.2.1.reverse F₂.2.2.1 F₂.2.2.2 z
    (fun F => by
      by_cases h : ∃ v, F.IsGluedValue p A F₂.2.1.reverse F₂.2.2.1 v
      · exact Or.inl (by simpa only [z, dif_pos h] using h.choose_spec)
      · exact Or.inr ⟨h, dif_neg h⟩)
    fun F hF => by
      obtain ⟨i, hi⟩ := exists_two_le_colour hF
      exact absurd (hP i) (by omega)
  refine ⟨φ, fun F h => ?_⟩
  rw [hφ F]
  simpa only [z, dif_pos h] using h.choose_spec

/-- Property. Where no colour is above one there are no turnbacks to divide out, over any ring. -/
theorem turnbackSpan_eq_bot {P : BandedPoints S} (hP : ∀ i, P.colour i ≤ 1) (R : Type)
    [CommRing R] : turnbackSpan P R = ⊥ := by
  rw [turnbackSpan, show {F : PointFilling P | F.HasTurnback} = ∅ from
    eq_empty_iff_forall_notMem.2 fun F hF => ?_, Finsupp.supported_empty]
  obtain ⟨i, hi⟩ := exists_two_le_colour hF
  exact absurd (hP i) (by omega)

/-- Property. The module over a ring `R` of coefficients maps to the complex space, vectors going
to vectors.  Its image is their `R`-span, and where no colour is above one the map is injective, so
the module over `R` is the `R`-span of the vectors. -/
theorem exists_linearMap_complex (p : ℕ) (A : ℂˣ) (P : BandedPoints S) (R : Type) [CommRing R]
    [Algebra R ℂ] [Module R (PointStateSpace p A P)] [IsScalarTower R ℂ (PointStateSpace p A P)] :
    ∃ f : PointStateSpace p A P R →ₗ[R] PointStateSpace p A P,
      (∀ F, f (PointStateSpace.mk p A F R) = PointStateSpace.mk p A F) ∧
        LinearMap.range f = Submodule.span R (range fun F => PointStateSpace.mk p A F) ∧
          ((∀ i, P.colour i ≤ 1) → Function.Injective f) := by
  let g : (PointFilling P →₀ R) →ₗ[R] PointStateSpace p A P :=
    Finsupp.linearCombination R fun F => PointStateSpace.mk p A F
  let m : (PointFilling P →₀ R) →ₗ[R] (PointFilling P →₀ ℂ) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap R ℂ)
  have hg : ∀ a, g a = (Submodule.Quotient.mk (m a) :
      (PointFilling P →₀ ℂ) ⧸ (pointKernel p A P ⊔ turnbackSpan P)) := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp only [map_zero]; rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]; rfl
    | single F r =>
      rw [Finsupp.linearCombination_single, ← algebraMap_smul ℂ r (PointStateSpace.mk p A F),
        show m (Finsupp.single F r) = algebraMap R ℂ r • Finsupp.single F (1 : ℂ) by
          simp [m, Algebra.algebraMap_eq_smul_one]]
      rfl
  have hz : ∀ (z : PointFilling P → ℂ) (a : PointFilling P →₀ R),
      Finsupp.linearCombination ℂ z (m a) = Finsupp.linearCombination R z a := fun z a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single F r => simp [m, Algebra.linearMap_apply, Algebra.smul_def]
  have hk : ∀ a, a ∈ pointKernel p A P R ↔ m a ∈ pointKernel p A P := fun a => by
    simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker, hz]
  have ht : ∀ a ∈ turnbackSpan P R, m a ∈ turnbackSpan P := fun a ha => by
    rw [turnbackSpan, Finsupp.mem_supported] at ha ⊢
    exact (Finset.coe_subset.2
      (Finsupp.support_mapRange (hf := map_zero (Algebra.linearMap R ℂ)))).trans ha
  refine ⟨(pointKernel p A P R ⊔ turnbackSpan P R).liftQ g (sup_le (fun a ha => ?_) fun a ha => ?_),
    fun F => ?_, ?_, fun hP => ?_⟩
  · rw [LinearMap.mem_ker, hg]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ((hk a).1 ha))
  · rw [LinearMap.mem_ker, hg]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (ht a ha))
  · exact (Finsupp.linearCombination_single R (1 : R) F).trans (one_smul R _)
  · exact (Submodule.range_liftQ _ _ _).trans (Finsupp.range_linearCombination R)
  · refine LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ fun a ha => ?_)
    rw [LinearMap.mem_ker, hg] at ha
    have h := (Submodule.Quotient.mk_eq_zero _).1 ha
    rw [turnbackSpan_eq_bot hP, sup_bot_eq] at h
    exact Submodule.mem_sup_left ((hk a).2 h)

/-- Anti-example. The space is not zero: without banded points the empty 3-manifold has a
vector different from zero. -/
theorem mk_emptyManifold_ne_zero (p : ℕ) (A : ℂˣ) :
    ∃ F : PointFilling (BandedPoints.empty ExtendedSurface.empty),
      PointStateSpace.mk p A F ≠ 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace p A ExtendedSurface.empty
  have he' := he ExtendedSurface.empty (TQFTSanity.emptyManifold 0) ∅
    (isTangle_empty_of_framedLink _ _)
  refine ⟨⟨⟨ExtendedSurface.empty, inferInstance⟩, TQFTSanity.emptyManifold 0,
    ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) (TQFTSanity.emptyManifold 0).toBordismB.carrier) :
      Set (TQFTSanity.emptyManifold 0).toBordismB.carrier),
    isTangle_empty_of_framedLink _ _⟩,
    fun h => TQFTSanity.mk_emptyManifold_ne_zero p A (e.map_eq_zero_iff.1 (he'.trans h))⟩

/-- Value. The weight enters the vector of a 3-manifold: on the surface without points there is a
linear functional which sends the vector of the empty 3-manifold of weight `n` to its value
`κ ^ n`. -/
theorem exists_linearMap_apply_mk_emptyManifold (p : ℕ) (A : ℂˣ) :
    ∃ φ : PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty) →ₗ[ℂ] ℂ,
      ∀ (n : ℤ) (h : (BandedPoints.empty ExtendedSurface.empty).IsTangle
        (TQFTSanity.emptyManifold n).toBordismB.outCollar ∅),
        φ (PointStateSpace.mk p A
          ⟨⟨ExtendedSurface.empty, inferInstance⟩, TQFTSanity.emptyManifold n, ∅, h⟩) =
            kappa p A ^ n :=
  let ⟨φ, hφ⟩ := PointStateSpace.exists_linearMap_mk_emptyFilling p A
  ⟨φ, fun n _ => hφ n⟩

/-- Value. The combinations that `θ_p` cannot tell from zero are divided out: at `A = 1` the
3-sphere without banded points has the vector zero. -/
theorem mk_extendedSphere_one_eq_zero (p : ℕ) (n : ℤ) :
    ∀ h : (BandedPoints.empty ExtendedSurface.empty).IsTangle
        (extendedSphere n).toBordismB.outCollar (∅ : Set (extendedSphere n).toBordismB.carrier),
      PointStateSpace.mk p 1 (P := BandedPoints.empty ExtendedSurface.empty)
        ⟨⟨ExtendedSurface.empty, inferInstance⟩, extendedSphere n, ∅, h⟩ = 0 := by
  intro h
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace p 1 ExtendedSurface.empty
  have h' := he ExtendedSurface.empty (extendedSphere n) ∅ h
  rw [TQFTSanity.mk_extendedSphere_one_eq_zero, map_zero] at h'
  exact h'.symm

/-! ### A turnback -/

/-- One banded point, given by an embedded interval and a colour. -/
abbrev onePoint (γ : ℝ → S.surface.carrier) (c : ℕ)
    (h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (h2 : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    (h3 : InjOn γ (Icc (-1) 1)) : BandedPoints S :=
  ⟨1, fun _ => γ, fun _ => c, fun _ => h1, fun _ => h2,
    fun i j _ ht _ hs h => ⟨Subsingleton.elim i j, h3 ht hs h⟩⟩

/-- Example. In the collar of any 3-manifold with boundary the surface the flat arch over a
banded point of colour two is a tangle ending at its cable. -/
theorem isTangle_arch {E : ExtendedSurface} (M : ExtendedBordismB E S)
    (γ : ℝ → S.surface.carrier) (h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (h2 : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    (h3 : InjOn γ (Icc (-1) 1)) :
    (onePoint γ 2 h1 h2 h3).IsTangle M.toBordismB.outCollar
      (CollarArch.arch M.toBordismB γ) := by
  have hcab : ∀ (j : Fin 2) t,
      (onePoint γ 2 h1 h2 h3).cable j t = γ (Skein.cableStrand 2 j t) := fun j t => by
    fin_cases j <;> rfl
  refine .of_outCollar ?_ (show (0 : ℝ) < 1 / 12 by norm_num) fun q hq => ?_
  · rw [show (fun j t => M.toBordismB.outCollar (Manifold.halfLineMk 0,
        (onePoint γ 2 h1 h2 h3).cable j t)) = CollarArch.ends M.toBordismB γ from
      funext fun j => funext fun t => by rw [hcab j t]; rfl]
    exact CollarArch.isRelLink_arch M.toBordismB γ h1 h2 h3
  · rw [CollarArch.outCollar_mem_arch_iff M.toBordismB γ hq]
    exact exists_congr fun j => exists_congr fun t => and_congr_right fun _ => by rw [hcab j t]

/-- Example. A flat arch between the two strands of a banded point of colour two turns back. -/
theorem hasTurnback_arch {E : ExtendedSurface} (hE : IsEmpty E.surface.carrier)
    (M : ExtendedBordismB E S) (γ : ℝ → S.surface.carrier)
    (h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (h2 : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    (h3 : InjOn γ (Icc (-1) 1))
    (hL : (onePoint γ 2 h1 h2 h3).IsTangle M.toBordismB.outCollar
      (CollarArch.arch M.toBordismB γ)) :
    PointFilling.HasTurnback
      (⟨⟨E, hE⟩, M, CollarArch.arch M.toBordismB γ, hL⟩ :
        PointFilling (onePoint γ 2 h1 h2 h3)) := by
  refine ⟨(0 : Fin 1), (0 : Fin 2), (1 : Fin 2), 1, rfl, one_pos, ?_⟩
  intro R
  have hR : CollarArch.arch M.toBordismB γ ⊆ R := by
    refine (CollarArch.arch_subset M.toBordismB γ).trans (image_mono (prod_mono subset_rfl ?_))
    rw [(CollarArch.cableStrand_two _).1, (CollarArch.cableStrand_two _).2]
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  exact ⟨by rw [inter_eq_left.2 hR]; exact CollarArch.isConnected_arch M.toBordismB γ h1,
    univ, isOpen_univ, by rw [inter_univ, inter_eq_left.2 hR]⟩

/-- Example. There is a 3-manifold whose tangle turns back: a ball with boundary the 2-sphere
with one banded point of colour two; its vector is zero. -/
theorem exists_hasTurnback (p : ℕ) (A : ℂˣ) :
    ∃ (P : BandedPoints extendedTwoSphere) (F : PointFilling P),
      P.count = 1 ∧ F.HasTurnback ∧ PointStateSpace.mk p A F = 0 := by
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  obtain ⟨B, -, -, -, -⟩ := exists_isGluing_extendedSphere_ball
  have hT := hasTurnback_arch inferInstance B.reverse γ h1 h2 h3 (isTangle_arch _ γ h1 h2 h3)
  exact ⟨_, _, rfl, hT, mk_eq_zero_of_hasTurnback p A _ hT⟩

/-- Non-example. A band between the two strands of a banded point of colour two which leaves
the interval in between does not turn back: having a colour two is not enough. -/
theorem exists_not_hasTurnback :
    ∃ (P : BandedPoints extendedTwoSphere) (F : PointFilling P),
      P.count = 1 ∧ (∀ i, P.colour i = 2) ∧ F.2.2.1.Nonempty ∧ ¬ F.HasTurnback := by
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, γ', -, ⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩, hagree, hoff⟩ := SurfaceArc.exists_detour_arc x
  obtain ⟨B, -, -, -, -⟩ := exists_isGluing_extendedSphere_ball
  let M := B.reverse
  let P := onePoint γ 2 h1 h2 h3
  have hstrand : ∀ (j : Fin 2), ∀ t ∈ Icc (-1 : ℝ) 1, 1 / 4 ≤ |Skein.cableStrand 2 j t| :=
    fun j t ht => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [(CollarArch.cableStrand_two t).1]
        exact le_trans (by linarith [ht.2]) (neg_le_abs _)
      · rw [(CollarArch.cableStrand_two t).2]
        exact le_trans (by linarith [ht.1]) (le_abs_self _)
  have hcab : ∀ (j : Fin 2), ∀ t ∈ Icc (-1 : ℝ) 1,
      P.cable j t = γ' (Skein.cableStrand 2 j t) := fun j t ht => by
    rw [← hagree _ (hstrand j t ht)]
    fin_cases j <;> rfl
  have hT : P.IsTangle M.toBordismB.outCollar (CollarArch.arch M.toBordismB γ') := by
    refine .of_outCollar ?_ (show (0 : ℝ) < 1 / 12 by norm_num) fun q hq => ?_
    · exact (CollarArch.isRelLink_arch M.toBordismB γ' h1' h2' h3').reindex (finCongr rfl)
        fun j t ht => congrArg (fun y => M.toBordismB.outCollar (Manifold.halfLineMk 0, y))
          (hcab j t ht)
    · rw [CollarArch.outCollar_mem_arch_iff M.toBordismB γ' hq]
      exact exists_congr fun j => exists_congr fun t =>
        and_congr_right fun ht => by rw [hcab j t ht]
  let F : PointFilling P := ⟨⟨ExtendedSurface.empty, inferInstance⟩, M, _, hT⟩
  have hconn := CollarArch.isConnected_arch M.toBordismB γ' h1'
  refine ⟨P, F, rfl, fun _ => rfl, hconn.nonempty, ?_⟩
  rintro ⟨i, k, k', δ, -, -, hR, U, hUo, hU⟩
  obtain ⟨a, b, hab, hmem⟩ : ∃ a b, F.flatRectangle i a b δ =
      F.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) δ ∧
      Icc a b ⊆ Icc (-1 : ℝ) 1 :=
    ⟨_, _, rfl, Icc_subset_Icc (Skein.cableStrand_mem_Icc k (left_mem_Icc.2 (by norm_num))).1
      (Skein.cableStrand_mem_Icc k' (right_mem_Icc.2 (by norm_num))).2⟩
  rw [← hab] at hR hU
  have hclosed : IsClosed (F.flatRectangle i a b δ) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp_continuousOn
        ((Manifold.continuous_halfLineMk.comp continuous_fst).continuousOn.prodMk
          ((h1.continuousOn.mono hmem).comp continuous_snd.continuousOn
            fun q hq => hq.2)))).isClosed
  have h0 : ((1 / 2, 0) : ℝ × ℝ) ∈ CollarArch.domain :=
    ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hpos : CollarArch.position (1 / 2, 0) = 0 := by
    simp only [CollarArch.position, TangleB.Curve.smoothStep_eq_half_iff.2 rfl]
    norm_num
  have hout : CollarArch.band M.toBordismB γ' (1 / 2, 0) ∉ F.flatRectangle i a b δ := by
    rintro ⟨q, hq, he⟩
    have h := congrArg Prod.snd (M.toBordismB.injective_outCollar he)
    rw [hpos] at h
    exact hoff q.2 (hmem hq.2) h
  obtain ⟨y, hy, hyU, hyR⟩ := hconn.isPreconnected U _ hUo hclosed.isOpen_compl
    (fun y hy => (em (y ∈ F.flatRectangle i a b δ)).elim
      (fun hy' => Or.inl (hU.symm.subset ⟨hy, hy'⟩).2) Or.inr)
    (hU ▸ hR.nonempty) ⟨_, ⟨(1 / 2, 0), h0, rfl⟩, hout⟩
  exact hyR (hU.subset ⟨hy, hyU⟩).2

/-- A banded point of colour zero has no strands, so the empty set is a tangle at it. -/
theorem isTangle_colour_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {P : BandedPoints S} (h0 : ∀ i, P.colour i = 0)
    (c : EuclideanHalfSpace 1 × S.surface.carrier → X) : P.IsTangle c ∅ := by
  have hs : P.strandCount = 0 := by simp [BandedPoints.strandCount, h0]
  refine ⟨Skein.IsDirectedRelLink.reindex
    ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) X).isDirectedRelLink_univ Fin.elim0) (finCongr hs)
    fun j => (finCongr hs j).elim0, 1, one_pos, fun q _ => ⟨False.elim, ?_⟩⟩
  rintro ⟨j, -⟩
  exact (finCongr hs j).elim0

/-- Value. A sphere with one banded point of colour zero has a space that is not zero wherever
`η` is not zero: the ball has a vector which pairs to `η` with the other ball of the 3-sphere. -/
theorem exists_point_mk_ne_zero (p : ℕ) (A : ℂˣ) (hη : eta p A ≠ 0) :
    ∃ (P : BandedPoints extendedTwoSphere) (F : PointFilling P),
      P.count = 1 ∧ (∀ i, P.colour i = 0) ∧ PointStateSpace.mk p A F ≠ 0 := by
  classical
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  obtain ⟨B, j₁, j₂, hw, hG⟩ := exists_isGluing_extendedSphere_ball
  let P := onePoint γ 0 h1 h2 h3
  let F : PointFilling P := ⟨⟨ExtendedSurface.empty, inferInstance⟩, B.reverse, ∅,
    isTangle_colour_zero (fun _ => rfl) _⟩
  have hF : F.IsGluedValue p A B ∅ (eta p A) := by
    refine ⟨extendedSphere 0, ∅, j₁, j₂, hG, ?_, ?_⟩
    · simp [F, Skein.FramedLink.coe_empty]
    · simpa using TQFTSanity.isExtendedValue_extendedSphere p A 0
  let z : PointFilling P → ℂ := fun G =>
    if G = F then eta p A else if h : ∃ v, G.IsGluedValue p A B ∅ v then h.choose else 0
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk p A B ∅ (isTangle_colour_zero (fun _ => rfl) _) z
    (fun G => by
      by_cases hG : G = F
      · subst hG
        exact Or.inl (by simpa only [z, if_pos] using hF)
      · by_cases h : ∃ v, G.IsGluedValue p A B ∅ v
        · exact Or.inl (by simpa only [z, if_neg hG, dif_pos h] using h.choose_spec)
        · exact Or.inr ⟨h, by simp only [z, if_neg hG, dif_neg h]⟩)
    fun G hG => by
      obtain ⟨i, hi⟩ := exists_two_le_colour hG
      simp [P] at hi
  refine ⟨P, F, rfl, fun _ => rfl, fun h => hη ?_⟩
  have h' := hφ F
  rw [h, map_zero] at h'
  simpa [z] using h'.symm

/-- Property. Points of colour zero are as good as none: the space is that of the surface without
points, the vector of a 3-manifold with a tangle going to its vector. -/
theorem exists_linearEquiv_empty_of_colour_zero (p : ℕ) (A : ℂˣ) {P : BandedPoints S}
    (h0 : ∀ i, P.colour i = 0) :
    ∃ e : PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S),
      ∀ F : PointFilling P,
        ∃ hL : (BandedPoints.empty S).IsTangle F.2.1.toBordismB.outCollar F.2.2.1,
          e (PointStateSpace.mk p A F) = PointStateSpace.mk p A ⟨F.1, F.2.1, F.2.2.1, hL⟩ :=
  PointStateSpace.exists_linearEquiv_of_strandCount_eq_zero p A
    (by simp [BandedPoints.strandCount, h0]) empty_count.2.1

/-- Value. A surface with a point can have a space without banded points that is not zero: the
sphere, wherever `η` is not zero. -/
theorem exists_empty_mk_ne_zero (p : ℕ) (A : ℂˣ) (hη : eta p A ≠ 0) :
    ∃ S : ExtendedSurface, Nonempty S.surface.carrier ∧
      ∃ F : PointFilling (BandedPoints.empty S), PointStateSpace.mk p A F ≠ 0 := by
  obtain ⟨P, F, -, h0, hF⟩ := exists_point_mk_ne_zero p A hη
  obtain ⟨e, he⟩ := exists_linearEquiv_empty_of_colour_zero p A h0
  obtain ⟨hL, hmk⟩ := he F
  exact ⟨extendedTwoSphere, nonempty_extendedTwoSphere_carrier, ⟨F.1, F.2.1, F.2.2.1, hL⟩,
    fun h => hF (e.map_eq_zero_iff.1 (hmk.trans h))⟩

/-- Property. The values of the intervals outside `[-1, 1]` and the numbering of the points do not
matter: the spaces are identified, each vector going to the vector of the same manifold with the
same tangle. -/
theorem exists_linearEquiv_of_same_arcs (p : ℕ) (A : ℂˣ) {P Q : BandedPoints S}
    (σ : Fin P.count ≃ Fin Q.count) (hσ : ∀ i, Q.colour (σ i) = P.colour i)
    (hint : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t = Q.interval (σ i) t) :
    ∃ e : PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A Q, ∀ F : PointFilling P,
      ∃ hL : Q.IsTangle F.2.1.toBordismB.outCollar F.2.2.1,
        e (PointStateSpace.mk p A F) = PointStateSpace.mk p A ⟨F.1, F.2.1, F.2.2.1, hL⟩ :=
  PointStateSpace.exists_linearEquiv_of_forall_eq p A σ hσ hint

/-- Property. The construction is natural: a diffeomorphism keeping the orientation which carries
the points `P` onto the points `Q` identifies their spaces. -/
theorem exists_linearEquiv_of_diffeomorph (p : ℕ) (A : ℂˣ) {P Q : BandedPoints S}
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (σ : Fin P.count ≃ Fin Q.count)
    (hσ : ∀ i, Q.colour (σ i) = P.colour i)
    (hint : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, f (P.interval i t) = Q.interval (σ i) t) :
    Nonempty (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A Q) :=
  ⟨(PointStateSpace.exists_linearEquiv_of_isCarried p A hf ⟨σ, hσ, hint⟩).choose⟩

/-- Property. Only the intervals with their directions matter: reparametrised in increasing
fashion, the same intervals with the same colours give an isomorphic space. -/
theorem exists_linearEquiv_of_reparametrised (p : ℕ) (A : ℂˣ) {P Q : BandedPoints S}
    (σ : Fin P.count ≃ Fin Q.count) (hσ : ∀ i, Q.colour (σ i) = P.colour i)
    (φ : Fin P.count → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv (φ i) t)
    (hend : ∀ i, φ i (-1) = -1 ∧ φ i 1 = 1)
    (hint : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Q.interval (σ i) t = P.interval i (φ i t)) :
    Nonempty (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A Q) := by
  obtain ⟨f, hf, hfP, e, -⟩ := PointStateSpace.exists_linearEquiv_of_reparametrisation p A σ hσ φ
    hφ hφ' (fun i => (hend i).1) (fun i => (hend i).2) hint
  exact ⟨e⟩

/-- Example and anti-example. For odd `p ≥ 5` the collections of Gilmer and Masbaum, of colours
even and at most `p - 3`, are among ours, and so are collections which are not of that kind. -/
theorem exists_admissible {p : ℕ} (hp : 5 ≤ p) :
    (∃ P : BandedPoints extendedTwoSphere, P.count = 1 ∧ P.strandCount = 2 ∧
      ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) ∧
    ∃ P : BandedPoints extendedTwoSphere, P.count = 1 ∧
      ∀ i, ¬ (Even (P.colour i) ∧ P.colour i + 3 ≤ p) := by
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  exact ⟨⟨onePoint γ 2 h1 h2 h3, rfl, by simp [BandedPoints.strandCount],
      fun _ => ⟨even_two, hp⟩⟩,
    onePoint γ (p - 1) h1 h2 h3, rfl, fun _ ⟨_, (h : p - 1 + 3 ≤ p)⟩ => by omega⟩

/-- Value. A surface with a single strand carries no tangle, so one banded point of colour one
gives exactly the zero space, while colour zero does not. -/
theorem eq_zero_of_strandCount_one (p : ℕ) (A : ℂˣ) {P : BandedPoints S}
    (h1 : P.strandCount = 1) (x : PointStateSpace p A P) : x = 0 := by
  have hempty : IsEmpty (PointFilling P) := ⟨fun F => by
    obtain ⟨⟨-, n, m, b, a, hp, -⟩, -⟩ := F.2.2.2
    obtain ⟨-, -, -, -, hinj, -, -, hends, hall⟩ := hp
    obtain ⟨j, -⟩ := hall (Fin.cast h1.symm 0)
    obtain ⟨i₀, i₁, hi⟩ := hends j
    have hsub : Subsingleton (Fin P.strandCount) := by rw [h1]; infer_instance
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have e0 : a j (0, 0) = a j (1, 0) := by
      have e := hi 0 h0
      rw [neg_zero, Subsingleton.elim i₁ i₀] at e
      exact e.1.trans e.2.symm
    exact zero_ne_one (congrArg Prod.fst
      (hinj j j _ ⟨⟨le_rfl, zero_le_one⟩, h0⟩ _ ⟨⟨zero_le_one, le_rfl⟩, h0⟩ e0).2)⟩
  have hx : x ∈ Submodule.span ℂ (range (PointStateSpace.mk p A (P := P))) := by
    rw [PointStateSpace.span_range_mk]; trivial
  rwa [range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx

/-- Value. The sphere with one banded point of colour one has the zero space. -/
theorem exists_point_eq_zero (p : ℕ) (A : ℂˣ) :
    ∃ P : BandedPoints extendedTwoSphere, P.count = 1 ∧ (∀ i, P.colour i = 1) ∧
      ∀ x : PointStateSpace p A P, x = 0 := by
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  exact ⟨onePoint γ 1 h1 h2 h3, rfl, fun _ => rfl, eq_zero_of_strandCount_one p A (by
    simp [BandedPoints.strandCount])⟩

/-- Example. Tangles at the same cables glue to a framed link meeting them: two arches over a
banded point of colour two make a loop in the 3-sphere, so the pairing sees the cables. -/
theorem exists_tangles_glue_to_loop :
    ∃ (P : BandedPoints extendedTwoSphere) (F : PointFilling P)
      (N : ExtendedBordismB extendedTwoSphere ExtendedSurface.empty)
      (K : Set N.toBordismB.carrier) (X : ExtendedBordismB F.1.1 ExtendedSurface.empty)
      (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : N.toBordismB.carrier → X.toBordismB.carrier),
      P.IsTangle N.toBordismB.inCollar K ∧ F.2.1.IsGluing N X j₁ j₂ ∧ K.Nonempty ∧
      (LX : Set X.toBordismB.carrier) = j₁ '' F.2.2.1 ∪ j₂ '' K := by
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  obtain ⟨B, j₁, j₂, -, hG⟩ := exists_isGluing_extendedSphere_ball
  have hT := isTangle_arch B.reverse γ h1 h2 h3
  obtain ⟨LX, hLX⟩ := BandedPoints.IsTangle.exists_framedLink_union hG.1 hT hT
  exact ⟨_, ⟨⟨ExtendedSurface.empty, inferInstance⟩, B.reverse, _, hT⟩, B, _, extendedSphere 0,
    LX, j₁, j₂, hT, hG, (CollarArch.isConnected_arch B.reverse.toBordismB γ h1).nonempty, hLX⟩

/-- A change of parameter which is `u / 2` on the middle half and stays inside `(-1/2, 1/2)`. -/
theorem exists_middleHalf :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ u, 0 < deriv φ u) ∧ φ 1 = 7 / 16 ∧ φ (-1) = -(7 / 16) ∧
      ∀ u ∈ Icc (-1 / 2 : ℝ) (1 / 2), φ u = u / 2 := by
  have haff : ∀ a c : ℝ, ContDiff ℝ ∞ fun u : ℝ => a * u + c := fun a c =>
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hd : ∀ a c u : ℝ, deriv (fun u : ℝ => a * u + c) u = a := fun a c u => by simp
  obtain ⟨φ₁, hφ₁, hd₁, hl₁, hr₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 2) (b := 3 / 4) (by norm_num) (f₀ := fun u : ℝ => 1 / 2 * u + 0)
    (f₁ := fun u : ℝ => 1 / 8 * u + 5 / 16) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (haff _ _).contDiffOn (haff _ _).contDiffOn (fun u _ => by rw [hd]; norm_num)
    (fun u _ => by rw [hd]; norm_num) fun u hu => by linarith [hu.2]
  obtain ⟨φ, hφ, hdφ, hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -(3 / 4)) (b := -(1 / 2)) (by norm_num) (f₀ := fun u : ℝ => 1 / 8 * u + -(5 / 16))
    (f₁ := φ₁) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (haff _ _).contDiffOn hφ₁.contDiffOn (fun u _ => by rw [hd]; norm_num) (fun u _ => hd₁ u)
    fun u hu => by rw [hl₁ u (by linarith [hu.2])]; linarith [hu.1]
  refine ⟨φ, hφ, hdφ, ?_, ?_, fun u hu => ?_⟩
  · rw [hr _ (by norm_num), hr₁ _ (by norm_num)]; norm_num
  · rw [hl _ (by norm_num)]; norm_num
  · rw [hr _ (by linarith [hu.1]), hl₁ _ hu.2]; ring

/-- Example. Two banded points of colour one on a surface with an arc, and the arch over the arc
as a tangle between them, in the collar of any 3-manifold with boundary the surface. -/
theorem exists_twoPoints_tangle (γ : ℝ → S.surface.carrier)
    (h1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (h2 : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    (h3 : InjOn γ (Icc (-1) 1)) :
    ∃ P : BandedPoints S, P.count = 2 ∧ (∀ i, P.colour i = 1) ∧
      ∀ {E : ExtendedSurface} (M : ExtendedBordismB E S),
        P.IsTangle M.toBordismB.outCollar (CollarArch.arch M.toBordismB γ) := by
  obtain ⟨φ, hφ, hdφ, hp, hn, hmid⟩ := exists_middleHalf
  have hmono : StrictMono φ := strictMono_of_deriv_pos hdφ
  let c : Fin 2 → ℝ := fun j => if j = 0 then -(1 / 2) else 1 / 2
  let ψ : Fin 2 → ℝ → ℝ := fun j u => c j + φ u
  have hrange : ∀ j, ∀ u ∈ Icc (-1 : ℝ) 1, ψ j u ∈ Icc (c j - 7 / 16) (c j + 7 / 16) :=
    fun j u hu => ⟨by linarith [hmono.monotone hu.1], by linarith [hmono.monotone hu.2]⟩
  have hmem : ∀ j, ∀ u ∈ Icc (-1 : ℝ) 1, ψ j u ∈ Icc (-1 : ℝ) 1 := fun j u hu => by
    have h := hrange j u hu
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [c] at h <;> constructor <;>
      linarith [h.1, h.2]
  have hψ : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j => contDiff_const.add hφ
  let P : BandedPoints S :=
    ⟨2, fun j => γ ∘ ψ j, fun _ => 1,
      fun j => h1.comp (hψ j).contMDiff.contMDiffOn (hmem j),
      fun j u hu hz => by
        have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ψ j) (Icc (-1 : ℝ) 1) u
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv φ u)) :=
          hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
            ((((hφ.differentiable (by simp)) u).hasDerivAt.const_add
              (c j)).hasFDerivAt.hasFDerivWithinAt)
        have hcomp := (((h1 _ (hmem j u hu)).mdifferentiableWithinAt
          (by simp)).hasMFDerivWithinAt.comp u hd (hmem j)).mfderivWithin
          ((uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn u hu)
        rw [hcomp] at hz
        obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), D = mfderivWithin 𝓘(ℝ, ℝ)
            (𝓡 2) γ (Icc (-1) 1) (ψ j u) := ⟨_, rfl⟩
        have h0 : D ((1 : ℝ) • deriv φ u) = 0 := by
          subst hD
          exact congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => B 1) hz
        rw [one_smul, ← mul_one (deriv φ u), ← smul_eq_mul, map_smul, smul_eq_zero] at h0
        exact h2 _ (hmem j u hu)
          (hD.symm.trans (ContinuousLinearMap.ext_ring (h0.resolve_left (hdφ u).ne'))),
      fun i j t ht s hs h => by
        have he := h3 (hmem i t ht) (hmem j s hs) h
        have hij : i = j := by
          have hti := hrange i t ht
          have hsj := hrange j s hs
          rw [he] at hti
          rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
            rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [c] at hti hsj ⊢ <;>
            linarith [hti.1, hti.2, hsj.1, hsj.2]
        subst hij
        exact ⟨rfl, hmono.injective (by linarith [he] : φ t = φ s)⟩⟩
  have hcab : ∀ (j : Fin 2) t, t ∈ Icc (-1 : ℝ) 1 →
      P.cable j t = γ (Skein.cableStrand 2 j t) := fun j t ht => by
    have he : ∀ k : Fin 1, Skein.cableStrand 1 k t = t / 2 := fun k => by
      fin_cases k; simp [Skein.cableStrand, Skein.cableCentre]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · show γ (c (0 : Fin 2) + φ (Skein.cableStrand 1 0 t)) = γ _
      congr 1
      rw [he, hmid _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      simp [c, Skein.cableStrand, Skein.cableCentre]
      ring
    · show γ (c (1 : Fin 2) + φ (Skein.cableStrand 1 0 t)) = γ _
      congr 1
      rw [he, hmid _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      simp [c, Skein.cableStrand, Skein.cableCentre]
      ring
  refine ⟨P, rfl, fun _ => rfl, fun {E} M =>
    .of_outCollar ?_ (show (0 : ℝ) < 1 / 12 by norm_num) fun q hq => ?_⟩
  · exact (CollarArch.isRelLink_arch M.toBordismB γ h1 h2 h3).reindex (finCongr rfl)
      fun j t ht => congrArg (fun y => M.toBordismB.outCollar (Manifold.halfLineMk 0, y))
        (hcab j t ht)
  · rw [CollarArch.outCollar_mem_arch_iff M.toBordismB γ hq]
    exact exists_congr fun j => exists_congr fun t =>
      and_congr_right fun ht => by rw [hcab j t ht]

/-- Property. The strands of the cables are framed points of every 3-manifold with boundary the
surface: disjoint embedded intervals in its boundary. -/
theorem isFramedPoints_cable (P : BandedPoints S) {E : ExtendedSurface} (M : ExtendedBordismB E S) :
    Skein.IsFramedPoints (𝓡∂ (2 + 1)) univ fun j t =>
      M.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable j t) := by
  have hloc := M.toBordismB.isLocalDiffeomorph_outCollar
  have hinj : ∀ (a b : Σ i, Fin (P.colour i)), ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      P.interval a.1 (Skein.cableStrand _ a.2 t) = P.interval b.1 (Skein.cableStrand _ b.2 t') →
        a = b ∧ t = t' := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ t ht t' ht' h
    obtain ⟨rfl, hst⟩ := P.interval_injective _ _ _ (cableStrand_mem k ht).1 _
      (cableStrand_mem k' ht').1 h
    have hn : (0 : ℝ) < P.colour i := by exact_mod_cast k.pos
    have h4 : (4 : ℝ) * k + t = 4 * k' + t' := by
      simp only [Skein.cableStrand, Skein.cableCentre] at hst
      field_simp at hst
      linarith
    have h5 : (k : ℕ) = k' := by
      have h6 : (k : ℝ) < k' + 1 := by linarith [ht.1, ht'.2]
      have h7 : (k' : ℝ) < k + 1 := by linarith [ht.2, ht'.1]
      norm_cast at h6 h7
      omega
    obtain rfl := Fin.ext h5
    exact ⟨rfl, by linarith⟩
  refine ⟨fun j => hloc.contMDiff.comp_contMDiffOn (contMDiffOn_const.prodMk
      ((P.contMDiffOn_interval _).comp (contDiff_const.add
        (contDiff_id.div_const _)).contMDiff.contMDiffOn fun t ht => (cableStrand_mem _ ht).1)),
    fun j t ht h0 => ?_, fun j j' t ht t' ht' h => ?_, fun j t ht => ?_⟩
  · have hmem := (cableStrand_mem (finSigmaFinEquiv.symm j).2 ht).1
    have hk : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Skein.cableStrand _ (finSigmaFinEquiv.symm j).2)
        (Icc (-1) 1) t _ :=
      (((hasDerivAt_id t).div_const _).const_add
        (Skein.cableCentre _ _)).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
    have h1 := ((P.contMDiffOn_interval (finSigmaFinEquiv.symm j).1 _
      hmem).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp t hk
        fun t ht => (cableStrand_mem _ ht).1
    have hc := hloc (Manifold.halfLineMk 0, P.cable j t)
    have h3 := ((hc.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
        ((hasMFDerivWithinAt_const (I' := 𝓡∂ 1) (c := Manifold.halfLineMk 0) (s := Icc (-1 : ℝ) 1)
          (x := t)).prodMk h1)).mfderivWithin
          ((uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn t ht)
    have h4 := h3.symm.trans h0
    have h5 := congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => B 1) h4
    have h6 := (hc.mfderivToContinuousLinearEquiv (by simp)).injective
      (h5.trans (map_zero (hc.mfderivToContinuousLinearEquiv (by simp))).symm)
    obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), D = mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2)
      (P.interval (finSigmaFinEquiv.symm j).1) (Icc (-1) 1)
        (Skein.cableStrand _ (finSigmaFinEquiv.symm j).2 t) := ⟨_, rfl⟩
    have h7 : D ((1 : ℝ) • (1 / (2 * P.colour (finSigmaFinEquiv.symm j).1 : ℝ))) = 0 := by
      subst hD
      exact congrArg Prod.snd h6
    have hn : (0 : ℝ) < P.colour (finSigmaFinEquiv.symm j).1 := by
      exact_mod_cast (finSigmaFinEquiv.symm j).2.pos
    rw [one_smul, ← mul_one (1 / _), ← smul_eq_mul, map_smul, smul_eq_zero] at h7
    exact P.mfderivWithin_interval_ne_zero _ _ hmem
      (hD.symm.trans (ContinuousLinearMap.ext_ring (h7.resolve_left (by positivity))))
  · obtain ⟨h1, h2⟩ := hinj _ _ t ht t' ht' (congrArg Prod.snd (M.toBordismB.injective_outCollar h))
    exact ⟨finSigmaFinEquiv.symm.injective h1, h2⟩
  · rw [Skein.regionBoundary, frontier_univ, M.toBordismB.boundary_eq, univ_inter, empty_union]
    exact Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩

/-- Non-example. The directions of the intervals count: on every surface with a point there are two
banded points of colour one such that every 3-manifold with boundary the surface has a tangle
between them, an arc, which is no tangle any more when one of the two intervals is run through
backwards. -/
theorem exists_not_isTangle_backwards [Nonempty S.surface.carrier] :
    ∃ (P Q : BandedPoints S) (e : Fin P.count ≃ Fin Q.count) (i₀ : Fin P.count),
      P.count = 2 ∧ (∀ i, P.colour i = 1 ∧ Q.colour (e i) = 1) ∧
      (∀ t, Q.interval (e i₀) t = P.interval i₀ (-t)) ∧
      (∀ i, i ≠ i₀ → Q.interval (e i) = P.interval i) ∧
      ∀ {E : ExtendedSurface} (M : ExtendedBordismB E S), ∃ L : Set M.toBordismB.carrier,
        P.IsTangle M.toBordismB.outCollar L ∧ ¬ Q.IsTangle M.toBordismB.outCollar L := by
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc (Classical.arbitrary S.surface.carrier)
  obtain ⟨⟨n, ξ, c, g1, g2, g3⟩, hn, hc, hT⟩ := exists_twoPoints_tangle γ h1 h2 h3
  obtain rfl : n = 2 := hn
  obtain rfl : c = fun _ => 1 := funext hc
  let δ : Fin 2 → ℝ := ![-1, 1]
  have hδ : ∀ i, δ i ≠ 0 := fun i => by fin_cases i <;> simp [δ]
  have hmem : ∀ i, MapsTo (fun t : ℝ => δ i * t) (Icc (-1) 1) (Icc (-1) 1) := fun i t ht => by
    fin_cases i <;> simp [δ] <;> constructor <;> linarith [ht.1, ht.2]
  let Q : BandedPoints S :=
    ⟨2, fun i t => ξ i (δ i * t), fun _ => 1,
      fun i => (g1 i).comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn (hmem i),
      fun i t ht h0 => by
        have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => δ i * t) (Icc (-1) 1) t _ :=
          ((hasDerivAt_id t).const_mul (δ i)).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
        have h4 := ((((g1 i _ (hmem i ht)).mdifferentiableWithinAt
          (by simp)).hasMFDerivWithinAt.comp t hd (hmem i)).mfderivWithin
            ((uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn t ht)).symm.trans h0
        obtain ⟨D, hD⟩ : ∃ D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
            D = mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (ξ i) (Icc (-1) 1) (δ i * t) := ⟨_, rfl⟩
        have h5 : D ((1 : ℝ) • (δ i * 1)) = 0 := by
          subst hD
          exact congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => B 1) h4
        rw [one_smul, ← smul_eq_mul, map_smul, smul_eq_zero] at h5
        exact g2 i _ (hmem i ht) (hD.symm.trans (ContinuousLinearMap.ext_ring
          (h5.resolve_left (hδ i)))),
      fun i j t ht s hs h => by
        obtain ⟨rfl, h'⟩ := g3 i j _ (hmem i ht) _ (hmem j hs) h
        exact ⟨rfl, mul_left_cancel₀ (hδ i) h'⟩⟩
  refine ⟨⟨2, ξ, fun _ => 1, g1, g2, g3⟩, Q, Equiv.refl _, (0 : Fin 2), rfl, fun _ => ⟨rfl, rfl⟩,
    fun t => congrArg (ξ 0) (neg_one_mul t), fun i hi => ?_, fun {E} M => ⟨_, hT M, fun hQ => ?_⟩⟩
  · obtain rfl : i = (1 : Fin 2) := by
      revert hi
      fin_cases i <;> simp
    exact funext fun t => congrArg (ξ 1) (one_mul t)
  · have he : ∀ t, Skein.cableStrand 1 0 t = t / 2 := cableCentre_values.2.1
    refine Skein.EitherWay.not_isRelLink_turned (isFramedPoints_cable _ M) (hT M).1.2
      ((congrArg (fun η : Fin 2 → ℝ → M.toBordismB.carrier => Skein.Directed.IsRelLink
        (𝓡∂ (2 + 1)) univ η (CollarArch.arch M.toBordismB γ))
          (funext fun j => funext fun t => ?_)).mp hQ.1.2)
    refine congrArg (fun y => M.toBordismB.outCollar (Manifold.halfLineMk 0, y)) ?_
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl | rfl
    · change ξ 0 (-1 * Skein.cableStrand 1 0 t) = ξ 0 (Skein.cableStrand 1 0 (-1 * t))
      rw [he, he, mul_div_assoc]
    · change ξ 1 (1 * Skein.cableStrand 1 0 t) = ξ 1 (Skein.cableStrand 1 0 (1 * t))
      rw [one_mul, one_mul]

/-- Property. Why the directions count: two tangles that end at the same banded points from the two
sides of a gluing make a framed link; if one of two banded points of colour one is run through
backwards on one side only, the tangles never do, as a Möbius band arises. -/
theorem exists_framedLink_and_ne_backwards {P Q : BandedPoints S} (hP : P.count = 2)
    (e : Fin P.count ≃ Fin Q.count) (hc : ∀ i, P.colour i = 1 ∧ Q.colour (e i) = 1)
    {i₀ : Fin P.count} (h₀ : ∀ t, Q.interval (e i₀) t = P.interval i₀ (-t))
    (h₁ : ∀ i, i ≠ i₀ → Q.interval (e i) = P.interval i) {E E' : ExtendedSurface}
    {M : ExtendedBordismB E S} {N : ExtendedBordismB S E'} {X : ExtendedBordismB E E'}
    {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → X.toBordismB.carrier} (h : M.IsGluing N X j₁ j₂)
    {L L' : Set M.toBordismB.carrier} (hL : P.IsTangle M.toBordismB.outCollar L)
    (hL' : Q.IsTangle M.toBordismB.outCollar L') {K : Set N.toBordismB.carrier}
    (hK : P.IsTangle N.toBordismB.inCollar K) :
    (∃ LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
      (LX : Set X.toBordismB.carrier) = j₁ '' L ∪ j₂ '' K) ∧
    ∀ LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier,
      (LX : Set X.toBordismB.carrier) ≠ j₁ '' L' ∪ j₂ '' K :=
  ⟨BandedPoints.IsTangle.exists_framedLink_union h.1 hL hK,
    Supplements.coe_ne_union_of_isTangle h.1 hP e hc h₀ h₁ hL' hK⟩

/-- Every framed link in an extended 3-sphere has a value `θ_p`. -/
theorem exists_isExtendedValue_extendedSphere (p : ℕ) (A : ℂˣ) (n : ℤ)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere n).toBordismB.carrier) :
    ∃ z, IsExtendedValue p A (extendedSphere n) L z := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (2 + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (extendedSphere n).toBordismB.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere hrank 0 zero_le_one)
  let ψ := Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1))) ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have ho' : (Manifold.OverHalfSpace.orientation (2 + 1)
      (Manifold.sphereOrientation (2 + 1))).Preserves (Manifold.sphereOrientation (2 + 1))
      ψ.symm :=
    Manifold.ModelChange.preserves_equiv_symm _ _ _
  let φ : (extendedSphere n).toBordismB.carrier →
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ψ.symm
  obtain ⟨v, hv⟩ := exists_isPairValue_sphere p A (L.map φ)
  have h1 := hv.overHalfSpace
  have hback : ((L.map φ).map ψ :
      Skein.FramedLink (𝓡∂ (2 + 1)) (extendedSphere n).toBordismB.carrier) = L :=
    Skein.FramedLink.ext (by
      erw [Skein.FramedLink.coe_map ψ.contMDiff ψ.injective ho,
        Skein.FramedLink.coe_map ψ.symm.contMDiff ψ.symm.injective ho', Set.image_image]
      exact (Set.image_congr fun x _ => ψ.apply_symm_apply x).trans (Set.image_id' _))
  exact ⟨_, hback ▸ IsExtendedValue.of_isPairValue (X := extendedSphere n) h1⟩

/-- Value. Two banded points of colour one on the sphere: at `p = 3` and `A = exp (π i / 3)`
the ball with an arc between the points has a vector that is not zero, pairing to `1` with the
other ball with an arc. -/
theorem exists_twoPoints_mk_ne_zero (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ (P : BandedPoints extendedTwoSphere) (F : PointFilling P),
      P.count = 2 ∧ (∀ i, P.colour i = 1) ∧ PointStateSpace.mk 3 A F ≠ 0 := by
  classical
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  obtain ⟨B, j₁, j₂, -, hG⟩ := exists_isGluing_extendedSphere_ball
  obtain ⟨P, hc, h1c, hT⟩ := exists_twoPoints_tangle γ h1 h2 h3
  let F : PointFilling P := ⟨⟨ExtendedSurface.empty, inferInstance⟩, B.reverse, _, hT B.reverse⟩
  obtain ⟨LX, hLX⟩ := BandedPoints.IsTangle.exists_framedLink_union hG.1 (hT B.reverse)
    (hT B.reverse)
  obtain ⟨v, hv⟩ := exists_isExtendedValue_extendedSphere 3 A 0 LX
  let K := CollarArch.arch B.reverse.toBordismB γ
  let z : PointFilling P → ℂ := fun G => if ∃ w, G.IsGluedValue 3 A B K w then 1 else 0
  obtain ⟨ψ, hψ⟩ := exists_linearMap_apply_mk 3 A B K (hT B.reverse) z
    (fun G => by
      by_cases h : ∃ w, G.IsGluedValue 3 A B K w
      · obtain ⟨w, hw⟩ := h
        left
        simp only [z, if_pos (⟨w, hw⟩ : ∃ w, G.IsGluedValue 3 A B K w)]
        obtain ⟨X, L, i₁, i₂, -, -, hval⟩ := id hw
        exact TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hval ▸ hw
      · exact Or.inr ⟨h, if_neg h⟩)
    fun G hG => by
      obtain ⟨i, hi⟩ := exists_two_le_colour hG
      rw [h1c i] at hi
      omega
  refine ⟨P, F, hc, h1c, fun h0 => one_ne_zero (α := ℂ) ?_⟩
  have h' := hψ F
  rw [h0, map_zero] at h'
  exact ((h'.trans (if_pos ⟨v, extendedSphere 0, LX, j₁, j₂, hG, hLX, hv⟩)).symm)

/-- Property. Along every strand of a cable a tangle goes straight into the manifold. -/
theorem outCollar_centre_mem_of_isTangle {P : BandedPoints S}
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X} (h : P.IsTangle c L)
    (j : Fin P.strandCount) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Ico 0 δ, c (Manifold.halfLineMk u, P.cable j 0) ∈ L := by
  obtain ⟨-, ε, hε, hmem⟩ := h
  refine ⟨ε, hε, fun u hu => (hmem _ ?_).2 ⟨j, 0, ⟨by norm_num, zero_le_one⟩, rfl⟩⟩
  simp [Manifold.halfLineCoord, Manifold.halfLineMk, hu.1, hu.2]

/-- Value at genus one. At `p = 3` and `A = exp (π i / 3)` the torus has a connected filling,
a solid torus, and a linear functional with values `0` and `1` on all vectors which is `1` on
that of this filling: the pairing with the other solid torus of the 3-sphere. -/
theorem exists_torus_functional_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    ∃ (F : PointFilling (BandedPoints.empty flatTorusExtended))
      (φ : PointStateSpace 3 A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ),
      ConnectedSpace F.2.1.toBordismB.carrier ∧ φ (PointStateSpace.mk 3 A F) = 1 ∧
        ∀ G, φ (PointStateSpace.mk 3 A G) = 0 ∨ φ (PointStateSpace.mk 3 A G) = 1 := by
  classical
  obtain ⟨H, N, j₁, j₂, hG, hH, -, -⟩ := exists_torusGluing
  let K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier := ∅
  have hK : (BandedPoints.empty flatTorusExtended).IsTangle N.toBordismB.inCollar
      (K : Set N.toBordismB.carrier) := isTangle_empty_of_framedLink N.reverse K
  let F : PointFilling (BandedPoints.empty flatTorusExtended) :=
    ⟨⟨ExtendedSurface.empty, inferInstance⟩, H,
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) : Set H.toBordismB.carrier),
      isTangle_empty_of_framedLink H ∅⟩
  let z : PointFilling (BandedPoints.empty flatTorusExtended) → ℂ := fun G =>
    if ∃ v, G.IsGluedValue 3 A N K v then 1 else 0
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk 3 A N (K : Set N.toBordismB.carrier) hK z
    (fun G => by
      by_cases h : ∃ v, G.IsGluedValue 3 A N K v
      · obtain ⟨v, hv⟩ := h
        left
        simp only [z, if_pos (⟨v, hv⟩ : ∃ v, G.IsGluedValue 3 A N K v)]
        obtain ⟨X, LX, i₁, i₂, -, -, hval⟩ := id hv
        exact TQFTSanity.eq_one_of_isExtendedValue_three_link A hA hval ▸ hv
      · exact Or.inr ⟨h, if_neg h⟩)
    fun G hG => absurd hG (not_hasTurnback_empty G)
  refine ⟨F, φ, hH, ?_, fun G => ?_⟩
  · refine (hφ F).trans (if_pos ⟨_, extendedSphere 0, ∅, j₁, j₂, hG, ?_,
      TQFTSanity.isExtendedValue_extendedSphere 3 A 0⟩)
    simp [F, K, Skein.FramedLink.coe_empty]
  · rw [hφ G]
    by_cases h : ∃ v, G.IsGluedValue 3 A N K v
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)

/-- Property. The value of the invariant of a pair of the 3-sphere gives the extended 3-sphere of
weight `0` the same value. -/
theorem isExtendedValue_sphere_of_isPairValue {p : ℕ} {A : ℂˣ}
    {Λ : Skein.FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {v : ℂ}
    (h : IsPairValue p A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) Λ v) :
    ∃ L : Skein.FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier,
      (L : Set (BordismB.sphere 2).carrier) =
        CGP.UnitBall.s3Diffeo '' (Λ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
        ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L v := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (2 + 1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : ConnectedSpace (BordismB.sphere 2).carrier :=
    isConnected_iff_connectedSpace.1 (_root_.isConnected_sphere hrank 0 zero_le_one)
  have : ConnectedSpace (⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty).toBordismB.carrier := this
  let ψ := CGP.UnitBall.s3Diffeo
  have ho : (Manifold.sphereOrientation (2 + 1)).Preserves
      (BordismB.sphere 2).orientation ψ :=
    Manifold.ModelChange.preserves_equiv _ _ _
  refine ⟨Λ.map ψ, Skein.FramedLink.coe_map ψ.contMDiff ψ.injective ho Λ, ?_⟩
  have h1 := IsExtendedValue.of_isPairValue (X := (⟨BordismB.sphere 2, 0⟩ :
    ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)) h.overHalfSpace
  have e : kappa p A ^ (0 : ℤ) * v = v := by rw [zpow_zero, one_mul]
  exact e ▸ h1

/-- Value at genus one. A solid torus without a link and the same with its core pair with the
other solid torus, without a link and with its core, to `η`, `η μ^a δ`, `η μ^b δ` and
`η μ^a (-A⁴ - A⁻⁴) μ^b δ`, the unknots and the Hopf link of the 3-sphere.  So, with no hypothesis
on `θ_p`, the first has the glued value `η`, and the two vectors are independent where `η ≠ 0`,
`δ ≠ 0` and `δ ≠ -A⁴ - A⁻⁴`: there the torus has rank at least two. -/
theorem exists_torus_linearIndependent (p : ℕ) (A : ℂˣ) (hη : eta p A ≠ 0)
    (hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0)
    (hH : -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4 ≠ -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) :
    ∃ (F₀ F₁ : PointFilling (BandedPoints.empty flatTorusExtended))
      (N : ExtendedBordismB flatTorusExtended ExtendedSurface.empty),
      F₀.IsGluedValue p A N (∅ : Set N.toBordismB.carrier) (eta p A) ∧
      LinearIndependent ℂ ![PointStateSpace.mk p A F₀, PointStateSpace.mk p A F₁] := by
  classical
  obtain ⟨H, N, j₁, j₂, L, K, Λ₁, Λ₂, Λ₃, a, b, hG, hne, h₁, h₂, h₃, hp₁, hp₂, hp₃⟩ :=
    exists_torusCores p A
  obtain ⟨X₁, hX₁, hv₁⟩ := isExtendedValue_sphere_of_isPairValue hp₁
  obtain ⟨X₂, hX₂, hv₂⟩ := isExtendedValue_sphere_of_isPairValue hp₂
  obtain ⟨X₃, hX₃, hv₃⟩ := isExtendedValue_sphere_of_isPairValue hp₃
  rw [← hX₁] at h₁
  rw [← hX₂] at h₂
  rw [← hX₃] at h₃
  let F₀ : PointFilling (BandedPoints.empty flatTorusExtended) :=
    ⟨⟨ExtendedSurface.empty, inferInstance⟩, H,
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) : Set H.toBordismB.carrier),
      isTangle_empty_of_framedLink H ∅⟩
  let F₁ : PointFilling (BandedPoints.empty flatTorusExtended) :=
    ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, (L : Set H.toBordismB.carrier),
      isTangle_empty_of_framedLink H L⟩
  have hF : F₁ ≠ F₀ := fun h => by
    have h' : (L : Set H.toBordismB.carrier) =
        ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) : Set H.toBordismB.carrier) :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1
        (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2)
    exact hne.ne_empty (h'.trans Skein.FramedLink.coe_empty)
  have key : ∀ (M : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (u v : ℂ),
      F₀.IsGluedValue p A N (M : Set N.toBordismB.carrier) u →
      F₁.IsGluedValue p A N (M : Set N.toBordismB.carrier) v →
      ∃ φ : PointStateSpace p A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ,
        φ (PointStateSpace.mk p A F₀) = u ∧ φ (PointStateSpace.mk p A F₁) = v := by
    intro M u v hu hv
    let z : PointFilling (BandedPoints.empty flatTorusExtended) → ℂ := fun G =>
      if G = F₀ then u else if G = F₁ then v
      else if h : ∃ w, G.IsGluedValue p A N (M : Set N.toBordismB.carrier) w then h.choose else 0
    obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk p A N (M : Set N.toBordismB.carrier)
      (isTangle_empty_of_framedLink N.reverse M) z
      (fun G => by
        by_cases h0 : G = F₀
        · left; simpa [z, h0] using hu
        by_cases h1 : G = F₁
        · left; simpa [z, h1, hF] using hv
        by_cases h : ∃ w, G.IsGluedValue p A N (M : Set N.toBordismB.carrier) w
        · left; simpa [z, h0, h1, h] using h.choose_spec
        · right; exact ⟨h, by simp [z, h0, h1, h]⟩)
      fun G hG => absurd hG (not_hasTurnback_empty G)
    exact ⟨φ, (hφ F₀).trans (by simp [z]), (hφ F₁).trans (by simp [z, hF])⟩
  have hsphere : IsExtendedValue p A (⟨BordismB.sphere 2, 0⟩ :
      ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) ∅ (eta p A) := by
    simpa using TQFTSanity.isExtendedValue_extendedSphere p A 0
  have h₀ : F₀.IsGluedValue p A N
      ((∅ : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) : Set N.toBordismB.carrier)
      (eta p A) :=
    ⟨⟨BordismB.sphere 2, 0⟩, ∅, j₁, j₂, hG, by simp [F₀, Skein.FramedLink.coe_empty], hsphere⟩
  obtain ⟨φ, hφ₀, hφ₁⟩ := key ∅ _ _ h₀
    ⟨⟨BordismB.sphere 2, 0⟩, X₁, j₁, j₂, hG, by simp [F₁, h₁, Skein.FramedLink.coe_empty], hv₁⟩
  obtain ⟨ψ, hψ₀, hψ₁⟩ := key K _ _
    ⟨⟨BordismB.sphere 2, 0⟩, X₂, j₁, j₂, hG, by simp [F₀, h₂, Skein.FramedLink.coe_empty], hv₂⟩
    ⟨⟨BordismB.sphere 2, 0⟩, X₃, j₁, j₂, hG, h₃, hv₃⟩
  refine ⟨F₀, F₁, N, by simpa using h₀, LinearIndependent.pair_iff.2 fun s t hst => ?_⟩
  have e₁ := congrArg φ hst
  have e₂ := congrArg ψ hst
  simp only [map_add, map_smul, map_zero, hφ₀, hφ₁, hψ₀, hψ₁, smul_eq_mul] at e₁ e₂
  set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hδdef
  set ν : ℂ := -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4
  set μa : ℂ := ((twistFactor A 1 ^ a : ℂˣ) : ℂ) with hμa
  set μb : ℂ := ((twistFactor A 1 ^ b : ℂˣ) : ℂ) with hμb
  have ht : t * (eta p A * μa * μb * δ * (ν - δ)) = 0 := by
    linear_combination e₂ - μb * δ * e₁
  obtain rfl : t = 0 := (mul_eq_zero.1 ht).resolve_right <| mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hη (Units.ne_zero _)) (Units.ne_zero _)) hδ) (sub_ne_zero.2 hH)
  exact ⟨(mul_eq_zero.1 (by linear_combination e₁ : s * eta p A = 0)).resolve_right hη, rfl⟩

/-- Value. So at `p = 5` and every primitive tenth root `A` the torus has rank at least two, as
`d = (p - 1) / 2 = 2` small colours predict, with no hypothesis. -/
theorem exists_torus_linearIndependent_five (A : ℂˣ) (hA : IsPrimitiveRoot (A : ℂ) 10) :
    ∃ F₀ F₁ : PointFilling (BandedPoints.empty flatTorusExtended),
      LinearIndependent ℂ ![PointStateSpace.mk 5 A F₀, PointStateSpace.mk 5 A F₁] := by
  have hne : ∀ k, 0 < k → k < 10 → (A : ℂ) ^ k ≠ 1 := fun k h0 h1 =>
    hA.pow_ne_one_of_pos_of_lt h0.ne' h1
  have h5 : (A : ℂ) ^ 5 = -1 := by
    have h : ((A : ℂ) ^ 5 - 1) * ((A : ℂ) ^ 5 + 1) = 0 := by
      linear_combination hA.pow_eq_one
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (hne 5 (by norm_num) (by norm_num))))
  have hinv : ((A⁻¹ : ℂˣ) : ℂ) = -(A : ℂ) ^ 4 := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -h5)
  have hη : eta 5 A ≠ 0 := by
    rw [eta]
    refine div_ne_zero (fun h => hne 4 (by norm_num) (by norm_num) ?_)
      (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))))
    rw [hinv] at h
    linear_combination (A : ℂ) ^ 2 * h + (A : ℂ) ^ 5 * h5 - h5
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h
    rw [hinv] at h
    refine hne 1 (by norm_num) (by norm_num) ?_
    linear_combination (A : ℂ) ^ 8 * h +
      ((A : ℂ) ^ 5 - 1 + (A : ℂ) * ((A : ℂ) ^ 10 - (A : ℂ) ^ 5 + 1)) * h5
  have hν : -(A : ℂ) ^ 4 - ((A⁻¹ : ℂˣ) : ℂ) ^ 4 ≠ -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 := by
    intro h
    rw [hinv] at h
    have h' : (A : ℂ) * ((A : ℂ) ^ 2 - 1) * ((A : ℂ) + 1) = 0 := by
      linear_combination -h +
        ((A : ℂ) ^ 3 - (A : ℂ) * ((A : ℂ) ^ 10 - (A : ℂ) ^ 5 + 1)) * h5
    have h2 := hne 2 (by norm_num) (by norm_num)
    exact h2 (by linear_combination ((A : ℂ) - 1) *
      (mul_eq_zero.1 h').resolve_left (mul_ne_zero A.ne_zero (sub_ne_zero.2 h2)))
  obtain ⟨F₀, F₁, -, -, h⟩ := exists_torus_linearIndependent 5 A hη hδ hν
  exact ⟨F₀, F₁, h⟩

open TQFTSanity in
/-- At a primitive `2p`-th root the space `V_p` of the torus has `(p - 1) / 2` linearly independent
vectors: those of one 3-manifold with as many framed links. -/
private theorem exists_linearIndependent_torus (p : ℕ) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (L : Fin ((p - 1) / 2) → Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
      LinearIndependent ℂ fun i => StateSpace.mk p A H (L i) := by
  obtain ⟨H, N, L, K, v, hL, hv, hdet⟩ := exists_isGluedValue_torus p A hA
  exact ⟨H, L, linearIndependent_mk_of_det (p := p) (A := A) hL hv hdet⟩

open TQFTSanity in
/-- Two tori have the square of this number of linearly independent vectors: those of two copies of
the 3-manifold with a framed link in each copy. -/
private theorem exists_linearIndependent_two_tori (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (L : Fin ((p - 1) / 2) × Fin ((p - 1) / 2) →
        Skein.FramedLink (𝓡∂ (2 + 1)) (H.sum H).toBordismB.carrier),
      LinearIndependent ℂ fun q => StateSpace.mk p A (H.sum H) (L q) := by
  have hκ : kappa p A ≠ 0 := by
    obtain ⟨r, rfl | rfl⟩ := p.even_or_odd'
    · exact (PairSanity.eta_sq_mul_colouredStabilizer r A (by omega)
        (by rwa [show 4 * r = 2 * (2 * r) by ring])).2.1
    · exact (eta_ne_zero_and_kappa_ne_zero ⟨r, rfl⟩ (by omega) A (Or.inl hA)).2
  have hset : ∀ {α β : Type} {s s' : Set α} {t t' : Set β},
      (Sum.inl '' s ∪ Sum.inr '' t : Set (α ⊕ β)) = Sum.inl '' s' ∪ Sum.inr '' t' →
        s = s' ∧ t = t' := fun h =>
    ⟨Set.ext fun x => by simpa using Set.ext_iff.1 h (Sum.inl x),
      Set.ext fun x => by simpa using Set.ext_iff.1 h (Sum.inr x)⟩
  have hmap : ∀ {α β α' β' γ δ : Type} (f : α → γ) (g : β → δ) (f' : α' → γ) (g' : β' → δ)
      (s : Set α) (t : Set β) (s' : Set α') (t' : Set β'),
      (Sum.inl '' (f '' s ∪ f' '' s') ∪ Sum.inr '' (g '' t ∪ g' '' t') : Set (γ ⊕ δ)) =
        Sum.map f g '' (Sum.inl '' s ∪ Sum.inr '' t) ∪
          Sum.map f' g' '' (Sum.inl '' s' ∪ Sum.inr '' t') := by
    intro α β α' β' γ δ f g f' g' s t s' t'
    simp only [image_union, image_image, Sum.map_inl, Sum.map_inr]
    ac_rfl
  obtain ⟨H, N, L, K, v, hL, hv, hdet⟩ := exists_isGluedValue_torus p A hA
  choose L' hL' using fun q : Fin ((p - 1) / 2) × Fin ((p - 1) / 2) =>
    exists_framedLink_sum H H (L q.1) (L q.2)
  choose K' hK' using fun q : Fin ((p - 1) / 2) × Fin ((p - 1) / 2) =>
    exists_framedLink_sum N N (K q.1) (K q.2)
  have hinj : Function.Injective L' := fun q r h => by
    have h' := hL' q
    rw [h, hL' r] at h'
    obtain ⟨h₁, h₂⟩ := hset h'
    exact Prod.ext (hL (Skein.FramedLink.ext h₁.symm)) (hL (Skein.FramedLink.ext h₂.symm))
  obtain ⟨X₁, -, -, -, β₁, hβ₁, hw₁⟩ := ExtendedBordismB.exists_isGluing H N
  obtain ⟨X₂, -, -, -, β₂, hβ₂, hw₂⟩ := ExtendedBordismB.exists_isGluing (H.sum H) (N.sum N)
  have hweight : ∀ {X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty} {i₁ i₂},
      H.IsGluing N X i₁ i₂ → X.weight = X₁.weight := by
    rintro X i₁ i₂ ⟨-, β, hβ, hw⟩
    rw [hw, hw₁, hβ.eq hβ₁]
  refine ⟨H, L', linearIndependent_mk_of_det (p := p) (A := A)
    (N := (⟨(N.sum N).toBordismB, (N.sum N).weight + (X₁.weight + X₁.weight - X₂.weight)⟩ :
      ExtendedBordismB (flatTorusExtended.sum flatTorusExtended)
        (ExtendedSurface.empty.sum ExtendedSurface.empty))) (K := K')
    (v := Matrix.kroneckerMap (· * ·) v v) hinj (fun q r => ?_) ?_⟩
  · obtain ⟨X, LX, i₁, i₂, hX, hLX, hx⟩ := hv q.1 r.1
    obtain ⟨Y, LY, j₁, j₂, hY, hLY, hy⟩ := hv q.2 r.2
    obtain ⟨Z, hZ⟩ := exists_framedLink_sum X Y LX LY
    refine ⟨X.sum Y, Z, Sum.map i₁ j₁, Sum.map i₂ j₂, ⟨hX.1.sum hY.1, β₂, hβ₂, ?_⟩, ?_, ?_⟩
    · have e : (X.sum Y).weight = X.weight + Y.weight := rfl
      dsimp only
      linarith [hweight hX, hweight hY, hw₂]
    · rw [hZ, hLX, hLY, hL', hK']
      exact hmap _ _ _ _ _ _ _ _
    · apply IsExtendedValue.sum hx hy <;> assumption
  · rw [Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hdet) (pow_ne_zero _ hdet)

/-- Value at genus one. At every odd `p` and every primitive `2p`-th root `A` the torus without
points has rank at least `d = (p - 1) / 2`, the number of small colours, with no hypothesis: one
3-manifold with boundary the torus carries so many framed links with independent vectors. -/
theorem exists_torus_linearIndependent_card (p : ℕ) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ F : Fin ((p - 1) / 2) → PointFilling (BandedPoints.empty flatTorusExtended),
      LinearIndependent ℂ fun i => PointStateSpace.mk p A (F i) := by
  obtain ⟨H, L, h⟩ := exists_linearIndependent_torus p A hA
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace p A flatTorusExtended
  refine ⟨fun i => ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, (L i : Set H.toBordismB.carrier),
    isTangle_empty_of_framedLink H (L i)⟩, ?_⟩
  have h' := h.map' e.toLinearMap e.ker
  rwa [show e.toLinearMap ∘ (fun i => StateSpace.mk p A H (L i)) = _ from
    funext fun i => he ExtendedSurface.empty H (L i) (isTangle_empty_of_framedLink H (L i))] at h'

/-- Value. Two tori without points have rank at least `d ^ 2`, as a tensor product of the spaces
of the two has. -/
theorem exists_two_tori_linearIndependent (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ F : Fin ((p - 1) / 2) × Fin ((p - 1) / 2) →
        PointFilling (BandedPoints.empty (flatTorusExtended.sum flatTorusExtended)),
      LinearIndependent ℂ fun i => PointStateSpace.mk p A (F i) := by
  obtain ⟨H, L, h⟩ := exists_linearIndependent_two_tori p hp A hA
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace p A (flatTorusExtended.sum flatTorusExtended)
  refine ⟨fun i => ⟨⟨ExtendedSurface.empty.sum ExtendedSurface.empty, inferInstance⟩, H.sum H,
    (L i : Set (H.sum H).toBordismB.carrier), isTangle_empty_of_framedLink _ (L i)⟩, ?_⟩
  have h' := h.map' e.toLinearMap e.ker
  rwa [show e.toLinearMap ∘ (fun i => StateSpace.mk p A (H.sum H) (L i)) = _ from
    funext fun i => he _ (H.sum H) (L i) (isTangle_empty_of_framedLink _ (L i))] at h'

/-! ### Well-definedness and dimensions -/

/-- Property. At `p = 3` and `A = exp (π i / 3)` the invariant `θ_p` has one value on every
closed extended 3-manifold with a framed link, with no hypothesis. -/
theorem hasUniqueValues_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) : HasUniqueValues 3 A :=
  fun _ _ _ _ _ _ h h' => (TQFTSanity.eq_one_of_isExtendedValue_three_link A hA h).trans
    (TQFTSanity.eq_one_of_isExtendedValue_three_link A hA h').symm

section Unique

variable {p : ℕ} {A : ℂˣ} {P : BandedPoints S}

/-- Property. The choice of glued values is harmless where `θ_p` has one value: against each test
manifold with a tangle there is one assignment of values to the 3-manifolds with boundary the
surface. -/
theorem existsUnique_assignment (hu : HasUniqueValues p A) {E' : ExtendedSurface}
    [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E') (K : Set N.toBordismB.carrier) :
    ∃! z : PointFilling P → ℂ, ∀ F : PointFilling P, F.IsGluedValue p A N K (z F) ∨
      ((¬ ∃ v, F.IsGluedValue p A N K v) ∧ z F = 0) := by
  classical
  refine ⟨fun F => if h : ∃ v, F.IsGluedValue p A N K v then h.choose else 0, fun F => ?_,
    fun z hz => funext fun F => ?_⟩
  · by_cases h : ∃ v, F.IsGluedValue p A N K v
    · exact Or.inl (by simp only [dif_pos h]; exact h.choose_spec)
    · exact Or.inr ⟨h, dif_neg h⟩
  · rcases hz F with h | ⟨h, h0⟩
    · rw [dif_pos ⟨_, h⟩]
      exact hu.isGluedValue_unique F h (⟨_, h⟩ : ∃ v, F.IsGluedValue p A N K v).choose_spec
    · rw [dif_neg h, h0]

/-- Property. So where `θ_p` has one value and no colour allows a turnback, the space is the
quotient by the radical of the pairing: a combination of vectors vanishes exactly when, against
every test manifold with a tangle, the same combination of the values vanishes. -/
theorem sum_smul_mk_eq_zero_iff (hu : HasUniqueValues p A) (hP : ∀ i, P.colour i ≤ 1)
    {ι : Type} [Fintype ι] (F : ι → PointFilling P) (a : ι → ℂ) :
    ∑ k, a k • PointStateSpace.mk p A (F k) = 0 ↔
      ∀ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier})
        (N : ExtendedBordismB S E'.1) (K : Set N.toBordismB.carrier),
        P.IsTangle N.toBordismB.inCollar K → ∀ z : ι → ℂ,
          (∀ k, (F k).IsGluedValue p A N K (z k) ∨
            ((¬ ∃ v, (F k).IsGluedValue p A N K v) ∧ z k = 0)) →
          ∑ k, a k * z k = 0 := by
  classical
  have ht : turnbackSpan P = ⊥ := by
    rw [turnbackSpan, show {G : PointFilling P | G.HasTurnback} = ∅ from
      eq_empty_iff_forall_notMem.2 fun G hG => by
        obtain ⟨i, hi⟩ := exists_two_le_colour hG
        have := hP i
        omega, Finsupp.supported_empty]
  have key : ∑ k, a k • PointStateSpace.mk p A (F k) =
      Submodule.Quotient.mk (∑ k, a k • Finsupp.single (F k) (1 : ℂ)) :=
    (map_sum (Submodule.mkQ (pointKernel p A P ⊔ turnbackSpan P))
      (fun k => a k • Finsupp.single (F k) (1 : ℂ)) Finset.univ).symm
  rw [key]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  rw [ht, sup_bot_eq]
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker, map_sum, map_smul,
    Finsupp.linearCombination_single, smul_eq_mul, one_mul]
  constructor
  · intro h E' N K hK z hz
    have := E'.2
    obtain ⟨w, hw, -⟩ := existsUnique_assignment hu N K (P := P)
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (h E' N ⟨K, hK⟩ ⟨w, hw⟩)
    congr 1
    rcases hw (F k) with hk | ⟨hk, hk0⟩
    · rcases hz k with hk' | ⟨hk', -⟩
      · exact hu.isGluedValue_unique _ hk' hk
      · exact absurd ⟨_, hk⟩ hk'
    · rcases hz k with hk' | ⟨-, hk'0⟩
      · exact absurd ⟨_, hk'⟩ hk
      · show z k = w (F k); rw [hk0, hk'0]
  · intro h E' N K z
    exact h E' N K.1 K.2 (fun k => z.1 (F k)) fun k => z.2 (F k)

/-- Value. The weight is the framing anomaly alone: at `p = 3` and `A = exp (π i / 3)`, where
`κ = 1`, it does not change a vector, with no hypothesis. -/
theorem mk_weight_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (F : PointFilling P) (k : ℤ) :
    PointStateSpace.mk 3 A (⟨F.1, ⟨F.2.1.toBordismB, F.2.1.weight + k⟩, F.2.2⟩ : PointFilling P) =
      PointStateSpace.mk 3 A F := by
  have hκ := (TQFTSanity.constants_three A hA).1
  rw [(hasUniqueValues_three A hA).mk_weight_add (by rw [hκ]; exact one_ne_zero), hκ, one_zpow,
    one_smul]

/-- Property. Where `κ` is not zero and `θ_p` has one value a change of the weight by `k`
multiplies a vector by `κ ^ k`. -/
theorem mk_weight (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0) (F : PointFilling P) (k : ℤ) :
    PointStateSpace.mk p A (⟨F.1, ⟨F.2.1.toBordismB, F.2.1.weight + k⟩, F.2.2⟩ : PointFilling P) =
      kappa p A ^ k • PointStateSpace.mk p A F :=
  hu.mk_weight_add hκ F k

/-- Value. With an odd sum of the colours there is no tangle, so the space is zero: the parity
condition on the colours of the points of a surface. -/
theorem eq_zero_of_odd_strandCount (p : ℕ) (A : ℂˣ) (h : Odd P.strandCount)
    (x : PointStateSpace p A P) : x = 0 := by
  classical
  have hempty : IsEmpty (PointFilling P) := ⟨fun F => by
    obtain ⟨⟨-, n, m, b, a, hp, -⟩, -⟩ := F.2.2.2
    obtain ⟨-, -, -, -, hinj, -, -, hends, hall⟩ := hp
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmem : ∀ u : ℝ, u = 0 ∨ u = 1 →
        ((u, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      rintro u (rfl | rfl) <;> exact ⟨by norm_num, h0⟩
    choose i₀ i₁ hi using hends
    let e : Fin m ⊕ Fin m → Fin P.strandCount := Sum.elim i₀ i₁
    have he : Function.Bijective e := by
      let u : Fin m ⊕ Fin m → Fin m × ℝ := Sum.elim (fun j => (j, 0)) fun j => (j, 1)
      have hu : ∀ s, u s = u s → a (u s).1 ((u s).2, 0) =
          F.2.1.toBordismB.outCollar (Manifold.halfLineMk 0, P.cable (e s) 0) := by
        rintro (j | j) -
        · have := (hi j 0 h0).1
          rwa [neg_zero] at this
        · exact (hi j 0 h0).2
      constructor
      · intro s t hst
        have hs : (u s).2 = 0 ∨ (u s).2 = 1 := by cases s <;> simp [u]
        have ht : (u t).2 = 0 ∨ (u t).2 = 1 := by cases t <;> simp [u]
        obtain ⟨h1, h2⟩ := hinj _ _ _ (hmem _ hs) _ (hmem _ ht)
          ((hu s rfl).trans ((congrArg (fun i => F.2.1.toBordismB.outCollar
            (Manifold.halfLineMk 0, P.cable i 0)) hst).trans (hu t rfl).symm))
        have h2' : (u s).2 = (u t).2 := congrArg Prod.fst h2
        cases s <;> cases t <;> simp [u] at h1 h2' ⊢ <;> exact h1
      · intro i
        obtain ⟨j, hj | hj⟩ := hall i
        · have h1 := hu (Sum.inl j) rfl
          refine ⟨Sum.inl j, ?_⟩
          have h2 := (F.2.1.toBordismB.injective_outCollar (h1.symm.trans hj))
          exact (P.cable_eq_cable h0 h0 (congrArg Prod.snd h2)).1
        · have h1 := hu (Sum.inr j) rfl
          refine ⟨Sum.inr j, ?_⟩
          have h2 := (F.2.1.toBordismB.injective_outCollar (h1.symm.trans hj))
          exact (P.cable_eq_cable h0 h0 (congrArg Prod.snd h2)).1
    have hc := Fintype.card_of_bijective he
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    obtain ⟨r, hr⟩ := h
    omega⟩
  have hx : x ∈ Submodule.span ℂ (range (PointStateSpace.mk p A (P := P))) := by
    rw [PointStateSpace.span_range_mk]; trivial
  rwa [range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx

/-- Value. Where `η` vanishes every surface with a point has the zero space: there every glued
value of a 3-manifold with a point is zero. -/
theorem eq_zero_of_eta_eq_zero (hη : eta p A = 0) [Nonempty S.surface.carrier]
    (x : PointStateSpace p A P) : x = 0 := by
  have hmk : ∀ F : PointFilling P, PointStateSpace.mk p A F = 0 := fun F => by
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ?_)
    simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker,
      Finsupp.linearCombination_single, one_smul]
    intro E' N K z
    rcases z.2 F with ⟨X, LX, j₁, j₂, hg, -, hval⟩ | ⟨-, h⟩
    · have : Nonempty F.2.1.toBordismB.carrier :=
        ⟨F.2.1.toBordismB.outEnd (Classical.arbitrary S.surface.carrier)⟩
      have := TQFTSanity.nonempty_of_isGluing hg
      exact TQFTSanity.eq_zero_of_isExtendedValue_of_eta_eq_zero hval hη
    · exact h
  have hx : x ∈ Submodule.span ℂ (range (PointStateSpace.mk p A (P := P))) := by
    rw [PointStateSpace.span_range_mk]; trivial
  refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ hx)
  rintro _ ⟨F, rfl⟩
  exact (Submodule.mem_bot ℂ).2 (hmk F)

end Unique

/-- Value. At `p = 3` and `A = exp (π i / 3)`, where every closed extended 3-manifold has a value,
the glued value of any two 3-manifolds with tangles is `1`. -/
theorem isGluedValue_three_iff (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (hex : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ v, IsExtendedValue 3 A X L v)
    {P : BandedPoints S} (F : PointFilling P) {E' : ExtendedSurface}
    [IsEmpty E'.surface.carrier] (N : ExtendedBordismB S E') (K : Set N.toBordismB.carrier)
    (hK : P.IsTangle N.toBordismB.inCollar K) (v : ℂ) : F.IsGluedValue 3 A N K v ↔ v = 1 := by
  have hval : ∀ {w}, F.IsGluedValue 3 A N K w → w = 1 := fun ⟨_, _, _, _, _, _, h⟩ =>
    TQFTSanity.eq_one_of_isExtendedValue_three_link A hA h
  refine ⟨hval, ?_⟩
  rintro rfl
  have := F.1.2
  obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_isGluing F.2.1 N
  obtain ⟨LX, hLX⟩ := BandedPoints.IsTangle.exists_framedLink_union hX.1 F.2.2.2 hK
  obtain ⟨w, hw⟩ := hex _ _ X LX
  have hg : F.IsGluedValue 3 A N K w := ⟨X, LX, j₁, j₂, hX, hLX, hw⟩
  exact hval hg ▸ hg

/-- Value. So there all 3-manifolds with tangles at given points, of any colours, have one
vector: every space is at most a line. -/
theorem mk_eq_mk_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (hex : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ v, IsExtendedValue 3 A X L v)
    {P : BandedPoints S} (F F' : PointFilling P) :
    PointStateSpace.mk 3 A F = PointStateSpace.mk 3 A F' :=
  PointStateSpace.mk_eq_mk_of_isGluedValue fun E' N K hK => by
    have := E'.2
    exact ⟨fun z => (isGluedValue_three_iff A hA hex F N K hK z).trans
        (isGluedValue_three_iff A hA hex F' N K hK z).symm,
      fun z z' h h' => ((isGluedValue_three_iff A hA hex F N K hK z).1 h).trans
        ((isGluedValue_three_iff A hA hex F N K hK z').1 h').symm⟩

/-- Value. At `p = 3` and `A = exp (π i / 3)`, if every closed extended 3-manifold has a value,
any two 3-manifolds with tangles have one vector and, when no colour exceeds one, it is not zero:
the space of every surface with such points that carries a filling is a line, as
`(p - 1) / 2 = 1` small colour on each loop predicts. -/
theorem finrank_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (hex : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ v, IsExtendedValue 3 A X L v)
    {P : BandedPoints S} (hP : ∀ i, P.colour i ≤ 1) (F₀ : PointFilling P) :
    Module.finrank ℂ (PointStateSpace 3 A P) = 1 := by
  classical
  have heq : ∀ F, PointStateSpace.mk 3 A F = PointStateSpace.mk 3 A F₀ := fun F =>
    mk_eq_mk_three A hA hex F F₀
  have : IsEmpty F₀.1.1.surface.carrier := F₀.1.2
  have hK : P.IsTangle F₀.2.1.reverse.toBordismB.inCollar F₀.2.2.1 := F₀.2.2.2
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_mk 3 A F₀.2.1.reverse F₀.2.2.1 hK (fun _ => 1)
    (fun G => Or.inl ((isGluedValue_three_iff A hA hex G F₀.2.1.reverse F₀.2.2.1 hK 1).2 rfl))
    fun G hG => by
      obtain ⟨i, hi⟩ := exists_two_le_colour hG
      have := hP i
      omega
  refine finrank_eq_one (PointStateSpace.mk 3 A F₀) (fun h => ?_) fun x => ?_
  · have h' := hφ F₀
    rw [h, map_zero] at h'
    exact zero_ne_one h'
  · have hx : x ∈ Submodule.span ℂ (range (PointStateSpace.mk 3 A (P := P))) := by
      rw [PointStateSpace.span_range_mk]; trivial
    refine Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ hx)
    rintro _ ⟨F, rfl⟩
    exact (heq F).symm ▸ Submodule.mem_span_singleton_self _

/-- Value. So at `p = 3` the torus without points has the rank `d = 1` of the source, if every
closed extended 3-manifold has a value. -/
theorem finrank_torus_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (hex : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ v, IsExtendedValue 3 A X L v) :
    Module.finrank ℂ (PointStateSpace 3 A (BandedPoints.empty flatTorusExtended)) = 1 := by
  obtain ⟨F, -⟩ := exists_torus_functional_three A hA
  exact finrank_three A hA hex (fun i => i.elim0) F

/-- Value. And the sphere with two points of colour one has a space of dimension one there: the
arc between the points is the only colouring. -/
theorem finrank_twoPoints_three (A : ℂˣ) (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (hex : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ v, IsExtendedValue 3 A X L v) :
    ∃ P : BandedPoints extendedTwoSphere, P.count = 2 ∧ (∀ i, P.colour i = 1) ∧
      Module.finrank ℂ (PointStateSpace 3 A P) = 1 := by
  obtain ⟨P, F, hc, h1, -⟩ := exists_twoPoints_mk_ne_zero A hA
  exact ⟨P, hc, h1, finrank_three A hA hex (fun i => (h1 i).le) F⟩

/-- Value. `V_p(∅)` is the ground ring: where `θ_p` has at most one value on every closed
extended 3-manifold and `κ` is not zero, the space of the empty surface without points is a
line. -/
theorem finrank_emptySurface {p : ℕ} {A : ℂˣ} (hκ : kappa p A ≠ 0) (hu : HasUniqueValues p A) :
    Module.finrank ℂ (PointStateSpace p A (BandedPoints.empty ExtendedSurface.empty)) = 1 :=
  Checks.PointVectors.finrank_empty hu hκ

/-- Value. So it is a line at `p = 3`, `A = exp (π i / 3)`, with no hypothesis on values. -/
theorem finrank_emptySurface_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) :
    Module.finrank ℂ (PointStateSpace 3 A (BandedPoints.empty ExtendedSurface.empty)) = 1 :=
  finrank_emptySurface ((TQFTSanity.constants_three A hA).1 ▸ one_ne_zero)
    (hasUniqueValues_three A hA)

/-! ### The collections of the sources -/

/-- Property. The notion of the source is given back: the collections coloured by `0, …, p - 2` are
the finite families of disjoint embedded oriented arcs with such colours, and nothing more. -/
def colouredArcsEquiv (S : ExtendedSurface) (p : ℕ) :
    {P : BandedPoints S // ∀ i, P.colour i + 2 ≤ p} ≃
      {D : Σ n, (Fin n → ℝ → S.surface.carrier) × (Fin n → Fin (p - 1)) //
        (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (D.2.1 i) (Icc (-1) 1)) ∧
          (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
            mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (D.2.1 i) (Icc (-1) 1) t ≠ 0) ∧
          ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
            D.2.1 i t = D.2.1 j s → i = j ∧ t = s} where
  toFun P := ⟨⟨P.1.count, P.1.interval, fun i => ⟨P.1.colour i, by
      have := P.2 i
      omega⟩⟩,
    P.1.contMDiffOn_interval, P.1.mfderivWithin_interval_ne_zero, P.1.interval_injective⟩
  invFun D := ⟨⟨D.1.1, D.1.2.1, fun i => D.1.2.2 i, D.2.1, D.2.2.1, D.2.2.2⟩, fun i => by
      have := (D.1.2.2 i).isLt
      show ((D.1.2.2 i : ℕ)) + 2 ≤ p
      omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- The collections of banded points of the sources at `p`: colours in `0, …, p - 2`, with an even
sum of the colours on every component of the surface. -/
def IsSourceCollection (p : ℕ) (P : BandedPoints S) : Prop :=
  (∀ i, P.colour i + 2 ≤ p) ∧ ∀ x : S.surface.carrier,
    Even (∑ i, if P.interval i 0 ∈ connectedComponent x then P.colour i else 0)

/-- Property. A banded point lies in one component, that of its middle. -/
theorem interval_mem_connectedComponent (P : BandedPoints S) (i : Fin P.count) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : P.interval i t ∈ connectedComponent (P.interval i 0) :=
  (isPreconnected_Icc.image _ (P.contMDiffOn_interval i).continuousOn).subset_connectedComponent
    ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩ ⟨t, ht, rfl⟩

open Classical in
/-- Property. The notion of the sources is given back: their collections are the finite families
of disjoint embedded oriented arcs, coloured by `0, …, p - 2`, with an even sum on every
component, and nothing more. -/
def sourceCollectionEquiv (S : ExtendedSurface) (p : ℕ) :
    {P : BandedPoints S // IsSourceCollection p P} ≃
      {D : Σ n, (Fin n → ℝ → S.surface.carrier) × (Fin n → Fin (p - 1)) //
        ((∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (D.2.1 i) (Icc (-1) 1)) ∧
          (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
            mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (D.2.1 i) (Icc (-1) 1) t ≠ 0) ∧
          ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
            D.2.1 i t = D.2.1 j s → i = j ∧ t = s) ∧
        ∀ x : S.surface.carrier,
          Even (∑ i, if D.2.1 i 0 ∈ connectedComponent x then (D.2.2 i : ℕ) else 0)} where
  toFun P := ⟨⟨P.1.count, P.1.interval, fun i => ⟨P.1.colour i, by
      have := P.2.1 i
      omega⟩⟩,
    ⟨P.1.contMDiffOn_interval, P.1.mfderivWithin_interval_ne_zero, P.1.interval_injective⟩,
    P.2.2⟩
  invFun D := ⟨⟨D.1.1, D.1.2.1, fun i => D.1.2.2 i, D.2.1.1, D.2.1.2.1, D.2.1.2.2⟩,
    fun i => by
      have := (D.1.2.2 i).isLt
      show ((D.1.2.2 i : ℕ)) + 2 ≤ p
      omega, D.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Property. For odd `p` the collections of the integral theory, all colours even and at most
`p - 3`, are collections of the sources. -/
theorem isSourceCollection_of_even (p : ℕ) (P : BandedPoints S)
    (h : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p) : IsSourceCollection p P := by
  classical
  refine ⟨fun i => by have := (h i).2; omega, fun x => ?_⟩
  refine Finset.univ.sum_induction _ Even (fun a b ha hb => ha.add hb) (by simp) fun i _ => ?_
  split_ifs
  · exact (h i).1
  · exact Even.zero

/-- Property. On a connected surface the parity says that the cables have evenly many strands. -/
theorem isSourceCollection_iff [ConnectedSpace S.surface.carrier] (p : ℕ) (P : BandedPoints S) :
    IsSourceCollection p P ↔ (∀ i, P.colour i + 2 ≤ p) ∧ Even P.strandCount := by
  classical
  have hsum : ∀ x : S.surface.carrier,
      (∑ i, if P.interval i 0 ∈ connectedComponent x then P.colour i else 0) = P.strandCount :=
    fun x => Finset.sum_congr rfl fun i _ =>
      if_pos (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  obtain ⟨x⟩ := (inferInstance : Nonempty S.surface.carrier)
  exact and_congr_right fun _ =>
    ⟨fun h => hsum x ▸ h x, fun h y => (hsum y).symm ▸ h⟩

/-- Property. So on a connected surface the collections that are wider only by the parity carry
the zero space. -/
theorem eq_zero_of_not_isSourceCollection [ConnectedSpace S.surface.carrier] {p : ℕ} (A : ℂˣ)
    {P : BandedPoints S} (hc : ∀ i, P.colour i + 2 ≤ p) (h : ¬ IsSourceCollection p P)
    (x : PointStateSpace p A P) : x = 0 :=
  eq_zero_of_odd_strandCount p A (Nat.not_even_iff_odd.1 fun he =>
    h ((isSourceCollection_iff p P).2 ⟨hc, he⟩)) x

/-- Example and anti-example. For odd `p ≥ 5` one point of colour two on the sphere is a
collection of the sources, one of colour one and one of colour `p - 1` are none. -/
theorem exists_isSourceCollection {p : ℕ} (hp : 5 ≤ p) :
    ∃ P Q R : BandedPoints extendedTwoSphere, IsSourceCollection p P ∧ P.strandCount = 2 ∧
      ¬ IsSourceCollection p Q ∧ (∀ i, Q.colour i + 2 ≤ p) ∧ ¬ IsSourceCollection p R := by
  classical
  obtain ⟨x⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, h0, h1, h2, h3⟩ := SurfaceArc.exists_arc x
  refine ⟨onePoint γ 2 h1 h2 h3, onePoint γ 1 h1 h2 h3, onePoint γ (p - 1) h1 h2 h3,
    isSourceCollection_of_even p _ fun _ => ⟨even_two, hp⟩, by simp [BandedPoints.strandCount],
    fun h => ?_, fun _ => show 1 + 2 ≤ p by omega, fun h => ?_⟩
  · have h' := h.2 (γ 0)
    simp at h'
  · have : p - 1 + 2 ≤ p := h.1 0
    omega

/-- Property. The surface without points is singled out by the surface alone: every diffeomorphism
of the surface carries its banded points onto themselves.  A single point of colour zero gives the
same space, but an exchange of two components moves it. -/
theorem exists_perm_empty_of_diffeomorph
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    ∃ σ : Equiv.Perm (Fin (BandedPoints.empty S).count), ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      f ((BandedPoints.empty S).interval i t) = (BandedPoints.empty S).interval (σ i) t :=
  ⟨1, fun i => i.elim0⟩

/-- Property. `BandedPoints.empty` is the only collection without points. -/
theorem eq_empty_iff (P : BandedPoints S) : P = BandedPoints.empty S ↔ P.count = 0 := by
  refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
  obtain ⟨n, γ, c, h1, h2, h3⟩ := P
  subst h
  obtain rfl : γ = fun i => i.elim0 := funext fun i => i.elim0
  obtain rfl : c = fun i => i.elim0 := funext fun i => i.elim0
  rfl

/-! ### Upper bounds -/

/-- Value. At `p = 3`, with values, the sphere with one point of colour two has the zero space:
all its vectors are equal, and the flat arch turns back. -/
theorem exists_point_two_eq_zero_three (A : ℂˣ)
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
    (hex : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
      (X : ExtendedBordismB E E') (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier),
      ∃ v, IsExtendedValue 3 A X L v) :
    ∃ P : BandedPoints extendedTwoSphere, P.count = 1 ∧ (∀ i, P.colour i = 2) ∧
      ∀ x : PointStateSpace 3 A P, x = 0 := by
  obtain ⟨y⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc y
  obtain ⟨B, -, -, -, -⟩ := exists_isGluing_extendedSphere_ball
  have hT := isTangle_arch B.reverse γ h1 h2 h3
  have hturn := hasTurnback_arch inferInstance B.reverse γ h1 h2 h3 hT
  refine ⟨onePoint γ 2 h1 h2 h3, rfl, fun _ => rfl, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℂ (range (PointStateSpace.mk 3 A (P := onePoint γ 2 h1 h2 h3))) := by
    rw [PointStateSpace.span_range_mk]; trivial
  refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ hx)
  rintro _ ⟨G, rfl⟩
  exact (Submodule.mem_bot ℂ).2
    ((mk_eq_mk_three A hA hex G _).trans (mk_eq_zero_of_hasTurnback 3 A _ hturn))

/-- Value. At `p = 5` the sphere with one point of colour three, the largest, has the zero space,
with no hypothesis. -/
theorem exists_point_three_eq_zero_five (A : ℂˣ) :
    ∃ P : BandedPoints extendedTwoSphere, P.count = 1 ∧ (∀ i, P.colour i = 3) ∧
      ∀ x : PointStateSpace 5 A P, x = 0 := by
  obtain ⟨y⟩ := nonempty_extendedTwoSphere_carrier
  obtain ⟨γ, -, h1, h2, h3⟩ := SurfaceArc.exists_arc y
  exact ⟨onePoint γ 3 h1 h2 h3, rfl, fun _ => rfl,
    eq_zero_of_odd_strandCount 5 A ⟨1, by simp [BandedPoints.strandCount]⟩⟩

/-- Value. At `p = 2` and `A ^ 4 = -1`, where the Kirby colour is empty and a circle has the value
zero, every surface whose cables have a strand has exactly the zero space, with no hypothesis on
`θ_p`: whatever invariant cannot tell from zero is divided out. -/
theorem eq_zero_of_strand_two {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1) {P : BandedPoints S}
    (j : Fin P.strandCount) (x : PointStateSpace 2 A P) : x = 0 := by
  have hp : levelColours 2 = ∅ := by simp [levelColours]
  have hmk : ∀ F : PointFilling P, PointStateSpace.mk 2 A F = 0 := fun F => by
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ?_)
    simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker,
      Finsupp.linearCombination_single, one_smul]
    intro E' N K z
    rcases z.2 F with ⟨X, LX, j₁, j₂, -, hLX, hval⟩ | ⟨-, h⟩
    · obtain ⟨δ, hδ, hmem⟩ := outCollar_centre_mem_of_isTangle F.2.2.2 j
      refine hval.eq_zero_of_nonempty hp hA ?_
      rw [hLX]
      exact ⟨_, Or.inl (mem_image_of_mem j₁ (hmem 0 ⟨le_rfl, hδ⟩))⟩
    · exact h
  have hx : x ∈ Submodule.span ℂ (range (PointStateSpace.mk 2 A (P := P))) := by
    rw [PointStateSpace.span_range_mk]; trivial
  refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ hx)
  rintro _ ⟨F, rfl⟩
  exact (Submodule.mem_bot ℂ).2 (hmk F)

/-! ### A point of colour two -/

/-- Value. The Jones–Wenzl quotient leaves a colour two: for odd `p ≥ 5` and a primitive `2p`-th
root `A` the sphere with three banded points of colours two, one and one has a vector which is not
zero, that of two strands from the first point to the others.  The space of this sphere is a line
in the theory; were every band at the two strands a turnback, it would be zero. -/
theorem exists_colour_two_mk_ne_zero {p : ℕ} (hp : Odd p) (h5 : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (P : BandedPoints extendedTwoSphere) (F : PointFilling P),
      P.count = 3 ∧ (∃ i, P.colour i = 2 ∧ ∀ j, j ≠ i → P.colour j = 1) ∧
        PointStateSpace.mk p A F ≠ 0 := by
  obtain ⟨φ, hφ, F, hF⟩ := FurtherTheory.BallTangle.mk_filling_ne_zero p A
    (eta_ne_zero_and_kappa_ne_zero hp (by omega) A (Or.inl hA)).1
    isExtendedValue_sphere_of_isPairValue
    (FurtherTheory.BallTangle.hopf_ne_unlink hp h5 A hA)
  exact ⟨FurtherTheory.BallPoints.points hφ, F, rfl,
    ⟨(0 : Fin 3), rfl, fun j hj => if_neg hj⟩, hF⟩

end

end WRT.BandedPointsSanity
