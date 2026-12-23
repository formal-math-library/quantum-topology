/-
Tests for the Chen–Yang volume conjecture for links.
-/
import Canon.Topology.ThreeManifold.TuraevViro.VolumeConjecture
import Canon.Knot.LinkSimplicialVolume.Sanity
import Canon.Lemmas.Hyperbolic.RegularVolume
import Canon.Lemmas.TuraevViro.OddLevels
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Tests for `TuraevViro.VolumeConjecture`

No link is known here to have Turaev–Viro invariants at all levels: that is the invariance
theorem of Turaev and Viro.  So the tests are of three kinds.

The pieces of the statement are tested on their own.  The root of unity `exp(2πi/r)` is a
primitive `r`-th root of unity whose square is one exactly for odd `r`.  The growth rate is
unique; the numbers `exp(r a / 2π)` have the growth rate `a`, a non-zero constant has the growth
rate `0`, growth rates add under products, they depend only on the absolute values at the large
odd levels, and a sequence of zeros has none.

The assertion is then unfolded for given links: for the unknot, the torus knots and the unlink
of two components, of simplicial volume `0`, it asks for the growth rate `0`; for the Borromean
rings for the growth rate `16 Λ(π/4)`, the hyperbolic volume of their complement; for the
figure-eight knot, of simplicial volume `2` when its complement has the hyperbolic volume
`6 Λ(π/3)`, for the growth rate `2 v₃`.
The sequence of the invariants in the assertion is determined at the large odd levels, and a
link that satisfies the conjecture has invariants there.

Last come consequences of the conjecture: the Turaev–Viro
invariants of a link determine its simplicial volume, a link with constant invariants has
simplicial volume `0`, and one whose invariants are `exp(r a / 2π)` has simplicial volume
`a / v₃`.
-/

namespace TuraevViro

namespace VolumeConjectureSanity

open scoped Manifold Topology
open Metric Filter
open VolumeConjecture Knot Knot.Link

/-! ### The invariants of links -/

/-- A link has at most one Turaev–Viro invariant at a root of unity. -/
private theorem IsTuraevViroInvariant.unique {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {r : ℕ} {q : ℂˣ} {x y : ℂ}
    (hx : L.IsTuraevViroInvariant r q x) (hy : L.IsTuraevViroInvariant r q y) : x = y := by
  unfold Knot.Link.IsTuraevViroInvariant at hx hy
  obtain ⟨-, -, -, ⟨T, hT⟩, hx'⟩ := hx
  obtain ⟨-, -, -, -, hy'⟩ := hy
  have hA : (Units.mk0 (Complex.exp (Complex.log q / 2)) (Complex.exp_ne_zero _)) ^ 2 = q := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log q / 2) = Complex.log q by push_cast; ring,
      Complex.exp_log q.ne_zero]
  exact (hx' T hT _ hA).symm.trans (hy' T hT _ hA)

/-- A homeomorphism carries cone neighbourhoods to cone neighbourhoods. -/
private theorem isConeNeighborhood_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {p : X} {U : Set X} {S : Type} {_ : TopologicalSpace S}
    (h : IsConeNeighborhood p U S) : IsConeNeighborhood (e p) (e '' U) S := by
  unfold IsConeNeighborhood at h ⊢
  obtain ⟨hU, f, s, hf⟩ := h
  have h1 : (e.image U).symm ⟨e p, Set.mem_image_of_mem e (mem_of_mem_nhds hU)⟩ =
      ⟨p, mem_of_mem_nhds hU⟩ := Subtype.ext (e.symm_apply_apply p)
  exact ⟨e.isOpenMap.image_mem_nhds hU, (e.image U).symm.trans f, s, (congrArg f h1).trans hf⟩

/-- Points that correspond under a homeomorphism have cone neighbourhoods over the same
spaces. -/
private theorem exists_isConeNeighborhood_iff {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {p : X} {S : Type} {_ : TopologicalSpace S} :
    (∃ U, IsConeNeighborhood (e p) U S) ↔ ∃ U, IsConeNeighborhood p U S :=
  ⟨fun ⟨U, h⟩ => ⟨e.symm '' U, by
    simpa only [e.symm_apply_apply] using isConeNeighborhood_image e.symm h⟩,
    fun ⟨U, h⟩ => ⟨e '' U, isConeNeighborhood_image e h⟩⟩

/-- A homeomorphism carries only singular points to singular points. -/
private theorem isConeSingularPoint_of_apply {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {p : X} (h : IsConeSingularPoint (e p)) :
    IsConeSingularPoint p := by
  unfold IsConeSingularPoint at h ⊢
  first
    | simpa only [exists_isConeNeighborhood_iff e, exists_and_left, exists_and_right] using h
    | exact fun U hU => h _ (isConeNeighborhood_image e hU)
    | assumption

/-- Glued tetrahedra of a space, carried to a homeomorphic space. -/
private noncomputable abbrev transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (T : GluedTetrahedra X) : GluedTetrahedra Y :=
  { Tet := T.Tet, Face := T.Face, fintypeTet := T.fintypeTet,
    fintypeFace := T.fintypeFace, side := T.side, perm := T.perm,
    perm_apex := T.perm_apex, ideal := T.ideal, ideal_perm := T.ideal_perm,
    homeo := T.homeo.trans e }

/-- The vertices are carried along. -/
private theorem mem_vertexPoints_transport {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {T : GluedTetrahedra X} {p : Y}
    (h : e.symm p ∈ T.vertexPoints) : p ∈ (transport e T).vertexPoints := by
  obtain ⟨y, rfl⟩ := e.surjective p
  have h' : y ∈ T.vertexPoints := by rwa [e.symm_apply_apply] at h
  unfold GluedTetrahedra.vertexPoints at h h' ⊢
  first
    | (obtain ⟨a, b, rfl⟩ := h'
       exact ⟨a, b, rfl⟩)
    | (obtain ⟨a, rfl⟩ := h'
       exact ⟨a, rfl⟩)
    | (obtain ⟨a, b, c, rfl⟩ := h'
       exact ⟨a, b, c, rfl⟩)
    | (obtain ⟨a, b, c, d, rfl⟩ := h'
       exact ⟨a, b, c, d, rfl⟩)
    | assumption

/-- Pseudo-triangulations are carried to pseudo-triangulations. -/
private theorem isPseudoTriangulation_transport {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {T : GluedTetrahedra X} (hT : T.IsPseudoTriangulation) :
    (transport e T).IsPseudoTriangulation := by
  unfold GluedTetrahedra.IsPseudoTriangulation at hT ⊢
  refine ⟨hT.1, fun p hp => mem_vertexPoints_transport e (hT.2 _ ?_)⟩
  refine isConeSingularPoint_of_apply e ?_
  rwa [e.apply_symm_apply]

/-- Glued tetrahedra have the state sums of the glued tetrahedra they are carried to. -/
private theorem isStateSum_of_transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {T : GluedTetrahedra X} {r : ℕ} {q : ℂˣ} {x : ℂ}
    (h : (transport e T).IsStateSum r q x) : T.IsStateSum r q x := by
  have hs : ∀ p, IsConeSingularPoint (e p) ↔ IsConeSingularPoint p := fun p =>
    ⟨isConeSingularPoint_of_apply e, fun hp =>
      isConeSingularPoint_of_apply e.symm (by rwa [e.symm_apply_apply])⟩
  have hh : (T.homeo.trans e).trans e.symm = T.homeo :=
    Homeomorph.ext fun _ => e.symm_apply_apply _
  have hTT : transport e.symm (transport e T) = T :=
    congrArg (fun f => ({ T with homeo := f } : GluedTetrahedra X)) hh
  have hv : ∀ p, e p ∈ (transport e T).vertexPoints ↔ p ∈ T.vertexPoints := fun p =>
    ⟨fun hp => by
      have h1 : p ∈ (transport e.symm (transport e T)).vertexPoints :=
        mem_vertexPoints_transport e.symm hp
      rwa [hTT] at h1,
      fun hp => mem_vertexPoints_transport e (by rwa [e.symm_apply_apply])⟩
  have hV : Nat.card {p // p ∈ T.vertexPoints} =
      Nat.card {p // p ∈ (transport e T).vertexPoints} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun p => (hv p).symm)
  have hI : Nat.card {p // p ∈ T.vertexPoints ∧ ¬ IsConeSingularPoint p} =
      Nat.card {p // p ∈ (transport e T).vertexPoints ∧ ¬ IsConeSingularPoint p} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun p =>
      and_congr (hv p).symm (not_congr (hs p).symm))
  intro A hA
  refine Eq.trans ?_ (h A hA)
  first
    | (try unfold GluedTetrahedra.stateSum
       repeat' first
         | rfl
         | exact hI
         | exact hV
         | exact propext (hs _).symm
         | exact Subsingleton.elim _ _
         | funext _
         | congr 1
       done)
    | (try unfold GluedTetrahedra.stateSum
       done)

/-- Homeomorphic spaces have the same invariants. -/
private theorem IsInvariant.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {r : ℕ} {q : ℂˣ} {x : ℂ} (h : TuraevViro.IsInvariant X r q x) :
    TuraevViro.IsInvariant Y r q x := by
  unfold TuraevViro.IsInvariant at h ⊢
  obtain ⟨h1, h3, hq, ⟨T, hT⟩, hx⟩ := h
  refine ⟨?_, h3, hq, ⟨transport e T, isPseudoTriangulation_transport e hT⟩, fun T' hT' => ?_⟩
  · unfold IsPseudoThreeManifold at h1 ⊢
    intro p
    obtain ⟨y, rfl⟩ := e.surjective p
    obtain ⟨S, i1, i2, hS1, hS2, hS3, U, hU⟩ := h1 y
    exact ⟨S, i1, i2, hS1, hS2, hS3, e '' U, isConeNeighborhood_image e hU⟩
  · exact isStateSum_of_transport e.symm
      (hx (transport e.symm T') (isPseudoTriangulation_transport e.symm hT'))

/-- The invariants of the link without components are those of the 3-sphere. -/
private theorem isTuraevViroInvariant_iff_of_eq_zero
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} {r : ℕ} {q : ℂˣ} {x : ℂ} :
    L.IsTuraevViroInvariant r q x ↔
      IsInvariant (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r q x := by
  let e : Knot.Link.IsTuraevViroInvariant.CrushedSphere L ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toFun := Quot.lift id fun _ _ h => h.choose.elim0
      invFun := Quot.mk _
      left_inv := by rintro ⟨y⟩; rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_quot_lift _ continuous_id
      continuous_invFun := continuous_quot_mk }
  exact ⟨fun h => IsInvariant.of_homeomorph e h, fun h => IsInvariant.of_homeomorph e.symm h⟩

/-- The space that contains the 3-sphere has dimension `4`. -/
private theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A smooth map from the plane to the 3-sphere misses a point. -/
private theorem exists_forall_ne {f : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) 1 f) : ∃ v, ∀ p, f p ≠ v := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 1
      (fun p => (f p : EuclideanSpace ℝ (Fin 4))) :=
    haveI := fact_finrank
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).comp hf
  have h2 : ContDiff ℝ 1 (fun p => (f p : EuclideanSpace ℝ (Fin 4))) := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h1
  have h3 : ContDiff ℝ 1
      (fun p : ℝ × ℝ × ℝ => p.1 • (f p.2 : EuclideanSpace ℝ (Fin 4))) :=
    contDiff_fst.smul (h2.comp contDiff_snd)
  obtain ⟨w, hw⟩ := (h3.dense_compl_range_of_finrank_lt_finrank
    (by norm_num [Module.finrank_prod])).nonempty
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw ⟨(0, 0, 0), zero_smul _ _⟩
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  refine ⟨⟨‖w‖⁻¹ • w, ?_⟩, fun p hp => hw ⟨(‖w‖, p), ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · change ‖w‖ • (f p : EuclideanSpace ℝ (Fin 4)) = w
    rw [hp]
    exact smul_inv_smul₀ hn w

/-- Isotopic knots of the 3-sphere are carried to each other by a homeomorphism. -/
private theorem exists_homeomorph_of_isotopicB
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    ∃ e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ i, e '' Set.range (K.toFun i) = Set.range (K'.toFun i) := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨v, hv⟩ := exists_forall_ne ((hF 0).of_le (mod_cast le_top))
  have hv' : ∀ s i t, (F s).toFun i t ≠ v := fun s i t => by
    rw [Subsingleton.elim i 0]
    exact hv (s, t)
  obtain ⟨σ, hσs, hσt, hσ, hσ'⟩ : ∃ σ : OpenPartialHomeomorph
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (EuclideanSpace ℝ (Fin 3)),
      σ.source = {v}ᶜ ∧ σ.target = Set.univ ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ((⊤ : ℕ∞) : WithTop ℕ∞) σ σ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ((⊤ : ℕ∞) : WithTop ℕ∞) σ.symm σ.target := by
    refine ⟨chartAt (EuclideanSpace ℝ (Fin 3)) (-v), ?_, ?_, contMDiffOn_chart,
      contMDiffOn_chart_symm⟩
    · haveI := fact_finrank
      change (stereographic' 3 (-(-v))).source = _
      rw [stereographic'_source, neg_neg]
    · haveI := fact_finrank
      change (stereographic' 3 (-(-v))).target = _
      exact stereographic'_target _
  have hinv : ∀ s i t, σ.symm (σ ((F s).toFun i t)) = (F s).toFun i t := fun s i t =>
    σ.left_inv (by rw [hσs]; exact hv' s i t)
  have lift : ∀ s, ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ i t, M.toFun i t = σ ((F s).toFun i t) := fun s => by
    have hpair : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => (s, t)) := contMDiff_const.prodMk contMDiff_id
    have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ((⊤ : ℕ∞) : WithTop ℕ∞) ((F s).toFun i) :=
      fun i => by
        have h := (hF i).comp hpair
        exact h
    have hs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t => σ ((F s).toFun i t)) := fun i =>
      hσ.comp_contMDiff (hs i) fun t => by rw [hσs]; exact hv' s i t
    have hinj : ∀ i j a b, σ ((F s).toFun i a) = σ ((F s).toFun j b) →
        (F s).toFun i a = (F s).toFun j b := fun i j a b h => by
      rw [← hinv s i a, h, hinv]
    have hm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => σ ((F s).toFun i t)) t ≠ 0 :=
      fun i t h0 => by
        have h1 : ContMDiffOn (𝓡 3) (𝓡 3) 1 σ.symm σ.target := hσ'.of_le (mod_cast le_top)
        have h2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun t => σ ((F s).toFun i t)) :=
          (hs' i).of_le (mod_cast le_top)
        have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) σ.symm (σ ((F s).toFun i t)) :=
          (h1.contMDiffAt (by rw [hσt]; exact Filter.univ_mem)).mdifferentiableAt (by simp)
        have h4 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => σ ((F s).toFun i t)) t :=
          h2.contMDiffAt.mdifferentiableAt (by simp)
        have hc : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (σ.symm ∘ fun t => σ ((F s).toFun i t)) t = 0 := by
          rw [mfderiv_comp t h3 h4, h0]
          exact ContinuousLinearMap.comp_zero _
        have key : ∀ g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, g = (F s).toFun i →
            mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t = 0 →
            mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((F s).toFun i) t = 0 := by
          rintro _ rfl h
          exact h
        exact (F s).mfderiv_ne_zero' i t (key _ (funext (hinv s i)) hc)
    refine ⟨?M, ?h⟩
    case M =>
      apply Knot.Link.mk (fun i t => σ ((F s).toFun i t))
      all_goals first
        | exact hs'
        | exact fun i t => congrArg σ ((F s).periodic i t)
        | exact fun i j a b h => (F s).injective' i j a b (hinj i j a b h)
        | exact hm
    case h => exact fun _ _ => rfl
  choose G hG using lift
  have hiso : (G 0).IsotopicB (G 1) := by
    refine ⟨G, fun i => ?_, rfl, rfl⟩
    simp only [hG]
    exact hσ.comp_contMDiff (hF i) fun p => by rw [hσs]; exact hv' p.1 i p.2
  obtain ⟨φ, hφ⟩ := hiso.exists_homeomorph
  have hemb : Topology.IsEmbedding σ.symm := (σ.symm.to_isOpenEmbedding hσt).isEmbedding
  have hrange : Set.range σ.symm = {v}ᶜ := by
    rw [← Set.image_univ, ← hσt, ← hσs]
    exact σ.symm.image_source_eq_target
  let θ := OnePoint.equivOfIsEmbeddingOfRangeEq v σ.symm hemb hrange
  have hθ : ∀ z : EuclideanSpace ℝ (Fin 3), θ (z : OnePoint _) = σ.symm z := fun z =>
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe v σ.symm hemb hrange z
  refine ⟨θ.symm.trans (φ.onePointCongr.trans θ), fun i => ?_⟩
  rw [← Set.range_comp]
  congr 1
  funext t
  change θ (φ.onePointCongr (θ.symm ((F 0).toFun i t))) = (F 1).toFun i t
  rw [← hinv 0 i t, ← hθ, θ.symm_apply_apply, ← hG]
  refine (hθ (φ ((G 0).toFun i t))).trans ?_
  rw [hφ, hG, hinv]

/-- Isotopic knots have the same invariants. -/
private theorem isTuraevViroInvariant_iff_of_isotopicB
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K')
    {r : ℕ} {q : ℂˣ} {x : ℂ} :
    K.IsTuraevViroInvariant r q x ↔ K'.IsTuraevViroInvariant r q x := by
  obtain ⟨e, he⟩ := exists_homeomorph_of_isotopicB h
  have hr : ∀ y z, (∃ i, y ∈ Set.range (K.toFun i) ∧ z ∈ Set.range (K.toFun i)) ↔
      ∃ i, e y ∈ Set.range (K'.toFun i) ∧ e z ∈ Set.range (K'.toFun i) := fun y z => by
    simp only [← he, e.injective.mem_set_image]
  let E : Knot.Link.IsTuraevViroInvariant.CrushedSphere K ≃ₜ
      Knot.Link.IsTuraevViroInvariant.CrushedSphere K' :=
    { Quot.congr e.toEquiv hr with
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous) }
  exact ⟨fun h => IsInvariant.of_homeomorph E h, fun h => IsInvariant.of_homeomorph E.symm h⟩

/-! ### The root of unity -/

/-- The number `exp(2πi/r)` in coordinates. -/
theorem coe_root (r : ℕ) : (root r : ℂ) = Complex.exp (2 * Real.pi * Complex.I / r) :=
  rfl

/-- The `r`-th power of `exp(2πi/r)` is `1`. -/
theorem root_pow_self (r : ℕ) : root r ^ r = 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, coe_root, ← Complex.exp_nat_mul, Units.val_one,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hr.ne'), Complex.exp_two_pi_mul_I]

/-- The number `exp(2πi/r)` is a primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_root {r : ℕ} (hr : r ≠ 0) : IsPrimitiveRoot (root r) r :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp r hr)

/-- The square of `exp(2πi/r)` is a primitive `r`-th root of unity exactly when `r` is odd, so
that the Turaev–Viro invariants are taken at this root of unity at the odd levels only. -/
theorem isPrimitiveRoot_root_sq_iff {r : ℕ} (hr : r ≠ 0) :
    IsPrimitiveRoot (root r ^ 2) r ↔ Odd r := by
  rw [(isPrimitiveRoot_root hr).pow_iff_coprime (Nat.pos_of_ne_zero hr),
    Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]

/-- Value: `exp(2πi/4) = i`. -/
theorem coe_root_four : (root 4 : ℂ) = Complex.I := by
  rw [coe_root]
  have : (2 * Real.pi * Complex.I / (4 : ℕ) : ℂ) = Real.pi / 2 * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_mul_I]
  simp

/-- A link has a Turaev–Viro invariant at `exp(2πi/r)` only at the odd levels `r ≥ 3`. -/
theorem odd_and_three_le_of_isTuraevViroInvariant {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {r : ℕ} {x : ℂ}
    (h : L.IsTuraevViroInvariant r (root r) x) : Odd r ∧ 3 ≤ r := by
  obtain ⟨-, h3, hq, -⟩ := h
  exact ⟨(isPrimitiveRoot_root_sq_iff (by omega)).1 hq, h3⟩

/-! ### The odd levels -/

/-- A property holds at all large odd levels when it holds for all odd numbers from some number
on. -/
theorem eventually_oddLevels_iff {p : ℕ → Prop} :
    (∀ᶠ r in oddLevels, p r) ↔ ∃ N, ∀ r, N ≤ r → Odd r → p r :=
  OddLevels.eventually_iff

/-- There are arbitrarily large odd levels. -/
theorem neBot_oddLevels : oddLevels.NeBot :=
  OddLevels.neBot

/-- A limit over the odd levels is the limit of the sequence of the values at `2 k + 1`. -/
theorem tendsto_oddLevels_iff {f : ℕ → ℝ} {V : ℝ} :
    Tendsto f oddLevels (𝓝 V) ↔ Tendsto (fun k : ℕ => f (2 * k + 1)) atTop (𝓝 V) := by
  refine ⟨fun h => h.comp OddLevels.tendsto_two_mul_add_one, fun h => ?_⟩
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h ε hε)
  refine eventually_oddLevels_iff.2 ⟨2 * K + 1, fun r hr hodd => ?_⟩
  obtain ⟨k, rfl⟩ := hodd
  exact hK k (by omega)

/-! ### Growth rates -/

variable {v w : ℕ → ℂ} {V W : ℝ}

/-- A sequence has at most one growth rate. -/
theorem HasGrowthRate.unique (hV : HasGrowthRate v V) (hW : HasGrowthRate v W) : V = W :=
  haveI := neBot_oddLevels
  tendsto_nhds_unique hV.2 hW.2

/-- The growth rate in terms of the sequence of the odd levels `2 k + 1`: the numbers
`(2π/(2k+1)) log |v (2k+1)|` tend to the growth rate. -/
theorem HasGrowthRate.tendsto_two_mul_add_one (hV : HasGrowthRate v V) :
    Tendsto (fun k : ℕ => 2 * Real.pi / (2 * k + 1 : ℕ) * Real.log ‖v (2 * k + 1)‖) atTop
      (𝓝 V) :=
  tendsto_oddLevels_iff.1 hV.2

/-- **Value.**  The numbers `exp(r a / 2π)` have the growth rate `a`. -/
theorem hasGrowthRate_exp (a : ℝ) :
    HasGrowthRate (fun r : ℕ => Complex.exp ((r * a / (2 * Real.pi) : ℝ))) a := by
  refine ⟨Eventually.of_forall fun r => Complex.exp_ne_zero _, ?_⟩
  have h : ∀ᶠ r : ℕ in oddLevels,
      a = 2 * Real.pi / r * Real.log ‖Complex.exp ((r * a / (2 * Real.pi) : ℝ))‖ := by
    refine eventually_oddLevels_iff.2 ⟨1, fun r hr _ => ?_⟩
    have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Complex.norm_exp_ofReal, Real.log_exp]
    field_simp
  exact tendsto_const_nhds.congr' h

/-- **Value.**  A constant sequence, not zero, has the growth rate `0`: the invariants have to
grow exponentially for the limit to be positive. -/
theorem hasGrowthRate_const {c : ℂ} (hc : c ≠ 0) : HasGrowthRate (fun _ => c) 0 := by
  refine ⟨Eventually.of_forall fun _ => hc, Tendsto.mono_left ?_ inf_le_left⟩
  have h := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).mul_const (Real.log ‖c‖)
  rwa [zero_mul] at h

/-- A sequence of zeros has no growth rate. -/
theorem not_hasGrowthRate_zero (V : ℝ) : ¬ HasGrowthRate (fun _ => 0) V := fun h =>
  neBot_oddLevels.ne (eventually_false_iff_eq_bot.1 (h.1.mono fun _ hr => hr rfl))

/-- A sequence with a growth rate does not vanish at the large odd levels. -/
theorem HasGrowthRate.exists_forall_ne_zero (hV : HasGrowthRate v V) :
    ∃ N, ∀ r, N ≤ r → Odd r → v r ≠ 0 :=
  eventually_oddLevels_iff.1 hV.1

/-- The growth rate depends only on the terms at the large odd levels. -/
theorem hasGrowthRate_congr (h : ∀ᶠ r in oddLevels, v r = w r) :
    HasGrowthRate v V ↔ HasGrowthRate w V := by
  have h' : ∀ᶠ r in oddLevels, w r = v r := h.mono fun _ hr => hr.symm
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h1.and h).mono fun r hr => hr.2 ▸ hr.1,
      h2.congr' (h.mono fun r hr => by simp only [hr])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(h1.and h').mono fun r hr => hr.2 ▸ hr.1,
      h2.congr' (h'.mono fun r hr => by simp only [hr])⟩

/-- The even levels do not count: the terms there may even be zero. -/
theorem hasGrowthRate_ite_even (hV : HasGrowthRate v V) :
    HasGrowthRate (fun r => if Even r then 0 else v r) V :=
  (hasGrowthRate_congr (eventually_oddLevels_iff.2 ⟨0, fun r _ hr => by
    simp [Nat.not_even_iff_odd.2 hr]⟩)).2 hV

/-- The growth rate depends only on the absolute values. -/
theorem hasGrowthRate_of_norm_eq (h : ∀ r, ‖v r‖ = ‖w r‖) :
    HasGrowthRate v V ↔ HasGrowthRate w V := by
  have hne : ∀ r, v r ≠ 0 ↔ w r ≠ 0 := fun r => by
    rw [← norm_ne_zero_iff, h r, norm_ne_zero_iff]
  simp only [HasGrowthRate, hne, h]

/-- Growth rates add under products, as the simplicial volume adds under split unions of links
while the Turaev–Viro invariants multiply up to a bounded factor. -/
theorem HasGrowthRate.mul (hV : HasGrowthRate v V) (hW : HasGrowthRate w W) :
    HasGrowthRate (fun r => v r * w r) (V + W) := by
  refine ⟨(hV.1.and hW.1).mono fun r hr => mul_ne_zero hr.1 hr.2, ?_⟩
  refine (hV.2.add hW.2).congr' ((hV.1.and hW.1).mono fun r hr => ?_)
  simp only
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hr.1) (norm_ne_zero_iff.2 hr.2), mul_add]

/-! ### The conjecture for given links -/

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The unknot, of simplicial volume `0`, would fail the conjecture if its invariants at the
large odd levels were `exp(r / 2π)`: they would grow too fast. -/
theorem not_volumeConjecture_unknot_of_growth
    (hv : ∀ᶠ r in oddLevels, Knot.unknot.toSphere.IsTuraevViroInvariant r (root r)
      (Complex.exp ((r * (1 : ℝ) / (2 * Real.pi) : ℝ)))) :
    ¬ VolumeConjecture Knot.unknot.toSphere := fun hC => by
  obtain ⟨v, hv', hgrowth⟩ := hC
  rw [simplicialVolume_unknot, mul_zero] at hgrowth
  have h1 : HasGrowthRate v 1 := (hasGrowthRate_congr
    ((hv'.and hv).mono fun r hr => IsTuraevViroInvariant.unique hr.2 hr.1)).1 (hasGrowthRate_exp 1)
  exact zero_ne_one (HasGrowthRate.unique hgrowth h1)

/-- **The choice of the sequence is harmless.**  If a link satisfies the conjecture, then every
sequence whose terms at the large odd levels are its Turaev–Viro invariants has the growth rate
`v₃ ‖L‖`. -/
theorem VolumeConjecture.hasGrowthRate (h : VolumeConjecture L)
    (hv : ∀ᶠ r in oddLevels, L.IsTuraevViroInvariant r (root r) (v r)) :
    HasGrowthRate v (Hyperbolic.v3 * L.simplicialVolume) := by
  obtain ⟨w, hw, hgrowth⟩ := h
  exact (hasGrowthRate_congr
    ((hv.and hw).mono fun r hr => IsTuraevViroInvariant.unique hr.1 hr.2)).2 hgrowth

/-- A link that satisfies the conjecture has Turaev–Viro invariants, not zero, at all large odd
levels. -/
theorem VolumeConjecture.exists_isTuraevViroInvariant (h : VolumeConjecture L) :
    ∃ N, ∀ r, N ≤ r → Odd r → ∃ x, x ≠ 0 ∧ L.IsTuraevViroInvariant r (root r) x := by
  obtain ⟨w, hw, hgrowth⟩ := h
  obtain ⟨N, hN⟩ := eventually_oddLevels_iff.1 (hw.and hgrowth.1)
  exact ⟨N, fun r hr hodd => ⟨w r, (hN r hr hodd).2, (hN r hr hodd).1⟩⟩

/-- For a link of simplicial volume `0` the conjecture asks for the growth rate `0`. -/
theorem volumeConjecture_iff_of_simplicialVolume_eq_zero
    (h0 : L.simplicialVolume = 0) :
    VolumeConjecture L ↔ ∃ v : ℕ → ℂ,
      (∀ᶠ r in oddLevels, L.IsTuraevViroInvariant r (root r) (v r)) ∧ HasGrowthRate v 0 := by
  rw [VolumeConjecture, h0, mul_zero]

/-- **The unknot.**  The conjecture for the unknot: its Turaev–Viro invariants have the growth
rate `0`. -/
theorem volumeConjecture_unknot_iff :
    VolumeConjecture Knot.unknot.toSphere ↔ ∃ v : ℕ → ℂ,
      (∀ᶠ r in oddLevels, Knot.unknot.toSphere.IsTuraevViroInvariant r (root r) (v r)) ∧
        HasGrowthRate v 0 :=
  volumeConjecture_iff_of_simplicialVolume_eq_zero simplicialVolume_unknot

/-- **Torus knots.**  The conjecture for a torus knot: its Turaev–Viro invariants have the
growth rate `0`. -/
theorem volumeConjecture_torusKnot_iff (p q : ℤ) (h : Int.gcd p q = 1) :
    VolumeConjecture (Knot.torusKnot p q h) ↔ ∃ v : ℕ → ℂ,
      (∀ᶠ r in oddLevels, (Knot.torusKnot p q h).IsTuraevViroInvariant r (root r) (v r)) ∧
        HasGrowthRate v 0 :=
  volumeConjecture_iff_of_simplicialVolume_eq_zero (simplicialVolume_torusKnot p q h)

/-- **A split link.**  The conjecture for the unlink of two components: its Turaev–Viro
invariants have the growth rate `0`. -/
theorem volumeConjecture_unlink_two_iff :
    VolumeConjecture (Knot.unlink 2).toSphere ↔ ∃ v : ℕ → ℂ,
      (∀ᶠ r in oddLevels, (Knot.unlink 2).toSphere.IsTuraevViroInvariant r (root r) (v r)) ∧
        HasGrowthRate v 0 :=
  volumeConjecture_iff_of_simplicialVolume_eq_zero simplicialVolume_unlink_two

/-- **The Borromean rings.**  Their complement is hyperbolic of volume `16 Λ(π/4)`: the
conjecture for the Borromean rings says that their Turaev–Viro invariants have the growth rate
`16 Λ(π/4)`, the hyperbolic volume of the complement. -/
theorem volumeConjecture_borromeanRings_iff :
    VolumeConjecture Knot.borromeanRings ↔ ∃ v : ℕ → ℂ,
      (∀ᶠ r in oddLevels, Knot.borromeanRings.IsTuraevViroInvariant r (root r) (v r)) ∧
        HasGrowthRate v (16 * Hyperbolic.lobachevsky (Real.pi / 4)) := by
  rw [VolumeConjecture, simplicialVolume_borromeanRings,
    mul_div_cancel₀ _ (zero_lt_one.trans Hyperbolic.one_lt_v3).ne']

/-- **The figure-eight knot.**  If the hyperbolic volume of its complement is `6 Λ(π/3)`, the
theorem that gives its simplicial volume `2`, then the conjecture for the figure-eight knot says
that its Turaev–Viro invariants have the growth rate `2 v₃`, the hyperbolic volume of the
complement. -/
theorem volumeConjecture_figureEight_iff
    (hvol : Hyperbolic.volume ↥Knot.figureEight.toSphere.complement =
      ENNReal.ofReal (6 * Hyperbolic.lobachevsky (Real.pi / 3))) :
    VolumeConjecture Knot.figureEight.toSphere ↔ ∃ v : ℕ → ℂ,
      (∀ᶠ r in oddLevels, Knot.figureEight.toSphere.IsTuraevViroInvariant r (root r) (v r)) ∧
        HasGrowthRate v (2 * Hyperbolic.v3) := by
  rw [VolumeConjecture, simplicialVolume_figureEight hvol, mul_comm]

/-- **The link without components.**  Its complement is the 3-sphere: the conjecture says that
the Turaev–Viro invariants of the 3-sphere have the growth rate `0`. -/
theorem volumeConjecture_fin_zero_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    VolumeConjecture L ↔ ∃ v : ℕ → ℂ,
      (∀ᶠ r in oddLevels,
        IsInvariant (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r (root r) (v r)) ∧
        HasGrowthRate v 0 := by
  rw [volumeConjecture_iff_of_simplicialVolume_eq_zero (simplicialVolume_fin_zero L)]
  simp only [isTuraevViroInvariant_iff_of_eq_zero]

/-- Isotopic knots satisfy the conjecture together. -/
theorem volumeConjecture_iff_of_isotopicB
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    VolumeConjecture K ↔ VolumeConjecture K' := by
  simp only [VolumeConjecture, simplicialVolume_eq_of_isotopicB h,
    isTuraevViroInvariant_iff_of_isotopicB h]

/-! ### Consequences of the conjecture -/

/-- Under the conjecture the growth rate of the Turaev–Viro invariants of a link is `v₃ ‖L‖`:
whenever the invariants have a growth rate, it is this number. -/
theorem VolumeConjecture.eq_of_hasGrowthRate (h : VolumeConjecture L)
    (hv : ∀ᶠ r in oddLevels, L.IsTuraevViroInvariant r (root r) (v r))
    (hV : HasGrowthRate v V) : Hyperbolic.v3 * L.simplicialVolume = V :=
  HasGrowthRate.unique (VolumeConjecture.hasGrowthRate h hv) hV

/-- Under the conjecture a link whose Turaev–Viro invariants at the large odd levels are one
number, not zero, has simplicial volume `0`. -/
theorem VolumeConjecture.simplicialVolume_eq_zero_of_const (h : VolumeConjecture L) {c : ℂ}
    (hc : c ≠ 0) (hv : ∀ᶠ r in oddLevels, L.IsTuraevViroInvariant r (root r) c) :
    L.simplicialVolume = 0 := by
  have h0 := VolumeConjecture.eq_of_hasGrowthRate h hv (hasGrowthRate_const hc)
  rcases mul_eq_zero.1 h0 with h' | h'
  · exact absurd h' (zero_lt_one.trans Hyperbolic.one_lt_v3).ne'
  · exact h'

/-- Under the conjecture a link whose Turaev–Viro invariants at the large odd levels are the
numbers `exp(r a / 2π)` has simplicial volume `a / v₃`. -/
theorem VolumeConjecture.simplicialVolume_eq_of_exp (h : VolumeConjecture L) (a : ℝ)
    (hv : ∀ᶠ r in oddLevels,
      L.IsTuraevViroInvariant r (root r) (Complex.exp ((r * a / (2 * Real.pi) : ℝ)))) :
    L.simplicialVolume = a / Hyperbolic.v3 := by
  rw [eq_div_iff (zero_lt_one.trans Hyperbolic.one_lt_v3).ne', mul_comm]
  exact VolumeConjecture.eq_of_hasGrowthRate h hv (hasGrowthRate_exp a)

/-- **Under the conjecture the Turaev–Viro invariants determine the simplicial volume**: two
links satisfying it, of whatever numbers of components, with the same invariants at all large odd levels have
the same simplicial volume. -/
theorem VolumeConjecture.simplicialVolume_eq_of_isTuraevViroInvariant_iff
    (h : VolumeConjecture L) {m : ℕ} {L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h' : VolumeConjecture L')
    (hLL' : ∀ᶠ r in oddLevels, ∀ x,
      L.IsTuraevViroInvariant r (root r) x ↔ L'.IsTuraevViroInvariant r (root r) x) :
    L.simplicialVolume = L'.simplicialVolume := by
  obtain ⟨w, hw, hgrowth⟩ := h
  have hw' : ∀ᶠ r in oddLevels, L'.IsTuraevViroInvariant r (root r) (w r) :=
    (hw.and hLL').mono fun r hr => (hr.2 _).1 hr.1
  exact mul_left_cancel₀ (zero_lt_one.trans Hyperbolic.one_lt_v3).ne'
    (VolumeConjecture.eq_of_hasGrowthRate h' hw' hgrowth).symm

end VolumeConjectureSanity

end TuraevViro
