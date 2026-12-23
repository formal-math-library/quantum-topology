/-
Tests for the once-punctured torus.
-/
import Canon.Surface.PuncturedTorus
import Canon.Surface.Basic
import Canon.Surface.Curve
import Canon.Surface.Peripheral
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Torus.CrossOnce
import Canon.Lemmas.Torus.Puncture
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Tests for the once-punctured torus

* The description of the sources: the unit square without its corners, opposite sides glued.
* Exactly one point of the torus is missing; filling it in (one-point compactification) gives the
  torus back.
* The surface is connected, not compact, of genus one with one puncture; it is homeomorphic
  neither to the closed torus nor to the plane.
* The three curves of Takenov's picture are essential simple closed curves which cross pairwise
  once; the meridian through the puncture is not a closed curve of the surface.
* Removing another point of the torus instead of `(1, 1)` gives a homeomorphic surface.
* Every orientation of the torus restricts to exactly one orientation of the punctured torus.
* A small circle around the puncture is a peripheral loop.
-/

namespace Surface

namespace PuncturedTorusSanity

open Topology Set
open scoped Manifold

/-! ### The missing point -/

/-- Exactly the point `(1, 1)` is missing from the torus. -/
theorem compl_puncturedTorus : ((puncturedTorus : Set (Circle × Circle)))ᶜ = {1} := by
  ext x
  simp [puncturedTorus]

/-- The punctured torus has one puncture: its complement in the torus has one element. -/
theorem ncard_compl_puncturedTorus : ((puncturedTorus : Set (Circle × Circle))ᶜ).ncard = 1 := by
  rw [compl_puncturedTorus]
  exact Set.ncard_singleton _

/-- A point of the torus lies in the punctured torus as soon as one of its coordinates is not
`1`. -/
theorem mem_puncturedTorus_iff (x : Circle × Circle) :
    x ∈ puncturedTorus ↔ x.1 ≠ 1 ∨ x.2 ≠ 1 := by
  obtain ⟨z, w⟩ := x
  show (z, w) ≠ 1 ↔ z ≠ 1 ∨ w ≠ 1
  rw [Ne, Prod.mk_eq_one, not_and_or]

/-- The centre `(-1, -1)` of the square model lies in the punctured torus. -/
theorem neg_one_mem_puncturedTorus : ((-1, -1) : Circle × Circle) ∈ puncturedTorus := by
  show ((-1, -1) : Circle × Circle) ≠ 1
  intro h
  have h' := congrArg (fun x : Circle × Circle => ((x.1 : Circle) : ℂ)) h
  norm_num at h'

/-- The choice of the removed point does not matter: the torus minus any point `p` is
homeomorphic to the punctured torus, by the translation that moves `p` to `(1, 1)`. -/
theorem nonempty_homeomorph_compl_singleton (p : Circle × Circle) :
    Nonempty ({x : Circle × Circle // x ≠ p} ≃ₜ puncturedTorus) :=
  ⟨Homeomorph.subtype (Homeomorph.mulLeft p⁻¹) fun x => by
    show x ≠ p ↔ p⁻¹ * x ≠ 1
    rw [Ne, Ne, inv_mul_eq_one, eq_comm]⟩

/-! ### The square model -/

/-- The points of the unit square that lie over the punctured torus are all points except the
four corners. -/
theorem squareMap_preimage_puncturedTorus :
    Torus.squareMap ⁻¹' (puncturedTorus : Set (Circle × Circle)) =
      {p | ¬ (((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1))} := by
  ext p
  show Torus.squareMap p ≠ 1 ↔ _
  rw [Ne, Torus.squareMap_eq_one_iff]
  rfl

/-- The punctured torus is a quotient of the unit square without its corners. -/
theorem isQuotientMap_squareMap :
    IsQuotientMap ((puncturedTorus : Set (Circle × Circle)).restrictPreimage Torus.squareMap) :=
  Torus.isQuotientMap_squareMap.restrictPreimage_isOpen puncturedTorus.isOpen

/-- The quotient map from the square without corners glues exactly the points of opposite sides:
two points have the same image when, in each coordinate, they agree or are the end points `0`
and `1`. -/
theorem squareMap_eq_iff (p q : Torus.squareMap ⁻¹' (puncturedTorus : Set (Circle × Circle))) :
    (puncturedTorus : Set (Circle × Circle)).restrictPreimage Torus.squareMap p =
        (puncturedTorus : Set (Circle × Circle)).restrictPreimage Torus.squareMap q ↔
      ((p.1.1 : ℝ) = q.1.1 ∨ ((p.1.1 : ℝ) = 0 ∧ (q.1.1 : ℝ) = 1) ∨
          ((p.1.1 : ℝ) = 1 ∧ (q.1.1 : ℝ) = 0)) ∧
        ((p.1.2 : ℝ) = q.1.2 ∨ ((p.1.2 : ℝ) = 0 ∧ (q.1.2 : ℝ) = 1) ∨
          ((p.1.2 : ℝ) = 1 ∧ (q.1.2 : ℝ) = 0)) := by
  rw [← Torus.squareMap_eq_iff, Subtype.ext_iff]
  rfl

/-! ### Filling the puncture -/

/-- The inclusion of the punctured torus in the torus misses exactly the point `(1, 1)`. -/
theorem range_val_puncturedTorus :
    range (Subtype.val : puncturedTorus → Circle × Circle) = {1}ᶜ := by
  rw [Subtype.range_coe_subtype, ← compl_puncturedTorus, compl_compl]
  rfl

/-- The inclusion of the punctured torus in the torus is an open embedding. -/
theorem isOpenEmbedding_val_puncturedTorus :
    IsOpenEmbedding (Subtype.val : puncturedTorus → Circle × Circle) :=
  puncturedTorus.isOpen.isOpenEmbedding_subtypeVal

/-- Filling the puncture gives the closed torus: the one-point compactification of the punctured
torus is the torus, by a homeomorphism that extends the inclusion and sends the added point to
`(1, 1)`. -/
theorem exists_onePoint_homeomorph :
    ∃ e : OnePoint puncturedTorus ≃ₜ Circle × Circle,
      (∀ x : puncturedTorus, e (x : OnePoint puncturedTorus) = x) ∧ e OnePoint.infty = 1 :=
  ⟨OnePoint.equivOfIsEmbeddingOfRangeEq 1 Subtype.val
      isOpenEmbedding_val_puncturedTorus.isEmbedding range_val_puncturedTorus,
    fun x => OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ x,
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _⟩

/-- The inclusion of the punctured torus in the torus is smooth for the charts of an open
subset. -/
theorem contMDiff_val_puncturedTorus :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ⊤
      (Subtype.val : puncturedTorus → Circle × Circle) :=
  contMDiff_subtype_val

/-! ### Orientations -/

/-- Every orientation of the torus restricts to exactly one orientation of the punctured torus:
there is one and only one orientation of the punctured torus for which the inclusion preserves
orientation. -/
theorem existsUnique_orientation_preserves
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃! o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) puncturedTorus,
      o'.Preserves o (Subtype.val : puncturedTorus → Circle × Circle) :=
  ⟨o.restrictOpens puncturedTorus, o.restrictOpens_preserves puncturedTorus,
    fun _ h => Manifold.Orientation.eq_restrictOpens_of_preserves h⟩

/-! ### Topological type -/

/-- The punctured torus is connected. -/
theorem connectedSpace_puncturedTorus : ConnectedSpace puncturedTorus :=
  isConnected_iff_connectedSpace.1 Torus.isConnected_ne_one

/-- The punctured torus is not compact. -/
theorem not_compactSpace_puncturedTorus : ¬ CompactSpace puncturedTorus := fun h =>
  Torus.not_isCompact_ne_one (isCompact_iff_compactSpace.2 h)

/-- The punctured torus is a surface of genus one with no boundary circle and one puncture. -/
theorem isOfType_puncturedTorus : IsOfType puncturedTorus 1 0 1 := by
  refine ⟨fun j => j.elim0, {torusHomeomorphStandard 1}, fun j => j.elim0, fun i => i.elim0,
    fun j => j.elim0, Finset.card_singleton _, ⟨?_⟩⟩
  refine Homeomorph.subtype torusHomeomorphStandard fun x => ?_
  simp only [iUnion_of_empty, empty_union, Finset.coe_singleton, mem_compl_iff,
    mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- The punctured torus is not a closed surface of genus one. -/
theorem not_isOfType_puncturedTorus_closed : ¬ IsOfType puncturedTorus 1 0 0 := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  exact not_compactSpace_puncturedTorus
    (e.trans torusHomeomorphStandard.symm).symm.compactSpace

/-! ### Curves -/

/-- The subset of the punctured torus where the first coordinate is `-1`, the image of the
vertical middle segment of the square, is a simple closed curve. -/
theorem isSimpleClosedCurve_fst_eq_neg_one :
    IsSimpleClosedCurve {x : puncturedTorus | x.1.1 = -1} := by
  have hmem : ∀ w : Circle, ((-1, w) : Circle × Circle) ∈ puncturedTorus := fun w =>
    (mem_puncturedTorus_iff _).2 (Or.inl fun h => by
      have h' := congrArg (fun z : Circle => (z : ℂ)) h
      norm_num at h')
  refine ⟨fun w => ⟨(-1, w), hmem w⟩, ?_, ?_⟩
  · exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val (isEmbedding_prodMkRight (-1))
  · ext x
    simp only [mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1.2, Subtype.ext (Prod.ext hx.symm rfl)⟩

/-- The subset of the punctured torus where the second coordinate is `-1`, the image of the
horizontal middle segment of the square, is a simple closed curve. -/
theorem isSimpleClosedCurve_snd_eq_neg_one :
    IsSimpleClosedCurve {x : puncturedTorus | x.1.2 = -1} := by
  have hmem : ∀ z : Circle, ((z, -1) : Circle × Circle) ∈ puncturedTorus := fun z =>
    (mem_puncturedTorus_iff _).2 (Or.inr fun h => by
      have h' := congrArg (fun z : Circle => (z : ℂ)) h
      norm_num at h')
  refine ⟨fun z => ⟨(z, -1), hmem z⟩, ?_, ?_⟩
  · exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val (isEmbedding_prodMkLeft (-1))
  · ext x
    simp only [mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1.1, Subtype.ext (Prod.ext rfl hx.symm)⟩

/-- The subset of the punctured torus where the coordinates are opposite, the image of the two
segments of slope one through the middles of the sides of the square, is a simple closed
curve. -/
theorem isSimpleClosedCurve_fst_eq_neg_snd :
    IsSimpleClosedCurve {x : puncturedTorus | x.1.1 = -x.1.2} := by
  have hmem : ∀ w : Circle, ((-w, w) : Circle × Circle) ∈ puncturedTorus := fun w =>
    (mem_puncturedTorus_iff _).2 (by
      by_cases hw : w = 1
      · left
        rw [hw]
        intro h
        have h' := congrArg (fun z : Circle => (z : ℂ)) h
        norm_num at h'
      · exact Or.inr hw)
  refine ⟨fun w => ⟨(-w, w), hmem w⟩, ?_, ?_⟩
  · refine IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_
    exact IsEmbedding.of_comp (by fun_prop) continuous_snd IsEmbedding.id
  · ext x
    simp only [mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1.2, Subtype.ext (Prod.ext hx.symm rfl)⟩

/-- The first two of these curves meet in exactly one point, `(-1, -1)`. -/
theorem inter_fst_snd :
    Subtype.val '' ({x : puncturedTorus | x.1.1 = -1} ∩ {x : puncturedTorus | x.1.2 = -1}) =
      {((-1, -1) : Circle × Circle)} := by
  ext ⟨z, w⟩
  simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, hx⟩
    rw [hx] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨(-1, -1), neg_one_mem_puncturedTorus⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Common points of two subsets of the torus lie in the punctured torus as soon as one of their
coordinates is `-1`. -/
theorem inter_subset_range_val {a b : Set (Circle × Circle)}
    (h : ∀ x ∈ a ∩ b, x.1 = -1 ∨ x.2 = -1) :
    a ∩ b ⊆ range (Subtype.val : puncturedTorus → Circle × Circle) := by
  intro x hx
  have hne : (-1 : Circle) ≠ 1 := fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h'
  refine ⟨⟨x, (mem_puncturedTorus_iff x).2 ?_⟩, rfl⟩
  rcases h x hx with h1 | h2
  · exact Or.inl (h1 ▸ hne)
  · exact Or.inr (h2 ▸ hne)

/-- The first two curves cross once in the punctured torus. -/
theorem crossOnce_snd_eq_neg_one_fst_eq_neg_one :
    CrossOnce {x : puncturedTorus | x.1.2 = -1} {x : puncturedTorus | x.1.1 = -1} :=
  (crossOnce_preimage_iff isOpenEmbedding_val_puncturedTorus
    (inter_subset_range_val fun _ hx => Or.inl hx.2)).2 (Torus.crossOnce_snd_eq_fst_eq (-1) (-1))

/-- The third curve crosses the first one once in the punctured torus. -/
theorem crossOnce_fst_eq_neg_snd_fst_eq_neg_one :
    CrossOnce {x : puncturedTorus | x.1.1 = -x.1.2} {x : puncturedTorus | x.1.1 = -1} := by
  have h := (crossOnce_preimage_iff isOpenEmbedding_val_puncturedTorus
    (inter_subset_range_val fun _ hx => Or.inl hx.2)).2
      (Torus.crossOnce_fst_eq_mul_snd_fst_eq (-1) (-1))
  simp only [neg_one_mul] at h
  exact h

/-- The third curve crosses the second one once in the punctured torus. -/
theorem crossOnce_fst_eq_neg_snd_snd_eq_neg_one :
    CrossOnce {x : puncturedTorus | x.1.1 = -x.1.2} {x : puncturedTorus | x.1.2 = -1} := by
  have h := (crossOnce_preimage_iff isOpenEmbedding_val_puncturedTorus
    (inter_subset_range_val fun _ hx => Or.inr hx.2)).2
      (Torus.crossOnce_fst_eq_mul_snd_snd_eq (-1) (-1))
  simp only [neg_one_mul] at h
  exact h

/-- The curve with first coordinate `-1` is essential: it is not contractible in the punctured
torus. -/
theorem not_isContractibleCurve_fst_eq_neg_one :
    ¬ IsContractibleCurve {x : puncturedTorus | x.1.1 = -1} := by
  rintro ⟨γ, hγ, hrange, hnull⟩
  refine Torus.not_nullhomotopic_of_comp_injective γ
    ⟨fun x : puncturedTorus => x.1.2, by fun_prop⟩ ?_ hnull
  intro a b hab
  have ha : γ a ∈ {x : puncturedTorus | x.1.1 = -1} := hrange ▸ mem_range_self a
  have hb : γ b ∈ {x : puncturedTorus | x.1.1 = -1} := hrange ▸ mem_range_self b
  exact hγ.injective (Subtype.ext (Prod.ext (ha.trans hb.symm) hab))

/-- The punctured torus is not homeomorphic to the closed torus. -/
theorem not_nonempty_homeomorph_torus : ¬ Nonempty (puncturedTorus ≃ₜ Circle × Circle) := by
  rintro ⟨e⟩
  exact not_compactSpace_puncturedTorus e.symm.compactSpace

/-- The punctured torus is not homeomorphic to the plane, in which every closed curve is
contractible. -/
theorem not_nonempty_homeomorph_plane : ¬ Nonempty (puncturedTorus ≃ₜ ℂ) := by
  rintro ⟨e⟩
  obtain ⟨γ, hγ, hrange⟩ := isSimpleClosedCurve_fst_eq_neg_one
  refine not_isContractibleCurve_fst_eq_neg_one ⟨⟨γ, hγ.continuous⟩, hγ, hrange, ?_⟩
  have h1 : ((ContinuousMap.id ℂ).comp
      ((e : C(puncturedTorus, ℂ)).comp ⟨γ, hγ.continuous⟩)).Nullhomotopic :=
    (id_nullhomotopic ℂ).comp_left _
  have h2 := h1.comp_right (e.symm : C(ℂ, puncturedTorus))
  have heq : (e.symm : C(ℂ, puncturedTorus)).comp ((ContinuousMap.id ℂ).comp
      ((e : C(puncturedTorus, ℂ)).comp ⟨γ, hγ.continuous⟩)) = ⟨γ, hγ.continuous⟩ := by
    apply ContinuousMap.ext
    intro x
    exact e.symm_apply_apply (γ x)
  rw [heq] at h2
  exact h2

/-- The meridian of the torus through the puncture does not give a simple closed curve of the
punctured torus: what is left of it is not compact. -/
theorem not_isSimpleClosedCurve_snd_eq_one :
    ¬ IsSimpleClosedCurve {x : puncturedTorus | x.1.2 = 1} := by
  refine Torus.not_isSimpleClosedCurve_of_image_val _ 1 ?_
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, fun h => y.2 (Prod.ext h hy)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, fun h => h2 (Prod.ext_iff.1 h).1⟩, h1, rfl⟩

/-! ### The loop around the puncture -/

/-- The image of the unit circle in the chart `z ↦ (exp (i Re z), exp (i Im z))` around the
puncture is a peripheral loop of the punctured torus. -/
theorem exists_isPeripheralLoop :
    ∃ C : Set puncturedTorus, IsPeripheralLoop C ∧
      Subtype.val '' C = Torus.discMap '' Metric.sphere (0 : ℂ) 1 := by
  refine ⟨Torus.puncturedDiscMap '' {z | ‖(z : ℂ)‖ = 1},
    ⟨Torus.puncturedDiscMap, Torus.isClosedEmbedding_puncturedDiscMap, rfl⟩, ?_⟩
  ext x
  simp only [mem_image, mem_sphere_iff_norm, sub_zero]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 \ {0} := by
      refine ⟨mem_closedBall_zero_iff.2 hz.le, ?_⟩
      rintro rfl
      simp at hz
    exact ⟨Torus.puncturedDiscMap ⟨z, hz'⟩, ⟨⟨z, hz'⟩, hz, rfl⟩, rfl⟩

end PuncturedTorusSanity

end Surface
