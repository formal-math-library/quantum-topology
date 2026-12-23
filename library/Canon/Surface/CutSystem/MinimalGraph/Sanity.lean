/-
Tests for the graph of minimal cut systems of an e-surface.
-/
import Canon.Lemmas.FurtherTheory.CutGraphExamples
import Canon.Surface.CutSystem.MinimalGraph
import Canon.Surface.ESurfaceCutSystem.Sanity

/-!
# Tests for the graph of minimal cut systems

* A move can be undone, an edge is a move between different systems, and mapping classes carry
  moves to moves.
* Between systems of one cut the moves are the pairs of curves that can be isotoped to cross once.
* The pair of pants has one vertex, no cuts, and so no edge, although the circle round both holes
  is a cut system.
* On the one-holed torus, a surface with boundary, the curve and the seam are different vertices
  joined by an edge.
* On the torus meridian and longitude are joined, the slopes `0` and `2` are not; beside a further
  cut, which stays, one is exchanged for the other.
-/

namespace FurtherTheory.CutGraphSanity

open Set Function Topology Surface FurtherTheory.CutGraph Canon.CutGraphExamples
open scoped Manifold ContDiff

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- Property. A move can be undone. -/
theorem isSBarMove_symm {s t : X.CutSystem} (h : IsSBarMove X s t) : IsSBarMove X t s := by
  obtain ⟨C, hC, c, c', hC', hc, hx, rfl, rfl⟩ := h
  have hne : c' ∉ C \ {c} := fun hm =>
    not_crossOnce_of_disjoint (hC.pairwise_disjoint hc hm.1 fun e => hm.2 e.symm) hx
  have he : insert c (insert c' (C \ {c}) \ {c'}) = C := by
    rw [insert_sdiff_self_of_notMem hne, insert_sdiff_singleton, insert_eq_of_mem hc]
  refine ⟨_, hC', c', c, he.symm ▸ hC, mem_insert _ _, hx.symm, rfl, ?_⟩
  exact congrArg (Quotient.mk _) (Subtype.ext he)

/-- Property. An edge is a move between two different vertices. -/
theorem minimalGraph_adj_iff (s t : {s : X.CutSystem // s.IsMinimal}) :
    (minimalGraph X).Adj s t ↔ s ≠ t ∧ IsSBarMove X s.1 t.1 :=
  ⟨fun ⟨hne, h⟩ => ⟨hne, h.elim id isSBarMove_symm⟩, fun ⟨hne, h⟩ => ⟨hne, Or.inl h⟩⟩

/-- Property. Mapping classes carry moves to moves. -/
theorem isSBarMove_smul [FiniteDimensional ℝ E] {P : Set S} (φ : HomeoMod X.orientation P)
    {s t : X.CutSystem} (h : IsSBarMove X s t) : IsSBarMove X (φ • s) (φ • t) := by
  obtain ⟨C, hC, c, c', hC', hc, hx, rfl, rfl⟩ := h
  induction φ using QuotientGroup.induction_on with
  | H f =>
    rw [ESurface.CutSystem.mk_smul_mk, ESurface.CutSystem.mk_smul_mk]
    set g : Set S → Set S := fun d => (f : S ≃ₜ S) '' d
    have hg : Injective g := fun a b e => (f : S ≃ₜ S).injective.image_injective e
    have hb := ESurface.image_boundary_of_mem_homeoGroup f
    have he : g '' insert c' (C \ {c}) = insert (g c') (g '' C \ {g c}) := by
      rw [image_insert_eq, image_sdiff hg, image_singleton]
    exact ⟨_, hC.image _ hb, g c, g c', he ▸ hC'.image _ hb, mem_image_of_mem g hc,
      (crossOnce_image_homeomorph (f : S ≃ₜ S)).2 hx, rfl,
      congrArg (Quotient.mk _) (Subtype.ext he.symm)⟩

/-- A family isotopic to a cut system of one cut is one too. -/
theorem isCutSystem_singleton_of_isotopic {a d : Set S} (ha : X.IsCutSystem {a})
    (h : IsotopicWithCompactSupport d a) : X.IsCutSystem {d} := by
  obtain ⟨k, hk⟩ := h.symm.exists_homeomorph
  have := ha.image k (ESurfaceCutSystemSanity.image_boundary X k)
  rwa [image_singleton, hk] at this

/-- Characterisation. A move leads from one cut to another exactly when the two can be isotoped
to cross once. -/
theorem isSBarMove_singleton_iff {a b : Set S} (ha : X.IsCutSystem {a}) (hb : X.IsCutSystem {b}) :
    IsSBarMove X (ESurface.CutSystem.mk {a} ha) (ESurface.CutSystem.mk {b} hb) ↔
      ∃ a' b', IsotopicWithCompactSupport a' a ∧ IsotopicWithCompactSupport b' b ∧
        CrossOnce a' b' := by
  constructor
  · rintro ⟨C, hC, c, c', hC', hc, hx, hs, ht⟩
    obtain ⟨d, rfl, hd⟩ := exists_eq_singleton_of_mk_eq hs
    obtain rfl : c = d := hc
    obtain ⟨d', he, hd'⟩ := exists_eq_singleton_of_mk_eq ht
    obtain rfl : c' = d' := (he ▸ mem_insert c' _ : c' ∈ ({d'} : Set (Set S)))
    exact ⟨c, c', hd, hd', hx⟩
  · rintro ⟨a', b', ha', hb', hx⟩
    have hA := isCutSystem_singleton_of_isotopic ha ha'
    have hB := isCutSystem_singleton_of_isotopic hb hb'
    have he : insert b' ({a'} \ {a'}) = ({b'} : Set (Set S)) := by simp
    refine ⟨{a'}, hA, a', b', he.symm ▸ hB, rfl, hx,
      Quotient.sound (show IsotopicWithCompactSupport _ _ by simpa using ha'), ?_⟩
    exact Quotient.sound (show IsotopicWithCompactSupport _ _ by simpa [he] using hb')

end General

/-! ### The pair of pants -/

section Pants

open PantsModel

/-- Example with boundary. The pair of pants has one vertex, no cuts, and no edge. -/
theorem pants_unique_vertex :
    (∀ s : {s : ESurfaceCutSystemSanity.markedPants.CutSystem // s.IsMinimal},
        s.1 = ESurface.CutSystem.mk ∅ ESurfaceCutSystemSanity.pants_isCutSystem_empty) ∧
      ∀ s t, ¬ (minimalGraph ESurfaceCutSystemSanity.markedPants).Adj s t := by
  have hall : ∀ s : {s : ESurfaceCutSystemSanity.markedPants.CutSystem // s.IsMinimal},
      s.1 = ESurface.CutSystem.mk ∅ ESurfaceCutSystemSanity.pants_isCutSystem_empty := by
    rintro ⟨s, C, hC, rfl, hmin⟩
    rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · rfl
    · exact absurd ⟨hc, ESurfaceCutSystemSanity.isCutSystem_of_subset
        ESurfaceCutSystemSanity.pants_isCutSystem_empty (empty_subset _)
        (hC.finite.subset sdiff_subset) (fun d hd => hC.isSimpleClosedCurve d hd.1)
        (fun d hd => hC.disjoint_boundary d hd.1)
        (hC.pairwise_disjoint.mono sdiff_subset)⟩ (hmin c)
  exact ⟨hall, fun s t h => h.ne (Subtype.ext ((hall s).trans (hall t).symm))⟩

end Pants

/-! ### The one-holed torus -/

section OneHole

open BordismPresentation.OneHoledTorus

/-- The vertex of the curve. -/
def curveVertex : {s : eSurface.CutSystem // s.IsMinimal} :=
  ⟨_, isMinimal_singleton isCutSystem_curve oneHoled_not_isCutSystem_empty⟩

/-- The vertex of the seam. -/
def seamVertex : {s : eSurface.CutSystem // s.IsMinimal} :=
  ⟨_, isMinimal_singleton isCutSystem_seam oneHoled_not_isCutSystem_empty⟩

/-- Example with boundary. The surface has a boundary, and there the curve and the seam, which
cross once, are two vertices joined by an edge. -/
theorem oneHoled_adj :
    ((𝓡∂ 2).boundary Body).Nonempty ∧ curveVertex ≠ seamVertex ∧
      (minimalGraph eSurface).Adj curveVertex seamVertex := by
  have hne : curveVertex ≠ seamVertex := fun h => by
    obtain ⟨d, hd, hiso⟩ := exists_eq_singleton_of_mk_eq (congrArg Subtype.val h)
    obtain rfl : curve = d := singleton_eq_singleton_iff.1 hd
    exact not_isotopic_curve_seam hiso
  exact ⟨⟨_, eSurface.markedPoints_subset rfl⟩, hne, (minimalGraph_adj_iff _ _).2 ⟨hne,
    (isSBarMove_singleton_iff _ _).2 ⟨_, _, .refl _, .refl _, crossOnce_curve_seam⟩⟩⟩

end OneHole

/-! ### The torus -/

section Torus

/-- Value, the Farey graph. Two slopes are joined exactly when their determinant is one or minus
one. -/
theorem torus_adj_iff {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s) :
    (minimalGraph torus).Adj (slopeVertex hpq) (slopeVertex hrs) ↔
      (p * s - q * r).natAbs = 1 := by
  rw [minimalGraph_adj_iff]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨a, b, ha, hb, hx⟩ := (isSBarMove_singleton_iff _ _).1 h
    obtain ⟨k, hk⟩ := ha.symm.exists_homeomorph
    obtain ⟨l, hl⟩ := hb.symm.exists_homeomorph
    have h1 := (torus_crossOnce (hk ▸ (isSimpleClosedCurve_slope hpq).image k.isEmbedding)
      (hl ▸ (isSimpleClosedCurve_slope hrs).image l.isEmbedding) hx).2
    rw [geometricIntersection_congr_left ha, geometricIntersection_congr_right _ hb,
      slopeSet, slopeSet,
      geometricIntersection_torus_slope hpq hrs] at h1
    exact_mod_cast h1
  · intro h
    refine ⟨fun e => ?_, (isSBarMove_singleton_iff _ _).2
      ⟨_, _, .refl _, .refl _, crossOnce_slope h⟩⟩
    obtain ⟨d, hd, hiso⟩ := exists_eq_singleton_of_mk_eq (congrArg Subtype.val e)
    obtain rfl : slopeSet p q = d := singleton_eq_singleton_iff.1 hd
    have h1 := geometricIntersection_congr_left hiso (slopeSet r s)
    rw [slopeSet, slopeSet, geometricIntersection_torus_slope hpq hrs,
      geometricIntersection_torus_slope hrs hrs, h] at h1
    simp [mul_comm] at h1

/-- Example. Meridian and longitude are joined. -/
theorem torus_adj : (minimalGraph torus).Adj
    (slopeVertex (p := 1) (q := 0) isCoprime_one_left)
    (slopeVertex (p := 0) (q := 1) isCoprime_one_right) :=
  (torus_adj_iff _ _).2 rfl

/-- Non-example. The slopes `0` and `2`, which cross twice, are not joined. -/
theorem torus_not_adj : ¬ (minimalGraph torus).Adj
    (slopeVertex (p := 1) (q := 0) isCoprime_one_left)
    (slopeVertex (p := 1) (q := 2) isCoprime_one_left) :=
  fun h => absurd ((torus_adj_iff _ _).1 h) (by decide)

/-- Example. In a system of two cuts a move exchanges one and keeps the other: a small circle away
from meridian and longitude stays while the one becomes the other. -/
theorem torus_isSBarMove_keep :
    ∃ (d : Set (Circle × Circle)) (hC : torus.IsCutSystem {slopeSet 1 0, d})
      (hC' : torus.IsCutSystem {slopeSet 0 1, d}),
      d ≠ slopeSet 1 0 ∧ IsSBarMove torus (ESurface.CutSystem.mk _ hC)
        (ESurface.CutSystem.mk _ hC') := by
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    (Homeomorph.mulLeft (Circle.exp Real.pi)).prodCongr (Homeomorph.mulLeft (Circle.exp Real.pi))
  set d := e '' EssentialCurve.smallCircle with hd
  have hsd : IsSimpleClosedCurve d :=
    EssentialCurve.isSimpleClosedCurve_smallCircle.image e.isEmbedding
  have hoff : ∀ y ∈ d, y.1 ≠ 1 ∧ y.2 ≠ 1 := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    have key : ∀ u : ℝ, |u| ≤ 1 → Circle.exp Real.pi * Circle.exp u ≠ 1 := fun u hu he => by
      rw [← Circle.exp_add, Circle.exp_eq_one] at he
      obtain ⟨m, hm⟩ := he
      have h1 := abs_le.1 hu
      have h2 := Real.pi_gt_three
      rcases le_or_gt m 0 with hm0 | hm0
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
        nlinarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        nlinarith
    exact ⟨key _ ((Complex.abs_re_le_norm _).trans_eq z.norm_coe),
      key _ ((Complex.abs_im_le_norm _).trans_eq z.norm_coe)⟩
  have hdis : Disjoint (slopeSet 1 0) d ∧ Disjoint (slopeSet 0 1) d := by
    constructor <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨z, rfl⟩ hy
    · exact (hoff _ hy).2 (by simp)
    · exact (hoff _ hy).1 (by simp)
  have hsys : ∀ {p q : ℤ}, IsCoprime p q → Disjoint (slopeSet p q) d →
      torus.IsCutSystem {slopeSet p q, d} := fun h hpq =>
    ESurfaceCutSystemSanity.isCutSystem_of_subset (torus_isCutSystem torus
      (isSimpleClosedCurve_slope h) (isConnected_compl_slope h)) (by simp) (toFinite _)
      (by simp [isSimpleClosedCurve_slope h, hsd])
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
      (pairwise_pair.2 fun _ => ⟨hpq, hpq.symm⟩)
  have hne : d ≠ slopeSet 1 0 := fun h => (hoff _ (h ▸ ⟨1, rfl⟩ : ((1 : Circle) ^ (1 : ℤ),
    (1 : Circle) ^ (0 : ℤ)) ∈ d)).2 (by simp)
  have he : insert (slopeSet 0 1) ({slopeSet 1 0, d} \ {slopeSet 1 0}) =
      ({slopeSet 0 1, d} : Set (Set (Circle × Circle))) := by
    rw [insert_sdiff_of_mem _ (mem_singleton _), sdiff_singleton_eq_self (by simpa using hne.symm)]
  refine ⟨d, hsys isCoprime_one_left hdis.1, hsys isCoprime_one_right hdis.2, hne, _,
    hsys isCoprime_one_left hdis.1, slopeSet 1 0, slopeSet 0 1,
    he.symm ▸ hsys isCoprime_one_right hdis.2, mem_insert _ _, crossOnce_slope (by simp), rfl, ?_⟩
  exact congrArg (Quotient.mk _) (Subtype.ext he)

end Torus

end

end FurtherTheory.CutGraphSanity
