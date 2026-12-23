/-
Tests for the Seiberg-Witten invariants of smooth Euler structures.
-/
import Canon.SeibergWitten.Invariant
import Canon.EulerStructure.Smooth.Sanity
import Canon.Lemmas.Checks.SeibergWittenValues.ChamberMetric
import Canon.Lemmas.Checks.SeibergWittenValues.SmallPerturbations
import Canon.Lemmas.EulerStructure.FrameField
import Canon.Lemmas.EulerStructure.TorusField
import Canon.Lemmas.Manifold.HalfTurnHomology
import Canon.Lemmas.Manifold.TorusFrameHalfSpace
import Canon.Lemmas.SeibergWitten.HalfTurnChamberPeriod
import Canon.Lemmas.SeibergWitten.HalfTurnNoMonopole
import Canon.Lemmas.SeibergWitten.HalfTurnWallClass
import Canon.Lemmas.SeibergWitten.SmallPerturbationWall
import Canon.Lemmas.SeibergWitten.TorusChamberClass
import Canon.Lemmas.SeibergWitten.TorusMonopolePerturbation
import Canon.Manifold.Period.Sanity
import Canon.SeibergWitten.Count.Sanity
import Canon.SeibergWitten.SmallPerturbation

/-!
# Tests for the Seiberg-Witten invariants of smooth Euler structures

* A count for an explicit metric, orthonormal frame, vector field and suitable perturbation is
  an invariant of the class of the field.  On a closed connected manifold with first Betti number
  at least two the count does not depend on these data, by Bohn's Theorem (III, 3.2), so the
  invariant has one value, the value `0` where one moduli space is empty.  It lives on closed
  manifolds with first Betti number at least two only, so never together with a chamber invariant.
* On the empty manifold there is no suitable perturbation, hence no invariant, and no value of
  the chamber invariant.
* The chamber invariant (`SeibergWitten.IsChamberInvariant`) takes its values among the positive
  counts (`SeibergWitten.IsChamberInvariant.IsPositiveCount`), the counts for an explicit metric,
  positively oriented orthonormal frame, field of the class and suitable perturbation of the
  positive chamber for `t`, on a closed manifold with first Betti number one and for a class `t`
  of infinite order.
* A class whose image generates the first homology modulo torsion orients the second cohomology
  of a manifold with first Betti number one.
* The positive chamber for `t` consists of restricted perturbations; it contains the positive
  chamber of the source, the component of `η₀ + μ`, for every form `μ` dual to a positive
  multiple of `t` and every `η₀`; and it does not change when `t` is replaced by a positive
  multiple, so neither does the chamber invariant.  A restricted perturbation dual to `r` times
  `t` lies in it when the wall is crossed on its ray at a smaller multiple of `t`: the positive
  chamber holds the perturbations dual to the sufficiently large multiples of `t`.  Where the
  zero form lies on the wall, it holds every restricted perturbation dual to a positive multiple
  of `t`.
* Link with the invariants `sw^±` for an orienting form and a point of the wall
  (`SeibergWitten.IsChamberCount`): the invariant `sw^+` for a form `μ` dual to a positive
  multiple of `t` is a value of the chamber invariant of `t`.
* The flat three-torus `ℝ³ / ℤ³`, a closed three-manifold with first Betti number three, with
  the smooth Euler structure of the third coordinate field: for the coordinate frame and the
  perturbation `(1 / 4) • θ⁰ ∧ θ¹` the moduli space of monopoles is one point, so `1` is a count
  of this Euler structure.  Hence `1` is the only invariant of this Euler structure.
* Counts are taken at suitable perturbations only.  On the flat three-torus a two-form with a
  component that is not square integrable has an empty moduli space for the coordinate frame and
  the third coordinate field, with count of monopoles `0`; yet no integer is a Seiberg-Witten
  count for it, of any smooth Euler structure, and the invariant is not this count.
* A positive count.  On the flat three-torus the perturbation `(1 / 4) • θ⁰ ∧ θ¹` is dual to
  `1 / 4` times the class of the third coordinate circle, and `1` is a positive count for this
  class.  Yet no class orients the second cohomology, the first Betti number being three, and no
  integer is a chamber invariant: the notion is for first Betti number one.
* The count is taken in the positive chamber.  On the flat three-torus the positive chamber for
  the class `t = 0` is empty, for every positively oriented frame and every smooth field of the
  class of the third coordinate field: `1` is a count, yet no integer is a positive count for
  the zero class.
* A closed manifold with first Betti number one.  On the half-turn manifold the classes which
  orient the second cohomology are those on which the class of `exp (4 π i x)` does not vanish;
  the class `t` of the axis loop generates the first homology modulo torsion.  For the smooth
  Euler structure of the pillowcase field, whose class `c(σ)` is not torsion, the forms
  `r θ¹ ∧ θ²` are closed and dual to `r` times `t`.  For every positively oriented frame and
  every smooth field of the class the wall is the hyperplane of the closed forms of period
  `a > 0`, crossed at the multiple `2 a` of `t`.  The positive chamber for the multiple `m • t`
  is the half-space of the closed forms `ζ` with `m * (period ζ - a) > 0`: for `t` the half-space
  beyond the wall, which holds the forms dual to the multiples of `t` larger than `2 a`; for
  `-t` the chamber of small perturbations, which contains the zero form; for a torsion class the
  empty set.  The chambers `P⁺` and `P⁻` of the source, for every point of the wall and every
  orienting form dual to a positive multiple of `t`, are the positive chambers for `t` and for
  `-t`.
* On the half-turn manifold the values of the chamber invariant for `t` are the counts of the
  suitable perturbations beyond the wall, those for `-t` the counts of the small suitable
  perturbations: the two count on different sides of the wall.  With first Betti number one the
  count depends on the chamber only, by Bohn's Proposition (III, 4.2), so there is one value each.
* A chamber invariant with first Betti number one.  On the half-turn manifold, for the Euler
  structure of the pillowcase field, the zero perturbation is suitable, has no monopoles and is
  small, so `0` is the only chamber invariant for `-t`.
* For the Euler structure of the field `e 0` of the twisted frame of the half-turn manifold,
  whose class `c(σ)` is torsion, and a torsion class `t`, in particular `t = 0`, there is no
  positive count and no chamber invariant: the forms dual to the multiples of `t` have period
  zero, as the wall.
-/

namespace SeibergWitten

open scoped Manifold ContDiff
open Set Module Filter MeasureTheory

universe u

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]

/-- A count of monopoles for an explicit metric `g`, positively oriented orthonormal frame `e`,
smooth nowhere vanishing field `u` and perturbation `η` which is suitable in every Sobolev class
is a count of the class of `u`. -/
theorem isCount_mk (o : Manifold.Orientation I M)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x}
    (hu : SmoothEulerStructure.IsRelativeVectorField I u)
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k : ℕ, IsSuitable he u k η) {n : ℤ} (hn : IsMonopoleCount he u η n) :
    IsCount o (SmoothEulerStructure.mk u hu) η n :=
  ⟨g, e, he, u, hu, hg, ho, hsm, rfl, hη, hn⟩

/-- On a closed manifold with first Betti number at least two every count of the Euler structure
is an invariant. -/
theorem isInvariant_of_isCount [T2Space M] [CompactSpace M]
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M)
    {o : Manifold.Orientation I M} {ε : SmoothEulerStructure I M}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ} (hn : IsCount o ε η n) :
    IsInvariant o ε n :=
  ⟨inferInstance, Cardinal.two_le_iff_one_lt.1 hb, η, hn⟩

/-- The count of monopoles on the oriented manifold does not depend on the positively oriented
frame, on the smooth vector field without zeros in its homology class, or on the suitable
perturbation: two counts, for frames `e` and `e'`, homologous fields `u` and `u'` and
perturbations `η` and `η'` suitable in one Sobolev class `k ≥ 2`, are equal.  This is the
conclusion of Bohn's Theorem (III, 3.2) for first Betti number at least two. -/
def CountsAgree (o : Manifold.Orientation I M) : Prop :=
  ∀ (e e' : Fin 3 → (x : M) → TangentSpace I x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
    (∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
    ∀ u u' : (x : M) → TangentSpace I x,
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) →
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle I M)) →
    (∀ x, u x ≠ 0) → (∀ x, u' x ≠ 0) → SmoothEulerStructure.Homologous I u u' →
    ∀ k : ℕ, 2 ≤ k → ∀ η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
    IsSuitable he u k η → IsSuitable he' u' k η' →
    ∀ n n' : ℤ, IsMonopoleCount he u η n → IsMonopoleCount he' u' η' n' → n = n'

/-- Where the count does not depend on the data (`SeibergWitten.CountsAgree`), two counts of one
Euler structure are equal. -/
theorem CountsAgree.eq_of_isCount {o : Manifold.Orientation I M} (h : CountsAgree o)
    {ε : SmoothEulerStructure I M} {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {n n' : ℤ} (hn : IsCount o ε η n) (hn' : IsCount o ε η' n') : n = n' := by
  obtain ⟨g, e, he, u, hu, -, ho, hsm, hε, hη, hc⟩ := hn
  obtain ⟨g', e', he', u', hu', -, ho', hsm', hε', hη', hc'⟩ := hn'
  exact h e e' he he' ho ho' u u' hsm hsm' hu.2.1 hu'.2.1
    ((SmoothEulerStructure.mk_eq_mk_iff hu hu').mp (hε.trans hε'.symm)) 2 le_rfl η η'
    (hη 2) (hη' 2) n n' hc hc'

variable [T2Space M]

/-- **The invariant is Bohn's count `sw_η (σ; g)`, for an arbitrary metric and suitable
perturbation.**  On a closed manifold with first Betti number at least two the count for an
explicit metric `g`, positively oriented orthonormal frame `e`, smooth nowhere vanishing field
`u` and suitable perturbation is an invariant of the class of `u`; no invariance of the count is
used. -/
theorem isInvariant_mk [CompactSpace M] (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M)
    (o : Manifold.Orientation I M)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x}
    (hu : SmoothEulerStructure.IsRelativeVectorField I u)
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k : ℕ, IsSuitable he u k η) {n : ℤ} (hn : IsMonopoleCount he u η n) :
    IsInvariant o (SmoothEulerStructure.mk u hu) n :=
  isInvariant_of_isCount hb (isCount_mk o g he hg ho hu hsm hη hn)

/-- Given the invariance of the count, the conclusion of Bohn's Theorem (III, 3.2), the invariant
has at most one value. -/
theorem IsInvariant.unique_of_countsAgree {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M} {n n' : ℤ} (h : CountsAgree o)
    (hn : IsInvariant o ε n) (hn' : IsInvariant o ε n') : n = n' := by
  obtain ⟨η, hη⟩ := hn.2.2
  obtain ⟨η', hη'⟩ := hn'.2.2
  exact h.eq_of_isCount hη hη'

/-- Given the invariance of the count, the invariant is the value of every count. -/
theorem IsInvariant.eq_of_isCount {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M} {n m : ℤ} (h : CountsAgree o) (hn : IsInvariant o ε n)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hm : IsCount o ε η m) : m = n := by
  obtain ⟨η', hη'⟩ := hn.2.2
  exact h.eq_of_isCount hm hη'

/-- **Bohn's Theorem (III, 3.2)**: on a closed connected manifold with first Betti number at least
two the count does not depend on the metric, on the field in its homology class or on the suitable
perturbation. -/
theorem countsAgree [CompactSpace M] [ConnectedSpace M]
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M) (o : Manifold.Orientation I M) :
    CountsAgree o := by
  intro e e' he he' ho ho' u u' hu hu' hu0 hu'0 huu' k _ η η' hη hη' n n' hn hn'
  obtain ⟨m, h, h'⟩ := exists_count_eq_of_two_le_bettiNumber (he := he) finrank_euclideanSpace_fin
    hb he' (fun x => det_frameMatrix_pos_of_orientation_eq he he' _ x ((ho x).trans (ho' x).symm))
    hu hu0 hu' hu'0 huu' hη hη'
  exact ((h n).1 hn).trans ((h' n').1 hn').symm

/-- **The invariant is `sw_η (σ; g)` for an arbitrary metric and suitable perturbation.**  On a
closed connected manifold with first Betti number at least two, with a positive frame, let `σ` be
the spin-c structure of the field `u`.  Exactly one integer is an invariant.  It is the integer
that is the count for every metric `g`, every positive orthonormal frame `f`, every field `v` in the
class of `u` and every perturbation which is suitable in one space `P_k (σ)`. -/
theorem isInvariant_iff_forall_metric [CompactSpace M] [ConnectedSpace M]
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M) (o : Manifold.Orientation I M)
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x}
    (hu : SmoothEulerStructure.IsRelativeVectorField I u)
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) :
    (∃! n, IsInvariant o (SmoothEulerStructure.mk u hu) n) ∧
      ∀ n, IsInvariant o (SmoothEulerStructure.mk u hu) n ↔
        ∀ (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace I x))
          (f : Fin 3 → (x : M) → TangentSpace I x)
          (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
          (v : (x : M) → TangentSpace I x) (k : ℕ)
          (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x i j, g.inner x (f i x) (f j x) = if i = j then 1 else 0) →
          (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          SmoothEulerStructure.Homologous I u v → IsSuitable hf v k η →
          IsMonopoleCount hf v η n := by
  obtain ⟨N, hN, h⟩ := Checks.SeibergWittenValues.exists_forall_metric hb o he ho hsm hu
  obtain ⟨g, hg⟩ := Manifold.exists_metric_orthonormal he
  obtain ⟨⟨f, hf, η, hfg, hfo, hη⟩, h'⟩ := h g
  refine ⟨⟨N, (hN N).2 rfl, fun n => (hN n).1⟩, fun n => ⟨fun hn g f hf v k η hfg hfo huv hη =>
    ((h g).2 f hf v k η hfg hfo huv hη n).2 ((hN n).1 hn), fun hn => (hN n).2 ?_⟩⟩
  have huu : SmoothEulerStructure.Homologous I u u := (SmoothEulerStructure.mk_eq_mk_iff hu hu).1 rfl
  exact (h' f hf u 0 η hfg hfo huu (hη 0) n).1 (hn g f hf u 0 η hfg hfo huu (hη 0))

/-- An invariant is a count of monopoles of the Euler structure. -/
theorem IsInvariant.exists_isCount {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M} {n : ℤ} (hn : IsInvariant o ε n) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, IsCount o ε η n :=
  hn.2.2

/-- Value.  **An empty moduli space gives the invariant `0`.**  On a closed connected manifold with
first Betti number at least two, if for some metric, positively oriented orthonormal frame, smooth
field and suitable perturbation there is no monopole, then `0` is the only invariant. -/
theorem isInvariant_iff_of_forall_not_isMonopole [CompactSpace M] [ConnectedSpace M]
    (hb : 2 ≤ AlgebraicTopology.bettiNumber 1 M) (o : Manifold.Orientation I M)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x}
    (hu : SmoothEulerStructure.IsRelativeVectorField I u)
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ k : ℕ, IsSuitable he u k η) (hno : ∀ c : Configuration he, ¬ IsMonopole he u η c)
    (n : ℤ) : IsInvariant o (SmoothEulerStructure.mk u hu) n ↔ n = 0 := by
  have h := isInvariant_mk hb o g he hg ho hu hsm hη
    ((isMonopoleCount_iff_of_forall_not_isMonopole hsm hu.2.1 hno 0).2 rfl)
  exact ⟨fun hn => hn.unique_of_countsAgree (countsAgree hb o) h, fun hn => hn ▸ h⟩

/-- Only compact manifolds have invariants. -/
theorem IsInvariant.compactSpace {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M} {n : ℤ} (hn : IsInvariant o ε n) : CompactSpace M :=
  hn.1

/-- The invariant is for first Betti number at least two. -/
theorem not_isInvariant_of_bettiNumber_lt {o : Manifold.Orientation I M}
    (hb : AlgebraicTopology.bettiNumber 1 M < 2) (ε : SmoothEulerStructure I M) (n : ℤ) :
    ¬ IsInvariant o ε n :=
  fun h => absurd (Cardinal.two_le_iff_one_lt.2 h.2.1) (not_le.2 hb)

variable [SigmaCompactSpace M]

/-- A count of monopoles for an explicit metric, positively oriented orthonormal frame `e`, smooth
nowhere vanishing field `u` and suitable perturbation `η` which lies in the positive chamber for
the class `t`, in every Sobolev class, is a positive count for the class of `u`. -/
theorem isPositiveCount_mk (o : Manifold.Orientation I M)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x}
    (hu : SmoothEulerStructure.IsRelativeVectorField I u)
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hpos : ∀ k : ℕ, η ∈ IsChamberInvariant.positiveChamber o he u k t)
    (hη : ∀ k : ℕ, IsSuitable he u k η) {n : ℤ} (hn : IsMonopoleCount he u η n) :
    IsChamberInvariant.IsPositiveCount o (SmoothEulerStructure.mk u hu) t η n :=
  ⟨g, e, he, u, hu, hg, ho, hsm, rfl, hpos, hη, hn⟩

/-- A positive count is a count of the Euler structure. -/
theorem IsChamberInvariant.IsPositiveCount.isCount {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ}
    (h : IsChamberInvariant.IsPositiveCount o ε t η n) : IsCount o ε η n := by
  obtain ⟨g, e, he, u, hu, hg, ho, hsm, hε, -, hsuit, hcount⟩ := h
  exact ⟨g, e, he, u, hu, hg, ho, hsm, hε, hsuit, hcount⟩

/-- Positive counts exist on compact manifolds only: the positive chamber is given by a form
which is Poincaré dual to a multiple of `t`, and Poincaré duality is taken on compact
manifolds. -/
theorem IsChamberInvariant.IsPositiveCount.compactSpace {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ}
    (h : IsChamberInvariant.IsPositiveCount o ε t η n) : CompactSpace M := by
  obtain ⟨g, e, he, u, hu, -, -, -, -, hpos, -, -⟩ := h
  obtain ⟨μ, η₀, r, -, -, hd, -⟩ := hpos 0
  exact hd.1

/-- For first Betti number one and a class of infinite order every positive count is a chamber
invariant. -/
theorem isChamberInvariant_of_isPositiveCount {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (ht : IsChamberInvariant.OrientsCohomology t)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ}
    (hn : IsChamberInvariant.IsPositiveCount o ε t η n) :
    IsChamberInvariant o ε t n :=
  ⟨hn.compactSpace, ht, η, hn⟩

/-- **Bohn's Proposition (III, 4.2): `sw⁺ (σ)` is `sw_η (σ; g)` for an arbitrary metric and suitable
perturbation of the positive chamber.**  On a closed connected manifold with first Betti number one,
with a positive frame, let `σ` be the spin-c structure of the field `u` and `t` a class of infinite
order.  Exactly one integer is a chamber invariant.  It is the integer that is the count for every
metric `g`, every positive orthonormal frame `f`, every field `v` in the class of `u` and every
perturbation of the positive chamber which is suitable in one space `P_k (σ)`. -/
theorem isChamberInvariant_iff_forall_metric [CompactSpace M] [ConnectedSpace M]
    (hb : AlgebraicTopology.bettiNumber 1 M = 1) (o : Manifold.Orientation I M)
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (ht : ¬ IsOfFinAddOrder t)
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace I x}
    (hu : SmoothEulerStructure.IsRelativeVectorField I u)
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) :
    (∃! n, IsChamberInvariant o (SmoothEulerStructure.mk u hu) t n) ∧
      ∀ n, IsChamberInvariant o (SmoothEulerStructure.mk u hu) t n ↔
        ∀ (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
            (fun x : M => TangentSpace I x))
          (f : Fin 3 → (x : M) → TangentSpace I x)
          (hf : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
          (v : (x : M) → TangentSpace I x) (k : ℕ)
          (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
          (∀ x i j, g.inner x (f i x) (f j x) = if i = j then 1 else 0) →
          (∀ x, ((hf.toBasisAt (mem_univ x)).reindex
            (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
          SmoothEulerStructure.Homologous I u v →
          η ∈ IsChamberInvariant.positiveChamber o hf v k t → IsSuitable hf v k η →
          IsMonopoleCount hf v η n := by
  obtain ⟨N, hN, h⟩ :=
    Checks.SeibergWittenValues.exists_forall_metric_chamber hb ht o he ho hsm hu
  obtain ⟨g, hg⟩ := Manifold.exists_metric_orthonormal he
  obtain ⟨⟨f, hf, η, hfg, hfo, hη⟩, h'⟩ := h g
  refine ⟨⟨N, (hN N).2 rfl, fun n => (hN n).1⟩, fun n =>
    ⟨fun hn g f hf v k η hfg hfo huv hp hη =>
      ((h g).2 f hf v k η hfg hfo huv hp hη n).2 ((hN n).1 hn), fun hn => (hN n).2 ?_⟩⟩
  have huu : SmoothEulerStructure.Homologous I u u := (SmoothEulerStructure.mk_eq_mk_iff hu hu).1 rfl
  exact (h' f hf u 0 η hfg hfo huu (hη 0).1 (hη 0).2 n).1
    (hn g f hf u 0 η hfg hfo huu (hη 0).1 (hη 0).2)

/-- A chamber invariant is one of the counts of the Euler structure. -/
theorem IsChamberInvariant.exists_isCount {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {n : ℤ}
    (h : IsChamberInvariant o ε t n) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, IsCount o ε η n := by
  obtain ⟨η, hη⟩ := h.2.2
  exact ⟨η, hη.isCount⟩

/-- The two invariants live apart: where the chamber invariant of some class has a value, the
first Betti number is one, and there is no invariant of the kind of first Betti number at least
two, of any Euler structure. -/
theorem IsChamberInvariant.not_isInvariant {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {n : ℤ}
    (h : IsChamberInvariant o ε t n) (ε' : SmoothEulerStructure I M) (m : ℤ) :
    ¬ IsInvariant o ε' m :=
  not_isInvariant_of_bettiNumber_lt (by rw [h.2.1.1]; exact Cardinal.one_lt_two) ε' m

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [ChartedSpace H M] in
/-- A class whose image generates the first homology modulo torsion orients the second
cohomology when the first Betti number is one: were it torsion, the whole group would be. -/
theorem orientsCohomology_of_zmultiples_eq_top (hb : AlgebraicTopology.bettiNumber 1 M = 1)
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (ht : AddSubgroup.zmultiples (QuotientAddGroup.mk t :
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) = ⊤) :
    IsChamberInvariant.OrientsCohomology t := by
  refine ⟨hb, fun hfin => ?_⟩
  rw [(QuotientAddGroup.eq_zero_iff t).2 ((AddCommGroup.mem_torsion t).2 hfin),
    AddSubgroup.zmultiples_zero_eq_bot] at ht
  have hall : ∀ x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ∃ a : ℤ, a ≠ 0 ∧ a • x = 0 := by
    intro x
    have hx : QuotientAddGroup.mk x ∈ (⊥ : AddSubgroup _) := ht.symm ▸ AddSubgroup.mem_top _
    rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff, AddCommGroup.mem_torsion,
      isOfFinAddOrder_iff_nsmul_eq_zero] at hx
    obtain ⟨n, hn, hnx⟩ := hx
    exact ⟨n, by exact_mod_cast hn.ne', (natCast_zsmul x n).trans hnx⟩
  have h0 : AlgebraicTopology.bettiNumber 1 M = 0 :=
    (AlgebraicTopology.bettiNumber_eq_rank 1 M).trans (rank_eq_zero_iff.2 fun x =>
      (hall x).imp fun a ha => ⟨ha.1, (int_smul_eq_zsmul _ a x).trans ha.2⟩)
  exact zero_ne_one (h0.symm.trans hb)

omit [T2Space M] [SigmaCompactSpace M] in
/-- A form which selects a chamber is closed: it is the difference of `η₀ + μ` and `η₀`. -/
theorem mem_closedTwoForms_of_mem_chamber {e : Fin 3 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {u : (x : M) → TangentSpace I x}
    {k : ℕ} {μ η₀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ}
    (h : η ∈ chamber he u k μ η₀ s) : μ ∈ closedTwoForms he k := by
  have h1 := sub_mem_closedTwoForms h.2.2.1.1 h.1
  rwa [add_sub_cancel_left] at h1

/-- On the empty manifold, where no perturbation is suitable, no chamber has an invariant: a
value of the chamber invariant is one of the counts. -/
theorem not_isChamberInvariant_of_isEmpty [IsEmpty M] (o : Manifold.Orientation I M)
    (ε : SmoothEulerStructure I M)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (n : ℤ) :
    ¬ IsChamberInvariant o ε t n := by
  intro h
  obtain ⟨η, g, e, he, u, hu, -, -, -, -, hη, -⟩ := h.exists_isCount
  exact (hη 0).1.2 ⟨0, Eventually.of_forall fun x => isEmptyElim x⟩

/-- The positive chamber consists of restricted perturbations. -/
theorem IsChamberInvariant.positiveChamber_subset (o : Manifold.Orientation I M)
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    IsChamberInvariant.positiveChamber o he u k t ⊆ restrictedPerturbations he u k := by
  rintro η ⟨μ, η₀, r, -, -, -, hη⟩
  exact hη.2.2.2.1

/-- **The positive chamber of the source lies in the positive chamber of the class.**  Let
`η₀` be a two-form and `μ` a two-form which is Poincaré dual to a positive multiple of the
class `t`, so that `μ` induces the orientation of the second cohomology which `t` gives.  The
positive chamber `P⁺_k (σ)` of Bohn's Definition (III, 4.1) for `μ` and `η₀`
(`SeibergWitten.chamber`, sign `1`), the component of the restricted perturbations which
contains `η₀ + μ`, lies in the positive chamber for `t`. -/
theorem chamber_subset_positiveChamber (o : Manifold.Orientation I M)
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ)
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {r : ℝ} (hr : 0 < r)
    (hd : Manifold.IsPeriodDual I o μ r t) :
    chamber he u k μ η₀ 1 ⊆ IsChamberInvariant.positiveChamber o he u k t :=
  fun _ hη => ⟨μ, η₀, r, hr, mem_closedTwoForms_of_mem_chamber hη, hd, hη⟩

/-- **Torsion classes `c(σ)`: a restricted perturbation lies in the positive chamber of its own
class.**  Where the zero form lies on the wall, as it does when the class `c(σ)` is torsion, a
restricted perturbation `η` which is Poincaré dual to a positive multiple of the class `t`
lies in the positive chamber for `t`: it is the point `η₀ + μ` for `η₀ = 0` and `μ = η`. -/
theorem mem_positiveChamber_of_zero_notMem (o : Manifold.Orientation I M)
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ)
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ} (hr : 0 < r)
    (hd : Manifold.IsPeriodDual I o η r t)
    (h0 : (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) ∉ restrictedPerturbations he u k)
    (hη : η ∈ restrictedPerturbations he u k) :
    η ∈ IsChamberInvariant.positiveChamber o he u k t := by
  refine ⟨η, 0, r, hr, hη.1, hd, zero_mem_closedTwoForms he k, h0, by rwa [zero_add], hη,
    iff_of_true ?_ rfl⟩
  rw [zero_add]
  exact Relation.TransGen.single fun s _ => by rwa [← add_smul, sub_add_cancel, one_smul]

/-- **The perturbations dual to the large multiples of `t` lie in the positive chamber.**  Let
`η` be a restricted perturbation which is Poincaré dual to `r` times the class `t`, with
`r > 0`, and suppose that the wall is crossed on the ray of `η` at the multiple `ρ < r` of `t`:
the form `(ρ / r) • η`, which is dual to `ρ` times `t`, lies on the wall.  Then `η` lies in the
positive chamber for `t`: it is the point `η₀ + μ` for the point `η₀ = (ρ / r) • η` of the
wall and the form `μ = (1 - ρ / r) • η`, which is dual to the positive multiple `r - ρ` of `t`.
On a closed manifold with first Betti number one the forms dual to one multiple `ρ` of `t` make
up the wall, so the positive chamber consists of the perturbations which are dual to the
multiples of `t` beyond `ρ`, the sufficiently large ones. -/
theorem mem_positiveChamber_of_isPeriodDual_of_wall (o : Manifold.Orientation I M)
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ)
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < r)
    (hd : Manifold.IsPeriodDual I o η r t) (hη : η ∈ restrictedPerturbations he u k)
    (hwall : (ρ / r) • η ∉ restrictedPerturbations he u k) :
    η ∈ IsChamberInvariant.positiveChamber o he u k t := by
  have hsum : (ρ / r) • η + (1 - ρ / r) • η = η := by
    rw [← add_smul, add_sub_cancel, one_smul]
  have hpos : 0 < (1 - ρ / r) * r := by
    have h1 : (1 - ρ / r) * r = r - ρ := by
      field_simp
    rw [h1]
    exact sub_pos.2 hρ
  refine ⟨(1 - ρ / r) • η, (ρ / r) • η, (1 - ρ / r) * r, hpos, smul_mem_closedTwoForms _ hη.1,
    Manifold.IsPeriodDual.smul I o hd _, smul_mem_closedTwoForms _ hη.1, hwall, by rwa [hsum], hη,
    iff_of_true ?_ rfl⟩
  rw [hsum]
  exact Relation.TransGen.single fun s _ => by rwa [← add_smul, sub_add_cancel, one_smul]

/-- The positive chamber depends on the orientation which `t` gives only: it does not change
when `t` is replaced by a positive multiple `j • t`, since the forms dual to `r` times `j • t`
are those dual to `r * j` times `t`. -/
theorem IsChamberInvariant.positiveChamber_nsmul (o : Manifold.Orientation I M)
    {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) {j : ℕ} (hj : 0 < j) :
    IsChamberInvariant.positiveChamber o he u k (j • t) =
      IsChamberInvariant.positiveChamber o he u k t := by
  have hpd : ∀ (μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ),
      Manifold.IsPeriodDual I o μ r (j • t) ↔ Manifold.IsPeriodDual I o μ (r * j) t := by
    intro μ r
    unfold Manifold.IsPeriodDual
    simp only [map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  ext η
  constructor
  · rintro ⟨μ, η₀, r, hr, hμ, hd, hη⟩
    exact ⟨μ, η₀, r * j, mul_pos hr hj', hμ, (hpd μ r).1 hd, hη⟩
  · rintro ⟨μ, η₀, r, hr, hμ, hd, hη⟩
    refine ⟨μ, η₀, r / j, div_pos hr hj', hμ, (hpd μ (r / j)).2 ?_, hη⟩
    rwa [div_mul_cancel₀ _ hj'.ne']

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [ChartedSpace H M] in
/-- A class orients the second cohomology exactly when its positive multiples do. -/
theorem orientsCohomology_nsmul_iff
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {j : ℕ} (hj : 0 < j) :
    IsChamberInvariant.OrientsCohomology (j • t) ↔ IsChamberInvariant.OrientsCohomology t := by
  refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => h.nsmul⟩
  obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n * j, Nat.mul_pos hn hj, by rw [mul_nsmul', hnt]⟩

/-- The chamber invariant of `t` is that of its positive multiples: the values do not change
when `t` is replaced by `j • t` with `j > 0`. -/
theorem isChamberInvariant_nsmul_iff {o : Manifold.Orientation I M}
    {ε : SmoothEulerStructure I M}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} {j : ℕ} (hj : 0 < j) {n : ℤ} :
    IsChamberInvariant o ε (j • t) n ↔ IsChamberInvariant o ε t n := by
  unfold IsChamberInvariant IsChamberInvariant.IsPositiveCount
  simp only [IsChamberInvariant.positiveChamber_nsmul o _ _ _ t hj,
    orientsCohomology_nsmul_iff hj]

omit [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- A form is Poincaré dual to `r` times `-t` exactly when it is Poincaré dual to `-r` times
`t`. -/
theorem isPeriodDual_neg_iff (o : Manifold.Orientation I M)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    Manifold.IsPeriodDual I o η r (-t) ↔ Manifold.IsPeriodDual I o η (-r) t := by
  unfold Manifold.IsPeriodDual
  simp only [map_neg, Int.cast_neg, mul_neg, neg_mul]

omit [SigmaCompactSpace M] in
/-- On the empty manifold no perturbation is suitable, since the condition which excludes the
reducible monopoles fails, so the invariant has no value: a count needs a non-empty restricted
perturbation space. -/
theorem not_isInvariant_of_isEmpty [IsEmpty M] (o : Manifold.Orientation I M)
    (ε : SmoothEulerStructure I M) (n : ℤ) : ¬ IsInvariant o ε n := by
  rintro ⟨-, -, η, g, e, he, u, hu, -, -, -, -, hη, -⟩
  exact (hη 0).1.2 ⟨0, Eventually.of_forall fun x => isEmptyElim x⟩

section HalfSpaceModel

variable {N : Type u} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold (𝓡∂ 3) N]

/-- **Link with the invariants `sw^±` for a form `μ` and a point `η₀` of the wall.**  The
invariant `sw^+ (σ)` of `SeibergWitten.IsChamberCount`, the common value of the counts in the
positive chamber for the orienting form `μ` and the point `η₀` of the wall, is a positive count
for every class `t` of which `μ` is Poincaré dual to a positive multiple: the orientation of the
second cohomology which `μ` induces is the one which `t` gives. -/
theorem IsChamberCount.exists_isPositiveCount {o : Manifold.Orientation (𝓡∂ 3) N}
    {S : SmoothEulerStructure (𝓡∂ 3) N}
    {μ η₀ : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)} {r : ℝ} (hr : 0 < r)
    (hd : Manifold.IsPeriodDual (𝓡∂ 3) o μ r t) (h : IsChamberCount o S μ η₀ 1 n) :
    ∃ η, IsChamberInvariant.IsPositiveCount o S t η n := by
  obtain ⟨-, -, g, e, he, u, hu, η, hg, ho, hsm, hS, hch, hsuit, hcount⟩ := h
  exact ⟨η, g, e, he, u, hu, hg, ho, hsm, hS,
    fun k => ⟨μ, η₀, r, hr, mem_closedTwoForms_of_mem_chamber (hch k), hd, hch k⟩, hsuit, hcount⟩

/-- The invariant `sw^+ (σ)` for an orienting form `μ` dual to a positive multiple of `t` and a
point of the wall is a value of the chamber invariant of `t`, for first Betti number one. -/
theorem IsChamberCount.isChamberInvariant {o : Manifold.Orientation (𝓡∂ 3) N}
    {S : SmoothEulerStructure (𝓡∂ 3) N}
    {μ η₀ : (x : N) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of N)} {r : ℝ} (hr : 0 < r)
    (hd : Manifold.IsPeriodDual (𝓡∂ 3) o μ r t) (ht : IsChamberInvariant.OrientsCohomology t)
    (h : IsChamberCount o S μ η₀ 1 n) : IsChamberInvariant o S t n := by
  obtain ⟨η, hη⟩ := IsChamberCount.exists_isPositiveCount hr hd h
  exact isChamberInvariant_of_isPositiveCount ht hη

end HalfSpaceModel

section Torus

open Manifold Manifold.FlatTorus AlgebraicTopology

/-- The coordinate frame of the flat three-torus is orthonormal for the flat metric. -/
theorem inner_torusFrame_flatTorus (q : FlatTorus 3) (i j : Fin 3) :
    (FlatTorus.metric 3).inner q (torusFrame i q) (torusFrame j q) = if i = j then 1 else 0 := by
  change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = _
  simp [EuclideanSpace.inner_single_left]

/-- The class of the character `exp (2 π i qᵢ)` vanishes on the other coordinate circles. -/
theorem windingHom_torusPhase_single_of_ne {i j : Fin 3} (hij : i ≠ j)
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ}
    (hα : IsWindingHom (torusPhase (Pi.single i 1 : Fin 3 → ℤ)) α) :
    α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
      (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex j 0))) = 0 := by
  have h := hα.2.2 (coordSimplex j 0) 0 (coordSimplex_vertex j 0) fun s => by
    show torusPhase _ (proj (0 + _)) = _
    rw [torusPhase_proj]
    simp [Pi.single_apply, hij]
  simpa using h

/-- Two coordinate circles of the flat three-torus are independent, so its first Betti number is
at least two. -/
theorem two_le_bettiNumber_flatTorus : 2 ≤ bettiNumber 1 (FlatTorus 3) := by
  obtain ⟨α₀, hα₀, h₀⟩ := exists_windingHom_torusPhase_single (d := 3) 0
  obtain ⟨α₁, hα₁, h₁⟩ := exists_windingHom_torusPhase_single (d := 3) 1
  have h01 := windingHom_torusPhase_single_of_ne (by decide : (0 : Fin 3) ≠ 1) hα₀
  have h10 := windingHom_torusPhase_single_of_ne (by decide : (1 : Fin 3) ≠ 0) hα₁
  let c : Fin 2 → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3)) :=
    ![cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 0 0)),
      cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 1 0))]
  have hc : LinearIndependent ℤ c := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hab' : a • cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
          (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 0 0)) +
        b • cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
          (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 1 0)) = 0 :=
      (congrArg₂ (· + ·) (int_smul_eq_zsmul _ a _).symm (int_smul_eq_zsmul _ b _).symm).trans hab
    have ha : a • (1 : ℤ) + b • (0 : ℤ) = 0 :=
      ((congrArg₂ (· + ·) ((map_zsmul α₀ a _).trans (congrArg (a • ·) h₀))
        ((map_zsmul α₀ b _).trans (congrArg (b • ·) h01))).symm.trans
          (map_add α₀ _ _).symm).trans ((congrArg α₀ hab').trans (map_zero α₀))
    have hb' : a • (0 : ℤ) + b • (1 : ℤ) = 0 :=
      ((congrArg₂ (· + ·) ((map_zsmul α₁ a _).trans (congrArg (a • ·) h10))
        ((map_zsmul α₁ b _).trans (congrArg (b • ·) h₁))).symm.trans
          (map_add α₁ _ _).symm).trans ((congrArg α₁ hab').trans (map_zero α₁))
    exact ⟨by simpa using ha, by simpa using hb'⟩
  have hle := hc.cardinal_le_rank
  rw [Cardinal.mk_fin, ← bettiNumber_eq_rank] at hle
  exact_mod_cast hle

/-- Example.  **A count of monopoles of a smooth Euler structure on a closed three-manifold.**
On the flat three-torus `ℝ³ / ℤ³` with its standard orientation, `1` is a Seiberg-Witten count
of the smooth Euler structure of the third coordinate field `e 2`, for the perturbation
`(1 / 4) • θ⁰ ∧ θ¹`: the coordinate frame is positively oriented, the perturbation is suitable
for it in every Sobolev class, and the moduli space is the single point of the constant spinor
`1` with the base gauge field, of sign `+1`. -/
theorem isCount_flatTorus
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ) :
    IsCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2))
      (frameTwoForm he fun _ => ![0, 0, 1 / 4]) 1 := by
  refine isCount_mk _ (FlatTorus.metric 3) he inner_torusFrame_flatTorus
    (orientation_torusFrame 3) _ (contMDiff_torusFrame 2) (fun k => ?_)
    (isMonopoleCount_frameTwoForm_torusFrame_one he)
  have h := isSuitable_frameTwoForm_torusFrame he k (t := 1) one_ne_zero (by simp)
  have hη : (frameTwoForm he fun _ : FlatTorus 3 => ![0, 0, (1 : ℝ) / 4]) =
      frameTwoForm he fun _ => ![0, 0, (1 : ℝ) ^ 2 / 4] := by norm_num
  rw [hη]
  exact h

/-- Example.  **The Seiberg-Witten invariant of the three-torus is `1`.**  The flat three-torus
with its standard orientation has first Betti number at least two, and for the flat metric and
the suitable perturbation `(1 / 4) • θ⁰ ∧ θ¹` the count of the smooth Euler structure of the
third coordinate field is `1`.  Nothing is assumed. -/
theorem isInvariant_flatTorus_one :
    IsInvariant (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2)) 1 :=
  isInvariant_of_isCount two_le_bettiNumber_flatTorus (isCount_flatTorus isLocalFrameOn_torusFrame)

/-- The counts of monopoles on the flat three-torus do not depend on the data. -/
theorem countsAgree_flatTorus : CountsAgree (FlatTorus.orientation 3) :=
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  countsAgree two_le_bettiNumber_flatTorus _

/-- Value.  **`1` is the only invariant**: `0` and `-1` are not; the count is signed and the sign of
the only monopole is `+1`. -/
theorem isInvariant_flatTorus_iff (n : ℤ) :
    IsInvariant (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2)) n ↔ n = 1 :=
  ⟨fun hn => hn.unique_of_countsAgree countsAgree_flatTorus isInvariant_flatTorus_one,
    fun hn => hn ▸ isInvariant_flatTorus_one⟩

/-- Fails.  **Counts are taken at suitable perturbations only.**  On the flat three-torus let
`c` be the components in the coordinate frame of a two-form `η`, one of them not square
integrable.  Then the equations perturbed by `η` have no solution of class `L²_1` for the
coordinate frame and the third coordinate field, since a solution forces the components of `η`
to be square integrable; so the moduli space is empty and its count of monopoles is `0`, and
only `0`.  Yet no integer is a Seiberg-Witten count for `η`, of any smooth Euler structure: a
count needs a perturbation which is suitable for its frame, in particular a closed two-form of
class `L²`, and the closed two-forms of class `L²` do not depend on the frame.  So the count
`0` of this empty moduli space makes no value of the invariant. -/
theorem IsInvariant.not_isMonopoleCount_flatTorus_of_not_memLp
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (torusFrame (d := 3)) univ)
    {c : FlatTorus 3 → Fin 3 → ℝ} (hc : ¬ ∀ k, MemLp (fun q => c q k) 2 (haar 3)) :
    (∀ n : ℤ, IsMonopoleCount he (torusFrame (2 : Fin 3)) (frameTwoForm he c) n ↔ n = 0) ∧
    ∀ (ε : SmoothEulerStructure (𝓡 3) (FlatTorus 3)) (n : ℤ),
      ¬ IsCount (FlatTorus.orientation 3) ε (frameTwoForm he c) n := by
  have hu := contMDiff_frame_and_frame_ne_zero he (2 : Fin 3)
  have hno : ∀ cfg : Configuration he,
      ¬ IsMonopole he (torusFrame (2 : Fin 3)) (frameTwoForm he c) cfg := by
    intro cfg hcfg
    refine hc fun k => ?_
    have h := IsMonopole.memLp_perturbation_torusFrame hcfg k
    simp only [frameTwoForm_apply_succ] at h
    exact h
  refine ⟨isMonopoleCount_iff_of_forall_not_isMonopole hu.1 hu.2 hno, ?_⟩
  rintro ε n ⟨g', e', he', u', hu', -, -, -, -, hη, -⟩
  have h2 : frameTwoForm he c ∈ closedTwoForms he 0 := by
    rw [closedTwoForms_eq_of_frames_of_compactSpace he he' 0]
    exact (hη 0).1.1
  exact hc fun k => (((frameTwoForm_mem_closedTwoForms_torus_iff_summable he 0 c).mp h2).1 k).1

/-- Example.  **A positive count on a closed three-manifold.**  On the flat three-torus with its
standard orientation, `1` is a positive count of the smooth Euler structure of the third
coordinate field for the class `t` of the third coordinate circle.  The perturbation
`(1 / 4) • θ⁰ ∧ θ¹` is suitable for the coordinate frame, with count `1`, and it is Poincaré
dual to `1 / 4` times `t`; the class `c(σ)` of this Euler structure vanishes, so the zero form
lies on the wall, and the perturbation lies in the positive chamber for `t`. -/
theorem isPositiveCount_flatTorus_one :
    IsChamberInvariant.IsPositiveCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2))
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0)))
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 1 := by
  have he := isLocalFrameOn_torusFrame (d := 3)
  have hsuit : ∀ k : ℕ, IsSuitable he (torusFrame (2 : Fin 3)) k
      (frameTwoForm he fun _ => ![0, 0, 1 / 4]) := by
    intro k
    have h := isSuitable_frameTwoForm_torusFrame he k (t := 1) one_ne_zero (by simp)
    have hη : (frameTwoForm he fun _ : FlatTorus 3 => ![0, 0, (1 : ℝ) / 4]) =
        frameTwoForm he fun _ => ![0, 0, (1 : ℝ) ^ 2 / 4] := by norm_num
    rw [hη]
    exact h
  refine isPositiveCount_mk _ (FlatTorus.metric 3) he inner_torusFrame_flatTorus
    (orientation_torusFrame 3) _ (contMDiff_torusFrame 2) (fun k => ?_) hsuit
    (isMonopoleCount_frameTwoForm_torusFrame_one he)
  refine mem_positiveChamber_of_zero_notMem _ he _ k (by norm_num : (0 : ℝ) < 1 / 4)
    (isPeriodDual_frameTwoForm_torusFrame he (1 / 4)) ?_ (hsuit k).1
  rw [mem_restrictedPerturbations_torusFrame_iff he 2 k]
  rintro ⟨-, i, hi⟩
  exact hi (integral_zero _ _)

/-- Value.  **No wall to cross: every positive count is the invariant.**  On the flat three-torus,
of first Betti number three, the positive counts of the smooth Euler structure of the third
coordinate field for the class of the third coordinate circle are `1` and nothing else: the
Seiberg-Witten invariant. -/
theorem exists_isPositiveCount_flatTorus_iff (n : ℤ) :
    (∃ η, IsChamberInvariant.IsPositiveCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2))
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) η n) ↔ n = 1 :=
  ⟨fun ⟨_, hn⟩ => (isInvariant_flatTorus_one.eq_of_isCount countsAgree_flatTorus hn.isCount),
    fun hn => hn ▸ ⟨_, isPositiveCount_flatTorus_one⟩⟩

/-- Fails.  **First Betti number three: no class orients the second cohomology.**  The first
Betti number of the flat three-torus is not one, since two coordinate circles are independent:
so no class of the first homology, not even a coordinate circle, orients the second
cohomology. -/
theorem not_orientsCohomology_flatTorus
    (t : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) :
    ¬ IsChamberInvariant.OrientsCohomology t := by
  rintro ⟨hb, -⟩
  have h := two_le_bettiNumber_flatTorus
  rw [hb] at h
  norm_num at h

/-- Fails.  **The chamber invariant is for first Betti number one.**  On the flat three-torus,
of first Betti number three, `1` is a positive count of the Euler structure of the third
coordinate field for the class of the third coordinate circle, yet no integer is a chamber
invariant, of any Euler structure and for any class. -/
theorem not_isChamberInvariant_flatTorus :
    (∃ t η, IsChamberInvariant.IsPositiveCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2)) t η 1) ∧
    ∀ (ε : SmoothEulerStructure (𝓡 3) (FlatTorus 3))
      (t : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) (n : ℤ),
      ¬ IsChamberInvariant (FlatTorus.orientation 3) ε t n :=
  ⟨⟨_, _, isPositiveCount_flatTorus_one⟩, fun _ t _ h => not_orientsCohomology_flatTorus t h.2.1⟩

/-- Fails.  **The zero class gives no orientation: its positive chamber is empty.**  On the
flat three-torus with its standard orientation, let `e` be a positively oriented frame and `u`
a smooth field of the class of the third coordinate field, whose class `c(σ)` vanishes.  The
positive chamber for the class `t = 0` is empty: a form `μ` which is Poincaré dual to a
multiple of the zero class has its three periods zero, so that `η₀ + μ` lies on the wall when
`η₀` does. -/
theorem positiveChamber_flatTorus_zero
    {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (FlatTorus.orientation 3).toFun x)
    {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hu0 : ∀ x, u x ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u (torusFrame (2 : Fin 3))) (k : ℕ) :
    IsChamberInvariant.positiveChamber (FlatTorus.orientation 3) he u k 0 = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro η ⟨μ, η₀, r, -, -, hd, hη⟩
  rw [chamber_flatTorus_eq_empty_of_isPeriodDual_zero he ho hu hu0 h k hd 1] at hη
  exact hη

/-- Fails.  **The zero class selects no chamber.**  On the flat three-torus with its standard
orientation, take the smooth Euler structure of the third coordinate field, whose class `c(σ)`
vanishes.  The integer `1` is a Seiberg-Witten count of it, for the perturbation
`(1 / 4) • θ⁰ ∧ θ¹`; yet no integer is a positive count for the class `t = 0`, whose positive
chamber is empty for every positively oriented frame and every smooth field of the class: the
chamber invariant counts in the positive chamber only, not at every suitable perturbation. -/
theorem not_isPositiveCount_flatTorus_zero :
    IsCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2))
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 1 ∧
    ∀ η (n : ℤ), ¬ IsChamberInvariant.IsPositiveCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2)) 0 η n := by
  refine ⟨isCount_flatTorus isLocalFrameOn_torusFrame, fun η n h => ?_⟩
  obtain ⟨g, e, he, u, hu, -, ho, hsm, hε, hpos, -, -⟩ := h
  have h0 := hpos 0
  rw [positiveChamber_flatTorus_zero he ho hsm hu.2.1
    ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε) 0] at h0
  exact h0

end Torus

section HalfTurn

open Manifold

/-- Example.  **First Betti number one: the classes which orient the second cohomology.**  On
the half-turn manifold, with first Betti number one, they are the classes on which the class
`α` of `exp (4 π i x)` does not vanish. -/
theorem orientsCohomology_halfTurn_iff
    {α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ}
    (hα : AlgebraicTopology.IsWindingHom HalfTurn.axisPhase α)
    (t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) :
    IsChamberInvariant.OrientsCohomology t ↔ α t ≠ 0 := by
  refine ⟨fun h h0 => h.2 ?_, fun h => ⟨HalfTurn.bettiNumber_one, fun hfin => h ?_⟩⟩
  · refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨2, two_pos, ?_⟩
    have h2 := HalfTurn.two_nsmul_sub_zsmul_axisClass hα t
    rwa [h0, zero_smul, sub_zero] at h2
  · exact (isOfFinAddOrder_iff_eq_zero _).1 (α.isOfFinAddOrder hfin)

/-- Example.  The multiples `m • t` of the axis loop which orient the second cohomology are
those with `m ≠ 0`: `t` and `-t`, but not the zero class. -/
theorem orientsCohomology_halfTurn_zsmul_iff (m : ℤ) :
    IsChamberInvariant.OrientsCohomology (m • HalfTurn.axisClass) ↔ m ≠ 0 := by
  obtain ⟨α, hα⟩ := HalfTurn.exists_windingHom_axisPhase
  rw [orientsCohomology_halfTurn_iff hα, map_zsmul, HalfTurn.windingHom_axisPhase_axisClass hα,
    smul_eq_mul, mul_one]

/-- Example.  The class of the axis loop generates the first homology modulo torsion, so it is
a class `t` as in Turaev's formula for first Betti number one, and it orients the second
cohomology. -/
theorem orientsCohomology_halfTurn_axisClass :
    IsChamberInvariant.OrientsCohomology HalfTurn.axisClass :=
  orientsCohomology_of_zmultiples_eq_top HalfTurn.bettiNumber_one
    HalfTurn.zmultiples_mk_axisClass

/-- Fails.  The zero class does not orient the second cohomology of the half-turn manifold,
whose first Betti number is one. -/
theorem not_orientsCohomology_halfTurn_zero :
    ¬ IsChamberInvariant.OrientsCohomology
      (0 : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) :=
  fun h => h.2 IsOfFinAddOrder.zero

/-- Example.  **A closed three-manifold with first Betti number one: the class `t` and the
perturbations of its chamber.**  The half-turn manifold is a closed flat three-manifold whose
first Betti number is one, and `t` is the class of its axis loop, the closed curve along the
field `e 0` of the twisted frame `e`, positively oriented for the standard orientation.  A
homomorphism from the first homology group to the integers takes the value `1` on `t`, so `t`
is not a torsion class, and it is not a proper multiple of a class modulo torsion.  For every
real number `r` the form `r θ¹ ∧ θ²` is a closed two-form of every Sobolev class which is
Poincaré dual to `r` times `t`, and the form `-r θ¹ ∧ θ²` is dual to `r` times `-t`: for
`r > 0` the first induces the orientation of the second cohomology which `t` gives, and the
second the orientation which `-t` gives. -/
theorem isPeriodDual_frameTwoForm_halfTurn_axisClass
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (r : ℝ) :
    (∃ α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ,
      α HalfTurn.axisClass = 1) ∧
    frameTwoForm hframe (fun _ i => if i = 0 then r else 0) ∈ closedTwoForms hframe k ∧
    Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation
      (frameTwoForm hframe (fun _ i => if i = 0 then r else 0)) r HalfTurn.axisClass ∧
    Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation
      (frameTwoForm hframe (fun _ i => if i = 0 then -r else 0)) r (-HalfTurn.axisClass) := by
  obtain ⟨α, hα⟩ := HalfTurn.exists_windingHom_axisPhase
  refine ⟨⟨α, HalfTurn.windingHom_axisPhase_axisClass hα⟩,
    frameTwoForm_axisConst_mem_closedTwoForms_halfTurn hframe k r,
    isPeriodDual_frameTwoForm_halfTurn hframe r, ?_⟩
  rw [isPeriodDual_neg_iff]
  exact isPeriodDual_frameTwoForm_halfTurn hframe (-r)

/-- Example.  **First Betti number one: the wall and the chamber of `t`, for every metric and
every field of the class.**  On the half-turn manifold with its standard orientation, take the
smooth Euler structure of the pillowcase field, whose class `c(σ)` is not torsion, and the class
`t` of the axis loop.  Let `e` be a smooth frame which is positively oriented at every point,
orthonormal for any metric, `u` a smooth field of the class, and `η` a closed two-form of class
`L²_k` which is Poincaré dual to `r` times `t`.  Then `η` is a restricted perturbation exactly
when `r ≠ 2 a`, for the integral `a > 0` of the Jacobian of the direction of the pillowcase
field (`SeibergWitten.integral_halfTurnPillowJacobian_pos`): the wall is crossed at the
multiple `2 a` of `t`.  And `η` lies in the chamber of small perturbations, the chamber of the
zero form (`SeibergWitten.smallPerturbations`), exactly when `r < 2 a`: the perturbations dual
to the large positive multiples of `t` lie in the other chamber, and those dual to the positive
multiples of `-t` are small. -/
theorem mem_smallPerturbations_halfTurn_iff_of_isPeriodDual
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) {r : ℝ}
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r HalfTurn.axisClass) :
    (η ∈ restrictedPerturbations he u k ↔
      r ≠ 2 * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) ∧
    (η ∈ smallPerturbations he u k ↔
      r < 2 * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hh : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField :=
    (SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε
  have hη' : η ∈ closedTwoForms hframe k := by
    rw [← closedTwoForms_eq_of_frames_of_compactSpace he hframe k]
    exact hη
  have hper : ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      r / 2 := by
    have h := integral_eq_of_isPeriodDual_halfTurn_zsmul_axisClass hframe hη' (r := r) (m := 1)
      (by rwa [one_zsmul])
    rw [h]
    simp
  constructor
  · rw [restrictedPerturbations_halfTurn_eq_of_homologous he ho hsm hu.2.1
      contMDiff_halfTurnPillowField halfTurnPillowField_ne_zero hh k,
      mem_restrictedPerturbations_halfTurnPillowField_iff, hper]
    constructor
    · rintro ⟨-, h⟩ h2
      exact h (by linarith)
    · intro h
      exact ⟨hη', fun h2 => h (by linarith)⟩
  · rw [mem_smallPerturbations_halfTurn_iff_of_homologous_pillowField he ho hsm hu.2.1 hh k, hper]
    constructor
    · rintro ⟨-, h⟩
      linarith
    · intro h
      exact ⟨hη', by linarith⟩

/-- Example.  **The two chambers, by the multiples of `t`.**  On the half-turn manifold, for the
smooth Euler structure of the pillowcase field and the class `t` of the axis loop, let `η` and
`η'` be closed two-forms of class `L²_k` which are Poincaré dual to `r` times `t` and to `r'`
times `t`.  For every positively oriented frame and every smooth field of the class they lie in
the same chamber (`SeibergWitten.chamber.SameComponent`) exactly when `r` and `r'` lie on the
same side of `2 a`, for the integral `a > 0` of the Jacobian of the direction of the pillowcase
field: there are two chambers, the chamber of `t`, where the multiple is large, and the chamber
of `-t`. -/
theorem sameComponent_halfTurn_iff_of_isPeriodDual
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) {η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) (hη' : η' ∈ closedTwoForms he k) {r r' : ℝ}
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r HalfTurn.axisClass)
    (hd' : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η' r' HalfTurn.axisClass) :
    chamber.SameComponent he u k η η' ↔
      0 < (r - 2 * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) *
        (r' - 2 * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hh : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField :=
    (SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε
  have hcl : closedTwoForms he k = closedTwoForms hframe k :=
    closedTwoForms_eq_of_frames_of_compactSpace he hframe k
  rw [hcl] at hη hη'
  have hper : ∀ {ζ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ} {s : ℝ},
      ζ ∈ closedTwoForms hframe k →
      Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation ζ s HalfTurn.axisClass →
      ∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
        s / 2 := by
    intro ζ s hζ hs
    have h := integral_eq_of_isPeriodDual_halfTurn_zsmul_axisClass hframe hζ (r := s) (m := 1)
      (by rwa [one_zsmul])
    rw [h]
    simp
  rw [sameComponent_halfTurn_iff_of_homologous_pillowField he ho hsm hu.2.1 hh k, hper hη hd,
    hper hη' hd']
  constructor
  · rintro ⟨-, -, h⟩
    nlinarith
  · intro h
    exact ⟨hη, hη', by nlinarith⟩

/-- Fails.  **The chambers of `t` and of `-t` are different.**  On the half-turn manifold, for
the smooth Euler structure of the pillowcase field and the class `t` of the axis loop, a closed
two-form dual to `r` times `t` with `r > 2 a`, beyond the wall, and a closed two-form dual to a
multiple `r' ≥ 0` of `-t` never lie in the same chamber, for any positively oriented frame and
any smooth field of the class: the chamber invariants of `t` and of `-t` count in the two
different chambers. -/
theorem not_sameComponent_halfTurn_of_isPeriodDual_neg
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) {η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) (hη' : η' ∈ closedTwoForms he k) {r r' : ℝ}
    (hr : 2 * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame < r) (hr' : 0 ≤ r')
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r HalfTurn.axisClass)
    (hd' : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η' r' (-HalfTurn.axisClass)) :
    ¬ chamber.SameComponent he u k η η' := by
  have ha := integral_halfTurnPillowJacobian_pos
  rw [sameComponent_halfTurn_iff_of_isPeriodDual he ho hu hsm hε k hη hη' hd
    ((isPeriodDual_neg_iff _ _ _ _).mp hd')]
  nlinarith

/-- The integer `n` is the count of monopoles on the half-turn manifold for the frame `e`, the
field `u` and the perturbation `η`, and these are data of a Seiberg-Witten count
(`SeibergWitten.IsCount`) of the smooth Euler structure of the pillowcase field for the standard
orientation: the frame `e` is orthonormal for some metric and positively oriented at every
point, `u` is a smooth field of the class of the pillowcase field, and `η` is a suitable
perturbation for `(e, u)` in every Sobolev class. -/
def IsPillowCount {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) : Prop :=
  (∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun Q : HalfTurn => TangentSpace (𝓡 3) Q),
    ∀ Q i j, g.inner Q (e i Q) (e j Q) = if i = j then 1 else 0) ∧
  (∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q) ∧
  ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)) ∧
  (∃ hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u, SmoothEulerStructure.mk u hu =
    SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField) ∧
  (∀ k : ℕ, IsSuitable he u k η) ∧ IsMonopoleCount he u η n

/-- The Seiberg-Witten counts of the smooth Euler structure of the pillowcase field on the
half-turn manifold, for a perturbation `η`, are the counts of monopoles for the data of
`SeibergWitten.IsPillowCount`: a positively oriented orthonormal frame of some metric and a
smooth field of the class for which `η` is suitable. -/
theorem isCount_halfTurnPillowField_iff
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ} {n : ℤ} :
    IsCount HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      η n ↔
      ∃ (e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q), IsPillowCount he u η n := by
  constructor
  · rintro ⟨g, e, he, u, hu, hg, ho, hsm, hε, hs, hc⟩
    exact ⟨e, he, u, ⟨g, hg⟩, ho, hsm, ⟨hu, hε⟩, hs, hc⟩
  · rintro ⟨e, he, u, ⟨g, hg⟩, ho, hsm, ⟨hu, hε⟩, hs, hc⟩
    exact ⟨g, e, he, u, hu, hg, ho, hsm, hε, hs, hc⟩

/-- The data which select the chambers of the source on the half-turn manifold, for the frame
`e`, the field `u` and the Sobolev class `k`: the closed two-form `η₀` lies on the wall, the
complement of the restricted perturbation space in the closed two-forms, and `μ` is a closed
two-form which is Poincaré dual to a positive multiple of the class `t` of the axis loop, so
that `μ` induces the orientation of the second cohomology which `t` gives.  Then
`SeibergWitten.chamber he u k μ η₀ 1`, the component of `η₀ + μ`, is the positive chamber, and
`SeibergWitten.chamber he u k μ η₀ (-1)` is the negative chamber. -/
def IsWallPointAndOrientingForm {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q) (k : ℕ)
    (η₀ μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  η₀ ∈ closedTwoForms he k ∧ η₀ ∉ restrictedPerturbations he u k ∧ μ ∈ closedTwoForms he k ∧
    ∃ s : ℝ, 0 < s ∧ Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation μ s HalfTurn.axisClass

/-- Example.  **First Betti number one: the positive chamber is a half-space, and it depends on
the orientation only.**  On the half-turn manifold with its standard orientation, take the
smooth Euler structure of the pillowcase field, whose class `c(σ)` is not torsion, and the
multiple `m • t` of the class `t` of the axis loop.  Let `e` be a smooth frame which is
positively oriented at every point, orthonormal for any metric, and `u` a smooth field of the
class.  A two-form `ζ` lies in the positive chamber for `m • t` if and only if it is a closed
two-form of class `L²_k` and `m * (period ζ - a)` is positive, where the period of `ζ` is the
integral of `ζ (e 1, e 2)` for the twisted frame and `a > 0` is the integral of the Jacobian of
the direction of the pillowcase field (`SeibergWitten.integral_halfTurnPillowJacobian_pos`),
the period of the wall.  So the positive chamber is the open half-space beyond the wall for
`m > 0`, the open half-space on the side of the zero form for `m < 0`, and empty for `m = 0`:
it does not depend on the metric, on the field of the class, on the wall point or on the
orienting form, only on the orientation of the second cohomology which `m • t` gives. -/
theorem mem_positiveChamber_halfTurn_zsmul_iff
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) (m : ℤ) (ζ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    ζ ∈ IsChamberInvariant.positiveChamber HalfTurn.orientation he u k
        (m • HalfTurn.axisClass) ↔
      ζ ∈ closedTwoForms he k ∧
        0 < (m : ℝ) *
          ((∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  have hh : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField :=
    (SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε
  rw [closedTwoForms_eq_of_frames_of_compactSpace he HalfTurn.isLocalFrameOn_frame k]
  constructor
  · rintro ⟨μ, η₀, r, hr, -, hd, hζ⟩
    obtain ⟨hc, hpos⟩ := (exists_mem_chamber_one_halfTurn_iff he ho hsm hu.2.1 hh k r m ζ).1
      ⟨μ, η₀, hd, hζ⟩
    rw [mul_assoc] at hpos
    exact ⟨hc, (mul_pos_iff_of_pos_left hr).mp hpos⟩
  · rintro ⟨hc, hpos⟩
    obtain ⟨μ, η₀, hd, hζ⟩ := (exists_mem_chamber_one_halfTurn_iff he ho hsm hu.2.1 hh k 1 m
      ζ).2 ⟨hc, by rwa [one_mul]⟩
    exact ⟨μ, η₀, 1, one_pos, mem_closedTwoForms_of_mem_chamber hζ, hd, hζ⟩

/-- Example.  **The positive chamber of `t`: the half-space beyond the wall.**  On the
half-turn manifold, for the smooth Euler structure of the pillowcase field and the class `t` of
the axis loop, a two-form lies in the positive chamber for `t`, for any positively oriented
frame and any smooth field of the class, if and only if it is a closed two-form of class `L²_k`
whose period is larger than the period `a > 0` of the wall.  The zero form does not lie in
it. -/
theorem mem_positiveChamber_halfTurn_axisClass_iff
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) (ζ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    ζ ∈ IsChamberInvariant.positiveChamber HalfTurn.orientation he u k HalfTurn.axisClass ↔
      ζ ∈ closedTwoForms he k ∧
        ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame <
          ∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
  have h := mem_positiveChamber_halfTurn_zsmul_iff he ho hu hsm hε k 1 ζ
  rw [one_zsmul] at h
  rw [h, Int.cast_one, one_mul, sub_pos]

/-- Example.  **The positive chamber of `-t` is the chamber of small perturbations.**  On the
half-turn manifold, for the smooth Euler structure of the pillowcase field and the class `t` of
the axis loop, the positive chamber for `-t`, for any positively oriented frame and any smooth
field of the class, is the chamber of small perturbations
(`SeibergWitten.smallPerturbations`), the chamber which contains the zero form: the closed
two-forms whose period is less than the period of the wall.  So `sw⁺` for the class `-t`,
which is `sw⁻` for `t`, is the count for small perturbations. -/
theorem positiveChamber_neg_halfTurn_eq_smallPerturbations
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) :
    IsChamberInvariant.positiveChamber HalfTurn.orientation he u k (-HalfTurn.axisClass) =
      smallPerturbations he u k := by
  have hh : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField :=
    (SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε
  ext ζ
  have h := mem_positiveChamber_halfTurn_zsmul_iff he ho hu hsm hε k (-1) ζ
  rw [neg_one_zsmul] at h
  rw [h, mem_smallPerturbations_halfTurn_iff_of_homologous_pillowField he ho hsm hu.2.1 hh k ζ,
    closedTwoForms_eq_of_frames_of_compactSpace he HalfTurn.isLocalFrameOn_frame k]
  refine and_congr_right fun _ => ?_
  push_cast
  constructor <;> intro h2 <;> linarith

/-- Example.  **The chambers `P⁺` and `P⁻` of the source are the positive chambers of `t` and
of `-t`.**  On the half-turn manifold, for the smooth Euler structure of the pillowcase field
and the class `t` of the axis loop, let `η₀` be a closed two-form on the wall and `μ` a closed
two-form which is Poincaré dual to a positive multiple of `t`
(`SeibergWitten.IsWallPointAndOrientingForm`), for any positively oriented frame and any smooth
field of the class.  The chamber of sign `σ` of Bohn's Definition (III, 4.1) for `μ` and `η₀`
(`SeibergWitten.chamber`) is the positive chamber for the class `σ • t`: the positive chamber
`P⁺_k (σ)`, the component of `η₀ + μ`, is the positive chamber for `t`, and the negative
chamber `P⁻_k (σ)`, its complement in the restricted perturbations, is the positive chamber for
`-t`.  Neither depends on `μ` or `η₀`. -/
theorem chamber_halfTurn_eq_positiveChamber
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) {η₀ μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : IsWallPointAndOrientingForm he u k η₀ μ) (σ : ℤˣ) :
    chamber he u k μ η₀ σ =
      IsChamberInvariant.positiveChamber HalfTurn.orientation he u k
        ((σ : ℤ) • HalfTurn.axisClass) := by
  obtain ⟨hη₀, hη₀', hμ, s, hs, hμd⟩ := hw
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hh : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField :=
    (SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε
  have hcl : closedTwoForms he k = closedTwoForms hframe k :=
    closedTwoForms_eq_of_frames_of_compactSpace he hframe k
  have h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
    by_contra hne
    refine hη₀' ?_
    rw [restrictedPerturbations_halfTurn_eq_of_homologous he ho hsm hu.2.1
      contMDiff_halfTurnPillowField halfTurnPillowField_ne_zero hh k,
      mem_restrictedPerturbations_halfTurnPillowField_iff]
    exact ⟨hcl ▸ hη₀, hne⟩
  ext ζ
  rw [mem_positiveChamber_halfTurn_zsmul_iff he ho hu hsm hε k σ ζ,
    mem_chamber_halfTurn_iff_of_isPeriodDual he ho hsm hu.2.1 hh k hη₀ hη₀' hμ hs hμd σ ζ]
  refine and_congr_right fun hζ => ?_
  have hsub : ∫ Q, (ζ - η₀) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame =
      (∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
        ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame :=
    integral_sub (integrable_apply_halfTurn (hcl ▸ hζ) 1 2)
      (integrable_apply_halfTurn (hcl ▸ hη₀) 1 2)
  rw [hsub, h₀]

/-- Example.  **The side of the wall selected by `t`: the large multiples of `t`.**  On the
half-turn manifold, for the smooth Euler structure of the pillowcase field and the class `t` of
the axis loop, let `η` be a closed two-form of class `L²_k` which is Poincaré dual to `r` times
`t`.  For every positively oriented frame and every smooth field of the class, `η` lies in the
positive chamber for `t` exactly when `r > 2 a`, for the integral `a > 0` of the Jacobian of
the direction of the pillowcase field: the wall is crossed at the multiple `2 a` of `t`, and
the positive chamber for `t` consists of the perturbations dual to the sufficiently large
multiples of `t`. -/
theorem mem_positiveChamber_halfTurn_iff_of_isPeriodDual
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) {r : ℝ}
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r HalfTurn.axisClass) :
    η ∈ IsChamberInvariant.positiveChamber HalfTurn.orientation he u k HalfTurn.axisClass ↔
      2 * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame < r := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hη' : η ∈ closedTwoForms hframe k := by
    rw [← closedTwoForms_eq_of_frames_of_compactSpace he hframe k]
    exact hη
  have hper : ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      r / 2 := by
    have h := integral_eq_of_isPeriodDual_halfTurn_zsmul_axisClass hframe hη' (r := r) (m := 1)
      (by rwa [one_zsmul])
    rw [h]
    simp
  rw [mem_positiveChamber_halfTurn_axisClass_iff he ho hu hsm hε k η, hper, and_iff_right hη]
  constructor <;> intro h2 <;> linarith

/-- Example.  **The other side of the wall: the positive chamber for `-t`.**  On the half-turn
manifold, for the smooth Euler structure of the pillowcase field and the class `t` of the axis
loop, let `η` be a closed two-form of class `L²_k` which is Poincaré dual to `r` times `t`.
For every positively oriented frame and every smooth field of the class, `η` lies in the
positive chamber for `-t` exactly when `r < 2 a`, on the other side of the wall, which is
crossed at the multiple `2 a` of `t`: in particular the perturbations dual to the positive
multiples of `-t`, those with `r < 0`, lie in the positive chamber for `-t`. -/
theorem mem_positiveChamber_neg_halfTurn_iff_of_isPeriodDual
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ) {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) {r : ℝ}
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r HalfTurn.axisClass) :
    η ∈ IsChamberInvariant.positiveChamber HalfTurn.orientation he u k (-HalfTurn.axisClass) ↔
      r < 2 * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  rw [positiveChamber_neg_halfTurn_eq_smallPerturbations he ho hu hsm hε k]
  exact (mem_smallPerturbations_halfTurn_iff_of_isPeriodDual he ho hu hsm hε k hη hd).2

/-- Fails.  **A torsion class gives no orientation: its positive chamber is empty.**  On the
half-turn manifold, for the smooth Euler structure of the pillowcase field, the positive
chamber for a torsion class `t` of the first homology group, for instance `t = 0`, is empty,
for every positively oriented frame and every smooth field of the class: a form `μ` which is
dual to a multiple of a torsion class has period zero, so that `η₀ + μ` lies on the wall when
`η₀` does. -/
theorem positiveChamber_halfTurn_eq_empty_of_torsion
    {e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hsm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)))
    (hε : SmoothEulerStructure.mk u hu =
      SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
    (k : ℕ)
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)}
    (ht : ∃ m : ℕ, 0 < m ∧ m • t = 0) :
    IsChamberInvariant.positiveChamber HalfTurn.orientation he u k t = ∅ := by
  have hh : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField :=
    (SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε
  obtain ⟨α, hα⟩ := HalfTurn.exists_windingHom_axisPhase
  obtain ⟨m, hm, hmt⟩ := ht
  have h0 : α t = 0 := by
    have h1 : m • α t = 0 := by rw [← map_nsmul, hmt, map_zero]
    rcases smul_eq_zero.mp h1 with h2 | h2
    · omega
    · exact h2
  refine eq_empty_of_forall_notMem ?_
  rintro ζ ⟨μ, η₀, r, -, -, hd, hζ⟩
  obtain ⟨-, -, -, hpos⟩ := (mem_chamber_one_halfTurn_iff_of_isPeriodDual_windingHom he ho hsm
    hu.2.1 hh k hα hd ζ).1 hζ
  rw [h0, Int.cast_zero, mul_zero, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- Example.  **First Betti number one: the positive counts are the counts on one side of the
wall.**  On the half-turn manifold with its standard orientation, for the smooth Euler
structure of the pillowcase field and the multiple `m • t` of the class `t` of the axis loop, an
integer `n` is a positive count for the perturbation `η` if and only if it is the count of
monopoles for a positively oriented frame and a smooth field of the class for which `η` is
suitable in every Sobolev class (`SeibergWitten.IsPillowCount`), and `m * (period η - a) > 0`:
the period of `η`, the integral of `η (e 1, e 2)` for the twisted frame `e`, lies beyond the
period `a` of the wall for `m > 0`, and before it for `m < 0`. -/
theorem isPositiveCount_halfTurn_zsmul_iff (m n : ℤ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    IsChamberInvariant.IsPositiveCount HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (m • HalfTurn.axisClass) η n ↔
      (∃ (e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q), IsPillowCount he u η n) ∧
      0 < (m : ℝ) *
        ((∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  constructor
  · rintro ⟨g, e, he, u, hu, hg, ho, hsm, hε, hpos, hsuit, hcount⟩
    exact ⟨⟨e, he, u, ⟨g, hg⟩, ho, hsm, ⟨hu, hε⟩, hsuit, hcount⟩,
      ((mem_positiveChamber_halfTurn_zsmul_iff he ho hu hsm hε 0 m η).1 (hpos 0)).2⟩
  · rintro ⟨⟨e, he, u, ⟨g, hg⟩, ho, hsm, ⟨hu, hε⟩, hsuit, hcount⟩, hpos⟩
    exact ⟨g, e, he, u, hu, hg, ho, hsm, hε, fun k =>
      (mem_positiveChamber_halfTurn_zsmul_iff he ho hu hsm hε k m η).2 ⟨(hsuit k).1.1, hpos⟩,
      hsuit, hcount⟩

/-- Example.  **The chamber invariant of a multiple of the axis loop.**  On the half-turn
manifold, for the smooth Euler structure of the pillowcase field, `n` is the chamber invariant
of `m • t` if and only if `m ≠ 0` and some suitable perturbation `η` with
`m * (period η - a) > 0` has count `n`. -/
theorem isChamberInvariant_halfTurn_zsmul_iff (m n : ℤ) :
    IsChamberInvariant HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (m • HalfTurn.axisClass) n ↔
      m ≠ 0 ∧
      ∃ η, IsCount HalfTurn.orientation
          (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
          η n ∧
        0 < (m : ℝ) *
          ((∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  simp only [IsChamberInvariant, orientsCohomology_halfTurn_zsmul_iff,
    isPositiveCount_halfTurn_zsmul_iff, ← isCount_halfTurnPillowField_iff]
  exact and_iff_right inferInstance

/-- Example.  **The values of `sw⁺` for `t`: the counts beyond the wall.**  On the half-turn
manifold with its standard orientation, an integer `n` is a positive count of the smooth Euler
structure of the pillowcase field for the class `t` of the axis loop and the perturbation `η` if
and only if it is the count of monopoles for a positively oriented frame and a smooth field of
the class for which `η` is suitable, and the period of `η` is larger than the period `a` of the
wall. -/
theorem isPositiveCount_halfTurn_iff (n : ℤ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    IsChamberInvariant.IsPositiveCount HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      HalfTurn.axisClass η n ↔
      (∃ (e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q), IsPillowCount he u η n) ∧
      ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame <
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
  have h := isPositiveCount_halfTurn_zsmul_iff 1 n η
  rw [one_zsmul] at h
  rw [h]
  simp only [Int.cast_one, one_mul, sub_pos]

/-- Example.  **The values of `sw⁻` for `t`, the chamber invariant of `-t`: the counts for
small perturbations.**  On the half-turn manifold with its standard orientation, an integer `n`
is a positive count of the smooth Euler structure of the pillowcase field for the class `-t`,
the opposite of the class of the axis loop, if and only if it is the count of monopoles for a
positively oriented frame, a smooth field of the class and a suitable perturbation which is
small (`SeibergWitten.smallPerturbations`): it lies in the chamber which contains the zero
form. -/
theorem isPositiveCount_neg_halfTurn_iff (n : ℤ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    IsChamberInvariant.IsPositiveCount HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (-HalfTurn.axisClass) η n ↔
      ∃ (e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
        (u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q),
        IsPillowCount he u η n ∧ ∀ k : ℕ, η ∈ smallPerturbations he u k := by
  constructor
  · rintro ⟨g, e, he, u, hu, hg, ho, hsm, hε, hpos, hsuit, hcount⟩
    refine ⟨e, he, u, ⟨⟨g, hg⟩, ho, hsm, ⟨hu, hε⟩, hsuit, hcount⟩, fun k => ?_⟩
    rw [← positiveChamber_neg_halfTurn_eq_smallPerturbations he ho hu hsm hε k]
    exact hpos k
  · rintro ⟨e, he, u, ⟨⟨g, hg⟩, ho, hsm, ⟨hu, hε⟩, hsuit, hcount⟩, hsmall⟩
    refine ⟨g, e, he, u, hu, hg, ho, hsm, hε, fun k => ?_, hsuit, hcount⟩
    rw [positiveChamber_neg_halfTurn_eq_smallPerturbations he ho hu hsm hε k]
    exact hsmall k

/-- Example.  **A count for a perturbation dual to a sufficiently large multiple of `t` is a
positive count for `t`.**  On the half-turn manifold with its standard orientation, let `n` be a
Seiberg-Witten count of the smooth Euler structure of the pillowcase field for a perturbation
which is Poincaré dual to `r` times the class `t` of the axis loop, with `r > 2 a`, beyond the
wall.  Then `n` is a positive count for `t`, so it is a value of the chamber invariant. -/
theorem isPositiveCount_halfTurn_of_isCount_of_isPeriodDual
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ} {n : ℤ}
    (hr : 2 * ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame < r)
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r HalfTurn.axisClass)
    (hc : IsCount HalfTurn.orientation (SmoothEulerStructure.mk halfTurnPillowField
      isRelativeVectorField_halfTurnPillowField) η n) :
    IsChamberInvariant.IsPositiveCount HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      HalfTurn.axisClass η n := by
  obtain ⟨g, e, he, u, hu, hg, ho, hsm, hε, hsuit, hcount⟩ := hc
  exact ⟨g, e, he, u, hu, hg, ho, hsm, hε, fun k =>
    (mem_positiveChamber_halfTurn_iff_of_isPeriodDual he ho hu hsm hε k (hsuit k).1.1 hd).2 hr,
    hsuit, hcount⟩

/-- Example.  **A count for a perturbation dual to a positive multiple of `-t` is a positive
count for `-t`.**  On the half-turn manifold with its standard orientation, let `n` be a
Seiberg-Witten count of the smooth Euler structure of the pillowcase field for a perturbation
which is Poincaré dual to `r` times `-t`, with `r ≥ 0`, for the class `t` of the axis loop.
Then `n` is a positive count for `-t`: here the wall lies on the side of `t`, and every multiple
of `-t` is sufficiently large. -/
theorem isPositiveCount_neg_halfTurn_of_isCount_of_isPeriodDual
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ} {n : ℤ}
    (hr : 0 ≤ r)
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation η r (-HalfTurn.axisClass))
    (hc : IsCount HalfTurn.orientation (SmoothEulerStructure.mk halfTurnPillowField
      isRelativeVectorField_halfTurnPillowField) η n) :
    IsChamberInvariant.IsPositiveCount HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (-HalfTurn.axisClass) η n := by
  have ha := integral_halfTurnPillowJacobian_pos
  obtain ⟨g, e, he, u, hu, hg, ho, hsm, hε, hsuit, hcount⟩ := hc
  exact ⟨g, e, he, u, hu, hg, ho, hsm, hε, fun k =>
    (mem_positiveChamber_neg_halfTurn_iff_of_isPeriodDual he ho hu hsm hε k (hsuit k).1.1
      ((isPeriodDual_neg_iff _ _ _ _).mp hd)).2 (by linarith), hsuit, hcount⟩

/-- Example.  **The classes `t` and `-t` select the two different chambers.**  On the half-turn
manifold with its standard orientation, let `n` and `n'` be the chamber invariants of the smooth
Euler structure of the pillowcase field for the class `t` of the axis loop and for `-t`.  Then
`n` and `n'` are counts of monopoles for suitable perturbations `η` and `η'`, each with its
positively oriented frame and smooth field of the class, which do not lie in the same chamber
(`SeibergWitten.chamber.SameComponent`), for either frame and field: the two invariants count
on the two sides of the wall. -/
theorem IsChamberInvariant.exists_not_sameComponent_halfTurn {n n' : ℤ}
    (h : IsChamberInvariant HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      HalfTurn.axisClass n)
    (h' : IsChamberInvariant HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (-HalfTurn.axisClass) n') :
    ∃ (e e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (u u' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
      (η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ),
      IsPillowCount he u η n ∧ IsPillowCount he' u' η' n' ∧
      ∀ k : ℕ, ¬ chamber.SameComponent he u k η η' ∧ ¬ chamber.SameComponent he' u' k η' η := by
  obtain ⟨η, hη⟩ := h.2.2
  obtain ⟨η', hη'⟩ := h'.2.2
  rw [← neg_one_zsmul HalfTurn.axisClass] at hη'
  obtain ⟨⟨e, he, u, hp⟩, hper⟩ := (isPositiveCount_halfTurn_iff n η).1 hη
  obtain ⟨⟨e', he', u', hp'⟩, hper'⟩ := (isPositiveCount_halfTurn_zsmul_iff (-1) n' η').1 hη'
  push_cast at hper'
  refine ⟨e, e', he, he', u, u', η, η', hp, hp', fun k => ⟨?_, ?_⟩⟩
  · obtain ⟨-, ho, hsm, ⟨hu, hε⟩, -, -⟩ := hp
    rw [sameComponent_halfTurn_iff_of_homologous_pillowField he ho hsm hu.2.1
      ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε) k]
    rintro ⟨-, -, hpos⟩
    nlinarith
  · obtain ⟨-, ho', hsm', ⟨hu', hε'⟩, -, -⟩ := hp'
    rw [sameComponent_halfTurn_iff_of_homologous_pillowField he' ho' hsm' hu'.2.1
      ((SmoothEulerStructure.mk_eq_mk_iff hu' _).mp hε') k]
    rintro ⟨-, -, hpos⟩
    nlinarith

/-- The count of monopoles on the oriented manifold depends on the chamber of the perturbation
only: two counts, for positively oriented frames `e` and `e'`, homologous smooth fields `u` and
`u'` without zeros and perturbations `η` and `η'` suitable in one Sobolev class `k ≥ 2`, are
equal when `η` and `η'` lie in the same chamber for `e` and `u`.  This is the conclusion of
Bohn's Proposition (III, 4.2) for first Betti number one. -/
def CountsAgreeInChambers (o : Manifold.Orientation I M) : Prop :=
  ∀ (e e' : Fin 3 → (x : M) → TangentSpace I x)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
    (∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
    ∀ u u' : (x : M) → TangentSpace I x,
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)) →
    ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle I M)) →
    (∀ x, u x ≠ 0) → (∀ x, u' x ≠ 0) → SmoothEulerStructure.Homologous I u u' →
    ∀ k : ℕ, 2 ≤ k → ∀ η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
    IsSuitable he u k η → IsSuitable he' u' k η' → chamber.SameComponent he u k η η' →
    ∀ n n' : ℤ, IsMonopoleCount he u η n → IsMonopoleCount he' u' η' n' → n = n'

/-- **Bohn's Proposition (III, 4.2)**: on a closed connected manifold with first Betti number one the
count depends on the chamber of the perturbation only. -/
theorem countsAgreeInChambers [CompactSpace M] [ConnectedSpace M]
    (hb : AlgebraicTopology.bettiNumber 1 M = 1) (o : Manifold.Orientation I M) :
    CountsAgreeInChambers o := by
  intro e e' he he' ho ho' u u' hu hu' hu0 hu'0 huu' k _ η η' hη hη' hs n n' hn hn'
  -- the chamber of `η` is the positive chamber of a class `t`
  obtain ⟨t, ht, hp⟩ : ∃ t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M), ¬ IsOfFinAddOrder t ∧
        η ∈ IsChamberInvariant.positiveChamber o he u k t := by
    obtain ⟨t, ht⟩ := Checks.SeibergWittenValues.exists_not_isOfFinAddOrder hb
    have ht' : ¬ IsOfFinAddOrder (-t) := by simpa using ht
    obtain ⟨L⟩ := nonempty_chamberLine he hb ht
    obtain ⟨L'⟩ := nonempty_chamberLine he hb ht'
    have hc := hη.1.1
    rcases lt_or_gt_of_ne ((Chambers.mem_restrictedPerturbations_iff hu hu0 L hc).1 hη.1) with h | h
    · exact ⟨t, ht, (Chambers.mem_positiveChamber_iff hu hu0 L o ho).2 ⟨hc, h⟩⟩
    · refine ⟨-t, ht', (Chambers.mem_positiveChamber_iff hu hu0 L' o ho).2 ⟨hc, ?_⟩⟩
      obtain ⟨c, hcL⟩ := L.spans _ L'.harmonic
      have hN := Chambers.integral_sum_sq_pos L
      have h1 := Chambers.integral_form_mul_of_isPeriodDual L' o ho
        (Chambers.frameTwoForm_mem_closedTwoForms L.harmonic 0)
        ((isPeriodDual_neg_iff o _ _ _).2
          (by rw [neg_neg]; exact Chambers.isPeriodDual_frameTwoForm L o ho))
      have hsmul (κ : M → Fin 3 → ℝ) : ∫ x, ∑ i, κ x i * L'.form x i ∂frameVolume e =
          c * ∫ x, ∑ i, κ x i * L.form x i ∂frameVolume e := by
        simp only [hcL, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
          integral_const_mul]
      simp only [frameTwoForm_apply_succ, hsmul] at h1
      have h2 : c * ∫ x, ∑ i, L.form x i * L.form x i ∂frameVolume e < 0 := by
        rw [h1, neg_mul, neg_lt_zero]
        exact mul_pos (div_pos hN (by exact_mod_cast L.cls_pos)) (by exact_mod_cast L'.cls_pos)
      rw [wallCoord, hsmul]
      exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left h2 hN.le) h
  have hp' : η' ∈ IsChamberInvariant.positiveChamber o he' u' k t := by
    obtain ⟨L⟩ := nonempty_chamberLine he hb ht
    rw [← Chambers.positiveChamber_eq_of_homologous o (fun x =>
      det_frameMatrix_pos_of_orientation_eq he he' _ x ((ho x).trans (ho' x).symm)) hu hu0 hu' hu'0
      huu' k, Chambers.mem_positiveChamber_iff hu hu0 L o ho]
    obtain ⟨-, h2, h3⟩ := (Chambers.sameComponent_iff hu hu0 L _ _).1 hs
    exact ⟨h2, (neg_iff_neg_of_mul_pos h3).1
      ((Chambers.mem_positiveChamber_iff hu hu0 L o ho).1 hp).2⟩
  obtain ⟨m, h, h'⟩ := TorsionSide.exists_count_eq_of_chamber hb ht ho ho' huu' hη hp hη' hp'
  exact ((h n).1 hn).trans ((h' n').1 hn').symm

/-- Value.  **The positive counts agree.**  On the half-turn manifold with its standard orientation,
of first Betti number one, two positive counts of the smooth Euler structure of the pillowcase field
for the same multiple of the class `t` of the axis loop are equal: `sw⁺` and `sw⁻` are numbers. -/
theorem IsChamberInvariant.IsPositiveCount.eq_halfTurn {m n n' : ℤ}
    {η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hn : IsChamberInvariant.IsPositiveCount HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (m • HalfTurn.axisClass) η n)
    (hn' : IsChamberInvariant.IsPositiveCount HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (m • HalfTurn.axisClass) η' n') : n = n' := by
  obtain ⟨g, e, he, u, hu, -, ho, hsm, hε, hpos, hsuit, hcount⟩ := hn
  obtain ⟨g', e', he', u', hu', -, ho', hsm', hε', hpos', hsuit', hcount'⟩ := hn'
  have hframe := HalfTurn.isLocalFrameOn_frame
  obtain ⟨-, hx⟩ := (mem_positiveChamber_halfTurn_zsmul_iff he ho hu hsm hε 2 m η).1 (hpos 2)
  obtain ⟨-, hy⟩ :=
    (mem_positiveChamber_halfTurn_zsmul_iff he' ho' hu' hsm' hε' 2 m η').1 (hpos' 2)
  have hc := (hsuit 2).1.1
  have hc' := (hsuit' 2).1.1
  have key : ∀ x y : ℝ, 0 < (m : ℝ) * x → 0 < (m : ℝ) * y → 0 < x * y := by
    intro x y hx hy
    by_contra hneg
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (m : ℝ)) (not_lt.mp hneg)
    nlinarith [mul_pos hx hy]
  have hsame : chamber.SameComponent he u 2 η η' := by
    rw [sameComponent_halfTurn_iff_of_homologous_pillowField he ho hsm hu.2.1
      ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε) 2]
    refine ⟨?_, ?_, key _ _ hx hy⟩
    · rw [← closedTwoForms_eq_of_frames_of_compactSpace he hframe 2]
      exact hc
    · rw [← closedTwoForms_eq_of_frames_of_compactSpace he' hframe 2]
      exact hc'
  have := HalfTurn.pathConnectedSpace
  exact countsAgreeInChambers HalfTurn.bettiNumber_one _ e e' he he' ho ho' u u' hsm hsm' hu.2.1
    hu'.2.1 ((SmoothEulerStructure.mk_eq_mk_iff hu hu').mp (hε.trans hε'.symm)) 2 le_rfl η η'
    (hsuit 2) (hsuit' 2) hsame n n' hcount hcount'

/-- Value.  **The count beyond the wall is the chamber invariant of `t`.**  On the half-turn manifold
with its standard orientation let `n₁` be the count of monopoles for the data of
`SeibergWitten.IsPillowCount`, with a perturbation whose period is larger than the period `a` of the
wall.  Then `n₁` is the only chamber invariant of this Euler structure for the class `t` of the axis
loop. -/
theorem isChamberInvariant_halfTurn_of_isPillowCount
    {e₁ : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
    {u₁ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    {η₁ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ} {n₁ : ℤ}
    (h₁ : IsPillowCount he₁ u₁ η₁ n₁)
    (hper : ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame <
      ∫ Q, η₁ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) (n : ℤ) :
    IsChamberInvariant HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      HalfTurn.axisClass n ↔ n = n₁ := by
  have hc := (isPositiveCount_halfTurn_iff n₁ η₁).2 ⟨⟨e₁, he₁, u₁, h₁⟩, hper⟩
  refine ⟨fun hn => ?_, fun hn => hn ▸
    isChamberInvariant_of_isPositiveCount orientsCohomology_halfTurn_axisClass hc⟩
  obtain ⟨η, hη⟩ := hn.2.2
  rw [← one_zsmul HalfTurn.axisClass] at hη hc
  exact hη.eq_halfTurn hc

/-- Value.  **The count for small perturbations is the chamber invariant of `-t`**: `sw⁻` is the count
for small perturbations. -/
theorem isChamberInvariant_neg_halfTurn_of_isPillowCount
    {e₁ : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
    {u₁ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    {η₁ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ} {n₁ : ℤ}
    (h₁ : IsPillowCount he₁ u₁ η₁ n₁) (hsmall : ∀ k : ℕ, η₁ ∈ smallPerturbations he₁ u₁ k) (n : ℤ) :
    IsChamberInvariant HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (-HalfTurn.axisClass) n ↔ n = n₁ := by
  have hc := (isPositiveCount_neg_halfTurn_iff n₁ η₁).2 ⟨e₁, he₁, u₁, h₁, hsmall⟩
  rw [← neg_one_zsmul HalfTurn.axisClass] at hc ⊢
  refine ⟨fun hn => ?_, fun hn => hn ▸ isChamberInvariant_of_isPositiveCount
    ((orientsCohomology_halfTurn_zsmul_iff (-1)).2 (by norm_num)) hc⟩
  obtain ⟨η, hη⟩ := hn.2.2
  exact hη.eq_halfTurn hc

/-- Example.  **A chamber invariant of a manifold with first Betti number one.**  On the flat
half-turn manifold with its standard orientation, for the smooth Euler structure of the
pillowcase field, whose class `c(σ)` is not torsion, the zero perturbation is suitable of every
Sobolev class and has no monopoles at all: by the Weitzenböck formula the spinor of a monopole
would vanish, and zero is off the wall.  It is small, so `0` is the only chamber invariant for `-t`,
for the class `t` of the axis loop.  Nothing is assumed. -/
theorem isChamberInvariant_neg_halfTurn_iff (n : ℤ) :
    IsChamberInvariant HalfTurn.orientation
      (SmoothEulerStructure.mk halfTurnPillowField isRelativeVectorField_halfTurnPillowField)
      (-HalfTurn.axisClass) n ↔ n = 0 := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hsm := contMDiff_halfTurnPillowField
  have hne := halfTurnPillowField_ne_zero
  have hu := isRelativeVectorField_halfTurnPillowField
  have ha := integral_halfTurnPillowJacobian_pos
  have hz : ∫ Q, (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) Q
      ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0 :=
    integral_zero _ _
  have hcl : ∀ k, (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) ∈
      closedTwoForms hframe k := fun k => zero_mem_closedTwoForms_halfTurn hframe k
  have hres : ∀ k, (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) ∈
      restrictedPerturbations hframe halfTurnPillowField k := fun k =>
    (mem_restrictedPerturbations_halfTurnPillowField_iff hframe k 0).2
      ⟨hcl k, by rw [hz]; exact ha.ne⟩
  have hno : ∀ c : Configuration hframe, ¬ IsMonopole hframe halfTurnPillowField 0 c := fun c =>
    not_isMonopole_zero_halfTurn hsm hne (hres 0) c
  refine isChamberInvariant_neg_halfTurn_of_isPillowCount (he₁ := hframe)
    (u₁ := halfTurnPillowField) (η₁ := 0)
    ⟨⟨HalfTurn.metric, fun Q i j => HalfTurn.inner_frame i j Q⟩, HalfTurn.orientation_frame, hsm,
      ⟨hu, rfl⟩, fun k => ⟨hres k, fun c hc => (hno c hc).elim,
        ⟨∅, fun c hc => (hno c hc).elim⟩, hsm, hne⟩,
      (isMonopoleCount_iff_of_forall_not_isMonopole hsm hne hno 0).2 rfl⟩ (fun k => ?_) n
  rw [mem_smallPerturbations_halfTurn_iff_of_homologous_pillowField hframe
    HalfTurn.orientation_frame hsm hne
    ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp rfl) k, hz]
  exact ⟨hcl k, ha⟩

/-- Fails.  **First Betti number one: no invariant of the kind of first Betti number at least
two.**  On the half-turn manifold no integer is an invariant, of any Euler structure. -/
theorem not_isInvariant_halfTurn (ε : SmoothEulerStructure (𝓡 3) HalfTurn) (n : ℤ) :
    ¬ IsInvariant HalfTurn.orientation ε n :=
  not_isInvariant_of_bettiNumber_lt (by rw [HalfTurn.bettiNumber_one]; exact Cardinal.one_lt_two) ε n

/-- Fails.  **First Betti number one, torsion classes: no chamber invariant.**  On the half-turn
manifold with its standard orientation, take the smooth Euler structure of the field `e 0` of
the twisted frame, whose class `c(σ)` is torsion, and a torsion class `t` of the first homology
group, for instance `t = 0`.  A closed two-form which is dual to a multiple of `t` has period
zero, and the closed forms of period zero are the wall of this Euler structure, for every
positively oriented frame and every smooth field of the class: if `η₀` lies on the wall and `μ`
is dual to a multiple of `t`, then `η₀ + μ` lies on the wall, the positive chamber is empty,
and no integer is a positive count.  A torsion class selects no chamber. -/
theorem not_isPositiveCount_halfTurn_of_torsion
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)}
    (ht : ∃ m : ℕ, 0 < m ∧ m • t = 0)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) (n : ℤ) :
    ¬ IsChamberInvariant.IsPositiveCount HalfTurn.orientation
      (SmoothEulerStructure.mk (HalfTurn.frame 0)
        (SmoothEulerStructure.isRelativeVectorField_frame HalfTurn.isLocalFrameOn_frame 0))
      t η n := by
  rintro ⟨g, e, he, u, hu, -, ho, hsm, hε, hpos, -, -⟩
  obtain ⟨μ, η₀, r, -, -, hd, hη₀, hη₀', hηm, -, -⟩ := hpos 0
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hP := mem_restrictedPerturbations_halfTurn_iff_of_homologous_frame he ho hsm hu.2.1
    ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hε) 0
  rw [closedTwoForms_eq_of_frames_of_compactSpace he hframe 0] at hη₀
  obtain ⟨hηmc, hne⟩ := (hP _).1 hηm
  have hμ : μ ∈ closedTwoForms hframe 0 := by
    have h1 := sub_mem_closedTwoForms hηmc hη₀
    rwa [add_sub_cancel_left] at h1
  have h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      0 := not_not.mp fun h0 => hη₀' ((hP η₀).2 ⟨hη₀, h0⟩)
  refine hne ?_
  have hadd : ∫ Q, (η₀ + μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame =
      (∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) +
        ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame :=
    integral_add (integrable_apply_halfTurn hη₀ 1 2) (integrable_apply_halfTurn hμ 1 2)
  rw [hadd, h₀, integral_eq_zero_of_isPeriodDual_halfTurn_of_torsion hframe hμ ht hd, add_zero]

/-- Fails.  So a torsion class has no chamber invariant. -/
theorem not_isChamberInvariant_halfTurn_of_torsion
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)}
    (ht : ∃ m : ℕ, 0 < m ∧ m • t = 0) (n : ℤ) :
    ¬ IsChamberInvariant HalfTurn.orientation
      (SmoothEulerStructure.mk (HalfTurn.frame 0)
        (SmoothEulerStructure.isRelativeVectorField_frame HalfTurn.isLocalFrameOn_frame 0))
      t n := fun h =>
  h.2.2.elim fun η hη => not_isPositiveCount_halfTurn_of_torsion ht η n hη

end HalfTurn

end SeibergWitten
