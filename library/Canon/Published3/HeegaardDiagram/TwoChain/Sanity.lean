/-
Tests for the regions, the 2-chains and the domains of a Heegaard diagram.
-/
import Canon.FloerAnalysis.MultiDiagram.Sanity
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.Links3.HeegaardDiagram.Domains
import Canon.Lemmas.Links3.HeegaardDiagram.GreatCircles
import Canon.Models.FlatMobius
import Canon.Published3.HeegaardDiagram.TwoChain

/-!
# Tests for the 2-chains of a Heegaard diagram

The real circle and the unit circle cut the Riemann sphere into four bigons, the upper and lower
halves of the unit disc and of its complement, and cross at `1` and `-1`.  The upper half disc is a
domain from `-1` to `1`, and not from `1` to `-1`; it is none when a basepoint lies in it.  The
whole sphere and the unit disc are periodic domains as long as no basepoint lies in them, and a
bigon is none.

A meridian and a longitude leave one region of the torus.

On every pointed Heegaard diagram with two circles or more in each family the domains from `x` to
`y` that avoid the basepoints are the domains of the classes of Whitney disks that avoid them.
-/

noncomputable section

namespace Published3.HeegaardDiagram.TwoChainSanity

open Set FloerAnalysis FloerAnalysis.GreatCircles HeegaardFloer HeegaardFloer.SphereMaslov OnePoint
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

section Diagrams

variable (D : PointedDiagram) {o : Manifold.Orientation 𝓘(ℝ, ℂ) D.Surface}
  (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)

include ho

/-- On a pointed diagram the domains from `x` to `y` that avoid the basepoints are the domains of
the classes of Whitney disks from `x` to `y` that avoid them. -/
theorem mem_domains_iff_exists_class [Nonempty D.Surface] (hd : 2 ≤ D.d) (x y : D.Generator)
    (φ : TwoChain (range ∘ D.lower) (range ∘ D.upper)) :
    φ ∈ domains o (range ∘ D.lower) (range ∘ D.upper) D.w x.1 y.1 ↔
      ∃ u : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
        IsDomain (range ∘ D.lower) (range ∘ D.upper) u φ.multiplicity ∧
          IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w u := by
  have hw : ∀ i, D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun i => D.w_notMem i
  constructor
  · intro h
    obtain ⟨u, hu⟩ := exists_isDomain_of_mem_domains ho D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses hd x.2 y.2 h
    exact ⟨u, hu, (hu.isWFree_iff hw).2 h.2⟩
  · rintro ⟨u, hu, hfree⟩
    exact mem_domains_of_isDomain ho D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 y.2
      hu ((hu.isWFree_iff hw).1 hfree)

/-- On a pointed diagram the periodic domains are the 2-chains with `∂(∂(φ)|_α) = 0` that avoid the
basepoints. -/
theorem isPeriodicDomain_iff (φ : TwoChain (range ∘ D.lower) (range ∘ D.upper)) :
    φ.IsPeriodicDomain D.w ↔ (∀ p, φ.alphaBoundary o p = 0) ∧ ∀ i, φ.multiplicity (D.w i) = 0 :=
  TwoChain.isPeriodicDomain_iff ho D.isCurveFamily_lower D.isCurveFamily_upper D.crosses

omit ho in
/-- A multi-diagram with two families has the periodic domains of its pair of families. -/
theorem isPeriodicDomain_iff_isMultiPeriodicDomain (E : MultiDiagram 2)
    (φ : TwoChain (range ∘ E.curve 0) (range ∘ E.curve 1)) :
    φ.IsPeriodicDomain E.w ↔ E.IsMultiPeriodicDomain φ.multiplicity :=
  (MultiDiagramSanity.isMultiPeriodicDomain_two_iff E _).symm

end Diagrams

/-- The circle without a point is connected. -/
private theorem isPreconnected_ne_one : IsPreconnected {z : Circle | z ≠ 1} := by
  have h := isPreconnected_Ioo.image _
    (Circle.exp.continuous.continuousOn (s := Ioo 0 (2 * Real.pi)))
  rwa [← Canon.Models.FlatMobius.mobiusBaseSet_false] at h

/-- The torus with one meridian and one longitude has one region. -/
theorem region_torus (R : Region (fun _ : Fin 1 => {q : Circle × Circle | q.1 = 1})
    fun _ => {q | q.2 = 1}) : (R : Set (Circle × Circle)) = {q | q.1 ≠ 1 ∧ q.2 ≠ 1} := by
  have h : offCurves (fun _ : Fin 1 => {q : Circle × Circle | q.1 = 1}) (fun _ => {q | q.2 = 1}) =
      {q | q.1 ≠ 1 ∧ q.2 ≠ 1} := by
    ext q
    simp [offCurves, curveUnion]
  obtain ⟨_, p, hp, rfl⟩ := R
  change connectedComponentIn (offCurves _ _) p = _
  rw [h] at hp ⊢
  exact (isPreconnected_ne_one.prod isPreconnected_ne_one).connectedComponentIn hp

section Sphere

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The two circles meet in `1` and `-1`. -/
theorem intersectionPoints_greatCircles : intersectionPoints realCircle unitCircle =
    {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
  ext x
  rw [intersectionPoints, curveUnion_fin_one, curveUnion_fin_one]
  exact mem_both_iff

/-- They cut the sphere into four regions. -/
theorem card_region_greatCircles : Nat.card (Region realCircle unitCircle) = 4 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ bijective_greatCircleRegion), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- No region of the two circles contains both `i / 2` and `2 i`, as one of the half planes does. -/
theorem region_separates (R : Region realCircle unitCircle) :
    ¬ (((Complex.I / 2 : ℂ) : OnePoint ℂ) ∈ R.1 ∧ ((2 * Complex.I : ℂ) : OnePoint ℂ) ∈ R.1) := by
  obtain ⟨i, rfl⟩ := bijective_greatCircleRegion.2 R
  rintro ⟨h0, h2⟩
  have e : ∀ j, ((regionPoint j : ℂ) : OnePoint ℂ) ∈ sphereRegion i → j = i := fun j hj => by
    by_contra hne
    exact disjoint_left.1 (disjoint_sphereRegion hne) (regionPoint_mem j) hj
  exact absurd ((e 0 h0).trans (e 2 h2).symm) (by decide)

/-- Every 2-chain is a combination of the four regions. -/
theorem eq_greatCircleChain (φ : TwoChain realCircle unitCircle) :
    φ = greatCircleChain fun i => φ (greatCircleRegion i) := by
  ext R
  obtain ⟨i, rfl⟩ := bijective_greatCircleRegion.2 R
  rw [greatCircleChain_apply]

/-- The multiplicities at the reference points of the regions, `i / 2`, `-i / 2`, `2 i`, `-2 i`. -/
theorem multiplicity_chain (n : Fin 4 → ℤ) {i : Fin 4} {x : OnePoint ℂ} (hx : x ∈ sphereRegion i) :
    TwoChain.multiplicity (greatCircleChain n) x = n i := by
  rw [TwoChain.multiplicity_of_mem (greatCircleChain n) (greatCircleRegion i) hx,
    greatCircleChain_apply]

/-- A point of one of the circles, here `1`, has multiplicity zero for every 2-chain. -/
theorem multiplicity_one (φ : TwoChain realCircle unitCircle) :
    φ.multiplicity ((1 : ℂ) : OnePoint ℂ) = 0 := by
  refine φ.multiplicity_of_notMem ?_
  rw [offCurves_greatCircles, coe_mem_offCircles]
  simp

/-- Multiplicities may be negative. -/
theorem exists_multiplicity_neg : ∃ φ : TwoChain realCircle unitCircle,
    φ.multiplicity ((Complex.I / 2 : ℂ) : OnePoint ℂ) = -1 :=
  ⟨greatCircleChain fun _ => -1, multiplicity_chain _ (regionPoint_mem 0)⟩

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) (OnePoint ℂ)}
  (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)

include ho

/-- The coefficient at `1` of the boundary of the part of `∂φ` on the real circle: the real axis
inside the disc arrives at `1` with the upper half disc on its left. -/
theorem alphaBoundary_one (n : Fin 4 → ℤ) :
    TwoChain.alphaBoundary o (greatCircleChain n) ((1 : ℂ) : OnePoint ℂ) =
      n 0 - n 1 - n 2 + n 3 := by
  rw [TwoChain.alphaBoundary_eq _ (isCrossingChart_greatCircles (Or.inl rfl))
    (isPositiveChart_crossingChartAt ho one_ne_zero),
    (alternatingSum_greatCircles ho (fun i x hx => multiplicity_chain n hx)
      (isPositiveChart_crossingChartAt ho one_ne_zero)).1
      (isCrossingChart_greatCircles (Or.inl rfl)), neg_neg]

/-- The coefficient at `-1` is the opposite one. -/
theorem alphaBoundary_neg_one (n : Fin 4 → ℤ) :
    TwoChain.alphaBoundary o (greatCircleChain n) ((-1 : ℂ) : OnePoint ℂ) =
      -(n 0 - n 1 - n 2 + n 3) := by
  rw [TwoChain.alphaBoundary_eq _ (isCrossingChart_greatCircles (Or.inr rfl))
    (isPositiveChart_crossingChartAt ho (by simp)),
    (alternatingSum_greatCircles ho (fun i x hx => multiplicity_chain n hx)
      (isPositiveChart_crossingChartAt ho (by simp))).2
      (isCrossingChart_greatCircles (Or.inr rfl))]

/-- The domains from `-1` to `1`: the coefficient at `1` is one. -/
theorem chain_mem_domains_iff {k : ℕ} (w : Fin k → OnePoint ℂ) (n : Fin 4 → ℤ) :
    greatCircleChain n ∈ domains o realCircle unitCircle w (SymmetricProductSpace.mk (pt (-1)))
        (SymmetricProductSpace.mk (pt 1)) ↔
      n 0 - n 1 - n 2 + n 3 = 1 ∧ ∀ i, TwoChain.multiplicity (greatCircleChain n) (w i) = 0 := by
  classical
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h p => ?_⟩
  · rw [← alphaBoundary_one ho, h, count_one_sub_count_neg_one, if_pos rfl]
  · rw [count_one_sub_count_neg_one]
    split_ifs with h1 h2
    · rw [h1, alphaBoundary_one ho, h]
    · rw [h2, alphaBoundary_neg_one ho, h]
    · exact TwoChain.alphaBoundary_of_not_isCrossing _ fun hc =>
        (eq_one_or_neg_one_of_isCrossing hc).elim h1 h2

/-- The upper half disc is a domain from `-1` to `1`, and is none from `1` to `-1`. -/
theorem upperHalf_mem_domains (w : Fin 0 → OnePoint ℂ) :
    greatCircleChain ![1, 0, 0, 0] ∈ domains o realCircle unitCircle w
        (SymmetricProductSpace.mk (pt (-1))) (SymmetricProductSpace.mk (pt 1)) ∧
      greatCircleChain ![1, 0, 0, 0] ∉ domains o realCircle unitCircle w
        (SymmetricProductSpace.mk (pt 1)) (SymmetricProductSpace.mk (pt (-1))) := by
  refine ⟨(chain_mem_domains_iff ho w _).2 ⟨by simp, fun i => i.elim0⟩, fun h => ?_⟩
  classical
  have h1 := h.1 ((1 : ℂ) : OnePoint ℂ)
  have h2 := count_one_sub_count_neg_one ((1 : ℂ) : OnePoint ℂ)
  rw [alphaBoundary_one ho] at h1
  rw [if_pos rfl] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  omega

/-- With one basepoint, in the region `i`, the upper half disc is a domain from `-1` to `1` exactly
when the basepoint is not in it. -/
theorem upperHalf_mem_domains_iff (i : Fin 4) :
    greatCircleChain ![1, 0, 0, 0] ∈ domains o realCircle unitCircle
        (fun _ : Fin 1 => ((regionPoint i : ℂ) : OnePoint ℂ)) (SymmetricProductSpace.mk (pt (-1)))
        (SymmetricProductSpace.mk (pt 1)) ↔ i ≠ 0 := by
  rw [chain_mem_domains_iff ho]
  simp only [multiplicity_chain _ (regionPoint_mem i)]
  fin_cases i <;> simp

/-- The periodic domains: no end points at `1`, and zero at the basepoints. -/
theorem isPeriodicDomain_chain_iff {k : ℕ} (w : Fin k → OnePoint ℂ) (n : Fin 4 → ℤ) :
    TwoChain.IsPeriodicDomain w (greatCircleChain n) ↔
      n 0 - n 1 - n 2 + n 3 = 0 ∧ ∀ i, TwoChain.multiplicity (greatCircleChain n) (w i) = 0 := by
  have hmem : ∀ p ∈ intersectionPoints realCircle unitCircle,
      p = ((1 : ℂ) : OnePoint ℂ) ∨ p = ((-1 : ℂ) : OnePoint ℂ) := fun p hp => by
    rwa [intersectionPoints_greatCircles] at hp
  rw [TwoChain.isPeriodicDomain_iff_alphaBoundary (greatCircleChain n) (o := o) fun p hp => by
    rcases hmem p hp with rfl | rfl
    · exact ⟨_, isCrossingChart_greatCircles (Or.inl rfl),
        isPositiveChart_crossingChartAt ho one_ne_zero⟩
    · exact ⟨_, isCrossingChart_greatCircles (Or.inr rfl),
        isPositiveChart_crossingChartAt ho (by simp)⟩]
  refine and_congr_left fun _ => ⟨fun h => by rw [← alphaBoundary_one ho, h], fun h p => ?_⟩
  by_cases hc : IsCrossing realCircle unitCircle p
  · rcases hmem p (mem_intersectionPoints_of_isCrossing hc) with rfl | rfl
    · rw [alphaBoundary_one ho, h]
    · rw [alphaBoundary_neg_one ho, h, neg_zero]
  · exact TwoChain.alphaBoundary_of_not_isCrossing _ hc

omit ho in
/-- The unit disc is a periodic domain for the basepoint `2 i`, and not for `i / 2`. -/
theorem isPeriodicDomain_disc (i : Fin 4) :
    TwoChain.IsPeriodicDomain (fun _ : Fin 1 => ((regionPoint i : ℂ) : OnePoint ℂ))
      (greatCircleChain ![1, 1, 0, 0]) ↔ i = 2 ∨ i = 3 := by
  obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation (OnePoint ℂ)
  rw [isPeriodicDomain_chain_iff ho]
  simp only [multiplicity_chain _ (regionPoint_mem i)]
  fin_cases i <;> simp

omit ho in
/-- Without basepoints the whole sphere is a periodic domain, and a bigon is none. -/
theorem isPeriodicDomain_sphere (w : Fin 0 → OnePoint ℂ) :
    TwoChain.IsPeriodicDomain w (greatCircleChain fun _ => 1) ∧
      ¬ TwoChain.IsPeriodicDomain w (greatCircleChain ![1, 0, 0, 0]) := by
  obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation (OnePoint ℂ)
  rw [isPeriodicDomain_chain_iff ho, isPeriodicDomain_chain_iff ho]
  exact ⟨⟨by simp, fun i => i.elim0⟩, by simp⟩

omit ho in
/-- With a basepoint, here `i / 2`, the whole sphere is no periodic domain. -/
theorem not_isPeriodicDomain_sphere :
    ¬ TwoChain.IsPeriodicDomain (fun _ : Fin 1 => ((Complex.I / 2 : ℂ) : OnePoint ℂ))
      (greatCircleChain fun _ => 1) := by
  obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation (OnePoint ℂ)
  rw [isPeriodicDomain_chain_iff ho]
  rintro ⟨-, h⟩
  exact one_ne_zero ((multiplicity_chain (fun _ => 1) (regionPoint_mem 0)).symm.trans (h 0))

end Sphere

end Published3.HeegaardDiagram.TwoChainSanity

end
