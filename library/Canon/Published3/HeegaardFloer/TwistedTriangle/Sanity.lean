/-
Tests for the triangle maps with twisted coefficients.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.Links3.HeegaardFloer.QuarterTriangle
import Canon.Published3.HeegaardFloer.TwistedTriangle
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-!
# Tests for `Published3.twistedTriangleCount` and `Published3.twistedTriangleMap`

* For `t = 1`, and when the second point is the basepoint, the twisted count is the untwisted one.
* The quarter disc in the plane, a triangle with straight edges on the axes and a round edge, is
  counted as `t` when the second point lies inside and the basepoint outside, and as `t⁻¹` when they
  are exchanged.
* The map of this triple for a corner `e • [y, k]`, on the generator `[x, i]`.
-/

noncomputable section

namespace Published3

namespace TwistedTriangleTest

open Complex FloerAnalysis HeegaardFloer Metric Set
open FloerAnalysis.QuarterDisc FloerAnalysis.TriangleModel HeegaardFloer.ModelDisk
open HeegaardFloer.PlaneModel QuarterTriangle
open scoped Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {t : Rˣ} {a b c : Fin d → Set S} {z w : S}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {x y v : SymmetricProductSpace S d} {n : ℤ}

/-! ### The untwisted count -/

/-- The triangles that the count at level difference `n` runs over. -/
def triangles (a b c : Fin d → Set S) (z : S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y v : SymmetricProductSpace S d) (n : ℤ) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
  {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
    (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
    u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ}

/-- When all weights are one, the twisted count is the number of the triangles. -/
theorem twistedTriangleCount_of_weight (hfin : (triangles a b c z J x y v n).Finite)
    (h : ∀ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) →
        ∃ k, (∀ m, IsTriangleMultiplicity w ψ m ↔ m = n + k) ∧ t ^ k = 1) :
    twistedTriangleCount t a b c z w J x y v n =
      triangleLevelCount a b c z J x y v n • (1 : R) := by
  set F : Set (TriangleClass (torus a) (torus b) (torus c) x y v) :=
    {ψ | (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
      (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
        (triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).Nonempty} with hF
  have hU : (⋃ ψ ∈ F, triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ) = triangles a b c z J x y v n := by
    ext u
    simp only [mem_iUnion, exists_prop, triangles, mem_ofPred_eq, hF]
    exact exists_congr fun ψ => ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.1, u, h.2.2⟩, h.2.2⟩⟩
  have hdis : ∀ ψ ψ' : TriangleClass (torus a) (torus b) (torus c) x y v, ∀ u,
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ → u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ' →
        ψ = ψ' := by
    rintro ψ ψ' u ⟨_, rfl, -⟩ ⟨_, rfl, -⟩
    rfl
  have hsub : ∀ ψ ∈ F, triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ ⊆ triangles a b c z J x y v n :=
    fun ψ hψ u hu => ⟨ψ, hψ.1, hψ.2.1, hu⟩
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) := ⟨.const _ x⟩
  have hFfin : F.Finite := by
    choose! f hf using fun ψ (hψ : ψ ∈ F) => hψ.2.2
    refine Set.Finite.of_finite_image (f := f) (hfin.subset ?_) fun ψ hψ ψ' hψ' he => ?_
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact hsub ψ hψ (hf ψ hψ)
    · exact hdis _ _ _ (hf ψ hψ) (he ▸ hf ψ' hψ')
  have h1 : triangleLevelCount a b c z J x y v n =
      ((∑ᶠ ψ ∈ F, (triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).ncard : ℕ) : ZMod 2) := by
    rw [← Set.Finite.ncard_biUnion hFfin (fun ψ hψ => hfin.subset (hsub ψ hψ))
      (fun ψ _ ψ' _ hne => Set.disjoint_left.2 fun u hu hu' => hne (hdis _ _ _ hu hu')), hU]
    rfl
  choose! k hk using h
  rw [h1, twistedTriangleCount]
  let f : TriangleClass (torus a) (torus b) (torus c) x y v × ℤ → R := fun p =>
    ((triangleModuli 𝓘(ℝ, Fin d → ℂ) J p.1).ncard : ZMod 2) • ((t ^ p.2 : Rˣ) : R)
  let g : ℕ →+ R := ((smulAddHom (ZMod 2) R).flip 1).comp (Nat.castAddMonoidHom (ZMod 2))
  have hfg : ∀ ψ ∈ F, f (ψ, k ψ) = g (triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ).ncard := fun ψ hψ => by
    simp only [f, (hk ψ hψ.2.1).2, Units.val_one]
    rfl
  refine Eq.trans ?_ ((finsum_mem_congr rfl hfg).trans (g.map_finsum_mem _ hFfin).symm)
  rw [← finsum_mem_image (f := f) (g := fun ψ => (ψ, k ψ)) fun _ _ _ _ he => congrArg Prod.fst he]
  refine finsum_mem_inter_support_eq' f _ _ fun p hp => ⟨fun h => ?_, ?_⟩
  · have hne : (triangleModuli 𝓘(ℝ, Fin d → ℂ) J p.1).Nonempty := by
      by_contra h0
      refine hp ?_
      simp only [f, Set.not_nonempty_iff_eq_empty.1 h0, Set.ncard_empty, Nat.cast_zero, zero_smul]
    refine ⟨p.1, ⟨h.1, h.2.1, hne⟩, Prod.ext rfl ?_⟩
    have h2 := ((hk p.1 h.2.1).1 (n + p.2)).1 ((h.2.2 _).2 rfl)
    exact (add_left_cancel h2).symm
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨hψ.1, hψ.2.1, (hk ψ hψ.2.1).1⟩

/-- For `t = 1` the twisted count is the untwisted one. -/
theorem twistedTriangleCount_one (hfin : (triangles a b c z J x y v n).Finite)
    (ha : ∀ k, w ∉ a k) (hb : ∀ k, w ∉ b k) (hc : ∀ k, w ∉ c k) :
    twistedTriangleCount (1 : Rˣ) a b c z w J x y v n =
      triangleLevelCount a b c z J x y v n • (1 : R) :=
  twistedTriangleCount_of_weight hfin fun ψ _ => by
    obtain ⟨m, hm, hu⟩ := existsUnique_isTriangleMultiplicity ha hb hc ψ
    refine ⟨m - n, fun l => ⟨fun h => ?_, fun h => ?_⟩, one_zpow _⟩
    · rw [hu l h, add_sub_cancel]
    · rwa [h, add_sub_cancel]

/-- When the second point is the basepoint, the twisted count is the untwisted one. -/
theorem twistedTriangleCount_self (hfin : (triangles a b c z J x y v n).Finite) :
    twistedTriangleCount t a b c z z J x y v n =
      triangleLevelCount a b c z J x y v n • (1 : R) :=
  twistedTriangleCount_of_weight hfin fun ψ h => ⟨0, by simpa only [add_zero] using h, zpow_zero t⟩

/-! ### The quarter disc -/

/-- Let the class of the triangle on the quarter disc have the multiplicity `p` at the basepoint and
`q` at the second point.  Then the triangle has the weight `t ^ (q - p)`. -/
theorem twistedTriangleCount_quarter {z w : ℂ} {p q : ℤ} {ψ : Class}
    (hμ : ∀ μ, IsTriangleIndex (single realArc) (single imagArc) (single roundArc) ψ μ ↔ μ = 0)
    (hone : (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ).ncard = 1)
    (hzero : ∀ φ : Class, φ ≠ ψ → (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily φ).ncard = 0)
    (hz : ∀ n, IsTriangleMultiplicity z ψ n ↔ n = p)
    (hw : ∀ n, IsTriangleMultiplicity w ψ n ↔ n = q) (n : ℤ) :
    twistedTriangleCount t (single realArc) (single imagArc) (single roundArc) z w complexFamily
      (pt 0) (pt I) (pt 1) n = if n = p then ((t ^ (q - p) : Rˣ) : R) else 0 := by
  rw [twistedTriangleCount]
  split_ifs with hn
  · subst hn
    refine (finsum_mem_inter_support_eq' _ _ {(ψ, q - n)} fun r hr => ⟨fun h => ?_, ?_⟩).trans ?_
    · have hr1 : r.1 = ψ := by
        by_contra h0
        refine hr ?_
        simp only [hzero r.1 h0, Nat.cast_zero, zero_smul]
      exact Prod.ext hr1 (eq_sub_of_add_eq' ((hw (n + r.2)).1 (hr1 ▸ (h.2.2 _).2 rfl)))
    · rintro rfl
      exact ⟨hμ, hz, fun m => by rw [hw, add_sub_cancel]⟩
    · rw [finsum_mem_singleton, hone, Nat.cast_one, one_smul]
  · refine finsum_mem_of_eqOn_zero fun r hr => ?_
    rw [hzero r.1 fun h => hn ((hz n).1 (h ▸ (hr.2.1 n).2 rfl)), Nat.cast_zero, zero_smul,
      Pi.zero_apply]

/-- With the basepoint outside the quarter disc and the second point inside, the triangle has the
weight `t`. -/
theorem twistedTriangleCount_outside_inside {z w : ℂ} (hz : z ∈ outside) (hw : w ∈ openQuarter)
    (n : ℤ) :
    twistedTriangleCount t (single realArc) (single imagArc) (single roundArc) z w complexFamily
      (pt 0) (pt I) (pt 1) n = if n = 0 then (t : R) else 0 := by
  obtain ⟨ψ, hμ, hout, hin, hone, hzero⟩ := exists_class
  rw [twistedTriangleCount_quarter hμ hone hzero (hout z hz) (hin w hw), sub_zero, zpow_one]

/-- With the basepoint inside and the second point outside, it has the weight `t⁻¹`, at the level
difference one. -/
theorem twistedTriangleCount_inside_outside {z w : ℂ} (hz : z ∈ openQuarter) (hw : w ∈ outside)
    (n : ℤ) :
    twistedTriangleCount t (single realArc) (single imagArc) (single roundArc) z w complexFamily
      (pt 0) (pt I) (pt 1) n = if n = 1 then ((t⁻¹ : Rˣ) : R) else 0 := by
  obtain ⟨ψ, hμ, hout, hin, hone, hzero⟩ := exists_class
  rw [twistedTriangleCount_quarter hμ hone hzero (hin z hz) (hout w hw), zero_sub, zpow_neg_one]

open LaurentPolynomial in
/-- Over the Laurent polynomials with two elements as coefficients, the triangle of a basepoint
outside and a second point inside is counted as the variable. -/
theorem twistedTriangleCount_T (t : (ZMod 2)[T;T⁻¹]ˣ) (ht : (t : (ZMod 2)[T;T⁻¹]) = T 1) :
    twistedTriangleCount t (single realArc) (single imagArc) (single roundArc) (-1 - I)
      (1 / 4 + 1 / 4 * I) complexFamily (pt 0) (pt I) (pt 1) 0 = T 1 := by
  rw [twistedTriangleCount_outside_inside neg_one_sub_I_mem quarter_mem, if_pos rfl, ht]

/-- The twisted triangle map of the quarter disc, with the basepoint inside and the second point
outside, lowers the level by one, changes it by the level of the corner and multiplies with `t⁻¹`
and with the coefficient of the corner. -/
theorem twistedTriangleMap_quarter {z w : ℂ} (hz : z ∈ openQuarter) (hw : w ∈ outside) (e : R)
    (k : ↥(Set.Iic (0 : ℤ))) (i : ℤ) :
    twistedTriangleMap t (single realArc) (single imagArc) (single roundArc) z w complexFamily
        (Finsupp.single (cornerI, k) e) univ (Finsupp.single (cornerZero, ⟨i, mem_univ i⟩) 1) =
      Finsupp.single (cornerOne, ⟨i + k - 1, mem_univ _⟩) (e * ((t⁻¹ : Rˣ) : R)) := by
  have hc : ∀ j : ℤ, (Finsupp.single (cornerI, k) e).sum (fun q e => e * twistedTriangleCount t
      (single realArc) (single imagArc) (single roundArc) z w complexFamily cornerZero.1 q.1.1
        cornerOne.1 (i - j + (q.2 : ℤ))) = if j = i + k - 1 then e * ((t⁻¹ : Rˣ) : R) else 0 := by
    intro j
    rw [Finsupp.sum_single_index (zero_mul _)]
    change e * twistedTriangleCount t _ _ _ z w complexFamily (pt 0) (pt I) (pt 1) _ = _
    rw [twistedTriangleCount_inside_outside hz hw, mul_ite, mul_zero]
    exact if_congr (by constructor <;> intro h <;> linarith) rfl rfl
  rw [twistedTriangleMap, levelMap, Finsupp.linearCombination_single, one_smul,
    finsum_eq_single _ (cornerOne, ⟨i + k - 1, mem_univ _⟩) fun q hq => ?_]
  · exact congrArg _ ((hc _).trans (if_pos rfl))
  · obtain ⟨v, j, hj⟩ := q
    obtain rfl := eq_cornerOne v
    refine (congrArg _ ((hc j).trans (if_neg fun h => hq ?_))).trans (Finsupp.single_zero _)
    simp only [h]

/-- With a corner at the level `-1` the triangle through the basepoint lowers the level by two. -/
theorem twistedTriangleMap_level :
    twistedTriangleMap (1 : (ZMod 2)ˣ) (single realArc) (single imagArc) (single roundArc)
        (1 / 4 + 1 / 4 * I) (-1 - I) complexFamily
        (Finsupp.single (cornerI, ⟨-1, by simp⟩) 1) univ
        (Finsupp.single (cornerZero, ⟨0, mem_univ _⟩) 1) =
      Finsupp.single (cornerOne, ⟨-2, mem_univ _⟩) 1 := by
  rw [twistedTriangleMap_quarter quarter_mem neg_one_sub_I_mem, inv_one, Units.val_one, mul_one]
  rfl

end TwistedTriangleTest

end Published3

end
