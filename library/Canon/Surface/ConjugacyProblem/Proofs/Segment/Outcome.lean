/-
Short loops keep lifts of the multicurve.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Segment.LoopClass

/-!
# Short loops

Curves `C`, a weighted family of curves and a set `K` are given.  Suppose that every simple
closed curve off `C`, in the part of the complement of a curve `c`, which is homotopic to a loop
of weight less than `σ`, is null-homotopic or homotopic up to direction to a curve missing `K`, as
the curves of `C` are when they miss `K`.  Then the deck transformation along a loop of such
weight through `c` without double points is trivial or keeps a preconnected set over the
complement of `K`, namely a lift of such a curve.

## Main results

* `NormalSurfaces.Conjugacy.arcWeight`, `NormalSurfaces.Conjugacy.IsShortBoundOff`.
* `NormalSurfaces.Conjugacy.exists_invariant_set_of_short`: the invariant set.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι κ : Type} [Fintype ι]

/-- The weighted number of the times of a set at which a map is on the curves of a family. -/
def arcWeight (a : ι → SimpleClosedCurve (𝓡 2) F) (w : ι → ℕ) (ψ : ℝ → F) (S : Set ℝ) : ℕ∞ :=
  ∑ i, (w i : ℕ∞) * (S ∩ ψ ⁻¹' (a i).range).encard

/-- A curve off `C`, in the part of `c`, which is homotopic to a loop of weight less than `σ` is
null-homotopic or homotopic up to direction to a curve missing `K`. -/
def IsShortBoundOff (a : ι → SimpleClosedCurve (𝓡 2) F) (w : ι → ℕ)
    (C : κ → SimpleClosedCurve (𝓡 2) F) (c : SimpleClosedCurve (𝓡 2) F) (K : Set F) (σ : ℕ∞) :
    Prop :=
  ∀ s : SimpleClosedCurve (𝓡 2) F, (∀ j, Disjoint s.range (C j).range) →
    (∃ x ∈ s.range, ∃ y ∈ c.range, JoinedIn (⋃ j, (C j).range)ᶜ x y) →
      ∀ φ, LoopHomotopic s.toFun φ → arcWeight a w φ (Ico 0 1) < σ →
        (∃ z, LoopHomotopic s.toFun fun _ => z) ∨ ∃ y, s.IsHomotopicTo y ∧ Disjoint y.range K

/-- The weight of a map whose times in each curve of the family are at most those of two arcs. -/
theorem arcWeight_le {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ} {f g h : ℝ → F}
    {S I J : Set ℝ} (hle : ∀ i, (S ∩ f ⁻¹' (a i).range).encard ≤
      (I ∩ g ⁻¹' (a i).range).encard + (J ∩ h ⁻¹' (a i).range).encard) :
    arcWeight a w f S ≤ arcWeight a w g I + arcWeight a w h J := by
  rw [arcWeight, arcWeight, arcWeight, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [← mul_add]; gcongr; exact hle i

/-- A smaller set of times has at most the weight. -/
theorem arcWeight_mono {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ} {f : ℝ → F} {S T : Set ℝ}
    (h : S ⊆ T) : arcWeight a w f S ≤ arcWeight a w f T :=
  Finset.sum_le_sum fun _ _ =>
    mul_le_mul_right (encard_le_encard (inter_subset_inter_left _ h)) _

variable [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [Finite κ] {E : Type}
  [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → F}

/-- **Short loops.**  The deck transformation along a loop homotopic to a short loop without
double points is trivial or keeps a preconnected set over the complement of `K`. -/
theorem exists_invariant_set_of_short {a : ι → SimpleClosedCurve (𝓡 2) F} {w : ι → ℕ}
    {C : κ → SimpleClosedCurve (𝓡 2) F} {c : SimpleClosedCurve (𝓡 2) F} {σ : ℕ∞} {K : Set F}
    (hshort : IsShortBoundOff a w C c K σ) (hp : IsCoveringMap p) {ψ φ : ℝ → F}
    (hψφ : LoopHomotopic ψ φ) (hφ : Continuous φ) (hφp : Periodic φ 1)
    (hφi : ∀ s t, φ s = φ t → ∃ n : ℤ, t = s + n) (hφC : ∀ j t, φ t ∉ (C j).range)
    (hφ₀ : φ 0 ∈ c.range) (hwt : arcWeight a w φ (Ico 0 1) < σ) {δ : C(ℝ, E)}
    {g : deckTransformations p} (hδ : ∀ t, p (δ t) = ψ t) (hg : ∀ t, δ (t + 1) = g • δ t) :
    g = 1 ∨ ∃ (Z : Set E) (z : E), IsPreconnected Z ∧ z ∈ Z ∧
      (∀ x ∈ Z, p x ∉ K) ∧ ∀ k : ℤ, ∀ x ∈ Z, g ^ k • x ∈ Z := by
  obtain ⟨s, ε, hε, hsφ, hsC, x, hx, hjoin⟩ := exists_smooth_of_injective_mod hφ hφp hφi
    (isClosed_iUnion_of_finite fun j => (C j).isCompact_range.isClosed)
    (fun t h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hφC j t hj)
  have hψs : LoopHomotopic ψ fun t => s.toFun (ε * t) := by
    refine hψφ.trans ?_
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    simpa only [← mul_assoc, hεε, one_mul] using (hsφ.comp_mul hε).symm
  have hwt' : arcWeight a w (fun t => φ (ε * t)) (Ico 0 1) < σ :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
      mul_le_mul_right (encard_preimage_comp_mul hφp hε _) _) hwt
  rcases hshort s (fun j => hsC.mono_right (subset_iUnion (fun j => (C j).range) j))
    ⟨x, hx, _, hφ₀, hjoin⟩ _ hsφ hwt' with ⟨z, hz⟩ | ⟨y, ⟨ε', hε', hsj⟩, hyK⟩
  · left
    obtain ⟨L, hL, hLg⟩ := exists_lift_of_loopHomotopic hp hδ hg (γ := fun _ => z) (ε := 1)
      (hψs.trans (hz.comp_mul hε))
    have hconst : ∀ t, L t = L 0 := congrFun (hp.eq_of_comp_eq L.continuous continuous_const
      (funext fun t => show p (L t) = p (L 0) by rw [hL, hL]) 0 rfl)
    have hfix : g • L 0 = L 0 := by rw [← hLg, hconst]
    exact Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq g.1.continuous continuous_id
      (funext fun y => g.2 y) (L 0) hfix)))
  · right
    obtain ⟨L, hL, hLg⟩ := exists_lift_of_loopHomotopic hp hδ hg (γ := y.toFun) (ε := ε' * ε)
      (by simpa only [mul_assoc] using hψs.trans (hsj.comp_mul hε))
    refine ⟨range L, L 0, isPreconnected_range L.continuous, mem_range_self 0,
      forall_mem_range.2 fun t => disjoint_left.1 hyK ((hL t).symm ▸ mem_range_self _),
      fun k => forall_mem_range.2 fun t => ?_⟩
    rw [← deckTransformations_apply_add_int g hLg]
    exact mem_range_self _

end NormalSurfaces.Conjugacy

end
