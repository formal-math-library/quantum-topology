/-
Lower facets of finite point configurations with heights.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Affine
import Canon.Geometry.RegularTriangulation
import Mathlib.Data.Finset.Max

/-!
# Lower facets

For a finite configuration `A` with heights `h`, a lower facet is the contact set of an affine
function below the heights that spans the same affine subspace as `A`.  The subspace need not be
the whole space, so a face of a configuration is a configuration itself.  Facets are found by
tilting an affine function about its contact set, and the simplices among them are recognised by
the signs of the pairings of the heights with dependences.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.Regular

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {h : E → ℝ}

/-- The points of `A` at which the affine function `f` takes the height. -/
def contact (A : Finset E) (h : E → ℝ) (f : E →ᵃ[ℝ] ℝ) : Finset E :=
  A.filter fun p => f p = h p

/-- Membership in the contact set. -/
@[simp]
theorem mem_contact {f : E →ᵃ[ℝ] ℝ} {p : E} : p ∈ contact A h f ↔ p ∈ A ∧ f p = h p :=
  mem_filter

/-- The contact set lies in the configuration. -/
theorem contact_subset {f : E →ᵃ[ℝ] ℝ} : contact A h f ⊆ A :=
  filter_subset _ _

/-- A lower facet of `A` relative to its own affine span. -/
def IsFacet (A : Finset E) (h : E → ℝ) (G : Finset E) : Prop :=
  ∃ f : E →ᵃ[ℝ] ℝ, (∀ p ∈ A, f p ≤ h p) ∧ G = contact A h f ∧
    affineSpan ℝ (G : Set E) = affineSpan ℝ (A : Set E)

/-- Every facet is a simplex. -/
def IsSimplicial (A : Finset E) (h : E → ℝ) : Prop :=
  ∀ G, IsFacet A h G → AffineIndependent ℝ ((↑) : G → E)

/-- An affinely independent subset with the same affine span. -/
structure IsBasisIn (A G : Finset E) : Prop where
  subset : G ⊆ A
  indep : AffineIndependent ℝ ((↑) : G → E)
  span : affineSpan ℝ (G : Set E) = affineSpan ℝ (A : Set E)

/-- The pairing of heights with a weight on the points of `A`. -/
def pairing (A : Finset E) (h w : E → ℝ) : ℝ :=
  ∑ p ∈ A, w p * h p

/-- A facet lies in the configuration. -/
theorem IsFacet.subset {G : Finset E} (hG : IsFacet A h G) : G ⊆ A := by
  obtain ⟨f, -, rfl, -⟩ := hG
  exact contact_subset

/-- A facet has the affine span of the configuration. -/
theorem IsFacet.span {G : Finset E} (hG : IsFacet A h G) :
    affineSpan ℝ (G : Set E) = affineSpan ℝ (A : Set E) := by
  obtain ⟨f, -, -, hs⟩ := hG
  exact hs

/-- An independent facet is a basis in the configuration. -/
theorem IsFacet.isBasisIn {G : Finset E} (hG : IsFacet A h G)
    (hi : AffineIndependent ℝ ((↑) : G → E)) : IsBasisIn A G :=
  ⟨hG.subset, hi, hG.span⟩

/-- The pairing with a dependence depends only on the excess of the heights over an affine
function. -/
theorem pairing_eq_sum_sub {w : E → ℝ} (hw : IsDependence A w) (f : E →ᵃ[ℝ] ℝ) :
    pairing A h w = ∑ p ∈ A, w p * (h p - f p) := by
  simp only [mul_sub, sum_sub_distrib, hw.sum_mul_affine f, sub_zero, pairing]

/-- If the dependence lives on `G` and one more point, at which its weight is one, then its
pairing is the excess there over an affine function that takes the heights on `G`. -/
theorem pairing_eq_excess {G : Finset E} {q : E} {w : E → ℝ} (hG : G ⊆ A) (hq : q ∈ A)
    (hw : IsDependence (insert q G) w) (hwq : w q = 1) {f : E →ᵃ[ℝ] ℝ}
    (hf : ∀ p ∈ G, f p = h p) : pairing A h w = h q - f q := by
  rw [pairing_eq_sum_sub (hw.mono (insert_subset hq hG)) f, sum_eq_single q _ (by simp [hq])]
  · simp [hwq]
  · intro p _ hpq
    by_cases hp : p ∈ G
    · simp [hf p hp]
    · simp [hw.1 p (by simp [hpq, hp])]

/-- A dependence supported where an affine function takes the heights pairs to zero. -/
theorem pairing_eq_zero {G : Finset E} {w : E → ℝ} (hG : G ⊆ A) (hw : IsDependence G w)
    {f : E →ᵃ[ℝ] ℝ} (hf : ∀ p ∈ G, f p = h p) : pairing A h w = 0 := by
  rw [pairing_eq_sum_sub (hw.mono hG) f]
  refine sum_eq_zero fun p _ => ?_
  by_cases hp : p ∈ G
  · simp [hf p hp]
  · simp [hw.1 p hp]

/-- **Tilting.** An affine function below the heights is carried, without changing it on the
span of its contact set, to one whose contact set is a facet. -/
theorem exists_facet_superset (f : E →ᵃ[ℝ] ℝ) (hf : ∀ p ∈ A, f p ≤ h p) :
    ∃ f' : E →ᵃ[ℝ] ℝ, (∀ p ∈ A, f' p ≤ h p) ∧ IsFacet A h (contact A h f') ∧
      contact A h f ⊆ contact A h f' ∧ ∀ p ∈ contact A h f, f' p = f p := by
  induction hn : #(A \ contact A h f) using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  by_cases hA : ∀ p ∈ A, p ∈ affineSpan ℝ (contact A h f : Set E)
  · exact ⟨f, hf, ⟨f, hf, rfl, le_antisymm (affineSpan_mono ℝ (by simpa using contact_subset))
      (affineSpan_le.2 hA)⟩, Subset.rfl, fun p _ => rfl⟩
  push Not at hA
  obtain ⟨q, hqA, hq⟩ := hA
  obtain ⟨g, hg0, hgq⟩ := exists_affine_eq_one hq
  obtain ⟨r, hr, hmin⟩ := exists_min_image (A.filter fun p => 0 < g p)
    (fun p => (h p - f p) / g p) ⟨q, by simp [hqA, hgq]⟩
  rw [mem_filter] at hr
  set c := (h r - f r) / g r
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.2 (hf r hr.1)) hr.2.le
  have hle : ∀ p ∈ A, (f + c • g) p ≤ h p := fun p hp => by
    rcases le_or_gt (g p) 0 with hgp | hgp
    · have := mul_nonpos_of_nonneg_of_nonpos hc hgp
      simp; linarith [hf p hp]
    · have := (le_div_iff₀ hgp).1 (hmin p (by simp [hp, hgp]))
      simp; linarith
  have hsub : contact A h f ⊆ contact A h (f + c • g) := fun p hp => by
    have := hg0 p (mem_coe.2 hp)
    simp_all
  have hr' : r ∈ contact A h (f + c • g) := by
    have : c * g r = h r - f r := div_mul_cancel₀ _ hr.2.ne'
    simp [hr.1, this]
  have hrf : r ∉ contact A h f := fun hmem => hr.2.ne' (hg0 r (mem_coe.2 hmem))
  have hlt : #(A \ contact A h (f + c • g)) < n :=
    hn ▸ card_lt_card ((ssubset_iff_of_subset (sdiff_subset_sdiff Subset.rfl hsub)).2
      ⟨r, mem_sdiff.2 ⟨hr.1, hrf⟩, fun hmem => (mem_sdiff.1 hmem).2 hr'⟩)
  obtain ⟨f', h1, h2, h3, h4⟩ := ih _ hlt (f + c • g) hle rfl
  refine ⟨f', h1, h2, hsub.trans h3, fun p hp => ?_⟩
  rw [h4 p (hsub hp)]
  simp [hg0 p (mem_coe.2 hp)]

/-- Every configuration has a lower facet. -/
theorem exists_isFacet (A : Finset E) (h : E → ℝ) : ∃ G, IsFacet A h G := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, AffineMap.const ℝ E 0, by simp, rfl, rfl⟩
  obtain ⟨r, -, hmin⟩ := exists_min_image A h hA
  obtain ⟨f', -, h2, -, -⟩ := exists_facet_superset (AffineMap.const ℝ E (h r))
    (fun p hp => hmin p hp)
  exact ⟨_, h2⟩

/-- Two facets that share a spanning subset are equal. -/
theorem IsFacet.eq_of_span {F F' G : Finset E} (hF : IsFacet A h F) (hF' : IsFacet A h F')
    (hG : G ⊆ F) (hG' : G ⊆ F') (hspan : affineSpan ℝ (G : Set E) = affineSpan ℝ (A : Set E)) :
    F = F' := by
  obtain ⟨f, -, rfl, -⟩ := hF
  obtain ⟨f', -, rfl, -⟩ := hF'
  ext p
  simp only [mem_contact]
  refine and_congr_right fun hp => ?_
  rw [eqOn_affineSpan (g := f') (fun q hq =>
      (mem_contact.1 (hG hq)).2.trans (mem_contact.1 (hG' hq)).2.symm)
    (hspan ▸ subset_affineSpan ℝ _ (mem_coe.2 hp))]

/-- The dependence, of weight one at `p`, of `p` and a basis `G`. -/
def basisDependence (G : Finset E) (p : E) : E → ℝ :=
  Classical.epsilon fun w => IsDependence (insert p G) w ∧ w p = 1

/-- The dependence of a point and a basis, with weight one at the point. -/
theorem IsBasisIn.basisDependence_spec {G : Finset E} (hG : IsBasisIn A G) {p : E} (hp : p ∈ A)
    (hpG : p ∉ G) :
    IsDependence (insert p G) (basisDependence G p) ∧ basisDependence G p p = 1 :=
  Classical.epsilon_spec <| exists_dependence_of_mem_affineSpan
    (hG.span ▸ subset_affineSpan ℝ _ (mem_coe.2 hp)) hpG

/-- A basis is a facet exactly when its dependences pair positively with the heights. -/
theorem IsBasisIn.isFacet_iff {G : Finset E} (hG : IsBasisIn A G) :
    IsFacet A h G ↔ ∀ p ∈ A, p ∉ G → 0 < pairing A h (basisDependence G p) := by
  constructor
  · rintro ⟨f, hf, he, -⟩ p hp hpG
    obtain ⟨hw, hwp⟩ := hG.basisDependence_spec hp hpG
    rw [pairing_eq_excess hG.subset hp hw hwp (f := f) fun q hq =>
      (mem_contact.1 (he ▸ hq)).2, sub_pos]
    exact lt_of_le_of_ne (hf p hp) fun e => hpG (he ▸ mem_contact.2 ⟨hp, e⟩)
  · intro hpos
    obtain ⟨f, hf⟩ := exists_affine_eqOn hG.indep h
    have key : ∀ p ∈ A, p ∉ G → f p < h p := fun p hp hpG => by
      obtain ⟨hw, hwp⟩ := hG.basisDependence_spec hp hpG
      have := hpos p hp hpG
      rwa [pairing_eq_excess hG.subset hp hw hwp hf, sub_pos] at this
    refine ⟨f, fun p hp => ?_, ?_, hG.span⟩
    · by_cases hpG : p ∈ G
      · exact (hf p hpG).le
      · exact (key p hp hpG).le
    · ext p
      refine ⟨fun hp => mem_contact.2 ⟨hG.subset hp, hf p hp⟩, fun hp => ?_⟩
      rw [mem_contact] at hp
      by_contra hpG
      exact (key p hp.1 hpG).ne hp.2

/-- These facets are the lower facets of `Geometry.IsLowerFacet`. -/
theorem isLowerFacet_iff {F : Set E} :
    Geometry.IsLowerFacet (A : Set E) h F ↔ ∃ G : Finset E, (G : Set E) = F ∧ IsFacet A h G := by
  constructor
  · rintro ⟨f, hle, rfl, hs⟩
    have e : (contact A h f : Set E) = {p ∈ (A : Set E) | f p = h p} := by ext p; simp
    exact ⟨contact A h f, e, f, hle, rfl, by rw [e, hs]⟩
  · rintro ⟨G, rfl, f, hle, rfl, hs⟩
    exact ⟨f, hle, by ext p; simp, hs⟩

/-- Simplicial heights give a regular triangulation. -/
theorem IsSimplicial.isRegularTriangulation (hh : IsSimplicial A h) :
    Geometry.IsRegularTriangulation (A : Set E) ((↑) '' {G : Finset E | IsFacet A h G}) := by
  refine ⟨A.finite_toSet, h, fun F hF => ?_, ?_⟩
  · obtain ⟨G, rfl, hG⟩ := isLowerFacet_iff.1 hF
    exact hh G hG
  · ext F
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact isLowerFacet_iff.2 ⟨G, rfl, hG⟩
    · intro hF
      obtain ⟨G, rfl, hG⟩ := isLowerFacet_iff.1 hF
      exact ⟨G, hG, rfl⟩

/-- Every regular triangulation comes from simplicial heights. -/
theorem exists_isSimplicial_of_isRegularTriangulation
    {R : Set (Set E)} (hR : Geometry.IsRegularTriangulation (A : Set E) R) :
    ∃ h, IsSimplicial A h ∧ R = (↑) '' {G : Finset E | IsFacet A h G} := by
  obtain ⟨-, h, hs, rfl⟩ := hR
  refine ⟨h, fun G hG => hs _ (isLowerFacet_iff.2 ⟨G, rfl, hG⟩), ?_⟩
  ext F
  constructor
  · intro hF
    obtain ⟨G, rfl, hG⟩ := isLowerFacet_iff.1 hF
    exact ⟨G, hG, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    exact isLowerFacet_iff.2 ⟨G, rfl, hG⟩

end SpineCalculus.Regular

end
