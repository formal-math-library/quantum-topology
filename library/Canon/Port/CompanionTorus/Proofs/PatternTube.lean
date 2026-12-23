import Canon.Lemmas.Port.Knot.CompanionTorus.NestedTubes
import Canon.Lemmas.Port.Manifold.Smoothing.Straightening
import Canon.Port.CompanionTorus.Proofs.BoundaryBijective
import Canon.Port.CompanionTorus.Statements

/-!
# A pattern tube cobounds a product: proof

The proof is that of the ported lemma.
-/

open Function Metric Set Topology
open scoped Manifold ContDiff unitInterval

namespace Port

-- the imports of the proof put another path to the norm of `ℂ` first; the statement's is kept
attribute [local instance 10000] NormedField.toNormedCommRing
attribute [local instance 10001] Real.normedCommRing
attribute [local instance 10002] chartedSpaceSelf

/-- A pattern tube that is bijective on fundamental groups cobounds a product.

Route: Waldhausen's product theorem for torus regions with bijective fundamental groups
(Hempel, Theorem 10.2) is the ported `Port.exists_product_of_bijective`; the straightening of
handles is `Port.Smoothing.handleStraightens`. -/
theorem exists_product_pattern_tube_proved (f : Circle × ℂ → Circle × ℂ)
    (hf : IsOpenEmbedding f)
    (hsmooth : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ f)
    (himm : ∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) f p))
    (hrange : range f ⊆ univ ×ˢ ball 0 1)
    (ι : C(Circle × Circle,
      ((univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ {0}) : Set (Circle × ℂ))))
    (hι : ∀ x, (ι x : Circle × ℂ) = (x.1, (x.2 : ℂ)))
    (hπ : ∀ x, Bijective (FundamentalGroup.map ι x)) :
    ∃ h : (Circle × Circle) × I → Circle × ℂ,
      IsClosedEmbedding h ∧
      (∀ x, h (x, 0) = (x.1, (x.2 : ℂ))) ∧
      (∀ x, h (x, 1) ∈ f '' (univ ×ˢ sphere 0 1)) ∧
      range h = (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1) := by
  obtain ⟨ι₀, hι₀, hπ₀⟩ := exists_boundary_bijective_solidTorus hι hπ
  obtain ⟨h, hh, h0, h1, hr⟩ := exists_product_of_bijective Smoothing.handleStraightens hf hsmooth
    himm (fun p => mem_ball_zero_iff.1 (hrange (mem_range_self p)).2) hι₀ hπ₀
  let c : SolidTorus → Circle × ℂ := fun p => (p.1, (p.2 : ℂ))
  have hc : IsClosedEmbedding c :=
    IsClosedEmbedding.id.prodMap isClosed_closedBall.isClosedEmbedding_subtypeVal
  refine ⟨c ∘ h, hc.comp hh, fun x => congrArg c (h0 x), h1, ?_⟩
  rw [range_comp, hr]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨mem_univ _, p.2.2⟩, hp⟩
  · rintro ⟨⟨-, hq⟩, hq'⟩
    exact ⟨(q.1, ⟨q.2, hq⟩), hq', rfl⟩

end Port
