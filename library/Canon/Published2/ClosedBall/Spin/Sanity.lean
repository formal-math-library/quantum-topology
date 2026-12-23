/-
Tests for the spin structure of the closed unit ball.
-/
import Canon.Published2.ClosedBall.Spin
import Canon.Published2.SpinStructure.Framing.Sanity

/-!
# Tests for the spin structure of the closed unit ball

It is the only spin structure of the ball, and the inclusion of the ball into `ℝⁿ` preserves spin
structures.  It is `1` on closed curves of frames with constant vectors, and `-1` if the vectors
turn once around in a plane, such as the normal and the tangent vectors along the boundary of the
disc.
-/

namespace Published2.ClosedBall.SpinSanity

open scoped Manifold
open Manifold Module Published2.OrientedFrames SpinStructure

variable {n : ℕ} [NeZero n] {p₀ : OrientedFrameBundle (ClosedBall.orientation n)}

/-- Uniqueness. The closed unit ball has no other spin structure. -/
theorem eq_spinStructure (σ : SpinStructureB (ClosedBall.orientation n) p₀) :
    σ = spinStructure p₀ := by
  have : ContractibleSpace (ClosedBall n) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace ⟨0, by simp⟩
  have : Subsingleton (Abelianization
      (FundamentalGroup (ClosedBall n) (OrientedFrameBundle.proj p₀))) :=
    QuotientGroup.mk_surjective.subsingleton
  have := SpinStructureB.subsingleton_of_subsingleton_abelianization (p₀ := p₀)
  exact Subsingleton.elim _ _

/-- Property. The inclusion into `ℝⁿ` preserves spin structures. -/
theorem isSpinPreservingOn_val (τ : SpinStructureB (Manifold.Orientation.euclidean n)
    (differential preserves_val (isSmoothDomain.contMDiff.of_le (by simp)) rfl p₀)) :
    IsSpinPreservingOn (spinStructure p₀) τ val Set.univ := by
  have h : spinStructure p₀ = pullback _ _ rfl τ := FramingSanity.ofImmersion_eq_pullback _ _ _ τ
  rw [h]
  exact PullbackSanity.isSpinPreservingOn_pullback _ _ τ _

/-- Value. The spin structure is `1` on closed curves of frames whose vectors are constant in
`ℝⁿ`. -/
theorem spinStructure_apply_constant {q : OrientedFrameBundle (Manifold.Orientation.euclidean n)}
    {γ : C(Circle, OrientedFrameBundle (ClosedBall.orientation n))}
    (hγ : ∀ z i, ((differential preserves_val (isSmoothDomain.contMDiff.of_le (by simp)) rfl
      (γ z)).vec i : EuclideanSpace ℝ (Fin n)) = q.vec i)
    {g : FundamentalGroup (OrientedFrameBundle (ClosedBall.orientation n)) p₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) : (spinStructure p₀).1 g = 1 :=
  FramingSanity.ofImmersion_apply _ _ _ hγ hg

/-- Value. The spin structure is `-1` on closed curves of frames whose vectors in `ℝⁿ` turn once
around in a plane. -/
theorem spinStructure_apply_turned {q : OrientedFrameBundle (Manifold.Orientation.euclidean n)}
    {i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))} (h : i ≠ j)
    {γ : C(Circle, OrientedFrameBundle (ClosedBall.orientation n))}
    (hγ : ∀ z k, ((differential preserves_val (isSmoothDomain.contMDiff.of_le (by simp)) rfl
      (γ z)).vec k : EuclideanSpace ℝ (Fin n)) =
        (OrientedFrameBundle.rotationLoop q i j h z).vec k)
    {g : FundamentalGroup (OrientedFrameBundle (ClosedBall.orientation n)) p₀}
    (hg : FundamentalGroup.RepresentsLoop g γ) : (spinStructure p₀).1 g = -1 := by
  let d := differential (o' := Manifold.Orientation.euclidean n) (preserves_val (n := n))
    (isSmoothDomain.contMDiff.of_le (by simp)) rfl
  obtain ⟨τ, -, -⟩ := existsUnique_vectorSpace (d p₀)
  have h1 : spinStructure p₀ = pullback _ _ rfl τ := FramingSanity.ofImmersion_eq_pullback _ _ _ τ
  rw [h1]
  exact framing_apply_turned (s := constantFraming q) (fun _ => rfl)
    (fun _ _ hg' => apply_constantFraming τ _ hg') h ((projection _).comp (d.comp γ))
    (fun z => OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun k => hγ z k) (hg.map d)

end Published2.ClosedBall.SpinSanity
