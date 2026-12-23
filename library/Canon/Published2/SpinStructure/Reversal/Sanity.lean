/-
Tests for the spin structure of a manifold with the opposite orientation.
-/
import Canon.Lemmas.Links2.SpinStructure.NegatedVectors
import Canon.Lemmas.Links2.SpinStructure.VectorSpace
import Canon.Manifold.SpinStructure.Sanity
import Canon.Published2.OrientedFrames.Principal
import Canon.Published2.SpinStructure.Reversal

/-!
# Tests for spin structures and the opposite orientation

* the vectors of a frame with one vector negated;
* the value of the spin structure for the opposite orientation on a loop of frames; it does not
  depend on the vector that is negated;
* the spin structures for the two orientations correspond bijectively, compatibly with the first
  cohomology group; the correspondence is `Manifold.SpinStructureB.pullNeg`;
* on a vector space the spin structure for the opposite orientation is `1` on frames with constant
  vectors.
-/

namespace Published2.SpinStructure.ReversalSanity

open scoped Manifold
open Manifold Module Published2.OrientedFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- Value. The vectors of a frame whose `k`-th vector is negated. -/
theorem vec_negateVector (k i : Fin (finrank ℝ E)) (p : OrientedFrameBundle (-o)) :
    (negateVector k p).vec i = if i = k then -p.vec i else p.vec i :=
  OrientedFrameBundle.vec_negSingle _ k p i

/-- Property. Negating a vector leaves the point of the manifold. -/
theorem projection_negateVector (k : Fin (finrank ℝ E)) (p : OrientedFrameBundle (-o)) :
    projection o (negateVector k p) = projection (-o) p :=
  rfl

variable [ConnectedSpace M]

/-- Value. The spin structure for the opposite orientation takes on a closed curve of frames the
value of the spin structure on the closed curve with the `k`-th vectors negated. -/
theorem opposite_apply_loop (k : Fin (finrank ℝ E)) {p₀ : OrientedFrameBundle (-o)}
    (σ : SpinStructureB o (negateVector k p₀)) {γ : C(Circle, OrientedFrameBundle (-o))}
    {g : FundamentalGroup (OrientedFrameBundle (-o)) p₀}
    {g' : FundamentalGroup (OrientedFrameBundle o) (negateVector k p₀)}
    (hg : FundamentalGroup.RepresentsLoop g γ)
    (hg' : FundamentalGroup.RepresentsLoop g' ((negateVector k).comp γ)) :
    (opposite k σ).1 g = σ.1 g' :=
  FundamentalGroup.RepresentsLoop.map_eq σ.1 (hg.map (negateVector k)) hg'

/-- Link. It is the spin structure of `Manifold.SpinStructureB.pullNeg`. -/
theorem opposite_eq_pullNeg (k : Fin (finrank ℝ E)) {p₀ : OrientedFrameBundle (-o)}
    (σ : SpinStructureB o (negateVector k p₀)) :
    opposite k σ = SpinStructureB.pullNeg (fun x => (neg_neg (o.toFun x)).symm) k σ :=
  rfl

/-- Property. Negating another vector gives the same spin structure for the opposite orientation. -/
theorem opposite_transport (k k' : Fin (finrank ℝ E)) {p₀ : OrientedFrameBundle (-o)}
    (δ : Path (negateVector k p₀) (negateVector k' p₀)) (σ : SpinStructureB o (negateVector k p₀)) :
    opposite k' (SpinStructureB.transport δ σ) = opposite k σ := by
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop_self g
  refine FundamentalGroup.RepresentsLoop.map_eq σ.1
    ((FundamentalGroup.representsLoop_mulEquivOfPath_iff δ.symm).2 (hγ.map (negateVector k'))) ?_
  exact (hγ.map (negateVector k)).of_homotopic (homotopic_negSingle_comp _ k k' γ)

/-- Property. The spin structures for the two orientations correspond bijectively. -/
theorem bijective_opposite (k : Fin (finrank ℝ E)) (p₀ : OrientedFrameBundle (-o)) :
    Function.Bijective fun σ : SpinStructureB o (negateVector k p₀) => opposite k σ := by
  refine ⟨fun σ τ h => Subtype.ext (MonoidHom.ext fun g => ?_), fun τ =>
    ⟨SpinStructureB.pushNeg (fun x => (neg_neg (o.toFun x)).symm) (fun _ => rfl) k τ,
      Subtype.ext (MonoidHom.ext fun g => SpinStructureB.pushNeg_apply_map _ _ k τ g)⟩⟩
  obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective
    (OrientedFrameBundle.negSingleHomeomorph
    (fun x => (neg_neg (o.toFun x)).symm) (fun _ => rfl) k) p₀).2 g
  exact congrArg (fun ρ : SpinStructureB (-o) p₀ => ρ.1 g) h

/-- Property. A class of the first cohomology group that changes a spin structure changes the one
for the opposite orientation in the same way. -/
theorem opposite_twist (k : Fin (finrank ℝ E)) {p₀ : OrientedFrameBundle (-o)}
    (σ : SpinStructureB o (negateVector k p₀)) (α : FundamentalGroup M (projection (-o) p₀) →* ℤˣ) :
    opposite k (σ.twist α) = (opposite k σ).twist α :=
  Subtype.ext (MonoidHom.ext fun g => congrArg (fun x => σ.1 _ * α x)
    (FundamentalGroup.map_comp_apply OrientedFrameBundle.proj (negateVector k) p₀ g).symm)

/-- Example. On a vector space the spin structure for the opposite orientation is `1` on a closed
curve of frames with constant vectors. -/
theorem opposite_vectorSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : _root_.Orientation ℝ V (Fin (finrank ℝ V))} (k : Fin (finrank ℝ V))
    {p₀ q : OrientedFrameBundle (-Manifold.Orientation.ofModel 𝓘(ℝ, V) w)}
    (σ : SpinStructureB (Manifold.Orientation.ofModel 𝓘(ℝ, V) w) (negateVector k p₀))
    {γ : C(Circle, OrientedFrameBundle (-Manifold.Orientation.ofModel 𝓘(ℝ, V) w))}
    (hγ : ∀ z i, ((γ z).vec i : V) = q.vec i) {g} (hg : FundamentalGroup.RepresentsLoop g γ) :
    (opposite k σ).1 g = 1 := by
  have h1 : (negateVector k).comp γ = (constantFraming (negateVector k q)).comp
      ((projection _).comp γ) := ContinuousMap.ext fun z =>
    OrientedFrameBundle.ext_vec rfl fun i => by
      refine (vec_negateVector k i (γ z)).trans (Eq.trans ?_ (vec_negateVector k i q).symm)
      rw [hγ]
      rfl
  exact apply_constantFraming σ _ (h1 ▸ hg.map (negateVector k))

end Published2.SpinStructure.ReversalSanity
