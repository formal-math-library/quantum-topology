/-
Tests for the slab between two regular levels.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.MorseExistence
import Canon.Lemmas.Links2.Bordism.SlabEnds
import Canon.Published2.BordismSlab

/-!
# Tests for the slab between two regular levels

* The incoming end of a slab is the level set `f = a`, the outgoing end is the level set `f = b`.
* A Morse function adapted to a bordism has a slab between any two regular levels.
* A bordism is the slab between the extreme values of a function that has unit speed on its collars.
  So every two-dimensional bordism is the slab between the levels `0` and `1` of a Morse function.
* An adapted Morse function has collars that climb and collars that descend from any regular level.
* The collars of a slab climb and descend.  A collar that descends does not climb.
* A slab with an incoming end is no slab of the function `2 * f`, whose speed on the collars is `2`.
-/

namespace Published2.BordismSlabSanity

open BordismB Bordism BordismSlab Function Set Topology
open scoped Manifold ContDiff

section General

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
  {A B : ClosedOrientedManifold m} {f : X → ℝ} {a b : ℝ} {P : OrientedPiece o A B}

/-- The incoming end of a slab is the level set `f = a`. -/
theorem preimage_left (h : IsSlab f a b P) :
    {w | f (P.incl w) = a} = P.inCollar '' {p | p.1.1 0 = 0} := h.preimage_left

/-- The outgoing end of a slab is the level set `f = b`. -/
theorem preimage_right (h : IsSlab f a b P) :
    {w | f (P.incl w) = b} = P.outCollar '' {p | p.1.1 0 = 0} := h.preimage_right

/-- The collars of a slab climb from its lower level and descend from its upper level. -/
theorem exists_collars (h : IsSlab f a b P) (hf : Continuous f) :
    (∃ ε, IsClimbingCollar P.orientation (f ∘ P.incl) a ε P.inCollar) ∧
      ∃ ε, IsDescendingCollar P.orientation (f ∘ P.incl) b ε P.outCollar :=
  ⟨h.exists_isClimbingCollar hf, h.exists_isDescendingCollar hf⟩

/-- A collar that descends does not climb. -/
theorem not_isClimbingCollar [Nonempty B.carrier] {ψ : EuclideanHalfSpace 1 × B.carrier → X}
    {ε ε' : ℝ} (h : IsDescendingCollar o f b ε ψ) : ¬ IsClimbingCollar o f b ε' ψ := by
  intro h'
  have hp := h.pos
  have hp' := h'.pos
  let p : EuclideanHalfSpace 1 × B.carrier :=
    (Manifold.halfLineMk (min ε ε' / 2), Classical.arbitrary _)
  have h1 : p.1.1 0 = min ε ε' / 2 :=
    Manifold.halfLineCoord_mk_of_nonneg (by have := lt_min hp hp'; linarith)
  have h2 := h.apply_eq (p := p) (by rw [h1]; linarith [min_le_left ε ε'])
  have h3 := h'.apply_eq p (by rw [h1]; linarith [min_le_right ε ε'])
  have := lt_min hp hp'
  linarith

/-- A slab with an incoming end is no slab of the function `2 * f`. -/
theorem not_isSlab_two_mul [Nonempty A.carrier] (h : IsSlab f a b P) :
    ¬ IsSlab (fun x => 2 * f x) (2 * a) (2 * b) P := by
  intro h'
  obtain ⟨ε, hε, h1⟩ := h.apply_inCollar
  obtain ⟨ε', hε', h2⟩ := h'.apply_inCollar
  let p : EuclideanHalfSpace 1 × A.carrier :=
    (Manifold.halfLineMk (min ε ε' / 2), Classical.arbitrary _)
  have h3 := lt_min hε hε'
  have h4 : p.1.1 0 = min ε ε' / 2 := Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  have h5 := h1 p (by rw [h4]; linarith [min_le_left ε ε'])
  have h6 := h2 p (by rw [h4]; linarith [min_le_right ε ε'])
  linarith

/-- The levels of a slab are in order, also when it has no points. -/
theorem lt (h : IsSlab f a b P) : a < b := h.lt

end General

/-- The points where an adapted Morse function is strictly between `0` and `1` are interior. -/
theorem isInteriorPoint_of_mem_Ioo {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    (F : AdaptedMorseFunction W) {x : W.carrier} (hx : F.toFun x ∈ Ioo 0 1) :
    (𝓡∂ (m + 1)).IsInteriorPoint x := by
  refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hx' => ?_
  have h2 : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := hx'
  rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one] at h2
  exact h2.elim hx.1.ne' hx.2.ne

/-- A Morse function adapted to a bordism has a slab between any two regular levels. -/
theorem exists_isSlab {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    (F : AdaptedMorseFunction W) {a b : ℝ} (h0 : 0 < a) (hab : a < b) (h1 : b < 1)
    (ha : ∀ x, F.toFun x = a → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x)
    (hb : ∀ x, F.toFun x = b → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) :
    ∃ (A B : ClosedOrientedManifold m) (P : OrientedPiece W.orientation A B),
      IsSlab F.toFun a b P :=
  BordismSlab.exists_isSlab W F.contMDiff_toFun (fun _ hx => isInteriorPoint_of_mem_Ioo F hx)
    h0 hab h1 ha hb

/-- A Morse function adapted to a bordism has a collar that climbs and a collar that descends from
any regular level. -/
theorem exists_collars_of_regular {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N}
    (F : AdaptedMorseFunction W) {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    (hc : ∀ x, F.toFun x = c → ¬ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) :
    ∃ (L : ClosedOrientedManifold m) (δ : ℝ) (φ ψ : EuclideanHalfSpace 1 × L.carrier → W.carrier),
      IsClimbingCollar W.orientation F.toFun c δ φ ∧
        IsDescendingCollar W.orientation F.toFun c δ ψ :=
  BordismSlab.exists_collars_of_regular W F.contMDiff_toFun
    (fun _ hx => isInteriorPoint_of_mem_Ioo F hx) h0 h1 hc

/-- A bordism is the slab between the levels `a` and `b` of a function with values between them that
has unit speed on the collars. -/
theorem isSlab_whole {m : ℕ} {A B : ClosedOrientedManifold m} {W : BordismB A B} {f : W.carrier → ℝ}
    {a b : ℝ} (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hab : a < b)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → f (W.inCollar p) = a + p.1.1 0)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → f (W.outCollar p) = b - p.1.1 0)
    (hint : ∀ x, x ∉ (𝓡∂ (m + 1)).boundary W.carrier → f x ∈ Ioo a b) :
    IsSlab f a b (OrientedPiece.whole W) := by
  obtain ⟨ha, hb, h⟩ := isRegularValue_ends one_pos hf hab (by simpa only [one_mul] using hin)
    (by simpa only [one_mul] using hout) hint
  exact ⟨hab, ha, hb, range_id.trans (eq_univ_of_forall h).symm, hin, hout⟩

/-- Every two-dimensional bordism is the slab between the levels `0` and `1` of a Morse function. -/
theorem exists_isSlab_whole {A B : ClosedOrientedManifold 1} (W : BordismB A B) :
    ∃ f : W.carrier → ℝ, IsMorseOn W f 0 1 ∧ IsSlab f 0 1 (OrientedPiece.whole W) := by
  obtain ⟨f, hf⟩ := exists_isMorseOn W
  exact ⟨f, hf, isSlab_whole hf.contMDiff hf.lt hf.inCollar hf.outCollar hf.mem_Ioo⟩

end Published2.BordismSlabSanity
