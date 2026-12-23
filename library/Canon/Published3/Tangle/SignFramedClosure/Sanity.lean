/-
Tests for the framed link of a bottom tangle with zero linking matrix and of signs.
-/
import Canon.Published3.Tangle.SignFramedClosure
import Canon.Diagram.BottomClosure.Sanity
import Canon.Hadic.CoreInvariant
import Canon.Kirby.Admissible
import Canon.Lemmas.Kirby.ClosureSurgery

/-!
# Tests for the framed link `L(T; ε₁, …, εₙ)`

* The tangle has to be a bottom tangle with zero linking matrix: a word that draws none, an arc
  with a curl and the clasp have no such link.
* The `i`-th component has the framing `εᵢ`, and the link is the closure of the tangle: a framed
  link is `L(T; ε)` exactly when it has these framings and, framed by `0` instead, is the framed
  closure of `T`.  Everything depends only on the isotopy class of the link.
* Examples: for the trivial bottom tangle with one component these are exactly the trivial knots
  with framing `ε`; for the trivial bottom tangle with two components, the trivial link with the
  framings `ε₁` and `ε₂` in this order, and not in the other.
* When the closed word has no crossing, the link is admissible: algebraically split with framings
  `±1`.
* Surgery along the link of the trivial bottom tangle with one component gives the 3-sphere; in
  general the manifolds `M(T; ε)` are those that present the invariant of Habiro and Lê.
-/

namespace Published3.SignFramedClosureSanity

open scoped Manifold ContDiff
open Diagram Diagram.Sliced BottomWord Metric

variable {w : List (List Elementary)} {n : ℕ} {ε : Fin n → ℤˣ}
  {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-! ### The framings and the link -/

/-- The `i`-th component of `L(T; ε)` has the framing `εᵢ`. -/
theorem framing_eq (h : IsSignFramedClosure w ε K) (i : Fin n) : K.framing i = ε i := by
  obtain ⟨-, L, -, rfl⟩ := h
  rfl

/-- The word draws a bottom tangle with as many components as there are signs. -/
theorem isBottomTangle (h : IsSignFramedClosure w ε K) : IsBottomTangle w n := by
  obtain ⟨-, L, hL, -⟩ := h
  exact hL.1

/-- A framed link is `L(T; ε)` exactly when `T` has zero linking matrix, the framings are the
signs, and the link with the framings `0` is the framed closure of `T`. -/
theorem isSignFramedClosure_iff :
    IsSignFramedClosure w ε K ↔ bottomTangleLinkingMatrix w n = 0 ∧
      (∀ i, K.framing i = ε i) ∧ IsClosureLink w n ⟨K.toLink, fun _ => 0⟩ := by
  constructor
  · rintro ⟨h0, L, hL, rfl⟩
    refine ⟨h0, fun _ => rfl, ?_⟩
    refine BottomClosureSanity.isClosureLink_of_isotopic hL (Knot.Link.IsotopicB.refl _) ?_
    intro i
    exact ((hL.2.1 i).trans (congrFun (congrFun h0 i) i)).symm
  · rintro ⟨h0, hf, hK⟩
    refine ⟨h0, _, hK, ?_⟩
    obtain ⟨L, f⟩ := K
    exact congrArg (Knot.IntFramedLink.mk L) (funext hf)

/-- A framed link with the same framings and with an isotopic underlying link is `L(T; ε)`
too. -/
theorem of_isotopic (h : IsSignFramedClosure w ε K)
    {K' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : K.toLink.IsotopicB K'.toLink) (hf : ∀ i, K'.framing i = K.framing i) :
    IsSignFramedClosure w ε K' := by
  rw [isSignFramedClosure_iff] at h ⊢
  exact ⟨h.1, fun i => (hf i).trans (h.2.1 i),
    BottomClosureSanity.isClosureLink_of_isotopic h.2.2 hL fun _ => rfl⟩

/-! ### Tangles without such a link -/

/-- An arc with a positive curl has the framing `1`, so its linking matrix is not zero. -/
theorem not_isSignFramedClosure_kink (ε : Fin 1 → ℤˣ)
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsSignFramedClosure kink ε K :=
  fun h => absurd h.1 (by decide)

/-- The two components of the clasp are linked, so its linking matrix is not zero. -/
theorem not_isSignFramedClosure_clasp (ε : Fin 2 → ℤˣ)
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    ¬ IsSignFramedClosure clasp ε K :=
  fun h => absurd h.1 (by decide)

/-- The empty word draws no bottom tangle with one component. -/
theorem not_isSignFramedClosure_nil (ε : Fin 1 → ℤˣ)
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬ IsSignFramedClosure [] ε K :=
  fun h => absurd (isBottomTangle h) (by decide)

/-! ### Examples -/

/-- For the trivial bottom tangle with one component, the links `L(T; ε)` are exactly the trivial
knots with the framing `ε`. -/
theorem isSignFramedClosure_trivial_one_iff (ε : Fin 1 → ℤˣ)
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsSignFramedClosure (trivial 1) ε K ↔
      K.toLink.IsotopicB Knot.unknot.toSphere ∧ K.framing 0 = ε 0 := by
  rw [isSignFramedClosure_iff, BottomClosureSanity.isClosureLink_trivial_one_iff]
  constructor
  · rintro ⟨-, hf, hK, -⟩
    exact ⟨hK, hf 0⟩
  · rintro ⟨hK, hf⟩
    refine ⟨by decide, fun i => ?_, hK, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hf

/-- For the trivial bottom tangle with two components, the trivial link with the framings `ε₁` and
`ε₂` is `L(T; ε₁, ε₂)`. -/
theorem isSignFramedClosure_trivial_two (ε : Fin 2 → ℤˣ) :
    IsSignFramedClosure (trivial 2) ε ⟨(Knot.unlink 2).toSphere, fun i => ε i⟩ :=
  ⟨by decide, _, BottomClosureSanity.isClosureLink_trivial_two, rfl⟩

/-- The order of the signs matters: the trivial link with the framings `-1` and `1` is not
`L(T; 1, -1)`. -/
theorem not_isSignFramedClosure_trivial_two :
    ¬ IsSignFramedClosure (trivial 2) ![1, -1]
      ⟨(Knot.unlink 2).toSphere, fun i => ((![-1, 1] : Fin 2 → ℤˣ) i : ℤ)⟩ :=
  fun h => absurd (framing_eq h 0) (by decide)

/-! ### Surgery -/

/-- When the closed word has no crossing, `L(T; ε)` is an admissible framed link. -/
theorem isAdmissible_of_numCrossings_eq_zero (h : IsSignFramedClosure w ε K)
    (h0 : (toPD (closure w n)).numCrossings = 0) : DehnSurgery.IsAdmissible K := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨-, L, hL, rfl⟩ := h
    exact BottomClosureSanity.sphereLinkingNumber_of_numCrossings_eq_zero hL h0 hij
  · rw [framing_eq h i]
    rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1]

/-- Surgery along `L(T; ε)` for the trivial bottom tangle with one component gives the
3-sphere. -/
theorem isSurgery_sphere_trivial_one {ε : Fin 1 → ℤˣ}
    {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSignFramedClosure (trivial 1) ε K) :
    Kirby.IsSurgery K (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) := by
  obtain ⟨hK, -⟩ := (isSignFramedClosure_trivial_one_iff ε K).1 h
  have hf : K = ⟨K.toLink, fun _ => (ε 0 : ℤ)⟩ := by
    obtain ⟨-, L, -, rfl⟩ := h
    refine congrArg (Knot.IntFramedLink.mk L.toLink) (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
  rw [hf]
  exact Kirby.isSurgery_sphere_of_isotopic_unknot _ hK (ε 0)

/-- The manifolds `M(T; ε)` obtained from the 3-sphere by surgery along `L(T; ε)` are those that
present the invariant of integral homology spheres of Habiro and Lê. -/
theorem isSurgeryTangle_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    Hadic.IsCoreInvariant.IsSurgeryTangle w ε M o ↔
      ∃ K, IsSignFramedClosure w ε K ∧ Kirby.IsSurgery K M o := by
  constructor
  · rintro ⟨-, h0, L, hL, hs⟩
    exact ⟨_, ⟨h0, L, hL, rfl⟩, hs⟩
  · rintro ⟨K, ⟨h0, L, hL, rfl⟩, hs⟩
    exact ⟨hL.1, h0, L, hL, hs⟩

end Published3.SignFramedClosureSanity
