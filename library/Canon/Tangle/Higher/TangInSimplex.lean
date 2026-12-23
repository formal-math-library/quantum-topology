import Canon.Lemmas.Tangle.Higher.BoxFamily

/-!
# Simplices of framed tangles in a framed manifold

Let `V` be a manifold of dimension `r` with a trivialisation `τ` of its tangent bundle.  A framed
`k`-dimensional tangle in `V` is a manifold in `V` times a box of `ℝ^k`, cut transversally over
chosen intervals in the `k` directions, with a nullhomotopy of its Gauss map for the framing that
`τ` and the coordinates of the box give to the product.  This file defines the smooth families of
these tangles over the extended simplices (`HigherTangle.TangInSimplex`); they form the spaces of
`Canon.Tangle.Higher.TangIn`.

## Main definitions

* `HigherTangle.TangInSimplex τ k m l`: the `l`-simplices of the level `m`.
-/

open scoped Manifold ContDiff

open HigherBord

namespace HigherTangle

universe u

variable {r : ℕ} {V : Type u} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin r)) V]
  [IsManifold (𝓡 r) ∞ V]

/-- An `l`-simplex of the level `m` of the framed `k`-dimensional tangles in a manifold `V` of
dimension `r` with framing `τ`.  It consists of families over the extended simplex of `m i + 1`
ordered closed intervals in each of `k` directions, of a family `M ⊆ V × ℝ^k × |Δ^l|_e` of
`k`-dimensional manifolds and of framings of its members, such that:

* `M` lies in `V` times the open boxes that the intervals span, has relatively compact image in
  `V`, is closed in `V` times the boxes and is compact over each compact family of box points;
* `M` is a submanifold, in the charts of `V`, that submerses onto the extended simplex, and over
  the `i`-th intervals it submerses onto the box coordinates with index at least `i` and the
  simplex;
* each member `M_s` is a submanifold of codimension `r` of `V × ℝ^k` with a nullhomotopy of its
  Gauss map for the framing of `V × ℝ^k` by `τ` and the coordinates, ending at the plane
  `ℝ^r × 0`, and these homotopies are jointly continuous.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: one simplex of one level of the space that presents Tang^V_{k,n}, n = r + k; V is modelled on ℝ^r, without boundary, τ being its trivialisation; a tangle fills a box cut transversally over intervals, as in Calaque–Scheimbauer, in place of V × [0,1]^j; framings end at the fixed plane ℝ^r × 0. -/
structure TangInSimplex (τ : StableFraming (𝓡 r) V (Fin 0 → ℝ) (EuclideanSpace ℝ (Fin r)))
    (k : ℕ) (m : Fin (0 + k) → ℕ) (l : ℕ) where
  /-- The intervals. -/
  I (i : Fin (0 + k)) : IntSimplex (m i) l
  /-- The family of manifolds. -/
  M : Set (V × (Fin (0 + k) → ℝ) × ExtSimplex l)
  /-- The family lies over the boxes. -/
  subset_box : ∀ x ∈ M, x.2 ∈ boxFamily I
  /-- The image in `V` is relatively compact. -/
  isBounded : IsCompact (closure (Prod.fst '' M))
  /-- The family is closed over the boxes. -/
  isClosed : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M
  /-- The family is compact over compact sets of box points. -/
  proper : ∀ K : Set ((Fin (0 + k) → ℝ) × ExtSimplex l), K ⊆ boxFamily I → IsCompact K →
    IsCompact (M ∩ Prod.snd ⁻¹' K)
  /-- In the charts, the family submerses onto the extended simplex. -/
  submersion : ∀ x ∈ M, IsSubmersiveOnAt (k + l) (familyInChart x.1 M)
    (simplexProj r (0 + k) l) (simplexDirection l) (coordinatesAt x.1 x)
  /-- In the charts, the family is cut transversally over the intervals. -/
  cut_submersive : ∀ i j, ∀ x ∈ M, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
    IsSubmersiveOnAt (k + l) (familyInChart x.1 M) (cutProj r (0 + k) l i)
      (Submodule.prod ⊤ (simplexDirection l)) (coordinatesAt x.1 x)
  /-- A framing of each member. -/
  framing (s : ExtSimplex l) :
    Framing (boxFraming τ (0 + k)) r (member M s) (basePlane r 0 k)
  /-- The framings are jointly continuous. -/
  continuous_framing : Continuous fun p :
      {q : (V × EuclideanSpace ℝ (Fin (0 + k))) × ExtSimplex l // q.1 ∈ member M q.2} ×
        unitInterval => (framing p.1.1.2).toFun ⟨p.1.1.1, p.1.2⟩ p.2

end HigherTangle
