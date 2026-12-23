/-
Lê's theorems on Chebyshev-Frobenius maps of skein modules of three-manifolds.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Skein.ChebyshevFrobeniusB
import Canon.Skein.ChebyshevFrobeniusHom
import Canon.Skein.CurveClass
import Canon.Skein.ThreadUnion
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The Chebyshev-Frobenius map of an oriented three-manifold

Let `ξ` be a non-zero complex number such that `ξ ^ 4` is a root of unity of order `N`, and put
`ε = ξ ^ (N ^ 2)`.

## Main statements

* `Skein.SkeinModule.existsUnique_isChebyshevFrobenius`: for every oriented three-manifold there
  is exactly one linear map of skein modules from `ε` to `ξ` threading `T_N` along every framed
  link.
* `Skein.threadUnion_chebyshev_signTransparent`: a knot passing through a link threaded by `T_N`
  costs the sign `μ = ξ ^ (2 N)` each time, so that for `μ = 1` threaded links are transparent;
  here `N` may be any positive integer with `ξ ^ (4 N) = 1`.
* `Skein.SkeinAlgebra.chebyshevFrobenius_eq_bonahonWong`: on a thickened surface the map is an
  algebra homomorphism, the homomorphism of Bonahon and Wong.
-/

open scoped Manifold ContDiff
open Polynomial

namespace Skein

/-- **Well-definedness of the Chebyshev-Frobenius map.**  Let `M` be an oriented three-manifold,
possibly with boundary, and let `ξ` be a non-zero complex number such that `ξ ^ 4` has order `N`.
There is exactly one linear map from the skein module of `M` at `ε = ξ ^ (N ^ 2)` to the one at
`ξ` that sends the class of every framed link `L` to `T_N(L)`.

Catalogue: qt-thm-w-well-definedness-of-the-chebyshevfrobenius-map-o
First proved or stated (we believe): Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I (surface case); Le (2015), On Kauffman bracket skein modules at roots of unity (3-manifolds). -/
theorem SkeinModule.existsUnique_isChebyshevFrobenius {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    ∃! Ch : SkeinModule o ℂ (ξ ^ N ^ 2) →ₗ[ℂ] SkeinModule o ℂ ξ, IsChebyshevFrobenius N Ch :=
  sorry

/-- **Transparency up to sign of links threaded by `T_N`.**  Let `M` be an oriented
three-manifold, `ξ` a complex number, `N` a positive integer with `ξ ^ (4 N) = 1`, such as the
order of `ξ ^ 4`, and `μ = ξ ^ (2 N)`, which is `1` or `-1`.

* Let `L` and `L'` be disjoint framed links, with bands `b` and `c`, and let `F t`, `1 ≤ t ≤ 2`,
  be an isotopy of framed knots between two knots `F 1` and `F 2` disjoint from `L ∪ L'`, the
  bands of `L` being thin enough to miss those of `L'` and of both knots.  If the core
  `(x, t) ↦ F t (x, 0)` avoids `L'` and is transverse to `L`, then it meets `L` in a finite set
  of points of the annulus, and `T_N(L) ∪ L' ∪ F 1 = μ ^ d (T_N(L) ∪ L' ∪ F 2)`, `d` being the
  number of these points modulo `2`.
* If `μ = 1`, every `T_N(L)` is transparent: two framed links `c` and `c'` disjoint from `L`
  that are isotopic in `M`, by an isotopy that may cross `L`, give the same element beside it.
* If `μ = 1`, the same holds by linearity for combinations of the `T_N(L)`.  When `N` is the
  order of `ξ ^ 4`, there is a Chebyshev-Frobenius map into the skein module at `ξ`, and its
  image is spanned by the elements `T_N(L)`, `L` a framed link.

Catalogue: qt-thm-w-transparency-up-to-sign-of-chebyshev-threaded-li
Convention: the circle of the band variable is `ℝ / ℤ`; avoiding and crossing refer to core curves, and the parallel copies lie inside the given bands.
First proved or stated (we believe): Lê (2015), On Kauffman bracket skein modules at roots of unity (transparency up to sign in 3-manifolds); Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I (earlier surface case, centrality without a sign). -/
theorem threadUnion_chebyshev_signTransparent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (ξ : ℂˣ) {N : ℕ} (hN : 0 < N) (hξ : ((ξ : ℂ) ^ 4) ^ N = 1) :
    ((ξ : ℂ) ^ (2 * N) = 1 ∨ (ξ : ℂ) ^ (2 * N) = -1) ∧
    (∀ {m n : ℕ} (b : Fin m → ℝ × ℝ → M) (c : Fin n → ℝ × ℝ → M) (F : ℝ → ℝ × ℝ → M),
      AreDisjointFramedLinks I b (Fin.snoc c (F 1)) →
      AreDisjointFramedLinks I b (Fin.snoc c (F 2)) →
      IsFramedLinkIsotopy I (fun t (_ : Fin 1) => F t) →
      isotopyIntersectionSet F c = ∅ →
      (∀ i, Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => F p.2 (p.1, 0))
        (fun y : ℝ => b i (y, 0)) (Set.univ ×ˢ Set.Icc 1 2)) →
      ∃ d : ZMod 2, IsTransverseIntersectionParity I F b d ∧
        threadUnion o ξ (Chebyshev.C ℂ N) b (Fin.snoc c (F 1)) =
          ((ξ : ℂ) ^ (2 * N)) ^ d.val •
            threadUnion o ξ (Chebyshev.C ℂ N) b (Fin.snoc c (F 2))) ∧
    ((ξ : ℂ) ^ (2 * N) = 1 → ∀ {n : ℕ} (G : ℝ → Fin n → ℝ × ℝ → M),
      IsFramedLinkIsotopy I G →
      (∀ {m : ℕ} (b : Fin m → ℝ × ℝ → M),
        AreDisjointFramedLinks I b (G 1) → AreDisjointFramedLinks I b (G 2) →
        threadUnion o ξ (Chebyshev.C ℂ N) b (G 1) =
          threadUnion o ξ (Chebyshev.C ℂ N) b (G 2)) ∧
      ∀ {k : ℕ} (a : Fin k → ℂ) (m : Fin k → ℕ) (b : ∀ i, Fin (m i) → ℝ × ℝ → M),
        (∀ i, AreDisjointFramedLinks I (b i) (G 1)) →
        (∀ i, AreDisjointFramedLinks I (b i) (G 2)) →
        ∑ i, a i • threadUnion o ξ (Chebyshev.C ℂ N) (b i) (G 1) =
          ∑ i, a i • threadUnion o ξ (Chebyshev.C ℂ N) (b i) (G 2)) ∧
    (IsPrimitiveRoot ((ξ : ℂ) ^ 4) N →
      (∃ Ch : SkeinModule o ℂ (ξ ^ N ^ 2) →ₗ[ℂ] SkeinModule o ℂ ξ, IsChebyshevFrobenius N Ch) ∧
      ∀ Ch : SkeinModule o ℂ (ξ ^ N ^ 2) →ₗ[ℂ] SkeinModule o ℂ ξ, IsChebyshevFrobenius N Ch →
        LinearMap.range Ch = Submodule.span ℂ
          {x | ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M),
            AreDisjointFramedLinks I b (Fin.elim0 : Fin 0 → ℝ × ℝ → M) ∧
              x = thread o ξ (Chebyshev.C ℂ N) b}) :=
  sorry

/-- **The Chebyshev-Frobenius map of a thickened surface is the homomorphism of Bonahon and
Wong.**  Let `S` be an oriented surface, `ξ` a complex root of unity, `N` the order of `ξ ^ 4` and
`ε = ξ ^ (N ^ 2)`.  There is a unital algebra homomorphism `Ch` from the skein algebra at `ε` to
the one at `ξ` that threads `T_N` along every framed link of the thickened surface.  It is the
only linear map doing so.  It sends the class of every simple closed curve, framed vertically,
to the value of `T_N` at the class of that curve in the skein algebra at `ξ`.  So it is the
Chebyshev homomorphism of Bonahon and Wong: it is one, and it equals every algebra homomorphism
with these values on simple closed curves.

Catalogue: qt-thm-w-le-s-chebyshevfrobenius-map-on-a-thickened-surfa
First proved or stated (we believe): Bonahon, Wong (2016), Representations of the Kauffman bracket skein algebra I (existence, uniqueness, boundaryless finite-type surfaces); Lê (2015), On Kauffman bracket skein modules at roots of unity (another proof); Frohman, Kania-Bartoszyńska, Lê (2019), Unicity for representations of the Kauffman bracket skein algebra (characterisation by simple closed curves). -/
theorem SkeinAlgebra.chebyshevFrobenius_eq_bonahonWong {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [T2Space S] (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (ξ : ℂˣ) (hξ : IsOfFinOrder ξ) :
    ∃ Ch : SkeinModule (thickenedOrientation o) ℂ (ξ ^ orderOf (ξ ^ 4) ^ 2) →ₐ[ℂ]
        SkeinModule (thickenedOrientation o) ℂ ξ,
      IsChebyshevFrobenius (orderOf (ξ ^ 4)) Ch.toLinearMap ∧
      (∀ f : SkeinModule (thickenedOrientation o) ℂ (ξ ^ orderOf (ξ ^ 4) ^ 2) →ₗ[ℂ]
          SkeinModule (thickenedOrientation o) ℂ ξ,
        IsChebyshevFrobenius (orderOf (ξ ^ 4)) f → f = Ch.toLinearMap) ∧
      (∀ K : Knot.Link I S 1,
        Ch (curveClass o ℂ (ξ ^ orderOf (ξ ^ 4) ^ 2) K.carrier) =
          aeval (curveClass o ℂ ξ K.carrier) (Chebyshev.C ℂ (orderOf (ξ ^ 4)))) ∧
      IsChebyshevFrobeniusHom o ξ Ch ∧
      ∀ g : SkeinModule (thickenedOrientation o) ℂ (ξ ^ orderOf (ξ ^ 4) ^ 2) →ₐ[ℂ]
          SkeinModule (thickenedOrientation o) ℂ ξ,
        IsChebyshevFrobeniusHom o ξ g → g = Ch :=
  sorry

end Skein
