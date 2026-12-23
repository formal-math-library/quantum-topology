/-
Wajnryb's presentation of the mapping class group of a closed surface: statement.
-/
import Canon.Surface.ClosedOriented
import Canon.Surface.HyperellipticHomeomorph
import Canon.Surface.Wajnryb
import Mathlib.Data.Fin.VecNotation

/-!
# Wajnryb's presentation

* `Surface.wajnryb_presentation`: the mapping class group of a closed oriented surface on the
  Dehn twists about Humphries' curves, with Wajnryb's relators.
-/

open FreeGroup (of)
open scoped Manifold ContDiff commutatorElement

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **Wajnryb.** Presentations of the mapping class group of a closed oriented surface of genus
`g ≥ 1` on left-handed Dehn twists: two braided generators in genus one; in genus two the braid
relators, a chain relator and two hyperelliptic relators; in genus three and more the braid
relators, the three-chain, lantern and hyperelliptic relators.  The neighbourhood `N` of the
first three curves is chosen to miss the curves from the fifth on and to meet the fourth in one
arc, crossing the third once, with each boundary circle crossing the fourth once.

Catalogue: qt-thm-w-wajnryb-s-presentation-of-mod-s-g-on-the-humphri
Convention: the product of mapping classes is composition, the right factor first: `φ (u * v)` is `φ v` followed by `φ u`, as the source's product `fg` is first `g`, then `f`.
First proved or stated (we believe): Wajnryb (1983), A simple presentation for the mapping class group of an orientable surface; Birman, Wajnryb (1994), Errata: presentations of the mapping class group; Birman, Hilden (1971), On mapping class groups of closed surfaces as covering spaces. -/
theorem wajnryb_presentation (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    let o := Sg.orientation
    (∀ c : Set S, IsSimpleClosedCurve c → ∃! T : HomeoMod o (∅ : Set S), IsLeftDehnTwist o c T) ∧
    (∀ (c : Set S) (T : HomeoMod o (∅ : Set S))
      (h : homeoGroup o (∅ : Set S)), IsLeftDehnTwist o c T →
        IsLeftDehnTwist o ((h : S ≃ₜ S) '' c)
          (QuotientGroup.mk h * T * (QuotientGroup.mk h)⁻¹)) ∧
    (g = 1 → ∀ (c : Fin 2 → Set S) (T : Fin 2 → HomeoMod o (∅ : Set S)),
      IsCurveChain c → (∀ i, IsLeftDehnTwist o (c i) (T i)) →
        (FreeGroup.lift T).IsPresentation
          {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹, (of 0 * of 1) ^ 6}) ∧
    (2 ≤ g →
      (∃ c : ℕ → Set S, IsCurveChain fun i : Fin (2 * g) => c (i + 1)) ∧
      ∀ c : ℕ → Set S, IsCurveChain (fun i : Fin (2 * g) => c (i + 1)) →
        let IsChoice : Set S → Set S → Set S → Prop := fun c₀ d N =>
          IsChainNeighbourhood (c 1) (c 2) (c 3) c₀ d N ∧
            (∀ i, 5 ≤ i → i ≤ 2 * g → Disjoint N (c i)) ∧
            Nonempty ((N ∩ c 4 : Set S) ≃ₜ unitInterval) ∧ CrossOnce (c 3) (N ∩ c 4) ∧
            CrossOnce c₀ (c 4) ∧ CrossOnce d (c 4)
        (∃ c₀ d N, IsChoice c₀ d N) ∧
        ∀ (d N : Set S) (T : Fin (2 * g + 1) → HomeoMod o (∅ : Set S)),
        IsChoice (c 0) d N →
        (∀ i : Fin (2 * g + 1), IsLeftDehnTwist o (c i) (T i)) →
        let cg : Fin (2 * g + 1) → Set S := fun i => c i
        let x : ℕ → FreeGroup (Fin (2 * g + 1)) := fun i => of (Fin.ofNat _ i)
        let φ := FreeGroup.lift T
        let B := braidRelators cg
        ((∀ i, i ≠ 0 → i ≠ 4 → i ≤ 2 * g → Disjoint (c 0) (c i)) ∧ CrossOnce (c 0) (c 4)) ∧
        (∀ (a : Set S) (u : FreeGroup (Fin (2 * g + 1)))
          (Ta : HomeoMod o (∅ : Set S)),
          IsNamedConjugate o cg φ a u → IsLeftDehnTwist o a Ta →
            φ u = Ta) ∧
        (g = 2 → IsCurveChain ![c 1, c 2, c 3, c 4, c 0] ∧
          let h := x 1 * x 2 * x 3 * x 4 * x 0 * x 0 * x 4 * x 3 * x 2 * x 1
          φ.IsPresentation (B ∪ {(x 1 * x 2 * x 3 * x 4 * x 0) ^ 6, h ^ 2, ⁅h, x 1⁆})) ∧
        (3 ≤ g →
          ∃ (e : Fin 3 → Set S) (P : Set S) (Te : Fin 3 → HomeoMod o (∅ : Set S))
            (last δ : Set S) (z₀ : FreeGroup (Fin (2 * g + 1)))
            (z : Fin 3 → FreeGroup (Fin (2 * g + 1))) (y zδ : FreeGroup (Fin (2 * g + 1))),
            IsNamedConjugate o cg φ d z₀ ∧
            ((∀ k, IsSimpleClosedCurve (e k) ∧ IsLeftDehnTwist o (e k) (Te k) ∧
                IsNamedConjugate o cg φ (e k) (z k)) ∧
              IsLanternPiece P ![c 1, c 3, c 5, e 2] ∧
              (IsPantsCut P (c 0) ∧ IsPantsCut P (e 0) ∧ IsPantsCut P (e 1)) ∧
              φ (x 0) * Te 1 * Te 0 = φ (x 1) * φ (x 3) * φ (x 5) * Te 2) ∧
            (IsCurveChain (Fin.snoc (fun i : Fin (2 * g) => c (i + 1)) last) ∧
              IsNamedConjugate o cg φ last y) ∧
            (IsSimpleClosedCurve δ ∧ IsNamedConjugate o cg φ δ zδ) ∧
            let down := ((List.range' 1 (2 * g)).map x).reverse.prod
            let up := ((List.range' 1 (2 * g)).map x).prod
            let h := y * down * up * y
            (∃ τ : homeoGroup o (∅ : Set S),
              IsHyperellipticHomeomorph o g τ ∧
              (QuotientGroup.mk τ : HomeoMod o (∅ : Set S)) = φ h) ∧
            HomeoMod.FixesCurve (o := o) (φ h) δ ∧
            φ.IsPresentation (B ∪ {(x 1 * x 2 * x 3) ^ 4 * (x 0 * z₀)⁻¹,
              x 0 * z 1 * z 0 * (x 1 * x 3 * x 5 * z 2)⁻¹, ⁅h, zδ⁆}))) := sorry

end Surface
