import Canon.Published3.FusionCategory.PointedFSymbols
import Canon.GroupCohomology.DijkgraafWittenSymbol
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the F-symbols of a pointed fusion category

The F-symbols are the values of the cocycle at the trees that exist and zero elsewhere.  For
complex values they are the Dijkgraaf–Witten 6j-symbols of the cocycle.  The semion, the group of
order two with its non-trivial cocycle, has one F-symbol `-1`.
-/

namespace Published3.PointedFSymbolsSanity

open groupCohomology

variable {k : Type*} [CommRing k] {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem vacuum_eq (ω : G → G → G → kˣ) (hω : IsNormalizedMulCocycle₃ ω) :
    (pointedFSymbolSystem ω hω).vacuum = 1 :=
  rfl

theorem fusion_iff (ω : G → G → G → kˣ) (hω : IsNormalizedMulCocycle₃ ω) (a b c : G) :
    (pointedFSymbolSystem ω hω).N a b c ↔ c = a * b :=
  eq_comm

/-- The F-symbol at the trees with the inner labels `a * b` and `b * c`. -/
theorem F_apply (ω : G → G → G → kˣ) (hω : IsNormalizedMulCocycle₃ ω) (a b c : G) :
    (pointedFSymbolSystem ω hω).F a b c (a * b * c) (a * b) (b * c) = ω a b c :=
  if_pos ⟨rfl, rfl, rfl⟩

/-- The F-symbols at other labels are zero. -/
theorem F_eq_zero (ω : G → G → G → kˣ) (hω : IsNormalizedMulCocycle₃ ω) (a b c d e f : G)
    (h : e ≠ a * b ∨ f ≠ b * c ∨ d ≠ a * b * c) : (pointedFSymbolSystem ω hω).F a b c d e f = 0 :=
  if_neg fun h' => by
    obtain ⟨rfl, rfl, rfl⟩ := h'
    simp at h

/-- The complex F-symbols are the Dijkgraaf–Witten 6j-symbols. -/
theorem F_eq_sixJSymbol (α : mulCocycles₃ G ℂˣ) (hα : IsNormalizedMulCocycle₃ α.1)
    (a b c d e f : G) : (pointedFSymbolSystem α.1 hα).F a b c d e f =
      DijkgraafWitten.sixJSymbol α a b c e f d := by
  by_cases h : a * b = e ∧ b * c = f ∧ a * b * c = d
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [F_apply]
    simp [DijkgraafWitten.sixJSymbol, DijkgraafWitten.fusionMultiplicity]
  · rw [F_eq_zero α.1 hα a b c d e f (by
        by_contra! h'
        exact h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩), DijkgraafWitten.sixJSymbol, if_neg]
    have hite : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) = 1 → P := fun P _ h' => by
      by_contra hP
      simp [hP] at h'
    rintro ⟨h1, h2, h3⟩
    obtain rfl := hite _ h1
    obtain rfl := hite _ h2
    obtain rfl := hite _ h3
    exact h ⟨rfl, rfl, rfl⟩

/-- The non-trivial cocycle of the group of order two. -/
def semionCocycle (a b c : Multiplicative (ZMod 2)) : ℤˣ :=
  if a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 then -1 else 1

theorem isNormalized_semionCocycle : IsNormalizedMulCocycle₃ semionCocycle := by
  refine ⟨?_, ?_⟩
  · unfold IsMulCocycle₃B
    decide
  · decide

/-- The semion: the F-symbol of three semions is `-1`, and that with a vacuum is `1`. -/
theorem semion (s : Multiplicative (ZMod 2)) (hs : s = Multiplicative.ofAdd 1) :
    (pointedFSymbolSystem semionCocycle isNormalized_semionCocycle).F s s s s 1 1 = -1 ∧
      (pointedFSymbolSystem semionCocycle isNormalized_semionCocycle).F s s 1 1 1 s = 1 := by
  subst hs
  decide

end Published3.PointedFSymbolsSanity
