import Canon.Other.Proofs.Lemmas.Topology.LocalCocycle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Characters of paths in commutative groups

A value of paths in a commutative group that is multiplicative for concatenation takes equal
values on the two ways round a square, and changes under a map with a given local displacement by
the increment of that displacement.
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {G : Type*} [CommGroup G]
  {Φ : ∀ {a b : X}, Quotient a b → G}

/-- Paths with the same points have the same value, whatever the names of their ends. -/
lemma pathValue_congr {a b a' b' : X} (p : Path a b) (q : Path a' b')
    (h : ∀ t, p t = q t) : Φ (mk p) = Φ (mk q) := by
  obtain rfl : a = a' := by rw [← p.source, h 0, q.source]
  obtain rfl : b = b' := by rw [← p.target, h 1, q.target]
  rw [Path.ext (funext h)]

namespace IsPathCharacter

/-- The value of a concatenation is the product of the values. -/
lemma value_trans (hΦ : IsPathCharacter Φ) {a b c : X} (p : Quotient a b) (q : Quotient b c) :
    Φ (p.trans q) = Φ p * Φ q :=
  hΦ p q

/-- A constant path has value `1`. -/
lemma value_refl (hΦ : IsPathCharacter Φ) (x : X) : Φ (mk (Path.refl x)) = 1 := by
  have h := hΦ.value_trans (mk (Path.refl x)) (mk (Path.refl x))
  rw [← Path.Homotopic.Quotient.mk_trans] at h
  have e : mk ((Path.refl x).trans (Path.refl x)) = mk (Path.refl x) :=
    congrArg mk (Path.ext (funext fun t => by rw [Path.trans_apply]; split_ifs <;> rfl))
  rw [e] at h
  exact mul_eq_left.1 h.symm

/-- A path that stands still has value `1`. -/
lemma value_const (hΦ : IsPathCharacter Φ) {a b : X} (p : Path a b) (h : ∀ t, p t = a) :
    Φ (mk p) = 1 :=
  (pathValue_congr p (Path.refl a) h).trans (hΦ.value_refl a)

/-- The two ways round a square have equal values. -/
lemma value_square (hΦ : IsPathCharacter Φ) (F : C(I × I, X)) {a b c d : X} (p : Path a b)
    (q : Path c d) (α : Path a c) (β : Path b d) (hp : ∀ s, F (0, s) = p s)
    (hq : ∀ s, F (1, s) = q s) (hα : ∀ t, F (t, 0) = α t) (hβ : ∀ t, F (t, 1) = β t) :
    Φ (mk p) * Φ (mk β) = Φ (mk α) * Φ (mk q) := by
  let s₀ : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let s₁ : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let b₀ : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun s => (0, s), by fun_prop⟩, rfl, rfl⟩
  let b₁ : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun s => (1, s), by fun_prop⟩, rfl, rfl⟩
  have : ContractibleSpace (I × I) := by
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    infer_instance
  have key : mk ((b₀.trans s₁).map F.continuous) = mk ((s₀.trans b₁).map F.continuous) :=
    Path.Homotopic.Quotient.eq.2
      (Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic _ _) F)
  have h := congrArg Φ key
  simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans, hΦ.value_trans] at h
  rwa [pathValue_congr (Φ := Φ) (b₀.map F.continuous) p hp,
    pathValue_congr (Φ := Φ) (s₁.map F.continuous) β hβ,
    pathValue_congr (Φ := Φ) (s₀.map F.continuous) α hα,
      pathValue_congr (Φ := Φ) (b₁.map F.continuous) q hq] at h

/-- If on small paths the values of a path and of its image differ by the increment of a function
`D`, then they do so on all paths. -/
theorem value_map_of_displacement (hΦ : IsPathCharacter Φ) (f : C(X, X)) (D : X → G)
    {U : X → Set X} (hU : ∀ z, IsOpen (U z)) (hmem : ∀ z, z ∈ U z)
    (small : ∀ z {a b : X} (p : Path a b), range p ⊆ U z →
      Φ (mk p) * D b = D a * Φ (mk (p.map f.continuous)))
    {a b : X} (p : Path a b) : Φ (mk p) * D b = D a * Φ (mk (p.map f.continuous)) := by
  have h := pathClass_induction_of_small hU hmem
    (P := fun {a b} q => Φ q * D b = D a * Φ (q.map f))
    (fun z a b q hq => small z q hq)
    (fun {a b c} q q' hq hq' => by
      induction q using Path.Homotopic.Quotient.ind with | mk u => ?_
      induction q' using Path.Homotopic.Quotient.ind with | mk v => ?_
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hΦ.value_trans,
        hΦ.value_trans]
      rw [← Path.Homotopic.Quotient.mk_map] at hq hq'
      rw [mul_assoc, hq', ← mul_assoc, hq, mul_assoc]) (mk p)
  exact h

end IsPathCharacter

end Canon

end
