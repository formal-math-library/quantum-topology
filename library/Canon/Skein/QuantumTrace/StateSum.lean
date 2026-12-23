import Canon.Skein.Algebra.Stacking
import Canon.Skein.Stated.Gluing
import Canon.Skein.QuantumTrace.ChekhovFock
import Canon.Skein.QuantumTrace.Basic
import Canon.Skein.Surface.IdealTriangulation
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Equiv.Fin.Rotate


noncomputable section

open Set LinearMap.BilinForm

variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]

namespace CombinatorialTriangulation

variable (Δ : CombinatorialTriangulation) {Δ' : CombinatorialTriangulation}

/-- The Weyl quantum ordering of the monomial given by a list of pairs `(eᵤ, nᵤ)` of an edge and
an exponent: the product of the powers `Z_{eᵤ} ^ nᵤ` of the generators of the Chekhov–Fock
algebra, in the order of the list, times the scalar `ω ^ (-∑ nᵤ nᵥ B(eᵤ, eᵥ))`, the sum running
over the pairs of positions `u < v` and `B` being the form `weilPetersson` of the triangulation.
It is the monomial of the sum of the exponents, so it does not depend on the order of the list.

See more: bonahon-wong-representations-I p.14
See more: bonahon-wong-representations-II p.4
Convention: the source's surface is entered with the sides of each face listed clockwise, as Bonahon–Wong index them (Quantum traces, §2.1), that is, counter-clockwise for the mirror surface, whose Weil–Petersson form `weilPetersson` is the source's `σ`; relations and scalar are then the source's, same `ω`. -/
def weylOrdering (ω : Rˣ) (l : List (Δ.Edge × ℤ)) : QuantumTorus R ω Δ.weilPetersson :=
  algebraMap R _ ↑(ω ^ (-((l.tails.map fun
      | [] => 0
      | x :: r => (r.map fun y =>
          x.2 * y.2 * Δ.weilPetersson (Pi.single x.1 1) (Pi.single y.1 1)).sum).sum : ℤ))) *
    (l.map fun x => QuantumTorus.monomial R ω _ (x.2 • Pi.single x.1 1)).prod


def IsTurn (a b : Fin 3) (l : Bool) : Prop := b = a + if l then 2 else 1

namespace IdealRealization

variable {Δ} (T : Δ.IdealRealization X)

def PassesThrough (γ : C(ℝ, X)) (s t : ℝ) (f : Δ.Face) (a b : Fin 3) : Prop :=
  s < t ∧ ∃ c : ℝ → stdSimplex ℝ (Fin 3), ContinuousOn c (Icc s t) ∧
    (∀ r ∈ Icc s t, ∃ h : ∀ j, (c r).1 j ≠ 1, T.toFun ⟨f, c r, h⟩ = γ r) ∧
    c s ∈ idealTriangleSide a ∧ c t ∈ idealTriangleSide b ∧ ∀ r ∈ Ioo s t, ∀ j, 0 < (c r).1 j

def IsCrossingPattern (γ : C(ℝ, X)) (t : ℝ) (l₁ l₂ : Bool) : Prop :=
  ∃ (s u : ℝ) (f g : Δ.Face) (a b a' b' : Fin 3), (f, b) ≠ (g, a') ∧
    T.PassesThrough γ s t f a b ∧ T.PassesThrough γ t u g a' b' ∧ IsTurn a b l₁ ∧ IsTurn a' b' l₂

end IdealRealization

def IsAdmissibleSequence (N : ℕ) {u : ℕ} (left : Fin u → Bool) (n : Fin u → ℤ) : Prop :=
  ∀ k, -(N : ℤ) ≤ n k ∧ n k ≤ N ∧ n k ≡ N [ZMOD 2] ∧
    (left k = true → n (finRotate u k) ≤ n k) ∧ (left k = false → n k ≤ n (finRotate u k))

def switchWeights : AddSubgroup (Δ.Corner → ℤ) where
  carrier := {φ | ∀ T i T' j, Δ.side T i = Δ.side T' j →
    φ (Δ.sideCorner T i false) + φ (Δ.sideCorner T i true) =
      φ (Δ.sideCorner T' j false) + φ (Δ.sideCorner T' j true)}
  add_mem' {φ ψ} hφ hψ T i T' j h := by
    simp only [Pi.add_apply]; linarith [hφ T i T' j h, hψ T i T' j h]
  zero_mem' _ _ _ _ _ := rfl
  neg_mem' {φ} hφ T i T' j h := by simp only [Pi.neg_apply]; linarith [hφ T i T' j h]

def nonnegSwitchWeights : AddSubmonoid (Δ.Corner → ℤ) where
  carrier := {φ | φ ∈ Δ.switchWeights ∧ 0 ≤ φ}
  add_mem' := by
    rintro φ ψ ⟨hφ, hφ'⟩ ⟨hψ, hψ'⟩; exact ⟨Δ.switchWeights.add_mem hφ hψ, add_nonneg hφ' hψ'⟩
  zero_mem' := ⟨Δ.switchWeights.zero_mem, le_rfl⟩

def balancedEquivSwitchWeights : Δ.balancedMaps ≃+ Δ.switchWeights :=
  have hc : ∀ T, Δ.sideCorner T 0 true = Δ.sideCorner T 2 false ∧
      Δ.sideCorner T 1 true = Δ.sideCorner T 0 false ∧
      Δ.sideCorner T 2 true = Δ.sideCorner T 1 false := fun _ =>
    ⟨Prod.ext rfl (Subtype.ext Sym2.eq_swap), Prod.ext rfl (Subtype.ext Sym2.eq_swap),
      Prod.ext rfl (Subtype.ext Sym2.eq_swap)⟩
  have hcc : ∀ (f : Δ.Edge → ℤ) T m, Δ.cornerCoordinate f (Δ.sideCorner T m false) =
      (2 * (f (Δ.side T m) + f (Δ.side T (m + 1))) -
        (f (Δ.side T 0) + f (Δ.side T 1) + f (Δ.side T 2))) / 2 := fun f T m => by
    simp only [cornerCoordinate, sideCorner, Sym2.lift_mk, Fin.sum_univ_three,
      Bool.false_eq_true, ↓reduceIte]
  have hsum : ∀ (k : Δ.balancedMaps) T i, Δ.cornerCoordinate k (Δ.sideCorner T i false) +
      Δ.cornerCoordinate k (Δ.sideCorner T i true) = k.1 (Δ.side T i) := fun k T i => by
    obtain ⟨r, hr⟩ := k.2 T
    obtain ⟨h0, h1, h2⟩ := hc T
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, hcc,
      Fin.isValue, Fin.reduceAdd] <;> omega
  have ex : ∀ e, ∃ p : Δ.Face × Fin 3, Δ.side p.1 p.2 = e := fun e => by
    have h := Δ.card_side e
    have : 0 < Nat.card {p : Δ.Face × Fin 3 // Δ.side p.1 p.2 = e} := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; omega
    obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.1 this).1
    exact ⟨p, hp⟩
  have pick : ∃ p : Δ.Edge → Δ.Face × Fin 3, ∀ e, Δ.side (p e).1 (p e).2 = e :=
    ⟨fun e => Classical.choose (ex e), fun e => Classical.choose_spec (ex e)⟩
  have hψ : ∀ (φ : Δ.switchWeights) T j,
      φ.1 (Δ.sideCorner (Classical.choose pick (Δ.side T j)).1
          (Classical.choose pick (Δ.side T j)).2 false) +
        φ.1 (Δ.sideCorner (Classical.choose pick (Δ.side T j)).1
          (Classical.choose pick (Δ.side T j)).2 true) =
        φ.1 (Δ.sideCorner T j false) + φ.1 (Δ.sideCorner T j true) :=
    fun φ T j => φ.2 _ _ T j (Classical.choose_spec pick _)
  { toFun := fun k => ⟨Δ.cornerCoordinate k, fun T i T' j h => by
      rw [hsum k T i, hsum k T' j, h]⟩
    invFun := fun φ => ⟨fun e => φ.1 (Δ.sideCorner (Classical.choose pick e).1
        (Classical.choose pick e).2 false) +
          φ.1 (Δ.sideCorner (Classical.choose pick e).1 (Classical.choose pick e).2 true),
      fun T => by
        dsimp only
        obtain ⟨h0, h1, h2⟩ := hc T
        rw [hψ φ T 0, hψ φ T 1, hψ φ T 2, h0, h1, h2, Int.even_iff]; omega⟩
    left_inv := fun k => Subtype.ext <| funext fun e =>
      (hsum k _ _).trans (congrArg k.1 (Classical.choose_spec pick e))
    right_inv := fun φ => Subtype.ext <| funext fun c => by
      obtain ⟨m, hm⟩ : ∃ m, Δ.sideCorner c.1 m false = c := by
        obtain ⟨m, hm⟩ : ∃ m : Fin 3, c.2.1 = s(m, m + 1) := by
          obtain ⟨_, s⟩ := c; dsimp only; revert s; decide
        exact ⟨m, Prod.ext rfl (Subtype.ext hm.symm)⟩
      rw [← hm]
      show Δ.cornerCoordinate _ _ = _
      rw [hcc]
      try dsimp only
      obtain ⟨h0, h1, h2⟩ := hc c.1
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceAdd] <;> rw [hψ φ _ 0, hψ φ _ 1, hψ φ _ 2, h0, h1, h2] <;> omega
    map_add' := fun k l => Subtype.ext <| funext fun c => by
      obtain ⟨T, s, hs⟩ := c
      obtain ⟨r, hr⟩ := k.2 T
      obtain ⟨r', hr'⟩ := l.2 T
      induction s using Sym2.ind with
      | _ i j =>
        show Δ.cornerCoordinate (k.1 + l.1) _ =
          Δ.cornerCoordinate k.1 (T, ⟨s(i, j), hs⟩) + Δ.cornerCoordinate l.1 (T, ⟨s(i, j), hs⟩)
        simp only [cornerCoordinate, Sym2.lift_mk, Fin.sum_univ_three, Pi.add_apply]
        omega }

end CombinatorialTriangulation
