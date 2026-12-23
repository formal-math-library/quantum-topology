import Canon.Skein.TemperleyLieb.Basic
import Canon.RepresentationTheory.Hecke.TypeA
import Canon.Topology.Knot.Braid.Group
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin


noncomputable section

open Polynomial

namespace TemperleyLieb

variable (R : Type*) [CommRing R] (δ : R) (n : ℕ)

def wordEval : FreeMonoid (Fin (n - 1)) →* TemperleyLieb R δ n :=
  FreeMonoid.lift (e R δ n)

def wordCon : Con (FreeMonoid (Fin (n - 1))) :=
  conGen fun x y =>
    (∃ i, x = .of i * .of i ∧ y = .of i) ∨
    (∃ i j : Fin (n - 1), ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧
      x = .of i * .of j * .of i ∧ y = .of i) ∨
    ∃ i j : Fin (n - 1), (i : ℕ) + 2 ≤ j ∧ x = .of i * .of j ∧ y = .of j * .of i

variable {n}

def IsReducedWord (w : FreeMonoid (Fin (n - 1))) : Prop :=
  ∀ w', wordCon n w w' → w.length ≤ w'.length

def IsJonesNormalForm (w : FreeMonoid (Fin (n - 1))) : Prop :=
  ∃ runs : List (ℕ × ℕ), (∀ p ∈ runs, p.2 ≤ p.1) ∧ (runs.map Prod.fst).Pairwise (· < ·) ∧
    (runs.map Prod.snd).Pairwise (· < ·) ∧
    w.toList.map Fin.val = (runs.map fun p => (List.range (p.1 + 1 - p.2)).map (p.1 - ·)).flatten

def IsReverseJonesNormalForm (w : FreeMonoid (Fin (n - 1))) : Prop :=
  ∃ runs : List (ℕ × ℕ), (∀ p ∈ runs, p.1 ≤ p.2) ∧ (runs.map Prod.fst).Pairwise (· > ·) ∧
    (runs.map Prod.snd).Pairwise (· > ·) ∧
    w.toList.map Fin.val = (runs.map fun p => (List.range (p.2 + 1 - p.1)).map (p.1 + ·)).flatten

variable (n)

def fullTwist (q : Rˣ) : TemperleyLieb R ((q : R) + ↑q⁻¹) n :=
  ((List.finRange (n - 1)).map fun i => 1 - (q : R) • e R _ n i).prod ^ n

def jonesT : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => jonesT (n + 1) - X * jonesT n

end TemperleyLieb

namespace HeckeAlgebra

variable (Λ : Type*) [CommRing Λ]

def jimboMatrix (s : Λˣ) {N n : ℕ} (p p' : Fin n) :
    Matrix (Fin n → Fin N) (Fin n → Fin N) Λ := fun b a =>
  (if b = a ∘ Equiv.swap p p' ∧ a p ≠ a p' then 1 else 0) +
    if b = a then (if a p = a p' then (s : Λ) else if a p' < a p then (s : Λ) - ↑s⁻¹ else 0)
    else 0

def jimboR (s : Λˣ) (N n : ℕ) (i : Fin (n - 1)) : Module.End Λ ((Fin n → Fin N) → Λ) :=
  Matrix.toLin' (jimboMatrix Λ s (N := N) ⟨i, by have := i.isLt; omega⟩
    ⟨i + 1, by have := i.isLt; omega⟩)

open Classical in
def jimboRep (x s : Λˣ) (N n : ℕ) :
    HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n → Module.End Λ ((Fin n → Fin N) → Λ) :=
  if h : ∃ Φ : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) n →ₐ[Λ] Module.End Λ ((Fin n → Fin N) → Λ),
      ∀ i, Φ (T i) = (x : Λ) • jimboR Λ s N n i then ⇑h.choose else 0

end HeckeAlgebra

end
