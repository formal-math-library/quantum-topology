import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Canon.Topology.ThreeManifold.TuraevViro.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Topology.Compactification.OnePoint.Basic


noncomputable section

open Set LaurentPolynomial Real unitInterval Topology
open scoped Manifold
open scoped TensorProduct

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace Kauffman

variable (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

def kirbyColor (r : ℕ) : Polynomial ℤ[T;T⁻¹] :=
  ∑ i ∈ Finset.range (r - 1), Polynomial.C (unknotBracket o (Polynomial.Chebyshev.S _ i)) *
    Polynomial.Chebyshev.S _ i

def so3KirbyColor (r : ℕ) : Polynomial ℤ[T;T⁻¹] :=
  ∑ i ∈ Finset.range ((r - 1) / 2), Polynomial.C (unknotBracket o
    (Polynomial.Chebyshev.S _ (2 * i : ℕ))) * Polynomial.Chebyshev.S _ (2 * i : ℕ)

end Kauffman

def FramedLink.positiveUnknot : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := ⟨fun x => ((1 + ((x.1 : ℂ).re * ((x.2.1 : ℝ) - 1 / 2) + (x.1 : ℂ).im *
      ((x.2.2 : ℝ) - 1 / 2)) / 4) * (x.1 : ℂ).re, (1 + ((x.1 : ℂ).re * ((x.2.1 : ℝ) - 1 / 2) +
      (x.1 : ℂ).im * ((x.2.2 : ℝ) - 1 / 2)) / 4) * (x.1 : ℂ).im,
      ((x.1 : ℂ).re * ((x.2.2 : ℝ) - 1 / 2) - (x.1 : ℂ).im * ((x.2.1 : ℝ) - 1 / 2)) / 4),
    by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := fun z => by
      rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
    have hθ := hc θ
    have hθ' := hc θ'
    have m1 := mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)
    have m2 := mul_nonneg u.2.1 (sub_nonneg.2 u.2.2)
    have m3 := mul_nonneg s'.2.1 (sub_nonneg.2 s'.2.2)
    have m4 := mul_nonneg u'.2.1 (sub_nonneg.2 u'.2.2)
    have e1 := sq_nonneg ((θ : ℂ).re + ((s : ℝ) - 1 / 2))
    have e2 := sq_nonneg ((θ : ℂ).im + ((u : ℝ) - 1 / 2))
    have e3 := sq_nonneg ((θ' : ℂ).re + ((s' : ℝ) - 1 / 2))
    have e4 := sq_nonneg ((θ' : ℂ).im + ((u' : ℝ) - 1 / 2))
    set ρ := 1 + ((θ : ℂ).re * ((s : ℝ) - 1 / 2) + (θ : ℂ).im * ((u : ℝ) - 1 / 2)) / 4 with hρd
    set ρ₂ := 1 + ((θ' : ℂ).re * ((s' : ℝ) - 1 / 2) + (θ' : ℂ).im * ((u' : ℝ) - 1 / 2)) / 4
      with hρ₂d
    have hρ : 0 < ρ := by rw [hρd]; nlinarith
    have hρ₂ : 0 < ρ₂ := by rw [hρ₂d]; nlinarith
    have hsq : (ρ - ρ₂) * (ρ + ρ₂) = 0 := by
      linear_combination ((ρ * (θ : ℂ).re + ρ₂ * (θ' : ℂ).re)) * h1 +
        (ρ * (θ : ℂ).im + ρ₂ * (θ' : ℂ).im) * h2 - ρ ^ 2 * hθ + ρ₂ ^ 2 * hθ'
    have hρρ : ρ = ρ₂ := by
      rcases mul_eq_zero.1 hsq with h | h <;> linarith
    have hre := mul_left_cancel₀ hρ.ne' (h1.trans (by rw [hρρ]))
    have him := mul_left_cancel₀ hρ.ne' (h2.trans (by rw [hρρ]))
    obtain rfl : θ = θ' := Circle.ext (Complex.ext hre him)
    have eX : (θ : ℂ).re * ((s : ℝ) - s') + (θ : ℂ).im * ((u : ℝ) - u') = 0 := by
      rw [hρd, hρ₂d] at hρρ; linarith
    have eY : (θ : ℂ).re * ((u : ℝ) - u') - (θ : ℂ).im * ((s : ℝ) - s') = 0 := by linarith
    obtain rfl : s = s' := Subtype.ext (by
      linear_combination (θ : ℂ).re * eX - (θ : ℂ).im * eY - ((s : ℝ) - s') * hθ)
    obtain rfl : u = u' := Subtype.ext (by
      linear_combination (θ : ℂ).im * eX + (θ : ℂ).re * eY - ((u : ℝ) - u') * hθ)
    rfl

namespace Kauffman

variable (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))

/-- The constant `κ_r = η_r ⟨ω_r⟩`, with the Kirby colour on `FramedLink.positiveUnknot`. This
unknot has framing `1` for the standard orientation of space. For the opposite orientation `o` its
framing is `-1`, so the value is then the one on the unknot with framing `-1`. -/
def kirbyNormalization (r : ℕ) (A : ℂˣ) : ℂ :=
  TuraevViro.eta r (A ^ 2) * eval₂ (Int.castRingHom ℂ) A
    (multiBracket o FramedLink.positiveUnknot (⨂ₜ[ℤ[T;T⁻¹]] _, kirbyColor o r))

/-- The constant `κ'_r = η'_r ⟨ω'_r⟩`, with the even colours alone, on `FramedLink.positiveUnknot`.
This unknot has framing `1` for the standard orientation of space and `-1` for the opposite one. The
source has this constant for odd `r`; for even `r` the number of colours is half of `r - 1`, rounded
down. -/
def so3KirbyNormalization (r : ℕ) (A : ℂˣ) : ℂ :=
  TuraevViro.so3Eta r (A ^ 2) * eval₂ (Int.castRingHom ℂ) A
    (multiBracket o FramedLink.positiveUnknot (⨂ₜ[ℤ[T;T⁻¹]] _, so3KirbyColor o r))

end Kauffman

def Matrix.intSignature {n : Type*} [Fintype n] [DecidableEq n] (Λ : Matrix n n ℤ) : ℤ :=
  sigPos (Λ.map (Int.cast : ℤ → ℚ)).toQuadraticForm' -
    sigNeg (Λ.map (Int.cast : ℤ → ℚ)).toQuadraticForm'

/-- The signature of a square array of integers, read as a matrix: the value of
`Matrix.intSignature`, under the name that field notation `Λ.signature` on an integer matrix finds
in files where the real `Matrix.signature` is not imported. -/
def Function.signature {n : Type*} (Λ : n → n → ℤ) [Fintype n] [DecidableEq n] : ℤ :=
  Matrix.intSignature (Matrix.of Λ)

namespace FramedLink

open scoped Classical in
def sublink {M : Type*} [TopologicalSpace M] (L : FramedLink M) (S : Set L.ι) : FramedLink M where
  ι := S
  toFun k := L.toFun k
  injective p q h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (@L.injective (p.1.1, p.2) (q.1.1, q.2) h)
    exact Prod.ext (Subtype.ext h1) h2

def IsLinkingMatrix (L : FramedLink (ℝ × ℝ × ℝ)) (Λ : Matrix L.ι L.ι ℤ) : Prop :=
  (∀ k, L.IsFramingNumber k (Λ k k)) ∧ ∀ j k, j ≠ k → ∃ K K' : ParametrizedKnot,
    K.IsLinkingNumber K' (Λ j k) ∧
    range (fun θ : Circle => (K.toFun θ 0, K.toFun θ 1, K.toFun θ 2)) ⊆
      range (fun p : Circle × I => L.ribbonMap (j, p)) ∧
    (∃ H : C(I × Circle, ℝ × ℝ × ℝ),
      (∀ θ : Circle, H (0, θ) = (K.toFun θ 0, K.toFun θ 1, K.toFun θ 2)) ∧
      (∀ θ : Circle, H (1, θ) = L.toFun j (θ, ½, ½)) ∧
      range H ⊆ range fun p : Circle × I => L.ribbonMap (j, p)) ∧
    range (fun θ : Circle => (K'.toFun θ 0, K'.toFun θ 1, K'.toFun θ 2)) ⊆
      range (fun p : Circle × I => L.ribbonMap (k, p)) ∧
    ∃ H : C(I × Circle, ℝ × ℝ × ℝ),
      (∀ θ : Circle, H (0, θ) = (K'.toFun θ 0, K'.toFun θ 1, K'.toFun θ 2)) ∧
      (∀ θ : Circle, H (1, θ) = L.toFun k (θ, ½, ½)) ∧
      range H ⊆ range fun p : Circle × I => L.ribbonMap (k, p)

open Kauffman

open scoped Classical in
/-- The Reshetikhin–Turaev invariant for `SU(2)`, by the Kauffman bracket, of the manifold that
surgery on the components in `S` gives; the other components stay as a link in it. The source has
any modular category and no link in the manifold. The signs of the linking matrix `Λ`, and of the
unknot in `Kauffman.kirbyNormalization`, are those of the standard orientation of space. -/
def reshetikhinTuraev (L : FramedLink (ℝ × ℝ × ℝ)) (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ)
    (ℝ × ℝ × ℝ)) (S : Set L.ι)
    (Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ}) (r : ℕ) (A : ℂˣ) : ℂ :=
  TuraevViro.eta r (A ^ 2) ^ (1 + Nat.card S) * kirbyNormalization o r A ^ (-Λ.1.intSignature) *
    eval₂ (Int.castRingHom ℂ) A (multiBracket o L
      (⨂ₜ[ℤ[T;T⁻¹]] k, if k ∈ S then kirbyColor o r else Polynomial.X))

open scoped Classical in
/-- The Reshetikhin–Turaev invariant for `SO(3)`, by the Kauffman bracket with the even colours
alone, of the manifold that surgery on the components in `S` gives; the other components stay as a
link in it. The source has any modular category and no link in the manifold. -/
def so3ReshetikhinTuraev (L : FramedLink (ℝ × ℝ × ℝ)) (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ)
    (ℝ × ℝ × ℝ))
    (S : Set L.ι) (Λ : {Λ // (L.sublink S).IsLinkingMatrix Λ}) (r : ℕ) (A : ℂˣ) : ℂ :=
  TuraevViro.so3Eta r (A ^ 2) ^ (1 + Nat.card S) * so3KirbyNormalization o r A ^ (-Λ.1.intSignature) *
    eval₂ (Int.castRingHom ℂ) A (multiBracket o L
      (⨂ₜ[ℤ[T;T⁻¹]] k, if k ∈ S then so3KirbyColor o r else Polynomial.X))

def rtGrowthRate (L : FramedLink (ℝ × ℝ × ℝ)) (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (Λ : {Λ // (L.sublink univ).IsLinkingMatrix Λ}) (r : ℕ) : ℂ :=
  2 * π * Complex.I * Complex.log
    (L.reshetikhinTuraev o univ Λ r
        (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) /
      L.reshetikhinTuraev o univ Λ (r - 2)
        (Units.mk0 (Complex.exp (π * Complex.I / (r - 2 : ℕ))) (Complex.exp_ne_zero _)))

end FramedLink

def Circle.toUnitSquare (ζ : Circle) : I × I :=
  (projIcc 0 1 zero_le_one (1 / 2 + (ζ : ℂ).re / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)),
    projIcc 0 1 zero_le_one (1 / 2 + (ζ : ℂ).im / (2 * max |(ζ : ℂ).re| |(ζ : ℂ).im|)))

namespace FramedLink

def exterior (L : FramedLink (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  (⋃ k, L.toFun k '' {x | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1})ᶜ

def SurgeryGlue (L : FramedLink (ℝ × ℝ × ℝ)) :
    L.exterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle) →
      L.exterior ⊕ (Σ _ : L.ι, Metric.closedBall (0 : ℂ) 1 × Circle) → Prop :=
  fun a b => ∃ (k : L.ι) (ζ θ : Circle) (h : _), a = .inl ⟨L.toFun k (ζ, θ.toUnitSquare), h⟩ ∧
    b = .inr ⟨k, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, θ⟩

abbrev surgery (L : FramedLink (ℝ × ℝ × ℝ)) : Type := OnePoint (Quot L.SurgeryGlue)

end FramedLink

/-- A chain-mail diagram of a compact 3-manifold `M` with boundary: a handle decomposition of `M`
without 3-handles, a placement in space of the handlebody of its 0- and 1-handles, and the framed
link of the attaching curves of the 2-handles, pushed into the handlebody, and of the meridians of
the 1-handles, with bands parallel to the surface of the handlebody.  As there are no 3-handles, a
nonempty closed 3-manifold has no such diagram: the chain-mail links of closed manifolds, for which
Roberts defined the invariant, are not covered.

See more: detcherry-kalfagianni-yang-tv-volume p.12 -/
structure ChainMailDiagram (M : Type*) [TopologicalSpace M] where
  /-- The 0-handles. -/
  ι₀ : Type
  /-- The 1-handles. -/
  ι₁ : Type
  /-- The 2-handles. -/
  ι₂ : Type
  [fin₀ : Fintype ι₀]
  [fin₁ : Fintype ι₁]
  [fin₂ : Fintype ι₂]
  /-- The 0-handles in space. -/
  zeroHandle : ι₀ → C(SkeinCube, ℝ × ℝ × ℝ)
  /-- The 1-handles in space, with ends at `0` and `1` in the first coordinate. -/
  oneHandle : ι₁ → C(I × I × I, ℝ × ℝ × ℝ)
  /-- The annuli along which the 2-handles are attached. -/
  attach : ι₂ → C(Circle × I, ℝ × ℝ × ℝ)
  isEmbedding : (∀ i, IsEmbedding (zeroHandle i)) ∧ (∀ j, IsEmbedding (oneHandle j)) ∧
    ∀ i, IsEmbedding (attach i)
  disjoint : (Pairwise fun i i' : ι₀ => Disjoint (range (zeroHandle i)) (range (zeroHandle i'))) ∧
    (Pairwise fun j j' : ι₁ => Disjoint (range (oneHandle j)) (range (oneHandle j'))) ∧
    Pairwise fun i i' : ι₂ => Disjoint (range (attach i)) (range (attach i'))
  oneHandle_mem_iff : ∀ (j : ι₁) (p : I × I × I),
    oneHandle j p ∈ (⋃ i, range (zeroHandle i)) ↔ (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1
  /-- The handlebody of the 0- and 1-handles. -/
  skeleton : Set (ℝ × ℝ × ℝ)
  skeleton_eq : skeleton = (⋃ i, range (zeroHandle i)) ∪ ⋃ j, range (oneHandle j)
  attach_mem : ∀ i x, attach i x ∈ frontier skeleton
  /-- The manifold is the handlebody with the 2-handles. -/
  equiv : M ≃ₜ Quot fun a b : skeleton ⊕ (Σ _ : ι₂, Metric.closedBall (0 : ℂ) 1 × I) =>
    ∃ (i : ι₂) (ζ : Circle) (t : I) (h : _), a = .inl ⟨attach i (ζ, t), h⟩ ∧
      b = .inr ⟨i, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩, t⟩
  /-- The chain-mail link. -/
  link : FramedLink (ℝ × ℝ × ℝ)
  /-- It has a component for each 2-handle and one for each 1-handle. -/
  linkEquiv : link.ι ≃ ι₂ ⊕ ι₁
  /-- The annuli of the 2-handles are pushed into the handlebody. -/
  lambdaPush : C(I × (Σ _ : ι₂, Circle × I), ℝ × ℝ × ℝ)
  lambdaPush_injective : ∀ t, Function.Injective fun x => lambdaPush (t, x)
  lambdaPush_zero : ∀ i x, lambdaPush (0, ⟨i, x⟩) = attach i x
  lambdaPush_mem_interior : ∀ t x, t ≠ 0 → lambdaPush (t, x) ∈ interior skeleton
  lambdaPush_one : ∀ i x,
    lambdaPush (1, ⟨i, x⟩) = link.toFun (linkEquiv.symm (.inl i)) (x.1, x.2, ½)
  delta_band : ∀ j (θ : Circle) (s : I), link.toFun (linkEquiv.symm (.inr j)) (θ, s, ½) =
    oneHandle j (projIcc 0 1 zero_le_one ((1 + s) / 3), θ.toUnitSquare)

attribute [instance] ChainMailDiagram.fin₀ ChainMailDiagram.fin₁ ChainMailDiagram.fin₂

/-- The chain-mail invariant `CM_r`: the Kauffman bracket of the chain-mail link with `η'_r ω'_r` on
each component, times `η'_r` for each 0-handle.  It is the value for one diagram; that all diagrams
of a manifold have the same value is not used here. -/
def ChainMailDiagram.chainMailInvariant {M : Type*} [TopologicalSpace M] (D : ChainMailDiagram M)
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) (r : ℕ) (A : ℂˣ) : ℂ :=
  TuraevViro.so3Eta r (A ^ 2) ^ (Fintype.card D.ι₀ + Fintype.card D.link.ι) *
    eval₂ (Int.castRingHom ℂ) A
      (Kauffman.multiBracket o D.link (⨂ₜ[ℤ[T;T⁻¹]] _, Kauffman.so3KirbyColor o r))
