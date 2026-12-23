import Canon.RepresentationTheory.Modular.Demazure.Operator
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.RingTheory.Ideal.Quotient.Defs

open TensorProduct

/-- Functions `ξ : X → A` with `ξ(x) ≡ ξ(y) (mod a)` for every `(x, y, a) ∈ C`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §D.5, formula (1).
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.5, equations (1)-(5).
Catalogue: rt-def-module-e-s-congruence-compatible-w-functions,
rt-def-congruence-condition-function-algebras-e-s-e-basis-w. -/
def Pi.congruenceSubalgebra (A : Type*) {X : Type*} [CommRing A] (C : Set (X × X × A)) :
    Subalgebra A (X → A) where
  carrier := {ξ | ∀ c ∈ C, ξ c.1 - ξ c.2.1 ∈ Ideal.span {c.2.2}}
  mul_mem' {ζ ξ} hζ hξ c hc := by
    have h := Ideal.add_mem _ (Ideal.mul_mem_left _ (ζ c.1) (hξ c hc))
      (Ideal.mul_mem_right (ξ c.2.1) _ (hζ c hc))
    rwa [mul_sub, sub_mul, sub_add_sub_cancel] at h
  add_mem' {ζ ξ} hζ hξ c hc := by
    simpa only [Pi.add_apply, add_sub_add_comm] using Ideal.add_mem _ (hζ c hc) (hξ c hc)
  algebraMap_mem' r c _ := (sub_self (algebraMap A A r)).symm ▸ Ideal.zero_mem _

namespace RootPairing
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (A : Type*) [CommRing A]
  [Algebra (SymmetricAlgebra ℤ (P.rootSpan ℤ)) A]

/-- `β = ±w(α₀)`: the pairs `(β, w)` at which `E'` drops its congruence.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.9, eq. (1).
Catalogue: rt-con-e-s-e-functions-w-s-exempted-congruence-0. -/
def IsSignedTranslate (i₀ i : ι) (w : P.weylGroup) : Prop :=
  P.root i = w • P.root i₀ ∨ P.root i = -(w • P.root i₀)

/-- The congruences `ξ(s_α w) ≡ ξ(w) (mod h_α)` (`h_α` mapped to `A`) for the `(α, w)` with `p α w`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.5, equations (1)-(5).
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §D.5, formula (1).
Catalogue: rt-def-congruence-condition-function-algebras-e-s-e-basis-w. -/
def reflectionCongruences (p : ι → P.weylGroup → Prop) : Set (P.weylGroup × P.weylGroup × A) :=
  {c | ∃ i w, p i w ∧ c = (weylGroup.ofIdx P i * w, w, algebraMap _ A (P.hRoot i))}

/-- `E_A = {ξ : W → A | ξ(s_α w) ≡ ξ(w) (mod h_α) ∀ α, w}` for an `S`-algebra `A`; `E_S` is
`A = S`, `E_B` for any commutative `S`-algebra `B`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.5, equations (1)-(5).
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §D.5, formula (1).
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §D.7, unnumbered.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.8, opening paragraph.
Catalogue: rt-def-congruence-condition-function-algebras-e-s-e-basis-w,
rt-def-module-e-s-congruence-compatible-w-functions, rt-def-e-s-algebra,
rt-con-e-b-e-b-general-s-algebra-b-s-k-s-z-k. -/
def congruenceAlgebra : Subalgebra A (P.weylGroup → A) :=
  Pi.congruenceSubalgebra A (P.reflectionCongruences A fun _ _ => True)

/-- `E_A(I) = {ξ ∈ E_A | ξ(w w') = ξ(w) ∀ w ∈ W, w' ∈ W_I}`, `W_I = ⟨s_α : α ∈ I⟩`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.8, opening paragraph.
Catalogue: rt-con-e-b-e-b-general-s-algebra-b-s-k-s-z-k. -/
def congruenceAlgebraParabolic (I : Set ι) : Subalgebra A (P.weylGroup → A) :=
  Pi.congruenceSubalgebra A (P.reflectionCongruences A (fun _ _ => True) ∪
    {c | ∃ w, ∃ v ∈ Subgroup.closure (weylGroup.ofIdx P '' I), c = (w * v, w, 0)})

/-- `E'_A`: `ξ(s_β w) ≡ ξ(w) (mod h_β)` only for `β ≠ ±w(α₀)`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.9, eq. (1).
Catalogue: rt-con-e-s-e-functions-w-s-exempted-congruence-0. -/
def exemptCongruenceAlgebra (i₀ : ι) : Subalgebra A (P.weylGroup → A) :=
  Pi.congruenceSubalgebra A (P.reflectionCongruences A fun i w => ¬P.IsSignedTranslate i₀ i w)

/-- The congruences 19.10(4), (5) on `W ∪ W s₀` (`w ↦ inl w`, `w s₀ ↦ inr w`).
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.11, eqs. (1)-(5).
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
def affineCongruences (i₀ : ι) :
    Set ((P.weylGroup ⊕ P.weylGroup) × (P.weylGroup ⊕ P.weylGroup) × A) :=
  {c | ∃ i w, (¬P.IsSignedTranslate i₀ i w ∧
      (c = (.inl (weylGroup.ofIdx P i * w), .inl w, algebraMap _ A (P.hRoot i)) ∨
        c = (.inr (weylGroup.ofIdx P i * w), .inr w, algebraMap _ A (P.hRoot i)))) ∨
    (P.IsSignedTranslate i₀ i w ∧ c = (.inl w, .inr w, algebraMap _ A (P.hRoot i)))}

/-- `E^Q_A`: functions `W ∪ W s₀ → A` satisfying 19.10(4), (5).
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.11, eqs. (1)-(5).
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
def affineCongruenceAlgebra (i₀ : ι) : Subalgebra A (P.weylGroup ⊕ P.weylGroup → A) :=
  Pi.congruenceSubalgebra A (P.affineCongruences A i₀)

/-- `ζ ↦ ζ̃`, `ζ̃(w) = ζ̃(w s₀) = ζ(w)`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.11, eqs. (1)-(5).
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
def doubleExtend : (P.weylGroup → A) →ₐ[A] (P.weylGroup ⊕ P.weylGroup → A) :=
  AlgHom.pi fun x => Pi.evalAlgHom A (fun _ => A) (Sum.elim id id x)

/-- `E''_A = {ζ ∈ E^Q_A | ζ(w) = ζ(w s₀) ∀ w}`, the image of `E'_A` under `ζ ↦ ζ̃`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.11, eqs. (1)-(5).
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
def doubledCongruenceAlgebra (i₀ : ι) : Subalgebra A (P.weylGroup ⊕ P.weylGroup → A) :=
  Pi.congruenceSubalgebra A (P.affineCongruences A i₀ ∪ {c | ∃ w, c = (.inl w, .inr w, 0)})

/-- The ideal `E^Q_A(0) = {ζ ∈ E^Q_A | ζ(w) = 0 ∀ w ∈ W}`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.11, eqs. (1)-(5).
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
def affineCongruenceIdealZero (i₀ : ι) : Ideal (P.affineCongruenceAlgebra A i₀) :=
  RingHom.ker ((AlgHom.pi fun w => Pi.evalAlgHom A (fun _ => A) (Sum.inl w)).comp
    (P.affineCongruenceAlgebra A i₀).val)

/-- `ζ⁰(w) = 0`, `ζ⁰(w s₀) = w h_{α₀} = h_{w α₀}`; `ζ^{w s₀} = ζ̃^w ζ⁰` for the basis `ζ^w` of
`E'_S` (Proposition 19.9).
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.11, eqs. (1)-(5).
Catalogue: rt-con-embedding-e-s-e-s-q-ideal-e-s-q-direct-sum-decomposition-bas. -/
noncomputable def zetaZero (i₀ : ι) : P.weylGroup ⊕ P.weylGroup → A :=
  Sum.elim 0 fun w => algebraMap _ A (P.hRoot (w • i₀))

/-- `η ↦ η̃`, `η̃(w) = η(w)`, `η̃(w s₀) = η(w s_{α₀})`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.13, eqs. (1)-(2).
Catalogue: rt-con-embedding-e-s-e-s-q-via. -/
noncomputable def twistExtend (i₀ : ι) :
    (P.weylGroup → A) →ₐ[A] (P.weylGroup ⊕ P.weylGroup → A) :=
  AlgHom.pi fun x => Pi.evalAlgHom A (fun _ => A) (Sum.elim id (· * weylGroup.ofIdx P i₀) x)

/-- `Ẽ_A = {ζ ∈ E^Q_A | ζ(w s₀) = ζ(w s_{α₀}) ∀ w}`, the image of `E_A` under `η ↦ η̃`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.13, eqs. (1)-(2).
Catalogue: rt-con-embedding-e-s-e-s-q-via. -/
def twistedCongruenceAlgebra (i₀ : ι) : Subalgebra A (P.weylGroup ⊕ P.weylGroup → A) :=
  Pi.congruenceSubalgebra A (P.affineCongruences A i₀ ∪
    {c | ∃ w, c = (.inr w, .inl (w * weylGroup.ofIdx P i₀), 0)})

variable (k : Type*) [Field k]

/-- The structure map `S → S_k = S ⊗_ℤ k = Sym_k(k ⊗_ℤ ℤR)`, `x ↦ 1 ⊗ x` on `ℤR`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.8, opening paragraph.
Catalogue: rt-con-e-b-e-b-general-s-algebra-b-s-k-s-z-k. -/
noncomputable def symToSymK :
    SymmetricAlgebra ℤ (P.rootSpan ℤ) →ₐ[ℤ] SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ) :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι k _).toAddMonoidHom.comp
    (TensorProduct.mk ℤ k (P.rootSpan ℤ) 1).toAddMonoidHom).toIntLinearMap

/-- `E_{S_k}`: `E_B` for the `S`-algebra `B = S_k`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §19.8, opening paragraph.
Catalogue: rt-con-e-b-e-b-general-s-algebra-b-s-k-s-z-k. -/
noncomputable def congruenceAlgebraK :
    Subalgebra (SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ))
      (P.weylGroup → SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ)) :=
  letI := (P.symToSymK k).toRingHom.toAlgebra; P.congruenceAlgebra _

/-- `E_k = E_{S_k} / m E_{S_k} = E_{S_k} ⊗_{S_k} k`, `m` the augmentation ideal of `S_k`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §D.10, formula (1).
Catalogue: rt-con-e-k-fibre-e-s-k-augmentation-ideal. -/
abbrev CongruenceFibre :=
  P.congruenceAlgebraK k ⧸ Ideal.map (algebraMap _ (P.congruenceAlgebraK k))
    (SymmetricAlgebra.augmentationIdeal k (k ⊗[ℤ] P.rootSpan ℤ))

/-- `F̄ : S_k → E_k`, `F(a) = (w ↦ w(a))` followed by `E_{S_k} → E_k`, for the reflection action
of `W` on `S_k`: a `W`-action by ring maps that fixes `k` (`_hk`) and moves `h_α ⊗ 1` as the roots
(`_hh`), hence the one induced from `W` acting on `ℤR`; `hF`: every `F(a)` lies in `E_{S_k}`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §D.10, formula (1).
Catalogue: rt-con-e-k-fibre-e-s-k-augmentation-ideal. -/
noncomputable def congruenceFibreMap
    [MulSemiringAction P.weylGroup (SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ))]
    (_hk : ∀ (w : P.weylGroup) (c : k),
      w • algebraMap k (SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ)) c = algebraMap k _ c)
    (_hh : ∀ (w : P.weylGroup) (i : ι), w • P.hRootK k i = P.hRootK k (w • i))
    (hF : ∀ a, (fun w : P.weylGroup => w • a) ∈ P.congruenceAlgebraK k) :
    SymmetricAlgebra k (k ⊗[ℤ] P.rootSpan ℤ) →+* P.CongruenceFibre k :=
  (Ideal.Quotient.mk _).comp
    ((RingHom.pi fun w => MulSemiringAction.toRingHom P.weylGroup _ w).codRestrict _ hF)

/-- Generators `h_α` of the ideals `A H_α` with `h_{-α} = -h_α`, `w(h_α) = h_{wα}` and
`a ≡ s_β(a) (mod h_β)`; `H α` is the image of `H_α` in `A`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §13.1.
Catalogue: rt-con-compatible-choice-generators-h-ideals-ah. -/
structure CompatibleRootGenerators (B : Type*) [CommRing B] [MulSemiringAction P.weylGroup B]
    (H : ι → B) where
  /-- The generator `h_α`. -/
  gen : ι → B
  span_gen (i : ι) : Ideal.span {gen i} = Ideal.span {H i}
  gen_neg (i : ι) : gen (P.reflectionPerm i i) = -gen i
  smul_gen (w : P.weylGroup) (i : ι) : w • gen i = gen (w • i)
  sub_smul_mem (a : B) (i : ι) : a - weylGroup.ofIdx P i • a ∈ Ideal.span {gen i}

end RootPairing

/-- Case 1: the least `n > 0` with `n · 1 = π(H_α) + ⟨μ + ρ, α^∨⟩` in `F`; for `char F = p` and
`α ∈ R_π` the unique `n` with `0 < n ≤ p`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §5.9, equations (1)-(2).
Catalogue: rt-def-integer-n-attached-when-r-field. -/
def singularIntegerOne {F : Type*} [Field F] [DecidableEq F] (πH : F) (c : ℤ)
    (h : ∃ n : ℕ, 0 < n ∧ (n : F) = πH + c) : ℕ :=
  Nat.find h

/-- Case 2: the least `n > 0` with `π(K_α)² ζ^{2⟨μ + ρ, α^∨⟩} = ζ^{2n}`.
See more: Andersen–Jantzen–Soergel, *Astérisque* 220 (1994), §5.9, equations (1)-(2).
Catalogue: rt-def-integer-n-attached-when-r-field. -/
def singularIntegerTwo {F : Type*} [Field F] [DecidableEq F] (πK ζ : F) (c : ℤ)
    (h : ∃ n : ℕ, 0 < n ∧ ζ ^ (2 * n) = πK ^ 2 * ζ ^ (2 * c)) : ℕ :=
  Nat.find h
