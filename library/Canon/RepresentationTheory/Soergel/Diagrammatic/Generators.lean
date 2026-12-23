import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic
import Canon.RepresentationTheory.Soergel.Bimodule.Dihedral
import Mathlib.LinearAlgebra.QuadraticForm.Basic

universe u w₁ w₂

open Module CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord)
open scoped ChangeOfRings

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The cup `𝟙 → B_s ⊗ B_s` of colour `s`: the start dot followed by the splitting trivalent
vertex (a trivalent vertex with a dot on its lower leg). With the cap it exhibits `B_s` as
self-biadjoint.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.4, p. 28, unnumbered
(definition within Definition 3.8).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.1, p. 17, prose (unnumbered).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered (Figure 18).
Catalogue: rt-def-cap-cup-morphisms, rt-def-cup-cap. -/
def cup (s : B) : 𝟙_ C ⟶ G.obj s ⊗ G.obj s := G.startDot s ≫ G.split s

/-- The cap `B_s ⊗ B_s → 𝟙` of colour `s`: the merging trivalent vertex followed by the end dot
(a trivalent vertex with a dot on its upper leg).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.4, p. 28, unnumbered
(definition within Definition 3.8).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.1, p. 17, prose (unnumbered).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §5.2, unnumbered (Figure 18).
Catalogue: rt-def-cap-cup-morphisms, rt-def-cup-cap. -/
def cap (s : B) : G.obj s ⊗ G.obj s ⟶ 𝟙_ C := G.merge s ≫ G.endDot s

/-- The polynomial `f ∈ R` placed in the leftmost region of the identity of `X`:
`X ≅ 𝟙 ⊗ X → 𝟙 ⊗ X ≅ X` with the box `f` in the leftmost region. Only when whiskering is
`k`-bilinear (`[MonoidalPreadditive C] [MonoidalLinear k C]`, as in `DiagrammaticHeckeModel`)
is `f · φ = polyLeft f Y ∘ φ` a left `R`-action on the Hom spaces; without these instances
`f ↦ polyLeft f X` need not be additive. A polynomial as a closed diagram is the box `G.box f`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.1, p. 16, prose (unnumbered).
Catalogue: rt-def-polynomial-morphism. -/
def polyLeft (f : 𝓡) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ (G.box f : 𝟙_ C ⟶ 𝟙_ C) ▷ X ≫ (λ_ X).hom

/-- The polynomial `f ∈ R` placed in the rightmost region of the identity of `X`:
`X ≅ X ⊗ 𝟙 → X ⊗ 𝟙 ≅ X` with the box `f` in the rightmost region. Only when whiskering is
`k`-bilinear (`[MonoidalPreadditive C] [MonoidalLinear k C]`, as in `DiagrammaticHeckeModel`)
is `φ · f = φ ∘ polyRight f X` a right `R`-action on the Hom spaces; without these instances
`f ↦ polyRight f X` need not be additive.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.1, p. 16, prose (unnumbered).
Catalogue: rt-def-polynomial-morphism. -/
def polyRight (f : 𝓡) (X : C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ (G.box f : 𝟙_ C ⟶ 𝟙_ C) ≫ (ρ_ X).hom

/-- The 4-valent vertex (crossing) of two distant colours `s, t` (`m_st = 2`):
`B_s ⊗ (B_t ⊗ 𝟙) → B_t ⊗ (B_s ⊗ 𝟙)`, the `2m_st`-valent generator of `(s, t)` on the
Bott–Samelson objects of the words `st` and `ts`. Its degree is 0.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.3, generators and relations
(3.31)-(3.36).
Catalogue: rt-def-crossing. -/
def crossing (s t : B) (hm : M s t = 2) :
    (([s, t] : List B).map G.obj).foldr (· ⊗ ·) (𝟙_ C) ⟶
      (([t, s] : List B).map G.obj).foldr (· ⊗ ·) (𝟙_ C) :=
  eqToHom (by simp only [braidWord, hm]; rfl) ≫
    G.vertex s t (by rintro rfl; rw [M.diagonal] at hm; omega) (by omega) ≫
      eqToHom (by simp only [braidWord, M.symmetric t s, hm]; rfl)

/-- The 6-valent vertex of two adjacent colours `s, t` (`m_st = 3`):
`B_t ⊗ (B_s ⊗ (B_t ⊗ 𝟙)) → B_s ⊗ (B_t ⊗ (B_s ⊗ 𝟙))`, the `2m_st`-valent generator of `(s, t)` on
the Bott–Samelson objects of `tst` and `sts` (Elias–Khovanov's `i(i+1)i → (i+1)i(i+1)` is
`s = i+1`, `t = i`; the reverse vertex is that of `(t, s)`). Its degree is 0.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.2, generators and relations
(3.26)-(3.30).
Catalogue: rt-def-6-valent-vertex. -/
def sixValentVertex (s t : B) (hm : M s t = 3) :
    (([t, s, t] : List B).map G.obj).foldr (· ⊗ ·) (𝟙_ C) ⟶
      (([s, t, s] : List B).map G.obj).foldr (· ⊗ ·) (𝟙_ C) :=
  eqToHom (by simp only [braidWord, hm]; rfl) ≫
    G.vertex s t (by rintro rfl; rw [M.diagonal] at hm; omega) (by omega) ≫
      eqToHom (by simp only [braidWord, M.symmetric t s, hm]; rfl)

end CoxeterMatrix.Realization.SoergelGenerators

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {B : Type u} {M : CoxeterMatrix B} {k : Type*} [CommRing k] {n : ℕ}
  {P : M.Realization k (Fin (n + 1) → k)} {C : Type*} [Category C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)

/-- The box generator `x_i` (`i = 1, …, n + 1`, here `Fin (n + 1)`) of `DC_1`: the box labelled
by the coordinate function `x_i ∈ 𝔥^*` of `𝔥 = k^{n+1}`, an endomorphism of the empty diagram
which acts on `R = k[x_1, …, x_{n+1}]` by multiplication by `x_i`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §3.1, p. 16, prose (unnumbered).
Catalogue: rt-def-box-generator. -/
def boxGenerator (i : Fin (n + 1)) : 𝟙_ C ⟶ 𝟙_ C :=
  G.box (SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i))

end CoxeterMatrix.Realization.SoergelGenerators

namespace CoxeterMatrix.Realization

open TensorProduct

variable {B : Type u} {M : CoxeterMatrix B} {k : Type w₁} {h : Type w₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

set_option hygiene false in
/-- `φ_s : R^s ⊗_k R → R ⊗_k R`, along which `B_s ⊗_R -` is restriction then extension. -/
local notation "φ[" s "]" => ((Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val
  (AlgHom.id k (SymmetricAlgebra k (Dual k h)))).toRingHom :
    P.invariantSubalgebra cs s ⊗[k] SymmetricAlgebra k (Dual k h) →+*
      SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h))

set_option maxSynthPendingDepth 3 in
/-- The dot `B_s → R` of colour `s` on Bott–Samelson bimodules (Libedinsky's `m_s`, the
multiplication): `f ⊗ g ↦ fg`, i.e. `(f ⊗ g') ⊗ m ↦ f g' m` on
`B_{[s]} = (R ⊗ R) ⊗_{R^s ⊗ R} R`. It is the counit at `R = B_{[]}` of the adjunction between
extension and restriction of scalars along `R^s ⊗ R → R ⊗ R`.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
Catalogue: rt-def-dot-generators,
rt-not-cap-cup-trivalent-vertex-generators-soergel-bimodule-categor. -/
noncomputable def bottSamelsonEndDot (s : B) : P.bottSamelson cs [s] ⟶ P.bottSamelson cs [] :=
  (ModuleCat.extendRestrictScalarsAdj.{max w₁ w₂} φ[s]).counit.app (P.bottSamelson cs [])

set_option maxSynthPendingDepth 3 in
/-- The split trivalent vertex `B_s → B_s B_s` of colour `s` on Bott–Samelson bimodules
(Libedinsky's `j_s^a`, the adjoint of the merge `j_s`): `f ⊗ g ↦ f ⊗ 1 ⊗ g`, i.e.
`x ⊗ m ↦ x ⊗ (1 ⊗ m)` from `B_{[s]}` to `B_{[s, s]} = (R ⊗ R) ⊗_{R^s ⊗ R} B_{[s]}`: extension of
scalars of the unit `m ↦ 1 ⊗ m` of the adjunction. Degree `-1` (not recorded).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
Catalogue: rt-not-cap-cup-trivalent-vertex-generators-soergel-bimodule-categor. -/
noncomputable def bottSamelsonSplit (s : B) : P.bottSamelson cs [s] ⟶ P.bottSamelson cs [s, s] :=
  (ModuleCat.extendScalars φ[s]).map
    ((ModuleCat.extendRestrictScalarsAdj.{max w₁ w₂} φ[s]).unit.app
      ((ModuleCat.restrictScalars φ[s]).obj (P.bottSamelson cs [])))

set_option hygiene false in
/-- `1 ⊗ 1 ∈ B_s = (R ⊗ R) ⊗_{R^s ⊗ R} R`. -/
local notation "e[" s "]" => ((1 : SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h))
    ⊗ₜ[_, φ[s]] (1 : SymmetricAlgebra k (Dual k h)) : P.bottSamelson cs [s])

set_option hygiene false in
/-- `α_s ⊗ 1 + 1 ⊗ α_s ∈ R ⊗ R`. -/
local notation "y[" s "]" => (SymmetricAlgebra.ι k (Dual k h) (P.root s) ⊗ₜ[k]
    (1 : SymmetricAlgebra k (Dual k h)) +
  (1 : SymmetricAlgebra k (Dual k h)) ⊗ₜ[k] SymmetricAlgebra.ι k (Dual k h) (P.root s))

set_option backward.isDefEq.respectTransparency false in
/-- A scalar of `A` slides across the tensor sign of `S ⊗_{A, f} N`: `(x f(a)) ⊗ n = x ⊗ (a n)`.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered (`B_s = R ⊗_{R^s} R`).
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem _root_.ModuleCat.ExtendScalars.mul_tmul {A S : Type*} [CommRing A] [CommRing S]
    (f : A →+* S) {N : ModuleCat.{w₁} A} (x : S) (a : A) (n : N) :
    (x * f a) ⊗ₜ[A,f] n = x ⊗ₜ[A,f] (a • n) := by
  let _ : Module A S := Module.compHom S f
  rw [mul_comm]
  exact TensorProduct.smul_tmul (R := A) a x n

/-- The simple reflection `s` acts on a linear form by `x ↦ x - x(α_s^∨) α_s`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem polyAction_simple_ι_sub (s : B) (x : Dual k h) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ x) =
      SymmetricAlgebra.ι k _ (x - x (P.coroot s) • P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  congr 1
  ext v
  simp only [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul,
    smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply, mul_comm]

/-- `α_s² ∈ R^s`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem mul_self_root_mem_invariantSubalgebra (s : B) :
    SymmetricAlgebra.ι k _ (P.root s) * SymmetricAlgebra.ι k _ (P.root s) ∈
      P.invariantSubalgebra cs s := by
  show P.polyAction cs (cs.simple s) _ = _
  rw [map_mul, P.polyAction_simple_ι_sub cs s, P.root_coroot, two_smul, sub_add_cancel_left,
    map_neg, neg_mul_neg]
  rfl

/-- When `2` is invertible, `R = R^s[α_s]`: a linear form `x` is
`½ (2x - x(α_s^∨) α_s) + ½ x(α_s^∨) α_s` with the first summand `s`-invariant.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem adjoin_insert_root_invariantSubalgebra [Invertible (2 : k)] (s : B) :
    Algebra.adjoin k (insert (SymmetricAlgebra.ι k _ (P.root s))
      (P.invariantSubalgebra cs s : Set (SymmetricAlgebra k (Dual k h)))) = ⊤ := by
  refine eq_top_iff.2 fun g hg ↦ ?_
  clear hg
  induction g using SymmetricAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | mul b c hb hc => exact Subalgebra.mul_mem _ hb hc
  | add b c hb hc => exact Subalgebra.add_mem _ hb hc
  | ι x =>
    have hx : SymmetricAlgebra.ι k _ x =
        (⅟2 : k) • SymmetricAlgebra.ι k _ ((2 : k) • x - x (P.coroot s) • P.root s) +
          (⅟2 * x (P.coroot s)) • SymmetricAlgebra.ι k _ (P.root s) := by
      rw [map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul, invOf_mul_self, one_smul,
        sub_add_cancel]
    have hinv : SymmetricAlgebra.ι k _ ((2 : k) • x - x (P.coroot s) • P.root s) ∈
        P.invariantSubalgebra cs s := by
      have h0 : ((2 : k) • x - x (P.coroot s) • P.root s) (P.coroot s) = 0 := by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, P.root_coroot,
          smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      show P.polyAction cs (cs.simple s) _ = _
      rw [P.polyAction_simple_ι_sub cs s, h0, zero_smul, sub_zero]
      rfl
    rw [hx]
    exact Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ hinv)) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _)

set_option maxSynthPendingDepth 3 in
/-- In `B_s`, an `s`-invariant polynomial slides across the tensor sign:
`(u ⊗ 1) · (1 ⊗ 1) = (1 ⊗ u) · (1 ⊗ 1)` for `u ∈ R^s`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem tmul_slide (s : B)
    (a : P.invariantSubalgebra cs s ⊗[k] SymmetricAlgebra k (Dual k h))
    (n : (ModuleCat.restrictScalars φ[s]).obj (P.bottSamelson cs [])) :
    ((φ[s] a) ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s]) =
      (((1 : SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) ⊗ₜ[_, φ[s]]
        (a • n)) : P.bottSamelson cs [s]) := by
  have := ModuleCat.ExtendScalars.mul_tmul φ[s]
    (N := (ModuleCat.restrictScalars φ[s]).obj (P.bottSamelson cs []))
    (1 : SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) a n
  rw [one_mul] at this
  exact this

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- An `s`-invariant polynomial acts on `1 ⊗ 1 ∈ B_s` in the same way from both sides.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem invariant_tmul_smul_one (s : B) (u : SymmetricAlgebra k (Dual k h))
    (hu : u ∈ P.invariantSubalgebra cs s) :
    (u ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h))) • e[s] =
      ((1 : SymmetricAlgebra k (Dual k h)) ⊗ₜ[k] u) • e[s] := by
  change ((u ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h)) * 1) ⊗ₜ[_, φ[s]]
      (1 : SymmetricAlgebra k (Dual k h)) : P.bottSamelson cs [s]) =
    (((1 : SymmetricAlgebra k (Dual k h)) ⊗ₜ[k] u * 1) ⊗ₜ[_, φ[s]]
      (1 : SymmetricAlgebra k (Dual k h)) : P.bottSamelson cs [s])
  rw [mul_one, mul_one]
  refine (P.tmul_slide cs s (⟨u, hu⟩ ⊗ₜ 1) (1 : SymmetricAlgebra k (Dual k h))).trans
    (Eq.trans ?_ (P.tmul_slide cs s (1 ⊗ₜ u) (1 : SymmetricAlgebra k (Dual k h))).symm)
  congr 1
  change Algebra.TensorProduct.lmul' k (u ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h))) *
      (1 : SymmetricAlgebra k (Dual k h)) =
    Algebra.TensorProduct.lmul' k ((1 : SymmetricAlgebra k (Dual k h)) ⊗ₜ[k] u) *
      (1 : SymmetricAlgebra k (Dual k h))
  simp only [Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul]

/-- If elements of `S` act on `e` in the same way from both sides and `b² ∈ S`, then so do all of
`k[S, b]` after multiplying by `b ⊗ 1 + 1 ⊗ b` (as `(b ⊗ 1 - 1 ⊗ b)(b ⊗ 1 + 1 ⊗ b)` is
`b² ⊗ 1 - 1 ⊗ b²`).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem tmul_mul_smul_comm_of_adjoin {A X : Type*} [CommRing A] [Algebra k A]
    [AddCommGroup X] [Module (A ⊗[k] A) X] (S : Subalgebra k A) (b : A) (e : X)
    (hS : ∀ u ∈ S, (u ⊗ₜ[k] (1 : A)) • e = ((1 : A) ⊗ₜ[k] u) • e) (hb : b * b ∈ S) (g : A)
    (hg : g ∈ Algebra.adjoin k (insert b (S : Set A))) :
    ((g ⊗ₜ[k] (1 : A)) * (b ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] b)) • e =
      (((1 : A) ⊗ₜ[k] g) * (b ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] b)) • e := by
  induction hg using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with rfl | hu
    · have e₁ : (u ⊗ₜ[k] (1 : A)) * (u ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] u) =
          (u * u) ⊗ₜ[k] (1 : A) + u ⊗ₜ[k] u := by
        simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have e₂ : ((1 : A) ⊗ₜ[k] u) * (u ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] u) =
          u ⊗ₜ[k] u + (1 : A) ⊗ₜ[k] (u * u) := by
        simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e₁, e₂, add_smul, add_smul, add_comm, hS _ hb]
    · rw [mul_comm, mul_smul, hS u hu, ← mul_smul, mul_comm]
  | algebraMap r =>
    rw [mul_comm, mul_smul, hS _ (S.algebraMap_mem r), ← mul_smul, mul_comm]
  | add c d _ _ hc hd =>
    rw [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, add_mul, add_smul, add_smul, hc,
      hd]
  | mul c d _ _ hc hd =>
    have e₁ : (c * d) ⊗ₜ[k] (1 : A) = c ⊗ₜ[k] (1 : A) * d ⊗ₜ[k] (1 : A) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have e₂ : (1 : A) ⊗ₜ[k] (c * d) = (1 : A) ⊗ₜ[k] d * (1 : A) ⊗ₜ[k] c := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm c]
    rw [e₁, e₂, mul_assoc, mul_smul, hd, ← mul_smul, mul_left_comm, mul_smul, hc, ← mul_smul,
      ← mul_assoc]

/-- If `c` is central on `e` (`(g ⊗ 1) c e = (1 ⊗ g) c e`), then `m ↦ (m ⊗ 1) c e` is
`R ⊗ R`-linear on the diagonal bimodule.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem tmul_mul_smul_lmul' {A X : Type*} [CommRing A] [Algebra k A] [AddCommGroup X]
    [Module (A ⊗[k] A) X] (c : A ⊗[k] A) (e : X)
    (hc : ∀ g : A, ((g ⊗ₜ[k] (1 : A)) * c) • e = (((1 : A) ⊗ₜ[k] g) * c) • e)
    (x : A ⊗[k] A) (m : A) :
    ((Algebra.TensorProduct.lmul' k x * m) ⊗ₜ[k] (1 : A) * c) • e =
      x • ((m ⊗ₜ[k] (1 : A) * c) • e) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, TensorProduct.zero_tmul, zero_mul, zero_smul, zero_smul]
  | tmul f g =>
    have e₁ : (Algebra.TensorProduct.lmul' k (f ⊗ₜ[k] g) * m) ⊗ₜ[k] (1 : A) =
        (f * m) ⊗ₜ[k] (1 : A) * g ⊗ₜ[k] (1 : A) := by
      rw [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        mul_right_comm]
    have e₂ : f ⊗ₜ[k] g * m ⊗ₜ[k] (1 : A) = (f * m) ⊗ₜ[k] (1 : A) * (1 : A) ⊗ₜ[k] g := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        mul_one, one_mul]
    rw [e₁, ← mul_smul, ← mul_assoc, e₂, mul_assoc, mul_smul, hc, ← mul_smul, ← mul_assoc,
      mul_assoc]
  | add x x' hx hx' => rw [map_add, add_mul, TensorProduct.add_tmul, add_mul, add_smul, hx, hx',
      add_smul]

/-- Centrality on `e` is preserved by scaling `c` by `r ∈ k`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem tmul_mul_smul_comm_smul {A X : Type*} [CommRing A] [Algebra k A] [AddCommGroup X]
    [Module (A ⊗[k] A) X] (r : k) (c : A ⊗[k] A) (e : X)
    (hc : ∀ g : A, ((g ⊗ₜ[k] (1 : A)) * c) • e = (((1 : A) ⊗ₜ[k] g) * c) • e) (g : A) :
    ((g ⊗ₜ[k] (1 : A)) * (r • c)) • e = (((1 : A) ⊗ₜ[k] g) * (r • c)) • e := by
  rw [Algebra.smul_def, mul_left_comm, mul_smul, hc, ← mul_smul, mul_left_comm]

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- When `2` is invertible, `α_s ⊗ 1 + 1 ⊗ α_s` commutes with `R` in `B_s`:
`(g ⊗ 1)(α_s ⊗ 1 + 1 ⊗ α_s) = (1 ⊗ g)(α_s ⊗ 1 + 1 ⊗ α_s)` in `R ⊗_{R^s} R`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Definition obligation of `bottSamelsonStartDot` and `bottSamelsonRootDot` (their
`map_smul'`). -/
private theorem root_tmul_mul_smul_comm [Invertible (2 : k)] (s : B)
    (g : SymmetricAlgebra k (Dual k h)) :
    ((g ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h))) * y[s]) • e[s] =
      (((1 : SymmetricAlgebra k (Dual k h)) ⊗ₜ[k] g) * y[s]) • e[s] :=
  tmul_mul_smul_comm_of_adjoin (P.invariantSubalgebra cs s) _ _
    (P.invariant_tmul_smul_one cs s) (P.mul_self_root_mem_invariantSubalgebra cs s) g
    (by rw [P.adjoin_insert_root_invariantSubalgebra cs s]; trivial)

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- The dot `R → B_s` of colour `s` on Bott–Samelson bimodules in Libedinsky's normalisation
(`m_s^a`, the adjoint of the multiplication `m_s`): `1 ↦ α_s ⊗ 1 + 1 ⊗ α_s`, i.e.
`m ↦ (m ⊗ 1)(α_s ⊗ 1 + 1 ⊗ α_s)` in `B_s = R ⊗_{R^s} R`. It needs `2` invertible in `k`: the
`R`-bilinearity is the centrality of `α_s ⊗ 1 + 1 ⊗ α_s`, proved from `R = R^s[α_s]`. Degree `1`
(not recorded).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
Catalogue: rt-not-cap-cup-trivalent-vertex-generators-soergel-bimodule-categor. -/
noncomputable def bottSamelsonRootDot [Invertible (2 : k)] (s : B) :
    P.bottSamelson cs [] ⟶ P.bottSamelson cs [s] :=
  ModuleCat.ofHom (X := P.bottSamelson cs []) (Y := P.bottSamelson cs [s]) ({
      toFun := fun m : SymmetricAlgebra k (Dual k h) ↦
        (m ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h)) * y[s]) • e[s]
      map_add' := fun (m m' : SymmetricAlgebra k (Dual k h)) ↦ by
        simp only [TensorProduct.add_tmul, add_mul, add_smul]
      map_smul' := fun x (m : SymmetricAlgebra k (Dual k h)) ↦ by
        change ((Algebra.TensorProduct.lmul' k x * m) ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h)) *
          y[s]) • e[s] = x • ((m ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h)) * y[s]) • e[s])
        exact tmul_mul_smul_lmul' (X := P.bottSamelson cs [s]) _ _
          (P.root_tmul_mul_smul_comm cs s) x m } :
      P.bottSamelson cs [] →ₗ[_] P.bottSamelson cs [s])

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- The dot `R → B_s` of colour `s` on Bott–Samelson bimodules (the start dot), for `2`
invertible in `k`: `1 ↦ ½(α_s ⊗ 1 + 1 ⊗ α_s)`, i.e. `m ↦ (m ⊗ 1) · ½(α_s ⊗ 1 + 1 ⊗ α_s)` in
`B_s = R ⊗_{R^s} R`. Followed by the end dot `bottSamelsonEndDot` it is multiplication by `α_s`
(the barbell). Degree `1` (not recorded).
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §4.3, pp. 23–24, prose; §5.2.
Catalogue: rt-def-dot-generators. -/
noncomputable def bottSamelsonStartDot [Invertible (2 : k)] (s : B) :
    P.bottSamelson cs [] ⟶ P.bottSamelson cs [s] :=
  ModuleCat.ofHom (X := P.bottSamelson cs []) (Y := P.bottSamelson cs [s]) ({
      toFun := fun m : SymmetricAlgebra k (Dual k h) ↦
        (m ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h)) * (⅟2 : k) • y[s]) • e[s]
      map_add' := fun (m m' : SymmetricAlgebra k (Dual k h)) ↦ by
        simp only [TensorProduct.add_tmul, add_mul, add_smul]
      map_smul' := fun x (m : SymmetricAlgebra k (Dual k h)) ↦ by
        change ((Algebra.TensorProduct.lmul' k x * m) ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h)) *
          (⅟2 : k) • y[s]) • e[s] =
          x • ((m ⊗ₜ[k] (1 : SymmetricAlgebra k (Dual k h)) * (⅟2 : k) • y[s]) • e[s])
        exact tmul_mul_smul_lmul' (X := P.bottSamelson cs [s]) _ _
          (tmul_mul_smul_comm_smul _ _ _ (P.root_tmul_mul_smul_comm cs s)) x m } :
      P.bottSamelson cs [] →ₗ[_] P.bottSamelson cs [s])

end CoxeterMatrix.Realization

namespace QuadraticMap

variable {R V : Type*} [CommRing R] [PartialOrder R] [AddCommGroup V] [Module R V]

/-- A form `Q` on `V` is `(-1)^{m/2}`-definite: for `m` even, `(-1)^{m/2} Q` is positive definite
(`(-1)^{m/2} Q(v) > 0` for `v ≠ 0`); for `m` odd, by convention, `V = 0`. On the zero space every
form is `(-1)^{m/2}`-definite for every `m`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered (remark after
Theorem 1.4).
Catalogue: rt-not-convention-m-2-definite-odd-m-means-zero. -/
def IsSignDefinite (Q : QuadraticMap R V R) (m : ℤ) : Prop :=
  (Even m → ((-1 : R) ^ (m / 2).natAbs • Q).PosDef) ∧ (Odd m → ∀ v : V, v = 0)

end QuadraticMap
