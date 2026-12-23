import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.RepresentationTheory.GeometricLanglands.Laumon
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Operations

noncomputable section

universe u
open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The Plücker relations on forms `x_i : Λ^i E → N_i`, `0 < i ≤ k`: for `0 < m ≤ b ≤ a ≤ k`,
`x_a(v) ⊗ x_b(w) = Σ x_a(v') ⊗ x_b(w')`, over the exchanges of `w_1, …, w_m` with `m` of the `v`'s
in order (Sylvester). Over a field, for nonzero `x_i`: the `x_i` come from a flag `E ↠ ⋯`.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
See more: glc-ii-kac-moody-fle, §9.2.1.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
def _root_.AlternatingMap.IsPlucker {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    {N : ℕ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (k : ℕ)
    (x : ∀ i, 0 < i → i ≤ k → E [⋀^Fin i]→ₗ[R] N i) : Prop :=
  ∀ a b (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ k) m (hm : m ≤ b), 0 < m →
    ∀ (v : Fin a → E) (w : Fin b → E),
      x a (hb.trans_le hba) ha v ⊗ₜ[R] x b hb (hba.trans ha) w =
        ∑ s ∈ Finset.univ.powersetCard m, if h : s.card = m then
          x a (hb.trans_le hba) ha (Function.extend (s.orderEmbOfFin h) (w ∘ Fin.castLE hm) v) ⊗ₜ
            x b hb (hba.trans ha) (Function.extend (Fin.castLE hm) (v ∘ s.orderEmbOfFin h) w)
        else 0

/-- A morphism `Λ^i E ⟶ N` of `O_Y`-modules, by the universal property of the sheafified exterior
power: `O(U)`-alternating maps `E(U)^i → N(U)` compatible with restriction.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
See more: glc-ii-kac-moody-fle, §9.2.1.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
structure Scheme.Modules.AlternatingHom {Y : Scheme.{u}} (E N : Y.Modules) (i : ℕ) where
  /-- The map on sections over `U`. -/ app (U : Y.Opens) : Γ(E, U) [⋀^Fin i]→ₗ[Γ(Y, U)] Γ(N, U)
  naturality {U V : Y.Opens} (h : V ≤ U) (v : Fin i → Γ(E, U)) :
    app V (fun j ↦ E.presheaf.map (homOfLE h).op (v j)) = N.presheaf.map (homOfLE h).op (app U v)

/-- `κ : Λ^i E → N` is nonzero on every fibre of `π : Y → Z`: over each `t` there is `y` where
`κ` is onto (spans `N(V)`, `V` affine near `y`): FGV's injectivity of `N^* → Λ^i E^*` on fibres.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
See more: glc-ii-kac-moody-fle, §9.2.1.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
def Scheme.Modules.AlternatingHom.IsFibrewiseNonzero {Y Z : Scheme.{u}} {E N : Y.Modules} {i : ℕ}
    (κ : E.AlternatingHom N i) (π : Y ⟶ Z) : Prop :=
  ∀ t, ∃ y, π y = t ∧ ∃ U : Y.Opens, y ∈ U ∧ ∀ V ≤ U, IsAffineOpen V →
    Submodule.span Γ(Y, V) (Set.range (κ.app V)) = ⊤

/-- A torsor under the diagonalizable group with character group `Λ`, in Tannakian form: line
bundles `L^χ` with `L^0 ≅ O` and `L^{χ+ψ} ≅ L^χ ⊗ L^ψ` (coherence of these not imposed).
See more: glc-iii-parabolic-induction, §8.8.14.
Catalogue: rt-not-shift-special-case-p-z-m-p. -/
structure Scheme.CharacterLineBundles (Y : Scheme.{u}) (Λ : Type*) [AddCommGroup Λ] where
  /-- `L^χ = P ×^{Z} χ`. -/ line : Λ → Y.Modules
  line_rank (χ) : Laumon.IsLocallyFreeWithRank (fun _ ↦ 1) (line χ)
  zero : line 0 ≅ SheafOfModules.unit Y.ringCatSheaf
  add (χ ψ) : line (χ + ψ) ≅ Scheme.Modules.tensorObj (line χ) (line ψ)

/-- The `ℤ`-powers `Ω^a` of the canonical bundle `Ω_{X/R}` of `f : X ⟶ Spec R`: line bundles `L^a`
with the group law, and `L^1 ≅ Ω_{X/R}`.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
structure Scheme.CanonicalPowers {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)
    extends X.CharacterLineBundles ℤ where
  /-- `L^1 ≅ Ω_{X/R}`. -/ one : line 1 ≅ Scheme.relativeDifferentials f

/-- The `ℤ`-powers `(ω_X^{1/2})^a` of a theta characteristic `θ`, i.e. the `𝔾_m`-torsor of
`ω_X^{1/2}`: line bundles `L^a` with the group law, and `L^1 ≅ θ.root`.
See more: glc-iii-parabolic-induction, §8.8.14.
Catalogue: rt-not-shift-special-case-p-z-m-p. -/
structure Scheme.ThetaCharacteristic.Powers {R : CommRingCat.{u}} {X : Scheme.{u}}
    {f : X ⟶ Spec R} (θ : Scheme.ThetaCharacteristic f) extends X.CharacterLineBundles ℤ where
  /-- `L^1 ≅ ω_X^{1/2}`. -/ one : line 1 ≅ θ.root

namespace Drinfeld

open Laumon

variable {X S : Scheme.{u}} (p : X ⟶ S) (T : Over S)

/-- `Q_k(T)` twisted by `L`: a rank-`n` bundle `E = M^*`, fibrewise nonzero `κ_i^* : Λ^i E → L_i`
(`0 < i ≤ k`) with the Plücker relations. At `k = n`, `L_i` dual to `L^{ω̌_i}_{F_T}`, this is FGV's
`Q = ⊔_D Bun_N^{F_T(D)}`; `Bun_N^{F_T}` is the locus where `κ_n` is an isomorphism (`±ω̌_n` are
both dominant for `GL_n`).
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
structure PluckerData (L : ℕ → (family p T).Modules) (n k : ℕ) : Type (u + 1) where
  /-- `E = M^*`, the dual of the source's `M`. -/ dual : (family p T).Modules
  dual_rank : IsLocallyFreeWithRank (fun _ ↦ n) dual
  /-- `κ_i^*`. -/ kappa (i : ℕ) (hi : 0 < i) (hk : i ≤ k) : dual.AlternatingHom (L i) i
  nonzero (i hi hk) : (kappa i hi hk).IsFibrewiseNonzero (pullback.snd p T.hom)
  plucker (V : (family p T).Opens) : IsAffineOpen V →
    AlternatingMap.IsPlucker (N := fun i ↦ Γ(L i, V)) k fun i hi hk ↦ (kappa i hi hk).app V

/-- `(n-1) + (n-2) + ⋯ + (n-i)`, the power of `Ω` in the source of `s_i`.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
See more: glc-ii-kac-moody-fle, §9.2.1.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
def pluckerDegree (n i : ℕ) : ℕ := ∑ j ∈ Finset.range i, (n - 1 - j)

/-- Gaitsgory's `Q_k(T)`, `F_T = (Ω^{n-1}, …, Ω, O)`: `κ_i^* : Λ^i M^* → Ω^{-(n-1)-⋯-(n-i)}`,
`i ≤ k`, for line bundles `ω.line a = Ω^a`; `Q_1 = Bun'_n`, `Q_n = Q = Bun_N^{F_T}` (FGV's `Q`).
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
abbrev InterpolatingQ (ω : X.CharacterLineBundles ℤ) (n k : ℕ) : Type (u + 1) :=
  PluckerData p T (fun i ↦ family.const p T (ω.line (-(pluckerDegree n i : ℤ)))) n k

/-- FGV's `Q(T)`, Drinfeld's compactification `Bun_N^{F_T}`, the top `Q_n` of the tower.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
See more: glc-ii-kac-moody-fle, §9.2.1.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
abbrev DrinfeldQ (ω : X.CharacterLineBundles ℤ) (n : ℕ) : Type (u + 1) :=
  InterpolatingQ p T ω n n

/-- FGV's `Q(T)` for a curve `f : X ⟶ Spec R`: `DrinfeldQ` twisted by the powers of `Ω_{X/R}`.
See more: fgv-whittaker-patterns, §4.1, unnumbered.
Catalogue: rt-con-drinfeld-compactification-bun-n. -/
abbrev DrinfeldQ.Canonical {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R)
    (T : Over (Spec R)) (Ω : Scheme.CanonicalPowers f) (n : ℕ) : Type (u + 1) :=
  DrinfeldQ f T Ω.toCharacterLineBundles n

/-- The graph `T → X_T` of a `T`-point `x` of `X` over `S`.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-stack-q. -/
def graph (x : T ⟶ Over.mk p) : T.left ⟶ family p T :=
  pullback.lift x.left (𝟙 T.left) (by simpa using Over.w x)

/-- `d^j_1 + ⋯ + d^j_i`, the multiplicity of `x_j` in the twist of `s_i`, for `μ_j = (d^j_l)_l`.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-stack-q. -/
def partialWeight {n m : ℕ} (μ : Fin m → Fin n → ℤ) (j : Fin m) (i : ℕ) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l.val < i), μ j l

/-- `Q̄^{μ,x}(T)`: the points of `Q` whose `s_i` extend over `Ω^{d_i}(Σ_j c^j_i x_j)`, i.e. each
`κ_i^*` vanishes to order `c^j_i = d^j_1 + ⋯ + d^j_i ≥ 0` along the graph of `x_j`.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-stack-q. -/
structure DrinfeldQ.Twisted (ω : X.CharacterLineBundles ℤ) (n : ℕ) {m : ℕ} (μ : Fin m → Fin n → ℤ)
    (_ : ∀ j i, 0 ≤ partialWeight μ j i) (x : Fin m → (T ⟶ Over.mk p))
    extends DrinfeldQ p T ω n where
  vanish (i hi hk) (V : (family p T).Opens) (_ : IsAffineOpen V) (v : Fin i → Γ(dual, V)) :
    (kappa i hi hk).app V v ∈ (∏ j, RingHom.ker ((graph p T (x j)).app V).hom ^
      (partialWeight μ j i).toNat) • (⊤ : Submodule Γ(family p T, V) _)

/-- `Q̄^μ(T)`: `x = (x_j)` with pairwise disjoint graphs and a point of `Q̄^{μ,x}(T)`. The marked points
have no order: locally on `T`, a morphism (`Marked.Hom`) permutes the `x_j` preserving `μ`, so that `Q̄^μ`
lies over `X^μ`. Families whose marked points are sections only over an étale cover of `T`, which the
source's stack also has, are left out.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-stack-q. -/
structure DrinfeldQ.Marked (ω : X.CharacterLineBundles ℤ) (n : ℕ) {m : ℕ} (μ : Fin m → Fin n → ℤ)
    (hμ : ∀ j i, 0 ≤ partialWeight μ j i) where
  /-- The marked points `x_j`. -/ pts : Fin m → (T ⟶ Over.mk p)
  disjoint : Pairwise fun j l ↦
    Disjoint (Set.range (graph p T (pts j))) (Set.range (graph p T (pts l)))
  /-- The point of `Q̄^{μ,x}`. -/ point : DrinfeldQ.Twisted p T ω n μ hμ pts

variable {p T} {L : ℕ → (family p T).Modules} {n k : ℕ}

/-- An isomorphism of points of `Q_k(T)`: `E ≅ E'` carrying each `κ'_i` to `κ_i`.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
@[ext]
structure PluckerData.Hom (q q' : PluckerData p T L n k) where
  /-- `E ≅ E'`. -/ iso : q.dual ≅ q'.dual
  comm (i hi hk) (U : (family p T).Opens) (v : Fin i → Γ(q.dual, U)) :
    (q'.kappa i hi hk).app U (fun j ↦ iso.hom.app U (v j)) = (q.kappa i hi hk).app U v

/-- `Q_k(T)` is a groupoid.
See more: gaitsgory-vanishing-conjecture, §4.1, unnumbered.
Catalogue: rt-def-interpolating-stacks-q-k-between-bun-n-q. -/
instance PluckerData.instGroupoid : Groupoid (PluckerData p T L n k) where
  Hom := PluckerData.Hom
  id _ := ⟨Iso.refl _, fun _ _ _ _ _ ↦ rfl⟩
  comp φ ψ := ⟨φ.iso ≪≫ ψ.iso, fun i hi hk U v ↦ (ψ.comm i hi hk U _).trans (φ.comm i hi hk U v)⟩
  inv φ := ⟨φ.iso.symm, fun i hi hk U v ↦ by
    rw [← φ.comm i hi hk U]; congr 1; funext j
    exact congrArg (fun f ↦ Scheme.Modules.Hom.app f U (v j)) φ.iso.inv_hom_id⟩
  id_comp φ := PluckerData.Hom.ext (Iso.refl_trans _)
  comp_id φ := PluckerData.Hom.ext (Iso.trans_refl _)
  assoc _ _ _ := PluckerData.Hom.ext (Iso.trans_assoc _ _ _)
  inv_comp φ := PluckerData.Hom.ext (Iso.symm_self_id _)
  comp_inv φ := PluckerData.Hom.ext (Iso.self_symm_id _)

variable {ω : X.CharacterLineBundles ℤ} {m : ℕ} {μ : Fin m → Fin n → ℤ}
  {hμ : ∀ j i, 0 ≤ partialWeight μ j i}

/-- `Q̄^{μ,x}(T)` is a groupoid: the full subgroupoid of `Q(T)` on its points.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-stack-q. -/
instance DrinfeldQ.Twisted.instGroupoid {x : Fin m → (T ⟶ Over.mk p)} :
    Groupoid (DrinfeldQ.Twisted p T ω n μ hμ x) :=
  inferInstanceAs (Groupoid (InducedCategory (DrinfeldQ p T ω n) DrinfeldQ.Twisted.toPluckerData))

/-- A morphism of `Q̄^μ(T)`: an isomorphism of the underlying points of `Q`, and near every point of `T` a
permutation `σ` of the marked points with `μ ∘ σ = μ` and `x' ∘ σ = x`. It is locally constant, but may
differ from one connected component of `T` to the next.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-stack-q. -/
@[ext]
structure DrinfeldQ.Marked.Hom (q q' : DrinfeldQ.Marked p T ω n μ hμ) where
  /-- The permutation `σ` at a point of `T`. -/ perm : T.left → Equiv.Perm (Fin m)
  weight (t j) : μ (perm t j) = μ j
  pts (t) : ∃ U : T.left.Opens, t ∈ U ∧ (∀ s ∈ U, perm s = perm t) ∧
    ∀ j, U.ι ≫ (q'.pts (perm t j)).left = U.ι ≫ (q.pts j).left
  /-- The isomorphism of points of `Q`. -/ iso : q.point.toPluckerData ⟶ q'.point.toPluckerData

/-- `Q̄^μ(T)` is a groupoid.
See more: fgv-whittaker-patterns, §4.8, unnumbered.
Catalogue: rt-con-stack-q. -/
instance DrinfeldQ.Marked.instGroupoid : Groupoid (DrinfeldQ.Marked p T ω n μ hμ) where
  Hom := DrinfeldQ.Marked.Hom
  id _ := ⟨1, fun _ _ ↦ rfl, fun _ ↦ ⟨⊤, trivial, fun _ _ ↦ rfl, fun _ ↦ rfl⟩, 𝟙 _⟩
  comp φ ψ := ⟨fun t ↦ (φ.perm t).trans (ψ.perm t),
    fun t j ↦ (ψ.weight t _).trans (φ.weight t j), fun t ↦ by
      obtain ⟨U, hU, hs, hp⟩ := φ.pts t
      obtain ⟨V, hV, hs', hp'⟩ := ψ.pts t
      refine ⟨U ⊓ V, ⟨hU, hV⟩, fun s h ↦ by rw [hs s h.1, hs' s h.2], fun j ↦ ?_⟩
      have h := congrArg (Scheme.homOfLE _ (inf_le_right : U ⊓ V ≤ V) ≫ ·) (hp' (φ.perm t j))
      have h' := congrArg (Scheme.homOfLE _ (inf_le_left : U ⊓ V ≤ U) ≫ ·) (hp j)
      simp only [Scheme.homOfLE_ι_assoc] at h h'
      exact h.trans h', φ.iso ≫ ψ.iso⟩
  inv φ := ⟨fun t ↦ (φ.perm t).symm,
    fun t j ↦ by simpa using (φ.weight t ((φ.perm t).symm j)).symm, fun t ↦ by
      obtain ⟨U, hU, hs, hp⟩ := φ.pts t
      exact ⟨U, hU, fun s h ↦ by rw [hs s h], fun j ↦ by
        simpa using (hp ((φ.perm t).symm j)).symm⟩, inv φ.iso⟩
  id_comp φ := DrinfeldQ.Marked.Hom.ext (funext fun _ ↦ Equiv.refl_trans _) (Category.id_comp _)
  comp_id φ := DrinfeldQ.Marked.Hom.ext (funext fun _ ↦ Equiv.trans_refl _) (Category.comp_id _)
  assoc _ _ _ := DrinfeldQ.Marked.Hom.ext (funext fun _ ↦ Equiv.trans_assoc _ _ _)
    (Category.assoc _ _ _)
  inv_comp φ := DrinfeldQ.Marked.Hom.ext (funext fun _ ↦ Equiv.symm_trans_self _)
    (IsIso.inv_hom_id _)
  comp_inv φ := DrinfeldQ.Marked.Hom.ext (funext fun _ ↦ Equiv.self_trans_symm _)
    (IsIso.hom_inv_id _)

end Drinfeld

namespace Scheme.CharacterLineBundles

variable {Y : Scheme.{u}} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']

/-- The torsor induced along `φ^∨`, for `φ : Λ' →+ Λ` dual to a map of groups: `χ ↦ L^{φ χ}`.
See more: glc-iii-parabolic-induction, §8.8.14.
Catalogue: rt-not-shift-special-case-p-z-m-p. -/
def induce (P : Y.CharacterLineBundles Λ) (φ : Λ' →+ Λ) : Y.CharacterLineBundles Λ' where
  line χ := P.line (φ χ)
  line_rank χ := P.line_rank (φ χ)
  zero := eqToIso (congrArg P.line (map_zero φ)) ≪≫ P.zero
  add χ ψ := eqToIso (congrArg P.line (map_add φ χ ψ)) ≪≫ P.add (φ χ) (φ ψ)

/-- `τ_M(P)`: the Chevalley involution acts on `Z_M` by inversion, so `τ_M(P)^χ = P^{-χ}`.
See more: glc-iii-parabolic-induction, §8.8.14.
Catalogue: rt-not-shift-special-case-p-z-m-p. -/
def chevalleyTranslate (P : Y.CharacterLineBundles Λ) : Y.CharacterLineBundles Λ :=
  P.induce (-AddMonoidHom.id Λ)

end Scheme.CharacterLineBundles

/-- `ρ_P(ω_X)`: the `Z_M`-torsor induced from `ω_X^{1/2}` (the powers `half` of a theta
characteristic `θ` of the curve `f : X ⟶ Spec R`) along `2ρ̌_P : 𝔾_m → Z_M`, i.e.
`χ ↦ (ω_X^{1/2})^{⟨χ, 2ρ̌_P⟩}`, `Λ = X^*(Z_M)`.
See more: glc-iii-parabolic-induction, §8.8.14.
Catalogue: rt-not-shift-special-case-p-z-m-p. -/
def Scheme.ThetaCharacteristic.Powers.rhoShift {R : CommRingCat.{u}} {X : Scheme.{u}}
    {f : X ⟶ Spec R} {θ : Scheme.ThetaCharacteristic f} {Λ : Type*} [AddCommGroup Λ]
    (half : θ.Powers) (twoRhoCheckP : Λ →+ ℤ) : X.CharacterLineBundles Λ :=
  half.induce twoRhoCheckP

end AlgebraicGeometry
