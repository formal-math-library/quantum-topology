import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center
import Canon.RepresentationTheory.GeometricLanglands.Oper.Poisson
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.RingTheory.Bialgebra.Hom

noncomputable section

namespace AlgebraicGeometry

variable {k R P H : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing P] [Algebra k P]
  [Algebra R P] [IsScalarTower k R P] [CommRing H] [HopfAlgebra k H]

/-- A reduction `F_B = Spec P/J ⊂ F = Spec P` of an affine `G`-torsor to a closed subgroup
`B = Spec H/I_B ⊂ G` (`F⁰_B ⊂ F⁰_G`): `P/J` and `H/I_B` are presented by surjections
`q : P → P_B` (`J = ker q`) and `π : H → H_B` (a bialgebra map, so `I_B = ker π` is a Hopf ideal),
with an `AffineTorsor` structure on `P_B` under `H_B` whose coaction is induced by that of `F`,
`ρ_B ∘ q = (q ⊗ π) ∘ ρ`; hence `ρ(J) ⊂ J ⊗ H + P ⊗ I_B`.
See more: beilinson-drinfeld-hitchin, §3.5.16, unnumbered.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
structure AffineTorsor.Reduction (F : AffineTorsor k R P H) (PB HB : Type*) [CommRing PB]
    [Algebra k PB] [Algebra R PB] [IsScalarTower k R PB] [CommRing HB] [HopfAlgebra k HB] where
  /-- Restriction of functions to `F_B`, `P → P_B = P/J`. -/
  q : P →ₐ[R] PB
  /-- `q` is onto: `F_B` is a closed subscheme of `F`. -/
  q_surjective : Function.Surjective q
  /-- Restriction of functions to `B`, `H → H_B = H/I_B`. -/
  π : H →ₐc[k] HB
  /-- `π` is onto: `B` is a closed subgroup of `G`. -/
  π_surjective : Function.Surjective π
  /-- The `B`-torsor `F_B = Spec P_B → Spec R`. -/
  torsor : AffineTorsor k R PB HB
  /-- The coaction of `F_B` is induced by that of `F`: `ρ_B ∘ q = (q ⊗ π) ∘ ρ`. -/
  coaction_q (p : P) : torsor.coaction (q p) =
    TensorProduct.map (q.restrictScalars k).toLinearMap π.toLinearMap (F.coaction p)

/-- The affine torsor underlying a torsor with `Der O`-action (the action forgotten).
See more: beilinson-drinfeld-hitchin, §3.5.11, unnumbered.
Catalogue: rt-def-lie-algebroid-ag-infinitesimal-symmetries-f0-g. -/
def DerOTorsor.toAffineTorsor (F : DerOTorsor k R P H) : AffineTorsor k R P H where
  coaction := F.coaction
  coaction_counit := F.coaction_counit
  coaction_coassoc := F.coaction_coassoc
  bijective := F.bijective
  faithfullyFlat := F.faithfullyFlat

end AlgebraicGeometry

namespace Derivation

/-- The relative tangent sheaf `Θ_{S/Y}` of `Spec B → Spec A` over `k`: the derivations of `B`
vanishing on `A`, the kernel of `Θ_S → Der_k(A, B) (= π^*Θ_Y for A smooth)`.
See more: beilinson-drinfeld-hitchin, §1.1.2, unnumbered.
Catalogue: rt-def-relative-tangent-sheaf. -/
def relativeTangent (k A B : Type*) [CommRing k] [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] : Submodule B (Derivation k B B) :=
  LinearMap.ker (compAlgebraMapL k A B B)

variable {k R P H : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing P] [Algebra k P]
  [Algebra R P] [IsScalarTower k R P] [CommRing H] [HopfAlgebra k H]
  (F : AlgebraicGeometry.AffineTorsor k R P H)

/-- `𝔤^univ` (sections of the `F⁰_G`-twist of `𝔤`): the vertical symmetries, an ideal of
`A_G = E_F`, the kernel of the anchor in `0 → 𝔤^univ → A_G → Der R → 0`.
See more: beilinson-drinfeld-hitchin, §3.5.11, unnumbered.
Catalogue: rt-def-lie-algebroid-ag-infinitesimal-symmetries-f0-g. -/
def verticalSymmetries : LieIdeal k (atiyahAlgebroid F) where
  carrier := {D | ∀ r : R, (D : Derivation k P P) (algebraMap R P r) = 0}
  add_mem' {D₁ D₂} h₁ h₂ r := by
    change (D₁ : Derivation k P P) _ + (D₂ : Derivation k P P) _ = 0
    rw [h₁ r, h₂ r, add_zero]
  zero_mem' _ := Derivation.zero_apply _
  smul_mem' c {D} h r := by
    change c • (D : Derivation k P P) _ = 0
    rw [h r, smul_zero]
  lie_mem {x D} h r := by
    obtain ⟨a, ha⟩ := x.2.1 r
    rw [LieSubalgebra.coe_bracket, Derivation.commutator_apply, h r, map_zero, ← ha, h a, sub_zero]

/-- `Der O → A_G`: the `Der O`-action on `F⁰_G` by infinitesimal symmetries, `ξ ↦ derP ξ`
(it preserves the functions on the base and commutes with the coaction), a Lie algebra map.
See more: beilinson-drinfeld-hitchin, §3.5.11, unnumbered.
Catalogue: rt-def-lie-algebroid-ag-infinitesimal-symmetries-f0-g. -/
def derOToAtiyah (F : AlgebraicGeometry.DerOTorsor k R P H) :
    Derivation k (PowerSeries k) (PowerSeries k) →ₗ⁅k⁆ atiyahAlgebroid F.toAffineTorsor where
  toFun ξ := ⟨F.derP ξ, fun r => ⟨F.derA ξ r, (F.derP_algebraMap ξ r).symm⟩, F.coaction_derP ξ⟩
  map_add' ξ η := Subtype.ext (_root_.map_add F.derP ξ η)
  map_smul' c ξ := Subtype.ext (_root_.map_smul F.derP c ξ)
  map_lie' {ξ η} := Subtype.ext (LieHom.map_lie F.derP ξ η)

variable {PB HB : Type*} [CommRing PB] [Algebra k PB] [Algebra R PB] [IsScalarTower k R PB]
  [CommRing HB] [HopfAlgebra k HB] (E : F.Reduction PB HB)

/-- `A_B`: the symmetries of `F⁰_G` preserving the reduction `F⁰_B = Spec P/J`, `D(J) ⊂ J`
(`J = ker q`).
See more: beilinson-drinfeld-hitchin, §3.5.16, unnumbered.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
def borelSymmetries : LieSubalgebra k (atiyahAlgebroid F) where
  carrier := {D | ∀ p ∈ RingHom.ker E.q, (D : Derivation k P P) p ∈ RingHom.ker E.q}
  zero_mem' _ _ := (RingHom.ker E.q).zero_mem
  add_mem' {D₁ D₂} h₁ h₂ p hp := (RingHom.ker E.q).add_mem (h₁ p hp) (h₂ p hp)
  smul_mem' c {D} h p hp := (RingHom.ker E.q).smul_of_tower_mem c (h p hp)
  lie_mem' {D₁ D₂} h₁ h₂ p hp := by
    rw [LieSubalgebra.coe_bracket, Derivation.commutator_apply]
    exact (RingHom.ker E.q).sub_mem (h₁ _ (h₂ p hp)) (h₂ _ (h₁ p hp))

/-- `𝔟^univ` (sections of the `F⁰_B`-twist of `𝔟`): the vertical symmetries in `A_B`.
See more: beilinson-drinfeld-hitchin, §3.5.16, unnumbered.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
def borelVertical : LieIdeal k (borelSymmetries F E) :=
  LieIdeal.comap (borelSymmetries F E).incl (verticalSymmetries F)

/-- `𝔫^univ = [𝔟^univ, 𝔟^univ]`. For `B` a Borel subgroup in characteristic `0` this is the
space of global sections of the `F⁰_B`-twist of `𝔫 = [𝔟, 𝔟]`; in positive characteristic the
derived ideal can be smaller than `𝔫` (`SL₂`, characteristic `2`: `[h, e] = 0`).
See more: beilinson-drinfeld-hitchin, §3.5.16, unnumbered.
Catalogue: rt-def-subalgebroid-ab-infinitesimal-symmetries-f0-b-b-univ-n-univ. -/
def borelNilradical : LieIdeal k (borelSymmetries F E) :=
  ⁅borelVertical F E, borelVertical F E⁆

variable (k O Λ : Type*) [CommRing k] [CommRing O] [Algebra k O] [AddCommGroup Λ] (n : Λ →+ ℤ)

/-- `ω_O = Hom_O(Θ_O, O)`, `Θ_O = Der_k O`: the canonical bundle of the disc `Spec O`.
See more: frenkel-langlands-loop-groups, §6.2.5, unnumbered, prose.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
abbrev CanonicalBundle : Type _ := Module.Dual O (Derivation k O O)

/-- The de Rham differential `df ∈ ω_O`, `D ↦ D f`.
See more: frenkel-langlands-loop-groups, §6.2.5, unnumbered, prose.
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
def dForm (f : O) : CanonicalBundle k O where
  toFun D := D f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ω^×`: the nowhere-vanishing `1`-forms, i.e. the generators of `ω_O`.
See more: frenkel-langlands-loop-groups, §6.2.5, unnumbered, prose.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
abbrev CanonicalBundle.Generator : Type _ := {α : CanonicalBundle k O // Submodule.span O {α} = ⊤}

/-- `(α, t) ~ (u α, t')` iff `t = n(u) t'`: the relation defining `ω^× ×^{𝔾_m} ^LH`, with
`^LH(O) = Hom(Λ, Oˣ)` and `n(u)(λ) = u^{n(λ)}`.
See more: frenkel-langlands-loop-groups, §6.2.5, unnumbered, prose.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
def canonicalTorusSetoid :
    Setoid (CanonicalBundle.Generator k O × (Multiplicative Λ →* Oˣ)) where
  r x y := ∃ u : Oˣ, y.1.1 = (u : O) • x.1.1 ∧ ∀ l, x.2 (.ofAdd l) = u ^ n l * y.2 (.ofAdd l)
  iseqv := ⟨fun x => ⟨1, by simp only [Units.val_one, one_smul],
      fun l => by simp only [one_zpow, one_mul]⟩,
    fun ⟨u, h₁, h₂⟩ => ⟨u⁻¹, by rw [h₁, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul], fun l => by rw [h₂ l, ← mul_assoc, ← mul_zpow, inv_mul_cancel,
        one_zpow, one_mul]⟩,
    fun ⟨u, h₁, h₂⟩ ⟨v, h₃, h₄⟩ => ⟨v * u, by rw [h₃, h₁, smul_smul, Units.val_mul],
      fun l => by rw [h₂ l, h₄ l, mul_zpow, mul_comm (v ^ n l) (u ^ n l), mul_assoc]⟩⟩

/-- The canonical `^LH`-bundle `Ω = n_*(ω^×)` on the disc (points `[(α, t)]`); its line bundle
for a character `λ` of `^LH` is `ω^{n(λ)}`.
See more: frenkel-langlands-loop-groups, §6.2.5, unnumbered, prose.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
abbrev CanonicalTorusBundle : Type _ := Quotient (canonicalTorusSetoid k O Λ n)

/-- The structure-group action of `^LH(O) = Hom(Λ, Oˣ)` on `Ω`: `[(α, t)] · g = [(α, t g)]`.
See more: frenkel-langlands-loop-groups, §6.2.5, unnumbered, prose.
Catalogue: rt-con-canonical-principal-lh-bundle-omega-disc. -/
instance : MulAction (Multiplicative Λ →* Oˣ) (CanonicalTorusBundle k O Λ n) where
  smul g := Quotient.map' (fun x => (x.1, x.2 * g)) fun _ _ ⟨u, h₁, h₂⟩ =>
    ⟨u, h₁, fun l => by rw [MonoidHom.mul_apply, MonoidHom.mul_apply, h₂ l, mul_assoc]⟩
  one_smul := Quotient.ind fun x => congrArg (Quotient.mk _) (by simp only [mul_one])
  mul_smul g h := Quotient.ind fun x => congrArg (Quotient.mk _) (Prod.ext rfl
    (by simp only [mul_comm g h, ← mul_assoc]))

/-- The gauge term `n(u)⁻¹ d n(u) = (λ ↦ n(λ) u⁻¹ du) ∈ Hom(Λ, ω_O) = ^L𝔥 ⊗ ω_O`.
See more: frenkel-langlands-loop-groups, §6.2.5, unnumbered, prose.
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
def dlogCochar (u : Oˣ) : Λ →+ CanonicalBundle k O :=
  (zmultiplesHom _ (((u⁻¹ : Oˣ) : O) • dForm k O u)).comp n

/-- `Conn(Ω)_D`: connection forms `A_α ∈ Hom(Λ, ω_O) = ^L𝔥 ⊗ ω_O` in the trivialisations
`[(α, 1)]` of `Ω`, `α ∈ ω^×`, with `A_{uα} = A_α + n(u)⁻¹ d n(u)`.
See more: frenkel-langlands-loop-groups, §6.2.5, unnumbered, prose.
Catalogue: rt-def-space-connections-conn-d-lh-bundle-omega. -/
def connectionSpace : Set (CanonicalBundle.Generator k O → (Λ →+ CanonicalBundle k O)) :=
  {A | ∀ (α β : CanonicalBundle.Generator k O) (u : Oˣ), β.1 = (u : O) • α.1 →
    A β = A α + dlogCochar k O Λ n u}

end Derivation
