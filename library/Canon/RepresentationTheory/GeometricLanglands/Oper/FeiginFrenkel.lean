import Canon.RepresentationTheory.GeometricLanglands.Oper
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Ideal.Cotangent

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TensorProduct PowerSeries

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- `Inv(𝔥*)`: the `W`-invariant polynomials on `𝔥* = M`, i.e. the elements of `Sym(M^*)` fixed
by the contragredient action `φ ↦ φ ∘ w` of every element `w` of the Weyl group.
See more: beilinson-drinfeld-hitchin, §3.8.16, unnumbered.
Catalogue: rt-def-inv-algebra-w-invariant-polynomials-h-inv-inv. -/
def invariantPolynomials (P : RootPairing ι R M N) :
    Subalgebra R (SymmetricAlgebra R (Module.Dual R M)) :=
  ⨅ w : P.weylGroup, AlgHom.equalizer
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι R _ ∘ₗ (P.weylGroupRootRep w).dualMap))
    (AlgHom.id R _)

end RootPairing

namespace MulAction

variable (G : Type*) [Group G] (P Y : Type*) [MulAction Gᵐᵒᵖ P] [MulAction G Y]

/-- The relation `(p g, y) ∼ (p, g y)` on `P × Y` defining the contracted product.
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 111.
Catalogue: rt-con-op-g-twist-op-g-aut-x-torsor. -/
def twistSetoid : Setoid (P × Y) where
  r a b := ∃ g : G, a.1 = MulOpposite.op g • b.1 ∧ b.2 = g • a.2
  iseqv :=
    { refl := fun a => ⟨1, (one_smul _ _).symm, (one_smul _ _).symm⟩
      symm := fun ⟨g, h₁, h₂⟩ => ⟨g⁻¹, by rw [h₁, smul_smul, ← MulOpposite.op_mul,
        mul_inv_cancel, MulOpposite.op_one, one_smul], by rw [h₂, inv_smul_smul]⟩
      trans := fun ⟨g, h₁, h₂⟩ ⟨g', h₁', h₂'⟩ => ⟨g' * g, by
        rw [h₁, h₁', smul_smul, ← MulOpposite.op_mul], by rw [h₂', h₂, mul_smul]⟩ }

/-- The twist `P ×^G Y = (P × Y)/((p g, y) ∼ (p, g y))` of a left `G`-set `Y` by a right
`G`-set `P`. For `G = Aut O`, `P = Aut_x` the torsor of coordinates at `x` and `Y = Op_G(D)`,
this is `Op_G(D_x)`, the `G`-opers on the disc at `x`.
See more: frenkel-langlands-loop-groups, §4.2.3, unnumbered, p. 111.
Catalogue: rt-con-op-g-twist-op-g-aut-x-torsor. -/
def Twist : Type _ := Quotient (twistSetoid G P Y)

end MulAction

namespace AlgebraicGeometry.Scheme

variable {S : Scheme} {PGL₂ G : Over S} [GrpObj PGL₂] [GrpObj G] (ι : PGL₂ ⟶ G) [IsMonHom ι]
  (F : Over S) [RightActObj PGL₂ F] [IsTorsor PGL₂ F]

/-- The oper `G`-bundle `F_G = F ×^{PGL₂} G`: the `G`-torsor induced from the `PGL₂`-torsor `F`
(`F_{PGL₂}`) along the embedding `ι : PGL₂ → G` given by the principal `𝔰𝔩₂`-triple.
See more: frenkel-lectures-langlands-cft, §8.3, unnumbered.
Catalogue: rt-con-oper-g-bundle-general-adjoint-group. -/
abbrev OperBundle : Type _ := InducedTorsor ι F

end AlgebraicGeometry.Scheme

namespace Submodule

variable {k : Type*} (A : Type*) {M : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- `A·M_{<0} ∩ M_{≤0}`, as a subspace of `M_{≤0}`, for `M_{≤n} = F n` and
`M_{<0} = ⨆_{n<0} M_{≤n}` (any `ℤ`-indexed family; `M_{<0} = M_{≤-1}` when `F` is increasing).
See more: beilinson-drinfeld-hitchin, §3.8.16, unnumbered (equations (134)-(136)).
Catalogue: rt-con-induced-morphism-inv-c-via-feigin-frenkel-isomorphism. -/
def truncationKernel (F : ℤ → Submodule k M) : Submodule k (F 0) :=
  ((span A ((⨆ n < 0, F n : Submodule k M) : Set M)).restrictScalars k).comap (F 0).subtype

/-- The degree-zero truncation `(M/A·M_{<0})^0 = M_{≤0}/(A·M_{<0} ∩ M_{≤0})`.
See more: beilinson-drinfeld-hitchin, §3.8.16, unnumbered (equations (134)-(136)).
Catalogue: rt-con-induced-morphism-inv-c-via-feigin-frenkel-isomorphism. -/
abbrev DegreeZeroTruncation (F : ℤ → Submodule k M) : Type _ := F 0 ⧸ truncationKernel A F

variable {A} {B : Type*} [CommRing B] [Algebra k B]

/-- `T(φ) : (A/A·A_{<0})^0 → (B/B·B_{<0})^0`, `[a] ↦ [φ a]`, for a filtered algebra map `φ`;
for `φ` the Feigin–Frenkel isomorphism `A_{^L𝔤}(K) ≅ Z` this is (135).
See more: beilinson-drinfeld-hitchin, §3.8.16, unnumbered (equations (134)-(136)).
Catalogue: rt-con-induced-morphism-inv-c-via-feigin-frenkel-isomorphism. -/
def DegreeZeroTruncation.map (φ : A →ₐ[k] B) (FA : ℤ → Submodule k A) (FB : ℤ → Submodule k B)
    (h : ∀ n, FA n ≤ (FB n).comap φ.toLinearMap) :
    DegreeZeroTruncation A FA →ₗ[k] DegreeZeroTruncation B FB :=
  (truncationKernel A FA).mapQ (truncationKernel B FB) (φ.toLinearMap.restrict (h 0)) <| by
    have hlt : ⨆ n < 0, FA n ≤ (⨆ n < 0, FB n).comap φ.toLinearMap :=
      iSup₂_le fun n hn => (h n).trans (comap_mono (le_iSup₂ (f := fun n _ => FB n) n hn))
    intro y
    obtain ⟨x, hx0⟩ := y
    intro hx
    change x ∈ span A _ at hx
    change φ x ∈ span B _
    clear hx0
    induction hx using span_induction with
    | mem y hy => exact subset_span (hlt hy)
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul a y _ hy => rw [smul_eq_mul, map_mul]; exact smul_mem _ _ hy

/-- The map (136) `Inv(^L𝔤) = (A/A·A_{<0})^0 → C`: (135) `T(φ)` for the Feigin–Frenkel map
`φ : A_{^L𝔤}(K) → Z`, followed by the map `π̄ : (Z/Z·Z_{<0})^0 → C = Z(U𝔤)` of (134).
See more: beilinson-drinfeld-hitchin, §3.8.16, unnumbered (equations (134)-(136)).
Catalogue: rt-con-induced-morphism-inv-c-via-feigin-frenkel-isomorphism. -/
def DegreeZeroTruncation.feiginFrenkelMap {C : Type*} [AddCommGroup C] [Module k C]
    (φ : A →ₐ[k] B) (FA : ℤ → Submodule k A) (FB : ℤ → Submodule k B)
    (h : ∀ n, FA n ≤ (FB n).comap φ.toLinearMap) (π : DegreeZeroTruncation B FB →ₗ[k] C) :
    DegreeZeroTruncation A FA →ₗ[k] C :=
  π ∘ₗ DegreeZeroTruncation.map φ FA FB h

end Submodule

namespace Ideal

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (I : Ideal R)

/-- The filtration of `I/I²` induced by `R_{≤n} = F n`: `(I/I²)_{≤n}` is the image of `I ∩ R_{≤n}`.
Its degree-zero truncation `(I/I²)^{≤0}/(R·(I/I²)^{<0} ∩ (I/I²)^{≤0})` is the left side of (142).
See more: beilinson-drinfeld-hitchin, §3.8.18, unnumbered (equation (142)).
Catalogue: rt-con-isomorphism-0-0-cap-0-h. -/
def cotangentFiltration (F : ℤ → Submodule k R) (n : ℤ) : Submodule k I.Cotangent :=
  ((F n).comap (I.subtype.restrictScalars k)).map (I.toCotangent.restrictScalars k)

end Ideal

namespace AlgebraicGeometry

variable {k A P A' P' H : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing P]
  [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing A'] [Algebra k A'] [CommRing P']
  [Algebra k P'] [Algebra A' P'] [IsScalarTower k A' P'] [CommRing H] [HopfAlgebra k H]

/-- An identification `(Spec A, F_A) ≅ (Spec A', F')` of `^LG`-torsors with `Der O`-action: an
isomorphism `A ≅ A'` of bases (for `F' = F_z`, the Feigin–Frenkel isomorphism `A ≅ z`) and an
isomorphism `P ≅ P'` of total spaces over it, compatible with the coactions and `Der O`.
See more: beilinson-drinfeld-hitchin, §5.2.18.
Catalogue: rt-con-torsor-f-z-spec-z-identification-f. -/
structure DerOTorsor.Equiv (F : DerOTorsor k A P H) (F' : DerOTorsor k A' P' H) where
  /-- The isomorphism of bases. -/
  base : A ≃ₐ[k] A'
  /-- The isomorphism of total spaces. -/
  total : P ≃ₐ[k] P'
  total_algebraMap (a : A) : total (algebraMap A P a) = algebraMap A' P' (base a)
  coaction_total (p : P) :
    F'.coaction (total p) = (total.toLinearMap.rTensor H) (F.coaction p)
  base_derA (ξ : Derivation k k⟦X⟧ k⟦X⟧) (a : A) : base (F.derA ξ a) = F'.derA ξ (base a)
  total_derP (ξ : Derivation k k⟦X⟧ k⟦X⟧) (p : P) : total (F.derP ξ p) = F'.derP ξ (total p)

end AlgebraicGeometry
