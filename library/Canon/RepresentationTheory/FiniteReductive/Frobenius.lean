import Canon.AlgebraicGeometry.Group.Reductive.RootDatum.Basic
import Canon.RepresentationTheory.FiniteReductive.TypeD.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect

noncomputable section

open WithConv Multiplicative

namespace HopfAlgebra

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The endomorphism `g ↦ g ∘ F^*` of `G(R)` induced by a bialgebra endomorphism `F^*` of `H`.
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
def pointsEnd (φ : H →ₐc[k] H) (R : Type*) [CommRing R] [Algebra k R] :
    Points k H R →* Points k H R :=
  Units.map
    { toFun := fun f => toConv (f.ofConv.comp (φ : H →ₐ[k] H))
      map_one' := ofConv_injective (AlgHom.ext fun x => by
        simp only [AlgHom.coe_comp, BialgHom.coe_toAlgHom, Function.comp_apply,
          AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply])
      map_mul' := fun f g => by rw [AlgHom.convMul_comp_bialgHom_distrib] }

/-- The group `G^F = {g ∈ G(k) | F(g) = g}` of `F`-fixed `k`-points.
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
def fixedPointSubgroup (φ : H →ₐc[k] H) : Subgroup (Points k H k) :=
  MonoidHom.eqLocus (pointsEnd φ k) (MonoidHom.id _)

/-- `F^*` is the comorphism of the Frobenius endomorphism of an `F_q`-structure on `G`:
`q = p^f` with `p = char k` prime and `f ≥ 1`, and the `F_q`-rational functions
`{h | F^* h = h^q}` span `H` over `k` (so `F^* = id ⊗ (h ↦ h^q)` on `H = k ⊗_{F_q} H₀`).
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-def-frobenius-endomorphism. -/
def IsFrobeniusEndomorphism (q : ℕ) (φ : H →ₐc[k] H) : Prop :=
  (ringChar k).Prime ∧ (∃ f : ℕ, 1 ≤ f ∧ q = ringChar k ^ f) ∧
    Submodule.span k {h : H | φ h = h ^ q} = ⊤

/-- `F` is a Steinberg endomorphism: some power `F^m`, `m ≥ 1`, is a Frobenius endomorphism.
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-steinberg-endomorphism-finite-group-lie-type. -/
def IsSteinbergEndomorphism (φ : H →ₐc[k] H) : Prop :=
  ∃ m q : ℕ, 1 ≤ m ∧ IsFrobeniusEndomorphism q (φ ^ m)

/-- `P ∈ ℤ[X]` is the order polynomial `|G|` of `(G, F)`: monic, with `|G^{F^m}| = P(q^m)` for all
`m ≥ 1` prime to some `δ ≥ 1` (the order of `F` on `W`; any `δ` determines the same `P`).
See more: malle-spath-odd-degree, §8.A, unnumbered.
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
def IsOrderPolynomial (φ : H →ₐc[k] H) (q : ℕ) (P : Polynomial ℤ) : Prop :=
  P.Monic ∧ ∃ δ : ℕ, 1 ≤ δ ∧ ∀ m : ℕ, 1 ≤ m → m.Coprime δ →
    (Nat.card (fixedPointSubgroup (φ ^ m)) : ℤ) = P.eval ((q : ℤ) ^ m)

open Classical in
/-- The order polynomial `|G|` of `(G, F)`; `0` (not monic) when there is none.
See more: malle-spath-odd-degree, §8.A, unnumbered.
Catalogue: rt-con-order-polynomial-finite-reductive-group. -/
def orderPolynomial (φ : H →ₐc[k] H) (q : ℕ) : Polynomial ℤ :=
  if h : ∃ P, IsOrderPolynomial φ q P then h.choose else 0

/-- The setup of §8: `G` connected reductive (split, `k` algebraically closed) with a Frobenius
endomorphism `F` for an `F_q`-structure, `q` an integer (so no Suzuki or Ree component).
See more: malle-spath-odd-degree, §8, unnumbered (opening paragraph).
Catalogue: rt-con-standing-setup-8-connected-reductive-g-steinberg-f-no-suzuki. -/
structure ReductiveGroupWithFrobenius (k : Type*) [Field k] [IsAlgClosed k] (H : Type*)
    [CommRing H] [HopfAlgebra k H] (ι X Y : Type*) [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] where
  /-- The connected reductive group `G = Spec H`, with its split structure. -/
  group : SplitReductiveGroup k H ι X Y
  /-- The comorphism `F^*` of `F`. -/
  frobenius : H →ₐc[k] H
  /-- The prime power `q`. -/
  q : ℕ
  /-- `F` is the Frobenius of an `F_q`-structure on `G`. -/
  isFrobenius : IsFrobeniusEndomorphism q frobenius

end HopfAlgebra

/-- The Lang map `L(g) = g⁻¹ F(g)` of a group endomorphism `F`.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-def-lang-map. -/
def MonoidHom.langMap {G : Type*} [Group G] (F : G →* G) (g : G) : G := g⁻¹ * F g

namespace ChevalleyGroup.System

variable {F : Type*} [Field F] {l : ℕ} {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ}
  {G : Type*} [Group G]

/-- `φ` is the standard Frobenius `F_p : x_α(t) ↦ x_α(t^p)`, `p = char F` prime.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-def-standard-frobenius-endomorphism. -/
def IsStandardFrobenius (S : System F Φ Δ G) (φ : G →* G) : Prop :=
  (ringChar F).Prime ∧ ∀ α (t : F), φ (S.x α (ofAdd t)) = S.x α (ofAdd (t ^ ringChar F))

variable (S : System F (rootsB l) (simpleRootB l) G)

/-- `F = F_q` (`ε = 1`) or `F_q ∘ γ̄` (`ε = -1`) on `Ḡ = B_{l,sc}`,
`γ̄(x) = x^{n°_1} = n°_1⁻¹ x n°_1`; `G^F = D^ε_{l,sc}(q)`, `Ḡ^F = B_{l,sc}(q)`.
See more: cabanes-spath-mckay, §2.E, unnumbered, p. 15, prose.
Catalogue: rt-con-twisted-untwisted-frobenius-endomorphisms-type-d-l-inside-b-. -/
def typeDFrobenius {q : ℕ} (φ : S.StandardFrobenius q) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1})
    (ε : ℤˣ) : G →* G :=
  if ε = 1 then φ.toHom else φ.toHom.comp (MulAut.conj (S.graphWeylElt ϖ)⁻¹).toMonoidHom

/-- `E(G) = ⟨F_p, γ̄⟩ ≤ End(Ḡ)` for `F_p = φ` (a monoid: `F_p` is invertible only on `F̄_p`-points).
See more: cabanes-spath-mckay, §2.E, unnumbered, p. 15, prose.
Catalogue: rt-con-twisted-untwisted-frobenius-endomorphisms-type-d-l-inside-b-. -/
def typeDFieldGraphEnd (φ : G →* G) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) :
    Submonoid (Monoid.End G) :=
  Submonoid.closure {φ, (MulAut.conj (S.graphWeylElt ϖ)⁻¹).toMonoidHom}

end ChevalleyGroup.System

/-- The Frobenius twist `V^{(1)}`: `V` with `a · v := a^{1/p} v`.
See more: bezrukavnikov-mirkovic-rumynin-localization, 1.1.3.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
def FrobeniusTwist (k : Type*) (p : ℕ) (V : Type*) : Type _ := V

namespace FrobeniusTwist

/-- `V^{(1)} = V` as an additive group.
See more: bezrukavnikov-mirkovic-rumynin-localization, 1.1.3.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
instance (k : Type*) (p : ℕ) (V : Type*) [AddCommGroup V] : AddCommGroup (FrobeniusTwist k p V) :=
  inferInstanceAs (AddCommGroup V)

/-- The identity `V ≃ V^{(1)}` of additive groups.
See more: bezrukavnikov-mirkovic-rumynin-localization, 1.1.3.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
def of (k : Type*) (p : ℕ) (V : Type*) [AddCommGroup V] : V ≃+ FrobeniusTwist k p V :=
  { Equiv.refl V with map_add' := fun _ _ => rfl }

variable {k : Type*} [Field k] {p : ℕ} [ExpChar k p] [PerfectRing k p] {V W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The `k`-module structure `a · v := a^{1/p} v` on `V^{(1)}`.
See more: bezrukavnikov-mirkovic-rumynin-localization, 1.1.3.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
instance : Module k (FrobeniusTwist k p V) :=
  Module.compHom V ((frobeniusEquiv k p).symm : k →+* k)

/-- `a · v = a^{1/p} v` in `V^{(1)}`.
See more: bezrukavnikov-mirkovic-rumynin-localization, 1.1.3.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
@[simp] theorem smul_of (a : k) (v : V) :
    a • of k p V v = of k p V ((frobeniusEquiv k p).symm a • v) := rfl

/-- `p`-linear maps `V → W` (`β(av) = a^p β(v)`: Mathlib's `V →ₛₗ[frobenius k p] W`) are the
`k`-linear maps `V^{(1)} → W`.
See more: bezrukavnikov-mirkovic-rumynin-localization, 1.1.3.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
def pLinearEquiv : (V →ₛₗ[frobenius k p] W) ≃+ (FrobeniusTwist k p V →ₗ[k] W) where
  toFun β :=
    { toFun := fun v => β ((of k p V).symm v)
      map_add' := fun v w => β.map_add _ _
      map_smul' := fun a v => by
        change β ((frobeniusEquiv k p).symm a • (of k p V).symm v) = a • β ((of k p V).symm v)
        rw [β.map_smulₛₗ, frobenius_apply_frobeniusEquiv_symm] }
  invFun β :=
    { toFun := fun v => β (of k p V v)
      map_add' := fun v w => β.map_add _ _
      map_smul' := fun a v => by
        change β (of k p V (a • v)) = frobenius k p a • β (of k p V v)
        rw [← β.map_smul, smul_of, frobeniusEquiv_symm_apply_frobenius] }
  left_inv β := LinearMap.ext fun _ => rfl
  right_inv β := LinearMap.ext fun _ => rfl
  map_add' β γ := LinearMap.ext fun _ => rfl

/-- The canonical isomorphism `(V^*)^{(1)} ≅ (V^{(1)})^*`, `α ↦ α^p`, `α^p(v) = α(v)^p`; its
inverse is `γ ↦ (v ↦ γ(v)^{1/p})`.
See more: bezrukavnikov-mirkovic-rumynin-localization, 1.1.3.
Catalogue: rt-def-p-linear-maps-canonical-identifications-frobenius-twist. -/
def dualPow : FrobeniusTwist k p (Module.Dual k V) ≃ₗ[k] Module.Dual k (FrobeniusTwist k p V) where
  toFun α := pLinearEquiv ((frobenius k p).toSemilinearMap.comp ((of k p (Module.Dual k V)).symm α))
  map_add' α β := LinearMap.ext fun v => map_add (frobenius k p) _ _
  map_smul' a α := LinearMap.ext fun v => by
    change frobenius k p (((frobeniusEquiv k p).symm a • (show Module.Dual k V from α))
      ((of k p V).symm v)) = a • frobenius k p ((show Module.Dual k V from α) ((of k p V).symm v))
    rw [LinearMap.smul_apply, smul_eq_mul, map_mul, frobenius_apply_frobeniusEquiv_symm,
      smul_eq_mul]
  invFun γ := of k p _
    { toFun := fun v => (frobeniusEquiv k p).symm (γ (of k p V v))
      map_add' := fun v w => by rw [map_add, map_add, map_add]
      map_smul' := fun a v => by
        change (frobeniusEquiv k p).symm (γ (of k p V (a • v))) =
          a • (frobeniusEquiv k p).symm (γ (of k p V v))
        rw [show of k p V (a • v) = frobenius k p a • of k p V v by
            rw [smul_of, frobeniusEquiv_symm_apply_frobenius],
          map_smul, smul_eq_mul, map_mul, frobeniusEquiv_symm_apply_frobenius, smul_eq_mul] }
  left_inv α := (of k p _).symm.injective <| LinearMap.ext fun v =>
    frobeniusEquiv_symm_apply_frobenius k p _
  right_inv γ := LinearMap.ext fun v => frobenius_apply_frobeniusEquiv_symm k p _

end FrobeniusTwist
