import Canon.RepresentationTheory.Endoscopy.StableConjugacy
import Canon.RepresentationTheory.Endoscopy.Basic
import Canon.NumberTheory.Automorphic.LGroup
import Canon.Geometry.Manifold.GeometricStructure.Basic

universe u v w

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace Endoscopy

variable {Ghat : Type u} [Group Ghat] [TopologicalSpace Ghat] [IsTopologicalGroup Ghat]
  (O : Type v) [Group O] [MulDistribMulAction O Ghat] [ContinuousConstSMul O Ghat] (κ : Ghat)

/-- `Ĥ = Z_Ĝ(κ)°`, the identity component of the centraliser of `κ` in `Ĝ`.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
def endoscopicDual : Subgroup Ghat :=
  (Subgroup.connectedComponentOfOne (Subgroup.centralizer {κ})).map
    (Subgroup.centralizer {κ}).subtype

/-- `(Ĝ ⋊ Out(G))_κ`, the centraliser of `κ` in `Ĝ ⋊ Out(G)`.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
def twistedCentralizer : Subgroup (Ghat ⋊[MulDistribMulAction.toMulAut O Ghat] O) :=
  Subgroup.centralizer {SemidirectProduct.inl κ}

/-- `Ĥ`, as a subgroup of `(Ĝ ⋊ Out(G))_κ`.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
def endoscopicDualIn : Subgroup (twistedCentralizer O κ) :=
  ((endoscopicDual κ).map SemidirectProduct.inl).subgroupOf (twistedCentralizer O κ)

section Plumbing

/-- `Ĥ ⊴ (Ĝ ⋊ Out(G))_κ`: `(a, o)` acts on `Z_Ĝ(κ)` by the homeomorphism `h ↦ a (o • h) a⁻¹`.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
instance endoscopicDualIn_normal : (endoscopicDualIn O κ).Normal where
  conj_mem n hn g := by
    obtain ⟨⟨a, o⟩, hg⟩ := g
    have hg' : (⟨a, o⟩ : Ghat ⋊[MulDistribMulAction.toMulAut O Ghat] O) ∈
        Subgroup.centralizer {SemidirectProduct.inl κ} := by
          simp_all only [twistedCentralizer, SemidirectProduct.mk_eq_inl_mul_inr]
    obtain ⟨_, ⟨z, hz, rfl⟩, hn⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hn)
    have hκ := congrArg SemidirectProduct.left (Subgroup.mem_centralizer_iff.mp hg' _ rfl)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, MulAut.one_apply, MulDistribMulAction.toMulAut_apply,
      MulDistribMulAction.toMulEquiv_apply] at hκ
    let θ := (MulAut.conj a).toMonoidHom.comp (MulDistribMulAction.toMonoidHom Ghat o)
    have hθ : ∀ x, θ x = a * (o • x) * a⁻¹ := fun _ => rfl
    have hZ : ∀ x ∈ Subgroup.centralizer {κ}, θ x ∈ Subgroup.centralizer {κ} := by
      intro x hx
      rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
      rw [← show θ κ = κ by rw [hθ, ← hκ, mul_inv_cancel_right], ← map_mul, ← map_mul, hx]
    let f : Subgroup.centralizer {κ} → Subgroup.centralizer {κ} := fun x => ⟨θ x, hZ x x.2⟩
    have hf : Continuous f := Continuous.subtype_mk (((continuous_const.mul
      (continuous_const_smul o)).mul continuous_const).comp continuous_subtype_val) _
    have hsub := hf.image_connectedComponent_subset 1
    rw [show f 1 = 1 from Subtype.ext (map_one θ)] at hsub
    refine Subgroup.mem_subgroupOf.mpr
      (Subgroup.mem_map.mpr ⟨θ z, ⟨f z, hsub ⟨z, hz, rfl⟩, rfl⟩, ?_⟩)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← hn, hθ]
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        SemidirectProduct.inv_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        Subgroup.subtype_apply, MulDistribMulAction.toMulAut_apply,
        MulDistribMulAction.toMulEquiv_apply, mul_one, smul_inv_smul]
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
        SemidirectProduct.right_inl, mul_one, mul_inv_cancel]

end Plumbing

/-- `π_0(κ) = (Ĝ ⋊ Out(G))_κ / Ĥ`, the group of connected components of `(Ĝ ⋊ Out(G))_κ`.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
abbrev ComponentGroup : Type _ := twistedCentralizer O κ ⧸ endoscopicDualIn O κ

/-- `o_G(κ) : π_0(κ) → Out(G)`, induced by the projection `Ĝ ⋊ Out(G) → Out(G)`.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
def ComponentGroup.toOut : ComponentGroup O κ →* O :=
  QuotientGroup.lift _ (SemidirectProduct.rightHom.comp (twistedCentralizer O κ).subtype)
    fun n hn => by
      obtain ⟨h, -, hh⟩ := Subgroup.mem_map.mp (Subgroup.mem_subgroupOf.mp hn)
      simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, SemidirectProduct.rightHom_eq_right,
        Subgroup.coe_subtype, Function.comp_apply, ← hh, SemidirectProduct.right_inl]

/-- `o_H(κ) : π_0(κ) → Out(Ĥ) = Out(H)`, induced by conjugation of `(Ĝ ⋊ Out(G))_κ` on `Ĥ`.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
def ComponentGroup.toOuterDual : ComponentGroup O κ →* OuterMulAut (endoscopicDualIn O κ) :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp MulAut.conjNormal) fun n hn => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨⟨n, hn⟩, MulEquiv.ext fun x => Subtype.ext (by
      simp only [MulAut.conj_apply, Subgroup.coe_mul, InvMemClass.coe_inv,
        MulAut.conjNormal_apply])⟩

/-- An `A`-torsor over `X` as its fibre at `x`: a nonempty set, simply transitive right `A`-action,
commuting action of `Γ = π_1(X, x)` with open stabilisers; `(σ, op a) • p = σ p a`.
See more: ngo-lemme-fondamental, Définition 1.8.1, p. 17.
Catalogue: nt-def-endoscopic-datum-2. -/
structure FibreTorsor (Γ : Type*) [Group Γ] [TopologicalSpace Γ] (A : Type*) [Group A] where
  /-- The fibre at `x`. -/
  P : Type w
  /-- The commuting actions: `(σ, op a) • p = σ p a`, monodromy `σ` on the left, `a` on the
  right. -/
  [mulAction : MulAction (Γ × Aᵐᵒᵖ) P]
  /-- The fibre is nonempty. -/
  nonempty : Nonempty P
  /-- The right `A`-action is simply transitive: `a ↦ p a` is a bijection `A → P`. -/
  bijective : ∀ p : P, Function.Bijective fun a : A => ((1 : Γ), op a) • p
  /-- Monodromy is continuous: every point has an open stabiliser in `Γ`. -/
  isOpen_stabilizer : ∀ p : P, IsOpen {σ : Γ | ((σ, 1) : Γ × Aᵐᵒᵖ) • p = p}

attribute [instance] FibreTorsor.mulAction

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] (T : Subgroup Ghat)

/-- An endoscopic datum `(κ, ρ_κ)` of the form of `G` given by `ρ_G`: `κ ∈ T̂` and a
`π_0(κ)`-torsor `ρ_κ` inducing `ρ_G` along `o_G(κ)`: a map `ρ_κ → ρ_G` equivariant along
`(σ, op a) ↦ (σ, op (o_G(κ) a))`.
See more: ngo-lemme-fondamental, Définition 1.8.1, p. 17.
Catalogue: nt-def-endoscopic-datum-2. -/
structure EndoscopicDatum (ρG : FibreTorsor.{w} Γ O) where
  /-- The element `κ`. -/
  κ : Ghat
  /-- `κ` lies in the maximal torus `T̂`. -/
  mem_torus : κ ∈ T
  /-- The `π_0(κ)`-torsor `ρ_κ`. -/
  ρκ : FibreTorsor.{w} Γ (ComponentGroup O κ)
  /-- `ρ_κ ∧^{π_0(κ)} Out(G) ≅ ρ_G`: a map `ρ_κ → ρ_G`, `π_1(X, x)`-equivariant and
  `o_G(κ)`-equivariant for the right actions. -/
  toHom : ρκ.P →ₑ[Prod.map (id : Γ → Γ)
    fun a : (ComponentGroup O κ)ᵐᵒᵖ => op (ComponentGroup.toOut O κ a.unop)] ρG.P

/-- A pointed endoscopic datum `(κ, ρ_κ^•)`: `κ ∈ T̂`, `ρ_κ^• : π_1(X, x) → π_0(κ)` continuous,
with `o_G(κ) ∘ ρ_κ^• = ρ_G^•`.
See more: ngo-lemme-fondamental, Définition 1.8.2, p. 17.
Catalogue: nt-def-pointed-endoscopic-datum. -/
structure PointedEndoscopicDatum (ρG : Γ →* O) where
  /-- The element `κ`. -/
  κ : Ghat
  /-- `κ` lies in the maximal torus `T̂`. -/
  mem_torus : κ ∈ T
  /-- The homomorphism `ρ_κ^• : π_1(X, x) → π_0(κ)`. -/
  ρκ : Γ →* ComponentGroup O κ
  /-- `ρ_κ^•` is continuous (`π_0(κ)` discrete): its kernel is open. -/
  isOpen_ker : IsOpen (ρκ.ker : Set Γ)
  /-- `ρ_κ^•` lies over `ρ_G^•`: `o_G(κ) ∘ ρ_κ^• = ρ_G^•`. -/
  toOut_comp : (ComponentGroup.toOut O κ).comp ρκ = ρG

variable {O T}

/-- `ρ_H` gives the endoscopic group of `(κ, ρ_κ)`: `ρ_H = ρ_κ ∧^{π_0(κ)} Out(H)`, i.e. it
receives a map from `ρ_κ` equivariant along `(σ, op a) ↦ (σ, op (o_H(κ) a))`.
See more: ngo-lemme-fondamental, Définition 1.8.1, second part, p. 17.
Catalogue: nt-con-endoscopic-group. -/
def EndoscopicDatum.IsEndoscopicGroup {ρG : FibreTorsor.{w} Γ O} (E : EndoscopicDatum O T ρG)
    (ρH : FibreTorsor.{w} Γ (OuterMulAut (endoscopicDualIn O E.κ))) : Prop :=
  Nonempty (E.ρκ.P →ₑ[Prod.map (id : Γ → Γ) fun a : (ComponentGroup O E.κ)ᵐᵒᵖ =>
    op (ComponentGroup.toOuterDual O E.κ a.unop)] ρH.P)

/-- `ρ_H^• = o_H(κ) ∘ ρ_κ^•`, the outer action defining the endoscopic group `H`.
See more: ngo-lemme-fondamental, Définition 1.8.2, p. 17.
Catalogue: nt-con-endoscopic-group. -/
def PointedEndoscopicDatum.outerAction {ρG : Γ →* O} (D : PointedEndoscopicDatum O T ρG) :
    Γ →* OuterMulAut (endoscopicDualIn O D.κ) :=
  (ComponentGroup.toOuterDual O D.κ).comp D.ρκ

/-- The endoscopic group `H` of `(κ, ρ_κ^•)` is elliptic: the identity component of `Z(Ĥ)^Γ` lies
in `Z(Ĝ)`. Here `Γ = π_1(X, x)` acts on `Z(Ĥ)` by conjugation through `ρ_κ^•`, so that `Z(Ĥ)^Γ`
consists of the elements of `Ĥ` that commute with the components `ρ_κ^•(Γ)` of `(Ĝ ⋊ Out(G))_κ`, one
of which is `Ĥ`. The source has `G` semisimple and split, with `Γ` acting trivially on `Ĝ`; it keeps
the `H` that are semisimple, which is this condition when `ρ_κ^•` is trivial.
See more: ngo-lemme-fondamental, §1.13, unnumbered (after (1.13.9)), p. 28.
Catalogue: nt-def-elliptic-endoscopic-group-2. -/
def IsEllipticDual {ρG : Γ →* O} (D : PointedEndoscopicDatum O T ρG) : Prop :=
  connectedComponentIn {z | z ∈ endoscopicDual D.κ ∧ ∀ x : twistedCentralizer O D.κ,
    (x : ComponentGroup O D.κ) ∈ D.ρκ.range → x.1 * .inl z = .inl z * x.1} 1 ⊆
      Subgroup.center Ghat

end Endoscopy

namespace ComplementaryLemmas

/-- `Ĝ` is the complex dual group of the split group `G` with root datum `P`, and `T` is its maximal
torus `T̂`: the topological group `Ĝ` is identified with the complex points of a split reductive
group whose root datum is the dual of `P`, and `T` with the points of its torus.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
structure DualGroup {Ghat : Type u} [Group Ghat] [TopologicalSpace Ghat] (T : Subgroup Ghat)
    {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] (P : RootDatum ι X Y) where
  /-- The ring of functions `ℂ[Ĝ]`. -/
  Hopf : Type
  /-- The ring structure of `ℂ[Ĝ]`. -/
  [commRing : CommRing Hopf]
  /-- The Hopf algebra structure of `ℂ[Ĝ]`. -/
  [hopfAlgebra : HopfAlgebra ℂ Hopf]
  /-- `Ĝ` as a split reductive group over `ℂ`. -/
  split : HopfAlgebra.SplitReductiveGroup ℂ Hopf ι Y X
  /-- The root datum of `Ĝ` is the dual of that of `G`. -/
  rootDatum_eq : split.rootDatum = P.flip
  /-- The elements of `Ĝ` are the complex points. -/
  points : Ghat ≃* HopfAlgebra.Points ℂ Hopf ℂ
  /-- The topology of `Ĝ` is the complex one, the coarsest for which functions are continuous. -/
  isInducing_points : Topology.IsInducing fun (g : Ghat) (h : Hopf) => (points g).val.ofConv h
  /-- `T` is the group of complex points of the torus, the homomorphisms `Y → ℂˣ`. -/
  mem_torus : ∀ g, g ∈ T ↔ ∃ t : Multiplicative Y →* ℂ,
    points g = HopfAlgebra.torusPoint (split.torus : Hopf →ₐ[ℂ] AddMonoidAlgebra ℂ Y) t

namespace DualGroup

variable {Ghat : Type u} [Group Ghat] [TopologicalSpace Ghat] {T : Subgroup Ghat}
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {P : RootDatum ι X Y} (D : DualGroup T P)

/-- The ring structure of `ℂ[Ĝ]`. -/
instance : CommRing D.Hopf := D.commRing

/-- The Hopf algebra structure of `ℂ[Ĝ]`. -/
instance : HopfAlgebra ℂ D.Hopf := D.hopfAlgebra

/-- The element of `T̂` at which each character `y ∈ Y` of `T̂` takes the value `t y`.
See more: ngo-lemme-fondamental, §1.8, prose (before Définition 1.8.1), p. 17.
Catalogue: nt-con-the-dual-group-its-split-form-h-and-the-component-group-0. -/
def torusPoint (t : Multiplicative Y →* ℂ) : Ghat :=
  D.points.symm (HopfAlgebra.torusPoint (D.split.torus : D.Hopf →ₐ[ℂ] AddMonoidAlgebra ℂ Y) t)

/-- The element `g t` of `T̂` for an automorphism `g` of the root datum: `(g t)(y) = t(g⁻¹ y)`.
See more: ngo-lemme-fondamental, Lemme 1.9.1, p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
def autTorusPoint (g : P.Aut) (t : Multiplicative Y →* ℂ) : Ghat :=
  D.torusPoint (t.comp g.toHom.coweightMap.toAddMonoidHom.toMultiplicative)

end DualGroup

end ComplementaryLemmas

/-- `∏_{α ∈ s} dα ∈ k[t] = Sym(t^*)`, `t^* = k ⊗ X`, for a set `s` of roots; `s = Φ` gives `D_G`.
See more: ngo-lemme-fondamental, §1.10, prose (before Lemme 1.10.2), p. 19.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
def RootPairing.rootProduct {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (k : Type*) [CommRing k] (s : Finset ι) :
    SymmetricAlgebra k (k ⊗[ℤ] X) :=
  ∏ i ∈ s, SymmetricAlgebra.ι k (k ⊗[ℤ] X) ((1 : k) ⊗ₜ[ℤ] P.root i)

/-- `Aut(Φ)` acting on `k[t] = Sym(t^*)`, `t^* = k ⊗ X`, through its action on `X`:
`g ↦ Sym(1 ⊗ g)`. On the Weyl group this is the Weyl action.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
def RootPairing.symAction {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (k : Type*) [CommRing k] :
    P.Aut →* (SymmetricAlgebra k (k ⊗[ℤ] X) →ₐ[k] SymmetricAlgebra k (k ⊗[ℤ] X)) where
  toFun g := SymmetricAlgebra.lift
    (SymmetricAlgebra.ι k _ ∘ₗ (DistribSMul.toLinearMap ℤ X g).baseChange k)
  map_one' := by
    rw [show DistribSMul.toLinearMap ℤ X (1 : P.Aut) = LinearMap.id from
      LinearMap.ext fun x => one_smul _ x, LinearMap.baseChange_id, LinearMap.comp_id]
    exact SymmetricAlgebra.lift_ι
  map_mul' g h := SymmetricAlgebra.algHom_ext (LinearMap.ext fun m => by
    show SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ m) =
      SymmetricAlgebra.lift _ (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ m))
    rw [SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      show DistribSMul.toLinearMap ℤ X (g * h) =
        DistribSMul.toLinearMap ℤ X g ∘ₗ DistribSMul.toLinearMap ℤ X h from
      LinearMap.ext fun x => mul_smul g h x, LinearMap.baseChange_comp, LinearMap.comp_apply])

/-- The divisor of `S = k[c̄]` or `k[c̄_H]` cut out by `d ∈ A`: `{f ∈ S | d ∣ f in A}`.
See more: ngo-lemme-fondamental, §1.10, prose (before Lemme 1.10.2), p. 19.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
def Subalgebra.divisorIdeal {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (S : Subalgebra k A) (d : A) : Ideal S :=
  (Ideal.span {d}).comap S.val

namespace Endoscopy

variable {Ghat : Type u} [Group Ghat] [TopologicalSpace Ghat] [IsTopologicalGroup Ghat]
  {O : Type v} [Group O] [MulDistribMulAction O Ghat] [ContinuousConstSMul O Ghat]
  {T : Subgroup Ghat} {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {ρG : FibreTorsor.{w} Γ O}
  (E : EndoscopicDatum O T ρG) (k : Type*) [CommRing k] {ι : Type*} (X : Type*) {Y : Type*}
  [AddCommGroup X] [AddCommGroup Y]

/-- `A = k[ρ_κ × t]` at the geometric point: functions on the fibre of `ρ_κ` with values in
`k[t] = Sym(t^*)`, `t^* = k ⊗ X`.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
abbrev EndoscopicDatum.coordRing : Type _ := E.ρκ.P → SymmetricAlgebra k (k ⊗[ℤ] X)

/-- `k[t] → A`, functions on `t` (`k[t] = Sym(t^*)`, `t^* = k ⊗ X`) pulled back to `ρ_κ × t`.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
def EndoscopicDatum.t : SymmetricAlgebra k (k ⊗[ℤ] X) →ₐ[k] E.coordRing k X :=
  Pi.constAlgHom k E.ρκ.P _

section Presentation

variable {X} [Finite ι] [Module.Finite ℤ X] [Module.Finite ℤ Y] (P : RootPairing ι ℤ X Y)
  (μ : O →* P.Aut)

/-- The presentation of `c̄` and `c̄_H` as GIT quotients of `ρ_κ × t` for the endoscopic datum
`E = (κ, ρ_κ)`, where `Ĝ` is the dual group of the split group `G` with root datum `P`, and `Out(G)`
acts on `P` through `μ`. `π_0(κ)` acts on `W = W(Φ)` by conjugation through `μ ∘ o_G(κ)`. The set
`Φ_H` of the roots of `H` consists of the `α ∈ Φ` whose coroot, a character of `T̂`, is trivial at
`κ`. `s a = (w_a, a)` is the lift of Lemme 1.9.1: `π_0(κ)` acts on `t` through `w_a · μ(o_G(κ) a)`,
the action on `T̂` of an element of the component `a` of `(Ĝ ⋊ Out(G))_κ` (`w_a ∈ W`, not
necessarily in `W_H`). `π_0(κ)` acts on `W_H = W(Φ_H)` by conjugation by `s a`.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
structure ChevalleyPresentation where
  /-- `Ĝ` is the dual group of `G`, and `T` is its maximal torus `T̂`. -/
  dual : ComplementaryLemmas.DualGroup T P
  /-- The action of `π_0(κ)` on `W = W(Φ)` defining `W ⋊ π_0(κ)`. -/
  ψ : ComponentGroup O E.κ →* MulAut P.weylGroup
  /-- `ψ` is conjugation through `μ ∘ o_G(κ)`. -/
  coe_ψ : ∀ a w, ((ψ a w : P.weylGroup) : P.Aut) =
    μ (ComponentGroup.toOut O E.κ a) * w * (μ (ComponentGroup.toOut O E.κ a))⁻¹
  /-- `Φ_H`, the roots of `H`. -/
  ΦH : Finset ι
  /-- `α ∈ Φ_H` exactly when `α^∨(κ) = 1`. -/
  mem_ΦH : ∀ t, dual.torusPoint t = E.κ → ∀ i, i ∈ ΦH ↔ t (.ofAdd (P.coroot i)) = 1
  /-- The lift `s a = (w_a, a)` of Lemme 1.9.1: `π_0(κ)` acts on `t` through the outer action
  `w_a · μ(o_G(κ) a)` of `H`, `w_a ∈ W` not necessarily in `W_H`. -/
  s : ComponentGroup O E.κ →* P.weylGroup ⋊[ψ] ComponentGroup O E.κ
  /-- `s` is a section of `W ⋊ π_0(κ) → π_0(κ)`: `s a = (w_a, a)`. -/
  right_s : ∀ a, (s a).right = a
  /-- Some element of the component `a` acts on `T̂` by `w_a · μ(o_G(κ) a)`. -/
  exists_conj : ∀ a, ∃ x : twistedCentralizer O E.κ, (x : ComponentGroup O E.κ) = a ∧
    ∀ t, x.1 * .inl (dual.torusPoint t) = .inl (dual.autTorusPoint
      (((s a).left : P.Aut) * μ (ComponentGroup.toOut O E.κ a)) t) * x.1
  /-- The action of `π_0(κ)` on `W_H = W(Φ_H)` defining `W_H ⋊ π_0(κ)`. -/
  ψH : ComponentGroup O E.κ →*
    MulAut (Subgroup.closure (RootPairing.weylGroup.ofIdx P '' (ΦH : Set ι)))
  /-- `ψH a` is conjugation by `s a` (that is, by `w_a · ψ a`) restricted to `W_H ⊆ W`. -/
  coe_ψH : ∀ a w, ((ψH a w : Subgroup.closure (RootPairing.weylGroup.ofIdx P '' (ΦH : Set ι))) :
    P.weylGroup) = (s a).left * ψ a w * (s a).left⁻¹

namespace ChevalleyPresentation

variable {E P μ} (S : ChevalleyPresentation E P μ)

/-- `W_H = W(Φ_H) ⊆ W(Φ)`, generated by the reflections in `Φ_H`.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
abbrev weylGroupH : Subgroup P.weylGroup :=
  Subgroup.closure (RootPairing.weylGroup.ofIdx P '' (S.ΦH : Set ι))

/-- The canonical homomorphism `j : W_H ⋊ π_0(κ) → W ⋊ π_0(κ)` of Lemme 1.9.1,
`(w, a) ↦ (w, 1) · s a = (w w_a, a)`: the inclusion on `W_H`, over the identity of the quotient
`π_0(κ)`, sending `(1, a)` to the lift `s a = (w_a, a)`.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
def j : S.weylGroupH ⋊[S.ψH] ComponentGroup O E.κ →* P.weylGroup ⋊[S.ψ] ComponentGroup O E.κ where
  toFun g := SemidirectProduct.inl (g.left : P.weylGroup) * S.s g.right
  map_one' := by
    simp only [SemidirectProduct.one_left, SemidirectProduct.one_right, OneMemClass.coe_one,
      map_one, mul_one]
  map_mul' g h := by
    have key : ∀ a (w : S.weylGroupH), S.s a * SemidirectProduct.inl (w : P.weylGroup) =
        SemidirectProduct.inl (S.ψH a w : P.weylGroup) * S.s a := fun a w => by
      refine SemidirectProduct.ext ?_ ?_
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, map_one, MulAut.one_apply, S.coe_ψH, S.right_s,
          inv_mul_cancel_right]
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, mul_one, one_mul]
    show SemidirectProduct.inl ((g * h).left : P.weylGroup) * S.s (g * h).right =
      SemidirectProduct.inl (g.left : P.weylGroup) * S.s g.right *
        (SemidirectProduct.inl (h.left : P.weylGroup) * S.s h.right)
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul, map_mul,
      map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (S.s g.right), key, mul_assoc]

/-- The action of `W ⋊ π_0(κ)` on `A = k[ρ_κ × t]`: `(w, a)` sends `f` to
`p ↦ (w · μ(o_G(κ) a)) f(p a)`, `π_0(κ)` translating the fibre of `ρ_κ` and acting on `t`
through `μ ∘ o_G(κ)`, `W` by the Weyl action.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
def act : P.weylGroup ⋊[S.ψ] ComponentGroup O E.κ →* (E.coordRing k X ≃ₐ[k] E.coordRing k X) :=
  (AlgEquiv.algHomUnitsEquiv k _).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun g => AlgHom.pi fun p =>
        (P.symAction k ((g.left : P.Aut) * μ (ComponentGroup.toOut O E.κ g.right))).comp
          (Pi.evalAlgHom k _ (((1 : Γ), MulOpposite.op g.right) • p))
      map_one' := AlgHom.ext fun f => funext fun p => by
        simp only [AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply,
          SemidirectProduct.one_left, SemidirectProduct.one_right, OneMemClass.coe_one, map_one,
          mul_one, MulOpposite.op_one, AlgHom.one_apply]
        rw [show (((1 : Γ), (1 : (ComponentGroup O E.κ)ᵐᵒᵖ)) : Γ × _) = 1 from rfl, one_smul]
      map_mul' := fun g h => AlgHom.ext fun f => funext fun p => by
        have hg : ((g * h).left : P.Aut) * μ (ComponentGroup.toOut O E.κ (g * h).right) =
            (g.left * μ (ComponentGroup.toOut O E.κ g.right)) *
              (h.left * μ (ComponentGroup.toOut O E.κ h.right)) := by
          rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul, S.coe_ψ,
            map_mul, map_mul]
          group
        have hp : (((1 : Γ), MulOpposite.op (g * h).right) • p) =
            ((1 : Γ), MulOpposite.op h.right) • ((1 : Γ), MulOpposite.op g.right) • p := by
          rw [smul_smul, Prod.mk_mul_mk, one_mul, ← MulOpposite.op_mul,
            SemidirectProduct.mul_right]
        show P.symAction k _ (f _) = P.symAction k _ (P.symAction k _ (f _))
        rw [hg, hp, map_mul, AlgHom.mul_apply] }

/-- `k[c̄] = A^{W ⋊ π_0(κ)}`: `c̄` as the GIT quotient of `ρ_κ × t = Spec A` by `W ⋊ π_0(κ)`.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
def chevalleyRing : Subalgebra k (E.coordRing k X) :=
  letI := MulSemiringAction.compHom (E.coordRing k X) (S.act k)
  haveI : SMulCommClass (P.weylGroup ⋊[S.ψ] ComponentGroup O E.κ) k (E.coordRing k X) :=
    ⟨fun g r a => map_smul (S.act k g) r a⟩
  FixedPoints.subalgebra k (E.coordRing k X) (P.weylGroup ⋊[S.ψ] ComponentGroup O E.κ)

/-- `k[c̄_H] = A^{W_H ⋊ π_0(κ)}`, `W_H ⋊ π_0(κ)` acting through `j` (Lemme 1.9.1), so `π_0(κ)`
acts on `t` through the lift `s`, that is through the outer action of `H`.
See more: ngo-lemme-fondamental, §1.9, prose (before Lemme 1.9.1), p. 18.
Catalogue: nt-con-realizing-c-and-c-h-as-git-quotients-of-t-by-a-common-torsor. -/
def endoscopicChevalleyRing : Subalgebra k (E.coordRing k X) :=
  letI := MulSemiringAction.compHom (E.coordRing k X) ((S.act k).comp S.j)
  haveI : SMulCommClass (S.weylGroupH ⋊[S.ψH] ComponentGroup O E.κ) k (E.coordRing k X) :=
    ⟨fun g r a => map_smul (S.act k (S.j g)) r a⟩
  FixedPoints.subalgebra k (E.coordRing k X) (S.weylGroupH ⋊[S.ψH] ComponentGroup O E.κ)

/-- `ν^* : k[c̄] → k[c̄_H]`, the transfer `ν : c̄_H → c̄` (invariants under the larger group).
See more: ngo-lemme-fondamental, §1.9, unnumbered (after Lemme 1.9.1), p. 18.
Catalogue: nt-con-transfer-of-stable-conjugacy-classes-endoscopic-transfer-map. -/
def transfer : S.chevalleyRing k →ₐ[k] S.endoscopicChevalleyRing k :=
  Subalgebra.inclusion fun _ ha g => ha (S.j g)

/-- `t(D_G) ∈ k[c̄]`, `D_G = ∏_{α ∈ Φ} dα`: it is `W ⋊ π_0(κ)`-invariant, as `W ⋊ π_0(κ)` acts
on `t` through `Aut(Φ)`, which permutes `Φ` (`g · dα = d(gα)`).
See more: ngo-lemme-fondamental, §1.10, prose (before Lemme 1.10.2), p. 19.
Catalogue: nt-con-transfer-of-stable-conjugacy-classes-endoscopic-transfer-map. -/
def discriminant [Fintype ι] : S.chevalleyRing k :=
  ⟨E.t k X (P.rootProduct k Finset.univ), fun g => funext fun _ => by
    show P.symAction k _ (P.rootProduct k Finset.univ) = P.rootProduct k Finset.univ
    rw [RootPairing.rootProduct, map_prod]
    let h : P.Aut := g.left * μ (ComponentGroup.toOut O E.κ g.right)
    refine (Finset.prod_equiv (MulAction.toPerm h) (fun _ => by simp only [Finset.mem_univ])
      fun i _ => ?_).trans rfl
    show SymmetricAlgebra.lift _ _ = _
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul]
    exact congrArg _ (congrArg _ (RootPairing.Equiv.root_indexEquiv_eq_smul (P := P) i h).symm)⟩

/-- `ν^{rs} : c̄_H^{G-rs} = ν⁻¹(c̄^{rs}) → c̄^{rs}` on rings, `c̄^{rs} = c̄ ∖ D̄_G`.
See more: ngo-lemme-fondamental, §1.9, unnumbered (after Lemme 1.9.1), p. 18.
Catalogue: nt-con-transfer-of-stable-conjugacy-classes-endoscopic-transfer-map. -/
def transferRS [Fintype ι] :
    Localization.Away (S.discriminant k) →ₐ[k]
      Localization.Away (S.transfer k (S.discriminant k)) :=
  Localization.awayMapₐ (S.transfer k) _

/-- `D̄_G ⊆ c̄`, the twist of `D_G = ∏_{α ∈ Φ} dα`; its complement is `c̄^{rs}`.
See more: ngo-lemme-fondamental, §1.10, prose (before Lemme 1.10.2), p. 19.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
def twistedDiscriminant [Fintype ι] : Ideal (S.chevalleyRing k) :=
  (S.chevalleyRing k).divisorIdeal (S.discriminant k : E.coordRing k X)

/-- `D̄_H ⊆ c̄_H`, the twist of `D_H = ∏_{α ∈ Φ_H} dα`.
See more: ngo-lemme-fondamental, §1.10, prose (before Lemme 1.10.2), p. 19.
Catalogue: nt-con-twisted-discriminant-divisors-for-a-quasi-split-form-and-its. -/
def endoscopicTwistedDiscriminant : Ideal (S.endoscopicChevalleyRing k) :=
  (S.endoscopicChevalleyRing k).divisorIdeal (E.t k X (P.rootProduct k S.ΦH))

/-- `R^G_H ⊆ c̄_H`, cut out by `∏ dα` over the positive roots outside `Φ_H` (`W_H`-invariant,
Lemme 1.10.2), so that `ν^* D_G = D_H + 2 R^G_H`.
See more: ngo-lemme-fondamental, §1.10.3, p. 19.
Catalogue: nt-con-the-divisor-r-g-h-measuring-the-discrepancy-between-d-g-and. -/
def discrepancyDivisor [Fintype ι] (b : P.Base) : Ideal (S.endoscopicChevalleyRing k) := by
  classical
  exact (S.endoscopicChevalleyRing k).divisorIdeal
    (E.t k X (P.rootProduct k (Finset.univ.filter fun i => b.IsPos i ∧ i ∉ S.ΦH)))

end ChevalleyPresentation

end Presentation

variable {X} in
/-- `r_H^G(D) = (|Φ| - |Φ_H|) deg(D) / 2` for a divisor `D` of degree `deg D` (`Φ` finite).
See more: ngo-lemme-fondamental, §4.17.1, p. 87.
Catalogue: nt-not-endoscopic-discrepancy-invariant-r-h-g-d. -/
def discrepancyInvariant (P : RootPairing ι ℤ X Y) [Finite ι] (ΦH : Finset ι) (degD : ℤ) : ℚ :=
  ((Nat.card (Set.range P.root) : ℚ) - ΦH.card) * degD / 2

end Endoscopy
