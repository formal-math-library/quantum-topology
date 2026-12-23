import Canon.RepresentationTheory.GeometricLanglands.Hecke.Functor
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Action
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Sheaves.Presheaf

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry.Cameral

variable {W : Type*} [Group W] {X Y Λ : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction W X] [AddCommGroup Λ]

/-- The `W`-equivariant locally constant maps `f : p⁻¹(V) → Λ`, `f(w x) = ρ(w) f(x)`, the
sections over `V` of `(p_* Λ)^W`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered (just before Lemma 3.4).
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
def invariantSections (p : C(X, Y)) (hp : ∀ (w : W) (x : X), p (w • x) = p x)
    (ρ : Representation ℤ W Λ) (V : Set Y) : AddSubgroup (LocallyConstant (p ⁻¹' V) Λ) where
  carrier := {f | ∀ (w : W) (x : p ⁻¹' V),
    f ⟨w • x.1, show p (w • x.1) ∈ V by rw [hp]; exact x.2⟩ = ρ w (f x)}
  add_mem' := by
    intro f g hf hg w x
    simp only [Set.mem_ofPred_eq] at hf hg
    simp only [LocallyConstant.coe_add, Pi.add_apply, map_add, hf w x, hg w x]
  zero_mem' := by simp only [Set.mem_ofPred_eq, LocallyConstant.coe_zero, Pi.zero_apply,
    map_zero, implies_true]
  neg_mem' := by
    intro f hf w x
    simp only [Set.mem_ofPred_eq] at hf
    simp only [LocallyConstant.coe_neg, Pi.neg_apply, map_neg, hf w x]

/-- The restriction `(p_* Λ)^W(V) → (p_* Λ)^W(V')` along `V' ⊆ V`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered (just before Lemma 3.4).
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
def restrictSections (p : C(X, Y)) (hp : ∀ (w : W) (x : X), p (w • x) = p x)
    (ρ : Representation ℤ W Λ) {V V' : Set Y} (h : V' ⊆ V) :
    invariantSections p hp ρ V →+ invariantSections p hp ρ V' where
  toFun f := ⟨LocallyConstant.comap ⟨Set.inclusion (Set.preimage_mono h),
    continuous_inclusion _⟩ f.1, fun w x => f.2 w (Set.inclusion (Set.preimage_mono h) x)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `(p_* Λ)^W` for a `W`-invariant map `p : X → Y`, as a presheaf of abelian groups on `Y`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered (just before Lemma 3.4).
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
def invariantPushforward (p : C(X, Y)) (hp : ∀ (w : W) (x : X), p (w • x) = p x)
    (ρ : Representation ℤ W Λ) : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of Y) where
  obj V := AddCommGrpCat.of (invariantSections p hp ρ (V.unop : Set Y))
  map i := AddCommGrpCat.ofHom
    (restrictSections p hp ρ (SetLike.coe_subset_coe.mpr (leOfHom i.unop)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `W`-stable preimage `p⁻¹(U)`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered (just before Lemma 3.4).
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
def preimageSubMulAction (p : C(X, Y)) (hp : ∀ (w : W) (x : X), p (w • x) = p x)
    (U : Set Y) : SubMulAction W X where
  carrier := p ⁻¹' U
  smul_mem' := by intro w x hx; simpa only [Set.mem_preimage, hp] using hx

/-- The restriction `p° : p⁻¹(U) → U` of `p` over `U`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered (just before Lemma 3.4).
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
def restrictedCover (p : C(X, Y)) (hp : ∀ (w : W) (x : X), p (w • x) = p x) (U : Set Y) :
    C(preimageSubMulAction p hp U, U) :=
  ⟨fun x => ⟨p x.1, x.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The local system `A = (p°_* Λ)^W` on `U = C ∖ S`, for a cameral cover `p : C̃ → C` with branch
locus `S` and the cocharacter lattice `Λ` with its `W`-action `ρ`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered (just before Lemma 3.4).
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
def localSystem (p : C(X, Y)) (hp : ∀ (w : W) (x : X), p (w • x) = p x)
    (ρ : Representation ℤ W Λ) (S : Set Y) : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of ↥Sᶜ) :=
  invariantPushforward (restrictedCover p hp Sᶜ) (fun w x => Subtype.ext (hp w x.1)) ρ

/-- The dual local system `ᴸA = (p°_* ᴸΛ)^W` on `U = C ∖ S`, `ᴸΛ = Hom(Λ, ℤ)` with the
contragredient action.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered (just before Lemma 3.4).
Catalogue: rt-con-local-system-unramified-locus-cameral-cover. -/
def dualLocalSystem (p : C(X, Y)) (hp : ∀ (w : W) (x : X), p (w • x) = p x)
    (ρ : Representation ℤ W Λ) (S : Set Y) : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of ↥Sᶜ) :=
  localSystem p hp (Representation.dual ρ) S

end AlgebraicGeometry.Cameral

namespace AlgebraicGeometry

/-- The gauge presentation of `H`-local systems on the formal disc `D` and the punctured disc
`D^×` at one test ring `R`: the arc group `H(O)` inside the loop group `H(K)`, the regular
connection forms `𝔥[[t]]dt` inside the meromorphic ones `𝔥((t))dt`, the adjoint action and the
logarithmic derivative `dlog g = dg g⁻¹` of `H(K)`, and the gauge actions
`g · A = Ad_g A − dlog g`, compatible.
See more: glc-ii-kac-moody-fle, §B.7.12, (B.15).
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
structure FormalDiscGauge where
  /-- The arc group `H(O)`. -/ arc : Type u
  [arcGroup : Group arc]
  /-- The loop group `H(K)`. -/ loop : Type u
  [loopGroup : Group loop]
  /-- `H(O) ⊆ H(K)`. -/ arcToLoop : arc →* loop
  arcToLoop_injective : Function.Injective arcToLoop
  /-- The regular connection forms `𝔥[[t]]dt`. -/ regular : Type u
  [regularAction : MulAction arc regular]
  /-- The meromorphic connection forms `𝔥((t))dt`. -/ meromorphic : Type u
  [meromorphicAddCommGroup : AddCommGroup meromorphic]
  [meromorphicAction : MulAction loop meromorphic]
  /-- The adjoint action `Ad : H(K) → Aut(𝔥((t))dt)`. -/
  adjoint : loop →* AddMonoid.End meromorphic
  /-- The logarithmic derivative `dlog g = dg g⁻¹`. -/ dlog : loop → meromorphic
  dlog_mul (g h : loop) : dlog (g * h) = dlog g + adjoint g (dlog h)
  smul_eq_adjoint_sub_dlog (g : loop) (A : meromorphic) : g • A = adjoint g A - dlog g
  /-- `𝔥[[t]]dt ⊆ 𝔥((t))dt`. -/ incl : regular → meromorphic
  incl_injective : Function.Injective incl
  incl_smul (g : arc) (A : regular) : incl (g • A) = arcToLoop g • incl A

attribute [instance] FormalDiscGauge.arcGroup FormalDiscGauge.loopGroup
  FormalDiscGauge.regularAction FormalDiscGauge.meromorphicAddCommGroup
  FormalDiscGauge.meromorphicAction

namespace FormalDiscGauge

variable (D : FormalDiscGauge.{u})

/-- `LS^reg_H = (𝔥[[t]]dt)/H(O)`, the action groupoid of the gauge action.
See more: glc-ii-kac-moody-fle, §B.7.12, (B.15).
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
abbrev RegularLocalSystems := ActionCategory D.arc D.regular

/-- `LS^mer_H = (𝔥((t))dt)/H(K)`, the action groupoid of the gauge action.
See more: glc-ii-kac-moody-fle, §B.7.12, (B.15).
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
abbrev MeromorphicLocalSystems := ActionCategory D.loop D.meromorphic

/-- The natural map `LS^reg_H → LS^mer_H` (B.15): a regular connection is a meromorphic one, and a
gauge transformation in `H(O)` is one in `H(K)`.
See more: glc-ii-kac-moody-fle, §B.7.12, (B.15).
Catalogue: rt-con-natural-map-ls-reg-h-ls-mer-h. -/
def regularToMeromorphic : D.RegularLocalSystems ⥤ D.MeromorphicLocalSystems where
  obj x := ActionCategory.objEquiv D.loop D.meromorphic (D.incl x.back)
  map {x y} f := ⟨D.arcToLoop f.1, by
    let g : D.arc := f.1
    have h : g • x.back = y.back := f.2
    exact (D.incl_smul g x.back).symm.trans (congrArg D.incl h)⟩
  map_id _ := Subtype.ext (map_one D.arcToLoop)
  map_comp _ _ := Subtype.ext (map_mul D.arcToLoop _ _)

end AlgebraicGeometry.FormalDiscGauge

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- The abelianized Hecke functor `^L_ab H^{μ,x}_C̃ = (^LTrans^{μ,x̃})_*` on `D(^LHiggs_C̃)`, the
push-forward along the translation automorphism `^LTrans^{μ,x̃}`.
See more: donagi-pantev-langlands-hitchin, §A.2, unnumbered, p. 72.
Catalogue: rt-con-abelianized-hecke-functor-l-ab-h-x-c. -/
def abelianizedHeckePushforward {Higgs : C} (trans : Higgs ≅ Higgs) : F.D Higgs ⥤ F.D Higgs :=
  F.pushShriek trans.hom

/-- The abelianized Hecke operator `^L_ab H_μ : D(^LHiggs_C̃) → D(^LHiggs_C̃ × C̃)`,
`K ↦ (^LTrans_μ, pr₂)_* pr₁^* K`, for the translation family
`^LTrans_μ : ^LHiggs_C̃ × C̃ → ^LHiggs_C̃` with `(^LTrans_μ, pr₂)` an automorphism over `C̃`.
See more: donagi-pantev-langlands-hitchin, §5.4, unnumbered (p. 59).
Catalogue: rt-con-abelianized-hecke-operator-l-ab-h-d-b-coh. -/
def abelianizedHeckeOperator {Higgs Ct : C} (trans : Higgs ⊗ Ct ⟶ Higgs)
    [IsIso (lift trans (snd Higgs Ct))] : F.D Higgs ⥤ F.D (Higgs ⊗ Ct) :=
  F.pull (fst Higgs Ct) ⋙ F.pushShriek (lift trans (snd Higgs Ct))

/-- The classical-limit Hecke functor `^LH_{μ,x}(E, φ) = q_!(p^*(E, φ) ⊗ ^LI_{μ,x})`, for the
projections `p, q : ^LHecke^{μ,x} → ^LBun` and the classical-limit Hecke kernel `^LI_{μ,x}`.
See more: donagi-pantev-langlands-hitchin, formula (3), p. 15.
Catalogue: rt-con-classical-limit-hecke-functor-lh-x. -/
def classicalLimitHeckeFunctor {Hecke Bun : C} (p q : Hecke ⟶ Bun) (kernel : F.D Hecke) :
    F.D Bun ⥤ F.D Bun :=
  F.pull p ⋙ tensorRight kernel ⋙ F.pushShriek q

end CategoryTheory.ShriekSheafFormalism
