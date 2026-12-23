import Canon.AlgebraicGeometry.AffineGrassmannian.LineBundle
import Canon.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel
import Canon.RepresentationTheory.GeometricLanglands.Satake
import Mathlib.Algebra.Torsor.Defs

universe u

noncomputable section

open MulOpposite

namespace AlgebraicGeometry.AffineGrassmannian

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {R : Type u}
  [CommRing R] [Algebra k R]

/-- The left action of the arc group `G(O) = G(R[[t]])` on `Gr_G(R) = G(K)/G(O)` through
`G(O) ⊆ G(K)`, `g · h G(O) = g h G(O)`: the action along which `Fr(P) ×^{G(O)} Gr_G` is formed.
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
instance arcGroupMulAction : MulAction (ArcGroup k H R) (AffineGrassmannian k H R) :=
  MulAction.compHom _ (ArcGroup.toLoopGroup k H R)

variable (k H R) in
/-- A `G`-bundle `P` on the formal disc `D_x = Spec R[[t]]`, given by its set `Fr(P)` of frames
(trivialisations `G × D_x ≅ P`) with the right action `φ ↦ φ ∘ g` of `G(O)`, which is simply
transitive: `Fr(P)` is a right `G(O)`-torsor (Mathlib's `Torsor` under `G(O)ᵐᵒᵖ`). For the oper
bundle `P^Op_Ǧ` the frames are trivialisations over `D_x` of the induced bundle.
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
structure DiscTorsor where
  /-- The frames (trivialisations over `D_x`) of the bundle. -/
  Frame : Type u
  /-- The right action `φ ↦ φ ∘ g` of `G(O)` on frames, free and transitive, with a frame (the
  bundle is trivial over `D_x`); `ψ /ₛ φ` is the `g` with `ψ = φ ∘ g`. -/
  [torsor : Torsor (ArcGroup k H R)ᵐᵒᵖ Frame]

attribute [instance] DiscTorsor.torsor

/-- The twisted affine Grassmannian `Gr_{G,P,x} = Fr(P) ×^{G(O)} Gr_G`: the pairs `(P', α)` of a
`G`-bundle `P'` on `D_x` and an isomorphism `α : P' ≃ P` over `D_x^×`. For `G = Ǧ` and
`P = P^Op_Ǧ` the oper bundle, this is `Gr_{Ǧ,P^Op_Ǧ,x}`. A frame of `P` identifies it with
`Gr_G`; for the trivial bundle it is `Gr_G`.
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def Twisted (P : DiscTorsor k H R) : Type u :=
  MulAction.Twist (ArcGroup k H R) P.Frame (AffineGrassmannian k H R)

/-- The point `[φ, h G(O)]` of `Gr_{G,P,x}`: the pair `(P', α)` where `P'` has a frame `ψ` with
`α ∘ ψ = φ ∘ h` over `D_x^×`.
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def Twisted.mk {P : DiscTorsor k H R} (φ : P.Frame) (y : AffineGrassmannian k H R) :
    Twisted P :=
  Quotient.mk (MulAction.twistSetoid _ _ _) (φ, y)

variable (k H R) in
/-- Connections on the trivial `G`-bundle over `D_x^×`, as needed for opers: a set `Conn` of
connection forms (`𝔤 ⊗ K dt`) with the gauge action of `G(K)`, the regular forms (`𝔤 ⊗ O dt`),
stable under `G(O)`, and the standard oper forms (`p₋₁ + 𝔟(K)`). Canon has no adjoint action of
`G = Spec H` on `𝔤 ⊗ K dt`; these are inputs.
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
structure GaugeData where
  /-- Connection forms on the trivial bundle over `D_x^×`. -/
  Conn : Type u
  /-- The gauge action `g · A = g A g⁻¹ - dg g⁻¹` of `G(K)`. -/
  [gauge : MulAction (LoopGroup k H R) Conn]
  /-- The forms regular on `D_x`. -/
  regular : Set Conn
  /-- Regularity is preserved by the gauge action of `G(O)`. -/
  arc_smul_mem_regular : ∀ (g : ArcGroup k H R) (A : Conn), A ∈ regular →
    ArcGroup.toLoopGroup k H R g • A ∈ regular
  /-- The connection forms of standard oper form. -/
  operForm : Set Conn

attribute [instance] GaugeData.gauge

/-- A connection of standard oper form on the bundle `P` over `D_x^×`: its form `A(φ)` in every
frame `φ`, with `A(φ g) = g⁻¹ · A(φ)`, lying in the standard oper forms in every frame of the
set `B` of frames compatible with the oper `B`-reduction of `P = P^Op_Ǧ`.
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
structure OperConnection (P : DiscTorsor k H R) (C : GaugeData k H R) (B : Set P.Frame) where
  /-- The connection form in the frame `φ`. -/
  form : P.Frame → C.Conn
  /-- The change of frame `A(φ g) = g⁻¹ · A(φ)`. -/
  form_smul : ∀ (φ : P.Frame) (g : ArcGroup k H R),
    form (op g • φ) = (ArcGroup.toLoopGroup k H R g)⁻¹ • form φ
  /-- Standard oper form in the frames of the oper `B`-reduction. -/
  form_mem_operForm : ∀ φ ∈ B, form φ ∈ C.operForm

/-- The meromorphic connection induced by `A` on `P'` via `α` is regular, at `y = (P', α)`: in
some frame `ψ` of `P'`, `α ∘ ψ = φ ∘ h`, its form `h⁻¹ · A(φ)` is regular (then in every frame).
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def OperConnection.IsRegularAt {P : DiscTorsor k H R} {C : GaugeData k H R} {B : Set P.Frame}
    (A : OperConnection P C B) (y : Twisted P) : Prop :=
  ∃ (φ : P.Frame) (h : LoopGroup k H R),
    y = Twisted.mk φ (QuotientGroup.mk h) ∧ h⁻¹ • A.form φ ∈ C.regular

/-- `Op^{mon-free}_{Ǧ,x}`: the triples `(A, P', α)`, `A` a connection of standard oper form on
`P^Op_Ǧ` over `D_x^×` and `(P', α) ∈ Gr_{Ǧ,P^Op_Ǧ,x}`, with `α^* A` regular on `D_x`.
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def MonodromyFreeOper (P : DiscTorsor k H R) (C : GaugeData k H R) (B : Set P.Frame) : Type u :=
  {p : OperConnection P C B × Twisted P // p.1.IsRegularAt p.2}

/-- The map `Op^{mon-free}_{Ǧ,x} → Gr_{Ǧ,P^Op_Ǧ,x}`, `(A, P', α) ↦ (P', α)`.
See more: glc-v-multiplicity-one, Remark 8.9.8.
Catalogue: rt-con-twisted-affine-grassmannian. -/
def MonodromyFreeOper.toTwisted {P : DiscTorsor k H R} {C : GaugeData k H R} {B : Set P.Frame}
    (p : MonodromyFreeOper P C B) : Twisted P :=
  p.1.2

end AlgebraicGeometry.AffineGrassmannian

end
