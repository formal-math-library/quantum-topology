import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Pairing
import Canon.RepresentationTheory.Soergel.Classical.Basic
import Canon.RepresentationTheory.Soergel.Classical.Duality
import Canon.RepresentationTheory.Soergel.BottSamelson
import Canon.RepresentationTheory.Soergel.Bimodule.StandardFiltration
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Quotient

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorProduct LaurentPolynomial
open CoxeterSystem (braidWord)

namespace CategoryTheory.Soergel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]
  {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (bs : List B → C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- `X` is the indecomposable Soergel bimodule `B_x` for Bott–Samelson objects `bs ω = B_ω`: `X` is
indecomposable, a summand of `B_ω` for every reduced expression `ω` of `x`, and no shift `X(m)` is
a summand of `B_ω` for `ω` shorter than `ℓ(x)` (self-duality then holds: a result).
See more: Williamson, *Schubert calculus and torsion explosion*, §2, unnumbered.
Catalogue: rt-con-soergel-bimodules. -/
def IsIndecomposableSoergel (x : W) : ObjectProperty C := fun X ↦
  Indecomposable X ∧ (∀ ω, cs.IsReduced ω → cs.wordProd ω = x → ∃ Y, Nonempty (bs ω ≅ X ⊞ Y)) ∧
    ∀ (ω : List B) (m : ℤ) (Y : C), ω.length < cs.length x → IsEmpty (bs ω ≅ X⟦m⟧ ⊞ Y)

/-- `B_I(X, Y)`: the additive closure of the morphisms `X → Y` factoring through a shift `B_ω(m)`
of the Bott–Samelson object of a reduced expression `ω` with `π(ω) ∈ I` (a two-sided ideal).
See more: Williamson, *Schubert calculus and torsion explosion*, §4, unnumbered.
Catalogue: rt-def-ideal-soergel-bimodules-associated-lower-ideal-w. -/
def ideal (I : Set W) (X Y : C) : AddSubgroup (X ⟶ Y) :=
  AddSubgroup.closure {f | ∃ (ω : List B) (m : ℤ) (g : X ⟶ (bs ω)⟦m⟧) (g' : (bs ω)⟦m⟧ ⟶ Y),
    cs.IsReduced ω ∧ cs.wordProd ω ∈ I ∧ f = g ≫ g'}

/-- `B^{≥x} = B / B_{≱x}`: `B = AddB bs` modulo `f ~ g ⟺ f − g ∈ B_{≱x}`, `≱x = {y | x ≰ y}`
(Bruhat order); its morphisms are the `Hom^{≥x}`.
See more: Williamson, *Schubert calculus and torsion explosion*, §4, unnumbered.
Catalogue: rt-def-quotient-category-b-x. -/
abbrev QuotientGE (x : W) : Type u :=
  CategoryTheory.Quotient (C := AddB bs) fun X Y f g ↦
    (IsAddB bs).ι.map f - (IsAddB bs).ι.map g ∈ ideal cs bs {y | ¬ cs.BruhatLE x y} X.obj Y.obj

/-- The category structure of `B^{≥x}` (Mathlib's `Quotient.category`).
See more: Williamson, *Schubert calculus and torsion explosion*, §4, unnumbered.
Catalogue: rt-def-quotient-category-b-x. -/
instance (x : W) : Category (QuotientGE cs bs x) := CategoryTheory.Quotient.category _

end CategoryTheory.Soergel

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {k A : Type u}
  [CommRing k] [CommRing A] [Algebra k A] (ρ : W →* A ≃ₐ[k] A) (ε : A →ₐ[k] k)

/-- `D_ω = C ⊗_{C^{s_m}} ⋯ ⊗_{C^{s₂}} C ⊗_{C^{s₁}} k` for `ω = s₁ ⋯ s_m`: `C = A` with `W` acting by
`ρ`, `C^s` the `s`-invariants, `k` a `C`-module through `ε`; `D_∅ = k`. The shift `(m)` is not
carried.
See more: Williamson, *Schubert calculus and torsion explosion*, §3, unnumbered.
Catalogue: rt-con-soergel-modules. -/
noncomputable def soergelModule (ω : List B) : ModuleCat.{u} A :=
  ω.foldl (fun N s ↦
      let φ := (AlgHom.equalizer (ρ (cs.simple s)).toAlgHom (AlgHom.id k A)).val.toRingHom
      (ModuleCat.extendScalars φ).obj ((ModuleCat.restrictScalars φ).obj N))
    ((ModuleCat.restrictScalars ε.toRingHom).obj (ModuleCat.of k k))

/-- Soergel modules: the direct summands of finite direct sums of the `D_ω` (ungraded).
See more: Williamson, *Schubert calculus and torsion explosion*, §3, unnumbered.
Catalogue: rt-con-soergel-modules. -/
def IsSoergelModule : ObjectProperty (ModuleCat.{u} A) := fun N ↦
  ∃ (n : ℕ) (ω : Fin n → List B) (N' : ModuleCat.{u} A),
    Nonempty ((⨁ fun a ↦ cs.soergelModule ρ ε (ω a)) ≅ N ⊞ N')

/-- `N` is the indecomposable Soergel module `D_x`: `N` is indecomposable, a summand of `D_ω` for
every reduced expression `ω` of `x`, and not a summand of `D_ω` for `ω` shorter than `ℓ(x)`
(ungraded: the underlying module of the source's graded `D_x`).
See more: Williamson, *Schubert calculus and torsion explosion*, §3, unnumbered.
Catalogue: rt-con-soergel-modules. -/
def IsIndecomposableSoergelModule (x : W) : ObjectProperty (ModuleCat.{u} A) := fun N ↦
  Indecomposable N ∧ (∀ ω, cs.IsReduced ω → cs.wordProd ω = x →
    ∃ N' : ModuleCat.{u} A, Nonempty (cs.soergelModule ρ ε ω ≅ N ⊞ N')) ∧
    ∀ (ω : List B) (N' : ModuleCat.{u} A), ω.length < cs.length x →
      IsEmpty (cs.soergelModule ρ ε ω ≅ N ⊞ N')

end CoxeterSystem

/-- Soergel's `c : M ↦ k ⊗_R M` on `R`-bimodules (`R ⊗ R`-modules), `R = Sym(V)`: extension of
scalars along `f ⊗ g ↦ ε(f) g`, `ε` the augmentation; the right action survives (as a left one).
See more: Williamson, *Schubert calculus and torsion explosion*, §3, unnumbered.
Catalogue: rt-con-functor-soergel-bimodules-soergel-modules. -/
noncomputable def SymmetricAlgebra.leftAugmentation (k V : Type u) [CommRing k] [AddCommGroup V]
    [Module k V] : ModuleCat.{u} (SymmetricAlgebra k V ⊗[k] SymmetricAlgebra k V) ⥤
      ModuleCat.{u} (SymmetricAlgebra k V) :=
  ModuleCat.extendScalars (Algebra.TensorProduct.productMap ((Algebra.ofId k _).comp
    (SymmetricAlgebra.algebraMapInv (R := k) (M := V))) (AlgHom.id k _)).toRingHom

namespace CategoryTheory

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasShift D ℤ] {σ A : Type*} [Ring A]
  [SetLike σ A] [AddSubgroupClass σ A]

/-- A graded action of the `ℤ`-graded ring `A = ⊕_d 𝒜_d` (`A = R^∨ ⊗ R^∨`) on `P` by
precomposition: additive `μ_d : 𝒜_d → Hom(P, P⟨d⟩)` (Mathlib's `ShiftedHom`) with `μ_0(1) = id`
and `μ_{i+j}(ab) = μ_j(b) ∘ μ_i(a)` (`ShiftedHom.comp`), a graded map `A → EndFM(P)ᵒᵖ`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §3.5, unnumbered.
Catalogue: rt-con-functor-v-homfm-graded-r-bimodules. -/
structure GradedEndAction (𝒜 : ℤ → σ) [GradedRing 𝒜] (P : D) where
  /-- The components `μ_d : 𝒜_d → Hom(P, P⟨d⟩)`. -/
  hom (d : ℤ) : 𝒜 d →+ ShiftedHom P P d
  hom_one : hom 0 ⟨1, SetLike.GradedOne.one_mem⟩ = ShiftedHom.mk₀ 0 rfl (𝟙 P)
  hom_mul {i j : ℤ} (a : 𝒜 i) (b : 𝒜 j) :
    hom (i + j) ⟨a * b, SetLike.GradedMul.mul_mem a.2 b.2⟩ = (hom j b).comp (hom i a) rfl

/-- The piece `V(G)_n = Hom(P, G⟨n⟩)` (`ShiftedHom P G n`) of `V(G) = HomFM(P, G)`, an abelian
group functorial in `G`; `⟨n⟩` is the shift (Tate twist) of `D`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §3.5, unnumbered.
Catalogue: rt-con-functor-v-homfm-graded-r-bimodules. -/
noncomputable def freeMonodromicHomPiece (P : D) (n : ℤ) : D ⥤ AddCommGrpCat.{v} :=
  shiftFunctor D n ⋙ preadditiveCoyoneda.obj (Opposite.op P)

/-- `V = HomFM(P, -) : G ↦ (Hom(P, G⟨n⟩))_{n ∈ ℤ}`, a `ℤ`-graded abelian group, a graded
`A`-module through `freeMonodromicHomSMul`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §3.5, unnumbered.
Catalogue: rt-con-functor-v-homfm-graded-r-bimodules. -/
noncomputable def freeMonodromicHom (P : D) : D ⥤ (ℤ → AddCommGrpCat.{v}) :=
  Functor.pi' (freeMonodromicHomPiece P)

/-- The graded action on `V(G)`: `a ∈ 𝒜_d` sends `φ ∈ V(G)_n` to `μ_d(a) · φ ∈ V(G)_m`,
`m = n + d` (precomposition, `ShiftedHom.comp`): degree `n` moves to `n + d`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for tilting objects*, §3.5, unnumbered.
Catalogue: rt-con-functor-v-homfm-graded-r-bimodules. -/
noncomputable def freeMonodromicHomSMul {𝒜 : ℤ → σ} [GradedRing 𝒜] {P : D}
    (μ : GradedEndAction 𝒜 P) (G : D) {d n m : ℤ} (h : n + d = m) (a : 𝒜 d)
    (φ : ShiftedHom P G n) : ShiftedHom P G m :=
  (μ.hom d a).comp φ h

end CategoryTheory

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type u} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W) (G : GradedBimodule.{u, u} (SymmetricAlgebra.evenGrading k (Dual k h)))

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "𝓗" => cs.iwahoriHeckeAlgebra
  (CoxeterMatrix.HeckeParameters.lusztig (M := M) (fun _ ↦ -1) fun _ _ _ ↦ rfl)

/-- `f : X_{sr} → X_{rs}` is Libedinsky's `f_sr`, `X_{sr} = B_s B_r B_s ⋯` (`m_{sr}` letters,
`(braidWord M r s).reverse`): `f` has degree 0 (it maps `bottSamelsonGrading` degree `i` into
degree `i`) and `f(1⊗) = 1⊗` (then `f` is unique: a result). The degree clause is not automatic:
for `m_{sr} ≥ 3`, `1⊗` generates only the summand `B_x` of `X_{sr}`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.2.1, unnumbered.
Catalogue: rt-def-morphism-f-sr. -/
def IsBraidVertex (s r : B) (f : P.BottSamelson cs (braidWord M r s).reverse →ₗ[𝓡 ⊗[k] 𝓡]
    P.BottSamelson cs (braidWord M s r).reverse) : Prop :=
  f 1 = 1 ∧ ∀ i, ∀ y ∈ P.bottSamelsonGrading cs (braidWord M r s).reverse i,
    f y ∈ P.bottSamelsonGrading cs (braidWord M s r).reverse i

/-- `f` is the `(s)`-labelled `2m`-valent vertex `f(s) : BS(w(t)) → BS(w(s))` of a realization,
balanced or not: `w(s)`, `w(t)` are the alternating words of length `m = m_st` ending in `s` and in
`t` (`braidWord M t s`, `braidWord M s t`), and `f` is the bimodule map of degree 0 (it maps
`bottSamelsonGrading` degree `i` into degree `i`) that sends the 1-tensor to the 1-tensor. The
source speaks of the unique such map; existence and uniqueness are results. For `m_st = ∞`, which
the source leaves out, both words are empty and `f` is the identity of `R`.
See more: Elias–Williamson, *Soergel calculus*, §5.6, p. 55.
Catalogue: rt-con-labeled-2m-valent-vertices-unbalanced-realizations. -/
def _root_.CoxeterMatrix.IsLabeledVertex (s t : B) (f : P.BottSamelson cs (braidWord M s t)
    →ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs (braidWord M t s)) : Prop :=
  f 1 = 1 ∧ ∀ i, ∀ y ∈ P.bottSamelsonGrading cs (braidWord M s t) i,
    f y ∈ P.bottSamelsonGrading cs (braidWord M t s) i

/-- `ch^Δ(G) = Σ_x h^Δ_x(G) H_x`, `H_x` the standard basis (chosen reduced words); a `finsum`,
finite for `Δ`-filtered `G`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.5, unnumbered.
Catalogue: rt-def-delta-character-nabla-character. -/
noncomputable def standardCharacter : 𝓗 :=
  ∑ᶠ x : W, AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ) (P.standardFiltrationPoly cs G x) •
    cs.iwahoriHeckeStandard _ x

/-- `ch^∇(G) = Σ_x \overline{h^∇_x(G)} H_x`, `H_x` the standard basis and the bar the exchange of `v`
and `v⁻¹` (`LaurentPolynomial.invert`): `ch^∇(G(1)) = v⁻¹ ch^∇(G)`, whilst `ch^Δ(G(1)) = v ch^Δ(G)`. A
`finsum`, finite for `∇`-filtered `G`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.5, unnumbered.
Catalogue: rt-def-delta-character-nabla-character. -/
noncomputable def costandardCharacter : 𝓗 :=
  ∑ᶠ x : W, LaurentPolynomial.invert (AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ)
    (P.costandardFiltrationPoly cs G x)) • cs.iwahoriHeckeStandard _ x

/-- The character `ch(G) = ch^Δ(G) ∈ H` of a Soergel bimodule.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered.
See more: Elias–Williamson, *Soergel calculus*, p. 26, prose, unnumbered.
Catalogue: rt-def-character-soergel-bimodule. -/
noncomputable abbrev character : 𝓗 := P.standardCharacter cs G

/-- `G` is perverse: every coordinate `a_z` of `ch(G) = Σ a_z b_z` in the Kazhdan–Lusztig basis
(Soergel's normalisation, `b_s = H_s + v`) lies in `ℤ≥0`; for `ch(G) = Σ c_x H_x` (`c = ch(G) δ_1`)
`a_z = Σ_x g_{z,x} c_x`, `g` the inverse Kazhdan–Lusztig polynomials (`H_x = Σ_z g_{z,x} b_z`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.2, unnumbered (p. 30).
Catalogue: rt-def-perverse-soergel-bimodule. -/
def IsPerverse : Prop := ∀ z : W, ∃ n : ℕ,
  (((P.character cs G : 𝓗) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)).sum
    (fun x c ↦ cs.inverseKLPolynomial z x * c) = n

namespace DiagrammaticHeckeModel

variable {P} {cs} (D : P.DiagrammaticHeckeModel cs)

/-- The top boundary dot `B_{ab} → B_{asb}`: a start dot on a new strand `s` between `a` and `b`.
See more: Elias–Williamson, *Soergel calculus*, §7.2, unnumbered.
Catalogue: rt-def-lower-terms-ideal-i-w. -/
def topDot (a b : List B) (s : B) : D.word (a ++ b) ⟶ D.word (a ++ s :: b) :=
  (D.wordAppend a b).hom ≫ D.word a ◁ ((λ_ (D.word b)).inv ≫ D.gens.startDot s ▷ D.word b) ≫
    (D.wordAppend a (s :: b)).inv

/-- `I_w ⊆ Hom(B_x, B_w)`: the lower terms, the additive closure of `ψ ≫ (top boundary dot)`.
See more: Elias–Williamson, *Soergel calculus*, §7.2, unnumbered.
Catalogue: rt-def-lower-terms-ideal-i-w. -/
def lowerTermsIdeal (x w : List B) : AddSubgroup (D.word x ⟶ D.word w) :=
  AddSubgroup.closure {φ | ∃ (a b : List B) (s : B) (hw : a ++ s :: b = w)
    (ψ : D.word x ⟶ D.word (a ++ b)), φ = ψ ≫ D.topDot a b s ≫ eqToHom (congrArg D.word hw)}

end DiagrammaticHeckeModel

end CoxeterMatrix.Realization

/-- `Tor^A_n(M, N) = 0` for `n > 0`. `Spec B₁ ×_{Spec A} Spec B₂` is an exact fibre product (exact
base change) iff `of A B₁`, `of A B₂` are Tor-independent: the affine case of the source.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §1.3, unnumbered.
Catalogue: rt-def-exact-fiber-product-exact-base-change. -/
def ModuleCat.IsTorIndependent {A : Type u} [CommRing A] (M N : ModuleCat.{u} A) : Prop :=
  ∀ n : ℕ, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj M).obj N)

open Classical in
/-- `T_s` on `𝔐 = ⊕_{λ ∈ Ω} ℤ[t, t⁻¹] e(λ)`, `t = T 1`, `λ_s = up s λ`: `T_s e(λ) = e(λ_s)` if
`λ < λ_s`, else `t² e(λ_s) + (t² − 1) e(λ)` (AJS: `(T_s − t²)(T_s + 1) = 0`, `.generic`).
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity…*,
§17.3, formula (1).
Catalogue: rt-con-hecke-algebra-module-structure-grothendieck-type-module. -/
noncomputable def alcoveHeckeOperator {S Ω : Type*} (up : S → Ω → Ω) (lt : Ω → Ω → Prop) (s : S) :
    Module.End ℤ[T;T⁻¹] (Ω →₀ ℤ[T;T⁻¹]) :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun a ↦ if lt a (up s a) then Finsupp.single (up s a) 1
    else (T 2 : ℤ[T;T⁻¹]) • Finsupp.single (up s a) 1 + (T 2 - 1 : ℤ[T;T⁻¹]) • Finsupp.single a 1

/-- An object of `K(W_a/W_{Σ'}, S)` (or `K(Ω)`): `S`-modules `M(c)`, `c ∈ Γ`, almost all `0`, and
`S_β`-submodules `M(c, β) ⊆ M(c) ⊕ M(β↑c)`, inside `M(c)` if `β↑c = c` (`S_β ⊆ S` subrings).
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity…*,
16.2, unnumbered.
Catalogue: rt-con-graded-module-category-k. -/
structure AJSObject (Γ Φ S : Type*) [CommRing S] (Sβ : Φ → Subsemiring S) (up : Φ → Γ → Γ) where
  /-- The modules `M(c)`. -/
  obj : Γ → ModuleCat.{v} S
  /-- The submodules `M(c, β)`. -/
  sub (c : Γ) (β : Φ) : Submodule (Sβ β) (obj c × obj (up β c))
  finite : {c | Nontrivial (obj c)}.Finite
  fixed_le (c : Γ) (β : Φ) :
    up β c = c → sub c β ≤ LinearMap.range (LinearMap.inl (Sβ β) (obj c) (obj (up β c)))

namespace AJSObject

variable {Γ Φ S : Type*} [CommRing S] {Sβ : Φ → Subsemiring S} {up : Φ → Γ → Γ}

/-- A morphism of `K`: maps `M(c) → N(c)` carrying each `M(c, β)` into `N(c, β)`.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity…*,
16.2, unnumbered.
Catalogue: rt-con-graded-module-category-k. -/
@[ext] structure Hom (X Y : AJSObject.{v} Γ Φ S Sβ up) where
  /-- The components. -/
  app (c : Γ) : X.obj c ⟶ Y.obj c
  map_sub (c : Γ) (β : Φ) (p : X.obj c × X.obj (up β c)) :
    p ∈ X.sub c β → ((app c).hom p.1, (app (up β c)).hom p.2) ∈ Y.sub c β

/-- The category `K`.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity…*,
16.2, unnumbered.
Catalogue: rt-con-graded-module-category-k. -/
instance : Category (AJSObject.{v} Γ Φ S Sβ up) where
  Hom := Hom
  id X := ⟨fun _ ↦ 𝟙 _, fun _ _ _ hp ↦ hp⟩
  comp f g := ⟨fun c ↦ f.app c ≫ g.app c, fun c β p hp ↦ g.map_sub c β _ (f.map_sub c β p hp)⟩

/-- A subobject `N ⊆ M` of `K(Ω)`: `N(λ) ⊆ M(λ)`, `N(λ, β) ⊆ M(λ, β) ∩ (N(λ) ⊕ N(β↑λ))`.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity…*,
§9.11, unnumbered.
Catalogue: rt-def-compatible-subobject-object-k-quotient-object. -/
structure Subobject (X : AJSObject.{v} Γ Φ S Sβ up) where
  /-- The submodules `N(λ)`. -/
  obj (c : Γ) : Submodule S (X.obj c)
  /-- The submodules `N(λ, β)`. -/
  sub (c : Γ) (β : Φ) : Submodule (Sβ β) (X.obj c × X.obj (up β c))
  sub_le (c : Γ) (β : Φ) : sub c β ≤ X.sub c β
  mem_obj (c : Γ) (β : Φ) (p : X.obj c × X.obj (up β c)) :
    p ∈ sub c β → p.1 ∈ obj c ∧ p.2 ∈ obj (up β c)

variable {X : AJSObject.{v} Γ Φ S Sβ up} (N : X.Subobject)

/-- `N` is compatible: `N(λ, β) = M(λ, β) ∩ (N(λ) ⊕ N(β↑λ))` for all `λ`, `β`.
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity…*,
§9.11, unnumbered.
Catalogue: rt-def-compatible-subobject-object-k-quotient-object. -/
def Subobject.IsCompatible : Prop := ∀ c β (p : X.obj c × X.obj (up β c)),
  p ∈ N.sub c β ↔ p ∈ X.sub c β ∧ p.1 ∈ N.obj c ∧ p.2 ∈ N.obj (up β c)

/-- `M/N`: `(M/N)(λ) = M(λ)/N(λ)`, `(M/N)(λ, β)` the image of `M(λ, β)` in `(M/N)(λ) ⊕ (M/N)(β↑λ)`
(`≅ M(λ, β)/N(λ, β)` for compatible `N`).
See more: Andersen–Jantzen–Soergel, *Representations of quantum groups at a p-th root of unity…*,
§9.11, unnumbered.
Catalogue: rt-def-compatible-subobject-object-k-quotient-object. -/
noncomputable def Subobject.quotient : AJSObject.{v} Γ Φ S Sβ up where
  obj c := ModuleCat.of S (X.obj c ⧸ N.obj c)
  sub c β := (X.sub c β).map (((N.obj c).mkQ.prodMap (N.obj (up β c)).mkQ).restrictScalars (Sβ β))
  finite := X.finite.subset fun c (hc : Nontrivial (X.obj c ⧸ N.obj c)) ↦
    (N.obj c).mkQ_surjective.nontrivial
  fixed_le c β hc := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨a, ha⟩ := X.fixed_le c β hc hp
    exact ⟨(N.obj c).mkQ a, by rw [← ha]; simp⟩

end AJSObject
