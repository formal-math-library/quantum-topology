import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra.Support
import Canon.PrTensor.RelativeProduct
import Canon.Published2.Bicolimit
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Products.Associator

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear

namespace CategoryTheory.MonoidalCategory

variable (𝒜 : Type u₁) [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] (𝒯 : Type u₂) [Category.{v₂} 𝒯]
  (C : Type u₃) [Category.{v₃} C] [MonoidalLeftAction 𝒜 C]

/-- The *weak invariants* `C^H = Fun_{QCoh(H)_S}(QCoh(S), C)` of a weak action of `H` on `C`: the
`𝒜`-linear functors `F : 𝒯 → C`, `a ⊙ F(t) ≅ F(a ⊙ t)` (`𝒜 = QCoh(H)_S`, `𝒯 = QCoh(S)`).
See more: GLC II (Kac–Moody localization and the FLE), Remark E.1.2, footnote 84.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
structure WeakInvariants [MonoidalLeftAction 𝒜 𝒯] where
  /-- The underlying functor. -/ functor : 𝒯 ⥤ C
  /-- The `𝒜`-linear structure `a ⊙ F(t) ≅ F(a ⊙ t)`. -/ [linear : functor.LeftLinear 𝒜]

namespace WeakInvariants

variable {𝒜 𝒯 C} [MonoidalLeftAction 𝒜 𝒯]

attribute [instance] linear

/-- A morphism of weak invariants: a natural transformation commuting with the `μₗ`.
See more: GLC II (Kac–Moody localization and the FLE), Remark E.1.2, footnote 84.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
@[ext]
structure Hom (F G : WeakInvariants 𝒜 𝒯 C) where
  /-- The natural transformation. -/ τ : F.functor ⟶ G.functor
  comm (a : 𝒜) (t : 𝒯) : a ⊴ₗ τ.app t ≫ μₗ G.functor a t = μₗ F.functor a t ≫ τ.app (a ⊙ₗ t)

/-- The category `C^H` of weak invariants.
See more: GLC II (Kac–Moody localization and the FLE), Remark E.1.2, footnote 84.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
instance : Category (WeakInvariants 𝒜 𝒯 C) where
  Hom := Hom
  id F := ⟨𝟙 _, fun a t => by
    simp only [NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Category.comp_id]⟩
  comp f g := ⟨f.τ ≫ g.τ, fun a t => by
    rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩

/-- The forgetful functor `oblv : C^H → C`, evaluation at `t₀` (the unit `𝒪_S`).
See more: GLC II (Kac–Moody localization and the FLE), Remark E.1.2, footnote 84.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
def oblv (t₀ : 𝒯) : WeakInvariants 𝒜 𝒯 C ⥤ C where
  obj F := F.functor.obj t₀
  map f := f.τ.app t₀

end WeakInvariants

/-- The averaging functor `Av_* : C → C^H`, right adjoint to `oblv = ev_{t₀}` (`t₀ = 𝒪_S`).
See more: GLC II (Kac–Moody localization and the FLE), §E.1.5, formula (E.2).
Catalogue: rt-con-l-s-averaging-functor. -/
structure Averaging [MonoidalLeftAction 𝒜 𝒯] (t₀ : 𝒯) where
  /-- `Av_*`. -/ av : C ⥤ WeakInvariants 𝒜 𝒯 C
  /-- `oblv ⊣ Av_*`. -/ adj : WeakInvariants.oblv t₀ ⊣ av

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

/-- The *weak coinvariants* `C_H = QCoh(S) ⊗_{QCoh(H)_S} C` of a weak action of `H` on `C`: the
relative tensor product of `𝒯` and `C` over `𝒜` (`𝒜 = QCoh(H)_S`, `𝒯 = QCoh(S)`). The source takes
it among presentable dg-categories, this is the one of locally presentable `k`-linear categories.
See more: GLC II (Kac–Moody localization and the FLE), Remark E.1.2, footnote 84.
Catalogue: rt-not-weak-invariants-coinvariants-group-scheme-action. -/
abbrev WeakCoinvariants (k : Type u) [Field k] (𝒜 : Type (u + 1)) [Category.{u} 𝒜]
    [MonoidalCategory 𝒜] (𝒯 : Type (u + 1)) [Category.{u} 𝒯] [Preadditive 𝒯] [Linear k 𝒯]
    [MonoidalRightAction 𝒜 𝒯] (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C]
    [MonoidalLeftAction 𝒜 C] : Type _ :=
  PrTensor.RelativeDeligneKellyProduct k 𝒜 𝒯 C

end CategoryTheory.MonoidalCategory

namespace CategoryTheory

variable {k : Type w} [Field k]

namespace GmGradedCategory

/-- Unshearing on the lines of `Rep(𝔾_m)`: `k(n)[m]♭ = k(n)[m - n]`, `(m, n) ↦ (m - n, n)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 6.3.2.
Catalogue: rt-def-shearing-graded-categories. -/
def unshearAddEquiv : ℤ × ℤ ≃+ ℤ × ℤ where
  toFun a := (a.1 - a.2, a.2)
  invFun a := (a.1 + a.2, a.2)
  left_inv a := Prod.ext (sub_add_cancel a.1 a.2) rfl
  right_inv a := Prod.ext (add_sub_cancel_right a.1 a.2) rfl
  map_add' a b := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The *shear* `D♯` of a graded category: the same `k`-linear category, `M ∈ Rep(𝔾_m)` acting as
`M♭` acted on `D`, so `k(n)[m]` acts as `k(n)[m - n]`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 6.3.2.
Catalogue: rt-def-shearing-graded-categories. -/
def shear (D : GmGradedCategory.{w, v, u} k) : GmGradedCategory.{w, v, u} k where
  carrier := PullbackShift D.carrier unshearAddEquiv.toAddMonoidHom
  isLinear := inferInstanceAs (Linear k D.carrier)
  shift_linear a := by exact D.shift_linear (unshearAddEquiv.toAddMonoidHom a)

end GmGradedCategory

/-- The *shear* `C♯ = (C^{𝔾_m})♯ ⊗_{Rep(𝔾_m)} Vect` of a `𝔾_m`-category: invariants the shear of
`C^{𝔾_m}`, underlying category the orbit category of that sheared graded category.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 6.3.6.
Catalogue: rt-def-shearing-categories-gm-action. -/
noncomputable def GmCategory.shear (C : GmCategory.{w, v, u} k) : GmCategory.{w, v, u} k :=
  ⟨C.invariants.shear, GmGradedCategory.orbit C.invariants.shear⟩

/-- The stabilized averaging behind `(π_* ∘ es^!)^Av`: `Φ_α = (π_x)_* ∘ es^!_x ∘ Av^{N^α}_*` over a
directed system, a functor `α ↦ Φ_α` on `Iᵒᵖ` (transitions `Φ_{α'} → Φ_α` for `α ≤ α'`) eventually
constant at each object (`Functor.IsEventuallyConstantTo`), and `Φ^Av` on the quotient
`q : C → Q` (to coinvariants, a localization, so that a functor out of `Q` is determined by its
composite with `q`) agreeing with the stable value: isos `Φ^Av(q c) ≅ Φ_α(c)` above a threshold,
natural in `c` and compatible with the transitions.
See more: GLC III (compatibility with parabolic induction), §§9.2.5–9.2.9.
Catalogue: rt-con-construction-functor-av. -/
structure StabilizedAverage {I : Type w} [Preorder I] [IsDirected I (· ≤ ·)] {C : Type u₁}
    [Category.{v₁} C] {Q : Type u₂} [Category.{v₂} Q] {E : Type u₃} [Category.{v₃} E]
    (q : C ⥤ Q) where
  /-- `α ↦ Φ_α`, with the transitions `Φ_{α'} → Φ_α` (`α ≤ α'`). -/ av : Iᵒᵖ ⥤ C ⥤ E
  stabilizes (c : C) :
    ∃ α₀ : I, (av ⋙ (evaluation C E).obj c).IsEventuallyConstantTo (Opposite.op α₀)
  /-- `q` is a quotient: the localization of `C` at some class of morphisms. -/
  isLocalization : ∃ W : MorphismProperty C, q.IsLocalization W
  /-- `Φ^Av : Q → E`. -/ lift : Q ⥤ E
  /-- The index from which `Φ^Av(q c)` is the stable value `Φ_α(c)`. -/ threshold : C → I
  /-- `Φ^Av(q c) ≅ Φ_α(c)` for `α` above the threshold of `c`. -/
  liftIso (c : C) {α : I} (h : threshold c ≤ α) :
    lift.obj (q.obj c) ≅ (av.obj (Opposite.op α)).obj c
  liftIso_natural {c c' : C} (f : c ⟶ c') {α : I} (h : threshold c ≤ α) (h' : threshold c' ≤ α) :
    lift.map (q.map f) ≫ (liftIso c' h').hom = (liftIso c h).hom ≫ (av.obj (Opposite.op α)).map f
  liftIso_transition (c : C) {α α' : I} (h : threshold c ≤ α) (hα : α ≤ α') :
    (liftIso c (h.trans hα)).hom ≫ (av.map (homOfLE hα).op).app c = (liftIso c h).hom

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- The co-category `colim_U D(U)` of a directed system `D` of categories with coherent transitions
(for `D-mod_{1/2}(Bun_G)_co`: the quasi-compact co-truncative opens `U`, with `(j_{U → U'})_*`), and
its tautological functors `ι_U = (j_U)_{*,co}`: a colimit in the bicategory of categories. The
source takes the colimit among presentable dg-categories; these transitions preserve compact
objects, and this is the category of compact objects, for `D(U)` that of `D-mod_{1/2}(U)`.
See more: GLC I (construction of the functor), §5.3.3.
Catalogue: rt-con-tautological-functor-co-co-category. -/
structure DirectedColimitCat {𝒰 : Type w} [Preorder 𝒰] [IsDirected 𝒰 (· ≤ ·)]
    (D : LocallyDiscrete 𝒰 ⥤ᵖ Cat.{v, u}) where
  /-- The co-category. -/ carrier : Cat.{v, u}
  /-- `(j_U)_{*,co}`, coherently `(j_{U'})_{*,co} ∘ (j_{U → U'})_* ≅ (j_U)_{*,co}`. -/
  ι : D ⟶ Published2.Bicolimit.constant (LocallyDiscrete 𝒰) carrier
  isBicolimit : Published2.Bicolimit.IsBicolimit ι

end CategoryTheory
