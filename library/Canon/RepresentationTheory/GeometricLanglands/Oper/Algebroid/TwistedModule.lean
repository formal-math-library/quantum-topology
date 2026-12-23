import Canon.AlgebraicGeometry.DModule.Crystal.IndFinite
import Canon.AlgebraicGeometry.DModule.Twisted.Gerbe

/-!
# Twisted D-crystals through cocycle data

Let `X` be a closed subspace of a formally smooth affine formal scheme `V`, with `X` and `V` equal
up to nilpotents, and `V⟨n⟩` the formal completion of `Vⁿ` along the diagonal. A line bundle `R` on
`V⟨2⟩` with an associative multiplication `β` defines the category `M_R(X)` of pairs `(M, τ)` of a
discrete module `M` on `V` and an isomorphism `τ : p₁^! M ⊗ R ≅ p₂^! M` on `V⟨2⟩` with
`p₂₃^!(τ) p₁₂^!(τ) = p₁₃^!(τ)` on `V⟨3⟩`.

## Main definitions

* `CategoryTheory.TwistedDescentData`: the data `V⟨•⟩`, `X` and `(R, β)`.
* `CategoryTheory.TwistedDescentData.TwistedModule`: the category `M_R(X)`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial ComplementaryLemmas

namespace CategoryTheory

/-- The data behind the category `M_R(X)`: the functions on the formal spaces `V⟨•⟩`, the closed
subspace `X` of `V`, and an object `(R, β)` of `G(V)`. As in `MultiplicativeLineBundle`, the
functions on `V⟨•⟩` may be any cosimplicial ring.
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
structure TwistedDescentData where
  /-- The functions on `V⟨•⟩`: those on `V⟨n + 1⟩` are in degree `n`. -/
  ring : CosimplicialObject CommRingCat.{u}
  /-- The ideal of `X` in `V`. -/
  ideal : Ideal (ring.obj ⦋0⦌)
  /-- The line bundle `R` on `V⟨2⟩` with its multiplication `β`. -/
  twist : ring.MultiplicativeLineBundle

namespace TwistedDescentData

variable (T : TwistedDescentData.{u})

/-- The ideal of `X`, embedded diagonally, in `V⟨n + 1⟩`; its powers define the topology on the
functions on `V⟨n + 1⟩`.
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
def diagonalIdeal (n : SimplexCategory) : Ideal (T.ring.obj n) :=
  T.ideal.comap (T.ring.map (SimplexCategory.const n ⦋0⦌ 0)).hom

theorem diagonalIdeal_le_comap {m n : SimplexCategory} (f : m ⟶ n) :
    T.diagonalIdeal m ≤ (T.diagonalIdeal n).comap (T.ring.map f).hom := fun x hx => by
  have h : (T.ring.map (SimplexCategory.const m ⦋0⦌ 0)).hom x =
      (T.ring.map (SimplexCategory.const n ⦋0⦌ 0)).hom ((T.ring.map f).hom x) :=
    congr($(T.ring.map_comp f (SimplexCategory.const n ⦋0⦌ 0)) x)
  rwa [diagonalIdeal, Ideal.mem_comap, h] at hx

/-- The pullback `p^!` along the projection `p : V⟨n + 1⟩ → V⟨m + 1⟩` that belongs to `f`.
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
abbrev pullback {m n : SimplexCategory} (f : m ⟶ n) :
    ModuleCat.{u} (T.ring.obj m) ⥤ ModuleCat.{u} (T.ring.obj n) :=
  formalShriek (T.ring.map f) (T.diagonalIdeal n)

/-- The isomorphism `p^! q^! ≅ (q p)^!`.
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
def pullbackComp {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n} (w : f ≫ g = h) :
    T.pullback f ⋙ T.pullback g ≅ T.pullback h :=
  formalShriek.compIso (by rw [← w]; exact (T.ring.map_comp f g).symm) (T.diagonalIdeal_le_comap g)

/-- The pullback `p^!(τ) : a^! M ⊗ p^* R ⟶ b^! M` of `τ : p₁^! M ⊗ R ⟶ p₂^! M` along a projection
`p` to `V⟨2⟩`, where `a = p₁ p` and `b = p₂ p`.
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
def faceTwist {M : ModuleCat.{u} (T.ring.obj ⦋0⦌)}
    (τ : (T.pullback (SimplexCategory.δ 1)).obj M ⊗ T.twist.R ⟶
      (T.pullback (SimplexCategory.δ 0)).obj M)
    {n : SimplexCategory} (p : ⦋1⦌ ⟶ n) {a b : ⦋0⦌ ⟶ n} (ha : SimplexCategory.δ 1 ≫ p = a)
    (hb : SimplexCategory.δ 0 ≫ p = b) :
    (T.pullback a).obj M ⊗ (T.ring.baseChange p).obj T.twist.R ⟶ (T.pullback b).obj M :=
  (T.pullbackComp ha).inv.app M ▷ (T.ring.baseChange p).obj T.twist.R ≫
    formalShriek.project _ _ _ _ ≫ (T.pullback p).map τ ≫ (T.pullbackComp hb).hom.app M

/-- The cocycle condition (344) `p₂₃^!(τ) p₁₂^!(τ) = p₁₃^!(τ)` on `V⟨3⟩`, where `β` identifies the
twists `p₁₂^* R ⊗ p₂₃^* R` and `p₁₃^* R` of the two sides.
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
def IsCocycle {M : ModuleCat.{u} (T.ring.obj ⦋0⦌)}
    (τ : (T.pullback (SimplexCategory.δ 1)).obj M ⊗ T.twist.R ⟶
      (T.pullback (SimplexCategory.δ 0)).obj M) : Prop :=
  T.faceTwist τ (SimplexCategory.δ 2) (a := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
        (b := SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (by decide) (by decide) ▷
        (T.ring.baseChange (SimplexCategory.δ 0)).obj T.twist.R ≫
      T.faceTwist τ (SimplexCategory.δ 0) (b := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (by decide)
        (by decide) =
    (α_ _ _ _).hom ≫ (T.pullback (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)).obj M ◁ T.twist.β.hom ≫
      T.faceTwist τ (SimplexCategory.δ 1) (by decide) (by decide)

/-- An object of `M_R(X)`: a discrete module `M` on `V` with an isomorphism
`τ : p₁^! M ⊗ R ≅ p₂^! M` that satisfies the cocycle condition (344).
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
structure TwistedModule where
  /-- The module `M` on `V`. -/
  obj : ModuleCat.{u} (T.ring.obj ⦋0⦌)
  /-- `M` is discrete: every element is killed by a power of the ideal of `X`. -/
  discrete (m : obj) : ∃ n, ∀ a ∈ T.ideal ^ n, a • m = 0
  /-- The isomorphism `τ`. -/
  τ : (T.pullback (SimplexCategory.δ 1)).obj obj ⊗ T.twist.R ≅
    (T.pullback (SimplexCategory.δ 0)).obj obj
  cocycle : T.IsCocycle τ.hom

/-- A morphism of `M_R(X)`: a map `f : M ⟶ M'` of modules with `τ' (p₁^! f ⊗ R) = p₂^! f τ`.
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
@[ext]
structure TwistedModule.Hom (M N : T.TwistedModule) where
  /-- The map of modules. -/
  hom : M.obj ⟶ N.obj
  comm : (T.pullback (SimplexCategory.δ 1)).map hom ▷ T.twist.R ≫ N.τ.hom =
    M.τ.hom ≫ (T.pullback (SimplexCategory.δ 0)).map hom

/-- The category `M_R(X)`.
See more: beilinson-drinfeld-hitchin, §7.10.25, unnumbered, display (344).
Catalogue: rt-con-category-m-r-r-twisted-modules-via-cocycle-data. -/
instance TwistedModule.category : Category T.TwistedModule where
  Hom := TwistedModule.Hom T
  id M := ⟨𝟙 _, by
    rw [Functor.map_id, Functor.map_id, id_whiskerRight, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Functor.map_comp, Functor.map_comp, comp_whiskerRight, Category.assoc, g.comm,
      reassoc_of% f.comm]⟩
  id_comp f := TwistedModule.Hom.ext (Category.id_comp f.hom)
  comp_id f := TwistedModule.Hom.ext (Category.comp_id f.hom)
  assoc f g h := TwistedModule.Hom.ext (Category.assoc f.hom g.hom h.hom)

end TwistedDescentData

end CategoryTheory
