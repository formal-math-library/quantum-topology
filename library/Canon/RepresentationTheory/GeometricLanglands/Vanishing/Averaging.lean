import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Laumon
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.CategoryTheory.Action.Basic

noncomputable section

universe t w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Polynomial

/-- The affine line over a field `κ` as a space of `C`, when the affine schemes of finite type over
`κ` are spaces of `C` through `ι`. -/
abbrev ComplementaryLemmas.affineLine {C : Type u} [Category.{v} C] {κ : Type t} [Field κ]
    (ι : (FGAlgCat.{t} κ)ᵒᵖ ⥤ C) : C :=
  ι.obj (op ⟨.of κ κ[X], inferInstance⟩)

namespace CategoryTheory.ShriekSheafFormalism

open ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) {κ : Type t} [Field κ]

/-- Half Tate twists `ℚ_ℓ(m/2)` on the base `𝟙_ C`, `m ∈ ℤ`: `ℚ_ℓ(0/2) ≅ ℚ_ℓ` and
`ℚ_ℓ((a+b)/2) ≅ ℚ_ℓ(a/2) ⊗ ℚ_ℓ(b/2)`; `ℚ_ℓ(1/2)` is a chosen square root of the Tate twist
`ℚ_ℓ(1)`. The latter is known by the cohomology with compact supports of the affine line,
`p_! ℚ_ℓ ≅ ℚ_ℓ(-1)[-2]` for `p : 𝔸¹ → 𝟙_ C`. Here `C` is a category of spaces over a field `κ` that
contains the affine schemes of finite type over `κ` as a full subcategory, through `ι`. No coherence
between the isomorphisms is asked, as the constructions below use only the objects `ℚ_ℓ(m/2)`.
See more: fgv-whittaker-patterns, §2.2.
See more: fgv-whittaker-patterns, Formula (4.7).
See more: fgv-whittaker-patterns, formula (7.4).
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k, rt-con-averaging-functor-h-d-n-e,
rt-con-complex-w-d-e. -/
structure HalfTateTwist (ι : (FGAlgCat.{t} κ)ᵒᵖ ⥤ C) [ι.Full] [ι.Faithful] where
  /-- `ℚ_ℓ(m/2)`. -/ obj : ℤ → F.D (𝟙_ C)
  /-- `ℚ_ℓ(0/2) ≅ ℚ_ℓ`. -/ zeroIso : obj 0 ≅ 𝟙_ (F.D (𝟙_ C))
  /-- `ℚ_ℓ((a+b)/2) ≅ ℚ_ℓ(a/2) ⊗ ℚ_ℓ(b/2)`. -/ addIso (a b : ℤ) : obj (a + b) ≅ obj a ⊗ obj b
  /-- `𝔸¹ → 𝟙_ C` has a direct image with compact supports. -/
  compactifiable : F.compactifiable (toUnit (affineLine ι))
  /-- `p_! ℚ_ℓ ≅ ℚ_ℓ(-1)[-2]` for `p : 𝔸¹ → 𝟙_ C`. -/
  affineLineIso : (F.pushShriek (toUnit (affineLine ι))).obj (𝟙_ (F.D (affineLine ι))) ≅
    (obj (-2))⟦(-2 : ℤ)⟧

variable {F} {ι : (FGAlgCat.{t} κ)ᵒᵖ ⥤ C} [ι.Full] [ι.Faithful]

/-- The normalisation `K ↦ K ⊗ ℚ_ℓ(m/2)[m]` on `D(Y)`, with `ℚ_ℓ(m/2)` pulled back along
`Y → 𝟙_ C`.
See more: fgv-whittaker-patterns, §2.2.
See more: fgv-whittaker-patterns, Formula (4.7).
See more: fgv-whittaker-patterns, formula (7.4).
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k, rt-con-averaging-functor-h-d-n-e,
rt-con-complex-w-d-e. -/
def HalfTateTwist.normalize (τ : F.HalfTateTwist ι) (Y : C) (m : ℤ) : F.D Y ⥤ F.D Y :=
  tensorRight ((F.pull (toUnit Y)).obj (τ.obj m)) ⋙ shiftFunctor (F.D Y) m

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.Laumon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {F : ShriekSheafFormalism.{w} C} {κ : Type t} [Field κ] {ι : (FGAlgCat.{t} κ)ᵒᵖ ⥤ C} [ι.Full]
  [ι.Faithful] (τ : F.HalfTateTwist ι)

/-- The averaging functor `H^d_{k,E} : D(Bun_k) → D(Bun_k)`,
`K ↦ h^→_!(h^{←*}K ⊗ π^* L^d_E) ⊗ ℚ_ℓ(dk/2)[dk]`, for `Mod^d_k` (`β : M ↪ M''`, `M''/M` torsion
of length `d`), `h^← = M`, `h^→ = M''`, `π = M''/M : Mod^d_k → Coh^d_0` and `L = L^d_E`.
See more: fgv-whittaker-patterns, §2.2.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
def averagingFunctor {Mod Coh Bun : C} (hl hr : Mod ⟶ Bun) (π : Mod ⟶ Coh) (L : F.D Coh)
    (d k : ℕ) : F.D Bun ⥤ F.D Bun :=
  F.pull hl ⋙ tensorRight ((F.pull π).obj L) ⋙ F.pushShriek hr ⋙ τ.normalize Bun ↑(d * k)

/-- The averaging functor `'H^d_{n,E} : D(Q̃^0) → D(Q̃^d)`,
`K ↦ 'h^→_!('h^{←*}K ⊗ (π ∘ 'q)^* L^d_E) ⊗ ℚ_ℓ(dn/2)[dn]`, for the correspondence
`Q̃^0 ← Z^d → Q̃^d` (`'h^←`, `'h^→`), `'q : Z^d → Mod^d_n`, `π : Mod^d_n → Coh^d_0`, `L = L^d_E`,
`E` of rank `n`. `W^d_E` is its value on `Ψ^0`.
See more: fgv-whittaker-patterns, Formula (4.7).
Catalogue: rt-con-averaging-functor-h-d-n-e. -/
def averagingFunctorQ {Z Mod Coh Q₀ Qd : C} (hl : Z ⟶ Q₀) (hr : Z ⟶ Qd) (q : Z ⟶ Mod)
    (π : Mod ⟶ Coh) (L : F.D Coh) (d n : ℕ) : F.D Q₀ ⥤ F.D Qd :=
  F.pull hl ⋙ tensorRight ((F.pull (q ≫ π)).obj L) ⋙ F.pushShriek hr ⋙ τ.normalize Qd ↑(d * n)

/-- The complex `W^d_{E,+} = (h̃^→_! h̃^{←*} W^{d+1}_E)|_{Q^d_+} ⊗ ℚ_ℓ((n-2)/2)[n-2]` on
`Q^d_+`, for the correspondence `Q^{d+1} ← Z → Y` of diagram (7.3) (`h̃^←`, `h̃^→`), the
restriction along `i : Q^d_+ → Y`, `W = W^{d+1}_E` and `n` the rank of `E`.
See more: fgv-whittaker-patterns, formula (7.4).
Catalogue: rt-con-complex-w-d-e. -/
def whittakerComplexPlus {Q Z Y Qplus : C} (hl : Z ⟶ Q) (hr : Z ⟶ Y) (i : Qplus ⟶ Y)
    (W : F.D Q) (n : ℕ) : F.D Qplus :=
  (τ.normalize Qplus ((n : ℤ) - 2)).obj ((F.pull i).obj ((F.pushShriek hr).obj ((F.pull hl).obj W)))

end AlgebraicGeometry.Laumon

namespace CategoryTheory

variable {P : Type*} [Category P] (G : Type*) [Group G] {ι : Type*} (parts : ι → ℕ)
  {U : ι → Type*} [∀ i, Category (U i)] (res : ∀ i, P ⥤ U i) {size : ∀ i, Fin (parts i) → ℕ}
  (swap : ∀ i (a b : Fin (parts i)), a ≠ b → size i a = size i b → U i ⥤ U i)
  (swapIso : ∀ i a b hab hs, res i ⋙ swap i a b hab hs ≅ res i)
  {R : ι → ι → Type*} (restr : ∀ {i j}, R i j → U i ⥤ U j)
  (restrIso : ∀ {i j} (r : R i j), res i ⋙ restr r ≅ res j)
  (block : ∀ {i j}, R i j → Fin (parts j) → Fin (parts i))

/-- An object of the category analogous to `A^d_n` over a partially symmetrized power: `F ∈ P`
with a `G`-action (`G = GL_n(ℚ_ℓ)`, here an abstract group) and, for each partition `i` (with
`parts i ≥ 1` parts of sizes `size i`), an action of `G^{parts i}` on `res i F = p_i^* F` such
that: its restriction along the diagonal `G → G^{parts i}` is `p_i^*` of the `G`-action; for
parts `a ≠ b` of equal size, it commutes with the `ℤ/2`-action on `X̊^i` swapping them
(`swap i a b = σ^*`, `swapIso : σ^* p_i^* ≅ p_i^*`), copy `a` going to copy `b`; for a
refinement `r` of `i` into `j` (`restr r = q^*` for `q : X̊^j → X̊^i`, `restrIso : q^* p_i^* ≅
p_j^*`, `block r` the part of `i` containing each part of `j`), `q^*` of the action of `h` is
the action of `h ∘ block r`.
See more: fgv-whittaker-patterns, p. 51, prose, unnumbered.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
structure FactorizableAction where
  /-- `F` with its `G`-action. -/ toAction : Action P G
  /-- The action of `G^{parts i}` on `p_i^* F`. -/
  factor (i : ι) : (Fin (parts i) → G) →* End ((res i).obj toAction.V)
  factor_diag (i : ι) (g : G) : factor i (fun _ ↦ g) = (res i).map (toAction.ρ g)
  /-- Equal parts `d_a = d_b`, `a ≠ b`: the action commutes with the swap of `X̊^i`. -/
  factor_swap (i : ι) (a b : Fin (parts i)) (hab : a ≠ b) (hs : size i a = size i b)
      (h : Fin (parts i) → G) :
      (swapIso i a b hab hs).inv.app toAction.V ≫ (swap i a b hab hs).map (factor i h) ≫
        (swapIso i a b hab hs).hom.app toAction.V = factor i (h ∘ Equiv.swap a b)
  /-- Compatibility of the actions for a partition `i` and a refinement `j` of it. -/
  factor_restr {i j : ι} (r : R i j) (h : Fin (parts i) → G) :
      (restrIso r).inv.app toAction.V ≫ (restr r).map (factor i h) ≫
        (restrIso r).hom.app toAction.V = factor j (h ∘ block r)

variable {G parts res swap swapIso restr restrIso block}

/-- A morphism of factorizable actions: a `G`-equivariant `f : F → F'` with `p_i^* f`
equivariant for every `G^{parts i}`.
See more: fgv-whittaker-patterns, p. 51, prose, unnumbered.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
@[ext]
structure FactorizableAction.Hom
    (A B : FactorizableAction G parts res swap swapIso restr restrIso block) where
  /-- The `G`-equivariant map `F → F'`. -/ hom : A.toAction ⟶ B.toAction
  comm (i : ι) (h : Fin (parts i) → G) :
    A.factor i h ≫ (res i).map hom.hom = (res i).map hom.hom ≫ B.factor i h

/-- The category of factorizable actions.
See more: fgv-whittaker-patterns, p. 51, prose, unnumbered.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
instance FactorizableAction.instCategory :
    Category (FactorizableAction G parts res swap swapIso restr restrIso block) where
  Hom := FactorizableAction.Hom
  id A := ⟨𝟙 A.toAction, fun i h ↦ by
    simp only [Action.id_hom, Functor.map_id, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun i h ↦ by
    simp only [Action.comp_hom, Functor.map_comp]
    rw [reassoc_of% f.comm, g.comm, Category.assoc]⟩
  id_comp f := FactorizableAction.Hom.ext (Category.id_comp f.hom)
  comp_id f := FactorizableAction.Hom.ext (Category.comp_id f.hom)
  assoc f g h := FactorizableAction.Hom.ext (Category.assoc f.hom g.hom h.hom)

end CategoryTheory
