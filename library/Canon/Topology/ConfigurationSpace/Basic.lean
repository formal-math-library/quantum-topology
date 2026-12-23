import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

universe u v w

open Function CategoryTheory Limits MonoidalCategory

/-- The *configuration space `X_n` of `n` points in the plane*: the quotient of
`{(z₁, …, zₙ) ∈ (ℝ²)ⁿ : zᵢ ≠ zⱼ for i ≠ j}` by the action of `Sₙ` permuting coordinates, with the
quotient topology. The plane `ℝ²` is `Fin 2 → ℝ` with the product topology.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor Categories, Remark 8.2.6.
Catalogue: qt-con-configuration-space-of-n-points-in-the-plane. -/
abbrev PlaneConfigurationSpace (n : ℕ) : Type :=
  UnorderedConfigurationSpace (Fin n) (Fin 2 → ℝ)

/-- The point of `X_n` represented by an ordered configuration `(z₁, …, zₙ)` of distinct points.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor Categories, Remark 8.2.6.
Catalogue: qt-con-configuration-space-of-n-points-in-the-plane. -/
def PlaneConfigurationSpace.mk {n : ℕ} (c : TopCat.configurationSpace (Fin n) (Fin 2 → ℝ)) :
    PlaneConfigurationSpace n :=
  Quot.mk _ c

/-- The *labeled configuration space* `Conf_P(M) = ⊔_{j ≥ 0} (Conf^j(M) × P^j)_{Σ_j}` of points of
`M` labeled by `P`: the coinvariants of the diagonal action of `Σ_j` permuting the points and the
labels together, in `V` = topological spaces with `⊗ = ×` (the `j = 0` summand is a point).
See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.12.
Catalogue: qt-def-labeled-configuration-space. -/
def LabeledConfigurationSpace (M : Type u) (P : Type v) [TopologicalSpace M] : Type (max u v) :=
  Σ j : ℕ, Quot fun x y : TopCat.configurationSpace (Fin j) M × (Fin j → P) ↦
    ∃ σ : Equiv.Perm (Fin j), y.1.1 = x.1.1 ∘ σ ∧ y.2 = x.2 ∘ σ

/-- The topology of `Conf_P(M)`: the disjoint union over `j` of the quotient topologies of the
subspace `Conf^j(M) × P^j ⊆ Mʲ × Pʲ`.
See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.12.
Catalogue: qt-def-labeled-configuration-space. -/
instance (M : Type u) (P : Type v) [TopologicalSpace M] [TopologicalSpace P] :
    TopologicalSpace (LabeledConfigurationSpace M P) := by
  unfold LabeledConfigurationSpace; infer_instance

/-- The point of `Conf_P(M)` given by `j` distinct points of `M` and their labels in `P`.
See more: Ayala–Francis–Tanaka, Factorization homology of stratified spaces, Definition 4.12.
Catalogue: qt-def-labeled-configuration-space. -/
def LabeledConfigurationSpace.mk {M : Type u} {P : Type v} [TopologicalSpace M] (j : ℕ)
    (x : TopCat.configurationSpace (Fin j) M × (Fin j → P)) : LabeledConfigurationSpace M P :=
  ⟨j, Quot.mk _ x⟩

/-- The *configuration space `Conf_i(M, A)` relative to `A ⊆ M`*: `Conf_i(M)` with the
configurations having at least one point in `A` collapsed to a base point, i.e. the pushout
`Conf_i(M) ∪_B *` of `B = {c | ∃ k, c k ∈ A}`. For `B = ∅` this is `Conf_i(M)₊`; so
`Conf_0(M, A) = S⁰` always.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5).
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
def RelativeConfigurationSpace (i : ℕ) (M : Type u) [TopologicalSpace M] (A : Set M) : Type u :=
  Quot fun x y : TopCat.configurationSpace (Fin i) M ⊕ Unit ↦
    ∃ c : TopCat.configurationSpace (Fin i) M, x = .inl c ∧ y = .inr () ∧ ∃ k, c.1 k ∈ A

/-- The quotient topology of `(Conf_i(M) ⊔ *) / (B ∪ *)`.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5).
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
instance (i : ℕ) (M : Type u) [TopologicalSpace M] (A : Set M) :
    TopologicalSpace (RelativeConfigurationSpace i M A) := by
  unfold RelativeConfigurationSpace; infer_instance

namespace RelativeConfigurationSpace

variable {i : ℕ} {M : Type u} [TopologicalSpace M] {A : Set M}

/-- The image of a configuration in `Conf_i(M, A)`.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5).
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
def mk (c : TopCat.configurationSpace (Fin i) M) : RelativeConfigurationSpace i M A :=
  Quot.mk _ (.inl c)

/-- The base point of `Conf_i(M, A)`, the image of the collapsed configurations.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5).
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
def base : RelativeConfigurationSpace i M A :=
  Quot.mk _ (.inr ())

end RelativeConfigurationSpace

/-- The *configuration space `Conf_i(M, ∂M)` relative to the boundary* of a manifold `M`
(possibly with boundary) modelled on `I`: `Conf_i(M, A)` for `A = ∂M = I.boundary M`.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5).
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
abbrev BoundaryRelativeConfigurationSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M] (i : ℕ) :
    Type u :=
  RelativeConfigurationSpace i M (I.boundary M)

namespace CategoryTheory.MonoidalCategory.Arrow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasPushouts C] [HasInitial C]

/-- The *iterated pushout-product* `∧ⁿ(f) : □ⁿ(f) → Y^⊗n` of `f : X → Y`:
`∧⁰(f) = (∅ → 𝟙)` (the unit for `∧` where `⊗` preserves the initial object in each variable;
the Notation writes no formula for `∧⁰`), and `∧ⁿ⁺¹(f) = f ∧ ∧ⁿ(f)`.
See more: Lurie, Higher Algebra, Notation 4.5.4.1.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
noncomputable def pushoutProductPow (f : Arrow C) : ℕ → Arrow C
  | 0 => Arrow.mk (initial.to (𝟙_ C))
  | n + 1 => f □ pushoutProductPow f n

section Swap

variable [BraidedCategory C] [∀ X : C, PreservesColimitsOfShape WalkingSpan (tensorLeft X)]

/-- The *adjacent transposition* `s_k` of `Σ_n` acting on `∧ⁿ(f)`, `k + 1 < n`, an isomorphism of
arrows (so compatible with `□ⁿ(f) → Y^⊗n`) exchanging the factors `k` and `k + 1` (0-indexed) of
`f ∧ (f ∧ ⋯)`: on the first two factors it is the associator, the symmetry `f ∧ f ≅ f ∧ f` and
the associator back; on later ones it is `f ∧ s_{k-1}`. The source works in a symmetric monoidal
category (p. 606); this is stated for a braided category, where the `s_k` give the action of
`Σ_n` only if the braiding is symmetric. In place of all colimits only pushouts and an initial
object are asked, and each `tensorLeft X` is asked to preserve pushouts, which the associator of
`□` needs.
See more: Lurie, Higher Algebra, Notation 4.5.4.1.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
noncomputable def pushoutProductPowSwap (f : Arrow C) :
    (n k : ℕ) → k + 1 < n → (pushoutProductPow f n ≅ pushoutProductPow f n)
  | 0, _, h => absurd h (by omega)
  | 1, 0, h => absurd h (by omega)
  | n + 2, 0, _ =>
    haveI (X : C) : PreservesColimitsOfShape WalkingSpan (tensorRight X) :=
      preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
    (PushoutProduct.associator f f (pushoutProductPow f n)).symm ≪≫
      (pushoutProduct.mapIso (PushoutProduct.braiding f f)).app (pushoutProductPow f n) ≪≫
      PushoutProduct.associator f f (pushoutProductPow f n)
  | n + 1, k + 1, h => (pushoutProduct.obj f).mapIso (pushoutProductPowSwap f n k (by omega))

/-- The shape of the coinvariants of the `n - 1` adjacent transpositions generating `Σ_n`: one
object, coequalised along `n - 1` pairs of maps. The subtraction is that of `ℕ`: the count is
`0` at `n = 0` and at `n = 1`, where `Σ_n` is trivial.
See more: Lurie, Higher Algebra, Notation 4.5.4.1.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
abbrev pushoutProductPowSwapShape (n : ℕ) : MultispanShape where
  L := Fin (n - 1)
  R := Unit
  fst _ := ()
  snd _ := ()

/-- The pairs `(id, s_k)`, `k + 1 < n`, on the component `F` (`Arrow.leftFunc` for `□ⁿ(f)`,
`Arrow.rightFunc` for `Y^⊗n`) of `∧ⁿ(f)`; its multicoequalizer is the `Σ_n`-coinvariants where
the braiding is symmetric (the declaration is stated for a braided category, as
`pushoutProductPowSwap`).
See more: Lurie, Higher Algebra, Notation 4.5.4.1.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
noncomputable def pushoutProductPowSwapIndex (f : Arrow C) (n : ℕ) (F : Arrow C ⥤ C) :
    MultispanIndex (pushoutProductPowSwapShape n) C where
  left _ := F.obj (pushoutProductPow f n)
  right _ := F.obj (pushoutProductPow f n)
  fst _ := 𝟙 _
  snd k := F.map (pushoutProductPowSwap f n k.1 (by omega)).hom

end Swap

section Sym

variable [SymmetricCategory C] [HasFiniteColimits C]
  [∀ X : C, PreservesColimitsOfShape WalkingSpan (tensorLeft X)]

/-- The *symmetric power* `Symⁿ(Y)` of the target `Y` of `f`: the `Σ_n`-coinvariants of `Y^⊗n`,
the multicoequalizer of the adjacent transpositions. Stated for a symmetric monoidal category
with finite colimits (the diagram is finite) in which each `tensorLeft X` preserves pushouts.
See more: Lurie, Higher Algebra, Notation 4.5.4.1.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
noncomputable def symPow (f : Arrow C) (n : ℕ) : C :=
  multicoequalizer (pushoutProductPowSwapIndex f n Arrow.rightFunc)

/-- The *relative symmetric power* `Symⁿ(Y; X)` of `f : X → Y`: the `Σ_n`-coinvariants of `□ⁿ(f)`,
the multicoequalizer of the adjacent transpositions. Stated for a symmetric monoidal category
with finite colimits (the diagram is finite) in which each `tensorLeft X` preserves pushouts.
See more: Lurie, Higher Algebra, Notation 4.5.4.1.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
noncomputable def relSymPow (f : Arrow C) (n : ℕ) : C :=
  multicoequalizer (pushoutProductPowSwapIndex f n Arrow.leftFunc)

/-- The map `σⁿ(f) : Symⁿ(Y; X) → Symⁿ(Y)` induced by the `Σ_n`-equivariant `∧ⁿ(f)` on
coinvariants. Stated for a symmetric monoidal category with finite colimits (the diagram is
finite) in which each `tensorLeft X` preserves pushouts.
See more: Lurie, Higher Algebra, Notation 4.5.4.1.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
noncomputable def symPowMap (f : Arrow C) (n : ℕ) : relSymPow f n ⟶ symPow f n :=
  Multicoequalizer.desc _ _ (fun _ ↦ (pushoutProductPow f n).hom ≫
      Multicoequalizer.π (pushoutProductPowSwapIndex f n Arrow.rightFunc) ())
    (fun k ↦ by
      have h := Multicoequalizer.condition (pushoutProductPowSwapIndex f n Arrow.rightFunc) k
      simp only [pushoutProductPowSwapIndex, Category.id_comp] at h ⊢
      exact (congrArg ((pushoutProductPow f n).hom ≫ ·) h).trans (Arrow.w_assoc _ _).symm)

end Sym

end CategoryTheory.MonoidalCategory.Arrow

namespace CategoryTheory.FinPointed

/-- The morphisms of `E₀^⊗ ⊆ Fin_*`: a pointed map `α : ⟨m⟩ → ⟨n⟩` each of whose fibres
`α⁻¹{j}` over a non-base point `j ∈ ⟨n⟩°` has at most one element (the fibre over the base point
is unrestricted).
See more: Lurie, Higher Algebra, §2.3.1, unnumbered (construction preceding Proposition 2.3.1.6).
Catalogue: qt-con-multiplication-map-on-e-0. -/
def e0 : MorphismProperty FinPointed := fun _ _ f ↦
  ∀ a b, f.hom.toFun a = f.hom.toFun b → f.hom.toFun a ≠ none → a = b

/-- `E₀^⊗` is closed under identities and composition in `Fin_*`.
See more: Lurie, Higher Algebra, §2.3.1, unnumbered (construction preceding Proposition 2.3.1.6).
Catalogue: qt-con-multiplication-map-on-e-0. -/
instance isMultiplicative_e0 : e0.IsMultiplicative where
  id_mem _ _ _ h _ := h
  comp_mem f g hf hg a b h hn := by
    have hg' := hg _ _ h hn
    refine hf a b hg' fun h' ↦ hn ?_
    change g.hom.toFun (f.hom.toFun a) = none
    rw [h']; exact g.hom.map_point

/-- The category `E₀^⊗`: the wide subcategory of `Fin_*` of the morphisms in `e0`.
See more: Lurie, Higher Algebra, §2.3.1, unnumbered (construction preceding Proposition 2.3.1.6).
Catalogue: qt-con-multiplication-map-on-e-0. -/
abbrev E0Tensor : Type := WideSubcategory e0

/-- The *multiplication map* `f : E₀^⊗ × E₀^⊗ → E₀^⊗`, the restriction of the smash product
`FinPointed.smash`: `(⟨m⟩, ⟨n⟩) ↦ ⟨mn⟩` and `(α, β) ↦ α ∧ β`, which stays in `E₀^⊗` since
`(α ∧ β)⁻¹(a, b) ≅ α⁻¹{a} × β⁻¹{b}`.
See more: Lurie, Higher Algebra, §2.3.1, unnumbered (construction preceding Proposition 2.3.1.6).
Catalogue: qt-con-multiplication-map-on-e-0. -/
def E0Tensor.smash : E0Tensor × E0Tensor ⥤ E0Tensor where
  obj p := ⟨FinPointed.smash.obj (p.1.obj, p.2.obj)⟩
  map {p q} f := ⟨FinPointed.smash.map ((f.1.hom, f.2.hom) :
      (p.1.obj, p.2.obj) ⟶ (q.1.obj, q.2.obj)), fun o₁ o₂ h hn ↦ by
    rcases o₁ with _ | k₁
    · exact absurd rfl hn
    rcases o₂ with _ | k₂
    · exact absurd h hn
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨a₁, b₁, ha₁, hb₁, rfl⟩ := Option.map₂_eq_some_iff.1 hj
    obtain ⟨a₂, b₂, ha₂, hb₂, he⟩ := Option.map₂_eq_some_iff.1 (h.symm.trans hj)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
    have e₁ := f.1.property _ _ (ha₁.trans ha₂.symm) (by rw [ha₁]; exact Option.some_ne_none _)
    have e₂ := f.2.property _ _ (hb₁.trans hb₂.symm) (by rw [hb₁]; exact Option.some_ne_none _)
    exact congrArg some (finProdFinEquiv.symm.injective
      (Prod.ext (Option.some_injective _ e₁) (Option.some_injective _ e₂)))⟩
  map_id p := WideSubcategory.hom_ext _ (FinPointed.smash.map_id (p.1.obj, p.2.obj))
  map_comp f g := WideSubcategory.hom_ext _
    (FinPointed.smash.map_comp (X := (_, _)) (Y := (_, _)) (Z := (_, _))
      (f.1.hom, f.2.hom) (g.1.hom, g.2.hom))

end CategoryTheory.FinPointed

namespace Operad

/-- The Option-level formula of the smash product `α ∧ β : ⟨mn⟩ → ⟨m'n'⟩` of `α : ⟨m⟩ → ⟨m'⟩`,
`β : ⟨n⟩ → ⟨n'⟩` given by their restrictions `Fin m → Option (Fin m')`, `Fin n → Option (Fin n')`,
through `⟨m⟩° × ⟨n⟩° ≅ ⟨mn⟩°`, `(a, b) ↦ an + b` (0-indexed): `(α ∧ β)(a, b) = (α a, β b)`, the base
point if `α a` or `β b` is. The smash itself is `FinPointed.smash`, whose value on
`ofPartial α, ofPartial β` is `ofPartial (finSmash α β)`.
See more: Lurie, Higher Algebra, §2.3.1, unnumbered (construction preceding Proposition 2.3.1.6).
Catalogue: qt-con-multiplication-map-on-e-0. -/
def finSmash {m m' n n' : ℕ} (α : Fin m → Option (Fin m')) (β : Fin n → Option (Fin n')) :
    Fin (m * n) → Option (Fin (m' * n')) := fun k ↦
  Option.map₂ (fun a b ↦ finProdFinEquiv (a, b)) (α (finProdFinEquiv.symm k).1)
    (β (finProdFinEquiv.symm k).2)

/-- The Option-level formula of the `E₀^⊗` condition `FinPointed.e0` on `ofPartial α`: no two
points of `⟨m⟩°` share a non-base image under `α : Fin m → Option (Fin n)`.
See more: Lurie, Higher Algebra, §2.3.1, unnumbered (construction preceding Proposition 2.3.1.6).
Catalogue: qt-con-multiplication-map-on-e-0. -/
def IsE0Hom {m n : ℕ} (α : Fin m → Option (Fin n)) : Prop :=
  ∀ a b (j : Fin n), α a = some j → α b = some j → a = b

end Operad
