import Canon.HigherCat.Duals
import Canon.HigherCat.MultiplicativeZigzag

/-!
# Γ-objects in higher Segal spaces

A symmetric monoidal n-fold Segal space is a functor `A` from Segal's category `Γ` of the finite
pointed sets `⟨m⟩ = {0, …, m}` to n-fold Segal spaces. Its value at `⟨1⟩` is the underlying n-fold
Segal space, and the pointed maps give the entries `A⟨m⟩ ⟶ A⟨1⟩` of a tuple and the multiplication
`A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩`. Composed with Segal's functor from the opposite simplex category to
`Γ` it becomes an (n+1)-fold Segal space, its delooping.

## Main definitions

* `Published3.GammaObject.ofSimplex`, `Published3.GammaObject.ofSimplices k`: Segal's functor to `Γ`
  and its version with `k` simplices.
* `Published3.GammaObject.entry`, `Published3.GammaObject.segalMap`,
  `Published3.GammaObject.mul`: the entries of a tuple, the Segal map and the multiplication.
* `Published3.GammaObject.mapObject`, `Published3.GammaObject.deloopingMap`: the value of a map of
  Γ-objects at an object and the map of deloopings that it induces.
* `Published3.GammaObject.HasConstantObjects`: the values are n-fold Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace

namespace Published3.GammaObject

/-- Segal's functor from the opposite of the simplex category to `Γ`: it sends `⦋m⦌` to `⟨m⟩`, and
a monotone map `α` from `⦋n⦌` to `⦋m⦌` to the pointed map from `⟨m⟩` to `⟨n⟩` with the value `j` at
the `i` with `α (j - 1) < i ≤ α j`, and the base point as its value at the remaining `i`.

See more: lurie-ha p.463
See more: calaque-scheimbauer-infinity-n-cobordisms p.28
Convention: the order on the fibres of a pointed map, part of the first source's target category, is left out; in the second source's formula `f i = j` is read as `j ≤ f i`, which inner faces need. -/
def ofSimplex : SimplexCategoryᵒᵖ ⥤ SegalGamma :=
  SegalGamma.ofSimplex

/-- The functor from `k` factors of the opposite simplex category to `Γ` that sends
`(⦋a_1⦌, …, ⦋a_k⦌)` to the smash product `⟨a_1⟩ ∧ ⋯ ∧ ⟨a_k⟩`, which is `⟨1⟩` for `k = 0`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.29
Convention: the smash product is bracketed to the right and ends with a factor `⟨1⟩`. -/
def ofSimplices : (k : ℕ) → (Fin k → SimplexCategory)ᵒᵖ ⥤ SegalGamma
  | 0 => (Functor.const _).obj (1 : ℕ)
  | k + 1 => (unconsFunctor k).op ⋙ (prodOpEquiv SimplexCategory).functor ⋙
      ofSimplex.prod (ofSimplices k) ⋙ SegalGamma.smash

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The entry number `i` of the `m`-tuples of a Γ-object: the map `A⟨m⟩ ⟶ A⟨1⟩` induced by the
Segal morphism that sends `i` to `1` and every other element to the base point.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: entries are numbered from 0, so that `i` stands for the element `i + 1` of `⟨m⟩`. -/
def entry (m : ℕ) (i : Fin m) : A.obj (m : ℕ) ⟶ A.obj (1 : ℕ) :=
  A.map (SegalGamma.segalMorphism m i)

/-- The Segal map of a Γ-object, from `A⟨m⟩` to the `m`-fold product of `A⟨1⟩`, given by the
entries.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
noncomputable def segalMap (m : ℕ) : A.obj (m : ℕ) ⟶ ∏ᶜ fun _ : Fin m => A.obj (1 : ℕ) :=
  Pi.lift (entry A m)

/-- The multiplication of a Γ-object: the span `A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩` of the Segal map and the
map induced by the pointed map that sends both `1` and `2` to `1`. If `A` is symmetric monoidal, the
first of them is a levelwise weak equivalence, so that the span multiplies objects up to
equivalence.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22 -/
noncomputable def mul : WalkingSpan ⥤ NUpleSimplicialSpace.{u} n :=
  span (segalMap A 2) (A.map (SegalGamma.foldMorphism 2))

variable {A} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The value of a map of Γ-objects, a symmetric monoidal functor, at an object of `A⟨1⟩`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: for strict maps of Γ-objects; the source says what the functors are, and their values are those of the maps of n-fold Segal spaces `A⟨1⟩ ⟶ B⟨1⟩`. -/
def mapObject (F : A ⟶ B) (x : (A.obj (1 : ℕ)).Obj) : (B.obj (1 : ℕ)).Obj :=
  objMap (F.app (1 : ℕ)) x

/-- The map of deloopings, of (n+1)-uple simplicial spaces, induced by a map of Γ-objects: at the
level `(l, k_1, …, k_n)` it is the component of the map at `⟨l⟩`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.29
Convention: the source composes a Γ-object with Segal's functor; this is the same composition, applied to a map of Γ-objects. -/
def deloopingMap (F : A ⟶ B) : deloopingSpace A ⟶ deloopingSpace B :=
  (deloopingSpaceFunctor n).map F

variable (A)

/-- The values of a Γ-object `A` are n-fold Segal spaces: n-uple Segal spaces that are essentially
constant behind an index `0`. So for every `m`, every place `j` and all indices `k_1, …, k_{j-1}`
before it, the diagram `A⟨m⟩_{k_1, …, k_{j-1}, 0, •, …, •}` is essentially constant.

See more: calaque-scheimbauer-infinity-n-cobordisms p.12
Convention: the source states the condition for one n-uple Segal space; here every value of the Γ-object has to satisfy it. -/
def HasConstantObjects : Prop :=
  ∀ m : ℕ, IsNFoldSegal (A.obj m)

end Published3.GammaObject
