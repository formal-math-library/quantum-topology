import Canon.NumberTheory.GlobalField.Adele
import Canon.NumberTheory.GlobalField.Place
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.LaurentSeries
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.ZMod

noncomputable section

universe u w v₁ u₁ u₂

open CategoryTheory

namespace ArithmeticTopology

/-- The arithmetic topology dictionary: `K` is an arithmetic `j`-manifold. `j = 3`: a global field
(`GlobalField K`: a number field, or a finite extension of `𝔽_p(t)`); `j = 2`: a non-archimedean
local field, or a geometric global field (a finite extension of `k(t)`, `k` algebraically closed);
`j = 1`: a geometric local field (`K ≅ k((t))`, `k` algebraically closed); no other `j` occurs.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose, p. 17.
Catalogue: rt-def-arithmetic-topology. -/
def IsArithmeticManifold (j : ℕ) (K : Type u) [Field K] : Prop :=
  match j with
  | 3 => GlobalField K
  | 2 => (∃ (_ : ValuativeRel K) (_ : TopologicalSpace K), IsNonarchimedeanLocalField K) ∨
      ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : Algebra (RatFunc k) K),
        FunctionField k K
  | 1 => ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k), Nonempty (K ≃+* LaurentSeries k)
  | _ => False

/-- An arithmetic 3-manifold (footnote 7 of the source): `Spec O_K` for a number field `K`, or the
smooth complete curve over a finite field `k` with function field `F` (a finite extension of
`k(t)`); a global field is replaced by it so that its closed points can be removed.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose
(attributed to Kim [Kim18]), p. 17.
Catalogue: rt-def-3d-arithmetic-quantum-field-theory. -/
inductive ArithmeticThreeManifold : Type (w + 1)
  /-- `Spec O_K`, `K` a number field. -/
  | ringOfIntegers (K : Type w) [Field K] [NumberField K]
  /-- The complete curve over the finite field `k` with function field `F`. -/
  | curve (k F : Type w) [Field k] [Finite k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- The closed points of an arithmetic 3-manifold: the nonzero primes of `O_K`, resp. the places
of `F/k`; the completion at `v` is the local field `F_v` (the arithmetic 2-manifold `Spec F_v`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose
(attributed to Kim [Kim18]), p. 17.
Catalogue: rt-def-3d-arithmetic-quantum-field-theory. -/
def ArithmeticThreeManifold.Point : ArithmeticThreeManifold.{w} → Type w
  | @ringOfIntegers K _ _ => IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)
  | @curve k F _ _ _ _ _ _ _ => FunctionField.Place k F

/-- Closed points are compared classically (finite links are `Finset`s of them).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose, p. 17.
Catalogue: rt-def-3d-arithmetic-quantum-field-theory. -/
noncomputable instance ArithmeticThreeManifold.instDecidableEqPoint
    (X : ArithmeticThreeManifold.{w}) : DecidableEq X.Point :=
  Classical.decEq _

variable (E : Type u) [Field E] (X : ArithmeticThreeManifold.{w})

/-- A 3d arithmetic quantum field theory (Kim) on an arithmetic 3-manifold `X`: a vector space
`space v` for the 2-manifold `Spec F_v` (oriented as `∂ Spec O_v`) at each closed point `v`, the
vector `vacuum v` of `Spec O_v`, and for each finite link `S` the value of `X ∖ S`, a multilinear
functional on `∏_{v ∈ S} space v`; filling the puncture at `w` evaluates at `vacuum w`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose
(attributed to Kim [Kim18]), p. 17.
Catalogue: rt-def-3d-arithmetic-quantum-field-theory. -/
structure ThreeDimensionalQFT where
  /-- The vector space of the arithmetic 2-manifold `Spec F_v`. -/
  space : X.Point → ModuleCat.{u₂} E
  /-- The value of the arithmetic solid torus `Spec O_v`, bounding `Spec F_v`. -/
  vacuum : ∀ v, space v
  /-- The value of `X ∖ S`, paired against states on its boundary `⊔_{v ∈ S} Spec F_v`. -/
  partition : ∀ S : Finset X.Point, MultilinearMap E (fun v : S => space v) E
  /-- Gluing `Spec O_w` into the puncture at `w`: `Z(X ∖ S) = Z(X ∖ (S ∪ {w}))(-, vacuum w)`. -/
  glue : ∀ (S : Finset X.Point) (w : X.Point) (x : ∀ v : S, space v),
    partition (insert w S) (fun v => if h : (v : X.Point) ∈ S then x ⟨v, h⟩ else vacuum v) =
      partition S x

/-- The number a 3d arithmetic QFT assigns to the closed arithmetic 3-manifold `X` (`S = ∅`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose
(attributed to Kim [Kim18]), p. 17.
Catalogue: rt-def-3d-arithmetic-quantum-field-theory. -/
def ThreeDimensionalQFT.closedValue {E X} [Field E] (Z : ThreeDimensionalQFT.{u, w, u₂} E X) : E :=
  Z.partition ∅ fun v => (Finset.notMem_empty _ v.2).elim

/-- Extending a family of objects over `S` to `insert w S` by the vacuum at the new places.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose, p. 17.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
def extendByVacuum {P} [DecidableEq P] (C : P → Cat.{v₁, u₁}) (vacuum : ∀ v, C v)
    (S : Finset P) (w : P) : (∀ v : S, C v) ⥤ (∀ v : ↥(insert w S), C v) :=
  Functor.pi' fun v => if h : (v : P) ∈ S then Pi.eval (fun v : S => (C v : Type u₁)) ⟨v, h⟩
    else (Functor.const _).obj (vacuum v)

/-- `extendByVacuum` keeps the old entries and places the vacuum at the new place.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose, p. 17.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
theorem extendByVacuum_obj {P} [DecidableEq P] (C : P → Cat.{v₁, u₁}) (vacuum : ∀ v, C v)
    (S : Finset P) (w : P) (x : ∀ v : S, C v) (v : ↥(insert w S)) :
    (extendByVacuum C vacuum S w).obj x v =
      if h : (v : P) ∈ S then x ⟨v, h⟩ else vacuum v :=
  apply_dite (fun F : (∀ v : S, C v) ⥤ C v => F.obj x) _ _ _

/-- Filling the punctures at `w` and `w'` in either order places the same objects on the same
link `insert w' (insert w S) = insert w (insert w' S)`: the transport of the gluing coherence.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose, p. 17.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
theorem extendByVacuum_comm_obj {P} [DecidableEq P] {D : Type*} [Category D]
    (C : P → Cat.{v₁, u₁}) (vacuum : ∀ v, C v) (V : ∀ T : Finset P, (∀ v : T, C v) ⥤ D)
    (S : Finset P) (w w' : P) (x : ∀ v : S, C v) :
    (V (insert w' (insert w S))).obj
        ((extendByVacuum C vacuum (insert w S) w').obj ((extendByVacuum C vacuum S w).obj x)) =
      (V (insert w (insert w' S))).obj
        ((extendByVacuum C vacuum (insert w' S) w).obj ((extendByVacuum C vacuum S w').obj x)) := by
  let g : ∀ T : Finset P, ∀ v : T, C v := fun _ v =>
    if h : (v : P) ∈ S then x ⟨v, h⟩ else vacuum v
  have key : ∀ (a b : P),
      (extendByVacuum C vacuum (insert a S) b).obj ((extendByVacuum C vacuum S a).obj x) =
        g (insert b (insert a S)) := fun a b => by
    funext v
    rw [extendByVacuum_obj]
    by_cases hv : (v : P) ∈ insert a S
    · rw [dif_pos hv, extendByVacuum_obj]
    · have hS : (v : P) ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
      simp only [dif_neg hv, g, dif_neg hS]
  rw [key, key]
  have : ∀ T₁ T₂ : Finset P, T₁ = T₂ → (V T₁).obj (g T₁) = (V T₂).obj (g T₂) := by
    rintro _ _ rfl; rfl
  exact this _ _ (Finset.insert_comm w' w S)

/-- A 4-dimensional arithmetic QFT on an arithmetic 3-manifold `X`: an `E`-linear category `cat v`
for the 2-manifold `Spec F_v` (oriented as `∂ Spec O_v`) at each closed point `v`, the vacuum object
of `Spec O_v`, and for each finite link `S` the value of `X ∖ S` as a functor from the boundary
categories to vector spaces, linear in the object at each place (a vector space when `S = ∅`);
filling the puncture at a place `w ∉ S` is evaluation at `vacuum w`, up to natural isomorphism, and
filling two distinct punctures gives the same isomorphism in either order.
The source describes such a theory informally. Of what it mentions, the values on other
2-manifolds, the 2-categories of the 1-manifolds, and the defects are left out.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose, p. 17.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
structure FourDimensionalQFT where
  /-- The category of the arithmetic 2-manifold `Spec F_v`. -/
  cat : X.Point → Cat.{u, u₁}
  /-- The morphisms between two objects of `cat v` form an abelian group. -/
  [preadditive : ∀ v, Preadditive (cat v)]
  /-- The category `cat v` is linear over `E`. -/
  [linear : ∀ v, Linear E (cat v)]
  /-- The vacuum object: the value of `Spec O_v`, bounding `Spec F_v`. -/
  vacuum : ∀ v, cat v
  /-- The value of `X ∖ S`, as a functor of the objects placed on its boundary. -/
  value : ∀ S : Finset X.Point, (∀ v : S, cat v) ⥤ ModuleCat.{u} E
  /-- The value of `X ∖ S` is linear in the morphism at each place of `S`. -/
  exists_multilinear : ∀ (S : Finset X.Point) (x y : ∀ v : S, cat v),
    ∃ L : MultilinearMap E (fun v => x v ⟶ y v) ((value S).obj x ⟶ (value S).obj y),
      ∀ f, L f = (value S).map f
  /-- Gluing `Spec O_w` into the puncture at a place `w ∉ S`. -/
  glue : ∀ (S : Finset X.Point) (w : X.Point), w ∉ S →
    (value S ≅ extendByVacuum cat vacuum S w ⋙ value (insert w S))
  /-- Coherence: filling the punctures at distinct places `w, w' ∉ S` in either order gives the
  same isomorphism (after transport along `insert w' (insert w S) = insert w (insert w' S)`). -/
  glue_comm : ∀ (S : Finset X.Point) (w w' : X.Point) (hw : w ∉ S) (hw' : w' ∉ S)
    (hne : w ≠ w') (x : ∀ v : S, cat v),
    (glue S w hw).hom.app x ≫
        (glue (insert w S) w' fun h => (Finset.mem_insert.1 h).elim hne.symm hw').hom.app
          ((extendByVacuum cat vacuum S w).obj x) ≫
          eqToHom (extendByVacuum_comm_obj cat vacuum value S w w' x) =
      (glue S w' hw').hom.app x ≫
        (glue (insert w' S) w fun h => (Finset.mem_insert.1 h).elim hne hw).hom.app
          ((extendByVacuum cat vacuum S w').obj x)

/-- The vector space a 4d arithmetic QFT assigns to the closed arithmetic 3-manifold `X`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §1.3, unnumbered, prose, p. 17.
Catalogue: rt-def-4-dimensional-arithmetic-quantum-field-theory. -/
def FourDimensionalQFT.closedValue {E X} [Field E] (Z : FourDimensionalQFT.{u, w, u₁} E X) :
    ModuleCat.{u} E :=
  (Z.value ∅).obj fun v => (Finset.notMem_empty _ v.2).elim

end ArithmeticTopology
