import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.GroupTheory.Sylow
import Mathlib.Logic.Relation
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.Idempotents

/-!
# Blocks of group algebras

Block idempotents, vertices and defect groups, the Brauer map, and block-wise class functions of a
group, over a commutative ring; and blocks and standard filtrations in an abelian category.

Three of the definitions are right only in the setting that their docstrings name:
`MonoidAlgebra.blockDefect` and `FDRep.height` over a splitting field, and
`MonoidAlgebra.IsSourceIdempotent` for a defect group.
-/

open CategoryTheory Limits
universe w

variable {G : Type*} [Group G] {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The order of `g` is prime to `p`. -/
def IsPRegular (p : ℕ) (g : G) : Prop := (orderOf g).Coprime p

/-- The `p`-subgroup `Q` contains every normal `p`-subgroup of its normaliser. -/
def Subgroup.IsPRadical (p : ℕ) (Q : Subgroup G) : Prop :=
  IsPGroup p Q ∧ ∀ P : Subgroup G, P ≤ Subgroup.normalizer (Q : Set G) → IsPGroup p P →
    (P.subgroupOf (Subgroup.normalizer (Q : Set G))).Normal → P ≤ Q

/-- A block idempotent: a central idempotent `e ≠ 0` such that `0` and `e` are the only central
idempotents `f` with `f e = f`. -/
structure IsBlockIdempotent {A : Type*} [Ring A] (e : A) : Prop where
  isIdempotentElem : IsIdempotentElem e
  isMulCentral : IsMulCentral e
  ne_zero : e ≠ 0
  eq_zero_or_eq (f : A) : IsIdempotentElem f → IsMulCentral f → f * e = f → f = 0 ∨ f = e

/-- The representation `ρ` is projective relative to the subgroup `H` of finite index, by Higman's
criterion: the identity is the relative trace of an endomorphism that commutes with `H`. -/
def Representation.IsRelativelyProjective (ρ : Representation R G M) (H : Subgroup G) : Prop :=
  ∃ φ : Module.End R M, (∀ h ∈ H, ρ h ∘ₗ φ = φ ∘ₗ ρ h) ∧
    ∑ᶠ q : G ⧸ H, ρ (Quotient.out q) ∘ₗ φ ∘ₗ ρ (Quotient.out q)⁻¹ = LinearMap.id

/-- The subgroup `Q` is a vertex of `ρ`: it is minimal among the subgroups relative to which `ρ` is
projective. -/
def Representation.IsVertex (ρ : Representation R G M) (Q : Subgroup G) : Prop :=
  ρ.IsRelativelyProjective Q ∧ ∀ H ≤ Q, ρ.IsRelativelyProjective H → H = Q

namespace MonoidAlgebra

/-- The action of `G` on the block algebra `e R[G]` by conjugation. -/
noncomputable abbrev blockConjAction {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (hc : IsMulCentral e) : MulSemiringAction G he.Corner where
  smul g x := ⟨of R G g * x.1 * of R G g⁻¹, by
    rw [Subsemigroup.mem_corner_iff_mul_left he hc, ← mul_assoc, ← mul_assoc, (hc.comm _).eq,
      mul_assoc (of R G g), (Subsemigroup.mem_corner_iff_mul_left he hc).1 x.2]⟩
  one_smul x := Subtype.ext <| show of R G 1 * x.1 * of R G 1⁻¹ = x.1 by
    rw [inv_one, map_one, one_mul, mul_one]
  mul_smul g h x := Subtype.ext <| show of R G (g * h) * x.1 * of R G (g * h)⁻¹ =
    of R G g * (of R G h * x.1 * of R G h⁻¹) * of R G g⁻¹ by
    rw [mul_inv_rev, map_mul, map_mul]; simp only [mul_assoc]
  smul_zero g := Subtype.ext <| show of R G g * 0 * of R G g⁻¹ = 0 by
    simp only [mul_zero, zero_mul]
  smul_add g x y := Subtype.ext <| show of R G g * (x.1 + y.1) * of R G g⁻¹ =
    of R G g * x.1 * of R G g⁻¹ + of R G g * y.1 * of R G g⁻¹ by rw [mul_add, add_mul]
  smul_one g := Subtype.ext <| show of R G g * e * of R G g⁻¹ = e by
    rw [← (hc.comm _).eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  smul_mul g x y := Subtype.ext <| show of R G g * (x.1 * y.1) * of R G g⁻¹ =
      (of R G g * x.1 * of R G g⁻¹) * (of R G g * y.1 * of R G g⁻¹) by
    simp only [mul_assoc]
    rw [← mul_assoc (of R G g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- The block algebra `e R[G]` is an algebra over `R`. -/
noncomputable instance cornerAlgebra {e : MonoidAlgebra R G} (he : IsIdempotentElem e) :
    Algebra R he.Corner where
  smul r x := ⟨r • x.1, (Subsemigroup.mem_corner_iff he).2
    ⟨by rw [mul_smul_comm, ((Subsemigroup.mem_corner_iff he).1 x.2).1],
      by rw [smul_mul_assoc, ((Subsemigroup.mem_corner_iff he).1 x.2).2]⟩⟩
  algebraMap :=
    { toFun r := ⟨r • e, (Subsemigroup.mem_corner_iff he).2
        ⟨by rw [mul_smul_comm, he.eq], by rw [smul_mul_assoc, he.eq]⟩⟩
      map_one' := Subtype.ext (one_smul R e)
      map_mul' r s := Subtype.ext <| show (r * s) • e = r • e * s • e by
        rw [smul_mul_smul_comm, he.eq]
      map_zero' := Subtype.ext (zero_smul R e)
      map_add' r s := Subtype.ext (add_smul r s e) }
  commutes' r x := Subtype.ext <| show r • e * x.1 = x.1 * r • e by
    rw [smul_mul_assoc, mul_smul_comm, ((Subsemigroup.mem_corner_iff he).1 x.2).1,
      ((Subsemigroup.mem_corner_iff he).1 x.2).2]
  smul_def' r x := Subtype.ext <| show r • x.1 = r • e * x.1 by
    rw [smul_mul_assoc, ((Subsemigroup.mem_corner_iff he).1 x.2).1]

/-- Conjugation by the elements of `G`, as automorphisms of the block algebra `e R[G]`. -/
noncomputable def blockConjAlgAut {e : MonoidAlgebra R G} (he : IsIdempotentElem e)
    (hc : IsMulCentral e) : G →* (he.Corner ≃ₐ[R] he.Corner) :=
  letI := blockConjAction he hc
  haveI : SMulCommClass G R he.Corner := ⟨fun g r x => Subtype.ext <|
    show of R G g * (r • x.1) * of R G g⁻¹ = r • (of R G g * x.1 * of R G g⁻¹) by
      rw [mul_smul_comm, smul_mul_assoc]⟩
  MulSemiringAction.toAlgAut G R he.Corner

/-- The group algebra as a representation of `G × G`: `(g, h)` sends `x` to `g x h⁻¹`. -/
noncomputable def bimoduleRep : Representation R (G × G) (MonoidAlgebra R G) where
  toFun gh := LinearMap.mulLeft R (of R G gh.1) ∘ₗ LinearMap.mulRight R (of R G gh.2⁻¹)
  map_one' := LinearMap.ext fun x => show of R G 1 * (x * of R G 1⁻¹) = x by
    rw [inv_one, map_one, one_mul, mul_one]
  map_mul' g h := LinearMap.ext fun x => show of R G (g.1 * h.1) * (x * of R G (g.2 * h.2)⁻¹) =
      of R G g.1 * (of R G h.1 * (x * of R G h.2⁻¹) * of R G g.2⁻¹) by
    rw [mul_inv_rev, map_mul, map_mul]; simp only [mul_assoc]

/-- The ideal `e R[G]` of a central element `e`, as a representation of `G × G`. -/
noncomputable def blockRep {e : MonoidAlgebra R G} (hc : IsMulCentral e) :
    Representation R (G × G) (LinearMap.range (LinearMap.mulLeft R e)) :=
  bimoduleRep.subrepresentation _ fun gh => by
    rintro _ ⟨y, rfl⟩
    refine ⟨of R G gh.1 * y * of R G gh.2⁻¹, ?_⟩
    simp only [bimoduleRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [← mul_assoc, ← mul_assoc, (hc.comm _).eq]; simp only [mul_assoc]

/-- The subgroup `D` is a defect group of the block `e`: the diagonal of `D × D` is a vertex of
`e R[G]` as a representation of `G × G`. -/
def IsDefectGroup {e : MonoidAlgebra R G} (he : IsBlockIdempotent e) (D : Subgroup G) : Prop :=
  (blockRep he.isMulCentral).IsVertex (D.map ((MonoidHom.id G).prod (MonoidHom.id G)))

open scoped Classical in
/-- The Brauer map of the subgroup `H`, with values in `R[J]`: it keeps the coefficients at the
elements of `J` that centralise `H` and drops the others. -/
noncomputable def brauerMap (H J : Subgroup G) (x : MonoidAlgebra R G) : MonoidAlgebra R J :=
  .ofCoeff <| Finsupp.filter (fun j : J => (j : G) ∈ Subgroup.centralizer (H : Set G))
    (Finsupp.comapDomain Subtype.val x.coeff Subtype.val_injective.injOn)

/-- The element `i` is a primitive idempotent of the elements of `e O[G]` that commute with `D`, and
its image under reduction and the Brauer map of `D` is a non-zero element of `eD k[C_G(D)]`.

For a defect group `D` of the block `e`, and a block `eD` of its centraliser that corresponds to
`e`, these are the source idempotents. The definition does not ask for this: `D` is any subgroup and
`eD` any element, and for other subgroups it holds for idempotents that are no source idempotents,
as for the trivial subgroup and `(1 + s) / 2`, with `s` a transposition, in the group algebra of the
symmetric group on three letters in characteristic `3`. Combine it with `IsDefectGroup`. -/
structure IsSourceIdempotent {O k : Type*} [CommRing O] [CommRing k] (π : O →+* k)
    (e : O[G]) (D : Subgroup G) (eD : k[Subgroup.centralizer (D : Set G)]) (i : O[G]) : Prop where
  mul_block : i * e = i
  fixed : ∀ d ∈ D, of O G d * i = i * of O G d
  isIdempotentElem : IsIdempotentElem i
  ne_zero : i ≠ 0
  primitive (j : O[G]) : j * e = j → (∀ d ∈ D, of O G d * j = j * of O G d) →
    IsIdempotentElem j → j * i = j → i * j = j → j = 0 ∨ j = i
  brauer_ne_zero : brauerMap D (Subgroup.centralizer (D : Set G)) (mapRingHom G π i) ≠ 0
  brauer_mul : brauerMap D (Subgroup.centralizer (D : Set G)) (mapRingHom G π i) * eD =
    brauerMap D (Subgroup.centralizer (D : Set G)) (mapRingHom G π i)

variable [Fintype G]

/-- The class functions that belong to the block of `e`: those `f` with
`∑ x, e(x) f(x g) = f(g)` for all `g`. -/
def blockClassFunctions (e : MonoidAlgebra R G) : Submodule R (G → R) :=
  (⨅ (g : G) (h : G), LinearMap.ker (LinearMap.proj (R := R) (φ := fun _ : G => R) (h * g * h⁻¹)
    - LinearMap.proj g)) ⊓ ⨅ g : G, LinearMap.ker
      ((∑ x, e.coeff x • LinearMap.proj (R := R) (φ := fun _ : G => R) (x * g)) - LinearMap.proj g)

/-- The class functions of the block of `e` that vanish outside the elements of order prime to
`ℓ`. -/
def blockClassFunctionsRegular (ℓ : ℕ) (e : MonoidAlgebra R G) : Submodule R (G → R) :=
  blockClassFunctions e ⊓ ⨅ (g : G) (_ : ¬ IsPRegular ℓ g), LinearMap.ker (LinearMap.proj g)

/-- The product `|G|⁻¹ ∑ g, α(g) β(g⁻¹)` of two functions on `G`. -/
noncomputable def classFunctionInner {K : Type*} [Field K] (α β : G → K) : K :=
  (Fintype.card G : K)⁻¹ * ∑ g, α g * β g⁻¹

/-- The largest difference of the exponents of `ℓ` in the order of `G` and in the dimension of an
irreducible representation on which `e` is the identity.

This is the defect of the block `e` if `K` is a splitting field of `G` of characteristic `0`. Over a
smaller field an irreducible representation may split further over an extension, and then the value
may be too small: for the cyclic group of order `3` over the rational numbers and `ℓ = 2`, the block
without the trivial representation gets `-1` instead of `0`. -/
noncomputable def blockDefect {K : Type*} [Field K] (ℓ : ℕ) (e : MonoidAlgebra K G) : ℤ :=
  sSup {n : ℤ | ∃ V : FDRep K G, Simple V ∧ Representation.asAlgebraHom V.ρ e = 1 ∧
    n = (padicValNat ℓ (Fintype.card G) : ℤ) - padicValNat ℓ (Module.finrank K V)}

end MonoidAlgebra

/-- The height of an irreducible representation `V` in the block `e`: the exponent of `ℓ` in its
dimension, less the least one in the block.

As for `MonoidAlgebra.blockDefect`, the field `K` has to be a splitting field of `G` of
characteristic `0`. Over the rational numbers the two-dimensional irreducible representation of the
cyclic group of order `4` gets height `1` for `ℓ = 2`, and its constituents over a splitting field
have height `0`. -/
noncomputable def FDRep.height {K : Type*} [Field K] [Fintype G] (ℓ : ℕ) (e : MonoidAlgebra K G)
    (V : FDRep K G) : ℤ :=
  MonoidAlgebra.blockDefect ℓ e - padicValNat ℓ (Fintype.card G) +
    padicValNat ℓ (Module.finrank K V)

/-- The alternating sum of the characters of `V 0`, `V 1`, …. -/
noncomputable def FDRep.lefschetzCharacter {K : Type*} [Field K] {n : ℕ} (V : Fin n → FDRep K G)
    (g : G) : K :=
  ∑ i : Fin n, (-1) ^ i.val * (V i).character g

/-- The subgroups of `G` that are stabilisers of points of `X`. -/
def MulAction.stabilizerSubgroups (X : Type*) [MulAction G X] : Set (Subgroup G) :=
  Set.range (MulAction.stabilizer G : X → Subgroup G)

namespace CategoryTheory.Abelian
variable {C : Type*} [Category C] [Abelian C] {X : Type*}

/-- The equivalence relation generated by the pairs `(a, b)` with a non-zero morphism from `Z a` to
`Z b` or a non-trivial extension of `Z a` by `Z b`. -/
def blockSetoid [HasExt.{w} C] (Z : X → C) : Setoid X :=
  Relation.EqvGen.setoid fun a b => (∃ f : Z a ⟶ Z b, f ≠ 0) ∨ Nontrivial (Ext.{w} (Z a) (Z b) 1)

/-- The objects with a finite filtration whose subquotients are objects `Z ν` with `ν ∈ S`. -/
inductive HasStandardFiltration (Z : X → C) (S : Set X) : ObjectProperty C
  | zero (N : C) : IsZero N → HasStandardFiltration Z S N
  | extension (T : ShortComplex C) (ν : X) : T.ShortExact → ν ∈ S → Nonempty (T.X₃ ≅ Z ν) →
      HasStandardFiltration Z S T.X₁ → HasStandardFiltration Z S T.X₂

end CategoryTheory.Abelian
