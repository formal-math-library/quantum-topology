import Canon.Diagram.PlusMinusAdequate
import Canon.Khovanov.SkewCube
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Canon.Lemmas.Links3.Khovanov.OddFaces
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The odd Khovanov cube in one quantum degree

Odd Khovanov homology puts the exterior algebra on the circles of a resolution at every vertex of
the cube of resolutions of a diagram, and a merge or a split map, with a sign, on every edge.  The
maps keep the quantum degree, so the cube is the sum of its parts of the several quantum degrees,
and so are its complex and its homology.

## Main definitions

* `Published3.OddKhovanov.oddCube R o a ε h j`: the part of quantum degree `j` of the cube.
-/

noncomputable section

namespace Published3.OddKhovanov

open Diagram _root_.OddKhovanov CategoryTheory

universe u

/-- The part of quantum degree `j` of the summand `Λ* V(D_L)` of the chain group, for the resolution
`D_L` with the 1-resolution exactly at the crossings in `L`. -/
def cubePiece (R : Type u) [CommRing R] {D : PD} (o : D.Orientation) (j : ℤ)
    (L : Finset D.Crossing) : Submodule R (ChainGroup R D) :=
  LinearMap.range (LinearMap.single R (CircleExterior R D) (D.stateOfSet L)) ⊓
    chainPiece R D o (L.card - (Finset.univ.filter fun c => D.sign o c = -1).card) j

/-- The edge of the cube of resolutions that adds the crossing `c` to the set `L`. -/
def edgeOfSet {D : PD} {L : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ L) : Edge D :=
  ⟨(D.stateOfSet L, c), decide_eq_false hc⟩

/-- The edge that adds `c` to `L` ends at the resolution of `L` with `c` added. -/
theorem target_edgeOfSet {D : PD} {L : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ L) :
    (edgeOfSet hc).target = D.stateOfSet (insert c L) := by
  funext b
  by_cases h : b = c <;> simp [edgeOfSet, PD.stateOfSet, h]

/-- The edge maps keep the quantum degree. -/
theorem edgeHom_mem_cubePiece (R : Type u) [CommRing R] {D : PD} (o : D.Orientation)
    (a : Arrows D) (j : ℤ) (r : R) {L : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ L) :
    ∀ x ∈ cubePiece R o j L,
      (r • edgeHom R a (edgeOfSet hc)) x ∈ cubePiece R o j (insert c L) := by
  rintro x ⟨-, hx⟩
  have h0 : ∀ t, (edgeOfSet hc).target = t → edgeHom R a (edgeOfSet hc) x ∈
      LinearMap.range (LinearMap.single R (CircleExterior R D) t) := by
    rintro _ rfl
    exact ⟨_, rfl⟩
  refine Submodule.smul_mem _ r ⟨h0 _ (target_edgeOfSet hc), ?_⟩
  have h := KhovanovOdd.edgeHom_mem_chainPiece o a (edgeOfSet hc) hx
  rwa [Finset.card_insert_of_notMem hc, Nat.cast_add_one, add_sub_right_comm]

/-- The object of the cube at the set `L` of crossings. -/
def cubeObj (R : Type u) [CommRing R] {D : PD} (o : D.Orientation) (j : ℤ)
    (L : Finset D.Crossing) : ModuleCat.{u} R :=
  ModuleCat.of R (cubePiece R o j L)

/-- The map `ε(e) F_e` of the edge `e` of the cube that adds a crossing to the set `L`. -/
def cubeMap (R : Type u) [CommRing R] {D : PD} (o : D.Orientation) (a : Arrows D)
    (ε : Edge D → ℤˣ) (j : ℤ) (L : Finset D.Crossing) (c : D.Crossing) (hc : c ∉ L) :
    cubeObj R o j L ⟶ cubeObj R o j (insert c L) :=
  ModuleCat.ofHom ((((ε (edgeOfSet hc) : ℤ) : R) • edgeHom R a (edgeOfSet hc)).restrict
    (edgeHom_mem_cubePiece R o a j _ hc))

/-- The elements of the object at a set of crossings, as chains. -/
def cubeChain (R : Type u) [CommRing R] {D : PD} (o : D.Orientation) (j : ℤ)
    (L : Finset D.Crossing) : cubeObj R o j L →ₗ[R] ChainGroup R D :=
  (cubePiece R o j L).subtype

/-- An element of an object is determined by its chain. -/
theorem cubeChain_injective (R : Type u) [CommRing R] {D : PD} (o : D.Orientation) (j : ℤ)
    (L : Finset D.Crossing) : Function.Injective (cubeChain R o j L) :=
  Subtype.val_injective

/-- The identification of the objects at equal sets keeps the chains. -/
theorem cubeChain_eqToHom (R : Type u) [CommRing R] {D : PD} (o : D.Orientation) (j : ℤ)
    {L L' : Finset D.Crossing} (h : L = L') (x : cubeObj R o j L) :
    cubeChain R o j L' ((eqToHom (congrArg (cubeObj R o j) h)).hom x) = cubeChain R o j L x := by
  subst h
  rfl

/-- The map of an edge, on chains. -/
theorem cubeChain_cubeMap (R : Type u) [CommRing R] {D : PD} (o : D.Orientation)
    (a : Arrows D) (ε : Edge D → ℤˣ) (j : ℤ) {L : Finset D.Crossing} {c : D.Crossing} (hc : c ∉ L)
    (x : cubeObj R o j L) :
    cubeChain R o j _ ((cubeMap R o a ε j L c hc).hom x) =
      ((ε (edgeOfSet hc) : ℤ) : R) • edgeHom R a (edgeOfSet hc) (cubeChain R o j L x) :=
  rfl

/-- The signed edge maps around a square face of the cube anticommute. -/
theorem cubeMap_anticomm (R : Type u) [CommRing R] {D : PD} (o : D.Orientation) (a : Arrows D)
    (ε : Edge D → ℤˣ) (h : IsAnticommuting a ε) (j : ℤ) (L : Finset D.Crossing) (c b : D.Crossing)
    (hc : c ∉ L) (hb : b ∉ L) (hcb : b ∉ insert c L) (hbc : c ∉ insert b L) :
    cubeMap R o a ε j L c hc ≫ cubeMap R o a ε j (insert c L) b hcb +
      cubeMap R o a ε j L b hb ≫ cubeMap R o a ε j (insert b L) c hbc ≫
        eqToHom (congrArg (cubeObj R o j) (Finset.insert_comm c b L)) = 0 := by
  have e : ∀ {c b : D.Crossing} (hc : c ∉ L) (hcb : b ∉ insert c L),
      ∃ p, edgeOfSet hcb = ⟨((edgeOfSet hc).target, b), p⟩ := fun {c b} hc hcb =>
    ⟨by rw [target_edgeOfSet hc]; exact decide_eq_false hcb,
      Subtype.ext (Prod.ext (target_edgeOfSet hc).symm rfl)⟩
  obtain ⟨p, hp⟩ := e hc hcb
  obtain ⟨q, hq⟩ := e hb hbc
  refine ModuleCat.hom_ext (LinearMap.ext fun x => cubeChain_injective R o j _ ?_)
  rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    map_add, cubeChain_eqToHom R o j (Finset.insert_comm c b L), ModuleCat.hom_zero,
    LinearMap.zero_apply, map_zero]
  simp only [cubeChain_cubeMap, map_smul, smul_smul, hp, hq]
  refine (congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)).trans
    (edgeHom_add_edgeHom h (D.stateOfSet L) (decide_eq_false hc) (decide_eq_false hb) p q
      (cubeChain R o j L x)) <;>
  · rw [Units.val_mul, Int.cast_mul, mul_comm]
    rfl

/-- The part of quantum degree `j` of the cube of odd Khovanov homology, for an oriented diagram `D`
with an arrow at every crossing and signs `ε` on the edges of the cube of resolutions that make
every square face anticommute, as an edge assignment of type X or Y does.

At the set `L` of crossings stand the elements of quantum degree `j` of the exterior algebra
`Λ* V(D_L)` on the circles of the resolution `D_L`, in which the crossings in `L` have the
1-resolution and the others the 0-resolution; a product of `k` circles has quantum degree
`#circles - 2 k + |L| + n₊ - 2 n₋`. On the edge `e` that adds a crossing to `L` stands `ε(e) F_e`,
where `F_e` is the merge or split map of `e`. The sum of these cubes over all `j` is the chain group
with its differential `∂_ε`.

See more: ors-odd-khovanov-homology p.6
Convention: the elements of `Λ* V(D_L)` are written as chains in the summand of `D_L` of the chain group `C(D)`; the coefficients are any commutative ring, the source's being ℤ, and signs that make the faces anticommute over ℤ do so over every ring. -/
def oddCube (R : Type u) [CommRing R] {D : PD} (o : D.Orientation) (a : Arrows D)
    (ε : Edge D → ℤˣ) (h : IsAnticommuting a ε) (j : ℤ) :
    KhovanovB.SkewCube D.Crossing (ModuleCat.{u} R) where
  obj := cubeObj R o j
  map := cubeMap R o a ε j
  anticomm := cubeMap_anticomm R o a ε h j

end Published3.OddKhovanov
