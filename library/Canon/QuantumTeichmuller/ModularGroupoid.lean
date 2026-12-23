/-
The modular groupoid of a surface, on ideal triangulations of its Farey set.
-/
import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.FareySet.Marking
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The modular groupoid

A marked three-valent fat graph embedded in a surface `S` is dual to an ideal triangulation of `S`
with indexed edges, and the isotopy classes of such embedded graphs are the terms of
`FareySet.IdealTriangulation G p cusp ι`, where `p : E → S` is the universal cover and `C` is the
Farey set of `S`, the cusps of `E` with their neighbourhood filters `cusp`, with the action of the
fundamental group `G`.  A mapping class of `S` lifts to the universal cover and acts on the cusps by
a bijection that preserves the cyclic order and normalises the action of `G`; such bijections act on
the triangulations.  Following Chekhov and Fock, the *modular groupoid* has as objects the orbits of
this action, the combinatorial types of marked graphs, and as morphisms the classes of the pairs of
a marked embedding of one graph and a marked embedding of another one, under the diagonal action of
the mapping class group; the class of the pair `(e, e')` composed with that of `(e', e'')` is the
class of `(e, e'')`.

An embedding of a graph is a map, and not only its image with the numbers of the edges.  It is
recorded here by its image and by the mapping class that carries a fixed copy of the graph to this
image, so that the mapping classes act freely on the embeddings.  The images alone do not suffice on
the torus with one puncture, whose elliptic involution maps every embedded graph to itself and every
edge to itself.

## Main definitions

* `FareySet.orderNormalizer G C`: the normaliser of the action of `G` among the bijections of
  the Farey set that preserve the cyclic order; its elements are the lifts of the mapping classes.
* `FareySet.MappingClassGroup G C`: the mapping class group, their quotient by the fundamental
  group.
* `FareySet.IdealTriangulation.map`: the action of these bijections on ideal triangulations.
* `FareySet.MarkedEmbedding a`: the marked embeddings of the graph of combinatorial type `a`.
* `FareySet.modularGroupoid G p cusp ι`: the modular groupoid.
* `FareySet.MarkedEmbedding.hom e e'`: the morphism of the modular groupoid given by a pair of
  marked embeddings.
* `FareySet.IdealTriangulation.modularClass`: the object of the modular groupoid given by an
  ideal triangulation.
* `FareySet.IdealTriangulation.IsModularHom`: a morphism of the modular groupoid is the class of
  a pair of marked embeddings with given images.
-/

open CategoryTheory

namespace FareySet

variable {S : Type*} [TopologicalSpace S] (G : Type*) (C : Type*) [Group G] [CircularOrder C]
  [MulAction G C]

/-- The normaliser of the action of `G` among the bijections of `C` that preserve the cyclic
order: the group of symmetries of the Farey set `C` of a surface with fundamental group `G`.  These
are the lifts of the mapping classes: for a punctured surface with an ideal triangulation, sending
an orientation-preserving homeomorphism to the action of its lifts on the cusps is an isomorphism
from the group of isotopy classes onto this group modulo the deck transformations
(`FareySet.IdealTriangulation.exists_mulEquiv_orderNormalizer`).

On a Farey set that carries an ideal triangulation the elements of `G` belong to the group, and they
fix every ideal triangulation: the group acts on the triangulations through its quotient by the
image of `G`, the mapping class group of the surface.

See more: standard textbooks
Convention: mapping classes are those of orientation-preserving diffeomorphisms; their group enters through the group of all their lifts to the Farey set, its extension by the fundamental group; the fundamental group fixes every triangulation, so both groups have the same orbits. -/
def orderNormalizer : Subgroup (Equiv.Perm C) where
  carrier := {φ | (∀ a b c : C, btw (φ a) (φ b) (φ c) ↔ btw a b c) ∧
    (∀ g : G, ∃ g' : G, ∀ x : C, φ (g • x) = g' • φ x) ∧
    ∀ g' : G, ∃ g : G, ∀ x : C, φ (g • x) = g' • φ x}
  mul_mem' := by
    rintro φ ψ ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun a b c => ?_, fun g => ?_, fun g' => ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, k1]
    · obtain ⟨g₁, hg₁⟩ := k2 g
      obtain ⟨g₂, hg₂⟩ := h2 g₁
      exact ⟨g₂, fun x => by simp only [Equiv.Perm.coe_mul, Function.comp_apply, hg₁, hg₂]⟩
    · obtain ⟨g₁, hg₁⟩ := h3 g'
      obtain ⟨g₂, hg₂⟩ := k3 g₁
      exact ⟨g₂, fun x => by simp only [Equiv.Perm.coe_mul, Function.comp_apply, hg₁, hg₂]⟩
  one_mem' := ⟨fun _ _ _ => Iff.rfl, fun g => ⟨g, fun _ => rfl⟩, fun g => ⟨g, fun _ => rfl⟩⟩
  inv_mem' := by
    rintro φ ⟨h1, h2, h3⟩
    refine ⟨fun a b c => ?_, fun g => ?_, fun g' => ?_⟩
    · rw [← h1]
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    · obtain ⟨g₁, hg₁⟩ := h3 g
      refine ⟨g₁, fun x => φ.injective ?_⟩
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hg₁]
    · obtain ⟨g₁, hg₁⟩ := h2 g'
      refine ⟨g₁, fun x => φ.injective ?_⟩
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hg₁]

/-- The lifts of the trivial mapping class: the symmetries of the Farey set that act on the cusps
as an element of the fundamental group. -/
def deckSymmetries : Subgroup (orderNormalizer G C) :=
  (MulAction.toPermHom G C).range.subgroupOf (orderNormalizer G C)

variable {G C} in
theorem mem_deckSymmetries {φ : orderNormalizer G C} :
    φ ∈ deckSymmetries G C ↔ ∃ g : G, ∀ x : C, (φ : Equiv.Perm C) x = g • x := by
  rw [deckSymmetries, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
  exact exists_congr fun g => ⟨fun h x => by rw [← h]; rfl, fun h => (Equiv.ext h).symm⟩

instance deckSymmetries.instNormal : (deckSymmetries G C).Normal where
  conj_mem φ hφ ψ := by
    obtain ⟨g, hg⟩ := mem_deckSymmetries.1 hφ
    obtain ⟨g', hg'⟩ := ψ.2.2.1 g
    refine mem_deckSymmetries.2 ⟨g', fun x => ?_⟩
    have h := hg' ((ψ : Equiv.Perm C).symm x)
    rw [← hg, Equiv.apply_symm_apply] at h
    exact h

/-- The mapping class group of the surface with fundamental group `G` and Farey set `C`: the
symmetries of the Farey set, which are the lifts of the mapping classes, modulo the lifts of the
trivial mapping class. -/
abbrev MappingClassGroup : Type _ :=
  orderNormalizer G C ⧸ deckSymmetries G C

variable {G C} {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

namespace orderNormalizer

/-- A symmetry of the Farey set preserves the strict cyclic order. -/
theorem sbtw_apply_iff (φ : orderNormalizer G C) {a b c : C} :
    sbtw ((φ : Equiv.Perm C) a) ((φ : Equiv.Perm C) b) ((φ : Equiv.Perm C) c) ↔ sbtw a b c := by
  rw [sbtw_iff_btw_not_btw, sbtw_iff_btw_not_btw, φ.2.1, φ.2.1]

/-- A symmetry of the Farey set preserves the crossing relation. -/
theorem crosses_map_iff (φ : orderNormalizer G C) {s t : Sym2 C} :
    Crosses (Sym2.map (φ : Equiv.Perm C) s) (Sym2.map (φ : Equiv.Perm C) t) ↔ Crosses s t := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d => simp only [Sym2.map_mk, crosses_iff, sbtw_apply_iff φ]

/-- The image of a pair under a symmetry and then under its inverse is the pair. -/
theorem map_inv_map (φ : orderNormalizer G C) (s : Sym2 C) :
    Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) (Sym2.map (φ : Equiv.Perm C) s) = s := by
  induction s using Sym2.ind with
  | _ a b => simp

/-- The image of a pair under the inverse of a symmetry and then under the symmetry is the
pair. -/
theorem map_map_inv (φ : orderNormalizer G C) (s : Sym2 C) :
    Sym2.map (φ : Equiv.Perm C) (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s) = s := by
  induction s using Sym2.ind with
  | _ a b => simp

/-- A symmetry of the Farey set carries the action of an element of the group to the action of
another one. -/
theorem exists_map_smul (φ : orderNormalizer G C) (g : G) :
    ∃ g' : G, ∀ s : Sym2 C, Sym2.map (φ : Equiv.Perm C) (Sym2.map (fun x => g • x) s) =
      Sym2.map (fun x => g' • x) (Sym2.map (φ : Equiv.Perm C) s) := by
  obtain ⟨g', hg'⟩ := φ.2.2.1 g
  refine ⟨g', fun s => ?_⟩
  induction s using Sym2.ind with
  | _ a b => simp only [Sym2.map_mk, hg']

end orderNormalizer

namespace IdealTriangulation

variable {ι : Type*}

/-- The image of an ideal triangulation `T` under a mapping class, given by a symmetry `φ` of
the Farey set: the pair `s` of cusps is a lift of the edge of index `i` of the image exactly
when its preimage under `φ` is a lift of the edge of index `i` of `T`.  This
is the action of the mapping classes on the isotopy classes of ideal triangulations with
indexed edges, that is, on the embedded marked graphs
(`FareySet.IdealTriangulation.exists_equiv_isotopyClass_map`); it is written `φ • T`.  The image of
the lift `{a, b}` of an edge of `T` is the lift `{φ a, φ b}` of the edge with the same index.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: a mapping class, that of an orientation-preserving diffeomorphism, acts through its lifts to the Farey set: `φ` ranges over `FareySet.orderNormalizer`, in which the elements of the fundamental group fix every triangulation. -/
def map (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    IdealTriangulation G p cusp ι :=
  T.ofLaws (fun s => T.label (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s))
    (label_smul := fun g s => by
      obtain ⟨g₁, hg₁⟩ := orderNormalizer.exists_map_smul φ⁻¹ g
      rw [hg₁, T.label_smul])
    (exists_smul_eq := fun s t i hs ht => by
      obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hs ht
      obtain ⟨g₁, hg₁⟩ := orderNormalizer.exists_map_smul φ g
      refine ⟨g₁, ?_⟩
      have h := congrArg (Sym2.map (φ : Equiv.Perm C)) hg
      rwa [hg₁, orderNormalizer.map_map_inv, orderNormalizer.map_map_inv] at h)
    (exists_label_eq := fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      exact ⟨Sym2.map (φ : Equiv.Perm C) s, by rw [orderNormalizer.map_inv_map, hs]⟩)
    (label_eq_none_of_isDiag := fun s hs => by
      apply T.label_eq_none_of_isDiag
      induction s using Sym2.ind with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff] at hs
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff, hs])
    (not_crosses := fun s t hs ht h =>
      T.not_crosses _ _ hs ht ((orderNormalizer.crosses_map_iff φ⁻¹).2 h))
    (finite_crosses := fun s => by
      refine ((T.finite_crosses (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s)).image
        (Sym2.map (φ : Equiv.Perm C))).subset ?_
      rintro t ⟨ht, hst⟩
      exact ⟨Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) t,
        ⟨ht, (orderNormalizer.crosses_map_iff φ⁻¹).2 hst⟩, orderNormalizer.map_map_inv φ t⟩)
    (exists_crosses := fun s hs hn => by
      have hs' : ¬ (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s).IsDiag := by
        induction s using Sym2.ind with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff] at hs
          rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
          exact fun h => hs (Equiv.injective _ h)
      obtain ⟨t, ht, hst⟩ := T.exists_crosses _ hs' hn
      refine ⟨Sym2.map (φ : Equiv.Perm C) t, ?_, ?_⟩
      · rw [orderNormalizer.map_inv_map]
        exact ht
      · rw [← orderNormalizer.crosses_map_iff φ⁻¹, orderNormalizer.map_inv_map]
        exact hst)

/-- The symmetries of the Farey set act on the ideal triangulations. -/
instance instMulAction : MulAction (orderNormalizer G C) (IdealTriangulation G p cusp ι) where
  smul := map
  one_smul T := by
    apply ext_label
    funext s
    change T.label
      (Sym2.map (((1 : orderNormalizer G C)⁻¹ : orderNormalizer G C) : Equiv.Perm C) s) = _
    rw [inv_one]
    exact congrArg T.label (congrFun Sym2.map_id s)
  mul_smul φ ψ T := by
    apply ext_label
    funext s
    change T.label (Sym2.map (((φ * ψ)⁻¹ : orderNormalizer G C) : Equiv.Perm C) s) =
      T.label (Sym2.map ((ψ⁻¹ : orderNormalizer G C) : Equiv.Perm C)
        (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s))
    rw [Sym2.map_map, mul_inv_rev]
    rfl

/-- The index of a pair of cusps in the image of a triangulation under a symmetry. -/
theorem smul_label (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) (s : Sym2 C) :
    (φ • T).label s = T.label (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s) :=
  rfl

end IdealTriangulation

variable (G p cusp) (ι : Type*)

/-- Two ideal triangulations with edges indexed by `ι` have the same combinatorial type when a
symmetry of the Farey set carries one to the other. -/
def modularSetoid : Setoid (IdealTriangulation G p cusp ι) :=
  MulAction.orbitRel (orderNormalizer G C) (IdealTriangulation G p cusp ι)

/-- The combinatorial types of ideal triangulations with edges indexed by `ι`: the orbits of the
symmetries of the Farey set on the triangulations. -/
def ModularClass : Type _ :=
  Quotient (modularSetoid G p cusp ι)

variable {G p cusp ι}

namespace IdealTriangulation

/-- The elements of the fundamental group fix every triangulation. -/
theorem smul_eq_of_mem_deckSymmetries {φ : orderNormalizer G C} (hφ : φ ∈ deckSymmetries G C)
    (T : IdealTriangulation G p cusp ι) : φ • T = T := by
  obtain ⟨g, hg⟩ := mem_deckSymmetries.1 (inv_mem hφ)
  apply ext_label
  funext s
  rw [smul_label, ← T.label_smul g s]
  exact congrArg T.label (congrFun (congrArg Sym2.map (funext hg)) s)

/-- The mapping class group acts on the ideal triangulations with indexed edges, since the
elements of the fundamental group fix every triangulation. -/
instance instMulActionMappingClassGroup :
    MulAction (MappingClassGroup G C) (IdealTriangulation G p cusp ι) where
  smul φ T := Quotient.liftOn' φ (fun φ => φ • T) fun φ ψ h => by
    have h' := smul_eq_of_mem_deckSymmetries (QuotientGroup.leftRel_apply.1 h) T
    rwa [mul_smul, inv_smul_eq_iff, eq_comm] at h'
  one_smul T := one_smul (orderNormalizer G C) T
  mul_smul φ ψ T := by
    induction φ using QuotientGroup.induction_on with
    | _ φ =>
      induction ψ using QuotientGroup.induction_on with
      | _ ψ => exact mul_smul φ ψ T

end IdealTriangulation

/-- A marked fat graph of the combinatorial type `a`, embedded in the surface: an ideal
triangulation of this type, chosen once and for all. -/
noncomputable def ModularClass.graph (a : ModularClass G p cusp ι) :
    IdealTriangulation G p cusp ι :=
  Quotient.out a

/-- A *marked embedding* in the surface, up to isotopy, of the marked three-valent fat graph of
combinatorial type `a`.  An embedding is a map, and not only its image.  It is recorded by the ideal
triangulation dual to its image, with the indices of the edges, and by the mapping class that
carries the fixed copy `a.graph` of the graph to this image.

The mapping classes act freely on the marked embeddings of a graph, and any two of these differ by a
mapping class.  The images are the ideal triangulations of type `a`.  Each is the image of one
marked embedding, except on the torus with one puncture, where it is the image of two, which differ
by the elliptic involution.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: an embedded marked graph is given by its dual ideal triangulation with indexed edges; the mapping class tells apart the embeddings with the same image; the fixed copy of the graph is an arbitrary triangulation of type `a`, and another copy gives the same marked embeddings with other mapping classes. -/
structure MarkedEmbedding (a : ModularClass G p cusp ι) where
  /-- The ideal triangulation dual to the image, with indexed edges. -/
  image : IdealTriangulation G p cusp ι
  /-- The mapping class that carries the fixed copy of the graph to the image. -/
  mappingClass : MappingClassGroup G C
  mappingClass_smul_graph : mappingClass • a.graph = image

namespace MarkedEmbedding

variable {a : ModularClass G p cusp ι}

theorem ext {e e' : MarkedEmbedding a} (h : e.mappingClass = e'.mappingClass) : e = e' := by
  obtain ⟨T, φ, rfl⟩ := e
  obtain ⟨T', φ', rfl⟩ := e'
  obtain rfl : φ = φ' := h
  rfl

/-- The mapping classes act on the marked embeddings of a graph by composition. -/
instance instMulAction : MulAction (MappingClassGroup G C) (MarkedEmbedding a) where
  smul φ e := ⟨φ • e.image, φ * e.mappingClass, by rw [mul_smul, e.mappingClass_smul_graph]⟩
  one_smul e := ext (one_mul e.mappingClass)
  mul_smul φ ψ e := ext (mul_assoc φ ψ e.mappingClass)

/-- The mapping class group acts freely on the marked embeddings of a graph. -/
theorem smul_left_injective {φ ψ : MappingClassGroup G C} {e : MarkedEmbedding a}
    (h : φ • e = ψ • e) : φ = ψ :=
  mul_right_cancel (congrArg mappingClass h)

/-- Any two marked embeddings of a graph differ by a mapping class. -/
theorem exists_smul_eq (e e' : MarkedEmbedding a) : ∃ φ : MappingClassGroup G C, φ • e = e' :=
  ⟨e'.mappingClass * e.mappingClass⁻¹, ext (inv_mul_cancel_right _ _)⟩

end MarkedEmbedding

/-- The morphisms of the modular groupoid from the combinatorial type `a` to the combinatorial
type `b`: the classes, under the diagonal action of the mapping class group, of the pairs of a
marked embedding of the graph of type `a` and a marked embedding of the graph of type `b`. -/
def ModularHom (a b : ModularClass G p cusp ι) : Type _ :=
  {P : Set (MarkedEmbedding a × MarkedEmbedding b) //
    ∃ q, P = MulAction.orbit (MappingClassGroup G C) q}

namespace ModularHom

variable {a b c : ModularClass G p cusp ι}

theorem nonempty (P : ModularHom a b) : P.1.Nonempty := by
  obtain ⟨P, q, rfl⟩ := P
  exact ⟨q, MulAction.mem_orbit_self q⟩

/-- A morphism is the class of any of its pairs. -/
theorem eq_orbit (P : ModularHom a b) {q : MarkedEmbedding a × MarkedEmbedding b} (h : q ∈ P.1) :
    P.1 = MulAction.orbit (MappingClassGroup G C) q := by
  obtain ⟨P, x, rfl⟩ := P
  exact (MulAction.orbit_eq_iff.2 h).symm

/-- Two morphisms with a common pair are equal. -/
theorem eq_of_mem {P Q : ModularHom a b} {q : MarkedEmbedding a × MarkedEmbedding b}
    (h : q ∈ P.1) (h' : q ∈ Q.1) : P = Q :=
  Subtype.ext ((P.eq_orbit h).trans (Q.eq_orbit h').symm)

/-- Every morphism contains a pair with a given first embedding. -/
theorem exists_mem (P : ModularHom a b) (e : MarkedEmbedding a) : ∃ e', (e, e') ∈ P.1 := by
  obtain ⟨P, x, rfl⟩ := P
  obtain ⟨φ, rfl⟩ := x.1.exists_smul_eq e
  exact ⟨φ • x.2, φ, rfl⟩

/-- The identity morphism: the class of the pairs `(e, e)`. -/
def id (a : ModularClass G p cusp ι) : ModularHom a a :=
  ⟨{q | q.1 = q.2}, by
    have e : MarkedEmbedding a := ⟨a.graph, 1, one_smul _ _⟩
    refine ⟨(e, e), Set.ext fun q => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨φ, hφ⟩ := e.exists_smul_eq q.1
      exact ⟨φ, Prod.ext hφ (hφ.trans h)⟩
    · rintro ⟨φ, rfl⟩
      rfl⟩

/-- Composition of morphisms: the class of `(e, e')` followed by the class of `(e', e'')` is the
class of `(e, e'')`. -/
def comp (P : ModularHom a b) (Q : ModularHom b c) : ModularHom a c :=
  ⟨{q | ∃ e, (q.1, e) ∈ P.1 ∧ (e, q.2) ∈ Q.1}, by
    obtain ⟨P, ⟨x, y⟩, rfl⟩ := P
    obtain ⟨z, hz⟩ := Q.exists_mem y
    rw [Q.eq_orbit hz]
    refine ⟨(x, z), Set.ext fun q => ⟨?_, ?_⟩⟩
    · rintro ⟨e, ⟨φ, hφ⟩, ψ, hψ⟩
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hφ
      obtain ⟨h2, h3⟩ := Prod.mk.inj hψ
      exact ⟨φ, Prod.ext h1 (by rw [← h3, MarkedEmbedding.smul_left_injective h2]; rfl)⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨φ • y, ⟨φ, rfl⟩, φ, rfl⟩⟩

/-- The inverse of a morphism: the class of `(e', e)` for the class of `(e, e')`. -/
def inv (P : ModularHom a b) : ModularHom b a :=
  ⟨{q | (q.2, q.1) ∈ P.1}, by
    obtain ⟨P, ⟨x, y⟩, rfl⟩ := P
    refine ⟨(y, x), Set.ext fun q => ⟨?_, ?_⟩⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨φ, Prod.ext (congrArg Prod.snd hφ) (congrArg Prod.fst hφ)⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨φ, rfl⟩⟩

end ModularHom

/-- The category structure of the modular groupoid on the combinatorial types. -/
instance ModularClass.instGroupoid : Groupoid (ModularClass G p cusp ι) where
  Hom := ModularHom
  id := ModularHom.id
  comp := ModularHom.comp
  inv := ModularHom.inv
  id_comp P := by
    obtain ⟨⟨e, e'⟩, h⟩ := ModularHom.nonempty P
    exact ModularHom.eq_of_mem (q := (e, e')) ⟨e, rfl, h⟩ h
  comp_id P := by
    obtain ⟨⟨e, e'⟩, h⟩ := ModularHom.nonempty P
    exact ModularHom.eq_of_mem (q := (e, e')) ⟨e', h, rfl⟩ h
  assoc P Q R := by
    obtain ⟨⟨x, y⟩, hP⟩ := ModularHom.nonempty P
    obtain ⟨z, hQ⟩ := ModularHom.exists_mem Q y
    obtain ⟨w, hR⟩ := ModularHom.exists_mem R z
    exact ModularHom.eq_of_mem (q := (x, w)) ⟨z, ⟨y, hP, hQ⟩, hR⟩ ⟨y, hP, z, hQ, hR⟩
  inv_comp P := by
    obtain ⟨⟨e, e'⟩, h⟩ := ModularHom.nonempty P
    exact ModularHom.eq_of_mem (q := (e', e')) ⟨e, h, h⟩ rfl
  comp_inv P := by
    obtain ⟨⟨e, e'⟩, h⟩ := ModularHom.nonempty P
    exact ModularHom.eq_of_mem (q := (e, e)) ⟨e', h, h⟩ rfl

variable (G p cusp ι)

/-- The *modular groupoid* of the surface `S` with universal cover `p : E → S`, Farey set `C` (the
cusps of `E`, with neighbourhood filters `cusp`) and fundamental group `G`, for triangulations with
edges indexed by `ι`.  Its objects are the combinatorial types of marked three-valent fat graphs of
the surface: the orbits of the mapping classes on the isotopy classes of ideal triangulations with
indexed edges.  A morphism from one type to another is the class `|e, e'|` of a marked embedding `e`
of the first graph and one `e'` of the second, under the diagonal action of the mapping class group:
a pair of embeddings, up to isotopy and up to the homeomorphisms of the surface
(`FareySet.exists_modularGroupoid_hom_of_homeomorph`).  The class `|e, e'|` composed with
`|e', e''|` is `|e, e''|`, so `|e, e|` is an identity and `|e', e|` is the inverse of `|e, e'|`.

Any two marked embeddings of a graph differ by exactly one mapping class, so the automorphisms of an
object form the mapping class group, with the elliptic involution of a punctured torus.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: marked fat graphs are dual indexed ideal triangulations; mapping classes act by their lifts to the Farey set; every numeration is admitted (the source fixes one per type: an equivalent full subgroupoid); a marked embedding is its image and the mapping class taking a fixed copy there. -/
abbrev modularGroupoid : Grpd :=
  ⟨ModularClass G p cusp ι, ModularClass.instGroupoid⟩

variable {G p cusp ι}

/-- The morphism `|e, e'|` of the modular groupoid, from the type of the first graph to the type of
the second: the class of the pair of the marked embeddings `e` and `e'` under the diagonal action of
the mapping class group.  The class `|e, e'|` followed by `|e', e''|` is `|e, e''|`.

See more: chekhov-fock-quantum-teichmuller p.3 -/
def MarkedEmbedding.hom {a b : modularGroupoid G p cusp ι} (e : MarkedEmbedding a)
    (e' : MarkedEmbedding b) : a ⟶ b :=
  (⟨MulAction.orbit (MappingClassGroup G C) (e, e'), (e, e'), rfl⟩ : ModularHom a b)

namespace IdealTriangulation

/-- The object of the modular groupoid given by an ideal triangulation with indexed edges: its
combinatorial type, the class of the triangulation under the mapping classes.  Two triangulations of
the surface have one type exactly when a homeomorphism that preserves orientation carries one to the
other, edge by edge (`Checks.FareySet.exists_equiv_modularClass`).

See more: chekhov-fock-quantum-teichmuller p.3
Convention: the triangulation is taken with its numeration of the edges, and every numeration is admitted, where the source fixes one for each combinatorial type. -/
def modularClass (T : IdealTriangulation G p cusp ι) : modularGroupoid G p cusp ι :=
  (Quotient.mk'' T : ModularClass G p cusp ι)

/-- The morphism `f` of the modular groupoid is a class `|T, T'|` of the ideal triangulations `T`
and `T'`: the class `|e, e'|` of a marked embedding `e` with image `T` and a marked embedding `e'`
with image `T'`, that is, of a pair of embeddings in the surface up to isotopy and homeomorphisms
(`FareySet.exists_modularGroupoid_hom_of_homeomorph`).  Two pairs of triangulations have the same
class exactly when a mapping class carries one pair to the other
(`FareySet.IdealTriangulation.IsModularHom.iff_exists_smul`).

The morphism goes from the type of `T` to the type of `T'`, and there is one such morphism
for given `T` and `T'`, except on the torus with one puncture.  There a marked embedding and its
composite with the elliptic involution have the same image, and there are two such morphisms, which
differ by this involution.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: the triangulations dual to the images stand for the marked embeddings; they determine the class except on the torus with one puncture, where there are two. -/
def IsModularHom (T T' : IdealTriangulation G p cusp ι) {a b : modularGroupoid G p cusp ι}
    (f : a ⟶ b) : Prop :=
  ∃ (e : MarkedEmbedding a) (e' : MarkedEmbedding b),
    e.image = T ∧ e'.image = T' ∧ f = e.hom e'

end IdealTriangulation

end FareySet
