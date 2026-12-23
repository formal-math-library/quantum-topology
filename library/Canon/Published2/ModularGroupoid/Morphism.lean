/-
The modular groupoid of a surface, by ideal triangulations and mapping classes.
-/
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Topology.Isotopy
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

/-!
# The modular groupoid of a surface

Let `S` be a punctured surface.  The mapping classes of `S` act on the ideal triangulations of `S`
with indexed edges, taken up to isotopy; dually, they act on the isotopy classes of embedded
trivalent fat graphs with indexed edges.  The objects of the modular groupoid of Chekhov and Fock
are the combinatorial types of triangulations, that is, the triangulations up to mapping classes.  A
morphism is a pair of triangulations up to the diagonal action: one mapping class moves both
triangulations.  Composed with the class of `(U, V)`, the class of `(T, U)` gives that of `(T, V)`.

## Main definitions

* `Published2.ModularGroupoid.IsImage h T T'`: the mapping class of the homeomorphism `h` carries
  the triangulation `T` to `T'`.
* `Published2.ModularGroupoid.pairSetoid G F E`: two pairs of triangulations are equivalent when the
  mapping class of one member of the group `G` carries the one to the other.
* `Published2.ModularGroupoid.Morphism G F E`: the morphisms, the classes of pairs.
* `Published2.ModularGroupoid.CombinatorialType G F E`: the objects, the classes of triangulations.
* `Published2.ModularGroupoid.groupoid G F E`: the modular groupoid.
-/

namespace Published2.ModularGroupoid

open CategoryTheory Surface

variable {S : Type*} [TopologicalSpace S] {F F' F'' E : Type*}

/-- The ideal triangulation `T'` of the surface `S` is the *image* of the ideal triangulation `T`
under the mapping class of the homeomorphism `h`: some homeomorphism of `S` that is isotopic to `h`
carries every edge of `T` onto the edge of `T'` with the same index.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: the marked graphs of the source are given by the dual ideal triangulations with indexed edges; the indices and parametrisations of the faces play no role. -/
def IsImage (h : S ≃ₜ S) (T : IdealTriangulation S F E) (T' : IdealTriangulation S F' E) : Prop :=
  ∃ g : S ≃ₜ S, h.IsotopicB g ∧ ∀ e, g '' T.edgeSet e = T'.edgeSet e

/-- The identity carries every triangulation to itself. -/
theorem IsImage.refl (T : IdealTriangulation S F E) : IsImage 1 T T :=
  ⟨1, Homeomorph.IsotopicB.refl 1, fun e => Set.image_id (T.edgeSet e)⟩

/-- The inverse of a homeomorphism carries the image back. -/
theorem IsImage.symm {h : S ≃ₜ S} {T : IdealTriangulation S F E} {T' : IdealTriangulation S F' E}
    (hT : IsImage h T T') : IsImage h⁻¹ T' T := by
  obtain ⟨g, hg, he⟩ := hT
  refine ⟨g⁻¹, ?_, fun e => ?_⟩
  · have h1 := ((Homeomorph.IsotopicB.refl g⁻¹).trans_homeomorph hg).trans_homeomorph
      (Homeomorph.IsotopicB.refl h⁻¹)
    have h2 : (g⁻¹.trans h).trans h⁻¹ = g⁻¹ := Homeomorph.ext fun x => h.symm_apply_apply _
    have h3 : (g⁻¹.trans g).trans h⁻¹ = h⁻¹ :=
      Homeomorph.ext fun x => congrArg h.symm (g.apply_symm_apply x)
    rw [h2, h3] at h1
    exact h1.symm
  · rw [← he e, Set.image_image]
    exact (Set.image_congr fun x _ => g.symm_apply_apply x).trans (Set.image_id' _)

/-- The product of two homeomorphisms carries a triangulation to the image of its image. -/
theorem IsImage.trans {h h' : S ≃ₜ S} {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E} {T'' : IdealTriangulation S F'' E} (hT : IsImage h T T')
    (hT' : IsImage h' T' T'') : IsImage (h' * h) T T'' := by
  obtain ⟨g, hg, he⟩ := hT
  obtain ⟨g', hg', he'⟩ := hT'
  exact ⟨g' * g, hg.trans_homeomorph hg', fun e => by
    rw [← he', ← he, Set.image_image]
    rfl⟩

/-- Every triangulation has an image. -/
theorem exists_isImage (h : S ≃ₜ S) (T : IdealTriangulation S F E) :
    ∃ T' : IdealTriangulation S F E, IsImage h T T' :=
  ⟨T.congr h, h, Homeomorph.IsotopicB.refl h, fun e => (T.congr_edgeSet h e).symm⟩

/-- The mapping classes that fix the image of a triangulation are conjugate to those that fix the
triangulation. -/
theorem IsImage.fixes_iff {h : S ≃ₜ S} {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E} (hT : IsImage h T T') (k : S ≃ₜ S) :
    IsImage k T' T' ↔ IsImage (h⁻¹ * k * h) T T := by
  constructor
  · intro hk
    exact mul_assoc h⁻¹ k h ▸ (hT.trans hk).trans hT.symm
  · intro hk
    have h1 := (hT.symm.trans hk).trans hT
    rwa [mul_inv_cancel_right, mul_inv_cancel_left] at h1

/-- The *diagonal action of the mapping classes* on pairs of ideal triangulations, as an equivalence
relation: the pairs `(T, U)` and `(T', U')` are equivalent when the mapping class of one member `h`
of the group `G` carries both `T` to `T'` and `U` to `U'`.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: `G` is the group of the homeomorphisms whose mapping classes act, in the source all those that preserve the orientation of the surface; any group of homeomorphisms is allowed. -/
def pairSetoid (G : Subgroup (S ≃ₜ S)) (F E : Type*) :
    Setoid (IdealTriangulation S F E × IdealTriangulation S F E) where
  r P Q := ∃ h ∈ G, IsImage h P.1 Q.1 ∧ IsImage h P.2 Q.2
  iseqv :=
    { refl := fun P => ⟨1, G.one_mem, IsImage.refl P.1, IsImage.refl P.2⟩
      symm := fun ⟨h, hG, h1, h2⟩ => ⟨h⁻¹, G.inv_mem hG, h1.symm, h2.symm⟩
      trans := fun ⟨h, hG, h1, h2⟩ ⟨h', hG', h1', h2'⟩ =>
        ⟨h' * h, G.mul_mem hG' hG, h1.trans h1', h2.trans h2'⟩ }

/-- Pairs that are equivalent remain so when their members are exchanged. -/
theorem pairSetoid_swap {G : Subgroup (S ≃ₜ S)}
    {P Q : IdealTriangulation S F E × IdealTriangulation S F E} (h : pairSetoid G F E P Q) :
    pairSetoid G F E P.swap Q.swap := by
  obtain ⟨h, hG, h1, h2⟩ := h
  exact ⟨h, hG, h2, h1⟩

/-- The *morphisms of the modular groupoid* of the surface `S`: the pairs of ideal triangulations of
`S` with edges indexed by `E`, modulo the diagonal action of the mapping classes of the members of
`G`.  The class of `(T, U)` is a morphism from the combinatorial type of `T` to that of `U`.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: all morphisms are taken together, whatever their source and target; every indexing of the edges is allowed; `G` is in the source the group of the orientation-preserving homeomorphisms; the triangulations have faces indexed by a fixed set `F`, their number being that of the surface. -/
def Morphism (G : Subgroup (S ≃ₜ S)) (F E : Type*) : Type _ :=
  Quotient (pairSetoid G F E)

/-- The composite of two classes: `|T, V|` is determined by `|T, U|` and `|U, V|` when the mapping
classes that fix `U` fix `V`. -/
theorem mk_comp {G : Subgroup (S ≃ₜ S)} {T U V T' U' V' : IdealTriangulation S F E}
    (hst : ∀ h ∈ G, IsImage h U U → IsImage h V V)
    (h : (Quotient.mk _ (T, U) : Morphism G F E) = Quotient.mk _ (T', U'))
    (h' : (Quotient.mk _ (U, V) : Morphism G F E) = Quotient.mk _ (U', V')) :
    (Quotient.mk _ (T, V) : Morphism G F E) = Quotient.mk _ (T', V') := by
  obtain ⟨h, hG, h1, h2⟩ := Quotient.exact h
  obtain ⟨k, kG, k1, k2⟩ := Quotient.exact h'
  have h3 := (hst _ (G.mul_mem (G.inv_mem kG) hG) (h2.trans k1.symm)).trans k2
  rw [mul_inv_cancel_left] at h3
  exact Quotient.sound ⟨h, hG, h1, h3⟩

/-- Two ideal triangulations have the same *combinatorial type* when the mapping class of a member
of the group `G` carries the one to the other. -/
def typeSetoid (G : Subgroup (S ≃ₜ S)) (F E : Type*) : Setoid (IdealTriangulation S F E) where
  r T T' := ∃ h ∈ G, IsImage h T T'
  iseqv :=
    { refl := fun T => ⟨1, G.one_mem, IsImage.refl T⟩
      symm := fun ⟨h, hG, h1⟩ => ⟨h⁻¹, G.inv_mem hG, h1.symm⟩
      trans := fun ⟨h, hG, h1⟩ ⟨h', hG', h1'⟩ => ⟨h' * h, G.mul_mem hG' hG, h1.trans h1'⟩ }

/-- Triangulations `T` and `T'` of the same combinatorial type have equivalent pairs `(T, T)` and
`(T', T')`. -/
theorem pairSetoid_diagonal {G : Subgroup (S ≃ₜ S)} {T T' : IdealTriangulation S F E}
    (h : typeSetoid G F E T T') : pairSetoid G F E (T, T) (T', T') := by
  obtain ⟨h, hG, h1⟩ := h
  exact ⟨h, hG, h1, h1⟩

/-- The combinatorial types `|T|` of the ideal triangulations of `S` with edges indexed by `E`: the
classes of triangulations under the mapping classes of the members of the group `G`. -/
def CombinatorialType (G : Subgroup (S ≃ₜ S)) (F E : Type*) : Type _ :=
  Quotient (typeSetoid G F E)

variable {G : Subgroup (S ≃ₜ S)} {a b c : CombinatorialType G F E}

/-- The morphisms from the combinatorial type `a` to the combinatorial type `b`: the classes
`|T, U|` of the pairs of a triangulation `T` of type `a` and a triangulation `U` of type `b` that
are fixed by the same mapping classes. -/
def Hom (a b : CombinatorialType G F E) : Type _ :=
  {f : Morphism G F E // ∃ T U : IdealTriangulation S F E, Quotient.mk _ T = a ∧
    Quotient.mk _ U = b ∧ (∀ h ∈ G, IsImage h T T ↔ IsImage h U U) ∧ f = Quotient.mk _ (T, U)}

namespace Hom

/-- Every triangulation of the type of the source is the first member of a pair in the class. -/
theorem exists_eq_mk (f : Hom a b) {T : IdealTriangulation S F E}
    (hT : Quotient.mk _ T = a) : ∃ U : IdealTriangulation S F E, Quotient.mk _ U = b ∧
      (∀ h ∈ G, IsImage h T T ↔ IsImage h U U) ∧ f.1 = Quotient.mk _ (T, U) := by
  obtain ⟨T', U', rfl, rfl, hst, hf⟩ := f.2
  obtain ⟨h, hG, h1⟩ := Quotient.exact hT.symm
  obtain ⟨U, h2⟩ := exists_isImage h U'
  refine ⟨U, Quotient.sound ⟨h⁻¹, G.inv_mem hG, h2.symm⟩, fun k hk => ?_,
    hf.trans (Quotient.sound ⟨h, hG, h1, h2⟩)⟩
  rw [h1.fixes_iff, h2.fixes_iff, hst _ (G.mul_mem (G.mul_mem (G.inv_mem hG) hk) hG)]

/-- Two morphisms have a composite: that of `|T, U|` and `|U, V|` is `|T, V|`. -/
theorem exists_comp (f : Hom a b) (g : Hom b c) :
    ∃ k : Hom a c, ∀ T U V : IdealTriangulation S F E, f.1 = Quotient.mk _ (T, U) →
      g.1 = Quotient.mk _ (U, V) → k.1 = Quotient.mk _ (T, V) := by
  obtain ⟨T, U, hT, hU, hst, hf⟩ := f.2
  obtain ⟨V, hV, hst', hg⟩ := g.exists_eq_mk hU
  exact ⟨⟨Quotient.mk _ (T, V), T, V, hT, hV, fun h hG => (hst h hG).trans (hst' h hG), rfl⟩,
    fun T' U' V' hf' hg' => mk_comp (fun h hG => (hst' h hG).1) (hf.symm.trans hf')
      (hg.symm.trans hg')⟩

/-- The composite of two morphisms: that of `|T, U|` and `|U, V|` is `|T, V|`. -/
noncomputable def comp (f : Hom a b) (g : Hom b c) : Hom a c :=
  (exists_comp f g).choose

/-- The composite of `|T, U|` and `|U, V|` is `|T, V|`. -/
theorem coe_comp {f : Hom a b} {g : Hom b c} {T U V : IdealTriangulation S F E}
    (hf : f.1 = Quotient.mk _ (T, U)) (hg : g.1 = Quotient.mk _ (U, V)) :
    (f.comp g).1 = Quotient.mk _ (T, V) :=
  (exists_comp f g).choose_spec T U V hf hg

/-- The identity of a combinatorial type: the class `|T, T|` for the triangulations `T` of this
type. -/
def id (a : CombinatorialType G F E) : Hom a a where
  val := a.map (fun T => (T, T)) fun _ _ => pairSetoid_diagonal
  property := by
    induction a using Quotient.inductionOn with | _ T
    exact ⟨T, T, rfl, rfl, fun _ _ => Iff.rfl, rfl⟩

/-- The identity is the class of `(T, T)` for every triangulation `T` of the given type. -/
theorem coe_id {T : IdealTriangulation S F E} (hT : Quotient.mk _ T = a) :
    (id a).1 = Quotient.mk _ (T, T) := by
  subst hT
  rfl

/-- The inverse of a morphism: that of `|T, U|` is `|U, T|`. -/
def inv (f : Hom a b) : Hom b a where
  val := f.1.map Prod.swap fun _ _ => pairSetoid_swap
  property := by
    obtain ⟨T, U, hT, hU, hst, hf⟩ := f.2
    exact ⟨U, T, hU, hT, fun h hG => (hst h hG).symm, by rw [hf]; rfl⟩

/-- The inverse of `|T, U|` is `|U, T|`. -/
theorem coe_inv {f : Hom a b} {T U : IdealTriangulation S F E}
    (hf : f.1 = Quotient.mk _ (T, U)) : f.inv.1 = Quotient.mk _ (U, T) := by
  obtain ⟨m, hm⟩ := f
  obtain rfl : m = _ := hf
  rfl

end Hom

/-- The combinatorial types with the classes of pairs form a groupoid. -/
noncomputable instance : Groupoid (CombinatorialType G F E) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  inv := Hom.inv
  id_comp f := by
    obtain ⟨T, U, hT, -, -, hf⟩ := f.2
    exact Subtype.ext ((Hom.coe_comp (Hom.coe_id hT) hf).trans hf.symm)
  comp_id f := by
    obtain ⟨T, U, -, hU, -, hf⟩ := f.2
    exact Subtype.ext ((Hom.coe_comp hf (Hom.coe_id hU)).trans hf.symm)
  assoc f g h := by
    obtain ⟨T, U, -, hU, -, hf⟩ := f.2
    obtain ⟨V, hV, -, hg⟩ := g.exists_eq_mk hU
    obtain ⟨W, -, -, hh⟩ := h.exists_eq_mk hV
    exact Subtype.ext ((Hom.coe_comp (Hom.coe_comp hf hg) hh).trans
      (Hom.coe_comp hf (Hom.coe_comp hg hh)).symm)
  inv_comp f := by
    obtain ⟨T, U, -, hU, -, hf⟩ := f.2
    exact Subtype.ext ((Hom.coe_comp (Hom.coe_inv hf) hf).trans
      (Hom.coe_id hU).symm)
  comp_inv f := by
    obtain ⟨T, U, hT, -, -, hf⟩ := f.2
    exact Subtype.ext ((Hom.coe_comp hf (Hom.coe_inv hf)).trans
      (Hom.coe_id hT).symm)

/-- The **modular groupoid** of the surface `S`, on the ideal triangulations of `S` with edges
indexed by `E`, for the mapping classes of the members of the group `G`.  Its objects are the
combinatorial types `|T|` of triangulations, the classes under mapping classes.  A morphism from
`|T|` to `|U|` is a class `|T', U'|` of pairs under the diagonal action of the mapping classes,
where `T'` has the type of `T` and `U'` that of `U`.  The composite of `|T, U|` and `|U, V|` is
`|T, V|`, the identities are the classes `|T, T|`, and the inverse of `|T, U|` is `|U, T|`.

See more: chekhov-fock-quantum-teichmuller p.3
Convention: marked fat graphs are the dual indexed ideal triangulations, and every numeration of the edges is admitted, where the source fixes one for each combinatorial type; `G` is in the source the group of the orientation-preserving homeomorphisms; pairs of triangulations that are fixed by different mapping classes give no morphism: there are none where the mapping classes act freely, as in the source. -/
noncomputable def groupoid (G : Subgroup (S ≃ₜ S)) (F E : Type*) : Grpd :=
  Grpd.of (CombinatorialType G F E)

end Published2.ModularGroupoid
