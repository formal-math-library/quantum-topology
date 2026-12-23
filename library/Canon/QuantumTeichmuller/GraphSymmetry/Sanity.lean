/-
Tests of the graph symmetry morphisms of the modular groupoid: the rotations of the triangle and
of the square, the half-twist of the sphere with three punctures, the elliptic involution of the
torus with one puncture, and the laws of composition.
-/
import Canon.QuantumTeichmuller.GraphSymmetry
import Canon.Lemmas.QuantumTeichmuller.GraphSymmetry
import Canon.Lemmas.QuantumTeichmuller.ModularCurve
import Canon.Lemmas.QuantumTeichmuller.EllipticInvolution
import Canon.Lemmas.QuantumTeichmuller.FreeAction

/-!
# Tests of the graph symmetry morphisms

The first section gives the rules: which symmetries of the Farey set have a graph symmetry
morphism, that it is unique, how it depends on the symmetry, and that symmetries compose as their
morphisms do.  A graph symmetry is then shown to be what the source means: a homeomorphism of
the surface that maps the triangulation to itself, permuting its edges.

The examples are the triangle, whose three rotations are graph symmetries; the square cut by a
diagonal, where the half-turn is a graph symmetry and the quarter-turn, which gives an
automorphism of the same object of the modular groupoid, is not; the sphere with three
punctures, where a half-twist exchanges two edges of the Farey triangulation; and the torus
with one puncture, whose elliptic involution moves no edge of a marked graph but exchanges its
two vertices, with a morphism of order two.
-/

namespace FareySet

namespace GraphSymmetrySanity

open CategoryTheory IdealTriangulation Polygon

/-! ### Rules -/

section Rules

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

variable {T : IdealTriangulation G p cusp ι} {φ ψ : orderNormalizer G C}
  {f f' g : T.modularClass ⟶ T.modularClass}

/-- Property. The marked embedding with the given image may be chosen at will: the class of the
pair of such an embedding and its composite with the mapping class does not depend on it. -/
theorem isGraphSymmetryHom_iff_eq_hom {e : MarkedEmbedding T.modularClass} (he : e.image = T) :
    T.IsGraphSymmetryHom φ f ↔
      (∃ π : Equiv.Perm ι, map φ T = T.reindex π) ∧
        f = e.hom ((φ : MappingClassGroup G C) • e) := by
  constructor
  · rintro ⟨hπ, e', he', rfl⟩
    exact ⟨hπ, MarkedEmbedding.hom_smul_eq_of_image_eq (he'.trans he.symm) φ⟩
  · rintro ⟨hπ, hf⟩
    exact ⟨hπ, e, he, hf⟩

/-- Value. The identity is a symmetry of every marked graph, and its morphism is the identity
of the combinatorial type. -/
theorem isGraphSymmetryHom_one (T : IdealTriangulation G p cusp ι) :
    T.IsGraphSymmetryHom 1 (𝟙 T.modularClass) := by
  have h : map (1 : orderNormalizer G C) T = T := one_smul (orderNormalizer G C) T
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
  exact ⟨⟨1, by rw [h, reindex_one]⟩, e, he, by rw [QuotientGroup.mk_one, one_smul, e.hom_self]⟩

/-- Property. A symmetry of a marked graph has only one graph symmetry morphism. -/
theorem isGraphSymmetryHom_unique (hf : T.IsGraphSymmetryHom φ f)
    (hf' : T.IsGraphSymmetryHom φ f') : f = f' := by
  obtain ⟨-, e, he, rfl⟩ := hf
  exact ((isGraphSymmetryHom_iff_eq_hom he).1 hf').2.symm

/-- Property. A symmetry of the Farey set has a graph symmetry morphism exactly when it carries
the triangulation to itself up to the indices of its edges. -/
theorem exists_isGraphSymmetryHom_iff (T : IdealTriangulation G p cusp ι)
    (φ : orderNormalizer G C) :
    (∃ f, T.IsGraphSymmetryHom φ f) ↔ ∃ π : Equiv.Perm ι, map φ T = T.reindex π := by
  constructor
  · rintro ⟨f, hf⟩
    exact hf.1
  · intro hπ
    obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
    exact ⟨_, hπ, e, he, rfl⟩

/-- Property. A symmetry of the Farey set has a graph symmetry morphism exactly when it maps the
set of the lifts of the edges of the triangulation onto itself: the symmetries of the marked
graph are the mapping classes that preserve the graph without its marking. -/
theorem exists_isGraphSymmetryHom_iff_isEdge (T : IdealTriangulation G p cusp ι)
    (φ : orderNormalizer G C) :
    (∃ f, T.IsGraphSymmetryHom φ f) ↔
      ∀ s : Sym2 C, T.IsEdge (Sym2.map (φ : Equiv.Perm C) s) ↔ T.IsEdge s := by
  rw [exists_isGraphSymmetryHom_iff]
  constructor
  · rintro ⟨π, hπ⟩ s
    have h1 := isEdge_smul_map_iff φ T s
    rw [show φ • T = T.reindex π from hπ, isEdge_reindex_iff] at h1
    exact h1
  · intro h
    have h1 : ∀ s, (φ • T).IsEdge s ↔ T.IsEdge s := by
      intro s
      have h2 := isEdge_smul_map_iff φ T
        (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s)
      have h3 := h (Sym2.map ((φ⁻¹ : orderNormalizer G C) : Equiv.Perm C) s)
      rw [orderNormalizer.map_map_inv] at h2 h3
      exact h2.trans h3.symm
    exact exists_reindex_of_isEdge_iff h1

/-- Property. The graph symmetry morphism of a symmetry that moves the edge of index `i` to the
edge of index `π i` is a class of the pair of the triangulation and its re-indexing by `π`: the
marked graph `Γσ` is `Γ` with its edges numbered otherwise. -/
theorem isModularHom_of_isGraphSymmetryHom {π : Equiv.Perm ι} (h : map φ T = T.reindex π)
    (hf : T.IsGraphSymmetryHom φ f) : T.IsModularHom (T.reindex π) f := by
  obtain ⟨-, e, he, rfl⟩ := hf
  exact ⟨e, (φ : MappingClassGroup G C) • e, he, (congrArg (map φ) he).trans h, rfl⟩

/-- Property. On every surface but the torus with one puncture the graph symmetry morphism is
determined by the permutation of the edges: it is the one class of this pair. -/
theorem isGraphSymmetryHom_iff_of_eq_reindex
    (hT : ¬ (Nat.card ι = 3 ∧ MulAction.IsPretransitive G C)) {π : Equiv.Perm ι}
    (h : map φ T = T.reindex π) (f : T.modularClass ⟶ T.modularClass) :
    T.IsGraphSymmetryHom φ f ↔ T.IsModularHom (T.reindex π) f := by
  refine ⟨isModularHom_of_isGraphSymmetryHom h, fun hf => ?_⟩
  obtain ⟨f', hf'⟩ := (exists_isGraphSymmetryHom_iff T φ).2 ⟨π, h⟩
  rwa [hf.unique_of_not_torus hT (isModularHom_of_isGraphSymmetryHom h hf')]

/-- Property. A symmetry with a graph symmetry morphism `f` permutes the edges: there is a
permutation `π` of the indices such that it carries every lift of the edge of index `i` to a
lift of the edge of index `π i`, and `f` is a class of the pair of the triangulation and its
re-indexing by `π`. -/
theorem exists_perm_of_isGraphSymmetryHom (hf : T.IsGraphSymmetryHom φ f) :
    ∃ π : Equiv.Perm ι, T.IsModularHom (T.reindex π) f ∧ ∀ (s : Sym2 C) (i : ι),
      T.label s = some i → T.label (Sym2.map (φ : Equiv.Perm C) s) = some (π i) := by
  obtain ⟨π, hπ⟩ := hf.1
  exact ⟨π, isModularHom_of_isGraphSymmetryHom hπ hf,
    fun s i hs => label_map_of_smul_eq_reindex hπ hs⟩

/-- Property. The composite of two graph symmetry morphisms is the graph symmetry morphism of
the product of the symmetries. -/
theorem isGraphSymmetryHom_comp (hf : T.IsGraphSymmetryHom φ f)
    (hg : T.IsGraphSymmetryHom ψ g) : T.IsGraphSymmetryHom (φ * ψ) (f ≫ g) := by
  obtain ⟨⟨π, hπ⟩, e, he, rfl⟩ := hf
  obtain ⟨⟨ρ, hρ⟩, rfl⟩ := (isGraphSymmetryHom_iff_eq_hom he).1 hg
  exact ⟨⟨π * ρ, smul_eq_reindex_mul hπ hρ⟩, e, he, e.hom_smul_comp_hom_smul φ ψ⟩

/-- Property. The inverse of a graph symmetry morphism is the graph symmetry morphism of the
inverse symmetry. -/
theorem isGraphSymmetryHom_inv (hf : T.IsGraphSymmetryHom φ f) :
    T.IsGraphSymmetryHom φ⁻¹ (Groupoid.inv f) := by
  obtain ⟨⟨π, hπ⟩, hf'⟩ := id hf
  obtain ⟨g, hg⟩ := (exists_isGraphSymmetryHom_iff T φ⁻¹).2 ⟨π⁻¹, inv_smul_eq_reindex_inv hπ⟩
  have h := isGraphSymmetryHom_comp hf hg
  rw [mul_inv_cancel] at h
  have h1 := isGraphSymmetryHom_unique h (isGraphSymmetryHom_one T)
  have h2 : g = Groupoid.inv f := by
    rw [← Category.id_comp g, ← Groupoid.inv_comp f, Category.assoc, h1, Category.comp_id]
  exact h2 ▸ hg

/-- Property. Two symmetries of a marked graph have the same graph symmetry morphism exactly
when they are lifts of the same mapping class, that is, when they differ by an element of the
fundamental group. -/
theorem isGraphSymmetryHom_eq_iff (hf : T.IsGraphSymmetryHom φ f)
    (hg : T.IsGraphSymmetryHom ψ g) :
    f = g ↔ ∃ k : G, ∀ x : C, (φ : Equiv.Perm C) x = k • (ψ : Equiv.Perm C) x := by
  obtain ⟨-, e, he, rfl⟩ := hf
  obtain ⟨-, rfl⟩ := (isGraphSymmetryHom_iff_eq_hom he).1 hg
  exact e.hom_smul_injective.eq_iff.trans mappingClass_eq_iff

/-- Property. A graph symmetry morphism is an identity exactly when the symmetry is a lift of the
trivial mapping class, that is, when it acts as an element of the fundamental group. -/
theorem isGraphSymmetryHom_eq_id_iff (hf : T.IsGraphSymmetryHom φ f) :
    f = 𝟙 T.modularClass ↔ ∃ k : G, ∀ x : C, (φ : Equiv.Perm C) x = k • x :=
  isGraphSymmetryHom_eq_iff hf (isGraphSymmetryHom_one T)

/-- Property. The elements of the fundamental group, which lift the trivial mapping class, are
symmetries of every marked graph, with the identity as graph symmetry morphism. -/
theorem isGraphSymmetryHom_toPerm (T : IdealTriangulation G p cusp ι) (g : G) :
    ∃ h : MulAction.toPerm g ∈ orderNormalizer G C,
      T.IsGraphSymmetryHom ⟨MulAction.toPerm g, h⟩ (𝟙 T.modularClass) := by
  have := T.isFareyAction
  have h : MulAction.toPerm g ∈ orderNormalizer G C := (smulPerm g : orderNormalizer G C).2
  have h1 : map (⟨MulAction.toPerm g, h⟩ : orderNormalizer G C) T = T := smulPerm_smul g T
  obtain ⟨f, hf⟩ := (exists_isGraphSymmetryHom_iff T ⟨MulAction.toPerm g, h⟩).2
    ⟨1, by rw [h1, reindex_one]⟩
  exact ⟨h, (isGraphSymmetryHom_eq_id_iff hf).2 ⟨g, fun _ => rfl⟩ ▸ hf⟩

/-- Property. A graph symmetry is a homeomorphism of the surface that maps the triangulation to
itself.  If the symmetry `φ` of the Farey set has a graph symmetry morphism `f`, then `f` is a
class of the pair of `T` and `T.reindex π` for a permutation `π` of the indices, `T` is the lift
of an ideal triangulation `T₀` of the surface, through a map of corners and with lifts of the
faces under all corners, and a homeomorphism `Φ` of the surface, covered by a homeomorphism of
the universal cover which carries every cusp `x` to the cusp `φ x`, maps the edge of index `i`
of `T₀` onto the edge of index `π i`, for every `i`. -/
theorem exists_homeomorph_of_isGraphSymmetryHom (hf : T.IsGraphSymmetryHom φ f) :
    ∃ π : Equiv.Perm ι, T.IsModularHom (T.reindex π) f ∧
      ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (c : C × C × C → Fin n × Fin 3),
        IsCornerMap G T.label T₀.side c ∧ HasFaceLifts p cusp T.label T₀ c ∧
        ∃ (Φ : S ≃ₜ S) (Φ' : E ≃ₜ E), (∀ e, p (Φ' e) = Φ (p e)) ∧
          (∀ x : C, (Filter.map Φ' (cusp x) ⊓ cusp ((φ : Equiv.Perm C) x)).NeBot) ∧
          ∀ i : ι, Φ '' T₀.edgeSet i = T₀.edgeSet (π i) := by
  obtain ⟨π, hπ⟩ := hf.1
  exact ⟨π, isModularHom_of_isGraphSymmetryHom hπ hf,
    exists_homeomorph_image_edgeSet_of_smul_eq_reindex hπ⟩

end Rules

/-! ### The triangle and the square -/

section Polygons

/-- Example. The rotation of the triangle by one vertex is a symmetry of the marked graph with
one vertex dual to it.  Its graph symmetry morphism is the class of the pair of the triangle
and the triangle with the indices of its sides moved by one step; it is not an identity, and
its third power is one. -/
theorem triangle_isGraphSymmetryHom :
    ∃ f : triangle.modularClass ⟶ triangle.modularClass,
      triangle.IsGraphSymmetryHom triangleRotation f ∧
      triangle.IsModularHom (triangle.reindex (finRotate 3)) f ∧
      f ≠ 𝟙 triangle.modularClass ∧ f ≫ f ≫ f = 𝟙 triangle.modularClass := by
  obtain ⟨f, hf⟩ := (exists_isGraphSymmetryHom_iff triangle triangleRotation).mpr
    ⟨finRotate 3, triangleRotation_smul⟩
  have hf2 := isModularHom_of_isGraphSymmetryHom triangleRotation_smul hf
  refine ⟨f, hf, hf2, ?_, ?_⟩
  · rintro rfl
    have h1 : triangle.reindex 1 = triangle.reindex (finRotate 3) := by
      rw [reindex_one]
      exact hf2.eq_of_id
    have h2 := (reindex_eq_reindex_iff triangle 1 (finRotate 3)).mp h1
    revert h2
    decide
  · have h3 := isGraphSymmetryHom_comp hf (isGraphSymmetryHom_comp hf hf)
    refine (isGraphSymmetryHom_eq_id_iff h3).mpr ⟨1, fun x => ?_⟩
    rw [one_smul]
    revert x
    decide

/-- Non-example. The class of the pair of the triangle and the triangle with the indices of its
sides moved by one step backwards is not the graph symmetry morphism of the rotation by one
vertex: the rotation moves the side of index `k` to the side of index `k + 1`. -/
theorem triangle_not_isGraphSymmetryHom (f : triangle.modularClass ⟶ triangle.modularClass)
    (hf : triangle.IsModularHom (triangle.reindex (finRotate 3)⁻¹) f) :
    ¬ triangle.IsGraphSymmetryHom triangleRotation f := by
  intro h
  have h1 := isModularHom_of_isGraphSymmetryHom triangleRotation_smul h
  have h2 := (reindex_eq_reindex_iff triangle _ _).mp (hf.eq_right h1)
  revert h2
  decide

/-- Example. The half-turn of the square cut by a diagonal is a symmetry of the marked graph
dual to it, which has two vertices: it exchanges the two faces.  Its graph symmetry morphism is
the class of the pair of the square and the square with the indices of opposite sides
exchanged; it is not an identity, and its square is one. -/
theorem square_isGraphSymmetryHom (d : Bool) :
    ∃ f : (square d).modularClass ⟶ (square d).modularClass,
      (square d).IsGraphSymmetryHom (squareRotation * squareRotation) f ∧
      (square d).IsModularHom ((square d).reindex (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3)) f ∧
      f ≠ 𝟙 (square d).modularClass ∧ f ≫ f = 𝟙 (square d).modularClass := by
  obtain ⟨f, hf⟩ := (exists_isGraphSymmetryHom_iff (square d)
    (squareRotation * squareRotation)).mpr ⟨_, squareRotation_sq_smul d⟩
  have hf2 := isModularHom_of_isGraphSymmetryHom (squareRotation_sq_smul d) hf
  refine ⟨f, hf, hf2, ?_, ?_⟩
  · intro h
    obtain ⟨k, hk⟩ := (isGraphSymmetryHom_eq_id_iff hf).mp h
    have h1 := hk 0
    rw [bot_smul_eq] at h1
    revert h1
    decide
  · have h3 := isGraphSymmetryHom_comp hf hf
    refine (isGraphSymmetryHom_eq_id_iff h3).mpr ⟨1, fun x => ?_⟩
    rw [one_smul]
    revert x
    decide

/-- Non-example. The quarter-turn of the square cut by a diagonal is a mapping class, and the
pair of the square and its image has a class in the modular groupoid, an automorphism of the
same object; but the quarter-turn carries the diagonal to the other diagonal, so it is not a
symmetry of the graph and this automorphism is not a graph symmetry morphism of the
quarter-turn. -/
theorem square_not_isGraphSymmetryHom (d : Bool) :
    (∃ f : (square d).modularClass ⟶ (square d).modularClass,
      (square d).IsModularHom (map squareRotation (square d)) f) ∧
    ∀ f : (square d).modularClass ⟶ (square d).modularClass,
      ¬ (square d).IsGraphSymmetryHom squareRotation f := by
  refine ⟨?_, fun f hf => ?_⟩
  · exact exists_isModularHom_smul_end (square d) squareRotation
  · obtain ⟨π, hπ⟩ := hf.1
    exact squareRotation_smul_ne_reindex d π hπ

end Polygons

/-! ### Punctured surfaces -/

section Punctured

open Modular

open scoped MatrixGroups

/-- Example. On the sphere with three punctures the half-twist that exchanges two punctures,
with the translation by `1` of the cusps as a lift, is a symmetry of the marked graph dual to
the Farey triangulation, a graph with two vertices joined by three edges: it exchanges the
edges of indices `1` and `2`.  Its graph symmetry morphism is the class of the pair of the Farey
triangulation and the Farey triangulation with these two indices exchanged; it is not an
identity, and its square is one. -/
theorem thricePuncturedSphere_isGraphSymmetryHom :
    ∃ (h : MulAction.toPerm shift ∈ orderNormalizer sanov Cusp)
      (f : thricePuncturedSphere.modularClass ⟶ thricePuncturedSphere.modularClass),
      thricePuncturedSphere.IsGraphSymmetryHom ⟨MulAction.toPerm shift, h⟩ f ∧
      thricePuncturedSphere.IsModularHom (thricePuncturedSphere.reindex (Equiv.swap 1 2)) f ∧
      f ≠ 𝟙 thricePuncturedSphere.modularClass ∧
      f ≫ f = 𝟙 thricePuncturedSphere.modularClass := by
  have h := toPerm_mem_orderNormalizer_sanov shift
  refine ⟨h, ?_⟩
  have hs := shift_smul_thricePuncturedSphere h
  obtain ⟨f, hf⟩ := (exists_isGraphSymmetryHom_iff thricePuncturedSphere
    ⟨MulAction.toPerm shift, h⟩).mpr ⟨_, hs⟩
  have hf2 := isModularHom_of_isGraphSymmetryHom hs hf
  refine ⟨f, hf, hf2, ?_, ?_⟩
  · rintro rfl
    have h1 : thricePuncturedSphere.reindex 1 =
        thricePuncturedSphere.reindex (Equiv.swap (1 : Fin 3) 2) := by
      rw [reindex_one]
      exact hf2.eq_of_id
    have h2 := (reindex_eq_reindex_iff thricePuncturedSphere 1 (Equiv.swap (1 : Fin 3) 2)).mp h1
    revert h2
    decide
  · have h3 := isGraphSymmetryHom_comp hf hf
    have h4 := smul_eq_reindex_mul hs hs
    have h6 : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (1 : Fin 3) 2 = 1 := by decide
    rw [h6, reindex_one] at h4
    obtain ⟨g, hg⟩ := exists_eq_smulPerm_of_smul_thricePuncturedSphere _ h4
    exact (isGraphSymmetryHom_eq_id_iff h3).mpr ⟨g, fun x => by rw [hg]; rfl⟩

/-- Value. On the torus with one puncture the elliptic involution, with the rotation of order
four `x ↦ -1 / x` of the cusps as a lift, is a symmetry of the marked graph dual to the Farey
triangulation that moves no edge, so that its graph symmetry morphism is a class of the pair of
the triangulation and itself.  It is not an identity, since the involution exchanges the two
vertices of the graph, and its square is one. -/
theorem puncturedTorus_isGraphSymmetryHom :
    ∃ (h : MulAction.toPerm rotation ∈ orderNormalizer torusGroup Cusp)
      (f : puncturedTorus.modularClass ⟶ puncturedTorus.modularClass),
      puncturedTorus.IsGraphSymmetryHom ⟨MulAction.toPerm rotation, h⟩ f ∧
      puncturedTorus.IsModularHom puncturedTorus f ∧
      f ≠ 𝟙 puncturedTorus.modularClass ∧ f ≫ f = 𝟙 puncturedTorus.modularClass := by
  have h := toPerm_mem_orderNormalizer_of_normal torusGroup rotation
  have h1 : map (⟨MulAction.toPerm rotation, h⟩ : orderNormalizer torusGroup Cusp) puncturedTorus =
      puncturedTorus.reindex 1 := (map_rotation_puncturedTorus h).trans (reindex_one _).symm
  obtain ⟨f, hf⟩ := (exists_isGraphSymmetryHom_iff puncturedTorus
    ⟨MulAction.toPerm rotation, h⟩).mpr ⟨1, h1⟩
  have hf2 := isModularHom_of_isGraphSymmetryHom h1 hf
  rw [reindex_one] at hf2
  refine ⟨h, f, hf, hf2, fun h2 => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (isGraphSymmetryHom_eq_id_iff hf).mp h2
    exact not_exists_torusGroup_smul_eq_rotation ⟨g, hg⟩
  · refine (isGraphSymmetryHom_eq_id_iff (isGraphSymmetryHom_comp hf hf)).mpr ⟨1, fun x => ?_⟩
    have h2 : rotation * rotation = -1 := by decide
    change rotation • rotation • x = (1 : torusGroup) • x
    rw [← mul_smul, h2, neg_smul_cusp, one_smul, one_smul]

end Punctured

end GraphSymmetrySanity

end FareySet
