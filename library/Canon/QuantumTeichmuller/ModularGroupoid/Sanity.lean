/-
Tests of the modular groupoid: the mapping classes of the square and their action on its two
triangulations, the marked embeddings, their classes, and the laws of composition.
-/
import Canon.QuantumTeichmuller.ModularGroupoid
import Canon.Lemmas.QuantumTeichmuller.MarkedEmbedding
import Canon.Lemmas.QuantumTeichmuller.ModularCurve
import Canon.Lemmas.QuantumTeichmuller.FareyRigidity
import Canon.Lemmas.QuantumTeichmuller.EllipticInvolution
import Canon.Lemmas.QuantumTeichmuller.FreeAction
import Canon.Lemmas.QuantumTeichmuller.SymmetryRealization
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.SquareSymmetry
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Tests of the modular groupoid

The running example is the square: four cusps in cyclic order, the trivial group, and the two
triangulations `FareySet.Polygon.square true` and `FareySet.Polygon.square false`, which have
the same indices on the sides and differ by the flip of the diagonal.  Its mapping classes are
the four rotations.  The last section is on punctured surfaces, where the group is not trivial:
the modular curves and the sphere with three punctures, on the cusps of the upper half plane.

The modular groupoid of every surface is connected, and the automorphisms of every object form the
mapping class group, the symmetries of the Farey set modulo the fundamental group; on the sphere
with three punctures it has order six.  On every surface but the torus with one puncture the mapping
classes act freely on the triangulations with indexed edges, every triangulation is the image of one
marked embedding, and a pair of triangulations has one class.  On the torus with one puncture the
elliptic involution fixes every triangulation, but no marked embedding: it is an automorphism other
than the identity of every object, every triangulation is the image of two marked embeddings, and a
pair of triangulations has two classes.
-/

namespace FareySet

namespace ModularSanity

open CategoryTheory IdealTriangulation Polygon

attribute [local instance] btwDecidable sbtwDecidable

/-! ### The symmetries of the Farey set -/

section Symmetry

/-- Property. For a polygon, where the group is trivial, the symmetries of the Farey set are
the bijections of the vertices that preserve the cyclic order. -/
theorem mem_orderNormalizer_bot_iff {C : Type*} [CircularOrder C] (φ : Equiv.Perm C) :
    φ ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm C)) C ↔
      ∀ a b c : C, btw (φ a) (φ b) (φ c) ↔ btw a b c :=
  ⟨fun h => h.1, fun h => ⟨h, fun g => ⟨g, fun x => by rw [bot_smul_eq, bot_smul_eq]⟩,
    fun g => ⟨g, fun x => by rw [bot_smul_eq, bot_smul_eq]⟩⟩⟩

/-- Example. The rotation of the square by one vertex is a symmetry of its Farey set. -/
theorem finRotate_mem_orderNormalizer :
    finRotate 4 ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) :=
  (mem_orderNormalizer_bot_iff _).mpr btw_finRotate_iff

/-- Non-example. The reflection of the square that exchanges the vertices `1` and `3` is not a
symmetry of its Farey set: mapping classes preserve the orientation. -/
theorem swap_not_mem_orderNormalizer :
    Equiv.swap (1 : Fin 4) 3 ∉ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) := by
  intro h
  have h1 := (btw_swap_iff 0 1 2).mp ((h.1 0 1 2).mpr (by decide))
  revert h1
  decide

/-- Value. The square has four mapping classes, the rotations. -/
theorem card_orderNormalizer_square :
    Nat.card (orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) = 4 := by
  have hmem : ∀ k : Fin 4,
      Equiv.addRight k ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) := by
    intro k
    rw [mem_orderNormalizer_bot_iff]
    simp only [Equiv.coe_addRight, Fin.btw_iff]
    revert k
    decide
  have hleft : ∀ φ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4),
      (⟨Equiv.addRight ((φ : Equiv.Perm (Fin 4)) 0), hmem _⟩ :
        orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) = φ := by
    intro φ
    apply Subtype.ext
    ext x
    simp only [Equiv.coe_addRight]
    rw [perm_apply_eq_add_of_btw (φ : Equiv.Perm (Fin 4)) φ.2.1 x]
  have e : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) ≃ Fin 4 :=
    { toFun := fun φ => (φ : Equiv.Perm (Fin 4)) 0
      invFun := fun k => ⟨Equiv.addRight k, hmem k⟩
      left_inv := hleft
      right_inv := fun k => by simp }
  exact (Nat.card_congr e).trans (Nat.card_fin 4)

/-- Property. On a Farey set that carries a triangulation, the elements of the fundamental group
act on the cusps by symmetries of the Farey set: the lifts of the trivial mapping class. -/
theorem toPerm_mem_orderNormalizer {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*}
    [Group G] [CircularOrder C] [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {ι : Type*}
    (T : IdealTriangulation G p cusp ι)
    (g : G) :
    MulAction.toPerm g ∈ orderNormalizer G C := by
  have := T.isFareyAction
  exact (smulPerm g).2

/-- Property. A symmetry of the Farey set preserves the crossing of pairs of cusps. -/
theorem crosses_map_iff_of_mem {G : Type*} {C : Type*} [Group G] [CircularOrder C]
    [MulAction G C] (φ : Equiv.Perm C) (h : φ ∈ orderNormalizer G C) (s t : Sym2 C) :
    Crosses (Sym2.map φ s) (Sym2.map φ t) ↔ Crosses s t :=
  orderNormalizer.crosses_map_iff ⟨φ, h⟩

/-- Property. The symmetries of the Farey set are the bijections that preserve the cyclic order
and lie in the normaliser, in the group of all permutations of the cusps, of the group of
permutations given by the elements of the fundamental group. -/
theorem mem_orderNormalizer_iff_mem_normalizer {G : Type*} {C : Type*} [Group G] [CircularOrder C]
    [MulAction G C] (φ : Equiv.Perm C) :
    φ ∈ orderNormalizer G C ↔ (∀ a b c : C, btw (φ a) (φ b) (φ c) ↔ btw a b c) ∧
      φ ∈ Subgroup.normalizer ((MulAction.toPermHom G C).range : Set (Equiv.Perm C)) := by
  have key : ∀ g g' : G, (∀ x : C, φ (g • x) = g' • φ x) ↔
      φ * MulAction.toPermHom G C g * φ⁻¹ = MulAction.toPermHom G C g' := by
    intro g g'
    rw [mul_inv_eq_iff_eq_mul]
    constructor
    · intro h
      ext x
      exact h x
    · intro h x
      exact congrArg (fun ψ : Equiv.Perm C => ψ x) h
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, Subgroup.mem_normalizer_iff.2 fun h => ⟨?_, ?_⟩⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨g', hg'⟩ := h2 g
      exact ⟨g', ((key g g').1 hg').symm⟩
    · rintro ⟨g', hg'⟩
      obtain ⟨g, hg⟩ := h3 g'
      refine ⟨g, ?_⟩
      have e := ((key g g').1 hg).trans hg'
      exact mul_right_cancel (mul_left_cancel e)
  · rintro ⟨h1, h2⟩
    rw [Subgroup.mem_normalizer_iff] at h2
    refine ⟨h1, fun g => ?_, fun g' => ?_⟩
    · obtain ⟨g', hg'⟩ := (h2 _).1 ⟨g, rfl⟩
      exact ⟨g', (key g g').2 hg'.symm⟩
    · obtain ⟨g, hg⟩ := (h2 (φ⁻¹ * MulAction.toPermHom G C g' * φ)).2
        ⟨g', by simp [mul_assoc]⟩
      refine ⟨g, (key g g').2 ?_⟩
      rw [hg]
      simp [mul_assoc]

end Symmetry

/-! ### The action on triangulations -/

section Action

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Property. The image of the lift `{a, b}` of an edge under a mapping class is the lift
`{φ a, φ b}` of the edge with the same index. -/
theorem map_label_map (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) (s : Sym2 C) :
    (IdealTriangulation.map φ T).label (Sym2.map (φ : Equiv.Perm C) s) = T.label s :=
  smul_label_map φ T s

/-- Property. The action of the mapping classes is the image of triangulations. -/
theorem smul_eq_map (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    φ • T = IdealTriangulation.map φ T :=
  rfl

/-- Property. A mapping class carries the edges of a triangulation to the edges of its image. -/
theorem isEdge_map_iff (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) (s : Sym2 C) :
    (IdealTriangulation.map φ T).IsEdge (Sym2.map (φ : Equiv.Perm C) s) ↔ T.IsEdge s :=
  isEdge_smul_map_iff φ T s

/-- Property. A mapping class carries a flip to a flip in the edge with the same index. -/
theorem isFlip_map {T T' : IdealTriangulation G p cusp ι} {i : ι} (hf : T.IsFlip T' i)
    (φ : orderNormalizer G C) :
    (IdealTriangulation.map φ T).IsFlip (IdealTriangulation.map φ T') i :=
  hf.smul φ

/-- Property. The action of the mapping classes does not see the indexing: it commutes with
re-indexing. -/
theorem map_reindex (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι)
    (α : Equiv.Perm ι) :
    IdealTriangulation.map φ (T.reindex α) = (IdealTriangulation.map φ T).reindex α :=
  smul_reindex φ T α

/-- Property. The elements of the fundamental group fix every triangulation, so the symmetries
of the Farey set act through the mapping class group. -/
theorem toPerm_smul (g : G) (h : MulAction.toPerm g ∈ orderNormalizer G C)
    (T : IdealTriangulation G p cusp ι) :
    (⟨MulAction.toPerm g, h⟩ : orderNormalizer G C) • T = T := by
  have := T.isFareyAction
  exact smulPerm_smul g T

/-- Value. The rotation of the square by one vertex carries the diagonal from `0` to `2`, of
index `4`, to the diagonal from `1` to `3`, and the side from `0` to `1`, of index `0`, to the
side from `1` to `2`. -/
theorem finRotate_smul_square_label
    (h : finRotate 4 ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) :
    ((⟨finRotate 4, h⟩ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) •
        square true).label s(1, 3) = some 4 ∧
      ((⟨finRotate 4, h⟩ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) •
        square true).label s(1, 2) = some 0 := by
  constructor
  · exact smul_label_map ⟨finRotate 4, h⟩ (square true) s(0, 2)
  · exact smul_label_map ⟨finRotate 4, h⟩ (square true) s(0, 1)

/-- Value. The image of the square cut from `0` to `2` under the rotation by one vertex has the
diagonal from `1` to `3`, with the index `4`, and at the side from `1` to `2` the index `0` of
the side from `0` to `1`: the indices move with the rotation, not against it. -/
theorem map_finRotate_square_label
    (h : finRotate 4 ∈ orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) :
    (IdealTriangulation.map ⟨finRotate 4, h⟩ (square true)).label s(1, 3) = some 4 ∧
      (IdealTriangulation.map ⟨finRotate 4, h⟩ (square true)).label s(1, 2) = some 0 :=
  finRotate_smul_square_label h

/-- Only the identity fixes a triangulation of the square. -/
theorem eq_one_of_smul_square (d : Bool)
    (φ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4))
    (h : φ • square d = square d) : φ = 1 := by
  have h1 : ((φ⁻¹ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) :
      Equiv.Perm (Fin 4)) = 1 :=
    perm_eq_one_of_square_label d d _ fun s => by rw [← smul_label, h]
  have h2 : φ⁻¹ = 1 := Subtype.ext h1
  exact inv_eq_one.mp h2

/-- Property. In every triangulation of the square, whatever the indices of its edges, each side
of the square is an edge: no pair of vertices crosses a side. -/
theorem isSome_label_side_square
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) ι) (k : Fin 4) :
    (T.label s(k, k + 1)).isSome := by
  have hk : ∀ k : Fin 4, k ≠ k + 1 := by decide
  have hc : ∀ k c d : Fin 4, ¬ (sbtw k c (k + 1) ∧ sbtw (k + 1) d k ∨
      sbtw k d (k + 1) ∧ sbtw (k + 1) c k) := by decide
  by_contra hn
  rw [Option.not_isSome_iff_eq_none] at hn
  obtain ⟨t, -, ht⟩ := T.exists_crosses s(k, k + 1)
    (by rw [Sym2.mk_isDiag_iff]; exact hk k) hn
  induction t using Sym2.ind with
  | _ c d => exact hc k c d (crosses_iff.mp ht)

/-- Property. The mapping classes of the square act freely on its triangulations with indexed
edges, whatever the indexing: only the identity fixes one, since it maps every side to the side
with the same index. -/
theorem eq_one_of_smul_eq_square
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) ι)
    (φ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) (h : φ • T = T) :
    φ = 1 := by
  have h1 : ((φ⁻¹ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) :
      Equiv.Perm (Fin 4)) = 1 := by
    apply perm_eq_one_of_map_side
    intro k
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (isSome_label_side_square T k)
    have h2 : T.label (Sym2.map ((φ⁻¹ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4)))
        (Fin 4)) : Equiv.Perm (Fin 4)) s(k, k + 1)) = some i := by
      rw [← smul_label, h, hi]
    obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i h2 hi
    have hg1 : g = 1 := Subsingleton.elim _ _
    rw [hg1] at hg
    simpa using hg
  exact inv_eq_one.mp (Subtype.ext h1)

/-- Property. The symmetries of the Farey set come from the surface.  For a symmetry `φ` of the
Farey set of a surface with an ideal triangulation there are a homeomorphism `Φ` of the surface
and a homeomorphism `Φ'` of the universal cover over it which carries every cusp `c` to the
cusp `φ c` (the image of the neighbourhoods of `c` meets the neighbourhoods of `φ c`) and
conjugates the deck transformations as `φ` does: every symmetry is the action on the cusps of a
lift of a homeomorphism of the surface. -/
theorem exists_homeomorph_of_orderNormalizer (T : IdealTriangulation G p cusp ι)
    (φ : orderNormalizer G C) :
    ∃ (Φ : S ≃ₜ S) (Φ' : E ≃ₜ E), (∀ e, p (Φ' e) = Φ (p e)) ∧
      (∀ g g' : G, (∀ x : C, (φ : Equiv.Perm C) (g • x) = g' • (φ : Equiv.Perm C) x) →
        ∀ e : E, Φ' (g • e) = g' • Φ' e) ∧
      ∀ c : C, (Filter.map Φ' (cusp c) ⊓ cusp ((φ : Equiv.Perm C) c)).NeBot :=
  T.exists_homeomorph_of_orderNormalizer φ

/-- Property. The action on the triangulations is the action of the homeomorphisms of the
surface.  For a symmetry `φ` of the Farey set, the triangulations `T` and `φ • T` are the lifts
of two ideal triangulations `T₀` and `T₀'` of the surface, through maps of corners and with
lifts of the faces under all corners, such that a homeomorphism of the surface which induces
`φ` on the cusps maps every edge of `T₀` onto the edge of `T₀'` with the same index, and the
face of `T₀` under a corner `(v, x, y)` onto the face of `T₀'` under `(φ v, φ x, φ y)`. -/
theorem exists_homeomorph_image_smul (T : IdealTriangulation G p cusp ι)
    (φ : orderNormalizer G C) :
    ∃ (n n' : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι)
      (T₀' : Surface.IdealTriangulation S (Fin n') ι) (π : C × C × C → Fin n × Fin 3)
      (π' : C × C × C → Fin n' × Fin 3),
      IsCornerMap G T.label T₀.side π ∧ HasFaceLifts p cusp T.label T₀ π ∧
      IsCornerMap G (φ • T).label T₀'.side π' ∧ HasFaceLifts p cusp (φ • T).label T₀' π' ∧
      ∃ (Φ : S ≃ₜ S) (Φ' : E ≃ₜ E), (∀ e, p (Φ' e) = Φ (p e)) ∧
        (∀ c : C, (Filter.map Φ' (cusp c) ⊓ cusp ((φ : Equiv.Perm C) c)).NeBot) ∧
        (∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i) ∧
        ∀ v x y : C, IsCorner T.label v x y → Φ '' T₀.faceSet (π (v, x, y)).1 =
          T₀'.faceSet
            (π' ((φ : Equiv.Perm C) v, (φ : Equiv.Perm C) x, (φ : Equiv.Perm C) y)).1 := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := T.exists_surface
  obtain ⟨n', T₀', π', k1, k2, k3, k4, k5⟩ := (φ • T).exists_surface
  obtain ⟨Φ, Φ', a, -, c, d, e⟩ := T.exists_homeomorph_of_orderNormalizer_of_isCornerMap φ
    ⟨h1, h2, h3, h4⟩ h5 ⟨k1, k2, k3, k4⟩ k5
  exact ⟨n, n', T₀, T₀', π, π', ⟨h1, h2, h3, h4⟩, h5, ⟨k1, k2, k3, k4⟩, k5, Φ, Φ', a, c, d, e⟩

end Action

/-! ### Objects: combinatorial types -/

section Objects

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Property. Two triangulations have the same combinatorial type exactly when a mapping class
carries the first to the second. -/
theorem modularClass_eq_iff_exists_smul (T T' : IdealTriangulation G p cusp ι) :
    T.modularClass = T'.modularClass ↔ ∃ φ : orderNormalizer G C, φ • T = T' :=
  modularClass_eq_iff

/-- Property. Triangulations of the same combinatorial type differ by a homeomorphism of the
surface: they are the lifts of two ideal triangulations `T₀` and `T₀'` of the surface, through
maps of corners and with lifts of the faces under all corners, such that a homeomorphism of the
surface maps every edge of `T₀` onto the edge of `T₀'` with the same index. -/
theorem exists_homeomorph_of_modularClass_eq {T T' : IdealTriangulation G p cusp ι}
    (h : T.modularClass = T'.modularClass) :
    ∃ (n n' : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι)
      (T₀' : Surface.IdealTriangulation S (Fin n') ι) (π : C × C × C → Fin n × Fin 3)
      (π' : C × C × C → Fin n' × Fin 3),
      IsCornerMap G T.label T₀.side π ∧ HasFaceLifts p cusp T.label T₀ π ∧
      IsCornerMap G T'.label T₀'.side π' ∧ HasFaceLifts p cusp T'.label T₀' π' ∧
      ∃ Φ : S ≃ₜ S, ∀ i : ι, Φ '' T₀.edgeSet i = T₀'.edgeSet i := by
  obtain ⟨φ, rfl⟩ := modularClass_eq_iff.mp h
  obtain ⟨n, n', T₀, T₀', π, π', a, b, c, d, Φ, -, -, -, e, -⟩ := exists_homeomorph_image_smul T φ
  exact ⟨n, n', T₀, T₀', π, π', a, b, c, d, Φ, e⟩

/-- Property. Every object of the modular groupoid is the combinatorial type of a
triangulation. -/
theorem exists_modularClass_eq_obj (a : modularGroupoid G p cusp ι) :
    ∃ T : IdealTriangulation G p cusp ι, T.modularClass = a :=
  exists_modularClass_eq a

/-- Non-example. The two triangulations of the square with the same indices on the sides have
different combinatorial types: no rotation carries one to the other. -/
theorem modularClass_square_ne : (square true).modularClass ≠ (square false).modularClass := by
  intro h
  obtain ⟨φ, hφ⟩ := modularClass_eq_iff.mp h
  have h1 : ((φ⁻¹ : orderNormalizer (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) :
      Equiv.Perm (Fin 4)) = 1 :=
    perm_eq_one_of_square_label true false _ fun s => by rw [← smul_label, hφ]
  have h2 : φ = 1 := inv_eq_one.mp (Subtype.ext h1)
  rw [h2, one_smul] at hφ
  exact square_true_ne_false hφ

/-- Example. After the indices of the sides are moved by one step, the triangulation of the
square by the other diagonal has the same combinatorial type: the rotation by one vertex
carries one to the other. -/
theorem exists_modularClass_square_eq_reindex :
    ∃ σ : Equiv.Perm (Fin 5),
      (square true).modularClass = ((square false).reindex σ).modularClass := by
  refine ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3, modularClass_eq_iff.mpr
    ⟨⟨finRotate 4, finRotate_mem_orderNormalizer⟩, ?_⟩⟩
  apply ext_label
  funext s
  induction s using Sym2.ind with
  | _ a b =>
    change (square true).label s((finRotate 4).symm a, (finRotate 4).symm b) =
      ((square false).label s(a, b)).map
        (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 * Equiv.swap 2 3).symm
    rw [square_label, square_label]
    revert a b
    decide

end Objects

/-! ### Marked embeddings -/

section Embeddings

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {a : modularGroupoid G p cusp ι}

/-- Property. The images of the marked embeddings of a graph are the triangulations of its
combinatorial type. -/
theorem exists_image_eq_iff (T : IdealTriangulation G p cusp ι) :
    (∃ e : MarkedEmbedding a, e.image = T) ↔ T.modularClass = a :=
  ⟨fun ⟨e, he⟩ => he ▸ e.modularClass_image, MarkedEmbedding.exists_image_eq⟩

/-- Property. The composite of a marked embedding with a mapping class has the image of the image
under the mapping class. -/
theorem image_smul_eq_map (φ : orderNormalizer G C) (e : MarkedEmbedding a) :
    ((φ : MappingClassGroup G C) • e).image = IdealTriangulation.map φ e.image :=
  rfl

/-- Property. The mapping class group acts freely on the marked embeddings of a graph, on every
surface, and any two marked embeddings of a graph differ by a mapping class: the claims of the
source that the action is free and that the combinatorial types are the quotient. -/
theorem existsUnique_smul_eq (e e' : MarkedEmbedding a) :
    ∃! φ : MappingClassGroup G C, φ • e = e' := by
  obtain ⟨φ, hφ⟩ := e.exists_smul_eq e'
  exact ⟨φ, hφ, fun ψ hψ => MarkedEmbedding.smul_left_injective (hψ.trans hφ.symm)⟩

/-- Property. On every surface but the torus with one puncture a marked embedding is determined by
its image, the triangulation with its indexed edges. -/
theorem image_injective (h : ¬ (Nat.card ι = 3 ∧ MulAction.IsPretransitive G C)) :
    Function.Injective
      (MarkedEmbedding.image : MarkedEmbedding a → IdealTriangulation G p cusp ι) := by
  intro e e' he
  obtain ⟨φ, rfl⟩ := e.exists_smul_eq e'
  induction φ using QuotientGroup.induction_on with
  | _ φ =>
    have h1 := (mem_deckSymmetries_or_of_smul_eq (φ := φ) he.symm).resolve_right h
    rw [(QuotientGroup.eq_one_iff φ).2 h1, one_smul]

/-- Property. On every surface but the torus with one puncture every triangulation is the image of
exactly one marked embedding of the graph of its type. -/
theorem existsUnique_image_eq (h : ¬ (Nat.card ι = 3 ∧ MulAction.IsPretransitive G C))
    (T : IdealTriangulation G p cusp ι) : ∃! e : MarkedEmbedding T.modularClass, e.image = T := by
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
  exact ⟨e, he, fun e' he' => image_injective h (he'.trans he.symm)⟩

/-- Property. The choice of a fixed copy of the graph is harmless.  For every triangulation `T` of
type `a` the marked embeddings of the graph are the mapping classes: `φ` stands for the embedding
that carries the graph dual to `T` to its image under `φ`.  The image of the embedding is `φ • T`,
and the mapping classes act by multiplication from the left. -/
theorem exists_equiv_markedEmbedding {T : IdealTriangulation G p cusp ι} (h : T.modularClass = a) :
    ∃ F : MappingClassGroup G C ≃ MarkedEmbedding a,
      (∀ φ, (F φ).image = φ • T) ∧ ∀ φ ψ, F (φ * ψ) = φ • F ψ := by
  obtain ⟨e, rfl⟩ := MarkedEmbedding.exists_image_eq h
  exact ⟨Equiv.ofBijective (fun φ => φ • e)
      ⟨fun _ _ => MarkedEmbedding.smul_left_injective, e.exists_smul_eq⟩,
    fun _ => rfl, fun φ ψ => mul_smul φ ψ e⟩

/-- Non-example. The square cut from `1` to `3` is not the image of a marked embedding of the graph
dual to the square cut from `0` to `2`, with the same indices on the sides. -/
theorem image_ne_square_false (e : MarkedEmbedding (square true).modularClass) :
    e.image ≠ square false :=
  fun h => modularClass_square_ne (h ▸ e.modularClass_image).symm

end Embeddings

/-! ### Morphisms: classes of pairs -/

section Morphisms

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
variable {T T' T'' T₁ T₁' : IdealTriangulation G p cusp ι} {a b c : modularGroupoid G p cusp ι}

/-- Property. Two pairs of marked embeddings have the same class exactly when a mapping class
carries the first pair to the second: morphisms are pairs modulo the diagonal action. -/
theorem hom_eq_hom_iff {e e₁ : MarkedEmbedding a} {e' e₁' : MarkedEmbedding b} :
    e.hom e' = e₁.hom e₁' ↔ ∃ φ : MappingClassGroup G C, φ • e = e₁ ∧ φ • e' = e₁' :=
  MarkedEmbedding.hom_eq_hom_iff

/-- Property. Every morphism is the class of a pair of marked embeddings, the first of which may be
given, and the second is then determined. -/
theorem existsUnique_eq_hom (e : MarkedEmbedding a) (f : a ⟶ b) :
    ∃! e' : MarkedEmbedding b, f = e.hom e' := by
  obtain ⟨e', rfl⟩ := e.exists_eq_hom f
  refine ⟨e', rfl, fun e'' h => ?_⟩
  obtain ⟨φ, h1, rfl⟩ := MarkedEmbedding.hom_eq_hom_iff.1 h
  rw [MarkedEmbedding.smul_left_injective (h1.trans (one_smul _ e).symm), one_smul]

/-- Property. The composition rule of the source: `|e, e'|` followed by `|e', e''|` is
`|e, e''|`. -/
theorem hom_comp_hom (e : MarkedEmbedding a) (e' : MarkedEmbedding b) (e'' : MarkedEmbedding c) :
    e.hom e' ≫ e'.hom e'' = e.hom e'' :=
  e.hom_comp_hom e' e''

/-- Property. The class of the pair of an embedding with itself is the identity, and the inverse of
`|e, e'|` is `|e', e|`. -/
theorem hom_self_and_inv_hom (e : MarkedEmbedding a) (e' : MarkedEmbedding b) :
    e.hom e = 𝟙 a ∧ Groupoid.inv (e.hom e') = e'.hom e :=
  ⟨e.hom_self, e.inv_hom e'⟩

/-- Property. The class `|e, e'|` is an identity only for `e = e'`. -/
theorem hom_eq_id_iff {e e' : MarkedEmbedding a} : e.hom e' = 𝟙 a ↔ e = e' := by
  refine ⟨fun h => ?_, fun h => h ▸ e.hom_self⟩
  obtain ⟨φ, h1, h2⟩ := MarkedEmbedding.hom_eq_hom_iff.1 (h.trans e.hom_self.symm)
  rw [MarkedEmbedding.smul_left_injective (h1.trans (one_smul _ e).symm), one_smul] at h2
  exact h2.symm

/-- Property. The automorphisms of every object of the modular groupoid form the mapping class
group, on every surface, as the source says. -/
theorem nonempty_aut_mulEquiv (a : modularGroupoid G p cusp ι) :
    Nonempty (Aut a ≃* MappingClassGroup G C) := by
  obtain ⟨T, rfl⟩ := exists_modularClass_eq a
  obtain ⟨e, -⟩ := MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
  exact ⟨e.autEquiv.symm⟩

/-- Property. The mapping class group is the group of the symmetries of the Farey set modulo those
that act as an element of the fundamental group. -/
theorem mk_eq_mk_iff {φ ψ : orderNormalizer G C} :
    (φ : MappingClassGroup G C) = ψ ↔
      ∃ g : G, ∀ x : C, (φ : Equiv.Perm C) x = g • (ψ : Equiv.Perm C) x :=
  mappingClass_eq_iff

/-- Property. The automorphisms of the type of a triangulation `T`, on every surface: sending a
symmetry `φ` of the Farey set to a class of the pair of `T` and its image under `φ` is onto, carries
products to composites, and carries exactly the symmetries that act as an element of the fundamental
group to the identity. -/
theorem exists_end_modularClass (T : IdealTriangulation G p cusp ι) :
    ∃ F : orderNormalizer G C → (T.modularClass ⟶ T.modularClass),
      Function.Surjective F ∧ (∀ φ ψ, F (φ * ψ) = F φ ≫ F ψ) ∧
      (∀ φ, F φ = 𝟙 T.modularClass ↔ ∃ g : G, ∀ x : C, (φ : Equiv.Perm C) x = g • x) ∧
      ∀ φ, T.IsModularHom (IdealTriangulation.map φ T) (F φ) := by
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
  refine ⟨fun φ => e.hom ((φ : MappingClassGroup G C) • e), fun f => ?_,
    fun φ ψ => (e.hom_smul_comp_hom_smul φ ψ).symm, fun φ => ?_, fun φ =>
      ⟨e, (φ : MappingClassGroup G C) • e, he, congrArg (IdealTriangulation.map φ) he, rfl⟩⟩
  · obtain ⟨e', rfl⟩ := e.exists_eq_hom f
    obtain ⟨φ, rfl⟩ := e.exists_smul_eq e'
    induction φ using QuotientGroup.induction_on with
    | _ φ => exact ⟨φ, rfl⟩
  · have h1 : 𝟙 T.modularClass = e.hom ((1 : MappingClassGroup G C) • e) := by
      rw [one_smul, e.hom_self]
    rw [h1]
    exact e.hom_smul_injective.eq_iff.trans mappingClass_eq_iff

/-- Property. The choice of a fixed copy of every graph is harmless.  Let `s a` be any
triangulation of every combinatorial type `a`, and record an embedding of the graph of type `a` by
the mapping class that carries `s a` to its image.  The classes of the pairs `(φ, ψ)` of such
embeddings of the graphs of types `a` and `b` under the diagonal action are the morphisms from `a`
to `b`, with the same composition. -/
theorem exists_hom_of_forall_modularClass_eq
    (s : modularGroupoid G p cusp ι → IdealTriangulation G p cusp ι)
    (hs : ∀ a, (s a).modularClass = a) :
    ∃ F : ∀ a b : modularGroupoid G p cusp ι,
        MappingClassGroup G C → MappingClassGroup G C → (a ⟶ b),
      (∀ a b f, ∃ φ ψ, F a b φ ψ = f) ∧
      (∀ a b φ ψ φ' ψ', F a b φ ψ = F a b φ' ψ' ↔ ∃ χ, χ * φ = φ' ∧ χ * ψ = ψ') ∧
      (∀ a b φ ψ, (φ • s a).IsModularHom (ψ • s b) (F a b φ ψ)) ∧
      (∀ a φ, F a a φ φ = 𝟙 a) ∧
      ∀ a b c φ ψ χ, F a b φ ψ ≫ F b c ψ χ = F a c φ χ := by
  choose e he using fun a => MarkedEmbedding.exists_image_eq (hs a)
  refine ⟨fun a b φ ψ => (φ • e a).hom (ψ • e b), fun a b f => ?_, fun a b φ ψ φ' ψ' => ?_,
    fun a b φ ψ => ⟨φ • e a, ψ • e b, congrArg (φ • ·) (he a), congrArg (ψ • ·) (he b), rfl⟩,
    fun a φ => (φ • e a).hom_self, fun a b c φ ψ χ => MarkedEmbedding.hom_comp_hom _ _ _⟩
  · obtain ⟨e', rfl⟩ := (e a).exists_eq_hom f
    obtain ⟨ψ, rfl⟩ := (e b).exists_smul_eq e'
    exact ⟨1, ψ, congrArg (fun x : MarkedEmbedding a => x.hom (ψ • e b)) (one_smul _ (e a))⟩
  · refine MarkedEmbedding.hom_eq_hom_iff.trans (exists_congr fun χ => ?_)
    rw [← mul_smul, ← mul_smul]
    exact and_congr ⟨MarkedEmbedding.smul_left_injective, fun h => by rw [h]⟩
      ⟨MarkedEmbedding.smul_left_injective, fun h => by rw [h]⟩

/-- Property. Every pair of triangulations has a class, a morphism from the type of the first to the
type of the second. -/
theorem exists_isModularHom_pair (T T' : IdealTriangulation G p cusp ι) :
    ∃ f : T.modularClass ⟶ T'.modularClass, T.IsModularHom T' f :=
  exists_isModularHom T T'

/-- Property. Any two objects of the modular groupoid are joined by a morphism, as the source
requires of a groupoid. -/
theorem nonempty_hom (a b : modularGroupoid G p cusp ι) : Nonempty (a ⟶ b) := by
  obtain ⟨T, rfl⟩ := exists_modularClass_eq a
  obtain ⟨T', rfl⟩ := exists_modularClass_eq b
  obtain ⟨f, -⟩ := exists_isModularHom T T'
  exact ⟨f⟩

/-- Property. On every surface but the torus with one puncture a pair of triangulations has exactly
one class. -/
theorem existsUnique_isModularHom (h : ¬ (Nat.card ι = 3 ∧ MulAction.IsPretransitive G C))
    (T T' : IdealTriangulation G p cusp ι) :
    ∃! f : T.modularClass ⟶ T'.modularClass, T.IsModularHom T' f := by
  obtain ⟨f, hf⟩ := exists_isModularHom T T'
  exact ⟨f, hf, fun f' hf' => hf'.unique_of_not_torus h hf⟩

/-- Property. The identity of the type of `T` is a class of the pair `(T, T)`. -/
theorem isModularHom_id_self (T : IdealTriangulation G p cusp ι) :
    T.IsModularHom T (𝟙 T.modularClass) :=
  isModularHom_id T

/-- Property. Only pairs `(T, T)` have an identity as a class. -/
theorem eq_of_isModularHom_id (h : T.IsModularHom T' (𝟙 a)) : T = T' :=
  h.eq_of_id

/-- Property. A class of `(T, T')` followed by a class of `(T', T'')` is a class of `(T, T'')`. -/
theorem isModularHom_comp {f : a ⟶ b} {g : b ⟶ c} (hf : T.IsModularHom T' f)
    (hg : T'.IsModularHom T'' g) : T.IsModularHom T'' (f ≫ g) :=
  hf.comp hg

/-- Property. The inverse of a class of `(T, T')` is a class of `(T', T)`. -/
theorem isModularHom_inv {f : a ⟶ b} (hf : T.IsModularHom T' f) :
    T'.IsModularHom T (Groupoid.inv f) :=
  hf.inv

/-- Property. A class of `(T, T')` goes from the type of `T` to the type of `T'`. -/
theorem modularClass_eq_of_isModularHom {f : a ⟶ b} (hf : T.IsModularHom T' f) :
    T.modularClass = a ∧ T'.modularClass = b :=
  hf.modularClass_eq

/-- Property. The pairs of triangulations with a given class are the translates of one of them by
the mapping classes. -/
theorem isModularHom_iff_exists_smul {f : a ⟶ b} (hf : T.IsModularHom T' f) :
    T₁.IsModularHom T₁' f ↔ ∃ φ : orderNormalizer G C, φ • T = T₁ ∧ φ • T' = T₁' :=
  hf.iff_exists_smul

/-- Property. Every morphism of the modular groupoid is a class of a pair of triangulations. -/
theorem exists_isModularHom_hom (f : a ⟶ b) :
    ∃ T T' : IdealTriangulation G p cusp ι, T.IsModularHom T' f :=
  exists_isModularHom_of_hom f

/-- Property. All triangulations of a surface are fixed by the same symmetries of the Farey set: any
two triangulations are joined by a chain of flips followed by a re-indexing, and neither a flip nor
a re-indexing changes the symmetries that fix a triangulation. -/
theorem map_eq_self_iff_map_eq_self (T T' : IdealTriangulation G p cusp ι)
    (φ : orderNormalizer G C) :
    IdealTriangulation.map φ T = T ↔ IdealTriangulation.map φ T' = T' :=
  smul_eq_iff_smul_eq T T' φ

/-- Property. A symmetry of the Farey set that acts on the cusps as an element of the
fundamental group fixes every triangulation. -/
theorem smul_eq_self_of_forall_apply_eq_smul {φ : orderNormalizer G C} {g : G}
    (h : ∀ x : C, (φ : Equiv.Perm C) x = g • x)
    (T : IdealTriangulation G p cusp ι) : φ • T = T :=
  smul_eq_of_mem_deckSymmetries (mem_deckSymmetries.2 ⟨g, h⟩) T

/-- Property. The mapping classes act freely on the triangulations of every surface but the torus
with one puncture: a symmetry of the Farey set fixes a triangulation exactly when it acts on the
cusps as an element of the fundamental group, unless the triangulation has three edges and all cusps
are lifts of one puncture. -/
theorem map_eq_self_iff_exists_smul (T : IdealTriangulation G p cusp ι)
    (h : ¬ (Nat.card ι = 3 ∧ MulAction.IsPretransitive G C)) (φ : orderNormalizer G C) :
    IdealTriangulation.map φ T = T ↔ ∃ g : G, ∀ x : C, (φ : Equiv.Perm C) x = g • x :=
  ⟨fun hφ => mem_deckSymmetries.1 ((mem_deckSymmetries_or_of_smul_eq hφ).resolve_right h),
    fun ⟨_, hg⟩ => smul_eq_self_of_forall_apply_eq_smul hg T⟩

/-- Property. The source fixes one numeration of the edges for each combinatorial type, where every
numeration is admitted here.  Let `O` be a set of objects that contains, for every triangulation,
the type of one of its renumberings.  Then the inclusion of the full subgroupoid on the objects of
`O` is an equivalence of categories: the groupoid on one numeration for each type has the same
morphisms between its objects, hence the same automorphism groups, and every object of the modular
groupoid is isomorphic to one of its objects. -/
theorem isEquivalence_ι_of_forall_exists_reindex (O : Set (modularGroupoid G p cusp ι))
    (hO : ∀ T : IdealTriangulation G p cusp ι, ∃ σ : Equiv.Perm ι, (T.reindex σ).modularClass ∈ O) :
    (ObjectProperty.ι fun a : modularGroupoid G p cusp ι => a ∈ O).IsEquivalence := by
  have : (ObjectProperty.ι fun a : modularGroupoid G p cusp ι => a ∈ O).EssSurj :=
    ⟨fun b => by
      obtain ⟨T, rfl⟩ := exists_modularClass_eq b
      obtain ⟨σ, hσ⟩ := hO T
      obtain ⟨f⟩ := nonempty_hom (T.reindex σ).modularClass T.modularClass
      exact ⟨⟨_, hσ⟩, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩⟩
  exact { }

/-- Property. Flips and re-indexings generate the modular groupoid, as the flips and the graph
symmetries generate the source's: the subgroupoid generated by the classes of the pairs of a flip
and by the classes of the pairs of a triangulation and a re-indexing of it is the whole groupoid. -/
theorem generated_isFlip_reindex_eq_top :
    Subgroupoid.generated (fun a b : modularGroupoid G p cusp ι =>
      {f : a ⟶ b | ∃ T T' : IdealTriangulation G p cusp ι, T.IsModularHom T' f ∧
        ((∃ i, T.IsFlip T' i) ∨ ∃ α : Equiv.Perm ι, T' = T.reindex α)}) = ⊤ := by
  rw [eq_top_iff, Subgroupoid.le_iff]
  intro a b f _
  obtain ⟨T, T', hf⟩ := exists_isModularHom_of_hom f
  have := T.isFareyAction
  have := T.finite_index
  have key : ∀ U U' : IdealTriangulation G p cusp ι,
      Relation.ReflTransGen (fun U U' : IdealTriangulation G p cusp ι => ∃ i, U.IsFlip U' i) U U' →
      ∃ g : U.modularClass ⟶ U'.modularClass, U.IsModularHom U' g ∧
        g ∈ (Subgroupoid.generated (fun a b : modularGroupoid G p cusp ι =>
          {f : a ⟶ b | ∃ T T' : IdealTriangulation G p cusp ι, T.IsModularHom T' f ∧
            ((∃ i, T.IsFlip T' i) ∨ ∃ α : Equiv.Perm ι, T' = T.reindex α)})).arrows _ _ := by
    intro U U' h
    induction h with
    | refl =>
      exact ⟨𝟙 _, isModularHom_id U, Subgroupoid.subset_generated _ _ _
        ⟨U, U, isModularHom_id U, Or.inr ⟨1, (reindex_one U).symm⟩⟩⟩
    | @tail V W _ h2 ih =>
      obtain ⟨g₁, hg₁, hmem⟩ := ih
      obtain ⟨i, hi⟩ := h2
      obtain ⟨g₂, hg₂⟩ := exists_isModularHom V W
      exact ⟨g₁ ≫ g₂, hg₁.comp hg₂, Subgroupoid.mul _ hmem
        (Subgroupoid.subset_generated _ _ _ ⟨V, W, hg₂, Or.inl ⟨i, hi⟩⟩)⟩
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T'
  obtain ⟨k, hk, hmem⟩ := key _ _ hα
  obtain ⟨rfl, rfl⟩ := hf.modularClass_eq
  rw [show f = k ≫ Groupoid.inv k ≫ f by
    rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]]
  refine Subgroupoid.mul _ hmem (Subgroupoid.subset_generated _ _ _
    ⟨T'.reindex α, T', hk.inv.comp hf, Or.inr ⟨α⁻¹, ?_⟩⟩)
  rw [reindex_reindex, mul_inv_cancel, reindex_one]

/-- Value. The mapping class group of the square has four elements, the rotations. -/
theorem card_mappingClassGroup_square :
    Nat.card (MappingClassGroup (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) = 4 := by
  have h : deckSymmetries (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun φ hφ => ?_
    obtain ⟨g, hg⟩ := mem_deckSymmetries.1 hφ
    exact Subtype.ext (Equiv.ext fun x => (hg x).trans (bot_smul_eq g x))
  exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq h).trans
    QuotientGroup.quotientBot).toEquiv).trans card_orderNormalizer_square

/-- Value. The graph dual to a triangulation of the square has exactly four marked embeddings, one
for each rotation of the square. -/
theorem card_markedEmbedding_square :
    Nat.card (MarkedEmbedding (square true).modularClass) = 4 := by
  obtain ⟨F, -⟩ := exists_equiv_markedEmbedding (T := square true) rfl
  exact (Nat.card_congr F).symm.trans card_mappingClassGroup_square

/-- Value. The type of a triangulation of the square has exactly four automorphisms, one for
each rotation of the square. -/
theorem card_end_square :
    Nat.card ((square true).modularClass ⟶ (square true).modularClass) = 4 := by
  obtain ⟨e⟩ := nonempty_aut_mulEquiv (square true).modularClass
  exact (Nat.card_congr ((Groupoid.isoEquivHom _ _).symm.trans e.toEquiv)).trans
    card_mappingClassGroup_square

/-- Example. The flip of the diagonal of the square is a morphism of the modular groupoid, from
the type of one triangulation to the type of the other. -/
theorem exists_isModularHom_square :
    ∃ f : (square true).modularClass ⟶ (square false).modularClass,
      (square true).IsModularHom (square false) f :=
  exists_isModularHom _ _

/-- Non-example. The pair of the two triangulations of the square is not in an identity. -/
theorem not_isModularHom_square_id :
    ¬ (square true).IsModularHom (square false) (𝟙 (square true).modularClass) :=
  fun h => square_true_ne_false h.eq_of_id

/-- Value. Up to the indexing of the edges, the triangulations of the square have one
combinatorial type: every triangulation of the square has, after a re-indexing of its edges, the
type of the triangulation `square true`. -/
theorem exists_modularClass_reindex_eq_square
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) :
    ∃ σ : Equiv.Perm (Fin 5), (T.reindex σ).modularClass = (square true).modularClass := by
  have hside : ∀ a b : Fin 4, b = a + 1 ∨ a = b + 1 → T.IsEdge s(a, b) := by
    rintro a b (rfl | rfl)
    · exact isSome_label_side_square T a
    · exact T.isEdge_comm.mp (isSome_label_side_square T b)
  have hpair : ∀ a b : Fin 4, a ≠ b →
      (b = a + 1 ∨ a = b + 1) ∨ s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 3) := by decide
  have key : ∃ d : Bool, ∀ s, T.IsEdge s ↔ (square d).IsEdge s := by
    by_cases h02 : T.IsEdge s(0, 2)
    · have h13 : ¬ T.IsEdge s(1, 3) := fun h =>
        h02.not_crosses h (by rw [crosses_iff]; simp [Fin.sbtw_iff])
      refine ⟨true, fun s => ?_⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hsq : (square true).IsEdge s(a, b) ↔
            (b = a + 1 ∨ a = b + 1) ∨ s(a, b) = s(0, 2) :=
          (by decide : ∀ a b : Fin 4, (squareLabel true a b).isSome = true ↔
            (b = a + 1 ∨ a = b + 1) ∨ s(a, b) = s(0, 2)) a b
        rw [hsq]
        constructor
        · intro h
          rcases hpair a b h.ne with h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr h1
          · exact absurd (h1 ▸ h) h13
        · rintro (h | h)
          · exact hside a b h
          · exact h ▸ h02
    · have h13 : T.IsEdge s(1, 3) := by
        obtain ⟨u, v, huv, hu, hv⟩ := T.exists_isEdge_crosses (x := 0) (y := 2) (by decide) h02
        rw [Fin.sbtw_iff] at hu hv
        have hu' : u = 1 :=
          (by decide : ∀ u : Fin 4, 0 < u ∧ u < 2 ∨ u < 2 ∧ 2 < 0 ∨ 2 < 0 ∧ 0 < u → u = 1) u hu
        have hv' : v = 3 :=
          (by decide : ∀ v : Fin 4, 2 < v ∧ v < 0 ∨ v < 0 ∧ 0 < 2 ∨ 0 < 2 ∧ 2 < v → v = 3) v hv
        rwa [hu', hv'] at huv
      refine ⟨false, fun s => ?_⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hsq : (square false).IsEdge s(a, b) ↔
            (b = a + 1 ∨ a = b + 1) ∨ s(a, b) = s(1, 3) :=
          (by decide : ∀ a b : Fin 4, (squareLabel false a b).isSome = true ↔
            (b = a + 1 ∨ a = b + 1) ∨ s(a, b) = s(1, 3)) a b
        rw [hsq]
        constructor
        · intro h
          rcases hpair a b h.ne with h1 | h1 | h1
          · exact Or.inl h1
          · exact absurd (h1 ▸ h) h02
          · exact Or.inr h1
        · rintro (h | h)
          · exact hside a b h
          · exact h ▸ h13
  obtain ⟨d, hd⟩ := key
  obtain ⟨α, hα⟩ := exists_reindex_of_isEdge_iff hd
  cases d with
  | true => exact ⟨α⁻¹, by rw [hα, reindex_reindex, mul_inv_cancel, reindex_one]⟩
  | false =>
    obtain ⟨σ₀, hσ₀⟩ := exists_modularClass_square_eq_reindex
    exact ⟨α⁻¹ * σ₀, by rw [hα, reindex_reindex, ← mul_assoc, mul_inv_cancel, one_mul, hσ₀]⟩

/-- Value. The source's modular groupoid of the square.  With one indexing fixed for the one
combinatorial type, its only object is the type of the triangulation `square true`, with four
automorphisms; the inclusion of the full subgroupoid on this object into the modular groupoid
with all indexings is an equivalence of categories. -/
theorem isEquivalence_ι_square :
    (ObjectProperty.ι fun a :
        modularGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 4)))
          (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
          (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) (Fin 5) =>
      a ∈ ({(square true).modularClass} : Set _)).IsEquivalence :=
  isEquivalence_ι_of_forall_exists_reindex _ exists_modularClass_reindex_eq_square

end Morphisms

/-! ### Relations between flips -/

section Relations

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- Property. One class can be chosen for every pair of triangulations so that the classes compose
as in the source, `|T, T'| ≫ |T', T''| = |T, T''|`.  Two chains of flips with the same first and the
same last triangulation have then the same composite. -/
theorem exists_forall_isModularHom_comp :
    ∃ F : ∀ T T' : IdealTriangulation G p cusp ι, T.modularClass ⟶ T'.modularClass,
      (∀ T T' : IdealTriangulation G p cusp ι, T.IsModularHom T' (F T T')) ∧
        (∀ T : IdealTriangulation G p cusp ι, F T T = 𝟙 T.modularClass) ∧
        ∀ T T' T'' : IdealTriangulation G p cusp ι, F T T' ≫ F T' T'' = F T T'' :=
  exists_forall_isModularHom

/-- Example. Every flip of a diagonal of the pentagon is a morphism of the modular groupoid:
the flip of the diagonal from `v` to `v + 2` in the triangulation by the two diagonals from `v`
leads to the triangulation by the two diagonals from `v + 3`. -/
theorem pentagon_exists_isModularHom (v : Fin 5) (b : Bool) :
    (pentagon v b).IsFlip (pentagon (v + 3) (!b)) (if b then 5 else 6) ∧
      ∃ f : (pentagon v b).modularClass ⟶ (pentagon (v + 3) (!b)).modularClass,
        (pentagon v b).IsModularHom (pentagon (v + 3) (!b)) f :=
  ⟨pentagon_isFlip v b, exists_isModularHom _ _⟩

/-- Value. The pentagon relation in the modular groupoid of the pentagon.  Five successive
flips, alternately in the diagonals of index `5` and `6`, lead from the triangulation by the
two diagonals from the vertex `v` through those from `v + 3`, `v + 1`, `v + 4` and `v + 2` back
to the diagonals from `v`, with the indices `5` and `6` exchanged.  The classes of the first
four flips, followed by the class of the fifth flip with the two indices exchanged back,
compose to an identity. -/
theorem pentagon_isModularHom_comp (v : Fin 5)
    {a₁ a₂ a₃ a₄ :
      modularGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 5)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7)}
    {f₁ : (pentagon v true).modularClass ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃} {f₄ : a₃ ⟶ a₄}
    {f₅ : a₄ ⟶ (pentagon v true).modularClass}
    (h₁ : (pentagon v true).IsModularHom (pentagon (v + 3) false) f₁)
    (h₂ : (pentagon (v + 3) false).IsModularHom (pentagon (v + 1) true) f₂)
    (h₃ : (pentagon (v + 1) true).IsModularHom (pentagon (v + 4) false) f₃)
    (h₄ : (pentagon (v + 4) false).IsModularHom (pentagon (v + 2) true) f₄)
    (h₅ : (pentagon (v + 2) true).IsModularHom
      ((pentagon v false).reindex (Equiv.swap 5 6)) f₅) :
    f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = 𝟙 (pentagon v true).modularClass := by
  rw [pentagon_reindex_swap v false] at h₅
  exact (h₁.comp (h₂.comp (h₃.comp (h₄.comp h₅)))).unique_of_not_torus
    (fun h => by simpa using h.1) (isModularHom_id _)

/-- The labelling of the hexagon that is cut into two squares by the diagonal from `0` to `3`, of
index `7`.  The diagonal of index `6` goes from `0` to `2` or from `1` to `3`, that of index `8`
from `0` to `4` or from `3` to `5`. -/
def twoSquaresLabel (b c : Bool) (x y : Fin 6) : Option (Fin 9) :=
  if y = x + 1 then some (Fin.castLE (by decide) x)
  else if x = y + 1 then some (Fin.castLE (by decide) y)
  else if s(x, y) = s(0, 3) then some 7
  else if s(x, y) = (if b then s(0, 2) else s(1, 3)) then some 6
  else if s(x, y) = (if c then s(0, 4) else s(3, 5)) then some 8
  else none

/-- The hexagon that is cut into two squares, each with one of its two diagonals. -/
noncomputable def twoSquares (b c : Bool) :
    ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9) :=
  ofPolygon 6 (twoSquaresLabel b c) (by revert b c; decide) (by revert b c; decide)
    (by revert b c; decide) (by revert b c; decide) (by revert b c; decide)
    (by revert b c; decide) ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- Example. The flips of the diagonals of the two squares of the hexagon. -/
theorem twoSquares_isFlip (b c : Bool) :
    (twoSquares b c).IsFlip (twoSquares (!b) c) 6 ∧
      (twoSquares b c).IsFlip (twoSquares b (!c)) 8 := by
  have h (b c : Bool) (x y : Fin 6) :
    (twoSquares b c).label s(x, y) = twoSquaresLabel b c x y := rfl
  constructor
  · refine isFlip_of_label (a := if b then 0 else 1) (b := if b then 2 else 3) ?_ ?_
    · rw [h, h]
      revert b c
      decide
    · intro x y j hj
      rw [h, h]
      revert b c x y j
      decide
  · refine isFlip_of_label (a := if c then 0 else 3) (b := if c then 4 else 5) ?_ ?_
    · rw [h, h]
      revert b c
      decide
    · intro x y j hj
      rw [h, h]
      revert b c x y j
      decide

/-- Value. Flips of diagonals without a common triangle commute in the modular groupoid: in the
hexagon, the diagonals of the two squares may be flipped in either order. -/
theorem twoSquares_isModularHom_comp (b c : Bool)
    {a₁ a₂ :
      modularGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 6)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 6))) (Fin 6) (Fin 9)) (Fin 9)}
    {f₁ : (twoSquares b c).modularClass ⟶ a₁} {f₂ : a₁ ⟶ (twoSquares (!b) (!c)).modularClass}
    {g₁ : (twoSquares b c).modularClass ⟶ a₂} {g₂ : a₂ ⟶ (twoSquares (!b) (!c)).modularClass}
    (h₁ : (twoSquares b c).IsModularHom (twoSquares (!b) c) f₁)
    (h₂ : (twoSquares (!b) c).IsModularHom (twoSquares (!b) (!c)) f₂)
    (k₁ : (twoSquares b c).IsModularHom (twoSquares b (!c)) g₁)
    (k₂ : (twoSquares b (!c)).IsModularHom (twoSquares (!b) (!c)) g₂) :
    f₁ ≫ f₂ = g₁ ≫ g₂ :=
  (h₁.comp h₂).unique_of_not_torus (fun h => by simpa using h.1) (k₁.comp k₂)

end Relations

/-! ### A punctured surface

The cusps of the upper half plane, the rational numbers with a point at infinity in their
cyclic order, with the action of a subgroup of the modular group without elements of finite
order, are the Farey set of the surface uniformised by this subgroup.  The examples are the
modular curves of level `N + 3`, whose fundamental group is the principal congruence subgroup,
the sphere with three punctures with its Farey triangulation
`FareySet.Modular.thricePuncturedSphere`, whose three edges join the three punctures, and the
torus with one puncture with its Farey triangulation `FareySet.Modular.puncturedTorus`, whose
fundamental group is the commutator subgroup of the modular group. -/

section Punctured

open Modular

open scoped MatrixGroups

/-- Example. Every matrix of the modular group acts on the cusps by a symmetry of the Farey set
of the modular curve of level `N + 3`: the principal congruence subgroup is normal in the
modular group, so the matrix normalises its action. -/
theorem toPerm_mem_orderNormalizer_Gamma (N : ℕ) (g : SL(2, ℤ)) :
    MulAction.toPerm g ∈ orderNormalizer (CongruenceSubgroup.Gamma (N + 3)) Cusp :=
  haveI := CongruenceSubgroup.Gamma_normal (N + 3)
  toPerm_mem_orderNormalizer_of_normal _ g

/-- Example. Every matrix of the modular group acts on the cusps by a symmetry of the Farey set
of the sphere with three punctures. -/
theorem toPerm_mem_orderNormalizer_sphere (g : SL(2, ℤ)) :
    MulAction.toPerm g ∈ orderNormalizer sanov Cusp :=
  toPerm_mem_orderNormalizer_sanov g

/-- Non-example. The doubling `x ↦ 2 * x` of the cusps, which fixes the cusp at infinity,
preserves the cyclic order, but it is not a symmetry of the Farey set of the modular curve of
level `N + 3`: it does not normalise the action of the fundamental group. -/
theorem double_not_mem_orderNormalizer (N : ℕ) :
    (∀ a b c : Cusp, btw (double a) (double b) (double c) ↔ btw a b c) ∧
      double ∉ orderNormalizer (CongruenceSubgroup.Gamma (N + 3)) Cusp :=
  ⟨btw_double_iff, double_not_mem_orderNormalizer_Gamma N⟩

/-- Value. On the sphere with three punctures, the translation by `1` is a lift of the
half-twist that exchanges two punctures: the image of the Farey triangulation is the Farey
triangulation with the indices `1` and `2` of its edges exchanged. -/
theorem map_shift_thricePuncturedSphere (h : MulAction.toPerm shift ∈ orderNormalizer sanov Cusp) :
    IdealTriangulation.map ⟨MulAction.toPerm shift, h⟩ thricePuncturedSphere =
      thricePuncturedSphere.reindex (Equiv.swap 1 2) :=
  shift_smul_thricePuncturedSphere h

/-- Example. A deck transformation other than the identity, the translation by `2` of the
cusps of the sphere with three punctures, is a symmetry other than the identity that fixes
every triangulation: the symmetries act through the mapping class group, and not freely. -/
theorem exists_ne_one_forall_map_eq :
    ∃ φ : orderNormalizer sanov Cusp, φ ≠ 1 ∧
      ∀ T : ModelTriangulation sanov Cusp (Fin 3), IdealTriangulation.map φ T = T :=
  ⟨smulPerm (⟨translation, translation_mem⟩ : sanov), smulPerm_translation_ne_one,
    fun T => smulPerm_smul _ T⟩

/-- Value. On the sphere with three punctures, the six indexings of the three edges of the
Farey triangulation give six different triangulations of one combinatorial type: the mapping
classes of the sphere permute its three punctures, and with them the three edges, in all
ways. -/
theorem modularClass_thricePuncturedSphere_reindex (σ : Equiv.Perm (Fin 3)) :
    (thricePuncturedSphere.reindex σ).modularClass = thricePuncturedSphere.modularClass ∧
      (thricePuncturedSphere.reindex σ = thricePuncturedSphere → σ = 1) :=
  ⟨modularClass_thricePuncturedSphere_reindex_eq σ, fun h =>
    reindex_left_injective _ (h.trans (reindex_one _).symm)⟩

/-- Non-example. On the sphere with three punctures, the triangulation obtained from the Farey
triangulation by the flip in the edge of index `0` has another combinatorial type, whatever the
indexing of its edges: its new edge joins a puncture to itself, and a symmetry of the Farey set
maps lifts of one puncture to lifts of one puncture. -/
theorem modularClass_reindex_ne_of_isFlip_thricePuncturedSphere
    (T' : ModelTriangulation sanov Cusp (Fin 3)) (h : thricePuncturedSphere.IsFlip T' 0)
    (σ : Equiv.Perm (Fin 3)) :
    (T'.reindex σ).modularClass ≠ thricePuncturedSphere.modularClass :=
  modularClass_reindex_ne_of_isFlip h σ

/-- Example. On the sphere with three punctures, the flip of the Farey triangulation in its
edge of index `0` is a morphism of the modular groupoid, between two different objects. -/
theorem exists_isModularHom_thricePuncturedSphere :
    ∃ (T' : ModelTriangulation sanov Cusp (Fin 3))
      (f : thricePuncturedSphere.modularClass ⟶ T'.modularClass),
      thricePuncturedSphere.IsFlip T' 0 ∧ thricePuncturedSphere.IsModularHom T' f ∧
        T'.modularClass ≠ thricePuncturedSphere.modularClass := by
  obtain ⟨T', hT', -⟩ := exists_isFlip_thricePuncturedSphere
  obtain ⟨f, hf⟩ := exists_isModularHom thricePuncturedSphere T'
  have hne := modularClass_reindex_ne_of_isFlip hT' 1
  rw [reindex_one] at hne
  exact ⟨T', f, hT', hf, hne⟩

/-- Value. On the sphere with three punctures, the symmetries of the Farey set that fix the
Farey triangulation, with its indexed edges, are exactly those that act on the cusps as an
element of the fundamental group: the mapping classes of the sphere, the symmetries modulo the
fundamental group, act freely on this triangulation. -/
theorem map_thricePuncturedSphere_eq_iff (φ : orderNormalizer sanov Cusp) :
    IdealTriangulation.map φ thricePuncturedSphere = thricePuncturedSphere ↔
      ∃ g ∈ sanov, ∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • x := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_eq_smulPerm_of_smul_thricePuncturedSphere φ h
    exact ⟨g, g.2, fun x => by rw [hg]; rfl⟩
  · rintro ⟨g, hg, h⟩
    exact smul_eq_self_of_forall_apply_eq_smul (g := (⟨g, hg⟩ : sanov)) h _

/-- Value. On the sphere with three punctures, the permutations of the three indices give six
automorphisms of the type of the Farey triangulation: the classes of the pairs of the Farey
triangulation and the Farey triangulation re-indexed.  They are different for different
permutations and compose as the permutations; they are given by the six mapping classes of the
sphere, which permute its three punctures in all ways. -/
theorem exists_injective_end_thricePuncturedSphere :
    ∃ F : Equiv.Perm (Fin 3) →
        (thricePuncturedSphere.modularClass ⟶ thricePuncturedSphere.modularClass),
      Function.Injective F ∧
        (∀ σ, thricePuncturedSphere.IsModularHom (thricePuncturedSphere.reindex σ) (F σ)) ∧
        ∀ σ τ, F (σ * τ) = F σ ≫ F τ :=
  exists_injective_end_of_forall_reindex
    (fun φ hφ => by
      obtain ⟨g, hg, h⟩ := (map_thricePuncturedSphere_eq_iff φ).1 hφ
      exact mem_deckSymmetries.2 ⟨⟨g, hg⟩, h⟩)
    modularClass_thricePuncturedSphere_reindex_eq

/-- Value. On the sphere with three punctures, the mapping classes act freely on the
triangulations, as the source says of its surfaces: a symmetry of the Farey set fixes a
triangulation, whichever it is, exactly when it acts on the cusps as an element of the
fundamental group. -/
theorem map_eq_self_iff_of_sphere (U : ModelTriangulation sanov Cusp (Fin 3))
    (φ : orderNormalizer sanov Cusp) :
    IdealTriangulation.map φ U = U ↔ ∃ g ∈ sanov, ∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • x :=
  (smul_eq_iff_smul_eq U thricePuncturedSphere φ).trans (map_thricePuncturedSphere_eq_iff φ)

/-- Value. The symmetries of the Farey set of the sphere with three punctures are exactly the
actions of the matrices of the modular group on the cusps: its mapping class group is the
modular group modulo the fundamental group and the sign. -/
theorem mem_orderNormalizer_sanov_iff (φ : Equiv.Perm Cusp) :
    φ ∈ orderNormalizer sanov Cusp ↔ ∃ g : SL(2, ℤ), ∀ x : Cusp, φ x = g • x := by
  constructor
  · intro h
    exact exists_forall_apply_eq_smul ⟨φ, h⟩
  · rintro ⟨g, hg⟩
    have e : φ = MulAction.toPerm g := Equiv.ext hg
    rw [e]
    exact toPerm_mem_orderNormalizer_sanov g

/-- Value. Every symmetry of the Farey set of the sphere with three punctures carries the Farey
triangulation to itself with its three edges re-indexed: up to the indexing of the edges, the
Farey triangulation is fixed by all mapping classes. -/
theorem exists_map_thricePuncturedSphere_eq_reindex (φ : orderNormalizer sanov Cusp) :
    ∃ σ : Equiv.Perm (Fin 3),
      IdealTriangulation.map φ thricePuncturedSphere = thricePuncturedSphere.reindex σ :=
  exists_smul_thricePuncturedSphere_eq_reindex_of_mem φ

/-- Value. Every object of the modular groupoid of the sphere with three punctures has exactly
six automorphisms: the mapping class group of the sphere, which permutes the three punctures
in all ways. -/
theorem card_end_of_sphere
    (a : modularGroupoid sanov (modelProj sanov Cusp (Fin 3)) (modelCusp sanov Cusp (Fin 3))
      (Fin 3)) :
    Nat.card (a ⟶ a) = 6 := by
  obtain ⟨F, hinj, hF, -⟩ := exists_injective_end_thricePuncturedSphere
  have hsurj : Function.Surjective F := by
    intro f
    obtain ⟨φ, hφ⟩ := exists_isModularHom_smul_of_end f
    obtain ⟨σ, hσ⟩ := exists_smul_thricePuncturedSphere_eq_reindex_of_mem φ
    rw [hσ] at hφ
    refine ⟨σ, (hF σ).unique (fun φ hφ => ?_) hφ⟩
    obtain ⟨g, hg, h⟩ := (map_thricePuncturedSphere_eq_iff φ).1 hφ
    exact mem_deckSymmetries.2 ⟨⟨g, hg⟩, h⟩
  obtain ⟨f⟩ := nonempty_hom thricePuncturedSphere.modularClass a
  rw [← Nat.card_congr (Groupoid.vertexGroupIsomOfMap f).toEquiv,
    ← Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Value. The mapping class group of the sphere with three punctures has six elements. -/
theorem card_mappingClassGroup_sphere : Nat.card (MappingClassGroup sanov Cusp) = 6 := by
  obtain ⟨e⟩ := nonempty_aut_mulEquiv thricePuncturedSphere.modularClass
  exact (Nat.card_congr (e.symm.toEquiv.trans (Groupoid.isoEquivHom _ _))).trans
    (card_end_of_sphere _)

/-- Example. Every matrix of the modular group acts on the cusps by a symmetry of the Farey set
of the torus with one puncture: its fundamental group, the commutator subgroup of the modular
group, is normal. -/
theorem toPerm_mem_orderNormalizer_torus (g : SL(2, ℤ)) :
    MulAction.toPerm g ∈ orderNormalizer torusGroup Cusp :=
  toPerm_mem_orderNormalizer_of_normal _ g

/-- Value. On the torus with one puncture the elliptic involution is a mapping class other than
the identity that fixes every triangulation with indexed edges: its lift `x ↦ -1 / x` to the
cusps, the rotation of order four, does not act as an element of the fundamental group, yet the
image of every triangulation under it is the triangulation itself.  The mapping classes of
this torus do not act freely on its triangulations. -/
theorem map_rotation_eq_self_of_torus
    (h : MulAction.toPerm rotation ∈ orderNormalizer torusGroup Cusp) :
    (¬ ∃ g : torusGroup, ∀ x : Cusp, rotation • x = g • x) ∧
      ∀ T : ModelTriangulation torusGroup Cusp (Fin 3),
        IdealTriangulation.map ⟨MulAction.toPerm rotation, h⟩ T = T :=
  ⟨not_exists_torusGroup_smul_eq_rotation, fun T =>
    (smul_eq_iff_smul_eq puncturedTorus T ⟨_, h⟩).mp (map_rotation_puncturedTorus h)⟩

/-- Value. On the torus with one puncture, a symmetry of the Farey set fixes a triangulation,
whichever it is, exactly when it acts on the cusps as an element of the fundamental group or as
the rotation of order four followed by such an element: the mapping classes that fix the
triangulations with indexed edges are the identity and the elliptic involution. -/
theorem map_eq_self_iff_of_torus (U : ModelTriangulation torusGroup Cusp (Fin 3))
    (φ : orderNormalizer torusGroup Cusp) :
    IdealTriangulation.map φ U = U ↔ ∃ g ∈ torusGroup,
      (∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • x) ∨
        ∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • rotation • x :=
  (smul_eq_iff_smul_eq U puncturedTorus φ).trans (smul_puncturedTorus_eq_iff φ)

/-- On the torus with one puncture there is a mapping class other than the identity, of order two,
that fixes every triangulation with indexed edges. -/
theorem exists_mappingClass_of_torus :
    ∃ ε : MappingClassGroup torusGroup Cusp, ε ≠ 1 ∧ ε * ε = 1 ∧
      ∀ U : ModelTriangulation torusGroup Cusp (Fin 3), ε • U = U := by
  have h := toPerm_mem_orderNormalizer_torus rotation
  obtain ⟨h1, h2⟩ := map_rotation_eq_self_of_torus h
  let ρ : orderNormalizer torusGroup Cusp := ⟨MulAction.toPerm rotation, h⟩
  refine ⟨ρ, fun h3 => h1 (mem_deckSymmetries.1 ((QuotientGroup.eq_one_iff ρ).1 h3)), ?_, h2⟩
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, mem_deckSymmetries]
  refine ⟨1, fun x => ?_⟩
  have h3 : rotation * rotation = -1 := by decide
  change rotation • rotation • x = (1 : torusGroup) • x
  rw [← mul_smul, h3, neg_smul_cusp, one_smul, one_smul]

/-- Value. On the torus with one puncture the elliptic involution is an automorphism other than the
identity of every object of the modular groupoid.  It is of order two, it commutes with all
automorphisms of the object, and since it fixes every triangulation `U` it is a class of the pair
`(U, U)`. -/
theorem exists_end_of_torus (U : ModelTriangulation torusGroup Cusp (Fin 3)) :
    ∃ f : U.modularClass ⟶ U.modularClass, U.IsModularHom U f ∧ f ≠ 𝟙 U.modularClass ∧
      f ≫ f = 𝟙 U.modularClass ∧ ∀ g : U.modularClass ⟶ U.modularClass, f ≫ g = g ≫ f := by
  obtain ⟨ε, h1, h2, h3⟩ := exists_mappingClass_of_torus
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq (a := U.modularClass) rfl
  have hid : 𝟙 U.modularClass = e.hom ((1 : MappingClassGroup torusGroup Cusp) • e) := by
    rw [one_smul, e.hom_self]
  refine ⟨e.hom (ε • e), ⟨e, ε • e, he, (congrArg (ε • ·) he).trans (h3 U), rfl⟩,
    fun h => h1 (e.hom_smul_injective (h.trans hid)), ?_, fun g => ?_⟩
  · rw [hid, ← h2]
    exact e.hom_smul_comp_hom_smul ε ε
  · obtain ⟨e', rfl⟩ := e.exists_eq_hom g
    obtain ⟨φ, rfl⟩ := e.exists_smul_eq e'
    exact (e.hom_smul_comp_hom_smul ε φ).trans
      ((congrArg (fun ψ => e.hom (ψ • e)) (commute_of_smul_eq (h3 U) φ).eq).trans
        (e.hom_smul_comp_hom_smul φ ε).symm)

/-- Value. On the torus with one puncture every triangulation is the image of exactly two marked
embeddings of the graph of its type, which differ by the elliptic involution. -/
theorem card_markedEmbedding_of_torus (T : ModelTriangulation torusGroup Cusp (Fin 3)) :
    Nat.card {e : MarkedEmbedding T.modularClass // e.image = T} = 2 := by
  obtain ⟨ε, h1, -, h3⟩ := exists_mappingClass_of_torus
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
  refine Nat.card_eq_two_iff.2 ⟨⟨e, he⟩, ⟨ε • e, (congrArg (ε • ·) he).trans (h3 T)⟩,
    fun h => h1 (MarkedEmbedding.smul_left_injective
      ((congrArg Subtype.val h).symm.trans (one_smul _ e).symm)), ?_⟩
  refine Set.eq_univ_of_forall fun ⟨e', he'⟩ => ?_
  obtain ⟨φ, rfl⟩ := e.exists_smul_eq e'
  have h4 : φ • T = T := (congrArg (φ • ·) he).symm.trans he'
  by_cases h5 : φ = 1
  · exact Or.inl (Subtype.ext ((congrArg (· • e) h5).trans (one_smul _ e)))
  · exact Or.inr (Subtype.ext (congrArg (· • e) (eq_of_smul_eq_of_ne_one h4 (h3 T) h5 h1)))

/-- Value. On the torus with one puncture every pair of triangulations has exactly two classes: a
marked embedding with a given image may be composed with the elliptic involution. -/
theorem card_isModularHom_of_torus (T T' : ModelTriangulation torusGroup Cusp (Fin 3)) :
    Nat.card {f : T.modularClass ⟶ T'.modularClass // T.IsModularHom T' f} = 2 := by
  obtain ⟨ε, h1, -, h3⟩ := exists_mappingClass_of_torus
  obtain ⟨e, he⟩ := MarkedEmbedding.exists_image_eq (a := T.modularClass) rfl
  obtain ⟨e', he'⟩ := MarkedEmbedding.exists_image_eq (a := T'.modularClass) rfl
  refine Nat.card_eq_two_iff.2 ⟨⟨e.hom e', e, e', he, he', rfl⟩,
    ⟨e.hom (ε • e'), e, ε • e', he, (congrArg (ε • ·) he').trans (h3 T'), rfl⟩, fun h => ?_, ?_⟩
  · obtain ⟨φ, h4, h5⟩ := MarkedEmbedding.hom_eq_hom_iff.1 (congrArg Subtype.val h)
    rw [MarkedEmbedding.smul_left_injective (h4.trans (one_smul _ e).symm)] at h5
    exact h1 (MarkedEmbedding.smul_left_injective h5).symm
  · refine Set.eq_univ_of_forall fun ⟨f, hf⟩ => ?_
    obtain ⟨e'', rfl⟩ := e.exists_eq_hom f
    obtain ⟨φ, rfl⟩ := e'.exists_smul_eq e''
    have h4 : φ • T' = T' := by
      have h5 : T.IsModularHom (φ • T') (e.hom (φ • e')) :=
        ⟨e, φ • e', he, congrArg (φ • ·) he', rfl⟩
      exact h5.eq_right hf
    by_cases h5 : φ = 1
    · exact Or.inl (Subtype.ext ((congrArg (fun ψ => e.hom (ψ • e')) h5).trans
        (congrArg e.hom (one_smul _ e'))))
    · exact Or.inr (Subtype.ext (congrArg (fun ψ => e.hom (ψ • e'))
        (eq_of_smul_eq_of_ne_one h4 (h3 T') h5 h1)))

end Punctured

end ModularSanity

end FareySet
