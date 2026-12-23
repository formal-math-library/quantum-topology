/-
Tests for admissible string-net labellings.
-/
import Canon.Lemmas.StringNet.UnitHomTriple
import Canon.StringNet.AdmissibleLabeling
import Canon.StringNet.StateSpace

/-!
# Tests for `StringNet.IsAdmissibleLabeling`

The orientation of the dual edges and the starting edge at a node are choices; the first tests
show how the notion depends on them.

* The same dual edge read in its two directions carries dual classes
  (`outwardLabel_flip`), and a labelling is the same thing as a function on the directed dual
  edges with this property (`existsUnique_outwardLabel_eq`).
* Reversing the direction of some dual edges and replacing their labels by the dual classes
  does not change admissibility (`isAdmissibleLabeling_reverse`).
* The chosen objects of the classes may be replaced by any other objects of the classes
  (`isAdmissibleLabeling_iff_of_iso`).
* In a pivotal fusion category it is enough to read the three labels of every triangle from
  one of its sides, chosen at will (`isAdmissibleLabeling_iff_of_base`).
* In terms of fusion multiplicities: at every node, the label of the third dual edge, directed
  towards the node, occurs in the product of the first two
  (`isAdmissibleLabeling_iff_fusionCoeff`).
* The labelling of all edges by the class of the unit object is admissible on every
  triangulation (`isAdmissibleLabeling_unit`), and nothing is admissible on a cell decomposition
  with a face that is not a triangle, such as the torus glued from a square
  (`not_isAdmissibleLabeling_oneSquareTorus`).

* The link with the state space of a cell decomposition (`StringNet.stateSpace`): on a
  triangulation a labelling is admissible when its summand of the state space is not zero
  (`isAdmissibleLabeling_iff_nontrivial_labelSpace`); the colour of a strand there is an object
  of the class read at the dart (`nonempty_leg_iso_out_outwardLabel`).

The other tests are values for graded vector spaces of a group `G`, a fusion category whose
classes of simple objects are the elements of `G`, the dual class being the inverse.

* A labelling by elements of `G` is admissible when the product of the three elements around
  every triangle, inverted where the dual edge enters the triangle, is trivial
  (`isAdmissibleLabeling_vecG_iff`).
* Two triangles glued along their sides to a sphere: the labels `a, b, c` are admissible when
  `a * b * c = 1` (`isAdmissibleLabeling_triangleSphere_vecG_iff`); for two transpositions
  `a, b` of three letters the labels `a, b, (a * b)⁻¹` are admissible and the labels
  `b, a, (a * b)⁻¹` are not, so the cyclic order matters
  (`isAdmissibleLabeling_triangleSphere_perm_iff`); with the third dual edge reversed the
  condition is `a * b = c`, so the duals matter
  (`isAdmissibleLabeling_triangleSphere_reversed_vecG_iff`).
* The boundary of the tetrahedron: a labelling is admissible when four relations hold, one
  for every face (`isAdmissibleLabeling_tetrahedron_vecG_iff`), so that there are `|G|³`
  admissible labellings (`card_isAdmissibleLabeling_tetrahedron_vecG`); the labelling by an
  element `x` on the three edges at one vertex, a closed string, is admissible
  (`isAdmissibleLabeling_tetrahedron_vecG_loop`), and the labelling by a non-trivial element on
  one edge is not (`not_isAdmissibleLabeling_tetrahedron_vecG_single`).
-/

namespace StringNet

namespace AdmissibleLabelingSanity

universe w v u t

open CategoryTheory

open MonoidalCategory TensorCat CombinatorialMapB Module

open scoped TensorProduct

section Choices

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (l : E → SimpleClass C)

/-- The same dual edge read in its two directions carries dual classes: the label read at the
other end of an edge is the dual class of the label read at the dart. -/
theorem outwardLabel_flip (d : D) :
    outwardLabel k M o l (M.flip d) = SimpleClass.dual k (outwardLabel k M o l d) := by
  have he : M.edge (M.flip d) = M.edge d := ((M.edge_eq_iff d (M.flip d)).2 (Or.inr rfl)).symm
  rw [outwardLabel, outwardLabel, o.2, he]
  cases o.1 d
  · simp [SimpleClass.dual_dual]
  · simp

/-- A labelling is the same thing as a function on the directed dual edges that gives dual
classes to the two directions of an edge: for a given orientation, every such function is read
off exactly one labelling of the edges. -/
theorem existsUnique_outwardLabel_eq (ℓ : D → SimpleClass C)
    (hℓ : ∀ d, ℓ (M.flip d) = SimpleClass.dual k (ℓ d)) :
    ∃! l : E → SimpleClass C, outwardLabel k M o l = ℓ := by
  classical
  have hpos : ∀ e, ∃ d, M.edge d = e ∧ o.1 d = true := by
    intro e
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    by_cases hd : o.1 d = true
    · exact ⟨d, rfl, hd⟩
    · refine ⟨M.flip d, ((M.edge_eq_iff d (M.flip d)).2 (Or.inr rfl)).symm, ?_⟩
      rw [o.2]
      simpa using hd
  choose p hp hpo using hpos
  have key : ∀ d, o.1 d = true → p (M.edge d) = d := by
    intro d hd
    rcases (M.edge_eq_iff d (p (M.edge d))).1 (hp (M.edge d)).symm with h | h
    · exact h
    · have h2 := hpo (M.edge d)
      rw [h, o.2, hd] at h2
      exact absurd h2 (by simp)
  refine ⟨fun e => ℓ (p e), ?_, ?_⟩
  · funext d
    rw [outwardLabel]
    by_cases hd : o.1 d = true
    · rw [if_pos hd, key d hd]
    · rw [if_neg hd]
      have hf : o.1 (M.flip d) = true := by
        rw [o.2]
        simpa using hd
      have he : M.edge (M.flip d) = M.edge d :=
        ((M.edge_eq_iff d (M.flip d)).2 (Or.inr rfl)).symm
      rw [← he, key _ hf, hℓ, SimpleClass.dual_dual]
  · intro l' hl'
    funext e
    rw [← hl', outwardLabel, if_pos (hpo e), hp]

open Classical in
/-- Reversing the direction of some of the dual edges and replacing their labels by the dual
classes does not change the labels read at the nodes. -/
theorem outwardLabel_reverse (o' : Orientation M) :
    outwardLabel k M o' (fun e =>
      if ∀ d, M.edge d = e → o.1 d = o'.1 d then l e else SimpleClass.dual k (l e)) =
      outwardLabel k M o l := by
  funext d
  rw [outwardLabel, outwardLabel]
  by_cases h : ∀ d', M.edge d' = M.edge d → o.1 d' = o'.1 d'
  · rw [if_pos h, h d rfl]
  · rw [if_neg h]
    obtain ⟨d₀, hd₀, hne⟩ := not_forall₂.1 h
    have hd : o'.1 d = !o.1 d := by
      have := orientation_ne_of_edge_eq M o o' hne hd₀.symm
      cases ho : o.1 d <;> cases ho' : o'.1 d <;> simp_all
    rw [hd]
    cases o.1 d
    · simp
    · simp [SimpleClass.dual_dual]

open Classical in
/-- The orientation of the dual edges is harmless, and reversing a dual edge replaces its label
by the dual class: a labelling for the orientation `o` is admissible if and only if the
labelling for another orientation `o'` is that agrees with it on the edges on which the
orientations agree and gives the dual class to the edges on which they differ. -/
theorem isAdmissibleLabeling_reverse (o' : Orientation M) :
    IsAdmissibleLabeling k M o l ↔ IsAdmissibleLabeling k M o' (fun e =>
      if ∀ d, M.edge d = e → o.1 d = o'.1 d then l e else SimpleClass.dual k (l e)) := by
  rw [IsAdmissibleLabeling, IsAdmissibleLabeling, outwardLabel_reverse]

/-- The chosen objects of the classes are harmless: the condition at the nodes may be read on
any other objects `r c` of the classes `c`. -/
theorem isAdmissibleLabeling_iff_of_iso (r : SimpleClass C → C)
    (hr : ∀ c, Nonempty (r c ≅ c.out)) :
    IsAdmissibleLabeling k M o l ↔ M.dual.IsTrivalent ∧
      ∀ d : D, ∃ φ : 𝟙_ C ⟶ r (outwardLabel k M o l d) ⊗
        r (outwardLabel k M o l (M.dual.rot d)) ⊗
          r (outwardLabel k M o l (M.dual.rot (M.dual.rot d))), φ ≠ 0 := by
  refine and_congr Iff.rfl (forall_congr' fun d => ?_)
  exact (exists_unit_hom_ne_zero_congr (hr _) (hr _) (hr _)).symm

/-- Admissibility in terms of fusion multiplicities: at the node of every triangle, for the
labels `x`, `y` of two consecutive dual edges directed away from the node and the label `z'` of
the third dual edge directed towards the node, the multiplicity of `z'` in `x ⊗ y` is not
zero. -/
theorem isAdmissibleLabeling_iff_fusionCoeff :
    IsAdmissibleLabeling k M o l ↔ M.dual.IsTrivalent ∧
      ∀ d : D, TensorCat.fusionCoeff k (outwardLabel k M o l d).out
        (outwardLabel k M o l (M.dual.rot d)).out
        (outwardLabel k M o l (M.flip (M.dual.rot (M.dual.rot d)))).out ≠ 0 := by
  refine and_congr Iff.rfl (forall_congr' fun d => ?_)
  rw [outwardLabel_flip]
  exact exists_unit_hom_ne_zero_iff_fusionCoeff k _ _ _

/-- The starting edge at a node is harmless in a pivotal fusion category: it is enough to read
the three labels around every triangle `f` from one side `base f` of the triangle, chosen at
will. -/
theorem isAdmissibleLabeling_iff_of_base [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] (base : F → D)
    (hbase : ∀ f, M.face (base f) = f) :
    IsAdmissibleLabeling k M o l ↔ M.dual.IsTrivalent ∧
      ∀ f : F, ∃ φ : 𝟙_ C ⟶ (outwardLabel k M o l (base f)).out ⊗
        (outwardLabel k M o l (M.dual.rot (base f))).out ⊗
          (outwardLabel k M o l (M.dual.rot (M.dual.rot (base f)))).out, φ ≠ 0 := by
  refine ⟨fun h => ⟨h.1, fun f => h.2 (base f)⟩, fun h => ⟨h.1, fun d => ?_⟩⟩
  have h3 : ∀ x, M.dual.rot (M.dual.rot (M.dual.rot x)) = x := fun x => (h.1 x).1
  have hb := h.2 (M.face d)
  have hface := hbase (M.face d)
  generalize base (M.face d) = b at hb hface
  rcases eq_or_eq_or_eq_of_face_eq M h.1 hface with rfl | rfl | rfl
  · exact hb
  · rw [h3]
    exact (exists_unit_hom_ne_zero_rotate k _ _ _).1 hb
  · rw [h3]
    exact (exists_unit_hom_ne_zero_rotate k _ _ _).1
      ((exists_unit_hom_ne_zero_rotate k _ _ _).1 hb)

/-- On every triangulation, the labelling of all edges by the class of the unit object is
admissible, for every orientation of the dual edges. -/
theorem isAdmissibleLabeling_unit (hM : M.dual.IsTrivalent) :
    IsAdmissibleLabeling k M o fun _ => SimpleClass.unit k C := by
  have h : ∀ d, outwardLabel k M o (fun _ => SimpleClass.unit k C) d = SimpleClass.unit k C := by
    intro d
    rw [outwardLabel]
    split_ifs
    · rfl
    · exact SimpleClass.dual_unit k
  refine ⟨hM, fun d => ?_⟩
  rw [h, h, h]
  exact exists_unit_hom_ne_zero_unit k

/-- The torus glued from a square is not a triangulation, and no labelling of it is
admissible. -/
theorem not_isAdmissibleLabeling_oneSquareTorus (o : Orientation oneSquareTorus)
    (l : Fin 2 → SimpleClass C) : ¬ IsAdmissibleLabeling k oneSquareTorus o l :=
  fun h => absurd h.1 (by decide)

end Choices

section StateSpace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (l : E → SimpleClass C)

/-- The colour of the strand that leaves a face across a dart, in the state space of a cell
decomposition, is an object of the class read at the dart: for a dart that is not positive, the
dual of the chosen object of the class of the edge is isomorphic to the chosen object of the
dual class. -/
theorem nonempty_leg_iso_out_outwardLabel (d : D) :
    Nonempty (leg M o (fun e => (l e).out) d ≅ (outwardLabel k M o l d).out) := by
  rw [leg, outwardLabel]
  cases o.1 d
  · change Nonempty (((l (M.edge d)).outᘁ : C) ≅ (SimpleClass.dual k (l (M.edge d))).out)
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (l (M.edge d))
    exact ⟨rightDualIso inferInstance p⟩
  · exact ⟨Iso.refl _⟩

/-- The link with the state space of a cell decomposition: on a triangulation, with a first
side `base f` of every triangle `f`, a labelling is admissible if and only if its summand of
the state space, the tensor product over the triangles of the spaces of morphisms from the
unit object to the product of the three labels, is not zero. -/
theorem isAdmissibleLabeling_iff_nontrivial_labelSpace [MonoidalPreadditive C]
    [MonoidalLinear k C] [PivotalCategoryB C] (base : F → D)
    (hbase : ∀ f, M.face (base f) = f) :
    IsAdmissibleLabeling k M o l ↔
      M.dual.IsTrivalent ∧ Nontrivial (labelSpace k C M o base l) := by
  rw [isAdmissibleLabeling_iff_of_base k M o l base hbase]
  refine and_congr_right fun hM => ?_
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hw : ∀ b : D, walk M b = [b, M.dual.rot b, M.dual.rot (M.dual.rot b)] := by
    intro b
    rw [walk_eq_iterate (n := 3) M (by norm_num) (hM b).1]
    · rfl
    · intro m hm hpos h
      interval_cases m
      · exact (hM b).2 h
      · exact (hM b).2 (by
          have h3 := (hM b).1
          change M.dual.rot (M.dual.rot b) = b at h
          rw [h] at h3
          exact h3)
  have key : ∀ f : F, (∃ φ : 𝟙_ C ⟶ (outwardLabel k M o l (base f)).out ⊗
      (outwardLabel k M o l (M.dual.rot (base f))).out ⊗
        (outwardLabel k M o l (M.dual.rot (M.dual.rot (base f)))).out, φ ≠ 0) ↔
      finrank k (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f) ≠ 0 := by
    intro f
    obtain ⟨e₁⟩ := nonempty_leg_iso_out_outwardLabel k M o l (base f)
    obtain ⟨e₂⟩ := nonempty_leg_iso_out_outwardLabel k M o l (M.dual.rot (base f))
    obtain ⟨e₃⟩ := nonempty_leg_iso_out_outwardLabel k M o l (M.dual.rot (M.dual.rot (base f)))
    rw [← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero, boundaryWord, hw]
    exact (exists_hom_ne_zero_congr (e₁ ⊗ᵢ e₂ ⊗ᵢ ((e₃ ⊗ᵢ Iso.refl _) ≪≫ ρ_ _))).symm
  simp only [key]
  have hprod := PiTensorProduct.finrank_eq_prod (K := k)
    fun f : F => (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)
  have hnt : Nontrivial (labelSpace k C M o base l) ↔
      finrank k (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (fun e => (l e).out) f)) ≠ 0 := by
    rw [← Nat.pos_iff_ne_zero, Module.finrank_pos_iff]
    rfl
  rw [hnt, hprod, Finset.prod_ne_zero_iff]
  exact ⟨fun h f _ => h f, fun h f => h f (Finset.mem_univ f)⟩

end StateSpace

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

/-- For graded vector spaces of a group, the label read at a dart for a labelling of the edges
by elements of the group is the element of the edge when the dual edge leaves the face of the
dart, and its inverse otherwise. -/
theorem outwardLabel_vecG (g : E → G) (d : D) :
    outwardLabel k M o (fun e => simpleClassEquiv k ω (g e)) d =
      simpleClassEquiv k ω (if o.1 d = true then g (M.edge d) else (g (M.edge d))⁻¹) := by
  rw [outwardLabel]
  split_ifs
  · rfl
  · exact dual_simpleClassEquiv _

/-- For graded vector spaces of a group, a labelling of the edges of a triangulation by
elements of the group is admissible if and only if the product of the three elements around
every triangle, read counterclockwise from any of its sides and inverted on the sides across
which the dual edge enters the triangle, is trivial. -/
theorem isAdmissibleLabeling_vecG_iff (g : E → G) :
    IsAdmissibleLabeling k M o (fun e => simpleClassEquiv k ω (g e)) ↔
      M.dual.IsTrivalent ∧ ∀ d : D,
        (if o.1 d = true then g (M.edge d) else (g (M.edge d))⁻¹) *
          (if o.1 (M.dual.rot d) = true then g (M.edge (M.dual.rot d))
            else (g (M.edge (M.dual.rot d)))⁻¹) *
          (if o.1 (M.dual.rot (M.dual.rot d)) = true then g (M.edge (M.dual.rot (M.dual.rot d)))
            else (g (M.edge (M.dual.rot (M.dual.rot d))))⁻¹) = 1 := by
  refine and_congr Iff.rfl (forall_congr' fun d => ?_)
  rw [outwardLabel_vecG, outwardLabel_vecG, outwardLabel_vecG]
  exact exists_unit_hom_ne_zero_simpleClassEquiv_iff _ _ _

/-- For graded vector spaces of a group it is enough to take the product around every triangle
`f` from one side `base f` of the triangle. -/
theorem isAdmissibleLabeling_vecG_iff_of_base (g : E → G) (base : F → D)
    (hbase : ∀ f, M.face (base f) = f) :
    IsAdmissibleLabeling k M o (fun e => simpleClassEquiv k ω (g e)) ↔
      M.dual.IsTrivalent ∧ ∀ f : F,
        (if o.1 (base f) = true then g (M.edge (base f)) else (g (M.edge (base f)))⁻¹) *
          (if o.1 (M.dual.rot (base f)) = true then g (M.edge (M.dual.rot (base f)))
            else (g (M.edge (M.dual.rot (base f))))⁻¹) *
          (if o.1 (M.dual.rot (M.dual.rot (base f))) = true
            then g (M.edge (M.dual.rot (M.dual.rot (base f))))
            else (g (M.edge (M.dual.rot (M.dual.rot (base f)))))⁻¹) = 1 := by
  rw [isAdmissibleLabeling_vecG_iff]
  refine ⟨fun h => ⟨h.1, fun f => h.2 (base f)⟩, fun h => ⟨h.1, fun d => ?_⟩⟩
  have h3 : ∀ x, M.dual.rot (M.dual.rot (M.dual.rot x)) = x := fun x => (h.1 x).1
  have hb := h.2 (M.face d)
  have hface := hbase (M.face d)
  generalize base (M.face d) = b at hb hface
  rcases eq_or_eq_or_eq_of_face_eq M h.1 hface with rfl | rfl | rfl
  · exact hb
  · rw [h3]
    exact (mul_mul_eq_one_iff_rotate _ _ _).1 hb
  · rw [h3]
    exact (mul_mul_eq_one_iff_rotate _ _ _).1 ((mul_mul_eq_one_iff_rotate _ _ _).1 hb)

/-- Two triangles glued along their sides to a sphere, with the labels `a, b, c` on the three
edges and the dual edges directed out of the first triangle: the labelling is admissible if and
only if `a * b * c = 1`. -/
theorem isAdmissibleLabeling_triangleSphere_vecG_iff (a b c : G) :
    IsAdmissibleLabeling k triangleSphere triangleSphereOrientation
      (fun e => simpleClassEquiv k ω (![a, b, c] e)) ↔ a * b * c = 1 := by
  rw [isAdmissibleLabeling_vecG_iff_of_base ω triangleSphere triangleSphereOrientation _ ![0, 3]
    (by decide), Fin.forall_fin_two]
  change triangleSphere.dual.IsTrivalent ∧ a * b * c = 1 ∧ a⁻¹ * c⁻¹ * b⁻¹ = 1 ↔ _
  have h : a⁻¹ * c⁻¹ * b⁻¹ = 1 ↔ a * b * c = 1 := by
    rw [← mul_inv_rev, ← mul_inv_rev, inv_eq_one, ← mul_assoc]
    exact (mul_mul_eq_one_iff_rotate a b c).symm
  rw [h]
  exact ⟨fun h => h.2.1, fun h => ⟨by decide, h, h⟩⟩

/-- The cyclic order of the three labels matters: for the transpositions `a = (0 1)` and
`b = (1 2)` of three letters, the labels `a, b, (a * b)⁻¹` on the two triangles glued to a
sphere are admissible, and the labels `b, a, (a * b)⁻¹` are not. -/
theorem isAdmissibleLabeling_triangleSphere_perm_iff
    (ω : groupCohomology.mulCocycles₃ (Equiv.Perm (Fin 3)) kˣ) :
    IsAdmissibleLabeling k triangleSphere triangleSphereOrientation
        (fun e => simpleClassEquiv k ω (![Equiv.swap 0 1, Equiv.swap 1 2,
          (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹] e)) ∧
      ¬ IsAdmissibleLabeling k triangleSphere triangleSphereOrientation
        (fun e => simpleClassEquiv k ω (![Equiv.swap 1 2, Equiv.swap 0 1,
          (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹] e)) := by
  rw [isAdmissibleLabeling_triangleSphere_vecG_iff, isAdmissibleLabeling_triangleSphere_vecG_iff]
  decide

/-- The duals matter: on the two triangles glued to a sphere, with the third dual edge directed
into the first triangle and the other two out of it, the labels `a, b, c` are admissible if and
only if `a * b = c`. -/
theorem isAdmissibleLabeling_triangleSphere_reversed_vecG_iff (a b c : G) :
    IsAdmissibleLabeling k triangleSphere ⟨![true, true, false, false, false, true], by decide⟩
      (fun e => simpleClassEquiv k ω (![a, b, c] e)) ↔ a * b = c := by
  rw [isAdmissibleLabeling_vecG_iff_of_base ω triangleSphere _ _ ![0, 3] (by decide),
    Fin.forall_fin_two]
  change triangleSphere.dual.IsTrivalent ∧ a * b * c⁻¹ = 1 ∧ a⁻¹ * c * b⁻¹ = 1 ↔ _
  have h : a⁻¹ * c * b⁻¹ = 1 ↔ a * b = c := by
    rw [mul_inv_eq_one, inv_mul_eq_iff_eq_mul, eq_comm]
  rw [h, mul_inv_eq_one]
  exact ⟨fun h => h.2.1, fun h => ⟨by decide, h, h⟩⟩

/-- The boundary of the tetrahedron, a triangulation of the sphere with four triangles, with
the labels `g 0, …, g 5` on its six edges and the dual edges directed across the positive darts
`0, 1, 2, 4, 5, 8`: the labelling is admissible if and only if four relations hold, one for
every triangle. -/
theorem isAdmissibleLabeling_tetrahedron_vecG_iff (g : Fin 6 → G) :
    IsAdmissibleLabeling k tetrahedron
      ⟨![true, true, true, false, true, true, false, false, true, false, false, false],
        by decide⟩ (fun e => simpleClassEquiv k ω (g e)) ↔
      g 0 * g 4 = g 1 ∧ g 1 * g 5 = g 2 ∧ g 0 * g 3 = g 2 ∧ g 4 * g 5 = g 3 := by
  rw [isAdmissibleLabeling_vecG_iff_of_base ω tetrahedron _ _ ![0, 1, 2, 4] (by decide)]
  have h4 : ∀ P : Fin 4 → Prop, (∀ f, P f) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
    intro P
    constructor
    · exact fun h => ⟨h 0, h 1, h 2, h 3⟩
    · rintro ⟨h0, h1, h2, h3⟩ f
      fin_cases f <;> assumption
  rw [h4]
  change tetrahedron.dual.IsTrivalent ∧ g 0 * g 4 * (g 1)⁻¹ = 1 ∧
    g 1 * g 5 * (g 2)⁻¹ = 1 ∧ g 2 * (g 3)⁻¹ * (g 0)⁻¹ = 1 ∧ g 3 * (g 5)⁻¹ * (g 4)⁻¹ = 1 ↔ _
  have h2 : g 2 * (g 3)⁻¹ * (g 0)⁻¹ = 1 ↔ g 0 * g 3 = g 2 := by
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]
  have h3 : g 3 * (g 5)⁻¹ * (g 4)⁻¹ = 1 ↔ g 4 * g 5 = g 3 := by
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]
  rw [mul_inv_eq_one, mul_inv_eq_one, h2, h3]
  exact ⟨fun h => h.2, fun h => ⟨by decide, h⟩⟩

/-- On the boundary of the tetrahedron, the labelling by an element `x` on the three edges at
one vertex, whose dual edges form a loop around the vertex, and by the trivial element on the
other three edges is admissible: a closed string. -/
theorem isAdmissibleLabeling_tetrahedron_vecG_loop (x : G) :
    IsAdmissibleLabeling k tetrahedron
      ⟨![true, true, true, false, true, true, false, false, true, false, false, false],
        by decide⟩ (fun e => simpleClassEquiv k ω (![x, x, x, 1, 1, 1] e)) := by
  rw [isAdmissibleLabeling_tetrahedron_vecG_iff]
  simp

/-- On the boundary of the tetrahedron, the labelling by a non-trivial element `x` on one edge
and by the trivial element on the other five edges is not admissible: a string cannot end. -/
theorem not_isAdmissibleLabeling_tetrahedron_vecG_single (x : G) (hx : x ≠ 1) :
    ¬ IsAdmissibleLabeling k tetrahedron
      ⟨![true, true, true, false, true, true, false, false, true, false, false, false],
        by decide⟩ (fun e => simpleClassEquiv k ω (![x, 1, 1, 1, 1, 1] e)) := by
  rw [isAdmissibleLabeling_tetrahedron_vecG_iff]
  simpa using hx

/-- The admissible labellings of the boundary of the tetrahedron by elements of a finite group
`G` are `|G|³` in number: the labels of three edges may be chosen at will and determine the
other three. -/
theorem card_isAdmissibleLabeling_tetrahedron_vecG :
    Nat.card {g : Fin 6 → G // IsAdmissibleLabeling k tetrahedron
      ⟨![true, true, true, false, true, true, false, false, true, false, false, false],
        by decide⟩ (fun e => simpleClassEquiv k ω (g e))} = Nat.card G ^ 3 := by
  have e : {g : Fin 6 → G // IsAdmissibleLabeling k tetrahedron
      ⟨![true, true, true, false, true, true, false, false, true, false, false, false],
        by decide⟩ (fun e => simpleClassEquiv k ω (g e))} ≃ (Fin 3 → G) :=
    { toFun := fun g => ![g.1 0, g.1 4, g.1 5]
      invFun := fun h => ⟨![h 0, h 0 * h 1, h 0 * h 1 * h 2, h 1 * h 2, h 1, h 2],
        (isAdmissibleLabeling_tetrahedron_vecG_iff ω _).2
          ⟨rfl, rfl, (mul_assoc _ _ _).symm, rfl⟩⟩
      left_inv := fun g => by
        obtain ⟨h1, h2, -, h4⟩ := (isAdmissibleLabeling_tetrahedron_vecG_iff ω g.1).1 g.2
        refine Subtype.ext (funext fun i => ?_)
        fin_cases i
        · rfl
        · exact h1
        · exact (congrArg (· * g.1 5) h1).trans h2
        · exact h4
        · rfl
        · rfl
      right_inv := fun h => by
        funext i
        fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

end VecG

end AdmissibleLabelingSanity

end StringNet
