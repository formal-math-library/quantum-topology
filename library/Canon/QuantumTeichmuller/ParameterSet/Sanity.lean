/-
Tests of the parameter set of a surface with holes: the general rules, the sphere with three
punctures, the torus with one puncture, the square and the digon with one puncture.
-/
import Canon.QuantumTeichmuller.ParameterSet
import Canon.Lemmas.QuantumTeichmuller.ParameterSet
import Canon.Lemmas.QuantumTeichmuller.ModularCurve
import Canon.Lemmas.QuantumTeichmuller.ModularFlip
import Canon.Lemmas.FareySet.PuncturedDigon
import Canon.Lemmas.FareySet.PuncturedTorus

/-!
# Tests of the parameter set of a surface with holes

The first section gives the rules.  An element is a pair: every ideal triangulation with
numbered edges and every choice of orientations give exactly one element, the numbering does
not matter and nothing else is forgotten, and a diagonal exchange changes the element.  The
set of the lifted edges of an element has the properties of a triangulation: the lifts do not
cross, every other pair of cusps crosses one of them, the fundamental group permutes them.  A
triangulation gives `2 ^ n` elements on a surface with `n` holes; the changes of orientation
act simply transitively on them, the mapping classes act through their lifts to the Farey set,
and the two actions commute for the mapping classes that map every hole to itself.

The examples are the sphere with three punctures (`2 ^ 3` elements for a triangulation), the
torus with one puncture (`2` elements), the square, which has no hole (one element), and the
digon with one puncture, where the two marked points of the boundary are ideal points but not
holes (`2` elements).  On the sphere the translation by `1` exchanges two holes, and does not
commute with the change of the orientation of one of them.
-/

namespace FareySet

namespace ParameterSetSanity

open IdealTriangulation

/-! ### Rules -/

section Rules

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- Property. An element of the parameter set is a pair: it is determined by its triangulation
and its orientations. -/
theorem eq_iff (x y : ParameterSet G p cusp) :
    x = y ↔ x.edges = y.edges ∧ x.orientation = y.orientation :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => ParameterSet.ext h.1 h.2⟩

/-- Property. Every pair of an ideal triangulation, its edges numbered in some way, and of a
choice of orientations of the boundaries of the holes is exactly one element of the parameter
set. -/
theorem existsUnique_edges_orientation {n : ℕ} (T : IdealTriangulation G p cusp (Fin n))
    (o : Hole G C → ℤˣ) :
    ∃! x : ParameterSet G p cusp,
      (∀ s : Sym2 C, s ∈ x.edges ↔ T.IsEdge s) ∧ x.orientation = o :=
  ⟨T.parameter o, ⟨fun _ => Iff.rfl, rfl⟩,
    fun _ hy => ParameterSet.ext (Set.ext fun s => hy.1 s) hy.2⟩

/-- Property. Up to isotopy, and nothing more: two ideal triangulations with numbered edges are
the triangulation of the same elements exactly when they differ by the numbering of the edges,
which is to say that they are isotopic. -/
theorem edges_eq_iff_exists_reindex {n : ℕ} {T T' : IdealTriangulation G p cusp (Fin n)}
    {x y : ParameterSet G p cusp} (hx : ∀ s : Sym2 C, s ∈ x.edges ↔ T.IsEdge s)
    (hy : ∀ s : Sym2 C, s ∈ y.edges ↔ T'.IsEdge s) :
    x.edges = y.edges ↔ ∃ α : Equiv.Perm (Fin n), T = T'.reindex α := by
  constructor
  · intro h
    exact exists_reindex_of_isEdge_iff fun s => by rw [← hx, ← hy, h]
  · rintro ⟨α, rfl⟩
    ext s
    rw [hx, hy, isEdge_reindex_iff]

/-- Property. The number of the edges of the triangulation of an element is determined: two
numberings of its edges use the same number of indices. -/
theorem eq_of_forall_mem_edges_iff {n m : ℕ} {T : IdealTriangulation G p cusp (Fin n)}
    {T' : IdealTriangulation G p cusp (Fin m)} {x : ParameterSet G p cusp}
    (hx : ∀ s : Sym2 C, s ∈ x.edges ↔ T.IsEdge s)
    (hx' : ∀ s : Sym2 C, s ∈ x.edges ↔ T'.IsEdge s) : n = m := by
  have h := T.card_eq_of_isEdge_iff T' fun s => (hx s).symm.trans (hx' s)
  rwa [Nat.card_fin, Nat.card_fin] at h

/-- Non-example. A diagonal exchange changes the triangulation up to isotopy: the two
triangulations of a diagonal exchange never give the same element of the parameter set,
whatever the orientations. -/
theorem ne_of_isFlip {n : ℕ} {T T' : IdealTriangulation G p cusp (Fin n)} {i : Fin n}
    (hf : T.IsFlip T' i) {x y : ParameterSet G p cusp}
    (hx : ∀ s : Sym2 C, s ∈ x.edges ↔ T.IsEdge s)
    (hy : ∀ s : Sym2 C, s ∈ y.edges ↔ T'.IsEdge s) : x ≠ y := by
  rintro rfl
  exact hf.not_forall_isEdge_iff fun s => (hx s).symm.trans (hy s)

/-- Property. The lifts of the edges of the triangulation of an element do not cross. -/
theorem not_crosses_of_mem_edges (x : ParameterSet G p cusp) {s t : Sym2 C} (hs : s ∈ x.edges)
    (ht : t ∈ x.edges) : ¬ Crosses s t := by
  obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
  exact ((hT s).mpr hs).not_crosses ((hT t).mpr ht)

/-- Property. The triangulation of an element is maximal: a pair of distinct cusps that is not
a lift of one of its edges crosses a lift of one of its edges. -/
theorem exists_mem_edges_crosses (x : ParameterSet G p cusp) {a b : C} (hab : a ≠ b)
    (h : s(a, b) ∉ x.edges) : ∃ t ∈ x.edges, Crosses s(a, b) t := by
  obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
  obtain ⟨u, v, huv, hu, hv⟩ := T.exists_isEdge_crosses hab fun he => h ((hT _).mp he)
  exact ⟨s(u, v), (hT _).mp huv, crosses_iff.mpr (Or.inl ⟨hu, hv⟩)⟩

/-- Property. The triangulation of an element is a triangulation of the surface: the
fundamental group permutes the lifts of its edges. -/
theorem map_smul_mem_edges_iff (x : ParameterSet G p cusp) (g : G) (s : Sym2 C) :
    Sym2.map (fun c => g • c) s ∈ x.edges ↔ s ∈ x.edges := by
  obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
  rw [← hT, ← hT, T.isEdge_map_smul_iff]

/-- Non-example. The two ends of a lift of an edge of the triangulation of an element are
distinct cusps, and so not every set of pairs of cusps occurs: the set of all pairs does not. -/
theorem edges_ne_univ (x : ParameterSet G p cusp) :
    (∀ a : C, s(a, a) ∉ x.edges) ∧ x.edges ≠ Set.univ := by
  obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
  have h1 : ∀ a : C, s(a, a) ∉ x.edges := fun a ha => ((hT _).mpr ha).ne rfl
  obtain ⟨a, -, -, -, -, -⟩ := T.exists_three
  exact ⟨h1, fun h => h1 a (h ▸ Set.mem_univ _)⟩

/-- Non-example. The triangulation of an element has edges: the empty set of pairs of cusps
does not occur. -/
theorem edges_ne_empty (x : ParameterSet G p cusp) : x.edges ≠ ∅ := by
  obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
  obtain ⟨a, -, -, -, -, -⟩ := T.exists_three
  obtain ⟨d, hd⟩ := T.exists_isEdge_mk a
  exact fun h => Set.notMem_empty _ (h ▸ (hT _).mp hd)

/-- Value. On a surface with `n` holes an ideal triangulation gives `2 ^ n` elements of the
parameter set, one for each choice of the orientations; the number `n` of the holes is
finite. -/
theorem card_edges_eq (x₀ : ParameterSet G p cusp) :
    Finite (Hole G C) ∧
      Nat.card {x : ParameterSet G p cusp // x.edges = x₀.edges} = 2 ^ Nat.card (Hole G C) := by
  obtain ⟨n, T, -⟩ := x₀.exists_isEdge_iff
  exact ⟨T.finite_hole, x₀.card_edges_eq⟩

/-- Property. The action of the group `(ℤ/2)ⁿ` of the changes of sign at the holes: the
triangulation is kept and the orientations are multiplied by the signs, so that the
orientation of the boundary of a hole is reversed where the sign is `-1`.  Every change of
sign is an involution. -/
theorem sign_smul (ε : Hole G C → ℤˣ) (x : ParameterSet G p cusp) :
    (ε • x).edges = x.edges ∧ (∀ h : Hole G C, (ε • x).orientation h = ε h * x.orientation h) ∧
      ε • ε • x = x := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  rw [smul_smul]
  have h1 : ε * ε = 1 := funext fun h => Int.units_mul_self (ε h)
  rw [h1, one_smul]

/-- Property. The changes of sign at the holes act simply transitively on the elements of the
parameter set with a given triangulation. -/
theorem existsUnique_sign_smul_eq {x y : ParameterSet G p cusp} (h : x.edges = y.edges) :
    ∃! ε : Hole G C → ℤˣ, ε • x = y := by
  refine ⟨y.orientation * x.orientation⁻¹, ParameterSet.ext h ?_, fun ε hε => ?_⟩
  · exact inv_mul_cancel_right y.orientation x.orientation
  · rw [← hε]
    exact (mul_inv_cancel_right ε x.orientation).symm

/-- Property. The action of the mapping classes, through their lifts to the Farey set: the
lifts of the edges of the triangulation are carried along, and the image of a hole has in the
image of an element the orientation that the hole has in the element.  If the element has the
triangulation `T`, its image has the triangulation `φ • T`. -/
theorem normalizer_smul (φ : orderNormalizer G C) (x : ParameterSet G p cusp) :
    (∀ s : Sym2 C, Sym2.map (φ : Equiv.Perm C) s ∈ (φ • x).edges ↔ s ∈ x.edges) ∧
      (∀ h : Hole G C, (φ • x).orientation (φ • h) = x.orientation h) ∧
      ∀ (n : ℕ) (T : IdealTriangulation G p cusp (Fin n)),
        (∀ s : Sym2 C, s ∈ x.edges ↔ T.IsEdge s) →
          ∀ s : Sym2 C, s ∈ (φ • x).edges ↔ (φ • T).IsEdge s := by
  refine ⟨x.map_mem_smul_edges φ, x.smul_orientation_smul φ, fun n T hT s => ?_⟩
  rw [ParameterSet.mem_smul_edges, hT, ← isEdge_smul_map_iff φ T, orderNormalizer.map_map_inv]

/-- Property. The action is an action of the mapping class group: the lifts of the identity,
the elements of the fundamental group, fix every hole and every element of the parameter
set. -/
theorem smulPerm_smul [IsFareyAction G C] (g : G) (x : ParameterSet G p cusp) :
    (∀ h : Hole G C, (smulPerm g : orderNormalizer G C) • h = h) ∧
      (smulPerm g : orderNormalizer G C) • x = x :=
  ⟨orderNormalizer.smulPerm_smul_hole g, x.smulPerm_smul g⟩

/-- Property. The two actions together: a mapping class moves the holes, and the signs with
them. -/
theorem normalizer_smul_sign_smul (φ : orderNormalizer G C) (ε : Hole G C → ℤˣ)
    (x : ParameterSet G p cusp) : φ • ε • x = (fun h => ε (φ⁻¹ • h)) • φ • x :=
  x.smul_smul_eq φ ε

/-- Property. The product group of the source: the action of a mapping class that maps every
hole to itself commutes with the changes of sign at the holes, so that the direct product of
the group of these mapping classes and the group `(ℤ/2)ⁿ` acts on the parameter set. -/
theorem normalizer_smul_comm {φ : orderNormalizer G C} (hφ : ∀ h : Hole G C, φ • h = h)
    (ε : Hole G C → ℤˣ) (x : ParameterSet G p cusp) : φ • ε • x = ε • φ • x :=
  ParameterSet.smul_comm_of_forall_smul_eq hφ ε x

/-- Property. The holes of a surface without boundary.  If every lift of an edge of the
triangulation of an element has cusps on both sides, so that the surface has no boundary arc,
then every cusp lies over a hole: the holes are the punctures of the surface, the orbits of the
fundamental group on the cusps. -/
theorem isHoleCusp_of_forall_exists_sbtw (x : ParameterSet G p cusp)
    (h : ∀ a b : C, s(a, b) ∈ x.edges → ∃ e : C, sbtw a e b) :
    (∀ c : C, IsHoleCusp c) ∧ Nat.card (Hole G C) = Nat.card (MulAction.orbitRel.Quotient G C) := by
  obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
  have h1 : ∀ c : C, IsHoleCusp c := T.isHoleCusp fun a b hab => h a b ((hT _).mp hab)
  exact ⟨h1, Nat.card_congr (Hole.equivOrbits h1)⟩

/-- Non-example. The ends of a boundary arc do not lie over holes: if no cusp lies strictly
between the two ends of a lift of an edge of the triangulation of an element, neither end lies
over a hole, and no orientation is chosen at the ideal points under them. -/
theorem not_isHoleCusp_of_forall_not_sbtw (x : ParameterSet G p cusp) {c d : C}
    (hcd : s(c, d) ∈ x.edges) (h : ∀ e : C, ¬ sbtw c e d) :
    ¬ IsHoleCusp c ∧ ¬ IsHoleCusp d ∧ ∀ k : Hole G C, k.1 ≠ Quotient.mk'' c ∧ k.1 ≠ Quotient.mk'' d := by
  obtain ⟨n, T, hT⟩ := x.exists_isEdge_iff
  have hne : c ≠ d := ((hT _).mpr hcd).ne
  have hc : ¬ IsHoleCusp c := fun hc => (hc d hne.symm).1.elim h
  have hd : ¬ IsHoleCusp d := fun hd => (hd c hne).2.elim h
  exact ⟨hc, hd, fun k => ⟨fun hk => hc (k.2 c hk.symm), fun hk => hd (k.2 d hk.symm)⟩⟩

end Rules

/-! ### The sphere with three punctures -/

section Sphere

open Modular

/-- Every cusp of the modular Farey set lies over a hole: between two cusps there are cusps on
both sides. -/
theorem isHoleCusp_modular (c : Cusp) : IsHoleCusp c :=
  fun _ hd => ⟨exists_sbtw_of_ne hd.symm, exists_sbtw_of_ne hd⟩

/-- Value. The sphere with three punctures has three holes. -/
theorem card_hole_sanov : Nat.card (Hole sanov Cusp) = 3 := by
  rw [Nat.card_congr (Hole.equivOrbits isHoleCusp_modular)]
  exact card_orbits

/-- Example. The Farey triangulation of the sphere with three punctures, with any orientations
of the boundaries of the three holes, is an element of the parameter set: the lifts of its
edges join the cusps whose primitive homogeneous coordinates have determinant `1` or `-1`. -/
theorem exists_edges_thricePuncturedSphere (o : Hole sanov Cusp → ℤˣ) :
    ∃ x : ParameterSet sanov (modelProj sanov Cusp (Fin 3)) (modelCusp sanov Cusp (Fin 3)),
      (∀ a b : Cusp, s(a, b) ∈ x.edges ↔ |det (vec a) (vec b)| = 1) ∧ x.orientation = o :=
  ⟨thricePuncturedSphere.parameter o, fun _ _ => sphereLabel_isSome, rfl⟩

/-- Value. On the sphere with three punctures every ideal triangulation gives `2 ^ 3 = 8`
elements of the parameter set. -/
theorem card_edges_thricePuncturedSphere
    (x₀ : ParameterSet sanov (modelProj sanov Cusp (Fin 3)) (modelCusp sanov Cusp (Fin 3))) :
    Nat.card {x : ParameterSet sanov (modelProj sanov Cusp (Fin 3))
      (modelCusp sanov Cusp (Fin 3)) // x.edges = x₀.edges} = 8 := by
  rw [x₀.card_edges_eq, card_hole_sanov]
  rfl

/-- Value. The product of the source is direct only for the mapping classes that map every hole
to itself.  On the sphere with three punctures the translation by `1` exchanges two holes, and
its action on the parameter set does not commute with the change of the orientation of the
boundary of one of them. -/
theorem exists_smul_sign_smul_ne :
    ∃ (φ : orderNormalizer sanov Cusp) (ε : Hole sanov Cusp → ℤˣ)
      (x : ParameterSet sanov (modelProj sanov Cusp (Fin 3)) (modelCusp sanov Cusp (Fin 3))),
      φ • ε • x ≠ ε • φ • x := by
  classical
  let φ : orderNormalizer sanov Cusp :=
    ⟨MulAction.toPerm shift, toPerm_mem_orderNormalizer_sanov shift⟩
  let k : Hole sanov Cusp := Hole.ofCusp (ofRat 0) fun _ => isHoleCusp_modular _
  have hk : φ • k ≠ k := by
    intro h
    have h1 := congrArg Subtype.val h
    rw [orderNormalizer.smul_hole_val, Hole.ofCusp_val, orderNormalizer.smul_mk] at h1
    obtain ⟨g, hg⟩ : ∃ g : sanov, g • ofRat 0 = shift • ofRat 0 := Quotient.exact' h1
    have h2 := (exists_smul_eq_iff (ofRat 0) (shift • ofRat 0)).mp ⟨g, hg⟩
    rw [kind_vec_shift_smul, vec_ofRat] at h2
    revert h2
    decide
  refine ⟨φ, fun h => if h = k then -1 else 1, thricePuncturedSphere.parameter 1, fun h => ?_⟩
  rw [ParameterSet.smul_smul_eq] at h
  have h1 := congrFun (congrArg ParameterSet.orientation h) (φ • k)
  rw [ParameterSet.sign_smul_orientation, ParameterSet.sign_smul_orientation, Pi.mul_apply,
    Pi.mul_apply, inv_smul_smul, if_pos rfl, if_neg hk] at h1
  exact absurd (mul_right_cancel h1) (by decide)

end Sphere

/-! ### The torus with one puncture -/

section Torus

open Modular

/-- Value. The torus with one puncture has one hole. -/
theorem card_hole_torusGroup : Nat.card (Hole torusGroup Cusp) = 1 := by
  rw [Nat.card_congr (Hole.equivOrbits isHoleCusp_modular)]
  have h := (MulAction.pretransitive_iff_subsingleton_quotient torusGroup Cusp).mp inferInstance
  have : Nonempty (MulAction.orbitRel.Quotient torusGroup Cusp) := ⟨Quotient.mk'' infty⟩
  exact Nat.card_unique

/-- Value. On the torus with one puncture every ideal triangulation gives two elements of the
parameter set: the Farey triangulation with the two orientations of the boundary of the hole
is an example. -/
theorem card_edges_puncturedTorus :
    (∃ x : ParameterSet torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)),
        ∀ a b : Cusp, s(a, b) ∈ x.edges ↔ |det (vec a) (vec b)| = 1) ∧
      ∀ x₀ : ParameterSet torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)),
        Nat.card {x : ParameterSet torusGroup (modelProj torusGroup Cusp (Fin 3))
          (modelCusp torusGroup Cusp (Fin 3)) // x.edges = x₀.edges} = 2 := by
  refine ⟨⟨puncturedTorus.parameter 1, fun a b => isEdge_puncturedTorus a b⟩, fun x₀ => ?_⟩
  rw [x₀.card_edges_eq, card_hole_torusGroup]
  rfl

end Torus

/-! ### The square -/

section Square

open Polygon

attribute [local instance] btwDecidable sbtwDecidable

/-- Non-example. The square has no hole: its four ideal points lie on the boundary. -/
theorem isEmpty_hole_square : IsEmpty (Hole (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4)) := by
  have h1 : ∀ c : Fin 4, c + 1 ≠ c := by decide
  have h2 : ∀ c e : Fin 4, ¬ sbtw c e (c + 1) := by decide
  exact Hole.isEmpty fun c hc => (hc (c + 1) (h1 c)).1.elim (h2 c)

/-- Value. On the square, which has no hole, every ideal triangulation gives one element of the
parameter set; its two triangulations, which differ by a diagonal exchange, give two different
elements. -/
theorem card_edges_square :
    (∀ x₀ : ParameterSet (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
      (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)),
        Nat.card {x : ParameterSet (⊥ : Subgroup (Equiv.Perm (Fin 4)))
          (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
          (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)) //
            x.edges = x₀.edges} = 1) ∧
      ∃ x y : ParameterSet (⊥ : Subgroup (Equiv.Perm (Fin 4)))
        (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5))
        (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (Fin 5)),
        s(0, 2) ∈ x.edges ∧ s(1, 3) ∈ y.edges ∧ x ≠ y := by
  have := isEmpty_hole_square
  refine ⟨fun x₀ => ?_, (square true).parameter 1, (square false).parameter 1, ?_, ?_, ?_⟩
  · rw [x₀.card_edges_eq, Nat.card_of_isEmpty, pow_zero]
  · change ((square true).label s(0, 2)).isSome
    rw [square_label]
    decide
  · change ((square false).label s(1, 3)).isSome
    rw [square_label]
    decide
  · exact ne_of_isFlip square_isFlip (fun _ => Iff.rfl) fun _ => Iff.rfl

end Square

/-! ### The digon with one puncture -/

section Digon

open PuncturedPolygon

/-- Value. The digon with one puncture has three ideal points and one hole: the lift of the
puncture lies over a hole, the lifts of the two marked points of the boundary do not. -/
theorem card_hole_digon :
    IsHoleCusp (puncture 2) ∧ (∀ n : ℤ, ¬ IsHoleCusp (vertex 2 n)) ∧
      Nat.card (Hole (Multiplicative ℤ) (Cusp 2)) = 1 := by
  have h1 : IsHoleCusp (puncture 2) := by
    intro d hd
    induction d using cusp_cases with
    | hp => exact absurd rfl hd
    | hv n =>
      refine ⟨⟨vertex 2 (n - 1), ?_⟩, ⟨vertex 2 (n + 1), ?_⟩⟩
      · rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
        exact Or.inr (Or.inl ⟨by omega, vertex_lt_puncture n⟩)
      · rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
        exact Or.inl ⟨by omega, vertex_lt_puncture _⟩
  have h2 : ∀ n : ℤ, ¬ IsHoleCusp (vertex 2 n) := by
    intro n hn
    obtain ⟨e, he⟩ := (hn (vertex 2 (n + 1))
      fun h => by have := vertex_injective 2 h; omega).1
    induction e using cusp_cases with
    | hp =>
      rw [PuncturedPolygon.sbtw_iff] at he
      rcases he with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact not_puncture_lt _ h
      · exact not_puncture_lt _ h
      · have := vertex_lt_vertex.mp h
        omega
    | hv m =>
      rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex, vertex_lt_vertex, vertex_lt_vertex] at he
      omega
  refine ⟨h1, h2, ?_⟩
  have : Unique (Hole (Multiplicative ℤ) (Cusp 2)) :=
    { default := Hole.ofCusp (puncture 2) fun g => by rwa [smul_puncture]
      uniq := fun k => by
        obtain ⟨c, hc, rfl⟩ := k.exists_ofCusp_eq
        have hc1 := hc 1
        rw [one_smul] at hc1
        induction c using cusp_cases with
        | hp => rfl
        | hv n => exact absurd hc1 (h2 n) }
  exact Nat.card_unique

/-- Value. On the digon with one puncture every ideal triangulation gives two elements of the
parameter set, for the two orientations of the boundary of the hole; the triangulation by the
two arcs from the marked points to the puncture is an example.  No orientation is chosen at
the two marked points of the boundary. -/
theorem card_edges_digon :
    (∃ x : ParameterSet (Multiplicative ℤ) (modelProj (Multiplicative ℤ) (Cusp 2) (Fin 4))
      (modelCusp (Multiplicative ℤ) (Cusp 2) (Fin 4)),
        s(vertex 2 0, puncture 2) ∈ x.edges ∧ s(vertex 2 1, puncture 2) ∈ x.edges) ∧
      ∀ x₀ : ParameterSet (Multiplicative ℤ) (modelProj (Multiplicative ℤ) (Cusp 2) (Fin 4))
        (modelCusp (Multiplicative ℤ) (Cusp 2) (Fin 4)),
        Nat.card {x : ParameterSet (Multiplicative ℤ)
          (modelProj (Multiplicative ℤ) (Cusp 2) (Fin 4))
          (modelCusp (Multiplicative ℤ) (Cusp 2) (Fin 4)) // x.edges = x₀.edges} = 2 := by
  refine ⟨⟨digon.parameter 1, isSome_digonLabel_vertex_puncture 0,
    isSome_digonLabel_vertex_puncture 1⟩, fun x₀ => ?_⟩
  rw [x₀.card_edges_eq, card_hole_digon.2.2]
  rfl

end Digon

end ParameterSetSanity

end FareySet
