import Canon.TuraevViro.Extended.DiscClosure

/-!
# Tests for triangulated surfaces closed by discs

* A positively oriented triangle with the marked point at its vertex `0`, closed by one disc: a
  sphere with three vertices, three edges and two faces, whose triangle runs `0, 1, 2` and whose
  disc runs `0, 2, 1` from the marked point.
* A square of two positive triangles closed by one disc, where the rotation about a corner
  runs anticlockwise; the closed triangle has genus `0`.
* The prism closed by two discs, a sphere with two discs; two discs that meet in a point, a
  disc pinched at a vertex and a disc around a single edge are no decompositions.
* The solid tetrahedron is no decomposition of a surface: the complex is two-dimensional.
* No decomposition has the disc starting at another vertex than the marked one, and none of a
  triangle has two discs.
* The positive dart of an edge starts at the larger vertex, and an edge is its increasing pair.
-/

namespace TuraevViro.DiscClosureSanity

open PreAbstractSimplicialComplex

/-- The complex of one triangle. -/
abbrev triangle : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

/-- The positive orderings of the triangle: the cyclic ones. -/
abbrev positive : Set (Fin 3 → Fin 3) :=
  {![0, 1, 2], ![1, 2, 0], ![2, 0, 1]}

/-- A pair of distinct vertices is a dart. -/
abbrev dart (a b : Fin 3) (h : a ≠ b) : triangle.Dart :=
  ⟨(a, b), h, Finset.insert_nonempty _ _⟩

local instance decidableDart (p : Fin 3 × Fin 3) :
    Decidable (p.1 ≠ p.2 ∧ {p.1, p.2} ∈ triangle.faces) :=
  decidable_of_iff (p.1 ≠ p.2) ⟨fun h => ⟨h, Finset.insert_nonempty _ _⟩, And.left⟩

/-- The dart at the same vertex towards the third one. -/
def turn (d : triangle.Dart) : triangle.Dart :=
  dart d.1.1 (-(d.1.1 + d.1.2)) (by obtain ⟨⟨a, b⟩, h, _⟩ := d; revert h; revert a b; decide)

theorem turn_turn : ∀ d : triangle.Dart, turn (turn d) = d := by decide

/-- The only ordered triangle. -/
abbrev face012 : triangle.OrdTriangle :=
  ⟨(0, 1, 2), by decide, by decide, Finset.insert_nonempty _ _⟩

theorem eq_face012 (t : triangle.OrdTriangle) : t = face012 := by
  obtain ⟨⟨x, y, z⟩, h, h', h''⟩ := t
  have key : ∀ x y z : Fin 3, x < y → y < z → x = 0 ∧ y = 1 ∧ z = 2 := by decide
  obtain ⟨rfl, rfl, rfl⟩ := key x y z h h'
  rfl

theorem face012_mem : ![face012.1.1, face012.1.2.1, face012.1.2.2] ∈ positive :=
  Or.inl rfl

/-- A positively ordered triangle takes its sides forwards. -/
theorem side_of_mem {m : ℕ} {K : PreAbstractSimplicialComplex (Fin m)}
    {Q : Set (Fin 3 → Fin m)}
    (t : K.OrdTriangle) {inst : Decidable (![t.1.1, t.1.2.1, t.1.2.2] ∈ Q)}
    (h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ Q) (i : Fin 3) :
    t.side (@decide _ inst) i = t.side true i :=
  congrArg (fun b => t.side b i) (@decide_eq_true _ inst h)

/-- The sphere made of a positively oriented triangle and a disc marked at its vertex `0`. -/
def closedTriangle : DiscClosure triangle positive (fun _ : Fin 1 => (0 : Fin 3)) where
  rot := Function.Involutive.toPerm turn turn_turn
  face d := if d.1.2 = d.1.1 + 1 then Sum.inl face012 else Sum.inr 0
  discBase _ := dart 0 2 (by decide)
  vert_surjective := by decide
  card_le_three s _ := (Finset.card_le_univ s).trans (by simp)
  vert_eq_iff := by decide +kernel
  face_eq_iff d d' := by
    have h : ∀ d d' : triangle.Dart, (d.1.2 = d.1.1 + 1 ↔ d'.1.2 = d'.1.1 + 1) ↔
        ((Function.Involutive.toPerm turn turn_turn)⁻¹ * Dart.flip triangle).SameCycle d d' := by
      decide +kernel
    rw [← h d d']
    split_ifs <;> simp [*]
  face_side t := by
    obtain rfl := eq_face012 t
    refine (congrArg (fun d : triangle.Dart =>
      if d.1.2 = d.1.1 + 1 then Sum.inl face012 else Sum.inr 0)
      (side_of_mem face012 face012_mem 0)).trans rfl
  next_side t i := by
    obtain rfl := eq_face012 t
    have h : ∀ i, ((Function.Involutive.toPerm turn turn_turn)⁻¹ * Dart.flip triangle)
        (face012.side true i) = face012.side true (i + 1) := by decide +kernel
    exact ((congrArg _ (side_of_mem face012 face012_mem i)).trans (h i)).trans
      (side_of_mem face012 face012_mem (i + 1)).symm
  face_discBase j := by rw [if_neg (by decide), Fin.fin_one_eq_zero j]
  vert_discBase _ := rfl
  disc_vertex_inj d d' j j' hd hd' h := by
    have key : ∀ d d' : triangle.Dart, ¬ d.1.2 = d.1.1 + 1 → ¬ d'.1.2 = d'.1.1 + 1 →
        d.1.1 = d'.1.1 → d = d' := by decide
    refine key d d' (fun h1 => ?_) (fun h1 => ?_) h
    · rw [if_pos h1] at hd; cases hd
    · rw [if_pos h1] at hd'; cases hd'
  disc_opposite d j hd := by
    have key : ∀ d : triangle.Dart, ¬ d.1.2 = d.1.1 + 1 → d.swap.1.2 = d.swap.1.1 + 1 := by decide
    refine ⟨face012, if_pos (key d fun h1 => ?_)⟩
    rw [if_pos h1] at hd; cases hd

/-- The positive triangle has its sides in the order `0, 1, 2`, to its left. -/
theorem closedTriangle_walk_triangle :
    (StringNet.walk closedTriangle.toMap (closedTriangle.base.1 (Sum.inl face012))).map
      (fun d => d.1) = [(0, 1), (1, 2), (2, 0)] := by
  refine (congrArg (List.map _) (closedTriangle.walk_triangle face012)).trans ?_
  exact congrArg₂ List.cons (congrArg Subtype.val (side_of_mem face012 face012_mem 0))
    (congrArg₂ List.cons (congrArg Subtype.val (side_of_mem face012 face012_mem 1))
      (congrArg₂ List.cons (congrArg Subtype.val (side_of_mem face012 face012_mem 2)) rfl))

/-- The disc runs `0, 2, 1` from the marked point, against the triangle. -/
theorem closedTriangle_disc :
    (closedTriangle.base.1 (Sum.inr 0)).1 = (0, 2) ∧
      ((closedTriangle.rot⁻¹ * Dart.flip triangle) (closedTriangle.base.1 (Sum.inr 0))).1 =
        (2, 1) := by
  refine ⟨rfl, ?_⟩
  decide +kernel

/-- Example. The triangle with a disc marked at its vertex `0` is a decomposition. -/
theorem closedTriangle_nonempty :
    Nonempty (DiscClosure triangle positive (fun _ : Fin 1 => (0 : Fin 3))) :=
  ⟨closedTriangle⟩

/-- The two faces differ, and every edge separates the triangle from the disc. -/
theorem closedTriangle_face_flip (d : triangle.Dart) :
    closedTriangle.toMap.face (closedTriangle.toMap.flip d) ≠ closedTriangle.toMap.face d := by
  have h : ∀ d : triangle.Dart, (d.swap.1.2 = d.swap.1.1 + 1) ↔ ¬ d.1.2 = d.1.1 + 1 := by decide
  show (if d.swap.1.2 = d.swap.1.1 + 1 then _ else _) ≠ (if d.1.2 = d.1.1 + 1 then _ else _)
  by_cases hd : d.1.2 = d.1.1 + 1
  · rw [if_pos hd, if_neg fun h' => (h d).1 h' hd]; simp
  · rw [if_neg hd, if_pos ((h d).2 hd)]; simp

/-- The positive dart of the edge `{0, 2}` runs from `2` to `0`, and the edge is `(0, 2)`. -/
theorem closedTriangle_orientation :
    closedTriangle.orientation.1 (dart 2 0 (by decide)) = true ∧
      closedTriangle.orientation.1 (dart 0 2 (by decide)) = false ∧
      (closedTriangle.toMap.edge (dart 2 0 (by decide))).1 = (0, 2) ∧
      closedTriangle.toMap.vert (dart 2 0 (by decide)) = 2 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- A disc starts at its marked vertex. -/
theorem discBase_starts (v : Fin 1 → Fin 3) (S : DiscClosure triangle positive v) :
    (S.base.1 (Sum.inr 0)).1.1 = v 0 :=
  S.vert_discBase 0

/-- In every decomposition a side of the triangle has the triangle on its left and the next side
of the triangle after it. -/
theorem face_next (v : Fin 1 → Fin 3) (S : DiscClosure triangle positive v) :
    S.face (dart 0 1 (by decide)) = Sum.inl face012 ∧
      (S.rot⁻¹ * Dart.flip triangle) (dart 0 1 (by decide)) = dart 1 2 (by decide) := by
  exact ⟨(congrArg S.face (side_of_mem face012 face012_mem 0).symm).trans (S.face_side face012),
    ((congrArg _ (side_of_mem face012 face012_mem 0).symm).trans (S.next_side face012 0)).trans
      (side_of_mem face012 face012_mem 1)⟩

/-- A triangle has no closure with two discs: every dart would lie on the triangle or on one of
two discs, and at most three darts are left for the discs, forming one orbit. -/
theorem not_two_discs (v : Fin 2 → Fin 3) : IsEmpty (DiscClosure triangle positive v) := by
  refine ⟨fun S => ?_⟩
  have hs : ∀ i, S.face (face012.side true i) = Sum.inl face012 := by
    intro i
    have h : S.face (face012.side true 0) = Sum.inl face012 :=
      (congrArg S.face (side_of_mem face012 face012_mem 0).symm).trans (S.face_side face012)
    have h' : ∀ i, (S.rot⁻¹ * Dart.flip triangle) (face012.side true i) =
        face012.side true (i + 1) := fun i =>
      ((congrArg _ (side_of_mem face012 face012_mem i).symm).trans (S.next_side face012 i)).trans
        (side_of_mem face012 face012_mem (i + 1))
    fin_cases i
    · exact h
    · exact ((S.face_eq_iff _ _).2 ⟨1, by simpa using h' 0⟩).symm.trans h
    · exact ((S.face_eq_iff _ _).2 ⟨2, by
        rw [zpow_ofNat, pow_two, Equiv.Perm.mul_apply, h' 0]; exact h' 1⟩).symm.trans h
  have key : ∀ d : triangle.Dart, (∃ i, face012.side true i = d) ∨
      d = dart 1 0 (by decide) ∨ d = dart 2 1 (by decide) ∨ d = dart 0 2 (by decide) := by decide
  have hnext : ∀ d : triangle.Dart, (S.rot⁻¹ * Dart.flip triangle) d ≠ d := by
    intro d hd
    have hr : S.rot d = d.swap := by
      have := congrArg S.rot hd
      simpa [Dart.flip_apply] using this.symm
    have hv := (S.vert_eq_iff d (S.rot d)).2 ⟨1, by simp⟩
    rw [hr] at hv
    exact d.2.1 hv
  let b : Fin 2 → triangle.Dart := S.discBase
  have hb : ∀ j, S.face (b j) = Sum.inr j := S.face_discBase
  have hnot : ∀ j i, face012.side true i ≠ b j := fun j i h => by
    have := hs i
    rw [h, hb j] at this
    exact Sum.inr_ne_inl this
  have hcount : ∀ x y x' y' : triangle.Dart, (∀ i, face012.side true i ≠ x) →
      (∀ i, face012.side true i ≠ y) → (∀ i, face012.side true i ≠ x') →
      (∀ i, face012.side true i ≠ y') → x ≠ y → x' ≠ y' →
        x = x' ∨ x = y' ∨ y = x' ∨ y = y' := by
    intro x y x' y' hx hy hx' hy' hxy hxy'
    have key' : ∀ z, (∀ i, face012.side true i ≠ z) → z = dart 1 0 (by decide) ∨
        z = dart 2 1 (by decide) ∨ z = dart 0 2 (by decide) := fun z hz =>
      (key z).resolve_left fun ⟨i, hi⟩ => hz i hi
    rcases key' x hx with e | e | e <;> rcases key' y hy with f | f | f <;>
      rcases key' x' hx' with g | g | g <;> rcases key' y' hy' with h | h | h <;>
      first
        | exact absurd (e.trans f.symm) hxy
        | exact absurd (g.trans h.symm) hxy'
        | exact Or.inl (e.trans g.symm)
        | exact Or.inr (Or.inl (e.trans h.symm))
        | exact Or.inr (Or.inr (Or.inl (f.trans g.symm)))
        | exact Or.inr (Or.inr (Or.inr (f.trans h.symm)))
  let c : Fin 2 → triangle.Dart := fun j => (S.rot⁻¹ * Dart.flip triangle) (b j)
  have hc : ∀ j, S.face (c j) = Sum.inr j := fun j =>
    ((S.face_eq_iff _ _).2 ⟨1, by simp [c]⟩).symm.trans (hb j)
  have hcnot : ∀ j i, face012.side true i ≠ c j := fun j i h => by
    have := hs i
    rw [h, hc j] at this
    exact Sum.inr_ne_inl this
  rcases hcount (b 0) (c 0) (b 1) (c 1) (hnot 0) (hcnot 0) (hnot 1) (hcnot 1)
    (hnext (b 0)).symm (hnext (b 1)).symm with h | h | h | h
  · exact absurd ((hb 0).symm.trans ((congrArg S.face h).trans (hb 1))) (by simp)
  · exact absurd ((hb 0).symm.trans ((congrArg S.face h).trans (hc 1))) (by simp)
  · exact absurd ((hc 0).symm.trans ((congrArg S.face h).trans (hb 1))) (by simp)
  · exact absurd ((hc 0).symm.trans ((congrArg S.face h).trans (hc 1))) (by simp)

/-- The closed triangle is a sphere: three vertices, three edges and two faces, connected. -/
theorem closedTriangle_hasGenus : closedTriangle.toMap.HasGenus 0 := by
  refine ⟨⟨dart 0 1 (by decide)⟩, ?_, ?_⟩
  · have key : ∀ d d' : triangle.Dart, d' = d ∨ d' = turn d ∨ d' = d.swap ∨ d' = turn d.swap ∨
        d' = (turn d).swap ∨ d' = turn ((turn d).swap) := by decide
    intro d d'
    have hr : closedTriangle.toMap.rot ∈
        Subgroup.closure {closedTriangle.toMap.rot, closedTriangle.toMap.flip} :=
      Subgroup.subset_closure (Or.inl rfl)
    have hf : closedTriangle.toMap.flip ∈
        Subgroup.closure {closedTriangle.toMap.rot, closedTriangle.toMap.flip} :=
      Subgroup.subset_closure (Or.inr rfl)
    rcases key d d' with h | h | h | h | h | h
    · exact ⟨1, one_mem _, h.symm⟩
    · exact ⟨_, hr, h.symm⟩
    · exact ⟨_, hf, h.symm⟩
    · exact ⟨_, mul_mem hr hf, h.symm⟩
    · exact ⟨_, mul_mem hf hr, h.symm⟩
    · exact ⟨_, mul_mem hr (mul_mem hf hr), h.symm⟩
  · have hV : Nat.card (Fin 3) = 3 := by simp
    have hE : Nat.card triangle.OrdEdge = 3 := by
      have : ∀ e : triangle.OrdEdge, e.1 = (0, 1) ∨ e.1 = (0, 2) ∨ e.1 = (1, 2) := by
        rintro ⟨⟨a, b⟩, h, -⟩
        revert h
        revert a b
        decide
      rw [Nat.card_congr (Equiv.ofBijective
        (fun k : Fin 3 => (![⟨(0, 1), by decide, Finset.insert_nonempty _ _⟩,
          ⟨(0, 2), by decide, Finset.insert_nonempty _ _⟩,
          ⟨(1, 2), by decide, Finset.insert_nonempty _ _⟩] : Fin 3 → triangle.OrdEdge) k)
        ⟨?_, ?_⟩).symm, Nat.card_fin]
      · intro a b h
        have key : ∀ a b : Fin 3, (![(0, 1), (0, 2), (1, 2)] : Fin 3 → Fin 3 × Fin 3) a =
            ![(0, 1), (0, 2), (1, 2)] b → a = b := by decide
        apply key
        fin_cases a <;> fin_cases b <;> exact congrArg Subtype.val h
      · intro e
        rcases this e with h | h | h
        exacts [⟨0, Subtype.ext h.symm⟩, ⟨1, Subtype.ext h.symm⟩, ⟨2, Subtype.ext h.symm⟩]
    have hF : Nat.card (triangle.OrdTriangle ⊕ Fin 1) = 2 := by
      have : Unique triangle.OrdTriangle := ⟨⟨face012⟩, eq_face012⟩
      rw [Nat.card_sum, Nat.card_unique, Nat.card_fin]
    rw [hV, hE, hF]
    norm_num

/-- In every closure a dart leaves its first vertex, its other end leaves the second one, and
both name the same increasing pair as their edge. -/
theorem toMap_ends {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) (d : K.Dart) :
    S.toMap.vert (S.toMap.flip d) = d.1.2 ∧ S.toMap.edge (S.toMap.flip d) = S.toMap.edge d ∧
      (d.1.1 < d.1.2 → (S.toMap.edge d).1 = d.1) := by
  refine ⟨rfl, (S.toMap.edge_eq_iff _ _).2 (Or.inr (S.toMap.flip_flip d).symm), fun h => ?_⟩
  show (Dart.edge d).1 = d.1
  exact congrArg Subtype.val (dif_pos h)

/-- Two triangles `0, 1, 2` and `0, 2, 3` sharing the edge `0, 2`. -/
abbrev square : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 2, 3})}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp (fun h => Finset.Subset.trans hts h) fun h => Finset.Subset.trans hts h⟩⟩

/-- Both triangles run forwards. -/
abbrev squarePositive : Set (Fin 3 → Fin 4) :=
  {![0, 1, 2], ![1, 2, 0], ![2, 0, 1], ![0, 2, 3], ![2, 3, 0], ![3, 0, 2]}

local instance decidableSquareDart (p : Fin 4 × Fin 4) :
    Decidable (p.1 ≠ p.2 ∧ {p.1, p.2} ∈ square.faces) :=
  decidable_of_iff (p.1 ≠ p.2 ∧ (({p.1, p.2} : Finset (Fin 4)) ⊆ {0, 1, 2} ∨
      ({p.1, p.2} : Finset (Fin 4)) ⊆ {0, 2, 3}))
    (and_congr_right fun _ => ⟨fun h => ⟨Finset.insert_nonempty _ _, h⟩, And.right⟩)

/-- The second end of the next dart anticlockwise in the square with corners `0, 1, 2, 3`
anticlockwise, given both ends of a dart. -/
def squareTurn : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![2, 1, 0, 3], ![1, 3, 2, 0], ![2, 1, 0, 3]]

theorem squareTurn_mem : ∀ d : square.Dart,
    d.1.1 ≠ squareTurn d.1.1 d.1.2 ∧ {d.1.1, squareTurn d.1.1 d.1.2} ∈ square.faces := by
  have h : ∀ d : square.Dart, d.1.1 ≠ squareTurn d.1.1 d.1.2 ∧
      (({d.1.1, squareTurn d.1.1 d.1.2} : Finset (Fin 4)) ⊆ {0, 1, 2} ∨
        ({d.1.1, squareTurn d.1.1 d.1.2} : Finset (Fin 4)) ⊆ {0, 2, 3}) := by decide +kernel
  exact fun d => ⟨(h d).1, Finset.insert_nonempty _ _, (h d).2⟩

/-- The rotation of the square about the first vertex of a dart. -/
noncomputable def squareRot : Equiv.Perm square.Dart :=
  Equiv.ofBijective (fun d => ⟨(d.1.1, squareTurn d.1.1 d.1.2), squareTurn_mem d⟩)
    (Finite.injective_iff_bijective.1 (by decide +kernel))

theorem squareRot_apply (d : square.Dart) :
    (squareRot d).1 = (d.1.1, squareTurn d.1.1 d.1.2) := rfl

/-- The triangle `0, 1, 2` of the square. -/
abbrev square012 : square.OrdTriangle :=
  ⟨(0, 1, 2), by decide, by decide, Finset.insert_nonempty _ _, Or.inl (by decide)⟩

/-- The triangle `0, 2, 3` of the square. -/
abbrev square023 : square.OrdTriangle :=
  ⟨(0, 2, 3), by decide, by decide, Finset.insert_nonempty _ _, Or.inr (by decide)⟩

theorem eq_square012_or (t : square.OrdTriangle) : t = square012 ∨ t = square023 := by
  obtain ⟨⟨x, y, z⟩, h, h', -, h''⟩ := t
  have key : ∀ x y z : Fin 4, x < y → y < z →
      (({x, y, z} : Finset (Fin 4)) ⊆ {0, 1, 2} ∨ ({x, y, z} : Finset (Fin 4)) ⊆ {0, 2, 3}) →
      x = 0 ∧ y = 1 ∧ z = 2 ∨ x = 0 ∧ y = 2 ∧ z = 3 := by decide
  rcases key x y z h h' h'' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [Or.inl rfl, Or.inr rfl]

/-- The 2-cell to the left of a dart of the square, `2` standing for the disc. -/
def squareCell : Fin 4 → Fin 4 → Fin 3 :=
  ![![2, 0, 1, 2], ![2, 2, 0, 2], ![0, 2, 2, 1], ![1, 2, 2, 2]]

/-- The square closed by one disc marked at its corner `1`, with the rotation anticlockwise. -/
noncomputable def closedSquare : DiscClosure square squarePositive (fun _ : Fin 1 => (1 : Fin 4))
    where
  rot := squareRot
  face d := (![Sum.inl square012, Sum.inl square023, Sum.inr 0] : Fin 3 → _)
    (squareCell d.1.1 d.1.2)
  discBase _ := ⟨(1, 0), by decide, Finset.insert_nonempty _ _, Or.inl (by decide)⟩
  vert_surjective := by decide
  card_le_three s hs := hs.2.elim (fun h => (Finset.card_le_card h).trans (by decide))
    fun h => (Finset.card_le_card h).trans (by decide)
  vert_eq_iff := by
    have h : ∀ d d' : square.Dart, d.1.1 = d'.1.1 → d' = d ∨ d' = squareRot d ∨
        d' = squareRot (squareRot d) := by
      intro d d'
      simp only [Subtype.ext_iff, squareRot_apply]
      revert d d'
      decide +kernel
    intro d d'
    constructor
    · intro e
      rcases h d d' e with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩
      induction i using Int.induction_on with
      | zero => rfl
      | succ i hi =>
        rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, squareRot_apply]
        exact hi
      | pred i hi =>
        have e := squareRot_apply ((squareRot ^ (-(i : ℤ) - 1)) d)
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at e
        exact hi.trans (by rw [e])
  face_eq_iff := by
    have hinj : Function.Injective
        (![Sum.inl square012, Sum.inl square023, Sum.inr 0] :
          Fin 3 → square.OrdTriangle ⊕ Fin 1) := by
      intro a b h
      have key : ∀ a b : Fin 3, (![Sum.inl (0, 1, 2), Sum.inl (0, 2, 3), Sum.inr 0] :
          Fin 3 → (Fin 4 × Fin 4 × Fin 4) ⊕ Fin 1) a =
            ![Sum.inl (0, 1, 2), Sum.inl (0, 2, 3), Sum.inr 0] b → a = b := by decide
      apply key
      fin_cases a <;> fin_cases b <;> exact congrArg (Sum.map Subtype.val id) h
    have hstep : ∀ e e' : square.Dart, (squareRot⁻¹ * Dart.flip square) e = e' ↔
        (e'.1.1, squareTurn e'.1.1 e'.1.2) = (e.1.2, e.1.1) := by
      intro e e'
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, Subtype.ext_iff, squareRot_apply]
      exact eq_comm
    have hcell : ∀ e e' : square.Dart, (e'.1.1, squareTurn e'.1.1 e'.1.2) = (e.1.2, e.1.1) →
        squareCell e.1.1 e.1.2 = squareCell e'.1.1 e'.1.2 := by decide +kernel
    have hnext : ∀ d d' : square.Dart, squareCell d.1.1 d.1.2 = squareCell d'.1.1 d'.1.2 →
        ∀ a b c : square.Dart, (a.1.1, squareTurn a.1.1 a.1.2) = (d.1.2, d.1.1) →
          (b.1.1, squareTurn b.1.1 b.1.2) = (a.1.2, a.1.1) →
          (c.1.1, squareTurn c.1.1 c.1.2) = (b.1.2, b.1.1) →
          d' = d ∨ d' = a ∨ d' = b ∨ d' = c := by decide +kernel
    intro d d'
    rw [hinj.eq_iff]
    constructor
    · intro e
      have ha := (hstep d _).1 rfl
      have hb := (hstep ((squareRot⁻¹ * Dart.flip square) d) _).1 rfl
      have hc := (hstep ((squareRot⁻¹ * Dart.flip square)
        ((squareRot⁻¹ * Dart.flip square) d)) _).1 rfl
      rcases hnext d d' e _ _ _ ha hb hc with h | h | h | h <;> subst h
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · rintro ⟨i, rfl⟩
      induction i using Int.induction_on with
      | zero => rfl
      | succ i hi =>
        rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one]
        exact hi.trans (hcell _ _ ((hstep _ _).1 rfl))
      | pred i hi =>
        refine hi.trans (hcell _ _ ((hstep _ _).1 ?_)).symm
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
  face_side t := by
    rcases eq_square012_or t with rfl | rfl
    · rw [side_of_mem square012 (Or.inl rfl)]
      rfl
    · rw [side_of_mem square023 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
      rfl
  next_side t i := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, Subtype.ext_iff, squareRot_apply]
    rcases eq_square012_or t with rfl | rfl
    · rw [side_of_mem square012 (Or.inl rfl), side_of_mem square012 (Or.inl rfl)]
      fin_cases i <;> rfl
    · rw [side_of_mem square023 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        side_of_mem square023 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
      fin_cases i <;> rfl
  face_discBase j := by
    rw [Fin.fin_one_eq_zero j]
    rfl
  vert_discBase _ := rfl
  disc_vertex_inj d d' j j' hd hd' h := by
    have key : ∀ e e' : square.Dart, squareCell e.1.1 e.1.2 = 2 → squareCell e'.1.1 e'.1.2 = 2 →
        e.1.1 = e'.1.1 → e = e' := by decide +kernel
    have hc : ∀ i : Fin 3, ∀ j : Fin 1,
        (![Sum.inl square012, Sum.inl square023, Sum.inr 0] : Fin 3 → _) i = Sum.inr j → i = 2 := by
      intro i j hij
      fin_cases i <;> first | rfl | simp at hij
    exact key d d' (hc _ _ hd) (hc _ _ hd') h
  disc_opposite d j hd := by
    have key : ∀ e : square.Dart, squareCell e.1.1 e.1.2 = 2 →
        squareCell e.1.2 e.1.1 = 0 ∨ squareCell e.1.2 e.1.1 = 1 := by decide +kernel
    have hc : ∀ i : Fin 3, ∀ j : Fin 1,
        (![Sum.inl square012, Sum.inl square023, Sum.inr 0] : Fin 3 → _) i = Sum.inr j → i = 2 := by
      intro i j hij
      fin_cases i <;> first | rfl | simp at hij
    rcases key d (hc _ _ hd) with h | h
    · exact ⟨square012, congrArg
        (![Sum.inl square012, Sum.inl square023, Sum.inr 0] : Fin 3 → _) h⟩
    · exact ⟨square023, congrArg
        (![Sum.inl square012, Sum.inl square023, Sum.inr 0] : Fin 3 → _) h⟩

/-- Around the corner `0` of the square the darts follow one another anticlockwise, towards
`1`, `2`, `3`, and the disc runs `1, 0, 3, 2` from its marked point. -/
theorem closedSquare_rot :
    (closedSquare.toMap.rot ⟨(0, 1), by decide, Finset.insert_nonempty _ _,
        Or.inl (by decide)⟩).1 = (0, 2) ∧
      closedSquare.toMap.face ⟨(0, 3), by decide, Finset.insert_nonempty _ _,
        Or.inr (by decide)⟩ = Sum.inr 0 ∧
      closedSquare.toMap.face ⟨(3, 0), by decide, Finset.insert_nonempty _ _,
        Or.inr (by decide)⟩ = Sum.inl square023 :=
  ⟨rfl, rfl, rfl⟩

/-- The complex of one edge. -/
abbrev segment : PreAbstractSimplicialComplex (Fin 2) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

/-- Non-example. A disc around a single edge is no embedded disc: its closure would be the whole
sphere, with the edge in its interior. -/
theorem segment_no_disc (a : Fin 2) :
    IsEmpty (DiscClosure segment ∅ (fun _ : Fin 1 => a)) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨t, -⟩ := S.disc_opposite _ _ (S.face_discBase 0)
  have h1 : t.1.1 < t.1.2.1 := t.2.1
  have h2 : t.1.2.1 < t.1.2.2 := t.2.2.1
  omega

/-- Two triangles `0, 1, 2` and `0, 3, 4` with one vertex in common. -/
abbrev bowtie : PreAbstractSimplicialComplex (Fin 5) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 3, 4})}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ ht h => ⟨h, hs.2.imp (subset_trans ht) (subset_trans ht)⟩⟩

/-- Both triangles are positive. -/
abbrev bowtiePositive : Set (Fin 3 → Fin 5) :=
  {![0, 1, 2], ![1, 2, 0], ![2, 0, 1], ![0, 3, 4], ![3, 4, 0], ![4, 0, 3]}

/-- A dart with a triangle on its left is one of the three sides of that triangle, taken forwards
when the triangle is positively ordered and backwards otherwise. -/
theorem side_of_face_eq {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) {d : K.Dart}
    {t : K.OrdTriangle} (h : S.face d = Sum.inl t) :
    ∃ i, (![t.1.1, t.1.2.1, t.1.2.2] ∈ P ∧ t.side true i = d) ∨
      (![t.1.1, t.1.2.1, t.1.2.2] ∉ P ∧ t.side false i = d) := by
  classical
  obtain ⟨z, hz⟩ := (S.face_eq_iff _ d).1 ((S.face_side t).trans h.symm)
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)
  set f := S.rot⁻¹ * Dart.flip K with hf
  have hn : ∀ i, f (t.side b i) = t.side b (i + 1) := S.next_side t
  have key : ∀ z : ℤ, ∃ i, (f ^ z) (t.side b 0) = t.side b i := by
    intro z
    induction z using Int.induction_on with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨i + 1, ?_⟩
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hi, hn]
    | pred m ih =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨i - 1, ?_⟩
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hi, Equiv.Perm.inv_def,
        Equiv.symm_apply_eq, hn, sub_add_cancel]
  obtain ⟨i, hi⟩ := key z
  have hd : t.side b i = d := hi.symm.trans hz
  by_cases hp : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P
  · exact ⟨i, Or.inl ⟨hp, by simpa [b, decide_eq_true hp] using hd⟩⟩
  · exact ⟨i, Or.inr ⟨hp, by simpa [b, decide_eq_false hp] using hd⟩⟩

/-- Non-example. The outer circle of two triangles with one vertex in common bounds no embedded
disc: it passes twice through the common vertex. -/
theorem bowtie_no_disc :
    IsEmpty (DiscClosure bowtie bowtiePositive (fun _ : Fin 1 => (0 : Fin 5))) := by
  refine ⟨fun S => ?_⟩
  let d : bowtie.Dart := ⟨(0, 2), by decide, Finset.insert_nonempty _ _, Or.inl (by decide)⟩
  let d' : bowtie.Dart := ⟨(0, 4), by decide, Finset.insert_nonempty _ _, Or.inr (by decide)⟩
  have key : ∀ e : bowtie.Dart, (e = d ∨ e = d') → S.face e = Sum.inr 0 := by
    intro e he
    rcases h : S.face e with t | j
    · exfalso
      obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t
      have hxyz : ∀ x y z : Fin 5, x < y → y < z →
          ({x, y, z} : Finset (Fin 5)) ⊆ {0, 1, 2} ∨ ({x, y, z} : Finset (Fin 5)) ⊆ {0, 3, 4} →
          (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (0, 3, 4) := by decide
      rcases hxyz x y z hxy hyz hf.2 with hv | hv <;> cases hv <;>
        obtain ⟨i, ⟨-, hi⟩ | ⟨hn, -⟩⟩ := side_of_face_eq S h <;>
        first
          | exact hn (by simp)
          | (fin_cases i <;> rcases he with rfl | rfl <;>
              simp [OrdTriangle.side, Dart.swap, d, d', Subtype.ext_iff] at hi)
    · rw [Fin.fin_one_eq_zero j]
  have := S.disc_vertex_inj d d' 0 0 (key d (Or.inl rfl)) (key d' (Or.inr rfl)) rfl
  simp [d, d', Subtype.ext_iff] at this

/-- The side surface of a triangular prism: six triangles between the circles `0, 1, 2` and
`3, 4, 5`. -/
abbrev prism : PreAbstractSimplicialComplex (Fin 6) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ ([{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}] : List (Finset (Fin 6))), s ⊆ t}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => ⟨h.1, Finset.Subset.trans hts h.2⟩⟩⟩

/-- The orderings of the six triangles that go round anticlockwise. -/
abbrev prismPositive : Set (Fin 3 → Fin 6) :=
  {s | (s 0, s 1, s 2) ∈ ([(0, 1, 3), (1, 3, 0), (3, 0, 1), (1, 4, 3), (4, 3, 1), (3, 1, 4), (1, 2, 4), (2, 4, 1), (4, 1, 2), (2, 5, 4), (5, 4, 2), (4, 2, 5), (2, 0, 5), (0, 5, 2), (5, 2, 0), (0, 3, 5), (3, 5, 0), (5, 0, 3)] :
    List (Fin 6 × Fin 6 × Fin 6))}

local instance decidablePrismDart (p : Fin 6 × Fin 6) :
    Decidable (p.1 ≠ p.2 ∧ {p.1, p.2} ∈ prism.faces) :=
  decidable_of_iff (p.1 ≠ p.2 ∧ ∃ t ∈ ([{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}] : List (Finset (Fin 6))),
      ({p.1, p.2} : Finset (Fin 6)) ⊆ t)
    (and_congr_right fun _ => ⟨fun h => ⟨Finset.insert_nonempty _ _, h⟩, And.right⟩)

/-- The third corner of the cell to the left of a dart of the prism closed by two discs. -/
def prismThird : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 3, 1, 5, 0, 2],
    ![2, 1, 4, 0, 3, 1],
    ![5, 0, 2, 2, 1, 4],
    ![1, 4, 3, 3, 5, 0],
    ![4, 2, 5, 1, 4, 3],
    ![3, 5, 0, 4, 2, 5]]

/-- The cell to the left of a dart: the six triangles, then the discs on `0, 1, 2` and on
`3, 4, 5`. -/
def prismCell : Fin 6 → Fin 6 → Fin 8 :=
  ![![0, 0, 6, 5, 0, 4],
    ![6, 0, 2, 0, 1, 0],
    ![4, 6, 0, 0, 2, 3],
    ![0, 1, 0, 0, 7, 5],
    ![0, 2, 3, 1, 0, 7],
    ![5, 0, 4, 7, 3, 0]]

theorem prismThird_mem : ∀ d : prism.Dart,
    (d.1.1 ≠ prismThird d.1.1 d.1.2 ∧ {d.1.1, prismThird d.1.1 d.1.2} ∈ prism.faces) ∧
      (d.1.1 ≠ prismThird d.1.2 d.1.1 ∧ {d.1.1, prismThird d.1.2 d.1.1} ∈ prism.faces) := by
  have h : ∀ d : prism.Dart,
      (d.1.1 ≠ prismThird d.1.1 d.1.2 ∧ ∃ t ∈ ([{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}] : List (Finset (Fin 6))),
        ({d.1.1, prismThird d.1.1 d.1.2} : Finset (Fin 6)) ⊆ t) ∧
      (d.1.1 ≠ prismThird d.1.2 d.1.1 ∧ ∃ t ∈ ([{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}] : List (Finset (Fin 6))),
        ({d.1.1, prismThird d.1.2 d.1.1} : Finset (Fin 6)) ⊆ t) := by decide +kernel
  exact fun d => ⟨⟨(h d).1.1, Finset.insert_nonempty _ _, (h d).1.2⟩,
    (h d).2.1, Finset.insert_nonempty _ _, (h d).2.2⟩

/-- The rotation of the closed prism. -/
def prismRot : Equiv.Perm prism.Dart where
  toFun d := ⟨(d.1.1, prismThird d.1.1 d.1.2), (prismThird_mem d).1⟩
  invFun d := ⟨(d.1.1, prismThird d.1.2 d.1.1), (prismThird_mem d).2⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem prism_triangles : ∀ x y z : Fin 6, x < y → y < z →
    (∃ t ∈ ([{0, 1, 3}, {1, 3, 4}, {1, 2, 4}, {2, 4, 5}, {0, 2, 5}, {0, 3, 5}] : List (Finset (Fin 6))), ({x, y, z} : Finset (Fin 6)) ⊆ t) →
      (x, y, z) = (0, 1, 3) ∨
        (x, y, z) = (0, 2, 5) ∨
        (x, y, z) = (0, 3, 5) ∨
        (x, y, z) = (1, 2, 4) ∨
        (x, y, z) = (1, 3, 4) ∨
        (x, y, z) = (2, 4, 5) := by
  decide +kernel

/-- The cell of an index. -/
def prismFace : Fin 8 → prism.OrdTriangle ⊕ Fin 2 :=
  ![Sum.inl ⟨(0, 1, 3), by decide, by decide, Finset.insert_nonempty _ _, by decide⟩, Sum.inl ⟨(1, 3, 4), by decide, by decide, Finset.insert_nonempty _ _, by decide⟩, Sum.inl ⟨(1, 2, 4), by decide, by decide, Finset.insert_nonempty _ _, by decide⟩, Sum.inl ⟨(2, 4, 5), by decide, by decide, Finset.insert_nonempty _ _, by decide⟩, Sum.inl ⟨(0, 2, 5), by decide, by decide, Finset.insert_nonempty _ _, by decide⟩, Sum.inl ⟨(0, 3, 5), by decide, by decide, Finset.insert_nonempty _ _, by decide⟩,
    Sum.inr 0, Sum.inr 1]

theorem prismFace_injective : Function.Injective prismFace := by
  intro a b h
  have key : ∀ a b : Fin 8, (![Sum.inl (0, 1, 3), Sum.inl (1, 3, 4), Sum.inl (1, 2, 4), Sum.inl (2, 4, 5), Sum.inl (0, 2, 5), Sum.inl (0, 3, 5), Sum.inr 0,
      Sum.inr 1] : Fin 8 → (Fin 6 × Fin 6 × Fin 6) ⊕ Fin 2) a =
        ![Sum.inl (0, 1, 3), Sum.inl (1, 3, 4), Sum.inl (1, 2, 4), Sum.inl (2, 4, 5), Sum.inl (0, 2, 5), Sum.inl (0, 3, 5), Sum.inr 0, Sum.inr 1] b →
      a = b := by decide
  apply key
  fin_cases a <;> fin_cases b <;> exact congrArg (Sum.map Subtype.val id) h

theorem le_prismCell_of_eq_inr : ∀ {i : Fin 8} {j : Fin 2}, prismFace i = Sum.inr j → 6 ≤ i := by
  intro i j h
  fin_cases i <;> first | decide | exact absurd h Sum.inl_ne_inr

/-- Example. The sphere with two discs: the prism with a disc on each circle, marked at `0` and
at `3`. -/
def closedPrism : DiscClosure prism prismPositive (![0, 3] : Fin 2 → Fin 6) where
  rot := prismRot
  face d := prismFace (prismCell d.1.1 d.1.2)
  discBase := ![⟨(0, 2), by decide, Finset.insert_nonempty _ _, by decide⟩,
    ⟨(3, 4), by decide, Finset.insert_nonempty _ _, by decide⟩]
  vert_surjective := by decide +kernel
  card_le_three s hs := by
    obtain ⟨t, ht, hst⟩ := hs.2
    exact (Finset.card_le_card hst).trans ((by decide : ∀ t ∈ ([{0, 1, 3}, {1, 3, 4}, {1, 2, 4},
      {2, 4, 5}, {0, 2, 5}, {0, 3, 5}] : List (Finset (Fin 6))), t.card ≤ 3) t ht)
  vert_eq_iff := by decide +kernel
  face_eq_iff d d' := by
    have h : ∀ d d' : prism.Dart, prismCell d.1.1 d.1.2 = prismCell d'.1.1 d'.1.2 ↔
        (prismRot⁻¹ * Dart.flip prism).SameCycle d d' := by decide +kernel
    rw [← h d d']
    exact prismFace_injective.eq_iff
  face_side t := by
    obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t
    rcases prism_triangles x y z hxy hyz hf.2 with h | h | h | h | h | h <;> cases h <;>
      simp [OrdTriangle.side, Dart.swap, prismCell, prismFace]
  next_side t i := by
    obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    rcases prism_triangles x y z hxy hyz hf.2 with h | h | h | h | h | h <;> cases h <;>
      fin_cases i <;>
      simp [OrdTriangle.side, Dart.swap, Dart.flip_apply, prismRot, prismThird]
  face_discBase j := by fin_cases j <;> rfl
  vert_discBase j := by fin_cases j <;> rfl
  disc_vertex_inj d d' j j' hd hd' h := by
    have key : ∀ e e' : prism.Dart, 6 ≤ prismCell e.1.1 e.1.2 → 6 ≤ prismCell e'.1.1 e'.1.2 →
        e.1.1 = e'.1.1 → e = e' := by decide +kernel
    exact key d d' (le_prismCell_of_eq_inr hd) (le_prismCell_of_eq_inr hd') h
  disc_opposite d j hd := by
    have key : ∀ e : prism.Dart, 6 ≤ prismCell e.1.1 e.1.2 → prismCell e.1.2 e.1.1 < 6 := by
      decide +kernel
    have hi : ∀ i : Fin 8, i < 6 → ∃ t, prismFace i = Sum.inl t := by
      intro i hi
      fin_cases i <;> first | exact ⟨_, rfl⟩ | exact absurd hi (by decide)
    exact hi _ (key d (le_prismCell_of_eq_inr hd))

/-- The two discs of the prism lie on different circles, `0, 2, 1` and `3, 4, 5`, each read from
its marked point. -/
theorem closedPrism_discs :
    closedPrism.toMap.face ⟨(2, 1), by decide, Finset.insert_nonempty _ _, by decide⟩ =
        Sum.inr 0 ∧
      closedPrism.toMap.face ⟨(5, 3), by decide, Finset.insert_nonempty _ _, by decide⟩ =
        Sum.inr 1 ∧
      (closedPrism.base.1 (Sum.inr 1)).1 = (3, 4) :=
  ⟨rfl, rfl, rfl⟩

/-- Four triangles filling a hexagon `0, 1, 2, 0, 4, 3` with two opposite corners at the
vertex `0`. -/
abbrev pinchedAnnulus : PreAbstractSimplicialComplex (Fin 5) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ ([{0, 1, 3}, {1, 2, 4}, {1, 3, 4}, {0, 2, 4}] : List (Finset (Fin 5))), s ⊆ t}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => ⟨h.1, Finset.Subset.trans hts h.2⟩⟩⟩

/-- The orderings of the four triangles that go round anticlockwise. -/
abbrev pinchedPositive : Set (Fin 3 → Fin 5) :=
  {s | (s 0, s 1, s 2) ∈ ([(0, 1, 3), (1, 3, 0), (3, 0, 1), (1, 2, 4), (2, 4, 1), (4, 1, 2), (1, 4, 3), (4, 3, 1), (3, 1, 4), (2, 0, 4), (0, 4, 2), (4, 2, 0)] :
    List (Fin 5 × Fin 5 × Fin 5))}

/-- Non-example. Two discs with a point in common are not disjoint: the circles `0, 2, 1` and
`0, 3, 4` of the pinched annulus, which meet at `0`, cannot both be closed by discs. -/
theorem pinchedAnnulus_no_discs :
    IsEmpty (DiscClosure pinchedAnnulus pinchedPositive (fun _ : Fin 2 => (0 : Fin 5))) := by
  refine ⟨fun S => ?_⟩
  let d : pinchedAnnulus.Dart := ⟨(0, 2), by decide, Finset.insert_nonempty _ _, by decide⟩
  let d' : pinchedAnnulus.Dart := ⟨(0, 3), by decide, Finset.insert_nonempty _ _, by decide⟩
  have key : ∀ e : pinchedAnnulus.Dart, (e = d ∨ e = d') → ∃ j, S.face e = Sum.inr j := by
    intro e he
    rcases h : S.face e with t | j
    · exfalso
      obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := t
      have hxyz : ∀ x y z : Fin 5, x < y → y < z →
          (∃ t ∈ ([{0, 1, 3}, {1, 2, 4}, {1, 3, 4}, {0, 2, 4}] : List (Finset (Fin 5))), ({x, y, z} : Finset (Fin 5)) ⊆ t) →
          (x, y, z) = (0, 1, 3) ∨ (x, y, z) = (0, 2, 4) ∨ (x, y, z) = (1, 2, 4) ∨ (x, y, z) = (1, 3, 4) := by
        decide +kernel
      rcases hxyz x y z hxy hyz hf.2 with hv | hv | hv | hv <;> cases hv <;>
        obtain ⟨i, ⟨hp, hi⟩ | ⟨hp, hi⟩⟩ := side_of_face_eq S h <;>
        first
          | (simp at hp; done)
          | (fin_cases i <;> rcases he with rfl | rfl <;>
              simp [OrdTriangle.side, Dart.swap, d, d', Subtype.ext_iff] at hi)
    · exact ⟨j, rfl⟩
  obtain ⟨j, hj⟩ := key d (Or.inl rfl)
  obtain ⟨j', hj'⟩ := key d' (Or.inr rfl)
  have := S.disc_vertex_inj d d' j j' hj hj' rfl
  simp [d, d', Subtype.ext_iff] at this

/-- The complex of the solid tetrahedron. -/
abbrev solid : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩

/-- Non-example. The solid tetrahedron is no closed surface, although its darts and triangles
are those of a sphere: it has a simplex above the triangles. -/
theorem solidTetrahedron_isEmpty (P : Set (Fin 3 → Fin 4)) :
    IsEmpty (DiscClosure solid P (Fin.elim0 : Fin 0 → Fin 4)) :=
  ⟨fun S => absurd (S.card_le_three Finset.univ Finset.univ_nonempty) (by decide)⟩

end TuraevViro.DiscClosureSanity
