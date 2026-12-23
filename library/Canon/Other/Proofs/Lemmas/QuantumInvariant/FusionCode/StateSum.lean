import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.ReverseUppers
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Sum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.TriangleStates
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.StateSum.Incidence
import Canon.Other.Proofs.Lemmas.StateSum.Multilinear

/-!
# The code of a triangulation computes the state sum

An upper circle for each edge follows its wire and a lower circle for each triangle reads its
sides. With the upper circles turned round the two sides of the circle of a triangle carry a state
and a dual state, and the four sides at one tetrahedron contract to its functional. So the value of
the code is the state sum times `K` to the number of vertices.

## Main definitions

* `Canon.FusionCode.IsTriangulationCode`: the code of a triangulation.

## Main results

* `Canon.FusionCode.IsTriangulationCode.categoryValue_eq`: its value.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.FusionCode

open Kuperberg StringNet StringNet.Block

universe w v u t i

variable {V : Type t} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V} {m m' n : ℕ}

/-- An upper circle for each edge follows its wire, a lower one for each triangle reads the sides
opposite the vertices `0`, `2`, `1`, the last crossing negative. -/
structure IsTriangulationCode (c : CrossingCode m m' n) (point : Fin n ≃ T.Simplex 2 × Fin 3)
    (edgeNo : Fin m ≃ T.Simplex 1) (triNo : Fin m' ≃ T.Simplex 2) : Prop where
  nodup_upper : ∀ a, (c.upper a).Nodup
  mem_upper : ∀ a p, p ∈ c.upper a ↔ triangleSide (point p) = edgeNo a
  isWireStep : ∀ a, ∀ p ∈ c.upper a, IsWireStep T (point p) (point ((c.upper a).formPerm p))
  lower_eq : ∀ j, c.lower j =
    [point.symm (triNo j, 0), point.symm (triNo j, 2), point.symm (triNo j, 1)]
  isPositive_eq : ∀ p, c.isPositive p = decide ((point p).2 ≠ 1)

/-- The segment that crosses one tetrahedron along one of its edges. -/
def segment (point : Fin n ≃ T.Simplex 2 × Fin 3) (a : T.Simplex 3 × Fin 6) : Fin n :=
  point.symm ((Equiv.ofBijective _ (wireTail_bijective T)).symm a)

/-- The segment at a side of a triangle in the tetrahedron on which the triangle has the given
sign. -/
def faceSegment (point : Fin n ≃ T.Simplex 2 × Fin 3) (s : T.Simplex 2) (ε : ℤˣ) (x : Fin 3) :
    Fin n :=
  segment point ((coface T s ε).1, faceSide (coface T s ε).2 x)

variable {point : Fin n ≃ T.Simplex 2 × Fin 3}

theorem segment_injective : Function.Injective (segment (T := T) point) :=
  point.symm.injective.comp (Equiv.ofBijective _ (wireTail_bijective T)).symm.injective

theorem segment_wireTail (p : Fin n) : segment point (wireTail T (point p)) = p :=
  (congrArg point.symm (Equiv.ofBijective_symm_apply_apply ..)).trans (point.symm_apply_apply p)

namespace IsTriangulationCode

variable {c : CrossingCode m m' n} {edgeNo : Fin m ≃ T.Simplex 1} {triNo : Fin m' ≃ T.Simplex 2}
  (h : IsTriangulationCode c point edgeNo triNo)

include h

theorem mem_lower (j : Fin m') (p : Fin n) : p ∈ c.lower j ↔ (point p).1 = triNo j := by
  simp only [h.lower_eq, List.mem_cons, List.not_mem_nil, or_false, Equiv.eq_symm_apply,
    Prod.ext_iff]
  have : ∀ x : Fin 3, x = 0 ∨ x = 2 ∨ x = 1 := by decide
  have := this (point p).2
  tauto

theorem isSimple : c.IsSimple where
  nodup_upper := h.nodup_upper
  nodup_lower j := by simp [h.lower_eq]
  existsUnique_upper p := ⟨edgeNo.symm (triangleSide (point p)),
    (h.mem_upper _ p).2 (edgeNo.apply_symm_apply _).symm,
    fun a ha => by rw [(h.mem_upper a p).1 ha, edgeNo.symm_apply_apply]⟩
  existsUnique_lower p := ⟨triNo.symm (point p).1,
    (h.mem_lower _ p).2 (triNo.apply_symm_apply _).symm,
    fun j hj => by rw [(h.mem_lower j p).1 hj, triNo.symm_apply_apply]⟩

/-- The segment in the tetrahedron which the wire enters is named by the next crossing. -/
theorem segment_wireHead (p : Fin n) :
    segment point (wireHead T (point p)) = c.reverseUppers.nextUpper.symm p := by
  obtain ⟨a, ha, -⟩ := h.isSimple.existsUnique_upper p
  rw [h.isSimple.nextUpper_symm_reverseUppers ha, wireHead_eq_wireTail T (h.isWireStep a p ha),
    segment_wireTail]

/-- On the reversed circles the side ends of a crossing are its segments in the two tetrahedra. -/
theorem sideEnd_eq (left : Bool) (s : T.Simplex 2) (x : Fin 3) :
    c.reverseUppers.sideEnd left (point.symm (s, x)) =
      (faceSegment point s (if left then 1 else -1) x, left == decide (x = 1)) := by
  have hp : c.reverseUppers.isPositive (point.symm (s, x)) = decide (x = 1) := by
    simp [CrossingCode.reverseUppers, h.isPositive_eq]
  have htail : segment point (wireTail T (s, x)) = point.symm (s, x) := by
    simpa using segment_wireTail (point := point) (point.symm (s, x))
  have hhead : segment point (wireHead T (s, x)) =
      c.reverseUppers.nextUpper.symm (point.symm (s, x)) := by
    simpa using h.segment_wireHead (point.symm (s, x))
  rw [CrossingCode.sideEnd, hp, ← hhead, ← htail, faceSegment]
  cases left <;> fin_cases x <;> rfl

theorem sideWord_false (j : Fin m') : c.reverseUppers.sideWord j false =
    [(faceSegment point (triNo j) (-1) 0, true), (faceSegment point (triNo j) (-1) 2, true),
      (faceSegment point (triNo j) (-1) 1, false)] := by
  show (c.lower j).map _ = _
  rw [h.lower_eq]
  simp [h.sideEnd_eq]

theorem sideWord_true (j : Fin m') : c.reverseUppers.sideWord j true =
    [(faceSegment point (triNo j) 1 1, true), (faceSegment point (triNo j) 1 2, false),
      (faceSegment point (triNo j) 1 0, false)] := by
  show (c.lower j).reverse.map _ = _
  rw [h.lower_eq]
  simp [h.sideEnd_eq]

end IsTriangulationCode

variable (point) {C : Type u}

/-- The colour of a segment at a labelling of the edges. -/
def segmentLabel (l : T.Simplex 1 → C) (p : Fin n) : C :=
  l (triangleSide (point p))

theorem segmentLabel_segment (l : T.Simplex 1 → C) (a : T.Simplex 3 × Fin 6) :
    segmentLabel point l (segment point a) = l (tetrahedronEdge a.1 a.2) := by
  obtain ⟨q, rfl⟩ := (wireTail_bijective T).2 a
  have : segment point (wireTail T q) = point.symm q := by
    simpa using segment_wireTail (point := point) (point.symm q)
  rw [this, segmentLabel, Equiv.apply_symm_apply]
  exact congrArg l (tetrahedronEdge_coface T q _).symm

theorem segmentLabel_faceSegment (l : T.Simplex 1 → C) (s : T.Simplex 2) (ε : ℤˣ) (x : Fin 3) :
    segmentLabel point l (faceSegment point s ε x) = l (triangleSide (s, x)) :=
  (segmentLabel_segment point l _).trans (congrArg l (tetrahedronEdge_coface T (s, x) ε))

/-- The colour is constant along the reversed circles. -/
theorem IsTriangulationCode.segmentLabel_nextUpper {c : CrossingCode m m' n}
    {edgeNo : Fin m ≃ T.Simplex 1} {triNo : Fin m' ≃ T.Simplex 2}
    (h : IsTriangulationCode c point edgeNo triNo) (l : T.Simplex 1 → C) (p : Fin n) :
    segmentLabel point l (c.reverseUppers.nextUpper p) = segmentLabel point l p := by
  obtain ⟨a, ha, ha'⟩ := h.isSimple.reverseUppers.exists_mem_upper_nextUpper p
  rw [segmentLabel, segmentLabel,
    (h.mem_upper a _).1 (List.mem_reverse.1 ha'), (h.mem_upper a _).1 (List.mem_reverse.1 ha)]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]
  [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (l : T.Simplex 1 → C)

/-- The states of a triangle on the right side of its circle. -/
def rightState (s : T.Simplex 2) : StateSum.faceSpace T l s ≃ₗ[k]
    (𝟙_ C ⟶ endsObject (segmentLabel point l) [(faceSegment point s (-1) 0, true),
      (faceSegment point s (-1) 2, true), (faceSegment point s (-1) 1, false)]) :=
  triangleStateEquiv k (segmentLabel_faceSegment point l s (-1) 0)
    (segmentLabel_faceSegment point l s (-1) 1) (segmentLabel_faceSegment point l s (-1) 2)

/-- A dual state of a triangle on the left side of its circle. -/
def leftState (s : T.Simplex 2) (y : StateSum.dualFaceSpace T l s) :
    𝟙_ C ⟶ endsObject (segmentLabel point l) [(faceSegment point s 1 1, true),
      (faceSegment point s 1 2, false), (faceSegment point s 1 0, false)] :=
  triangleDual (segmentLabel_faceSegment point l s 1 0) (segmentLabel_faceSegment point l s 1 1)
    (segmentLabel_faceSegment point l s 1 2) y

variable (k) in
/-- The block on a face of a tetrahedron. -/
def faceBlock (x : ∀ s, StateSum.faceSpace T l s) (y : ∀ s, StateSum.dualFaceSpace T l s)
    (q : T.Simplex 3 × Fin 4) : Block (segmentLabel point l) :=
  if T.inducedSign q = -1 then ⟨_, rightState (k := k) point l (q.1.face q.2) (x _)⟩
  else ⟨_, leftState point l (q.1.face q.2) (y _)⟩

variable {point}

/-- The block of a face with negative sign, at the segments of its tetrahedron. -/
theorem faceBlock_neg (x : ∀ s, StateSum.faceSpace T l s) (y : ∀ s, StateSum.dualFaceSpace T l s)
    {τ : T.Simplex 3} {f : Fin 4} (hε : T.inducedSign (τ, f) = -1) :
    faceBlock point k l x y (τ, f) = ⟨_, triangleStateEquiv k
      (p := segment point (τ, faceSide f 0)) (q := segment point (τ, faceSide f 2))
      (r := segment point (τ, faceSide f 1))
      ((segmentLabel_segment point l _).trans (congrArg l (triangleSide_face τ f 0).symm))
      ((segmentLabel_segment point l _).trans (congrArg l (triangleSide_face τ f 1).symm))
      ((segmentLabel_segment point l _).trans (congrArg l (triangleSide_face τ f 2).symm))
      (x (τ.face f))⟩ := by
  rw [faceBlock, if_pos hε]
  have key : ∀ (q : T.Simplex 3 × Fin 4) (s : T.Simplex 2), q = coface T s (-1) →
      ∀ h₀ h₁ h₂, (⟨_, rightState (k := k) point l s (x s)⟩ : Block (segmentLabel point l)) =
        ⟨_, triangleStateEquiv k (p := segment point (q.1, faceSide q.2 0))
          (q := segment point (q.1, faceSide q.2 2)) (r := segment point (q.1, faceSide q.2 1))
          h₀ h₁ h₂ (x s)⟩ := by
    rintro q s rfl h₀ h₁ h₂
    rfl
  exact key (τ, f) _ (eq_coface T rfl hε) _ _ _

/-- The block of a face with positive sign, at the segments of its tetrahedron. -/
theorem faceBlock_pos (x : ∀ s, StateSum.faceSpace T l s) (y : ∀ s, StateSum.dualFaceSpace T l s)
    {τ : T.Simplex 3} {f : Fin 4} (hε : T.inducedSign (τ, f) = 1) :
    faceBlock point k l x y (τ, f) = ⟨_, triangleDual
      (p := segment point (τ, faceSide f 0)) (q := segment point (τ, faceSide f 2))
      (r := segment point (τ, faceSide f 1))
      ((segmentLabel_segment point l _).trans (congrArg l (triangleSide_face τ f 0).symm))
      ((segmentLabel_segment point l _).trans (congrArg l (triangleSide_face τ f 1).symm))
      ((segmentLabel_segment point l _).trans (congrArg l (triangleSide_face τ f 2).symm))
      (y (τ.face f))⟩ := by
  rw [faceBlock, if_neg (by rw [hε]; decide)]
  have key : ∀ (q : T.Simplex 3 × Fin 4) (s : T.Simplex 2), q = coface T s 1 →
      ∀ h₀ h₁ h₂, (⟨_, leftState point l s (y s)⟩ : Block (segmentLabel point l)) =
        ⟨_, triangleDual (p := segment point (q.1, faceSide q.2 0))
          (q := segment point (q.1, faceSide q.2 2)) (r := segment point (q.1, faceSide q.2 1))
          h₀ h₁ h₂ (y s)⟩ := by
    rintro q s rfl h₀ h₁ h₂
    rfl
  exact key (τ, f) _ (eq_coface T rfl hε) _ _ _

variable [IsFiniteSemisimpleSpherical k C]

/-- The blocks of the faces of a tetrahedron evaluate to its value. -/
theorem evaluates_faceBlock (x : ∀ s, StateSum.faceSpace T l s)
    (y : ∀ s, StateSum.dualFaceSpace T l s) (τ : T.Simplex 3) :
    ∃ z, Evaluates ((List.finRange 4).map fun f => faceBlock point k l x y (τ, f)) z ∧
      endScalar k z = StateSum.tetrahedronValue k T l x y τ := by
  have hn : ([0, 1, 2, 3, 4, 5].map fun a : Fin 6 => segment point (τ, a)).Nodup :=
    List.Nodup.map (fun a b hab => (Prod.mk.inj (segment_injective hab)).2) (by decide)
  simp only [List.map_cons, List.map_nil] at hn
  have hperm : ∀ o : List (Fin 4), (List.finRange 4).Perm o →
      ∀ z, Evaluates (o.map fun f => faceBlock point k l x y (τ, f)) z →
        Evaluates ((List.finRange 4).map fun f => faceBlock point k l x y (τ, f)) z :=
    fun o ho z hz => .similar (.of_perm (ho.map _)) hz
  rcases Int.units_eq_one_or (T.sign τ) with e | e
  · refine ⟨_, hperm [1, 3, 0, 2] (by decide) _ ?_,
      (show _ = StateSum.tetrahedronPos k (x (τ.face 1)) (x (τ.face 3)) (y (τ.face 0))
        (y (τ.face 2)) from rfl).trans (if_pos e).symm⟩
    simp only [List.map_cons, List.map_nil,
      faceBlock_neg l x y (show T.inducedSign (τ, 1) = -1 by
        simp [OrientedSingularManifold.inducedSign, e]),
      faceBlock_neg l x y (show T.inducedSign (τ, 3) = -1 by
        simp [OrientedSingularManifold.inducedSign, e]; rfl),
      faceBlock_pos l x y (show T.inducedSign (τ, 0) = 1 by
        simp [OrientedSingularManifold.inducedSign, e]),
      faceBlock_pos l x y (show T.inducedSign (τ, 2) = 1 by
        simp [OrientedSingularManifold.inducedSign, e])]
    exact evaluates_triangles_pos (k := k) (segmentLabel_segment point l (τ, 0))
      (segmentLabel_segment point l (τ, 1)) (segmentLabel_segment point l (τ, 2))
      (segmentLabel_segment point l (τ, 3)) (segmentLabel_segment point l (τ, 4))
      (segmentLabel_segment point l (τ, 5)) hn _ _ _ _
  · refine ⟨_, hperm [2, 0, 3, 1] (by decide) _ ?_,
      (show _ = StateSum.tetrahedronNeg k (x (τ.face 0)) (x (τ.face 2)) (y (τ.face 1))
        (y (τ.face 3)) from rfl).trans (if_neg (by rw [e]; decide)).symm⟩
    simp only [List.map_cons, List.map_nil,
      faceBlock_neg l x y (show T.inducedSign (τ, 2) = -1 by
        simp [OrientedSingularManifold.inducedSign, e]),
      faceBlock_neg l x y (show T.inducedSign (τ, 0) = -1 by
        simp [OrientedSingularManifold.inducedSign, e]),
      faceBlock_pos l x y (show T.inducedSign (τ, 3) = 1 by
        simp [OrientedSingularManifold.inducedSign, e]; rfl),
      faceBlock_pos l x y (show T.inducedSign (τ, 1) = 1 by
        simp [OrientedSingularManifold.inducedSign, e])]
    exact evaluates_triangles_neg (k := k) (segmentLabel_segment point l (τ, 0))
      (segmentLabel_segment point l (τ, 1)) (segmentLabel_segment point l (τ, 2))
      (segmentLabel_segment point l (τ, 3)) (segmentLabel_segment point l (τ, 4))
      (segmentLabel_segment point l (τ, 5)) hn _ _ _ _

namespace IsTriangulationCode

variable {c : CrossingCode m m' n} {edgeNo : Fin m ≃ T.Simplex 1} {triNo : Fin m' ≃ T.Simplex 2}
  (h : IsTriangulationCode c point edgeNo triNo)

include h

/-- The blocks of the sides evaluate to the product of the values of the tetrahedra. -/
theorem exists_evaluates (x : ∀ s, StateSum.faceSpace T l s)
    (y : ∀ s, StateSum.dualFaceSpace T l s) :
    ∃ z, Evaluates (c.reverseUppers.sideBlocks (F := segmentLabel point l)
        (fun j => rightState (k := k) point l (triNo j) (x _) ≫
          eqToHom (congrArg (endsObject _) (h.sideWord_false j).symm))
        fun j => leftState point l (triNo j) (y _) ≫
          eqToHom (congrArg (endsObject _) (h.sideWord_true j).symm)) z ∧
      endScalar k z = ∏ τ, StateSum.tetrahedronValue k T l x y τ := by
  classical
  -- one tetrahedron after the other
  have hall : ∀ L : List (T.Simplex 3), ∃ z,
      Evaluates ((L.product (List.finRange 4)).map (faceBlock point k l x y)) z ∧
        endScalar k z = (L.map (StateSum.tetrahedronValue k T l x y)).prod := by
    intro L
    induction L with
    | nil => exact ⟨_, Evaluates.scalar [], by simp [End.one_def]⟩
    | cons τ L ih =>
      obtain ⟨z, hz, ez⟩ := evaluates_faceBlock (k := k) (point := point) l x y τ
      obtain ⟨z', hz', ez'⟩ := ih
      refine ⟨z * z', ?_, ?_⟩
      · have := hz.append hz'
        simpa [List.product, List.map_flatMap, Function.comp_def] using this
      · rw [List.map_cons, List.prod_cons, End.mul_def, endScalar_comp, ez, ez', mul_comm]
  obtain ⟨z, hz, ez⟩ := hall Finset.univ.toList
  refine ⟨z, .similar (.of_perm ?_) hz, ez.trans (Finset.prod_map_toList _ _)⟩
  -- the sides of all circles are the faces of all tetrahedra
  let Q : List (T.Simplex 3 × Fin 4) :=
    (List.finRange m').flatMap fun j => [coface T (triNo j) 1, coface T (triNo j) (-1)]
  have hQ : c.reverseUppers.sideBlocks (F := segmentLabel point l)
      (fun j => rightState (k := k) point l (triNo j) (x _) ≫
        eqToHom (congrArg (endsObject _) (h.sideWord_false j).symm))
      (fun j => leftState point l (triNo j) (y _) ≫
        eqToHom (congrArg (endsObject _) (h.sideWord_true j).symm)) =
      Q.map (faceBlock point k l x y) := by
    have hR : ∀ (q : T.Simplex 3 × Fin 4) (s : T.Simplex 2), q.1.face q.2 = s →
        T.inducedSign q = -1 →
        faceBlock point k l x y q = ⟨_, rightState (k := k) point l s (x s)⟩ := by
      rintro q s rfl hε
      rw [faceBlock, if_pos hε]
    have hL : ∀ (q : T.Simplex 3 × Fin 4) (s : T.Simplex 2), q.1.face q.2 = s →
        T.inducedSign q = 1 →
        faceBlock point k l x y q = ⟨_, leftState point l s (y s)⟩ := by
      rintro q s rfl hε
      rw [faceBlock, if_neg (by rw [hε]; decide)]
    simp only [CrossingCode.sideBlocks, Q, List.map_flatMap, List.map_cons, List.map_nil]
    refine List.flatMap_congr fun j _ => ?_
    rw [hL _ _ (coface_face T _ _) (inducedSign_coface T _ _),
      hR _ _ (coface_face T _ _) (inducedSign_coface T _ _)]
    exact congrArg₂ (fun a b => [a, b]) (ext' (h.sideWord_true j) (comp_eqToHom_heq ..))
      (ext' (h.sideWord_false j) (comp_eqToHom_heq ..))
  rw [hQ]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ?_
    ((Finset.nodup_toList _).product (List.nodup_finRange 4))).2 fun q => ?_)
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, (List.nodup_finRange m').imp fun {i j} hij q hi hj => hij ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_iff,
        List.nodup_nil, and_self, and_true]
      intro e
      simpa [inducedSign_coface] using congrArg T.inducedSign e
    · have key : ∀ j, q ∈ [coface T (triNo j) 1, coface T (triNo j) (-1)] →
          q.1.face q.2 = triNo j := by
        intro j hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact coface_face T _ _
      exact triNo.injective ((key i hi).symm.trans (key j hj))
  · obtain ⟨τ, f⟩ := q
    refine iff_of_true ?_
      (List.mem_product.2 ⟨Finset.mem_toList.2 (Finset.mem_univ τ), List.mem_finRange f⟩)
    simp only [Q, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false]
    refine ⟨triNo.symm (τ.face f), ?_⟩
    rw [Equiv.apply_symm_apply]
    exact (Int.units_eq_one_or (T.inducedSign (τ, f))).imp (fun e => eq_coface T rfl e)
      fun e => eq_coface T rfl e

/-- The pairing of the two sides of a triangle is the trace pairing. -/
theorem sidePairing_eq (j : Fin m') (x : StateSum.faceSpace T l (triNo j))
    (y : StateSum.dualFaceSpace T l (triNo j)) :
    c.reverseUppers.sidePairing k (h.segmentLabel_nextUpper point l) j
      (rightState (k := k) point l (triNo j) x ≫
        eqToHom (congrArg (endsObject _) (h.sideWord_false j).symm))
      (leftState point l (triNo j) y ≫
        eqToHom (congrArg (endsObject _) (h.sideWord_true j).symm)) =
      StateSum.homTracePairing k (l ((triNo j).edge 0 2 (by decide)))
        (l ((triNo j).edge 1 2 (by decide)) ⊗ l ((triNo j).edge 0 1 (by decide))) x y := by
  have key : ∀ (W R : List (TangleEnd (Fin n))) (hW : R = W)
      (φ : 𝟙_ C ⟶ endsObject (segmentLabel point l) R)
      (ψ : 𝟙_ C ⟶ endsObject (segmentLabel point l) (TuraevViro.reverseEnds W))
      (ψ' : 𝟙_ C ⟶ endsObject (segmentLabel point l) (TuraevViro.reverseEnds R)), HEq ψ ψ' →
      TuraevViro.statePairing (segmentLabel point l) k W
          (φ ≫ eqToHom (congrArg (endsObject _) hW)) ψ =
        TuraevViro.statePairing (segmentLabel point l) k R φ ψ' := by
    rintro W _ rfl φ ψ ψ' hψ
    rw [eq_of_heq hψ, eqToHom_refl, Category.comp_id]
  have hn : [faceSegment point (triNo j) (-1) 0, faceSegment point (triNo j) (-1) 2,
      faceSegment point (triNo j) (-1) 1].Nodup := by
    have hne : ∀ a b : Fin 3, a ≠ b →
        faceSegment point (triNo j) (-1) a ≠ faceSegment point (triNo j) (-1) b := by
      intro a b hab e
      have e' := (Prod.mk.inj (segment_injective e)).2
      clear e
      revert hab e'
      generalize (coface T (triNo j) (-1)).2 = f
      revert f a b
      decide
    simp [hne]
  refine (key _ _ (h.sideWord_false j).symm _ _ _ ?_).trans
    (statePairing_triangle hn (segmentLabel_faceSegment point l (triNo j) (-1) 0)
      (segmentLabel_faceSegment point l (triNo j) (-1) 1)
      (segmentLabel_faceSegment point l (triNo j) (-1) 2) x y)
  exact (comp_eqToHom_heq ..).trans ((comp_eqToHom_heq ..).trans (triangleDual_heq _ _ _ _ _ _ y))

/-- The term of a labelling is its simplicial invariant. -/
theorem colouredTerm_eq : c.reverseUppers.colouredTerm k (h.segmentLabel_nextUpper point l) =
    StateSum.simplicialInvariant k T l := by
  classical
  let e := fun s : T.Simplex 2 => Module.finBasis k (StateSum.faceSpace T l s)
  let b := fun j => (e (triNo j)).map ((rightState (k := k) point l (triNo j)).trans
    (Linear.homCongr k (Iso.refl (𝟙_ C))
      (eqToIso (congrArg (endsObject _) (h.sideWord_false j).symm))))
  have hcast : ∀ j (φ : 𝟙_ C ⟶ endsObject (segmentLabel point l) _),
      Linear.homCongr k (Iso.refl (𝟙_ C))
          (eqToIso (congrArg (endsObject _) (h.sideWord_false j).symm)) φ =
        φ ≫ eqToHom (congrArg (endsObject (segmentLabel point l)) (h.sideWord_false j).symm) :=
    fun j φ => (Linear.homCongr_apply _ _ _ _).trans
      ((Category.assoc _ _ _).trans (Category.id_comp _))
  have hs := h.isSimple.reverseUppers
  rw [CrossingCode.colouredTerm_eq_sum k hs _ b,
    StateSum.simplicialInvariant_eq_sum k T l e]
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun s => Fin (Module.finrank k
    (StateSum.faceSpace T l s))) triNo) _ _ fun i => ?_
  set i' := Equiv.piCongrLeft (fun s => Fin (Module.finrank k
    (StateSum.faceSpace T l s))) triNo i
  have hi : ∀ j, i' (triNo j) = i j := fun j => Equiv.piCongrLeft_apply_apply _ _ _ _
  let x := fun s => e s (i' s)
  let y := fun s => pairingDualBasis (StateSum.homTracePairing k (l (s.edge 0 2 (by decide)))
    (l (s.edge 1 2 (by decide)) ⊗ l (s.edge 0 1 (by decide))))
    (StateSum.homTracePairing_flip_bijective k _ _) (e s) (i' s)
  obtain ⟨z, hz, ez⟩ := h.exists_evaluates (k := k) l x y
  refine Eq.trans (congrArg₂ (fun φ ψ => scalarValue k (c.reverseUppers.sideBlocks φ ψ))
    (funext fun j => ?_) (funext fun j => ?_))
    ((scalarValue_eq k (hs.nodup_darts_sideBlocks _ _) hz).trans ez)
  · simp only [b, x, hi, Module.Basis.map_apply, LinearEquiv.trans_apply]
    exact hcast j _
  · refine (eq_pairingDualBasis _ _ _ _ _ fun a => ?_).symm
    rw [Module.Basis.map_apply, LinearEquiv.trans_apply, hcast, h.sidePairing_eq]
    simp [y, hi, pairing_pairingDualBasis]

/-- The value of the code of a triangulation is the state sum times `K` to the number of
vertices. -/
theorem categoryValue_eq {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}
    (hJ : IsCompleteSimpleFamily k J) (hK : StateSum.familyDimension k J ≠ 0) :
    c.categoryValue k J =
      StateSum.familyDimension k J ^ Fintype.card (T.Simplex 0) * StateSum.stateSum k T J hJ := by
  classical
  rw [StateSum.stateSum, ← mul_assoc, ← mul_pow, StateSum.categoryDimension,
    mul_inv_cancel₀ hK, one_pow, one_mul, ← CrossingCode.categoryValue_reverseUppers k
        hJ h.isSimple,
    h.isSimple.reverseUppers.categoryValue_eq k J]
  refine Fintype.sum_equiv (Equiv.arrowCongr edgeNo (Equiv.refl ι)) _ _ fun col => ?_
  set lab := Equiv.arrowCongr edgeNo (Equiv.refl ι) col
  have hlab : ∀ a, lab (edgeNo a) = col a := fun a => by simp [lab]
  have hne : ∀ a, c.reverseUppers.upper a ≠ [] := fun a ha => by
    obtain ⟨p, hp⟩ := exists_triangleSide_eq T (edgeNo a)
    have : point.symm p ∈ c.upper a := (h.mem_upper a _).2 (by rw [Equiv.apply_symm_apply, hp])
    simp [CrossingCode.reverseUppers] at ha
    simp [ha] at this
  have hF : h.isSimple.reverseUppers.segmentColour J col =
      segmentLabel point (fun e => J (lab e)) := funext fun p => by
    obtain ⟨a, ha, -⟩ := h.isSimple.existsUnique_upper p
    rw [CrossingCode.IsSimple.segmentColour,
      h.isSimple.reverseUppers.upperCircle_eq_iff.2 (List.mem_reverse.2 ha), segmentLabel,
      (h.mem_upper a p).1 ha, hlab]
  have hcongr : ∀ {F F' : Fin n → C} (hF₁ : ∀ p, F (c.reverseUppers.nextUpper p) = F p)
      (hF₂ : ∀ p, F' (c.reverseUppers.nextUpper p) = F' p), F = F' →
      c.reverseUppers.colouredTerm k hF₁ = c.reverseUppers.colouredTerm k hF₂ := by
    rintro F _ _ _ rfl; rfl
  rw [hcongr _ (h.segmentLabel_nextUpper point fun e => J (lab e)) hF, h.colouredTerm_eq,
    CrossingCode.colourWeight_of_ne_nil k J hne, mul_comm]
  congr 1
  exact Fintype.prod_equiv edgeNo _ _ fun a => by rw [hlab]

end IsTriangulationCode

end Canon.FusionCode

end
