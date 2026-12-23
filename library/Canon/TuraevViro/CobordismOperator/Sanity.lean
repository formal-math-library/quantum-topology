import Canon.Lemmas.CombinatorialMap.MoveMaps
import Canon.Lemmas.TuraevViro.CobordismBoundary
import Canon.TuraevViro.Cobordism.Sanity
import Canon.TuraevViro.CobordismOperator
import Canon.TuraevViro.StateSumInvariant.Sanity

/-!
# Tests for the Turaev–Viro operator of a combinatorial cobordism

* The identification of the state space of the boundary with linear maps pairs the colours of the
  first surface with those of its faces on the boundary and keeps those of the second, summand by
  summand in the labels on the edges. The pairing is the evaluation of the two orientations of a
  face, and no other linear map has these values.
* The operator of a closed manifold multiplies by its invariant: `D⁻²` for the sphere from two
  balls. The operator of the ball bounded by a loop sends the unit to `D⁻¹` times the square root
  of the dimension of the unit object times the colours of the empty graph, and the ball read in
  the other direction evaluates those colours to the same number.
-/

namespace TuraevViro.CobordismOperatorSanity

universe w v u

open Function CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open scoped TensorProduct DirectSum

open CobordismSanity

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (K : CombinatorialCobordism N₁ N₂)

section Operator

attribute [local instance 2000] Classical.decEq

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Summand by summand, the identification reads a vector of the boundary as a map from the labels
on the edges of the first surface to those on the edges of the second. -/
theorem boundary_component (o : K.manifold.EdgeOrientation) (b : K.manifold.FirstSides)
    (l : K.manifold.BoundaryEdge → SimpleClass C) (x : K.manifold.boundarySpace k (C := C) o b)
    (y) :
    DirectSum.component k (E₂ → SimpleClass C)
        (fun l₂ => labelledStateSpace k N₂ (K.target.orientation o) (K.target.base b)
          fun e => (l₂ e).out) (fun e => l (K.target.edge e))
        (K.boundaryEquiv k o b x (DirectSum.lof k (E₁ → SimpleClass C)
          (fun l₁ => labelledStateSpace k N₁ (K.sourceOrientation o) (K.sourceBase b)
            fun e => (l₁ e).out) (fun e => l (K.source.edge e)) y)) =
      K.summandHom k o b l (DirectSum.component k (K.manifold.BoundaryEdge → SimpleClass C)
        (fun l => ⨂[k] t : K.manifold.BoundaryFace,
          (𝟙_ C ⟶ listObj (K.manifold.freeLabel o l) (K.manifold.freeSides b t))) l x) y :=
  K.component_boundaryHom k o b l x y

open Classical in
omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The colours of the first surface are paired with those of its faces on the boundary; those of
the faces of the second surface are kept. -/
theorem boundary_tensor (o : K.manifold.EdgeOrientation) (b : K.manifold.FirstSides)
    (l : K.manifold.BoundaryEdge → SimpleClass C) [Fintype F₁]
    (u : ∀ t, 𝟙_ C ⟶ listObj (K.manifold.freeLabel o l) (K.manifold.freeSides b t))
    (v : ∀ f, 𝟙_ C ⟶ boundaryWord N₁ (K.sourceOrientation o) (K.sourceBase b).1
      (fun e => (l (K.source.edge e)).out) f) :
    K.summandHom k o b l (⨂ₜ[k] t, u t) (⨂ₜ[k] f, v f) =
      (∏ f, faceDuality N₁ (K.sourceOrientation o) k (fun e => (l (K.source.edge e)).out)
          (K.sourceBase b) f (u (K.source.face f) ≫ eqToHom (K.sourceWord_eq o b l f)) (v f)) •
        ⨂ₜ[k] f, u (K.target.face f) ≫ eqToHom (K.target.word_eq o b l f) :=
  K.summandHom_tprod k o b l u v

/-- The scalars `c` are the values of the evaluations of the colours `v` of the faces of the first
surface on the colours `u` of the same 2-cells with the orientation of the boundary. -/
def IsEvaluation (o : K.manifold.EdgeOrientation) (b : K.manifold.FirstSides)
    (l : K.manifold.BoundaryEdge → SimpleClass C)
    (u : ∀ t, 𝟙_ C ⟶ listObj (K.manifold.freeLabel o l) (K.manifold.freeSides b t))
    (v : ∀ f, 𝟙_ C ⟶ boundaryWord N₁ (K.sourceOrientation o) (K.sourceBase b).1
      (fun e => (l (K.source.edge e)).out) f) (c : F₁ → k) : Prop :=
  ∀ f, (λ_ (𝟙_ C)).inv ≫ ((u (K.source.face f) ≫ eqToHom (K.sourceWord_eq o b l f)) ⊗ₘ v f) ≫
      (wordDuality N₁ (K.sourceOrientation o) (fun e => (l (K.source.edge e)).out)
        (K.sourceBase b) f).evaluation = c f • 𝟙 (𝟙_ C)

open Classical in
omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On every face of the first surface the colours are paired by the evaluation of the two
orientations of the face; the colours of the faces of the second surface are kept. -/
theorem boundary_evaluation (o : K.manifold.EdgeOrientation) (b : K.manifold.FirstSides)
    (l : K.manifold.BoundaryEdge → SimpleClass C) [Fintype F₁]
    (u : ∀ t, 𝟙_ C ⟶ listObj (K.manifold.freeLabel o l) (K.manifold.freeSides b t))
    (v : ∀ f, 𝟙_ C ⟶ boundaryWord N₁ (K.sourceOrientation o) (K.sourceBase b).1
      (fun e => (l (K.source.edge e)).out) f) (c : F₁ → k)
    (hc : IsEvaluation K k o b l u v c) :
    K.boundaryEquiv k o b
        (DirectSum.lof k (K.manifold.BoundaryEdge → SimpleClass C)
          (fun l => ⨂[k] t : K.manifold.BoundaryFace,
            (𝟙_ C ⟶ listObj (K.manifold.freeLabel o l) (K.manifold.freeSides b t))) l
          (⨂ₜ[k] t, u t))
        (DirectSum.lof k (E₁ → SimpleClass C)
          (fun l₁ => labelledStateSpace k N₁ (K.sourceOrientation o) (K.sourceBase b)
            fun e => (l₁ e).out) (fun e => l (K.source.edge e)) (⨂ₜ[k] f, v f)) =
      (∏ f, c f) • DirectSum.lof k (E₂ → SimpleClass C)
        (fun l₂ => labelledStateSpace k N₂ (K.target.orientation o) (K.target.base b)
          fun e => (l₂ e).out) (fun e => l (K.target.edge e))
        (⨂ₜ[k] f, u (K.target.face f) ≫ eqToHom (K.target.word_eq o b l f)) := by
  have hv : ∀ f, faceDuality N₁ (K.sourceOrientation o) k (fun e => (l (K.source.edge e)).out)
      (K.sourceBase b) f (u (K.source.face f) ≫ eqToHom (K.sourceWord_eq o b l f)) (v f) = c f :=
    fun f => smul_id_injective k (id_ne_zero_of_bijective_algebraMap
      (IsFusion.unit_end (k := k) (C := C))) ((faceDuality_spec _ _ _ _ _ _ _ _).symm.trans (hc f))
  refine (K.boundaryHom_lof k o b l _ _).trans ?_
  erw [DirectSum.component.lof_self, K.summandHom_tprod k o b, map_smul]
  rw [Finset.prod_congr rfl fun f _ => hv f]

open Classical in
omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Vectors of the first surface with other labels on its edges go to zero. -/
theorem boundary_other_labels (o : K.manifold.EdgeOrientation) (b : K.manifold.FirstSides)
    (l : K.manifold.BoundaryEdge → SimpleClass C) (x) (l₁ : E₁ → SimpleClass C)
    (hl : l₁ ≠ fun e => l (K.source.edge e)) (y) :
    K.boundaryEquiv k o b
        (DirectSum.lof k (K.manifold.BoundaryEdge → SimpleClass C)
          (fun l => ⨂[k] t : K.manifold.BoundaryFace,
            (𝟙_ C ⟶ listObj (K.manifold.freeLabel o l) (K.manifold.freeSides b t))) l x)
        (DirectSum.lof k (E₁ → SimpleClass C)
          (fun l₁ => labelledStateSpace k N₁ (K.sourceOrientation o) (K.sourceBase b)
            fun e => (l₁ e).out) l₁ y) = 0 := by
  refine (K.boundaryHom_lof k o b l _ _).trans ?_
  erw [DirectSum.component.of (R := k), dif_neg hl, map_zero, map_zero]
  rfl

open Classical in
omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The evaluations of the faces and the labels determine the identification: no choice is left. -/
theorem boundary_unique (o : K.manifold.EdgeOrientation) (b : K.manifold.FirstSides) [Fintype F₁]
    (T : K.manifold.boundarySpace k (C := C) o b →ₗ[k]
      (surfaceStateSpace k C N₁ (K.sourceOrientation o) (K.sourceBase b) →ₗ[k]
        surfaceStateSpace k C N₂ (K.target.orientation o) (K.target.base b)))
    (h : ∀ l u v c, IsEvaluation K k o b l u v c →
      T (DirectSum.lof k (K.manifold.BoundaryEdge → SimpleClass C)
          (fun l => ⨂[k] t : K.manifold.BoundaryFace,
            (𝟙_ C ⟶ listObj (K.manifold.freeLabel o l) (K.manifold.freeSides b t))) l
          (⨂ₜ[k] t, u t))
        (DirectSum.lof k (E₁ → SimpleClass C)
          (fun l₁ => labelledStateSpace k N₁ (K.sourceOrientation o) (K.sourceBase b)
            fun e => (l₁ e).out) (fun e => l (K.source.edge e)) (⨂ₜ[k] f, v f)) =
      (∏ f, c f) • DirectSum.lof k (E₂ → SimpleClass C)
        (fun l₂ => labelledStateSpace k N₂ (K.target.orientation o) (K.target.base b)
          fun e => (l₂ e).out) (fun e => l (K.target.edge e))
        (⨂ₜ[k] f, u (K.target.face f) ≫ eqToHom (K.target.word_eq o b l f)))
    (h₀ : ∀ l x l₁, (l₁ ≠ fun e => l (K.source.edge e)) → ∀ y,
      T (DirectSum.lof k (K.manifold.BoundaryEdge → SimpleClass C)
          (fun l => ⨂[k] t : K.manifold.BoundaryFace,
            (𝟙_ C ⟶ listObj (K.manifold.freeLabel o l) (K.manifold.freeSides b t))) l x)
        (DirectSum.lof k (E₁ → SimpleClass C)
          (fun l₁ => labelledStateSpace k N₁ (K.sourceOrientation o) (K.sourceBase b)
            fun e => (l₁ e).out) l₁ y) = 0) :
    T = (K.boundaryEquiv k o b).toLinearMap := by
  refine DirectSum.linearMap_ext k fun l => PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  refine DirectSum.linearMap_ext k fun l₁ => ?_
  by_cases hl : l₁ = fun e => l (K.source.edge e)
  · subst hl
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    have hc : IsEvaluation K k o b l u v fun f => faceDuality N₁ (K.sourceOrientation o) k
        (fun e => (l (K.source.edge e)).out) (K.sourceBase b) f
        (u (K.source.face f) ≫ eqToHom (K.sourceWord_eq o b l f)) (v f) :=
      fun f => faceDuality_spec _ _ _ _ _ _ _ _
    exact (h l u v _ hc).trans (boundary_evaluation K k o b l u v _ hc).symm
  · exact LinearMap.ext fun y => (h₀ l _ l₁ hl y).trans
      (boundary_other_labels K k o b l _ l₁ hl y).symm

variable (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

open Classical in
/-- The unit of the state space of the empty surface. -/
noncomputable def emptyUnit (o : Orientation emptyMap)
    (base : {b : Fin 0 → Fin 0 // ∀ f, emptyMap.face (b f) = f}) :
    surfaceStateSpace k C emptyMap o base :=
  DirectSum.lof k (Fin 0 → SimpleClass C)
    (fun l => labelledStateSpace k emptyMap o base fun e => (l e).out) isEmptyElim
    (⨂ₜ[k] f : Fin 0, isEmptyElim f)

open Classical in
/-- The colours of the empty graph on the loop, in its state space. -/
noncomputable def loopUnit (o : Orientation loopSphere)
    (base : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f}) :
    surfaceStateSpace k C loopSphere o base :=
  DirectSum.lof k (Fin 1 → SimpleClass C)
    (fun l => labelledStateSpace k loopSphere o base fun e => (l e).out)
    (fun _ => SimpleClass.unit k C)
    (⨂ₜ[k] f : Fin 2, (unitWordIso o.1 (walk loopSphere (base.1 f))).inv ≫
      wordMap loopSphere o base.1 (fun _ => unitOutIso k (C := C)) f)

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The colours of the empty graph carried to the labels in the class of the unit object depend
on the signs along the word alone. -/
theorem heq_unitLabelColour_congr {L L' : Type} {s : L → Bool} {s' : L' → Bool} {w : List L}
    {w' : List L'} (h : w.map s = w'.map s') :
    HEq ((unitWordIso (C := C) s w).inv ≫
        listMap (fun d => signedMap (s d) (unitOutIso k (C := C)).hom (unitOutIso k).inv) w)
      ((unitWordIso (C := C) s' w').inv ≫
        listMap (fun d => signedMap (s' d) (unitOutIso k (C := C)).hom (unitOutIso k).inv) w') := by
  have key : ∀ {A A' B B' : C} (hA : A = A') (hB : B = B') {f : 𝟙_ C ⟶ A} {f' : 𝟙_ C ⟶ A'}
      {g : A ⟶ B} {g' : A' ⟶ B'}, HEq f f' → HEq g g' → HEq (f ≫ g) (f' ≫ g') := by
    rintro A _ B _ rfl rfl f f' g g' hf hg
    rw [eq_of_heq hf, eq_of_heq hg]
  have hobj : ∀ X : C, listObj (fun d => signed (s d) X) w =
      listObj (fun d => signed (s' d) X) w' := fun X => by
    rw [← listObj_map (fun b => signed b X) s w, h, listObj_map]
  refine key (hobj _) (hobj _) (heq_unitWordIso_congr h) ?_
  have h₁ := heq_listMap_map s (g := fun b => signed b (𝟙_ C))
    (h := fun b => signed b (SimpleClass.unit k C).out)
    (fun b => signedMap b (unitOutIso k (C := C)).hom (unitOutIso k).inv) w
  have h₂ := heq_listMap_map s' (g := fun b => signed b (𝟙_ C))
    (h := fun b => signed b (SimpleClass.unit k C).out)
    (fun b => signedMap b (unitOutIso k (C := C)).hom (unitOutIso k).inv) w'
  rw [h] at h₁
  exact h₁.symm.trans h₂

omit [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The colour of the empty graph at the free 2-cell of a face is its colour at the face. -/
theorem heq_boundaryColour {M : CombinatorialThreeManifold} {D V E F : Type} [Finite D]
    {N : CombinatorialMapB D V E F} (P : BoundaryPiece M N) (o : M.EdgeOrientation)
    (b : M.FirstSides) (f : F) :
    HEq (M.colourMap o b (fun _ => unitOutIso k (C := C)) k (P.face f).1
        (M.unitColour o b (P.face f).1))
      ((unitWordIso (C := C) (P.orientation o).1 (walk N ((P.base b).1 f))).inv ≫
        listMap (fun d => signedMap ((P.orientation o).1 d) (unitOutIso k (C := C)).hom
          (unitOutIso k).inv) (walk N ((P.base b).1 f))) := by
  refine heq_unitLabelColour_congr k ?_
  have h := congrArg (List.map fun x : M.FreeDart => o.1 x.1) (P.freeSides_face b f)
  rw [List.map_map] at h
  refine Eq.trans ?_ h
  change _ = ((M.sides b (P.face f).1).attach.map _).map _
  rw [List.map_map]
  change _ = (M.sides b (P.face f).1).attach.map fun d => o.1 d.1
  rw [List.attach_map_val, M.sides_eq_map_walk, List.map_map]
  rfl

open Classical in
/-- The operator of a closed manifold multiplies by its invariant. -/
theorem operator_closedSphere (o : twoBalls.EdgeOrientation) (b : twoBalls.FirstSides) :
    closedSphere.operator k o b r Dg (emptyUnit k _ _) = Dg.1⁻¹ ^ 2 • emptyUnit k _ _ := by
  have key : ∀ l (hl : l = isEmptyElim) (x : ⨂[k] t : twoBalls.BoundaryFace,
      (𝟙_ C ⟶ listObj (twoBalls.freeLabel o l) (twoBalls.freeSides b t))),
      x = (⨂ₜ[k] t : twoBalls.BoundaryFace, isEmptyElim t) →
      closedSphere.boundaryHom k o b (DirectSum.lof k (twoBalls.BoundaryEdge → SimpleClass C)
          (fun l => ⨂[k] t : twoBalls.BoundaryFace,
            (𝟙_ C ⟶ listObj (twoBalls.freeLabel o l) (twoBalls.freeSides b t))) l x)
        (emptyUnit k _ _) = emptyUnit k _ _ := by
    rintro l rfl x rfl
    rw [closedSphere.boundaryHom_lof k o b]
    unfold emptyUnit
    have hc : ∀ (l₁ : Fin 0 → SimpleClass C) (o₁ : Orientation emptyMap)
        (b₁ : {b : Fin 0 → Fin 0 // ∀ f, emptyMap.face (b f) = f}),
        DirectSum.component k (Fin 0 → SimpleClass C)
          (fun l => labelledStateSpace k emptyMap o₁ b₁ fun e => (l e).out) l₁
          (emptyUnit k o₁ b₁) = ⨂ₜ[k] f : Fin 0, isEmptyElim f := by
      intro l₁ o₁ b₁
      obtain rfl : l₁ = isEmptyElim := Subsingleton.elim _ _
      exact DirectSum.component.lof_self (R := k) _ _
    erw [hc, closedSphere.summandHom_tprod k o b]
    rw [Finset.prod_of_isEmpty, one_smul]
    have hd : ∀ (l₂ : Fin 0 → SimpleClass C) (o₂ : Orientation emptyMap)
        (b₂ : {b : Fin 0 → Fin 0 // ∀ f, emptyMap.face (b f) = f})
        (u : ∀ f : Fin 0, 𝟙_ C ⟶ boundaryWord emptyMap o₂ b₂.1 (fun e => (l₂ e).out) f),
        DirectSum.lof k (Fin 0 → SimpleClass C)
          (fun l => labelledStateSpace k emptyMap o₂ b₂ fun e => (l e).out) l₂
          (⨂ₜ[k] f, u f) = emptyUnit k o₂ b₂ := by
      intro l₂ o₂ b₂ u
      obtain rfl : l₂ = isEmptyElim := Subsingleton.elim _ _
      obtain rfl : u = fun f => isEmptyElim f := funext fun f => f.elim0
      rfl
    exact hd _ _ _ _
  change closedSphere.boundaryHom k o b (twoBalls.stateSumInvariant k o b r Dg) _ = _
  erw [StateSumInvariantSanity.stateSumInvariant_twoBalls k r Dg o b, map_smul,
    LinearMap.smul_apply]
  exact congrArg (Dg.1⁻¹ ^ 2 • ·) (key _ rfl _ rfl)

open Classical in
/-- The ball bounded by a loop sends the unit to `D⁻¹` times the square root of the dimension of
the unit object times the colours of the empty graph. -/
theorem operator_ball (o : loopBall.EdgeOrientation) (b : loopBall.FirstSides) :
    (ball loopSphere hasGenus_loopSphere).operator k o b r Dg (emptyUnit k _ _) =
      (Dg.1⁻¹ * r.1 (SimpleClass.unit k C)) • loopUnit k _ _ := by
  let K := ball loopSphere hasGenus_loopSphere
  change K.boundaryHom k o b (loopBall.stateSumInvariant k o b r Dg) _ = _
  erw [StateSumInvariantSanity.stateSumInvariant_loopBall k r Dg o b, map_smul,
    LinearMap.smul_apply]
  refine congrArg ((Dg.1⁻¹ * r.1 (SimpleClass.unit k C)) • ·) ?_
  unfold CombinatorialThreeManifold.boundaryIncl
  erw [LinearMap.comp_apply, PiTensorProduct.map_tprod, K.boundaryHom_lof k o b]
  have hc : ∀ (l₁ : Fin 0 → SimpleClass C) (o₁ : Orientation emptyMap)
      (b₁ : {b : Fin 0 → Fin 0 // ∀ f, emptyMap.face (b f) = f}),
      DirectSum.component k (Fin 0 → SimpleClass C)
        (fun l => labelledStateSpace k emptyMap o₁ b₁ fun e => (l e).out) l₁
        (emptyUnit k o₁ b₁) = ⨂ₜ[k] f : Fin 0, isEmptyElim f := by
    intro l₁ o₁ b₁
    obtain rfl : l₁ = isEmptyElim := Subsingleton.elim _ _
    exact DirectSum.component.lof_self (R := k) _ _
  erw [hc, K.summandHom_tprod k o b]
  rw [Finset.prod_of_isEmpty, one_smul]
  unfold loopUnit
  refine congrArg (DirectSum.lof k _ _ _) (congrArg (PiTensorProduct.tprod k) (funext fun f => ?_))
  refine eq_of_heq ?_
  have hcast : ∀ {A B : C} (h : A = B) (x : 𝟙_ C ⟶ A), HEq (x ≫ eqToHom h) x := by
    rintro A _ rfl x
    simp
  exact (hcast _ _).trans ((hcast _ _).trans (heq_boundaryColour k K.target o b f))

open Classical in
/-- The ball read in the other direction evaluates the colours of the empty graph on the loop to
`D⁻¹` times the square root of the dimension of the unit object. -/
theorem operator_loopCap (o : loopBall.EdgeOrientation) (b : loopBall.FirstSides) :
    loopCap.operator k o b r Dg (loopUnit k _ _) =
      (Dg.1⁻¹ * r.1 (SimpleClass.unit k C)) • emptyUnit k _ _ := by
  let K := loopCap
  change K.boundaryHom k o b (loopBall.stateSumInvariant k o b r Dg) _ = _
  erw [StateSumInvariantSanity.stateSumInvariant_loopBall k r Dg o b, map_smul,
    LinearMap.smul_apply]
  refine congrArg ((Dg.1⁻¹ * r.1 (SimpleClass.unit k C)) • ·) ?_
  unfold CombinatorialThreeManifold.boundaryIncl
  erw [LinearMap.comp_apply, PiTensorProduct.map_tprod, K.boundaryHom_lof k o b]
  unfold loopUnit
  erw [DirectSum.component.lof_self, K.summandHom_tprod k o b]
  rw [Finset.prod_eq_one fun f _ => ?_, one_smul]
  · have hd : ∀ (l₂ : Fin 0 → SimpleClass C) (o₂ : Orientation emptyMap)
        (b₂ : {b : Fin 0 → Fin 0 // ∀ f, emptyMap.face (b f) = f})
        (u : ∀ f : Fin 0, 𝟙_ C ⟶ boundaryWord emptyMap o₂ b₂.1 (fun e => (l₂ e).out) f),
        DirectSum.lof k (Fin 0 → SimpleClass C)
          (fun l => labelledStateSpace k emptyMap o₂ b₂ fun e => (l e).out) l₂
          (⨂ₜ[k] f, u f) = emptyUnit k o₂ b₂ := by
      intro l₂ o₂ b₂ u
      obtain rfl : l₂ = isEmptyElim := Subsingleton.elim _ _
      obtain rfl : u = fun f => isEmptyElim f := funext fun f => f.elim0
      rfl
    exact hd _ _ _ _
  · have hcast : ∀ {A B : C} (h : A = B) (x : 𝟙_ C ⟶ A), HEq (x ≫ eqToHom h) x := by
      rintro A _ rfl x
      simp
    refine Eq.trans ?_ ((faceDuality_wordMap loopSphere (K.sourceOrientation o) k (K.sourceBase b)
      (fun _ => unitOutIso k (C := C)) f _ _).trans
        (faceDuality_unit k loopSphere (K.sourceOrientation o) (K.sourceBase b) f))
    refine congrArg (fun y => faceDuality loopSphere (K.sourceOrientation o) k
      (fun _ => (SimpleClass.unit k C).out) (K.sourceBase b) f y _) (eq_of_heq ?_)
    refine (hcast _ _).trans ((hcast _ _).trans ((heq_boundaryColour k K.source o b f).trans ?_))
    rw [← K.mirrorBase_sourceBase b]
    rfl

end Operator

end TuraevViro.CobordismOperatorSanity
