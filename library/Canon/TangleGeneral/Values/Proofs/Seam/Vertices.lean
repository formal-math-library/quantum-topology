import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.LoopingBasedPart
import Canon.Lemmas.HigherCat.VertexPowerSegal
import Canon.Lemmas.HigherCat.HoPullbackSegal

/-!
# Levels as base changes along the vertices of the first direction

Let a map of `(n + 1)`-fold Segal spaces be a weak equivalence on every space of arrows, with no
condition on objects.  Then every level `(a, k)` of the source is the homotopy base change of
that of the target along the objects at the vertices of `⦋a⦌`: this is so at `a = 0` by
essential constancy and at `a = 1` fibre by fibre, and both sides are Segal spaces in `a`.

## Main statements

* `TangleGeneral.Values.isWeakEquivalence_lift_frontVertices`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace TangleGeneral.Values

universe u

variable {n : ℕ}

/-- The vertex `v` of `a`, with the vertex `0` in every later entry. -/
def vertexArrow (a : SimplexCategory) (k : Fin n → SimplexCategory) (v : Fin (a.len + 1)) :
    zeroIndex (n + 1) ⟶ (consFunctor n).obj (a, k) :=
  Fin.cases (SimplexCategory.const ⦋0⦌ a v) (fun j => SimplexCategory.const ⦋0⦌ (k j) 0)

/-- Arrows to the vertices commute with operators. -/
theorem vertexArrow_comp_map {a a' : SimplexCategory} (k : Fin n → SimplexCategory)
    (φ : a ⟶ a') (v : Fin (a.len + 1)) :
    vertexArrow a k v ≫
        (consFunctor n).map ((φ, 𝟙 k) : ((a, k) : SimplexCategory × _) ⟶ (a', k)) =
      vertexArrow a' k (φ.toOrderHom v) :=
  funext fun i => Fin.cases (SimplexCategory.const_comp _ _ _)
    (fun j => show SimplexCategory.const ⦋0⦌ (k j) 0 ≫ 𝟙 (k j) = _ from Category.comp_id _) i

variable (X Z : NUpleSimplicialSpace.{u} (n + 1))

/-- The structure maps to the objects at the vertices of the first direction commute with the
maps in that direction. -/
theorem curry_map_app_comp_map_vertexArrow {a a' : SimplexCategory}
    (k : Fin n → SimplexCategory) (φ : a ⟶ a') (v : Fin (a.len + 1)) :
    (X.curry.map φ.op).app (op k) ≫ X.map (vertexArrow a k v).op =
      X.map (vertexArrow a' k (φ.toOrderHom v)).op := by
  rw [← vertexArrow_comp_map k φ v, op_comp, X.map_comp]
  rfl

/-- The objects at the vertices, as a map of simplicial spaces in the first direction. -/
def frontVertices (k : Fin n → SimplexCategory) :
    X.curry ⋙ (evaluation _ _).obj (op k) ⟶
      vertexPower.flip.obj (X.obj (op (zeroIndex (n + 1)))) where
  app a := vertexPower.lift a fun v => X.map (vertexArrow a.unop k v).op
  naturality _ _ φ := vertexPower.hom_ext fun v =>
    (Category.assoc _ _ _).trans (curry_map_app_comp_map_vertexArrow X k φ.unop v)

variable {X Z}

/-- The map to the front vertices is natural in the diagram. -/
theorem frontVertices_naturality (f : X ⟶ Z) (k : Fin n → SimplexCategory)
    (a : SimplexCategoryᵒᵖ) :
    ((curryMap f).app a).app (op k) ≫ (frontVertices Z k).app a =
      (frontVertices X k).app a ≫
        (vertexPower.flip.map (f.app (op (zeroIndex (n + 1))))).app a :=
  vertexPower.hom_ext fun v => (f.naturality (vertexArrow a.unop k v).op).symm

/-- The structure map to the objects at a vertex inverts the degeneracy from the objects. -/
theorem map_toZero_comp_map_vertexArrow (k : Fin n → SimplexCategory) :
    X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op ≫ X.map (vertexArrow ⦋0⦌ k 0).op = 𝟙 _ := by
  rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (vertexArrow ⦋0⦌ k 0 ≫ toZero _) (𝟙 _), op_id,
    X.map_id]

/-- Behind a zero, the objects at a vertex are all of the level. -/
theorem isWeakEquivalence_map_vertexArrow_zero (hX : IsNFoldSegal X)
    (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (X.map (vertexArrow ⦋0⦌ k 0).op) := by
  let T : ∀ k : Fin n → SimplexCategory, X.obj (op (zeroIndex (n + 1))) ⟶
      X.obj (op ((consFunctor n).obj (⦋0⦌, k))) := fun k =>
    X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op
  have hiso : IsIso (T (zeroIndex n)) := by
    have h : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ vertexArrow ⦋0⦌ (zeroIndex n) 0 =
        𝟙 _ :=
      funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
        fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
    refine ⟨X.map (vertexArrow ⦋0⦌ (zeroIndex n) 0).op, map_toZero_comp_map_vertexArrow _, ?_⟩
    rw [← X.map_comp, ← op_comp, h, op_id, X.map_id]
  have e : T (zeroIndex n) ≫ (X.curry _⦋0⦌).map (toZero k).op = T k :=
    (X.map_comp _ _).symm.trans
      (congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)))
  have hT : IsWeakEquivalence (T k) :=
    e ▸ (isWeakEquivalence_of_isIso (T (zeroIndex n))).comp
      (hX.isEssentiallyConstant_curry_zero k)
  refine IsWeakEquivalence.of_comp_left hT ?_
  rw [map_toZero_comp_map_vertexArrow]
  exact isWeakEquivalence_id _

/-- Two factors, as the power by the vertices of an edge. -/
def pairIso (A : SSet.{u}) : A ⊗ A ≅ (vertexPower.obj (op ⦋1⦌)).obj A where
  hom := vertexPower.lift (op ⦋1⦌) ![fst A A, snd A A]
  inv := lift (vertexPower.π (op ⦋1⦌) A (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) A (1 : Fin 2))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, vertexPower.lift_π, Category.id_comp]
      rfl
    · rw [Category.assoc, lift_snd, vertexPower.lift_π, Category.id_comp]
      rfl
  inv_hom_id := vertexPower.hom_ext fun v => by
    rw [Category.assoc, vertexPower.lift_π, Category.id_comp]
    change Fin 2 at v
    fin_cases v
    · exact lift_fst _ _
    · exact lift_snd _ _

/-- A pair of maps read in the power by the two vertices. -/
theorem lift_comp_pairIso {W A B : SSet.{u}} (a b : W ⟶ A) (r : A ⟶ B) :
    lift a b ≫ (r ⊗ₘ r) ≫ (pairIso B).hom = vertexPower.lift (op ⦋1⦌) ![a ≫ r, b ≫ r] := by
  rw [← Category.assoc, lift_map]
  refine vertexPower.hom_ext fun v => ?_
  rw [Category.assoc, pairIso, vertexPower.lift_π, vertexPower.lift_π]
  change Fin 2 at v
  fin_cases v
  · exact lift_fst _ _
  · exact lift_snd _ _

variable (X) in
/-- The pairs in the level behind a zero, read as the objects at the vertices of an edge. -/
def frontPairs (k : Fin n → SimplexCategory) :
    (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op k) ⟶
      (vertexPower.obj (op ⦋1⦌)).obj (X.obj (op (zeroIndex (n + 1)))) :=
  (X.map (vertexArrow ⦋0⦌ k 0).op ⊗ₘ X.map (vertexArrow ⦋0⦌ k 0).op) ≫ (pairIso _).hom

/-- The two ends followed by the front pairs are the front vertices. -/
theorem lift_app_comp_frontPairs (k : Fin n → SimplexCategory) :
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k) ≫ frontPairs X k =
      (frontVertices X k).app (op ⦋1⦌) :=
  (lift_comp_pairIso ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op k))
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op k))
      (X.map (vertexArrow ⦋0⦌ k 0).op)).trans
    (congrArg (vertexPower.lift _) (funext fun v : Fin 2 => match v with
      | 0 => curry_map_app_comp_map_vertexArrow X k _ 0
      | 1 => curry_map_app_comp_map_vertexArrow X k _ 0))

/-- An object read at its vertex is constant. -/
theorem objPoint_app_comp_map_vertexArrow (k : Fin n → SimplexCategory) (x : X.Obj) :
    (X.objPoint x).app (op k) ≫ X.map (vertexArrow ⦋0⦌ k 0).op = SSet.const x :=
  (SSet.const_comp ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) x) _).trans
    (congrArg SSet.const
      (congrArg (fun t => t.app (op ⦋0⦌) x) (map_toZero_comp_map_vertexArrow (X := X) k)))

/-- A pair of objects read by the front pairs is constant. -/
theorem lift_objPoint_app_comp_frontPairs (k : Fin n → SimplexCategory)
    (c : ((vertexPower.obj (op ⦋1⦌)).obj (X.obj (op (zeroIndex (n + 1))))) _⦋0⦌) :
    (lift (X.objPoint (c (0 : Fin 2))) (X.objPoint (c (1 : Fin 2)))).app (op k) ≫
      frontPairs X k = SSet.const c :=
  (lift_comp_pairIso ((X.objPoint (c (0 : Fin 2))).app (op k))
      ((X.objPoint (c (1 : Fin 2))).app (op k)) (X.map (vertexArrow ⦋0⦌ k 0).op)).trans
    (congrArg (vertexPower.lift (op ⦋1⦌))
      (a₂ := fun v : Fin ((op ⦋1⦌).unop.len + 1) => SSet.const (c v))
      (funext fun v : Fin 2 => match v with
      | 0 => objPoint_app_comp_map_vertexArrow k _
      | 1 => objPoint_app_comp_map_vertexArrow k _))

/-- In a Segal space the front pairs are a weak equivalence. -/
theorem isWeakEquivalence_frontPairs (hX : IsNFoldSegal X) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (frontPairs X k) := by
  have h := isWeakEquivalence_map_vertexArrow_zero hX k
  have := fun M => hX.1.kanComplex_obj 0 M
  exact (isWeakEquivalence_tensorHom h h).comp (isWeakEquivalence_of_isIso _)

/-- Maps of cospans with equal components induce one map of homotopy fibre products. -/
theorem isWeakEquivalence_hoPullback_map_congr {A B C A' B' C' : SSet.{u}} {f : A ⟶ C} {g : B ⟶ C}
    {f' : A' ⟶ C'} {g' : B' ⟶ C'} {α α' : A ⟶ A'} {β β' : B ⟶ B'} {γ γ' : C ⟶ C'}
    {hf : f ≫ γ = α ≫ f'} {hg : g ≫ γ = β ≫ g'} {hf' : f ≫ γ' = α' ≫ f'}
    {hg' : g ≫ γ' = β' ≫ g'} (hα : α = α') (hβ : β = β') (hγ : γ = γ')
    (h : IsWeakEquivalence (hoPullback.map α β γ hf hg)) :
    IsWeakEquivalence (hoPullback.map α' β' γ' hf' hg') := by
  subst hα hβ hγ
  exact h

/-- The comparison of pairs is natural. -/
theorem pairIso_hom_naturality {A B : SSet.{u}} (g : A ⟶ B) :
    (pairIso A).hom ≫ (vertexPower.obj (op ⦋1⦌)).map g = (g ⊗ₘ g) ≫ (pairIso B).hom := by
  refine vertexPower.hom_ext fun v => ?_
  simp only [pairIso, Category.assoc, vertexPower.map_π, vertexPower.lift_π]
  rw [← Category.assoc, vertexPower.lift_π]
  change Fin 2 at v
  fin_cases v
  · exact (tensorHom_fst g g).symm
  · exact (tensorHom_snd g g).symm

/-- The front pairs are natural in the diagram. -/
theorem frontPairs_naturality (f : X ⟶ Z) (k : Fin n → SimplexCategory) :
    frontPairs X k ≫ (vertexPower.obj (op ⦋1⦌)).map (f.app (op (zeroIndex (n + 1)))) =
      ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app (op k) ≫ frontPairs Z k := by
  have h : X.map (vertexArrow ⦋0⦌ k 0).op ≫ f.app (op (zeroIndex (n + 1))) =
      ((curryMap f).app (op ⦋0⦌)).app (op k) ≫ Z.map (vertexArrow ⦋0⦌ k 0).op :=
    f.naturality (vertexArrow ⦋0⦌ k 0).op
  have key : ∀ {A B A' B' : SSet.{u}} (p : A ⟶ B) (g : B ⟶ B') (a : A ⟶ A') (q : A' ⟶ B'),
      p ≫ g = a ≫ q → ((p ⊗ₘ p) ≫ (pairIso B).hom) ≫ (vertexPower.obj (op ⦋1⦌)).map g =
        (a ⊗ₘ a) ≫ (q ⊗ₘ q) ≫ (pairIso B').hom := by
    intro A B A' B' p g a q e
    rw [Category.assoc, pairIso_hom_naturality, ← Category.assoc, tensorHom_comp_tensorHom, e,
      ← tensorHom_comp_tensorHom, Category.assoc]
  exact key _ _ _ _ h

/-- At a zero, both sides are the objects. -/
theorem isWeakEquivalence_lift_frontVertices_zero {f : X ⟶ Z} (hX : IsNFoldSegal X)
    (hZ : IsNFoldSegal Z) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (hoPullback.lift (frontVertices_naturality f k (op ⦋0⦌))) := by
  have hv : ∀ {W : NUpleSimplicialSpace.{u} (n + 1)}, IsNFoldSegal W →
      IsWeakEquivalence ((frontVertices W k).app (op ⦋0⦌)) := fun {W} hW => by
    have := isIso_vertexPower_π_zero (W.obj (op (zeroIndex (n + 1))))
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
      (vertexPower.π (op ⦋0⦌) (W.obj (op (zeroIndex (n + 1)))) (0 : Fin 1))) ?_
    exact isWeakEquivalence_map_vertexArrow_zero hW k
  have : SSet.KanComplex ((Z.curry ⋙ (evaluation _ _).obj (op k)).obj (op ⦋0⦌)) :=
    hZ.1.kanComplex_obj 0 _
  have := hX.1.kanComplex_obj 0 (zeroIndex (n + 1))
  have := hZ.1.kanComplex_obj 0 (zeroIndex (n + 1))
  have : SSet.KanComplex ((vertexPower.flip.obj (X.obj (op (zeroIndex (n + 1))))).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower _ _
  have : SSet.KanComplex ((vertexPower.flip.obj (Z.obj (op (zeroIndex (n + 1))))).obj (op ⦋0⦌)) :=
    kanComplex_vertexPower _ _
  have := kanComplex_vertexPower (op ⦋0⦌) (X.obj (op (zeroIndex (n + 1))))
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence (hv hZ) _) ?_
  rw [hoPullback.lift_snd]
  exact hv hX

/-- At an edge, the fibres over a pair of objects are their spaces of arrows. -/
theorem isWeakEquivalence_lift_frontVertices_one {f : X ⟶ Z} (hX : IsNFoldSegal X)
    (hZ : IsNFoldSegal Z) (hf : ∀ x y K, IsWeakEquivalence ((homSpaceMap f x y).app K))
    (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (hoPullback.lift (frontVertices_naturality f k (op ⦋1⦌))) := by
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M => hX.1.kanComplex_obj 0 M.unop
  have kZ : ∀ M, SSet.KanComplex (Z.obj M) := fun M => hZ.1.kanComplex_obj 0 M.unop
  have kP : ∀ {W : NUpleSimplicialSpace.{u} (n + 1)}, IsNFoldSegal W →
      SSet.KanComplex ((vertexPower.obj (op ⦋1⦌)).obj (W.obj (op (zeroIndex (n + 1))))) ∧
      SSet.KanComplex ((vertexPower.flip.obj (W.obj (op (zeroIndex (n + 1))))).obj (op ⦋1⦌)) ∧
      SSet.KanComplex ((W.curry ⋙ (evaluation _ _).obj (op k)).obj (op ⦋1⦌)) ∧
      SSet.KanComplex ((W.curry _⦋1⦌).obj (op k)) ∧
      SSet.KanComplex ((W.curry _⦋0⦌ ⊗ W.curry _⦋0⦌).obj (op k)) := fun {W} hW => by
    have := hW.1.kanComplex_obj 0 (zeroIndex (n + 1))
    have : SSet.KanComplex ((W.curry _⦋0⦌).obj (op k)) := hW.1.kanComplex_obj 0 _
    exact ⟨kanComplex_vertexPower _ _, kanComplex_vertexPower _ _, hW.1.kanComplex_obj 0 _,
      hW.1.kanComplex_obj 0 _, kanComplex_tensor ((W.curry _⦋0⦌).obj (op k))
        ((W.curry _⦋0⦌).obj (op k))⟩
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨_, _, _, _, _⟩ := kP hX
  obtain ⟨_, _, _, _, _⟩ := kP hZ
  have hfib := isWeakEquivalence_hoPullback_map_of_fibres
    (frontVertices_naturality f k (op ⦋1⦌)).symm fun c => by
      refine ⟨c, rfl, SSet.const c,
        SSet.const (((vertexPower.obj (op ⦋1⦌)).map (f.app (op (zeroIndex (n + 1))))).app
          (op ⦋0⦌) c),
        (SSet.const_comp _ _).trans (Category.id_comp _).symm, rfl, ?_⟩
      have mX := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (β := 𝟙 (Δ[0] : SSet.{u}))
        (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_frontPairs hX k)
        ((lift_app_comp_frontPairs (X := X) k).trans (Category.id_comp _).symm)
        ((lift_objPoint_app_comp_frontPairs k c).trans (Category.id_comp _).symm)
      have mZ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (β := 𝟙 (Δ[0] : SSet.{u}))
        (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_frontPairs hZ k)
        ((lift_app_comp_frontPairs (X := Z) k).trans (Category.id_comp _).symm)
        ((lift_objPoint_app_comp_frontPairs (X := Z) k
          (((vertexPower.obj (op ⦋1⦌)).map (f.app (op (zeroIndex (n + 1))))).app
            (op ⦋0⦌) c)).trans (Category.id_comp _).symm)
      refine IsWeakEquivalence.of_comp_left mX ?_
      have h := (hf (c (0 : Fin 2)) (c (1 : Fin 2)) (op k)).comp mZ
      dsimp only [homSpaceMap, hoPullbackFunctor.map] at h
      erw [hoPullback.map_comp] at h
      rw [hoPullback.map_comp]
      refine isWeakEquivalence_hoPullback_map_congr ?_ ?_ ?_ h
      · exact (Category.comp_id _).trans (Category.id_comp _).symm
      · rfl
      · exact (frontPairs_naturality f k).symm
  have e : hoPullback.lift (a := 𝟙 _) (b := (frontVertices X k).app (op ⦋1⦌))
      (f := (frontVertices X k).app (op ⦋1⦌)) (g := 𝟙 _) (by simp) ≫
      hoPullback.map (f := (frontVertices X k).app (op ⦋1⦌)) (g := 𝟙 _)
        (f' := (frontVertices Z k).app (op ⦋1⦌))
        (((curryMap f).app (op ⦋1⦌)).app (op k)) (𝟙 _) _
        (frontVertices_naturality f k (op ⦋1⦌)).symm rfl =
      hoPullback.lift (frontVertices_naturality f k (op ⦋1⦌)) :=
    (hoPullback.lift_map _ _ _ _ _ _).trans
      (hoPullback.lift_congr _ (Category.id_comp _) (Category.comp_id _))
  rw [← e]
  exact (isWeakEquivalence_hoPullback_lift_id _).comp hfib

/-- A map of Segal spaces in several directions which is a weak equivalence on all spaces of
arrows makes every level the homotopy base change along the objects at the vertices. -/
theorem isWeakEquivalence_lift_frontVertices {f : X ⟶ Z} (hX : IsNFoldSegal X)
    (hZ : IsNFoldSegal Z) (hf : ∀ x y K, IsWeakEquivalence ((homSpaceMap f x y).app K))
    (k : Fin n → SimplexCategory) (m : ℕ) :
    IsWeakEquivalence (hoPullback.lift (frontVertices_naturality f k (op ⦋m⦌))) := by
  let g := vertexPower.flip.map (f.app (op (zeroIndex (n + 1))))
  let φ := Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op k))
  let L : X.curry ⋙ (evaluation _ _).obj (op k) ⟶ hoPullbackFunctor (frontVertices Z k) g :=
    { app := fun a => hoPullback.lift (frontVertices_naturality f k a)
      naturality := fun a a' ψ => by
        refine Eq.trans ?_ (hoPullback.lift_map (frontVertices_naturality f k a) _ _ _
          ((frontVertices Z k).naturality ψ).symm (g.naturality ψ).symm).symm
        refine (hoPullback.comp_lift (frontVertices_naturality f k a') _).trans ?_
        exact hoPullback.lift_congr _ (φ.naturality ψ) ((frontVertices X k).naturality ψ) }
  have := hX.1.kanComplex_obj 0 (zeroIndex (n + 1))
  have := hZ.1.kanComplex_obj 0 (zeroIndex (n + 1))
  exact isWeakEquivalence_app_of_isSegalSpace (hX.1.isSegalSpace_curry_comp_evaluation k)
    (isSegalSpace_hoPullbackFunctor (frontVertices Z k) g
      (hZ.1.isSegalSpace_curry_comp_evaluation k) (isSegalSpace_vertexPower_flip_obj _)
      (isSegalSpace_vertexPower_flip_obj _)) L
    (isWeakEquivalence_lift_frontVertices_zero hX hZ k)
    (isWeakEquivalence_lift_frontVertices_one hX hZ hf k) m

end TangleGeneral.Values
