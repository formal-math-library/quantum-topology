import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyNatural
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks
import Canon.Published2.SkeinCategory.InducedUnion.Sanity
import Canon.Published2.SkeinCategory.PlanesFunctor

/-!
# Tests of the action of configurations of discs

The values on objects and on diagrams, and the composition of embeddings.
-/

namespace Published2.SkeinCategory.PlanesFunctorSanity

open CategoryTheory TopologicalSpace RibbonGraphB FactorizationHomology.Disk2Op
open scoped ContDiff Manifold

universe w v u

section Points

variable {C : Type u} {m n : ℕ} (c : PlanesEmbedding m n)

/-- The image of a framed, coloured and directed point of the `i`-th plane. -/
noncomputable def movePoint (i : Fin m) (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool) :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool :=
  (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
    (fun p => planeEquiv.symm (c.map i (planeEquiv p))) a.1, a.2)

/-- A point moved by two embeddings is moved by their composite. -/
theorem movePoint_comp {l : ℕ} (c' : PlanesEmbedding n l) (i : Fin m)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool) :
    movePoint (c.comp c') i a = movePoint c' (c.index i) (movePoint c i a) := by
  refine Prod.ext ?_ rfl
  have h := congrFun (tangentMap_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ))
    ((contMDiff_planeMap c' (c.index i)).mdifferentiable (by simp))
    ((contMDiff_planeMap c i).mdifferentiable (by simp))) a.1
  refine Eq.trans ?_ h
  have e : (fun p => planeEquiv.symm ((c.comp c').map i (planeEquiv p))) =
      planeMap c' (c.index i) ∘ planeMap c i := funext fun p => by
    simp [planeMap, PlanesEmbedding.comp]
  rw [movePoint, e]

end Points

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {m n : ℕ} (c : PlanesEmbedding m n)

/-- The points in the plane `j` are the images of the points of the planes that go there. -/
theorem pts_obj (X : Fin m → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) (j : Fin n) :
    (SkeinCat.boundary k θ ((planesFunctor k θ c).obj (fun i => SkeinCat.obj k θ (X i)) j)).pts =
      ⋃ i ∈ {i | c.index i = j}, movePoint c i '' (X i).pts := by
  refine (InducedUnionSanity.pts_obj k θ (fun l => contMDiff_planeMap c _)
    (fun l => planeMap_injective c _) (fun l => det_planeMap_pos c _) _).trans ?_
  rw [← range_planesInto, Set.biUnion_range]
  rfl

/-- The morphism in the plane `j` is that of the images of the diagrams of the planes that go there,
beside each other. -/
theorem map_homMk {X Y : Fin m → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    (T : ∀ i, SurfaceDiagram ⊤ (X i) (Y i)) (j : Fin n)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C} (D : SurfaceDiagram ⊤ A B)
    (hA : A.pts = ⋃ i ∈ {i | c.index i = j}, movePoint c i '' (X i).pts)
    (hB : B.pts = ⋃ i ∈ {i | c.index i = j}, movePoint c i '' (Y i).pts)
    (hD : D.figure = ⨆ i ∈ {i | c.index i = j},
      (T i).figure.image fun p => planeEquiv.symm (c.map i (planeEquiv p))) :
    HEq ((planesFunctor k θ c).map (fun i => SkeinCat.homMk k θ (T i) :
        (fun i => SkeinCat.obj k θ (X i)) ⟶ fun i => SkeinCat.obj k θ (Y i)) j)
      (SkeinCat.homMk k θ D) := by
  rw [← range_planesInto, Set.biUnion_range] at hA hB
  rw [← range_planesInto, iSup_range] at hD
  exact InducedUnionSanity.map_homMk k θ (fun l => contMDiff_planeMap c _)
    (fun l => planeMap_injective c _) (fun l => det_planeMap_pos c _) _ D hD hA hB

/-- A change in the plane `i` changes the image in the plane where it goes only. -/
theorem map_update {P Q : Fin m → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))} (F : P ⟶ Q) (i : Fin m)
    (g : P i ⟶ Q i) : (planesFunctor k θ c).map (Function.update F i g) =
      Function.update ((planesFunctor k θ c).map F) (c.index i)
        ((planesFunctor k θ c).map (Function.update F i g) (c.index i)) := by
  funext j
  by_cases hj : j = c.index i
  · subst hj
    rw [Function.update_self]
  · rw [Function.update_of_ne hj]
    refine congrArg (inducedUnion k θ _ _ _ _ _ _).map
      (funext fun l => Function.update_of_ne ?_ _ _)
    rintro rfl
    exact hj (index_planesInto c j l).symm

/-- The morphism in a plane is linear in the morphism of every plane that goes there. -/
theorem map_update_index {P Q : Fin m → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))} (F : P ⟶ Q) {i : Fin m}
    {j : Fin n} (h : c.index i = j) (g g' : P i ⟶ Q i) (a : k) :
    (planesFunctor k θ c).map (Function.update F i (g + g')) j =
        (planesFunctor k θ c).map (Function.update F i g) j +
          (planesFunctor k θ c).map (Function.update F i g') j ∧
      (planesFunctor k θ c).map (Function.update F i (a • g)) j =
        a • (planesFunctor k θ c).map (Function.update F i g) j := by
  obtain ⟨l, rfl⟩ : i ∈ Set.range (planesInto c j) := by rwa [range_planesInto]
  have e := Function.update_comp_eq_of_injective' F (planesInto c j).injective l
  constructor
  · refine (congrArg (inducedUnion k θ _ _ _ _ _ _).map (e (g + g'))).trans (Eq.trans ?_
      (congrArg₂ (· + ·) (congrArg (inducedUnion k θ _ _ _ _ _ _).map (e g))
        (congrArg (inducedUnion k θ _ _ _ _ _ _).map (e g'))).symm)
    exact (InducedUnionSanity.isSlotwiseLinear k θ (fun l => contMDiff_planeMap c _)
      (fun l => planeMap_injective c _) fun l => det_planeMap_pos c _).map_update_add _ l _ _
  · refine (congrArg (inducedUnion k θ _ _ _ _ _ _).map (e (a • g))).trans (Eq.trans ?_
      (congrArg (a • ·) (congrArg (inducedUnion k θ _ _ _ _ _ _).map (e g))).symm)
    exact (InducedUnionSanity.isSlotwiseLinear k θ (fun l => contMDiff_planeMap c _)
      (fun l => planeMap_injective c _) fun l => det_planeMap_pos c _).map_update_smul _ l a _

/-- The images of diagrams form one diagram in every plane. -/
theorem exists_diagram {P Q : Fin m → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))}
    (T : ∀ i, SurfaceDiagram ⊤ (SkeinCat.boundary k θ (P i)) (SkeinCat.boundary k θ (Q i)))
    (j : Fin n) : ∃ D : SurfaceDiagram ⊤ (SkeinCat.boundary k θ ((planesFunctor k θ c).obj P j))
        (SkeinCat.boundary k θ ((planesFunctor k θ c).obj Q j)),
      D.figure = (⨆ i ∈ {i | c.index i = j},
        (T i).figure.image fun p => planeEquiv.symm (c.map i (planeEquiv p))) ∧
      (planesFunctor k θ c).map (fun i => SkeinCat.homMk k θ (T i) : P ⟶ Q) j =
        SkeinCat.homMk k θ D := by
  have hpts : ∀ P : Fin m → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)),
      SurfaceBoundary.juxtaposeFamily (U := ⊤) (fun _ => le_top) (pairwise_disjoint_planeImage c j)
        (fun l => (SkeinCat.boundary k θ (P (planesInto c j l))).map (planeMap c _) (planeImage c _)
          (fun p _ => ⟨p, rfl⟩) (planeMap_injective c _).injOn
          fun p _ => injective_of_det_pos (det_planeMap_pos c _ p)) =
      SkeinCat.boundary k θ ((planesFunctor k θ c).obj P j) := fun P => by
    refine SurfaceBoundary.ext_pts ?_
    refine Eq.trans ?_ (pts_obj k θ c (fun i => SkeinCat.boundary k θ (P i)) j).symm
    rw [← range_planesInto, Set.biUnion_range]
    rfl
  obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup (U := ⊤) (fun _ => le_top)
    (pairwise_disjoint_planeImage c j) fun l => (T (planesInto c j l)).map (planeMap c _)
      (planeImage c _) (contMDiff_planeMap c _) (fun p _ => ⟨p, rfl⟩) (planeMap_injective c _).injOn
      fun p _ => det_planeMap_pos c _ p
  have h : ∃ D : SurfaceDiagram ⊤ (SkeinCat.boundary k θ ((planesFunctor k θ c).obj P j))
      (SkeinCat.boundary k θ ((planesFunctor k θ c).obj Q j)),
      D.figure = ⨆ i ∈ {i | c.index i = j},
        (T i).figure.image fun p => planeEquiv.symm (c.map i (planeEquiv p)) := by
    rw [← hpts P, ← hpts Q, ← range_planesInto, iSup_range]
    refine ⟨D, hD.trans (iSup_congr fun l => ?_)⟩
    exact SurfaceDiagram.figure_map _ _ _ _ _ _ _
  obtain ⟨D, hD⟩ := h
  exact ⟨D, hD, eq_of_heq (map_homMk k θ c T j D
    (pts_obj k θ c (fun i => SkeinCat.boundary k θ (P i)) j)
    (pts_obj k θ c (fun i => SkeinCat.boundary k θ (Q i)) j) hD)⟩

/-- The points of an object after two embeddings. -/
theorem pts_obj_obj (c' : PlanesEmbedding n 1) (P : Fin m → SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) :
    (SkeinCat.boundary k θ ((planesFunctor k θ c').obj ((planesFunctor k θ c).obj P) 0)).pts =
      ⋃ i ∈ {i | (c.comp c').index i = 0},
        movePoint (c.comp c') i '' (SkeinCat.boundary k θ (P i)).pts := by
  have h0 : ∀ j, c'.index j = 0 := fun j => Subsingleton.elim _ _
  have h := pts_obj k θ c (fun i => SkeinCat.boundary k θ (P i))
  refine (pts_obj k θ c'
    (fun j => SkeinCat.boundary k θ ((planesFunctor k θ c).obj P j)) 0).trans ?_
  ext a
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨j, -, b, hb, rfl⟩
    obtain ⟨i, rfl, a, ha, rfl⟩ := Set.mem_iUnion₂.1 ((h j).subset hb)
    exact ⟨i, h0 _, a, ha, movePoint_comp c c' i a⟩
  · rintro ⟨i, -, b, hb, rfl⟩
    exact ⟨c.index i, h0 _, movePoint c i b, (h (c.index i)).superset
      (Set.mem_biUnion rfl (Set.mem_image_of_mem _ hb)), (movePoint_comp c c' i b).symm⟩

/-- **The discs act.** To embed `m` planes in `n` planes and these in one plane acts as the
composite of the two embeddings. -/
theorem planesFunctor_comp (c' : PlanesEmbedding n 1) :
    planesFunctor k θ (c.comp c') = planesFunctor k θ c ⋙ planesFunctor k θ c' := by
  have h0 : ∀ j, c'.index j = 0 := fun j => Subsingleton.elim _ _
  refine Functor.pi_ext _ _ fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine InducedUnionSanity.functor_ext k θ (W := fun _ => ⊤) ⟨?_, ?_⟩ ⟨?_, ?_⟩ (fun P => ?_)
    fun {P Q} T => ?_
  · exact fun F i g g' => (map_update_index k θ (c.comp c') F (h0 _) g g' 0).1
  · exact fun F i a g => (map_update_index k θ (c.comp c') F (h0 _) g 0 a).2
  · intro P Q F i g g'
    change (planesFunctor k θ c').map ((planesFunctor k θ c).map _) 0 =
      (planesFunctor k θ c').map ((planesFunctor k θ c).map _) 0 +
        (planesFunctor k θ c').map ((planesFunctor k θ c).map _) 0
    rw [map_update k θ c F i (g + g'), (map_update_index k θ c F rfl g g' 0).1,
      (map_update_index k θ c' _ (h0 _) _ _ 0).1, ← map_update, ← map_update]
    rfl
  · intro P Q F i a g
    change (planesFunctor k θ c').map ((planesFunctor k θ c).map _) 0 =
      a • (planesFunctor k θ c').map ((planesFunctor k θ c).map _) 0
    rw [map_update k θ c F i (a • g), (map_update_index k θ c F rfl g 0 a).2,
      (map_update_index k θ c' _ (h0 _) _ 0 a).2, ← map_update]
  · exact congrArg (SkeinCat.obj k θ) (SurfaceBoundary.ext_pts
      ((pts_obj k θ (c.comp c') (fun i => SkeinCat.boundary k θ (P i)) 0).trans
        (pts_obj_obj k θ c c' P).symm))
  · choose D hD hcD using exists_diagram k θ c T
    obtain ⟨E, hE, hcE⟩ := exists_diagram k θ c' D 0
    have e : (planesFunctor k θ c ⋙ planesFunctor k θ c' ⋙ Pi.eval _ 0).map
        (fun i => SkeinCat.homMk k θ (T i) : P ⟶ Q) = SkeinCat.homMk k θ E :=
      (congrArg (fun F => (planesFunctor k θ c').map F 0) (funext hcD)).trans hcE
    refine HEq.trans ?_ (heq_of_eq e.symm)
    refine map_homMk k θ (c.comp c') T 0 E (pts_obj_obj k θ c c' P) (pts_obj_obj k θ c c' Q) ?_
    have hf : ∀ i, ((T i).figure.image (planeMap c i)).image (planeMap c' (c.index i)) =
        (T i).figure.image fun p => planeEquiv.symm ((c.comp c').map i (planeEquiv p)) := fun i =>
      ((T i).figure.map_map ((contMDiff_planeMap c i).mdifferentiable (by simp))
        ((contMDiff_planeMap c' (c.index i)).mdifferentiable (by simp))).trans
          (congrArg (T i).figure.image (funext fun p => by simp [planeMap, PlanesEmbedding.comp]))
    have hi : ∀ j, (D j).figure.image (planeMap c' j) = ⨆ i ∈ {i | c.index i = j},
        ((T i).figure.image (planeMap c i)).image (planeMap c' j) := fun j => by
      rw [hD]
      exact (SurfaceFigure.map_iSup _ _).trans (iSup_congr fun i => SurfaceFigure.map_iSup _ _)
    rw [hE]
    refine le_antisymm (iSup₂_le fun j _ => (hi j).trans_le (iSup₂_le ?_)) (iSup₂_le fun i _ => ?_)
    · rintro i rfl
      exact (hf i).trans_le (le_iSup₂_of_le i (h0 _) le_rfl)
    · refine (hf i).symm.trans_le (le_iSup₂_of_le (c.index i) (h0 _)
        (LE.le.trans_eq ?_ (hi (c.index i)).symm))
      exact le_iSup₂_of_le i (Set.mem_ofPred.2 rfl) le_rfl

end Published2.SkeinCategory.PlanesFunctorSanity
