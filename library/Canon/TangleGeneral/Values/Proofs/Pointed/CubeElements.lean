import Canon.TangleGeneral.Values.Proofs.Pointed.CubeReading
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeFaces

/-!
# Cubes at simplices

A simplex at the multi-index of a cube over a multi-index is a map out of the cube, natural in the
latter.  A simplex of the sides over the image of a face has a constant entry before the last two
or is one of the cube over that face.

## Main definitions

* `TangleGeneral.Values.imageSub a`, `noneSub J`: the image of a face and the empty part.
* `TangleGeneral.Values.cubeElement j z`: the map out of the cube given by a simplex.

## Main results

* `TangleGeneral.Values.cubeCorep_naturality`: cubes of faces are faces.
* `TangleGeneral.Values.mem_cubeSides_imageSub`, `mem_cubeSides_noneSub`: simplices of the sides.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismGeneral.Values (consIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {J J' : (Fin N → SimplexCategory)ᵒᵖ}

/-- The faces which factor through a given one. -/
def imageSub (a : J ⟶ J') : Local.Sub (mapSpace.corep J) :=
  Local.Sub.ofMem (fun {d _} (f : J ⟶ d) ↦ ∃ c : J' ⟶ d, a ≫ c = f) (fun _ _ h ↦ h)
    fun b _ f ⟨c, hc⟩ ↦ ⟨c ≫ b, by rw [← Category.assoc, hc]; rfl⟩

/-- The empty part. -/
def noneSub (J : (Fin N → SimplexCategory)ᵒᵖ) : Local.Sub (mapSpace.corep J) :=
  Local.Sub.ofMem (fun _ ↦ False) (fun _ _ h ↦ h) fun _ _ _ h ↦ h

/-- The image of a face contains it with all its faces. -/
theorem mem_imageSub (a : J ⟶ J') {d : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (c : ((mapSpace.corep J').obj d).obj l) :
    (imageSub a).Mem (l := l) (((mapSpace.corepMap a).app d).app l c) :=
  ⟨c, rfl⟩

/-- The map out of a corepresented diagram given by a simplex. -/
def elementHom {A : Local.Diagram N} (z : (A.obj J) _⦋0⦌) : mapSpace.corep J ⟶ A where
  app d :=
    { app := fun l ↦ ↾fun f : J ⟶ d ↦
        (A.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op ((A.map f).app (op ⦋0⦌) z)
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _ fun f ↦ by
        change (A.obj d).map _ _ = (A.obj d).map g ((A.obj d).map _ _)
        rw [← Functor.map_comp_apply]
        exact congrArg (fun t ↦ (A.obj d).map t _) (Subsingleton.elim _ _) }
  naturality d d' b := by
    ext l f
    change (A.obj d').map _ ((A.map (f ≫ b)).app (op ⦋0⦌) z) = (A.map b).app l ((A.obj d).map _ _)
    rw [A.map_comp, NatTrans.comp_app_apply, NatTrans.naturality_apply]

/-- It is natural in the multi-index. -/
theorem corepMap_elementHom {A : Local.Diagram N} (a : J ⟶ J') (z : (A.obj J) _⦋0⦌) :
    mapSpace.corepMap a ≫ elementHom z = elementHom ((A.map a).app (op ⦋0⦌) z) := by
  ext d l f
  change (A.obj d).map _ ((A.map (a ≫ f)).app (op ⦋0⦌) z) =
    (A.obj d).map _ ((A.map f).app (op ⦋0⦌) ((A.map a).app (op ⦋0⦌) z))
  rw [A.map_comp, NatTrans.comp_app_apply]

/-- It is natural in the diagram. -/
theorem elementHom_comp {A A' : Local.Diagram N} (z : (A.obj J) _⦋0⦌) (h : A ⟶ A') :
    elementHom z ≫ h = elementHom ((h.app J).app (op ⦋0⦌) z) := by
  ext d l f
  change (h.app d).app l ((A.obj d).map _ ((A.map f).app (op ⦋0⦌) z)) = _
  rw [NatTrans.naturality_apply]
  exact congrArg (fun t ↦ (A'.obj d).map _ t)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h.naturality f) (op ⦋0⦌)) z)

variable {K K' : Fin 2 → SimplexCategory}

/-- **Cubes of faces are faces.** -/
theorem cubeCorep_naturality (j : ℕ) (a : K' ⟶ K) :
    (cube j).map (mapSpace.corepMap a.op) ≫ (cubeCorep j K).hom =
      (cubeCorep j K').hom ≫ mapSpace.corepMap ((planeIndex j).map a).op := by
  induction j with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ j ih =>
    refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
    refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
    induction i using Fin.cases with
    | zero => exact (Category.comp_id _).symm
    | succ i =>
      exact congrArg (fun f ↦ f.unop i)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app ih _) l) z.2)

/-- The map out of the cube over a multi-index given by a simplex at the index of the cube. -/
def cubeElement (j : ℕ) {A : Local.Diagram (j + 2)}
    (z : (A.obj (op ((planeIndex j).obj K))) _⦋0⦌) : (cube j).obj (mapSpace.corep (op K)) ⟶ A :=
  (cubeCorep j K).hom ≫ elementHom z

/-- **It is natural in the multi-index.** -/
theorem cube_map_cubeElement (j : ℕ) {A : Local.Diagram (j + 2)} (a : K' ⟶ K)
    (z : (A.obj (op ((planeIndex j).obj K))) _⦋0⦌) :
    (cube j).map (mapSpace.corepMap a.op) ≫ cubeElement j z =
      cubeElement j ((A.map ((planeIndex j).map a).op).app (op ⦋0⦌) z) := by
  rw [cubeElement, cubeElement, ← Category.assoc, cubeCorep_naturality, Category.assoc,
    corepMap_elementHom]

/-- The cube over a multi-index lands in a part when the faces of the simplex do. -/
theorem cubeElement_mem (j : ℕ) {A : Local.Diagram (j + 2)}
    (z : (A.obj (op ((planeIndex j).obj K))) _⦋0⦌) (S : Local.Sub (mapSpace.corep (op K)))
    (P : ∀ {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}, (A.obj d).obj l → Prop)
    (hP : ∀ {d} {l} (f : op ((planeIndex j).obj K) ⟶ d),
      (cubeSides j S).Mem (((cubeCorep j K).inv.app d).app l f) →
        P ((A.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op ((A.map f).app (op ⦋0⦌) z)))
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (w : (((cube j).obj (mapSpace.corep (op K))).obj d).obj l) (hw : (cubeSides j S).Mem w) :
    P (((cubeElement j z).app d).app l w) := by
  refine hP (((cubeCorep j K).hom.app d).app l w) ?_
  rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app, Iso.hom_inv_id]

/-- **A simplex of the sides over the image of a face** has a constant entry before the last two or
is one of the cube over the face. -/
theorem mem_cubeSides_imageSub (j : ℕ) (a : K' ⟶ K) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (g : op ((planeIndex j).obj K) ⟶ d)
    (h : (cubeSides j (imageSub a.op)).Mem (((cubeCorep j K).inv.app d).app l g)) :
    (∃ i : Fin (j + 2), (i : ℕ) < j ∧ IsConstant (g.unop i)) ∨
      ∃ c, ((planeIndex j).map a).op ≫ c = g := by
  induction j with
  | zero => exact Or.inr h
  | succ j ih =>
    rcases h with h | h
    · exact Or.inl ⟨0, Nat.succ_pos _, h⟩
    rcases ih (d := (tailPart (j + 2)).obj d) (Quiver.Hom.op fun i ↦ g.unop i.succ) h with
      ⟨i, hi, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨i.succ, Nat.succ_lt_succ hi, hc⟩
    · refine Or.inr ⟨Quiver.Hom.op (Fin.cases (g.unop 0) (fun i ↦ c.unop i) :
        d.unop ⟶ (consIndex ⦋1⦌ (j + 2)).obj ((planeIndex j).obj K')), Quiver.Hom.unop_inj
          (funext fun i ↦ ?_)⟩
      induction i using Fin.cases with
      | zero => exact Category.comp_id (g.unop 0 : d.unop 0 ⟶ ⦋1⦌)
      | succ i => exact congrArg (fun f ↦ f.unop i) hc

/-- **A simplex of the sides over the empty part** has a constant entry before the last two. -/
theorem mem_cubeSides_noneSub (j : ℕ) {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (g : op ((planeIndex j).obj K) ⟶ d)
    (h : (cubeSides j (noneSub (op K))).Mem (((cubeCorep j K).inv.app d).app l g)) :
    ∃ i : Fin (j + 2), (i : ℕ) < j ∧ IsConstant (g.unop i) := by
  induction j with
  | zero => exact False.elim h
  | succ j ih =>
    rcases h with h | h
    · exact ⟨0, Nat.succ_pos _, h⟩
    obtain ⟨i, hi, hc⟩ := ih (d := (tailPart (j + 2)).obj d) (Quiver.Hom.op fun i ↦ g.unop i.succ) h
    exact ⟨i.succ, Nat.succ_lt_succ hi, hc⟩

/-- **A cube at a simplex followed by a map is the cube at the image.** -/
theorem elementHom_cubeElement_comp (j : ℕ) {A A' : Local.Diagram (j + 2)}
    (z : (A.obj (op ((planeIndex j).obj K))) _⦋0⦌) (h : A ⟶ A') :
    cubeElement j z ≫ h = cubeElement j ((h.app _).app (op ⦋0⦌) z) := by
  rw [cubeElement, cubeElement, Category.assoc, elementHom_comp]

end TangleGeneral.Values
