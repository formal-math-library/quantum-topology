import Canon.TangleGeneral.Local.Proofs.Box
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Maps out of a cosimplicial diagram

A cosimplicial diagram of diagrams `D` gives, for every diagram `Z`, the simplicial set of maps
out of it.  If a part `G` of `D` is locally the whole in every degree and the faces of `D` meet
outside `G` only as the faces of a simplex do, then restriction to `G` is a trivial fibration for
every target.

## Main definitions

* `TangleGeneral.Local.sing D Z`, `singMap α Z`: the maps out of a cosimplicial diagram, and
  restriction to a part.
* `TangleGeneral.Local.FacesMeetOver α`: the faces of a cosimplicial diagram meet over a part
  only as those of a simplex do.

## Main results

* `TangleGeneral.Local.FacesMeetOver.rlp_singMap`: restriction to a local part is a trivial
  fibration.
-/

open CategoryTheory Simplicial Opposite SimplexCategory

noncomputable section

namespace TangleGeneral

/-- Maps of diagrams are equal when they are equal on all simplices. -/
theorem diagram_hom_ext {N : ℕ} {X Y : Local.Diagram N} {f g : X ⟶ Y}
    (h : ∀ K L z, (f.app K).app L z = (g.app K).app L z) : f = g :=
  NatTrans.ext (funext fun K ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ (h K L))

end TangleGeneral

namespace TangleGeneral.Local

variable {N : ℕ}

/-- A map into a diagram extends along a local monomorphism when the diagram is a target. -/
theorem IsLocal.exists_extension {X Y Z : Diagram N} {i : X ⟶ Y} [Mono i] (h : IsLocal i)
    (hZ : IsTarget Z) (f : X ⟶ Z) : ∃ g : Y ⟶ Z, i ≫ g = f := by
  let b : (∂Δ[0] : SSet.{0}) ⟶ Canon.mapSpace Y Z :=
    SSet.Subcomplex.homOfLE SSet.boundary_zero.le ≫ SSet.Subcomplex.isInitialBot.to _
  have : HasLiftingProperty (∂Δ[0] : SSet.Subcomplex _).ι (Canon.mapSpace.precomp i Z) :=
    h.rlp_precomp hZ _ (inferInstanceAs (Mono _))
  have sq : CommSq b (∂Δ[0] : SSet.Subcomplex _).ι (Canon.mapSpace.precomp i Z)
      (SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom f)) := ⟨SSet.boundary.hom_ext₀⟩
  obtain ⟨g, hg⟩ := Canon.mapSpace.ofHom_surjective (SSet.yonedaEquiv sq.lift)
  refine ⟨g, Canon.mapSpace.ofHom_injective ?_⟩
  rw [← Canon.mapSpace.precomp_ofHom, hg, ← SSet.yonedaEquiv_comp, sq.fac_right,
    Equiv.apply_symm_apply]

/-- The maps out of a cosimplicial diagram into a diagram, as a simplicial set. -/
def sing (D : SimplexCategory ⥤ Diagram N) (Z : Diagram N) : SSet.{0} :=
  D.op ⋙ yoneda.obj Z

variable {G D : SimplexCategory ⥤ Diagram N} {Z : Diagram N}

/-- Restriction of the maps out of a cosimplicial diagram to a part. -/
def singMap (α : G ⟶ D) (Z : Diagram N) : sing D Z ⟶ sing G Z :=
  Functor.whiskerRight (NatTrans.op α) (yoneda.obj Z)

/-- The simplices of maps out of a cosimplicial diagram are the maps out of its degrees. -/
def singEquiv {n : ℕ} : (Δ[n] ⟶ sing D Z) ≃ (D.obj ⦋n⦌ ⟶ Z) :=
  SSet.yonedaEquiv

/-- A face of a simplex of maps is composition with the map of the cosimplicial diagram. -/
theorem singEquiv_map_comp {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (w : Δ[n] ⟶ sing D Z) :
    singEquiv (SSet.stdSimplex.map f ≫ w) = D.map f ≫ singEquiv w := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective w
  refine (congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_naturality_left f x)).trans ?_
  refine (Equiv.apply_symm_apply _ _).trans ?_
  exact congrArg (D.map f ≫ ·) (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm

/-- The restriction of a simplex of maps is composition with the inclusion of the part. -/
theorem singEquiv_comp_singMap (α : G ⟶ D) {n : ℕ} (w : Δ[n] ⟶ sing D Z) :
    singEquiv (w ≫ singMap α Z) = α.app ⦋n⦌ ≫ singEquiv w :=
  rfl

/-- The faces of a cosimplicial diagram are injective, the faces of a point of the part come
from the part, and two faces meet over the part only as two faces of a simplex do. -/
structure FacesMeetOver (α : G ⟶ D) : Prop where
  /-- The part is included by monomorphisms. -/
  mono : ∀ m, Mono (α.app m)
  /-- The faces are monomorphisms. -/
  mono_δ : ∀ n (i : Fin (n + 2)), Mono (D.map (δ i))
  /-- A point whose face is in the part is in the part. -/
  mem_range : ∀ n (i : Fin (n + 2)) {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y : ((D.obj ⦋n⦌).obj K).obj l),
    (Sub.range (α.app ⦋n + 1⦌)).Mem (((D.map (δ i)).app K).app l y) →
      (Sub.range (α.app ⦋n⦌)).Mem y
  /-- Two faces meet in the common face of theirs. -/
  exists_face : ∀ n (i j : Fin (n + 2)), i ≤ j →
    ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y y' : ((D.obj ⦋n + 1⦌).obj K).obj l),
      ((D.map (δ i.castSucc)).app K).app l y = ((D.map (δ j.succ)).app K).app l y' →
        ∃ z, ((D.map (δ j)).app K).app l z = y ∧ ((D.map (δ i)).app K).app l z = y'
  /-- The two ends of an edge meet only in the part. -/
  mem_range_zero : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (y y' : ((D.obj ⦋0⦌).obj K).obj l),
    ((D.map (δ (0 : Fin 2))).app K).app l y = ((D.map (δ (1 : Fin 2))).app K).app l y' →
      (Sub.range (α.app ⦋0⦌)).Mem y

namespace FacesMeetOver

variable {α : G ⟶ D}

/-- The subdiagram spanned by the part and some faces. -/
def faces (α : G ⟶ D) (n : ℕ) (S : Finset (Fin (n + 2))) : Sub (D.obj ⦋n + 1⦌) :=
  Sub.union (Sub.range (α.app _)) (Sub.iUnion fun i : S ↦ Sub.range (D.map (δ i.1)))

/-- The part is natural on points. -/
theorem app_naturality (α : G ⟶ D) {m n : SimplexCategory} (f : m ⟶ n)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (x : ((G.obj m).obj K).obj l) :
    ((D.map f).app K).app l (((α.app m).app K).app l x) =
      ((α.app n).app K).app l (((G.map f).app K).app l x) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (α.naturality f) K) l) x).symm

/-- The cosimplicial diagram is functorial on points. -/
theorem map_comp_app {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (x : ((D.obj a).obj K).obj l) :
    ((D.map (f ≫ g)).app K).app l x =
      ((D.map g).app K).app l (((D.map f).app K).app l x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (D.map_comp f g) K) l) x

/-- Two different faces meet in their common face. -/
theorem exists_common_face (h : FacesMeetOver α) {n : ℕ} {i j : Fin (n + 3)} (hij : i ≠ j)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {y y' : ((D.obj ⦋n + 1⦌).obj K).obj l}
    (e : ((D.map (δ i)).app K).app l y = ((D.map (δ j)).app K).app l y') :
    ∃ (a b : Fin (n + 2)) (z : ((D.obj ⦋n⦌).obj K).obj l), i.succAbove a = j ∧
      δ a ≫ δ i = δ b ≫ δ j ∧ ((D.map (δ a)).app K).app l z = y ∧
      ((D.map (δ b)).app K).app l z = y' := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨a, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
    obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hlt)
    have hle : b ≤ a := Fin.castSucc_lt_succ_iff.1 hlt
    obtain ⟨z, hz, hz'⟩ := h.exists_face n b a hle y y' e
    exact ⟨a, b, z, Fin.succAbove_castSucc_of_le _ _ hle, (δ_comp_δ hle).symm, hz, hz'⟩
  · obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hlt)
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hlt)
    have hle : a ≤ b := Fin.castSucc_lt_succ_iff.1 hlt
    obtain ⟨z, hz', hz⟩ := h.exists_face n a b hle y' y e.symm
    exact ⟨a, b, z, Fin.succAbove_succ_of_le _ _ hle, δ_comp_δ hle, hz, hz'⟩

/-- Two different points of an edge meet in the part. -/
theorem exists_common_vertex (h : FacesMeetOver α) {i j : Fin 2} (hij : i ≠ j)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {y y' : ((D.obj ⦋0⦌).obj K).obj l}
    (e : ((D.map (δ i)).app K).app l y = ((D.map (δ j)).app K).app l y') :
    (Sub.range (α.app ⦋0⦌)).Mem y := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h.mem_range_zero y y' e
  · obtain ⟨x, hx⟩ := h.mem_range_zero y' y e.symm
    refine h.mem_range 0 1 y ⟨((G.map (δ (0 : Fin 2))).app K).app l x, ?_⟩
    rw [← app_naturality, hx]
    exact e.symm
  · exact absurd rfl hij

/-- The inclusion of the part and some faces is local when the preimages in a face of such
subdiagrams are. -/
theorem isLocal_ι_faces_of_preimage (h : FacesMeetOver α) (hloc : ∀ m, IsLocal (α.app m)) {n : ℕ}
    (hpre : ∀ (i : Fin (n + 2)) (S : Finset (Fin (n + 2))), i ∉ S →
      IsLocal (Sub.preimage (D.map (δ i)) (faces α n S)).ι)
    (S : Finset (Fin (n + 2))) : IsLocal (faces α n S).ι := by
  have := h.mono
  induction S using Finset.induction with
  | empty =>
    rw [show faces α n ∅ = Sub.range (α.app _) from Sub.ext fun z ↦
      ⟨fun hz ↦ hz.elim id fun ⟨i, _⟩ ↦ absurd i.2 (Finset.notMem_empty _), Or.inl⟩]
    exact Sub.isLocal_ι_range _ (hloc _)
  | @insert i S hi ih =>
    have hle : faces α n S ≤ faces α n (insert i S) := fun _ _ _ hz ↦
      hz.imp id fun ⟨j, hj⟩ ↦ ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, hj⟩
    refine IsLocal.of_comp_left ?_ (show IsLocal (Sub.homOfLE hle ≫ _) from
      (Sub.homOfLE_ι hle).symm ▸ ih)
    have := h.mono_δ n i
    refine Sub.isLocal_of_attach (D.map (δ i)) hle
      (fun y ↦ Or.inr ⟨⟨i, Finset.mem_insert_self i S⟩, y, rfl⟩) (fun z hz ↦ ?_)
      (fun y y' _ _ e ↦ injective_app_of_mono _ _ _ e) (hpre i S hi)
    rcases hz with hz | ⟨⟨j, hj⟩, hz⟩
    · exact Or.inl (Or.inl hz)
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Or.inr hz
      · exact Or.inl (Or.inr ⟨⟨j, hj⟩, hz⟩)

/-- The inclusion of the part and some faces is local. -/
theorem isLocal_ι_faces (h : FacesMeetOver α) (hloc : ∀ m, IsLocal (α.app m)) :
    ∀ (n : ℕ) (S : Finset (Fin (n + 2))), IsLocal (faces α n S).ι := by
  have := h.mono
  intro n
  induction n with
  | zero =>
    refine h.isLocal_ι_faces_of_preimage hloc fun i S hi ↦ ?_
    rw [show Sub.preimage (D.map (δ i)) (faces α 0 S) = Sub.range (α.app _) from
      Sub.ext fun {K l} y ↦ ⟨?_, ?_⟩]
    · exact Sub.isLocal_ι_range _ (hloc _)
    · rintro (hy | ⟨⟨j, hj⟩, y', hy⟩)
      · exact h.mem_range 0 i y hy
      · exact h.exists_common_vertex (by rintro rfl; exact hi hj) hy.symm
    · rintro ⟨x, rfl⟩
      exact Or.inl ⟨_, (app_naturality α (δ i) x).symm⟩
  | succ n IH =>
    refine h.isLocal_ι_faces_of_preimage hloc fun i S hi ↦ ?_
    rw [show Sub.preimage (D.map (δ i)) (faces α (n + 1) S) =
      faces α n (Finset.univ.filter fun a ↦ i.succAbove a ∈ S) from
      Sub.ext fun {K l} y ↦ ⟨?_, ?_⟩]
    · exact IH _
    · rintro (hy | ⟨⟨j, hj⟩, y', hy⟩)
      · exact Or.inl (h.mem_range (n + 1) i y hy)
      · obtain ⟨a, b, z, hab, -, hz, -⟩ :=
          h.exists_common_face (i := i) (j := j) (by rintro rfl; exact hi hj) hy.symm
        exact Or.inr ⟨⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hab ▸ hj⟩⟩, z, hz⟩
    · rintro (⟨x, rfl⟩ | ⟨⟨a, ha⟩, z, rfl⟩)
      · exact Or.inl ⟨_, (app_naturality α (δ i) x).symm⟩
      · obtain ⟨θ, hθ⟩ := eq_comp_δ_of_not_surjective' (δ a ≫ δ i) (i.succAbove a)
          fun x ↦ (Fin.succAbove_right_injective.ne (Fin.succAbove_ne a x) :
            i.succAbove (a.succAbove x) ≠ i.succAbove a)
        refine Or.inr ⟨⟨i.succAbove a, (Finset.mem_filter.1 ha).2⟩,
          ((D.map θ).app K).app l z, ?_⟩
        rw [← map_comp_app, ← map_comp_app, hθ]

/-- The value prescribed at a simplex of the part or of a face by maps on them. -/
def GluedValue (α : G ⟶ D) {n : ℕ} (g : G.obj ⦋n + 1⦌ ⟶ Z)
    (φ : Fin (n + 2) → (D.obj ⦋n⦌ ⟶ Z)) {K : (Fin N → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (z : ((D.obj ⦋n + 1⦌).obj K).obj l) (w : (Z.obj K).obj l) : Prop :=
  (∃ x, ((α.app _).app K).app l x = z ∧ (g.app K).app l x = w) ∨
    ∃ i y, ((D.map (δ i)).app K).app l y = z ∧ ((φ i).app K).app l y = w

/-- Compatible maps prescribe at most one value. -/
theorem gluedValue_unique (h : FacesMeetOver α) {n : ℕ} (g : G.obj ⦋n + 1⦌ ⟶ Z)
    (φ : Fin (n + 2) → (D.obj ⦋n⦌ ⟶ Z)) (hg : ∀ i, G.map (δ i) ≫ g = α.app _ ≫ φ i)
    (hφ : ∀ i j {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y y' : ((D.obj ⦋n⦌).obj K).obj l),
      ((D.map (δ i)).app K).app l y = ((D.map (δ j)).app K).app l y' →
        ((φ i).app K).app l y = ((φ j).app K).app l y')
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {z : ((D.obj ⦋n + 1⦌).obj K).obj l} {w w' : (Z.obj K).obj l}
    (hw : GluedValue α g φ z w) (hw' : GluedValue α g φ z w') : w = w' := by
  have := h.mono
  have hmixed : ∀ x i y, ((α.app _).app K).app l x = ((D.map (δ i)).app K).app l y →
      (g.app K).app l x = ((φ i).app K).app l y := by
    intro x i y e
    obtain ⟨x', rfl⟩ := h.mem_range n i y ⟨x, e⟩
    rw [app_naturality] at e
    rw [injective_app_of_mono _ K l e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hg i) K) l) x'
  rcases hw with ⟨x, hx, rfl⟩ | ⟨i, y, hy, rfl⟩ <;>
    rcases hw' with ⟨x', hx', rfl⟩ | ⟨j, y', hy', rfl⟩
  · rw [injective_app_of_mono _ K l (hx.trans hx'.symm)]
  · exact hmixed x j y' (hx.trans hy'.symm)
  · exact (hmixed x' i y (hx'.trans hy.symm)).symm
  · exact hφ i j y y' (hy.trans hy'.symm)

/-- Compatible maps on the part and on the faces give a map on their union. -/
theorem exists_desc_faces (h : FacesMeetOver α) {n : ℕ} (g : G.obj ⦋n + 1⦌ ⟶ Z)
    (φ : Fin (n + 2) → (D.obj ⦋n⦌ ⟶ Z)) (hg : ∀ i, G.map (δ i) ≫ g = α.app _ ≫ φ i)
    (hφ : ∀ i j {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (y y' : ((D.obj ⦋n⦌).obj K).obj l),
      ((D.map (δ i)).app K).app l y = ((D.map (δ j)).app K).app l y' →
        ((φ i).app K).app l y = ((φ j).app K).app l y') :
    ∃ L : (faces α n Finset.univ).toDiagram ⟶ Z,
      (Sub.lift (α.app _) (faces α n Finset.univ) fun x ↦ Or.inl ⟨x, rfl⟩) ≫ L = g ∧
      ∀ i, (Sub.lift (D.map (δ i)) (faces α n Finset.univ)
        fun y ↦ Or.inr ⟨⟨i, Finset.mem_univ i⟩, y, rfl⟩) ≫ L = φ i := by
  have hex : ∀ {K l} (z : ((faces α n Finset.univ).toDiagram.obj K).obj l),
      ∃ w, GluedValue α g φ z.1 w := by
    rintro K l ⟨z, ⟨x, hx⟩ | ⟨i, y, hy⟩⟩
    · exact ⟨_, Or.inl ⟨x, hx, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨i.1, y, hy, rfl⟩⟩
  choose v hv using @hex
  let L : (faces α n Finset.univ).toDiagram ⟶ Z :=
    { app := fun K ↦
        { app := fun l ↦ ↾fun z ↦ v z
          naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
            change v _ = (Z.obj K).map f (v z)
            refine h.gluedValue_unique g φ hg hφ (hv _) ?_
            rcases hv z with ⟨x, hx, hw⟩ | ⟨i, y, hy, hw⟩
            · exact Or.inl ⟨((G.obj _).obj K).map f x,
                (NatTrans.naturality_apply ((α.app _).app K) f x).trans
                  (congrArg (((D.obj _).obj K).map f) hx),
                (NatTrans.naturality_apply (g.app K) f x).trans
                  (congrArg ((Z.obj K).map f) hw)⟩
            · exact Or.inr ⟨i, ((D.obj _).obj K).map f y,
                (NatTrans.naturality_apply ((D.map (δ i)).app K) f y).trans
                  (congrArg (((D.obj _).obj K).map f) hy),
                (NatTrans.naturality_apply ((φ i).app K) f y).trans
                  (congrArg ((Z.obj K).map f) hw)⟩ }
      naturality := fun K K' a ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        change v _ = (Z.map a).app l (v z)
        refine h.gluedValue_unique g φ hg hφ (hv _) ?_
        rcases hv z with ⟨x, hx, hw⟩ | ⟨i, y, hy, hw⟩
        · exact Or.inl ⟨((G.obj _).map a).app l x,
            (ConcreteCategory.congr_hom (NatTrans.congr_app ((α.app _).naturality a) l) x).trans
              (congrArg (((D.obj _).map a).app l) hx),
            (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality a) l) x).trans
              (congrArg ((Z.map a).app l) hw)⟩
        · exact Or.inr ⟨i, ((D.obj _).map a).app l y,
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app ((D.map (δ i)).naturality a) l) y).trans
              (congrArg (((D.obj _).map a).app l) hy),
            (ConcreteCategory.congr_hom (NatTrans.congr_app ((φ i).naturality a) l) y).trans
              (congrArg ((Z.map a).app l) hw)⟩ }
  refine ⟨L, ?_, fun i ↦ ?_⟩
  · ext K l x
    exact h.gluedValue_unique g φ hg hφ (hv _) (Or.inl ⟨x, rfl, rfl⟩)
  · ext K l y
    exact h.gluedValue_unique g φ hg hφ (hv _) (Or.inr ⟨i, y, rfl, rfl⟩)

/-- The maps out of the faces given by a map out of a boundary agree on simplices the faces
share. -/
theorem app_eq_of_boundary (h : FacesMeetOver α) {n : ℕ}
    (u : (∂Δ[n + 1] : SSet.{0}) ⟶ sing D Z) (g : G.obj ⦋n + 1⦌ ⟶ Z)
    (hg : ∀ i, G.map (δ i) ≫ g = α.app _ ≫ singEquiv (SSet.boundary.ι i ≫ u))
    {i j : Fin (n + 2)} {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {y y' : ((D.obj ⦋n⦌).obj K).obj l}
    (e : ((D.map (δ i)).app K).app l y = ((D.map (δ j)).app K).app l y') :
    ((singEquiv (SSet.boundary.ι i ≫ u)).app K).app l y =
      ((singEquiv (SSet.boundary.ι j ≫ u)).app K).app l y' := by
  have := h.mono
  rcases eq_or_ne i j with rfl | hij
  · have := h.mono_δ n i
    rw [injective_app_of_mono _ K l e]
  cases n with
  | zero =>
    obtain ⟨x, rfl⟩ := h.exists_common_vertex hij e
    obtain ⟨x', rfl⟩ := h.exists_common_vertex hij.symm e.symm
    rw [app_naturality, app_naturality] at e
    have hi := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (hg i) K) l) x
    have hj := ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (hg j) K) l) x'
    exact hi.symm.trans ((congrArg (g.app K |>.app l)
      (injective_app_of_mono _ K l e)).trans hj)
  | succ n =>
    obtain ⟨a, b, z, -, hab, rfl, rfl⟩ := h.exists_common_face hij e
    have hw : D.map (δ a) ≫ singEquiv (SSet.boundary.ι i ≫ u) =
        D.map (δ b) ≫ singEquiv (SSet.boundary.ι j ≫ u) := by
      rw [← singEquiv_map_comp, ← singEquiv_map_comp, ← Category.assoc,
        ← Category.assoc]
      refine congrArg (fun t ↦ singEquiv (t ≫ u)) ?_
      rw [← cancel_mono (∂Δ[n + 2] : SSet.Subcomplex _).ι, Category.assoc, Category.assoc,
        SSet.boundary.ι_ι, SSet.boundary.ι_ι]
      exact ((SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ hab)).trans
        (SSet.stdSimplex.map_comp _ _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hw K) l) z

/-- **Restriction to a local part is a trivial fibration.** -/
theorem rlp_singMap (h : FacesMeetOver α) (hloc : ∀ m, IsLocal (α.app m)) (hZ : IsTarget Z) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (singMap α Z) := by
  have := h.mono
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  cases n with
  | zero =>
    obtain ⟨ψ, hψ⟩ := (hloc ⦋0⦌).exists_extension hZ (singEquiv v)
    refine CommSq.HasLift.mk' ⟨singEquiv.symm ψ, SSet.boundary.hom_ext₀, ?_⟩
    refine singEquiv.injective ?_
    rw [singEquiv_comp_singMap, Equiv.apply_symm_apply, hψ]
  | succ n =>
    let φ : Fin (n + 2) → (D.obj ⦋n⦌ ⟶ Z) := fun i ↦
      singEquiv (SSet.boundary.ι i ≫ u)
    have hg : ∀ i, G.map (δ i) ≫ singEquiv v = α.app _ ≫ φ i := fun i ↦ by
      rw [← singEquiv_map_comp, ← singEquiv_comp_singMap, Category.assoc, sq.w,
        ← Category.assoc]
      rfl
    obtain ⟨L, hL, hL'⟩ := h.exists_desc_faces (singEquiv v) φ hg
      (fun _ _ {_ _} _ _ e ↦ h.app_eq_of_boundary u (singEquiv v) hg e)
    obtain ⟨ψ, hψ⟩ := (h.isLocal_ι_faces hloc n Finset.univ).exists_extension hZ L
    refine CommSq.HasLift.mk' ⟨singEquiv.symm ψ, ?_, ?_⟩
    · refine SSet.boundary.hom_ext fun i ↦ singEquiv.injective ?_
      rw [SSet.boundary.ι_ι_assoc, show SSet.stdSimplex.δ i = SSet.stdSimplex.map (δ i) from rfl,
        singEquiv_map_comp, Equiv.apply_symm_apply]
      refine Eq.trans ?_ (hL' i)
      rw [← hψ]
      rfl
    · refine singEquiv.injective ?_
      rw [singEquiv_comp_singMap, Equiv.apply_symm_apply, ← hL, ← hψ]
      rfl

end FacesMeetOver

end TangleGeneral.Local
