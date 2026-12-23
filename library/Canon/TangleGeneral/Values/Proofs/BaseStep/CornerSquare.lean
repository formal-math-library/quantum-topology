import Canon.TangleGeneral.Values.Proofs.Pointed.AlignedFibre

/-!
# The corner as a square on its boundary, read on four edges

Maps out of a diagram with one element per simplex are determined by their values at a covering
family of faces.  So maps out of the corner are pairs of a map out of its boundary and a square
whose four sides are those of the map.

## Main definitions

* `TangleGeneral.Values.subEval`: the value at a face of a part of a corepresented diagram.
* `TangleGeneral.Values.squareSides`, `boundarySides`: the four sides.

## Main results

* `TangleGeneral.Values.subEval_ext`: values at a cover determine maps.
* `TangleGeneral.Values.isPullback_boundarySides`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open CobordismLow.Local (pairIndex pairCorner cornerBoundary cornerBoundary_le)
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace_mem_corner)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

section Cover

variable {N : ℕ} {J : (Fin N → SimplexCategory)ᵒᵖ}
  {S : Local.Sub (Canon.mapSpace.corep J)}

/-- The value at a face of a part of a corepresented diagram. -/
def subEval (Y : Local.Diagram N) {J' : (Fin N → SimplexCategory)ᵒᵖ} (a : J ⟶ J')
    (h : ∀ {J'' : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (b : J' ⟶ J''),
      S.Mem (l := l) (a ≫ b)) :
    mapSpace S.toDiagram Y ⟶ Y.obj J' :=
  mapSpace.precomp (Local.Sub.lift (mapSpace.corepMap a) S fun b ↦ h b) Y ≫
    (mapSpace.evalCorep J' Y).hom

/-- The value at a face of a restricted map is the map of levels. -/
theorem precomp_ι_subEval (Y : Local.Diagram N) {J' : (Fin N → SimplexCategory)ᵒᵖ}
    (a : J ⟶ J') (h) :
    mapSpace.precomp S.ι Y ≫ subEval Y a h = (mapSpace.evalCorep J Y).hom ≫ Y.map a := by
  rw [subEval, ← Category.assoc, ← Canon.mapSpace.precomp_comp, Local.Sub.lift_ι,
    mapSpace.precomp_corepMap]

/-- **Values at a cover determine maps.** -/
theorem subEval_ext {Y : Local.Diagram N} {ι : Type} (F : ι → (Fin N → SimplexCategory)ᵒᵖ)
    (a : ∀ i, J ⟶ F i)
    (h : ∀ (i : ι) {J'' : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (b : F i ⟶ J''),
      S.Mem (l := l) (a i ≫ b))
    (hcover : ∀ {J'' : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (g : J ⟶ J''),
      S.Mem (l := l) g → ∃ i b, a i ≫ b = g)
    {l : SimplexCategoryᵒᵖ} {φ ψ : (mapSpace S.toDiagram Y).obj l}
    (e : ∀ i, (subEval Y (a i) (h i)).app l φ = (subEval Y (a i) (h i)).app l ψ) : φ = ψ := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  obtain ⟨⟨g, hg⟩, u⟩ := z
  obtain ⟨i, b, rfl⟩ := hcover g hg
  have hi :
      (mapSpace.precomp (Local.Sub.lift (mapSpace.corepMap (a i)) S fun b ↦ h i b) Y).app l φ =
      (mapSpace.precomp (Local.Sub.lift (mapSpace.corepMap (a i)) S fun b ↦ h i b) Y).app l ψ :=
    ((isIso_iff_bijective ((mapSpace.evalCorep (F i) Y).hom.app l)).1 inferInstance).1 (e i)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hi K) m)
    ((b, u) : ((Canon.mapSpace.corep (F i)).obj K).obj m × _)

end Cover

/-- A pullback stays one after a monomorphism on the common base. -/
theorem isPullback_comp_mono {P A B C D : SSet.{0}} {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ C}
    {g : B ⟶ C} (sq : IsPullback p q f g) (j : C ⟶ D) [Mono j] :
    IsPullback p q (f ≫ j) (g ≫ j) :=
  IsPullback.of_isLimit' ⟨by rw [reassoc_of% sq.w]⟩
    (PullbackCone.IsLimit.mk _
      (fun s ↦ sq.lift s.fst s.snd ((cancel_mono j).1 (by simpa using s.condition)))
      (fun s ↦ sq.lift_fst _ _ _) (fun s ↦ sq.lift_snd _ _ _)
      fun s m h₁ h₂ ↦ sq.hom_ext (by simpa using h₁) (by simpa using h₂))

/-- A map of the indices of cells. -/
def cellMap {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    op (cellIndex a b) ⟶ op (cellIndex a' b') :=
  Quiver.Hom.op fun i ↦ match i with
    | 0 => θ
    | 1 => θ'

/-- The target, source and two further sides of a square. -/
abbrev squareTarget : op (cellIndex 1 1) ⟶ op (cellIndex 1 0) :=
  cellMap (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)

/-- The source of a square. -/
abbrev squareSource : op (cellIndex 1 1) ⟶ op (cellIndex 1 0) :=
  cellMap (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)

/-- The side of a square at a vertex of the first direction. -/
abbrev squareSide (v : Fin 2) : op (cellIndex 1 1) ⟶ op (cellIndex 0 1) :=
  cellMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)

/-- The index of a side of a square. -/
abbrev sideIndex : Fin 2 ⊕ Fin 2 → (Fin 2 → SimplexCategory)ᵒᵖ :=
  Sum.elim (fun _ ↦ op (cellIndex 1 0)) fun _ ↦ op (cellIndex 0 1)

/-- The four sides of a square. -/
abbrev sideFace : ∀ i, op (cellIndex 1 1) ⟶ sideIndex i := fun i ↦ match i with
  | .inl v => cellMap (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
  | .inr v => squareSide v

variable (Z : Local.Diagram 2)

/-- The product of the spaces of the four sides. -/
abbrev sidesSpace : SSet.{0} :=
  (Z.obj (op (cellIndex 1 0)) ⊗ Z.obj (op (cellIndex 1 0))) ⊗
    (Z.obj (op (cellIndex 0 1)) ⊗ Z.obj (op (cellIndex 0 1)))

/-- **The four sides of a square.** -/
def squareSides : Z.obj (op (cellIndex 1 1)) ⟶ sidesSpace Z :=
  lift (lift (Z.map squareTarget) (Z.map squareSource))
    (lift (Z.map (squareSide 0)) (Z.map (squareSide 1)))

/-- A side of the square of the corner lies in the boundary. -/
theorem sideFace_mem (i : Fin 2 ⊕ Fin 2) {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (b : sideIndex i ⟶ J) :
    labelledFace (squareFace ≫ sideFace i ≫ b) ∈ cornerBoundary := by
  refine ⟨pairCorner.lower (labelledFace_comp_le squareFace _) squareFace_mem, fun h ↦ ?_⟩
  rcases i with v | v
  · obtain ⟨p, hp⟩ := (mem_labelledFace_iff _ 1 _).1 (h.2.2 (Finset.mem_insert_self _ _))
    obtain ⟨p', hp'⟩ := (mem_labelledFace_iff _ 1 _).1
      (h.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact absurd (hp.symm.trans hp') (by decide : (0 : Fin 3) ≠ 1)
  · obtain ⟨p, hp⟩ := (mem_labelledFace_iff _ 0 _).1 (h.2.1 (Finset.mem_insert_self _ _))
    obtain ⟨p', hp'⟩ := (mem_labelledFace_iff _ 0 _).1
      (h.2.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact absurd (hp.symm.trans hp') (by decide : (1 : Fin 4) ≠ 3)

/-- Every face of the square in the boundary is on one of its sides. -/
theorem exists_sideFace_comp {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (g : op (cellIndex 1 1) ⟶ J) (hg : labelledFace (squareFace ≫ g) ∈ cornerBoundary) :
    ∃ i b, sideFace i ≫ b = g := by
  have hc : ∀ i : Fin 2, (∀ p, (g.unop i).toOrderHom p = (g.unop i).toOrderHom 0) ∨
      ∀ x, ∃ p, (g.unop i).toOrderHom p = x := fun i ↦ by
    by_cases h : ∀ p, (g.unop i).toOrderHom p = (g.unop i).toOrderHom 0
    · exact Or.inl h
    obtain ⟨p, hp⟩ := not_forall.1 h
    refine Or.inr fun x ↦ ?_
    have key : ∀ u w v : Fin 2, u ≠ w → u = v ∨ w = v := by decide
    match i, p, hp, x with
    | 0, p, hp, x =>
      exact (key ((g.unop 0).toOrderHom p) ((g.unop 0).toOrderHom 0) x hp).elim
        (fun e ↦ ⟨p, e⟩) fun e ↦ ⟨0, e⟩
    | 1, p, hp, x =>
      exact (key ((g.unop 1).toOrderHom p) ((g.unop 1).toOrderHom 0) x hp).elim
        (fun e ↦ ⟨p, e⟩) fun e ↦ ⟨0, e⟩
  rcases hc 0 with h₀ | h₀
  · refine ⟨.inr ((g.unop 0).toOrderHom 0), Quiver.Hom.op fun i ↦ match i with
      | 0 => SimplexCategory.const (J.unop 0) ⦋0⦌ 0
      | 1 => g.unop 1, Quiver.Hom.unop_inj (funext fun i ↦ ?_)⟩
    match i with
    | 0 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p ↦ (h₀ p).symm))
    | 1 => exact Category.comp_id (g.unop 1)
  rcases hc 1 with h₁ | h₁
  · refine ⟨.inl ((g.unop 1).toOrderHom 0), Quiver.Hom.op fun i ↦ match i with
      | 0 => g.unop 0
      | 1 => SimplexCategory.const (J.unop 1) ⦋0⦌ 0, Quiver.Hom.unop_inj (funext fun i ↦ ?_)⟩
    match i with
    | 0 => exact Category.comp_id (g.unop 0)
    | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p ↦ (h₁ p).symm))
  refine absurd hg.2 (not_not.2 ⟨zero_mem_labelledFace _,
    Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_),
    Finset.insert_subset ?_ (Finset.singleton_subset_iff.2 ?_)⟩)
  · exact (mem_labelledFace_iff _ 0 _).2 ((h₀ (0 : Fin 2)).imp fun p hp ↦
      congrArg (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom hp)
  · exact (mem_labelledFace_iff _ 0 _).2 ((h₀ (1 : Fin 2)).imp fun p hp ↦
      congrArg (SimplexCategory.mkOfLe (n := 3) 1 3 (Fin.le_last 1)).toOrderHom hp)
  · exact (mem_labelledFace_iff _ 1 _).2 ((h₁ (0 : Fin 2)).imp fun p hp ↦
      congrArg (SimplexCategory.δ (2 : Fin 3)).toOrderHom hp)
  · exact (mem_labelledFace_iff _ 1 _).2 ((h₁ (1 : Fin 2)).imp fun p hp ↦
      congrArg (SimplexCategory.δ (2 : Fin 3)).toOrderHom hp)

/-- The value of a map out of the boundary at a side of the square. -/
abbrev sideEval (i : Fin 2 ⊕ Fin 2) :
    mapSpace (shape cornerBoundary).toDiagram Z ⟶ Z.obj (sideIndex i) :=
  faceEval (squareFace ≫ sideFace i) (by simpa using sideFace_mem i (𝟙 _))

/-- **The sides of the square of a map out of the boundary.** -/
def boundarySides : mapSpace (shape cornerBoundary).toDiagram Z ⟶ sidesSpace Z :=
  lift (lift (sideEval Z (.inl 1)) (sideEval Z (.inl 0)))
    (lift (sideEval Z (.inr 0)) (sideEval Z (.inr 1)))

/-- **Maps out of the corner are maps out of its boundary and squares with the same sides.** -/
theorem isPullback_boundarySides :
    IsPullback (mapSpace.precomp (shapeMap cornerBoundary_le) Z)
      (faceEval squareFace squareFace_mem) (boundarySides Z) (squareSides Z) := by
  have att := Local.Sub.isPushout_attach (faceMap squareFace squareFace_mem ≫ (shape pairCorner).ι)
    (shape_mono cornerBoundary_le)
    (fun z ↦ pairCorner.lower (labelledFace_comp_le squareFace z) squareFace_mem)
    (fun z hz ↦ (mem_cornerBoundary_or_of_corner z hz).imp id fun ⟨a, ha⟩ ↦ ⟨a, ha⟩)
    fun a a' _ _ e ↦ squareFace_comp_injective a a' e
  let T := faceTrace cornerBoundary squareFace squareFace_mem
  have hT : ∀ i {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (b : sideIndex i ⟶ J),
      T.Mem (l := l) (sideFace i ≫ b) := fun i _ _ b ↦ sideFace_mem i b
  let j : mapSpace T.toDiagram Z ⟶ sidesSpace Z :=
    lift (lift (subEval Z (sideFace (.inl 1)) fun b ↦ hT (.inl 1) b)
        (subEval Z (sideFace (.inl 0)) fun b ↦ hT (.inl 0) b))
      (lift (subEval Z (sideFace (.inr 0)) fun b ↦ hT (.inr 0) b)
        (subEval Z (sideFace (.inr 1)) fun b ↦ hT (.inr 1) b))
  have hinj : ∀ l, Function.Injective (j.app l) := fun l φ ψ e ↦
    subEval_ext (fun i ↦ sideIndex i) sideFace hT (fun {_ _} g hg ↦ exists_sideFace_comp g hg)
      fun i ↦ match i with
        | .inl 1 => congrArg (fun t ↦ t.1.1) e
        | .inl 0 => congrArg (fun t ↦ t.1.2) e
        | .inr 0 => congrArg (fun t ↦ t.2.1) e
        | .inr 1 => congrArg (fun t ↦ t.2.2) e
  have hj : Mono j := by
    have : ∀ l, Mono (j.app l) := fun l ↦ (mono_iff_injective _).2 (hinj l)
    exact NatTrans.mono_of_mono_app _
  have sq := (isPullback_comp_mono (Canon.mapSpace.isPullback_precomp att Z) j).of_iso
    (Iso.refl _) (Iso.refl _) (mapSpace.evalCorep (op (cellIndex 1 1)) Z) (Iso.refl _)
    (f' := boundarySides Z) (g' := squareSides Z)
    (fst' := mapSpace.precomp (shapeMap cornerBoundary_le) Z)
    (snd' := faceEval squareFace squareFace_mem) (by simp) (by simp [faceEval]; rfl) ?_ ?_
  · exact sq
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, j, comp_lift, boundarySides]
    congr 1
  · simp only [Iso.refl_hom, Category.comp_id, j, comp_lift, squareSides]
    congr 1 <;> congr 1 <;> exact precomp_ι_subEval Z _ _

end TangleGeneral.Values

end
