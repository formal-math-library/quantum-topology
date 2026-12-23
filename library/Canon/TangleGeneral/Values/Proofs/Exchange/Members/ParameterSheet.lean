import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.PlanarPoints
import Canon.TangleGeneral.Values.Proofs.Exchange.MemberData
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Slide
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Slides

/-!
# Sheets of families of planar members

Intervals and a function depending on parameters, with a constant to slide to at each vertex of
the first direction, give at each parameter a sheet: its parts are the models whose slices slide
to these constants, and the paths are the slides.  Two parameters give points of one component,
and parts agreeing at two parameters give equal points.

## Main definitions

* `TangleGeneral.Values.MemberLayout E A G B`: intervals and a function with the constants.
* `TangleGeneral.Values.MemberLayout.toSheet`: the sheet at a parameter.

## Main results

* `TangleGeneral.Values.MemberLayout.agrees`, `joins`, `joins_of_mix`: equal and joined points.
-/

open CategoryTheory Simplicial Opposite Set Function MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.Bridge
open CobordismGeneral.Exchange
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K K' : Fin 3 → SimplexCategory}

/-- The ends of a simplex of parameters. -/
theorem intervalVertex_codiscSimplex {S : Type} (x : Fin 2 → S) (i : Fin 2) :
    intervalVertex i ≫ SSet.codiscSimplex x = SSet.codiscSimplex fun _ : Fin 1 ↦ x i := by
  refine SSet.codisc.hom_ext fun a ↦ ?_
  rfl

/-- The ends of a map of a simplex of parameters. -/
theorem intervalVertex_codiscSimplex_comp {S : Type} (x : Fin 2 → S) (i : Fin 2) {X : SSet.{0}}
    (γ : SSet.codisc S ⟶ X) :
    intervalVertex i ≫ SSet.codiscSimplex x ≫ γ = SSet.codiscSimplex (fun _ : Fin 1 ↦ x i) ≫ γ :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ) (intervalVertex_codiscSimplex x i))

/-- A degenerate simplex of parameters. -/
theorem isTerminal_from_codiscSimplex {S : Type} (x : S) :
    SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}) ≫
        SSet.codiscSimplex (fun _ : Fin 1 ↦ x) = SSet.codiscSimplex fun _ : Fin 2 ↦ x := by
  refine SSet.codisc.hom_ext fun a ↦ ?_
  rfl

/-- Maps to the simplices of parameters fill every boundary. -/
theorem rlp_toUnit_codisc (S : Type) [Nonempty S] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (toUnit (SSet.codisc S)) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {t _} _ ↦ ⟨⟨{
    l := SSet.codisc.extend i t
    fac_left := SSet.codisc.comp_extend i
      ((mono_iff_injective _).1 (inferInstance : Mono (i.app _))) t
    fac_right := toUnit_unique _ _ }⟩⟩⟩

/-! ### Objects -/

variable {Z : Local.Diagram 3} (τ : ModelTheory Z)

/-- The value of a constant model. -/
def SlideTarget.constValue (T : SlideTarget) (K : Fin 3 → SimplexCategory) :
    Δ[0] ⟶ Z.obj (op K) :=
  SSet.codiscSimplex (fun _ : Fin 1 ↦ (0 : ℝ)) ≫
    τ.value (T.isSolidModel ℝ K) (τ.allowed_of_avoids (T.isSolidModel ℝ K) T.avoids)

/-- **The object of a target.** -/
def SlideTarget.object (T : SlideTarget) : Objects (tripleCells Z) :=
  SSet.yonedaEquiv (T.constValue τ (tripleVec ⦋0⦌ ⦋0⦌ ⦋0⦌))

/-- Values of constant models commute with selecting intervals. -/
theorem SlideTarget.constValue_map (T : SlideTarget) (θ : K' ⟶ K) :
    T.constValue τ K ≫ Z.map θ.op = T.constValue τ K' :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (τ.value_map _ _ θ))

/-- **The degenerate points on the object of a target** are values of its constant models. -/
theorem SlideTarget.objectValue_object (T : SlideTarget) (b e : ℕ) :
    objectValue (T.object τ) (op ⦋b⦌) (op ⦋e⦌) =
      T.constValue τ (tripleVec ⦋0⦌ ⦋b⦌ ⦋e⦌) := by
  refine (objectValue_yonedaEquiv (W := tripleCells Z) _ ⦋b⦌ ⦋e⦌).trans ?_
  change T.constValue τ _ ≫ Z.map (tripleMap (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _)).op ≫
    Z.map (tripleMap (𝟙 ⦋0⦌) (𝟙 _) (SimplexCategory.const ⦋e⦌ ⦋0⦌ 0)).op = _
  rw [← Category.assoc, T.constValue_map, T.constValue_map]

variable {G : SolidGrid E K} {T : SlideTarget} {q : (Fin 2 → ℝ) × E → ℝ}

/-- A slide starts at the slice. -/
theorem IsSlidable.slideValue_zero (h : IsSlidable G T q) (ha : τ.Allowed G q) {n : ℕ}
    (v : Fin (n + 1) → E) :
    SSet.codiscSimplex (fun i ↦ (v i, (0 : ℝ))) ≫ h.slideValue τ =
      SSet.codiscSimplex v ≫ τ.value h.isModel ha :=
  τ.value_congr h.slide (h.allowed τ) h.isModel ha
    ((ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0))
    (fun r y x ↦ by simp [slideSolid, times_ends.1])
    (fun r y x ↦ by simp [slideSolid, times_ends.1])
    (fun z x ↦ by simp [slideHeight, times_ends.2.1]) v

/-- A slide ends at the constant. -/
theorem IsSlidable.slideValue_one (h : IsSlidable G T q) (p : E) :
    SSet.codiscSimplex (fun _ : Fin 1 ↦ (p, (1 : ℝ))) ≫ h.slideValue τ = T.constValue τ K :=
  τ.value_congr h.slide (h.allowed τ) (T.isSolidModel ℝ K) _
    (ContinuousAffineMap.const ℝ ℝ (p, (1 : ℝ)))
    (fun r y x ↦ by simp [slideSolid, SlideTarget.grid, times_ends.2.2.1])
    (fun r y x ↦ by simp [slideSolid, SlideTarget.grid, times_ends.2.2.1])
    (fun z x ↦ by simp [slideHeight, times_ends.2.2.2]) fun _ ↦ (0 : ℝ)

/-- The values at the faces in the first direction. -/
theorem tripleCells_map_fst {a a' : ℕ} (f : ⦋a'⦌ ⟶ ⦋a⦌) (b e : SimplexCategory) :
    (((tripleCells Z).map f.op).app (op b)).app (op e) = Z.map (tripleMap f (𝟙 b) (𝟙 e)).op := by
  rw [tripleMap, show ((𝟙 b, 𝟙 e) : (b, e) ⟶ (b, e)) = 𝟙 (b, e) from rfl,
    CategoryTheory.Functor.map_id]
  rfl

/-! ### Sheets -/

/-- Points given by the same value and the same paths are equal. -/
theorem pointCongr {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
    {χ : ChainShape (Objects W)} {p q : SimplexCategoryᵒᵖ}
    {z z' : Δ[0] ⟶ ((W.obj (op ⦋χ.len⦌)).obj p).obj q} (P : VertexPaths χ z)
    (P' : VertexPaths χ z') (hz : z = z') (h : ∀ v, P.path v = P'.path v) :
    P.point = P'.point := by
  subst hz
  exact congrArg VertexPaths.point (VertexPaths.ext (funext h))

/-- **Intervals and a function depending on parameters**, with a target at each vertex of the
first direction. -/
structure MemberLayout (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A G B : ℕ) where
  /-- The intervals. -/
  grid : SolidGrid E (tripleVec ⦋A⦌ ⦋G⦌ ⦋B⦌)
  /-- The function. -/
  height : (Fin 2 → ℝ) × E → ℝ
  /-- The constants at the vertices. -/
  target : Fin (A + 1) → SlideTarget

namespace MemberLayout

variable {A A' B B' : ℕ} {N N' : ℕ} (L : MemberLayout E A N B) {a a' b b' e e' : ℕ}

/-- The intervals of a part. -/
abbrev part (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋N⦌) (k : ⦋e⦌ ⟶ ⦋B⦌) :
    SolidGrid E (tripleVec ⦋a⦌ ⦋b⦌ ⦋e⦌) :=
  L.grid.reindex (tripleMap f g k)

/-- A part of a part is a part. -/
theorem part_reindex (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋N⦌) (k : ⦋e⦌ ⟶ ⦋B⦌) (f' : ⦋a'⦌ ⟶ ⦋a⦌)
    (g' : ⦋b'⦌ ⟶ ⦋b⦌) (k' : ⦋e'⦌ ⟶ ⦋e⦌) :
    (L.part f g k).reindex (tripleMap f' g' k') = L.part (f' ≫ f) (g' ≫ g) (k' ≫ k) := by
  have h : tripleMap (f' ≫ f) (g' ≫ g) (k' ≫ k) = tripleMap f' g' k' ≫ tripleMap f g k := by
    funext i
    fin_cases i <;> rfl
  simp only [part, h]
  rfl

/-- The slice of a part at a vertex of the first direction. -/
theorem part_slice (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋N⦌) (k : ⦋e⦌ ⟶ ⦋B⦌) (f' : ⦋a'⦌ ⟶ ⦋a⦌) :
    (L.part f g k).reindex (tripleMap f' (𝟙 ⦋b⦌) (𝟙 ⦋e⦌)) = L.part (f' ≫ f) g k := by
  rw [L.part_reindex, Category.id_comp, Category.id_comp]

/-- The part at all vertices is the whole. -/
theorem part_id : L.part (𝟙 _) (𝟙 _) (𝟙 _) = L.grid := by
  have h : tripleMap (𝟙 ⦋A⦌) (𝟙 ⦋N⦌) (𝟙 ⦋B⦌) = 𝟙 _ := by
    funext i
    fin_cases i <;> rfl
  rw [part, h]
  rfl

/-- An admissible part: an allowed model whose slices slide to the targets. -/
structure IsPiece (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋N⦌) (k : ⦋e⦌ ⟶ ⦋B⦌) : Prop where
  /-- The part is a model. -/
  isModel : IsSolidModel (L.part f g k) L.height
  /-- It is allowed. -/
  allowed : τ.Allowed (L.part f g k) L.height
  /-- Its slices slide. -/
  slidable : ∀ i : Fin (a + 1),
    IsSlidable (L.part (SimplexCategory.const ⦋0⦌ ⦋A⦌ (f.toOrderHom i)) g k)
      (L.target (f.toOrderHom i)) L.height

variable {L τ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋N⦌} {k : ⦋e⦌ ⟶ ⦋B⦌}

/-- Parts of admissible parts are admissible. -/
theorem IsPiece.comp (h : L.IsPiece τ f g k) (f' : ⦋a'⦌ ⟶ ⦋a⦌) (g' : ⦋b'⦌ ⟶ ⦋b⦌)
    (k' : ⦋e'⦌ ⟶ ⦋e⦌) : L.IsPiece τ (f' ≫ f) (g' ≫ g) (k' ≫ k) where
  isModel := L.part_reindex f g k f' g' k' ▸ h.isModel.reindex _
  allowed := L.part_reindex f g k f' g' k' ▸ τ.allowed_reindex h.allowed _
  slidable i := by
    have hs := (h.slidable (f'.toOrderHom i)).reindex (tripleMap (𝟙 _) g' k')
    rwa [L.part_reindex, Category.id_comp] at hs

/-- The slice of an admissible part over one vertex slides. -/
theorem IsPiece.slidable_vertex {v : ⦋0⦌ ⟶ ⦋A⦌} (h : L.IsPiece τ v g k) :
    IsSlidable (L.part v g k) (L.target (v.toOrderHom 0)) L.height := by
  have := h.slidable 0
  rwa [← SimplexCategory.eq_const_of_zero v] at this

variable (τ L)

/-- **The sheet at a parameter.** -/
def toSheet (p : E) : Sheet (tripleCells Z) A N B where
  IsPiece f g k := L.IsPiece τ f g k
  isPiece_comp h f' g' k' := h.comp f' g' k'
  mark v := (L.target v).object τ
  value h := SSet.codiscSimplex (fun _ : Fin 1 ↦ p) ≫ τ.value h.isModel h.allowed
  value_fst {a a' b e f g k} h f' h' := by
    refine (congrArg (_ ≫ ·) (tripleCells_map_fst f' ⦋b⦌ ⦋e⦌)).trans ?_
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (τ.value_map h.isModel h.allowed _))).trans ?_
    exact τ.value_congr _ _ h'.isModel h'.allowed (ContinuousAffineMap.id ℝ E)
      (fun r y x ↦ by
        change ((L.part f g k).reindex _).lo r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun r y x ↦ by
        change ((L.part f g k).reindex _).hi r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun _ _ ↦ rfl) fun _ : Fin 1 ↦ p
  value_snd {a b b' e f g k} h g' h' := by
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (τ.value_map h.isModel h.allowed (tripleMap (𝟙 _) g' (𝟙 _))))).trans ?_
    exact τ.value_congr _ _ h'.isModel h'.allowed (ContinuousAffineMap.id ℝ E)
      (fun r y x ↦ by
        change ((L.part f g k).reindex _).lo r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun r y x ↦ by
        change ((L.part f g k).reindex _).hi r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun _ _ ↦ rfl) fun _ : Fin 1 ↦ p
  value_last {a b e e' f g k} h k' h' := by
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (τ.value_map h.isModel h.allowed (tripleMap (𝟙 _) (𝟙 _) k')))).trans ?_
    exact τ.value_congr _ _ h'.isModel h'.allowed (ContinuousAffineMap.id ℝ E)
      (fun r y x ↦ by
        change ((L.part f g k).reindex _).lo r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun r y x ↦ by
        change ((L.part f g k).reindex _).hi r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun _ _ ↦ rfl) fun _ : Fin 1 ↦ p
  path h := SSet.codiscSimplex ![(p, (0 : ℝ)), (p, 1)] ≫ (h.slidable_vertex).slideValue τ
  path_start h := by
    refine (intervalVertex_codiscSimplex_comp _ _ _).trans ?_
    exact (h.slidable_vertex).slideValue_zero τ h.allowed fun _ : Fin 1 ↦ p
  path_finish {b e v g k} h := by
    refine (intervalVertex_codiscSimplex_comp _ _ _).trans ?_
    exact ((h.slidable_vertex).slideValue_one τ p).trans
      ((L.target _).objectValue_object τ b e).symm
  path_snd {b b' e v g k} h g' h' := by
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((h.slidable_vertex).slideValue_map τ (tripleMap (𝟙 _) g' (𝟙 _))))).trans ?_
    exact ((h.slidable_vertex).reindex _).slideValue_congr τ (h'.slidable_vertex)
      (ContinuousAffineMap.id ℝ E)
      (fun r y x ↦ by
        change ((L.part v g k).reindex _).lo r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun r y x ↦ by
        change ((L.part v g k).reindex _).hi r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun _ _ ↦ rfl) ![(p, (0 : ℝ)), (p, 1)]
  path_last {b e e' v g k} h k' h' := by
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((h.slidable_vertex).slideValue_map τ (tripleMap (𝟙 _) (𝟙 _) k')))).trans ?_
    exact ((h.slidable_vertex).reindex _).slideValue_congr τ (h'.slidable_vertex)
      (ContinuousAffineMap.id ℝ E)
      (fun r y x ↦ by
        change ((L.part v g k).reindex _).lo r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun r y x ↦ by
        change ((L.part v g k).reindex _).hi r y x = _
        rw [L.part_reindex, Category.id_comp, Category.id_comp])
      (fun _ _ ↦ rfl) ![(p, (0 : ℝ)), (p, 1)]

variable {L τ} (L' : MemberLayout F A' N' B') {f' : ⦋a⦌ ⟶ ⦋A'⦌} {g' : ⦋b⦌ ⟶ ⦋N'⦌}
  {k' : ⦋e⦌ ⟶ ⦋B'⦌}

/-- **Parts agreeing at two parameters** have equal points. -/
theorem agrees (p : E) (p' : F)
    (hlo : ∀ r y, (L.part f g k).lo r y p = (L'.part f' g' k').lo r y p')
    (hhi : ∀ r y, (L.part f g k).hi r y p = (L'.part f' g' k').hi r y p')
    (hh : ∀ z, L.height (z, p) = L'.height (z, p'))
    (ht : ∀ i, L.target (f.toOrderHom i) = L'.target (f'.toOrderHom i)) :
    (L.toSheet τ p).Agrees (L'.toSheet τ p') f g k f' g' k' := by
  intro mk h hmk h' hmk'
  refine congrArg SSet.yonedaEquiv (pointCongr _ _
    (τ.value_congr_along h.isModel h.allowed h'.isModel h'.allowed
      (ContinuousAffineMap.const ℝ ℝ p) (ContinuousAffineMap.const ℝ ℝ p')
      (fun r y _ ↦ hlo r y) (fun r y _ ↦ hhi r y) (fun z _ ↦ hh z) fun _ : Fin 1 ↦ (0 : ℝ))
    fun i ↦ ?_)
  have hs := IsPiece.slidable_vertex (L := L) (τ := τ) ((L.toSheet τ p).isPiece_vertex h i)
  have hs' := IsPiece.slidable_vertex (L := L') (τ := τ) ((L'.toSheet τ p').isPiece_vertex h' i)
  change SSet.codiscSimplex _ ≫ hs.slideValue τ = SSet.codiscSimplex _ ≫ hs'.slideValue τ
  have hT : L.target ((SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f).toOrderHom 0) =
      L'.target ((SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f').toOrderHom 0) := ht i
  have el : ∀ r y, (L.part (SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f) g k).lo r y p =
      (L'.part (SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f') g' k').lo r y p' := fun r y ↦
    (congrArg (fun G ↦ SolidGrid.lo G r y p)
      (L.part_slice f g k (SimplexCategory.const ⦋0⦌ ⦋a⦌ i))).symm.trans
        ((hlo r _).trans (congrArg (fun G ↦ SolidGrid.lo G r y p')
          (L'.part_slice f' g' k' (SimplexCategory.const ⦋0⦌ ⦋a⦌ i))))
  have eh : ∀ r y, (L.part (SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f) g k).hi r y p =
      (L'.part (SimplexCategory.const ⦋0⦌ ⦋a⦌ i ≫ f') g' k').hi r y p' := fun r y ↦
    (congrArg (fun G ↦ SolidGrid.hi G r y p)
      (L.part_slice f g k (SimplexCategory.const ⦋0⦌ ⦋a⦌ i))).symm.trans
        ((hhi r _).trans (congrArg (fun G ↦ SolidGrid.hi G r y p')
          (L'.part_slice f' g' k' (SimplexCategory.const ⦋0⦌ ⦋a⦌ i))))
  refine Eq.trans ?_ ((τ.value_congr_along hs.slide (hs.allowed τ) hs'.slide (hs'.allowed τ)
    ((ContinuousAffineMap.const ℝ ℝ p).prod (ContinuousAffineMap.id ℝ ℝ))
    ((ContinuousAffineMap.const ℝ ℝ p').prod (ContinuousAffineMap.id ℝ ℝ))
    (fun r y t ↦ congrArg₂ (fun x c ↦ (1 - gridTime t) * x + gridTime t * c) (el r y)
      (congrArg (·.lo r) hT))
    (fun r y t ↦ congrArg₂ (fun x c ↦ (1 - gridTime t) * x + gridTime t * c) (eh r y)
      (congrArg (·.hi r) hT))
    (fun z t ↦ congrArg₂ (fun x c ↦ (1 - valueTime t) * x + valueTime t * c) (hh z)
      (congrArg (·.height) hT)) ![(0 : ℝ), 1]).trans ?_) <;>
  · refine congrArg (SSet.codiscSimplex · ≫ _) (funext fun l ↦ ?_)
    fin_cases l <;> rfl

/-- **Two parameters** give points of one component. -/
theorem joins (p₀ p₁ : E) : (L.toSheet τ p₀).Joins (L.toSheet τ p₁) f g k f g k := by
  intro mk h hmk h' hmk'
  let s := fun i ↦
    IsPiece.slidable_vertex (L := L) (τ := τ) ((L.toSheet τ p₀).isPiece_vertex h i)
  refine ((L.toSheet τ p₀).paths h hmk).π₀_point_eq ((L.toSheet τ p₁).paths h' hmk')
    (SSet.codiscSimplex ![p₀, p₁] ≫ τ.value h.isModel h.allowed) ?_ ?_
    (fun _ ↦ SSet.codisc (E × ℝ)) (fun _ ↦ rlp_toUnit_codisc _) (fun i ↦ (s i).slideValue τ)
    (fun _ ↦ SSet.codiscSimplex ![(p₀, (0 : ℝ)), (p₁, 0)])
    (fun _ ↦ SSet.codiscSimplex ![(p₀, (0 : ℝ)), (p₀, 1)])
    (fun _ ↦ SSet.codiscSimplex ![(p₁, (0 : ℝ)), (p₁, 1)])
    (fun _ ↦ SSet.codiscSimplex ![(p₀, (1 : ℝ)), (p₁, 1)])
    (fun i ↦ ?_) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun i ↦ ?_) (fun _ ↦ ?_)
    (fun _ ↦ ?_)
  · exact intervalVertex_codiscSimplex_comp _ _ _
  · exact intervalVertex_codiscSimplex_comp _ _ _
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (SSet.codiscSimplex ![p₀, p₁] ≫ ·)
      ((congrArg (τ.value h.isModel h.allowed ≫ ·)
        (tripleCells_map_fst (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) ⦋b⦌ ⦋e⦌)).trans
          (τ.value_map h.isModel h.allowed _)).symm)
    refine Eq.trans ?_ (τ.value_congr (h.isModel.reindex _) _ (s i).isModel
      ((L.toSheet τ p₀).isPiece_vertex h i).allowed (ContinuousAffineMap.id ℝ E)
      (fun r y x ↦ ?_) (fun r y x ↦ ?_) (fun _ _ ↦ rfl) ![p₀, p₁]).symm
    · refine Eq.trans ?_ ((s i).slideValue_zero τ _ ![p₀, p₁])
      refine congrArg (SSet.codiscSimplex · ≫ _) (funext fun l ↦ ?_)
      fin_cases l <;> rfl
    · change ((L.part f g k).reindex _).lo r y x = _
      rw [L.part_reindex, Category.id_comp, Category.id_comp]
    · change ((L.part f g k).reindex _).hi r y x = _
      rw [L.part_reindex, Category.id_comp, Category.id_comp]
  · exact (intervalVertex_codiscSimplex _ _).trans (intervalVertex_codiscSimplex _ _).symm
  · exact (intervalVertex_codiscSimplex _ _).trans (intervalVertex_codiscSimplex _ _).symm
  · refine Eq.trans ?_ (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·)
      ((congrArg (objectValue · _ _) (hmk i)).symm.trans
        ((L.target _).objectValue_object τ b e)).symm)
    have hc : ∀ x : ℝ, (ContinuousAffineMap.lineMap (R := ℝ) (p₀, (1 : ℝ)) (p₁, 1) x).2 = 1 :=
      fun x ↦ by simp [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply]
    refine Eq.trans ?_ ((τ.value_congr (s i).slide ((s i).allowed τ)
      ((L.target (f.toOrderHom i)).isSolidModel ℝ _)
      (τ.allowed_of_avoids ((L.target (f.toOrderHom i)).isSolidModel ℝ _)
        (L.target (f.toOrderHom i)).avoids)
      (ContinuousAffineMap.lineMap (p₀, (1 : ℝ)) (p₁, 1))
      (fun r y x ↦ by simp [slideSolid, SlideTarget.grid, hc, times_ends.2.2.1])
      (fun r y x ↦ by simp [slideSolid, SlideTarget.grid, hc, times_ends.2.2.1])
      (fun z x ↦ by simp [slideHeight, hc, times_ends.2.2.2]) ![(0 : ℝ), 1]).trans ?_)
    · refine congrArg (SSet.codiscSimplex · ≫ _) (funext fun l ↦ ?_)
      fin_cases l <;> simp [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply]
    · refine ((τ.value_congr ((L.target (f.toOrderHom i)).isSolidModel ℝ _)
        (τ.allowed_of_avoids ((L.target (f.toOrderHom i)).isSolidModel ℝ _)
          (L.target (f.toOrderHom i)).avoids)
        ((L.target (f.toOrderHom i)).isSolidModel ℝ _) _
        (ContinuousAffineMap.const ℝ ℝ (0 : ℝ)) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
        ![(0 : ℝ), 1]).symm).trans ?_
      exact (congrArg (· ≫ _) (isTerminal_from_codiscSimplex (0 : ℝ)).symm).trans
        (Category.assoc _ _ _)
  · exact (intervalVertex_codiscSimplex _ _).trans (intervalVertex_codiscSimplex _ _).symm
  · exact (intervalVertex_codiscSimplex _ _).trans (intervalVertex_codiscSimplex _ _).symm

variable (L) in
/-- Two parts of layouts sliding straight to one another. -/
def mix (L' : MemberLayout F A' N' B') (f : ⦋a⦌ ⟶ ⦋A⦌) (g : ⦋b⦌ ⟶ ⦋N⦌) (k : ⦋e⦌ ⟶ ⦋B⦌)
    (f' : ⦋a⦌ ⟶ ⦋A'⦌) (g' : ⦋b⦌ ⟶ ⦋N'⦌) (k' : ⦋e⦌ ⟶ ⦋B'⦌) (p : E) (p' : F) :
    MemberLayout ℝ a b e where
  grid := ((L.part f g k).comap (ContinuousAffineMap.const ℝ ℝ p)).mix
    ((L'.part f' g' k').comap (ContinuousAffineMap.const ℝ ℝ p')) Real.smoothTransition
    Real.smoothTransition.contDiff
    fun t ↦ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  height z := (1 - Real.smoothTransition z.2) * L.height (z.1, p) +
    Real.smoothTransition z.2 * L'.height (z.1, p')
  target := L.target ∘ f.toOrderHom

/-- **Parts sliding straight to one another** give points of one component. -/
theorem joins_of_mix (p : E) (p' : F)
    (hh : ∀ i, L.target (f.toOrderHom i) = L'.target (f'.toOrderHom i))
    (hm : (L.mix L' f g k f' g' k' p p').IsPiece τ (𝟙 _) (𝟙 _) (𝟙 _)) :
    (L.toSheet τ p).Joins (L'.toSheet τ p') f g k f' g' k' := by
  intro mk h hmk h' hmk'
  have ends : Real.smoothTransition (0 : ℝ) = 0 ∧ Real.smoothTransition (1 : ℝ) = 1 :=
    ⟨Real.smoothTransition.zero_of_nonpos le_rfl, Real.smoothTransition.one_of_one_le le_rfl⟩
  have hid : ∀ r y, (tripleMap (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) (𝟙 ⦋e⦌) r).toOrderHom y = y := fun r y ↦ by
    fin_cases r <;> rfl
  have e₀ : (L.toSheet τ p).Agrees ((L.mix L' f g k f' g' k' p p').toSheet τ 0) f g k
      (𝟙 _) (𝟙 _) (𝟙 _) := by
    refine agrees (L := L) _ p (0 : ℝ) (fun r y ↦ ?_) (fun r y ↦ ?_) (fun z ↦ ?_) fun i ↦ rfl
    · simp [mix, SolidGrid.mix, SolidGrid.comap, SolidGrid.reindex, hid, ends.1]
    · simp [mix, SolidGrid.mix, SolidGrid.comap, SolidGrid.reindex, hid, ends.1]
    · simp [mix, ends.1]
  have e₁ : ((L.mix L' f g k f' g' k' p p').toSheet τ 1).Agrees (L'.toSheet τ p')
      (𝟙 _) (𝟙 _) (𝟙 _) f' g' k' := by
    refine agrees (L := L.mix L' f g k f' g' k' p p') L' (1 : ℝ) p' (fun r y ↦ ?_) (fun r y ↦ ?_)
      (fun z ↦ ?_) hh
    · simp [mix, SolidGrid.mix, SolidGrid.comap, SolidGrid.reindex, hid, ends.2]
    · simp [mix, SolidGrid.mix, SolidGrid.comap, SolidGrid.reindex, hid, ends.2]
    · simp [mix, ends.2]
  have hmk₀ : ∀ i, ((L.mix L' f g k f' g' k' p p').toSheet τ 0).mark ((𝟙 ⦋a⦌ :
      ⦋a⦌ ⟶ ⦋a⦌).toOrderHom i) = mk i := hmk
  rw [e₀ h hmk hm hmk₀, ← e₁ hm hmk₀ h' hmk']
  exact joins (0 : ℝ) 1 hm hmk₀ hm hmk₀

end MemberLayout

end TangleGeneral.Values
