import Canon.Published2.EmptyFamily
import Canon.Bordism.Higher.EmptyBordism
import Canon.Bordism.Higher.StrSimplex.Sanity

/-!
# Tests for the empty families of bordisms

The empty families keep the intervals and have no points, and these two properties determine both
maps. Over constant unit intervals the value is the distinguished object of the space of bordisms.
An open box is not in the image. The structured empty families lie over the unstructured ones; if
the bundle has rank two, they are the only structured bordisms of dimension one. The union of any
bordism with the empty one is this bordism.
-/

namespace Published2.EmptyFamily.Sanity

open CategoryTheory Opposite Bundle HigherBord

variable {r n d : ℕ}

/-! ### Bordisms without structure -/

/-- The value at a family of intervals: the intervals are kept and there are no points. -/
theorem bordism_app (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (I : ((IntN d).obj K).obj L) :
    (((bordism r n d).app K).app L I).I = I ∧ (((bordism r n d).app K).app L I).M = ∅ :=
  ⟨rfl, rfl⟩

/-- The only map that keeps the intervals and has empty values. -/
theorem eq_bordism (φ : IntN d ⟶ PBordV r n d)
    (h : ∀ K L (I : ((IntN d).obj K).obj L),
      ((φ.app K).app L I).I = I ∧ ((φ.app K).app L I).M = ∅) : φ = bordism r n d := by
  ext K L I : 6
  exact PBordSimplex.ext (h K L I).1 (h K L I).2

/-- A family of bordisms is a value of this map if and only if it has no points. -/
theorem mem_range_bordism_app_iff (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((PBordV r n d).obj K).obj L) :
    σ ∈ Set.range (((bordism r n d).app K).app L) ↔ σ.M = ∅ := by
  constructor
  · rintro ⟨I, rfl⟩
    rfl
  · exact fun h => ⟨σ.I, PBordSimplex.ext rfl h.symm⟩

/-- The open unit interval, a bordism of dimension one, is no value of this map. -/
theorem box_notMem_range :
    (PBordSimplex.box fun _ : Fin 1 => IntSimplex.unitFamily 0 0 :
        ((PBordV 0 1 1).obj (op fun _ => SimplexCategory.mk 0)).obj (op (SimplexCategory.mk 0))) ∉
      Set.range (((bordism 0 1 1).app _).app _) := fun h => by
  have hx : ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : Total 0 1 0) ∈
      (PBordSimplex.box fun _ : Fin 1 => IntSimplex.unitFamily 0 0).M := fun i =>
    ⟨by norm_num [IntSimplex.unitFamily], by norm_num [IntSimplex.unitFamily]⟩
  exact ((mem_range_bordism_app_iff _ _ _).1 h).subset hx

/-- At the constant unit intervals the value has the intervals and the points of the distinguished
object of the space of bordisms. -/
theorem bordism_unitFamily :
    (((bordism r n d).app (op fun _ => SimplexCategory.mk 0)).app (op (SimplexCategory.mk 0))
        fun _ => IntSimplex.unitFamily 0 0).I = (PBordGamma.empty n d 1).1.1 ∧
      Total.toInf '' (((bordism r n d).app (op fun _ => SimplexCategory.mk 0)).app
        (op (SimplexCategory.mk 0)) fun _ => IntSimplex.unitFamily 0 0).M =
          (PBordGamma.empty n d 1).1.2 0 :=
  ⟨rfl, Set.image_empty _⟩

/-- The empty family is the unit for the disjoint union: a bordism with the points of a bordism `σ`
and of the empty family with the same intervals is `σ`. -/
theorem eq_of_M_eq_union {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ τ : ((PBordV r n d).obj K).obj L) (hI : τ.I = σ.I)
    (hM : τ.M = σ.M ∪ (((bordism r n d).app K).app L σ.I).M) : τ = σ :=
  PBordSimplex.ext hI (hM.trans (Set.union_empty _))

/-! ### Bordisms with a structure -/

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- Without the structure the value is the empty family of bordisms with the given intervals. -/
theorem forget_structured (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (I : ((IntN d).obj K).obj L) :
    PBord.intervals (((structured F E n d ≫ PBordStr.forget F E n d).app K).app L I) = I ∧
      PBord.total (((structured F E n d ≫ PBordStr.forget F E n d).app K).app L I) =
        Total.toInf '' (((bordism r n d).app K).app L I).M :=
  ⟨rfl, (Set.image_empty _).trans (Set.image_empty _).symm⟩

/-- The only map that keeps the intervals and has values without points. -/
theorem eq_structured (φ : IntN d ⟶ PBordStr F E n d)
    (h : ∀ K L (I : ((IntN d).obj K).obj L),
      PBord.intervals (((φ ≫ PBordStr.forget F E n d).app K).app L I) = I ∧
        PBord.total (((φ ≫ PBordStr.forget F E n d).app K).app L I) = ∅) :
    φ = structured F E n d := by
  ext K L I : 6
  exact Subtype.ext (Prod.ext (h K L I).1 (Set.image_eq_empty.1 (h K L I).2))

/-- The value is the graph of every structure on the empty family of bordisms. -/
theorem graphInf_eq (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : StrSimplex F E r n d (fun i => (K.unop i).len) L.unop.len)
    (h : σ.toPBordSimplex = ((bordism r n d).app K).app L σ.I) :
    (((structured F E n d).app K).app L σ.I).1.2 = σ.graphInf := by
  refine (Set.range_eq_empty_iff.2 ⟨fun q => ?_⟩).symm
  have : q.1.1 ∈ (∅ : Set _) := (congrArg PBordSimplex.M h).subset q.2.1
  exact this

/-- For a bundle of rank two over a point the empty families are the only structured bordisms of
dimension one. -/
theorem structured_app_surjective (K : (Fin d → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Function.Surjective (((structured (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 1 d).app K).app L) := by
  intro p
  obtain ⟨r, σ, hI, hG⟩ := p.2
  refine ⟨p.1.1, Subtype.ext (Prod.ext rfl ?_)⟩
  rw [← hG]
  exact (Set.range_eq_empty_iff.2
    ⟨fun q => (StrSimplexSanity.isEmpty_of_rank_two σ).elim ⟨q.1.1, q.2.1⟩⟩).symm

/-- For a bundle of rank one there are others: the framed unit interval. -/
theorem framedInterval_graphInf_ne :
    StrSimplexSanity.framedInterval.graphInf ≠
      (((structured (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        1 1).app (op fun _ => SimplexCategory.mk 0)).app (op (SimplexCategory.mk 0))
          StrSimplexSanity.framedInterval.I).1.2 := by
  have hx : ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : Total 0 1 0) ∈
      StrSimplexSanity.framedInterval.M := by
    rw [StrSimplexSanity.mem_framedInterval_iff]
    norm_num
  exact Set.Nonempty.ne_empty ⟨_, ⟨⟨(_, 0), hx, Submodule.zero_mem _⟩, rfl⟩⟩

end Published2.EmptyFamily.Sanity
