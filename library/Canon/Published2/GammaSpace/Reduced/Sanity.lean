import Canon.Published2.GammaSpace.Reduced

/-!
# Tests of the quotient map to the reduced Γ-space
-/

namespace Published2.GammaSpace.ReducedTests

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram

variable (A : SegalGamma ⥤ SSet.{u})

/-- The quotient map identifies two different simplices just when both come from `A⟨0⟩`. -/
theorem toReduced_app_eq_iff {m : SegalGamma} {k : SimplexCategoryᵒᵖ} (x y : (A.obj m).obj k) :
    ((toReduced A).app m).app k x = ((toReduced A).app m).app k y ↔
      x = y ∨ (∃ a, (A.map (fromZero m)).app k a = x) ∧ ∃ b, (A.map (fromZero m)).app k b = y := by
  classical
  constructor
  · intro h
    let φ : Quot (CollapseRel A (m, k)) → Option ((A.obj m).obj k) :=
      Quot.lift (fun a ↦ a.filter fun z ↦ ¬ ∃ b, (A.map (fromZero m)).app k b = z) (by
        rintro _ _ ⟨rfl, b, rfl⟩
        simp)
    have hφ : φ (Quot.mk _ (some x)) = φ (Quot.mk _ (some y)) := congrArg φ h
    change Option.filter _ _ = Option.filter _ _ at hφ
    by_cases hx : ∃ b, (A.map (fromZero m)).app k b = x <;>
      by_cases hy : ∃ b, (A.map (fromZero m)).app k b = y
    · exact Or.inr ⟨hx, hy⟩
    · simp [Option.filter, hx, hy] at hφ
    · simp [Option.filter, hx, hy] at hφ
    · simp [Option.filter, hx, hy] at hφ
      exact Or.inl hφ
  · rintro (rfl | ⟨⟨a, rfl⟩, b, rfl⟩)
    · rfl
    · exact (Quot.sound ⟨rfl, a, rfl⟩).trans (Quot.sound ⟨rfl, b, rfl⟩).symm

/-- The quotient map is universal among the maps to Γ-spaces whose value at `⟨0⟩` is a point. -/
theorem existsUnique_toReduced_comp (B : SegalGamma ⥤ SSet.{u})
    [∀ k, Unique ((B.obj (0 : ℕ)).obj k)] (f : A ⟶ B) :
    ∃! g : reducedGamma A ⟶ B, toReduced A ≫ g = f := by
  let c (m : SegalGamma) (k : SimplexCategoryᵒᵖ) : (B.obj m).obj k :=
    (B.map (fromZero m)).app k default
  have hc {m p : SegalGamma} (φ : m ⟶ p) (k : SimplexCategoryᵒᵖ) :
      (B.map φ).app k (c m k) = c p k := by
    change (B.map (fromZero m) ≫ B.map φ).app k default = _
    rw [← B.map_comp, eq_fromZero (fromZero m ≫ φ)]
  have hθ (m : SegalGamma) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
      (B.obj m).map θ (c m k) = c m l :=
    (NatTrans.naturality_apply (B.map (fromZero m)) θ _).symm.trans
      (congrArg ((B.map (fromZero m)).app l) (Subsingleton.elim _ _))
  let F (m : SegalGamma) (k : SimplexCategoryᵒᵖ) :
      ((reducedGamma A).obj m).obj k → (B.obj m).obj k :=
    Quot.lift (fun a ↦ a.elim (c m k) ((f.app m).app k)) (by
      rintro _ _ ⟨rfl, a, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (fromZero m)) k) a).trans
        (congrArg ((B.map (fromZero m)).app k) (Subsingleton.elim _ _)))
  refine ⟨{ app m := { app k := ↾F m k, naturality := ?_ }, naturality := ?_ }, ?_, fun g hg ↦ ?_⟩
  · intro k l θ
    ext ⟨_ | a⟩
    · exact (hθ m θ).symm
    · exact (congrArg (F m l) (NatTrans.naturality_apply ((toReduced A).app m) θ a).symm).trans
        (NatTrans.naturality_apply (f.app m) θ a)
  · intro m p φ
    ext k ⟨_ | a⟩
    · exact (hc φ k).symm
    · exact (congrArg (F p k) (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((toReduced A).naturality φ) k) a).symm).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality φ) k) a)
  · rfl
  · ext m k ⟨_ | a⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality (fromZero m)) k)
        (Quot.mk _ none)).trans (congrArg ((B.map (fromZero m)).app k) (Subsingleton.elim _ _))
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hg m) k) a

/-- When `A⟨0⟩` is a point, the quotient map is an isomorphism. -/
theorem isIso_toReduced [∀ k, Unique ((A.obj (0 : ℕ)).obj k)] : IsIso (toReduced A) := by
  have (k : SimplexCategoryᵒᵖ) : Unique (((reducedGamma A).obj (0 : ℕ)).obj k) :=
    ⟨⟨Quot.mk _ none⟩, reducedGamma.eq_base_zero A k⟩
  obtain ⟨g, hg, -⟩ := existsUnique_toReduced_comp A A (𝟙 A)
  exact ⟨g, hg, (existsUnique_toReduced_comp A (reducedGamma A) (toReduced A)).unique
    (by rw [reassoc_of% hg]) (Category.comp_id _)⟩

/-- Two copies of the pointed set `⟨m⟩`. -/
abbrev Sheets (m : ℕ) : Type :=
  Fin (m + 1) × Fin 2

/-- The Γ-space that consists of two copies of `⟨m⟩` at every `⟨m⟩`, as a discrete simplicial set.
Its value at `⟨0⟩` has two points. -/
def twoSheets : SegalGamma ⥤ SSet.{0} where
  obj m := (Functor.const _).obj (Sheets m)
  map f := (Functor.const _).map (↾fun q ↦ (f.hom.toFun q.1, q.2))

/-- The quotient map of the two copies of `⟨m⟩` identifies their two base points, and nothing
else. -/
theorem toReduced_twoSheets_eq_iff {m : ℕ} {k : SimplexCategoryᵒᵖ} (x y : Sheets m) :
    ((toReduced twoSheets).app m).app k x = ((toReduced twoSheets).app m).app k y ↔
      x = y ∨ x.1 = 0 ∧ y.1 = 0 := by
  have h (z : Sheets m) : (∃ a, (twoSheets.map (fromZero m)).app k a = z) ↔ z.1 = 0 :=
    ⟨fun ⟨a, ha⟩ ↦ (congrArg Prod.fst ha).symm, fun hz ↦ ⟨(0, z.2), Prod.ext hz.symm rfl⟩⟩
  exact (toReduced_app_eq_iff twoSheets (m := m) x y).trans
    (or_congr_right (and_congr (h x) (h y)))

/-- The quotient map of the two copies of `⟨m⟩` is not an isomorphism. -/
theorem not_isIso_toReduced_twoSheets : ¬ IsIso (toReduced twoSheets) := by
  intro _
  have h : Function.Injective (((toReduced twoSheets).app (0 : ℕ)).app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have h' : ((0, 0) : Sheets 0) = (0, 1) :=
    h ((toReduced_twoSheets_eq_iff (m := 0) (0, 0) (0, 1)).2 (Or.inr ⟨rfl, rfl⟩))
  exact absurd h' (by decide)

end Published2.GammaSpace.ReducedTests
