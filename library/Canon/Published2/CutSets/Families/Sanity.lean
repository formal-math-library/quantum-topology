import Canon.Published2.CutSets.Families
import Canon.Published2.CutSets.Sanity
import Canon.Published2.ManifoldSpace.Space
import Mathlib.CategoryTheory.Yoneda

/-!
# Tests for the families of discrete cut sets
-/

namespace Published2.CutSets.Families.Tests

open CategoryTheory Opposite Simplicial

universe w

variable {k q : ℕ}

section General

variable {F : TopCat.{0}ᵒᵖ ⥤ Type w} {Z : Set (F.obj (op (TopCat.of PUnit)) × (Fin k → ℝ))}

/-- Over a connected space the levels are constant. -/
theorem levels_eq_levels {P : TopCat.{0}} [PreconnectedSpace P] (s : DiscreteCutFamily F Z q P)
    (p p' : P) : s.levels p = s.levels p' :=
  s.levels.apply_eq_of_preconnectedSpace p p'

/-- The faces of a family of cut sets omit a level. -/
theorem levels_δ {P : TopCat.{0}ᵒᵖ} (i : Fin (q + 2)) (s : DiscreteCutFamily F Z (q + 1) P.unop)
    (p : P.unop) (j : Fin (q + 1)) :
    (((discreteCutFamilies F Z).δ i).app P s : DiscreteCutFamily F Z q P.unop).levels p j =
      s.levels p (i.succAbove j) :=
  rfl

/-- The simplicial operators keep the family of points. -/
theorem family_δ {P : TopCat.{0}ᵒᵖ} (i : Fin (q + 2)) (s : DiscreteCutFamily F Z (q + 1) P.unop) :
    (((discreteCutFamilies F Z).δ i).app P s : DiscreteCutFamily F Z q P.unop).family = s.family :=
  rfl

end General

section Space

variable {X : TopCat.{0}} (Z : Set (X × (Fin k → ℝ)))

/-- The critical levels of the points of a space, for the points as maps of a one-point space. -/
def pointLevels : Set ((yoneda.obj X).obj (op (TopCat.of PUnit)) × (Fin k → ℝ)) :=
  {p | ((show TopCat.of PUnit ⟶ X from p.1) PUnit.unit, p.2) ∈ Z}

/-- A map to the space of discrete cut sets is continuous when its point is continuous and its
levels are locally constant. -/
theorem continuous_iff {P : Type*} [TopologicalSpace P] (g : P → (discreteCutSpace Z) _⦋q⦌) :
    Continuous g ↔ Continuous (fun p => (show cutSets Z q from g p).1.1) ∧
      IsLocallyConstant fun p => (show cutSets Z q from g p).1.2 := by
  refine ⟨fun h => ⟨(CutSets.Tests.continuous_point Z q).comp h,
    (CutSets.Tests.isLocallyConstant_levels Z q).comp_continuous h⟩, fun h => ?_⟩
  let _ : TopologicalSpace (Fin k → ℝ) := ⊥
  exact continuous_induced_rng.2 (h.1.prodMk h.2.continuous)

/-- For the continuous maps to a space, the families of discrete cut sets with parameters in `P` are
the continuous maps from `P` to the space of discrete cut sets. -/
def familyEquiv (q : ℕ) (P : TopCat.{0}) :
    DiscreteCutFamily (yoneda.obj X) (pointLevels Z) q P ≃ (P ⟶ (discreteCutSpace Z) _⦋q⦌) where
  toFun s := TopCat.ofHom (Y := (discreteCutSpace Z) _⦋q⦌)
    { toFun := fun p =>
        (⟨((show P ⟶ X from s.family) p, s.levels p), s.mem_cutSets p⟩ : cutSets Z q)
      continuous_toFun := (continuous_iff Z _).2
        ⟨(show P ⟶ X from s.family).hom.continuous, s.levels.isLocallyConstant⟩ }
  invFun g :=
    { family := TopCat.ofHom ⟨_, ((continuous_iff Z _).1 g.hom.continuous).1⟩
      levels := ⟨_, ((continuous_iff Z _).1 g.hom.continuous).2⟩
      mem_cutSets := fun p => (show cutSets Z q from g p).2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- For the continuous maps to a space, the families of discrete cut sets describe the simplicial
space of discrete cut sets. -/
theorem nonempty_discreteCutFamilies_iso :
    Nonempty (discreteCutFamilies (yoneda.obj X) (pointLevels Z) ≅
      ((SimplicialObject.whiskering _ _).obj yoneda).obj (discreteCutSpace Z)) :=
  ⟨NatIso.ofComponents fun n => NatIso.ofComponents fun P =>
    (familyEquiv Z n.unop.len P.unop).toIso⟩

end Space

section PointInLine

/-- The points `x` of the line with the constant level `0`, for negative `x`: a family of discrete
cut sets, when a point is critical for the level at which it lies. -/
def negativePoints : DiscreteCutFamily (k := 1) (yoneda.obj (TopCat.of ℝ))
    {p | p.2 0 = (show TopCat.of PUnit ⟶ TopCat.of ℝ from p.1) PUnit.unit} 0
    (TopCat.of (Set.Iio (0 : ℝ))) where
  family := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  levels := .const _ 0
  mem_cutSets p := (CutSets.Tests.mem_cutSets_line _ _).2 ⟨monotone_const, fun _ => p.2.ne'⟩

/-- The family of all points of the line does not become a family of discrete cut sets: a constant
level is met by one of the points. -/
theorem not_exists_allPoints : ¬ ∃ s : DiscreteCutFamily (k := 1) (yoneda.obj (TopCat.of ℝ))
    {p | p.2 0 = (show TopCat.of PUnit ⟶ TopCat.of ℝ from p.1) PUnit.unit} 0 (TopCat.of ℝ),
    s.family = 𝟙 _ := by
  rintro ⟨s, hs⟩
  have h := ((CutSets.Tests.mem_cutSets_line _ _).1 (s.mem_cutSets (s.levels (0 : ℝ) 0 0))).2 0
  refine h ?_
  rw [hs]
  exact congrFun₂ (levels_eq_levels s _ _) 0 0

end PointInLine

section Manifolds

open ManifoldSpace HigherBord

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Y] (n : ℕ∞)
  (d : ℕ) (U : Set V) (ξ : Y → Submodule ℝ V)

/-- The heights at which a manifold with structure has points. -/
def heights (h : V → ℝ) :
    Set ((structuredFamilies n d U ξ).obj (op (TopCat.of PUnit)) × (Fin 1 → ℝ)) :=
  {p | ∃ z ∈ (show StructuredFamily n d U ξ PUnit from p.1).member PUnit.unit, h z.1 = p.2 0}

/-- A continuous family of manifolds with a chain of constant levels is a family of discrete cut
sets when the manifolds have no points at these levels. -/
theorem exists_family_iff (h : V → ℝ) {P : TopCat.{0}} (W : StructuredFamily n d U ξ P)
    {a : Fin (q + 1) → Fin 1 → ℝ} (ha : Monotone a) :
    (∃ s : DiscreteCutFamily (structuredFamilies n d U ξ) (heights n d U ξ h) q P,
      s.family = W ∧ s.levels = .const _ a) ↔ ∀ p, ∀ z ∈ W.member p, ∀ i, h z.1 ≠ a i 0 := by
  refine ⟨?_, fun H => ⟨⟨W, .const _ a, fun p => ?_⟩, rfl, rfl⟩⟩
  · rintro ⟨s, rfl, hs⟩ p z hz i hi
    have H := ((CutSets.Tests.mem_cutSets_line _ _).1 (s.mem_cutSets p)).2 i
    rw [hs] at H
    exact H ⟨z, hz, hi⟩
  · exact (CutSets.Tests.mem_cutSets_line _ _).2 ⟨ha, fun i ⟨z, hz, hi⟩ => H p z hz i hi⟩

end Manifolds

end Published2.CutSets.Families.Tests
