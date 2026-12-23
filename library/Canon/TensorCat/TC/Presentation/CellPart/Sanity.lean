import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.TensorCat.TC.Presentation.CellPart

/-!
# Tests of the part on given objects and 1-morphisms

* The universal property: a natural transformation into `A` factors through the part of `A` on
  given objects and 1-morphisms exactly when its values at the objects and at the 1-morphisms of
  `A⟨1⟩` are among them, and then in a unique way.  So the part is the largest one with these
  objects and 1-morphisms, and it contains all the 2-morphisms and all the higher morphisms between
  them.
* It is all of `A` exactly when all objects and all 1-morphisms are given.
* On invertible objects and invertible 1-morphisms it contains the maximal Picard subgroupoid, and
  with one direction, where there are no higher morphisms, it is the maximal Picard subgroupoid.
* In a commutative monoid, with only identity morphisms, the part on a submonoid is the submonoid,
  and the part on the odd numbers is empty: it does not contain the unit object.
-/

namespace ComparisonTheorems.TCPresentation.CellPartSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
  (P₀ : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ → Prop)
  (P₁ : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ → Prop)

/-- The identities cut a vertex of `A⟨1⟩` out of itself. -/
theorem part_id (i : Fin n → SimplexCategory) (s : ((A.obj (1 : ℕ)).obj (op i)) _⦋0⦌) :
    picardSubgroupoid.part A (𝟙 _) (𝟙 i) (𝟙 ⦋0⦌) s = s := by
  unfold picardSubgroupoid.part
  rw [op_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A natural transformation `F` commutes with cutting points out of simplices. -/
theorem part_app {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : B ⟶ A) {k : SegalGamma}
    {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (v : ⦋0⦌ ⟶ Δ.unop) (s : ((B.obj k).obj m).obj Δ) :
    picardSubgroupoid.part A φ g v (((F.app k).app m).app Δ s) =
      ((F.app (1 : ℕ)).app (op i)).app (op ⦋0⦌) (picardSubgroupoid.part B φ g v s) := by
  unfold picardSubgroupoid.part
  have h₁ : ((A.obj k).obj m).map v.op (((F.app k).app m).app Δ s) =
      ((F.app k).app m).app (op ⦋0⦌) (((B.obj k).obj m).map v.op s) :=
    (NatTrans.naturality_apply ((F.app k).app m) v.op s).symm
  have h₂ : ∀ t : ((B.obj k).obj m) _⦋0⦌,
      ((A.map φ).app m).app (op ⦋0⦌) (((F.app k).app m).app (op ⦋0⦌) t) =
        ((F.app (1 : ℕ)).app m).app (op ⦋0⦌) (((B.map φ).app m).app (op ⦋0⦌) t) := fun t =>
    (congrArg (fun α => (α.app m).app (op ⦋0⦌) t) (F.naturality φ)).symm
  have h₃ : ∀ t : ((B.obj (1 : ℕ)).obj m) _⦋0⦌,
      ((A.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) (((F.app (1 : ℕ)).app m).app (op ⦋0⦌) t) =
        ((F.app (1 : ℕ)).app (op i)).app (op ⦋0⦌) (((B.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) t) :=
    fun t => (congrArg (fun α => α.app (op ⦋0⦌) t) ((F.app (1 : ℕ)).naturality g.op)).symm
  rw [h₁, h₂, h₃]

/-- The inclusion is a monomorphism. -/
theorem mono_inclusion : Mono (cellPart.inclusion A P₀ P₁) := by
  refine ⟨fun {Z} G G' h => ?_⟩
  ext k m Δ s
  exact Subtype.ext (congrArg (fun α => ((α.app k).app m).app Δ s) h)

/-- The inclusion sends the objects of the part to objects with the property `P₀` and its
1-morphisms to 1-morphisms with the property `P₁`. -/
theorem inclusion_app :
    (∀ x : (((cellPart A P₀ P₁).obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌,
        P₀ ((((cellPart.inclusion A P₀ P₁).app (1 : ℕ)).app _).app _ x)) ∧
      ∀ f : (((cellPart A P₀ P₁).obj (1 : ℕ)).obj
          (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
        P₁ ((((cellPart.inclusion A P₀ P₁).app (1 : ℕ)).app _).app _ f) :=
  ⟨fun x => (congrArg P₀ (part_id A _ x.1)).mp ((x.2 (𝟙 _) (𝟙 ⦋0⦌)).1 (𝟙 _)),
    fun f => (congrArg P₁ (part_id A _ f.1)).mp ((f.2 (𝟙 _) (𝟙 ⦋0⦌)).2 (𝟙 _))⟩

/-- **The universal property.**  A natural transformation `F` into `A` factors through the inclusion
exactly when its values at the objects have the property `P₀` and its values at the 1-morphisms have
the property `P₁`, and then in a unique way. -/
theorem existsUnique_comp_inclusion_eq_iff {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : B ⟶ A) :
    (∃! G : B ⟶ cellPart A P₀ P₁, G ≫ cellPart.inclusion A P₀ P₁ = F) ↔
      (∀ x : ((B.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌, P₀ (((F.app (1 : ℕ)).app _).app _ x)) ∧
        ∀ f : ((B.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌,
          P₁ (((F.app (1 : ℕ)).app _).app _ f) := by
  constructor
  · rintro ⟨G, rfl, -⟩
    exact ⟨fun x => (inclusion_app A P₀ P₁).1 (((G.app (1 : ℕ)).app _).app _ x),
      fun f => (inclusion_app A P₀ P₁).2 (((G.app (1 : ℕ)).app _).app _ f)⟩
  · rintro ⟨h₀, h₁⟩
    have hle : ∀ k m, SSet.Subcomplex.range ((F.app k).app m) ≤ cellPart.level A P₀ P₁ k m := by
      rintro k m Δ _ ⟨s, rfl⟩ φ v
      exact ⟨fun g => (congrArg P₀ (part_app F φ g v s)).mpr (h₀ _),
        fun g => (congrArg P₁ (part_app F φ g v s)).mpr (h₁ _)⟩
    let G : B ⟶ cellPart A P₀ P₁ :=
      { app := fun k =>
          { app := fun m => SSet.Subcomplex.lift ((F.app k).app m) (hle k m)
            naturality := fun m m' f => by
              ext Δ s
              exact Subtype.ext (congrArg (fun α => α.app Δ s) ((F.app k).naturality f)) }
        naturality := fun k k' ψ => by
          ext m Δ s
          exact Subtype.ext (congrArg (fun α => (α.app m).app Δ s) (F.naturality ψ)) }
    have := mono_inclusion A P₀ P₁
    exact ⟨G, rfl, fun G' hG' => (cancel_mono (cellPart.inclusion A P₀ P₁)).1 hG'⟩

/-- The part is all of `A` exactly when all objects and all 1-morphisms have the properties. -/
theorem isIso_inclusion_iff : IsIso (cellPart.inclusion A P₀ P₁) ↔ (∀ x, P₀ x) ∧ ∀ f, P₁ f := by
  have := mono_inclusion A P₀ P₁
  refine Iff.trans ⟨fun h => ?_, ?_⟩ (existsUnique_comp_inclusion_eq_iff A P₀ P₁ (𝟙 A))
  · exact ⟨inv (cellPart.inclusion A P₀ P₁), IsIso.inv_hom_id _, fun G hG =>
      (cancel_mono (cellPart.inclusion A P₀ P₁)).1 (hG.trans (IsIso.inv_hom_id _).symm)⟩
  · rintro ⟨G, hG, -⟩
    have : IsSplitEpi (cellPart.inclusion A P₀ P₁) := ⟨⟨⟨G, hG⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _

/-- The maximal Picard subgroupoid lies in the part on the invertible objects and the invertible
1-morphisms. -/
theorem picardSubgroupoid_level_le {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (k : SegalGamma) (m : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    picardSubgroupoid.level A k m ≤
      cellPart.level A (IsInvertibleObj A) (IsInvertible ((A.obj (1 : ℕ)).cellLine 1)) k m :=
  fun _ _ hs φ v => ⟨(hs φ v).1, (hs φ v).2 1 Nat.one_pos (Nat.succ_le_succ n.zero_le)⟩

/-- With one direction the part on the invertible objects and the invertible 1-morphisms is the
maximal Picard subgroupoid. -/
theorem level_eq_picardSubgroupoid_level (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (k : SegalGamma) (m : (Fin 1 → SimplexCategory)ᵒᵖ) :
    cellPart.level A (IsInvertibleObj A) (IsInvertible ((A.obj (1 : ℕ)).cellLine 1)) k m =
      picardSubgroupoid.level A k m := by
  ext Δ s
  refine forall₂_congr fun φ v => and_congr_right fun _ => ⟨fun h j hj hj' => ?_, fun h => ?_⟩
  · obtain rfl : j = 1 := le_antisymm hj' hj
    exact h
  · exact h 1 Nat.one_pos le_rfl

section Monoid

variable {M : Type u} [AddCommMonoid M] (N : AddSubmonoid M)

/-- A commutative monoid `M` is a symmetric monoidal category with only identity morphisms.  Its
part on the elements of a submonoid `N` is the one of `N`: an object at `⟨m⟩`, an `m`-tuple of
elements of `M`, is kept exactly when its entries belong to `N`. -/
theorem mem_range_inclusion_gammaConst_iff (m : ℕ)
    (x : ((((gammaConst n).obj (AddCommMonCat.of M)).obj (m : ℕ)).obj (op (zeroIndex n))) _⦋0⦌) :
    x ∈ Set.range ((((cellPart.inclusion ((gammaConst n).obj (AddCommMonCat.of M))
        (fun a => gammaConst.toElement a ∈ N) fun _ => True).app (m : ℕ)).app
          (op (zeroIndex n))).app (op ⦋0⦌)) ↔ ∀ β : Fin m, (show Fin m → M from x) β ∈ N := by
  constructor
  · rintro ⟨y, rfl⟩ β
    have h := (y.2 (SegalGamma.segalMorphism m β) (𝟙 ⦋0⦌)).1 (𝟙 _)
    exact (congrArg (· ∈ N) (congrFun (gammaConst_map_segalMorphism m β
      (show Fin m → M from y.1) (op (zeroIndex n)) (op ⦋0⦌)) 0)).mp h
  · intro h
    refine ⟨⟨x, fun φ v => ⟨fun g => ?_, fun g => trivial⟩⟩, rfl⟩
    change gammaPush φ.hom.toFun (show Fin m → M from x) 0 ∈ N
    exact N.sum_mem fun i _ => by
      split_ifs
      · exact h i
      · exact N.zero_mem

end Monoid

/-- In the natural numbers under addition the part on the odd numbers is empty, because the unit
object `0`, which is the image of every object under `⟨1⟩ ⟶ ⟨0⟩ ⟶ ⟨1⟩`, is not odd. -/
theorem isEmpty_cellPart_odd :
    IsEmpty ((((cellPart ((gammaConst n).obj (AddCommMonCat.of ℕ))
      (fun a => Odd (gammaConst.toElement a)) fun _ => True).obj (1 : ℕ)).obj
        (op (zeroIndex n))) _⦋0⦌) :=
  ⟨fun x => by
    have h : Odd (gammaPush SegalGamma.collapse.hom.toFun (show Fin 1 → ℕ from x.1) (0 : Fin 1)) :=
      (x.2 SegalGamma.collapse (𝟙 ⦋0⦌)).1 (𝟙 _)
    simp [gammaPush, SegalGamma.collapse] at h⟩

end ComparisonTheorems.TCPresentation.CellPartSanity
