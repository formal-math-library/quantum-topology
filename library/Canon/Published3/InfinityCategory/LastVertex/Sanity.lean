/-
Tests for the last vertex map of the twisted simplices.
-/
import Canon.Published3.InfinityCategory.LastVertex
import Mathlib.Order.Interval.Finset.Fin

/-!
# Tests for `Published3.twistedSimplex.lastVertex`

* There is no other map from the twisted simplices to the standard simplices.
* The map is surjective, and it is an isomorphism `Q^1 ≅ Δ[1]`.
* It is not injective on the edges of `Q^2`.
-/

namespace Published3.LastVertexSanity

universe u

open CategoryTheory Simplicial PartialOrder twistedSimplex

variable {n : ℕ} {I : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))}

private theorem largest_mem : ⟨largest n I⟩ ∈ I.finset :=
  Finset.max'_mem _ I.nonempty

private theorem le_largest {j : ULift.{u} (Fin (n + 1))} (h : j ∈ I.finset) : j ≤ ⟨largest n I⟩ :=
  Finset.le_max' _ j h

/-- Property: every simplex of `Δ[n]` comes from a simplex of `Q^n`. -/
theorem surjective_lastVertex (n : SimplexCategory) (k : SimplexCategoryᵒᵖ) :
    Function.Surjective ((lastVertex.{u}.app n).app k) := by
  intro t
  let a : Fin (k.unop.len + 1) →o Fin (n.len + 1) := (SSet.stdSimplex.objEquiv t).toOrderHom
  have mem l : ⟨a l⟩ ∈ (Finset.Iic l).image fun i => (⟨a i⟩ : ULift.{u} (Fin (n.len + 1))) :=
    Finset.mem_image_of_mem _ (Finset.mem_Iic.2 le_rfl)
  let I (l : Fin (k.unop.len + 1)) : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) :=
    ⟨_, ⟨_, mem l⟩, fun _ _ => le_total _ _⟩
  have hI : Monotone I := fun l m h => Finset.image_mono _ (Finset.Iic_subset_Iic.2 h)
  refine ⟨(quotientMap.app n).app k hI.functor, SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_)))⟩
  refine le_antisymm ?_ (le_largest (I := I l) (mem l))
  obtain ⟨i, hi, h⟩ := Finset.mem_image.1 (largest_mem (I := I l))
  exact (congrArg ULift.down h).symm.trans_le (a.monotone (Finset.mem_Iic.1 hi))

/-- Example: the last vertex map is an isomorphism `Q^1 ≅ Δ[1]`. -/
theorem isIso_lastVertex_one : IsIso (lastVertex.{u}.app ⦋1⦌) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun k => (isIso_iff_bijective _).2
    ⟨?_, surjective_lastVertex _ k⟩
  rintro ⟨σ⟩ ⟨τ⟩ h
  have h l : largest 1 (σ.obj l) = largest 1 (τ.obj l) :=
    congrArg (fun t => (SSet.stdSimplex.objEquiv t).toOrderHom l) h
  have mem (ρ : (SimplexCategory.sd.{u}.obj ⦋1⦌).obj k) l :
      ⟨largest 1 (ρ.obj 0)⟩ ∈ (ρ.obj l).finset :=
    leOfHom (ρ.map (homOfLE (Fin.zero_le l))) largest_mem
  have one (I : NonemptyFiniteChains (ULift.{u} (Fin 2))) : ⟨1⟩ ∈ I.finset ↔ largest 1 I = 1 :=
    ⟨fun h => Fin.last_le_iff.1 (le_largest h), fun h => h ▸ largest_mem⟩
  refine Quot.sound ⟨⟨largest 1 (σ.obj 0)⟩, fun l => ⟨mem σ l, h 0 ▸ mem τ l, fun j hj => ?_⟩⟩
  obtain rfl : j = ⟨(1 : Fin 2)⟩ :=
    ULift.ext _ _ (Fin.eq_one_of_ne_zero j.down (Fin.ne_zero_of_lt hj))
  exact (one _).trans ((Eq.congr_left (h l)).trans (one _).symm)

/-- Every vertex of `Q^n` comes from `Q^0`. -/
private theorem exists_map_eq {n : SimplexCategory} (q : (twistedSimplex.{u}.obj n) _⦋0⦌) :
    ∃ (c : ⦋0⦌ ⟶ n) (q₀ : (twistedSimplex.obj ⦋0⦌) _⦋0⦌), (twistedSimplex.map c).app _ q₀ = q := by
  obtain ⟨σ⟩ := q
  have le j (hj : j ∈ (σ.obj 0).finset) : j ≤ ⟨largest n.len (σ.obj 0)⟩ := le_largest hj
  let I₀ : NonemptyFiniteChains (ULift.{u} (Fin 1)) :=
    ⟨{⟨0⟩}, Finset.singleton_nonempty _, fun _ _ => le_total _ _⟩
  refine ⟨SimplexCategory.const _ n (largest n.len (σ.obj 0)),
    (quotientMap.app _).app _ (ComposableArrows.mk₀ I₀), Quot.sound ⟨⟨largest n.len (σ.obj 0)⟩, ?_⟩⟩
  have mem j := I₀.mem_map_iff
    (SimplexCategory.const ⦋0⦌ n (largest n.len (σ.obj 0))).toOrderHom.uliftMap j
  intro l
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine ⟨(mem _).2 ⟨⟨0⟩, Finset.mem_singleton_self _, rfl⟩, largest_mem,
    fun j hj => iff_of_false (fun h => ?_) fun h => (le j h).not_gt hj⟩
  obtain ⟨i, -, rfl⟩ := (mem j).1 h
  exact hj.ne rfl

/-- The last vertex map is the only map from the twisted simplices to the standard simplices. -/
theorem eq_lastVertex (f : twistedSimplex.{u} ⟶ SSet.stdSimplex) : f = lastVertex := by
  ext n k q
  refine SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_)))
  let p := (twistedSimplex.obj n).map (SimplexCategory.const ⦋0⦌ k.unop l).op q
  obtain ⟨c, p₀, hp⟩ := exists_map_eq p
  have key (g : twistedSimplex.{u} ⟶ SSet.stdSimplex) :
      (SSet.stdSimplex.obj n).map (SimplexCategory.const ⦋0⦌ k.unop l).op ((g.app n).app k q) =
        (SSet.stdSimplex.map c).app _ ((g.app ⦋0⦌).app _ p₀) :=
    (NatTrans.naturality_apply (g.app n) (SimplexCategory.const ⦋0⦌ k.unop l).op q).symm.trans
      ((congrArg ((g.app n).app (.op ⦋0⦌)) hp.symm).trans
        (congrArg (fun h : twistedSimplex.obj ⦋0⦌ ⟶ _ => h.app _ p₀) (g.naturality c)))
  have h₀ : (f.app ⦋0⦌).app _ p₀ = (lastVertex.app ⦋0⦌).app _ p₀ :=
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
  exact congrArg (fun t => (SSet.stdSimplex.objEquiv t).toOrderHom 0)
    ((key f).trans ((congrArg _ h₀).trans (key lastVertex).symm))

/-- The set of the elements of `S` and `0`. -/
private def withZero (S : Finset (ULift.{u} (Fin 3))) : NonemptyFiniteChains (ULift.{u} (Fin 3)) :=
  ⟨insert ⟨0⟩ S, Finset.insert_nonempty _ _, fun _ _ => le_total _ _⟩

private theorem withZero_le (S : Finset (ULift.{u} (Fin 3))) : withZero ∅ ≤ withZero S :=
  Finset.insert_subset_insert _ (Finset.empty_subset S)

/-- The edge `{0} ⊆ S ∪ {0}` of `Q^2`. -/
private noncomputable def edge (S : Finset (ULift.{u} (Fin 3))) :
    (twistedSimplex.{u}.obj ⦋2⦌) _⦋1⦌ :=
  (quotientMap.app ⦋2⦌).app (.op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (withZero_le S)))

private theorem lastVertex_edge {S : Finset (ULift.{u} (Fin 3))} (h : ⟨2⟩ ∈ S) :
    (lastVertex.app ⦋2⦌).app (.op ⦋1⦌) (edge S) = SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.mkOfLe (n := 2) 0 2 (Fin.zero_le _)) := by
  refine (SSet.stdSimplex.objEquiv.symm_apply_eq.2 ?_).symm
  refine (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_)))
  match l with
  | (0 : Fin 2) => exact (congrArg ULift.down ((Finset.mem_insert.1
      (largest_mem (I := withZero.{u} ∅))).resolve_right (Finset.notMem_empty _))).symm
  | (1 : Fin 2) => exact (Fin.last_le_iff.1 (le_largest (Finset.mem_insert_of_mem h))).symm

/-- A chain `I₀ ⊆ I₁` with `I₀ = {0}` and `1 ∈ I₁`. -/
private def HasOne (σ : (SimplexCategory.sd.{u}.obj ⦋2⦌) _⦋1⦌) : Prop :=
  (∀ j ∈ (σ.obj 0).finset, j ≤ (⟨0⟩ : ULift.{u} (Fin 3))) ∧
    (⟨1⟩ : ULift.{u} (Fin 3)) ∈ (σ.obj 1).finset

private theorem hasOne_iff {σ τ : (SimplexCategory.sd.{u}.obj ⦋2⦌) _⦋1⦌} (h : AgreeAbove σ τ) :
    HasOne σ ↔ HasOne τ := by
  obtain ⟨i, h⟩ := h
  have key {ρ π : (SimplexCategory.sd.{u}.obj ⦋2⦌) _⦋1⦌} (hρ : HasOne ρ) (hi : i ∈ (ρ.obj 0).finset)
      (h : ∀ l, ∀ j > i, j ∈ (ρ.obj l).finset ↔ j ∈ (π.obj l).finset) : HasOne π := by
    have h₀ : i ≤ (⟨0⟩ : ULift.{u} (Fin 3)) := hρ.1 i hi
    refine ⟨fun j hj => le_of_not_gt (α := ULift (Fin 3)) fun hj₀ => ?_,
      (h 1 _ (h₀.trans_lt ?_)).1 hρ.2⟩
    · exact (hρ.1 j ((h 0 j (h₀.trans_lt hj₀)).2 hj)).not_gt hj₀
    · exact Fin.zero_lt_one (n := 1)
  exact ⟨fun hσ => key hσ (h 0).1 fun l => (h l).2.2,
    fun hτ => key hτ (h 0).2.1 fun l j hj => ((h l).2.2 j hj).symm⟩

/-- Non-example: the edges `{0} ⊆ {0, 2}` and `{0} ⊆ {0, 1, 2}` of `Q^2` are different, and both go
to the edge of `Δ[2]` from `0` to `2`. -/
theorem not_injective_lastVertex :
    ¬ Function.Injective ((lastVertex.{u}.app ⦋2⦌).app (.op ⦋1⦌)) := by
  intro h
  have key : edge {⟨2⟩} = edge {⟨1⟩, ⟨2⟩} :=
    h ((lastVertex_edge (by simp)).trans (lastVertex_edge (by simp)).symm)
  have h₀ : ∀ j ∈ (withZero.{u} ∅).finset, j ≤ ⟨0⟩ := by simp [withZero]
  have h₁ : ⟨1⟩ ∈ (withZero.{u} {⟨1⟩, ⟨2⟩}).finset := by simp [withZero]
  have h₂ : ⟨1⟩ ∈ (withZero.{u} {⟨2⟩}).finset :=
    ((congrArg (Quot.lift HasOne fun _ _ h => propext (hasOne_iff h)) key).mpr ⟨h₀, h₁⟩).2
  simp [withZero] at h₂

end Published3.LastVertexSanity
