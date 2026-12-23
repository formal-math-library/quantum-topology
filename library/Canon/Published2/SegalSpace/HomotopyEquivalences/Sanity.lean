import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.PathHom
import Canon.Published2.SegalSpace.HomotopyEquivalences

/-!
# Homotopy equivalences between two objects: tests
-/

namespace Published2.SegalSpace.HomotopyEquivalencesSanity

universe u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat

variable {X : SimplicialObject SSet.{u}}

/-- A point of the space of arrows from `x` to `y` is a homotopy equivalence exactly when the arrow
under it is invertible. -/
theorem mem_hoequiv_iff {x y : (X _⦋0⦌) _⦋0⦌} (u : (mapSpace X x y) _⦋0⦌) :
    u ∈ (hoequiv X x y).obj (op ⦋0⦌) ↔
      IsInvertible X ((hoPullback.fst _ _ : mapSpace X x y ⟶ X _⦋1⦌).app (op ⦋0⦌) u) := by
  refine ⟨fun h ↦ isInvertible_of_mem_invSpace h, fun h i ↦ ?_⟩
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
  show IsInvertible X ((X _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op _)
  rw [e₀, op_id, CategoryTheory.Functor.map_id]
  exact h

/-- An arrow of `X`, with constant paths at its end points, is a homotopy equivalence exactly when
it is invertible. -/
theorem ofEdge_mem_hoequiv_iff (e : (X _⦋1⦌) _⦋0⦌) :
    mapSpace.ofEdge X e ∈ (hoequiv X _ _).obj (op ⦋0⦌) ↔ IsInvertible X e :=
  (mem_hoequiv_iff _).trans (iff_of_eq (congrArg (IsInvertible X)
    (hoPullback.fst_app_yonedaEquiv_lift_const e (mapSpace.ofEdge_comm X e))))

/-- In the nerve of a category, the homotopy equivalences are the isomorphisms. -/
theorem nerve_mem_hoequiv_iff (C : Type u) [Category.{v} C] {a b : C} (f : a ⟶ b) :
    mapSpace.ofEdge (nerve C ⋙ discrete) (ComposableArrows.mk₁ f) ∈
      (hoequiv (nerve C ⋙ discrete) _ _).obj (op ⦋0⦌) ↔ IsIso f :=
  (ofEdge_mem_hoequiv_iff _).trans (isInvertible_nerve_comp_discrete_iff C f)

/-- The arrow of a totally ordered set with two elements is not a homotopy equivalence. -/
theorem interval_notMem_hoequiv :
    mapSpace.ofEdge (nerve (Fin 2) ⋙ discrete)
      (ComposableArrows.mk₁ (homOfLE zero_le_one : (0 : Fin 2) ⟶ 1)) ∉
        (hoequiv (nerve (Fin 2) ⋙ discrete) _ _).obj (op ⦋0⦌) := by
  intro h
  have := (nerve_mem_hoequiv_iff (Fin 2) _).1 h
  exact absurd (leOfHom (inv (homOfLE zero_le_one : (0 : Fin 2) ⟶ 1))) (by decide)

/-- The identity arrow of `x` is a homotopy equivalence. -/
theorem idPoint_mem_hoequiv (x : (X _⦋0⦌) _⦋0⦌) :
    mapSpace.idPoint X x ∈ (hoequiv X x x).obj (op ⦋0⦌) :=
  Set.mem_of_eq_of_mem (s := (invSpace X).obj (op ⦋0⦌))
    (hoPullback.fst_app_yonedaEquiv_lift_const _ (mapSpace.idPoint_comm X x))
    ((toInvSpace X).app (op ⦋0⦌) x).2

/-- When the levels of `X` are Kan complexes, the homotopy equivalences from `x` to `y` are a union
of components of the space of arrows from `x` to `y`. -/
theorem mem_hoequiv_iff_of_π₀_mk_eq (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌))
    {x y : (X _⦋0⦌) _⦋0⦌} {u v : (mapSpace X x y) _⦋0⦌} (h : SSet.π₀.mk u = SSet.π₀.mk v) :
    u ∈ (hoequiv X x y).obj (op ⦋0⦌) ↔ v ∈ (hoequiv X x y).obj (op ⦋0⦌) := by
  rw [mem_hoequiv_iff, mem_hoequiv_iff]
  exact isInvertible_congr_of_π₀_mk_eq hX (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h)

/-- The preimage of a simplicial subset is its pullback. -/
private theorem isPullback_preimage {K L : SSet.{u}} (A : L.Subcomplex) (p : K ⟶ L) :
    IsPullback (A.preimage p).ι (A.fromPreimage p) p A.ι := by
  have h (s : PullbackCone p A.ι) : SSet.Subcomplex.range s.fst ≤ A.preimage p := by
    rintro n _ ⟨t, rfl⟩
    have h : p.app n (s.fst.app n t) = (s.snd.app n t).1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) t
    exact Set.mem_of_eq_of_mem (s := A.obj n) h (s.snd.app n t).2
  exact ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ SSet.Subcomplex.lift s.fst (h s))
    (fun s ↦ SSet.Subcomplex.lift_ι _ _)
    (fun s ↦ (cancel_mono A.ι).1 (Eq.trans rfl s.condition))
    (fun s m hm _ ↦ (cancel_mono (A.preimage p).ι).1
      (hm.trans (SSet.Subcomplex.lift_ι _ _).symm))⟩⟩

/-- The square of the source: `hoequiv(x, y)` is the homotopy fibre over `(x, y)` of the map that
takes an invertible arrow to its source and its target. -/
theorem nonempty_iso_hoPullback (x y : (X _⦋0⦌) _⦋0⦌) :
    Nonempty ((hoequiv X x y : SSet.{u}) ≅
      hoPullback ((invSpace X).ι ≫ lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌)) :=
  ⟨(isPullback_preimage _ _).isoIsPullback _ _
    (isPullback_hoPullback_map_fst (invSpace X).ι _ _)⟩

/-- In a complete Segal space, the space of homotopy equivalences from `x` to `y` has the homotopy
type of the space of paths from `x` to `y`. -/
theorem exists_isWeakEquivalence_paths (hX : IsCompleteSegalSpace X) (x y : (X _⦋0⦌) _⦋0⦌) :
    ∃ φ : hoPullback (SSet.const x : Δ[0] ⟶ X _⦋0⦌) (SSet.const y : Δ[0] ⟶ X _⦋0⦌) ⟶
        (hoequiv X x y : SSet.{u}), IsWeakEquivalence φ := by
  have := hX.1.1 0
  have := hX.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_invSpace hX.1.1
  have h (i : Fin 2) : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 = 𝟙 _ :=
    Subsingleton.elim _ _
  obtain ⟨e⟩ := nonempty_iso_hoPullback x y
  refine ⟨pathToDiagonalFibre _ _ ≫ hoPullback.map (toInvSpace X) (𝟙 _) (𝟙 _) ?_ (by simp) ≫ e.inv,
    (isWeakEquivalence_pathToDiagonalFibre _ _).comp ((isWeakEquivalence_hoPullback_map hX.2
      (isWeakEquivalence_id _) _ _).comp (isWeakEquivalence_of_isIso _))⟩
  rw [toInvSpace_ι_assoc]
  ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h]

end Published2.SegalSpace.HomotopyEquivalencesSanity
