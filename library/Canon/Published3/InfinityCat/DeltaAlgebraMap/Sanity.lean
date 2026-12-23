import Canon.Lemmas.InfinityCat.LaxAddMax
import Canon.Lemmas.InfinityCat.OrderedMonoidAlgebra
import Canon.Lemmas.Links3.InfinityCat.DeltaAlgebraVertex
import Canon.Published3.InfinityCat.DeltaAlgebraMap

/-!
# Tests for the images of algebras under lax monoidal functors

The map sends an algebra `A` to `A ≫ F`, it is the identity for the identity functor, and it is
compatible with composition of lax monoidal functors.  The identity of the natural numbers is a
lax monoidal functor from addition to maximum that is not monoidal; it carries the algebra of a
lax chain of bimodules to the algebra of the same chain, and it does not reach every algebra.
-/

namespace Published3.DeltaAlgMapSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

variable {n : ℕ} {O C D E : SSet.{u}} {π : O ⟶ NDelta.{u} n} {p : C ⟶ NDelta.{u} n}
  {q : D ⟶ NDelta.{u} n} {r : E ⟶ NDelta.{u} n} {F : C ⟶ D} {G : D ⟶ E}

/-- Value. The image of an algebra is its composite with the functor. -/
theorem deltaAlgMap_vertex {A : O ⟶ C} (hA : IsDeltaAlg π p A) (hF : IsDeltaAlg p q F) :
    (deltaAlgMap π hF).app _ (deltaAlgVertex hA) = deltaAlgVertex (isDeltaAlg_comp hA hF) :=
  rfl

/-- Property. A family of algebras, a map to the simplicial set of algebras, goes to the family
of their composites with the functor: this holds for the maps between algebras too. -/
theorem uncurry_comp_deltaAlgMap {K : SSet.{u}} (T : K ⟶ (DeltaAlg π p : SSet.{u}))
    (hF : IsDeltaAlg p q F) :
    MonoidalClosed.uncurry (T ≫ deltaAlgMap π hF ≫ (DeltaAlg π q).ι) =
      MonoidalClosed.uncurry (T ≫ (DeltaAlg π p).ι) ≫ F := by
  rw [← MonoidalClosed.uncurry_natural_right]
  simp [deltaAlgMap]

/-- Property. The identity functor induces the identity. -/
theorem deltaAlgMap_id (π : O ⟶ NDelta.{u} n) (p : C ⟶ NDelta.{u} n) :
    deltaAlgMap π (F := 𝟙 C) (p := p) (q := p) ⟨Category.id_comp p, fun _ he _ => he⟩ = 𝟙 _ := by
  rw [← cancel_mono (DeltaAlg π p).ι]
  simp [deltaAlgMap]

/-- Property. A composite of lax monoidal functors induces the composite. -/
theorem deltaAlgMap_comp (π : O ⟶ NDelta.{u} n) (hF : IsDeltaAlg p q F) (hG : IsDeltaAlg q r G) :
    deltaAlgMap π (isDeltaAlg_comp hF hG) = deltaAlgMap π hF ≫ deltaAlgMap π hG := by
  rw [← cancel_mono (DeltaAlg π r).ι]
  simp [deltaAlgMap]

/-! ### A lax monoidal functor that is not monoidal -/

section LaxAddMax

open MonoidBar LaxAddMax

/-- An inert map of the simplex category acts on families by choosing entries, so it commutes
with the functor from addition to maximum. -/
theorem barMap_toMax_comp {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1))
    (hφ : ∀ i, (φ i : ℕ) = (φ 0 : ℕ) + i) (x : Fin k → Multiplicative ℕ) :
    barMap φ (toMax ∘ x) = toMax ∘ barMap φ x := by
  funext j
  have e1 := hφ j.castSucc
  have e2 := hφ j.succ
  rw [Fin.val_castSucc] at e1
  rw [Fin.val_succ] at e2
  have hlt : (φ j.castSucc : ℕ) < k := by
    have := (φ j.succ).isLt
    omega
  have e : (φ j.succ : ℕ) = (φ j.castSucc : ℕ) + 1 := by omega
  change segProd _ _ _ = toMax (segProd _ _ _)
  rw [e, segProd_succ _ _ hlt, segProd_succ _ _ hlt]
  rfl

/-- The identity of the natural numbers is a lax monoidal functor from addition to maximum. -/
theorem isDeltaAlg_proj :
    IsDeltaAlg (orderedBarProj.{0} (Multiplicative ℕ)) (orderedBarProj MaxNat) proj := by
  refine ⟨rfl, fun e he hin => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hin' : DeltaN.IsInert f.1.unop := hin
  rw [show proj.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
    ComposableArrows.mk₁ (laxFunctor.map f) from nerveMap_app_mk₁ _ f]
  refine (OrderedElements.isCoCartesianEdge_iff _ _).2 ?_
  exact (barMap_toMax_comp _ (hin' 0) x.val).trans
    (congrArg (toMax ∘ ·) ((OrderedElements.isCoCartesianEdge_iff _ f).1 he))

/-- Example. For addition, a chain of bimodules is a family `W` of numbers with
`W i j + W j l ≤ W i l`.  The lax monoidal functor from addition to maximum sends its algebra to
the algebra of the same family, for which `max (W i j) (W j l) ≤ W i l`. -/
theorem deltaAlgMap_orderedAlg {I : Fin 1 → SimplexCategory}
    (W : Fin ((I 0).len + 1) → Fin ((I 0).len + 1) → ℕ)
    (hW : ∀ i j l, i ≤ j → j ≤ l → W i j + W j l ≤ W i l) :
    (deltaAlgMap (NDelta.overProj I) isDeltaAlg_proj).app _
        (deltaAlgVertex (isDeltaAlg_orderedAlg (fun i j => Multiplicative.ofAdd (W i j))
          (fun _ => Nat.zero_le _) hW)) =
      deltaAlgVertex (isDeltaAlg_orderedAlg (fun i j => (⟨W i j⟩ : MaxNat))
        (fun _ => Nat.zero_le _)
        fun i j l hij hjl => (toMax_mul_le _ _).trans (hW i j l hij hjl)) :=
  rfl

/-- Non-example. Over `Δ¹_{/[0]}` an algebra for the maximum is any number `a`, since
`max a a ≤ a`, and an algebra for addition is a number `a` with `a + a ≤ a`.  The algebra `1` for
the maximum is not the image of an algebra for addition. -/
theorem vertex_one_notMem_range :
    deltaAlgVertex (isDeltaAlg_orderedAlg (I := fun _ => ⦋0⦌) (fun _ _ => (⟨1⟩ : MaxNat))
        (fun _ => Nat.zero_le _) fun _ _ _ _ _ => le_rfl) ∉
      Set.range ((deltaAlgMap (NDelta.overProj fun _ => ⦋0⦌) isDeltaAlg_proj).app (op ⦋0⦌)) := by
  rintro ⟨x, hx⟩
  obtain ⟨A, hA, rfl⟩ := exists_deltaAlgVertex_eq x
  obtain ⟨W, h₁, h₂, -, rfl⟩ := exists_eq_orderedAlg A hA
  have h : orderedAlg (fun _ => ⦋0⦌) (fun i j => toMax (W i j)) (fun i => h₁ i)
      (fun i j l hij hjl => (toMax_mul_le _ _).trans (h₂ i j l hij hjl)) =
        orderedAlg (fun _ => ⦋0⦌) (fun _ _ => (⟨1⟩ : MaxNat)) (fun _ => Nat.zero_le _)
          fun _ _ _ _ _ => le_rfl :=
    eq_of_deltaAlgVertex_eq ((deltaAlgMap_vertex hA isDeltaAlg_proj).symm.trans hx)
  have h1 : (W 0 0).toAdd = 1 := congrArg MaxNat.val (eq_of_orderedAlg_eq h (le_refl 0))
  have h2 : (W 0 0).toAdd + (W 0 0).toAdd ≤ (W 0 0).toAdd := h₂ 0 0 0 le_rfl le_rfl
  omega

end LaxAddMax

end Published3.DeltaAlgMapSanity
