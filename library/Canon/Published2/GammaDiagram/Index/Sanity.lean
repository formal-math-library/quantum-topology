import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular
import Canon.Published2.GammaDiagram.Index

/-!
# Tests for the category `Γ × (Δ^op)^n`

Functors from `Γ × (Δ^op)^n` to simplicial sets are the same as functors from `Γ` to `n`-uple
simplicial spaces, and they are equivalent to the simplicial presheaves on `Γ × Δ^{×n}` of the
library, in which the pointed sets are written in another way.  The number of morphisms between
two objects is computed.  Two properties fix the variance of the two factors: for `n > 0` there is
an initial object, `⟨0⟩` with the multi-index `([0], …, [0])`, and no terminal object; and for
`n = 0` there are from `⟨1⟩` objects with any positive number of morphisms.
-/

namespace Published2.GammaDiagram.IndexTest

universe u

open CategoryTheory Limits Opposite Simplicial Published2.GammaDiagram HigherCat

/-! ### Morphisms -/

/-- The maps of finite pointed sets from `⟨m⟩` to `⟨k⟩` are given by the images of the `m`
elements other than the base point. -/
private def gammaHomEquiv (m k : ℕ) :
    (@Quiver.Hom SegalGamma _ m k) ≃ (Fin m → Fin (k + 1)) where
  toFun f i := f.hom.toFun i.succ
  invFun g := InducedCategory.homMk { toFun := Fin.cons 0 g, map_point := rfl }
  left_inv f := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j =>
    Fin.cases f.hom.map_point.symm (fun _ => rfl) j))
  right_inv _ := rfl

/-- The number of morphisms from `(⟨m⟩, K)` to `(⟨k⟩, L)`: there are `(k + 1) ^ m` maps of
pointed sets and, in each of the `n` directions, the monotone maps from `[L i]` to `[K i]`. -/
theorem card_hom {n : ℕ} (m k : ℕ) (K L : Fin n → SimplexCategory) :
    Nat.card (@Quiver.Hom (Index n) _ (m, op K) (k, op L)) =
      (k + 1) ^ m * ∏ i, Nat.card (L i ⟶ K i) := by
  change Nat.card ((@Quiver.Hom SegalGamma _ m k) × (op K ⟶ op L)) = _
  rw [Nat.card_prod, Nat.card_congr (gammaHomEquiv m k), Nat.card_fun, Nat.card_fin, Nat.card_fin,
    Nat.card_congr (opEquiv (op K) (op L)), ← Nat.card_pi]
  rfl

/-- There is an initial object: the pointed set `⟨0⟩` with the multi-index `([0], …, [0])`. -/
theorem hasInitial (n : ℕ) : HasInitial (Index n) := by
  let x : Index n := ((0 : ℕ), op fun _ => ⦋0⦌)
  have h (y : Index n) : Nat.card (x ⟶ y) = 1 := by
    refine (card_hom 0 y.1 (fun _ => ⦋0⦌) y.2.unop).trans ?_
    rw [pow_zero, one_mul]
    exact Finset.prod_eq_one fun i _ => Nat.card_unique
  have h₁ (y : Index n) : Nonempty (x ⟶ y) := (Nat.card_eq_one_iff_unique.1 (h y)).2
  have h₂ (y : Index n) : Subsingleton (x ⟶ y) := (Nat.card_eq_one_iff_unique.1 (h y)).1
  exact hasInitial_of_unique x

/-- For `n > 0` there is no terminal object, as there are at least two maps from `[K 0]` to the
simplex `[1]`, the constant ones. -/
theorem not_hasTerminal (n : ℕ) : ¬ HasTerminal (Index (n + 1)) := by
  intro h
  let x : Index (n + 1) := ((0 : ℕ), op fun _ => ⦋1⦌)
  let f (i : Fin 2) : x ⟶ ⊤_ (Index (n + 1)) :=
    ((gammaHomEquiv 0 _).symm Fin.elim0, Quiver.Hom.op fun j => SimplexCategory.const _ ⦋1⦌ i)
  have hf : f 0 = f 1 := Subsingleton.elim _ _
  have h₀ := congrArg (fun g => (g.2.unop 0).toOrderHom 0) hf
  exact absurd h₀ (by decide : (0 : Fin 2) ≠ 1)

/-- Without simplicial directions there are, from the pointed set `⟨1⟩`, objects with any positive
number of morphisms.  In the opposite category every object fails this: the numbers of morphisms
to `⟨k⟩` are powers of `k + 1`. -/
theorem exists_forall_exists_card : ∃ x : Index 0, ∀ c : ℕ, 0 < c →
    ∃ y : Index 0, Nat.card (x ⟶ y) = c := by
  refine ⟨((1 : ℕ), op Fin.elim0), fun c hc => ⟨((c - 1 : ℕ), op Fin.elim0), ?_⟩⟩
  refine (card_hom 1 (c - 1) Fin.elim0 Fin.elim0).trans ?_
  rw [pow_one, Nat.sub_add_cancel hc]
  simp

/-! ### Diagrams -/

/-- Functors from `Γ` to `n`-uple simplicial spaces are the same as diagrams of simplicial sets on
`Γ × (Δ^op)^n`: the two arguments are taken one after the other or together. -/
theorem isEquivalence_uncurry (n : ℕ) :
    (Functor.uncurry :
      (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) ⥤ (Index n ⥤ SSet.{u})).IsEquivalence :=
  Functor.currying.isEquivalence_functor

/-- The pointed sets `{∗} ⊔ {1, …, m}` rewritten as `{0, …, m}`. -/
private def rewriteFunctor : FinPointed ⥤ SegalGamma where
  obj m := m
  map {m k} f := InducedCategory.homMk
    { toFun := fun j => (finSuccEquiv k).symm (f.hom.toFun (finSuccEquiv m j))
      map_point := congrArg (finSuccEquiv k).symm f.hom.map_point }
  map_id m := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j =>
    (finSuccEquiv m).symm_apply_apply j))
  map_comp {m k l} f g := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j =>
    congrArg (fun y => (finSuccEquiv l).symm (g.hom.toFun y))
      ((finSuccEquiv k).apply_symm_apply (f.hom.toFun (finSuccEquiv m j))).symm))

private instance : rewriteFunctor.IsEquivalence where
  faithful := ⟨fun {m k} f g h => InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by
    have h₁ := congrArg (fun f => f.hom.toFun ((finSuccEquiv m).symm y)) h
    have h₂ := (finSuccEquiv k).symm.injective h₁
    rwa [(finSuccEquiv m).apply_symm_apply] at h₂))⟩
  full := ⟨fun {m k} g => ⟨InducedCategory.homMk
    { toFun := fun y => finSuccEquiv k (g.hom.toFun ((finSuccEquiv m).symm y))
      map_point := congrArg (finSuccEquiv k) g.hom.map_point },
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j =>
      ((finSuccEquiv k).symm_apply_apply _).trans
        (congrArg g.hom.toFun ((finSuccEquiv m).symm_apply_apply j))))⟩⟩
  essSurj := ⟨fun m => ⟨m, ⟨Iso.refl _⟩⟩⟩

/-- The diagrams of simplicial sets on `Γ × (Δ^op)^n` are equivalent to the simplicial presheaves
on `Γ × Δ^{×n}` with the pointed sets `⟨m⟩` written as `{∗} ⊔ {1, …, m}`, and the equivalence keeps
the values. -/
theorem exists_equivalence_gammaMultisimplicialPresheaf (n : ℕ) :
    ∃ e : (Index n ⥤ SSet.{0}) ≌ GammaMultisimplicialPresheaf (Fin n),
      ∀ (X : Index n ⥤ SSet.{0}) (m : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ),
        (e.functor.obj X).obj (m, K) = X.obj (m, K) :=
  ⟨(rewriteFunctor.asEquivalence.prod CategoryTheory.Equivalence.refl).symm.congrLeft,
    fun _ _ _ => rfl⟩

end Published2.GammaDiagram.IndexTest
