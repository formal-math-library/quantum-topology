import Canon.Lemmas.PDG.Fixture
import Canon.Published3.PDG.Prod

/-!
# Tests of the direct sum of two p-DG modules

* A morphism to the direct sum is a pair of morphisms to the two modules, and a morphism from it is
  a pair of morphisms from them.
* The action, the differential and the grading are those of the components.
* Over the field with two elements the sum of a point in degree `0` and a point in degree `1` has
  one element besides zero in each of the two degrees.
-/

namespace Published3.PDG

open CategoryTheory

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ} {L M N : PDG.Mod A}

/-- Property. Two morphisms to `M` and to `N` are the components of exactly one morphism to
`M ⊕ N`. -/
theorem existsUnique_hom_prod (f : L ⟶ M) (g : L ⟶ N) :
    ∃! h : L ⟶ prod M N, ∀ l, h.toLinearMap l = (f.toLinearMap l, g.toLinearMap l) :=
  ⟨⟨f.toLinearMap.prod g.toLinearMap, fun i l hl => ⟨f.map_mem i l hl, g.map_mem i l hl⟩,
    fun l => Prod.ext (f.map_d l) (g.map_d l)⟩, fun _ => rfl,
    fun _ h => PDG.Mod.Hom.ext (LinearMap.ext h)⟩

/-- Property. Two morphisms from `M` and from `N` add up to exactly one morphism from `M ⊕ N`. -/
theorem existsUnique_prod_hom (f : M ⟶ L) (g : N ⟶ L) :
    ∃! h : prod M N ⟶ L, ∀ m n, h.toLinearMap (m, n) = f.toLinearMap m + g.toLinearMap n :=
  ⟨⟨f.toLinearMap.coprod g.toLinearMap, fun i _ hx =>
    add_mem (f.map_mem i _ hx.1) (g.map_mem i _ hx.2), fun x =>
      (congrArg₂ (· + ·) (f.map_d x.1) (g.map_d x.2)).trans (map_add L.d _ _).symm⟩,
    fun _ _ => rfl, fun _ h => PDG.Mod.Hom.ext (LinearMap.ext fun x => h x.1 x.2)⟩

/-- Property. The action, the differential and the grading are those of the components. -/
theorem prod_smul_d (a : A.carrier) (m : M.carrier) (n : N.carrier) (i : ℤ) :
    a • ((m, n) : (prod M N).carrier) = (a • m, a • n) ∧ (prod M N).d (m, n) = (M.d m, N.d n) ∧
      ((m, n) ∈ (prod M N).grading i ↔ m ∈ M.grading i ∧ n ∈ N.grading i) :=
  ⟨rfl, rfl, Iff.rfl⟩

section Fixture

open PDG.Fixture

/-- Value. Over the dual numbers with zero differential let `M` be the dual numbers with the
differential `x ↦ ε x`. In `M ⊕ M` the differential of `(1, 0)` is `(ε, 0)`. -/
theorem prod_twistMod_d :
    (prod twistMod twistMod).d ((1 : D), (0 : D)) = (DualNumber.eps, (0 : D)) :=
  Prod.ext (mul_one _) (mul_zero _)

/-- Example. The complex with a point in degree `0` and a point in degree `1`: the piece of degree
`0` holds the pairs `(a, 0)` and the piece of degree `1` the pairs `(0, b)`. -/
theorem prod_point_shift (a b : K) :
    ((a, b) ∈ (prod pointMod (pointMod.shift 1)).grading 0 ↔ b = 0) ∧
      ((a, b) ∈ (prod pointMod (pointMod.shift 1)).grading 1 ↔ a = 0) := by
  have h0 : pieces (⊤ : Submodule K K) ⊥ (0 - 1) = ⊥ := by simp [pieces]
  have h1 : pieces (⊤ : Submodule K K) ⊥ 1 = ⊥ := by simp [pieces]
  have h2 : b ∈ pieces (⊤ : Submodule K K) ⊥ (1 - 1) := by simp [pieces]
  exact ⟨⟨fun h => (Submodule.mem_bot K).1 (h0.le h.2), fun h => ⟨Submodule.mem_top, h0.ge (by
    rw [h]; exact zero_mem _)⟩⟩, ⟨fun h => (Submodule.mem_bot K).1 (h1.le h.1), fun h => ⟨h1.ge (by
    rw [h]; exact zero_mem _), h2⟩⟩⟩

end Fixture

end Published3.PDG
