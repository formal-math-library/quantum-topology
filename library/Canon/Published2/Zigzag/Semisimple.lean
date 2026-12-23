import Canon.Lemmas.GradedModule.Concentrated
import Canon.Zigzag.ModuleCat
import Mathlib.Algebra.Algebra.Pi

/-!
# The semisimple quotient of the zigzag algebra

The zigzag algebra `A_m` of the chain has one simple module `S_i` for each vertex `i`: a line on
which `e_i` is the identity and every other basis element is zero. Together these characters form
the quotient map `A_m → k^m` by the arrows and the loops, and `k^m` is the direct sum of the `S_i`.

## Main definitions

* `Published2.Zigzag.augmentation`: the quotient map `A_m → k^m`.
* `Published2.Zigzag.augmentationModule`: the action of `A_m` on `k^m` through the quotient map.
* `Published2.Zigzag.simpleModule k i`: the simple graded module `S_i`.
* `Published2.Zigzag.simpleSum`: `k^m` as a graded module in degree zero.
-/

universe u

noncomputable section

namespace Published2.Zigzag

/-- The quotient map of the zigzag algebra by the arrows and the loops: an element goes to its
coordinates on the idempotents, so the entry at a vertex `i` is the scalar by which the element
acts on the simple module `S_i`.

See more: khovanov-seidel-quivers-floer-cohomology p.11
See more: khovanov-functor-valued-tangles p.69
See more: standard notion (the semisimple quotient of a basic algebra by its radical)
Convention: the zigzag algebra of the chain, over any commutative ring; the entry at `i` is the action on the page's module at `i`. -/
def augmentation (k : Type u) [CommRing k] (m : ℕ) : ZigzagAlgebra k m →ₐ[k] (Fin m → k) where
  toFun a := a.idem
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ZigzagAlgebra.smul_idem,
      ZigzagAlgebra.one_idem]

/-- The module structure of `k^m` over the zigzag algebra through the quotient map: an element
multiplies the entry at a vertex `i` by its coordinate on `e_i`.

See more: khovanov-seidel-quivers-floer-cohomology p.11
See more: khovanov-functor-valued-tangles p.69
See more: standard notion (the semisimple quotient of a basic algebra by its radical)
Convention: the direct sum of the page's simple modules, for the zigzag algebra of the chain. -/
@[implicit_reducible]
def augmentationModule (k : Type u) [CommRing k] (m : ℕ) :
    Module (ZigzagAlgebra k m) (Fin m → k) :=
  Module.compHom (Fin m → k) (augmentation k m).toRingHom

variable {k : Type u} [Field k] {m : ℕ}

private theorem exists_augmentation_eq (x : Fin m → k) : ∃ a, augmentation k m a = x :=
  ⟨⟨x, 0, 0⟩, rfl⟩

private theorem augmentation_eq_zero {a : ZigzagAlgebra k m} (h : a.idem = 0) :
    augmentation k m a = 0 :=
  h

/-- A module on which all arrows and loops act as zero, as a graded module in degree zero. -/
private def inDegreeZero (V : Type u) [AddCommGroup V] [Module (ZigzagAlgebra k m) V]
    [Module.Finite (ZigzagAlgebra k m) V]
    (h : ∀ (a : ZigzagAlgebra k m) (x : V), a.idem = 0 → a • x = 0) :
    ZigzagAlgebra.ModuleCat k m where
  obj :=
    { carrier := V
      deg := GradedModule.concentratedAt V 0
      isInternal := GradedModule.isInternal_concentratedAt 0
      smul_mem := fun {i j a x} ha hx => by
        by_cases hj : j = 0
        · by_cases hi : i = 0
          · subst hi hj
            exact GradedModule.mem_concentratedAt_self 0 _
          · rw [h a x ((ZigzagAlgebra.mem_grading.1 ha).1 hi)]
            exact zero_mem _
        · rw [(GradedModule.mem_concentratedAt_of_ne hj).1 hx, smul_zero]
          exact zero_mem _ }
  property := ‹_›

variable (k) in
/-- The **simple module** `S_i` over the zigzag algebra at a vertex `i`: a line in degree zero on
which `e_i` acts as the identity and all other paths act as zero.

See more: khovanov-seidel-quivers-floer-cohomology p.11
See more: khovanov-functor-valued-tangles p.69
Convention: over a field, for the zigzag algebra of the chain. -/
def simpleModule (i : Fin m) : ZigzagAlgebra.ModuleCat k m :=
  letI : Module (ZigzagAlgebra k m) k :=
    Module.compHom k ((Pi.evalRingHom (fun _ => k) i).comp (augmentation k m).toRingHom)
  haveI : Module.Finite (ZigzagAlgebra k m) k :=
    ⟨⟨{1}, eq_top_iff.2 fun x _ => by
      rw [Finset.coe_singleton]
      obtain ⟨a, ha⟩ := exists_augmentation_eq fun _ : Fin m => x
      exact Submodule.mem_span_singleton.2 ⟨a, (mul_one _).trans (congrFun ha i)⟩⟩⟩
  inDegreeZero k fun a x ha => by
    change augmentation k m a i * x = 0
    rw [augmentation_eq_zero ha, Pi.zero_apply, zero_mul]

variable (k m) in
/-- The direct sum of the simple modules `S_i` over the zigzag algebra, one for each vertex: the
space `k^m` in degree zero, with the action through the quotient map.

See more: khovanov-seidel-quivers-floer-cohomology p.11
See more: khovanov-functor-valued-tangles p.69
Convention: over a field, for the zigzag algebra of the chain. -/
def simpleSum : ZigzagAlgebra.ModuleCat k m :=
  letI := augmentationModule k m
  haveI : Module.Finite (ZigzagAlgebra k m) (Fin m → k) :=
    ⟨⟨{1}, eq_top_iff.2 fun x _ => by
      rw [Finset.coe_singleton]
      obtain ⟨a, ha⟩ := exists_augmentation_eq x
      exact Submodule.mem_span_singleton.2 ⟨a, (mul_one _).trans ha⟩⟩⟩
  inDegreeZero (Fin m → k) fun a x ha => by
    change augmentation k m a * x = 0
    rw [augmentation_eq_zero ha, zero_mul]

end Published2.Zigzag
