/-
Tests for the group of a punctured surface.
-/
import Canon.Published2.PuncturedSurfaceGroup
import Canon.Surface.StandardGenerators

/-!
# Tests for the group of a punctured surface

The generators present the group as the standard loops of a surface do.  With a puncture the group
is free on all generators but the last loop.
-/

namespace Published2.PuncturedSurfaceGroupSanity

open PuncturedSurfaceGroup
open scoped commutatorElement

variable {g n : ℕ} {G : Type*} [Group G]

/-- The numbering of the generators by a sum of finite types. -/
private def sumEquiv (g n : ℕ) : (Fin g ⊕ Fin g) ⊕ Fin n ≃ Generator g n where
  toFun := Sum.elim (Sum.elim .a .b) .p
  invFun
    | .a i => .inl (.inl i)
    | .b i => .inl (.inr i)
    | .p j => .inr j
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- Value. There are `2 g + n` generators. -/
theorem card_generator (g n : ℕ) : Nat.card (Generator g n) = 2 * g + n := by
  rw [← Nat.card_congr (sumEquiv g n)]
  simp [two_mul]

/-- Property. A homomorphism carries the relator at `x` to the relator at the images. -/
theorem map_relator {H : Type*} [Group H] (f : G →* H) (x : Generator g n → G) :
    f (relator x) = relator fun s => f (x s) := by
  simp only [relator, map_mul, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement]

/-- Property. The relator of a surface with one puncture more is that of the other generators, times
the last loop. -/
theorem relator_succ (x : Generator g (n + 1) → G) (y : Generator g n → G)
    (ha : ∀ i, y (.a i) = x (.a i)) (hb : ∀ i, y (.b i) = x (.b i))
    (hp : ∀ j, y (.p j) = x (.p j.castSucc)) : relator x = relator y * x (.p (Fin.last n)) := by
  simp only [relator, ha, hb, hp, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, mul_assoc]

/-- Value. The relator of the once-punctured torus. -/
theorem relator_torus (x : Generator 1 1 → G) :
    relator x = x (.a 0) * x (.b 0) * (x (.a 0))⁻¹ * (x (.b 0))⁻¹ * x (.p 0) := by
  simp [relator, commutatorElement_def]

/-- Property. The generators satisfy the relation. -/
theorem relator_of : relator (fun s => (PresentedGroup.of s : PuncturedSurfaceGroup g n)) = 1 := by
  have h := map_relator (PresentedGroup.mk {relator (g := g) (n := n) FreeGroup.of}) FreeGroup.of
  rw [PresentedGroup.one_of_mem (Set.mem_singleton _)] at h
  exact h.symm

/-- Property. Elements of a group that satisfy the relation are the values of a homomorphism. -/
theorem exists_hom (x : Generator g n → G) (h : relator x = 1) :
    ∃ ρ : PuncturedSurfaceGroup g n →* G, ∀ s, ρ (.of s) = x s :=
  ⟨PresentedGroup.toGroup (f := x) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, map_relator]
    simpa using h, fun _ => PresentedGroup.toGroup.of _⟩

/-- Link. The loops `aᵢ`, `bᵢ`, `p_j` present the group in the sense in which the standard
generators of the fundamental group of a surface do. -/
theorem isPresentedBySurfaceRelation :
    Surface.IsPresentedBySurfaceRelation
      (fun i => (PresentedGroup.of (.a i) : PuncturedSurfaceGroup g n))
      (fun i => PresentedGroup.of (.b i)) (fun j => PresentedGroup.of (.p j)) := by
  have h : FreeGroup.lift (Sum.elim (Sum.elim
      (fun i => (PresentedGroup.of (.a i) : PuncturedSurfaceGroup g n))
      (fun i => PresentedGroup.of (.b i))) (fun j => PresentedGroup.of (.p j))) =
      (PresentedGroup.mk _).comp (FreeGroup.freeGroupCongr (sumEquiv g n)).toMonoidHom := by
    ext s
    rcases s with (_ | _) | _ <;> simp [sumEquiv, PresentedGroup.of]
  refine ⟨?_, ?_⟩
  · rw [h]
    exact (PresentedGroup.mk_surjective _).comp (MulEquiv.surjective _)
  · have h₁ : (PresentedGroup.mk {relator (g := g) (n := n) FreeGroup.of}).ker =
        Subgroup.normalClosure {relator (g := g) (n := n) FreeGroup.of} := QuotientGroup.ker_mk' _
    rw [h, ← MonoidHom.comap_ker, h₁, MulEquiv.toMonoidHom_eq_coe,
      Subgroup.comap_equiv_eq_map_symm, Subgroup.map_normalClosure _ _ (MulEquiv.surjective _),
      Set.image_singleton]
    congr 2
    refine (map_relator _ _).trans ?_
    simp [relator, sumEquiv]

/-- Property. With a puncture, the group is free on all generators but the last loop, which is the
inverse of the relator of the others. -/
theorem exists_mulEquiv_freeGroup (g n : ℕ) :
    ∃ e : PuncturedSurfaceGroup g (n + 1) ≃* FreeGroup (Generator g n),
      (∀ i, e (.of (.a i)) = .of (.a i)) ∧ (∀ i, e (.of (.b i)) = .of (.b i)) ∧
        (∀ j : Fin n, e (.of (.p j.castSucc)) = .of (.p j)) ∧
          e (.of (.p (Fin.last n))) = (relator FreeGroup.of)⁻¹ := by
  let x : Generator g (n + 1) → FreeGroup (Generator g n)
    | .a i => .of (.a i)
    | .b i => .of (.b i)
    | .p j => Fin.snoc (α := fun _ => FreeGroup (Generator g n)) (fun j => .of (.p j))
        (relator FreeGroup.of)⁻¹ j
  have hx : relator x = 1 := by
    rw [relator_succ x FreeGroup.of (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [x])]
    simp [x]
  obtain ⟨f, hf⟩ := exists_hom x hx
  let y : Generator g n → PuncturedSurfaceGroup g (n + 1)
    | .a i => .of (.a i)
    | .b i => .of (.b i)
    | .p j => .of (.p j.castSucc)
  have hy : relator y = (PresentedGroup.of (.p (Fin.last n)))⁻¹ := eq_inv_of_mul_eq_one_left
    ((relator_succ _ y (fun _ => rfl) (fun _ => rfl) fun _ => rfl).symm.trans relator_of)
  refine ⟨MonoidHom.toMulEquiv f (FreeGroup.lift y) ?_ ?_, ?_, ?_, ?_, ?_⟩
  · refine PresentedGroup.ext fun s => ?_
    rcases s with i | i | j
    · simp [hf, x, y]
    · simp [hf, x, y]
    · cases j using Fin.lastCases
      · simp [hf, x, map_relator, hy]
      · simp [hf, x, y]
  · refine FreeGroup.ext_hom _ _ fun s => ?_
    rcases s with i | i | j <;> simp [hf, x, y]
  all_goals first | intro i; simp [hf, x] | simp [hf, x]

/-- Example. The group of the sphere with one puncture is trivial. -/
theorem subsingleton_sphere : Subsingleton (PuncturedSurfaceGroup 0 1) := by
  obtain ⟨e, -⟩ := exists_mulEquiv_freeGroup 0 0
  have : IsEmpty (Generator 0 0) := ⟨fun
    | .a i => i.elim0
    | .b i => i.elim0
    | .p i => i.elim0⟩
  exact e.toEquiv.subsingleton

end Published2.PuncturedSurfaceGroupSanity
