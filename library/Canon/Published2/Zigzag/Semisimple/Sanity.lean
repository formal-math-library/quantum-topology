import Canon.Published2.Zigzag.Semisimple
import Canon.Zigzag.ModuleCat.Sanity
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tests for the semisimple quotient of the zigzag algebra

The quotient map on the basis, its kernel, which is the Jacobson radical, and the algebra maps
that factor through it; the submodules of `k^m`, its simple lines and the maps out of it; the simple
module at each vertex and its place in their sum.
-/

namespace Published2.Zigzag.Sanity

open CategoryTheory ZigzagAlgebra

universe u v

section CommRing

variable {k : Type u} [CommRing k] {m : ℕ}

/-- The idempotents go to the standard basis, the arrows and the loops to zero. -/
theorem augmentation_basis (i : Fin m) (p : ZigzagArrow m) :
    augmentation k m (e i) = Pi.single i 1 ∧ augmentation k m (path p) = 0 ∧
      augmentation k m (X i) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The quotient map is surjective. -/
theorem augmentation_surjective : Function.Surjective (augmentation k m) :=
  fun x => ⟨⟨x, 0, 0⟩, rfl⟩

/-- The kernel is the part of positive degree. -/
theorem augmentation_eq_zero_iff (a : ZigzagAlgebra k m) :
    augmentation k m a = 0 ↔ a ∈ grading k m 1 ⊔ grading k m 2 := by
  rw [Submodule.mem_sup]
  constructor
  · intro (h : a.idem = 0)
    exact ⟨⟨0, a.arrow, 0⟩, ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩, ⟨0, 0, a.loop⟩,
      ⟨fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩, ZigzagAlgebra.ext (by simp [h])
        (by simp) (by simp)⟩
  · rintro ⟨b, hb, c, hc, rfl⟩
    change b.idem + c.idem = 0
    rw [hb.1 (by decide), hc.1 (by decide), add_zero]

/-- An element without idempotents has cube zero. -/
theorem pow_three_eq_zero {a : ZigzagAlgebra k m} (h : a.idem = 0) : a ^ 3 = 0 := by
  have h2 : (a * a).arrow = 0 := funext fun p => by simp [h]
  rw [pow_succ, pow_two]
  refine ZigzagAlgebra.ext ?_ (funext fun p => ?_) (funext fun i => ?_)
  · simp [h]
  · simp [h]
  · have h3 : ∀ j, (a * a).arrowAt i j = 0 := fun j => by simp [arrowAt, h]
    rw [mul_loop]
    simp only [h3, h, mul_idem]
    simp

/-- Every map to a commutative algebra without nilpotent elements factors in one way through the
quotient map. -/
theorem existsUnique_comp_augmentation (B : Type v) [CommRing B] [Algebra k B] [IsReduced B]
    (f : ZigzagAlgebra k m →ₐ[k] B) :
    ∃! g : (Fin m → k) →ₐ[k] B, f = g.comp (augmentation k m) := by
  have hmul : ∀ x y : Fin m → k, (⟨x * y, 0, 0⟩ : ZigzagAlgebra k m) = ⟨x, 0, 0⟩ * ⟨y, 0, 0⟩ :=
    fun x y => by ext <;> simp [arrowAt]
  let s : (Fin m → k) →ₗ[k] ZigzagAlgebra k m :=
    { toFun := fun x => ⟨x, 0, 0⟩
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  refine ⟨AlgHom.ofLinearMap (f.toLinearMap ∘ₗ s) (map_one f) fun x y => ?_, ?_, ?_⟩
  · exact (congrArg f (hmul x y)).trans (map_mul f _ _)
  · refine AlgHom.ext fun a => ?_
    change f a = f ⟨a.idem, 0, 0⟩
    rw [← sub_eq_zero, ← map_sub]
    refine IsReduced.eq_zero _ ⟨3, ?_⟩
    rw [← map_pow, pow_three_eq_zero, map_zero]
    have h : (a - ⟨a.idem, 0, 0⟩ + ⟨a.idem, 0, 0⟩ : ZigzagAlgebra k m).idem = a.idem := by
      rw [sub_add_cancel]
    exact add_eq_right.1 h
  · rintro g rfl
    exact AlgHom.ext fun x => rfl

end CommRing

section Field

variable {k : Type u} [Field k] {m : ℕ}

/-- Over a field the kernel is the Jacobson radical. -/
theorem ker_augmentation : RingHom.ker (augmentation k m) = Ideal.jacobson ⊥ := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_jacobson_iff]
  constructor
  · intro (h : a.idem = 0) y
    refine ⟨1 - y * a + (y * a) ^ 2, ?_⟩
    have h3 : (y * a) ^ 3 = 0 := pow_three_eq_zero (by simp [h])
    rw [Ideal.mem_bot, mul_assoc]
    calc (1 - y * a + (y * a) ^ 2) * (y * a) + (1 - y * a + (y * a) ^ 2) - 1 = (y * a) ^ 3 := by
          noncomm_ring
      _ = 0 := h3
  · intro h
    funext i
    by_contra hi
    obtain ⟨z, hz⟩ := h (algebraMap k _ (-(a.idem i)⁻¹))
    replace hi : a.idem i ≠ 0 := hi
    have hz' := congrFun (congrArg (augmentation k m) (Ideal.mem_bot.1 hz)) i
    rw [map_sub, map_add, map_mul, map_mul, map_one, map_zero, AlgHom.commutes] at hz'
    change augmentation k m z i * -(a.idem i)⁻¹ * a.idem i + augmentation k m z i - 1 = 0 at hz'
    rw [mul_assoc, neg_mul, inv_mul_cancel₀ hi] at hz'
    simp at hz'

attribute [local instance] augmentationModule

/-- The action on the coordinates. -/
theorem smul_apply (a : ZigzagAlgebra k m) (x : Fin m → k) (i : Fin m) :
    (a • x) i = a.idem i * x i :=
  rfl

/-- A submodule of `k^m` consists of the vectors with support in some set of vertices. -/
theorem exists_set_mem_iff (N : Submodule (ZigzagAlgebra k m) (Fin m → k)) :
    ∃ s : Set (Fin m), ∀ x, x ∈ N ↔ ∀ i, x i ≠ 0 → i ∈ s := by
  refine ⟨{i | ∃ y ∈ N, y i ≠ 0}, fun x => ⟨fun hx i hi => ⟨x, hx, hi⟩, fun h => ?_⟩⟩
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ => ?_
  by_cases hi : x i = 0
  · rw [hi, Pi.single_zero]
    exact zero_mem _
  · obtain ⟨y, hy, hyi⟩ := h i hi
    have h' := N.smul_mem (⟨Pi.single i (x i / y i), 0, 0⟩ : ZigzagAlgebra k m) hy
    convert h' using 1
    funext j
    rw [smul_apply]
    by_cases hj : j = i
    · subst hj
      simp [div_mul_cancel₀ _ hyi]
    · simp [hj]

/-- The line at the vertex `i`, the vectors that vanish at the other vertices. -/
def line (i : Fin m) : Submodule (ZigzagAlgebra k m) (Fin m → k) where
  carrier := {x | ∀ j, j ≠ i → x j = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy j hj := by rw [Pi.add_apply, hx j hj, hy j hj, add_zero]
  smul_mem' a x hx j hj := by rw [smul_apply, hx j hj, mul_zero]

/-- The lines are simple modules. -/
theorem isSimpleModule_line (i : Fin m) :
    IsSimpleModule (ZigzagAlgebra k m) (line (k := k) i) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2
    ⟨⟨⟨0, ⟨Pi.single i 1, fun j hj => by simp [hj]⟩, fun h => ?_⟩⟩, fun x hx y => ?_⟩
  · simpa using congrFun (congrArg Subtype.val h) i
  · have hi : x.1 i ≠ 0 := fun h => hx (Subtype.ext (funext fun j => by
      by_cases hj : j = i
      · exact hj ▸ h
      · exact x.2 j hj))
    refine ⟨⟨y.1 / x.1, 0, 0⟩, Subtype.ext (funext fun j => ?_)⟩
    by_cases hj : j = i
    · subst hj
      exact div_mul_cancel₀ _ hi
    · exact (mul_eq_zero_of_right _ (x.2 j hj)).trans (y.2 j hj).symm

/-- The module is the direct sum of the lines. -/
theorem isInternal_line : DirectSum.IsInternal (line (k := k) (m := m)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · refine fun i => Submodule.disjoint_def.2 fun x hx hx' => funext fun j => ?_
    by_cases hj : j = i
    · subst hj
      have hle : ⨆ l, ⨆ (_ : l ≠ j), line (k := k) l ≤
          ({ carrier := {y | y j = 0}
             zero_mem' := rfl
             add_mem' := fun {y z} (hy : y j = 0) (hz : z j = 0) => by
              change y j + z j = 0
              rw [hy, hz, add_zero]
             smul_mem' := fun a y (hy : y j = 0) => by
              change a.idem j * y j = 0
              rw [hy, mul_zero] } : Submodule (ZigzagAlgebra k m) (Fin m → k)) :=
        iSup₂_le fun l hl y hy => hy j hl.symm
      exact hle hx'
    · exact hx j hj
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← Finset.univ_sum_single x]
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i fun j hj => by simp [hj]

/-- Lines at different vertices are not isomorphic. -/
theorem isEmpty_linearEquiv_line {i j : Fin m} (h : i ≠ j) :
    IsEmpty (line (k := k) i ≃ₗ[ZigzagAlgebra k m] line (k := k) j) := by
  refine ⟨fun f => ?_⟩
  let x : line (k := k) i := ⟨Pi.single i 1, fun l hl => by simp [hl]⟩
  have hx : (e i : ZigzagAlgebra k m) • x = x := Subtype.ext (funext fun l => by
    change (Pi.single i 1 : Fin m → k) l * (Pi.single i 1 : Fin m → k) l =
      (Pi.single i 1 : Fin m → k) l
    by_cases hl : l = i <;> simp [hl])
  have hfx : f x = 0 := by
    rw [← hx, map_smul]
    refine Subtype.ext (funext fun l => ?_)
    change (Pi.single i 1 : Fin m → k) l * (f x).1 l = 0
    by_cases hl : l = i
    · rw [(f x).2 l (hl ▸ h), mul_zero]
    · simp [hl]
  have hx0 : x = 0 := f.map_eq_zero_iff.1 hfx
  simpa [x] using congrFun (congrArg Subtype.val hx0) i

/-- The entries of an element of the direct sum of the simple modules. -/
noncomputable def entries : (simpleSum k m).obj ≃+ (Fin m → k) :=
  AddEquiv.refl _

/-- The algebra acts on the entries through the quotient map. -/
theorem entries_smul (a : ZigzagAlgebra k m) (x : (simpleSum k m).obj) :
    entries (a • x) = augmentation k m a * entries x :=
  rfl

/-- The graded module lies in degree zero. -/
theorem mem_deg_simpleSum (n : ℤ) (x : (simpleSum k m).obj) :
    x ∈ (simpleSum k m).obj.deg n ↔ n = 0 ∨ x = 0 := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ => Or.inl rfl, fun _ => GradedModule.mem_concentratedAt_self 0 _⟩
  · exact (GradedModule.mem_concentratedAt_of_ne hn).trans (by simp [hn])

/-- An endomorphism multiplies each entry by a scalar: the summands are pairwise different and have
only scalar endomorphisms. -/
theorem existsUnique_entries_eq_mul (f : simpleSum k m ⟶ simpleSum k m) :
    ∃! c : Fin m → k, ∀ x, entries (f.hom.1 x) = c * entries x := by
  refine ⟨entries (f.hom.1 (entries.symm 1)), fun x => ?_, fun c hc => ?_⟩
  · have hx : x = (⟨entries x, 0, 0⟩ : ZigzagAlgebra k m) • entries.symm 1 :=
      entries.injective (mul_one (entries x)).symm
    conv_lhs => rw [hx, map_smul, entries_smul]
    exact mul_comm _ _
  · have h := hc (entries.symm 1)
    rw [AddEquiv.apply_symm_apply, mul_one] at h
    exact h.symm

/-- The coordinate on the simple module at `i`. -/
noncomputable def coordinate (i : Fin m) : (simpleModule k i).obj ≃+ k :=
  AddEquiv.refl _

/-- On the simple module at `i` the idempotent `e_i` acts as the identity, and the other
idempotents, the arrows and the loops act as zero. -/
theorem coordinate_smul (i j : Fin m) (p : ZigzagArrow m) (x : (simpleModule k i).obj) :
    coordinate i ((e j : ZigzagAlgebra k m) • x) = (if i = j then coordinate i x else 0) ∧
      coordinate i ((path p : ZigzagAlgebra k m) • x) = 0 ∧
      coordinate i ((X j : ZigzagAlgebra k m) • x) = 0 := by
  refine ⟨?_, zero_mul _, zero_mul _⟩
  change (Pi.single j 1 : Fin m → k) i * coordinate i x = _
  rw [Pi.single_apply, ite_mul, one_mul, zero_mul]

/-- It lies in degree zero. -/
theorem mem_deg_simpleModule (i : Fin m) (n : ℤ) (x : (simpleModule k i).obj) :
    x ∈ (simpleModule k i).obj.deg n ↔ n = 0 ∨ x = 0 := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun _ => Or.inl rfl, fun _ => GradedModule.mem_concentratedAt_self 0 _⟩
  · exact (GradedModule.mem_concentratedAt_of_ne hn).trans (by simp [hn])

/-- It is simple. -/
theorem isSimpleModule_simpleModule (i : Fin m) :
    IsSimpleModule (ZigzagAlgebra k m) (simpleModule k i).obj := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.2
    ⟨⟨⟨0, (coordinate i).symm 1, fun h => ?_⟩⟩, fun x hx y => ?_⟩
  · exact one_ne_zero ((coordinate i).symm.injective (h.symm.trans (map_zero _).symm))
  · refine ⟨⟨fun _ => coordinate i y / coordinate i x, 0, 0⟩, (coordinate i).injective ?_⟩
    exact div_mul_cancel₀ _ fun h => hx ((coordinate i).injective (h.trans (map_zero _).symm))

/-- Each of the simple modules is included in their sum, at its vertex. -/
theorem exists_inclusion (i : Fin m) : ∃ f : simpleModule k i ⟶ simpleSum k m,
    ∀ x, entries (f.hom.1 x) = Pi.single i (coordinate i x) := by
  let g : (simpleModule k i).obj →ₗ[ZigzagAlgebra k m] (simpleSum k m).obj :=
    { toFun := fun x => entries.symm (Pi.single i (coordinate i x))
      map_add' := fun x y => by rw [map_add, Pi.single_add, map_add]
      map_smul' := fun a x => entries.injective (funext fun j => by
        change (Pi.single i (a.idem i * coordinate i x) : Fin m → k) j =
          a.idem j * (Pi.single i (coordinate i x) : Fin m → k) j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]) }
  refine ⟨ObjectProperty.homMk (GradedModuleCatB.ofLinearMap g fun n x hx => ?_), fun x => rfl⟩
  rcases (mem_deg_simpleModule i n x).1 hx with hn | rfl
  · exact (mem_deg_simpleSum n _).2 (.inl hn)
  · rw [map_zero]
    exact zero_mem _

/-- Every nonzero module has a nonzero map from a shift of the direct sum: up to shifts there are
no other simple modules. -/
theorem exists_hom_ne_zero (M : ModuleCat k m) (hM : Nontrivial M.obj) :
    ∃ (d : ℤ) (f : (simpleSum k m).obj.shift d ⟶ M.obj), f ≠ 0 := by
  obtain ⟨j, d, x, hx0, hx, hax⟩ := ZigzagAlgebra.Sanity.exists_simple_submodule M hM
  let g : (simpleSum k m).obj →ₗ[ZigzagAlgebra k m] M.obj :=
    { toFun := fun v => algebraMap k (ZigzagAlgebra k m) (entries v j) • x
      map_add' := fun v w => by rw [map_add, Pi.add_apply, map_add, add_smul]
      map_smul' := fun a v => by
        have h : a • x = algebraMap k (ZigzagAlgebra k m) (a.idem j) • x := hax a
        change algebraMap k (ZigzagAlgebra k m) (a.idem j * entries v j) • x =
          a • algebraMap k (ZigzagAlgebra k m) (entries v j) • x
        rw [mul_comm, map_mul, mul_smul, ← h, smul_smul, smul_smul, Algebra.commutes] }
  refine ⟨d, GradedModuleCatB.ofLinearMap (M := (simpleSum k m).obj.shift d) g fun n v hv => ?_,
    fun h => hx0 ?_⟩
  · rcases (mem_deg_simpleSum (n - d) v).1 hv with hn | rfl
    · obtain rfl : n = d := sub_eq_zero.1 hn
      have h := M.obj.smul_mem
        (SetLike.algebraMap_mem_graded (grading k m) (entries v j)) hx
      rwa [zero_add] at h
    · have h0 : g 0 = 0 := map_zero g
      exact h0 ▸ zero_mem _
  · have h1 : g (entries.symm 1) = 0 := congrArg (fun f => f.1 (entries.symm 1)) h
    have h2 : g (entries.symm 1) = algebraMap k (ZigzagAlgebra k m) 1 • x := rfl
    rwa [h2, map_one, one_smul] at h1

end Field

end Published2.Zigzag.Sanity
