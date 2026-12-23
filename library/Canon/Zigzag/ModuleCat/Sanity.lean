import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.Zigzag.Exactness
import Canon.Lemmas.Zigzag.KrullSchmidt
import Canon.Zigzag.Algebra.Sanity
import Canon.Zigzag.ModuleCat

/-!
# Tests for the category of finitely generated graded modules over the zigzag algebra

The regular module and the modules on which the algebra acts through one vertex; the degrees
under the action, the relation between arrows and loops in the regular module, the morphisms
out of it; Krull–Schmidt decompositions, grading shifts and the simple module inside every
nonzero module.
-/

namespace ZigzagAlgebra.Sanity

universe u

open CategoryTheory Limits

attribute [local instance] scalarModule
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable {k : Type u} [Field k] {m : ℕ}

/-- The action through the vertex `i`. -/
def vertexHom (i : Fin m) : ZigzagAlgebra k m →+* k where
  toFun a := a.idem i
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A vector space in degree zero with the algebra acting through the vertex `i`; for `k` itself
this is the simple module at `i`. -/
def vertexModule (i : Fin m) (V : Type u) [AddCommGroup V] [Module k V] :
    GradedModuleCatB (grading k m) :=
  letI : Module (ZigzagAlgebra k m) V := Module.compHom V (vertexHom i)
  { carrier := V
    deg := GradedModule.concentratedAt V 0
    isInternal := GradedModule.isInternal_concentratedAt 0
    smul_mem := fun {r n a x} ha hx => by
      by_cases hn : n = 0
      · by_cases hr : r = 0
        · subst hn hr
          exact GradedModule.mem_concentratedAt_self 0 _
        · have : a • x = (0 : V) := by
            change a.idem i • x = 0
            rw [(mem_grading.1 ha).1 hr]
            exact zero_smul k x
          rw [this]
          exact zero_mem _
      · rw [(GradedModule.mem_concentratedAt_of_ne hn).1 hx, smul_zero]
        exact zero_mem _ }

/-- An element of the simple module at a vertex, as a scalar. -/
def vertexVal {i : Fin m} (x : vertexModule (k := k) i k) : k := x

/-- The action on a simple module. -/
theorem smul_vertexModule (i : Fin m) (a : ZigzagAlgebra k m) (x : vertexModule (k := k) i k) :
    vertexVal (a • x) = a.idem i * vertexVal x :=
  rfl

/-- The simple module at a vertex is finitely generated. -/
theorem finiteModules_vertexModule (i : Fin m) : finiteModules k m (vertexModule i k) := by
  let one : vertexModule (k := k) i k := (1 : k)
  refine ⟨⟨{one}, eq_top_iff.2 fun x _ => ?_⟩⟩
  rw [Finset.coe_singleton, Submodule.mem_span_singleton]
  refine ⟨algebraMap k (ZigzagAlgebra k m) (vertexVal x), ?_⟩
  change (algebraMap k (ZigzagAlgebra k m) (vertexVal x)).idem i * (1 : k) = vertexVal x
  simp [Algebra.algebraMap_eq_smul_one]

/-- The regular module is finitely generated. -/
theorem finiteModules_regular :
    finiteModules k m (GradedModuleCatB.regular (grading k m)) :=
  GradedModuleCatB.isFGProjective_regular.1

/-- A vertex module of infinite dimension is not finitely generated. -/
theorem not_finiteModules_vertexModule (i : Fin m) :
    ¬ finiteModules k m (vertexModule i (ℕ →₀ k)) := by
  intro h
  have h' : Module.Finite (ZigzagAlgebra k m) (vertexModule (k := k) i (ℕ →₀ k)) := h
  obtain ⟨s, hs⟩ := h'.fg_top
  let t : Finset (ℕ →₀ k) := s
  have : Module.Finite k (ℕ →₀ k) := ⟨⟨t, eq_top_iff.2 fun x _ => by
    have hx : (show vertexModule (k := k) i (ℕ →₀ k) from x) ∈
        Submodule.span (ZigzagAlgebra k m) (s : Set (vertexModule (k := k) i (ℕ →₀ k))) :=
      hs ▸ Submodule.mem_top
    refine Submodule.span_induction (R := ZigzagAlgebra k m)
      (s := (s : Set (vertexModule (k := k) i (ℕ →₀ k))))
      (p := fun y _ => (show ℕ →₀ k from y) ∈ Submodule.span k (t : Set (ℕ →₀ k)))
      (fun y hy => Submodule.subset_span hy) (zero_mem _) (fun y z _ _ hy hz => add_mem hy hz)
      (fun (a : ZigzagAlgebra k m) y _ hy => Submodule.smul_mem _ (a.idem i) hy) hx⟩⟩
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := ℕ))
  exact not_finite ℕ

/-- Some graded module is not finitely generated. -/
theorem exists_not_finiteModules (i : Fin m) :
    ∃ M : GradedModuleCatB (grading k m), ¬ finiteModules k m M ∧
      ∀ x : M, (e i : ZigzagAlgebra k m) • x = x := by
  refine ⟨vertexModule i (ℕ →₀ k), not_finiteModules_vertexModule i, fun (x : ℕ →₀ k) => ?_⟩
  change (e i : ZigzagAlgebra k m).idem i • x = x
  simp [e]

/-- The objects of the category are the finitely generated modules. -/
theorem finite_moduleCat (M : ModuleCat k m) : Module.Finite (ZigzagAlgebra k m) M.obj :=
  M.2

/-- The morphisms between two objects form a finite-dimensional space over the ground field. -/
theorem finite_hom_moduleCat (M N : ModuleCat k m) : Module.Finite k (M ⟶ N) :=
  finite_moduleCat_hom M N

/-- **Krull–Schmidt.** Every object is a finite direct sum of objects with local endomorphism
rings. -/
theorem exists_iso_biproduct_isLocalRing_end (M : ModuleCat k m) :
    ∃ (n : ℕ) (S : Fin n → ModuleCat k m),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (M ≅ ⨁ S) :=
  ZigzagAlgebra.exists_iso_biproduct_isLocalRing_end M

/-- **Krull–Schmidt.** The summands with local endomorphism rings are unique up to order and
isomorphism. -/
theorem exists_equiv_of_iso_biproduct {n n' : ℕ} (S : Fin n → ModuleCat k m)
    (T : Fin n' → ModuleCat k m) (hS : ∀ i, IsLocalRing (End (S i)))
    (hT : ∀ j, IsLocalRing (End (T j))) (φ : (⨁ S) ≅ ⨁ T) :
    ∃ σ : Fin n ≃ Fin n', ∀ i, Nonempty (S i ≅ T (σ i)) :=
  ZigzagAlgebra.exists_equiv_of_iso_biproduct (⨁ S) S T hS hT (Iso.refl _) φ

/-- The shift of the grading of a finitely generated module is finitely generated, so that the
shifts act on the category. -/
theorem exists_obj_eq_shift (M : ModuleCat k m) (a : ℤ) :
    ∃ N : ModuleCat k m, N.obj = M.obj.shift a :=
  ⟨⟨M.obj.shift a, finiteModules_shift a M.2⟩, rfl⟩

/-- A finitely generated module is finite-dimensional over the ground field. -/
theorem finite_of_finiteModules (M : GradedModuleCatB (grading k m)) (hM : finiteModules k m M) :
    Module.Finite k M :=
  haveI : Module.Finite (ZigzagAlgebra k m) M := hM
  haveI : IsScalarTower k (ZigzagAlgebra k m) M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  Module.Finite.trans (ZigzagAlgebra k m) M

/-- The action adds the degrees: the idempotents keep them, the arrows raise them by one and the
loops by two. -/
theorem smul_mem_part (M : ModuleCat k m) (p : ZigzagArrow m) (i : Fin m) (q : ℤ)
    (x : ModuleCat.underlying M) (hx : x ∈ ModuleCat.part M q) :
    (e i : ZigzagAlgebra k m) • x ∈ ModuleCat.part M q ∧
      (path p : ZigzagAlgebra k m) • x ∈ ModuleCat.part M (1 + q) ∧
      (X i : ZigzagAlgebra k m) • x ∈ ModuleCat.part M (2 + q) :=
  ⟨zero_add q ▸ M.obj.smul_mem (e_mem_grading i) hx,
    M.obj.smul_mem (basis_mem_grading p.1.1 p).2.1 hx, M.obj.smul_mem (X_mem_grading i) hx⟩

/-- The loops act on some object by a nonzero map: the objects are modules over `A_m`, not over
its quotient by the loops. -/
theorem exists_loop_smul_ne_zero (i : Fin m) :
    ∃ (M : ModuleCat k m) (x : ModuleCat.underlying M), (X i : ZigzagAlgebra k m) • x ≠ 0 := by
  refine ⟨⟨GradedModuleCatB.regular (grading k m), finiteModules_regular⟩,
    (1 : ZigzagAlgebra k m), ?_⟩
  intro h
  have h' : (X i : ZigzagAlgebra k m) * 1 = 0 := h
  simpa [X] using congrFun (congrArg ZigzagAlgebra.loop h') i

/-- Every object is generated by finitely many elements. -/
theorem finite_underlying (M : ModuleCat k m) :
    Module.Finite (ZigzagAlgebra k m) (ModuleCat.underlying M) :=
  M.2

/-- An arrow followed by the opposite one acts as the loop at its start, and not as zero. -/
theorem path_smul_path_smul (M : ModuleCat k m) (p : ZigzagArrow m) (x : M.obj) :
    (path p : ZigzagAlgebra k m) • (path ⟨(p.1.2, p.1.1), p.2.symm⟩ : ZigzagAlgebra k m) • x =
      (X p.1.1 : ZigzagAlgebra k m) • x := by
  rw [smul_smul, path_mul_path, if_pos ⟨rfl, rfl⟩]

/-- The morphisms are exactly the linear maps that keep every degree. -/
theorem mem_linearMaps_iff (M N : ModuleCat k m)
    (g : ModuleCat.underlying M →ₗ[ZigzagAlgebra k m] ModuleCat.underlying N) :
    g ∈ ModuleCat.linearMaps M N ↔
      ∀ (n : ℤ) (x : ModuleCat.underlying M), x ∈ ModuleCat.part M n → g x ∈ ModuleCat.part N n := by
  constructor
  · rintro ⟨f, rfl⟩ n x hx
    exact f.hom.2 n x hx
  · intro h
    exact ⟨ObjectProperty.homMk (GradedModuleCatB.ofLinearMap g h), rfl⟩

/-- Right multiplication by a loop is linear on the regular module and is no morphism, as
morphisms keep degrees. -/
theorem exists_linearMap_not_hom (i : Fin m) :
    ∃ (M : ModuleCat k m)
      (g : ModuleCat.underlying M →ₗ[ZigzagAlgebra k m] ModuleCat.underlying M),
      g ∉ ModuleCat.linearMaps M M := by
  let R : ModuleCat k m := ⟨GradedModuleCatB.regular (grading k m), finiteModules_regular⟩
  refine ⟨R, LinearMap.toSpanSingleton (ZigzagAlgebra k m) (ZigzagAlgebra k m) (X i), fun h => ?_⟩
  have h2 : (1 : ZigzagAlgebra k m) * X i ∈ grading k m 0 :=
    (mem_linearMaps_iff R R _).1 h 0 (1 : ZigzagAlgebra k m) (SetLike.one_mem_graded (grading k m))
  rw [one_mul] at h2
  simpa [X] using congrFun ((mem_grading.1 h2).2.2 (by decide)) i

/-- A nonzero module contains a shifted simple module: a nonzero homogeneous element killed by
the arrows and loops, on which an idempotent acts as one. -/
theorem exists_simple_submodule (M : ModuleCat k m) (hM : Nontrivial M.obj) :
    ∃ (j : Fin m) (d : ℤ) (x : M.obj), x ≠ 0 ∧ x ∈ M.obj.deg d ∧
      ∀ a : ZigzagAlgebra k m, a • x = a.idem j • x := by
  have hne : ∃ (d : ℤ) (x : M.obj), x ∈ M.obj.deg d ∧ x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx⟩ := exists_ne (0 : M.obj)
    have hbot : ⨆ n, M.obj.deg n = ⊥ := iSup_eq_bot.2 fun n => eq_bot_iff.2 fun y hy => hcon n y hy
    have := (GradedModuleCatB.iSup_deg M.obj).symm.trans hbot
    exact hx (AddSubgroup.mem_bot.1 (this ▸ AddSubgroup.mem_top x))
  have hsoc : ∃ (d : ℤ) (x : M.obj), x ∈ M.obj.deg d ∧ x ≠ 0 ∧
      (∀ p : ZigzagArrow m, (path p : ZigzagAlgebra k m) • x = 0) ∧
      ∀ i : Fin m, (X i : ZigzagAlgebra k m) • x = 0 := by
    obtain ⟨d, x, hx, hx0⟩ := hne
    by_cases hX : ∃ i : Fin m, (X i : ZigzagAlgebra k m) • x ≠ 0
    · obtain ⟨i, hi⟩ := hX
      exact ⟨2 + d, _, M.obj.smul_mem (X_mem_grading i) hx, hi,
        fun p => by rw [smul_smul, (X_mul_path i p).2, zero_smul],
        fun j => by rw [smul_smul, X_mul_X, zero_smul]⟩
    push Not at hX
    by_cases hP : ∃ p : ZigzagArrow m, (path p : ZigzagAlgebra k m) • x ≠ 0
    · obtain ⟨p, hp⟩ := hP
      refine ⟨1 + d, _, M.obj.smul_mem (basis_mem_grading p.1.1 p).2.1 hx, hp,
        fun q => ?_, fun j => by rw [smul_smul, (X_mul_path j p).1, zero_smul]⟩
      rw [smul_smul, path_mul_path]
      split
      · exact hX _
      · exact zero_smul _ _
    push Not at hP
    exact ⟨d, x, hx, hx0, hP, hX⟩
  obtain ⟨d, x, hx, hx0, hP, hX⟩ := hsoc
  obtain ⟨j, hj⟩ : ∃ j : Fin m, (e j : ZigzagAlgebra k m) • x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hx0 ?_
    rw [← one_smul (ZigzagAlgebra k m) x, ← sum_e, Finset.sum_smul]
    exact Finset.sum_eq_zero fun i _ => hcon i
  refine ⟨j, d, (e j : ZigzagAlgebra k m) • x, hj,
    zero_add d ▸ M.obj.smul_mem (e_mem_grading j) hx, fun a => ?_⟩
  have ha : a = ∑ i, a.idem i • e i + ∑ p, a.arrow p • path p + ∑ i, a.loop i • X i := by
    ext <;> simp [e, path, X, Finset.sum_apply, Pi.single_apply]
  have : IsScalarTower k (ZigzagAlgebra k m) M.obj :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hea : ∀ b : ZigzagAlgebra k m, b • x = 0 → b • (e j : ZigzagAlgebra k m) • x = 0 →
      ∀ c : k, (c • b) • (e j : ZigzagAlgebra k m) • x = 0 := fun b _ hb c => by
    rw [smul_assoc, hb, smul_zero]
  conv_lhs => rw [ha]
  rw [add_smul, add_smul, Finset.sum_smul, Finset.sum_smul, Finset.sum_smul,
    Finset.sum_eq_single j (fun i _ hi => by
      rw [smul_assoc, smul_smul, Sanity.e_mul_e, if_neg hi, zero_smul, smul_zero]) (by simp),
    Finset.sum_eq_zero (fun p _ => hea _ (hP p) (by
      rw [smul_smul]
      by_cases h : p.1.2 = j
      · subst h
        rw [show (path p : ZigzagAlgebra k m) * e p.1.2 = path p by
          ext <;> simp [e, path, arrowAt, Pi.single_apply]; grind]
        exact hP p
      · rw [path_mul_e_of_ne p j (Ne.symm h), zero_smul]) _),
    Finset.sum_eq_zero (fun i _ => hea _ (hX i) (by
      rw [smul_smul]
      by_cases h : i = j
      · subst h
        rw [X_mem]
        exact hX i
      · have h0 : (X i : ZigzagAlgebra k m) * e j = 0 := by
          ext <;> simp [X, e, arrowAt, Pi.single_apply] <;> grind
        rw [h0, zero_smul]) _),
    add_zero, add_zero, smul_assoc, smul_smul (e j : ZigzagAlgebra k m), Sanity.e_mul_e,
    if_pos rfl]

end ZigzagAlgebra.Sanity
