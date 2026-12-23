/-
Tests for the category `Rep_q(G)` of a connected reductive group and its subcategory
`Rep_q^fd(G)`.
-/
import Mathlib
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.LusztigRep.Generic
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.RootSystem.SmallRank
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Tests for `QuantumGroup.LusztigRep` and `QuantumGroup.FreeLusztigRep`

* General properties of an object: a vector of two degrees is zero and the module is the
  internal direct sum of its graded pieces; `K_i` multiplies the vectors of degree `x` by
  `q_i ^ ⟨x, α_i^∨⟩`; the commutator of `E_i` and `F_i` multiplies them by the quantum integer
  `[⟨x, α_i^∨⟩]` at `q_i`; the divided powers of large order kill a given vector.
* Morphisms: those of the category `Rep_q(G)` are the linear maps that commute with the action
  and preserve the degrees, composed as maps; sums and multiples are formed on the underlying
  maps; a linear map that preserves the degrees and commutes with the
  divided powers and the `K_μ` is a morphism; the forgetful functor is faithful; the characters of
  the centre of `G` split every object.
* Examples: the objects of rank one of the characters of `G`; the Weyl modules in rank one,
  with the vector representation `V(1)` of `SL₂` and the values of the generators on it; every
  endomorphism of a Weyl module is a scalar; Weyl modules are free of finite rank; a character
  on a module that is not finitely generated, and one over `ℤ` that is finitely generated and
  not projective.
* At a transcendental `q` the objects are the modules over the quantum group `U_q(𝔤)` of Drinfeld
  and Jimbo that are spanned by vectors of integral weight and in which every vector lies in a
  submodule of finite dimension; when `q` is not a root of unity the morphisms are all the linear
  maps that commute with the action.
* At a long root the parameter is `q_i = q ^ 2`: type `B₂` has a nonzero object at `q = 2`.
* Non-examples: a vector of degree `x` with `⟨x, α_i^∨⟩ = 1` killed by `E_i` and `F_i` is zero,
  so `SL₂` has no nonzero object concentrated in the degree `1`; an object without graded
  pieces is zero; objects without a common degree have no nonzero morphism.
* `Rep_q^fd(G)`: it contains the Weyl modules and the characters of rank one, over a field
  every finitely generated object, over a principal ideal domain every finitely generated
  projective object, and no object with torsion over a domain; over `ℤ × ℤ` it does not contain
  the finitely generated projective module `ℤ × 0` with the trivial action, which is not free;
  the graded pieces of its objects are finitely generated; its morphisms are those of
  `Rep_q(G)`.
-/

namespace QuantumGroup

namespace LusztigRep

universe u

open CategoryTheory RestrictedUq ReductiveDatum

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q)

/-- A vector of two different degrees is zero. -/
theorem eq_zero_of_mem_weight_of_mem_weight {x y : Λ} (h : x ≠ y) {v : V.V}
    (hx : v ∈ V.weight x) (hy : v ∈ V.weight y) : v = 0 :=
  Submodule.disjoint_def.mp (V.iSupIndep_weight.pairwiseDisjoint h) v hx hy

/-- The module is the internal direct sum of its graded pieces. -/
theorem weight_isInternal [DecidableEq Λ] : DirectSum.IsInternal V.weight :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨V.iSupIndep_weight, V.iSup_weight⟩

/-- `K_0` acts as the identity. -/
theorem K_zero_apply (v : V.V) : V.ρ (K G.latticeDatum k q 0) v = v := by
  rw [K_zero, map_one, Module.End.one_apply]

/-- The element `K_i`, which belongs to the coweight `d i • α_i^∨`, multiplies the vectors of
degree `x` by `q_i ^ ⟨x, α_i^∨⟩`, where `q_i = q ^ d i`. -/
theorem K_root_apply (i : I) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.ρ (K G.latticeDatum k q (G.latticeDatum.root i)) v =
      (((q ^ G.cartan.d i) ^ G.coroot i x : kˣ) : k) • v := by
  rw [V.K_apply _ x v hv, G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul, zpow_mul,
    zpow_natCast]

/-- The commutator of `E_i` and `F_i` multiplies the vectors of degree `x` by the quantum
integer `[⟨x, α_i^∨⟩]` at `q_i = q ^ d i`. -/
theorem E_F_sub_F_E_apply (i : I) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.ρ (E G.latticeDatum k q i 1) (V.ρ (F G.latticeDatum k q i 1) v) -
        V.ρ (F G.latticeDatum k q i 1) (V.ρ (E G.latticeDatum k q i 1) v) =
      qBinomialInt (q ^ G.cartan.d i) (G.coroot i x) 1 • v := by
  have h := congrArg (fun a => V.ρ a v) (E_mul_F_sub G.latticeDatum k q i)
  simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply] at h
  rw [h, V.kBinomial_apply i 0 1 x v hv, add_zero]

/-- For a weight `x` with `⟨x, α_i^∨⟩ = n ≥ 0` the commutator of `E_i` and `F_i` multiplies the
vectors of degree `x` by `[n] = (q_i ^ n - q_i ^ (-n)) / (q_i - q_i⁻¹)`, given as the quantum
integer `qInt`. -/
theorem E_F_sub_F_E_apply_of_coroot_eq (i : I) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) (n : ℕ)
    (hn : G.coroot i x = n) :
    V.ρ (E G.latticeDatum k q i 1) (V.ρ (F G.latticeDatum k q i 1) v) -
        V.ρ (F G.latticeDatum k q i 1) (V.ρ (E G.latticeDatum k q i 1) v) =
      qInt (q ^ G.cartan.d i) n • v := by
  rw [V.E_F_sub_F_E_apply i hv, hn, qBinomialInt, if_pos (Int.natCast_nonneg n),
    Int.toNat_natCast, qBinomial_one_right]

/-- The divided powers `E_i^(r)` of large order kill a given vector. -/
theorem exists_forall_E_apply_eq_zero (i : I) (v : V.V) :
    ∃ N : ℕ, ∀ r, N ≤ r → V.ρ (E G.latticeDatum k q i r) v = 0 := by
  obtain ⟨N, hN⟩ := (V.finite_E i v).bddAbove
  refine ⟨N + 1, fun r hr => ?_⟩
  by_contra h
  exact absurd (hN h) (by omega)

/-- The divided powers `F_i^(r)` of large order kill a given vector. -/
theorem exists_forall_F_apply_eq_zero (i : I) (v : V.V) :
    ∃ N : ℕ, ∀ r, N ≤ r → V.ρ (F G.latticeDatum k q i r) v = 0 := by
  obtain ⟨N, hN⟩ := (V.finite_F i v).bddAbove
  refine ⟨N + 1, fun r hr => ?_⟩
  by_contra h
  exact absurd (hN h) (by omega)

/-- `E_i^(r) F_i^(r)` preserves the degree. -/
theorem E_F_apply_mem (i : I) (r : ℕ) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.ρ (E G.latticeDatum k q i r) (V.ρ (F G.latticeDatum k q i r) v) ∈ V.weight x := by
  have h := V.E_mem i r _ _ (V.F_mem i r x v hv)
  rwa [sub_add_cancel] at h

/-- On a vector `v` of degree `x` with `⟨x, α_i^∨⟩ = n ≥ 0` that all the divided powers of `E_i`
kill, `E_i^(n)` undoes `F_i^(n)`. -/
theorem E_F_apply_of_forall_E_apply_eq_zero (i : I) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) (n : ℕ)
    (hn : G.coroot i x = n) (hE : ∀ r : ℕ, r ≠ 0 → V.ρ (E G.latticeDatum k q i r) v = 0) :
    V.ρ (E G.latticeDatum k q i n) (V.ρ (F G.latticeDatum k q i n) v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, E_mul_F, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single n]
  · rw [Nat.sub_self, F_zero, E_zero, one_mul, mul_one, V.kBinomial_apply i _ n x v hv, hn,
      show (n : ℤ) + (2 * n - n - n) = n by ring, qBinomialInt, if_pos (Int.natCast_nonneg n),
      Int.toNat_natCast, qBinomial_self, one_smul]
  · intro t ht h
    rw [map_mul, Module.End.mul_apply, hE _ (by have := Finset.mem_range.1 ht; omega), map_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- A vector of degree `x` with `⟨x, α_i^∨⟩ = 1` that `E_i` and `F_i` kill is zero. -/
theorem eq_zero_of_E_apply_eq_zero_of_F_apply_eq_zero (i : I) {x : Λ} {v : V.V}
    (hv : v ∈ V.weight x) (hx : G.coroot i x = 1) (hE : V.ρ (E G.latticeDatum k q i 1) v = 0)
    (hF : V.ρ (F G.latticeDatum k q i 1) v = 0) : v = 0 := by
  have h := V.E_F_sub_F_E_apply_of_coroot_eq i hv 1 (by rw [hx, Nat.cast_one])
  rw [hE, hF, map_zero, map_zero, sub_zero, Nat.cast_one, qInt_one, one_smul] at h
  exact h.symm

variable {V} {W : LusztigRep G k q}

/-- A morphism preserves the degrees. -/
theorem hom_apply_mem_weight (f : V ⟶ W) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    f.1 v ∈ W.weight x :=
  f.2.2 x v hv

/-- A morphism commutes with the action of the quantum group. -/
theorem hom_apply_rho (f : V ⟶ W) (a : RestrictedUq G.latticeDatum k q) (v : V.V) :
    f.1 (V.ρ a v) = W.ρ a (f.1 v) :=
  LinearMap.congr_fun (f.2.1 a) v

/-- The morphisms of the category `Rep_q(G)` from `V` to `W` are the linear maps that commute
with the action of the quantum group and preserve the degrees. -/
theorem exists_category_hom_iff (f : V.V →ₗ[k] W.V) :
    (∃ g : category.Hom V W, g.1 = f) ↔
      (∀ (a : RestrictedUq G.latticeDatum k q) (v : V.V), f (V.ρ a v) = W.ρ a (f v)) ∧
        ∀ x, ∀ v ∈ V.weight x, f v ∈ W.weight x := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun a v => LinearMap.congr_fun (g.2.1 a) v, g.2.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨f, fun a => LinearMap.ext fun v => h1 a v, h2⟩, rfl⟩

/-- In the category `Rep_q(G)` morphisms are composed as maps. -/
theorem category_comp_val {Z : LusztigRep G k q} (f : category.Hom V W)
    (g : category.Hom W Z) (v : V.V) : (category.comp f g).1 v = g.1 (f.1 v) :=
  rfl

/-- In the category `Rep_q(G)` the identity morphism of an object is the identity map. -/
theorem category_id_val (V : LusztigRep G k q) (v : V.V) : (category.id V).1 v = v :=
  rfl

/-- The linear map under a sum of morphisms is the sum of the linear maps. -/
theorem add_val (f g : V ⟶ W) : (f + g).1 = f.1 + g.1 :=
  rfl

/-- The linear map under a multiple of a morphism is the multiple of the linear map. -/
theorem smul_val (c : k) (f : V ⟶ W) : (c • f).1 = c • f.1 :=
  rfl

/-- The linear map under the zero morphism is zero. -/
theorem zero_val : (0 : V ⟶ W).1 = 0 :=
  rfl

/-- The forgetful functor sends a morphism to its linear map. -/
theorem forget_map_hom (f : V ⟶ W) : (forget.map f).hom = f.1 :=
  rfl

/-- The forgetful functor to `k`-modules is faithful. -/
theorem faithful_forget : (forget (G := G) (k := k) (q := q)).Faithful :=
  ⟨fun h => hom_ext (congrArg ModuleCat.Hom.hom h)⟩

/-- A linear map that preserves the degrees and commutes with the divided powers `E_i^(r)`,
`F_i^(r)` and with the elements `K_μ` is a morphism. -/
theorem exists_hom_of_generators (f : V.V →ₗ[k] W.V)
    (hE : ∀ i r, f ∘ₗ V.ρ (E G.latticeDatum k q i r) = W.ρ (E G.latticeDatum k q i r) ∘ₗ f)
    (hF : ∀ i r, f ∘ₗ V.ρ (F G.latticeDatum k q i r) = W.ρ (F G.latticeDatum k q i r) ∘ₗ f)
    (hK : ∀ μ, f ∘ₗ V.ρ (K G.latticeDatum k q μ) = W.ρ (K G.latticeDatum k q μ) ∘ₗ f)
    (hw : ∀ x, ∀ v ∈ V.weight x, f v ∈ W.weight x) : ∃ g : V ⟶ W, g.1 = f := by
  let S : Subalgebra k (RestrictedUq G.latticeDatum k q) :=
    { carrier := {a | f ∘ₗ V.ρ a = W.ρ a ∘ₗ f}
      mul_mem' := fun {a b} ha hb => by
        change f ∘ₗ V.ρ (a * b) = W.ρ (a * b) ∘ₗ f
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, show f ∘ₗ V.ρ a = W.ρ a ∘ₗ f from ha, LinearMap.comp_assoc,
          show f ∘ₗ V.ρ b = W.ρ b ∘ₗ f from hb, LinearMap.comp_assoc]
      one_mem' := by
        change f ∘ₗ V.ρ 1 = W.ρ 1 ∘ₗ f
        rw [map_one, map_one]
        rfl
      add_mem' := fun {a b} ha hb => by
        change f ∘ₗ V.ρ (a + b) = W.ρ (a + b) ∘ₗ f
        rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp,
          show f ∘ₗ V.ρ a = W.ρ a ∘ₗ f from ha, show f ∘ₗ V.ρ b = W.ρ b ∘ₗ f from hb]
      zero_mem' := by
        change f ∘ₗ V.ρ 0 = W.ρ 0 ∘ₗ f
        rw [map_zero, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      algebraMap_mem' := fun c => by
        change f ∘ₗ V.ρ (algebraMap k _ c) = W.ρ (algebraMap k _ c) ∘ₗ f
        rw [AlgHom.commutes, AlgHom.commutes]
        ext v
        simp }
  have hS : Algebra.adjoin k (Set.range (fun p : I × ℕ => E G.latticeDatum k q p.1 p.2) ∪
      Set.range (fun p : I × ℕ => F G.latticeDatum k q p.1 p.2) ∪
      Set.range (K G.latticeDatum k q)) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro a ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
    · exact hE p.1 p.2
    · exact hF p.1 p.2
    · exact hK μ
  rw [adjoin_generators] at hS
  exact ⟨⟨f, fun a => hS (Algebra.mem_top (x := a)), hw⟩, rfl⟩

/-- **The centre of `G` splits every object**: let `χ` be an additive map on the weights that kills
the roots.  The projection to the vectors on whose degrees `χ` has a given value is a morphism. -/
theorem exists_centralProjection (V : LusztigRep G k q) {A : Type*} [AddCommGroup A] (χ : Λ →+ A)
    (hχ : ∀ i, χ (G.root i) = 0) (a : A) :
    ∃ f : V ⟶ V, ∀ x, ∀ v ∈ V.weight x, (χ x = a → f.1 v = v) ∧ (χ x ≠ a → f.1 v = 0) := by
  have hc : IsCompl (⨆ x ∈ {x | χ x = a}, V.weight x) (⨆ x ∈ {x | χ x ≠ a}, V.weight x) := by
    refine ⟨V.iSupIndep_weight.disjoint_biSup_biSup
      (Set.disjoint_left.2 fun x hx hx' => hx' hx), codisjoint_iff.2 (top_unique ?_)⟩
    rw [← V.iSup_weight]
    refine iSup_le fun x => ?_
    by_cases hx : χ x = a
    · exact le_sup_of_le_left (le_biSup V.weight hx)
    · exact le_sup_of_le_right (le_biSup V.weight hx)
  let f : V.V →ₗ[k] V.V := Submodule.projection _ _ hc
  have h1 {x v} (hv : v ∈ V.weight x) (hx : χ x = a) : f v = v :=
    (Submodule.projection_eq_self_iff hc v).2 (le_biSup V.weight hx hv)
  have h0 {x v} (hv : v ∈ V.weight x) (hx : χ x ≠ a) : f v = 0 :=
    (Submodule.projection_apply_eq_zero_iff hc).2 (le_biSup V.weight hx hv)
  have hf (b : RestrictedUq G.latticeDatum k q)
      (hb : ∀ x, ∃ y, χ y = χ x ∧ ∀ v ∈ V.weight x, V.ρ b v ∈ V.weight y) :
      f ∘ₗ V.ρ b = V.ρ b ∘ₗ f := by
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ x, V.weight x := V.iSup_weight ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem x v hv =>
      obtain ⟨y, hy, hm⟩ := hb x
      by_cases hx : χ x = a
      · simp [h1 hv hx, h1 (hm v hv) (hy.trans hx)]
      · simp [h0 hv hx, h0 (hm v hv) (hy ▸ hx)]
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]
  obtain ⟨g, hg⟩ := exists_hom_of_generators f
    (fun i r => hf _ fun x => ⟨_, by simp [hχ], V.E_mem i r x⟩)
    (fun i r => hf _ fun x => ⟨_, by simp [hχ], V.F_mem i r x⟩)
    (fun μ => hf _ fun x => ⟨x, rfl, fun v hv =>
      V.K_apply μ x v hv ▸ (V.weight x).smul_mem _ hv⟩) fun x v hv => by
      by_cases hx : χ x = a
      · rwa [h1 hv hx]
      · rw [h0 hv hx]
        exact zero_mem _
  exact ⟨g, fun x v hv => hg ▸ ⟨h1 hv, h0 hv⟩⟩

end General

section Weyl

variable {I : Type*} [Fintype I] [Unique I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ) (lam : Λ)
  (n : ℕ) (hn : G.coroot default lam = (n : ℤ))

/-- The basis vector `e_j` of the Weyl module of highest weight `lam` has the degree
`lam - j α`. -/
theorem single_mem_weight_weyl (j : Fin (n + 1)) :
    (Pi.single j 1 : Fin (n + 1) → k) ∈
      (weyl G k q lam n hn).weight (lam - (j : ℕ) • G.root default) :=
  G.single_mem_weylDegree k lam n j 1

/-- On the Weyl module, `E e_b = [n - b + 1] e_(b - 1)`: the coordinate at `a` of `E e_b` is the
quantum integer `[n - a]` at `q ^ d` when `a + 1 = b` and `0` otherwise. -/
theorem weyl_E_one_apply_single (i : I) (a b : Fin (n + 1)) :
    (weyl G k q lam n hn).ρ (E G.latticeDatum k q i 1) (Pi.single b 1) a =
      if (a : ℕ) + 1 = (b : ℕ) then qInt (q ^ G.cartan.d default) ((n - (a : ℕ) : ℕ) : ℤ)
      else 0 := by
  refine (G.weylRep_E_single k q lam n hn i 1 a b).trans ?_
  rw [qBinomial_one_right]

/-- On the Weyl module, `F e_b = [b + 1] e_(b + 1)`: the coordinate at `a` of `F e_b` is the
quantum integer `[a]` at `q ^ d` when `a = b + 1` and `0` otherwise. -/
theorem weyl_F_one_apply_single (i : I) (a b : Fin (n + 1)) :
    (weyl G k q lam n hn).ρ (F G.latticeDatum k q i 1) (Pi.single b 1) a =
      if (a : ℕ) = (b : ℕ) + 1 then qInt (q ^ G.cartan.d default) ((a : ℕ) : ℤ) else 0 := by
  refine (G.weylRep_F_single k q lam n hn i 1 a b).trans ?_
  rw [qBinomial_one_right]

/-- The vector `e_0` of the Weyl module is a highest weight vector: the divided powers
`E^(r)`, `r ≠ 0`, kill it. -/
theorem weyl_E_apply_single_zero (i : I) {r : ℕ} (hr : r ≠ 0) :
    (weyl G k q lam n hn).ρ (E G.latticeDatum k q i r) (Pi.single 0 1) = 0 := by
  funext a
  refine (G.weylRep_E_single k q lam n hn i r a 0).trans (if_neg ?_)
  rw [Fin.val_zero]
  omega

/-- The vector `e_0` generates the Weyl module: `F^(j) e_0 = e_j`. -/
theorem weyl_F_apply_single_zero (i : I) (j : Fin (n + 1)) :
    (weyl G k q lam n hn).ρ (F G.latticeDatum k q i j) (Pi.single 0 1) = Pi.single j 1 := by
  funext a
  refine (G.weylRep_F_single k q lam n hn i j a 0).trans ?_
  rw [Pi.single_apply, Fin.val_zero, zero_add]
  by_cases h : a = j
  · rw [if_pos (congrArg Fin.val h), if_pos h, h, qBinomial_self]
  · rw [if_neg (fun h2 => h (Fin.ext h2)), if_neg h]

/-- The Weyl modules are free of finite rank: they are objects of `Rep_q^fd(G)`. -/
theorem weyl_finite_and_free :
    Module.Finite k (weyl G k q lam n hn).V ∧ Module.Free k (weyl G k q lam n hn).V :=
  ⟨inferInstanceAs (Module.Finite k (Fin (n + 1) → k)),
    inferInstanceAs (Module.Free k (Fin (n + 1) → k))⟩

/-- Every endomorphism of a Weyl module of rank one is a scalar. -/
theorem weyl_hom_eq_smul_id (f : weyl G k q lam n hn ⟶ weyl G k q lam n hn) :
    ∃ c : k, f = c • 𝟙 (weyl G k q lam n hn) := by
  have h0 := hom_apply_mem_weight f (single_mem_weight_weyl G k q lam n hn 0)
  have he : f.1 (Pi.single 0 1) =
      (f.1 (Pi.single 0 1) 0) • (Pi.single 0 1 : Fin (n + 1) → k) := by
    funext a
    by_cases ha : a = 0
    · rw [ha, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne ha, smul_zero]
      refine h0 a fun h => ha ?_
      have h2 : ((a : ℕ) : ℤ) * 2 = 0 := by
        have h3 := congrArg (G.coroot default) h
        rw [map_sub, map_sub, map_nsmul, map_nsmul, G.coroot_root, G.cartan.cartan_diag,
          Fin.val_zero, zero_smul, sub_zero, nsmul_eq_mul] at h3
        linarith
      exact Fin.ext (by rw [Fin.val_zero]; omega)
  refine ⟨f.1 (Pi.single 0 1) 0, hom_ext ?_⟩
  apply LinearMap.pi_ext'
  intro j
  apply LinearMap.ext_ring
  have hF := weyl_F_apply_single_zero G k q lam n hn default j
  have h1 : f.1 ((weyl G k q lam n hn).ρ (F G.latticeDatum k q default j) (Pi.single 0 1)) =
      (weyl G k q lam n hn).ρ (F G.latticeDatum k q default j) (f.1 (Pi.single 0 1)) :=
    hom_apply_rho f _ _
  have h2 : (weyl G k q lam n hn).ρ (F G.latticeDatum k q default j) (f.1 (Pi.single 0 1)) =
      (f.1 (Pi.single 0 1) 0) •
        (weyl G k q lam n hn).ρ (F G.latticeDatum k q default j) (Pi.single 0 1) :=
    (congrArg _ he).trans (map_smul _ _ _)
  exact ((congrArg f.1 hF.symm).trans h1).trans (h2.trans (congrArg _ hF))

end Weyl

section Concrete

variable (k : Type u) [CommRing k] (q : kˣ)

/-- The vector representation `V(1)` of `SL₂`, the Weyl module of highest weight `1`, has the basis
`e_0` of degree `1` and `e_1` of degree `-1`, and `K_μ` multiplies `e_0` by `q ^ μ 1` and `e_1` by
`q ^ μ (-1)`. -/
theorem sl2_weyl_one_degree :
    ((Pi.single 0 1 : Fin 2 → k) ∈ (weyl sl2 k q 1 1 rfl).weight 1 ∧
      (Pi.single 1 1 : Fin 2 → k) ∈ (weyl sl2 k q 1 1 rfl).weight (-1)) ∧
      ∀ μ : ℤ →+ ℤ,
        (weyl sl2 k q 1 1 rfl).ρ (K sl2.latticeDatum k q μ) (Pi.single 0 1) =
            ((q ^ μ 1 : kˣ) : k) • (Pi.single 0 1 : Fin 2 → k) ∧
          (weyl sl2 k q 1 1 rfl).ρ (K sl2.latticeDatum k q μ) (Pi.single 1 1) =
            ((q ^ μ (-1) : kˣ) : k) • (Pi.single 1 1 : Fin 2 → k) := by
  have h0 : (Pi.single 0 1 : Fin 2 → k) ∈ (weyl sl2 k q 1 1 rfl).weight 1 :=
    single_mem_weight_weyl sl2 k q 1 1 rfl 0
  have h1 : (Pi.single 1 1 : Fin 2 → k) ∈ (weyl sl2 k q 1 1 rfl).weight (-1) :=
    single_mem_weight_weyl sl2 k q 1 1 rfl 1
  exact ⟨⟨h0, h1⟩, fun μ => ⟨(weyl sl2 k q 1 1 rfl).K_apply μ 1 _ h0,
    (weyl sl2 k q 1 1 rfl).K_apply μ (-1) _ h1⟩⟩

/-- In the vector representation `V(1)` of `SL₂` the generators act by `E e_1 = e_0`, `F e_0 = e_1`,
`E e_0 = 0` and `F e_1 = 0`. -/
theorem sl2_weyl_one :
    (weyl sl2 k q 1 1 rfl).ρ (E sl2.latticeDatum k q 0 1) (Pi.single 1 1) = Pi.single 0 1 ∧
      (weyl sl2 k q 1 1 rfl).ρ (F sl2.latticeDatum k q 0 1) (Pi.single 0 1) = Pi.single 1 1 ∧
      (weyl sl2 k q 1 1 rfl).ρ (E sl2.latticeDatum k q 0 1) (Pi.single 0 1) = 0 ∧
      (weyl sl2 k q 1 1 rfl).ρ (F sl2.latticeDatum k q 0 1) (Pi.single 1 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext a
    refine (weyl_E_one_apply_single sl2 k q 1 1 rfl 0 a 1).trans ?_
    fin_cases a
    · simp [qInt_one]
    · simp
  · exact weyl_F_apply_single_zero sl2 k q 1 1 rfl 0 1
  · exact weyl_E_apply_single_zero sl2 k q 1 1 rfl 0 one_ne_zero
  · funext a
    refine (weyl_F_one_apply_single sl2 k q 1 1 rfl 0 a 1).trans ?_
    fin_cases a <;> rfl

/-- In the Weyl module `V(2)` of `SL₂` the quantum integer `[2] = q + q⁻¹` appears:
`F e_1 = [2] e_2` and `E e_1 = [2] e_0`. -/
theorem sl2_weyl_two :
    (weyl sl2 k q 2 2 rfl).ρ (F sl2.latticeDatum k q 0 1) (Pi.single 1 1) =
        ((q : k) + ((q⁻¹ : kˣ) : k)) • (Pi.single 2 1 : Fin 3 → k) ∧
      (weyl sl2 k q 2 2 rfl).ρ (E sl2.latticeDatum k q 0 1) (Pi.single 1 1) =
        ((q : k) + ((q⁻¹ : kˣ) : k)) • (Pi.single 0 1 : Fin 3 → k) := by
  have hd : sl2.cartan.d default = 1 := rfl
  constructor
  · funext a
    refine (weyl_F_one_apply_single sl2 k q 2 2 rfl 0 a 1).trans ?_
    rw [hd, pow_one]
    fin_cases a
    · simp
    · simp
    · simp [qInt_two]
  · funext a
    refine (weyl_E_one_apply_single sl2 k q 2 2 rfl 0 a 1).trans ?_
    rw [hd, pow_one]
    fin_cases a
    · simp [qInt_two]
    · simp
    · simp

/-- The determinant character of `GL₂`: the object of rank one in the degree `(1, 1)`, on
which `K_μ` acts by `q ^ μ (1, 1)` and `E`, `F` act by zero. -/
theorem gl2_ofCharacter_det (μ : ℤ × ℤ →+ ℤ) (v : k) :
    (ofCharacter gl2 k q (x := (1, 1)) (fun _ => rfl) k).ρ (K gl2.latticeDatum k q μ) v =
        ((q ^ μ (1, 1) : kˣ) : k) • v ∧
      (ofCharacter gl2 k q (x := (1, 1)) (fun _ => rfl) k).ρ
        (E gl2.latticeDatum k q 0 1) v = 0 ∧
      (ofCharacter gl2 k q (x := (1, 1)) (fun _ => rfl) k).ρ
        (F gl2.latticeDatum k q 0 1) v = 0 ∧
      (ofCharacter gl2 k q (x := (1, 1)) (fun _ => rfl) k).weight (1, 1) = ⊤ :=
  ⟨weightRep_K _ _ _ _ _ _ μ v, weightRep_E _ _ _ _ _ _ 0 one_ne_zero v,
    weightRep_F _ _ _ _ _ _ 0 one_ne_zero v, singleDegree_self k k _⟩

end Concrete

section Finiteness

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- An object that is not finitely generated: the trivial action on a free module of infinite
rank, in degree `0`.  It is not an object of `Rep_q^fd(G)`. -/
theorem not_finite_ofCharacter_finsupp (k : Type u) [CommRing k] [Nontrivial k] (q : kˣ) :
    ¬ Module.Finite k (ofCharacter G k q (x := 0) (fun _ => map_zero _) (ℕ →₀ k)).V := by
  intro h
  have h2 : Module.Finite k (ℕ →₀ k) := h
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k))
  exact not_finite ℕ

/-- An object over `ℤ` that is finitely generated and not projective: the trivial action on
`ℤ / 2`, in degree `0`.  It is not an object of `Rep_q^fd(G)`. -/
theorem finite_and_not_projective_ofCharacter_zmod :
    Module.Finite ℤ (ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2)).V ∧
      ¬ Module.Projective ℤ (ofCharacter G ℤ 1 (x := 0) (fun _ => map_zero _) (ZMod 2)).V := by
  refine ⟨inferInstanceAs (Module.Finite ℤ (ZMod 2)), fun h => ?_⟩
  have h2 : Module.Projective ℤ (ZMod 2) := h
  obtain ⟨s, hs⟩ := h2.out
  have h3 : (2 : ℤ) • s 1 = 0 := by
    rw [← map_smul, show (2 : ℤ) • (1 : ZMod 2) = 0 from by decide, map_zero]
  have h4 : s 1 = 0 := (smul_eq_zero.mp h3).resolve_left (by decide)
  have h5 := hs 1
  rw [h4, map_zero] at h5
  exact absurd h5 (by decide)

end Finiteness

section NonExamples

/-- `SL₂` has no nonzero object concentrated in the degree `1`: the commutator of `E` and `F`
would be both zero and the identity. -/
theorem subsingleton_of_weight_one_eq_top {k : Type u} [CommRing k] {q : kˣ}
    (V : LusztigRep sl2 k q) (h : V.weight 1 = ⊤) : Subsingleton V.V := by
  refine ⟨fun v w => ?_⟩
  have key : ∀ u : V.V, u = 0 := by
    intro u
    have hu : u ∈ V.weight 1 := h ▸ Submodule.mem_top
    have hE : V.ρ (E sl2.latticeDatum k q 0 1) u = 0 := by
      refine V.eq_zero_of_mem_weight_of_mem_weight (x := 1 + 1 • sl2.root 0) (y := 1)
        (by decide) (V.E_mem 0 1 1 u hu) (h ▸ Submodule.mem_top)
    have hF : V.ρ (F sl2.latticeDatum k q 0 1) u = 0 := by
      refine V.eq_zero_of_mem_weight_of_mem_weight (x := 1 - 1 • sl2.root 0) (y := 1)
        (by decide) (V.F_mem 0 1 1 u hu) (h ▸ Submodule.mem_top)
    exact V.eq_zero_of_E_apply_eq_zero_of_F_apply_eq_zero 0 hu rfl hE hF
  rw [key v, key w]

end NonExamples

section More

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- An object all of whose graded pieces are zero is zero. -/
theorem subsingleton_of_forall_weight_eq_bot (V : LusztigRep G k q)
    (h : ∀ x, V.weight x = ⊥) : Subsingleton V.V := by
  have h2 : (⊤ : Submodule k V.V) = ⊥ := by
    rw [← V.iSup_weight]
    exact iSup_eq_bot.mpr h
  exact ⟨fun v w => by
    have hv : v ∈ (⊥ : Submodule k V.V) := h2 ▸ Submodule.mem_top
    have hw : w ∈ (⊥ : Submodule k V.V) := h2 ▸ Submodule.mem_top
    rw [(Submodule.mem_bot k).mp hv, (Submodule.mem_bot k).mp hw]⟩

/-- Two objects with no common degree have no nonzero morphism between them. -/
theorem hom_eq_zero_of_forall_weight_eq_bot {V W : LusztigRep G k q}
    (h : ∀ x, V.weight x = ⊥ ∨ W.weight x = ⊥) (f : V ⟶ W) : f = 0 := by
  refine hom_ext (LinearMap.ext fun v => ?_)
  have hv : v ∈ ⨆ x, V.weight x := V.iSup_weight ▸ Submodule.mem_top
  refine Submodule.iSup_induction (motive := fun v => f.1 v = (0 : V ⟶ W).1 v) V.weight hv
    (fun x w hw => ?_) (by rw [map_zero, map_zero]) (fun a b ha hb => by
      rw [map_add, ha, hb, map_add])
  rcases h x with hx | hx
  · rw [hx] at hw
    rw [(Submodule.mem_bot k).mp hw, map_zero, map_zero]
  · have h2 := hom_apply_mem_weight f hw
    rw [hx] at h2
    exact (Submodule.mem_bot k).mp h2

end More

section Existence

/-- At `q = 2` over `ℚ` the quantum group of `SL₂` has an object on which `E` does not act by
zero: the vector representation. -/
theorem exists_E_apply_ne_zero :
    ∃ (V : LusztigRep sl2 ℚ (Units.mk0 2 two_ne_zero)) (v : V.V),
      V.ρ (E sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero) 0 1) v ≠ 0 := by
  refine ⟨weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl, Pi.single 1 1, fun h => ?_⟩
  have h2 := (sl2_weyl_one ℚ (Units.mk0 2 two_ne_zero)).1
  rw [h] at h2
  have h3 : (0 : ℚ) = (Pi.single 0 1 : Fin 2 → ℚ) 0 := congrFun h2 0
  rw [Pi.single_eq_same] at h3
  exact zero_ne_one h3

/-- At `q = 2` over `ℚ` the quantum group of `SL₂` has a nonzero object. -/
theorem exists_ne_zero :
    ∃ (V : LusztigRep sl2 ℚ (Units.mk0 2 two_ne_zero)) (v : V.V), v ≠ 0 := by
  obtain ⟨V, v, hv⟩ := exists_E_apply_ne_zero
  exact ⟨V, v, fun h => hv (by rw [h, map_zero])⟩

/-- For a root datum of type `B₂`, where `q_i = q ^ 2` at the long root, the trivial character
at `q = 2` over `ℚ` is a nonzero object. -/
theorem exists_ne_zero_typeB2 :
    ∃ G : ReductiveDatum (Fin 2) (Fin 2 → ℤ), G.cartan = CartanDatum.typeB2 ∧
      ∃ (V : LusztigRep G ℚ (Units.mk0 2 two_ne_zero)) (v : V.V), v ≠ 0 :=
  ⟨simplyConnected CartanDatum.typeB2 CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
      (by decide), rfl,
    ofCharacter _ ℚ _ (x := 0) (fun _ => map_zero _) ℚ, (1 : ℚ), (one_ne_zero : (1 : ℚ) ≠ 0)⟩

end Existence

end LusztigRep

namespace FreeLusztigRep

universe u

open CategoryTheory RestrictedUq ReductiveDatum

section ProjectiveNotFree

/-- The ideal `ℤ × 0` of the ring `ℤ × ℤ`, generated by `(1, 0)`. -/
def firstFactor : Ideal (ℤ × ℤ) :=
  Ideal.span {((1 : ℤ), (0 : ℤ))}

/-- The ideal `ℤ × 0` consists of the pairs with second entry `0`. -/
theorem mem_firstFactor (x : ℤ × ℤ) : x ∈ firstFactor ↔ x.2 = 0 := by
  rw [firstFactor, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · intro h
    exact ⟨x, Prod.ext (by simp) (by simp [h])⟩

/-- The ideal `ℤ × 0` of `ℤ × ℤ` is a finitely generated projective module: it is a direct
summand of the ring. -/
theorem firstFactor_finite_and_projective :
    Module.Finite (ℤ × ℤ) firstFactor ∧ Module.Projective (ℤ × ℤ) firstFactor := by
  refine ⟨Module.Finite.of_fg
    (by exact ⟨{((1 : ℤ), (0 : ℤ))}, by simp [firstFactor, Ideal.span]⟩), ?_⟩
  refine Module.Projective.of_split (Submodule.subtype firstFactor)
    (LinearMap.codRestrict firstFactor (LinearMap.mulRight (ℤ × ℤ) ((1 : ℤ), (0 : ℤ)))
      fun x => (mem_firstFactor _).2 (by simp)) ?_
  refine LinearMap.ext fun m => Subtype.ext ?_
  have h := (mem_firstFactor m.1).1 m.2
  exact Prod.ext (by simp) (by simp [h])

/-- The ideal `ℤ × 0` of `ℤ × ℤ` is not a free module: it is not zero and `(0, 1)` kills it. -/
theorem not_free_firstFactor : ¬ Module.Free (ℤ × ℤ) firstFactor := by
  intro hf
  have hc : ∀ m : firstFactor, ((0 : ℤ), (1 : ℤ)) • m = 0 := fun m =>
    Subtype.ext (Prod.ext (by simp) (by simpa using (mem_firstFactor m.1).1 m.2))
  let b := Module.Free.chooseBasis (ℤ × ℤ) firstFactor
  have hne : Nontrivial firstFactor :=
    ⟨⟨⟨((1 : ℤ), (0 : ℤ)), (mem_firstFactor _).2 rfl⟩, 0, fun h => by
      have := congrArg (fun m : firstFactor => m.1.1) h
      simp at this⟩⟩
  obtain ⟨i⟩ := b.index_nonempty
  have h1 := congrArg b.repr (hc (b i))
  rw [map_smul, b.repr_self, map_zero, Finsupp.smul_single, smul_eq_mul, mul_one] at h1
  have h2 := congrArg (fun f => (f i).2) h1
  simp at h2

end ProjectiveNotFree

section Tests

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ)

/-- The Weyl modules in rank one are objects of `Rep_q^fd(G)`. -/
theorem exists_obj_eq_weyl [Unique I] (lam : Λ) (n : ℕ) (hn : G.coroot default lam = (n : ℤ)) :
    ∃ V : FreeLusztigRep G k q, V.obj = LusztigRep.weyl G k q lam n hn :=
  ⟨⟨LusztigRep.weyl G k q lam n hn, LusztigRep.weyl_finite_and_free G k q lam n hn⟩, rfl⟩

/-- The objects of rank one of the characters of `G`, among them the trivial object, are
objects of `Rep_q^fd(G)`. -/
theorem exists_obj_eq_ofCharacter {x : Λ} (hx : ∀ i, G.coroot i x = 0) :
    ∃ V : FreeLusztigRep G k q, V.obj = LusztigRep.ofCharacter G k q hx k :=
  ⟨⟨LusztigRep.ofCharacter G k q hx k,
    inferInstanceAs (Module.Finite k k), inferInstanceAs (Module.Free k k)⟩, rfl⟩

/-- A free module of infinite rank with the trivial action is not an object of
`Rep_q^fd(G)`. -/
theorem not_exists_obj_eq_ofCharacter_finsupp [Nontrivial k] :
    ¬ ∃ V : FreeLusztigRep G k q,
      V.obj = LusztigRep.ofCharacter G k q (x := 0) (fun _ => map_zero _) (ℕ →₀ k) := by
  rintro ⟨V, hV⟩
  exact LusztigRep.not_finite_ofCharacter_finsupp G k q (hV ▸ V.property.1)

/-- Over a domain a finitely generated projective object of `Rep_q(G)` has no torsion. -/
theorem eq_zero_of_smul_eq_zero_of_projective [IsDomain k] (V : LusztigRep G k q)
    [Module.Projective k V.V] {c : k} {v : V.V} (hc : c ≠ 0) (h : c • v = 0) : v = 0 := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Projective k V.V).out
  have h1 : c • s v = 0 := by rw [← map_smul, h, map_zero]
  have h2 : s v = 0 := (smul_eq_zero.mp h1).resolve_left hc
  have h3 := hs v
  rw [h2, map_zero] at h3
  exact h3.symm

/-- Over a domain the objects of `Rep_q^fd(G)` have no torsion, as they are free: the module
`ℤ / 2` with the trivial action, which is finitely generated over `ℤ`, is not one. -/
theorem eq_zero_of_smul_eq_zero [IsDomain k] (V : FreeLusztigRep G k q) {c : k} {v : V.obj.V}
    (hc : c ≠ 0) (h : c • v = 0) : v = 0 :=
  eq_zero_of_smul_eq_zero_of_projective G k q V.obj hc h

/-- Over a field every finitely generated object of `Rep_q(G)` is an object of `Rep_q^fd(G)`:
there the subcategory is that of the objects of finite dimension. -/
theorem exists_obj_eq_of_finite {K : Type u} [Field K] (q : Kˣ) (V : LusztigRep G K q)
    [Module.Finite K V.V] : ∃ W : FreeLusztigRep G K q, W.obj = V :=
  ⟨⟨V, inferInstance, inferInstance⟩, rfl⟩

/-- Over a principal ideal domain, such as a ring of formal power series over a field, every
finitely generated projective object of `Rep_q(G)` is an object of `Rep_q^fd(G)`: it is free of
finite rank. -/
theorem exists_obj_eq_of_projective [IsDomain k] [IsPrincipalIdealRing k] (V : LusztigRep G k q)
    [Module.Finite k V.V] [Module.Projective k V.V] : ∃ W : FreeLusztigRep G k q, W.obj = V := by
  have : NoZeroSMulDivisors k V.V :=
    ⟨fun {c v} h => or_iff_not_imp_left.mpr fun hc =>
      eq_zero_of_smul_eq_zero_of_projective G k q V hc h⟩
  exact ⟨⟨V, inferInstance, Module.free_of_finite_type_torsion_free'⟩, rfl⟩

/-- An object of `Rep_q(G)` is an object of `Rep_q^fd(G)` exactly when its underlying module is
free of finite rank. -/
theorem exists_obj_eq_iff (V : LusztigRep G k q) :
    (∃ W : FreeLusztigRep G k q, W.obj = V) ↔ Module.Finite k V.V ∧ Module.Free k V.V :=
  ⟨fun ⟨W, hW⟩ => hW ▸ W.property, fun h => ⟨⟨V, h⟩, rfl⟩⟩

/-- The morphisms of `Rep_q^fd(G)` are those of `Rep_q(G)`: the inclusion is full and
faithful. -/
theorem full_and_faithful_ι :
    (ObjectProperty.ι fun V : LusztigRep G k q =>
        Module.Finite k V.V ∧ Module.Free k V.V).Full ∧
      (ObjectProperty.ι fun V : LusztigRep G k q =>
        Module.Finite k V.V ∧ Module.Free k V.V).Faithful :=
  ⟨inferInstance, inferInstance⟩

/-- Over `ℤ × ℤ` the ideal `ℤ × 0` with the trivial action of the quantum group at `q = 1`, in
degree `0`, is a finitely generated projective object of `Rep_q(G)` that is not an object of
`Rep_q^fd(G)`: it is not free. -/
theorem finite_projective_and_not_exists_obj_eq_ofCharacter_firstFactor :
    (Module.Finite (ℤ × ℤ) firstFactor ∧ Module.Projective (ℤ × ℤ) firstFactor) ∧
      ¬ ∃ V : FreeLusztigRep G (ℤ × ℤ) 1,
        V.obj = LusztigRep.ofCharacter G (ℤ × ℤ) 1 (x := 0) (fun _ => map_zero _)
          firstFactor := by
  refine ⟨firstFactor_finite_and_projective, ?_⟩
  rintro ⟨V, hV⟩
  have h : Module.Free (ℤ × ℤ)
      (LusztigRep.ofCharacter G (ℤ × ℤ) 1 (x := 0) (fun _ => map_zero _) firstFactor).V :=
    hV ▸ V.property.2
  exact not_free_firstFactor h

/-- Every graded piece of an object of `Rep_q^fd(G)` is finitely generated. -/
theorem finite_weight (V : FreeLusztigRep G k q) (x : Λ) : Module.Finite k (V.obj.weight x) := by
  have hc : IsCompl (V.obj.weight x) (⨆ y, ⨆ (_ : y ≠ x), V.obj.weight y) := by
    refine ⟨V.obj.iSupIndep_weight x, codisjoint_iff.mpr (top_unique ?_)⟩
    rw [← V.obj.iSup_weight]
    refine iSup_le fun y => ?_
    by_cases h : y = x
    · rw [h]
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le y h le_rfl)
  exact Module.Finite.of_surjective (Submodule.projectionOnto _ _ hc)
    (Submodule.projectionOnto_surjective hc)

/-- An object of `Rep_q^fd(G)` has only finitely many degrees: the sum of infinitely many
characters, though each of its pieces is of finite rank, is not one. -/
theorem finite_setOf_weight_ne_bot (V : FreeLusztigRep G k q) :
    {x | V.obj.weight x ≠ ⊥}.Finite := by
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _
    ((Submodule.fg_iff_compact _).1 (Module.Finite.fg_top (R := k) (M := V.obj.V))) V.obj.weight
    V.obj.iSup_weight.ge
  refine s.finite_toSet.subset fun x hx => by_contra fun h => hx ?_
  refine disjoint_self.1 ((V.obj.iSupIndep_weight x).mono_right ((le_top.trans hs).trans ?_))
  exact iSup₂_le fun y hy => le_iSup₂_of_le y (fun e => h (e ▸ hy)) le_rfl

end Tests

end FreeLusztigRep

end QuantumGroup

namespace QuantumGroup

namespace LusztigRep

open RestrictedUq

section Primitive

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q)

/-- A nonzero object has a nonzero vector of some degree. -/
theorem exists_mem_weight_ne_zero [Nontrivial V.V] :
    ∃ (x : Λ) (v : V.V), v ∈ V.weight x ∧ v ≠ 0 := by
  by_contra h
  refine not_subsingleton V.V (subsingleton_of_forall_weight_eq_bot V fun x =>
    (Submodule.eq_bot_iff _).mpr fun v hv => ?_)
  by_contra hv0
  exact h ⟨x, v, hv, hv0⟩

/-- In a nonzero object there is, for every index `i`, a nonzero vector of some degree that all
the divided powers `E_i^(s)`, `s ≠ 0`, kill: the last nonzero vector `E_i^(r) v` of a nonzero
vector `v` of some degree. -/
theorem exists_ne_zero_forall_E_apply_eq_zero [Nontrivial V.V] (i : I) :
    ∃ (x : Λ) (v : V.V), v ∈ V.weight x ∧ v ≠ 0 ∧
      ∀ s : ℕ, s ≠ 0 → V.ρ (E G.latticeDatum k q i s) v = 0 := by
  obtain ⟨x, v, hv, hv0⟩ := exists_mem_weight_ne_zero V
  have hne : (V.finite_E i v).toFinset.Nonempty :=
    ⟨0, (Set.Finite.mem_toFinset _).mpr (by
      change V.ρ (E G.latticeDatum k q i 0) v ≠ 0
      rwa [E_zero, map_one, Module.End.one_apply])⟩
  obtain ⟨hr, hmax⟩ := Finset.isGreatest_max' _ hne
  set r := (V.finite_E i v).toFinset.max' hne
  refine ⟨x + r • G.root i, V.ρ (E G.latticeDatum k q i r) v, V.E_mem i r x v hv,
    (Set.Finite.mem_toFinset _).mp hr, fun s hs => ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, E_mul_E, map_smul, LinearMap.smul_apply]
  have h0 : V.ρ (E G.latticeDatum k q i (s + r)) v = 0 := by
    by_contra h
    have := hmax ((Set.Finite.mem_toFinset _).mpr h)
    omega
  rw [h0, smul_zero]

/-- In a nonzero object there is, for every index `i`, a nonzero vector of some degree that all
the divided powers `F_i^(s)`, `s ≠ 0`, kill: the last nonzero vector `F_i^(r) v` of a nonzero
vector `v` of some degree. -/
theorem exists_ne_zero_forall_F_apply_eq_zero [Nontrivial V.V] (i : I) :
    ∃ (x : Λ) (v : V.V), v ∈ V.weight x ∧ v ≠ 0 ∧
      ∀ s : ℕ, s ≠ 0 → V.ρ (F G.latticeDatum k q i s) v = 0 := by
  obtain ⟨x, v, hv, hv0⟩ := exists_mem_weight_ne_zero V
  have hne : (V.finite_F i v).toFinset.Nonempty :=
    ⟨0, (Set.Finite.mem_toFinset _).mpr (by
      change V.ρ (F G.latticeDatum k q i 0) v ≠ 0
      rwa [F_zero, map_one, Module.End.one_apply])⟩
  obtain ⟨hr, hmax⟩ := Finset.isGreatest_max' _ hne
  set r := (V.finite_F i v).toFinset.max' hne
  refine ⟨x - r • G.root i, V.ρ (F G.latticeDatum k q i r) v, V.F_mem i r x v hv,
    (Set.Finite.mem_toFinset _).mp hr, fun s hs => ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, F_mul_F, map_smul, LinearMap.smul_apply]
  have h0 : V.ρ (F G.latticeDatum k q i (s + r)) v = 0 := by
    by_contra h
    have := hmax ((Set.Finite.mem_toFinset _).mpr h)
    omega
  rw [h0, smul_zero]

end Primitive

section Generic

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- **The objects at a generic parameter.**  Let `q` be transcendental.  A module over the quantum
group `U_q(𝔤)` of Drinfeld and Jimbo, with generators `E_i`, `F_i` and `K_μ`, underlies an object
of `Rep_q(G)` exactly when it is spanned by vectors on which the `K_μ` act by `q ^ ⟨x, μ⟩` for a
weight `x` of `G` and every vector lies in a submodule of finite dimension. -/
theorem exists_equiv_iff_of_transcendental (hq : Transcendental ℤ (q : k)) {W : Type u}
    [AddCommGroup W] [Module k W] (τ : Uq k q G.latticeDatum →ₐ[k] Module.End k W) :
    (∃ (V : LusztigRep G k q) (e : W ≃ₗ[k] V.V), ∀ w,
        (∀ i, e (τ (Uq.E k q _ i) w) = V.ρ (E G.latticeDatum k q i 1) (e w)) ∧
        (∀ i, e (τ (Uq.F k q _ i) w) = V.ρ (F G.latticeDatum k q i 1) (e w)) ∧
        ∀ μ, e (τ (Uq.K k q _ μ) w) = V.ρ (K G.latticeDatum k q μ) (e w)) ↔
      Submodule.span k {w | ∃ x : Λ, ∀ μ : Λ →+ ℤ,
        τ (Uq.K k q _ μ) w = ((q ^ μ x : kˣ) : k) • w} = ⊤ ∧
      ∀ w, ∃ N : Submodule k W, w ∈ N ∧ Module.Finite k N ∧ ∀ u, ∀ n ∈ N, τ u n ∈ N := by
  have hq' : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1 := fun n hn h =>
    hq ⟨Polynomial.X ^ n - 1, Polynomial.X_pow_sub_C_ne_zero hn.bot_lt 1, by
      simp [← Units.val_pow_eq_pow_val, h]⟩
  constructor
  · rintro ⟨V, e, he⟩
    have hd i : ((q ^ G.cartan.d i : kˣ) : k) - (((q ^ G.cartan.d i)⁻¹ : kˣ) : k) ≠ 0 :=
      val_pow_sub_inv_ne_zero hq' (G.cartan.d_pos i)
    have he' u w : e (τ u w) = V.ρ (ofUq G.latticeDatum k q hd u) (e w) := by
      have h : ((e.conjAlgEquiv k).toAlgHom.comp τ) = V.ρ.comp (ofUq G.latticeDatum k q hd) :=
        Uq.hom_ext (fun i => LinearMap.ext fun v => by simpa using (he (e.symm v)).1 i)
          (fun i => LinearMap.ext fun v => by simpa using (he (e.symm v)).2.1 i)
          fun μ => LinearMap.ext fun v => by simpa using (he (e.symm v)).2.2 μ
      simpa using LinearMap.congr_fun (AlgHom.congr_fun h u) (e w)
    refine ⟨eq_top_iff.2 fun w _ => ?_, fun w => ?_⟩
    · have hle : ⨆ x, V.weight x ≤ (Submodule.span k {w | ∃ x : Λ, ∀ μ : Λ →+ ℤ,
          τ (Uq.K k q _ μ) w = ((q ^ μ x : kˣ) : k) • w}).comap e.symm.toLinearMap :=
        iSup_le fun x v hv => Submodule.subset_span ⟨x, fun μ => e.injective (by
          rw [(he _).2.2, map_smul]
          simpa using V.K_apply μ x v hv)⟩
      have h := hle (V.iSup_weight ▸ Submodule.mem_top (x := e w))
      rwa [Submodule.mem_comap, LinearEquiv.coe_coe, e.symm_apply_apply] at h
    · obtain ⟨X, f, -, hf⟩ := V.exists_freeLusztigRep_hom hq' {e w}
      have := X.property.1
      refine ⟨(LinearMap.range f.1).map e.symm.toLinearMap,
        ⟨e w, hf _ (Finset.mem_singleton_self _), e.symm_apply_apply w⟩, inferInstance, ?_⟩
      rintro u _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨_, ⟨X.obj.ρ (ofUq G.latticeDatum k q hd u) y, rfl⟩, e.injective ?_⟩
      rw [he', LinearEquiv.coe_coe, e.apply_symm_apply, e.apply_symm_apply]
      exact LinearMap.congr_fun (f.2.1 _) y
  · rintro ⟨hspan, hfin⟩
    let σ := τ.comp (toUq G.latticeDatum q hq)
    have hσ : ⨆ x, torusWeight σ x = ⊤ := by
      refine eq_top_iff.2 (hspan ▸ Submodule.span_le.2 ?_)
      rintro w ⟨x, hx⟩
      refine Submodule.mem_iSup_of_mem x (mem_torusWeight.2 fun μ => ?_)
      rw [AlgHom.comp_apply, toUq_K, hx]
    refine ⟨ofTorusWeight hq' σ hσ fun w => ?_, LinearEquiv.refl k W, fun w => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨N, hw, hN, h⟩ := hfin w
      exact ⟨N, hw, hN, fun a => h _⟩
    · intro i
      exact (congrArg (fun u => τ u w) (toUq_E G.latticeDatum q hq i)).symm
    · intro i
      exact (congrArg (fun u => τ u w) (toUq_F G.latticeDatum q hq i)).symm
    · intro μ
      exact (congrArg (fun u => τ u w) (toUq_K G.latticeDatum q hq μ)).symm

/-- When `q` is not a root of unity the grading is determined by the action: the morphisms are the
linear maps that commute with the `E_i`, the `F_i` and the `K_μ`. -/
theorem exists_hom_iff_of_not_root_of_unity (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {V W : LusztigRep G k q} (f : V.V →ₗ[k] W.V) :
    (∃ g : V ⟶ W, g.1 = f) ↔
      (∀ i v, f (V.ρ (E G.latticeDatum k q i 1) v) = W.ρ (E G.latticeDatum k q i 1) (f v)) ∧
      (∀ i v, f (V.ρ (F G.latticeDatum k q i 1) v) = W.ρ (F G.latticeDatum k q i 1) (f v)) ∧
      ∀ μ v, f (V.ρ (K G.latticeDatum k q μ) v) = W.ρ (K G.latticeDatum k q μ) (f v) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun i => hom_apply_rho g _, fun i => hom_apply_rho g _, fun μ => hom_apply_rho g _⟩
  · rintro ⟨hE, hF, hK⟩
    have hpow (a) (ha : ∀ v, f (V.ρ a v) = W.ρ a (f v)) (r : ℕ) (v : V.V) :
        f (V.ρ (a ^ r) v) = W.ρ (a ^ r) (f v) := by
      induction r generalizing v with
      | zero => simp
      | succ r ih => simp only [pow_succ, map_mul, Module.End.mul_apply, ih, ha]
    refine exists_hom_of_generators f (fun i r => LinearMap.ext fun v => ?_)
      (fun i r => LinearMap.ext fun v => ?_) (fun μ => LinearMap.ext fun v => hK μ v)
      fun x v hv => ?_
    · have h := hpow _ (hE i) r v
      simp only [E_one_pow, map_smul, LinearMap.smul_apply] at h
      exact smul_right_injective _ (qFactorial_d_ne_zero hq i r) h
    · have h := hpow _ (hF i) r v
      simp only [F_one_pow, map_smul, LinearMap.smul_apply] at h
      exact smul_right_injective _ (qFactorial_d_ne_zero hq i r) h
    · rw [← torusWeight_eq_weight hq, mem_torusWeight]
      intro μ
      rw [← hK, V.K_apply μ x v hv, map_smul]

end Generic

end LusztigRep

end QuantumGroup
