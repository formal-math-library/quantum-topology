/-
Tests for simplicial cochains as alternating functions.
-/
import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Published2.SimplicialCup.Alternating
import Canon.Published2.Topology.SimplicialCohomology.Sanity
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# Tests for simplicial cochains as alternating functions

* The alternating cochain has the given values on increasing lists and changes by the sign of a
  permutation of the list; every alternating function that vanishes off the simplices arises, from
  exactly one cochain.
* The formula as a signed sum over the permutations.
* The signs of an orientation of a triangulation are the alternating cochain of its signs on the
  increasing lists.
* The values of a cochain on the six lists of the vertices of a triangle.
-/

namespace Published2.SimplicialCup.AlternatingSanity

open Published2.SimplicialCohomology.Tests

universe u v w

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V}
  {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A] {n : ℕ}

/-- Value. On the increasing list of the vertices of a simplex the alternating cochain has the value
of the cochain. -/
theorem alternate_vertex (φ : (K.simplicialChainComplex R).X n →ₗ[R] A) (s : K.Simplex n) :
    alternate φ s.vertex = value K R A φ s := by
  have hs : Finset.univ.image s.vertex = s.vertices := Finset.coe_injective (by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Finset.range_orderEmbOfFin s.vertices s.card_eq)
  rw [alternate, dif_pos ⟨s.vertex.injective, hs ▸ s.mem⟩,
    Tuple.sort_eq_refl_iff_monotone.2 s.vertex.monotone, Equiv.Perm.sign_refl, one_smul]
  exact congrArg (value K R A φ) (AbstractSimplicialComplex.Simplex.ext hs)

/-- Property. A permutation of the list changes the value by its sign. -/
theorem alternate_comp_perm (φ : (K.simplicialChainComplex R).X n →ₗ[R] A) (v : Fin (n + 1) → V)
    (π : Equiv.Perm (Fin (n + 1))) :
    alternate φ (v ∘ π) = Equiv.Perm.sign π • alternate φ v := by
  have himage : Finset.univ.image (v ∘ π) = Finset.univ.image v := Finset.coe_injective (by
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, π.surjective.range_comp])
  by_cases h : Function.Injective v ∧ Finset.univ.image v ∈ K
  · have hsort : Tuple.sort (v ∘ π) = π⁻¹ * Tuple.sort v := by
      have h₁ := Tuple.comp_perm_comp_sort_eq_comp_sort (f := v) (σ := π)
      exact Equiv.ext fun i => (π.symm_apply_apply _).symm.trans
        (congrArg π.symm (h.1 (congrFun h₁ i)))
    have h' : Function.Injective (v ∘ π) ∧ Finset.univ.image (v ∘ π) ∈ K :=
      ⟨h.1.comp π.injective, himage ▸ h.2⟩
    rw [alternate, alternate, dif_pos h, dif_pos h', hsort, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_inv, mul_smul]
    simp only [himage]
  · have h' : ¬ (Function.Injective (v ∘ π) ∧ Finset.univ.image (v ∘ π) ∈ K) := fun h' =>
      h ⟨(Function.Injective.of_comp_iff' v π.bijective).1 h'.1, himage ▸ h'.2⟩
    rw [alternate, alternate, dif_neg h, dif_neg h', smul_zero]

/-- Value. The alternating cochain vanishes on the lists that do not list a simplex. -/
theorem alternate_eq_zero (φ : (K.simplicialChainComplex R).X n →ₗ[R] A) {v : Fin (n + 1) → V}
    (h : ¬ (Function.Injective v ∧ Finset.univ.image v ∈ K)) : alternate φ v = 0 :=
  dif_neg h

/-- A list of the vertices of a simplex, sorted, is the increasing list of its vertices. -/
theorem exists_comp_sort_eq_vertex {v : Fin (n + 1) → V}
    (h : Function.Injective v ∧ Finset.univ.image v ∈ K) :
    ∃ s : K.Simplex n, v ∘ Tuple.sort v = s.vertex :=
  ⟨⟨Finset.univ.image v, h.2, by rw [Finset.card_image_of_injective _ h.1, Finset.card_fin]⟩,
    funext fun i => (Finset.orderEmbOfFin_eq_of_strictMono _
      (fun x => Finset.mem_image_of_mem v (Finset.mem_univ _))
      ((Tuple.monotone_sort v).strictMono_of_injective (h.1.comp (Tuple.sort v).injective)) i).symm⟩

/-- Property. The alternating functions of lists of `n + 1` vertices that vanish off the simplices
are those of the simplicial `n`-cochains, each of exactly one. -/
theorem existsUnique_alternate (f : (Fin (n + 1) → V) → A)
    (hf : ∀ v (π : Equiv.Perm (Fin (n + 1))), f (v ∘ π) = Equiv.Perm.sign π • f v)
    (h0 : ∀ v, ¬ (Function.Injective v ∧ Finset.univ.image v ∈ K) → f v = 0) :
    ∃! φ : (K.simplicialChainComplex R).X n →ₗ[R] A, ∀ v, alternate φ v = f v := by
  refine ⟨ofValues K R A fun s => f s.vertex, fun v => ?_, fun ψ hψ => ext_value R fun s => ?_⟩
  · by_cases h : Function.Injective v ∧ Finset.univ.image v ∈ K
    · obtain ⟨s, hs⟩ := exists_comp_sort_eq_vertex h
      have h₁ := alternate_comp_perm (ofValues K R A fun s : K.Simplex n => f s.vertex) v
        (Tuple.sort v)
      rw [hs, alternate_vertex, value_ofValues, ← hs, hf] at h₁
      exact (smul_left_cancel _ h₁).symm
    · rw [alternate_eq_zero _ h, h0 v h]
  · rw [← alternate_vertex, hψ, value_ofValues]

/-- Property. The alternating cochain is the signed sum over the permutations of the list, of the
function that has the values of the cochain on the increasing lists of vertices of simplices and is
zero on all other lists. -/
theorem alternate_eq_sum (φ : (K.simplicialChainComplex R).X n →ₗ[R] A)
    (c : (Fin (n + 1) → V) → A) (hc : ∀ s : K.Simplex n, c s.vertex = value K R A φ s)
    (h0 : ∀ v : Fin (n + 1) → V, (∀ s : K.Simplex n, v ≠ s.vertex) → c v = 0)
    (v : Fin (n + 1) → V) :
    alternate φ v = ∑ π : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign π • c (v ∘ π) := by
  by_cases h : ∃ (σ : Equiv.Perm (Fin (n + 1))) (s : K.Simplex n), v ∘ σ = s.vertex
  · obtain ⟨σ, s, hs⟩ := h
    rw [Finset.sum_eq_single σ, hs, hc, ← alternate_vertex, ← hs, alternate_comp_perm, smul_smul,
      Int.units_mul_self, one_smul]
    · refine fun π _ hπ => (congrArg _ (h0 _ fun t ht => hπ ?_)).trans (smul_zero _)
      have hst : t = s := AbstractSimplicialComplex.Simplex.ext (Finset.coe_injective (by
        rw [← Finset.range_orderEmbOfFin t.vertices t.card_eq,
          ← Finset.range_orderEmbOfFin s.vertices s.card_eq]
        change Set.range t.vertex = Set.range s.vertex
        rw [← ht, ← hs, π.surjective.range_comp, σ.surjective.range_comp]))
      have hv : Function.Injective v :=
        (Function.Injective.of_comp_iff' v σ.bijective).1 (hs ▸ s.vertex.injective)
      rw [hst, ← hs] at ht
      exact Equiv.ext fun i => hv (congrFun ht i)
    · exact fun hσ => absurd (Finset.mem_univ σ) hσ
  · rw [Finset.sum_eq_zero fun π _ => (congrArg _ (h0 _ fun s hs => h ⟨π, s, hs⟩)).trans
      (smul_zero _)]
    exact alternate_eq_zero φ fun hv => h ⟨_, exists_comp_sort_eq_vertex hv⟩

section Orientation

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- The simplices of the complex of the vertices are the simplices of the triangulation. -/
theorem mem_abstractComplex (K : Geometry.SimplicialComplex ℝ E) (s : Finset K.vertices) :
    s ∈ K.abstractComplex ↔ s.map (Function.Embedding.subtype _) ∈ K.faces :=
  Iff.rfl

/-- Link (orientations of triangulations). The signs of an orientation of the `n`-simplices of a
triangulation, on all lists of vertices, are the alternating cochain of its signs on the increasing
lists. -/
theorem orientation_eq_alternate (K : Geometry.SimplicialComplex ℝ E) [LinearOrder K.vertices]
    (ω : K.Orientation n) (v : Fin (n + 1) → K.vertices) :
    (ω.toFun fun i => (v i : E)) = alternate
      (ofValues K.abstractComplex ℤ ℤ fun s => ω.toFun fun i => (s.vertex i : E)) v := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_alternate (K := K.abstractComplex) (R := ℤ)
    (fun v : Fin (n + 1) → K.vertices => ω.toFun fun i => (v i : E))
    (fun v π => ω.toFun_comp_perm (fun i => (v i : E)) π)
    (fun v hv => ω.toFun_eq_zero _ fun h => hv
      ⟨fun i j hij => h.1 (congrArg Subtype.val hij), by
        rw [mem_abstractComplex]
        convert h.2 using 1
        ext x
        simp⟩)
  have hφ' : φ = ofValues K.abstractComplex ℤ ℤ fun s => ω.toFun fun i => (s.vertex i : E) :=
    ext_value ℤ fun s => by rw [← alternate_vertex, hφ, value_ofValues]
  rw [← hφ', hφ]

end Orientation

section Triangle

/-- Example. The cochain with the value `1` on the triangle `⟨0, 1, 2⟩` has the value `-1` on the
oriented triangle `[1, 0, 2]`. -/
theorem alternate_one_zero_two :
    alternate (K := (⊤ : AbstractSimplicialComplex (Fin 3))) (R := ℤ) (n := 2)
      (Finsupp.linearCombination ℤ fun _ => (1 : ℤ)) ![1, 0, 2] = -1 := by
  let s : (⊤ : AbstractSimplicialComplex (Fin 3)).Simplex 2 :=
    ⟨Finset.univ, Finset.univ_nonempty, rfl⟩
  have hs : (s.vertex : Fin 3 → Fin 3) = id := funext fun i =>
    Finset.orderEmbOfFin_eq_of_strictMono s.card_eq (fun _ => Finset.mem_univ _) strictMono_id i
  have h : (![1, 0, 2] : Fin 3 → Fin 3) = s.vertex ∘ Equiv.swap 0 1 := by
    rw [hs]
    decide
  refine (congrArg (alternate _) h).trans ((alternate_comp_perm _ _ _).trans ?_)
  refine (congrArg₂ (· • ·) (Equiv.Perm.sign_swap (by decide)) ((alternate_vertex _ s).trans
    ((Finsupp.linearCombination_single ℤ 1 s).trans (one_smul ℤ _)))).trans ?_
  rfl

/-- Example. It has the value `0` on the list `0, 0, 1`, which has a repeated vertex. -/
theorem alternate_zero_zero_one :
    alternate (K := (⊤ : AbstractSimplicialComplex (Fin 3))) (R := ℤ) (n := 2)
      (Finsupp.linearCombination ℤ fun _ => (1 : ℤ)) ![0, 0, 1] = 0 :=
  alternate_eq_zero _ fun h => absurd (h.1 (show ![0, 0, 1] (0 : Fin 3) = ![0, 0, 1] 1 from rfl))
    (by decide)

end Triangle

end Published2.SimplicialCup.AlternatingSanity
