import Canon.Lemmas.Links3.QuantumGroup.SimpleWeightRep
import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Published3.QuantumGroup.SimpleHighestWeight

/-!
# Simple representations with a highest weight vector, tested

* The vectors `F_{i₁} ⋯ F_{iₙ} v` span the representation, and the elements `K_μ` act on `v` by the
  highest weight.
* If no sum of simple roots is zero, the vectors of weight `x` are the multiples of `v`, and the
  coefficient `φ` is unique.
* The vector representation of quantum `sl₂` is simple with the first basis vector as its highest
  weight vector; the second one is not a highest weight vector.
* A sum of two lines of the same weight of a torus is not simple.
-/

namespace Published3.QuantumGroup.SimpleHighestWeightTest

universe u

open _root_.QuantumGroup WeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ} {M : WeightRep D k q}
  {x : X} {v : M.V} {φ φ' : Module.Dual k M.V}

/-- The representation is spanned by the vectors `F_{i₁} ⋯ F_{iₙ} v`. -/
theorem span_eq_top (hM : M.IsSimpleHighest x v) :
    Submodule.span k (Set.range fun w : List I => (w.map M.F).prod v) = ⊤ := by
  refine ((simple_iff.1 hM.simple).2
    (M.highestWeightSubrepresentation hM.mem_weight hM.E_eq_zero)).resolve_left fun h0 => ?_
  have hv : v ∈ (⊥ : Submodule k M.V) := h0 ▸ Submodule.subset_span ⟨[], rfl⟩
  exact hM.ne_zero ((Submodule.mem_bot k).1 hv)

/-- The element `K_μ` of a coweight `μ` multiplies the highest weight vector by `q ^ ⟨μ, x⟩`. -/
theorem K_vector (hM : M.IsSimpleHighest x v) (μ : X →+ ℤ) :
    M.K μ v = ((q ^ μ x : kˣ) : k) • v :=
  M.K_apply μ hM.mem_weight

variable (M x) in
/-- The zero vector is not a highest weight vector. -/
theorem not_isSimpleHighest_zero : ¬ M.IsSimpleHighest x 0 := fun hM =>
  hM.ne_zero rfl

/-- The highest weight vector is the only one up to a scalar: if no sum of simple roots is zero, a
vector `w` of weight `x` is the multiple `φ w` of `v`. -/
theorem eq_smul (hα : ∀ l : List I, l ≠ [] → (l.map α).sum ≠ 0)
    (hM : M.IsHighestCoefficient x v φ) {w : M.V} (hw : w ∈ M.weight x) : w = φ w • v := by
  have h1 : Submodule.span k (Set.range fun l : List I => (l.map M.F).prod v) ≤
      Submodule.span k {v} ⊔ ⨆ (y) (_ : y ≠ x), M.weight y := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = []
    · subst hl
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem (x - (l.map α).sum)
        (Submodule.mem_iSup_of_mem (fun h0 => hα l hl (sub_eq_self.1 h0))
          (M.word_F_mem hM.mem_weight l)))
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1
    (h1 (span_eq_top hM.toIsSimpleHighest ▸ (Submodule.mem_top : w ∈ ⊤)))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  have hz0 : z = 0 := Submodule.disjoint_def.1 (iSupIndep_def.1 M.iSupIndep_weight x) z
    ((Submodule.add_mem_iff_right _ (Submodule.smul_mem _ c hM.mem_weight)).1 hw) hz
  rw [hz0, add_zero, map_smul, hM.apply_vector, smul_eq_mul, mul_one]

/-- If no sum of simple roots is zero, the coefficient is determined by the highest weight
vector. -/
theorem coefficient_unique (hα : ∀ l : List I, l ≠ [] → (l.map α).sum ≠ 0)
    (hM : M.IsHighestCoefficient x v φ) (hM' : M.IsHighestCoefficient x v φ') : φ = φ' :=
  M.linearMap_ext fun y w hw => by
    by_cases hy : y = x
    · subst hy
      rw [eq_smul hα hM hw, map_smul, map_smul, hM.apply_vector, hM'.apply_vector]
    · rw [hM.apply_eq_zero y hy w hw, hM'.apply_eq_zero y hy w hw]

/-- The coefficient of `v` in `E_i F_i v` is the quantum integer `[⟨h i, x⟩]`. -/
theorem apply_E_F (hM : M.IsHighestCoefficient x v φ) (i : I) :
    φ (M.E i (M.F i v)) = qInt (q ^ C.d i) (h i x) := by
  have h1 := M.lie_self i x v hM.mem_weight
  rw [hM.E_eq_zero i, map_zero, sub_zero] at h1
  rw [h1, map_smul, hM.apply_vector, smul_eq_mul, mul_one]

end General

/-- The vector representation of quantum `sl₂` is the simple representation of highest weight `1`,
with the first basis vector as its highest weight vector and the first coordinate as the
coefficient. -/
theorem isHighestCoefficient_vectorRep (k : Type u) [Field k] (q : kˣ) :
    (vectorRep k q).IsHighestCoefficient 1 (![1, 0] : Fin 2 → k) (firstCoord k q) :=
  ⟨⟨simple_vectorRep k q, fun h => one_ne_zero (congrFun h 0),
    (mem_vectorRep_weight k q).2 ⟨fun h => absurd rfl h, fun _ => rfl⟩,
    fun i => (vectorRep_E k q i _).trans (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))⟩, rfl,
    fun _ hy _ hw => ((mem_vectorRep_weight k q).1 hw).1 (Ne.symm hy)⟩

/-- The second basis vector of the vector representation is not a highest weight vector. -/
theorem not_isSimpleHighest_second (k : Type u) [Field k] (q : kˣ) :
    ¬ (vectorRep k q).IsSimpleHighest (-1) (![0, 1] : Fin 2 → k) := fun h => by
  have h1 := h.E_eq_zero ()
  rw [vectorRep_E] at h1
  exact one_ne_zero (congrFun h1 0)

/-- A sum of two lines of weight `0` of a torus is not simple. -/
theorem not_isSimpleHighest_torusRep (k : Type u) [Field k] (q : kˣ) :
    ¬ (torusRep k q ![(0 : ℤ), 0]).IsSimpleHighest 0 (![1, 0] : Fin 2 → k) := fun h => by
  have hφ : (torusRep k q ![(0 : ℤ), 0]).IsHighestCoefficient 0 (![1, 0] : Fin 2 → k)
      (LinearMap.proj 0 : (Fin 2 → k) →ₗ[k] k) :=
    ⟨h, rfl, fun _ hy _ hw => (mem_coordDegree k _).1 hw 0 (Ne.symm hy)⟩
  have h1 := eq_smul (fun l hl => absurd (List.eq_nil_of_length_eq_zero (by
    cases l with
    | nil => rfl
    | cons i => exact i.elim)) hl) hφ (w := (![0, 1] : Fin 2 → k))
    ((mem_coordDegree k _).2 (Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩))
  have h2 : (1 : k) = 0 * 0 := congrFun h1 1
  exact one_ne_zero (h2.trans (mul_zero 0))

end Published3.QuantumGroup.SimpleHighestWeightTest
