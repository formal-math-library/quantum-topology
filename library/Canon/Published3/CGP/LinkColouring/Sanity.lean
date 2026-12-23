/-
Tests for the renormalised invariant of links coloured by formal linear combinations of modules.
-/
import Canon.Published3.CGP.LinkColouring
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.RenormalizedUnique
import Canon.Lemmas.CGP.RoundAnnulusValue

/-!
# Tests for `Published3.IsLinkColouredValue`

* Without link components this is the value of `F'` on the graph; with Kirby colours it is the
  number `F'(L ∪ T)` of the surgery formula.
* With single modules as colours the value is that of the recoloured graph.
* The flat unknot coloured by `a V_α + b V_β` has the value `a d(α) + b d(β)` and no other.
* There is at most one value; a component coloured by the combination `0` makes it `0`; the value
  is multiplied by `a` when the colour of one component is, and it is additive in that colour.
* There is no value for `r = 1`, nor for the unknot coloured by a module that is not projective.
-/

namespace Published3.LinkColouringSanity

open QuantumGroup UnrolledSl2 RibbonGraphB CategoryTheory Finset _root_.CGP

variable {r : ℕ} [NeZero r]

/-- Value. When no component of a link is singled out, the values are those of `F'` on the graph. -/
theorem isLinkColouredValue_zero_iff {Λ : ClosedDiagram r} (κ : Fin 0 → Fin Λ.graph.ribbons)
    (c : Fin 0 → WeightModuleB r →₀ ℂ) (x : ℂ) :
    IsLinkColouredValue r Λ κ c x ↔ IsRenormalizedValue r Λ x :=
  isColouredValue_zero_iff κ c x

/-- Value. With the Kirby colours `Ω_{α i}` as colours of the components, the value is the number
`F'(L ∪ T)` of the surgery formula of Costantino, Geer and Patureau-Mirand. -/
theorem isLinkColouredValue_kirbyColor {n : ℕ} {Λ : ClosedDiagram r}
    (κ : Fin n → Fin Λ.graph.ribbons) (α : Fin n → ℂ) (x : ℂ) :
    IsLinkColouredValue r Λ κ (fun i => kirbyColor r (α i)) x ↔ IsKirbyColouredValue r Λ κ α x :=
  Iff.rfl

/-- Property. There is at most one value. -/
theorem isLinkColouredValue_unique {n : ℕ} {Λ : ClosedDiagram r} {κ : Fin n → Fin Λ.graph.ribbons}
    {c : Fin n → WeightModuleB r →₀ ℂ} {x y : ℂ} (hx : IsLinkColouredValue r Λ κ c x)
    (hy : IsLinkColouredValue r Λ κ c y) : x = y :=
  IsColouredValue.unique hx hy

/-- Value, one component. The flat unknot coloured by the combination `c` of modules has the value
`∑_U c(U) F'(U)`, where `F'(U)` is the value of the flat unknot coloured by `U`. -/
theorem isLinkColouredValue_unknot (hr : 2 ≤ r) (X : WeightModuleB r)
    (κ : Fin 1 → Fin (Diagram.roundAnnulus X true).graph.ribbons) (c : WeightModuleB r →₀ ℂ)
    (y : WeightModuleB r → ℂ)
    (hy : ∀ U ∈ c.support, IsRenormalizedValue r (Diagram.roundAnnulus U true) (y U)) :
    IsLinkColouredValue r (Diagram.roundAnnulus X true) κ (fun _ => c)
      (c.sum fun U a => a * y U) := by
  refine ⟨hr, fun V => y (V 0), fun V hV => ?_, ?_⟩
  · have h0 : V 0 ∈ c.support := Fintype.mem_piFinset.1 hV 0
    have hV' : V = fun _ => V 0 := funext fun i => congrArg V (Subsingleton.elim i 0)
    refine ⟨Diagram.roundAnnulus (V 0) true, ?_, hy _ h0⟩
    rw [hV']
    exact Diagram.isRecolouring_roundAnnulus (V 0) X true κ
  · rw [sum_piFinset_fin_one]
    simp [Finsupp.sum]

/-- Value, the flat unknot coloured by `a V_α + b V_β`. Its value is `a d(α) + b d(β)`, and it has
no other, for different `α` and `β` in `(ℂ ∖ ℤ) ∪ rℤ`. -/
theorem isLinkColouredValue_unknot_pair (hr : 2 ≤ r) (X : WeightModuleB r)
    (κ : Fin 1 → Fin (Diagram.roundAnnulus X true).graph.ribbons) {α β : ℂ} (hαβ : α ≠ β)
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (hβ : (∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r)
    (a b x : ℂ) :
    IsLinkColouredValue r (Diagram.roundAnnulus X true) κ
        (fun _ => Finsupp.single (typicalModule r α) a + Finsupp.single (typicalModule r β) b) x ↔
      x = a * modifiedDim r α + b * modifiedDim r β := by
  classical
  have hne : typicalModule r α ≠ typicalModule r β := fun h =>
    hαβ (typicalModule_injective (NeZero.ne r) h)
  have h := isLinkColouredValue_unknot hr X κ
    (Finsupp.single (typicalModule r α) a + Finsupp.single (typicalModule r β) b)
    (Function.update (fun _ => modifiedDim r β) (typicalModule r α) (modifiedDim r α)) (by
      intro U hU
      rcases mem_union.1 (Finsupp.support_add hU) with h | h
      · obtain rfl := mem_singleton.1 (Finsupp.support_single_subset h)
        rw [Function.update_self]
        exact isRenormalizedValue_roundAnnulus_typical hr hα
      · obtain rfl := mem_singleton.1 (Finsupp.support_single_subset h)
        rw [Function.update_of_ne hne.symm]
        exact isRenormalizedValue_roundAnnulus_typical hr hβ)
  rw [Finsupp.sum_add_index' (fun U => zero_mul _) (fun U c d => add_mul c d _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
    Function.update_self, Function.update_of_ne hne.symm] at h
  exact ⟨fun hx => isLinkColouredValue_unique hx h, fun hx => hx ▸ h⟩

/-- Property, multilinearity. Multiplying the colour of one component by a number `a ≠ 0` multiplies
the value by `a`. -/
theorem isLinkColouredValue_smul {n : ℕ} {Λ : ClosedDiagram r} {κ : Fin n → Fin Λ.graph.ribbons}
    {c : Fin n → WeightModuleB r →₀ ℂ} {x : ℂ} (hx : IsLinkColouredValue r Λ κ c x) (i : Fin n)
    {a : ℂ} (ha : a ≠ 0) :
    IsLinkColouredValue r Λ κ (Function.update c i (a • c i)) (a * x) := by
  obtain ⟨hr, v, hv, rfl⟩ := hx
  have hs : (fun j => (Function.update c i (a • c i) j).support) = fun j => (c j).support := by
    funext j
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self, Finsupp.support_smul_eq ha]
    · rw [Function.update_of_ne h]
  refine ⟨hr, v, ?_, ?_⟩
  · rw [hs]
    exact hv
  · rw [hs, mul_sum]
    refine sum_congr rfl fun V _ => ?_
    rw [← mul_assoc, ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i),
      ← mul_assoc, Function.update_self, Finsupp.smul_apply, smul_eq_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (prod_congr rfl fun j hj => ?_)) rfl
    rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- Property. With single modules as colours the value is that of the recoloured graph. -/
theorem isLinkColouredValue_single_iff {n : ℕ} {Λ : ClosedDiagram r} (κ : Fin n → Fin Λ.graph.ribbons)
    (V : Fin n → WeightModuleB r) (x : ℂ) :
    IsLinkColouredValue r Λ κ (fun i => Finsupp.single (V i) 1) x ↔
      ∃ Λ' : ClosedDiagram r,
        Λ.IsRecolouring κ V Λ' ∧ IsRenormalizedValue r Λ' x := by
  have hV : (Fintype.piFinset fun i => (Finsupp.single (V i) (1 : ℂ)).support) = {V} := by
    ext W
    simp [funext_iff]
  constructor
  · rintro ⟨-, v, hv, rfl⟩
    obtain ⟨Λ', h1, h2⟩ := hv V (by rw [hV]; exact Finset.mem_singleton_self _)
    refine ⟨Λ', h1, ?_⟩
    rw [hV, Finset.sum_singleton]
    simpa using h2
  · rintro ⟨Λ', h1, h2⟩
    refine ⟨h2.1, fun _ => x, fun W hW => ?_, ?_⟩
    · rw [hV, Finset.mem_singleton] at hW
      exact ⟨Λ', hW ▸ h1, h2⟩
    · rw [hV, Finset.sum_singleton]
      simp

/-- Property. The value is additive in the combination on a ribbon. -/
theorem isLinkColouredValue_add {Λ : ClosedDiagram r} (ρ : Fin Λ.graph.ribbons) {c c' : WeightModuleB r →₀ ℂ} {x x' : ℂ}
    (h : IsLinkColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => c) x)
    (h' : IsLinkColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => c') x') :
    IsLinkColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => c + c') (x + x') := by
  classical
  obtain ⟨hr, v, hv, rfl⟩ := h
  obtain ⟨-, v', hv', rfl⟩ := h'
  have hv1 (U) (hU : U ∈ c.support) := hv (fun _ => U) (Fintype.mem_piFinset.2 fun _ => hU)
  have hv2 (U) (hU : U ∈ c'.support) := hv' (fun _ => U) (Fintype.mem_piFinset.2 fun _ => hU)
  have hy (U) (hU : U ∈ c'.support) :
      (if U ∈ c.support then v fun _ => U else v' fun _ => U) = v' fun _ => U := by
    split_ifs with h
    · obtain ⟨Λ₁, h1, h2⟩ := hv1 U h
      obtain ⟨Λ₂, h3, h4⟩ := hv2 U hU
      exact h2.eq_of_isDeformableTo (Diagram.isDeformableTo_of_figure_eq
        (Prod.ext (h1.2.trans h3.2.symm) (h1.1.trans h3.1.symm))) h4
    · rfl
  have key := isColouredValue_of_values hr ρ (c + c')
    (fun U => if U ∈ c.support then v fun _ => U else v' fun _ => U) fun U hU => by
      split_ifs with h
      · exact hv1 U h
      · refine hv2 U ?_
        simpa [Finsupp.notMem_support_iff.1 h] using hU
  have h1 (c : WeightModuleB r →₀ ℂ) (v : (Fin 1 → WeightModuleB r) → ℂ) :
      ∑ V ∈ Fintype.piFinset fun _ : Fin 1 => c.support, (∏ i, c (V i)) * v V =
        c.sum fun U a => a * v fun _ => U := by
    rw [sum_piFinset_fin_one]
    simp [Finsupp.sum]
  have h2 : ∀ U ∈ c.support, c U * v (fun _ => U) =
      c U * if U ∈ c.support then v fun _ => U else v' fun _ => U := fun U hU => by rw [if_pos hU]
  refine (congrArg (IsLinkColouredValue r Λ (fun _ => ρ) fun _ => c + c') ?_).mpr key
  rw [h1, h1, Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl h2)
    (Finset.sum_congr rfl fun U hU => congrArg (c' U * ·) (hy U hU).symm)

/-- Value. A component coloured by the combination `0` makes the value `0`. -/
theorem isLinkColouredValue_eq_zero {n : ℕ} {Λ : ClosedDiagram r} {κ : Fin n → Fin Λ.graph.ribbons}
    {c : Fin n → WeightModuleB r →₀ ℂ} {x : ℂ} (hx : IsLinkColouredValue r Λ κ c x) (i : Fin n)
    (hi : c i = 0) : x = 0 := by
  obtain ⟨-, v, -, rfl⟩ := hx
  exact sum_eq_zero fun V _ => by rw [prod_eq_zero (mem_univ i) (by rw [hi]; rfl), zero_mul]

/-- Non-example. The flat unknot coloured by the module `V_β` of an integer `β` that `r` does not
divide has no value: the module is not projective. -/
theorem not_isLinkColouredValue_unknot (X : WeightModuleB r)
    (κ : Fin 1 → Fin (Diagram.roundAnnulus X true).graph.ribbons) {β : ℤ} (hβ : ¬ (r : ℤ) ∣ β)
    (x : ℂ) :
    ¬ IsLinkColouredValue r (Diagram.roundAnnulus X true) κ
      (fun _ => Finsupp.single (typicalModule r β) 1) x := by
  rintro ⟨-, v, hv, -⟩
  obtain ⟨Λ', hrec, hval⟩ := hv (fun _ => typicalModule r β) (Fintype.mem_piFinset.2 fun _ => by simp)
  have h := Diagram.isRecolouring_roundAnnulus (typicalModule r β) X true κ
  have hfig : Λ'.figure = (Diagram.roundAnnulus (typicalModule r β) true).figure :=
    Prod.ext (hrec.2.trans h.2.symm) (hrec.1.trans h.1.symm)
  refine not_isRenormalizedValue_of_forall_not_isProjective (fun V hV => ?_) _ hval
  rw [hfig] at hV
  obtain ⟨z, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩ := hV
  exact not_isProjective_typicalModule hβ

/-- Non-example. There is no value for `r = 1`, as the sources take `r ≥ 2`. -/
theorem not_isLinkColouredValue_one {n : ℕ} {Λ : ClosedDiagram 1} (κ : Fin n → Fin Λ.graph.ribbons)
    (c : Fin n → WeightModuleB 1 →₀ ℂ) (x : ℂ) : ¬ IsLinkColouredValue 1 Λ κ c x := fun h =>
  absurd h.1 (by norm_num)

end Published3.LinkColouringSanity
