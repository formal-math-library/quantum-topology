import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalPBW
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series

/-!
# Lifts of the PBW monomials to series in the symbols

The PBW monomials of a word lifted to series over the free algebra on the symbols. Their constant
terms are lifts of the classical monomials, up to non-zero scalars, and together with the constant
terms of the relations they span.

## Main definitions

* `Canon.FormalQuantumGroup.pbwLift`: the lift of a PBW monomial.

## Main results

* `Canon.FormalQuantumGroup.mk_pbwLift`: it lifts the monomial.
* `Canon.FormalQuantumGroup.exists_mk_coeff_pbwLift_eq_smul`: its constant term at `ℏ = 0`.
* `Canon.FormalQuantumGroup.span_coeff_pbwLift_sup_eq_top`: spanning modulo the relations.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open CartanDatum.ChevalleyRelations PowerSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*}

section Lift

variable [CommRing k] [Algebra ℚ k] (D : CartanDatum I) (d : I → kˣ) (w : List I)

/-- The lift of the PBW monomial `F^(m) K_m H^κ E^(n)` to series in the symbols, the `H` in the
order of a listing of the index set. -/
def pbwLift (p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) : PowerSeries (Free I k) :=
  (List.ofFn fun r : Fin w.length => scalarSeries (invFactorial d (w.get r) (p.1 r)) *
      braidWord D.a d (w.take r) (freeF (w.get r)) ^ p.1 r).reverse.prod *
    expSeries (k := k) (∑ i, (((∑ r, p.1 r • D.wordRoot w r) i : k) * half d i) • freeH i) *
    (Finset.univ.toList.map fun j => C ((d j : k) • freeH (k := k) j) ^ p.2.1 j).prod *
    (List.ofFn fun r : Fin w.length => scalarSeries (invFactorial d (w.get r) (p.2.2 r)) *
      braidWord D.a d (w.take r) (freeE (w.get r)) ^ p.2.2 r).reverse.prod

omit [DecidableEq I] in
/-- The Cartan monomial as a product along a listing of the index set. -/
theorem cartanMonomial_eq_list_prod (a : I → I → ℤ) (κ : I → ℕ) :
    cartanMonomial a d κ =
      (Finset.univ.toList.map fun j => ((d j : k) • H a d j) ^ κ j).prod := by
  classical
  rw [cartanMonomial, ← Finset.noncommProd_toFinset (hl := Finset.nodup_toList Finset.univ)]
  · exact Finset.noncommProd_congr (Finset.toList_toFinset _).symm (fun _ _ => rfl) _

/-- The lift maps to the monomial. -/
theorem mk_pbwLift (p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) :
    FormalQuantumGroup.mk D.a d (pbwLift D d w p) = pbwMonomial D d w p.1 p.2.1 p.2.2 := by
  have hmap : ∀ s : PowerSeries k, FormalQuantumGroup.mk D.a d (scalarSeries s) =
      algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) s := fun _ => rfl
  simp only [pbwLift, pbwMonomial, K, cartanMonomial_eq_list_prod, map_mul, map_list_prod,
    List.map_reverse, List.map_ofFn, List.map_map, Function.comp_def, map_pow, hmap]
  congr 3
  refine List.map_congr_left fun j _ => congrArg (· ^ _) ?_
  rw [H, ← map_smul]
  exact congrArg (FormalQuantumGroup.mk D.a d) (map_smul (constSeries k (Free I k)) _ _)

end Lift

section Classical

variable [Field k] [CharZero k] [Algebra ℚ k] (D : CartanDatum I) (d : I → kˣ) (w : List I)

/-- The constant term of a lift is, at `ℏ = 0`, a non-zero multiple of the monomial in the
classical root vectors. -/
theorem exists_mk_coeff_pbwLift_eq_smul
    (p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) :
    ∃ c : k, c ≠ 0 ∧ Classical.mk D.a k (coeff 0 (pbwLift D d w p)) =
      c • ((List.ofFn fun r : Fin w.length =>
          wordApply (Classical.symmetry D k) (w.take r)
            (Classical.F D.a k (w.get r)) ^ p.1 r).reverse.prod *
        (Finset.univ.toList.map fun j => Classical.H D.a k j ^ p.2.1 j).prod *
        (List.ofFn fun r : Fin w.length =>
          wordApply (Classical.symmetry D k) (w.take r)
            (Classical.E D.a k (w.get r)) ^ p.2.2 r).reverse.prod) := by
  obtain ⟨c, hc, e⟩ := exists_classicalHom_pbwMonomial_eq_smul D d w p
  refine ⟨c, hc, ?_⟩
  rw [← e, ← mk_pbwLift, classicalHom_mk, coeff_zero_eq_constantCoeff_apply]

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- What vanishes in the classical limit lies in the ideal of the constant terms of the
relations. -/
theorem mem_span_coeff_zero_of_classical_eq_zero {x : Free I k}
    (hx : Classical.mk D.a k x = 0) :
    x ∈ TwoSidedIdeal.span (coeff 0 '' {r : PowerSeries (Free I k) | Rel d D.a r}) := by
  set J := TwoSidedIdeal.span (coeff 0 '' {r : PowerSeries (Free I k) | Rel d D.a r})
  let π : Free I k →ₐ[k] J.ringCon.Quotient := J.ringCon.mkₐ k
  have hπ : ∀ y, π y = 0 ↔ y ∈ J := fun y => by
    rw [← map_zero π]
    exact Quotient.eq''.trans ((TwoSidedIdeal.rel_iff _ _ _).trans (by rw [sub_zero]))
  have h : ∀ ⦃u v⦄, ClassicalRel D.a k u v → π u = π v := fun u v huv => by
    obtain ⟨r, hr, e⟩ := Classical.exists_rel_constantCoeff d huv
    rw [← sub_eq_zero, ← map_sub, hπ, ← e, ← coeff_zero_eq_constantCoeff_apply]
    exact TwoSidedIdeal.subset_span ⟨r, hr, rfl⟩
  refine (hπ x).1 ?_
  rw [← Classical.lift_mk π h x, hx, map_zero]

/-- The constant terms of the lifts span modulo those of the relations. -/
theorem span_coeff_pbwLift_sup_eq_top (hD : D.IsFiniteType)
    (hw : ∀ i, D.wordProd w (Finsupp.single i 1) ≤ 0) :
    Submodule.span k (Set.range fun p => coeff 0 (pbwLift D d w p)) ⊔
      (TwoSidedIdeal.span
          (coeff 0 '' {r : PowerSeries (Free I k) | Rel d D.a r})).asIdeal.restrictScalars
        k = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h : Classical.mk D.a k x ∈ Submodule.map (Classical.mk D.a k).toLinearMap
      (Submodule.span k (Set.range fun p => coeff 0 (pbwLift D d w p))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    have := span_classicalHom_pbwMonomial D d hD w hw
    rw [show (fun p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) =>
      classicalHom D.a d (pbwMonomial D d w p.1 p.2.1 p.2.2)) =
        (Classical.mk D.a k).toLinearMap ∘ fun p => coeff 0 (pbwLift D d w p)
            from funext fun p => by
      rw [← mk_pbwLift, classicalHom_mk, Function.comp_apply, coeff_zero_eq_constantCoeff_apply]
      rfl] at this
    rw [this]
    exact Submodule.mem_top
  obtain ⟨y, hy, e⟩ := h
  rw [← add_sub_cancel y x]
  refine Submodule.add_mem_sup hy ?_
  exact (TwoSidedIdeal.mem_asIdeal).2 (mem_span_coeff_zero_of_classical_eq_zero D d (by
    rw [map_sub, ← e]
    exact sub_self _))

end Classical

end Canon.FormalQuantumGroup

end
