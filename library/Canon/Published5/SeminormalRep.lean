/-
The seminormal representations of the Hecke algebra of type A.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.Hecke.Seminormal.Specht
import Canon.Lemmas.Published5.TableauFilling

/-!
# Seminormal representations of the Hecke algebra

Let `t` be an element of a field `k` at which no quantum integer vanishes. The Hecke algebra
`H_m(t)` on `m` strands, with the quadratic relation `(T_i - t) (T_i + 1) = 0`, acts on the vector
space `V_μ` whose basis is the set of the standard tableaux of a Young diagram `μ` with `m` cells,
and through these actions `H_m(t)` is the product of the matrix algebras `End V_μ`.

## Main definition

* `Published5.seminormalRep ht hμ`: the action of `H_m(t)` on `V_μ`, in seminormal form.
-/

namespace Published5

open HeckeAlgebraB.Seminormal HeckeAlgebraB.TensorRep

variable {k : Type*} [Field k] {t : k} {m : ℕ} {μ : YoungDiagram}

/-- The content `c - r` of the cell, in row `r` and column `c`, of the standard tableau `T` that
carries the number `j`. -/
def entryContent (T : StandardYoungTableau μ) (j : ℕ) : ℤ :=
  ∑ c ∈ μ.cells with T.entry c.1 c.2 = j, ((c.2 : ℤ) - c.1)

/-- The axial distance between the numbers `i` and `j` of a standard tableau: the content of the
cell of `j` minus the content of the cell of `i`. -/
def axialDistance (T : StandardYoungTableau μ) (i j : ℕ) : ℤ :=
  entryContent T j - entryContent T i

open scoped Classical in
/-- The basis vector of a filling `f` of the cells of `μ` by numbers, read as zero if `f` is not a
standard tableau of shape `μ`. -/
noncomputable def fillingVector (k : Type*) [Field k] (μ : YoungDiagram) (f : ℕ → ℕ → ℕ) :
    StandardYoungTableau μ →₀ k :=
  if h : ∃ T : StandardYoungTableau μ, T.entry = f then Finsupp.single h.choose 1 else 0

/-- The operator of the generator `T_i` on the space with basis the standard tableaux of shape `μ`.
It sends the basis vector `v_T` to `t ^ d / [d] • v_T + [d + 1] / [d] • v_T'`, where `d` is the
axial distance between the numbers `i + 1` and `i + 2` of `T`, and `T'` is `T` with these two
numbers exchanged; `v_T'` is zero if `T'` is not standard. -/
noncomputable def seminormalOperator (t : k) (μ : YoungDiagram) (i : ℕ) :
    Module.End k (StandardYoungTableau μ →₀ k) :=
  Finsupp.linearCombination k fun T =>
    (t ^ axialDistance T (i + 1) (i + 2) / qInt t (axialDistance T (i + 1) (i + 2))) •
        Finsupp.single T 1 +
      (qInt t (axialDistance T (i + 1) (i + 2) + 1) / qInt t (axialDistance T (i + 1) (i + 2))) •
        fillingVector k μ fun r c => Equiv.swap (i + 1) (i + 2) (T.entry r c)

/-- The basis vector of the filling of a standard tableau. -/
theorem fillingVector_entry (T : StandardYoungTableau μ) :
    fillingVector k μ T.entry = Finsupp.single T 1 := by
  have h : ∃ S : StandardYoungTableau μ, S.entry = T.entry := ⟨T, rfl⟩
  rw [fillingVector, dif_pos h, Tableau.entry_injective h.choose_spec]

/-- The content of a number, as the content of its cell. -/
theorem entryContent_eq (hμ : μ.card = m) (T : StandardYoungTableau μ) (j : Fin m) :
    entryContent T (j + 1) = content (Tableau.cell T hμ j) := by
  rw [entryContent, Finset.sum_eq_single (Tableau.cell T hμ j)]
  · rfl
  · intro c hc hne
    rw [Finset.mem_filter] at hc
    exact absurd (Tableau.cell_eq T hμ j hc.1 hc.2).symm hne
  · intro h
    refine absurd (Finset.mem_filter.2 ⟨Tableau.cell_mem T hμ j, Tableau.entry_cell T hμ j⟩) h

/-- On the enumerations of the cells, the operator of a generator is the one of the seminormal
module of the standard fillings. -/
theorem seminormalOperator_eq_conj (ht : IsGeneric t) (hμ : μ.card = m) (i : Fin (m - 1)) :
    seminormalOperator t μ i =
      (Finsupp.domLCongr (Tableau.fillingEquiv hμ)).symm.conjAlgEquiv k (sop t μ.cells m i) := by
  refine Finsupp.lhom_ext' fun T => LinearMap.ext_ring ?_
  have hne : content (Tableau.cell T hμ (posL i)) ≠ content (Tableau.cell T hμ (posR i)) :=
    (Tableau.isStd_cell T hμ).content_ne (ordConnected_cells μ) (posR_val_eq i)
  have hd : axialDistance T (i + 1) (i + 2) =
      content (Tableau.cell T hμ (posR i)) - content (Tableau.cell T hμ (posL i)) := by
    rw [← entryContent_eq hμ T (posL i), ← entryContent_eq hμ T (posR i)]
    rfl
  have hL : ∀ (e : (StandardYoungTableau μ →₀ k) ≃ₗ[k] (Std μ.cells m →₀ k)) f v,
      e.symm.conjAlgEquiv k f v = e.symm (f (e v)) := fun e f v => rfl
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [hL, Finsupp.domLCongr_single, seminormalOperator, Finsupp.linearCombination_single, one_smul,
    hd, ← wA_wt_eq ht hne, ← wB_wt_eq ht hne]
  by_cases h : IsStd μ.cells
      (((Tableau.fillingEquiv hμ) T).1 ∘ Equiv.swap (posL i) (posR i))
  · have hS : (Tableau.fillingEquiv hμ) ((Tableau.fillingEquiv hμ).symm ⟨_, h⟩) = ⟨_, h⟩ :=
      Equiv.apply_symm_apply _ _
    have hS' := (Tableau.entry_eq_swap_iff hμ i ((Tableau.fillingEquiv hμ).symm ⟨_, h⟩) T).2
      (congrArg Subtype.val hS)
    rw [← hS', fillingVector_entry, sop_single_of_isStd i _ h, map_add, map_smul, map_smul]
    simp
  · rw [sop_single_of_not_isStd i _ h, fillingVector, dif_neg, smul_zero, add_zero, map_smul]
    · simp
    · rintro ⟨S, hS⟩
      refine h ?_
      have := (Tableau.entry_eq_swap_iff hμ i S T).1 hS
      exact this ▸ Tableau.isStd_cell S hμ

/-- The **seminormal representation** of the Hecke algebra `H_m(t)` attached to a Young diagram `μ`
with `m` cells: the space has the standard tableaux of shape `μ` as a basis, and the generator `T_i`
sends the basis vector `v_T` to `t ^ d / [d] • v_T + [d + 1] / [d] • v_T'`. Here `d` is the axial
distance between the numbers `i + 1` and `i + 2` of `T`, the content of the second cell minus the
content of the first, `[d] = (t ^ d - 1) / (t - 1)` is the quantum integer, and `T'` is `T` with the
two numbers exchanged, `v_T'` being zero if `T'` is not standard.

See more: crampe-d-andecy-fused-braids-centralisers p.30
See more: crampe-d-andecy-fused-braids-centralisers p.31
Convention: the generator `T_i`, counted from `0`, is `q σ_(i+1)` for the source's generators `σ_1`, …, `σ_(m-1)` of `H_m(q)`, and `t = q²`, which frees the formula of square roots; `t` is an element of any field at which no quantum integer vanishes; the shapes are Young diagrams, for which the source calls the representations irreducible. -/
noncomputable def seminormalRep (ht : IsGeneric t) (hμ : μ.card = m) :
    HeckeAlgebraB k (t - 1) t m →ₐ[k] Module.End k (StandardYoungTableau μ →₀ k) :=
  HeckeAlgebraB.lift (t - 1) t (fun i => seminormalOperator t μ i)
    (fun i => by
      rw [seminormalOperator_eq_conj ht hμ, ← map_mul, sop_quadratic ht (ordConnected_cells μ),
        map_add, map_smul, AlgEquiv.commutes])
    (fun i j h => by
      simp only [seminormalOperator_eq_conj ht hμ, ← map_mul]
      rw [sop_braid ht (ordConnected_cells μ) i j h])
    (fun i j h => by
      simp only [seminormalOperator_eq_conj ht hμ, ← map_mul]
      rw [sop_comm ht (ordConnected_cells μ) i j h])

/-- The action of a generator in the seminormal representation. -/
theorem seminormalRep_T (ht : IsGeneric t) (hμ : μ.card = m) (i : Fin (m - 1)) :
    seminormalRep ht hμ (HeckeAlgebraB.T (t - 1) t i) = seminormalOperator t μ i :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- On the enumerations of the cells, the seminormal representation is the one on the standard
fillings. -/
theorem seminormalRep_eq_conj (ht : IsGeneric t) (hμ : μ.card = m)
    (x : HeckeAlgebraB k (t - 1) t m) :
    seminormalRep ht hμ x =
      (Finsupp.domLCongr (Tableau.fillingEquiv hμ)).symm.conjAlgEquiv k
        (yrep ht ⟨μ, hμ⟩ x) := by
  have h : seminormalRep ht hμ =
      ((Finsupp.domLCongr (Tableau.fillingEquiv hμ)).symm.conjAlgEquiv k).toAlgHom.comp
        (yrep ht ⟨μ, hμ⟩) := by
    refine HeckeAlgebraB.algHom_ext _ _ fun i => ?_
    rw [seminormalRep_T, seminormalOperator_eq_conj ht hμ, AlgHom.comp_apply,
      HeckeAlgebraB.Seminormal.rep_T]
    rfl
  exact DFunLike.congr_fun h x

/-- **The Hecke algebra is the product of the matrix algebras of its seminormal representations.**
For every family of endomorphisms of the spaces `V_μ`, one for each Young diagram `μ` with `m`
cells, exactly one element of `H_m(t)` acts through it. -/
theorem existsUnique_seminormalRep_eq (ht : IsGeneric t)
    (f : ∀ μ : YoungDiagram, μ.card = m → Module.End k (StandardYoungTableau μ →₀ k)) :
    ∃! x : HeckeAlgebraB k (t - 1) t m,
      ∀ (μ : YoungDiagram) (hμ : μ.card = m), seminormalRep ht hμ x = f μ hμ := by
  obtain ⟨x, hx⟩ := exists_yrep_eq ht fun μ : YD m =>
    (Finsupp.domLCongr (Tableau.fillingEquiv μ.2)).conjAlgEquiv k (f μ.1 μ.2)
  have hx' : ∀ (μ : YoungDiagram) (hμ : μ.card = m), seminormalRep ht hμ x = f μ hμ := by
    intro μ hμ
    rw [seminormalRep_eq_conj, hx ⟨μ, hμ⟩]
    ext
    simp
  refine ⟨x, hx', fun y hy => (Specht.action_bijective ht m).1 (funext fun μ => ?_)⟩
  have h := (hy μ.1 μ.2).trans (hx' μ.1 μ.2).symm
  rw [seminormalRep_eq_conj, seminormalRep_eq_conj] at h
  have h' := AlgEquiv.injective _ h
  exact LinearMap.ext fun v => LinearMap.congr_fun h' v

/-- Two elements of the Hecke algebra that act in the same way in all seminormal representations
are equal. -/
theorem eq_of_seminormalRep_eq (ht : IsGeneric t) {x y : HeckeAlgebraB k (t - 1) t m}
    (h : ∀ (μ : YoungDiagram) (hμ : μ.card = m), seminormalRep ht hμ x = seminormalRep ht hμ y) :
    x = y :=
  (existsUnique_seminormalRep_eq ht fun _ hμ => seminormalRep ht hμ y).unique h fun _ _ => rfl

end Published5
