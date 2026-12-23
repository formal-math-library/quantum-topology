/-
Subdivisions of a gluing with centres in the cells.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionSpace
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Ptolemy.Proofs.Subdivision.CellMove

/-!
# Subdivisions with given centres

A homeomorphism of the glued space of the barycentric subdivision onto that of the gluing has
centres `Q` if on each flag it is the affine map that takes the vertex `k` to the point `Q x k`,
which is positive exactly at the first `k + 1` labels of the flag.  For a finite gluing, in any universe,
the barycentric homeomorphism has the barycentres as centres, and moving a barycentre inside its
cell keeps this form.

## Main results

* `TetrahedralGluing.HasCentres`: the predicate.
* `TetrahedralGluing.exists_hasCentres_flagCentre`: the barycentric subdivision.
* `TetrahedralGluing.HasCentres.trans_cellMoveHomeo`: after moving a barycentre.
-/

noncomputable section

universe u

open Equiv Finset
open Canon.BarycentricChamber

namespace TetrahedralGluing

variable {τ : Type u}

/-- The point with coordinates `y` at the centres of the flag `x`. -/
def combinePoint (Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4)) (x : τ × Perm (Fin 4))
    (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => ∑ k, y k * Q x k i,
    fun i => sum_nonneg fun k _ => mul_nonneg (stdSimplex.zero_le y k) (stdSimplex.zero_le _ i), by
    rw [sum_comm]
    simp only [← mul_sum, stdSimplex.sum_eq_one, mul_one]⟩

theorem combinePoint_apply (Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4))
    (x : τ × Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    combinePoint Q x y i = ∑ k, y k * Q x k i :=
  rfl

theorem continuous_combinePoint (Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4))
    (x : τ × Perm (Fin 4)) : Continuous (combinePoint Q x) :=
  Continuous.subtype_mk (continuous_pi fun _ => continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_subtype_val).mul continuous_const) _

/-- A homeomorphism of the subdivision onto the gluing is affine on every flag, with centres `Q`
positive exactly on the cells of the flag. -/
def HasCentres (g : TetrahedralGluing τ) (Ψ : g.subdivision.space ≃ₜ g.space)
    (Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4)) : Prop :=
  (∀ x k i, Q x k (x.2 i) = 0 ↔ k < i) ∧
    ∀ x y, Ψ (Quot.mk _ ⟨x, y⟩) = Quot.mk _ ⟨x.1, combinePoint Q x y⟩

variable {g : TetrahedralGluing τ} {Ψ : g.subdivision.space ≃ₜ g.space}
  {Q : τ × Perm (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4)}

/-- The image of a point of a flag vanishes at a label of the flag where the point vanishes at
all centres from there on. -/
theorem HasCentres.combinePoint_eq_zero_iff (hΨ : g.HasCentres Ψ Q) (x : τ × Perm (Fin 4))
    (y : stdSimplex ℝ (Fin 4)) (i : Fin 4) :
    combinePoint Q x y (x.2 i) = 0 ↔ ∀ k, i ≤ k → y k = 0 := by
  rw [combinePoint_apply, sum_eq_zero_iff_of_nonneg fun k _ =>
    mul_nonneg (stdSimplex.zero_le y k) (stdSimplex.zero_le _ _)]
  simp only [mem_univ, forall_const, mul_eq_zero, hΨ.1]
  exact forall_congr' fun k => ⟨fun h hik => h.resolve_right (not_lt.2 hik),
    fun h => (lt_or_ge k i).symm.imp_left h⟩

/-- The vertex `k` of a flag, in the old tetrahedron: the barycentre of its first labels. -/
def flagCentre (x : τ × Perm (Fin 4)) (k : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨fun v => ofCentred (Pi.single k 1) (x.2.symm v),
    fun _ => (isSorted_iff.1 (isSorted_ofCentred (single_mem_stdSimplex ℝ k))).1.1 _,
    (Equiv.sum_comp x.2.symm _).trans
      (isSorted_iff.1 (isSorted_ofCentred (single_mem_stdSimplex ℝ k))).1.2⟩

theorem flagCentre_apply (x : τ × Perm (Fin 4)) (k i : Fin 4) :
    flagCentre x k (x.2 i) = ofCentred (Pi.single k 1) i :=
  congrArg (ofCentred (Pi.single k 1)) (x.2.symm_apply_apply i)

theorem combinePoint_flagCentre_apply (x : τ × Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4))
    (i : Fin 4) : combinePoint flagCentre x y (x.2 i) = ofCentred ⇑y i := by
  rw [combinePoint_apply]
  simp only [flagCentre_apply, Fin.sum_univ_four]
  fin_cases i <;> simp [ofCentred] <;> ring

/-- The gluing with its tetrahedra renamed by a bijection. -/
def renamed {σ : Type} (g : TetrahedralGluing τ) (e : τ ≃ σ) : TetrahedralGluing σ where
  partner f := (e (g.partner (e.symm f.1, f.2)).1, (g.partner (e.symm f.1, f.2)).2)
  vertexMap f := g.vertexMap (e.symm f.1, f.2)
  partner_partner f := by simp [g.partner_partner]
  partner_ne f hf := g.partner_ne (e.symm f.1, f.2) (by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hf
    exact Prod.ext (by simpa using congrArg e.symm h₁) h₂)
  vertexMap_self f := g.vertexMap_self (e.symm f.1, f.2)
  vertexMap_partner f := by simp [g.vertexMap_partner]

/-- A finite gluing has a barycentric subdivision with the barycentres as centres. -/
theorem exists_hasCentres_flagCentre [Finite τ] (g : TetrahedralGluing τ) :
    ∃ Ψ : g.subdivision.space ≃ₜ g.space, g.HasCentres Ψ flagCentre := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin τ
  set G := g.renamed e
  obtain ⟨φ, hφ, -⟩ := exists_homeomorph_of_relabel (K := g) (L := G) (e := e) (π := fun _ => 1)
    fun f => by simp [G, renamed]
  obtain ⟨φ', hφ', -⟩ := exists_homeomorph_of_relabel (K := g.subdivision) (L := G.subdivision)
    (e := e.prodCongr (Equiv.refl _)) (π := fun _ => 1) fun f => by
      by_cases h3 : f.2 = 3 <;> simp [G, renamed, subdivision, flagStep, h3]
  have hF : Continuous G.flagMap := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_sigma fun x => (continuous_sigmaMk (i := x.1)
      (σ := fun _ : Fin m => stdSimplex ℝ (Fin 4))).comp <| Continuous.subtype_mk
        (f := fun y : stdSimplex ℝ (Fin 4) => fun v => ofCentred ⇑y (x.2.symm v))
        (continuous_pi fun v => (continuous_apply _).comp ((show Continuous ofCentred by
          unfold ofCentred; fun_prop).comp continuous_subtype_val)) _
  have := G.subdivision.compactSpace_space
  have := G.t2Space_space
  let F : G.subdivision.space ≃ₜ G.space := Continuous.homeoOfEquivCompactToT2
    (f := ⟨G.flagMap, G.orderMap, G.orderMap_flagMap, G.flagMap_orderMap⟩) hF
  refine ⟨φ'.trans (F.trans φ.symm), fun x k i => ?_, fun x y => ?_⟩
  · rw [flagCentre_apply]
    fin_cases k <;> fin_cases i <;> simp [ofCentred]
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hφ', Homeomorph.symm_apply_eq, hφ]
    refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (stdSimplex.ext (funext fun v => ?_))))
    obtain ⟨i, rfl⟩ := x.2.surjective v
    refine (flagPoint_apply (σ := Fin m) ⟨(e x.1, x.2), y⟩ i).trans ?_
    rw [← combinePoint_flagCentre_apply x y i]
    simp

variable {a c : stdSimplex ℝ (Fin 4)}

/-- A point that weighs its cell equally has the least ratio at the last label of the cell in the
order of a flag. -/
theorem exists_cellRatio_eq (ha : ∀ i j, a i ≠ 0 → a j ≠ 0 → a i = a j) (π : Perm (Fin 4)) :
    ∃ i, ∀ z : stdSimplex ℝ (Fin 4), Antitone (⇑z ∘ π) → cellRatio a z = z i / a i := by
  classical
  have hne : (univ.filter fun k => a (π k) ≠ 0).Nonempty :=
    let ⟨i, hi⟩ := positiveLabels_nonempty a
    ⟨π.symm i, by simpa [positiveLabels] using hi⟩
  set m := (univ.filter fun k => a (π k) ≠ 0).max' hne
  have hm : a (π m) ≠ 0 := (mem_filter.1 (max'_mem _ hne)).2
  refine ⟨π m, fun z hz => cellRatio_eq (by simp [positiveLabels, hm]) fun k hk => ?_⟩
  have hk' : a k ≠ 0 := by simpa [positiveLabels] using hk
  rw [ha _ _ hk' hm]
  refine div_le_div_of_nonneg_right ?_ (stdSimplex.zero_le _ _)
  have h := hz (le_max' _ (π.symm k) (by simp [hk']) : π.symm k ≤ m)
  simpa using h

variable {S : Set τ}

/-- Moving is affine on every flag. -/
theorem movePoint_combinePoint (ha : ∀ i j, a i ≠ 0 → a j ≠ 0 → a i = a j)
    (x : τ × Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4)) :
    movePoint S a c x.1 (combinePoint flagCentre x y) =
      combinePoint (fun x k => movePoint S a c x.1 (flagCentre x k)) x y := by
  refine stdSimplex.ext (funext fun v => ?_)
  unfold movePoint
  by_cases hS : x.1 ∈ S
  · have hanti : ∀ z, Antitone (⇑(combinePoint flagCentre x z) ∘ x.2) := fun z => by
      rw [show ⇑(combinePoint flagCentre x z) ∘ x.2 = ofCentred ⇑z from
        funext fun k => combinePoint_flagCentre_apply x z k]
      exact (isSorted_iff.1 (isSorted_ofCentred z.2)).2
    have hvert : ∀ k, Antitone (⇑(flagCentre x k) ∘ x.2) := fun k => by
      rw [show ⇑(flagCentre x k) ∘ x.2 = ofCentred (Pi.single k 1) from
        funext fun i => flagCentre_apply x k i]
      exact (isSorted_iff.1 (isSorted_ofCentred (single_mem_stdSimplex ℝ k))).2
    obtain ⟨i₀, hi₀⟩ := exists_cellRatio_eq ha x.2
    simp only [if_pos hS, moveTo_apply, combinePoint_apply, hi₀ _ (hanti y),
      fun k => hi₀ _ (hvert k)]
    rw [sum_div, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  · simp only [if_neg hS, combinePoint_apply]

/-- After moving the barycentre of a cell inside it the subdivision still has centres. -/
theorem HasCentres.trans_cellMoveHomeo (hΨ : g.HasCentres Ψ flagCentre)
    (hv : ∀ f, g.vertexMap f = 1) (h : SameSupport a c)
    (hS : g.IsStarClosed S a) (ha : ∀ i j, a i ≠ 0 → a j ≠ 0 → a i = a j) :
    g.HasCentres (Ψ.trans (cellMoveHomeo hv h hS))
      fun x k => movePoint S a c x.1 (flagCentre x k) := by
  refine ⟨fun x k i => ?_, fun x y => ?_⟩
  · rw [movePoint_eq_zero_iff h, hΨ.1]
  · rw [Homeomorph.trans_apply, hΨ.2, cellMoveHomeo_mk,
      movePoint_combinePoint ha]

end TetrahedralGluing

end
