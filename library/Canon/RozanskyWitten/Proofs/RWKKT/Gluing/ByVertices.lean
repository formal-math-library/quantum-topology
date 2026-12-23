/-
Series of open diagrams without struts read by their numbers of trivalent vertices.
-/
import Canon.Lemmas.Jacobi.GaussianParts.IntegralParts
import Canon.Lemmas.Jacobi.GaussianParts.StrutFree
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Series of open diagrams by vertices

A diagram without strut components with `t` trivalent vertices has at most `3 t` legs, so degree
at most `2 t`.  A series of such diagrams is therefore a power series in the number of vertices,
and this reading respects products.  The pairing through struts keeps the vertices, so it reads
the closed term of degree `n` off the coefficient of `2 n`.

## Main definitions and results

* `vertexTerm v`, `byVertices P`; `byVertices_mul`, `byVertices_one`.
* `sum_vertexProj_strutPairing`: the pairing of a series term by term.
-/

noncomputable section

namespace ConjectureProofs.RWKKT.Gluing

open Jacobi Jacobi.GaussianParts TangleSpace

variable {k : Type*} [Field k] [CharZero k] {p : ℕ}

/-- The part with `v` trivalent vertices. -/
def vertexTerm (v : ℕ) :
    TangleSpace k (colourKinds p) →ₗ[k] TangleSpace k (colourKinds p) :=
  TangleSpace.lift (fun D => if Fintype.card D.V = v then of k _ D else 0)
    (fun D E h => by
      have hd : Fintype.card E.V = Fintype.card D.V := by
        obtain ⟨f, g, -, -⟩ := id h
        exact (Fintype.card_congr f).symm
      rw [hd, of_iso h])
    (fun D w i j hij => by
      change (if Fintype.card D.V = v then _ else _) = -_
      split_ifs
      · exact TangleSpace.of_swapSlots D w hij
      · simp)
    (fun D a b hD hab => by
      change _ = (if Fintype.card D.V = v then _ else _) + (if Fintype.card D.V = v then _ else _)
      split_ifs
      · exact TangleSpace.of_ihx D hD hab
      · simp)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp [colourKinds]))
    (fun _ _ _ hs _ => absurd hs (by simp [colourKinds]))

omit [CharZero k] in
theorem vertexTerm_of (v : ℕ) (D : TangleDiagram (Colour p)) :
    vertexTerm v (of k (colourKinds p) D) =
      if Fintype.card D.V = v then of k (colourKinds p) D else 0 :=
  TangleSpace.lift_of _ _ _ _ _ _ D

omit [CharZero k] in
/-- The numbers of vertices add up in a product. -/
theorem vertexTerm_mul (v : ℕ) (x y : TangleSpace k (colourKinds p)) :
    vertexTerm v (x * y) = ∑ q ∈ Finset.antidiagonal v, vertexTerm q.1 x * vertexTerm q.2 y := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb, Finset.sum_add_distrib]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha, Finset.smul_sum]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb, Finset.sum_add_distrib]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha, Finset.smul_sum]
    | hof E =>
      have hc : Fintype.card (D.stack E).V = Fintype.card D.V + Fintype.card E.V :=
        Fintype.card_sum
      simp only [colouredOpenAlgebra.of_mul_of, vertexTerm_of, hc]
      by_cases h : Fintype.card D.V + Fintype.card E.V = v
      · rw [if_pos h, Finset.sum_eq_single (Fintype.card D.V, Fintype.card E.V)]
        · rw [if_pos rfl, if_pos rfl, colouredOpenAlgebra.of_mul_of]
        · intro q _ hne
          by_cases h1 : Fintype.card D.V = q.1
          · rw [if_neg fun h2 : Fintype.card E.V = q.2 => hne (Prod.ext h1.symm h2.symm), mul_zero]
          · rw [if_neg h1, zero_mul]
        · exact fun hq => absurd (Finset.mem_antidiagonal.2 h) hq
      · rw [if_neg h]
        refine (Finset.sum_eq_zero fun q hq => ?_).symm
        by_cases h1 : Fintype.card D.V = q.1
        · rw [if_neg fun h2 : Fintype.card E.V = q.2 => h (by
            rw [h1, h2]; exact Finset.mem_antidiagonal.1 hq), mul_zero]
        · rw [if_neg h1, zero_mul]

omit [CharZero k] in
/-- A diagram without struts of degree above `2 v` does not have `v` vertices. -/
theorem vertexTerm_eq_zero {x : TangleSpace k (colourKinds p)} (hx : x ∈ strutFreePart k p)
    {d v : ℕ} (hv : 2 * v < d) : vertexTerm v (degreeTerm d x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [degreeTerm, TangleSpace.lift_of]
    split_ifs with hd
    · rw [vertexTerm_of, if_neg fun hc => ?_]
      have h1 := hD.card_le
      have h2 : (Fintype.card D.V + Fintype.card D.L) / 2 = d := hd
      omega
    · rw [map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_zero]

/-- The pairing of a part keeps its vertices. -/
theorem vertexProj_strutPairing (A : Matrix (Colour p) (Colour p) k)
    {x : TangleSpace k (colourKinds p)} (hx : x ∈ strutFreePart k p) (v : ℕ) :
    Space.vertexProj k Empty v (strutPairing A x) = strutPairing A (vertexTerm v x) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    have hm : strutPairing A (of k (colourKinds p) D) ∈
        Space.trivalentPart k Empty (Fintype.card D.V) :=
      strutPairing_mem_trivalentPart A (S := Set.univ)
        (Submodule.subset_span ⟨D, hD, rfl, fun _ => Set.mem_univ _, rfl⟩)
    rw [vertexTerm_of]
    split_ifs with h
    · exact Space.vertexProj_of_mem k v (h ▸ hm)
    · rw [map_zero]
      exact Space.vertexProj_of_mem_ne k h hm
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul c a _ ha => simp only [map_smul, ha]

/-- A series of diagrams without struts read by the numbers of vertices: coefficient `v` is its part
with `v` trivalent vertices.  Without struts this part lies in the degrees up to `2 v`, and only
these are summed (`coeff_byVertices`).  A series with struts can have diagrams with `v` vertices in
every degree; of these, the ones of degree above `2 v` are left out. -/
def byVertices (P : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) :
    PowerSeries (TangleSpace k (colourKinds p)) :=
  PowerSeries.mk fun v =>
    ∑ d ∈ Finset.range (2 * v + 1), vertexTerm v (GradedCompletion.component _ d P)

variable {P Q : GradedCompletion (TangleSpace.degreePart k (colourKinds p))}

omit [CharZero k] in
theorem vertexTerm_component_eq_zero
    (hP : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart k p) {d v : ℕ} (hv : 2 * v < d) :
    vertexTerm v (GradedCompletion.component _ d P) = 0 := by
  have h := vertexTerm_eq_zero (hP d) hv
  rwa [degreeTerm_of_mem (GradedCompletion.component_mem d P), if_pos rfl] at h

omit [CharZero k] in
theorem coeff_byVertices (hP : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart k p)
    {v N : ℕ} (hN : 2 * v < N) :
    PowerSeries.coeff v (byVertices P) =
      ∑ d ∈ Finset.range N, vertexTerm v (GradedCompletion.component _ d P) := by
  rw [byVertices, PowerSeries.coeff_mk]
  refine Finset.sum_subset (fun d hd => Finset.mem_range.2 ?_) fun d _ hd =>
    vertexTerm_component_eq_zero hP ?_ <;> simp only [Finset.mem_range] at hd <;> omega

omit [CharZero k] in
/-- Reading by vertices respects products. -/
theorem byVertices_mul (hP : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart k p)
    (hQ : ∀ d, GradedCompletion.component _ d Q ∈ strutFreePart k p) :
    byVertices (P * Q) = byVertices P * byVertices Q := by
  refine PowerSeries.ext fun v => ?_
  rw [byVertices, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp only [GradedCompletion.component_mul, map_sum, vertexTerm_mul]
  calc _ = ∑ q ∈ Finset.antidiagonal v, ∑ d ∈ Finset.range (2 * v + 1),
        ∑ ij ∈ Finset.antidiagonal d, vertexTerm q.1 (GradedCompletion.component _ ij.1 P) *
          vertexTerm q.2 (GradedCompletion.component _ ij.2 Q) := by
        rw [Finset.sum_comm (s := Finset.antidiagonal v)]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [coeff_byVertices hP (show 2 * q.1 < 2 * v + 1 by omega),
    coeff_byVertices hQ (show 2 * q.2 < 2 * v + 1 by omega), Finset.sum_mul_sum,
    ← Finset.sum_product', Finset.sum_sigma']
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ⟨ij.1 + ij.2, ij⟩) ?_
    (fun a _ _ b _ _ h => by simpa using congrArg Sigma.snd h) ?_ fun _ _ _ => rfl
  · intro ij _ hne
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, and_true]
    by_contra hlt
    rcases Nat.lt_or_ge (2 * q.1) ij.1 with h | h
    · exact hne (by rw [vertexTerm_component_eq_zero hP h, zero_mul])
    · exact hne (by rw [vertexTerm_component_eq_zero hQ (by omega), mul_zero])
  · rintro ⟨d, ij⟩ h hne
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h
    obtain ⟨hd, rfl⟩ := h
    exact ⟨ij, Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩,
      hne, rfl⟩

omit [CharZero k] in
/-- The unit read by vertices. -/
theorem byVertices_one :
    byVertices (1 : GradedCompletion (TangleSpace.degreePart k (colourKinds p))) = 1 := by
  refine PowerSeries.ext fun v => ?_
  simp only [byVertices, PowerSeries.coeff_mk, GradedCompletion.component_one,
    PowerSeries.coeff_one]
  rw [Finset.sum_eq_single 0 (fun d _ hd => by simp [hd]) (fun h => by simp at h), if_pos rfl,
    colouredOpenAlgebra.one_def, vertexTerm_of]
  refine if_congr ?_ rfl rfl
  have : Fintype.card (TangleDiagram.empty (Colour p)).V = 0 := rfl
  omega

/-- The pairing of a series, degree by degree, read off the coefficient of the vertices. -/
theorem sum_vertexProj_strutPairing (A : Matrix (Colour p) (Colour p) k)
    (hP : ∀ d, GradedCompletion.component _ d P ∈ strutFreePart k p) (v : ℕ) {N : ℕ}
    (hN : 2 * v < N) :
    Space.vertexProj k Empty v
        (∑ d ∈ Finset.range N, strutPairing A (GradedCompletion.component _ d P)) =
      strutPairing A (PowerSeries.coeff v (byVertices P)) := by
  rw [coeff_byVertices hP hN, map_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => vertexProj_strutPairing A (hP d) v

end ConjectureProofs.RWKKT.Gluing

end
