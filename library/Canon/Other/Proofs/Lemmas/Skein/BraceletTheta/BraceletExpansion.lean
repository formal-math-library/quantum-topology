import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.PointedProduct
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Assembly
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.BangleExpansion
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.CurveOrbits
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Embedding
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.LoopProduct

/-!
# The expansion of a bracelet

In the seed of a triangulation let every weighting of the curves of a lamination have its bangle
in the exponents of the dominated signings of its colouring, each loop and the arcs be pointed
there, and the strands of the colouring be labelled by the curves. Then the bracelet has a pointed
expansion at the exponent of the colouring, with the key inequalities on its support. The bangles
of a lamination are so in the seed of the triangulation, and the witnesses of the key inequalities
are then among the degrees of its bangle.

## Main results

* `Canon.MarkedSurface.IntegerLamination.quantumBangle_restrict_singleton`
* `Canon.MarkedSurface.IntegerLamination.exists_isKeySupport_of_bangles`
* `Canon.MarkedSurface.IntegerLamination.exists_isKeySupport_of_labelling`
* `Canon.MarkedSurface.IntegerLamination.exists_isKeySupport_quantumBracelet`
-/

noncomputable section

open Finset Polynomial
open scoped LaurentPolynomial

namespace Canon.MarkedSurface.IntegerLamination

variable {S : MarkedSurface}

/-- A lamination cut down to one curve with weight one has the curve as its bangle. -/
theorem quantumBangle_restrict_singleton (R : Type*) [CommRing R] (v : Rˣ) (μ : IntegerLamination S)
    (i : Fin μ.numCurves) :
    (({ μ with weight := fun _ => 1, weight_pos := fun _ => one_pos } :
      IntegerLamination S).restrict {i}).quantumBangle R v =
      MullerAlgebra.mk R v (μ.componentLink i) := by
  set ν : IntegerLamination S :=
    { μ with weight := fun _ => 1, weight_pos := fun _ => one_pos }
  have hone : ∀ a : Fin (ν.restrict {i}).numCurves,
      MullerAlgebra.mk R v ((ν.restrict {i}).componentLink a) =
        MullerAlgebra.mk R v (μ.componentLink i) := fun a => by
    show MullerAlgebra.mk R v (μ.componentLink
      (({i} : Finset (Fin μ.numCurves)).orderEmbOfFin rfl a)) = _
    exact congrArg _ (congrArg _ (Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ _ _)))
  have hn : (ν.restrict {i}).numCurves = 1 := card_singleton i
  rw [quantumBangle, quantumProduct]
  simp only [Bool.cond_self, map_pow, aeval_X]
  rw [List.ofFn_congr hn, Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_]
  · rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, hone,
      show (ν.restrict {i}).weight _ = 1 from rfl, pow_one, neg_zero, zpow_zero, Units.val_one,
      one_smul]
  · have := Fin.lt_def.1 (Finset.mem_Ioi.1 hb)
    have := lt_of_lt_of_eq b.isLt hn
    omega

variable {D : Type} [DivisionRing D] {k : Type} [CommRing k] {v : kˣ} [Algebra k D]
  {T : IdealTriangulation S}

open TriangleGluing QuantumSeed Submodule in
open scoped Classical in
/-- **The bracelet from the bangles.** If the bangles of all weightings lie in the exponents of
the dominated signings, the loops and the arcs are pointed, and the colouring is labelled by the
curves, then the bracelet has a pointed expansion with the key inequalities on its support. -/
theorem exists_isKeySupport_of_bangles (μ : IntegerLamination S) (hS : S.BoundaryMarked)
    (hv : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom k) v))
    (ι : MullerAlgebra S k v →ₐ[k] D) {Q : QuantumSeed v D T.gluing.interiorEdges}
    (hB : Q.B = T.gluing.clusterExchangeMatrix) (hΛ : Q.Λ = T.gluing.orientationMatrix)
    (hG : ∀ l, ¬Relation.TransGen T.gluing.NextCorner l l)
    (hQt : ∀ X, ι X ∈ Q.laurentTorus)
    {cs : Fin μ.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hcs : ∀ i, T.gluing.IsCornerData fun l => (cs i l : ℤ))
    {c : Option μ.Loop → Fin T.numFaces × Fin 3 → ℕ}
    (hcnone : c none = fun l => ∑ i ∈ μ.arcIndices, μ.weight i * cs i l)
    (hcsome : ∀ j : μ.Loop, c (some j) = cs j)
    {cW : Fin T.numFaces × Fin 3 → ℕ} {hcW : T.gluing.IsCornerData fun l => (cW l : ℤ)}
    {lab : Spot cW → Option μ.Loop}
    (hlab : IsComponentLabelling hcW (fun o => o.elim 1 fun j => μ.weight j) c lab)
    (hint : ∀ q j, lab q = some j → ¬T.gluing.IsBoundarySide q.1)
    (hpar : ∀ p q, lab q ≠ none →
      (∀ i, ((strandStep hcW)^[i] p).1 = ((strandStep hcW)^[i] q).1) → lab p = lab q)
    (hnonempty : ∀ j, ∃ q, lab q = some j)
    (hconn : ∀ j : μ.Loop, ∀ A : Spot (cs j) → Prop,
      (∀ q, A (TriangleGluing.otherEnd _ q) ↔ A q) → (∀ q, A (glueSpot (hcs j) q) ↔ A q) →
      (∀ q, T.gluing.IsBoundarySide q.1 → ¬A q) → (∀ q, A q) ∨ ∀ q, ¬A q)
    (hopen : ∀ (hc : T.gluing.IsCornerData fun l => (c none l : ℤ)) (A : Spot (c none) → Prop),
      (∀ q, A (TriangleGluing.otherEnd _ q) ↔ A q) → (∀ q, A (glueSpot hc q) ↔ A q) →
      (∀ q, T.gluing.IsBoundarySide q.1 → ¬A q) → ∀ q, ¬A q)
    (hbangle : ∀ (u : Fin μ.numCurves → ℕ) (hu : ∀ i, 0 < u i),
      ι (({ μ with weight := u, weight_pos := hu } : IntegerLamination S).quantumBangle k v) ∈
        span k (Q.M '' T.gluing.dominatedExponents fun l => ∑ i, u i * cs i l))
    (hloop : ∀ j : μ.Loop, ∀ g, g = T.gluing.edgeCoordinate
        (T.gluing.edgeSum fun l => (cs j l : ℤ)) →
      (∃ P, Q.IsPointedExpansion g P (ι (MullerAlgebra.mk k v (μ.componentLink j)))) ∧
      ι (MullerAlgebra.mk k v (μ.componentLink j)) - (Q.M g + Q.M (-g)) ∈
        span k (Q.M '' (T.gluing.dominatedExponents (cs j) \ {g, -g})))
    (harcs : ∀ g, g = T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (c none l : ℤ)) →
      (∃ P, Q.IsPointedExpansion g P (ι ((μ.restrict μ.arcIndices).quantumBangle k v))) ∧
      ι ((μ.restrict μ.arcIndices).quantumBangle k v) - Q.M g ∈
        span k (Q.M '' (T.gluing.dominatedExponents (c none) \ {g}))) :
    ∃ P, Q.IsPointedExpansion (T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (cW l : ℤ))) P
        (ι (μ.quantumBracelet k v)) ∧
      Q.IsKeySupport (T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (cW l : ℤ))) P
        (T.gluing.signingDegrees cW) := by
  let W : μ.Loop → ℕ := fun j => μ.weight j
  have hW : ∀ j, 1 ≤ W j := fun j => μ.weight_pos _
  have hw : ∀ o : Option μ.Loop, 1 ≤ o.elim 1 W := fun o => by cases o <;> simp [hW]
  have hc : ∀ o, T.gluing.IsCornerData fun l => (c o l : ℤ) := by
    rintro (_ | j)
    · intro a b e
      simp only [hcnone, Nat.cast_sum, Nat.cast_mul, ← sum_add_distrib, ← mul_add]
      exact sum_congr rfl fun i _ => by rw [hcs i a b e]
    · simpa only [hcsome] using hcs j.1
  let g : Option μ.Loop → Fin T.numEdges → ℤ := fun o =>
    T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (c o l : ℤ))
  let x : μ.Loop → D := fun j => ι (MullerAlgebra.mk k v (μ.componentLink j))
  let y : D := ι ((μ.restrict μ.arcIndices).quantumBangle k v)
  have hz : ι (μ.quantumBracelet k v) =
      (univ.toList.map fun j => aeval (x j) (Chebyshev.C k (W j))).prod * y := by
    simp only [μ.quantumBracelet_eq_prod_loops_mul hS, map_mul, map_list_prod, List.map_map,
      Function.comp_def, ← aeval_algHom_apply, x, y, W]
  have hloop' : ∀ j, (∃ P, Q.IsPointedExpansion (g (some j)) P (x j)) ∧
      x j - (Q.M (g (some j)) + Q.M (-g (some j))) ∈
        span k (Q.M '' (T.gluing.dominatedExponents (c (some j)) \
          {g (some j), -g (some j)})) := fun j => by
    simpa only [g, x, hcsome] using hloop j _ rfl
  obtain ⟨⟨Py, hPy⟩, hy⟩ := harcs _ rfl
  have hg0 : ∀ j, g (some j) ≠ 0 := fun j =>
    hlab.edgeCoordinate_ne_zero hB hw hG (fun q hq => hint q j hq) (hnonempty j)
  have hpair : ∀ o (j : μ.Loop), Q.pairing (g o) (g (some j)) = 0 := fun o j =>
    hlab.pairing_edgeCoordinate_eq_zero hΛ hw hG (fun q hq => hint q j hq) o
  obtain ⟨P, hP⟩ := exists_isPointedExpansion_prod_chebyshev_mul hW hg0
    (fun j => (hloop' j).1.choose_spec.exists_seriesExponent_eq (hg0 j) (hloop' j).2)
    (fun i j => hpair (some i) j) (fun j => (hloop' j).1) (fun j => hpair none j) hPy
  have hm : g none + ∑ j, (W j : ℤ) • g (some j) =
      T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (cW l : ℤ)) := by
    rw [funext fun l => congrArg (Nat.cast : ℕ → ℤ) (hlab.eq_sum l)]
    simp only [Nat.cast_sum, Nat.cast_mul]
    rw [edgeCoordinate_sum univ _ _ fun o _ => hc o, Fintype.sum_option]
    simp [g, W]
  rw [hm, ← hz] at hP
  refine ⟨P, hP, hlab.isKeySupport_bracelet hB hΛ hG hW hint hpar hnonempty hc (fun j => ?_)
    (hopen (hc none)) (fun j => hQt _) (hQt _) (fun j => (hloop' j).2) hy (fun w hw' => ?_)
    ⟨1, by rw [one_smul]; exact hz⟩ hP hv⟩
  · have hgen : ∀ d, d = cs j.1 → ∀ (hd : T.gluing.IsCornerData fun l => (d l : ℤ))
        (A : Spot d → Prop), (∀ q, A (TriangleGluing.otherEnd _ q) ↔ A q) →
        (∀ q, A (glueSpot hd q) ↔ A q) → (∀ q, T.gluing.IsBoundarySide q.1 → ¬A q) →
        (∀ q, A q) ∨ ∀ q, ¬A q := by
      rintro d rfl -
      exact hconn j
    exact hgen _ (hcsome j) (hc (some j))
  · let u : Fin μ.numCurves → ℕ := fun i =>
      if h : μ.isArc i = false then w (some ⟨i, h⟩) else w none * μ.weight i
    have hu : ∀ i, 0 < u i := fun i => by
      simp only [u]
      split_ifs
      exacts [hw' _, Nat.mul_pos (hw' _) (μ.weight_pos i)]
    have hul : ∀ j : μ.Loop, u j = w (some j) := fun j => dif_pos j.2
    have hua : ∀ i, μ.isArc i = true → u i = w none * μ.weight i := fun i hi =>
      dif_neg (by simp [hi])
    obtain ⟨z, hz'⟩ := μ.exists_prod_pow_eq_smul_quantumBangle (R := k) (v := v) hS u hu hul hua
    have hprod : (univ.toList.map fun o : Option μ.Loop => o.elim y x ^ w o).prod =
        ι (univ.toList.map fun o : Option μ.Loop => o.elim
          ((μ.restrict μ.arcIndices).quantumBangle k v)
          (fun j => MullerAlgebra.mk k v (μ.componentLink j)) ^ w o).prod := by
      rw [map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun o _ => ?_)
      cases o <;> simp [x, y]
    have hcol : (fun l => ∑ i, u i * cs i l) = fun l => ∑ o, w o * c o l := funext fun l => by
      rw [Fintype.sum_option, hcnone, mul_sum, ← Finset.sum_filter_add_sum_filter_not univ
        (fun i => μ.isArc i = true)]
      refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) ?_
      · rw [hua i (mem_filter.1 hi).2, mul_assoc]
      · rw [Finset.sum_subtype (univ.filter fun i => ¬μ.isArc i = true)
          (p := fun i => μ.isArc i = false) (fun i => by simp) (fun i => u i * cs i l)]
        exact sum_congr rfl fun j _ => by rw [hul j, hcsome]
    rw [hprod, hz', map_smul, ← hcol]
    exact Submodule.smul_mem _ _ (hbangle u hu)

end Canon.MarkedSurface.IntegerLamination

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- Evaluation at the Laurent variable is injective. -/
theorem eval₂_halfVariable_injective :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) halfVariable) := by
  have h : ∀ p : ℤ[T;T⁻¹],
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) halfVariable p = p := fun p => by
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq]
    | C_mul_T n a =>
      rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, coe_halfVariable_zpow]
      simp
  intro p q hpq
  rwa [h, h] at hpq

/-- The skein algebra lands in the torus of the seed of a triangulation. -/
theorem apply_mem_laurentTorus {D : Type} [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
    {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D} (hb : S.BoundaryMarked)
    (hι : IsFractionDivisionRing ι) {T : IdealTriangulation S}
    {Q : QuantumSeed halfVariable D T.gluing.interiorEdges} (hQ : T.IsTriangulationSeed ι Q) (X) :
    ι X ∈ Q.laurentTorus := by
  obtain ⟨e, -, he, hle⟩ := exists_localized_embedding hb hι hQ
  exact Q.quantumUpperClusterAlgebra_le_laurentTorus (hle ⟨_, AlgHom.congr_fun he X⟩)

open TriangleGluing QuantumSeed Submodule in
open scoped Classical in
/-- **The bracelet in the seed of a triangulation.** When the colouring of a lamination is
labelled by its curves, its bracelet has a pointed expansion with the key inequalities on its
support, with witnesses among the degrees of the expansion of its bangle. -/
theorem IntegerLamination.exists_isKeySupport_of_labelling {D : Type} [DivisionRing D]
    [Algebra ℤ[T;T⁻¹] D] {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
    (μ : IntegerLamination S) (hb : S.BoundaryMarked) (hι : IsFractionDivisionRing ι)
    {T : IdealTriangulation S} {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) {B : ShiftBoxes S}
    {cs : Fin μ.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hcs : ∀ i, B.HasNormalColour T (μ.single i) (cs i))
    {cW : Fin T.numFaces × Fin 3 → ℕ} {hcW : T.gluing.IsCornerData fun l => (cW l : ℤ)}
    (hcWeq : cW = fun l => ∑ i, μ.weight i * cs i l)
    {lab : Spot cW → Option μ.Loop} {c : Option μ.Loop → Fin T.numFaces × Fin 3 → ℕ}
    (hc0 : c none = fun l => ∑ i ∈ μ.arcIndices, μ.weight i * cs i l)
    (hc1 : ∀ j : μ.Loop, c (some j) = cs j)
    (hlab : IsComponentLabelling hcW (fun o => o.elim 1 fun j => μ.weight j) c lab)
    (hint : ∀ q j, lab q = some j → ¬T.gluing.IsBoundarySide q.1)
    (hpar : ∀ p q, lab q ≠ none →
      (∀ i, ((strandStep hcW)^[i] p).1 = ((strandStep hcW)^[i] q).1) → lab p = lab q)
    (hnonempty : ∀ j, ∃ q, lab q = some j)
    (hconn : ∀ j : μ.Loop, ∀ A : Spot (cs j) → Prop,
      (∀ q, A (TriangleGluing.otherEnd _ q) ↔ A q) →
      (∀ q, A (glueSpot (hcs j).isCornerData q) ↔ A q) →
      (∀ q, T.gluing.IsBoundarySide q.1 → ¬A q) → (∀ q, A q) ∨ ∀ q, ¬A q)
    (hopen : ∀ (hc : T.gluing.IsCornerData fun l => (c none l : ℤ)) (A : Spot (c none) → Prop),
      (∀ q, A (TriangleGluing.otherEnd _ q) ↔ A q) → (∀ q, A (glueSpot hc q) ↔ A q) →
      (∀ q, T.gluing.IsBoundarySide q.1 → ¬A q) → ∀ q, ¬A q) :
    ∃ P R, Q.IsPointedExpansion (μ.colouredExponent T cs) P
        (ι (μ.quantumBracelet _ halfVariable)) ∧
      Q.IsPointedExpansion (μ.colouredExponent T cs) R (ι (μ.quantumBangle _ halfVariable)) ∧
      Q.IsKeySupport (μ.colouredExponent T cs) P {κ | P κ ≠ 0 ∨ R κ ≠ 0} := by
  have hm : μ.colouredExponent T cs =
      T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (cW l : ℤ)) := by
    simp only [hcWeq, Nat.cast_sum, Nat.cast_mul]
    rw [edgeCoordinate_sum Finset.univ _ _ fun i _ => (hcs i).isCornerData]
    rfl
  have hbangle : ∀ (u : Fin μ.numCurves → ℕ) (hu : ∀ i, 0 < u i),
      ι (({ μ with weight := u, weight_pos := hu } : IntegerLamination S).quantumBangle _
        halfVariable) ∈ span ℤ[T;T⁻¹] (Q.M '' T.gluing.dominatedExponents
          fun l => ∑ i, u i * cs i l) := fun u hu => by
    exact (({ μ with weight := u, weight_pos := hu } : IntegerLamination S).exists_bangleExpansion
      hb hQ hcs).2.1
  have hne : ∀ j : μ.Loop, ∃ l, cs j.1 l ≠ 0 := fun j => by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    refine hlab.edgeCoordinate_ne_zero hQ.2.1
      (fun o => by cases o; exacts [le_rfl, μ.weight_pos _]) (T.not_transGen_nextCorner hb)
      (fun q hq => hint q j hq) (hnonempty j) ?_
    funext e
    have h0 : T.gluing.edgeSum (fun l => (cs j.1 l : ℤ)) = 0 := funext fun i => by
      simp [TriangleGluing.edgeSum, hcon]
    rw [hc1, h0]
    simp [TriangleGluing.edgeCoordinate]
  have hloop : ∀ (j : μ.Loop) g, g = T.gluing.edgeCoordinate
        (T.gluing.edgeSum fun l => (cs j l : ℤ)) →
      (∃ P, Q.IsPointedExpansion g P (ι (MullerAlgebra.mk _ halfVariable (μ.componentLink j)))) ∧
      ι (MullerAlgebra.mk _ halfVariable (μ.componentLink j)) - (Q.M g + Q.M (-g)) ∈
        span ℤ[T;T⁻¹] (Q.M '' (T.gluing.dominatedExponents (cs j) \ {g, -g})) := fun j g hg => by
    let ν : IntegerLamination S :=
      { μ with weight := fun _ => 1, weight_pos := fun _ => one_pos }
    have hsum : ∀ l, ∑ i, (ν.restrict {j.1}).weight i *
        cs (({j.1} : Finset (Fin μ.numCurves)).orderEmbOfFin rfl i) l = cs j l := fun l => by
      show (∑ i : Fin ({j.1} : Finset (Fin μ.numCurves)).card,
        1 * cs (({j.1} : Finset (Fin μ.numCurves)).orderEmbOfFin rfl i) l) = _
      simp only [one_mul]
      conv_rhs => rw [← Finset.sum_singleton (fun i => cs i l) j.1,
        ← Finset.map_orderEmbOfFin_univ {j.1} rfl, Finset.sum_map]
      rfl
    obtain ⟨⟨R, hR, -⟩, -, -, h⟩ := (ν.restrict {j.1}).exists_bangleExpansion hb hQ
      (cs := fun i => cs (({j.1} : Finset (Fin μ.numCurves)).orderEmbOfFin rfl i))
      (fun i => hcs _)
    simp only [hsum] at h hR
    subst hg
    rw [IntegerLamination.quantumBangle_restrict_singleton ℤ[T;T⁻¹] halfVariable μ j.1] at h hR
    refine ⟨⟨R, hR⟩, h (fun i => ?_) (hne j)⟩
    show μ.isArc (({j.1} : Finset (Fin μ.numCurves)).orderEmbOfFin rfl i) = false
    exact (congrArg μ.isArc (Finset.mem_singleton.1
      (Finset.orderEmbOfFin_mem _ _ _))).trans j.2
  have harcs : ∀ g, g = T.gluing.edgeCoordinate (T.gluing.edgeSum fun l => (c none l : ℤ)) →
      (∃ P, Q.IsPointedExpansion g P (ι ((μ.restrict μ.arcIndices).quantumBangle _ halfVariable))) ∧
      ι ((μ.restrict μ.arcIndices).quantumBangle _ halfVariable) - Q.M g ∈
        span ℤ[T;T⁻¹] (Q.M '' (T.gluing.dominatedExponents (c none) \ {g})) := fun g hg => by
    have hsum : ∀ l, ∑ i, (μ.restrict μ.arcIndices).weight i *
        cs (μ.arcIndices.orderEmbOfFin rfl i) l = c none l := fun l => by
      rw [hc0]
      beta_reduce
      conv_rhs => rw [← Finset.map_orderEmbOfFin_univ μ.arcIndices rfl, Finset.sum_map]
      rfl
    obtain ⟨⟨R, hR, -⟩, -, h, -⟩ := (μ.restrict μ.arcIndices).exists_bangleExpansion hb hQ
      (cs := fun i => cs (μ.arcIndices.orderEmbOfFin rfl i)) (fun i => hcs _)
    simp only [hsum] at h hR
    subst hg
    exact ⟨⟨R, hR⟩, h⟩
  obtain ⟨P, hP, hkey⟩ := μ.exists_isKeySupport_of_bangles hb eval₂_halfVariable_injective ι
    hQ.2.1 hQ.2.2.1 (T.not_transGen_nextCorner hb)
    (fun X => apply_mem_laurentTorus hb hι hQ X) (fun i => (hcs i).isCornerData) hc0 hc1
    hlab hint hpar hnonempty hconn hopen hbangle hloop harcs
  obtain ⟨⟨R, hR, hRne⟩, -⟩ := μ.exists_bangleExpansion hb hQ hcs
  rw [← hcWeq] at hR hRne
  rw [hm]
  exact ⟨P, R, hP, hR, hkey.mono fun n hn => Or.inr (hRne n hn)⟩

open TriangleGluing in
/-- **The key inequalities of a bracelet.** In the seed of every triangulation the bracelet and
the bangle of a lamination are pointed at its exponent, and the bracelet has the key inequalities
on its support with witnesses among the degrees of the two. -/
theorem IntegerLamination.exists_isKeySupport_quantumBracelet {D : Type} [DivisionRing D]
    [Algebra ℤ[T;T⁻¹] D] {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}
    (μ : IntegerLamination S) (hb : S.BoundaryMarked) (hι : IsFractionDivisionRing ι)
    {T : IdealTriangulation S} {Q : QuantumSeed halfVariable D T.gluing.interiorEdges}
    (hQ : T.IsTriangulationSeed ι Q) {B : ShiftBoxes S}
    {cs : Fin μ.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hcs : ∀ i, B.HasNormalColour T (μ.single i) (cs i)) :
    ∃ P R, Q.IsPointedExpansion (μ.colouredExponent T cs) P
        (ι (μ.quantumBracelet _ halfVariable)) ∧
      Q.IsPointedExpansion (μ.colouredExponent T cs) R (ι (μ.quantumBangle _ halfVariable)) ∧
      Q.IsKeySupport (μ.colouredExponent T cs) P {κ | P κ ≠ 0 ∨ R κ ≠ 0} := by
  let c : Option μ.Loop → Fin T.numFaces × Fin 3 → ℕ := fun o =>
    o.elim (fun l => ∑ i ∈ μ.arcIndices, μ.weight i * cs i l) fun j => cs j
  obtain ⟨hcW, lab, hlab, hint, hpar, hnonempty⟩ :=
    μ.exists_componentLabelling hb B T hcs (c := c) rfl fun _ => rfl
  exact μ.exists_isKeySupport_of_labelling hb hι hQ hcs rfl (c := c) rfl (fun _ => rfl) hlab
    hint hpar hnonempty (fun j A h₁ h₂ _ => μ.forall_or_forall_not_of_loop B T hcs j _ A h₁ h₂)
    fun hc A => μ.not_of_invariant_arcs hb B T hcs rfl hc A

end Canon.MarkedSurface
