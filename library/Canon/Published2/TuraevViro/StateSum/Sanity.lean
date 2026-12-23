/-
Tests for the state sums of Turaev–Viro type.
-/
import Canon.Lemmas.Links2.TuraevViro.PairedGluing
import Canon.Lemmas.TuraevViro.LevelThreeFactor
import Canon.Published2.TuraevViro.StateSum
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the state sums of Turaev–Viro type

The weight of a triangle is the same in the two tetrahedra that contain it, and the symbol of a
tetrahedron does not depend on the numbering of its vertices. With the quantum weights the state sum
of a triangulation by glued tetrahedra is its Turaev–Viro sum. With two colours and the weights of
the group of order two the state sum of the 3-sphere is `1 / 2`, and with one colour it counts the
cells of the triangulation.
-/

namespace Published2.TuraevViro.StateSumTests

open _root_.TuraevViro QuantumGroup

variable {τ C R : Type*} {g : TetrahedralGluing τ}

/-! ### The symmetries -/

/-- A property of permutations holds for all of them if it holds for the transpositions of
neighbours and is kept by products. -/
theorem perm_induction {n : ℕ} {p : Equiv.Perm (Fin (n + 1)) → Prop} (h1 : p 1)
    (hm : ∀ σ ρ, p σ → p ρ → p (σ * ρ)) (hs : ∀ i : Fin n, p (Equiv.swap i.castSucc i.succ))
    (σ : Equiv.Perm (Fin (n + 1))) : p σ := by
  have h : σ ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hs i
  | one => exact h1
  | mul x y _ _ hx hy => exact hm x y hx hy

/-- The weight of a triangle does not depend on the order of its edges. -/
theorem triangle_perm (w : Weights C R) (ρ : Equiv.Perm (Fin 3)) (x : Fin 3 → C) :
    w.triangle (x (ρ 0)) (x (ρ 1)) (x (ρ 2)) = w.triangle (x 0) (x 1) (x 2) := by
  induction ρ using perm_induction generalizing x with
  | h1 => rfl
  | hm σ ρ hσ hρ => exact (hρ (x ∘ σ)).trans (hσ x)
  | hs i =>
    fin_cases i
    · exact w.triangle_swap_left _ _ _
    · exact w.triangle_swap_right _ _ _

/-- The symbol of a tetrahedron does not depend on the numbering of its vertices. -/
theorem tetrahedron_perm (w : Weights C R) (π : Equiv.Perm (Fin 4)) (x : Sym2 (Fin 4) → C) :
    w.tetrahedron (x s(π 0, π 1)) (x s(π 0, π 2)) (x s(π 1, π 2)) (x s(π 2, π 3)) (x s(π 1, π 3))
        (x s(π 0, π 3)) =
      w.tetrahedron (x s(0, 1)) (x s(0, 2)) (x s(1, 2)) (x s(2, 3)) (x s(1, 3)) (x s(0, 3)) := by
  induction π using perm_induction generalizing x with
  | h1 => rfl
  | hm σ ρ hσ hρ => exact (hρ (x ∘ Sym2.map σ)).trans (hσ x)
  | hs i =>
    fin_cases i
    · change w.tetrahedron (x s(1, 0)) (x s(1, 2)) (x s(0, 2))
        (x s(2, 3)) (x s(0, 3)) (x s(1, 3)) = _
      rw [Sym2.eq_swap]
      exact w.tetrahedron_swap_right _ _ _ _ _ _
    · change w.tetrahedron (x s(0, 2)) (x s(0, 1)) (x s(2, 1))
        (x s(1, 3)) (x s(2, 3)) (x s(0, 3)) = _
      rw [Sym2.eq_swap (a := (2 : Fin 4)) (b := 1)]
      exact w.tetrahedron_swap_left _ _ _ _ _ _
    · change w.tetrahedron (x s(0, 1)) (x s(0, 3)) (x s(1, 3))
        (x s(3, 2)) (x s(1, 2)) (x s(0, 2)) = _
      rw [Sym2.eq_swap (a := (3 : Fin 4)) (b := 2), w.tetrahedron_swap_right]
      exact w.tetrahedron_flip _ _ _ _ _ _

/-- A triangle has the same weight in the two tetrahedra that contain it. -/
theorem triangleWeight_partner (w : Weights C R) (c : g.Edge → C) (t : τ) (a : Fin 4) :
    triangleWeight w c (g.partner (t, a)).1 (g.partner (t, a)).2 = triangleWeight w c t a := by
  have h : ∀ (σ : Equiv.Perm (Fin 4)) (a : Fin 4), ∃ ρ : Equiv.Perm (Fin 3), ∀ k,
      a ∉ ((![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2] k : TetrahedronEdge) :
        Sym2 (Fin 4)) ∧
      ((![faceEdge (σ a) 0 1, faceEdge (σ a) 1 2, faceEdge (σ a) 0 2] (ρ k) : TetrahedronEdge) :
        Sym2 (Fin 4)) =
      ((![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2] k : TetrahedronEdge) :
        Sym2 (Fin 4)).map σ := by
    set_option maxRecDepth 100000 in decide
  obtain ⟨ρ, hρ⟩ := h (g.vertexMap (t, a)) a
  have ha : g.vertexMap (t, a) a = (g.partner (t, a)).2 := g.vertexMap_self (t, a)
  rw [ha] at hρ
  have hc : ∀ k, c (Quot.mk _ ((g.partner (t, a)).1, ![faceEdge (g.partner (t, a)).2 0 1,
      faceEdge (g.partner (t, a)).2 1 2, faceEdge (g.partner (t, a)).2 0 2] (ρ k))) =
      c (Quot.mk _ (t, ![faceEdge a 0 1, faceEdge a 1 2, faceEdge a 0 2] k)) := fun k =>
    congrArg c (Quot.sound ⟨a, (hρ k).1, rfl, (hρ k).2⟩).symm
  have h2 := triangle_perm w ρ fun k => c (Quot.mk _ ((g.partner (t, a)).1,
    ![faceEdge (g.partner (t, a)).2 0 1, faceEdge (g.partner (t, a)).2 1 2,
      faceEdge (g.partner (t, a)).2 0 2] k))
  simp only [hc] at h2
  exact h2.symm

/-! ### The quantum weights -/

/-- The theta symbol does not depend on the order of its first two colours. -/
theorem thetaSymbol_left (q : ℂˣ) (i j k : ℕ) : thetaSymbol q i j k = thetaSymbol q j i k := by
  unfold thetaSymbol
  rw [show j + i + k = i + j + k by omega, show j + i - k = i + j - k by omega,
    show i + k - j = k + i - j by omega, show k + j - i = j + k - i by omega]
  ring

/-- The theta symbol does not depend on the order of its last two colours. -/
theorem thetaSymbol_right (q : ℂˣ) (i j k : ℕ) : thetaSymbol q i j k = thetaSymbol q i k j := by
  unfold thetaSymbol
  rw [show i + k + j = i + j + k by omega, show i + k - j = k + i - j by omega,
    show k + j - i = j + k - i by omega, show j + i - k = i + j - k by omega]
  ring

/-- The quantum `6j`-symbol does not change when its first two columns are exchanged. -/
theorem sixJSymbol_left (q : ℂˣ) (i j k l m n : ℕ) :
    sixJSymbol q i j k l m n = sixJSymbol q j i k m l n := by
  unfold sixJSymbol racahSum racahFaceSum racahQuadSum
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val]
  simp only [show j + i + k = i + j + k by omega, show k + m + l = k + l + m by omega,
    show j + i + m + l = i + j + l + m by omega]
  refine Finset.sum_congr ?_ fun z _ => ?_
  · congr 1
    · ac_rfl
    · ac_rfl
  · ring

/-- The quantum `6j`-symbol does not change when its last two columns are exchanged. -/
theorem sixJSymbol_right (q : ℂˣ) (i j k l m n : ℕ) :
    sixJSymbol q i j k l m n = sixJSymbol q i k j l n m := by
  unfold sixJSymbol racahSum racahFaceSum racahQuadSum
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val]
  simp only [show i + k + j = i + j + k by omega, show i + n + m = i + m + n by omega,
    show k + j + n + m = j + k + m + n by omega]
  refine Finset.sum_congr ?_ fun z _ => ?_
  · congr 1
    · ac_rfl
    · ac_rfl
  · ring

/-- The quantum `6j`-symbol does not change when the colours in its last two columns change rows. -/
theorem sixJSymbol_flip (q : ℂˣ) (i j k l m n : ℕ) :
    sixJSymbol q i j k l m n = sixJSymbol q i m n l j k := by
  unfold sixJSymbol racahSum racahFaceSum racahQuadSum
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val]
  simp only [show m + l + k = k + l + m by omega, show n + l + j = j + l + n by omega,
    show i + m + l + j = i + j + l + m by omega, show i + n + l + k = i + k + l + n by omega,
    show m + n + j + k = j + k + m + n by omega]
  refine Finset.sum_congr ?_ fun z _ => ?_
  · congr 1
    · ac_rfl
  · ring

open Classical in
/-- The quantum dimensions, theta symbols and `6j`-symbols as weights of a state sum. The weight of
a triangle is zero if its colours are not admissible at the level `r`. -/
noncomputable def thetaWeights (q : ℂˣ) (r : ℕ) (v : ℂ) : Weights ℕ ℂ where
  edge := colorWeight q
  triangle i j k := if IsAdmissibleColorTriple r i j k then thetaSymbol q i j k else 0
  tetrahedron := sixJSymbol q
  vertex := v
  triangle_swap_left i j k := by
    have h : IsAdmissibleColorTriple r i j k ↔ IsAdmissibleColorTriple r j i k := by
      simp only [IsAdmissibleColorTriple, add_comm, and_left_comm, and_comm]
    simp only [h, thetaSymbol_left q i j k]
  triangle_swap_right i j k := by
    have h : IsAdmissibleColorTriple r i j k ↔ IsAdmissibleColorTriple r i k j := by
      unfold IsAdmissibleColorTriple
      rw [add_right_comm i k j]
      constructor <;> rintro ⟨hi, hj, hk, h1, h2, h3, h4⟩ <;>
        exact ⟨hi, hk, hj, by omega, by omega, by omega, h4⟩
    simp only [h, thetaSymbol_right q i j k]
  tetrahedron_swap_left := sixJSymbol_left q
  tetrahedron_swap_right := sixJSymbol_right q
  tetrahedron_flip := sixJSymbol_flip q

/-- For an admissible colouring the weights of a triangle and of a tetrahedron are those of the
library. -/
theorem thetaWeights_eq {q : ℂˣ} {r : ℕ} {v : ℂ} {c : g.Edge → ℕ} (hc : g.IsAdmissibleColoring r c)
    (t : τ) (a : Fin 4) :
    triangleWeight (thetaWeights q r v) c t a = g.thetaFaceWeight q c t a ∧
      tetrahedronWeight (thetaWeights q r v) c t = g.sixJTetrahedronWeight q c t :=
  ⟨if_pos (hc t a), rfl⟩

/-! ### The Turaev–Viro invariants -/

section Quantum

open Links.PairedGluing SpineCalculus

variable {K M : Type*} [Field K] [TopologicalSpace M] (T : GluedTetrahedra M) (r : ℕ) (A : Kˣ)

/-- The weights of the Turaev–Viro invariant of level `r`. -/
def quantumWeights : Weights ℕ K where
  edge i := (-1) ^ i * QuantumGroup.qInt (A ^ 2) (i + 1)
  triangle i j k := if Admissible r i j k then faceSymbol A i j k else 0
  tetrahedron := sixJ A
  vertex := (((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 / (-2 * r)
  triangle_swap_left i j k := by
    have h : ({i, j, k} : Multiset ℕ) = {j, i, k} := Multiset.cons_swap _ _ _
    simp only [admissible_congr h, faceSymbol_congr A h]
  triangle_swap_right i j k := by
    have h : ({i, j, k} : Multiset ℕ) = {i, k, j} := congrArg (i ::ₘ ·) (Multiset.cons_swap _ _ _)
    simp only [admissible_congr h, faceSymbol_congr A h]
  tetrahedron_swap_left := sixJ_swap_columns A
  tetrahedron_swap_right i j k l m n := by
    rw [sixJ_cycle_columns, sixJ_swap_columns, sixJ_cycle_columns, sixJ_cycle_columns]
  tetrahedron_flip i j k l m n := by
    rw [sixJ_cycle_columns, sixJ_swap_rows, ← sixJ_cycle_columns]

/-- A colouring is admissible if it is on the first side of each face. -/
theorem mem_admissibleColourings_iff_face {c : T.Edge → ℕ} : c ∈ T.admissibleColourings r ↔
    ∀ f : T.Face, Admissible r (T.sideColours c (T.side (f, false))).1
      (T.sideColours c (T.side (f, false))).2.1 (T.sideColours c (T.side (f, false))).2.2 := by
  classical
  simp only [GluedTetrahedra.admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  refine ⟨fun h f => h.2 _, fun h => ?_⟩
  have h2 : ∀ x : T.Tet × Fin 4,
      Admissible r (T.sideColours c x).1 (T.sideColours c x).2.1 (T.sideColours c x).2.2 := by
    intro x
    obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective x
    · exact h f
    · exact (admissible_congr (((T.sideColours_multiset c _).trans (T.sideMultiset_glue c f)).trans
        (T.sideColours_multiset c _).symm)).2 (h f)
  refine ⟨?_, h2⟩
  rintro ⟨t, s⟩
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
  obtain ⟨d, had, hbd⟩ := (by decide : ∀ a b : Fin 4, ∃ d, a ≠ d ∧ b ≠ d) a b
  obtain ⟨x, hx⟩ := T.exists_sideMultiset_eq c t a b d hab had hbd
  have h3 := ((admissible_congr (hx.trans (T.sideColours_multiset c (t, x)).symm)).2 (h2 (t, x))).1
  have h4 : T.colour c t a b hab = c (Quot.mk _ (t, s)) :=
    congrArg (fun s => c (Quot.mk _ (t, s))) (Subtype.ext hs.symm)
  omega

/-- The weight of a colouring of glued tetrahedra. -/
theorem colouringWeight_quantumWeights (c : T.Edge → ℕ) :
    colouringWeight (quantumWeights r A) (c ∘ edgeEquiv T) =
      if c ∈ T.admissibleColourings r then
        (∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1)) *
          (∏ f : T.Face, T.faceWeight A c f) * ∏ t : T.Tet, T.tetWeight A c t
      else 0 := by
  classical
  have h1 : ∀ (t : T.Tet) (a b : Fin 4) (h : a ≠ b), (c ∘ edgeEquiv T)
      ((pairedGluing T).edge t a b h) = T.colour c t a b h := fun t a b h =>
    congrArg (fun s => c (Quot.mk _ (t, s))) (Subtype.ext Sym2.toFinset_mk_eq)
  have h2 : ∀ s : T.Tet × Fin 4, triangleWeight (quantumWeights r A) (c ∘ edgeEquiv T) s.1 s.2 =
      if Admissible r (T.sideColours c s).1 (T.sideColours c s).2.1 (T.sideColours c s).2.2 then
        faceSymbol A (T.sideColours c s).1 (T.sideColours c s).2.1 (T.sideColours c s).2.2
      else 0 := fun s => by
    rw [triangleWeight, (quantumWeights r A).triangle_swap_right]
    exact congr (congr (congrArg (quantumWeights r A).triangle (h1 s.1 _ _ _)) (h1 s.1 _ _ _))
      (h1 s.1 _ _ _)
  let W : (pairedGluing T).Face → K :=
    Quot.lift (fun s => triangleWeight (quantumWeights r A) (c ∘ edgeEquiv T) s.1 s.2)
      fun s _ h => h ▸ (triangleWeight_partner _ _ s.1 s.2).symm
  have hE : ∏ᶠ e, (quantumWeights r A).edge ((c ∘ edgeEquiv T) e) =
      ∏ e : T.Edge, (-1) ^ c e * QuantumGroup.qInt (A ^ 2) (c e + 1) :=
    (finprod_comp_equiv (edgeEquiv T) (f := fun e => (quantumWeights r A).edge (c e))).trans
      (finprod_eq_prod_of_fintype _)
  have hF : ∏ᶠ F : (pairedGluing T).Face,
      triangleWeight (quantumWeights r A) (c ∘ edgeEquiv T) F.out.1 F.out.2 =
      ∏ f : T.Face, if Admissible r (T.sideColours c (T.side (f, false))).1
        (T.sideColours c (T.side (f, false))).2.1 (T.sideColours c (T.side (f, false))).2.2 then
          T.faceWeight A c f else 0 := by
    rw [← finprod_comp_equiv (faceEquiv T), finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun f _ => ?_
    rw [GluedTetrahedra.faceWeight, ← h2 (T.side (f, false))]
    exact congrArg W (Quot.out_eq _)
  have hT : ∏ᶠ t, tetrahedronWeight (quantumWeights r A) (c ∘ edgeEquiv T) t =
      ∏ t, T.tetWeight A c t := by
    rw [finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [tetrahedronWeight, h1]
    rfl
  rw [colouringWeight, hE, hF, hT]
  by_cases hc : c ∈ T.admissibleColourings r
  · rw [if_pos hc, Finset.prod_congr rfl fun f _ =>
      if_pos ((mem_admissibleColourings_iff_face T r).1 hc f)]
  · rw [if_neg hc]
    obtain ⟨f, hf⟩ := not_forall.1 (mt (mem_admissibleColourings_iff_face T r).2 hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ f) (if_neg hf), mul_zero, zero_mul]

/-- With the quantum weights the state sum of glued tetrahedra is their Turaev–Viro sum. -/
theorem stateSum_quantumWeights
    (hA : ∀ n : ℕ, 0 < n → n < r → QuantumGroup.qInt (A ^ 2) (n : ℤ) ≠ (0 : K)) :
    stateSum (quantumWeights r A) (truncatedGluing T) = T.turaevViro r A := by
  classical
  have h1 : ∑ᶠ c : (pairedGluing T).Edge → ℕ, colouringWeight (quantumWeights r A) c =
      ∑ c ∈ T.admissibleColourings r, T.kauffmanLinsWeight A c := by
    rw [← finsum_comp_equiv ((edgeEquiv T).symm.arrowCongr (Equiv.refl ℕ))]
    change ∑ᶠ c : T.Edge → ℕ, colouringWeight (quantumWeights r A) (c ∘ edgeEquiv T) = _
    rw [finsum_eq_sum_of_support_subset (s := T.admissibleColourings r)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [colouringWeight_quantumWeights, if_pos hc]
      rw [GluedTetrahedra.admissibleColourings] at hc
      exact (T.kauffmanLinsWeight_eq hA (Finset.mem_filter.1 hc).2).symm
    · intro c hc
      by_contra h
      exact hc ((colouringWeight_quantumWeights T r A c).trans (if_neg h))
  exact congrArg₂ (fun (n : ℕ) x => (quantumWeights r A).vertex ^ n * x) (card_vertex T) h1

end Quantum

/-! ### Empty and ideal triangulations -/

/-- Without tetrahedra there is one colouring, and the state sum is `1`. -/
theorem stateSum_of_isEmpty {C R : Type} [CommRing R] (w : Weights C R)
    (G : TruncatedTetrahedralGluing) [IsEmpty G.ι] : stateSum w G = 1 := by
  have h1 : IsEmpty G.toTetrahedralGluing.Edge := ⟨Quot.ind fun x => isEmptyElim x.1⟩
  have h2 : IsEmpty G.toTetrahedralGluing.Face := ⟨Quot.ind fun x => isEmptyElim x.1⟩
  have h3 : ∀ c : G.toTetrahedralGluing.Edge → C, colouringWeight w c = 1 := fun c => by
    rw [colouringWeight, finprod_of_isEmpty, finprod_of_isEmpty, finprod_of_isEmpty, one_mul,
      one_mul]
  rw [stateSum, finsum_congr h3, finsum_unique, Nat.card_eq_zero.2 (.inl ⟨fun v => ?_⟩), pow_zero,
    one_mul]
  obtain ⟨t, -⟩ := v.2.1
  exact isEmptyElim t

/-- If all vertices are ideal, the state sum is the sum of the weights of all colourings. -/
theorem stateSum_of_truncated {C R : Type} [CommRing R] (w : Weights C R)
    (G : TruncatedTetrahedralGluing) (hG : ∀ t a, G.truncated t a) :
    stateSum w G = ∑ᶠ c : G.toTetrahedralGluing.Edge → C, colouringWeight w c := by
  rw [stateSum, Nat.card_eq_zero.2 (.inl ⟨fun v => ?_⟩), pow_zero, one_mul]
  obtain ⟨t, a, h⟩ := v.2.1
  exact v.2.2 ⟨t, a, hG t a, h⟩

/-! ### The 3-sphere -/

/-- Two tetrahedra, each face of one of them glued to the same face of the other. -/
def doubleGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner f := by rw [Fin.rev_rev]
  partner_ne f h := (by decide : ∀ t : Fin 2, t.rev ≠ t) f.1 (congrArg Prod.fst h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

/-- The 3-sphere, glued from two tetrahedra with the same boundary. -/
def sphere : TruncatedTetrahedralGluing where
  ι := Fin 2
  finite := inferInstance
  toTetrahedralGluing := doubleGluing
  truncated _ _ := False
  truncated_glue _ _ _ := Iff.rfl

/-- The two tetrahedra have four vertices together. -/
theorem card_vertices_sphere : Nat.card {v : sphere.toTetrahedralGluing.space //
    (∃ t a, sphere.toTetrahedralGluing.vertex t a = v) ∧
      ¬ Triangulation.IsIdealVertex sphere v} = 4 := by
  have h1 : ∀ t a, doubleGluing.vertex t a = doubleGluing.vertex 0 a := by
    intro t a
    fin_cases t
    · rfl
    · obtain ⟨b, hb⟩ := exists_ne a
      refine Quot.sound ⟨b, Pi.single_eq_of_ne hb _, rfl, fun c => rfl⟩
  let k : doubleGluing.space → Fin 4 → ℝ :=
    Quot.lift (fun x => (x.2 : Fin 4 → ℝ)) fun x y ⟨a, _, _, h⟩ => (funext h).symm
  have h2 : Function.Injective fun a : Fin 4 => doubleGluing.vertex 0 a := fun a b hab => by
    have h3 : (Pi.single a 1 : Fin 4 → ℝ) = Pi.single b 1 := congrArg k hab
    by_contra hne
    have := congrFun h3 a
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    exact one_ne_zero this
  rw [← Nat.card_congr (Equiv.ofBijective (fun a : Fin 4 =>
    (⟨doubleGluing.vertex 0 a, ⟨(0 : Fin 2), a, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩ :
      {v : sphere.toTetrahedralGluing.space //
        (∃ t a, sphere.toTetrahedralGluing.vertex t a = v) ∧
          ¬ Triangulation.IsIdealVertex sphere v})) ⟨fun a b h => h2 (congrArg Subtype.val h), ?_⟩),
    Nat.card_fin]
  rintro ⟨_, ⟨t, a, rfl⟩, _⟩
  exact ⟨a, Subtype.ext (h1 t a).symm⟩

/-- Each edge of the two tetrahedra is glued to the same edge of the other. -/
theorem mk_edge (t : Fin 2) (e : TetrahedronEdge) :
    (Quot.mk _ (t, e) : doubleGluing.Edge) = Quot.mk _ (0, e) := by
  fin_cases t
  · rfl
  · have h : ∀ e : TetrahedronEdge, ∃ a, a ∉ (e : Sym2 (Fin 4)) := by decide
    obtain ⟨a, ha⟩ := h e
    exact Quot.sound ⟨a, ha, rfl, (Sym2.map_id' ▸ rfl : _ = _)⟩

/-- The edges of the 3-sphere are those of the first tetrahedron. -/
theorem bijective_edge :
    Function.Bijective fun e : TetrahedronEdge => (Quot.mk _ (0, e) : doubleGluing.Edge) := by
  refine ⟨fun e e' h => congrArg (Quot.lift Prod.snd fun x y ⟨a, _, _, h⟩ =>
    Subtype.ext (h.trans (congrFun Sym2.map_id _)).symm) h, fun e => ?_⟩
  induction e using Quot.ind with | _ x =>
  exact ⟨x.2, (mk_edge x.1 x.2).symm⟩

/-- The triangles of the 3-sphere are those of the first tetrahedron. -/
theorem bijective_face :
    Function.Bijective fun a : Fin 4 => (Quot.mk _ (0, a) : doubleGluing.Face) := by
  refine ⟨fun a b h => congrArg (Quot.lift Prod.snd fun x y h =>
    (congrArg Prod.snd h : (doubleGluing.partner x).2 = y.2)) h, fun f => ?_⟩
  induction f using Quot.ind with | _ x =>
  obtain ⟨t, a⟩ := x
  fin_cases t
  · exact ⟨a, rfl⟩
  · exact ⟨a, Quot.sound rfl⟩

/-- The weight of a colouring of the 3-sphere has a factor for each of its six edges, four triangles
and two tetrahedra. -/
theorem colouringWeight_sphere [CommRing R] (w : Weights C R) (c : doubleGluing.Edge → C) :
    colouringWeight w c = (∏ e : TetrahedronEdge, w.edge (c (Quot.mk _ (0, e)))) *
      (∏ a, triangleWeight w c 0 a) * tetrahedronWeight w c 0 ^ 2 := by
  have h1 : ∀ t, tetrahedronWeight w c t = tetrahedronWeight w c 0 := fun t => by
    simp only [tetrahedronWeight, TetrahedralGluing.edge, mk_edge t]
  have h2 : ∀ t a, triangleWeight w c t a = triangleWeight w c 0 a := fun t a => by
    simp only [triangleWeight, mk_edge t]
  have h3 : ∀ a, (Quot.mk _ (0, a) : doubleGluing.Face).out.2 = a := fun a =>
    congrArg (Quot.lift Prod.snd fun x y h =>
      (congrArg Prod.snd h : (doubleGluing.partner x).2 = y.2))
      (Quot.out_eq (Quot.mk _ (0, a) : doubleGluing.Face))
  have h4 : ∏ᶠ e, w.edge (c e) = ∏ e : TetrahedronEdge, w.edge (c (Quot.mk _ (0, e))) :=
    (finprod_eq_of_bijective _ bijective_edge fun _ => rfl).symm.trans
      (finprod_eq_prod_of_fintype _)
  have h5 : ∏ᶠ f : doubleGluing.Face, triangleWeight w c f.out.1 f.out.2 =
      ∏ a, triangleWeight w c 0 a :=
    (finprod_eq_of_bijective _ bijective_face fun a =>
      ((h2 _ _).trans (congrArg _ (h3 a))).symm).symm.trans (finprod_eq_prod_of_fintype _)
  rw [colouringWeight, h4, h5, finprod_congr h1, finprod_eq_prod_of_fintype, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Weights with one colour. -/
def unitWeights (a b s v : ℤ) : Weights Unit ℤ where
  edge _ := a
  triangle _ _ _ := b
  tetrahedron _ _ _ _ _ _ := s
  vertex := v
  triangle_swap_left _ _ _ := rfl
  triangle_swap_right _ _ _ := rfl
  tetrahedron_swap_left _ _ _ _ _ _ := rfl
  tetrahedron_swap_right _ _ _ _ _ _ := rfl
  tetrahedron_flip _ _ _ _ _ _ := rfl

/-- With one colour the state sum counts the four vertices, six edges, four triangles and two
tetrahedra of the 3-sphere. -/
theorem stateSum_unitWeights (a b s v : ℤ) :
    stateSum (unitWeights a b s v) sphere = v ^ 4 * (a ^ 6 * b ^ 4 * s ^ 2) := by
  have h : ∀ c : doubleGluing.Edge → Unit, colouringWeight (unitWeights a b s v) c =
      a ^ 6 * b ^ 4 * s ^ 2 := fun c => by
    rw [colouringWeight_sphere]
    exact congrArg₂ _ (congrArg₂ _ (Finset.prod_const a) (Finset.prod_const b)) rfl
  unfold stateSum
  rw [card_vertices_sphere]
  exact congrArg _ ((finsum_unique _).trans (h _))

/-- The weights of the group of order two: a colouring counts if the colours of the edges of each
triangle add up to zero. -/
def parityWeights : Weights (ZMod 2) ℚ where
  edge _ := 1
  triangle i j k := if i + j + k = 0 then 1 else 0
  tetrahedron _ _ _ _ _ _ := 1
  vertex := 1 / 2
  triangle_swap_left i j k := by rw [add_comm i j]
  triangle_swap_right i j k := by rw [add_right_comm]
  tetrahedron_swap_left _ _ _ _ _ _ := rfl
  tetrahedron_swap_right _ _ _ _ _ _ := rfl
  tetrahedron_flip _ _ _ _ _ _ := rfl

/-- With two colours and the weights of the group of order two the 3-sphere has the state sum
`1 / 2`: of the sixty-four colourings eight count, and there are four vertices. -/
theorem stateSum_sphere : stateSum parityWeights sphere = 1 / 2 := by
  have h1 : Function.Bijective fun (c : doubleGluing.Edge → ZMod 2) (e : TetrahedronEdge) =>
      c (Quot.mk _ (0, e)) :=
    ((Equiv.ofBijective _ bijective_edge).symm.arrowCongr (Equiv.refl (ZMod 2))).bijective
  have h2 : ∑ᶠ c : doubleGluing.Edge → ZMod 2, colouringWeight parityWeights c = 8 := by
    rw [finsum_eq_of_bijective _ h1 (g := fun χ : TetrahedronEdge → ZMod 2 =>
      if ∀ a, χ (faceEdge a 0 1) + χ (faceEdge a 1 2) + χ (faceEdge a 0 2) = 0 then (1 : ℚ) else 0)
      fun c => ?_, finsum_eq_sum_of_fintype, Finset.sum_boole]
    · have : (Finset.univ.filter fun χ : TetrahedronEdge → ZMod 2 =>
          ∀ a, χ (faceEdge a 0 1) + χ (faceEdge a 1 2) + χ (faceEdge a 0 2) = 0).card = 8 := by
        decide +kernel
      rw [this]
      norm_num
    · rw [colouringWeight_sphere]
      simp [parityWeights, triangleWeight, tetrahedronWeight, Finset.prod_boole]
  unfold stateSum
  rw [card_vertices_sphere]
  refine (congrArg (fun x => parityWeights.vertex ^ 4 * x) h2).trans ?_
  norm_num [parityWeights]

/-! ### The edges that are read -/

/-- Weights that tell the edges apart: the product of the colours for a triangle, and for a
tetrahedron the sum of the products of the colours of opposite edges. -/
def productWeights : Weights ℕ ℕ where
  edge i := i
  triangle i j k := i * j * k
  tetrahedron i j k l m n := i * l + j * m + k * n
  vertex := 1
  triangle_swap_left i j k := by rw [mul_comm i j]
  triangle_swap_right i j k := by rw [mul_right_comm]
  tetrahedron_swap_left i j k l m n := by rw [add_comm (i * l)]
  tetrahedron_swap_right i j k l m n := by rw [add_right_comm]
  tetrahedron_flip i j k l m n := by rw [mul_comm j m, mul_comm k n]

/-- The colouring of the 3-sphere with the colour `2 ^ a + 2 ^ b` on the edge from `a` to `b`. -/
def powerColouring : doubleGluing.Edge → ℕ :=
  Quot.lift (fun x => Sym2.lift ⟨fun a b : Fin 4 => 2 ^ (a : ℕ) + 2 ^ (b : ℕ),
    fun _ _ => add_comm _ _⟩ (x.2 : Sym2 (Fin 4))) fun x y ⟨_, _, _, h⟩ => by
      rw [h]
      exact congrArg _ (congrFun Sym2.map_id _).symm

/-- The symbol of a tetrahedron is read on its three pairs of opposite edges. -/
theorem tetrahedronWeight_powerColouring :
    tetrahedronWeight productWeights powerColouring (0 : Fin 2) = 3 * 12 + 5 * 10 + 6 * 9 :=
  rfl

/-- The weight of a triangle is read on the three edges that do not contain the opposite vertex. -/
theorem triangleWeight_powerColouring (a : Fin 4) :
    triangleWeight productWeights powerColouring (0 : Fin 2) a =
      ![6 * 12 * 10, 5 * 12 * 9, 3 * 10 * 9, 3 * 6 * 5] a := by
  revert a
  decide

end Published2.TuraevViro.StateSumTests
