import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.RCLike.Basic

/-!
# The cup product of two real one-cocycles

Real cochains of degree one that take the values of a homomorphism on cycles are cocycles, and
their Alexander–Whitney product vanishes on boundaries, changes by a value on the boundary when
one factor changes by a coboundary, and is skew-symmetric on cycles.
-/

noncomputable section

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The edge from the `i`-th to the `j`-th vertex of a singular simplex. -/
def SingularSimplex.edge (σ : SingularSimplex X n) (i j : Fin (n + 1)) : SingularSimplex X 1 :=
  σ.comp ⟨stdSimplex.map ![i, j], stdSimplex.continuous_map _⟩

lemma SingularSimplex.edge_face (σ : SingularSimplex X (n + 1)) (k : Fin (n + 2))
    (i j : Fin (n + 1)) :
    (σ.face k).edge i j = σ.edge (k.succAbove i) (k.succAbove j) := by
  refine ContinuousMap.ext fun p => congrArg σ ?_
  show stdSimplex.map k.succAbove (stdSimplex.map ![i, j] p) =
    stdSimplex.map ![k.succAbove i, k.succAbove j] p
  rw [show (![k.succAbove i, k.succAbove j] : Fin 2 → Fin (n + 2)) = k.succAbove ∘ ![i, j] from
    funext fun x => by fin_cases x <;> rfl, ← stdSimplex.map_comp_apply]

lemma SingularSimplex.face_two_eq_edge (σ : SingularSimplex X 2) : σ.face 2 = σ.edge 0 1 := by
  refine ContinuousMap.ext fun p => congrArg σ ?_
  show stdSimplex.map (Fin.succAbove 2) p = stdSimplex.map ![0, 1] p
  exact congrArg (fun f => stdSimplex.map f p) (funext fun x => by fin_cases x <;> rfl)

lemma SingularSimplex.face_zero_eq_edge (σ : SingularSimplex X 2) : σ.face 0 = σ.edge 1 2 := by
  refine ContinuousMap.ext fun p => congrArg σ ?_
  show stdSimplex.map (Fin.succAbove 0) p = stdSimplex.map ![1, 2] p
  exact congrArg (fun f => stdSimplex.map f p) (funext fun x => by fin_cases x <;> rfl)

lemma SingularSimplex.face_one_eq_edge (σ : SingularSimplex X 2) : σ.face 1 = σ.edge 0 2 := by
  refine ContinuousMap.ext fun p => congrArg σ ?_
  show stdSimplex.map (Fin.succAbove 1) p = stdSimplex.map ![0, 2] p
  exact congrArg (fun f => stdSimplex.map f p) (funext fun x => by fin_cases x <;> rfl)

/-- The cup product of two real one-cochains, on a two-simplex: the first on the edge from the
vertex `0` to the vertex `1` times the second on the edge from `1` to `2`. -/
def realCupCochain (a b : SingularSimplex X 1 → ℝ) (σ : SingularSimplex X 2) : ℝ :=
  a (σ.face 2) * b (σ.face 0)

/-- A cochain is a cocycle when its values on the three edges of each two-simplex add up. -/
def IsRealOneCocycle (a : SingularSimplex X 1 → ℝ) : Prop :=
  ∀ σ : SingularSimplex X 2, a (σ.edge 0 2) = a (σ.edge 0 1) + a (σ.edge 1 2)

lemma IsRealOneCocycle.edge {a : SingularSimplex X 1 → ℝ} (ha : IsRealOneCocycle a)
    (τ : SingularSimplex X 3) :
    a (τ.edge 0 2) = a (τ.edge 0 1) + a (τ.edge 1 2) ∧
      a (τ.edge 1 3) = a (τ.edge 1 2) + a (τ.edge 2 3) ∧
      a (τ.edge 0 3) = a (τ.edge 0 1) + a (τ.edge 1 3) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [SingularSimplex.edge_face, Fin.succAbove, Fin.lt_def] using ha (τ.face 3)
  · simpa [SingularSimplex.edge_face, Fin.succAbove, Fin.lt_def] using ha (τ.face 0)
  · simpa [SingularSimplex.edge_face, Fin.succAbove, Fin.lt_def] using ha (τ.face 2)

/-- The cup product of two cocycles vanishes on boundaries. -/
theorem evalChain_realCupCochain_boundary {a b : SingularSimplex X 1 → ℝ}
    (ha : IsRealOneCocycle a) (hb : IsRealOneCocycle b) (w : singularChains X 3) :
    evalChain (realCupCochain a b) (singularBoundary X 2 w) = 0 :=
  DFunLike.congr_fun
    (singularChains_addHom_ext
      (f := (evalChain (realCupCochain a b)).comp (singularBoundary X 2)) (g := 0) fun τ => by
      obtain ⟨a1, a2, a3⟩ := ha.edge τ
      obtain ⟨b1, b2, b3⟩ := hb.edge τ
      simp [singularBoundary_toChain, Fin.sum_univ_four, realCupCochain,
        SingularSimplex.face_two_eq_edge, SingularSimplex.face_zero_eq_edge,
        SingularSimplex.edge_face, Fin.succAbove, Fin.lt_def]
      linear_combination -(b (τ.edge 2 3)) * a1 + a (τ.edge 0 1) * b2) w

/-- The `i`-th vertex of a singular simplex, as a simplex of dimension zero. -/
def SingularSimplex.vertex (σ : SingularSimplex X n) (i : Fin (n + 1)) : SingularSimplex X 0 :=
  σ.comp ⟨stdSimplex.map fun _ => i, stdSimplex.continuous_map _⟩

lemma SingularSimplex.vertex_edge (σ : SingularSimplex X n) (i j : Fin (n + 1)) (k : Fin 2) :
    (σ.edge i j).vertex k = σ.vertex (![i, j] k) := by
  refine ContinuousMap.ext fun p => congrArg σ ?_
  show stdSimplex.map ![i, j] (stdSimplex.map (fun _ : Fin 1 => k) p) =
    stdSimplex.map (fun _ : Fin 1 => ![i, j] k) p
  exact stdSimplex.map_comp_apply (fun _ : Fin 1 => k) ![i, j] p

lemma SingularSimplex.singularBoundary_eq_edge (σ : SingularSimplex X 2) :
    singularBoundary X 1 σ.toChain =
      (σ.edge 1 2).toChain - (σ.edge 0 2).toChain + (σ.edge 0 1).toChain := by
  have h : ∀ f : Fin 3 → singularChains X 1,
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • f i = f 0 - f 1 + f 2 := fun f => by
    simp [Fin.sum_univ_three, sub_eq_add_neg]
  rw [singularBoundary_toChain, h, σ.face_zero_eq_edge, σ.face_one_eq_edge, σ.face_two_eq_edge]

lemma SingularSimplex.singularBoundary_eq_vertex (σ : SingularSimplex X 1) :
    singularBoundary X 0 σ.toChain = (σ.vertex 1).toChain - (σ.vertex 0).toChain := by
  have h : ∀ k : Fin 2, σ.face k = σ.vertex (k.succAbove 0) := fun k =>
    ContinuousMap.ext fun p => congrArg σ (congrArg (fun f => stdSimplex.map f p)
      (funext fun x => congrArg _ (Subsingleton.elim (α := Fin 1) x 0)))
  rw [singularBoundary_toChain]
  simp [Fin.sum_univ_two, h, sub_eq_add_neg]

/-- A cochain that vanishes on every cycle is the coboundary of a function of points. -/
theorem exists_eq_sub_vertex {a : SingularSimplex X 1 → ℝ}
    (h : ∀ z ∈ singularCycles X 0, evalChain a z = 0) :
    ∃ f : SingularSimplex X 0 → ℝ,
      ∀ σ : SingularSimplex X 1, a σ = f (σ.vertex 1) - f (σ.vertex 0) := by
  have hw : ∀ y : (singularBoundary X 0).range, ∃ x, singularBoundary X 0 x = y :=
    fun y => y.2
  choose s hs using hw
  let g : (singularBoundary X 0).range →+ ℝ :=
    AddMonoidHom.mk' (fun y => evalChain a (s y)) fun y y' => by
      have e : s y + s y' - s (y + y') ∈ singularCycles X 0 := by
        show singularBoundary X 0 _ = 0
        rw [map_sub, map_add, hs, hs, hs]
        simp
      have := h _ e
      rw [map_sub, map_add, sub_eq_zero] at this
      exact this.symm
  obtain ⟨G, hG⟩ := (Module.Baer.of_divisible (A := ℝ)).extension_property_addMonoidHom
    (singularBoundary X 0).range.subtype Subtype.val_injective g
  refine ⟨fun p => G p.toChain, fun σ => ?_⟩
  have e : G (singularBoundary X 0 σ.toChain) =
      evalChain a (s ⟨_, σ.toChain, rfl⟩) :=
    DFunLike.congr_fun hG ⟨_, σ.toChain, rfl⟩
  rw [← map_sub, ← σ.singularBoundary_eq_vertex, e, ← evalChain_toChain a σ, ← sub_eq_zero,
    ← map_sub]
  refine h _ ?_
  show singularBoundary X 0 _ = 0
  rw [map_sub, hs, sub_self]

/-- Cocycles with the same values on cycles have the same cup products on a cycle. -/
theorem evalChain_realCupCochain_congr {a a' b b' : SingularSimplex X 1 → ℝ}
    (ha : ∀ z ∈ singularCycles X 0, evalChain a z = evalChain a' z)
    (hb : ∀ z ∈ singularCycles X 0, evalChain b z = evalChain b' z)
    (ha' : IsRealOneCocycle a') (hbc : IsRealOneCocycle b)
    {c : singularChains X 2} (hc : singularBoundary X 1 c = 0) :
    evalChain (realCupCochain a b) c = evalChain (realCupCochain a' b') c := by
  have key : ∀ p q : SingularSimplex X 1 → ℝ, (∀ z ∈ singularCycles X 0, evalChain p z =
      evalChain q z) → ∀ z ∈ singularCycles X 0, evalChain (p - q) z = 0 := fun p q hpq z hz => by
    rw [show evalChain (p - q) = evalChain p - evalChain q from
      singularChains_addHom_ext fun σ => by simp, AddMonoidHom.sub_apply, hpq z hz, sub_self]
  obtain ⟨f, hf⟩ := exists_eq_sub_vertex (key a a' ha)
  obtain ⟨g, hg⟩ := exists_eq_sub_vertex (key b b' hb)
  have e : evalChain (realCupCochain a b) = evalChain (realCupCochain a' b') +
      (evalChain fun σ : SingularSimplex X 1 => f (σ.vertex 0) * b σ).comp (singularBoundary X 1) -
      (evalChain fun σ : SingularSimplex X 1 => a' σ * g (σ.vertex 1)).comp
        (singularBoundary X 1) := by
    refine singularChains_addHom_ext fun σ => ?_
    have h1 := hf (σ.edge 0 1)
    have h2 := hg (σ.edge 1 2)
    simp only [Pi.sub_apply, SingularSimplex.vertex_edge, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1 h2
    simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      σ.singularBoundary_eq_edge, map_add, map_sub, evalChain_toChain, realCupCochain,
      SingularSimplex.face_two_eq_edge, SingularSimplex.face_zero_eq_edge,
      SingularSimplex.vertex_edge, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hbc σ, ha' σ]
    linear_combination b (σ.edge 1 2) * h1 + a' (σ.edge 0 1) * h2
  rw [e]
  simp [hc]

/-- The cup product of two cocycles is skew-symmetric on cycles. -/
theorem evalChain_realCupCochain_swap {a b : SingularSimplex X 1 → ℝ}
    (ha : IsRealOneCocycle a) (hb : IsRealOneCocycle b)
    {c : singularChains X 2} (hc : singularBoundary X 1 c = 0) :
    evalChain (realCupCochain b a) c = -evalChain (realCupCochain a b) c := by
  have h0 : evalChain (fun σ : SingularSimplex X 1 => a σ * b σ)
      (singularBoundary X 1 c) = 0 := by rw [hc, map_zero]
  have e : evalChain (realCupCochain a b) + evalChain (realCupCochain b a) =
      -(evalChain fun σ : SingularSimplex X 1 => a σ * b σ).comp (singularBoundary X 1) := by
    refine singularChains_addHom_ext fun σ => ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
      σ.singularBoundary_eq_edge, map_add, map_sub, evalChain_toChain, realCupCochain,
      SingularSimplex.face_two_eq_edge, SingularSimplex.face_zero_eq_edge]
    rw [ha σ, hb σ]
    ring
  have := DFunLike.congr_fun e c
  simp only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, h0,
    neg_zero] at this
  linarith

/-- A cochain taking the values of a homomorphism on homology classes of cycles is a cocycle. -/
theorem isRealOneCocycle_of_cycleClass {u : singularHomology 1 X →+ ℝ}
    {a : SingularSimplex X 1 → ℝ}
    (h : ∀ z : singularCycles X 0, evalChain a z.1 = u (cycleClass X 0 z)) :
    IsRealOneCocycle a := fun σ => by
  have hz : singularBoundary X 1 σ.toChain ∈ singularCycles X 0 :=
    singularBoundary_boundary _
  have h0 : cycleClass X 0 ⟨_, hz⟩ = 0 := (cycleClass_eq_zero_iff _).2 ⟨σ.toChain, rfl⟩
  have := h ⟨_, hz⟩
  rw [h0, map_zero] at this
  simp only [σ.singularBoundary_eq_edge, map_add, map_sub, evalChain_toChain] at this
  linarith

/-- Every homomorphism on first homology is taken by some cochain on cycles. -/
theorem exists_cochain_eq_cycleClass (u : singularHomology 1 X →+ ℝ) :
    ∃ a : SingularSimplex X 1 → ℝ,
      ∀ z : singularCycles X 0, evalChain a z.1 = u (cycleClass X 0 z) := by
  obtain ⟨G, hG⟩ := (Module.Baer.of_divisible (A := ℝ)).extension_property_addMonoidHom
    (singularCycles X 0).subtype Subtype.val_injective (u.comp (cycleClass X 0))
  refine ⟨fun σ => G σ.toChain, fun z => ?_⟩
  rw [show evalChain (fun σ : SingularSimplex X 1 => G σ.toChain) = G from
    singularChains_addHom_ext fun σ => evalChain_toChain _ σ]
  exact DFunLike.congr_fun hG z

end Canon

end
