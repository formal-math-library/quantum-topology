import Canon.Other.Proofs.Lemmas.Topology.CupCochain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDuality
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedCap
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Pairing cap products with one-cocycles

The values of cochains on integral chains with scalars, the detection of real one-cycles that bound
by one-cocycles, and the value of a one-cocycle on the cap product of a two-cochain with a
three-chain: with a coboundary locally zero off an open set, it is a cup product on the boundary.
-/

noncomputable section

open Finsupp Filter

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ} {R : Type} [CommRing R]

/-- A cochain has the same values on an integral chain and on it as a chain with scalars. -/
lemma linearCombination_scalarChain (φ : SingularSimplex X n → R) (c : singularChains X n) :
    linearCombination R φ (scalarChain R n c) = evalChain φ c :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (linearCombination R φ).toAddMonoidHom.comp (scalarChain R n)) (g := evalChain φ)
    fun σ ↦ by simp) c

/-- The coboundary of a one-cochain for the trivial twist. -/
lemma coboundary_trivial_one (b : SingularSimplex X 1 → R) (σ : SingularSimplex X 2) :
    (EdgeTwist.trivial X R).coboundary 1 b σ = b (σ.edge 1 2) - b (σ.edge 0 2) +
      b (σ.edge 0 1) := by
  simp only [EdgeTwist.trivial_coboundary_one, SingularSimplex.face_two_eq_edge,
    SingularSimplex.face_one_eq_edge, SingularSimplex.face_zero_eq_edge]

/-- One-cocycles for the trivial twist are real one-cocycles. -/
lemma coboundary_trivial_eq_zero_iff {b : SingularSimplex X 1 → ℝ} :
    (EdgeTwist.trivial X ℝ).coboundary 1 b = 0 ↔ IsRealOneCocycle b := by
  simp only [funext_iff, coboundary_trivial_one, Pi.zero_apply, IsRealOneCocycle]
  exact forall_congr' fun σ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The coboundary for the trivial twist commutes with pulling back along a map. -/
lemma coboundary_trivial_comp {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    (φ : SingularSimplex Y n → R) (σ : SingularSimplex X (n + 1)) :
    (EdgeTwist.trivial X R).coboundary n (fun τ ↦ φ (f.comp τ)) σ =
      (EdgeTwist.trivial Y R).coboundary n φ (f.comp σ) :=
  congrFun ((EdgeTwist.trivial Y R).coboundary_comap f φ) σ

/-- A cochain has the same value on a chain and on its part in a subset when it vanishes on the
other simplices of the chain. -/
lemma linearCombination_restrictChain {S : Set X} (φ : SingularSimplex X n → R)
    {c : TwistedChains X R n} (h : ∀ σ ∈ c.support, ¬ Set.range σ ⊆ S → φ σ = 0) :
    linearCombination R (fun σ ↦ φ (EdgeTwist.inclSimplex S σ))
        (EdgeTwist.restrictChain R S n c) = linearCombination R φ c := by
  conv_lhs => rw [← sum_single c]
  conv_rhs => rw [← sum_single c]
  simp only [Finsupp.sum, map_sum, linearCombination_single]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  by_cases hS : Set.range σ ⊆ S
  · obtain ⟨τ, rfl⟩ : ∃ τ, EdgeTwist.inclSimplex S τ = σ :=
      ⟨⟨fun t ↦ ⟨σ t, hS ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ ↦ rfl⟩
    rw [EdgeTwist.restrictChain_incl, linearCombination_single]
  · rw [EdgeTwist.restrictChain_single_of_not hS, map_zero, h σ hσ hS, smul_zero]

/-- With coefficients in a field a chain on which all cocycles vanish is a boundary. -/
lemma exists_boundary_eq_of_forall_coboundary_eq_zero {K : Type} [Field K]
    {z : TwistedChains X K n}
    (h : ∀ b : SingularSimplex X n → K, (EdgeTwist.trivial X K).coboundary n b = 0 →
      linearCombination K b z = 0) :
    ∃ w, (EdgeTwist.trivial X K).boundary n w = z := by
  by_contra hz
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_le_ker_of_notMem
    (p := LinearMap.range ((EdgeTwist.trivial X K).boundary n)) hz
  have hb : linearCombination K (fun σ ↦ f (single σ 1)) = f := lhom_ext fun σ a ↦ by
    rw [linearCombination_single, ← map_smul, smul_single_one]
  refine hfz ((DFunLike.congr_fun hb z).symm.trans (h _ ?_))
  funext σ
  change linearCombination K (fun σ ↦ f (single σ 1)) _ = 0
  rw [hb]
  exact hf ⟨_, rfl⟩

/-- A real one-chain on which all one-cocycles vanish is a boundary. -/
lemma exists_boundary_eq_of_forall_cocycle {z : TwistedChains X ℝ 1}
    (h : ∀ b : SingularSimplex X 1 → ℝ, IsRealOneCocycle b → linearCombination ℝ b z = 0) :
    ∃ w, (EdgeTwist.trivial X ℝ).boundary 1 w = z :=
  exists_boundary_eq_of_forall_coboundary_eq_zero fun b hb ↦
    h b (coboundary_trivial_eq_zero_iff.1 hb)

/-- On a three-simplex the coboundary of the product of a cochain with a cocycle is the product of
the coboundary with the cocycle. -/
lemma coboundary_realCupCochain (a : SingularSimplex X 1 → ℝ) {b : SingularSimplex X 1 → ℝ}
    (hb : IsRealOneCocycle b) (τ : SingularSimplex X 3) :
    (EdgeTwist.trivial X ℝ).coboundary 2 (realCupCochain a b) τ =
      (EdgeTwist.trivial X ℝ).coboundary 1 a (τ.face 3) * b (τ.edge 2 3) := by
  obtain ⟨-, b2, -⟩ := hb.edge τ
  have h : (EdgeTwist.trivial X ℝ).coboundary 2 (realCupCochain a b) τ =
      realCupCochain a b (τ.face 0) - realCupCochain a b (τ.face 1) +
        realCupCochain a b (τ.face 2) - realCupCochain a b (τ.face 3) := by
    simp [EdgeTwist.coboundary_apply, Fin.sum_univ_four, EdgeTwist.height, EdgeTwist.segment,
      EdgeTwist.trivial, sub_eq_add_neg, pow_succ]
  rw [h, coboundary_trivial_one]
  simp only [realCupCochain, SingularSimplex.face_two_eq_edge, SingularSimplex.face_zero_eq_edge,
    SingularSimplex.edge_face]
  simp [Fin.succAbove]
  linear_combination a (τ.edge 0 1) * b2

/-- The value of a one-cochain on the cap product of a two-cochain with a three-chain. -/
lemma linearCombination_cap_trivial (φ : SingularSimplex X 2 → R) (b : SingularSimplex X 1 → R)
    (c : TwistedChains X R 3) :
    linearCombination R b ((EdgeTwist.trivial X R).cap (show 2 + 1 = 3 from rfl) φ c) =
      linearCombination R (fun τ ↦ φ (τ.face 3) * b (τ.edge 2 3)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single τ a =>
    have hfront : τ.comp (affineSimplex (simplexVertex ∘ frontIndex (show 2 ≤ 3 by omega))) =
        τ.face 3 := by
      refine ContinuousMap.ext fun t ↦ congrArg τ ?_
      rw [show frontIndex (show 2 ≤ 3 by omega) = Fin.succAbove 3 from
        funext fun i ↦ by fin_cases i <;> rfl]
      exact (map_eq_affineSimplex _ t).symm
    have hback : τ.comp (affineSimplex
        (simplexVertex ∘ backIndex (show 2 + 1 = 3 from rfl))) = τ.edge 2 3 := by
      refine ContinuousMap.ext fun t ↦ congrArg τ ?_
      rw [show backIndex (show 2 + 1 = 3 from rfl) = (![2, 3] : Fin 2 → Fin 4) from
        funext fun i ↦ by fin_cases i <;> rfl]
      exact (map_eq_affineSimplex _ t).symm
    rw [← smul_single_one τ a]
    simp only [map_smul]
    congr 1
    simp [EdgeTwist.cap_single, EdgeTwist.height, EdgeTwist.segment, EdgeTwist.trivial, hfront,
      hback]

open EdgeTwist in
/-- On late subdivisions of a chain with boundary in `B`, a cocycle takes on the cap product with
the coboundary of a cochain, closed on an open set round `B` and the complement of `W`, the value
of the cup product of the two on the boundary of the chain. -/
lemma eventually_linearCombination_cap_coboundary {W B N : Set X} (hW : IsOpen W) (hN : IsOpen N)
    (hcover : ∀ x, x ∈ W ∨ x ∈ N) (hBN : B ⊆ N) {μ : TwistedChains X ℝ 3}
    (hμ : (EdgeTwist.trivial X ℝ).boundary 2 μ ∈ twistedWithin ℝ B 2)
    {A : SingularSimplex X 1 → ℝ}
    (hA : ∀ τ : SingularSimplex X 2, Set.range τ ⊆ N →
      (EdgeTwist.trivial X ℝ).coboundary 1 A τ = 0) :
    ∀ᶠ r : ℕ in atTop, ∀ b : SingularSimplex X 1 → ℝ, IsRealOneCocycle b → linearCombination ℝ
        (fun σ ↦ b ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).comp σ))
        ((EdgeTwist.trivial W ℝ).cap (show 2 + 1 = 2 + 1 from rfl)
          ((EdgeTwist.trivial W ℝ).coboundary 1
            fun σ ↦ A ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).comp σ))
          (EdgeTwist.restrictChain ℝ W 3 (subdivisions (n := 2) μ r))) =
      linearCombination ℝ (realCupCochain A b) ((EdgeTwist.trivial X ℝ).boundary 2 μ) := by
  set ι : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  filter_upwards [eventually_subdivisions_small μ (U := fun c : Bool ↦ cond c W N)
    (fun c ↦ by cases c; exacts [hN, hW])
    fun x ↦ (hcover x).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩] with r hsmall b hb
  set F : SingularSimplex X 3 → ℝ := (EdgeTwist.trivial X ℝ).coboundary 2 (realCupCochain A b)
    with hF
  have hF' : ∀ τ, F τ = _ := coboundary_realCupCochain A hb
  have hFN : ∀ τ : SingularSimplex X 3, Set.range τ ⊆ N → F τ = 0 := fun τ hτ ↦ by
    rw [hF', hA _ ((Set.range_comp_subset_range _ τ).trans hτ), zero_mul]
  have hFB : ∀ d ∈ twistedWithin ℝ B 3, linearCombination ℝ F d = 0 := fun d hd ↦ by
    rw [linearCombination_apply]
    exact Finset.sum_eq_zero fun τ hτ ↦ by simp only [hFN τ ((hd hτ).trans hBN), smul_zero]
  have hstep : ∀ k, linearCombination ℝ F (subdivisions μ k) = linearCombination ℝ F μ := by
    intro k
    induction k with
    | zero => simp [subdivisions]
    | succ k ih =>
      have e := congrArg (linearCombination ℝ F) (boundary_stepHomotopy μ k)
      rw [map_add, map_sub, ← ih] at *
      rw [hF, ← EdgeTwist.linearCombination_boundary, EdgeTwist.boundary_boundary, map_zero,
        zero_add, ← hF, hFB _ ?_] at e
      · linarith
      · rw [← twistedSmall_const]
        exact EdgeTwist.homotopy_mem_small _
          (by rw [twistedSmall_const]; exact boundary_subdivisions_mem hμ k)
  calc linearCombination ℝ (fun σ ↦ b (ι.comp σ)) _
      = linearCombination ℝ (fun τ : SingularSimplex W 3 ↦ F (EdgeTwist.inclSimplex W τ))
          (EdgeTwist.restrictChain ℝ W 3 (subdivisions μ r)) := by
        rw [linearCombination_cap_trivial]
        congr 2
        funext τ
        rw [hF' (EdgeTwist.inclSimplex W τ)]
        exact congrArg₂ (· * ·) (coboundary_trivial_comp ι A _) rfl
    _ = linearCombination ℝ F (subdivisions μ r) :=
        linearCombination_restrictChain F fun τ hτ hn ↦ by
          obtain ⟨c, hc⟩ := hsmall.1 hτ
          cases c
          · exact hFN τ hc
          · exact absurd hc hn
    _ = linearCombination ℝ (realCupCochain A b) ((EdgeTwist.trivial X ℝ).boundary 2 μ) := by
        rw [hstep, hF, ← EdgeTwist.linearCombination_boundary]

end Canon

end
