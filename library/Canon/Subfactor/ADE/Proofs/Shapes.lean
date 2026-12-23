import Canon.Lemmas.Graph.SmallNorm.FiniteNorm
import Canon.Lemmas.Subfactor.PrincipalGraphConnected
import Canon.Subfactor.ADE.Proofs.RelativeCommutant
import Canon.Subfactor.Amenable.Proofs
import Canon.Subfactor.FactorPrincipalGraph

/-!
# The shapes of the principal graphs of index at most four

For an inclusion `N ≤ M` of factors of type II₁ of finite index the principal graph is connected
and countable, so it has a presentation on a vertex type in `Type`. By `‖Γ‖² ≤ [M : N]`, with
equality at finite depth, and Smith's theorem it is a finite Dynkin graph in index below `4` and
an extended or infinite one in index `4`.

## Main results

* `Subfactor.exists_isPrincipalGraph_of_jonesIndex_ne_top`: existence on a vertex type in `Type`.
* `Subfactor.isDynkin_of_jonesIndex_lt_four`: the shapes in index below `4`.
* `Subfactor.isExtended_or_isInfinite_of_jonesIndex_eq_four`: the shapes in index `4`.
-/

open scoped ENNReal
open SmallNormGraph

universe u v

/-- A connected graph in which every vertex has finitely many neighbours has countably many
vertices. -/
theorem SimpleGraph.Connected.countable_of_finite_neighborSet {V : Type v} {G : SimpleGraph V}
    (hG : G.Connected) (hfin : ∀ x, (G.neighborSet x).Finite) : Countable V := by
  obtain ⟨x₀⟩ := hG.nonempty
  let S : ℕ → Set V := fun n => (fun T => ⋃ x ∈ T, G.neighborSet x)^[n] {x₀}
  have hS : ∀ n, (S n).Finite := by
    intro n
    induction n with
    | zero => exact Set.finite_singleton _
    | succ n ih =>
      simp only [S, Function.iterate_succ_apply']
      exact ih.biUnion fun x _ => hfin x
  have hall : ∀ y, ∃ n, y ∈ S n := by
    intro y
    obtain ⟨w⟩ := hG x₀ y
    suffices h : ∀ {a b : V}, G.Walk a b → (∃ n, a ∈ S n) → ∃ n, b ∈ S n from
      h w ⟨0, rfl⟩
    intro a b w
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
      rintro ⟨n, hn⟩
      refine ih ⟨n + 1, ?_⟩
      simp only [S, Function.iterate_succ_apply']
      exact Set.mem_biUnion (s := S n) hn hab
  have h : (⋃ n, S n) = Set.univ := Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 (hall y)
  have hc : (Set.univ : Set V).Countable := h ▸ Set.countable_iUnion fun n => (hS n).countable
  exact Set.countable_univ_iff.1 hc

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- The principal graph of a subfactor of finite index is connected. -/
theorem connected_support_of_isPrincipalGraph (hΓ : N.IsPrincipalGraph M Γ) :
    (support Γ.adj).Connected := by
  obtain ⟨hN, hM, hNM, hidx, hΓ⟩ := hΓ
  obtain ⟨-, -, n, -, r, -, -, -, -, -, -, E, b, bs, tr, -, -, -, -, hEN, hEl, hEr, hb, hbs,
    -, -, -⟩ := exists_algebraic_data N M hN hM hNM hidx
  obtain ⟨hPN, hPM, -, -⟩ := isSchurSemisimple_tensorPowerSucc N M hN hM hNM hidx
  exact hΓ.connected hEN hEl hEr b bs hb hbs hPN hPM

/-- The principal graph of a subfactor of finite index has countably many vertices. -/
theorem countable_of_isPrincipalGraph (hΓ : N.IsPrincipalGraph M Γ) : Countable V := by
  refine (connected_support_of_isPrincipalGraph hΓ).countable_of_finite_neighborSet fun x => ?_
  refine (finite_neighbours_of_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1 hΓ.2.2.2.2
    x).subset fun y hy => ?_
  rcases ((SimpleGraph.fromRel_adj (fun v w => Γ.adj v w ≠ 0) x y).1 hy).2 with h | h
  · exact h
  · exact fun h0 => h ((Γ.adj_comm _ _).trans h0)

/-- A principal graph with its vertices renamed is a principal graph. -/
theorem isPrincipalGraph_relabel {A : Type u} [Ring A] [Algebra ℂ A] {P : Subalgebra ℂ A}
    (h : IsPrincipalGraph P Γ) {W : Type*} (e : W ≃ V) :
    IsPrincipalGraph P
      (⟨fun a b => Γ.adj (e a) (e b), fun _ _ => Γ.adj_comm _ _, e.symm Γ.base⟩ :
        PointedGraph W) := by
  obtain ⟨hfin, X, ⟨hirr, hinj, hsurj, hadj⟩, hb⟩ := h
  refine ⟨hfin, X ∘ e, ⟨fun w => hirr _, fun w w' hww => e.injective (hinj _ _ hww),
    fun L hL => ?_, fun w w' => hadj _ _⟩, ?_⟩
  · obtain ⟨v, hv⟩ := hsurj L hL
    exact ⟨e.symm v, by simpa using hv⟩
  · simpa using hb

/-- A subfactor with a finite principal graph has finite depth. -/
theorem isFiniteDepth_of_finite {A : Type u} [Ring A] [Algebra ℂ A] {P : Subalgebra ℂ A}
    (h : IsPrincipalGraph P Γ) [_root_.Finite V] : IsFiniteDepth P := by
  obtain ⟨n, ⟨e⟩⟩ := _root_.Finite.exists_equiv_fin V
  exact ⟨Fin n, inferInstance, _, isPrincipalGraph_relabel h e.symm⟩

/-- A subfactor of finite index has a principal graph on a vertex type in `Type`. -/
theorem exists_isPrincipalGraph_of_jonesIndex_ne_top (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hidx : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (V : Type) (Γ : PointedGraph V), N.IsPrincipalGraph M Γ := by
  obtain ⟨W, Δ, hΔ⟩ := exists_isPrincipalGraph_of_isSimpleRing _ (hN.isSimpleRing_comap hNM)
    (VonNeumannAlgebra.finite_and_projective_comap_of_jonesIndex_ne_top hNM hidx)
  have hΔ' : N.IsPrincipalGraph M Δ := ⟨hN, hM, hNM, hidx, hΔ⟩
  have := countable_of_isPrincipalGraph hΔ'
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat W
  let g : W ≃ Set.range f := Equiv.ofInjective f hf
  exact ⟨Set.range f, _, hN, hM, hNM, hidx, isPrincipalGraph_relabel hΔ g.symm⟩

/-- The principal graph of a subfactor has more vertices than its base. -/
theorem exists_ne_base (hΓ : N.IsPrincipalGraph M Γ) : ∃ v, v ≠ Γ.base := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hN, hM, hNM, hidx, hΓ⟩ := hΓ
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM hidx
  have hdim := Tower.finrank_relativeCommutant_eq_walkCount hJ hΓ 1
  have h0 : Γ.walkCount 2 Γ.base = 0 := by
    rw [PointedGraph.walkCount_succ]
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [hcon w, adj_self_of_isPrincipalGraph hΓ, mul_zero]
  rw [show 2 * 1 = 2 from rfl, h0] at hdim
  have := hJ.finite_relativeCommutant 1
  have : Nontrivial B := nontrivial_of_ne _ _ hJ.isAlgebraic.one_ne_zero
  exact (Module.finrank_pos (R := ℂ) (M := relativeCommutant (T 0) (T 1))).ne' hdim

/-- **The shapes in index below four.** The principal graph is one of `A_n`, `D_n`, `E₆`, `E₇`,
`E₈`. -/
theorem isDynkin_of_jonesIndex_lt_four (hΓ : N.IsPrincipalGraph M Γ)
    (h : VonNeumannAlgebra.jonesIndex N M < 4) : SmallNormGraph.Finite Γ.adj := by
  refine finite_of_graphNorm_lt Γ (fun v => adj_self_of_isPrincipalGraph hΓ.2.2.2.2 v)
    (connected_support_of_isPrincipalGraph hΓ) (lt_of_not_ge fun h2 => h.not_ge ?_)
  have h4 := (sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1 hΓ.2.2.2.1
    hΓ.2.2.2.2).1
  calc (4 : ℝ≥0∞) = 2 ^ 2 := by norm_num
    _ ≤ Γ.graphNorm ^ 2 := pow_le_pow_left' h2 2
    _ ≤ _ := h4

/-- The Dynkin graphs are finite. -/
theorem finite_of_isDynkin {A : V → V → ℕ} (h : SmallNormGraph.Finite A) : _root_.Finite V := by
  rcases h with ⟨n, -, e, -⟩ | ⟨n, -, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
    exact _root_.Finite.of_equiv _ e

/-- The Dynkin graphs have no multiple edges. -/
theorem adj_le_one_of_isDynkin {A : V → V → ℕ} (h : SmallNormGraph.Finite A) (a b : V) :
    A a b ≤ 1 := by
  rcases h with ⟨n, -, e, he⟩ | ⟨n, -, e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ <;>
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he]
    simp only [onFin, pathAdj, forkAdj, twigAdj]
    split_ifs <;> omega

/-- **The shapes in index four.** The principal graph is one of the extended or infinite Dynkin
graphs. -/
theorem isExtended_or_isInfinite_of_jonesIndex_eq_four (hΓ : N.IsPrincipalGraph M Γ)
    (h : VonNeumannAlgebra.jonesIndex N M = 4) :
    SmallNormGraph.Extended Γ.adj ∨ SmallNormGraph.Infinite Γ.adj := by
  obtain ⟨hle, heq⟩ := sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hΓ.1 hΓ.2.1 hΓ.2.2.1
    hΓ.2.2.2.1 hΓ.2.2.2.2
  have h2 : Γ.graphNorm ≤ 2 := by
    by_contra hlt
    refine absurd (hle.trans_eq h) (not_le.2 ?_)
    calc (4 : ℝ≥0∞) = 2 ^ 2 := by norm_num
      _ < _ := ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 hlt)
  rcases classify_of_graphNorm_le Γ (fun v => adj_self_of_isPrincipalGraph hΓ.2.2.2.2 v)
    (connected_support_of_isPrincipalGraph hΓ) h2 with hf | he | hi
  · have hfin := finite_of_isDynkin hf
    have hdepth := isFiniteDepth_of_finite hΓ.2.2.2.2
    have h4 := (heq hdepth).1.trans h
    exact absurd h4 (ne_of_lt (lt_of_lt_of_eq
      (ENNReal.pow_lt_pow_left two_ne_zero (hf.graphNorm_lt Γ)) (by norm_num)))
  · exact .inl he
  · exact .inr hi

end Subfactor
