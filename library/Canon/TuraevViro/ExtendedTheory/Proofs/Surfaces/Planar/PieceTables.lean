/-
The turns at the marked points of the surfaces of the braiding and of the twist.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpineMaps
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.TurnTable

/-!
# The tables of the braiding and of the twist

On the graph of the circles and all arcs of the braiding, or of the twist, the first and last
darts of the paths follow each other round the marked points in the orders of the configurations
of the braiding and of the twist.

## Main results

* `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_table`: the twelve turns of the braiding.
* `ShortProofs.TuraevViroExtended.IsTwistOrdered.exists_table`: the eight turns of the twist.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

section Braid

variable {W : BordismB (circle.sum circle) circle} {κ : Type}
  {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {N : ℕ} (hN : 2 < N)
  {U : SurfaceTriangulation false W.bendIn q} {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
  (hcut : IsCutThrough U pantsLoops γ N φ v) (hap : IsApart φ v (fun _ => 0) ![2, 1, 2])
  {p : Fin U.triangulation.numVertices → ℂ} (hstr : IsStraight U.triangulation p)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
    (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
  (hord : IsBraidOrdered p hN φ v)
include hcut hap hstr hP hord

/-- **The table of the braiding.**  The darts are the forward step at the outer marked point, the
first steps of the three arcs and the backward step; at the left one the backward step, the last
step of the arc `1` reversed and the forward step; at the right one the backward step, the last
steps of the arcs `2` and `0` reversed and the forward step. -/
theorem IsBraidOrdered.exists_table :
    ∃ u e₀ e₁ e₂ u' l c₁ l' r c₂ c₀ r' :
        U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (u.1 = (φ (finProdFinEquiv (0, stepFirst hN)),
          φ (finProdFinEquiv (0, stepSucc (stepFirst hN)))) ∧
        e₀.1 = (φ (finProdFinEquiv (0, stepFirst hN)), v 0 1) ∧
        e₁.1 = (φ (finProdFinEquiv (0, stepFirst hN)), v 1 1) ∧
        e₂.1 = (φ (finProdFinEquiv (0, stepFirst hN)), v 2 1) ∧
        u'.1 = (φ (finProdFinEquiv (0, stepFirst hN)), φ (finProdFinEquiv (0, stepLast hN)))) ∧
      (l.1 = (φ (finProdFinEquiv (1, stepFirst hN)), φ (finProdFinEquiv (1, stepLast hN))) ∧
        c₁.1 = (φ (finProdFinEquiv (1, stepFirst hN)), v 1 (N - 1)) ∧
        l'.1 = (φ (finProdFinEquiv (1, stepFirst hN)),
          φ (finProdFinEquiv (1, stepSucc (stepFirst hN))))) ∧
      (r.1 = (φ (finProdFinEquiv (2, stepFirst hN)), φ (finProdFinEquiv (2, stepLast hN))) ∧
        c₂.1 = (φ (finProdFinEquiv (2, stepFirst hN)), v 2 (N - 1)) ∧
        c₀.1 = (φ (finProdFinEquiv (2, stepFirst hN)), v 0 (N - 1)) ∧
        r'.1 = (φ (finProdFinEquiv (2, stepFirst hN)),
          φ (finProdFinEquiv (2, stepSucc (stepFirst hN))))) ∧
      (∀ e ∈ [u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r'],
        e.edge ∈ spineEdges U φ v Finset.univ) ∧
      let Γ := spineEdges U φ v Finset.univ
      (IsTurn U.closure.toMap Γ u e₀ ∧ IsTurn U.closure.toMap Γ e₀ e₁ ∧
        IsTurn U.closure.toMap Γ e₁ e₂ ∧ IsTurn U.closure.toMap Γ e₂ u' ∧
        IsTurn U.closure.toMap Γ u' u) ∧
      (IsTurn U.closure.toMap Γ l c₁ ∧ IsTurn U.closure.toMap Γ c₁ l' ∧
        IsTurn U.closure.toMap Γ l' l) ∧
      (IsTurn U.closure.toMap Γ r c₂ ∧ IsTurn U.closure.toMap Γ c₂ c₀ ∧
        IsTurn U.closure.toMap Γ c₀ r' ∧ IsTurn U.closure.toMap Γ r' r) := by
  have hN0 : 0 < N := by omega
  have hfwd : ∀ j, ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (j, stepFirst hN)),
        φ (finProdFinEquiv (j, stepSucc (stepFirst hN)))) ∧
      d.edge ∈ spineEdges U φ v Finset.univ := fun j => by
    obtain ⟨d, hd⟩ := hcut.exists_circle_dart j (stepFirst hN)
    exact ⟨d, hd, edge_mem_spineEdges.2 (Or.inl ⟨j, _, Or.inl hd⟩)⟩
  have hbwd : ∀ j, ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (j, stepFirst hN)), φ (finProdFinEquiv (j, stepLast hN))) ∧
      d.edge ∈ spineEdges U φ v Finset.univ := fun j => by
    obtain ⟨d, hd⟩ := hcut.exists_circle_dart j (stepLast hN)
    exact ⟨d.swap, (congrArg Prod.swap hd).trans (by rw [stepSucc_stepLast hN]; rfl),
      edge_mem_spineEdges.2 (Or.inl ⟨j, _, Or.inr (congrArg Prod.swap hd)⟩)⟩
  have hout : ∀ i, ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (0, stepFirst hN)), v i 1) ∧
      d.edge ∈ spineEdges U φ v Finset.univ := fun i => by
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart i hN0
    exact ⟨d, hd.trans (by rw [hap.start i hN0]; rfl),
      edge_mem_spineEdges.2 (Or.inr ⟨i, Finset.mem_univ i, 0, hN0, Or.inl hd⟩)⟩
  have hin : ∀ i, ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (![2, 1, 2] i, stepFirst hN)), v i (N - 1)) ∧
      d.edge ∈ spineEdges U φ v Finset.univ := fun i => by
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart i (show N - 1 < N by omega)
    exact ⟨d.swap, (congrArg Prod.swap hd).trans
        (by rw [Prod.swap_prod_mk, Nat.sub_add_cancel hN0, hap.finish i hN0]; rfl),
      edge_mem_spineEdges.2
        (Or.inr ⟨i, Finset.mem_univ i, N - 1, by omega, Or.inr (congrArg Prod.swap hd)⟩)⟩
  obtain ⟨u, hu, mu⟩ := hfwd 0
  obtain ⟨u', hu', mu'⟩ := hbwd 0
  obtain ⟨l, hl, ml⟩ := hbwd 1
  obtain ⟨l', hl', ml'⟩ := hfwd 1
  obtain ⟨r, hr, mr⟩ := hbwd 2
  obtain ⟨r', hr', mr'⟩ := hfwd 2
  obtain ⟨e₀, he₀, me₀⟩ := hout 0
  obtain ⟨e₁, he₁, me₁⟩ := hout 1
  obtain ⟨e₂, he₂, me₂⟩ := hout 2
  obtain ⟨c₀, hc₀, mc₀⟩ := hin 0
  obtain ⟨c₁, hc₁, mc₁⟩ := hin 1
  obtain ⟨c₂, hc₂, mc₂⟩ := hin 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc₀ hc₁ hc₂
  refine ⟨u, e₀, e₁, e₂, u', l, c₁, l', r, c₂, c₀, r', ⟨hu, he₀, he₁, he₂, hu'⟩, ⟨hl, hc₁, hl'⟩,
    ⟨hr, hc₂, hc₀, hr'⟩, ?_, ?_⟩
  · simp [mu, me₀, me₁, me₂, mu', ml, mc₁, ml', mr, mc₂, mc₀, mr']
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1⟩, c0, c1, c2⟩ := hord
  simp only [turnFrom] at a0 a1 a2 a3 b0 b1 c0 c1 c2
  have hcase : ∀ (j : Fin 3) (e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
      e.edge ∈ spineEdges U φ v Finset.univ → e.1.1 = φ (finProdFinEquiv (j, stepFirst hN)) →
      e.1.2 = φ (finProdFinEquiv (j, stepSucc (stepFirst hN))) ∨
        e.1.2 = φ (finProdFinEquiv (j, stepLast hN)) ∨
        ∃ i, j = 0 ∧ e.1.2 = v i 1 ∨ j = ![2, 1, 2] i ∧ e.1.2 = v i (N - 1) := fun j e he hv => by
    rcases hcut.edge_mem_at_loop hap (by omega) he (a := stepLast hN)
      (by rw [hv, stepSucc_stepLast hN]) with h | h | ⟨i, -, -, ⟨h0, h⟩ | ⟨h0, h⟩⟩
    · exact Or.inl (by rw [h, stepSucc_stepLast hN])
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, Or.inl ⟨h0.symm, h⟩⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inr ⟨h0.symm, h⟩⟩)
  refine ⟨?_, ?_, ?_⟩
  · have hne := hstr.chord_ne_zero u
    have hlist : [u, e₀, e₁, e₂, u'].Pairwise
        fun a b => turn (chord p a / chord p u) < turn (chord p b / chord p u) := by
      simp [chord, hu, he₀, he₁, he₂, hu', turn_div_self (by simpa [chord, hu] using hne)]
      (repeat' constructor) <;> linarith
    have hfst : ∀ e ∈ [u, e₀, e₁, e₂, u'], e.1.1 = φ (finProdFinEquiv (0, stepFirst hN)) := by
      simp [hu, he₀, he₁, he₂, hu']
    have hmem : ∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U φ v Finset.univ → e.1.1 = φ (finProdFinEquiv (0, stepFirst hN)) →
        e ∈ [u, e₀, e₁, e₂, u'] := fun e he hv => by
      rcases hcase 0 e he hv with h | h | ⟨i, ⟨-, h⟩ | ⟨hi, h⟩⟩
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hu]
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hu']
      · fin_cases i <;> simp [Subtype.ext_iff, Prod.ext_iff, hv, h, he₀, he₁, he₂]
      · fin_cases i <;> simp at hi
    have T : ∀ i (hi : i + 1 < [u, e₀, e₁, e₂, u'].length), IsTurn U.closure.toMap _
        [u, e₀, e₁, e₂, u'][i] [u, e₀, e₁, e₂, u'][i + 1] := fun i hi =>
      hstr.isTurn_of_sorted U.closure hP hne hlist hfst hmem hi
    exact ⟨T 0 (by simp), T 1 (by simp), T 2 (by simp), T 3 (by simp),
      hstr.isTurn_last U.closure hP hne hlist hfst hmem (i := 4) rfl (by omega)⟩
  · have hne := hstr.chord_ne_zero l
    have hlist : [l, c₁, l'].Pairwise
        fun a b => turn (chord p a / chord p l) < turn (chord p b / chord p l) := by
      simp [chord, hl, hc₁, hl', turn_div_self (by simpa [chord, hl] using hne)]
      (repeat' constructor) <;> linarith
    have hfst : ∀ e ∈ [l, c₁, l'], e.1.1 = φ (finProdFinEquiv (1, stepFirst hN)) := by
      simp [hl, hc₁, hl']
    have hmem : ∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U φ v Finset.univ → e.1.1 = φ (finProdFinEquiv (1, stepFirst hN)) →
        e ∈ [l, c₁, l'] := fun e he hv => by
      rcases hcase 1 e he hv with h | h | ⟨i, ⟨hi, h⟩ | ⟨hi, h⟩⟩
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hl']
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hl]
      · simp at hi
      · fin_cases i <;> simp at hi
        simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hc₁]
    have T : ∀ i (hi : i + 1 < [l, c₁, l'].length), IsTurn U.closure.toMap _
        [l, c₁, l'][i] [l, c₁, l'][i + 1] := fun i hi =>
      hstr.isTurn_of_sorted U.closure hP hne hlist hfst hmem hi
    exact ⟨T 0 (by simp), T 1 (by simp),
      hstr.isTurn_last U.closure hP hne hlist hfst hmem (i := 2) rfl (by omega)⟩
  · have hne := hstr.chord_ne_zero r
    have hlist : [r, c₂, c₀, r'].Pairwise
        fun a b => turn (chord p a / chord p r) < turn (chord p b / chord p r) := by
      simp [chord, hr, hc₂, hc₀, hr', turn_div_self (by simpa [chord, hr] using hne)]
      (repeat' constructor) <;> linarith
    have hfst : ∀ e ∈ [r, c₂, c₀, r'], e.1.1 = φ (finProdFinEquiv (2, stepFirst hN)) := by
      simp [hr, hc₂, hc₀, hr']
    have hmem : ∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U φ v Finset.univ → e.1.1 = φ (finProdFinEquiv (2, stepFirst hN)) →
        e ∈ [r, c₂, c₀, r'] := fun e he hv => by
      rcases hcase 2 e he hv with h | h | ⟨i, ⟨hi, h⟩ | ⟨hi, h⟩⟩
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hr']
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hr]
      · simp at hi
      · fin_cases i <;> simp at hi <;> simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hc₀, hc₂]
    have T : ∀ i (hi : i + 1 < [r, c₂, c₀, r'].length), IsTurn U.closure.toMap _
        [r, c₂, c₀, r'][i] [r, c₂, c₀, r'][i + 1] := fun i hi =>
      hstr.isTurn_of_sorted U.closure hP hne hlist hfst hmem hi
    exact ⟨T 0 (by simp), T 1 (by simp), T 2 (by simp),
      hstr.isTurn_last U.closure hP hne hlist hfst hmem (i := 3) rfl (by omega)⟩

end Braid

section Twist

variable {S : BordismB circle circle} {κ : Type} {q : κ → (circle.sum circle.reverse).carrier}
  {γ : Fin 2 → ℝ → S.bendIn.carrier} {N : ℕ} (hN : 2 < N)
  {U : SurfaceTriangulation false S.bendIn q} {φ : Fin (2 * N) → Fin U.triangulation.numVertices}
  {v : Fin 2 → ℕ → Fin U.triangulation.numVertices}
  (hcut : IsCutThrough U annulusLoops γ N φ v) (hap : IsApart φ v (fun _ => 1) fun _ => 0)
  {p : Fin U.triangulation.numVertices → ℂ} (hstr : IsStraight U.triangulation p)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
    (U.triangulation.IsPositiveOrdering S.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
include hcut hap hstr hP

/-- **The table of the twist.**  At the inner marked point the backward step, the first steps of
the arcs `0` and `1` and the forward step; at the outer one the forward step, the last steps of
the arcs `0` and `1` reversed and the backward step. -/
theorem IsTwistOrdered.exists_table (hord : IsTwistOrdered p hN φ v) :
    ∃ c₁ l q c₁' c₀ l' q' c₀' : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (c₁.1 = (φ (finProdFinEquiv (1, stepFirst hN)), φ (finProdFinEquiv (1, stepLast hN))) ∧
        l.1 = (φ (finProdFinEquiv (1, stepFirst hN)), v 0 1) ∧
        q.1 = (φ (finProdFinEquiv (1, stepFirst hN)), v 1 1) ∧
        c₁'.1 = (φ (finProdFinEquiv (1, stepFirst hN)),
          φ (finProdFinEquiv (1, stepSucc (stepFirst hN))))) ∧
      (c₀.1 = (φ (finProdFinEquiv (0, stepFirst hN)),
          φ (finProdFinEquiv (0, stepSucc (stepFirst hN)))) ∧
        l'.1 = (φ (finProdFinEquiv (0, stepFirst hN)), v 0 (N - 1)) ∧
        q'.1 = (φ (finProdFinEquiv (0, stepFirst hN)), v 1 (N - 1)) ∧
        c₀'.1 = (φ (finProdFinEquiv (0, stepFirst hN)), φ (finProdFinEquiv (0, stepLast hN)))) ∧
      (∀ e ∈ [c₁, l, q, c₁', c₀, l', q', c₀'], e.edge ∈ spineEdges U φ v Finset.univ) ∧
      let Γ := spineEdges U φ v Finset.univ
      (IsTurn U.closure.toMap Γ c₁ l ∧ IsTurn U.closure.toMap Γ l q ∧
        IsTurn U.closure.toMap Γ q c₁' ∧ IsTurn U.closure.toMap Γ c₁' c₁) ∧
      (IsTurn U.closure.toMap Γ c₀ l' ∧ IsTurn U.closure.toMap Γ l' q' ∧
        IsTurn U.closure.toMap Γ q' c₀' ∧ IsTurn U.closure.toMap Γ c₀' c₀) := by
  have hN0 : 0 < N := by omega
  have hfwd : ∀ j, ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (j, stepFirst hN)),
        φ (finProdFinEquiv (j, stepSucc (stepFirst hN)))) ∧
      d.edge ∈ spineEdges U φ v Finset.univ := fun j => by
    obtain ⟨d, hd⟩ := hcut.exists_circle_dart j (stepFirst hN)
    exact ⟨d, hd, edge_mem_spineEdges.2 (Or.inl ⟨j, _, Or.inl hd⟩)⟩
  have hbwd : ∀ j, ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (j, stepFirst hN)), φ (finProdFinEquiv (j, stepLast hN))) ∧
      d.edge ∈ spineEdges U φ v Finset.univ := fun j => by
    obtain ⟨d, hd⟩ := hcut.exists_circle_dart j (stepLast hN)
    exact ⟨d.swap, (congrArg Prod.swap hd).trans (by rw [stepSucc_stepLast hN]; rfl),
      edge_mem_spineEdges.2 (Or.inl ⟨j, _, Or.inr (congrArg Prod.swap hd)⟩)⟩
  have hout : ∀ i, ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (1, stepFirst hN)), v i 1) ∧
      d.edge ∈ spineEdges U φ v Finset.univ := fun i => by
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart i hN0
    exact ⟨d, hd.trans (by rw [hap.start i hN0]; rfl),
      edge_mem_spineEdges.2 (Or.inr ⟨i, Finset.mem_univ i, 0, hN0, Or.inl hd⟩)⟩
  have hin : ∀ i, ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (0, stepFirst hN)), v i (N - 1)) ∧
      d.edge ∈ spineEdges U φ v Finset.univ := fun i => by
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart i (show N - 1 < N by omega)
    exact ⟨d.swap, (congrArg Prod.swap hd).trans
        (by rw [Prod.swap_prod_mk, Nat.sub_add_cancel hN0, hap.finish i hN0]; rfl),
      edge_mem_spineEdges.2
        (Or.inr ⟨i, Finset.mem_univ i, N - 1, by omega, Or.inr (congrArg Prod.swap hd)⟩)⟩
  obtain ⟨c₁, hc₁, mc₁⟩ := hbwd 1
  obtain ⟨c₁', hc₁', mc₁'⟩ := hfwd 1
  obtain ⟨c₀, hc₀, mc₀⟩ := hfwd 0
  obtain ⟨c₀', hc₀', mc₀'⟩ := hbwd 0
  obtain ⟨l, hl, ml⟩ := hout 0
  obtain ⟨q, hq, mq⟩ := hout 1
  obtain ⟨l', hl', ml'⟩ := hin 0
  obtain ⟨q', hq', mq'⟩ := hin 1
  refine ⟨c₁, l, q, c₁', c₀, l', q', c₀', ⟨hc₁, hl, hq, hc₁'⟩, ⟨hc₀, hl', hq', hc₀'⟩, ?_, ?_⟩
  · simp [mc₁, ml, mq, mc₁', mc₀, ml', mq', mc₀']
  obtain ⟨⟨b0, b1, b2⟩, a0, a1, a2⟩ := hord
  simp only [turnFrom] at a0 a1 a2 b0 b1 b2
  have hcase : ∀ (j : Fin 2) (e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
      e.edge ∈ spineEdges U φ v Finset.univ → e.1.1 = φ (finProdFinEquiv (j, stepFirst hN)) →
      e.1.2 = φ (finProdFinEquiv (j, stepSucc (stepFirst hN))) ∨
        e.1.2 = φ (finProdFinEquiv (j, stepLast hN)) ∨
        ∃ i, j = 1 ∧ e.1.2 = v i 1 ∨ j = 0 ∧ e.1.2 = v i (N - 1) := fun j e he hv => by
    rcases hcut.edge_mem_at_loop hap (by omega) he (a := stepLast hN)
      (by rw [hv, stepSucc_stepLast hN]) with h | h | ⟨i, -, -, ⟨h0, h⟩ | ⟨h0, h⟩⟩
    · exact Or.inl (by rw [h, stepSucc_stepLast hN])
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, Or.inl ⟨h0.symm, h⟩⟩)
    · exact Or.inr (Or.inr ⟨i, Or.inr ⟨h0.symm, h⟩⟩)
  refine ⟨?_, ?_⟩
  · have hne := hstr.chord_ne_zero c₁
    have hlist : [c₁, l, q, c₁'].Pairwise
        fun a b => turn (chord p a / chord p c₁) < turn (chord p b / chord p c₁) := by
      simp [chord, hc₁, hl, hq, hc₁', turn_div_self (by simpa [chord, hc₁] using hne)]
      (repeat' constructor) <;> linarith
    have hfst : ∀ e ∈ [c₁, l, q, c₁'], e.1.1 = φ (finProdFinEquiv (1, stepFirst hN)) := by
      simp [hc₁, hl, hq, hc₁']
    have hmem : ∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U φ v Finset.univ → e.1.1 = φ (finProdFinEquiv (1, stepFirst hN)) →
        e ∈ [c₁, l, q, c₁'] := fun e he hv => by
      rcases hcase 1 e he hv with h | h | ⟨i, ⟨-, h⟩ | ⟨hi, h⟩⟩
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hc₁']
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hc₁]
      · fin_cases i <;> simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hl, hq]
      · simp at hi
    have T : ∀ i (hi : i + 1 < [c₁, l, q, c₁'].length), IsTurn U.closure.toMap _
        [c₁, l, q, c₁'][i] [c₁, l, q, c₁'][i + 1] := fun i hi =>
      hstr.isTurn_of_sorted U.closure hP hne hlist hfst hmem hi
    exact ⟨T 0 (by simp), T 1 (by simp), T 2 (by simp),
      hstr.isTurn_last U.closure hP hne hlist hfst hmem (i := 3) rfl (by omega)⟩
  · have hne := hstr.chord_ne_zero c₀
    have hlist : [c₀, l', q', c₀'].Pairwise
        fun a b => turn (chord p a / chord p c₀) < turn (chord p b / chord p c₀) := by
      simp [chord, hc₀, hl', hq', hc₀', turn_div_self (by simpa [chord, hc₀] using hne)]
      (repeat' constructor) <;> linarith
    have hfst : ∀ e ∈ [c₀, l', q', c₀'], e.1.1 = φ (finProdFinEquiv (0, stepFirst hN)) := by
      simp [hc₀, hl', hq', hc₀']
    have hmem : ∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U φ v Finset.univ → e.1.1 = φ (finProdFinEquiv (0, stepFirst hN)) →
        e ∈ [c₀, l', q', c₀'] := fun e he hv => by
      rcases hcase 0 e he hv with h | h | ⟨i, ⟨hi, h⟩ | ⟨-, h⟩⟩
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hc₀]
      · simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hc₀']
      · simp at hi
      · fin_cases i <;> simp [Subtype.ext_iff, Prod.ext_iff, hv, h, hl', hq']
    have T : ∀ i (hi : i + 1 < [c₀, l', q', c₀'].length), IsTurn U.closure.toMap _
        [c₀, l', q', c₀'][i] [c₀, l', q', c₀'][i + 1] := fun i hi =>
      hstr.isTurn_of_sorted U.closure hP hne hlist hfst hmem hi
    exact ⟨T 0 (by simp), T 1 (by simp), T 2 (by simp),
      hstr.isTurn_last U.closure hP hne hlist hfst hmem (i := 3) rfl (by omega)⟩

end Twist

end ShortProofs.TuraevViroExtended
