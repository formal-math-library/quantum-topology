/-
The spine of all three arcs of the braiding.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidReduction
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PieceSpineMaps

/-!
# The union of the spines of the braiding

On a surface cut through the arcs of the braiding the circles and all three arcs are six paths,
each read from a marked point, and among their edges those at the marked points follow each other
in the orders of the arcs.

## Main results

* `TuraevViro.Surfaces.IsStraight.isNextIn_of_forall`,
  `TuraevViro.Surfaces.IsStraight.isNextIn_of_strictMono`: next spine darts from the angles.
* `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_braidTurns`: the six paths.
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces ShortProofs.TuraevViroExtended
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces.IsStraight

/-- The order of three angles read from another direction. -/
theorem turn_div_le_of_cyclic {r a b c : ℂ} (hr : r ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : turn (a / r) < turn (b / r) ∧ turn (b / r) ≤ turn (c / r) ∨
      turn (b / r) ≤ turn (c / r) ∧ turn (c / r) < turn (a / r) ∨
      turn (c / r) < turn (a / r) ∧ turn (a / r) < turn (b / r)) :
    turn (b / a) ≤ turn (c / a) := by
  rw [← div_div_div_cancel_right₀ hr b a, ← div_div_div_cancel_right₀ hr c a,
    turn_div (div_ne_zero hb hr) (div_ne_zero ha hr),
    turn_div (div_ne_zero hc hr) (div_ne_zero ha hr)]
  obtain ⟨hb0, hb1⟩ := turn_mem (b / r)
  obtain ⟨hc0, hc1⟩ := turn_mem (c / r)
  split_ifs <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {p : Fin T.numVertices → ℂ}
  {ι : Type} {P : Set (Fin 3 → Fin T.numVertices)} {m : ι → Fin T.numVertices}
  (h : IsStraight T p) (D : DiscClosure T.complex.toPreAbstractSimplicialComplex P m)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T.faces →
    (![a, b, c] ∈ P ↔ 0 < area p a b c))
include h hP

/-- **The next spine dart from the angles.** -/
theorem isNextIn_of_forall {Γ : Set T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {d d' : T.complex.toPreAbstractSimplicialComplex.Dart} (hw : d'.1.1 = d.1.1) (hne : d' ≠ d)
    (hle : ∀ e : T.complex.toPreAbstractSimplicialComplex.Dart, e.edge ∈ Γ → e.1.1 = d.1.1 →
      e ≠ d → turn (chord p d' / chord p d) ≤ turn (chord p e / chord p d)) :
    IsNextIn D.toMap Γ d d' :=
  h.exists_next_of_turn_le D hP hw hne (Z := {e | e.edge ∈ Γ}) hle

/-- At a vertex with two spine darts each is next to the other. -/
theorem isNextIn_of_two {Γ : Set T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {d d' : T.complex.toPreAbstractSimplicialComplex.Dart} (hw : d'.1.1 = d.1.1) (hne : d' ≠ d)
    (htwo : ∀ e : T.complex.toPreAbstractSimplicialComplex.Dart, e.edge ∈ Γ → e.1.1 = d.1.1 →
      e = d ∨ e = d') :
    IsNextIn D.toMap Γ d d' ∧ IsNextIn D.toMap Γ d' d :=
  ⟨h.isNextIn_of_forall D hP hw hne fun e he hv hn => by rw [(htwo e he hv).resolve_left hn],
    h.isNextIn_of_forall D hP hw.symm hne.symm fun e he hv hn => by
      rw [(htwo e he (hv.trans hw)).resolve_right hn]⟩

/-- **Spine darts in the order of their angles.**  When all spine darts at a vertex are listed by
increasing angle, each is followed by the next of the list, round about. -/
theorem isNextIn_of_strictMono {Γ : Set T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    {k : ℕ} {r : ℂ} (hr : r ≠ 0) {w : Fin T.numVertices}
    (c : Fin (k + 2) → T.complex.toPreAbstractSimplicialComplex.Dart)
    (hw : ∀ i, (c i).1.1 = w) (hmono : StrictMono fun i => turn (chord p (c i) / r))
    (hall : ∀ e : T.complex.toPreAbstractSimplicialComplex.Dart, e.edge ∈ Γ → e.1.1 = w →
      ∃ i, e = c i) (i : Fin (k + 2)) : IsNextIn D.toMap Γ (c i) (c (i + 1)) := by
  have hinj : Injective c :=
      fun a b e => hmono.injective (congrArg (fun d => turn (chord p d / r)) e)
  refine h.isNextIn_of_forall D hP ((hw _).trans (hw _).symm)
    (fun e => ?_) fun e he hv hne => ?_
  · exact one_ne_zero (add_eq_left.1 (hinj e))
  obtain ⟨j, rfl⟩ := hall e he (hv.trans (hw i))
  have hji : j ≠ i := fun e => hne (e ▸ rfl)
  refine turn_div_le_of_cyclic hr (h.chord_ne_zero _) (h.chord_ne_zero _) (h.chord_ne_zero _) ?_
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
  · rw [Fin.coeSucc_eq_succ]
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact Or.inr (Or.inr ⟨hmono hlt, hmono Fin.castSucc_lt_succ⟩)
    · exact Or.inl ⟨hmono Fin.castSucc_lt_succ, hmono.monotone (Fin.castSucc_lt_iff_succ_le.1 hgt)⟩
  · rw [Fin.last_add_one]
    exact Or.inr (Or.inl ⟨hmono.monotone (Fin.zero_le _),
      hmono (lt_of_le_of_ne (Fin.le_last j) hji)⟩)

end TuraevViro.Surfaces.IsStraight

namespace ShortProofs.TuraevViroExtended

/-- Two steps do not lead back. -/
theorem stepSucc_stepSucc_ne {N : ℕ} (hN : 2 < N) {a b : Fin N} (h : stepSucc a = b) :
    stepSucc b ≠ a := by
  subst h
  intro e
  have e' : (((a : ℕ) + 1) % N + 1) % N = a := congrArg Fin.val e
  rw [Nat.mod_add_mod] at e'
  rcases lt_or_ge ((a : ℕ) + 1 + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h] at e'
    omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at e'
    omega

variable {W : BordismB (circle.sum circle) circle} {κ : Type}
  {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {n : ℕ} (hN : 2 < n + 1)
  {U : SurfaceTriangulation false W.bendIn q}
  {φ : Fin (3 * (n + 1)) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices}
  (hcut : IsCutThrough U pantsLoops γ (n + 1) φ v) (hap : IsApart φ v (fun _ => 0) ![2, 1, 2])
  {z : Fin U.triangulation.numVertices → ℂ} (hstr : IsStraight U.triangulation z)
  (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
    (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔ 0 < area z a b c))
  (hord : IsBraidOrdered z hN φ v)
variable {P : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
  (hP₀ : ∀ a, (P 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))))
  (hP₁ : ∀ a, (P 1 a).1 =
    (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))))
  (hP₂ : ∀ a, (P 2 a).1 =
    (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))))
  (hP₃ : ∀ a, (P 3 a).1 = (v 0 a, v 0 (a + 1))) (hP₄ : ∀ a, (P 4 a).1 = (v 1 a, v 1 (a + 1)))
  (hP₅ : ∀ a, (P 5 a).1 = (v 2 a, v 2 (a + 1)))

include hcut hap hstr hP

include hN hP₀ hP₁ hP₂ hP₃ hP₄ hP₅ in
/-- At a point inside a path only its two darts are on the spine. -/
theorem isNextIn_inner (i : Fin 6) (a : Fin n) :
    IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (U.closure.toMap.flip (P i a.castSucc)) (P i a.succ) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ) (P i a.succ)
        (U.closure.toMap.flip (P i a.castSucc)) := by
  set Γ := spineEdges U φ v Finset.univ
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  have hloop : ∀ {j j' : Fin 3} {a a' : Fin (n + 1)},
      φ (finProdFinEquiv (j, a)) = φ (finProdFinEquiv (j', a')) → j = j' ∧ a = a' :=
    fun e => Prod.ext_iff.1 (finProdFinEquiv.injective (hcut.strictMono.injective e))
  have hsucc : ∀ {a b : Fin (n + 1)}, stepSucc a = b → stepSucc b ≠ a :=
    fun {a b} => stepSucc_stepSucc_ne hN
  have hs : ∀ b : Fin n, stepSucc b.castSucc = b.succ := fun b =>
    Fin.ext (Nat.mod_eq_of_lt (show (b : ℕ) + 1 < n + 1 by omega))
  have hrev : a.castSucc.rev = a.rev.succ ∧ a.succ.rev = a.rev.castSucc :=
    ⟨Fin.rev_castSucc a, Fin.rev_succ a⟩
  have htwo : ∀ {d d' : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart},
      d'.1.1 = d.1.1 → d.1.2 ≠ d'.1.2 →
      (∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart, e.edge ∈ Γ →
          e.1.1 = d.1.1 → e.1.2 = d.1.2 ∨ e.1.2 = d'.1.2) →
      IsNextIn U.closure.toMap Γ d d' ∧ IsNextIn U.closure.toMap Γ d' d :=
    fun {d d'} hw hne hall => hstr.isNextIn_of_two U.closure hP hw
      (fun h => hne (congrArg (fun x => x.1.2) h.symm))
      fun e he hv => (hall e he hv).imp
        (fun h => Subtype.ext (Prod.ext hv h)) fun h => Subtype.ext (Prod.ext (hv.trans hw.symm) h)
  have hN1 : 1 < n + 1 := by omega
  have hloop' : ∀ (j : Fin 3) (b : Fin n)
      (e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart), e.edge ∈ Γ →
      e.1.1 = φ (finProdFinEquiv (j, b.succ)) →
      e.1.2 = φ (finProdFinEquiv (j, stepSucc b.succ)) ∨
        e.1.2 = φ (finProdFinEquiv (j, b.castSucc)) := fun j b e he hv => by
    rw [← hs] at hv ⊢
    rcases hcut.edge_mem_at_loop hap hN1 he hv with h | h | ⟨_, -, h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ((hs b).symm.trans h) (Fin.succ_ne_zero b)
  have hnb : ∀ (j : Fin 3) (b : Fin n),
      φ (finProdFinEquiv (j, b.castSucc)) ≠ φ (finProdFinEquiv (j, stepSucc b.succ)) :=
    fun j b h => hsucc (hs b) (hloop h).2.symm
  have hinner : ∀ (i : Fin 3) (a : Fin n)
      (d d' : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart),
      d.1 = (v i (a + 1), v i a) →
      d'.1 = (v i (a + 1), v i (a + 1 + 1)) →
      IsNextIn U.closure.toMap Γ d d' ∧ IsNextIn U.closure.toMap Γ d' d := by
    intro i a d d' hd hd'
    refine htwo (by rw [hd, hd']) (fun h => ?_) fun e he hv => ?_
    · simp only [hd, hd'] at h
      rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
      · rcases lt_or_ge ((a : ℕ) + 1 + 1) (n + 1) with h1 | h1
        · have := (hap.eq_of_eq i i (a + 1 + 1) a (Nat.succ_pos _) h1 (by omega) h.symm).2
          omega
        · omega
      · have := (hap.eq_of_eq i i a (a + 1 + 1) h0 (by omega) (by omega) h).2
        omega
    · simp only [hd, hd'] at hv ⊢
      exact ((IsCutThrough.edge_mem_at_inner hap he (Nat.succ_pos _) (by omega) hv).imp id
        (fun h => h.trans (by simp))).symm
  fin_cases i
  · show IsNextIn _ _ (U.closure.toMap.flip (P 0 a.castSucc)) (P 0 a.succ) ∧
      IsNextIn _ _ (P 0 a.succ) (U.closure.toMap.flip (P 0 a.castSucc))
    refine htwo ?_ ?_ fun e he hv => ?_ <;>
      simp only [hswap, hP₀, Prod.swap_prod_mk, hs] at *
    · exact hnb 0 a
    · exact (hloop' 0 a e he hv).symm
  · show IsNextIn _ _ (U.closure.toMap.flip (P 1 a.castSucc)) (P 1 a.succ) ∧
      IsNextIn _ _ (P 1 a.succ) (U.closure.toMap.flip (P 1 a.castSucc))
    refine htwo ?_ ?_ fun e he hv => ?_ <;>
      simp only [hswap, hP₁, Prod.swap_prod_mk, hrev, hs] at *
    · exact (hnb 1 a.rev).symm
    · exact hloop' 1 a.rev e he hv
  · show IsNextIn _ _ (U.closure.toMap.flip (P 2 a.castSucc)) (P 2 a.succ) ∧
      IsNextIn _ _ (P 2 a.succ) (U.closure.toMap.flip (P 2 a.castSucc))
    refine htwo ?_ ?_ fun e he hv => ?_ <;>
      simp only [hswap, hP₂, Prod.swap_prod_mk, hrev, hs] at *
    · exact (hnb 2 a.rev).symm
    · exact hloop' 2 a.rev e he hv
  · exact hinner 0 a (U.closure.toMap.flip (P 3 a.castSucc)) (P 3 a.succ)
      ((hswap _).trans (by rw [hP₃, Fin.val_castSucc, Prod.swap_prod_mk])) (by
      show (P 3 a.succ).1 = _
      rw [hP₃, Fin.val_succ])
  · exact hinner 1 a (U.closure.toMap.flip (P 4 a.castSucc)) (P 4 a.succ)
      ((hswap _).trans (by rw [hP₄, Fin.val_castSucc, Prod.swap_prod_mk])) (by
      show (P 4 a.succ).1 = _
      rw [hP₄, Fin.val_succ])
  · exact hinner 2 a (U.closure.toMap.flip (P 5 a.castSucc)) (P 5 a.succ)
      ((hswap _).trans (by rw [hP₅, Fin.val_castSucc, Prod.swap_prod_mk])) (by
      show (P 5 a.succ).1 = _
      rw [hP₅, Fin.val_succ])

omit hstr hP in
/-- The spine darts at a marked point. -/
theorem eq_of_edge_mem_mark (hN : 2 < n + 1) (j : Fin 3)
    {e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (he : e.edge ∈ spineEdges U φ v Finset.univ)
    (hv : e.1.1 = φ (finProdFinEquiv (j, (0 : Fin (n + 1))))) :
    e.1.2 = φ (finProdFinEquiv (j, stepSucc 0)) ∨
      e.1.2 = φ (finProdFinEquiv (j, Fin.last n)) ∨
      ∃ i, j = 0 ∧ e.1.2 = v i 1 ∨ ![2, 1, 2] i = j ∧ e.1.2 = v i n := by
  have hsl : stepSucc (Fin.last n) = (0 : Fin (n + 1)) := Fin.ext (Nat.mod_self _)
  rw [← hsl] at hv ⊢
  rcases hcut.edge_mem_at_loop hap (by omega) he hv with
    h | h | ⟨i, -, -, ⟨hj, h⟩ | ⟨hj, h⟩⟩
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨i, Or.inl ⟨hj.symm, h⟩⟩),
    Or.inr (Or.inr ⟨i, Or.inr ⟨hj, by rwa [Nat.add_sub_cancel] at h⟩⟩)]

include hN hord hP₀ hP₃ hP₄ hP₅ in
/-- The orders at the outer marked point. -/
theorem isNextIn_outer :
    IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (P 0 0) (P 3 0) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (P 3 0) (P 4 0) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (P 4 0) (P 5 0) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (P 5 0) (U.closure.toMap.flip (P 0 (Fin.last n))) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (U.closure.toMap.flip (P 0 (Fin.last n))) (P 0 0) := by
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  have hsl : stepSucc (Fin.last n) = (0 : Fin (n + 1)) := Fin.ext (Nat.mod_self _)
  have hlast : stepLast hN = Fin.last n := Fin.ext (Nat.add_sub_cancel n 1)
  have hstart : ∀ i, v i 0 = φ (finProdFinEquiv (0, (0 : Fin (n + 1)))) := fun i =>
    hap.start i n.succ_pos
  obtain ⟨⟨a0, a1, a2, a3⟩, -⟩ := hord
  simp only [turnFrom, hlast, show stepFirst hN = (0 : Fin (n + 1)) from rfl] at a0 a1 a2 a3
  set w := φ (finProdFinEquiv ((0 : Fin 3), (0 : Fin (n + 1)))) with hw
  have e0 : (P 0 0).1 = (w, φ (finProdFinEquiv (0, stepSucc 0))) := by
    rw [hP₀]
  have e1 : (P 3 0).1 = (w, v 0 1) := by
    rw [hP₃, Fin.val_zero, hstart]
  have e2 : (P 4 0).1 = (w, v 1 1) := by
    rw [hP₄, Fin.val_zero, hstart]
  have e3 : (P 5 0).1 = (w, v 2 1) := by
    rw [hP₅, Fin.val_zero, hstart]
  have e4 : (U.closure.toMap.flip (P 0 (Fin.last n))).1 =
      (w, φ (finProdFinEquiv (0, Fin.last n))) := by
    rw [hswap, hP₀, Prod.swap_prod_mk, hsl]
  have hr : chord z (P 0 0) ≠ 0 := hstr.chord_ne_zero _
  have hchord : ∀ {d x}, d.1 = (w, x) → chord z d = z x - z w := fun {d x} hd => by
    rw [chord, hd]
  have t0 := turn_div_self hr
  simp only [← hchord e0, ← hchord e1, ← hchord e2, ← hchord e3, ← hchord e4] at a0 a1 a2 a3
  have key := hstr.isNextIn_of_strictMono U.closure hP (Γ := spineEdges U φ v Finset.univ) hr
    ![P 0 0, P 3 0, P 4 0, P 5 0, U.closure.toMap.flip (P 0 (Fin.last n))]
    (w := w) (fun i => by fin_cases i <;> simp [e0, e1, e2, e3, e4])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [t0] <;> linarith)
    fun e he hv => by
      have key : ∀ {d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {x},
          d.1 = (w, x) → e.1.2 = x → e = d := fun hd hx =>
        Subtype.ext ((Prod.ext hv hx).trans hd.symm)
      rcases eq_of_edge_mem_mark hcut hap hN 0 he hv with h | h | ⟨i, ⟨hj, h⟩ | ⟨hj, h⟩⟩
      · exact ⟨0, key e0 h⟩
      · exact ⟨4, key e4 h⟩
      · fin_cases i
        exacts [⟨1, key e1 h⟩, ⟨2, key e2 h⟩, ⟨3, key e3 h⟩]
      · fin_cases i <;> exact absurd hj (by decide)
  exact ⟨key 0, key 1, key 2, key 3, key 4⟩

include hN hord hP₁ hP₄ in
/-- The orders at the left marked point. -/
theorem isNextIn_left :
    IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (P 1 0) (U.closure.toMap.flip (P 4 (Fin.last n))) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (U.closure.toMap.flip (P 4 (Fin.last n))) (U.closure.toMap.flip (P 1 (Fin.last n))) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (U.closure.toMap.flip (P 1 (Fin.last n))) (P 1 0) := by
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  have hsl : stepSucc (Fin.last n) = (0 : Fin (n + 1)) := Fin.ext (Nat.mod_self _)
  have hlast : stepLast hN = Fin.last n := Fin.ext (Nat.add_sub_cancel n 1)
  have hfin : ∀ i, v i (n + 1) = φ (finProdFinEquiv (![2, 1, 2] i, (0 : Fin (n + 1)))) :=
    fun i => hap.finish i n.succ_pos
  obtain ⟨-, ⟨b0, b1⟩, -⟩ := hord
  simp only [turnFrom, hlast, show stepFirst hN = (0 : Fin (n + 1)) from rfl,
    Nat.add_sub_cancel] at b0 b1
  set w := φ (finProdFinEquiv ((1 : Fin 3), (0 : Fin (n + 1)))) with hw
  have e0 : (P 1 0).1 = (w, φ (finProdFinEquiv (1, Fin.last n))) := by
    rw [hP₁, Fin.rev_zero, hsl]
  have e1 : (U.closure.toMap.flip (P 4 (Fin.last n))).1 = (w, v 1 n) := by
    rw [hswap, hP₄, Fin.val_last, Prod.swap_prod_mk, hfin]
    rfl
  have e2 : (U.closure.toMap.flip (P 1 (Fin.last n))).1 =
      (w, φ (finProdFinEquiv (1, stepSucc 0))) := by
    rw [hswap, hP₁, Fin.rev_last, Prod.swap_prod_mk]
  have hr : chord z (P 1 0) ≠ 0 := hstr.chord_ne_zero _
  have hchord : ∀ {d x}, d.1 = (w, x) → chord z d = z x - z w := fun {d x} hd => by
    rw [chord, hd]
  have t0 := turn_div_self hr
  simp only [← hchord e0, ← hchord e1, ← hchord e2] at b0 b1
  have key := hstr.isNextIn_of_strictMono U.closure hP (Γ := spineEdges U φ v Finset.univ) hr
    ![P 1 0, U.closure.toMap.flip (P 4 (Fin.last n)), U.closure.toMap.flip (P 1 (Fin.last n))]
    (w := w) (fun i => by fin_cases i <;> simp [e0, e1, e2])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [t0] <;> linarith)
    fun e he hv => by
      have key : ∀ {d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {x},
          d.1 = (w, x) → e.1.2 = x → e = d := fun hd hx =>
        Subtype.ext ((Prod.ext hv hx).trans hd.symm)
      rcases eq_of_edge_mem_mark hcut hap hN 1 he hv with h | h | ⟨i, ⟨hj, h⟩ | ⟨hj, h⟩⟩
      · exact ⟨2, key e2 h⟩
      · exact ⟨0, key e0 h⟩
      · exact absurd hj (by decide)
      · fin_cases i
        exacts [absurd hj (by decide), ⟨1, key e1 h⟩, absurd hj (by decide)]
  exact ⟨key 0, key 1, key 2⟩

include hN hord hP₂ hP₃ hP₅ in
/-- The orders at the right marked point. -/
theorem isNextIn_right :
    IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (P 2 0) (U.closure.toMap.flip (P 5 (Fin.last n))) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (U.closure.toMap.flip (P 5 (Fin.last n))) (U.closure.toMap.flip (P 3 (Fin.last n))) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (U.closure.toMap.flip (P 3 (Fin.last n))) (U.closure.toMap.flip (P 2 (Fin.last n))) ∧
      IsNextIn U.closure.toMap (spineEdges U φ v Finset.univ)
        (U.closure.toMap.flip (P 2 (Fin.last n))) (P 2 0) := by
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  have hsl : stepSucc (Fin.last n) = (0 : Fin (n + 1)) := Fin.ext (Nat.mod_self _)
  have hlast : stepLast hN = Fin.last n := Fin.ext (Nat.add_sub_cancel n 1)
  have hfin : ∀ i, v i (n + 1) = φ (finProdFinEquiv (![2, 1, 2] i, (0 : Fin (n + 1)))) :=
    fun i => hap.finish i n.succ_pos
  obtain ⟨-, -, c0, c1, c2⟩ := hord
  simp only [turnFrom, hlast, show stepFirst hN = (0 : Fin (n + 1)) from rfl,
    Nat.add_sub_cancel] at c0 c1 c2
  set w := φ (finProdFinEquiv ((2 : Fin 3), (0 : Fin (n + 1)))) with hw
  have e0 : (P 2 0).1 = (w, φ (finProdFinEquiv (2, Fin.last n))) := by
    rw [hP₂, Fin.rev_zero, hsl]
  have e1 : (U.closure.toMap.flip (P 5 (Fin.last n))).1 = (w, v 2 n) := by
    rw [hswap, hP₅, Fin.val_last, Prod.swap_prod_mk, hfin]
    rfl
  have e2 : (U.closure.toMap.flip (P 3 (Fin.last n))).1 = (w, v 0 n) := by
    rw [hswap, hP₃, Fin.val_last, Prod.swap_prod_mk, hfin]
    rfl
  have e3 : (U.closure.toMap.flip (P 2 (Fin.last n))).1 =
      (w, φ (finProdFinEquiv (2, stepSucc 0))) := by
    rw [hswap, hP₂, Fin.rev_last, Prod.swap_prod_mk]
  have hr : chord z (P 2 0) ≠ 0 := hstr.chord_ne_zero _
  have hchord : ∀ {d x}, d.1 = (w, x) → chord z d = z x - z w := fun {d x} hd => by
    rw [chord, hd]
  have t0 := turn_div_self hr
  simp only [← hchord e0, ← hchord e1, ← hchord e2, ← hchord e3] at c0 c1 c2
  have key := hstr.isNextIn_of_strictMono U.closure hP (Γ := spineEdges U φ v Finset.univ) hr
    ![P 2 0, U.closure.toMap.flip (P 5 (Fin.last n)), U.closure.toMap.flip (P 3 (Fin.last n)),
      U.closure.toMap.flip (P 2 (Fin.last n))]
    (w := w) (fun i => by fin_cases i <;> simp [e0, e1, e2, e3])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [t0] <;> linarith)
    fun e he hv => by
      have key : ∀ {d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {x},
          d.1 = (w, x) → e.1.2 = x → e = d := fun hd hx =>
        Subtype.ext ((Prod.ext hv hx).trans hd.symm)
      rcases eq_of_edge_mem_mark hcut hap hN 2 he hv with h | h | ⟨i, ⟨hj, h⟩ | ⟨hj, h⟩⟩
      · exact ⟨3, key e3 h⟩
      · exact ⟨0, key e0 h⟩
      · exact absurd hj (by decide)
      · fin_cases i
        exacts [⟨2, key e2 h⟩, absurd hj (by decide), ⟨1, key e1 h⟩]
  exact ⟨key 0, key 1, key 2, key 3⟩

include hord

/-- **The six paths of the spine of all three arcs.**  The outer circle is read forwards, the
inner circles backwards and the arcs from the outer marked point. -/
theorem IsBraidOrdered.exists_braidTurns :
    ∃ P : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (∀ a, (P 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
        (P 1 a).1 = (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
        (P 2 a).1 = (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
        (P 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (P 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
        (P 5 a).1 = (v 2 a, v 2 (a + 1))) ∧
      IsBraidTurns U.closure.toMap (spineEdges U φ v Finset.univ) P := by
  set Γ := spineEdges U φ v Finset.univ
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  choose cd hcd using hcut.exists_circle_dart
  have had := fun (i : Fin 3) (a : Fin (n + 1)) => hcut.exists_arc_dart i a.2
  choose ad had using had
  let P : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart :=
    ![fun a => cd 0 a, fun a => (cd 1 a.rev).swap, fun a => (cd 2 a.rev).swap, ad 0, ad 1, ad 2]
  have hP₀ : ∀ a, (P 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) :=
    fun a => hcd 0 a
  have hP₁ : ∀ a, (P 1 a).1 =
      (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) :=
    fun a => congrArg Prod.swap (hcd 1 a.rev)
  have hP₂ : ∀ a, (P 2 a).1 =
      (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) :=
    fun a => congrArg Prod.swap (hcd 2 a.rev)
  have hP₃ : ∀ a, (P 3 a).1 = (v 0 a, v 0 (a + 1)) := fun a => had 0 a
  have hP₄ : ∀ a, (P 4 a).1 = (v 1 a, v 1 (a + 1)) := fun a => had 1 a
  have hP₅ : ∀ a, (P 5 a).1 = (v 2 a, v 2 (a + 1)) := fun a => had 2 a
  refine ⟨P, fun a => ⟨hP₀ a, hP₁ a, hP₂ a, hP₃ a, hP₄ a, hP₅ a⟩, ?_⟩
  -- the spine consists of these darts
  have hloop : ∀ {j j' : Fin 3} {a a' : Fin (n + 1)},
      φ (finProdFinEquiv (j, a)) = φ (finProdFinEquiv (j', a')) → j = j' ∧ a = a' :=
    fun e => Prod.ext_iff.1 (finProdFinEquiv.injective (hcut.strictMono.injective e))
  have hsucc : ∀ {a b : Fin (n + 1)}, stepSucc a = b → stepSucc b ≠ a :=
    fun {a b} => stepSucc_stepSucc_ne hN
  have hcirc : ∀ {j j' : Fin 3} {a a' : Fin (n + 1)}, (cd j a).edge = (cd j' a').edge →
      j = j' ∧ a = a' := fun {j j' a a'} e => by
    rcases (PreAbstractSimplicialComplex.Dart.edge_eq_iff _ _).1 e with e | e
    · have e' :=
        congrArg (fun d => d.1.1) e
      simp only [hcd] at e'
      exact (hloop e'.symm).imp id id
    · have e₁ :=
        congrArg (fun d => d.1.1) e
      have e₂ :=
          congrArg (fun d => d.1.2) e
      rw [show ((cd j a).swap).1 = (cd j a).1.swap from rfl] at e₁ e₂
      simp only [hcd, Prod.swap_prod_mk] at e₁ e₂
      exact absurd (hloop e₂).2 (hsucc ((hloop e₁).2.symm))
  have harc : ∀ {i i' : Fin 3} {a a' : Fin (n + 1)}, (ad i a).edge = (ad i' a').edge →
      i = i' ∧ a = a' := fun {i i' a a'} e => by
    have hin : 0 < (a : ℕ) ∨ (a : ℕ) + 1 < n + 1 := by omega
    rcases (PreAbstractSimplicialComplex.Dart.edge_eq_iff _ _).1 e with e | e <;>
      have e₁ :=
          congrArg (fun d => d.1.1) e <;>
      have e₂ :=
          congrArg (fun d => d.1.2) e
    · simp only [had] at e₁ e₂
      rcases hin with h | h
      · exact (hap.eq_of_eq i i' a a' h a.2 a'.2.le e₁.symm).imp id Fin.ext
      · exact (hap.eq_of_eq i i' (a + 1) (a' + 1) (by omega) h a'.2 e₂.symm).imp id
          fun h' => Fin.ext (by omega)
    · rw [show ((ad i a).swap).1 = (ad i a).1.swap from rfl] at e₁ e₂
      simp only [had, Prod.swap_prod_mk] at e₁ e₂
      exfalso
      rcases hin with h | h
      · have k₁ := (hap.eq_of_eq i i' a (a' + 1) h a.2 a'.2 e₂.symm).2
        rcases lt_or_ge ((a : ℕ) + 1) (n + 1) with h' | h'
        · have := (hap.eq_of_eq i i' (a + 1) a' (by omega) h' a'.2.le e₁.symm).2
          omega
        · have := (hap.eq_of_eq i' i a' (a + 1) (by omega) a'.2 a.2 e₁).2
          omega
      · have k₁ := (hap.eq_of_eq i i' (a + 1) a' (by omega) h a'.2.le e₁.symm).2
        rcases lt_or_ge ((a' : ℕ) + 1) (n + 1) with h' | h'
        · have := (hap.eq_of_eq i' i (a' + 1) a (Nat.succ_pos _) h' a.2.le e₂).2
          omega
        · have := (hap.eq_of_eq i i' a (a' + 1) (by omega) a.2 a'.2 e₂.symm).2
          omega
  have hmix : ∀ {j i : Fin 3} {a a' : Fin (n + 1)}, (cd j a).edge ≠ (ad i a').edge :=
    fun {j i a a'} e => by
      have hmem : v i a' ∈ range φ ∧ v i (a' + 1) ∈ range φ := by
        rcases (PreAbstractSimplicialComplex.Dart.edge_eq_iff _ _).1 e with e | e <;>
          have e₁ :=
              congrArg (fun d => d.1.1) e <;>
          have e₂ :=
              congrArg (fun d => d.1.2) e
        · simp only [had, hcd] at e₁ e₂
          exact ⟨⟨_, e₁.symm⟩, ⟨_, e₂.symm⟩⟩
        · rw [show ((cd j a).swap).1 = (cd j a).1.swap from rfl] at e₁ e₂
          simp only [had, hcd, Prod.swap_prod_mk] at e₁ e₂
          exact ⟨⟨_, e₁.symm⟩, ⟨_, e₂.symm⟩⟩
      rcases Nat.eq_zero_or_pos (a' : ℕ) with h | h
      · exact hap.notMem_range i _ (Nat.succ_pos _) (by omega) hmem.2
      · exact hap.notMem_range i _ h a'.2 hmem.1
  have hedge : ∀ i a, (P i a).edge =
      ![(cd 0 a).edge, (cd 1 a.rev).edge, (cd 2 a.rev).edge, (ad 0 a).edge, (ad 1 a).edge,
        (ad 2 a).edge] i := fun i a => by
    fin_cases i <;> first | rfl | exact U.closure.toMap.edge_flip_eq _
  have hPinj : ∀ {i j : Fin 6} {a b : Fin (n + 1)}, (P i a).edge = (P j b).edge →
      i = j ∧ a = b := fun {i j a b} e => by
    rw [hedge, hedge] at e
    fin_cases i <;> fin_cases j <;> simp at e ⊢ <;>
      first
        | exact absurd e hmix
        | exact absurd e.symm hmix
        | simpa using harc e
        | simpa using hcirc e
  refine
    { injective := fun ⟨i, a, s⟩ ⟨j, b, s'⟩ e => ?_
      edge_mem := fun d => ⟨fun hd => ?_, fun ⟨i, a, hd⟩ => ?_⟩
      inner := isNextIn_inner hN hcut hap hstr hP hP₀ hP₁ hP₂ hP₃ hP₄ hP₅
      next_outer := isNextIn_outer hN hcut hap hstr hP hord hP₀ hP₃ hP₄ hP₅
      next_left := isNextIn_left hN hcut hap hstr hP hord hP₁ hP₄
      next_right := isNextIn_right hN hcut hap hstr hP hord hP₂ hP₃ hP₅ }
  · have e' := congrArg U.closure.toMap.edge e
    obtain ⟨rfl, rfl⟩ := hPinj (i := i) (j := j) (a := a) (b := b) (by
      show U.closure.toMap.edge (P i a) = U.closure.toMap.edge (P j b)
      cases s <;> cases s' <;>
        simpa only [cond_true, cond_false, U.closure.toMap.edge_flip_eq] using e')
    have hne : ∀ i a, U.closure.toMap.flip (P i a) ≠ P i a := fun i a e =>
      (P i a).2.1 (congrArg Prod.snd (show (P i a).1.swap = (P i a).1 from congrArg Subtype.val e))
    cases s <;> cases s' <;> simp only [cond_true, cond_false] at e
    exacts [rfl, absurd e (hne i a), absurd e.symm (hne i a), rfl]
  · have hor : ∀ i a, d.1 = (P i a).1 ∨ d.1 = (P i a).1.swap →
        ∃ i a, d = P i a ∨ d = U.closure.toMap.flip (P i a) := fun i a e =>
      ⟨i, a, e.imp (fun e => Subtype.ext e) fun e => Subtype.ext e⟩
    rcases edge_mem_spineEdges.1 hd with ⟨j, a, e⟩ | ⟨i, -, a, ha, e⟩
    · fin_cases j
      · exact hor 0 a (by rw [hP₀, Prod.swap_prod_mk]; exact e)
      · exact hor 1 a.rev (by rw [hP₁, Fin.rev_rev, Prod.swap_prod_mk]; exact e.symm)
      · exact hor 2 a.rev (by rw [hP₂, Fin.rev_rev, Prod.swap_prod_mk]; exact e.symm)
    · fin_cases i
      · exact hor 3 ⟨a, ha⟩ (by rw [hP₃, Prod.swap_prod_mk]; exact e)
      · exact hor 4 ⟨a, ha⟩ (by rw [hP₄, Prod.swap_prod_mk]; exact e)
      · exact hor 5 ⟨a, ha⟩ (by rw [hP₅, Prod.swap_prod_mk]; exact e)
  · have hd' : d.edge = (P i a).edge := by
      rcases hd with rfl | rfl
      exacts [rfl, U.closure.toMap.edge_flip_eq _]
    rw [show U.closure.toMap.edge d = d.edge from rfl, hd', hedge]
    fin_cases i
    all_goals first
      | exact edge_mem_spineEdges.2 (Or.inl ⟨_, _, Or.inl (hcd _ _)⟩)
      | exact edge_mem_spineEdges.2
          (Or.inr ⟨_, Finset.mem_univ _, _, Fin.is_lt _, Or.inl (had _ _)⟩)

end ShortProofs.TuraevViroExtended
