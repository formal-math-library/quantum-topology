import Canon.Topology.Knot.KhovanovRozansky.MOY
import Mathlib.Tactic.FinCases

noncomputable section

namespace MOYGraphSanity

open MvPolynomial

/-- The number of classes of a relation, counted through a function constant on the classes and a
choice of one member in each value. -/
theorem natCard_quot {α β : Type} (r : α → α → Prop) (f : α → β) (s : β → α)
    (hr : ∀ a b, r a b → f a = f b) (hs : ∀ b, f (s b) = b)
    (hrep : ∀ a, Quot.mk r a = Quot.mk r (s (f a))) : Nat.card (Quot r) = Nat.card β :=
  Nat.card_congr
    { toFun := Quot.lift f hr
      invFun := fun b => Quot.mk r (s b)
      left_inv := fun q => Quot.inductionOn q fun a => (hrep a).symm
      right_inv := hs }

/-- The theta graph for `sl₄`: two vertices and three edges labelled `1, 1, 2`, all running from
the vertex `0` to the vertex `1`. The rotation is `0 → 1 → 2` at the source and `0 → 2 → 1` at the
sink, so the graph lies in the plane with three faces and one component. -/
abbrev theta : MOYGraph 4 where
  V := Fin 2
  E := Fin 3
  O := Empty
  src _ := 0
  tgt _ := 1
  label := ![1, 1, 2]
  loopLabel := Empty.elim
  rot := ⟨fun d => cond d.2 (![(2, true), (0, true), (1, true)] d.1)
      (![(1, false), (2, false), (0, false)] d.1),
    fun d => cond d.2 (![(1, true), (2, true), (0, true)] d.1)
      (![(2, false), (0, false), (1, false)] d.1),
    by intro x; revert x; decide, by intro x; revert x; decide⟩
  label_mem := by decide
  loopLabel_mem o := o.elim
  trivalent := by decide
  flow := by decide
  rot_end := by decide
  rot_cycle := by decide
  planar := by
    rw [natCard_quot _ (fun a : Fin 3 × Bool => cond a.2 (a.1 + 1) a.1) (fun j => (j, false))
        (by rintro a b rfl; revert a; decide) (fun _ => rfl)
        (by
          rintro ⟨e, _ | _⟩
          · rfl
          · exact Quot.sound (by revert e; decide)),
      natCard_quot _ (fun _ : Fin 3 × Bool => ()) (fun _ => (0, false)) (fun _ _ _ => rfl)
        (fun _ => rfl)
        (by
          rintro ⟨e, b⟩
          fin_cases e <;> cases b
          · rfl
          · apply Quot.sound
            exact Or.inr rfl
          · symm
            apply Quot.sound
            exact Or.inl rfl
          · refine Eq.trans (b := Quot.mk _ (1, false)) ?_ ?_
            · apply Quot.sound
              exact Or.inr rfl
            · symm
              apply Quot.sound
              exact Or.inl rfl
          · refine Eq.trans (b := Quot.mk _ (1, false)) ?_ ?_
            · symm
              apply Quot.sound
              exact Or.inl rfl
            · symm
              apply Quot.sound
              exact Or.inl rfl
          · refine Eq.trans (b := Quot.mk _ (2, false)) ?_ ?_
            · apply Quot.sound
              exact Or.inr rfl
            · refine Eq.trans (b := Quot.mk _ (1, false)) ?_ ?_
              · symm
                apply Quot.sound
                exact Or.inl rfl
              · symm
                apply Quot.sound
                exact Or.inl rfl)]
    simp

/-- The three darts at the source of the theta graph, one on each edge. -/
def sourceDart (e : Fin 3) : theta.DartsAt (0 : Fin 2) := ⟨(e, false), rfl⟩

/-- One edge alone: the block-symmetric polynomials in one block of `m` variables are the symmetric
polynomials of Mathlib in `m` variables. -/
theorem rename_mem_blockSymmetric_iff (k : Type) [CommRing k] (m : ℕ)
    (p : MvPolynomial (Fin m) k) :
    rename (fun j : Fin m => (⟨(), j⟩ : Σ _ : Unit, Fin m)) p ∈
      blockSymmetric k (fun _ : Unit => m) ↔ p.IsSymmetric := by
  simp only [blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply]
  have hinj : Function.Injective
      (rename (R := k) (fun j : Fin m => (⟨(), j⟩ : Σ _ : Unit, Fin m))) :=
    rename_injective _ fun a b h => by simpa using h
  constructor
  · intro h σ
    apply hinj
    rw [← h fun _ => σ, rename_rename, rename_rename]
    rfl
  · intro h g
    rw [rename_rename]
    conv_rhs => rw [← h (g ())]
    rw [rename_rename]
    rfl

/-- The edge ring of an edge sits in the vertex ring: a symmetric polynomial in the variables of
one dart at `v` lies in `R_v`. -/
theorem rename_mem_vertexRing {n : ℕ} (Γ : MOYGraph n) (k : Type) [CommRing k] (v : Γ.V)
    (d : Γ.DartsAt v) (p : MvPolynomial (Fin (Γ.label d.1.1)) k) (hp : p.IsSymmetric) :
    rename (Sigma.mk d) p ∈ Γ.vertexRing k v := by
  simp only [MOYGraph.vertexRing, blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.id_apply]
  intro g
  rw [rename_rename]
  conv_rhs => rw [← hp (g d)]
  rw [rename_rename]
  rfl

/-- The variable of a thin edge at the source of the theta graph lies in the vertex ring: a
polynomial in one variable is symmetric. -/
theorem X_thin_mem_vertexRing :
    (X ⟨sourceDart 0, ⟨0, by decide⟩⟩ :
      MvPolynomial (Σ d : theta.DartsAt (0 : Fin 2), Fin (theta.label d.1.1)) ℚ) ∈
        theta.vertexRing ℚ (0 : Fin 2) := by
  have h := rename_mem_vertexRing theta ℚ (0 : Fin 2) (sourceDart 0) (X ⟨0, by decide⟩)
    (fun σ => by
      rw [rename_X]
      exact congrArg X (Subsingleton.elim (α := Fin 1) _ _))
  rwa [rename_X] at h

/-- No symmetry is asked between different edges: the difference of the variables of the two thin
edges lies in the vertex ring. -/
theorem X_sub_X_thin_mem_vertexRing :
    (X ⟨sourceDart 0, ⟨0, by decide⟩⟩ - X ⟨sourceDart 1, ⟨0, by decide⟩⟩ :
      MvPolynomial (Σ d : theta.DartsAt (0 : Fin 2), Fin (theta.label d.1.1)) ℚ) ∈
        theta.vertexRing ℚ (0 : Fin 2) := by
  refine sub_mem X_thin_mem_vertexRing ?_
  have h := rename_mem_vertexRing theta ℚ (0 : Fin 2) (sourceDart 1) (X ⟨0, by decide⟩)
    (fun σ => by
      rw [rename_X]
      exact congrArg X (Subsingleton.elim (α := Fin 1) _ _))
  rwa [rename_X] at h

/-- The sum and the product of all the variables of one edge are symmetric polynomials. -/
theorem isSymmetric_sum_prod_X (m : ℕ) :
    (∑ j : Fin m, (X j : MvPolynomial (Fin m) ℚ)).IsSymmetric ∧
      (∏ j : Fin m, (X j : MvPolynomial (Fin m) ℚ)).IsSymmetric :=
  ⟨fun σ => by
    simp only [map_sum, rename_X]
    exact Equiv.sum_comp σ fun j => (X j : MvPolynomial (Fin m) ℚ),
   fun σ => by
    simp only [map_prod, rename_X]
    exact Equiv.prod_comp σ fun j => (X j : MvPolynomial (Fin m) ℚ)⟩

/-- The two variables of the wide edge enter the vertex ring through their sum and their
product, the elementary symmetric polynomials. -/
theorem wide_sum_prod_mem_vertexRing :
    (∑ j, X ⟨sourceDart 2, j⟩ :
      MvPolynomial (Σ d : theta.DartsAt (0 : Fin 2), Fin (theta.label d.1.1)) ℚ) ∈
        theta.vertexRing ℚ (0 : Fin 2) ∧
    (∏ j, X ⟨sourceDart 2, j⟩ :
      MvPolynomial (Σ d : theta.DartsAt (0 : Fin 2), Fin (theta.label d.1.1)) ℚ) ∈
        theta.vertexRing ℚ (0 : Fin 2) := by
  have h1 := rename_mem_vertexRing theta ℚ (0 : Fin 2) (sourceDart 2) _
    (isSymmetric_sum_prod_X _).1
  have h2 := rename_mem_vertexRing theta ℚ (0 : Fin 2) (sourceDart 2) _
    (isSymmetric_sum_prod_X _).2
  simp only [map_sum, map_prod, rename_X] at h1 h2
  exact ⟨h1, h2⟩

/-- One variable of the wide edge alone does not lie in the vertex ring: exchanging the two
variables of that edge moves it. -/
theorem X_wide_notMem_vertexRing :
    (X ⟨sourceDart 2, ⟨0, by decide⟩⟩ :
      MvPolynomial (Σ d : theta.DartsAt (0 : Fin 2), Fin (theta.label d.1.1)) ℚ) ∉
        theta.vertexRing ℚ (0 : Fin 2) := by
  intro h
  simp only [MOYGraph.vertexRing, blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer,
    AlgHom.id_apply] at h
  have h' := h fun d => Equiv.swap ⟨0, (theta.label_mem d.1.1).1⟩
    ⟨theta.label d.1.1 - 1, Nat.sub_lt (theta.label_mem d.1.1).1 Nat.one_pos⟩
  rw [rename_X] at h'
  have h3 := eq_of_heq (Sigma.mk.inj_iff.1 (X_injective h')).2
  rw [Equiv.swap_apply_left] at h3
  have h4 := congrArg Fin.val h3
  revert h4
  decide

/-- The vertex ring is a proper subring of the polynomial ring: `S(e)` is not `ℚ[s(e)]`. -/
theorem exists_vertexRing_ne_top : ∃ (Γ : MOYGraph 4) (v : Γ.V), Γ.vertexRing ℚ v ≠ ⊤ :=
  ⟨theta, (0 : Fin 2), fun h => X_wide_notMem_vertexRing (h ▸ Algebra.mem_top)⟩

section Graphs

/-! ### MOY graphs and the darts at a vertex

Counting: three darts at each vertex, `3 |V| = 2 |E|`, an even number of vertices, labels among `1, …, n - 1` and nothing at all for `n = 1`. The closed theta graph
of the source (a wide edge from `t` to `u`, two thin edges back) for every `n ≥ 3`, with equal
totals in and out at each vertex and the directions of the darts at `t`; the source and the sink
of `theta`; a vertex for `sl₃` whose labels total `4`; a circle for `sl₂`. Three thin edges into
one vertex are excluded for `sl₄`. -/

/-- Every vertex of an MOY graph has exactly three darts. -/
theorem card_dartsAt {n : ℕ} (Γ : MOYGraph n) (v : Γ.V) : Fintype.card (Γ.DartsAt v) = 3 :=
  Γ.trivalent v

/-- The darts at a vertex `v` are the heads of the edges pointing into `v` and the tails of the
edges pointing away from `v`. -/
theorem dartsAt_iff {n : ℕ} (Γ : MOYGraph n) (v : Γ.V) (e : Γ.E) :
    ((∃ d : Γ.DartsAt v, d.1 = (e, true)) ↔ Γ.tgt e = v) ∧
      ((∃ d : Γ.DartsAt v, d.1 = (e, false)) ↔ Γ.src e = v) :=
  ⟨⟨fun ⟨d, hd⟩ => by simpa [MOYGraph.dartEnd, hd] using d.2, fun h => ⟨⟨(e, true), h⟩, rfl⟩⟩,
    ⟨fun ⟨d, hd⟩ => by simpa [MOYGraph.dartEnd, hd] using d.2, fun h => ⟨⟨(e, false), h⟩, rfl⟩⟩⟩

/-- Counting the ends of the edges: three at each vertex. -/
theorem three_mul_card {n : ℕ} (Γ : MOYGraph n) :
    3 * Fintype.card Γ.V = 2 * Fintype.card Γ.E := by
  have h1 : Fintype.card (Γ.E × Bool) = 2 * Fintype.card Γ.E := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  have h2 : Fintype.card (Γ.E × Bool) =
      ∑ x : Γ.V, Fintype.card {d : Γ.E × Bool // cond d.2 (Γ.tgt d.1) (Γ.src d.1) = x} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      (Equiv.sigmaFiberEquiv fun d : Γ.E × Bool => cond d.2 (Γ.tgt d.1) (Γ.src d.1)).symm
  rw [← h1, h2, Finset.sum_congr rfl fun v _ => Γ.trivalent v]
  simp [mul_comm]

/-- A MOY graph has an even number of vertices. -/
theorem even_card_vertices {n : ℕ} (Γ : MOYGraph n) : Even (Fintype.card Γ.V) := by
  have h1 := three_mul_card Γ
  rcases Nat.even_or_odd (Fintype.card Γ.V) with h3 | h3
  · exact h3
  · obtain ⟨k, hk⟩ := h3
    omega

/-- A graph of trivalent vertices alone, given by its edges with their labels and by the rotation
at the vertices subject to the conditions of the source, is a MOY graph without loops. -/
theorem exists_loopless {n : ℕ} (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (src tgt : E → V) (label : E → ℕ) (rot : Equiv.Perm (E × Bool))
    (h1 : ∀ e, 0 < label e ∧ label e < n)
    (h2 : ∀ v, Fintype.card {d : E × Bool // cond d.2 (tgt d.1) (src d.1) = v} = 3)
    (h3 : ∀ v, (n : ℤ) ∣ ∑ d : {d : E × Bool // cond d.2 (tgt d.1) (src d.1) = v},
      cond d.1.2 (label d.1.1 : ℤ) (-label d.1.1))
    (h4 : ∀ d, cond (rot d).2 (tgt (rot d).1) (src (rot d).1) = cond d.2 (tgt d.1) (src d.1))
    (h5 : ∀ d, rot d ≠ d ∧ rot (rot (rot d)) = d)
    (h6 : Fintype.card V + Nat.card (Quot fun a b : E × Bool => b = rot (a.1, !a.2)) =
      Fintype.card E + 2 * Nat.card (Quot fun a b : E × Bool => b = rot a ∨ b = (a.1, !a.2))) :
    ∃ Γ : MOYGraph n, IsEmpty Γ.O ∧ ∃ (f : Γ.V ≃ V) (g : Γ.E ≃ E), ∀ e,
      f (Γ.src e) = src (g e) ∧ f (Γ.tgt e) = tgt (g e) ∧ Γ.label e = label (g e) :=
  ⟨{ V := V, E := E, O := Empty, src := src, tgt := tgt, label := label, loopLabel := Empty.elim,
     rot := rot, label_mem := h1, loopLabel_mem := fun o => o.elim, trivalent := h2, flow := h3,
     rot_end := h4, rot_cycle := h5, planar := h6 },
    inferInstanceAs (IsEmpty Empty), Equiv.refl _, Equiv.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The labels are among `1, …, n - 1`; in particular a graph with an edge has `n ≥ 2`. -/
theorem label_mem_Icc {n : ℕ} (Γ : MOYGraph n) (e : Γ.E) :
    Γ.label e ∈ Finset.Icc 1 (n - 1) ∧ 2 ≤ n := by
  have h := Γ.label_mem e
  rw [Finset.mem_Icc]
  omega

/-- For `n = 1` there are no labels: an MOY graph has no edges, no loops and no vertices. -/
theorem isEmpty_of_one (Γ : MOYGraph 1) : IsEmpty Γ.E ∧ IsEmpty Γ.O ∧ IsEmpty Γ.V := by
  have hE : IsEmpty Γ.E := ⟨fun e => by have := Γ.label_mem e; omega⟩
  refine ⟨hE, ⟨fun o => by have := Γ.loopLabel_mem o; omega⟩, ⟨fun v => ?_⟩⟩
  have h := Γ.trivalent v
  rw [Fintype.card_eq_zero] at h
  omega

/-- The rotation of the darts of the theta graph with one wide edge `0` from `t` to `u` and two
thin edges `1`, `2` from `u` to `t`: counterclockwise at `t` and clockwise at `u`. -/
def thetaWideRot : Equiv.Perm (Fin 3 × Bool) :=
  ⟨fun d => cond d.2 (![(2, false), (2, true), (0, false)] d.1)
      (![(1, true), (0, true), (1, false)] d.1),
    fun d => cond d.2 (![(1, false), (0, false), (1, true)] d.1)
      (![(2, true), (2, false), (0, true)] d.1),
    by intro x; revert x; decide, by intro x; revert x; decide⟩

/-- The rotation `thetaWideRot` has three faces. -/
theorem natCard_faces_thetaWideRot :
    Nat.card (Quot fun a b : Fin 3 × Bool => b = thetaWideRot (a.1, !a.2)) = 3 := by
  rw [natCard_quot _ (fun a : Fin 3 × Bool => cond a.2 (![1, 1, 2] a.1) (![0, 2, 0] a.1))
    ![(0, false), (0, true), (1, false)] (by rintro a b rfl; revert a; decide) (by decide)
    (fun a => by
      have h : a = ![(0, false), (0, true), (1, false)]
            (cond a.2 (![1, 1, 2] a.1) (![0, 2, 0] a.1)) ∨
          ![(0, false), (0, true), (1, false)] (cond a.2 (![1, 1, 2] a.1) (![0, 2, 0] a.1)) =
            thetaWideRot (a.1, !a.2) := by
        revert a
        decide
      rcases h with h | h
      · exact congrArg _ h
      · exact Quot.sound h)]
  simp

/-- The rotation `thetaWideRot` has one connected component. -/
theorem natCard_components_thetaWideRot :
    Nat.card (Quot fun a b : Fin 3 × Bool => b = thetaWideRot a ∨ b = (a.1, !a.2)) = 1 := by
  rw [natCard_quot _ (fun _ : Fin 3 × Bool => ()) (fun _ => (0, false)) (fun _ _ _ => rfl)
    (fun _ => rfl)
    (fun a => by
      have h : ∃ b : Fin 3 × Bool,
          (b = (0, false) ∨ b = thetaWideRot (0, false) ∨ b = (0, true)) ∧
            (a = b ∨ a = thetaWideRot b ∨ a = (b.1, !b.2)) := by
        revert a
        decide
      obtain ⟨b, hb, hab⟩ := h
      have h1 : Quot.mk (fun a b : Fin 3 × Bool => b = thetaWideRot a ∨ b = (a.1, !a.2)) b =
          Quot.mk _ (0, false) := by
        rcases hb with rfl | hb
        · rfl
        · exact Eq.symm (Quot.sound (r := fun a b : Fin 3 × Bool =>
            b = thetaWideRot a ∨ b = (a.1, !a.2)) hb)
      have h2 : Quot.mk (fun a b : Fin 3 × Bool => b = thetaWideRot a ∨ b = (a.1, !a.2)) a =
          Quot.mk _ b := by
        rcases hab with rfl | hab
        · rfl
        · exact Eq.symm (Quot.sound (r := fun a b : Fin 3 × Bool =>
            b = thetaWideRot a ∨ b = (a.1, !a.2)) hab)
      exact h2.trans h1)]
  simp

/-- The closed theta graph of the source for `sl_n`, `n ≥ 3`: two vertices `t = 0` and `u = 1`, a
wide edge labelled `2` from `t` to `u` and two thin edges labelled `1` from `u` to `t`. -/
abbrev thetaWide (n : ℕ) (hn : 3 ≤ n) : MOYGraph n where
  V := Fin 2
  E := Fin 3
  O := Empty
  src := ![0, 1, 1]
  tgt := ![1, 0, 0]
  label := ![2, 1, 1]
  loopLabel := Empty.elim
  rot := thetaWideRot
  label_mem e := by fin_cases e <;> simp <;> omega
  loopLabel_mem o := o.elim
  trivalent := by decide
  flow v := Dvd.intro 0 (by rw [mul_zero]; revert v; decide)
  rot_end := by decide
  rot_cycle := by decide
  planar := by
    rw [natCard_faces_thetaWideRot, natCard_components_thetaWideRot]
    simp

/-- The theta graph of the source has two vertices and three edges labelled
`2, 1, 1`. -/
theorem thetaWide_card (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (thetaWide n hn).V = 2 ∧
      Fintype.card (thetaWide n hn).E = 3 ∧ (thetaWide n hn).label = ![2, 1, 1] :=
  ⟨rfl, rfl, rfl⟩

/-- At each vertex of the `sl₄` theta graph of the source the labels pointing in and the labels
pointing out have the same total: `2 = 1 + 1`. -/
theorem thetaWide_sum (v : Fin 2) :
    ∑ d : (thetaWide 4 (Nat.le_succ 3)).DartsAt v,
      cond d.1.2 ((thetaWide 4 (Nat.le_succ 3)).label d.1.1 : ℤ)
        (-(thetaWide 4 (Nat.le_succ 3)).label d.1.1) = 0 := by
  revert v
  decide

/-- At the vertex `t` of the `sl₄` theta graph of the source the wide edge points away and the
two thin edges point in: a dart at `t` is a tail exactly when its edge has the label `2`. -/
theorem thetaWide_dartsAt (d : (thetaWide 4 (Nat.le_succ 3)).DartsAt (0 : Fin 2)) :
    d.1.2 = false ↔ (thetaWide 4 (Nat.le_succ 3)).label d.1.1 = 2 := by
  obtain ⟨d, hd⟩ := d
  revert d
  decide

/-- The source of the theta graph `theta`, where `a - b = -4`: its darts are the tails of the
three edges, which end at the other vertex. -/
theorem exists_source :
    ∃ (Γ : MOYGraph 4) (v : Γ.V), (∀ d : Γ.DartsAt v, d.1.2 = false) ∧
      ∃ e, Γ.src e = v ∧ Γ.tgt e ≠ v :=
  ⟨theta, (0 : Fin 2), by rintro ⟨d, hd⟩; revert d; decide, (0 : Fin 3), rfl, by decide⟩

/-- The same source through `MOYGraph.inDegree`, which counts the darts at `v` that are heads: no
edge points into the source of `theta`, and an edge leaves it for another vertex. -/
theorem exists_source_inDegree :
    ∃ (Γ : MOYGraph 4) (v : Γ.V), Γ.inDegree v = 0 ∧ ∃ e, Γ.src e = v ∧ Γ.tgt e ≠ v :=
  ⟨theta, (0 : Fin 2), by decide, (0 : Fin 3), rfl, by decide⟩

/-- All darts at the source of `theta` are tails and all darts at its sink are heads. -/
theorem theta_dartsAt :
    (∀ d : theta.DartsAt (0 : Fin 2), d.1.2 = false) ∧
      ∀ d : theta.DartsAt (1 : Fin 2), d.1.2 = true := by
  decide

/-- A vertex with a dart pointing away from it: the tail of an edge at the source of `theta`. -/
theorem exists_tail_dart : ∃ (Γ : MOYGraph 4) (v : Γ.V) (d : Γ.DartsAt v), d.1.2 = false :=
  ⟨theta, (0 : Fin 2), sourceDart 0, rfl⟩

/-- The sink of the theta graph `theta`: the labels pointing in total `4 = n` and none points
out. -/
theorem exists_sink :
    ∃ (Γ : MOYGraph 4) (v : Γ.V),
      ∑ d : Γ.DartsAt v, cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) = 4 :=
  ⟨theta, (1 : Fin 2), by decide⟩

/-- A vertex of an `sl₃` graph whose three labels total `4`, which is no multiple of `3`: the
condition at a vertex concerns the difference `a - b`, not the sum. -/
theorem exists_sum_label_eq_four :
    ∃ (Γ : MOYGraph 3) (v : Γ.V), ∑ d : Γ.DartsAt v, Γ.label d.1.1 = 4 :=
  ⟨thetaWide 3 le_rfl, (0 : Fin 2), by decide⟩

/-- There is a closed `sl₄` graph with two vertices and three edges. -/
theorem exists_closed_theta :
    ∃ Γ : MOYGraph 4, Fintype.card Γ.V = 2 ∧ Fintype.card Γ.E = 3 :=
  ⟨thetaWide 4 (by norm_num), rfl, rfl⟩

/-- Three thin edges cannot point into one vertex of an `sl₄` graph: `a - b = 3` is no multiple
of `4`. -/
theorem not_three_thin_sink (Γ : MOYGraph 4) (v : Γ.V) :
    ¬ ∀ d : Γ.DartsAt v, d.1.2 = true ∧ Γ.label d.1.1 = 1 := by
  intro h
  have h1 := Γ.flow v
  rw [Finset.sum_congr rfl fun d _ => show cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) = 1 by
    rw [(h d).1, (h d).2]; rfl] at h1
  rw [Finset.sum_const, Finset.card_univ, Γ.trivalent v] at h1
  norm_num at h1

/-- A circle labelled `1`, for `sl₂`: no vertices, no edges and one loop. -/
def circle : MOYGraph 2 where
  V := Empty
  E := Empty
  O := Unit
  src := Empty.elim
  tgt := Empty.elim
  label := Empty.elim
  loopLabel _ := 1
  rot := Equiv.refl _
  label_mem e := e.elim
  loopLabel_mem _ := by decide
  trivalent v := v.elim
  flow v := v.elim
  rot_end _ := rfl
  rot_cycle d := d.1.elim
  planar := by simp

/-- There is an MOY graph with a loop and no edge. -/
theorem exists_loop : ∃ Γ : MOYGraph 2, Nonempty Γ.O ∧ IsEmpty Γ.E :=
  ⟨circle, ⟨()⟩, inferInstanceAs (IsEmpty Empty)⟩

end Graphs

section VertexTypes

/-! ### The four types of vertices

`k(v)` counts the edges pointing into `v`, the edges pointing away make up the rest of three, so
`k(v) ≤ 3`; the types 0 and 3 are the sources and the sinks; where all labels are at most `n / 2`
the labels at a source or a sink total `n`, so that `n` is even. The four types on the two theta
graphs. -/

/-- `k(v)` is the number of edges whose head is `v`. -/
theorem inDegree_eq_card_tgt {n : ℕ} (Γ : MOYGraph n) (v : Γ.V) :
    Γ.inDegree v = Fintype.card {e : Γ.E // Γ.tgt e = v} :=
  Fintype.card_congr
    { toFun := fun d => ⟨d.1.1.1, by
        have h := d.1.2
        rw [MOYGraph.dartEnd, d.2] at h
        exact h⟩
      invFun := fun e => ⟨⟨(e.1, true), e.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨e, b⟩, h⟩, hb⟩
        cases hb
        rfl
      right_inv := fun e => rfl }

/-- The edges pointing into `v` and the edges pointing away from `v` are three in all. -/
theorem inDegree_add_card_src {n : ℕ} (Γ : MOYGraph n) (v : Γ.V) :
    Γ.inDegree v + Fintype.card {e : Γ.E // Γ.src e = v} = 3 := by
  have h1 : Fintype.card {e : Γ.E // Γ.src e = v} =
      Fintype.card {d : Γ.DartsAt v // ¬ d.1.2 = true} :=
    Fintype.card_congr
      { toFun := fun e => ⟨⟨(e.1, false), e.2⟩, by simp⟩
        invFun := fun d => ⟨d.1.1.1, by
          have h := d.1.2
          rw [MOYGraph.dartEnd, Bool.eq_false_iff.mpr d.2] at h
          exact h⟩
        left_inv := fun e => rfl
        right_inv := by
          rintro ⟨⟨⟨e, b⟩, h⟩, hb⟩
          cases b
          · rfl
          · exact absurd rfl hb }
  rw [h1, MOYGraph.inDegree, Fintype.card_subtype_compl, ← Γ.trivalent v]
  exact Nat.add_sub_cancel' (Fintype.card_subtype_le _)

/-- `k(v)` is one of `0, 1, 2, 3`. -/
theorem inDegree_le_three {n : ℕ} (Γ : MOYGraph n) (v : Γ.V) : Γ.inDegree v ≤ 3 := by
  have h := inDegree_add_card_src Γ v
  omega

/-- Type 0: all three edges at `v` point away from `v`. -/
theorem inDegree_eq_zero_iff {n : ℕ} (Γ : MOYGraph n) (v : Γ.V) :
    Γ.inDegree v = 0 ↔ ∀ d : Γ.DartsAt v, d.1.2 = false := by
  rw [MOYGraph.inDegree, Fintype.card_eq_zero_iff, isEmpty_subtype]
  exact forall_congr' fun d => by simp

/-- Type 3: all three edges at `v` point into `v`. -/
theorem inDegree_eq_three_iff {n : ℕ} (Γ : MOYGraph n) (v : Γ.V) :
    Γ.inDegree v = 3 ↔ ∀ d : Γ.DartsAt v, d.1.2 = true := by
  rw [MOYGraph.inDegree, ← Γ.trivalent v]
  constructor
  · intro h d
    by_contra hd
    exact absurd h (ne_of_lt (Fintype.card_subtype_lt hd))
  · intro h
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv h)

/-- At a source or a sink of a graph whose labels are all at most `n / 2`, the three labels total
`n`. -/
theorem sum_label_eq_of_inDegree {n : ℕ} (Γ : MOYGraph n) (hΓ : ∀ e, 2 * Γ.label e ≤ n) (v : Γ.V)
    (hv : Γ.inDegree v = 0 ∨ Γ.inDegree v = 3) : ∑ d : Γ.DartsAt v, Γ.label d.1.1 = n := by
  have h3 : (Finset.univ : Finset (Γ.DartsAt v)).card = 3 := by
    rw [Finset.card_univ]
    exact Γ.trivalent v
  have hlo : 3 ≤ ∑ d : Γ.DartsAt v, Γ.label d.1.1 := by
    have h := Finset.card_nsmul_le_sum Finset.univ (fun d : Γ.DartsAt v => Γ.label d.1.1) 1
      fun d _ => (Γ.label_mem d.1.1).1
    rwa [h3] at h
  have hhi : 2 * ∑ d : Γ.DartsAt v, Γ.label d.1.1 ≤ 3 * n := by
    rw [Finset.mul_sum]
    have h := Finset.sum_le_card_nsmul Finset.univ (fun d : Γ.DartsAt v => 2 * Γ.label d.1.1) n
      fun d _ => hΓ d.1.1
    rwa [h3] at h
  have hdvd : (n : ℤ) ∣ ((∑ d : Γ.DartsAt v, Γ.label d.1.1 : ℕ) : ℤ) := by
    have h := Γ.flow v
    rcases hv with hv | hv
    · rw [inDegree_eq_zero_iff] at hv
      rw [Finset.sum_congr rfl fun d _ =>
        show cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) = -(Γ.label d.1.1 : ℤ) by
          rw [hv d]; rfl, Finset.sum_neg_distrib, dvd_neg] at h
      exact_mod_cast h
    · rw [inDegree_eq_three_iff] at hv
      rw [Finset.sum_congr rfl fun d _ =>
        show cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) = (Γ.label d.1.1 : ℤ) by
          rw [hv d]; rfl] at h
      exact_mod_cast h
  obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mp hdvd
  rcases c with _ | _ | c
  · omega
  · omega
  · nlinarith

/-- The source of `theta` has type 0 and its sink has type 3. -/
theorem theta_inDegree : theta.inDegree (0 : Fin 2) = 0 ∧ theta.inDegree (1 : Fin 2) = 3 := by
  decide

/-- In the theta graph of the source the vertex `t`, entered by the two thin edges, has type 2 and
the vertex `u`, entered by the wide edge, has type 1. -/
theorem thetaWide_inDegree :
    (thetaWide 4 (Nat.le_succ 3)).inDegree (0 : Fin 2) = 2 ∧
      (thetaWide 4 (Nat.le_succ 3)).inDegree (1 : Fin 2) = 1 := by
  decide

/-- All four types occur for `sl₄`. -/
theorem exists_inDegree_eq (k : Fin 4) : ∃ (Γ : MOYGraph 4) (v : Γ.V), Γ.inDegree v = k := by
  fin_cases k
  · exact ⟨theta, (0 : Fin 2), theta_inDegree.1⟩
  · exact ⟨thetaWide 4 (Nat.le_succ 3), (1 : Fin 2), thetaWide_inDegree.2⟩
  · exact ⟨thetaWide 4 (Nat.le_succ 3), (0 : Fin 2), thetaWide_inDegree.1⟩
  · exact ⟨theta, (1 : Fin 2), theta_inDegree.2⟩

/-- A sink whose three labels total `4`: the sink of `theta`, with labels `1, 1, 2`. -/
theorem exists_sink_inDegree :
    ∃ (Γ : MOYGraph 4) (v : Γ.V), Γ.inDegree v = 3 ∧ ∑ d : Γ.DartsAt v, Γ.label d.1.1 = 4 :=
  ⟨theta, (1 : Fin 2), theta_inDegree.2, by decide⟩

/-- A vertex of type 2 with an edge pointing away from it, and a vertex of type 1 with an edge
pointing into it. -/
theorem exists_inDegree_two_one :
    (∃ (Γ : MOYGraph 4) (v : Γ.V), Γ.inDegree v = 2 ∧ ∃ e, Γ.src e = v ∧ Γ.label e = 2) ∧
      ∃ (Γ : MOYGraph 4) (v : Γ.V), Γ.inDegree v = 1 ∧ ∃ e, Γ.tgt e = v ∧ Γ.label e = 2 :=
  ⟨⟨thetaWide 4 (Nat.le_succ 3), (0 : Fin 2), thetaWide_inDegree.1, (0 : Fin 3), rfl, rfl⟩,
    ⟨thetaWide 4 (Nat.le_succ 3), (1 : Fin 2), thetaWide_inDegree.2, (0 : Fin 3), rfl, rfl⟩⟩

/-- The labels of an `sl₃` graph are at most `3 / 2` only when all edges are thin, and then every
vertex is a source or a sink: with `k` thin edges pointing in, `k - (3 - k)` is a multiple of `3`
only for `k = 0` and `k = 3`. -/
theorem inDegree_of_thin (Γ : MOYGraph 3) (hΓ : ∀ e, 2 * Γ.label e ≤ 3) (v : Γ.V) :
    Γ.inDegree v = 0 ∨ Γ.inDegree v = 3 := by
  have hl : ∀ e, Γ.label e = 1 := fun e => by
    have h1 := (Γ.label_mem e).1
    have h2 := hΓ e
    omega
  have h1 := inDegree_le_three Γ v
  have h : ((3 : ℕ) : ℤ) ∣
      ∑ d : Γ.DartsAt v, cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) := Γ.flow v
  have h2 : ∑ d : Γ.DartsAt v, cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) =
      2 * (Γ.inDegree v : ℤ) - 3 := by
    rw [Finset.sum_congr rfl fun d _ =>
      show cond d.1.2 (Γ.label d.1.1 : ℤ) (-Γ.label d.1.1) =
          2 * (if d.1.2 = true then (1 : ℤ) else 0) - 1 by
        rw [hl d.1.1]
        cases d.1.2 <;> simp,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, card_dartsAt Γ v, MOYGraph.inDegree, Fintype.card_subtype]
    simp
  rw [h2] at h
  omega

end VertexTypes

section Planarity

/-! ### Planarity

Euler's count of the faces of an MOY graph. The theta graph drawn on a torus, with the three edges
in the same cyclic order at both vertices, has a single face and is no MOY graph. -/

/-- Euler's formula for an MOY graph, a trivalent graph in the plane: twice the number of faces
is the number of vertices plus four times the number of connected components. -/
theorem two_mul_natCard_faces {n : ℕ} (Γ : MOYGraph n) :
    2 * Nat.card (Quot fun a b : Γ.E × Bool => b = Γ.rot (a.1, !a.2)) =
      Fintype.card Γ.V +
        4 * Nat.card (Quot fun a b : Γ.E × Bool => b = Γ.rot a ∨ b = (a.1, !a.2)) := by
  have h1 := three_mul_card Γ
  have h2 := Γ.planar
  omega

/-- The faces of an MOY graph correspond to the faces of its rotation read through a numbering
of the edges. -/
def facesEquiv {n m : ℕ} (Γ : MOYGraph n) (e : Γ.E ≃ Fin m) (ρ : Equiv.Perm (Fin m × Bool))
    (h : ∀ d : Γ.E × Bool, (e (Γ.rot d).1, (Γ.rot d).2) = ρ (e d.1, d.2)) :
    Quot (fun a b : Γ.E × Bool => b = Γ.rot (a.1, !a.2)) ≃
      Quot fun a b : Fin m × Bool => b = ρ (a.1, !a.2) :=
  Quot.congr (e.prodCongr (Equiv.refl Bool)) fun a b => by
    constructor
    · rintro rfl
      exact h (a.1, !a.2)
    · intro hb
      exact (e.prodCongr (Equiv.refl Bool)).injective (hb.trans (h (a.1, !a.2)).symm)

/-- The rotation of the theta graph drawn on a torus: the three edges follow each other in the
same cyclic order `0 → 1 → 2` at their tails and at their heads. -/
def thetaTorusRot : Equiv.Perm (Fin 3 × Bool) :=
  ⟨fun d => (d.1 + 1, d.2), fun d => (d.1 - 1, d.2), by intro x; revert x; decide,
    by intro x; revert x; decide⟩

/-- The rotation `thetaTorusRot` has a single face: the walk along it meets all six darts. -/
theorem natCard_faces_thetaTorusRot :
    Nat.card (Quot fun a b : Fin 3 × Bool => b = thetaTorusRot (a.1, !a.2)) = 1 := by
  have step : ∀ a : Fin 3 × Bool,
      Quot.mk (fun a b : Fin 3 × Bool => b = thetaTorusRot (a.1, !a.2))
        (thetaTorusRot (a.1, !a.2)) = Quot.mk _ a := fun a =>
    (Quot.sound (r := fun a b : Fin 3 × Bool => b = thetaTorusRot (a.1, !a.2)) rfl).symm
  rw [natCard_quot _ (fun _ : Fin 3 × Bool => ()) (fun _ => (0, false)) (fun _ _ _ => rfl)
    (fun _ => rfl)
    (fun a => by
      have h : a = (0, false) ∨ a = (1, true) ∨ a = (2, false) ∨ a = (0, true) ∨
          a = (1, false) ∨ a = (2, true) := by
        revert a
        decide
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact step (0, false)
      · exact (step (1, true)).trans (step (0, false))
      · exact (step (2, false)).trans ((step (1, true)).trans (step (0, false)))
      · exact (step (0, true)).trans
          ((step (2, false)).trans ((step (1, true)).trans (step (0, false))))
      · exact (step (1, false)).trans ((step (0, true)).trans
          ((step (2, false)).trans ((step (1, true)).trans (step (0, false))))))]
  simp

/-- Non-instance: the theta graph drawn on a torus. No MOY graph has two vertices and three
edges numbered so that its rotation is `thetaTorusRot`: with one face the count
of Euler is `2 + 1 ≠ 3 + 2`. Catches planarity dropped, or asked for a surface of another
genus. -/
theorem not_exists_thetaTorus (n : ℕ) :
    ¬ ∃ (Γ : MOYGraph n) (e : Γ.E ≃ Fin 3), Fintype.card Γ.V = 2 ∧
      ∀ d : Γ.E × Bool, (e (Γ.rot d).1, (Γ.rot d).2) = thetaTorusRot (e d.1, d.2) := by
  rintro ⟨Γ, e, hV, hrot⟩
  have h := two_mul_natCard_faces Γ
  rw [Nat.card_congr (facesEquiv Γ e thetaTorusRot hrot), natCard_faces_thetaTorusRot, hV] at h
  have : Nonempty (Quot fun a b : Γ.E × Bool => b = Γ.rot a ∨ b = (a.1, !a.2)) :=
    ⟨Quot.mk _ (e.symm 0, false)⟩
  have hC : 0 < Nat.card (Quot fun a b : Γ.E × Bool => b = Γ.rot a ∨ b = (a.1, !a.2)) :=
    Nat.card_pos
  omega

end Planarity

end MOYGraphSanity

end
