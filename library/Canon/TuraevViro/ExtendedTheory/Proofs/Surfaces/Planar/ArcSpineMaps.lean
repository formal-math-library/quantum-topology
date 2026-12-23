/-
Maps between spines of loops and arcs.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.CircleSides
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.SpineMaps

/-!
# Spines of loops and arcs with one order at the marked points

Two straight surfaces are cut through loops and arcs in equally many steps.  A renumbering of the
loops and one of the arcs, which keep the ends of the arcs, the side of the disc along each loop
and the order of the angles at each marked point, give a map of the spines.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.edge_mem_at_inner`,
  `TuraevViro.Surfaces.IsCutThrough.edge_mem_at_loop`: the spine edges at a vertex.
* `TuraevViro.Surfaces.IsCutThrough.exists_spineMap`: the map of spines.
-/

open Function Set BordismB PreAbstractSimplicialComplex ShortProofs.TuraevViroExtended
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces

variable {n k N : ℕ} {M : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) M}
  {ℓ : Fin n → ℝ → M.carrier} {γ : Fin k → ℝ → S.carrier} {κ : Type} {q : κ → M.carrier}
  {U : SurfaceTriangulation false S q} {φ : Fin (n * N) → Fin U.triangulation.numVertices}
  {v : Fin k → ℕ → Fin U.triangulation.numVertices}

namespace IsCutThrough

variable (hcut : IsCutThrough U ℓ γ N φ v) {st en : Fin k → Fin n} (hap : IsApart φ v st en)
  {A : Finset (Fin k)} {d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
include hcut hap

omit hcut in
/-- The spine edges at an inner vertex of an arc are its two steps. -/
theorem edge_mem_at_inner (hd : d.edge ∈ spineEdges U φ v A) {i : Fin k} {b : ℕ} (hb0 : 0 < b)
    (hb : b < N) (h : d.1.1 = v i b) : d.1.2 = v i (b + 1) ∨ d.1.2 = v i (b - 1) := by
  rcases edge_mem_spineEdges.1 hd with ⟨j, a, e | e⟩ | ⟨i', -, a, ha, e | e⟩ <;>
    rw [Prod.ext_iff] at e <;> obtain ⟨e1, e2⟩ := e
  · exact absurd ⟨_, e1.symm.trans h⟩ (hap.notMem_range i b hb0 hb)
  · exact absurd ⟨_, e1.symm.trans h⟩ (hap.notMem_range i b hb0 hb)
  · obtain ⟨rfl, rfl⟩ := hap.eq_of_eq i i' b a hb0 hb ha.le (h.symm.trans e1)
    exact Or.inl e2
  · obtain ⟨rfl, e'⟩ := hap.eq_of_eq i i' b (a + 1) hb0 hb ha (h.symm.trans e1)
    exact Or.inr (by rw [e2, e', Nat.add_sub_cancel])

/-- The spine edges at a vertex of a loop are its two steps and the ends of arcs there. -/
theorem edge_mem_at_loop (hN : 1 < N) (hd : d.edge ∈ spineEdges U φ v A) {j : Fin n} {a : Fin N}
    (h : d.1.1 = φ (finProdFinEquiv (j, stepSucc a))) :
    d.1.2 = φ (finProdFinEquiv (j, stepSucc (stepSucc a))) ∨
      d.1.2 = φ (finProdFinEquiv (j, a)) ∨
      ∃ i ∈ A, stepSucc a = (⟨0, Nat.zero_lt_of_lt hN⟩ : Fin N) ∧
        (st i = j ∧ d.1.2 = v i 1 ∨ en i = j ∧ d.1.2 = v i (N - 1)) := by
  have hN0 : 0 < N := by omega
  have heq : ∀ {j' : Fin n} {a' : Fin N}, φ (finProdFinEquiv (j, stepSucc a)) =
      φ (finProdFinEquiv (j', a')) → j = j' ∧ stepSucc a = a' := fun e =>
    Prod.ext_iff.1 (finProdFinEquiv.injective (hcut.strictMono.injective e))
  rcases edge_mem_spineEdges.1 hd with ⟨j', a', e | e⟩ | ⟨i, hi, b, hb, e | e⟩ <;>
    rw [Prod.ext_iff] at e <;> obtain ⟨e1, e2⟩ := e
  · obtain ⟨rfl, rfl⟩ := heq (h.symm.trans e1)
    exact Or.inl e2
  · obtain ⟨rfl, e'⟩ := heq (h.symm.trans e1)
    exact Or.inr (Or.inl (stepSucc_bijective.1 e' ▸ e2))
  · have hb0 : b = 0 := by
      by_contra hb0
      exact hap.notMem_range i b (Nat.pos_of_ne_zero hb0) hb ⟨_, h.symm.trans e1⟩
    subst hb0
    obtain ⟨rfl, e'⟩ := heq (h.symm.trans (e1.trans (hap.start i hN0)))
    exact Or.inr (Or.inr ⟨i, hi, e', Or.inl ⟨rfl, e2⟩⟩)
  · have hbN : b + 1 = N := by
      by_contra hne
      exact hap.notMem_range i (b + 1) (Nat.succ_pos b) (by omega) ⟨_, h.symm.trans e1⟩
    rw [hbN] at e1
    obtain ⟨rfl, e'⟩ := heq (h.symm.trans (e1.trans (hap.finish i hN0)))
    exact Or.inr (Or.inr ⟨i, hi, e', Or.inr ⟨rfl, by rw [e2, ← hbN, Nat.add_sub_cancel]⟩⟩)

/-- An arc has no disc beside it. -/
theorem not_disc_of_arc (hℓ : IsCircleLoops ℓ) (hN : 2 < N) {i : Fin k} {a : ℕ} (ha : a < N)
    (h : d.1 = (v i a, v i (a + 1)) ∨ d.1 = (v i (a + 1), v i a)) :
    ¬ ∃ j, U.closure.face d = Sum.inr j := fun hface => by
  obtain ⟨j, b, hstep⟩ :=
    hcut.exists_step_of_onCircles hℓ (by omega) ((onCircles_pair_iff d).2 (Or.inl hface))
  have hr : d.1.1 ∈ range φ ∧ d.1.2 ∈ range φ := by
    rcases hstep with e | e <;> rw [e] <;> exact ⟨mem_range_self _, mem_range_self _⟩
  rcases h with e | e <;> rw [e] at hr <;> rcases Nat.eq_zero_or_pos a with h0 | h0
  · exact hap.notMem_range i _ (Nat.succ_pos a) (by omega) hr.2
  · exact hap.notMem_range i a h0 ha hr.1
  · exact hap.notMem_range i _ (Nat.succ_pos a) (by omega) hr.1
  · exact hap.notMem_range i a h0 ha hr.2

end IsCutThrough

section Map

variable {k' : ℕ} {M' : BordismB.ClosedOrientedManifold 1}
  {S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) M'}
  {ℓ' : Fin n → ℝ → M'.carrier} {γ' : Fin k' → ℝ → S'.carrier} {κ' : Type}
  {q' : κ' → M'.carrier} {U' : SurfaceTriangulation false S' q'}
  {φ' : Fin (n * N) → Fin U'.triangulation.numVertices}
  {v' : Fin k' → ℕ → Fin U'.triangulation.numVertices}
  (hcut : IsCutThrough U ℓ γ N φ v) {st en : Fin k → Fin n} (hap : IsApart φ v st en)
  (hcut' : IsCutThrough U' ℓ' γ' N φ' v') {st' en' : Fin k' → Fin n}
  (hap' : IsApart φ' v' st' en') {A : Finset (Fin k)} {A' : Finset (Fin k')}
  {σ : Equiv.Perm (Fin n)} {τ : Fin k → Fin k'} (hτ : Set.BijOn τ A A')
  (hst : ∀ i ∈ A, st' (τ i) = σ (st i)) (hen : ∀ i ∈ A, en' (τ i) = σ (en i))
include hcut hap hcut' hap' hτ hst hen

/-- **The map of vertices.** -/
theorem IsCutThrough.exists_vertexMap (hN : 0 < N) (j₀ : Fin n) :
    ∃ f : Fin U.triangulation.numVertices → Fin U'.triangulation.numVertices,
      (∀ j a, f (φ (finProdFinEquiv (j, a))) = φ' (finProdFinEquiv (σ j, a))) ∧
      (∀ i ∈ A, ∀ a ≤ N, f (v i a) = v' (τ i) a) ∧ InjOn f (spineVertices φ v A) := by
  classical
  let arcVert : A × Fin (N - 1) → Fin U.triangulation.numVertices := fun x =>
    v x.1 ((x.2 : ℕ) + 1)
  have harc : Injective arcVert := fun x y e => by
    obtain ⟨e1, e2⟩ := hap.eq_of_eq _ _ _ _ (Nat.succ_pos _) (by have := x.2.2; omega)
      (by have := y.2.2; omega) e
    exact Prod.ext (Subtype.ext e1) (Fin.ext (show (x.2 : ℕ) = y.2 by omega))
  let onLoops : Fin (n * N) → Fin U'.triangulation.numVertices := fun m =>
    φ' (finProdFinEquiv (σ (finProdFinEquiv.symm m).1, (finProdFinEquiv.symm m).2))
  let onArcs : A × Fin (N - 1) → Fin U'.triangulation.numVertices := fun x =>
    v' (τ x.1) ((x.2 : ℕ) + 1)
  let f := Function.extend φ onLoops (Function.extend arcVert onArcs
    fun _ => φ' (finProdFinEquiv (j₀, ⟨0, hN⟩)))
  have hfφ : ∀ j a, f (φ (finProdFinEquiv (j, a))) = φ' (finProdFinEquiv (σ j, a)) := fun j a => by
    rw [show f (φ (finProdFinEquiv (j, a))) = onLoops (finProdFinEquiv (j, a)) from
      hcut.strictMono.injective.extend_apply _ _ _]
    simp only [onLoops, Equiv.symm_apply_apply]
  have hfv : ∀ i ∈ A, ∀ a, 0 < a → a < N → f (v i a) = v' (τ i) a := fun i hi a ha0 ha => by
    have h1 : f (v i a) = Function.extend arcVert onArcs
        (fun _ => φ' (finProdFinEquiv (j₀, ⟨0, hN⟩))) (v i a) :=
      Function.extend_apply' _ _ _ fun ⟨m, hm⟩ => hap.notMem_range i a ha0 ha ⟨m, hm⟩
    have h2 := harc.extend_apply onArcs (fun _ => φ' (finProdFinEquiv (j₀, ⟨0, hN⟩)))
      (⟨i, hi⟩, ⟨a - 1, by omega⟩)
    simp only [arcVert, onArcs, Nat.sub_add_cancel ha0] at h2
    exact h1.trans h2
  refine ⟨f, hfφ, fun i hi a ha => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [hap.start i hN, hfφ, hap'.start (τ i) hN, hst i hi]
    rcases ha.lt_or_eq with hlt | rfl
    · exact hfv i hi a ha0 hlt
    · rw [hap.finish i hN, hfφ, hap'.finish (τ i) hN, hen i hi]
  · rintro x (⟨m, rfl⟩ | ⟨i, hi, a, ha0, ha, rfl⟩) y (⟨m', rfl⟩ | ⟨i', hi', a', ha0', ha', rfl⟩) e
    · obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective m
      obtain ⟨⟨j', b'⟩, rfl⟩ := finProdFinEquiv.surjective m'
      rw [hfφ, hfφ] at e
      obtain ⟨e1, rfl⟩ := Prod.ext_iff.1
        (finProdFinEquiv.injective (hcut'.strictMono.injective e))
      rw [σ.injective e1]
    · obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective m
      rw [hfφ, hfv i' hi' a' ha0' ha'] at e
      exact absurd ⟨_, e⟩ (hap'.notMem_range (τ i') a' ha0' ha')
    · obtain ⟨⟨j', b'⟩, rfl⟩ := finProdFinEquiv.surjective m'
      rw [hfφ, hfv i hi a ha0 ha] at e
      exact absurd ⟨_, e.symm⟩ (hap'.notMem_range (τ i) a ha0 ha)
    · rw [hfv i hi a ha0 ha, hfv i' hi' a' ha0' ha'] at e
      obtain ⟨e1, rfl⟩ := hap'.eq_of_eq _ _ _ _ ha0 ha ha'.le e
      rw [hτ.injOn hi hi' e1]

omit hst hen hap hap' in
/-- A map of vertices carries steps of the spine to steps. -/
theorem IsCutThrough.exists_dartMap (j₀ : Fin n) (hN : 0 < N)
    {f : Fin U.triangulation.numVertices → Fin U'.triangulation.numVertices}
    (hfφ : ∀ j a, f (φ (finProdFinEquiv (j, a))) = φ' (finProdFinEquiv (σ j, a)))
    (hfv : ∀ i ∈ A, ∀ a ≤ N, f (v i a) = v' (τ i) a) :
    ∃ g : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
        U'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      (∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ spineEdges U φ v A → (g d).1 = (f d.1.1, f d.1.2) ∧
        (g d).edge ∈ spineEdges U' φ' v' A') ∧
      ∀ e : U'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U' φ' v' A' →
        ∃ d, d.edge ∈ spineEdges U φ v A ∧ g d = e := by
  classical
  obtain ⟨d₀, -⟩ := hcut'.exists_circle_dart j₀ ⟨0, hN⟩
  let g : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart →
      U'.triangulation.complex.toPreAbstractSimplicialComplex.Dart := fun d =>
    if h : ∃ e : U'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      e.1 = (f d.1.1, f d.1.2) then h.choose else d₀
  have hg : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ spineEdges U φ v A → (g d).1 = (f d.1.1, f d.1.2) ∧
      (g d).edge ∈ spineEdges U' φ' v' A' := fun d hd => by
    have key : ∀ x y, (∃ e : U'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.1 = (x, y) ∧ e.edge ∈ spineEdges U' φ' v' A') → (x, y) = (f d.1.1, f d.1.2) →
        (g d).1 = (f d.1.1, f d.1.2) ∧ (g d).edge ∈ spineEdges U' φ' v' A' := by
      rintro x y ⟨e, he, hee⟩ hxy
      have hex : ∃ e : U'.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          e.1 = (f d.1.1, f d.1.2) := ⟨e, he.trans hxy⟩
      have h1 : (g d).1 = (f d.1.1, f d.1.2) := by
        simp only [g, dif_pos hex]
        exact hex.choose_spec
      exact ⟨h1, (Subtype.ext (h1.trans (hxy.symm.trans he.symm)) : g d = e) ▸ hee⟩
    rcases edge_mem_spineEdges.1 hd with ⟨j, a, e | e⟩ | ⟨i, hi, a, ha, e | e⟩
    · obtain ⟨d', hd'⟩ := hcut'.exists_circle_dart (σ j) a
      exact key _ _ ⟨d', hd', edge_mem_spineEdges.2 (Or.inl ⟨_, a, Or.inl hd'⟩)⟩
        (by rw [e]; simp [hfφ])
    · obtain ⟨d', hd'⟩ := hcut'.exists_circle_dart (σ j) a
      exact key _ _ ⟨d'.swap, congrArg Prod.swap hd',
        edge_mem_spineEdges.2 (Or.inl ⟨_, a, Or.inr (congrArg Prod.swap hd')⟩)⟩
        (by rw [e]; simp [hfφ])
    · obtain ⟨d', hd'⟩ := hcut'.exists_arc_dart (τ i) ha
      exact key _ _ ⟨d', hd', edge_mem_spineEdges.2
        (Or.inr ⟨_, hτ.mapsTo hi, a, ha, Or.inl hd'⟩)⟩
        (by rw [e]; simp [hfv i hi a ha.le, hfv i hi (a + 1) ha])
    · obtain ⟨d', hd'⟩ := hcut'.exists_arc_dart (τ i) ha
      exact key _ _ ⟨d'.swap, congrArg Prod.swap hd', edge_mem_spineEdges.2
        (Or.inr ⟨_, hτ.mapsTo hi, a, ha, Or.inr (congrArg Prod.swap hd')⟩)⟩
        (by rw [e]; simp [hfv i hi a ha.le, hfv i hi (a + 1) ha])
  refine ⟨g, hg, fun e he => ?_⟩
  have key : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ spineEdges U φ v A → (f d.1.1, f d.1.2) = e.1 →
      ∃ d, d.edge ∈ spineEdges U φ v A ∧ g d = e := fun d hd h =>
    ⟨d, hd, Subtype.ext ((hg d hd).1.trans h)⟩
  rcases edge_mem_spineEdges.1 he with ⟨j, a, h | h⟩ | ⟨i', hi', a, ha, h | h⟩
  · obtain ⟨d, hd⟩ := hcut.exists_circle_dart (σ.symm j) a
    exact key d (edge_mem_spineEdges.2 (Or.inl ⟨_, a, Or.inl hd⟩)) (by rw [hd, h]; simp [hfφ])
  · obtain ⟨d, hd⟩ := hcut.exists_circle_dart (σ.symm j) a
    exact key d.swap (edge_mem_spineEdges.2 (Or.inl ⟨_, a, Or.inr (congrArg Prod.swap hd)⟩))
      (by rw [show d.swap.1 = _ from congrArg Prod.swap hd, h]; simp [hfφ])
  · obtain ⟨i, hi, rfl⟩ := hτ.surjOn hi'
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart i ha
    exact key d (edge_mem_spineEdges.2 (Or.inr ⟨i, hi, a, ha, Or.inl hd⟩))
      (by rw [hd, h]; simp [hfv i hi a ha.le, hfv i hi (a + 1) ha])
  · obtain ⟨i, hi, rfl⟩ := hτ.surjOn hi'
    obtain ⟨d, hd⟩ := hcut.exists_arc_dart i ha
    exact key d.swap (edge_mem_spineEdges.2 (Or.inr ⟨i, hi, a, ha, Or.inr (congrArg Prod.swap hd)⟩))
      (by rw [show d.swap.1 = _ from congrArg Prod.swap hd, h]
          simp [hfv i hi a ha.le, hfv i hi (a + 1) ha])

/-- **The map of spines.** -/
theorem IsCutThrough.exists_spineMap (hℓ : IsCircleLoops ℓ) (hℓ' : IsCircleLoops ℓ') (hN : 2 < N)
    (j₀ : Fin n) {p : Fin U.triangulation.numVertices → ℂ}
    (hstr : IsStraight U.triangulation p)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering S.orientation ![a, b, c] ↔ 0 < area p a b c))
    {p' : Fin U'.triangulation.numVertices → ℂ} (hstr' : IsStraight U'.triangulation p')
    (hP' : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U'.triangulation.faces →
      (U'.triangulation.IsPositiveOrdering S'.orientation ![a, b, c] ↔ 0 < area p' a b c))
    (hside : ∀ j, DiscOnLeft U φ j ↔ DiscOnLeft U' φ' (σ j))
    (hmark : ∀ j, ∀ a : Fin N, (stepSucc a : Fin N) = ⟨0, Nat.zero_lt_of_lt hN⟩ →
      ∃ r r' : ℂ, r ≠ 0 ∧ r' ≠ 0 ∧
        ∃ l : List (Fin U.triangulation.numVertices × Fin U'.triangulation.numVertices),
          l.Pairwise (fun x y =>
            turn ((p x.1 - p (φ (finProdFinEquiv (j, stepSucc a)))) / r) <
              turn ((p y.1 - p (φ (finProdFinEquiv (j, stepSucc a)))) / r) ∧
            turn ((p' x.2 - p' (φ' (finProdFinEquiv (σ j, stepSucc a)))) / r') <
              turn ((p' y.2 - p' (φ' (finProdFinEquiv (σ j, stepSucc a)))) / r')) ∧
          (φ (finProdFinEquiv (j, stepSucc (stepSucc a))),
            φ' (finProdFinEquiv (σ j, stepSucc (stepSucc a)))) ∈ l ∧
          (φ (finProdFinEquiv (j, a)), φ' (finProdFinEquiv (σ j, a))) ∈ l ∧
          ∀ i ∈ A, (st i = j → (v i 1, v' (τ i) 1) ∈ l) ∧
            (en i = j → (v i (N - 1), v' (τ i) (N - 1)) ∈ l)) :
    ∃ f : Fin U.triangulation.numVertices → Fin U'.triangulation.numVertices,
      (∀ j a, f (φ (finProdFinEquiv (j, a))) = φ' (finProdFinEquiv (σ j, a))) ∧
      (∀ i ∈ A, ∀ a ≤ N, f (v i a) = v' (τ i) a) ∧ InjOn f (spineVertices φ v A) ∧
      ∃ g, (∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          d.edge ∈ spineEdges U φ v A → (g d).1 = (f d.1.1, f d.1.2)) ∧
        IsSpineMap U.closure.toMap (range Sum.inl) (spineEdges U φ v A)
          U'.closure.toMap (range Sum.inl) (spineEdges U' φ' v' A') g := by
  have hN0 : 0 < N := by omega
  obtain ⟨f, hfφ, hfv, hfinj⟩ :=
    hcut.exists_vertexMap hap hcut' hap' hτ hst hen hN0 j₀
  obtain ⟨g, hg, hsurj⟩ := hcut.exists_dartMap hcut' hτ j₀ hN0 hfφ hfv
  have hmem : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ spineEdges U φ v A →
      d.1.1 ∈ spineVertices φ v A ∧ d.1.2 ∈ spineVertices φ v A := fun d hd =>
    ⟨(hcut.onSpine_iff hap hN _).1 ⟨d, rfl, hd⟩,
      (hcut.onSpine_iff hap hN _).1 ⟨d.swap, rfl,
        (U.closure.toMap.edge_flip_eq d).symm ▸ hd⟩⟩
  have hg1 : ∀ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d.edge ∈ spineEdges U φ v A → (g d).1.1 = f d.1.1 ∧ (g d).1.2 = f d.1.2 :=
    fun d hd => Prod.ext_iff.1 (hg d hd).1
  have hgi : ∀ d e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ spineEdges U φ v A → e.edge ∈ spineEdges U φ v A → g d = g e → d = e :=
    fun d e hd he h => by
      have h1 := congrArg (fun x => x.1.1) h
      have h2 := congrArg (fun x => x.1.2) h
      simp only [(hg1 d hd).1, (hg1 d hd).2, (hg1 e he).1, (hg1 e he).2] at h1 h2
      exact Subtype.ext (Prod.ext (hfinj (hmem d hd).1 (hmem e he).1 h1)
        (hfinj (hmem d hd).2 (hmem e he).2 h2))
  refine ⟨f, hfφ, hfv, hfinj, g, fun d hd => (hg d hd).1,
    hstr.isSpineMap_of_turns U.closure hP hstr' U'.closure hP' (fun d hd => (hg d hd).2)
      hgi hsurj (fun d hd => ?_) (fun d e hd he => ?_) (fun d hd => ?_)
      fun d hd => ?_⟩
  · have hd' : d.swap.edge ∈ spineEdges U φ v A := by
      rw [show d.swap.edge = d.edge from U.closure.toMap.edge_flip_eq d]
      exact hd
    exact Subtype.ext ((hg _ hd').1.trans
      (show (f d.1.2, f d.1.1) = (g d).1.swap by rw [(hg d hd).1]; rfl))
  · rw [(hg1 d hd).1, (hg1 e he).1, hfinj.eq_iff (hmem e he).1 (hmem d hd).1]
  · -- the sides of the discs
    rcases edge_mem_spineEdges.1 hd with ⟨j, a, e | e⟩ | ⟨i, hi, a, ha, e⟩
    · have e' : (g d).1 = (φ' (finProdFinEquiv (σ j, a)),
          φ' (finProdFinEquiv (σ j, stepSucc a))) := by rw [(hg d hd).1, e]; simp [hfφ]
      by_cases hj : DiscOnLeft U φ j
      · exact iff_of_true ((hside j).1 hj a _ e') (hj a d e)
      · exact iff_of_false ((hcut'.not_discOnLeft hℓ' hN (mt (hside j).2 hj) a).2 _ e')
          ((hcut.not_discOnLeft hℓ hN hj a).2 d e)
    · have e' : (g d).1 = (φ' (finProdFinEquiv (σ j, stepSucc a)),
          φ' (finProdFinEquiv (σ j, a))) := by rw [(hg d hd).1, e]; simp [hfφ]
      by_cases hj : DiscOnLeft U φ j
      · exact iff_of_false (hcut'.not_backward_of_discOnLeft hN ((hside j).1 hj) e')
          (hcut.not_backward_of_discOnLeft hN hj e)
      · exact iff_of_true ((hcut'.not_discOnLeft hℓ' hN (mt (hside j).2 hj) a).1 _ e')
          ((hcut.not_discOnLeft hℓ hN hj a).1 d e)
    · -- an arc has no disc beside it
      refine iff_of_false (hcut'.not_disc_of_arc hap' hℓ' hN ha (i := τ i) ?_)
        (hcut.not_disc_of_arc hap hℓ hN ha e)
      rw [(hg d hd).1]
      rcases e with e | e
      · left
        rw [e, hfv i hi a ha.le, hfv i hi (a + 1) ha]
      · right
        rw [e, hfv i hi a ha.le, hfv i hi (a + 1) ha]
  · -- the orders at the vertices
    have hgv : ∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U φ v A → e.1.1 = d.1.1 → (g e).1.1 = (g d).1.1 := fun e he h => by
      rw [(hg1 e he).1, (hg1 d hd).1, h]
    have hchord : ∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U φ v A → e.1.1 = d.1.1 → ∀ y, e.1.2 = y →
        chord p e = p y - p d.1.1 ∧ chord p' (g e) = p' (f y) - p' (f d.1.1) :=
      fun e he h y hy => by
        subst hy
        exact ⟨by rw [chord, h], by rw [chord, (hg1 e he).1, (hg1 e he).2, h]⟩
    have hpair : ∀ x₁ x₂, (∀ e : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        e.edge ∈ spineEdges U φ v A → e.1.1 = d.1.1 → e.1.2 = x₁ ∨ e.1.2 = x₂) →
        ∀ e e' : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
          e.edge ∈ spineEdges U φ v A → e'.edge ∈ spineEdges U φ v A →
          e.1.1 = d.1.1 → e'.1.1 = d.1.1 → e ≠ d → e' ≠ d → e = e' :=
      fun x₁ x₂ hx e e' he he' hev hev' hne hne' => by
        have key : ∀ b, b.1.1 = d.1.1 → b ≠ d → b.1.2 ≠ d.1.2 := fun b h1 h2 h3 =>
          h2 (Subtype.ext (Prod.ext h1 h3))
        refine Subtype.ext (Prod.ext (hev.trans hev'.symm) ?_)
        rcases hx d hd rfl with h | h <;> rcases hx e he hev with h' | h' <;>
          rcases hx e' he' hev' with h'' | h'' <;>
          first
            | exact h'.trans h''.symm
            | exact absurd (h'.trans h.symm) (key e hev hne)
            | exact absurd (h''.trans h.symm) (key e' hev' hne')
    rcases (hmem d hd).1 with ⟨m, hm⟩ | ⟨i, hi, b, hb0, hb, hx⟩
    · obtain ⟨⟨j, a₁⟩, rfl⟩ := finProdFinEquiv.surjective m
      obtain ⟨a, rfl⟩ := stepSucc_bijective.2 a₁
      by_cases ha : (stepSucc a : Fin N) = ⟨0, hN0⟩
      · obtain ⟨r, r', hr, hr', l, hl, hlu, hld, hla⟩ := hmark j a ha
        refine ⟨r, r', hr, hr', fun e e' he he' hev hev' hlt => ?_⟩
        have hin : ∀ b : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        b.edge ∈ spineEdges U φ v A → b.1.1 = d.1.1 →
            (b.1.2, f b.1.2) ∈ l := fun b hb hbv => by
          rcases hcut.edge_mem_at_loop hap (by omega) hb (hbv.trans hm.symm) with
            h | h | ⟨i, hi, -, ⟨h0, h⟩ | ⟨h0, h⟩⟩
          · rw [h, hfφ]; exact hlu
          · rw [h, hfφ]; exact hld
          · rw [h, hfv i hi 1 (by omega)]; exact (hla i hi).1 h0
          · rw [h, hfv i hi _ (Nat.sub_le N 1)]; exact (hla i hi).2 h0
        obtain ⟨c1, c2⟩ := hchord e he hev _ rfl
        obtain ⟨c1', c2'⟩ := hchord e' he' hev' _ rfl
        rw [c1, c1', ← hm] at hlt
        rw [c2, c2', ← hm, hfφ]
        obtain ⟨x, hx, ex⟩ := List.mem_iff_getElem.1 (hin e he hev)
        obtain ⟨y, hy, ey⟩ := List.mem_iff_getElem.1 (hin e' he' hev')
        rcases lt_trichotomy x y with h | rfl | h
        · have := (List.pairwise_iff_getElem.1 hl x y hx hy h).2
          rwa [ex, ey] at this
        · have hxy : e.1.2 = e'.1.2 := congrArg Prod.fst (ex.symm.trans ey)
          rw [hxy] at hlt
          exact absurd hlt (lt_irrefl _)
        · have := (List.pairwise_iff_getElem.1 hl y x hy hx h).1
          rw [ex, ey] at this
          exact absurd this hlt.not_gt
      · refine hstr.exists_order_of_two hstr' U'.closure hP' d hd hgi hgv
          (hpair (φ (finProdFinEquiv (j, stepSucc (stepSucc a))))
            (φ (finProdFinEquiv (j, a))) fun e he hev => ?_)
        rcases hcut.edge_mem_at_loop hap (by omega) he (hev.trans hm.symm) with
          h | h | ⟨_, -, h0, -⟩
        exacts [Or.inl h, Or.inr h, absurd h0 ha]
    · exact hstr.exists_order_of_two hstr' U'.closure hP' d hd hgi hgv
        (hpair (v i (b + 1)) (v i (b - 1)) fun e he hev =>
          edge_mem_at_inner hap he hb0 hb (hev.trans hx))

end Map

end TuraevViro.Surfaces
