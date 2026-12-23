/-
Spines of surfaces cut through loops and arcs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutClosure
import Canon.Lemmas.StringNet.SphereSpace
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.ArcTriangulation

/-!
# Spines from loops and arcs

In a surface cut through loops and arcs the edges of the loops and of some of the arcs are a full
spine.  If the surface closes to a sphere and these arcs join the circles as the edges of a tree,
it is a spine of the sphere, so it has a rim and the cells inside reduce to one.

## Main definitions

* `TuraevViro.Surfaces.spineEdges`: the edges of the loops and the chosen arcs.

## Main results

* `TuraevViro.Surfaces.IsCutThrough.isFullSpine`: the spine is full.
* `TuraevViro.Surfaces.IsCutThrough.isSphereSpine`: it is a spine of the sphere.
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

/-- The parameter after `a` round a loop of `N` steps. -/
def stepSucc (a : Fin N) : Fin N := ⟨((a : ℕ) + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.2)⟩

/-- Every parameter follows exactly one other. -/
theorem stepSucc_bijective : Bijective (stepSucc : Fin N → Fin N) := by
  refine Finite.injective_iff_bijective.1 fun a b h => ?_
  have h' : ((a : ℕ) + 1) % N = ((b : ℕ) + 1) % N := congrArg Fin.val h
  refine Fin.ext ?_
  have ha := a.2
  have hb := b.2
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with e | e <;>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with e' | e' <;>
    simp only [Nat.succ_eq_add_one] at e e' <;>
    simp only [e, e', Nat.mod_self, Nat.mod_eq_of_lt] at h' <;> omega

variable (U φ v) in
/-- The edges of the loops and of the arcs in `A`, as pairs of vertices. -/
def spineEdges (A : Finset (Fin k)) :
    Set U.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
  {e | ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.edge = e ∧
    ((∃ j a, d.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a)))) ∨
      ∃ i ∈ A, ∃ a < N, d.1 = (v i a, v i (a + 1)))}

/-- A dart is on the spine when its ends are those of a step, in either order. -/
theorem edge_mem_spineEdges {A : Finset (Fin k)}
    {d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart} :
    d.edge ∈ spineEdges U φ v A ↔
      (∃ j a, d.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))) ∨
        d.1 = (φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a)))) ∨
      ∃ i ∈ A, ∃ a < N, d.1 = (v i a, v i (a + 1)) ∨ d.1 = (v i (a + 1), v i a) := by
  constructor
  · rintro ⟨e, he, h⟩
    rcases (Dart.edge_eq_iff e d).1 he with rfl | rfl
    · exact h.imp (fun ⟨j, a, e'⟩ => ⟨j, a, Or.inl e'⟩)
        fun ⟨i, hi, a, ha, e'⟩ => ⟨i, hi, a, ha, Or.inl e'⟩
    · refine h.imp (fun ⟨j, a, e'⟩ => ⟨j, a, Or.inr ?_⟩)
        fun ⟨i, hi, a, ha, e'⟩ => ⟨i, hi, a, ha, Or.inr ?_⟩ <;>
      exact congrArg Prod.swap e'
  · rintro (⟨j, a, e | e⟩ | ⟨i, hi, a, ha, e | e⟩)
    · exact ⟨d, rfl, Or.inl ⟨j, a, e⟩⟩
    · exact ⟨d.swap, (Dart.edge_eq_iff _ _).2 (Or.inr (Dart.swap_swap d).symm),
        Or.inl ⟨j, a, congrArg Prod.swap e⟩⟩
    · exact ⟨d, rfl, Or.inr ⟨i, hi, a, ha, e⟩⟩
    · exact ⟨d.swap, (Dart.edge_eq_iff _ _).2 (Or.inr (Dart.swap_swap d).symm),
        Or.inr ⟨i, hi, a, ha, congrArg Prod.swap e⟩⟩

/-- The vertices of the spine. -/
def spineVertices (φ : Fin (n * N) → Fin U.triangulation.numVertices)
    (v : Fin k → ℕ → Fin U.triangulation.numVertices) (A : Finset (Fin k)) :
    Set (Fin U.triangulation.numVertices) :=
  range φ ∪ {x | ∃ i ∈ A, ∃ a, 0 < a ∧ a < N ∧ x = v i a}

/-- The arcs are apart from the loops and from each other inside, and end at marked points. -/
structure IsApart (φ : Fin (n * N) → Fin U.triangulation.numVertices)
    (v : Fin k → ℕ → Fin U.triangulation.numVertices) (st en : Fin k → Fin n) : Prop where
  notMem_range : ∀ i a, 0 < a → a < N → v i a ∉ range φ
  eq_of_eq : ∀ i i' a b, 0 < a → a < N → b ≤ N → v i a = v i' b → i = i' ∧ a = b
  start : ∀ i (h : 0 < N), v i 0 = φ (finProdFinEquiv (st i, ⟨0, h⟩))
  finish : ∀ i (h : 0 < N), v i N = φ (finProdFinEquiv (en i, ⟨0, h⟩))

namespace IsCutThrough

variable (hcut : IsCutThrough U ℓ γ N φ v) {st en : Fin k → Fin n} (hap : IsApart φ v st en)
  (hN : 2 < N) {A : Finset (Fin k)}
include hcut

/-- The dart of a step of a loop. -/
theorem exists_circle_dart (j : Fin n) (a : Fin N) :
    ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))) := by
  obtain ⟨h1, h2, -⟩ := hcut.circle j a a.2
  exact ⟨⟨(_, _), h1, h2⟩, rfl⟩

/-- The dart of a step of an arc. -/
theorem exists_arc_dart (i : Fin k) {a : ℕ} (ha : a < N) :
    ∃ d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.1 = (v i a, v i (a + 1)) := by
  obtain ⟨h1, h2, -⟩ := hcut.arc i a ha
  exact ⟨⟨(_, _), h1, h2⟩, rfl⟩

/-- An edge on the circles is a step of a loop. -/
theorem exists_step_of_onCircles (hℓ : IsCircleLoops ℓ) (hN0 : 0 < N)
    {d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}
    (h : U.OnCircles {d.1.1, d.1.2}) :
    ∃ j a, d.1 = (φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))) ∨
      d.1 = (φ (finProdFinEquiv (j, stepSucc a)), φ (finProdFinEquiv (j, a))) := by
  obtain ⟨x, y, hxy, hpos⟩ := h
  obtain ⟨j, t, ht, rfl⟩ := hℓ.exists_eq y
  set a := min ⌊t * N⌋₊ (N - 1)
  have ha : a < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN0 one_pos)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hs : t * N - a ∈ Icc (0 : ℝ) 1 := by
    have htN : 0 ≤ t * N := mul_nonneg ht.1 hN'.le
    refine ⟨sub_nonneg.2 (le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le htN)), ?_⟩
    rcases min_choice ⌊t * N⌋₊ (N - 1) with h' | h'
    · simp only [a, h']
      linarith [Nat.lt_floor_add_one (t * N)]
    · simp only [a, h', Nat.cast_sub (Nat.one_le_of_lt hN0), Nat.cast_one]
      linarith [mul_le_of_le_one_left hN'.le ht.2]
  obtain ⟨hne, hf, hedge⟩ := hcut.circle j a ha
  set b := φ (finProdFinEquiv (j, (⟨a, ha⟩ : Fin N)))
  set b' := φ (finProdFinEquiv (j, (⟨(a + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt ha)⟩ : Fin N)))
  have hmem : (Pi.single b (1 - (t * N - a)) + Pi.single b' (t * N - a) :
      Fin U.triangulation.numVertices → ℝ) ∈
      AbstractSimplicialComplex.closedFace ({b, b'} : Finset _) := by
    refine ⟨⟨fun u => ?_, ?_⟩, fun u hu => ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith [hs.1, hs.2]
    · simp [Finset.sum_add_distrib]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [hu.1, hu.2]
  have hpt := hedge _ hs
    (AbstractSimplicialComplex.closedFace_subset_realization U.triangulation.complex hf hmem)
  simp only [show ((a : ℝ) + (t * N - a)) / N = t by field_simp; ring] at hpt
  obtain ⟨hx, hxe⟩ := hxy
  have hxval := congrArg Subtype.val (U.triangulation.toHomeomorph.injective (hxe.trans hpt.symm))
  have hor : ∀ u, 0 < (x : Fin U.triangulation.numVertices → ℝ) u → u = b ∨ u = b' := fun u hu => by
    by_contra hne'
    push Not at hne'
    exact hu.ne' ((congrFun hxval u).trans (by simp [hne'.1, hne'.2]))
  refine ⟨j, ⟨a, ha⟩, ?_⟩
  rcases hor _ (hpos d.1.1 (by simp)) with h1 | h1 <;>
    rcases hor _ (hpos d.1.2 (by simp)) with h2 | h2
  · exact absurd (h1.trans h2.symm) d.2.1
  · exact Or.inl (Prod.ext h1 h2)
  · exact Or.inr (Prod.ext h1 h2)
  · exact absurd (h1.trans h2.symm) d.2.1

include hap

/-- An arc vertex is on the spine as an end of one of its steps. -/
theorem mem_spineVertices_arc (hN0 : 0 < N) {i : Fin k} (hi : i ∈ A) {a : ℕ} (ha : a ≤ N) :
    v i a ∈ spineVertices φ v A := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact Or.inl ⟨_, (hap.start i hN0).symm⟩
  rcases ha.lt_or_eq with hlt | rfl
  · exact Or.inr ⟨i, hi, a, Nat.pos_of_ne_zero h0, hlt, rfl⟩
  · exact Or.inl ⟨_, (hap.finish i (Nat.pos_of_ne_zero h0)).symm⟩

include hN

/-- The vertices on the spine. -/
theorem onSpine_iff (x : Fin U.triangulation.numVertices) :
    OnSpine U.closure.toMap (spineEdges U φ v A) x ↔ x ∈ spineVertices φ v A := by
  constructor
  · rintro ⟨d, rfl, hd⟩
    show d.1.1 ∈ _
    rcases edge_mem_spineEdges.1 hd with ⟨j, a, e | e⟩ | ⟨i, hi, a, ha, e | e⟩ <;> rw [e]
    exacts [Or.inl (mem_range_self _), Or.inl (mem_range_self _),
      mem_spineVertices_arc hcut hap (by omega) hi ha.le,
      mem_spineVertices_arc hcut hap (by omega) hi ha]
  · rintro (⟨m, rfl⟩ | ⟨i, hi, a, ha0, ha, rfl⟩)
    · obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective m
      obtain ⟨d, hd⟩ := hcut.exists_circle_dart j a
      exact ⟨d, congrArg Prod.fst hd, edge_mem_spineEdges.2 (Or.inl ⟨j, a, Or.inl hd⟩)⟩
    · obtain ⟨d, hd⟩ := hcut.exists_arc_dart i ha
      exact ⟨d, congrArg Prod.fst hd, edge_mem_spineEdges.2 (Or.inr ⟨i, hi, a, ha, Or.inl hd⟩)⟩

/-- A face with its corners on the spine is a vertex or a step of it. -/
theorem face_cases {s : Finset (Fin U.triangulation.numVertices)} (hs : s ∈ U.triangulation.faces)
    (hv : ∀ x ∈ s, x ∈ spineVertices φ v A) :
    s.card = 1 ∨ (∃ i ∈ A, ∃ a < N, s = {v i a, v i (a + 1)}) ∨
      ∃ j a, s = {φ (finProdFinEquiv (j, a)), φ (finProdFinEquiv (j, stepSucc a))} := by
  rcases hcut.full s hs (fun x hx => (hv x hx).imp_right
      fun ⟨i, _, a, _, ha, e⟩ => ⟨i, a, ha.le, e⟩) with h | ⟨i, a, ha, e⟩ | ⟨j, a, ha, e⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨i, ?_, a, ha, e⟩)
    -- one end is inside the arc
    by_contra hiA
    have key : ∀ b, 0 < b → b < N → v i b ∈ s → False := fun b hb0 hb hbs => by
      rcases hv _ hbs with h | ⟨i', hi', a', _, ha', e'⟩
      · exact hap.notMem_range i b hb0 hb h
      · exact hiA ((hap.eq_of_eq i i' b a' hb0 hb ha'.le e').1 ▸ hi')
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · exact key 1 one_pos (by omega) (e ▸ by simp)
    · exact key a h0 ha (e ▸ by simp)
  · exact Or.inr (Or.inr ⟨j, ⟨a, ha⟩, e⟩)

/-- An edge between vertices of the spine is on it. -/
theorem edge_mem_of_onSpine (d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart)
    (h₁ : OnSpine U.closure.toMap (spineEdges U φ v A) d.1.1)
    (h₂ : OnSpine U.closure.toMap (spineEdges U φ v A) d.1.2) :
    d.edge ∈ spineEdges U φ v A := by
  rw [onSpine_iff hcut hap hN] at h₁ h₂
  have hpair : ∀ {x y : Fin U.triangulation.numVertices}, ({d.1.1, d.1.2} : Finset _) = {x, y} →
      d.1 = (x, y) ∨ d.1 = (y, x) := fun {x y} e => by
    have hx : d.1.1 ∈ ({x, y} : Finset _) := e ▸ by simp
    have hy : d.1.2 ∈ ({x, y} : Finset _) := e ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    exacts [absurd (hx.trans hy.symm) d.2.1, Or.inl (Prod.ext hx hy), Or.inr (Prod.ext hx hy),
      absurd (hx.trans hy.symm) d.2.1]
  rcases face_cases hcut hap hN (A := A) d.2.2 (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [h₁, h₂]) with h | ⟨i, hi, a, ha, e⟩ | ⟨j, a, e⟩
  · rw [Finset.card_pair d.2.1] at h
    omega
  · exact edge_mem_spineEdges.2 (Or.inr ⟨i, hi, a, ha, hpair e⟩)
  · exact edge_mem_spineEdges.2 (Or.inl ⟨j, a, hpair e⟩)

/-- **The spine is full**, the kept cells being the triangles. -/
theorem isFullSpine :
    IsFullSpine U.closure.toMap (range Sum.inl) (spineEdges U φ v A) := by
  refine isFullSpine_discClosure U.closure (fun d => edge_mem_of_onSpine hcut hap hN d)
    (fun t ⟨hx, hy, hz⟩ => ?_) fun d hd => ?_
  · rw [onSpine_iff hcut hap hN] at hx hy hz
    have h3 : ({t.1.1, t.1.2.1, t.1.2.2} : Finset _).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩
    rcases face_cases hcut hap hN (A := A) t.2.2.2 (fun x hx' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl
        exacts [hx, hy, hz]) with h | ⟨i, -, a, -, e⟩ | ⟨j, a, e⟩
    · omega
    · rw [e] at h3
      exact absurd h3 (ne_of_lt (lt_of_le_of_lt Finset.card_le_two (by norm_num)))
    · rw [e] at h3
      exact absurd h3 (ne_of_lt (lt_of_le_of_lt Finset.card_le_two (by norm_num)))
  · -- a vertex has two edges of the spine
    suffices ∃ d₁ d₂ : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
        d₁ ≠ d₂ ∧ d₁.1.1 = d.1.1 ∧ d₂.1.1 = d.1.1 ∧ d₁.edge ∈ spineEdges U φ v A ∧
          d₂.edge ∈ spineEdges U φ v A by
      obtain ⟨d₁, d₂, hne, e₁, e₂, m₁, m₂⟩ := this
      by_cases h : d₁ = d
      exacts [⟨d₂, fun e => hne (h.trans e.symm), e₂, m₂⟩, ⟨d₁, h, e₁, m₁⟩]
    rcases (onSpine_iff hcut hap hN _).1 ⟨d, rfl, hd⟩ with ⟨m, hm⟩ | ⟨i, hi, a, ha0, ha, hm⟩
    · obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective m
      obtain ⟨b, rfl⟩ := stepSucc_bijective.2 a
      obtain ⟨d₁, h₁⟩ := hcut.exists_circle_dart j (stepSucc b)
      obtain ⟨d₂, h₂⟩ := hcut.exists_circle_dart j b
      refine ⟨d₁, d₂.swap, fun e => ?_, (congrArg Prod.fst h₁).trans hm,
        (congrArg Prod.snd h₂).trans hm, edge_mem_spineEdges.2 (Or.inl ⟨j, _, Or.inl h₁⟩),
        edge_mem_spineEdges.2 (Or.inl ⟨j, b, Or.inr (congrArg Prod.swap h₂)⟩)⟩
      have e' := finProdFinEquiv.injective (hcut.strictMono.injective
        ((congrArg Prod.snd h₁).symm.trans ((congrArg (fun x => x.1.2) e).trans
          (congrArg Prod.fst h₂))))
      have e'' : ((((b : ℕ) + 1) % N) + 1) % N = b :=
        congrArg Fin.val (Prod.ext_iff.1 e').2
      rw [Nat.mod_add_mod] at e''
      have hb := b.2
      rcases lt_or_ge ((b : ℕ) + 2) N with h | h
      · rw [Nat.mod_eq_of_lt h] at e''
        omega
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at e''
        omega
    · obtain ⟨d₁, h₁⟩ := hcut.exists_arc_dart i ha
      obtain ⟨d₂, h₂⟩ := hcut.exists_arc_dart i (show a - 1 < N by omega)
      rw [Nat.sub_add_cancel ha0] at h₂
      refine ⟨d₁, d₂.swap, fun e => ?_, (congrArg Prod.fst h₁).trans hm.symm,
        (congrArg Prod.snd h₂).trans hm.symm,
        edge_mem_spineEdges.2 (Or.inr ⟨i, hi, a, ha, Or.inl h₁⟩),
        edge_mem_spineEdges.2 (Or.inr ⟨i, hi, a - 1, by omega, Or.inr (by
          rw [Nat.sub_add_cancel ha0]; exact congrArg Prod.swap h₂)⟩)⟩
      have e' : v i (a + 1) = v i (a - 1) := (congrArg Prod.snd h₁).symm.trans
        ((congrArg (fun x => x.1.2) e).trans (congrArg Prod.fst h₂))
      rcases lt_or_ge (a + 1) N with h | h
      · have := (hap.eq_of_eq i i (a + 1) (a - 1) (by omega) h (by omega) e').2
        omega
      · have := (hap.eq_of_eq i i (a - 1) (a + 1) (by omega) (by omega) (by omega) e'.symm).2
        omega

/-- **A spine of the sphere.**  The closure is a sphere and the arcs of `A`, one less than the
circles, join all circles. -/
theorem isSphereSpine (hℓ : IsCircleLoops ℓ) [Finite κ] (hκ : Nat.card κ = n) {j₀ : Fin n}
    (hgenus : U.closure.toMap.HasGenus 0) (hA : A.card + 1 = n)
    (hconn : ∀ j, Relation.ReflTransGen
      (fun x y => ∃ i ∈ A, (st i, en i) = (x, y) ∨ (st i, en i) = (y, x)) j₀ j) :
    IsSphereSpine U.closure.toMap (range Sum.inl) (spineEdges U φ v A) where
  component_eq d d' := by
    obtain ⟨h, -⟩ := StringNet.connected_and_componentEulerChar_of_hasGenus_zero hgenus d
    exact (h d').symm
  eulerChar d := (StringNet.connected_and_componentEulerChar_of_hasGenus_zero hgenus d).2
  face_mem d hd := by
    rcases hf : U.closure.toMap.face d with t | j
    · exact mem_range_self t
    · exact absurd (edge_mem_spineEdges.2 (Or.inl (exists_step_of_onCircles hcut hℓ (by omega)
        ((onCircles_pair_iff d).2 (Or.inl ⟨j, hf⟩))))) hd
  nonempty := by
    obtain ⟨d, hd⟩ := hcut.exists_circle_dart j₀ ⟨0, by omega⟩
    exact ⟨_, edge_mem_spineEdges.2 (Or.inl ⟨j₀, _, Or.inl hd⟩)⟩
  joined := by
    set R := fun a b => ∃ d, U.closure.toMap.edge d ∈ spineEdges U φ v A ∧
      U.closure.toMap.vert d = a ∧ U.closure.toMap.vert (U.closure.toMap.flip d) = b
    have hsymm : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨d, hd, e, e'⟩ := h
        exact ih.head ⟨U.closure.toMap.flip d, (U.closure.toMap.edge_flip_eq d).symm ▸ hd, e', by
          rw [U.closure.toMap.flip_flip]; exact e⟩
    have hstep : ∀ {d : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart} {a b},
        d.1 = (a, b) → d.edge ∈ spineEdges U φ v A → R a b := fun {d a b} e hd =>
      ⟨d, hd, congrArg Prod.fst e, congrArg Prod.snd e⟩
    have h0 : 0 < N := by omega
    have hloop : ∀ j (a : Fin N), Relation.ReflTransGen R (φ (finProdFinEquiv (j, ⟨0, h0⟩)))
        (φ (finProdFinEquiv (j, a))) := by
      intro j ⟨a, ha⟩
      induction a with
      | zero => exact .refl
      | succ a ih =>
        obtain ⟨d, hd⟩ := hcut.exists_circle_dart j ⟨a, Nat.lt_of_succ_lt ha⟩
        refine (ih (Nat.lt_of_succ_lt ha)).tail (hstep ?_
          (edge_mem_spineEdges.2 (Or.inl ⟨j, _, Or.inl hd⟩)))
        rw [hd]
        congr 4
        exact Fin.ext (Nat.mod_eq_of_lt ha)
    have harc : ∀ i ∈ A, ∀ a ≤ N, Relation.ReflTransGen R (v i 0) (v i a) := by
      intro i hi a ha
      induction a with
      | zero => exact .refl
      | succ a ih =>
        obtain ⟨d, hd⟩ := hcut.exists_arc_dart i ha
        exact (ih (Nat.le_of_succ_le ha)).tail
          (hstep hd (edge_mem_spineEdges.2 (Or.inr ⟨i, hi, a, ha, Or.inl hd⟩)))
    have hmarks : ∀ j, Relation.ReflTransGen R (φ (finProdFinEquiv (j₀, ⟨0, h0⟩)))
        (φ (finProdFinEquiv (j, ⟨0, h0⟩))) := fun j => by
      induction hconn j with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨i, hi, h | h⟩ := h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h <;> refine ih.trans ?_
        · rw [← hap.start i h0, ← hap.finish i h0]
          exact harc i hi N le_rfl
        · rw [← hap.start i h0, ← hap.finish i h0]
          exact hsymm (harc i hi N le_rfl)
    have hall : ∀ x, OnSpine U.closure.toMap (spineEdges U φ v A) x →
        Relation.ReflTransGen R (φ (finProdFinEquiv (j₀, ⟨0, h0⟩))) x := fun x hx => by
      rcases (onSpine_iff hcut hap hN x).1 hx with ⟨m, rfl⟩ | ⟨i, hi, a, -, ha, rfl⟩
      · obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective m
        exact (hmarks j).trans (hloop j a)
      · exact (hmarks (st i)).trans (hap.start i h0 ▸ harc i hi a ha.le)
    exact fun x y hx hy => (hsymm (hall x hx)).trans (hall y hy)
  card_eq := by
    classical
    -- the vertices
    let fV : Fin (n * N) ⊕ (A × Fin (N - 1)) →
        {x // OnSpine U.closure.toMap (spineEdges U φ v A) x} :=
      Sum.elim (fun m => ⟨φ m, (onSpine_iff hcut hap hN _).2 (Or.inl (mem_range_self m))⟩)
        fun ia => ⟨v ia.1 ((ia.2 : ℕ) + 1), (onSpine_iff hcut hap hN _).2
          (Or.inr ⟨ia.1, ia.1.2, _, Nat.succ_pos _, by omega, rfl⟩)⟩
    have hV : Bijective fV := by
      refine ⟨?_, fun ⟨x, hx⟩ => ?_⟩
      · rintro (m | ⟨i, a⟩) (m' | ⟨i', a'⟩) e <;> replace e := congrArg Subtype.val e <;>
          simp only [fV, Sum.elim_inl, Sum.elim_inr] at e
        · exact congrArg _ (hcut.strictMono.injective e)
        · exact absurd ⟨m, e⟩ (hap.notMem_range _ _ (Nat.succ_pos _) (by omega))
        · exact absurd ⟨m', e.symm⟩ (hap.notMem_range _ _ (Nat.succ_pos _) (by omega))
        · obtain ⟨e1, e2⟩ := hap.eq_of_eq _ _ _ _ (Nat.succ_pos _) (by omega) (by omega) e
          exact congrArg _ (Prod.ext (Subtype.ext e1) (Fin.ext (show (a : ℕ) = a' by omega)))
      · rcases (onSpine_iff hcut hap hN x).1 hx with ⟨m, rfl⟩ | ⟨i, hi, a, ha0, ha, rfl⟩
        · exact ⟨Sum.inl m, rfl⟩
        · refine ⟨Sum.inr (⟨i, hi⟩, ⟨a - 1, by omega⟩), Subtype.ext ?_⟩
          simp [fV, Nat.sub_add_cancel ha0]
    -- the edges
    choose dc hdc using fun ja : Fin n × Fin N => hcut.exists_circle_dart ja.1 ja.2
    choose da hda using fun ia : A × Fin N => hcut.exists_arc_dart ia.1 ia.2.2
    let fE : (Fin n × Fin N) ⊕ (A × Fin N) → spineEdges U φ v A :=
      Sum.elim (fun ja => ⟨(dc ja).edge, edge_mem_spineEdges.2 (Or.inl ⟨_, _, Or.inl (hdc ja)⟩)⟩)
        fun ia => ⟨(da ia).edge,
          edge_mem_spineEdges.2 (Or.inr ⟨_, ia.1.2, _, ia.2.2, Or.inl (hda ia)⟩)⟩
    have hE : Bijective fE := by
      refine ⟨?_, ?_⟩
      · have hends : ∀ {d d' : U.triangulation.complex.toPreAbstractSimplicialComplex.Dart},
            d.edge = d'.edge → d'.1 = d.1 ∨ d'.1 = (d.1.2, d.1.1) := fun {d d'} e =>
          ((Dart.edge_eq_iff d d').1 e).imp (congrArg Subtype.val) (congrArg Subtype.val)
        have hmix : ∀ ja ia, (dc ja).edge ≠ (da ia).edge := fun ja ia e => by
          have hr : v ia.1 (ia.2 : ℕ) ∈ range φ ∧ v ia.1 ((ia.2 : ℕ) + 1) ∈ range φ := by
            have := hends e
            rw [hdc, hda, Prod.ext_iff, Prod.ext_iff] at this
            rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;> rw [h1, h2] <;>
              exact ⟨mem_range_self _, mem_range_self _⟩
          rcases Nat.eq_zero_or_pos (ia.2 : ℕ) with h | h
          · exact hap.notMem_range ia.1 _ (Nat.succ_pos _) (by omega) hr.2
          · exact hap.notMem_range ia.1 _ h ia.2.2 hr.1
        rintro (⟨j, a⟩ | ⟨i, a⟩) (⟨j', a'⟩ | ⟨i', a'⟩) e <;>
          replace e := congrArg Subtype.val e <;> simp only [fE, Sum.elim_inl, Sum.elim_inr] at e
        · have := hends e
          rw [hdc, hdc, Prod.ext_iff, Prod.ext_iff] at this
          simp only [hcut.strictMono.injective.eq_iff, finProdFinEquiv.injective.eq_iff,
            Prod.ext_iff] at this
          rcases this with ⟨⟨rfl, rfl⟩, -⟩ | ⟨⟨rfl, rfl⟩, -, e'⟩
          · rfl
          · have e'' : ((((a : ℕ) + 1) % N) + 1) % N = a := congrArg Fin.val e'
            rw [Nat.mod_add_mod] at e''
            rcases lt_or_ge ((a : ℕ) + 2) N with h | h
            · rw [Nat.mod_eq_of_lt h] at e''
              omega
            · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at e''
              omega
        · exact absurd e (hmix _ _)
        · exact absurd e.symm (hmix _ _)
        · have := hends e
          rw [hda, hda, Prod.ext_iff, Prod.ext_iff] at this
          simp only at this
          -- one end is inside
          have ha := a.2
          have ha' := a'.2
          have hfin : i.1 = i'.1 → (a : ℕ) = a' →
              (Sum.inr (i, a) : (Fin n × Fin N) ⊕ (A × Fin N)) = Sum.inr (i', a') :=
            fun h₁ h₂ => congrArg _ (Prod.ext (Subtype.ext h₁) (Fin.ext h₂))
          rcases Nat.eq_zero_or_pos (a : ℕ) with h0 | h0
          · rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain ⟨e1, e2⟩ := hap.eq_of_eq i.1 i'.1 ((a : ℕ) + 1) ((a' : ℕ) + 1)
                (Nat.succ_pos _) (by omega) (by omega) h2.symm
              exact hfin e1 (by omega)
            · obtain ⟨e1, e2⟩ := hap.eq_of_eq i.1 i'.1 ((a : ℕ) + 1) (a' : ℕ)
                (Nat.succ_pos _) (by omega) (by omega) h1.symm
              have := (hap.eq_of_eq i'.1 i.1 ((a' : ℕ) + 1) (a : ℕ)
                (Nat.succ_pos _) (by omega) (by omega) h2).2
              omega
          · rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain ⟨e1, e2⟩ := hap.eq_of_eq i.1 i'.1 (a : ℕ) (a' : ℕ) h0 ha (by omega) h1.symm
              exact hfin e1 e2
            · obtain ⟨e1, e2⟩ := hap.eq_of_eq i.1 i'.1 (a : ℕ) ((a' : ℕ) + 1) h0 ha (by omega)
                h2.symm
              rcases Nat.eq_zero_or_pos (a' : ℕ) with h0' | h0'
              · have := (hap.eq_of_eq i.1 i'.1 ((a : ℕ) + 1) (a' : ℕ)
                  (Nat.succ_pos _) (by omega) (by omega) h1.symm).2
                omega
              · have := (hap.eq_of_eq i'.1 i.1 (a' : ℕ) ((a : ℕ) + 1) h0' ha' (by omega) h1).2
                omega
      · rintro ⟨e, he⟩
        obtain ⟨d, rfl⟩ := Dart.edge_surjective e
        rcases edge_mem_spineEdges.1 he with ⟨j, a, h⟩ | ⟨i, hi, a, ha, h⟩
        · refine ⟨Sum.inl (j, a), Subtype.ext ((Dart.edge_eq_iff _ _).2 ?_)⟩
          exact h.imp (fun h => Subtype.ext (h.trans (hdc (j, a)).symm))
            fun h => Subtype.ext (h.trans (congrArg Prod.swap (hdc (j, a))).symm)
        · refine ⟨Sum.inr (⟨i, hi⟩, ⟨a, ha⟩), Subtype.ext ((Dart.edge_eq_iff _ _).2 ?_)⟩
          exact h.imp (fun h => Subtype.ext (h.trans (hda (⟨i, hi⟩, ⟨a, ha⟩)).symm))
            fun h => Subtype.ext (h.trans (congrArg Prod.swap (hda (⟨i, hi⟩, ⟨a, ha⟩))).symm)
    have hF : Nat.card {f // f ∉ range
        (Sum.inl : U.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle → _ ⊕ κ)} =
          n := by
      rw [← hκ]
      refine Nat.card_congr (Equiv.ofBijective
        (fun i => ⟨Sum.inr i, by simp⟩ : κ → _)
        ⟨fun i i' e => Sum.inr_injective (congrArg Subtype.val e), ?_⟩).symm
      rintro ⟨t | i, hf⟩
      exacts [absurd (mem_range_self t) hf, ⟨i, rfl⟩]
    rw [← Nat.card_congr (Equiv.ofBijective _ hV), ← Nat.card_congr (Equiv.ofBijective _ hE), hF]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_succ A.card N']
    omega

omit hcut hap hN
include hcut

/-- The point of a vertex on an arc. -/
theorem exists_point_arc (hN0 : 0 < N) (i : Fin k) {a : ℕ} (ha : a ≤ N) :
    ∃ hy, U.triangulation.toHomeomorph ⟨Pi.single (v i a) 1, hy⟩ = γ i (a / N) := by
  have hmem : ∀ x, (Pi.single x 1 : Fin U.triangulation.numVertices → ℝ) ∈
      U.triangulation.complex.stdRealization := fun x =>
    AbstractSimplicialComplex.closedFace_subset_realization _ (U.triangulation.singleton_mem x)
      ⟨single_mem_stdSimplex ℝ x, fun u hu => by simp_all⟩
  refine ⟨hmem _, ?_⟩
  rcases ha.lt_or_eq with h | rfl
  · obtain ⟨-, -, hedge⟩ := hcut.arc i a h
    have := hedge 0 (by simp) (by simpa using hmem (v i a))
    simpa using this
  · obtain ⟨-, -, hedge⟩ := hcut.arc i (a - 1) (by omega)
    rw [Nat.sub_add_cancel hN0] at hedge
    have := hedge 1 (by simp) (by simpa using hmem (v i a))
    simpa [Nat.cast_sub (Nat.one_le_of_lt hN0)] using this

/-- The point of a vertex on a loop. -/
theorem exists_point_circle (j : Fin n) (a : Fin N) :
    ∃ hy, U.triangulation.toHomeomorph ⟨Pi.single (φ (finProdFinEquiv (j, a))) 1, hy⟩ =
      S.outCollar (⟨0, le_rfl⟩, ℓ j ((a : ℕ) / N)) := by
  have hmem : ∀ x, (Pi.single x 1 : Fin U.triangulation.numVertices → ℝ) ∈
      U.triangulation.complex.stdRealization := fun x =>
    AbstractSimplicialComplex.closedFace_subset_realization _ (U.triangulation.singleton_mem x)
      ⟨single_mem_stdSimplex ℝ x, fun u hu => by simp_all⟩
  refine ⟨hmem _, ?_⟩
  obtain ⟨-, -, hedge⟩ := hcut.circle j a a.2
  have := hedge 0 (by simp) (by simpa using hmem _)
  simpa using this

/-- The arcs are apart when their inner points are inner points of the surface and on no other
arc, and their ends are marked points. -/
theorem isApart_of_paths (hN0 : 0 < N) {st en : Fin k → Fin n}
    (hin : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ i t))
    (hinj : ∀ i i', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ i s = γ i' t → i = i' ∧ s = t)
    (hends : ∀ i, γ i 0 = S.outCollar (⟨0, le_rfl⟩, ℓ (st i) 0) ∧
      γ i 1 = S.outCollar (⟨0, le_rfl⟩, ℓ (en i) 0)) :
    IsApart φ v st en := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hIcc : ∀ {a : ℕ}, a ≤ N → (a : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun ha =>
    ⟨by positivity, (div_le_one hN').2 (by exact_mod_cast ha)⟩
  have hIoo : ∀ {a : ℕ}, 0 < a → a < N → (a : ℝ) / N ∈ Ioo (0 : ℝ) 1 := fun h0 ha =>
    ⟨div_pos (by exact_mod_cast h0) hN', (div_lt_one hN').2 (by exact_mod_cast ha)⟩
  have heq : ∀ {x y : Fin U.triangulation.numVertices} {hx hy},
      U.triangulation.toHomeomorph ⟨Pi.single x 1, hx⟩ =
        U.triangulation.toHomeomorph ⟨Pi.single y 1, hy⟩ → x = y := fun {x y _ _} e => by
    by_contra hne
    simpa [hne] using congrFun (congrArg Subtype.val (U.triangulation.toHomeomorph.injective e)) x
  refine ⟨fun i a h0 ha h => ?_, fun i i' a b h0 ha hb h => ?_, fun i h => ?_, fun i h => ?_⟩
  · obtain ⟨m, hm⟩ := h
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective m
    obtain ⟨_, e⟩ := exists_point_arc hcut hN0 i ha.le
    obtain ⟨_, e'⟩ := exists_point_circle hcut j b
    simp only [hm] at e'
    exact not_isInteriorPoint_circlePoint _ (e'.symm.trans e ▸ hin i _ (hIoo h0 ha))
  · obtain ⟨_, e⟩ := exists_point_arc hcut hN0 i ha.le
    obtain ⟨_, e'⟩ := exists_point_arc hcut hN0 i' hb
    simp only [← h] at e'
    obtain ⟨hi, ht⟩ := hinj i i' _ (hIoo h0 ha) _ (hIcc hb) (e.symm.trans e')
    exact ⟨hi, by exact_mod_cast (div_left_inj' hN'.ne').1 ht⟩
  · obtain ⟨_, e⟩ := exists_point_arc hcut hN0 i (Nat.zero_le N)
    obtain ⟨_, e'⟩ := exists_point_circle hcut (st i) ⟨0, h⟩
    rw [Nat.cast_zero, zero_div, (hends i).1] at e
    exact heq (e.trans (by simpa using e'.symm))
  · obtain ⟨_, e⟩ := exists_point_arc hcut hN0 i le_rfl
    obtain ⟨_, e'⟩ := exists_point_circle hcut (en i) ⟨0, h⟩
    rw [div_self hN'.ne', (hends i).2] at e
    exact heq (e.trans (by simpa using e'.symm))

end IsCutThrough

end TuraevViro.Surfaces
