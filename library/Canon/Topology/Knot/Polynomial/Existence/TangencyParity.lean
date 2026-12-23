import Canon.Topology.Knot.Polynomial.Existence.Disc
import Canon.Topology.Knot.Polynomial.Existence.TangencyLayered

open Set

namespace Khovanov
namespace PlaneDiagram.TangencyArcs

variable {D : PlaneDiagram} {D₁ : PlaneDiagram}
variable {K : Set (ℝ × ℝ)}

/-- If an isotopy moves nothing outside the cylinder over the interior of `K`, then the only point
which its end map can send to a point over the rim of `K` is that point itself. -/
theorem eq_of_frontier
    {Ψ : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ)}
    (hΨ : ∀ τ p, p.1 ∉ interior K → Ψ τ p = p) {y z : (ℝ × ℝ) × ℝ}
    (hpq : Ψ 1 y = z) (hq : z.1 ∈ frontier K) : y = z := by
  have fixed : Ψ 1 z = z := hΨ 1 z (Set.disjoint_right.1 disjoint_interior_frontier hq)
  apply (Ψ 1).injective
  calc
    Ψ 1 y = z := hpq
    _ = Ψ 1 z := fixed.symm

/-- A component of the link is traversed injectively by its parameter as long as the parameter
stays in an interval shorter than a full period. -/
theorem eq_of_toFun_eq
    {c : Fin D₁.n} {l r x y : ℝ} (hlr : r < l + 1)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r)
    (hxy : D₁.toFun c x = D₁.toFun c y) : x = y := by
  rcases D₁.eq _ _ _ _ hxy with ⟨-, k, hk⟩
  have above : (k : ℝ) < 1 := by linarith [hx.1, hx.2, hy.1, hy.2]
  have below : (-1 : ℝ) < k := by linarith [hx.1, hx.2, hy.1, hy.2]
  have above' : k < 1 := by exact_mod_cast above
  have below' : -1 < k := by exact_mod_cast below
  obtain rfl : k = 0 := by omega
  simp only [Int.cast_zero] at hk
  linarith

/-- Four arcs of the disc attached to a tangency move. Two of them are the arcs of the second
diagram: they are transverse, no end of one is an end of the other, their crossings are the pairs
of parameters lying over a common point of the plane, and the sign of a crossing is the planar
sign computed with the first arc on top. The remaining two are the arcs of the first diagram,
which are disjoint and share their ends with the former. -/
theorem disc_arcs
    {γ : Fin 2 → Fin D₁.n} {l r : Fin 2 → ℝ}
    (harc : ∀ k, l k < r k ∧ r k < l k + 1 ∧
      (D₁.toFun (γ k) (l k)).1 ∈ frontier K ∧ (D₁.toFun (γ k) (r k)).1 ∈ frontier K ∧
      ∀ x ∈ Ioo (l k) (r k), (D₁.toFun (γ k) x).1 ∈ interior K)
    (hap : ∀ x ∈ Icc (l 0) (r 0), ∀ y ∈ Icc (l 1) (r 1),
      D₁.toFun (γ 0) x ≠ D₁.toFun (γ 1) y)
    (hcarry : ∃ (Ψ : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
      (γ' : Fin 2 → Fin D.n) (l' r' : Fin 2 → ℝ) (σ : Fin 2 → ℝ ≃ₜ ℝ),
      Continuous (fun z : unitInterval × ((ℝ × ℝ) × ℝ) => Ψ z.1 z.2) ∧
      Ψ 0 = Homeomorph.refl _ ∧
      (∀ τ z, z.1 ∉ interior K → Ψ τ z = z) ∧
      Disjoint ((fun x => (D.toFun (γ' 0) x).1) '' Icc (l' 0) (r' 0))
        ((fun x => (D.toFun (γ' 1) x).1) '' Icc (l' 1) (r' 1)) ∧
      ∀ k, (l' k < r' k ∧
        InjOn (fun x => (D.toFun (γ' k) x).1) (Icc (l' k) (r' k)) ∧
        ∀ x ∈ Ioo (l' k) (r' k), (D.toFun (γ' k) x).1 ∈ interior K) ∧
        StrictMono (σ k) ∧ l k = σ k (l' k) ∧ r k = σ k (r' k) ∧
        ∀ x, Ψ 1 (D.toFun (γ' k) x) = D₁.toFun (γ k) (σ k x)) :
    ∃ X Y X' Y' : A3.Arc K,
      (∀ x y, (x, y) ∈ A3.cross X Y ↔
        x ∈ Icc (l 0) (r 0) ∧ y ∈ Icc (l 1) (r 1) ∧
        (D₁.toFun (γ 0) x).1 = (D₁.toFun (γ 1) y).1) ∧
      (∀ x y, A3.sgn X Y (x, y) = (D₁.crossingSign (γ 0) x (γ 1) y : ℤ)) ∧
      A3.Transverse X Y ∧ A3.EndsApart X Y ∧
      X.SameEnds X' ∧ Y.SameEnds Y' ∧ Disjoint X'.trace Y'.trace := by
  obtain ⟨Ψ, γ', l', r', σ, -, -, hfix, hdisj, hk⟩ := hcarry
  -- Ends lie over the rim, so they are the same before and after the isotopy.
  have left : ∀ k, D.toFun (γ' k) (l' k) = D₁.toFun (γ k) (l k) := fun k =>
    eq_of_frontier hfix
      (((hk k).2.2.2.2 (l' k)).trans (congrArg (D₁.toFun (γ k)) (hk k).2.2.1.symm))
      (harc k).2.2.1
  have right : ∀ k, D.toFun (γ' k) (r' k) = D₁.toFun (γ k) (r k) := fun k =>
    eq_of_frontier hfix
      (((hk k).2.2.2.2 (r' k)).trans (congrArg (D₁.toFun (γ k)) (hk k).2.2.2.1.symm))
      (harc k).2.2.2.1
  have leftRim : ∀ k, (D.toFun (γ' k) (l' k)).1 ∈ frontier K := by
    intro k
    rw [left k]
    exact (harc k).2.2.1
  have rightRim : ∀ k, (D.toFun (γ' k) (r' k)).1 ∈ frontier K := by
    intro k
    rw [right k]
    exact (harc k).2.2.2.1
  let S : Fin 2 → A3.Arc K := fun k =>
    { f := fun x => (D₁.toFun (γ k) x).1, a := l k, b := r k, lt := (harc k).1,
      smooth := (D₁.smooth (γ k)).fst.of_le (by simp),
      start := (harc k).2.2.1, stop := (harc k).2.2.2.1, inside := (harc k).2.2.2.2 }
  let S' : Fin 2 → A3.Arc K := fun k =>
    { f := fun x => (D.toFun (γ' k) x).1, a := l' k, b := r' k, lt := (hk k).1.1,
      smooth := (D.smooth (γ' k)).fst.of_le (by simp),
      start := leftRim k, stop := rightRim k, inside := (hk k).1.2.2 }
  have same : ∀ k, (S k).SameEnds (S' k) := fun k =>
    ⟨congrArg Prod.fst (left k).symm, congrArg Prod.fst (right k).symm⟩
  have apart : Disjoint (S' 0).trace (S' 1).trace := hdisj
  have ends : ∀ k, ({(S k).src, (S k).tgt} : Set (ℝ × ℝ)) ⊆ (S' k).trace := by
    intro k
    refine Set.pair_subset_iff.2 ⟨?_, ?_⟩
    · exact ⟨l' k, left_mem_Icc.2 (hk k).1.1.le, congrArg Prod.fst (left k)⟩
    · exact ⟨r' k, right_mem_Icc.2 (hk k).1.1.le, congrArg Prod.fst (right k)⟩
  have meets : ∀ x y, (x, y) ∈ A3.cross (S 0) (S 1) ↔
      x ∈ Icc (l 0) (r 0) ∧ y ∈ Icc (l 1) (r 1) ∧
      (D₁.toFun (γ 0) x).1 = (D₁.toFun (γ 1) y).1 := fun _ _ => Iff.rfl
  refine ⟨S 0, S 1, S' 0, S' 1, meets, fun _ _ => rfl, ?_,
    apart.mono (ends 0) (ends 1), same 0, same 1, apart⟩
  rintro ⟨x, y⟩ hxy
  have m := (meets x y).1 hxy
  exact D₁.transverse (γ 0) (γ 1) x y m.2.2 (hap x m.1 y m.2.1)

/-- Two crossing pairs of the arcs which lie over the same point of the plane are equal, because
the diagram has no triple points. -/
theorem pair_eq_of_over
    {γ : Fin 2 → Fin D₁.n} {l r : Fin 2 → ℝ} (hlr : ∀ k, r k < l k + 1)
    (hap : ∀ x ∈ Icc (l 0) (r 0), ∀ y ∈ Icc (l 1) (r 1),
      D₁.toFun (γ 0) x ≠ D₁.toFun (γ 1) y)
    {p q p' q' : ℝ}
    (hp : p ∈ Icc (l 0) (r 0)) (hq : q ∈ Icc (l 1) (r 1))
    (hpq : (D₁.toFun (γ 0) p).1 = (D₁.toFun (γ 1) q).1)
    (hp' : p' ∈ Icc (l 0) (r 0)) (hq' : q' ∈ Icc (l 1) (r 1))
    (hpq' : (D₁.toFun (γ 0) p').1 = (D₁.toFun (γ 1) q').1)
    (hpp : (D₁.toFun (γ 0) p).1 = (D₁.toFun (γ 0) p').1) :
    (p, q) = (p', q') := by
  have hqq : (D₁.toFun (γ 1) q).1 = (D₁.toFun (γ 1) q').1 :=
    calc
      (D₁.toFun (γ 1) q).1 = (D₁.toFun (γ 0) p).1 := hpq.symm
      _ = (D₁.toFun (γ 0) p').1 := hpp
      _ = (D₁.toFun (γ 1) q').1 := hpq'
  have first : D₁.toFun (γ 0) p = D₁.toFun (γ 0) p' := by
    obtain g | g | g := D₁.no_triple (γ 0) (γ 0) (γ 1) p p' q hpp hpq
    · exact g
    · exact absurd g (hap p hp q hq)
    · exact absurd g (hap p' hp' q hq)
  have second : D₁.toFun (γ 1) q = D₁.toFun (γ 1) q' := by
    obtain g | g | g := D₁.no_triple (γ 1) (γ 1) (γ 0) q q' p hqq hpq.symm
    · exact g
    · exact absurd g.symm (hap p hp q hq)
    · exact absurd g.symm (hap p hp q' hq')
  exact congrArg₂ Prod.mk (eq_of_toFun_eq (hlr 0) hp hp' first)
    (eq_of_toFun_eq (hlr 1) hq hq' second)

/-- A point of the plane shared by the two arcs is a crossing of the diagram inside `K`. -/
theorem mem_crossings_of_over
    {γ : Fin 2 → Fin D₁.n} {l r : Fin 2 → ℝ}
    (hU : D₁.image ∩ K =
      ⋃ k, (fun x => (D₁.toFun (γ k) x).1) '' Icc (l k) (r k))
    (hap : ∀ x ∈ Icc (l 0) (r 0), ∀ y ∈ Icc (l 1) (r 1),
      D₁.toFun (γ 0) x ≠ D₁.toFun (γ 1) y)
    {p q : ℝ}
    (hp : p ∈ Icc (l 0) (r 0)) (hq : q ∈ Icc (l 1) (r 1))
    (hpq : (D₁.toFun (γ 0) p).1 = (D₁.toFun (γ 1) q).1) :
    (D₁.toFun (γ 0) p).1 ∈ D₁.crossings ∩ K := by
  have drawn : (D₁.toFun (γ 0) p).1 ∈ D₁.image ∩ K := by
    rw [hU]
    exact mem_iUnion.2 ⟨0, p, hp, rfl⟩
  exact ⟨⟨γ 0, γ 1, p, q, rfl, hpq.symm, hap p hp q hq⟩, drawn.2⟩

/-- In a set with two elements, every element is one of any two given distinct ones. -/
theorem eq_or_eq_of_ncard_two
    {T : Set (ℝ × ℝ)} (card : T.ncard = 2) {p q w : ℝ × ℝ}
    (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) (hw : w ∈ T) :
    w = p ∨ w = q := by
  have finite : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have full : ({p, q} : Set (ℝ × ℝ)) = T :=
    Set.eq_of_subset_of_ncard_le (Set.pair_subset_iff.2 ⟨hp, hq⟩)
      (card.trans (Set.ncard_pair hpq).symm).le finite
  rwa [← full, mem_insert_iff, mem_singleton_iff] at hw

/-- In a tangency move, the arcs of the second diagram cross over at least two points of the
plane. Connectedness of the picture in `K` gives a first crossing pair, and a lone pair is ruled
out by counting crossings in the disc. -/
theorem exists_two_pairs
    (move : D.IsTangencyMove K D₁)
    {γ : Fin 2 → Fin D₁.n} {l r : Fin 2 → ℝ} {X Y X' Y' : A3.Arc K}
    (harc : ∀ k, l k < r k ∧ r k < l k + 1 ∧
      (D₁.toFun (γ k) (l k)).1 ∈ frontier K ∧ (D₁.toFun (γ k) (r k)).1 ∈ frontier K ∧
      ∀ x ∈ Ioo (l k) (r k), (D₁.toFun (γ k) x).1 ∈ interior K)
    (hU : D₁.image ∩ K =
      ⋃ k, (fun x => (D₁.toFun (γ k) x).1) '' Icc (l k) (r k))
    (hap : ∀ x ∈ Icc (l 0) (r 0), ∀ y ∈ Icc (l 1) (r 1),
      D₁.toFun (γ 0) x ≠ D₁.toFun (γ 1) y)
    (meets : ∀ x y, (x, y) ∈ A3.cross X Y ↔
      x ∈ Icc (l 0) (r 0) ∧ y ∈ Icc (l 1) (r 1) ∧
      (D₁.toFun (γ 0) x).1 = (D₁.toFun (γ 1) y).1)
    (trans : A3.Transverse X Y) (ends : A3.EndsApart X Y)
    (hX : X.SameEnds X') (hY : Y.SameEnds Y')
    (apart : Disjoint X'.trace Y'.trace) :
    ∃ p q p' q', (p, q) ∈ A3.cross X Y ∧ (p', q') ∈ A3.cross X Y ∧
      (p, q) ≠ (p', q') ∧ (D₁.toFun (γ 0) p).1 ≠ (D₁.toFun (γ 0) p').1 := by
  have some_pair : (A3.cross X Y).Nonempty := by
    obtain ⟨_, _, p, hp, q, hq, g | g⟩ :=
      exists_crossing_between (fun k => (harc k).1.le) hU hap move.2.2.2.2.2.2.1
    · exact ⟨(p, q), (meets p q).2 ⟨hp, hq, g.1.trans g.2.1.symm⟩⟩
    · exact ⟨(p, q), (meets p q).2 ⟨hp, hq, g.2.1.trans g.1.symm⟩⟩
  have many : (A3.cross X Y).Nontrivial := by
    refine some_pair.exists_eq_singleton_or_nontrivial.resolve_left ?_
    rintro ⟨w, hw⟩
    exact A3.not_single_of_disjoint move.1 trans ends hX hY apart hw
  obtain ⟨⟨p, q⟩, m, ⟨p', q'⟩, m', distinct⟩ := many
  refine ⟨p, q, p', q', m, m', distinct, fun hpp => distinct ?_⟩
  have g := (meets p q).1 m
  have g' := (meets p' q').1 m'
  exact pair_eq_of_over (fun k => (harc k).2.1) hap g.1 g.2.1 g.2.2 g'.1 g'.2.1 g'.2.2 hpp

/-- The tangency lemma, step one: every crossing in `K` of the second diagram of a tangency move
is a crossing of one of its two arcs with the other. What is required of the arcs is that they run
inside `K` from rim to rim, take less than a period, cover the picture in `K`, do not meet in
`ℝ³`, and are carried by the isotopy from two arcs of the first diagram with disjoint
projections. -/
theorem crossings_between
    (move : D.IsTangencyMove K D₁)
    {γ : Fin 2 → Fin D₁.n} {l r : Fin 2 → ℝ}
    (harc : ∀ k, l k < r k ∧ r k < l k + 1 ∧
      (D₁.toFun (γ k) (l k)).1 ∈ frontier K ∧ (D₁.toFun (γ k) (r k)).1 ∈ frontier K ∧
      ∀ x ∈ Ioo (l k) (r k), (D₁.toFun (γ k) x).1 ∈ interior K)
    (hU : D₁.image ∩ K =
      ⋃ k, (fun x => (D₁.toFun (γ k) x).1) '' Icc (l k) (r k))
    (hap : ∀ x ∈ Icc (l 0) (r 0), ∀ y ∈ Icc (l 1) (r 1),
      D₁.toFun (γ 0) x ≠ D₁.toFun (γ 1) y)
    (hcarry : ∃ (Ψ : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
      (γ' : Fin 2 → Fin D.n) (l' r' : Fin 2 → ℝ) (σ : Fin 2 → ℝ ≃ₜ ℝ),
      Continuous (fun z : unitInterval × ((ℝ × ℝ) × ℝ) => Ψ z.1 z.2) ∧
      Ψ 0 = Homeomorph.refl _ ∧
      (∀ τ z, z.1 ∉ interior K → Ψ τ z = z) ∧
      Disjoint ((fun x => (D.toFun (γ' 0) x).1) '' Icc (l' 0) (r' 0))
        ((fun x => (D.toFun (γ' 1) x).1) '' Icc (l' 1) (r' 1)) ∧
      ∀ k, (l' k < r' k ∧
        InjOn (fun x => (D.toFun (γ' k) x).1) (Icc (l' k) (r' k)) ∧
        ∀ x ∈ Ioo (l' k) (r' k), (D.toFun (γ' k) x).1 ∈ interior K) ∧
        StrictMono (σ k) ∧ l k = σ k (l' k) ∧ r k = σ k (r' k) ∧
        ∀ x, Ψ 1 (D.toFun (γ' k) x) = D₁.toFun (γ k) (σ k x)) :
    ∀ w ∈ D₁.crossings ∩ K, ∃ x ∈ Icc (l 0) (r 0), ∃ y ∈ Icc (l 1) (r 1),
      (D₁.toFun (γ 0) x).1 = w ∧ (D₁.toFun (γ 1) y).1 = w := by
  obtain ⟨X, Y, X', Y', meets, -, trans, ends, hX, hY, apart⟩ := disc_arcs harc hap hcarry
  obtain ⟨p, q, p', q', m, m', -, distinct⟩ :=
    exists_two_pairs move harc hU hap meets trans ends hX hY apart
  have g := (meets p q).1 m
  have g' := (meets p' q').1 m'
  intro w hw
  have either := eq_or_eq_of_ncard_two move.2.2.2.2.2.1
    (mem_crossings_of_over hU hap g.1 g.2.1 g.2.2)
    (mem_crossings_of_over hU hap g'.1 g'.2.1 g'.2.2) distinct hw
  rcases either with hwp | hwp
  · exact ⟨p, g.1, q, g.2.1, hwp.symm, g.2.2.symm.trans hwp.symm⟩
  · exact ⟨p', g'.1, q', g'.2.1, hwp.symm, g'.2.2.symm.trans hwp.symm⟩

/-- What remains of the tangency lemma after its first two steps. If one of the two arcs given by
`exists_arcs` is the over branch at every crossing in `K`, then the second diagram of the move has
two layers in `K`, each a single arc. -/
theorem exists_hasLayersIn_of_sameOver
    (move : D.IsTangencyMove K D₁)
    (sameOver : ∀ (γ : Fin 2 → Fin D₁.n) (l r : Fin 2 → ℝ),
      (∀ k, l k < r k ∧ r k < l k + 1 ∧
        (D₁.toFun (γ k) (l k)).1 ∈ frontier K ∧ (D₁.toFun (γ k) (r k)).1 ∈ frontier K ∧
        ∀ x ∈ Ioo (l k) (r k), (D₁.toFun (γ k) x).1 ∈ interior K) →
      D₁.image ∩ K =
        ⋃ k, (fun x => (D₁.toFun (γ k) x).1) '' Icc (l k) (r k) →
      (∀ x ∈ Icc (l 0) (r 0), ∀ y ∈ Icc (l 1) (r 1),
        D₁.toFun (γ 0) x ≠ D₁.toFun (γ 1) y) →
      (∀ d y, (D₁.toFun d y).1 ∈ K →
        ∃ k, ∃ x ∈ Icc (l k) (r k), D₁.toFun (γ k) x = D₁.toFun d y) →
      (∃ (Ψ : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
        (γ' : Fin 2 → Fin D.n) (l' r' : Fin 2 → ℝ) (σ : Fin 2 → ℝ ≃ₜ ℝ),
        Continuous (fun z : unitInterval × ((ℝ × ℝ) × ℝ) => Ψ z.1 z.2) ∧
        Ψ 0 = Homeomorph.refl _ ∧
        (∀ τ z, z.1 ∉ interior K → Ψ τ z = z) ∧
        Disjoint ((fun x => (D.toFun (γ' 0) x).1) '' Icc (l' 0) (r' 0))
          ((fun x => (D.toFun (γ' 1) x).1) '' Icc (l' 1) (r' 1)) ∧
        ∀ k, (l' k < r' k ∧
          InjOn (fun x => (D.toFun (γ' k) x).1) (Icc (l' k) (r' k)) ∧
          ∀ x ∈ Ioo (l' k) (r' k), (D.toFun (γ' k) x).1 ∈ interior K) ∧
          StrictMono (σ k) ∧ l k = σ k (l' k) ∧ r k = σ k (r' k) ∧
          ∀ x, Ψ 1 (D.toFun (γ' k) x) = D₁.toFun (γ k) (σ k x)) →
      ∃ k m : Fin 2, m ≠ k ∧ ∀ w ∈ D₁.crossings ∩ K,
        ∃ x ∈ Icc (l k) (r k), ∃ y ∈ Icc (l m) (r m),
          D₁.IsCrossing w (γ k) x (γ m) y) :
    ∃ γ l r, D₁.HasLayersIn (m := 2) K γ l r := by
  apply exists_hasLayersIn_of_between move
  intro γ l r harc hU hap cover hcarry
  constructor
  · exact crossings_between move harc hU hap hcarry
  · exact sameOver γ l r harc hU hap cover hcarry

/-- Exchanging the two branches of a crossing changes its sign. -/
theorem crossingSign_swap
    (k : Fin D₁.n) (x : ℝ) (m : Fin D₁.n) (y : ℝ) :
    D₁.crossingSign m y k x = -D₁.crossingSign k x m y := by
  unfold crossingSign
  rw [← Left.sign_neg]
  congr 1
  ring

/-- Step three, phrased with signs. Let two distinct crossings of the arcs of the second diagram of a
tangency move be given, each with the sign that puts its over branch first. These signs are
opposite exactly when one and the same arc is on top at both crossings. Indeed, the planar signs,
which always put the first arc first, are opposite by the count in the disc. -/
theorem sameOver_iff_sign_opposite
    (move : D.IsTangencyMove K D₁)
    {γ : Fin 2 → Fin D₁.n} {l r : Fin 2 → ℝ}
    (harc : ∀ k, l k < r k ∧ r k < l k + 1 ∧
      (D₁.toFun (γ k) (l k)).1 ∈ frontier K ∧ (D₁.toFun (γ k) (r k)).1 ∈ frontier K ∧
      ∀ x ∈ Ioo (l k) (r k), (D₁.toFun (γ k) x).1 ∈ interior K)
    (hU : D₁.image ∩ K =
      ⋃ k, (fun x => (D₁.toFun (γ k) x).1) '' Icc (l k) (r k))
    (hap : ∀ x ∈ Icc (l 0) (r 0), ∀ y ∈ Icc (l 1) (r 1),
      D₁.toFun (γ 0) x ≠ D₁.toFun (γ 1) y)
    (hcarry : ∃ (Ψ : unitInterval → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ))
      (γ' : Fin 2 → Fin D.n) (l' r' : Fin 2 → ℝ) (σ : Fin 2 → ℝ ≃ₜ ℝ),
      Continuous (fun z : unitInterval × ((ℝ × ℝ) × ℝ) => Ψ z.1 z.2) ∧
      Ψ 0 = Homeomorph.refl _ ∧
      (∀ τ z, z.1 ∉ interior K → Ψ τ z = z) ∧
      Disjoint ((fun x => (D.toFun (γ' 0) x).1) '' Icc (l' 0) (r' 0))
        ((fun x => (D.toFun (γ' 1) x).1) '' Icc (l' 1) (r' 1)) ∧
      ∀ k, (l' k < r' k ∧
        InjOn (fun x => (D.toFun (γ' k) x).1) (Icc (l' k) (r' k)) ∧
        ∀ x ∈ Ioo (l' k) (r' k), (D.toFun (γ' k) x).1 ∈ interior K) ∧
        StrictMono (σ k) ∧ l k = σ k (l' k) ∧ r k = σ k (r' k) ∧
        ∀ x, Ψ 1 (D.toFun (γ' k) x) = D₁.toFun (γ k) (σ k x))
    {p q p' q' : ℝ}
    (hp : p ∈ Icc (l 0) (r 0)) (hq : q ∈ Icc (l 1) (r 1))
    (hpq : (D₁.toFun (γ 0) p).1 = (D₁.toFun (γ 1) q).1)
    (hp' : p' ∈ Icc (l 0) (r 0)) (hq' : q' ∈ Icc (l 1) (r 1))
    (hpq' : (D₁.toFun (γ 0) p').1 = (D₁.toFun (γ 1) q').1)
    (distinct : (p, q) ≠ (p', q')) :
    ((D₁.toFun (γ 1) q).2 < (D₁.toFun (γ 0) p).2
        ↔ (D₁.toFun (γ 1) q').2 < (D₁.toFun (γ 0) p').2)
      ↔ (if (D₁.toFun (γ 1) q).2 < (D₁.toFun (γ 0) p).2
          then D₁.crossingSign (γ 0) p (γ 1) q
          else D₁.crossingSign (γ 1) q (γ 0) p)
        = -(if (D₁.toFun (γ 1) q').2 < (D₁.toFun (γ 0) p').2
          then D₁.crossingSign (γ 0) p' (γ 1) q'
          else D₁.crossingSign (γ 1) q' (γ 0) p') := by
  -- Transversality keeps the first planar sign away from zero.
  have nonzero : D₁.crossingSign (γ 0) p (γ 1) q ≠ 0 := by
    intro zero
    unfold crossingSign at zero
    exact absurd (sign_eq_zero_iff.1 zero) (D₁.transverse (γ 0) (γ 1) p q hpq (hap p hp q hq))
  -- The two arcs bound a lens, whose corners have opposite planar signs.
  have opposite :
      D₁.crossingSign (γ 0) p' (γ 1) q' = -D₁.crossingSign (γ 0) p (γ 1) q := by
    rcases disc_arcs harc hap hcarry with
      ⟨X, Y, X', Y', meets, planar, trans, ends, hX, hY, apart⟩
    have period : ∀ k, r k < l k + 1 := fun k => (harc k).2.1
    have places : (D₁.toFun (γ 0) p).1 ≠ (D₁.toFun (γ 0) p').1 :=
      mt (pair_eq_of_over period hap hp hq hpq hp' hq' hpq') distinct
    have corners : A3.cross X Y = {(p, q), (p', q')} := by
      refine Set.Subset.antisymm ?_
        (Set.pair_subset_iff.2 ⟨(meets p q).2 ⟨hp, hq, hpq⟩, (meets p' q').2 ⟨hp', hq', hpq'⟩⟩)
      rintro ⟨x, y⟩ m
      have g := (meets x y).1 m
      have either := eq_or_eq_of_ncard_two move.2.2.2.2.2.1
        (mem_crossings_of_over hU hap hp hq hpq)
        (mem_crossings_of_over hU hap hp' hq' hpq') places
        (mem_crossings_of_over hU hap g.1 g.2.1 g.2.2)
      rcases either with hw | hw
      · exact Set.mem_insert_iff.2 (Or.inl
          (pair_eq_of_over period hap g.1 g.2.1 g.2.2 hp hq hpq hw))
      · exact Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2
          (pair_eq_of_over period hap g.1 g.2.1 g.2.2 hp' hq' hpq' hw)))
    have lens := A3.lens_of_disjoint move.1 trans ends hX hY apart distinct corners
    rw [planar p q, planar p' q'] at lens
    generalize D₁.crossingSign (γ 0) p (γ 1) q = δ at lens nonzero ⊢
    generalize D₁.crossingSign (γ 0) p' (γ 1) q' = δ' at lens ⊢
    cases δ
    all_goals cases δ'
    all_goals
      first
        | exact absurd rfl nonzero
        | decide
        | exact absurd lens (by decide)
  -- Only one nonzero sign is left, to be checked for each order of the heights.
  rw [crossingSign_swap (γ 0) p (γ 1) q, crossingSign_swap (γ 0) p' (γ 1) q', opposite]
  generalize D₁.crossingSign (γ 0) p (γ 1) q = δ at nonzero ⊢
  obtain upper | upper := Classical.em ((D₁.toFun (γ 1) q).2 < (D₁.toFun (γ 0) p).2)
  all_goals
    obtain upper' | upper' := Classical.em ((D₁.toFun (γ 1) q').2 < (D₁.toFun (γ 0) p').2)
  all_goals simp only [upper, upper', if_true, if_false]
  all_goals cases δ
  all_goals
    first
      | exact absurd rfl nonzero
      | decide

end PlaneDiagram.TangencyArcs
end Khovanov
