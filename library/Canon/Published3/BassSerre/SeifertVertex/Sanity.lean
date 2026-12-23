/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Malnormal
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Squares
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Torsion
import Canon.Lemmas.Links3.BassSerre.StarEdges
import Canon.Lemmas.Links3.Seifert.BorderedGroupIso
import Canon.Published3.BassSerre.SeifertVertex
import Canon.Published3.Seifert.BorderedGroup.Sanity
import Canon.Published3.Seifert.OrbifoldEulerCharacteristic.Sanity

/-!
# Tests for Seifert vertices

* Example: a Seifert fibre space with boundary over a hyperbolic orbifold.  Non-example: a vertex
  with a commutative group.
* The regular fibre has infinite order and fixes all edges at the vertex.  It commutes with each
  element of the vertex group or is inverted by it.
* The vertex group has no torsion, and not even the squares of its elements commute.
* The edge groups at the vertex are free abelian of rank two, and any two of them meet in powers of
  the fibre.
-/

namespace Published3.BassSerre.SeifertVertexSanity

open MulAction Seifert Seifert.BorderedGroup

/-- Example.  A Seifert fibre space with boundary over a hyperbolic orbifold, with collars cut off
along its boundary tori: the tree is a star, with one edge for each coset of a subgroup of a
boundary torus. -/
theorem isSeifertVertex_star {o : Bool} {g n r : ℕ} {p : Fin r → ℕ × ℤ} (hn : 0 < n)
    (hg : o = false → 0 < g) (hχ : IsHyperbolicOrbifold o g n fun i => (p i).1)
    (hp : ∀ i, 2 ≤ (p i).1 ∧ IsCoprime ((p i).1 : ℤ) (p i).2) :
    IsSeifertVertex (SimpleGraph.starGraph
        (none : Option (Σ j : Fin n, BorderedGroup o g n p ⧸ boundarySubgroup j))) none
      (fibre : BorderedGroup o g n p) :=
  ⟨o, g, n, r, p, starStabilizerEquiv _ _, starEquiv _, hn.ne', fun h => (hg h).ne', hχ,
    fun i => ⟨⟨(hp i).1⟩, (hp i).2⟩, rfl, smul_eq_iff_smul_starEquiv_eq⟩

/-- An element fixes the coset of `y` exactly when its conjugate by `y` lies in the subgroup. -/
theorem smul_mk_eq_iff {o : Bool} {g n r : ℕ} {p : Fin r → ℕ × ℤ} {x y : BorderedGroup o g n p}
    {i : Fin n} : x • (⟨i, y⟩ : Σ j : Fin n, BorderedGroup o g n p ⧸ boundarySubgroup j) = ⟨i, y⟩ ↔
      y⁻¹ * x * y ∈ boundarySubgroup i := by
  have h : x • (⟨i, y⟩ : Σ j : Fin n, BorderedGroup o g n p ⧸ boundarySubgroup j) = ⟨i, y⟩ ↔
      ((x * y : BorderedGroup o g n p) : BorderedGroup o g n p ⧸ boundarySubgroup i) = y :=
    ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2, fun h => Sigma.ext rfl (heq_of_eq h)⟩
  rw [h, QuotientGroup.eq, ← inv_mem_iff, mul_inv_rev, inv_inv, mul_assoc]

/-- The piece is none of those over a disc, an annulus or a Möbius band that the proofs on
geometrisation exclude. -/
theorem isLarge {o : Bool} {g n r : ℕ} {α : Fin r → ℕ} (hn : n ≠ 0) (hg : o = false → g ≠ 0)
    (hχ : IsHyperbolicOrbifold o g n α) (hα : ∀ i, (α i).AtLeastTwo) :
    LowDimensionalTopology.SeifertBordered.IsLarge o g n α := by
  replace hn := Nat.pos_of_ne_zero hn
  replace hg := fun h => Nat.pos_of_ne_zero (hg h)
  replace hα := fun i => (hα i).prop
  have h := mt (OrbifoldEulerCharacteristicSanity.not_isHyperbolicOrbifold_iff hn hα hg).2
    (not_not.2 hχ)
  refine ⟨hn, hα, hg, fun ho h1 => ?_, fun ho h0 => ?_, fun ho h0 h1 h2 => ?_⟩
  · by_contra h3
    exact h (.inr (.inr (.inr ⟨ho, h1, by omega, by omega⟩)))
  · by_contra h3
    obtain h3 | h3 : n = 1 ∧ r ≤ 1 ∨ n = 2 ∧ r = 0 := by omega
    exacts [h (.inl ⟨ho, h0, h3⟩), h (.inr (.inr (.inl ⟨ho, h0, h3⟩)))]
  · by_contra! h3
    exact h (.inr (.inl ⟨ho, h0, h1, h2, fun i => by have := hα i; have := h3 i; omega⟩))

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V} {v : V} {t : G}

/-- The vertex has an edge. -/
theorem exists_adj (h : IsSeifertVertex T v t) : ∃ a, T.Adj v a := by
  obtain ⟨o, g, n, r, p, e, c, hn, -⟩ := h
  exact ⟨_, (c.symm ⟨⟨0, Nat.pos_of_ne_zero hn⟩, (1 : BorderedGroup o g n p)⟩).2⟩

/-- The regular fibre fixes every edge at the vertex. -/
theorem smul_eq_self (h : IsSeifertVertex T v t) {a : V} (ha : T.Adj v a) : t • a = a := by
  obtain ⟨o, g, n, r, p, e, c, -, -, -, -, rfl, hc⟩ := h
  refine (hc (e.symm fibre) ⟨a, ha⟩ ⟨a, ha⟩).2 ?_
  rw [e.apply_symm_apply]
  obtain ⟨j, x⟩ := c ⟨a, ha⟩
  induction x using QuotientGroup.induction_on with | _ x
  rw [smul_mk_eq_iff, BorderedGroupSanity.conj_fibre]
  exact zpow_mem (Subgroup.subset_closure (.inr rfl)) _

/-- The regular fibre has infinite order. -/
theorem zpow_ne_one (h : IsSeifertVertex T v t) {m : ℤ} (hm : m ≠ 0) : t ^ m ≠ 1 := by
  obtain ⟨o, g, n, r, p, e, -, hn, -, -, hp, rfl, -⟩ := h
  obtain ⟨E, hE, -⟩ := exists_borderedGroup_mulEquiv o g n p
  refine fun h => hm (LowDimensionalTopology.SeifertBordered.fibre_zpow_eq_one
    (fun i => have := (hp i).1; NeZero.ne _) (Nat.pos_of_ne_zero hn)
    (E.injective (e.symm.injective (Subtype.ext ?_))))
  rw [map_zpow, hE, map_one, map_zpow, map_one]
  exact h

/-- The group of an edge at the vertex is free abelian of rank two. -/
theorem nonempty_edge_mulEquiv (h : IsSeifertVertex T v t) {a : V} (ha : T.Adj v a) :
    Nonempty (↥(stabilizer G v ⊓ stabilizer G a) ≃* Multiplicative (Fin 2 → ℤ)) := by
  obtain ⟨o, g, n, r, p, e, c, hn, hg, hχ, hp, -, hc⟩ := h
  have hL := isLarge hn hg hχ fun i => (hp i).1
  obtain ⟨⟨i, y⟩, hy⟩ : ∃ y, c ⟨a, ha⟩ = y := ⟨_, rfl⟩
  induction y using QuotientGroup.induction_on with | _ y
  have hinj : Function.Injective (boundaryHom i : _ →* BorderedGroup o g n p) := by
    obtain ⟨E, hE, hE'⟩ := exists_borderedGroup_mulEquiv o g n p
    refine (injective_iff_map_eq_one _).2 fun w hw => ?_
    have h := LowDimensionalTopology.SeifertBordered.periph_fibre_zpow_eq_one
      (fun i => have := (hp i).1; NeZero.ne _) (.inr hL) (j := i) (p := w.toAdd 0)
      (q := w.toAdd 1) (E.injective (by
        rw [map_mul, map_zpow, map_zpow, hE, hE', map_one]
        exact hw))
    refine Multiplicative.toAdd.injective (funext fun k => ?_)
    fin_cases k
    exacts [h.1, h.2]
  let f : Multiplicative (Fin 2 → ℤ) →* G := (stabilizer G v).subtype.comp
    (e.symm.toMonoidHom.comp ((MulAut.conj y).toMonoidHom.comp (boundaryHom i)))
  have hf : Function.Injective f := Subtype.val_injective.comp
    (e.symm.injective.comp ((MulAut.conj y).injective.comp hinj))
  have hr : f.range = stabilizer G v ⊓ stabilizer G a := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨(e.symm _).2, (hc (e.symm _) ⟨a, ha⟩ ⟨a, ha⟩).2 ?_⟩
      rw [hy, e.apply_symm_apply, smul_mk_eq_iff, ← BorderedGroupSanity.range_boundaryHom]
      exact ⟨w, by simp [mul_assoc]⟩
    · rintro ⟨hv, hx⟩
      have h := (hc ⟨x, hv⟩ ⟨a, ha⟩ ⟨a, ha⟩).1 hx
      rw [hy, smul_mk_eq_iff, ← BorderedGroupSanity.range_boundaryHom] at h
      obtain ⟨w, hw⟩ := h
      have h : e.symm (y * boundaryHom i w * y⁻¹) = ⟨x, hv⟩ := e.symm_apply_eq.2 (by
        rw [hw]
        group)
      exact ⟨w, congrArg Subtype.val h⟩
  exact ⟨(MulEquiv.subgroupCongr hr.symm).trans (MonoidHom.ofInjective hf).symm⟩

/-- An element of the vertex group commutes with the regular fibre or inverts it. -/
theorem conj_eq_or (h : IsSeifertVertex T v t) {k : G} (hk : k • v = v) :
    k⁻¹ * t * k = t ∨ k⁻¹ * t * k = t⁻¹ := by
  obtain ⟨o, g, n, r, p, e, c, -, -, -, -, rfl, -⟩ := h
  have h := congrArg (fun x => (e.symm x : G)) (BorderedGroupSanity.conj_fibre p (e ⟨k, hk⟩))
  rcases Int.units_eq_one_or (orientationCharacter p (e ⟨k, hk⟩)) with h1 | h1 <;>
    simp [h1] at h
  exacts [.inl h, .inr h]

/-- The vertex group has no torsion. -/
theorem eq_one_of_isOfFinOrder (h : IsSeifertVertex T v t) {k : stabilizer G v}
    (hk : IsOfFinOrder k) : k = 1 := by
  obtain ⟨o, g, n, r, p, e, -, hn, -, -, hp, -⟩ := h
  obtain ⟨E, -⟩ := exists_borderedGroup_mulEquiv o g n p
  have h := LowDimensionalTopology.SeifertBordered.eq_one_of_isOfFinOrder (Nat.pos_of_ne_zero hn)
    (fun i => have := (hp i).1; NeZero.ne _) (fun i => (hp i).2)
    ((E.symm.toMonoidHom.comp e.toMonoidHom).isOfFinOrder hk)
  exact e.map_eq_one_iff.1 (E.symm.map_eq_one_iff.1 h)

/-- The squares of two elements of the vertex group do not commute; so the piece is no solid torus,
no thickened torus and no interval bundle over the Klein bottle. -/
theorem exists_sq_mul_sq_ne (h : IsSeifertVertex T v t) :
    ∃ x y : stabilizer G v, x ^ 2 * y ^ 2 ≠ y ^ 2 * x ^ 2 := by
  obtain ⟨o, g, n, r, p, e, -, hn, hg, hχ, hp, -⟩ := h
  obtain ⟨E, -⟩ := exists_borderedGroup_mulEquiv o g n p
  obtain ⟨x, y, hxy⟩ := (isLarge hn hg hχ fun i => (hp i).1).exists_not_commute_sq
    (β := fun i => (p i).2)
  refine ⟨e.symm (E x), e.symm (E y), fun h => hxy ?_⟩
  rw [Commute, SemiconjBy]
  simpa only [← map_pow, ← map_mul, e.symm.injective.eq_iff, E.injective.eq_iff, pow_two] using h

/-- An element of the vertex group that fixes two edges at the vertex is a power of the regular
fibre. -/
theorem mem_zpowers (h : IsSeifertVertex T v t) {a b : V} (ha : T.Adj v a) (hb : T.Adj v b)
    (hab : a ≠ b) {k : G} (hv : k • v = v) (hka : k • a = a) (hkb : k • b = b) :
    k ∈ Subgroup.zpowers t := by
  obtain ⟨o, g, n, r, p, e, c, hn, hg, hχ, hp, rfl, hc⟩ := h
  obtain ⟨E, hE, hE'⟩ := exists_borderedGroup_mulEquiv o g n p
  have hmap : ∀ i, (LowDimensionalTopology.SeifertBordered.peripheralSubgroup i).map E.toMonoidHom =
      boundarySubgroup i := fun i => by
    rw [LowDimensionalTopology.SeifertBordered.peripheralSubgroup, MonoidHom.map_closure, Set.image_pair]
    exact congrArg₂ (fun x y => Subgroup.closure {x, y}) (hE' i) hE
  have hka := (hc ⟨k, hv⟩ ⟨a, ha⟩ ⟨a, ha⟩).1 hka
  have hkb := (hc ⟨k, hv⟩ ⟨b, hb⟩ ⟨b, hb⟩).1 hkb
  have hab : c ⟨a, ha⟩ ≠ c ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val (c.injective h))
  generalize c ⟨a, ha⟩ = a at hka hab
  generalize c ⟨b, hb⟩ = b at hkb hab
  obtain ⟨i, y⟩ := a
  obtain ⟨j, z⟩ := b
  induction y using QuotientGroup.induction_on with | _ y
  induction z using QuotientGroup.induction_on with | _ z
  rw [smul_mk_eq_iff, ← hmap] at hka hkb
  have hy := Subgroup.mem_map_equiv.1 hka
  have hz := Subgroup.mem_map_equiv.1 hkb
  obtain ⟨m, q, hm⟩ := LowDimensionalTopology.SeifertBordered.mem_peripheralSubgroup.1 hy
  by_cases hm0 : m = 0
  · have h1 : fibre ^ q = y⁻¹ * e ⟨k, hv⟩ * y := by
      have h := congrArg E hm
      rwa [hm0, zpow_zero, one_mul, map_zpow, hE, E.apply_symm_apply] at h
    have h2 : e ⟨k, hv⟩ = fibre ^ ((orientationCharacter p y⁻¹ : ℤ) * q) := by
      rw [zpow_mul, ← BorderedGroupSanity.conj_fibre, inv_inv, conj_zpow, h1]
      group
    have h3 := congrArg Subtype.val (e.symm_apply_eq.2 h2.symm)
    rw [map_zpow, Subgroup.coe_zpow] at h3
    exact ⟨_, h3⟩
  · have h := LowDimensionalTopology.SeifertBordered.eq_and_mem_of_conj_periph
      (isLarge hn hg hχ fun i => (hp i).1) (k := j) (b := E.symm (z⁻¹ * y)) hm0 (by
        rw [hm, ← map_inv, ← map_mul, ← map_mul]
        convert hz using 2
        group)
    obtain ⟨rfl, h⟩ := h
    refine absurd (congrArg (Sigma.mk i) (QuotientGroup.eq.2 ?_)) hab
    rw [← inv_mem_iff, mul_inv_rev, inv_inv, ← hmap]
    exact Subgroup.mem_map_equiv.2 h

/-- A vertex whose group is commutative, such as that of a thickened torus, is no Seifert vertex. -/
theorem not_isSeifertVertex_of_comm {G V : Type*} [CommGroup G] [MulAction G V]
    (T : SimpleGraph V) (v : V) (t : G) : ¬ IsSeifertVertex T v t := fun h =>
  let ⟨x, y, hxy⟩ := exists_sq_mul_sq_ne h
  hxy (mul_comm (x ^ 2) (y ^ 2))

end Published3.BassSerre.SeifertVertexSanity
