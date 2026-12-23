import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.LowestWeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct

/-!
# Weights next to a wall of the affine Weyl group

A pair `x`, `r x` mirrored in one wall, with a weight `p` on that wall such that no translate of
`x` under the affine Weyl group is nearer to `p`. The images of a pair under the group are pairs,
and the weights of a pair next to a strictly dominant wall weight are strictly dominant.

## Main definitions

* `Canon.CartanDatum.IsWallPair`: the pair, with its wall weight and reflection.

## Main statements

* `Canon.CartanDatum.IsWallPair.exists_translate`
* `Canon.CartanDatum.IsWallPair.apply_eq_of_le`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {l : ℕ}

/-- The affine Weyl group preserves distances. -/
lemma IsFiniteType.weightForm_self_affine_sub (h : D.IsFiniteType)
    {b : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hb : b ∈ D.affineWeylGroup l) (y z : I → ℤ) :
    D.weightForm (b y - b z) (b y - b z) = D.weightForm (y - z) (y - z) := by
  rw [← h.weightForm_self_weylGroup ((D.mem_affineWeylGroup_iff).1 hb).1 (y - z)]
  congr 1 <;> exact (b.toAffineMap.linearMap_vsub y z).symm

/-- A simple reflection brings a weight with a negative coordinate nearer to a strictly dominant
weight. -/
lemma IsFiniteType.weightForm_reflection_sub_lt (h : D.IsFiniteType) {i : I} {y q : I → ℤ}
    (hy : y i < 0) (hq : 0 < q i) :
    D.weightForm (D.weightLattice.reflection i y - q) (D.weightLattice.reflection i y - q) <
      D.weightForm (y - q) (y - q) := by
  have : Nonempty I := ⟨i⟩
  rw [show D.weightLattice.reflection i y - q =
      (y - q) + D.weightLattice.rootHom (single i (-y i)) by
    rw [RootDatum.reflection_apply, RootDatum.rootHom_single]
    simp only [weightLattice, LinearMap.coe_proj, Function.eval]
    module, h.weightForm_self_add_rootHom, add_lt_iff_neg_left]
  refine div_neg_of_neg_of_pos ?_ (Nat.cast_pos.2 D.symmetriserGcd_pos)
  have e : 2 * D.weightPairing (y - q) (single i (-y i)) +
      D.weightPairing (D.weightLattice.rootHom (single i (-y i))) (single i (-y i)) =
        2 * (D.d i : ℤ) * (y i * q i) := by
    simp [weightPairing_single, weightLattice, D.a_self]
    ring
  have hneg : 2 * (D.d i : ℤ) * (y i * q i) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos two_pos (by exact_mod_cast D.d_pos i))
      (mul_neg_of_neg_of_pos hy hq)
  rw [← e] at hneg
  exact_mod_cast hneg

omit [Fintype I] in
/-- The Weyl group takes a positive root to a positive root or to the negative of one. -/
lemma IsFiniteType.mem_positiveRoots_or_neg (h : D.IsFiniteType)
    {g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} (hg : g ∈ D.weylGroup) {β : I →₀ ℤ}
    (hβ : β ∈ D.positiveRoots) : g β ∈ D.positiveRoots ∨ -g β ∈ D.positiveRoots := by
  obtain ⟨⟨u, hu, i, rfl⟩, -⟩ := hβ
  rcases h.nonneg_or_nonpos (mul_mem hg hu) i with hp | hn
  · exact Or.inl ⟨⟨g * u, mul_mem hg hu, i, rfl⟩, hp⟩
  · exact Or.inr ⟨⟨g * u * D.simpleReflection i,
      mul_mem (mul_mem hg hu) (Subgroup.subset_closure ⟨i, rfl⟩), i, by
        rw [LinearEquiv.mul_apply, simpleReflection_single_self, map_neg, LinearEquiv.mul_apply]⟩,
      neg_nonneg.2 hn⟩

/-- A weight `x` next to the strictly dominant weight `p` on a wall, with the mirror image `r x`
below it, such that `x` and `r x` alone are nearest to `p` in the orbit of `x` and both move with
`p`. The weights are shifted by `ρ`. -/
structure IsWallPair (D : CartanDatum I) (l : ℕ) (x p : I → ℤ)
    (r : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) : Prop where
  /-- The reflection is in the affine Weyl group. -/
  mem : r ∈ D.affineWeylGroup l
  /-- The reflection is odd. -/
  det_linear : (LinearEquiv.det r.linear : ℤ) = -1
  /-- The wall weight is fixed. -/
  apply_eq : r p = p
  /-- The wall weight is strictly dominant. -/
  pos : ∀ i, 0 < p i
  /-- The mirror image is below, in the direction of a root. -/
  exists_sub_eq : ∃ (m : ℤ) (β : I →₀ ℤ), 0 < m ∧ β ∈ D.positiveRoots ∧
    x - r x = m • D.weightLattice.rootHom β
  /-- No translate of `x` is nearer to `p`. -/
  le_dist : ∀ b ∈ D.affineWeylGroup l,
    D.weightForm (x - p) (x - p) ≤ D.weightForm (b x - p) (b x - p)
  /-- The nearest translates are the two weights of the pair. -/
  eq_or_eq : ∀ b ∈ D.affineWeylGroup l,
    D.weightForm (b x - p) (b x - p) = D.weightForm (x - p) (x - p) → b x = x ∨ b x = r x
  /-- An element moving the pair into itself fixes `p`. -/
  apply_eq_of_apply : ∀ b ∈ D.affineWeylGroup l, b x = x ∨ b x = r x → b p = p

namespace IsWallPair

variable {x p : I → ℤ} {r : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)}

/-- The mirror image is strictly below `x`. -/
lemma exists_eq_add_rootHom (hx : D.IsWallPair l x p r) :
    ∃ η : I →₀ ℤ, 0 ≤ η ∧ η ≠ 0 ∧ x = r x + D.weightLattice.rootHom η := by
  obtain ⟨m, β, hm, hβ, e⟩ := hx.exists_sub_eq
  refine ⟨m • β, ?_, smul_ne_zero hm.ne' fun h0 => ?_, by rw [map_zsmul, ← e]; abel⟩
  · exact smul_nonneg hm.le hβ.2
  · obtain ⟨⟨g, -, i, hg⟩, -⟩ := hβ
    rw [h0, LinearEquiv.map_eq_zero_iff, single_eq_zero] at hg
    exact one_ne_zero hg

variable (h : D.IsFiniteType)
include h

/-- The mirror image differs from `x`. -/
lemma apply_ne (hx : D.IsWallPair l x p r) : r x ≠ x := fun e => by
  obtain ⟨η, -, hne, e'⟩ := hx.exists_eq_add_rootHom
  rw [e, left_eq_add] at e'
  exact hne (h.rootHom_injective (e'.trans (map_zero _).symm))

/-- The reflection exchanges the two weights. -/
lemma apply_apply (hx : D.IsWallPair l x p r) : r (r x) = x := by
  have e : D.weightForm (r (r x) - p) (r (r x) - p) = D.weightForm (x - p) (x - p) := by
    conv_lhs => rw [← hx.apply_eq, h.weightForm_self_affine_sub hx.mem, ← hx.apply_eq,
      h.weightForm_self_affine_sub hx.mem]
  refine (hx.eq_or_eq (r * r) (mul_mem hx.mem hx.mem) e).resolve_right fun e' => ?_
  exact hx.apply_ne h (r.injective e')

/-- Both weights of a pair are equally far from the wall weight. -/
lemma weightForm_sub_eq (hx : D.IsWallPair l x p r) {y : I → ℤ} (hy : y = x ∨ y = r x) :
    D.weightForm (y - p) (y - p) = D.weightForm (x - p) (x - p) := by
  rcases hy with rfl | rfl
  · rfl
  · conv_lhs => rw [← hx.apply_eq, h.weightForm_self_affine_sub hx.mem]

/-- The product vanishes at the wall weight. -/
lemma weylProduct_eq_zero {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
    (hx : D.IsWallPair (orderOf ζ) x p r) : D.weylProduct ζ p = 0 := by
  have e := h.weylProduct_affineWeylGroup (ζ := ζ) hx.mem p
  rw [hx.apply_eq, hx.det_linear, Int.cast_neg, Int.cast_one, neg_one_mul] at e
  exact CharZero.eq_neg_self_iff.1 e

/-- Both weights of a pair are strictly dominant. -/
lemma pos_of_eq (hx : D.IsWallPair l x p r) {y : I → ℤ} (hy : y = x ∨ y = r x) (i : I) :
    0 < y i := by
  obtain ⟨g, hg, hgy⟩ : ∃ g ∈ D.affineWeylGroup l, g x = y := by
    rcases hy with rfl | rfl
    exacts [⟨1, one_mem _, rfl⟩, ⟨r, hx.mem, rfl⟩]
  have hdist := hx.weightForm_sub_eq h hy
  set s := (D.weightLattice.reflection i).toAffineEquiv
  have hs : s ∈ D.affineWeylGroup l :=
    D.toAffineEquiv_mem_affineWeylGroup (Subgroup.subset_closure ⟨i, rfl⟩)
  rcases lt_trichotomy (y i) 0 with hneg | hzero | hpos
  · have h1 := hx.le_dist (s * g) (mul_mem hs hg)
    rw [AffineEquiv.coe_mul, Function.comp_apply, hgy] at h1
    exact absurd (h1.trans_lt (h.weightForm_reflection_sub_lt hneg (hx.pos i)))
      (not_lt.2 hdist.le)
  · -- the conjugate of the reflection fixes `x`, so the reflection fixes `p`
    have hsy : s y = y := by
      show D.weightLattice.reflection i y = y
      rw [RootDatum.reflection_apply, show D.weightLattice.coroot i y = 0 from hzero, zero_smul,
        sub_zero]
    have hgp : g p = p := hx.apply_eq_of_apply g hg (hgy ▸ hy)
    have hfix : (g⁻¹ * s * g) x = x := by
      show g.symm (s (g x)) = x
      rw [hgy, hsy, ← hgy, AffineEquiv.symm_apply_apply]
    have h1 := hx.apply_eq_of_apply _ (mul_mem (mul_mem (inv_mem hg) hs) hg) (Or.inl hfix)
    have h2 : s p = p := by
      have h3 : g.symm (s (g p)) = p := h1
      rwa [hgp, AffineEquiv.symm_apply_eq, hgp] at h3
    have h4 : D.weightLattice.reflection i p i = p i := congrFun h2 i
    rw [RootDatum.reflection_apply] at h4
    have := hx.pos i
    simp [weightLattice, D.a_self] at h4
    omega
  · exact hpos

/-- A translate of the wall weight as near to a weight of the pair as `p` is `p` itself. -/
lemma apply_eq_of_le (hx : D.IsWallPair l x p r) {y : I → ℤ} (hy : y = x ∨ y = r x)
    {c : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hc : c ∈ D.affineWeylGroup l)
    (hle : D.weightForm (y - c p) (y - c p) ≤ D.weightForm (x - p) (x - p)) : c p = p := by
  obtain ⟨g, hg, hgy, hgp⟩ : ∃ g ∈ D.affineWeylGroup l, g x = y ∧ g p = p := by
    rcases hy with rfl | rfl
    exacts [⟨1, one_mem _, rfl, rfl⟩, ⟨r, hx.mem, rfl, hx.apply_eq⟩]
  set b := c⁻¹ * g with hb
  have hbm : b ∈ D.affineWeylGroup l := mul_mem (inv_mem hc) hg
  have hd : D.weightForm (b x - p) (b x - p) = D.weightForm (y - c p) (y - c p) := by
    rw [← h.weightForm_self_affine_sub hc (b x) p]
    show D.weightForm (c (c.symm (g x)) - c p) (c (c.symm (g x)) - c p) = _
    rw [AffineEquiv.apply_symm_apply, hgy]
  have hbp := hx.apply_eq_of_apply b hbm
    (hx.eq_or_eq b hbm (le_antisymm (hd.trans_le hle) (hx.le_dist b hbm)))
  have e : c.symm (g p) = p := hbp
  rw [hgp, AffineEquiv.symm_apply_eq] at e
  exact e.symm

/-- A strictly dominant translate of the wall weight is the wall weight of a translated pair. -/
lemma exists_translate (hx : D.IsWallPair l x p r) {b : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)}
    (hb : b ∈ D.affineWeylGroup l) (hpos : ∀ i, 0 < b p i) :
    ∃ x', (x' = b x ∨ x' = b (r x)) ∧ D.IsWallPair l x' (b p) (b * r * b⁻¹) := by
  have hr' : b * r * b⁻¹ ∈ D.affineWeylGroup l := mul_mem (mul_mem hb hx.mem) (inv_mem hb)
  have happ : ∀ z, (b * r * b⁻¹) (b z) = b (r z) := fun z => by
    show b (r (b.symm (b z))) = b (r z)
    rw [AffineEquiv.symm_apply_apply]
  have hdet : (LinearEquiv.det (b * r * b⁻¹).linear : ℤ) = -1 := by
    rw [show (b * r * b⁻¹).linear = b.linear * r.linear * b.linear⁻¹ from rfl, map_mul, map_mul,
      map_inv, mul_comm, inv_mul_cancel_left, hx.det_linear]
  -- every clause but the direction holds at both weights of the pair
  have key : ∀ y g, g ∈ D.affineWeylGroup l → g x = y → g p = p → (y = x ∨ y = r x) →
      (∀ c ∈ D.affineWeylGroup l, D.weightForm (b y - b p) (b y - b p) ≤
        D.weightForm (c (b y) - b p) (c (b y) - b p)) ∧
      (∀ c ∈ D.affineWeylGroup l, D.weightForm (c (b y) - b p) (c (b y) - b p) =
        D.weightForm (b y - b p) (b y - b p) → c (b y) = b y ∨ c (b y) = (b * r * b⁻¹) (b y)) ∧
      (∀ c ∈ D.affineWeylGroup l, c (b y) = b y ∨ c (b y) = (b * r * b⁻¹) (b y) →
        c (b p) = b p) := by
    intro y g hg hgy hgp hy
    have hdist : D.weightForm (y - p) (y - p) = D.weightForm (x - p) (x - p) := by
      conv_lhs => rw [← hgy, ← hgp, h.weightForm_self_affine_sub hg]
    have hpull : ∀ c, ∀ hc : c ∈ D.affineWeylGroup l, b⁻¹ * c * b * g ∈ D.affineWeylGroup l ∧
        b ((b⁻¹ * c * b * g) x) = c (b y) := fun c hc =>
      ⟨mul_mem (mul_mem (mul_mem (inv_mem hb) hc) hb) hg, by
        show b (b.symm (c (b (g x)))) = _
        rw [AffineEquiv.apply_symm_apply, hgy]⟩
    have hpair : ∀ z, z = x ∨ z = r x → b z = b y ∨ b z = (b * r * b⁻¹) (b y) := by
      intro z hz
      rw [happ]
      rcases hz with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [hx.apply_apply h]
    have hfix : ∀ c ∈ D.affineWeylGroup l, c (b y) = b x ∨ c (b y) = b (r x) →
        c (b p) = b p := by
      intro c hc hcy
      obtain ⟨hm, he⟩ := hpull c hc
      have h1 := hx.apply_eq_of_apply _ hm (hcy.imp (fun e => b.injective (he.trans e))
        fun e => b.injective (he.trans e))
      have h2 : b.symm (c (b (g p))) = p := h1
      rwa [hgp, AffineEquiv.symm_apply_eq] at h2
    refine ⟨fun c hc => ?_, fun c hc e => ?_, fun c hc e => hfix c hc ?_⟩
    · rw [← (hpull c hc).2, h.weightForm_self_affine_sub hb, h.weightForm_self_affine_sub hb, hdist]
      exact hx.le_dist _ (hpull c hc).1
    · obtain ⟨hm, he⟩ := hpull c hc
      rw [← he, h.weightForm_self_affine_sub hb, h.weightForm_self_affine_sub hb, hdist] at e
      rw [← he]
      exact hpair _ (hx.eq_or_eq _ hm e)
    · rcases e with e | e
      · exact hy.imp (fun h' => by rw [e, h']) fun h' => by rw [e, h']
      · rw [happ] at e
        rcases hy with rfl | rfl
        · exact Or.inr e
        · exact Or.inl (e.trans (by rw [hx.apply_apply h]))
  obtain ⟨m, β, hm, hβ, e⟩ := hx.exists_sub_eq
  have hlin := ((D.mem_affineWeylGroup_iff).1 hb).1
  obtain ⟨g', hg', hroot⟩ := D.weightLattice.exists_mem_weylGroup_rootHom hlin
  have hdiff : b x - b (r x) = m • D.weightLattice.rootHom (g' β) := by
    rw [show b x - b (r x) = b.linear (x - r x) from (b.toAffineMap.linearMap_vsub x (r x)).symm, e,
      map_zsmul,
      hroot]
  have hrp : (b * r * b⁻¹) (b p) = b p := by rw [happ, hx.apply_eq]
  rcases h.mem_positiveRoots_or_neg hg' hβ with hpos' | hneg'
  · obtain ⟨h1, h2, h3⟩ := key x 1 (one_mem _) rfl rfl (Or.inl rfl)
    exact ⟨b x, Or.inl rfl, hr', hdet, hrp, hpos,
      ⟨m, g' β, hm, hpos', by rw [happ]; exact hdiff⟩, h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := key (r x) r hx.mem rfl hx.apply_eq (Or.inr rfl)
    refine ⟨b (r x), Or.inr rfl, hr', hdet, hrp, hpos, ⟨m, -g' β, hm, hneg', ?_⟩, h1, h2, h3⟩
    rw [happ, hx.apply_apply h, map_neg, smul_neg, ← hdiff, neg_sub]

end IsWallPair

end Canon.CartanDatum

end
