import Canon.Topology.Knot.Braid.MappingClass
import Mathlib.Topology.Homeomorph.Lemmas

open Set Topology

noncomputable section

namespace Braid

variable {P : Finset Disc}

/-- The identity of `H(D, P)` is isotopic to the identity relative to `P ∪ ∂D`, by the constant
isotopy.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem isotopicRel_one : IsotopicRel P 1 :=
  ⟨ContinuousMap.Homotopy.refl _, fun _ => (Homeomorph.refl Disc).isHomeomorph,
    fun _ _ _ => rfl⟩

/-- The product of two members of `H(D, P)` isotopic to the identity relative to `P ∪ ∂D` is
again such a member: the isotopy of `f * g` composes the two isotopies stage by stage.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem IsotopicRel.mul {f g : discHomeo P} (hf : IsotopicRel P f) (hg : IsotopicRel P g) :
    IsotopicRel P (f * g) := by
  obtain ⟨H, hH, hHP⟩ := hf
  obtain ⟨G, hG, hGP⟩ := hg
  refine ⟨{ toFun := fun p => H (p.1, G p)
            continuous_toFun := H.continuous.comp (continuous_fst.prodMk G.continuous)
            map_zero_left := fun x => by rw [G.apply_zero, H.apply_zero]; rfl
            map_one_left := fun x => by rw [G.apply_one, H.apply_one]; rfl },
    fun t => (hH t).comp (hG t), fun t z hz => ?_⟩
  change H (t, G (t, z)) = z
  rw [hGP t z hz, hHP t z hz]

/-- The inverse of a member of `H(D, P)` isotopic to the identity relative to `P ∪ ∂D` is again
such a member: the isotopy inverts each stage, and `(t, x) ↦ (t, H(t, x))` is a continuous
bijection of the compact space `I × D` onto the Hausdorff space `I × D`, so the inverse stages
depend continuously on `(t, x)`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem IsotopicRel.inv {h : discHomeo P} (hh : IsotopicRel P h) : IsotopicRel P h⁻¹ := by
  obtain ⟨H, hH, hHP⟩ := hh
  let Φ : unitInterval × Disc → unitInterval × Disc := fun p => (p.1, H p)
  have hΦb : Function.Bijective Φ := by
    constructor
    · rintro ⟨s, x⟩ ⟨t, y⟩ hxy
      obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
      exact Prod.ext rfl ((hH s).injective hxy)
    · rintro ⟨t, y⟩
      obtain ⟨x, hx⟩ := (hH t).surjective y
      exact ⟨(t, x), Prod.ext rfl hx⟩
  let e : unitInterval × Disc ≃ₜ unitInterval × Disc :=
    IsHomeomorph.homeomorph Φ (isHomeomorph_iff_continuous_bijective.2
      ⟨continuous_fst.prodMk H.continuous, hΦb⟩)
  have he : ∀ t x, e.symm (t, x) = (t, ((hH t).homeomorph _).symm x) := fun t x =>
    e.symm_apply_eq.2 (Prod.ext rfl (((hH t).homeomorph _).apply_symm_apply x).symm)
  refine ⟨{ toFun := fun p => (e.symm p).2
            continuous_toFun := continuous_snd.comp e.symm.continuous
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }, fun t => ?_, fun t z hz => ?_⟩
  · have h0 : e.symm (0, x) = (0, x) :=
      e.symm_apply_eq.2 (Prod.ext rfl (H.apply_zero x).symm)
    change (e.symm (0, x)).2 = x
    rw [h0]
  · have h1 : e.symm (1, x) = (1, (h : Disc ≃ₜ Disc).symm x) := by
      refine e.symm_apply_eq.2 (Prod.ext rfl ?_)
      change x = H (1, (h : Disc ≃ₜ Disc).symm x)
      rw [H.apply_one]
      exact ((h : Disc ≃ₜ Disc).apply_symm_apply x).symm
    change (e.symm (1, x)).2 = (h : Disc ≃ₜ Disc).symm x
    rw [h1]
  · have hfun : (fun x => (e.symm (t, x)).2) = ((hH t).homeomorph _).symm :=
      funext fun x => by rw [he]
    change IsHomeomorph fun x => (e.symm (t, x)).2
    rw [hfun]
    exact Homeomorph.isHomeomorph _
  · change (e.symm (t, z)).2 = z
    rw [he, Homeomorph.symm_apply_eq]
    exact (hHP t z hz).symm

/-- A member of `H(D, P)` maps each point of `P` into `P`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem discHomeo_apply_mem (h : discHomeo P) {z : Disc} (hz : z ∈ P) :
    (h : Disc ≃ₜ Disc) z ∈ P :=
  Finset.mem_coe.1 (h.2.1 ▸ mem_image_of_mem (h : Disc ≃ₜ Disc) (Finset.mem_coe.2 hz))

/-- The conjugate `k f k⁻¹` of a member `f` of `H(D, P)` isotopic to the identity relative to
`P ∪ ∂D`, by any member `k` of `H(D, P)`, is again such a member: conjugate each stage of the
isotopy by `k`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem IsotopicRel.conj (k : discHomeo P) {f : discHomeo P} (hf : IsotopicRel P f) :
    IsotopicRel P (k * f * k⁻¹) := by
  obtain ⟨H, hH, hHP⟩ := hf
  have hk : ∀ z : Disc, (z ∈ P ∨ ‖(z : ℂ)‖ = 1) →
      ((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc) z ∈ P ∨
        ‖(((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc) z : ℂ)‖ = 1 := by
    rintro z (hz | hz)
    · exact Or.inl (discHomeo_apply_mem _ hz)
    · exact Or.inr (by rw [(k⁻¹ : discHomeo P).2.2 z hz]; exact hz)
  refine ⟨{ toFun := fun p =>
              (k : Disc ≃ₜ Disc) (H (p.1, ((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc) p.2))
            continuous_toFun := (k : Disc ≃ₜ Disc).continuous.comp (H.continuous.comp
              (continuous_fst.prodMk
                (((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc).continuous.comp continuous_snd)))
            map_zero_left := fun x => by
              rw [H.apply_zero]
              exact (k : Disc ≃ₜ Disc).apply_symm_apply x
            map_one_left := fun x => by rw [H.apply_one]; rfl },
    fun t => (k : Disc ≃ₜ Disc).isHomeomorph.comp
      ((hH t).comp ((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc).isHomeomorph), fun t z hz => ?_⟩
  change (k : Disc ≃ₜ Disc) (H (t, ((k⁻¹ : discHomeo P) : Disc ≃ₜ Disc) z)) = z
  rw [hHP t _ (hk z hz)]
  exact (k : Disc ≃ₜ Disc).apply_symm_apply z

/-- Bigelow's group `I(D, P)`: the members of `H(D, P)` that are isotopic to the identity
relative to `P ∪ ∂D`, as a subgroup of `H(D, P)`. The print calls this set ⸢the group⸣; here the
identity, products and inverses are proved to lie in it. As in `Braid.discHomeo`, `D` is the
closed unit disc and `P` is any finite set of points of `D` (the print: `n` points of the
interior of an oriented disc; the orientation is not used).
See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def isotopyRel (P : Finset Disc) : Subgroup (discHomeo P) where
  carrier := {h | IsotopicRel P h}
  one_mem' := isotopicRel_one
  mul_mem' := IsotopicRel.mul
  inv_mem' := IsotopicRel.inv

/-- Membership in `I(D, P)` is isotopy to the identity relative to `P ∪ ∂D`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem mem_isotopyRel {h : discHomeo P} : h ∈ isotopyRel P ↔ IsotopicRel P h :=
  Iff.rfl

/-- `I(D, P)` is a normal subgroup of `H(D, P)`, so that `H(D, P) / I(D, P)` is a group.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
instance isotopyRel_normal (P : Finset Disc) : (isotopyRel P).Normal :=
  ⟨fun _ hf k => IsotopicRel.conj k hf⟩

/-- The normal closure of the set of members isotopic to the identity, by which the standing
`Braid.DiscMappingClass` is formed, is `I(D, P)` itself.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem normalClosure_isotopicRel (P : Finset Disc) :
    Subgroup.normalClosure {h : discHomeo P | IsotopicRel P h} = isotopyRel P :=
  Subgroup.normalClosure_eq_self (isotopyRel P)

/-- The standing quotient `Braid.DiscMappingClass P` is Bigelow's braid group
`H(D, P) / I(D, P)`: the identity of `H(D, P)` passes to the isomorphism of the quotient by the
normal closure of the isotopic members with the quotient by `I(D, P)`.
See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
def DiscMappingClass.quotientEquiv (P : Finset Disc) :
    DiscMappingClass P ≃* discHomeo P ⧸ isotopyRel P :=
  QuotientGroup.quotientMulEquivOfEq (normalClosure_isotopicRel P)

/-- `quotientEquiv` sends the class of `h` to the class of `h`.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
@[simp]
theorem DiscMappingClass.quotientEquiv_mk (h : discHomeo P) :
    DiscMappingClass.quotientEquiv P (QuotientGroup.mk h) = QuotientGroup.mk h :=
  rfl

/-- The class of `h` in the braid group is trivial exactly when `h` is isotopic to the identity
relative to `P ∪ ∂D`: the normal closure adds no member.

See more: Bigelow, Braid groups are linear, §1.1, pdf p. 1.
Catalogue: qt-def-braid-group. -/
theorem DiscMappingClass.mk_eq_one_iff (h : discHomeo P) :
    (QuotientGroup.mk h : DiscMappingClass P) = 1 ↔ IsotopicRel P h := by
  rw [QuotientGroup.eq_one_iff, normalClosure_isotopicRel, mem_isotopyRel]

end Braid
