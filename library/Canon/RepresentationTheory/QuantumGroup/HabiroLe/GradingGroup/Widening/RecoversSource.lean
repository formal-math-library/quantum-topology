import Canon.RepresentationTheory.QuantumGroup.HabiroLe.GradingGroup.Sanity

open scoped commutatorElement
open Set QuantumGroup QuantumGroup.GradingGroup
noncomputable section
namespace QuantumGroup.GradingGroupSanity
variable {ι : Type*} (A : Matrix ι ι ℤ)

/-- `N ⊆ G^ev`: the tensorand `G^ev` of the source contains `N`, as `G` does.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.1, unnumbered, pdf p. 68.
Catalogue: qt-def-tensor-product-over-n-of-two-copies-of-g. -/
theorem centralSubgroup_le_evenSubgroup : centralSubgroup A ≤ evenSubgroup A :=
  Subgroup.zpowers_le.2 (Subgroup.subset_closure (mem_insert _ _))

/-- The source's identification `H₁ ⊗ H₂ = H₁ ⊗_N H₂`: for subgroups `H₁, H₂` containing `N`
(in the source the tensorands are `G` and `G^ev`), the map `x ⊗ y ↦ x ⊗ y` from
`(H₁ × H₂)/((v̇x, y) ∼ (x, v̇y))` is an isomorphism onto `tensorSubgroup A H₁ H₂ ⊂ G ⊗ G`.
The hypotheses `N ⊆ H₁` and `N ⊆ H₂` come from the source, whose tensorands are `G` and `G^ev`.
Without them the source's quotient is not formed, though `tensorSubgroup` is still the image
of `H₁ × H₂`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.1.1, unnumbered,
pdf p. 68.
Catalogue: qt-def-tensor-product-over-n-of-two-copies-of-g. -/
theorem tensorSubgroup_mulEquiv (H₁ H₂ : Subgroup (GradingGroup A))
    (h₁ : centralSubgroup A ≤ H₁) (h₂ : centralSubgroup A ≤ H₂) :
    ∃ e : ((H₁ × H₂) ⧸ Subgroup.normalClosure
        {((⟨vDot A, h₁ (Subgroup.mem_zpowers _)⟩ : H₁),
          (⟨(vDot A)⁻¹, h₂ (inv_mem (Subgroup.mem_zpowers _))⟩ : H₂))}) ≃*
        tensorSubgroup A H₁ H₂,
      ∀ (x : H₁) (y : H₂), (e (QuotientGroup.mk (x, y)) : Tensor A) = tmul A x y := by
  let c : GradingGroup A × GradingGroup A := (vDot A, (vDot A)⁻¹)
  let c' : H₁ × H₂ := (⟨vDot A, h₁ (Subgroup.mem_zpowers _)⟩,
    ⟨(vDot A)⁻¹, h₂ (inv_mem (Subgroup.mem_zpowers _))⟩)
  let j : H₁ × H₂ →* GradingGroup A × GradingGroup A := H₁.subtype.prodMap H₂.subtype
  let f : H₁ × H₂ →* Tensor A := (QuotientGroup.mk' _).comp j
  have hj : Function.Injective j := fun a b h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hcent : ∀ g : GradingGroup A × GradingGroup A, Commute c g := fun g =>
    Prod.ext (vDot_commute A g.1).eq ((vDot_commute A g.2).inv_left).eq
  have hN : (Subgroup.zpowers c).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [← ((hcent g).zpow_left k).eq, mul_inv_cancel_right]
    exact zpow_mem (Subgroup.mem_zpowers c) k⟩
  have hker : Subgroup.normalClosure {c'} = f.ker := by
    apply le_antisymm
    · refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    · intro x hx
      have h1 : j x ∈ Subgroup.normalClosure {c} := (QuotientGroup.eq_one_iff _).1 hx
      have h2 : j x ∈ Subgroup.zpowers c :=
        Subgroup.normalClosure_le_normal (by rintro _ rfl; exact Subgroup.mem_zpowers c) h1
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h2
      have hx' : x = c' ^ k := hj (by rw [map_zpow]; exact hk.symm)
      rw [hx']
      exact zpow_mem (Subgroup.subset_normalClosure (Set.mem_singleton c')) k
  have hrange : f.range = tensorSubgroup A H₁ H₂ := by
    rw [MonoidHom.range_comp, MonoidHom.range_prodMap, Subgroup.range_subtype,
      Subgroup.range_subtype]
    rfl
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hrange)),
    fun _ _ => rfl⟩

/-- The source's two named cases: `G ⊗ G^ev` and `G^ev ⊗ G^ev` are given back by
`tensorSubgroup A ⊤ (evenSubgroup A)` and `tensorSubgroup A (evenSubgroup A) (evenSubgroup A)`,
each the isomorphic image of `(H₁ × H₂)/((v̇x, y) ∼ (x, v̇y))` under `x ⊗ y ↦ x ⊗ y`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.1.1, unnumbered,
pdf p. 68.
Catalogue: qt-def-tensor-product-over-n-of-two-copies-of-g. -/
theorem tensorSubgroup_top_even_even_even :
    (∃ e : (((⊤ : Subgroup (GradingGroup A)) × evenSubgroup A) ⧸ Subgroup.normalClosure
        {((⟨vDot A, Subgroup.mem_top _⟩ : (⊤ : Subgroup (GradingGroup A))),
          (⟨(vDot A)⁻¹, centralSubgroup_le_evenSubgroup A
            (inv_mem (Subgroup.mem_zpowers _))⟩ : evenSubgroup A))}) ≃*
        tensorSubgroup A ⊤ (evenSubgroup A),
      ∀ x y, (e (QuotientGroup.mk (x, y)) : Tensor A) = tmul A x y) ∧
    (∃ e : ((evenSubgroup A × evenSubgroup A) ⧸ Subgroup.normalClosure
        {((⟨vDot A, centralSubgroup_le_evenSubgroup A (Subgroup.mem_zpowers _)⟩ : evenSubgroup A),
          (⟨(vDot A)⁻¹, centralSubgroup_le_evenSubgroup A
            (inv_mem (Subgroup.mem_zpowers _))⟩ : evenSubgroup A))}) ≃*
        tensorSubgroup A (evenSubgroup A) (evenSubgroup A),
      ∀ x y, (e (QuotientGroup.mk (x, y)) : Tensor A) = tmul A x y) :=
  ⟨tensorSubgroup_mulEquiv A ⊤ _ le_top (centralSubgroup_le_evenSubgroup A),
    tensorSubgroup_mulEquiv A _ _ (centralSubgroup_le_evenSubgroup A)
      (centralSubgroup_le_evenSubgroup A)⟩

/-- `G ⊗ G` itself is given back: `tensorSubgroup A ⊤ ⊤` is the whole of `G ⊗_N G`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.1.1, unnumbered,
pdf p. 68.
Catalogue: qt-def-tensor-product-over-n-of-two-copies-of-g. -/
theorem tensorSubgroup_top_top : tensorSubgroup A ⊤ ⊤ = ⊤ := by
  rw [eq_top_iff]
  rintro q -
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective _ q
  exact Subgroup.mem_map_of_mem _ ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩

/-- Probe outside the source's regime (type `A₁`, `H₁ = ⊥`, which does not contain `N`): the
source forms no `⊥ ⊗_N G`; `tensorSubgroup A1 ⊥ ⊤` is the image of `1 × G`, a proper subgroup of
`G ⊗ G`, although it contains `v̇ ⊗ 1`. It misses `K̇_α ⊗ 1`, and `v̇ ⊗ 1 = 1 ⊗ v̇` (not proved here).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §6.1.1, unnumbered,
pdf p. 68.
Catalogue: qt-def-tensor-product-over-n-of-two-copies-of-g. -/
theorem tensorSubgroup_bot_top_A1 :
    tmul A1 (vDot A1) 1 ∈ tensorSubgroup A1 ⊥ ⊤ ∧ tensorSubgroup A1 ⊥ ⊤ ≠ ⊤ := by
  refine ⟨⟨(1, vDot A1), ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩, ?_⟩, fun h => ?_⟩
  · have := tmul_vDot_mul A1 1 1
    simp only [mul_one] at this
    exact this.symm
  · have hK : tmul A1 (kDot A1 0) 1 ∈ tensorSubgroup A1 ⊥ ⊤ := h ▸ Subgroup.mem_top _
    obtain ⟨⟨g, y⟩, ⟨hg, -⟩, he⟩ := hK
    obtain rfl : g = 1 := Subgroup.mem_bot.1 hg
    have := congrArg psiK he
    rw [QuotientGroup.mk'_apply, psiK, tmul, QuotientGroup.lift_mk,
      QuotientGroup.lift_mk, MonoidHom.coprod_apply, MonoidHom.coprod_apply, chiK_kDot] at this
    simp only [MonoidHom.one_apply, map_one, mul_one] at this
    exact absurd this (by decide)

end QuantumGroup.GradingGroupSanity
end
