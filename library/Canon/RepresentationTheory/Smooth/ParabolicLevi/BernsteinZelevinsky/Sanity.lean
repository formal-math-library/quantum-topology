import Canon.RepresentationTheory.Smooth.ParabolicLevi.BernsteinZelevinsky
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open DihedralGroup Subgroup

noncomputable section

namespace BernsteinZelevinskySanity

/-- The rotation subgroup `{r i}` of `D₃` (the model's `A₀ = M₀`). -/
def rot : Subgroup (DihedralGroup 3) where
  carrier := {g | ∃ i, g = r i}
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, r_mul_r i j⟩
  one_mem' := ⟨0, one_def⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, inv_r i⟩

/-- The model's standard subgroups: the torus `rot` and `G`. -/
def S₂ : Set (Subgroup (DihedralGroup 3)) := {rot, ⊤}

/-- The discrete topology on `D₃`. -/
instance : TopologicalSpace (DihedralGroup 3) := ⊥

instance : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩

/-- The sign character `r i ↦ 1`, `sr i ↦ -1` of `D₃`. -/
def ε : DihedralGroup 3 →* ℤˣ where
  toFun g := match g with
    | r _ => 1
    | sr _ => -1
  map_one' := rfl
  map_mul' := by decide

/-- The sign representation of `D₃` on `ℂ`. -/
def signRep : Representation ℂ (DihedralGroup 3) ℂ :=
  (Representation.trivial ℂ (DihedralGroup 3) ℂ).twist
    ((Units.map (Int.castRingHom ℂ : ℤ →* ℂ)).comp ε)

/-- The family `L true = G`, `L false = M₀` of standard subgroups, each with parabolic `P = G`. -/
def LB : Bool → Subgroup (DihedralGroup 3)
  | true => ⊤
  | false => rot

/-- Levi projections `π true = id : G → G` and `π false = 1 : G → M₀` (the only homomorphism
`D₃ → C₃`), so `U_true = 1` and `U_false = G`. -/
def πB : ∀ b, (⊤ : Subgroup (DihedralGroup 3)) →* LB b
  | true => MonoidHom.id _
  | false => 1

instance rot_normal : rot.Normal :=
  ⟨by
    rintro _ ⟨i, rfl⟩ g
    show ∃ k, g * r i * g⁻¹ = r k
    revert i g
    decide⟩

theorem normalizer_rot : normalizer (rot : Set (DihedralGroup 3)) = ⊤ :=
  normalizer_eq_top_iff.2 rot_normal

theorem centralizer_rot : centralizer (rot : Set (DihedralGroup 3)) = rot := by
  ext g
  rw [mem_centralizer_iff]
  show (∀ h, (∃ i, h = r i) → h * g = g * h) ↔ ∃ i, g = r i
  revert g
  decide

theorem sr_not_mem_rot : sr 0 ∉ rot := by
  rintro ⟨i, hi⟩
  cases hi

theorem map_conj_rot (g : DihedralGroup 3) : rot.map (MulAut.conj g : _ →* _) = rot := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show (MulAut.conj g) y ∈ rot
    rw [MulAut.conj_apply]
    exact rot_normal.conj_mem y hy g
  · intro hx
    refine ⟨g⁻¹ * x * g, by simpa using rot_normal.conj_mem x hx g⁻¹, ?_⟩
    show (MulAut.conj g) (g⁻¹ * x * g) = x
    rw [MulAut.conj_apply]
    group

theorem map_conj_top (g : DihedralGroup 3) :
    (⊤ : Subgroup (DihedralGroup 3)).map (MulAut.conj g : DihedralGroup 3 →* DihedralGroup 3) = ⊤ :=
  map_top_of_surjective _ (MulAut.conj g).surjective

theorem top_ne_rot : (⊤ : Subgroup (DihedralGroup 3)) ≠ rot :=
  fun h => sr_not_mem_rot (h ▸ mem_top _)

theorem sqrtModularCharacter_finite {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [Finite H] (g : H) :
    MeasureTheory.Measure.sqrtModularCharacter H g = 1 := by
  have h1 : MeasureTheory.Measure.modularCharacter g = 1 := by
    have := congrArg MeasureTheory.Measure.modularCharacter (pow_card_eq_one' (x := g))
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg (by positivity) Nat.card_pos.ne').1 this
  ext
  simp [MeasureTheory.Measure.sqrtModularCharacter, h1]

theorem isIrreducible_of_complex {H : Type*} [Group H] (ρ : Representation ℂ H ℂ) :
    ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ)
    (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top σ := (eq_bot_or_eq_top σ.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)

theorem degenerateSubspace_eq_bot {H : Type*} [Group H] [TopologicalSpace H]
    (ρ : Representation ℂ H ℂ) (hρ : ∀ h v, ρ h v = v) :
    Representation.degenerateSubspace ρ = ⊥ :=
  iSup_eq_bot.2 fun _ => Submodule.span_eq_bot.2 fun _ ⟨k, _, v, hw⟩ => by
    rw [hw, hρ, sub_self]

theorem compactOpenBasis_of_discrete {H : Type*} [Group H] [TopologicalSpace H]
    [DiscreteTopology H] : Subgroup.CompactOpenBasis H := by
  rw [Subgroup.CompactOpenBasis, nhds_discrete]
  refine ⟨fun t => ⟨fun ht => ⟨⊥, ⟨isOpen_discrete _, ?_⟩, ?_⟩, fun ⟨K, _, hK⟩ => hK K.one_mem⟩⟩
  · simp
  · simpa using ht

theorem eq_one_of_mem_induction {f : DihedralGroup 3 → ℂ}
    (hf : f ∈ (⊤ : Subgroup (DihedralGroup 3)).smoothInductionSpace
      ((⊤ : Subgroup (DihedralGroup 3)).normalizedInducingRep (πB true).ker
        ((Representation.trivial ℂ (LB true) ℂ).comp (QuotientGroup.lift _ (πB true) le_rfl))))
    (g : DihedralGroup 3) : f g = f 1 := by
  refine Submodule.iSup_induction _ (motive := fun f => ∀ g, f g = f 1) hf
    (fun K f hf g => ?_) (fun _ => rfl) (fun f₁ f₂ h₁ h₂ g => by
      simp only [Pi.add_apply, h₁ g, h₂ g]) g
  have := hf.1 ⟨g, mem_top g⟩ 1
  rw [mul_one] at this
  rw [this]
  simp [Subgroup.normalizedInducingRep, Representation.twist_apply, sqrtModularCharacter_finite]

/-- `W = N_G(A₀)/Z_G(A₀)` has two elements in the `GL₂` model (`W ≅ S₂`). -/
theorem relativeWeylGroup_card : Nat.card rot.relativeWeylQuotient = 2 := by
  change (centralizer (rot : Set (DihedralGroup 3))).relIndex (normalizer (rot : Set _)) = 2
  rw [normalizer_rot, centralizer_rot, relIndex_top_right]
  refine index_eq_two_iff.2 ⟨sr 0, fun b => ?_⟩
  show Xor (∃ i, b * sr 0 = r i) (∃ i, b = r i)
  revert b
  decide

/-- `W_{M₀} = 1` for the torus `M₀ = Z_G(A₀)`, and `W_G = W`. -/
theorem weylSubgroup_rot_top :
    rot.weylSubgroup rot = ⊥ ∧ rot.weylSubgroup ⊤ = ⊤ := by
  refine ⟨eq_bot_iff.2 ?_, eq_top_iff.2 fun w _ => ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    rw [mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_subgroupOf,
      centralizer_rot]
    exact hn
  · obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨n, mem_subgroupOf.2 (mem_top _), rfl⟩

/-- `W(M₀, M₀) = W` and `W(M₀, G) = ∅`: `w(M₀) = M₀` for every `w`, and `G ≠ w(M₀)`. -/
theorem weylTransporter_rot :
    rot.weylTransporter rot rot = Set.univ ∧ rot.weylTransporter rot ⊤ = ∅ := by
  refine ⟨Set.eq_univ_of_forall fun w => ?_, Set.eq_empty_of_forall_notMem ?_⟩
  · obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨n, rfl, map_conj_rot n⟩
  · rintro w ⟨n, -, h⟩
    exact top_ne_rot (h.symm.trans (map_conj_rot n))

/-- `M₀ ~ M₀` and `M₀ ≁ G`. -/
theorem isWeylAssociate_rot :
    rot.IsWeylAssociate rot rot ∧ ¬ rot.IsWeylAssociate rot ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [IsWeylAssociate, weylTransporter_rot.1]
    exact Set.univ_nonempty
  · rw [IsWeylAssociate, weylTransporter_rot.2]
    exact Set.not_nonempty_empty

/-- `ρ ~ ρ` for the trivial representation of `M₀`, and no representation of `M₀` is associated to
one of `G` (`M₀ ≁ G`). -/
theorem representation_isWeylAssociate_rot :
    Representation.IsWeylAssociate rot rot rot (Representation.trivial ℂ rot ℂ)
      (Representation.trivial ℂ rot ℂ) ∧
    ¬ Representation.IsWeylAssociate rot rot ⊤ (Representation.trivial ℂ rot ℂ)
      (Representation.trivial ℂ (⊤ : Subgroup (DihedralGroup 3)) ℂ) := by
  refine ⟨⟨1, map_conj_rot 1, ⟨Representation.Equiv.refl _⟩⟩, ?_⟩
  rintro ⟨n, h, -⟩
  exact top_ne_rot (h.symm.trans (map_conj_rot n))

/-- `ρ ≁ ρ'` when the spaces differ in dimension (`ℂ` and `ℂ²`, both trivial on `M₀`). -/
theorem representation_isWeylAssociate_dim :
    ¬ Representation.IsWeylAssociate rot rot rot (Representation.trivial ℂ rot ℂ)
      (Representation.trivial ℂ rot (Fin 2 → ℂ)) := by
  rintro ⟨n, h, ⟨e⟩⟩
  have := e.toLinearEquiv.finrank_eq
  simp at this

/-- `W(M₀,*) = W` over `S₂`, and `W(M₀,*) = ∅` when `G` is the only standard subgroup. -/
theorem weylTransporterStar_rot :
    rot.weylTransporterStar S₂ rot = Set.univ ∧ rot.weylTransporterStar {⊤} rot = ∅ := by
  refine ⟨Set.eq_univ_of_forall fun w => ⟨rot, Or.inl rfl, ?_⟩, Set.eq_empty_of_forall_notMem ?_⟩
  · rw [weylTransporter_rot.1]; trivial
  · rintro w ⟨N, hN, hw⟩
    rw [Set.mem_singleton_iff.1 hN, weylTransporter_rot.2] at hw
    exact hw

/-- `l(M₀) = |W|` (`= 2 = 2!` for `GL₂`): `W(M₀,*) = W`, `W_{M₀} = 1`. -/
theorem weylCosetCount_rot : rot.weylCosetCount S₂ ⊤ rot = Nat.card rot.relativeWeylQuotient := by
  have hinj : Function.Injective (QuotientGroup.mk :
      rot.relativeWeylQuotient → rot.relativeWeylQuotient ⧸ rot.weylSubgroup rot) :=
    fun a b h => by
      rw [QuotientGroup.eq, weylSubgroup_rot_top.1, mem_bot] at h
      exact inv_mul_eq_one.1 h
  have hX : rot.weylTransporterStar {K ∈ S₂ | K ≤ ⊤} rot ∩ (rot.weylSubgroup ⊤ : Set _) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun w => ⟨⟨rot, ⟨Or.inl rfl, le_top⟩, ?_⟩, ?_⟩
    · rw [weylTransporter_rot.1]; trivial
    · rw [SetLike.mem_coe, weylSubgroup_rot_top.2]; exact mem_top _
  rw [weylCosetCount, Nat.card_image_of_injective hinj, hX, Nat.card_univ]

/-- `l(G) = 1 = 1!`. -/
theorem weylCosetCount_top : rot.weylCosetCount S₂ ⊤ ⊤ = 1 := by
  rw [weylCosetCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨QuotientGroup.mk 1, 1, ⟨⟨⊤, ⟨Or.inr rfl, le_rfl⟩,
    1, QuotientGroup.mk_one _, map_conj_top 1⟩, ?_⟩, rfl⟩⟩⟩
  · obtain ⟨x, -⟩ := x
    obtain ⟨y, -⟩ := y
    induction x using QuotientGroup.induction_on
    induction y using QuotientGroup.induction_on
    exact QuotientGroup.eq.2 (by rw [weylSubgroup_rot_top.2]; exact mem_top _)
  · rw [SetLike.mem_coe, weylSubgroup_rot_top.2]; exact mem_top _

/-- Every `w ∈ W(M₀, M₀)` is elementary in the `GL₂` model (`L = G`, `l_G(M₀) = 2`): the swap of
the two `1`-cells. -/
theorem isElementaryWeylMap_rot (w : rot.relativeWeylQuotient) :
    rot.IsElementaryWeylMap S₂ rot rot w := by
  refine ⟨by rw [weylTransporter_rot.1]; trivial, ⊤, Or.inr rfl, le_top, le_top, ?_, ?_⟩
  · rw [weylSubgroup_rot_top.2]; exact mem_top _
  · rw [weylCosetCount_rot, relativeWeylGroup_card]

/-- `1 : G → G` is not elementary: the only standard `L ≥ G` is `G`, and `l_G(G) = 1 ≠ 2`. -/
theorem not_isElementaryWeylMap_top : ¬ rot.IsElementaryWeylMap S₂ ⊤ ⊤ 1 := by
  rintro ⟨-, L, hL, hML, -, -, h⟩
  rcases hL with rfl | rfl
  · exact sr_not_mem_rot (hML (mem_top _))
  · rw [weylCosetCount_top] at h
    exact absurd h (by decide)

/-- BZ 1.8: `r(ρ)(l)` is `δ_P^{-1/2}(ι l) π_U(ι l)` on `V_U`, for every `P`. -/
theorem normalizedJacquet_apply {P L V : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [LocallyCompactSpace P] [Group L] [AddCommGroup V] [Module ℂ V]
    (U : Subgroup P) [U.Normal] (ι : L →* P) (ρ : Representation ℂ P V) (l : L) (v : V) :
    Representation.normalizedJacquet U ι ρ l (Submodule.Quotient.mk v) =
      (((MeasureTheory.Measure.sqrtModularCharacter P (ι l))⁻¹ : ℂˣ) : ℂ) •
        Submodule.Quotient.mk (ρ (ι l) v) :=
  rfl

/-- For the finite (unimodular) `D₃`, `U = 1`, `ι = id`: `r(ρ)(g)[v] = [ρ(g)v]`. -/
theorem normalizedJacquet_finite (ρ : Representation ℂ (DihedralGroup 3) ℂ) (g : DihedralGroup 3)
    (v : ℂ) :
    Representation.normalizedJacquet ⊥ (MonoidHom.id _) ρ g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (ρ g v) := by
  rw [normalizedJacquet_apply, MonoidHom.id_apply, sqrtModularCharacter_finite, inv_one,
    Units.val_one, one_smul]

/-- `r` undoes the owner's `δ_P^{1/2}` inflation, for EVERY `P` (unimodular or not):
`r_U(σ δ_P^{1/2})(l)[v] = [σ(ι l) v]`. This ties the exponent of `δ_P` in `normalizedJacquet`
(`-1/2`, BZ 2.3(b)) to the one in `Subgroup.normalizedInducingRep` (`+1/2`); with `δ_P^{+1/2}` in
`r` the left side is `δ_P(ι l) • [σ(ι l) v]`. -/
theorem normalizedJacquet_normalizedInducingRep {G L U' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group L] [AddCommGroup U'] [Module ℂ U'] (P : Subgroup G)
    [LocallyCompactSpace P] (N : Subgroup P) [N.Normal] (ι : L →* P)
    (σ : Representation ℂ (P ⧸ N) U') (l : L) (v : U') :
    Representation.normalizedJacquet N ι (P.normalizedInducingRep N σ) l
      (Submodule.Quotient.mk v) = Submodule.Quotient.mk (σ (ι l) v) := by
  have h : Representation.normalizedJacquet N ι (P.normalizedInducingRep N σ) l
      (Submodule.Quotient.mk v) = (((MeasureTheory.Measure.sqrtModularCharacter P (ι l))⁻¹ : ℂˣ) :
        ℂ) • Submodule.Quotient.mk (P.normalizedInducingRep N σ (ι l) v) := rfl
  rw [h, Subgroup.normalizedInducingRep, Representation.twist_apply, LinearMap.smul_apply,
    Submodule.Quotient.mk_smul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul, MonoidHom.comp_apply, QuotientGroup.mk'_apply]

/-- `F_w` kills a representation with no `U₁`-coinvariants: for `M = G`, `N = 1`, `w = 1`
(`M' = 1`, `P₁ = U₁ = G`), `F_w(sign) = 0`, i.e. the identity of its space is `0`. -/
theorem geometricLemmaFactor_sign :
    Representation.geometricLemmaFactor ⊤ ⊥ 1 ⊤ ⊥ le_rfl le_top 1 le_rfl 1
      (signRep.comp (⊤ : Subgroup (DihedralGroup 3)).subtype) 1 = 0 := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun y => ?_)
  refine @Subsingleton.elim _ (Submodule.Quotient.subsingleton_iff.2 ?_) _ _
  refine eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem
    ⟨⊤, (Set.toFinite _).isCompact, isOpen_discrete _⟩ (Submodule.subset_span
      ⟨⟨⟨sr 0, mem_top _⟩, MonoidHom.mem_ker.2 rfl⟩, mem_top _, -(1 / 2 : ℂ) • v, ?_⟩)
  show v = ((((Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) (ε (sr 0)) : ℂˣ) : ℂ) •
    (-(1 / 2 : ℂ) • v)) - -(1 / 2 : ℂ) • v
  rw [show ε (sr 0) = -1 from rfl, Units.coe_map]
  simp only [MonoidHom.coe_coe, Units.val_neg, Units.val_one, map_neg, map_one]
  ring

/-- `F_w(trivial) ≠ 0` in the configuration of `geometricLemmaFactor_sign` (`M = G`, `N = 1`,
`w = 1`, `P₁ = U₁ = G`): the `U₁`-coinvariants of the trivial `ℂ` are `ℂ`, so the constant
function `[1]` is a non-zero vector and the identity of `F_w(trivial)` is not `0`. -/
theorem geometricLemmaFactor_trivial_ne_zero :
    Representation.geometricLemmaFactor ⊤ ⊥ 1 ⊤ ⊥ le_rfl le_top 1 le_rfl 1
      (Representation.trivial ℂ (⊤ : Subgroup (DihedralGroup 3)) ℂ) 1 ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg Subtype.val (LinearMap.congr_fun h
    ⟨fun _ => Submodule.Quotient.mk (1 : ℂ), Submodule.mem_iSup_of_mem
      ⟨⊤, (Set.toFinite _).isCompact, isOpen_univ⟩ ⟨fun k g => ?_, fun _ _ _ => rfl⟩⟩)) 1
  · simp only [map_one, Module.End.one_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at h1
    rw [degenerateSubspace_eq_bot _ fun _ _ => rfl, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · simp only [Subgroup.normalizedInducingRep, Representation.twist_apply, MonoidHom.comp_apply,
      Representation.normalizedJacquet, MonoidHom.inv_apply, sqrtModularCharacter_finite,
      inv_one, Units.val_one, one_smul]
    rfl

/-- `F_w(id_ρ) = id_{F_w(ρ)}`, for every `ρ` and every configuration. -/
theorem geometricLemmaFactorMap_id {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (M N : Subgroup G) (n : G)
    (P₁ P₂ : Subgroup G) [LocallyCompactSpace P₁] [LocallyCompactSpace (P₂.subgroupOf N)]
    (hP₁ : P₁ ≤ M) (hM' : M ⊓ N.map (MulAut.conj n⁻¹ : G →* G) ≤ P₁)
    (π₁ : P₁ →* ↥(M ⊓ N.map (MulAut.conj n⁻¹ : G →* G))) (hP₂ : P₂ ≤ N)
    (π₂ : P₂ →* ↥((M ⊓ N.map (MulAut.conj n⁻¹ : G →* G)).map (MulAut.conj n : G →* G)))
    (ρ : Representation ℂ M V) (f) :
    Representation.geometricLemmaFactorMap M N n P₁ P₂ hP₁ hM' π₁ hP₂ π₂
      (Representation.IntertwiningMap.id ρ) f = f :=
  Subtype.ext (funext fun y => LinearMap.congr_fun (Submodule.mapQ_id _) (f.1 y))

/-- `F_w(id) = id` on `F_w(trivial)`, which is not `0` (`geometricLemmaFactor_trivial_ne_zero`),
so `F_w(id)` is not the zero map. -/
theorem geometricLemmaFactorMap_id_trivial (f) :
    Representation.geometricLemmaFactorMap ⊤ ⊥ 1 ⊤ ⊥ le_rfl le_top 1 le_rfl 1
      (Representation.IntertwiningMap.id
        (Representation.trivial ℂ (⊤ : Subgroup (DihedralGroup 3)) ℂ)) f = f :=
  geometricLemmaFactorMap_id _ _ _ _ _ _ _ _ _ _ _ f

/-- The Jacquet module of the trivial `ℂ` along `U = ker id = 1` is `ℂ`, so `l(r_{G,G}) ≠ 0`. -/
theorem degenerateSubspace_ker_id :
    Representation.degenerateSubspace ((Representation.trivial ℂ
      (⊤ : Subgroup (DihedralGroup 3)) ℂ).comp (MonoidHom.id _).ker.subtype) = ⊥ := by
  refine iSup_eq_bot.2 fun K => (Submodule.span_eq_bot).2 ?_
  rintro _ ⟨k, -, v, rfl⟩
  exact sub_self v

/-- `l'(1) ≠ 0` for `M = G` and the family `{G}` (`G ~ G`, `r_{G,G}(1) ≠ 0`). -/
theorem associateJacquetLength_top_ne_zero :
    Representation.associateJacquetLength rot (Finset.univ : Finset Unit) (fun _ => ⊤)
      (fun _ => ⊤) (fun _ => le_rfl) (fun _ => MonoidHom.id _) ⊤
      (Representation.trivial ℂ (DihedralGroup 3) ℂ) ≠ 0 := by
  have hassoc : rot.IsWeylAssociate ⊤ ⊤ := ⟨_, 1, rfl, map_conj_top 1⟩
  rw [Representation.associateJacquetLength, Finset.sum_filter, Finset.univ_unique,
    Finset.sum_singleton, if_pos hassoc, Representation.length, Ne,
    Module.length_eq_zero_iff]
  intro h
  have : Subsingleton (ℂ ⧸ Representation.degenerateSubspace ((Representation.trivial ℂ
      (⊤ : Subgroup (DihedralGroup 3)) ℂ).comp (MonoidHom.id _).ker.subtype)) := h
  rw [Submodule.Quotient.subsingleton_iff, degenerateSubspace_ker_id] at this
  exact bot_ne_top this

/-- `l'(1) = 0` for `M = M₀` and the family `{G}`: `G ≁ M₀`, the sum is empty. -/
theorem associateJacquetLength_rot_eq_zero :
    Representation.associateJacquetLength rot (Finset.univ : Finset Unit) (fun _ => ⊤)
      (fun _ => ⊤) (fun _ => le_rfl) (fun _ => MonoidHom.id _) rot
      (Representation.trivial ℂ (DihedralGroup 3) ℂ) = 0 := by
  have hassoc : ¬ rot.IsWeylAssociate ⊤ rot := by
    rintro ⟨_, n, -, h⟩
    exact top_ne_rot ((map_conj_top n).symm.trans h)
  rw [Representation.associateJacquetLength, Finset.sum_filter, Finset.univ_unique,
    Finset.sum_singleton, if_neg hassoc]

/-- No cuspidal datum sits on a non-standard `L_j`. -/
theorem not_isCuspidalSupport_not_standard {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (L P : Unit → Subgroup (DihedralGroup 3))
    (π : ∀ i, P i →* L i) (ω : Representation ℂ (DihedralGroup 3) V)
    (ρ : Representation ℂ (L ()) V') :
    ¬ Representation.IsCuspidalSupport ∅ L P π ω () ρ :=
  fun h => h.2.1

/-- The zero representation of `G` has no cuspidal support (it is not irreducible), although
`0 ∈ JH(I_{G,L}(ρ))` trivially. -/
theorem not_isCuspidalSupport_zero {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (S : Set Unit) (L P : Unit → Subgroup (DihedralGroup 3)) (π : ∀ i, P i →* L i)
    (ρ : Representation ℂ (L ()) V') :
    ¬ Representation.IsCuspidalSupport S L P π
      (Representation.trivial ℂ (DihedralGroup 3) PUnit) () ρ := by
  rintro ⟨h, -⟩
  exact h.toNontrivial.exists_pair_ne.elim fun a ha => ha.elim fun b hab => hab (by
    ext x
    exact iff_of_true (by rw [Subsingleton.elim x 0]; exact a.toSubmodule.zero_mem)
      (by rw [Subsingleton.elim x 0]; exact b.toSubmodule.zero_mem))

/-- A holding datum: `(G, 1)` is a cuspidal support of the trivial `ω` when `G` is the only
standard index (`S = {true}`): `ω`, `ρ` are irreducible, `ρ` admissible (`D₃` discrete), no standard
`L_i < G`, and `f ↦ f(1)` maps `I_{G,G}(1)` (the constants) onto `ω`. -/
theorem isCuspidalSupport_trivial :
    Representation.IsCuspidalSupport {true} LB (fun _ => ⊤) πB
      (Representation.trivial ℂ (DihedralGroup 3) ℂ) true
      (Representation.trivial ℂ (LB true) ℂ) := by
  refine ⟨isIrreducible_of_complex _, rfl, isIrreducible_of_complex _,
    ⟨⟨compactOpenBasis_of_discrete, fun _ => ⟨⊤, isOpen_univ, fun _ _ => rfl⟩⟩,
      fun _ _ _ => inferInstance⟩, fun i hi h => absurd h ?_, ⊤,
    ⟨{ toFun := fun x => x.1.1 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      fun g => LinearMap.ext fun x => ?_⟩, fun c => ?_⟩
  · rw [Set.mem_singleton_iff.1 hi]; exact lt_irrefl _
  · show x.1.1 (1 * g) = x.1.1 1
    rw [one_mul]
    exact eq_one_of_mem_induction x.1.2 g
  · refine ⟨⟨⟨fun _ => c, Submodule.mem_iSup_of_mem
      ⟨⊤, (Set.toFinite _).isCompact, isOpen_univ⟩ ⟨fun h g => ?_, fun _ _ _ => rfl⟩⟩,
      Submodule.mem_top⟩, rfl⟩
    simp [Subgroup.normalizedInducingRep, Representation.twist_apply, sqrtModularCharacter_finite]

/-- The same datum is rejected once `M₀ < G` is standard too (`S = univ`): only the quasicuspidal
clause fails, since `U = ker(π : G → M₀) = G` and the `G`-coinvariants of the trivial `ℂ` are `ℂ`,
not `0` (every other clause is the one proved in `isCuspidalSupport_trivial`). -/
theorem not_isCuspidalSupport_trivial_quasicuspidal :
    ¬ Representation.IsCuspidalSupport Set.univ LB (fun _ => ⊤) πB
      (Representation.trivial ℂ (DihedralGroup 3) ℂ) true
      (Representation.trivial ℂ (LB true) ℂ) := by
  rintro ⟨-, -, -, -, h, -⟩
  have h' := h false trivial (lt_top_iff_ne_top.2 top_ne_rot.symm)
  rw [degenerateSubspace_eq_bot _ fun _ _ => rfl] at h'
  exact bot_ne_top h'

end BernsteinZelevinskySanity

