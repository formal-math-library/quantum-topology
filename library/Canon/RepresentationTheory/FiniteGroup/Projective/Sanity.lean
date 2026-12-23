import Canon.RepresentationTheory.FiniteGroup.Projective
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.EpiMono
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct

universe u v

namespace Representation.ProjectiveSanity

open Representation

section Split

variable (A : Type u) [Ring A] (M N : Type v) [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module A N]

/-- The inclusion `N → M ⊕ N` is a split monomorphism, split by the projection onto `N`. -/
theorem isSplitMono_inr : IsSplitMono (ModuleCat.ofHom (LinearMap.inr A M N)) :=
  IsSplitMono.mk' ⟨ModuleCat.ofHom (LinearMap.snd A M N), by ext; simp⟩

/-- The projection `M ⊕ N → N` is a split epimorphism, split by the inclusion of `N`. -/
theorem isSplitEpi_snd : IsSplitEpi (ModuleCat.ofHom (LinearMap.snd A M N)) :=
  IsSplitEpi.mk' ⟨ModuleCat.ofHom (LinearMap.inr A M N), by ext; simp⟩

/-- A free module `A^{(ι)}` is projective. -/
theorem projective_finsupp (ι : Type v) : Module.Projective A (ι →₀ A) := inferInstance

end Split

section Essential

/-- The socle `2ℤ/4` of the `ℤ`-module `ℤ/4`. -/
def soc4 : Submodule ℤ (ZMod 4) := Submodule.span ℤ {2}

/-- The inclusion of the socle `2ℤ/4 → ℤ/4` is an essential monomorphism. -/
theorem isEssentialMono_soc4 : soc4.subtype.IsEssentialMono := by
  refine ⟨soc4.injective_subtype, fun W _ _ g hg ↦ ?_⟩
  have h2 : (2 : ZMod 4) ∈ soc4 := Submodule.subset_span rfl
  have hg2 : g 2 ≠ 0 := by
    intro h
    have : (⟨2, h2⟩ : soc4) = 0 := hg (by simpa using h)
    exact absurd this (by rw [Submodule.mk_eq_zero]; decide)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hcases : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  rcases hcases x with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd (by rw [show (2 : ZMod 4) = 1 + 1 by decide, map_add, hx, add_zero]) hg2
  · exact absurd hx hg2
  · exact absurd (by rw [show (2 : ZMod 4) = 3 + 3 by decide, map_add, hx, add_zero]) hg2

/-- The first-summand inclusion `ℚ → ℚ × ℚ` is injective but not essential: the first projection
is not injective, yet its composite with the inclusion is. -/
theorem not_isEssentialMono_inl : ¬ (LinearMap.inl ℚ ℚ ℚ).IsEssentialMono := by
  rintro ⟨-, h⟩
  have hfst := h ℚ (LinearMap.fst ℚ ℚ ℚ) fun a b hab ↦ by simpa using hab
  exact absurd (hfst (a₁ := (0, 1)) (a₂ := (0, 0)) rfl) (by simp)

/-- The zero map `ℚ → ℚ` is not an essential monomorphism, because it is not injective (although
no map out of `ℚ` is injective after composing with it). -/
theorem not_isEssentialMono_zero : ¬ (0 : ℚ →ₗ[ℚ] ℚ).IsEssentialMono :=
  fun h ↦ one_ne_zero (h.1 (a₁ := 1) (a₂ := 0) (by simp))

end Essential

section Induced

variable (k : Type) [CommRing k] (G : Type) [Group G]

/-- The trivial representation of the trivial subgroup on `k`. -/
abbrev trivBot : Representation k (⊥ : Subgroup G) k := trivial k (⊥ : Subgroup G) k

/-- The linear map `k[G] → k[G]` that inverts group elements. -/
abbrev invMap : k[G] →ₗ[k] k[G] := MonoidAlgebra.mapDomainLinearMap k k fun x : G ↦ x⁻¹

/-- The map `k[G] → k↑^G_1`, `x ↦ ⟦x⁻¹ ⊗ 1⟧`. -/
def toInd : k[G] →ₗ[k] IndV (⊥ : Subgroup G).subtype (trivBot k G) :=
  Coinvariants.mk _ ∘ₗ (_root_.TensorProduct.rid k k[G]).symm.toLinearMap ∘ₗ invMap k G

/-- The map `k↑^G_1 → k[G]`, `⟦x ⊗ c⟧ ↦ c x⁻¹`. -/
def ofInd : IndV (⊥ : Subgroup G).subtype (trivBot k G) →ₗ[k] k[G] :=
  Coinvariants.lift _ (invMap k G ∘ₗ (_root_.TensorProduct.rid k k[G]).toLinearMap) fun x ↦ by
    rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.mp x.2), map_one, Module.End.one_eq_id,
      LinearMap.comp_id]

lemma toInd_single (x : G) :
    toInd k G (MonoidAlgebra.single x 1) =
      Coinvariants.mk _ ((MonoidAlgebra.single x⁻¹ (1 : k) : k[G]) ⊗ₜ[k] (1 : k)) := by
  simp [toInd]

/-- The regular module `k[G] ≅ k↑^G_1` is `1`-free. -/
theorem isInduced_bot_leftRegular : (leftRegular k G).IsInduced ⊥ := by
  refine ⟨k, inferInstance, inferInstance, trivBot k G,
    ⟨Representation.Equiv.mk (LinearEquiv.ofLinearMap (toInd k G) (ofInd k G) ?_ ?_) ?_⟩⟩
  · ext h
    simp [toInd, ofInd]
  · ext x
    simp [toInd, ofInd]
  · intro g
    ext x
    change toInd k G (ofMulAction k G G g (MonoidAlgebra.single x 1)) =
      ind (⊥ : Subgroup G).subtype (trivBot k G) g (toInd k G (MonoidAlgebra.single x 1))
    rw [ofMulAction_single, smul_eq_mul, toInd_single, toInd_single, mul_inv_rev]
    exact (ind_mk (⊥ : Subgroup G).subtype (trivBot k G) g x⁻¹ (1 : k)).symm

variable {k G} in
/-- An induced module `W↑^G_H` is `H`-free. -/
theorem isInduced_ind (H : Subgroup G) {W : Type} [AddCommGroup W] [Module k W]
    (σ : Representation k H W) : (ind H.subtype σ).IsInduced H :=
  ⟨W, inferInstance, inferInstance, σ, ⟨Representation.Equiv.refl _⟩⟩

/-- The cyclic group `C₂ = Multiplicative (ZMod 2)`. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The generator of `C₂`. -/
def c2Gen : C2 := Multiplicative.ofAdd 1

/-- The functional `x ↦ x(1) - x(g)` on `ℚ[C₂]`. -/
def c2Sign : ℚ[C2] →ₗ[ℚ] ℚ :=
  (Finsupp.lapply 1 - Finsupp.lapply c2Gen) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

lemma c2Sign_single (x : C2) :
    c2Sign (MonoidAlgebra.single x 1) = if x = 1 then 1 else -1 := by
  rcases (show ∀ y : C2, y = 1 ∨ y = c2Gen by decide) x with rfl | rfl <;>
    simp [c2Sign, c2Gen]

/-- The trivial module `ℚ` of `C₂` is not `1`-free, although it is `1`-projective (a direct
summand of `ℚ[C₂] ≅ ℚ↑^{C₂}_1`, by Maschke). -/
theorem not_isInduced_bot_trivial : ¬ (trivial ℚ C2 ℚ).IsInduced ⊥ := by
  rintro ⟨W, _, _, σ, ⟨e⟩⟩
  have hgen : c2Gen ≠ 1 := by decide
  let Φ : IndV (⊥ : Subgroup C2).subtype σ →ₗ[ℚ] W :=
    Coinvariants.lift _
      (_root_.TensorProduct.lid ℚ W ∘ₗ _root_.TensorProduct.map c2Sign LinearMap.id) fun x ↦ by
      rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.mp x.2), map_one, Module.End.one_eq_id,
        LinearMap.comp_id]
  have hneg : Φ ∘ₗ ind (⊥ : Subgroup C2).subtype σ c2Gen = -Φ := by
    ext x w
    rcases (show ∀ y : C2, y = 1 ∨ y = c2Gen by decide) x with rfl | rfl <;>
      simp [Φ, c2Sign_single, hgen]
  have hid : ind (⊥ : Subgroup C2).subtype σ c2Gen = LinearMap.id := by
    rw [← e.conj_apply_self c2Gen]
    simp
  have hW (w : W) : w = 0 := by
    have := congr($hneg (IndV.mk _ σ 1 w))
    simp [hid, Φ, c2Sign_single] at this
    have h2 : (2 : ℚ) • w = 0 := by
      rw [two_smul, ← neg_add_cancel w]
      exact congrArg (· + w) this
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have h0 : (LinearMap.id : IndV (⊥ : Subgroup C2).subtype σ →ₗ[ℚ] _) = 0 := by
    ext h w
    simp [hW w]
  have h1 := congr($h0 (e 1))
  simp at h1

end Induced

section FixedPoints

variable {R : Type u} {G : Type v} {V : Type v} [CommRing R] [Group G] [AddCommGroup V]
  [Module R V] (ρ : Representation R G V)

/-- For `G` finite, `tr^G_1(u) = Σ_{g ∈ G} g u` is the norm map. -/
theorem relativeTrace_bot_top [Fintype G] (u : invariants (ρ.comp (⊥ : Subgroup G).subtype)) :
    (relativeTrace ρ ⊥ ⊤ u : V) = Representation.norm ρ u := by
  let _ := ((⊥ : Subgroup G).subgroupOf ⊤).fintypeQuotientOfFiniteIndex
  have he : Function.Bijective fun g : G ↦ (QuotientGroup.mk (⟨g, Subgroup.mem_top g⟩ :
      (⊤ : Subgroup G)) : (⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤) := by
    refine ⟨fun a b hab ↦ ?_, fun q ↦ ?_⟩
    · simpa [QuotientGroup.eq, Subgroup.mem_subgroupOf, inv_mul_eq_one] using hab
    · obtain ⟨⟨g, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
  rw [relativeTrace, LinearMap.codRestrict_apply, LinearMap.sum_apply, Representation.norm,
    LinearMap.sum_apply]
  exact (Fintype.sum_bijective _ he _ _ fun _ ↦ rfl).symm

/-- `tr^H_K ∘ res^H_K` is multiplication by the index `|H : K|`; for `K = H` it is the identity. -/
theorem relativeTrace_resInvariants {K H : Subgroup G} (hKH : K ≤ H)
    [(K.subgroupOf H).FiniteIndex] (u : invariants (ρ.comp H.subtype)) :
    (relativeTrace ρ K H (resInvariants ρ hKH u) : V) = K.relIndex H • (u : V) := by
  let _ := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  rw [relativeTrace, LinearMap.codRestrict_apply, LinearMap.sum_apply]
  calc _ = ∑ _q : H ⧸ K.subgroupOf H, (u : V) := Finset.sum_congr rfl fun q _ ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          exact (mem_invariants _ _).mp u.2 x
    _ = K.relIndex H • (u : V) := by
          rw [Finset.sum_const, Finset.card_univ, Subgroup.relIndex, Subgroup.index,
            Nat.card_eq_fintype_card]

/-- For `g ∈ H`, `c_g` fixes every `H`-fixed vector. -/
theorem conjInvariants_of_mem {H : Subgroup G} {g : G} (hg : g ∈ H)
    (u : invariants (ρ.comp H.subtype)) : (conjInvariants ρ H g u : V) = u :=
  (mem_invariants _ _).mp u.2 ⟨g, hg⟩

/-- `ℚˣ` acting on `ℚ` by scalars. -/
abbrev scalar : Representation ℚ ℚˣ ℚ := ofDistribMulAction ℚ ℚˣ ℚ

/-- The unit `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

lemma one_mem_invariants_bot : (1 : ℚ) ∈ invariants (scalar.comp (⊥ : Subgroup ℚˣ).subtype) :=
  (mem_invariants _ _).mpr fun x ↦ by
    simp [show x = 1 from Subtype.ext (Subgroup.mem_bot.mp x.2)]

/-- For `ℚˣ` acting on `ℚ` by scalars, `c_2 : ℚ^1 → ℚ^1` sends `1` to `2 · 1 = 2` (not to
`2⁻¹ · 1`). -/
theorem conjInvariants_two :
    (conjInvariants scalar ⊥ two ⟨1, one_mem_invariants_bot⟩ : ℚ) = 2 := by
  change (two : ℚˣ) • (1 : ℚ) = 2
  rw [Units.smul_def, two, Units.val_mk0, smul_eq_mul, mul_one]

end FixedPoints

section Permutation

/-- A `ℚ`-linear map `ℚ[α] → ℚ[β]` with a left inverse forces `|α| ≤ |β|`. -/
theorem card_le_of_retract {α β : Type} [Fintype α] [Fintype β] (i : ℚ[α] →ₗ[ℚ] ℚ[β])
    (p : ℚ[β] →ₗ[ℚ] ℚ[α]) (h : ∀ x, p (i x) = x) : Fintype.card α ≤ Fintype.card β := by
  let e1 : ℚ[α] ≃ₗ[ℚ] (α →₀ ℚ) := MonoidAlgebra.coeffLinearEquiv ℚ
  let e2 : ℚ[β] ≃ₗ[ℚ] (β →₀ ℚ) := MonoidAlgebra.coeffLinearEquiv ℚ
  have hf : Function.Injective (e2.toLinearMap ∘ₗ i ∘ₗ e1.symm.toLinearMap) := by
    intro x y hxy
    have := congrArg (fun z ↦ e1 (p (e2.symm z))) hxy
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, h, LinearEquiv.apply_symm_apply] using this
  simpa only [ge_iff_le, Module.finrank_finsupp, Module.finrank_self, mul_one] using
    LinearMap.finrank_le_finrank_of_injective hf

variable {R : Type u} [CommRing R]

/-- The orbit sum `Ω̃` is fixed by the permutation action. -/
theorem ofMulAction_orbitSum {G : Type v} [Group G] {Ω : Type*} [Fintype Ω] [MulAction G Ω]
    (g : G) : ofMulAction R G Ω g (orbitSum R Ω) = orbitSum R Ω := by
  simp only [orbitSum, map_sum, ofMulAction_single]
  exact Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ ↦ rfl

/-- For `Ω = {0, 1}`, `Ω̃ = [0] + [1]`. -/
theorem orbitSum_fin_two :
    orbitSum ℚ (Fin 2) = MonoidAlgebra.single 0 1 + MonoidAlgebra.single 1 1 := by
  rw [orbitSum, Fin.sum_univ_two]

/-- The orbit sum of the empty set is `0`. -/
theorem orbitSum_empty : orbitSum R Empty = 0 := by
  simp [orbitSum]

variable (G : Type) [Group G]

/-- The regular module `R[G]` of a finite group is a `{G}`-projective permutation module: its
point stabilisers are trivial, hence contained in `G`. -/
theorem isPermProjective_leftRegular [Finite G] : (leftRegular R G).IsPermProjective {⊤} :=
  ⟨G, inferInstance, inferInstance, inferInstance, ⟨1⟩, fun _ ↦ ⟨⊤, rfl, 1, by simp⟩,
    IntertwiningMap.id _, IntertwiningMap.id _, rfl⟩

/-- The transitive permutation module `R[G/T]` is `{T}`-projective for every subgroup `T` of
finite index: the stabiliser of `gT` is `gTg⁻¹`, which is conjugate to `T`, even when `T` is not
normal. -/
theorem isPermProjective_quotient (T : Subgroup G) [T.FiniteIndex] :
    (ofMulAction R G (G ⧸ T)).IsPermProjective {T} := by
  refine ⟨G ⧸ T, inferInstance, inferInstance, inferInstance, ⟨(1 : G)⟩, fun ω ↦ ?_,
    IntertwiningMap.id _, IntertwiningMap.id _, rfl⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective ω
  refine ⟨T, rfl, g, le_of_eq ?_⟩
  rw [show (g : G ⧸ T) = g • ((1 : G) : G ⧸ T) by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one],
    MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
  rfl

/-- With `𝒮 = ∅` the regular module `R[G]` is not `𝒮`-projective (for `R ≠ 0`). -/
theorem not_isPermProjective_empty [Nontrivial R] : ¬ (leftRegular R G).IsPermProjective ∅ := by
  rintro ⟨Ω, _, _, _, _, hΩ, i, p, hpi⟩
  have : IsEmpty Ω := ⟨fun ω ↦ by obtain ⟨S, hS, -⟩ := hΩ ω; exact hS⟩
  have h0 : i (MonoidAlgebra.single 1 1) = 0 :=
    (MonoidAlgebra.coeffLinearEquiv R).injective (Subsingleton.elim _ _)
  have h1 := DFunLike.congr_fun hpi (MonoidAlgebra.single (1 : G) (1 : R))
  rw [IntertwiningMap.comp_apply, IntertwiningMap.id_apply, h0, map_zero] at h1
  exact one_ne_zero (MonoidAlgebra.single_eq_zero.mp h1.symm)

/-- `ℚ[C₂ × C₂]`, with `C₂` acting diagonally (two orbits, each a copy of `C₂`), is a direct
summand of itself, a permutation module with trivial point stabilisers; yet it is not
`{1}`-projective. It has rank `4`, while a transitive `C₂`-set has at most `2` points, so
`4 > 2 ≥ |Ω|` for every admissible `Ω`. -/
theorem not_isPermProjective_prod_two :
    ¬ (ofMulAction ℚ (Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).IsPermProjective
      ({⊥} : Set (Subgroup (Multiplicative (ZMod 2)))) := by
  rintro ⟨Ω, _, _, htr, ⟨ω₀⟩, -, i, p, hpi⟩
  have := Fintype.ofFinite Ω
  have h2 : Fintype.card Ω ≤ Fintype.card (Multiplicative (ZMod 2)) :=
    Fintype.card_le_of_surjective (fun g : Multiplicative (ZMod 2) ↦ g • ω₀)
      fun ω ↦ htr.exists_smul_eq ω₀ ω
  have h4 := Representation.ProjectiveSanity.card_le_of_retract i.toLinearMap p.toLinearMap
    fun x ↦ DFunLike.congr_fun hpi x
  rw [Fintype.card_prod] at h4
  have hc : Fintype.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  rw [hc] at h2 h4
  omega

/-- For `𝒮 = ∅` not even the zero module (`C₂` on `Unit`) is `𝒮`-projective: the `C₂`-set `Ω` has
a point, and its stabiliser would lie in a conjugate of a member of `∅`. -/
theorem not_isPermProjective_empty_zero :
    ¬ (trivial ℚ (Multiplicative (ZMod 2)) Unit).IsPermProjective
      (∅ : Set (Subgroup (Multiplicative (ZMod 2)))) := by
  rintro ⟨Ω, _, _, _, ⟨ω₀⟩, hΩ, -⟩
  obtain ⟨S, hS, -⟩ := hΩ ω₀
  exact hS

/-- Agreement for Mathlib's `MulAction.IsPretransitive`: on a nonempty `G`-set it says that `Ω` is
a single orbit, `Ω = G ω` for some point `ω`. -/
theorem isPretransitive_agreement (G Ω : Type) [Group G] [MulAction G Ω] [Nonempty Ω] :
    MulAction.IsPretransitive G Ω ↔ ∃ ω : Ω, MulAction.orbit G ω = Set.univ := by
  refine ⟨fun _ ↦ ⟨Classical.arbitrary Ω, MulAction.orbit_eq_univ G _⟩, fun ⟨ω, hω⟩ ↦ ⟨?_⟩⟩
  intro a b
  obtain ⟨g, rfl⟩ : a ∈ MulAction.orbit G ω := hω ▸ Set.mem_univ a
  obtain ⟨h, rfl⟩ : b ∈ MulAction.orbit G ω := hω ▸ Set.mem_univ b
  exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

end Permutation

end Representation.ProjectiveSanity
